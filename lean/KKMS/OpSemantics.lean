module

public import KKMS.Spec

@[expose] public section

/-!
# Structured Accounting Trace & Memory-Validity Semantics (`KKMS/OpSemantics.lean`)

Provides a standalone, memory-checked structured accounting trace model for the computable
Lean 4 solvers in `KKMS`.

Key guarantees enforced by `OpTrace.eval`:
1. **Strictly positive step costs (zero `idle`)**: every primitive `OpStep` advances the
   step counter by at least `1`; every `call` frame charges `2` call/return steps.
2. **Strict memory validity (`memValid : Bool`, LIFO allocation stack `allocs`)**:
   - `.alloc tag w` requires `0 < w` (zero-word allocations set `memValid := false`) and
     pushes `(tag, w)` onto `allocs`.
   - `.free tag w` requires `0 < w`, `w ≤ s.live` (no silent saturating underflow), and an
     exact top-of-stack match `(tag, w)` on `allocs`; any violation sets `memValid := false`.
   - `.call tag fw body next` requires `body` to preserve `allocs` (no leaked allocations)
     and `fw ≤ sMid.live` before releasing `fw`.
   - `OpTrace.withArray tag words body` skips allocation when `words = 0` so zero-word
     allocations are never emitted.
   - `run.memValid` asserts both `finalState.memValid = true` and `finalState.allocs.isEmpty`.
3. **Trace-reconstructed outputs**: coloring and decision runs reconstruct their outputs
   (`extractColoring`, `extractOptionColoring`, `extractDecision`) from the `writeColor` and
   `writeAnswer` events executed in the trace.

**Modeling boundary**: `OpTrace` verifies structured resource accounting, memory-stack
discipline, and output reconstruction for the computable Lean 4 functional solvers over
`SimpleGraph (Fin n)` with `[DecidableRel G.Adj]`. It does **not** constitute a verified
compiler from Lean into an imperative adjacency-list word-RAM machine; the correspondence
between the abstract accounting charges and adjacency-list word-RAM execution is proved in
the manuscript text.
-/

namespace KKMS.OpSemantics

/-- Atomic structured-trace instruction. Every constructor has strictly positive step cost (`≥ 1`). -/
inductive OpStep : Type where
  /-- Allocate a contiguous array of `words` words (`words > 0` required for `memValid`;
  `steps += words + 1`, `live += words`, pushes `(tag, words)` onto `allocs`). -/
  | alloc (tag words : ℕ) : OpStep
  /-- Free the top-of-stack array `(tag, words)` (`0 < words ≤ live` and exact LIFO tag/size
  match required for `memValid`; `steps += 1`, `live -= words`). -/
  | free (tag words : ℕ) : OpStep
  /-- Record `extra + 1` elementary register/arithmetic/branch accounting steps. -/
  | wordOps (extra : ℕ) : OpStep
  /-- Record an adjacency-row scan of `deg` entries (`steps += deg + 1`). -/
  | scanRow (v deg : ℕ) : OpStep
  /-- Record a single indexed probe (`steps += 1`). -/
  | probe (u v : ℕ) : OpStep
  /-- Write output color label `col` for vertex `v` (`steps += 1`). -/
  | writeColor (v col : ℕ) : OpStep
  /-- Write output Boolean decision/status flag (`steps += 1`). -/
  | writeAnswer (ans : Bool) : OpStep
  deriving DecidableEq, Repr

/-- Structured accounting execution trace. Nested `call` frames push `frameWords` onto live
memory for the duration of `body`, charge `1` step on entry and `1` step on return, verify
that `body` leaks no array allocations and does not underflow `frameWords`, and release
`frameWords` on exit. -/
inductive OpTrace : Type where
  | empty : OpTrace
  | step (op : OpStep) (next : OpTrace) : OpTrace
  | call (tag frameWords : ℕ) (body : OpTrace) (next : OpTrace) : OpTrace
  deriving DecidableEq, Repr

/-- Machine accounting state maintained by `OpTrace.eval`. -/
structure OpState where
  steps : ℕ
  live : ℕ
  peak : ℕ
  allocs : List (ℕ × ℕ)
  memValid : Bool
  colorWrites : List (ℕ × ℕ)
  lastAnswer : Option Bool
  deriving DecidableEq, Repr

/-- Initial accounting state holding `inputWords` words of input representation. -/
def initState (inputWords : ℕ) : OpState :=
  { steps := 0
    live := inputWords
    peak := inputWords
    allocs := []
    memValid := true
    colorWrites := []
    lastAnswer := none }

/-- Single-step transition for one atomic `OpStep`. -/
def stepOp (s : OpState) : OpStep → OpState
  | .alloc tag w =>
      if w = 0 then
        { s with steps := s.steps + 1, memValid := false }
      else
        let live' := s.live + w
        { s with
          steps := s.steps + w + 1
          live := live'
          peak := max s.peak live'
          allocs := (tag, w) :: s.allocs }
  | .free tag w =>
      match s.allocs with
      | (t, sz) :: rest =>
          if t == tag && sz == w && decide (0 < w) && decide (w ≤ s.live) then
            { s with steps := s.steps + 1, live := s.live - w, allocs := rest }
          else
            { s with steps := s.steps + 1, memValid := false }
      | [] =>
          { s with steps := s.steps + 1, memValid := false }
  | .wordOps extra =>
      { s with steps := s.steps + extra + 1 }
  | .scanRow _ deg =>
      { s with steps := s.steps + deg + 1 }
  | .probe _ _ =>
      { s with steps := s.steps + 1 }
  | .writeColor v col =>
      { s with steps := s.steps + 1, colorWrites := (v, col) :: s.colorWrites }
  | .writeAnswer b =>
      { s with steps := s.steps + 1, lastAnswer := some b }

/-- Big-step evaluator executing an `OpTrace` from state `s`. -/
def OpTrace.eval : OpState → OpTrace → OpState
  | s, .empty => s
  | s, .step op next => OpTrace.eval (stepOp s op) next
  | s, .call _ frameWords body next =>
      let liveIn := s.live + frameWords
      let sEnter : OpState :=
        { s with steps := s.steps + 1, live := liveIn, peak := max s.peak liveIn }
      let sMid := OpTrace.eval sEnter body
      let okExit : Bool :=
        sMid.memValid && decide (sMid.allocs = s.allocs) && decide (frameWords ≤ sMid.live)
      let sExit : OpState :=
        if okExit then
          { sMid with steps := sMid.steps + 1, live := sMid.live - frameWords }
        else
          { sMid with steps := sMid.steps + 1, memValid := false }
      OpTrace.eval sExit next

/-- Sequential composition of traces. -/
def OpTrace.append : OpTrace → OpTrace → OpTrace
  | .empty, t2 => t2
  | .step op next, t2 => .step op (next.append t2)
  | .call tag fw body next, t2 => .call tag fw body (next.append t2)

/-- Single-instruction trace. -/
def OpTrace.single (op : OpStep) : OpTrace := .step op .empty

/-- Scoped positive-size array allocation (`alloc` + `body` + `free`); skips allocation
entirely when `words = 0` so zero-word allocations are never emitted. -/
def OpTrace.withArray (tag words : ℕ) (body : OpTrace) : OpTrace :=
  if words = 0 then body
  else .step (.alloc tag words) (body.append (.single (.free tag words)))

/-- Scoped call frame (`call tag frameWords body empty`). -/
def OpTrace.withFrame (tag frameWords : ℕ) (body : OpTrace) : OpTrace :=
  .call tag frameWords body .empty

/-- Emit explicit `writeColor v (c v)` instructions for vertices `0, 1, ..., n - 1`. -/
def OpTrace.emitColoringAux {n r : ℕ} (c : Fin n → Fin r) : (k : ℕ) → k ≤ n → OpTrace
  | 0, _ => .empty
  | k + 1, hk =>
      .step (.writeColor k (c ⟨k, hk⟩).val) (OpTrace.emitColoringAux c k (Nat.le_of_succ_le hk))

def OpTrace.emitColoring {n r : ℕ} (c : Fin n → Fin r) : OpTrace :=
  OpTrace.emitColoringAux c n le_rfl

/-- Emit `writeAnswer ok`, plus `emitColoring c` when `col = some c`. -/
def OpTrace.emitOptionColoring {n r : ℕ} (col : Option (Fin n → Fin r)) : OpTrace :=
  match col with
  | none => .single (.writeAnswer false)
  | some c => .step (.writeAnswer true) (OpTrace.emitColoring c)

/-- Pure step count accrued by a trace (independent of initial state). -/
def OpTrace.stepCost : OpTrace → ℕ
  | .empty => 0
  | .step op next =>
      (match op with
       | .alloc _ w => w + 1
       | .free _ _ => 1
       | .wordOps extra => extra + 1
       | .scanRow _ deg => deg + 1
       | .probe _ _ => 1
       | .writeColor _ _ => 1
       | .writeAnswer _ => 1) + next.stepCost
  | .call _ _ body next => 2 + body.stepCost + next.stepCost

/-- Read the most recent color written for vertex `v` from an evaluated `OpState`. -/
def lookupWrite (writes : List (ℕ × ℕ)) (v : ℕ) : Option ℕ :=
  (writes.find? (fun p => p.1 == v)).map Prod.snd

/-- Reconstruct a coloring `Fin n → Fin r` strictly from a `colorWrites` log. -/
def extractColoringWrites (n r : ℕ) (writes : List (ℕ × ℕ)) : Option (Fin n → Fin r) :=
  if h : ∀ v : Fin n, ∃ col, lookupWrite writes v.val = some col ∧ col < r then
    some (fun v =>
      match hget : lookupWrite writes v.val with
      | some col =>
          if hlt : col < r then ⟨col, hlt⟩
          else
            ⟨0, by
              obtain ⟨c0, hc0, hc0lt⟩ := h v
              rw [hget] at hc0; cases hc0; exact (hlt hc0lt).elim⟩
      | none =>
          ⟨0, by
            obtain ⟨c0, hc0, _⟩ := h v
            rw [hget] at hc0; cases hc0⟩)
  else none

/-- Reconstruct a coloring `Fin n → Fin r` strictly from the `writeColor` events executed
in an `OpState`. Returns `none` if any vertex `v < n` was never written or has color `≥ r`. -/
def extractColoring (n r : ℕ) (s : OpState) : Option (Fin n → Fin r) :=
  extractColoringWrites n r s.colorWrites

/-- Reconstruct an optional coloring (`writeAnswer` + `writeColor`) strictly from `OpState`. -/
def extractOptionColoring (n r : ℕ) (s : OpState) : Option (Option (Fin n → Fin r)) :=
  match s.lastAnswer with
  | none => none
  | some false => some none
  | some true =>
      match extractColoring n r s with
      | some c => some (some c)
      | none => none

/-- Reconstruct a Boolean decision answer strictly from `OpState`. -/
def extractDecision (s : OpState) : Option Bool :=
  s.lastAnswer

/-! ### Fundamental Algebraic Lemmas for `OpTrace.eval` -/

lemma eval_append (s : OpState) (t1 t2 : OpTrace) :
    OpTrace.eval s (t1.append t2) = OpTrace.eval (OpTrace.eval s t1) t2 := by
  induction t1 generalizing s with
  | empty => rfl
  | step op next ih => simp only [OpTrace.append, OpTrace.eval]; exact ih _
  | call tag fw body next _ ihNext =>
      simp only [OpTrace.append, OpTrace.eval]
      exact ihNext _

lemma stepOp_steps (s : OpState) (op : OpStep) :
    (stepOp s op).steps = s.steps +
      (match op with
       | .alloc _ w => w + 1
       | .free _ _ => 1
       | .wordOps extra => extra + 1
       | .scanRow _ deg => deg + 1
       | .probe _ _ => 1
       | .writeColor _ _ => 1
       | .writeAnswer _ => 1) := by
  cases op with
  | alloc tag w =>
      simp only [stepOp]
      by_cases h0 : w = 0
      · rw [ite_eq_left h0]; subst h0; simp
      · rw [ite_eq_right h0]; dsimp only; omega
  | free tag w =>
      simp only [stepOp]
      cases s.allocs with
      | nil => rfl
      | cons hd tl =>
          rcases hd with ⟨t, sz⟩
          dsimp only
          split_ifs <;> rfl
  | wordOps _ | scanRow _ _ | probe _ _ | writeColor _ _ | writeAnswer _ =>
      simp [stepOp, Nat.add_assoc]

lemma eval_steps (s : OpState) (t : OpTrace) :
    (OpTrace.eval s t).steps = s.steps + t.stepCost := by
  induction t generalizing s with
  | empty => simp [OpTrace.eval, OpTrace.stepCost]
  | step op next ih =>
      simp only [OpTrace.eval, OpTrace.stepCost]
      rw [ih, stepOp_steps, Nat.add_assoc]
  | call tag fw body next ihBody ihNext =>
      simp only [OpTrace.eval, OpTrace.stepCost]
      rw [ihNext]
      split_ifs <;> (dsimp only; rw [ihBody]; dsimp only; omega)

lemma stepCost_append (t1 t2 : OpTrace) :
    (t1.append t2).stepCost = t1.stepCost + t2.stepCost := by
  induction t1 with
  | empty => simp [OpTrace.append, OpTrace.stepCost]
  | step op next ih => simp [OpTrace.append, OpTrace.stepCost, ih, Nat.add_assoc]
  | call tag fw body next _ ihNext =>
      simp [OpTrace.append, OpTrace.stepCost, ihNext, Nat.add_assoc]

lemma withArray_stepCost_le (tag words : ℕ) (body : OpTrace) :
    (OpTrace.withArray tag words body).stepCost ≤ words + 2 + body.stepCost := by
  unfold OpTrace.withArray
  by_cases h0 : words = 0
  · rw [ite_eq_left h0]; omega
  · rw [ite_eq_right h0]
    simp only [OpTrace.stepCost, stepCost_append, OpTrace.single]
    omega

lemma withArray_stepCost_ge (tag words : ℕ) (body : OpTrace) :
    body.stepCost ≤ (OpTrace.withArray tag words body).stepCost := by
  unfold OpTrace.withArray
  by_cases h0 : words = 0
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0]
    simp only [OpTrace.stepCost, stepCost_append, OpTrace.single]
    omega

lemma stepOp_peak_ge (s : OpState) (op : OpStep) :
    s.peak ≤ (stepOp s op).peak := by
  cases op with
  | alloc tag w =>
      simp only [stepOp]
      by_cases h0 : w = 0
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0]; exact le_max_left _ _
  | free tag w =>
      simp only [stepOp]
      cases s.allocs with
      | nil => exact le_rfl
      | cons hd tl =>
          rcases hd with ⟨t, sz⟩
          dsimp only
          split_ifs <;> exact le_rfl
  | wordOps _ | scanRow _ _ | probe _ _ | writeColor _ _ | writeAnswer _ =>
      exact le_rfl

lemma eval_peak_ge (s : OpState) (t : OpTrace) :
    s.peak ≤ (OpTrace.eval s t).peak := by
  induction t generalizing s with
  | empty => exact le_rfl
  | step op next ih =>
      exact (stepOp_peak_ge s op).trans (ih _)
  | call tag fw body next ihBody ihNext =>
      simp only [OpTrace.eval]
      set sEnter : OpState := { s with steps := s.steps + 1, live := s.live + fw, peak := max s.peak (s.live + fw) }
      set sMid := OpTrace.eval sEnter body
      have h1 : s.peak ≤ sEnter.peak := le_max_left _ _
      have h2 : sEnter.peak ≤ sMid.peak := ihBody sEnter
      by_cases hok : (sMid.memValid && decide (sMid.allocs = s.allocs) && decide (fw ≤ sMid.live)) = true
      · rw [ite_eq_left hok]
        have h3 := ihNext { sMid with steps := sMid.steps + 1, live := sMid.live - fw }
        exact h1.trans (h2.trans h3)
      · rw [ite_eq_right hok]
        have h3 := ihNext { sMid with steps := sMid.steps + 1, memValid := false }
        exact h1.trans (h2.trans h3)

/-- Memory-valid live-word neutrality: starting from any memory-valid state `s`, executing `t`
preserves `memValid = true`, restores exact `live = s.live` and allocation stack `allocs = s.allocs`,
and keeps `peak ≤ max s.peak (s.live + peakAdd)`. -/
def OpTrace.Balanced (t : OpTrace) (peakAdd : ℕ) : Prop :=
  ∀ s : OpState,
    s.memValid = true →
    (OpTrace.eval s t).memValid = true ∧
    (OpTrace.eval s t).live = s.live ∧
    (OpTrace.eval s t).allocs = s.allocs ∧
    (OpTrace.eval s t).peak ≤ max s.peak (s.live + peakAdd)

lemma balanced_empty : OpTrace.empty.Balanced 0 := fun s hmv =>
  ⟨hmv, rfl, rfl, by simp [OpTrace.eval]⟩

lemma balanced_mono {t : OpTrace} {p1 p2 : ℕ} (h : t.Balanced p1) (hle : p1 ≤ p2) :
    t.Balanced p2 := fun s hmv =>
  let ⟨hm, hl, ha, hp⟩ := h s hmv
  ⟨hm, hl, ha, hp.trans (max_le_max_left _ (Nat.add_le_add_left hle _))⟩

lemma balanced_append {t1 t2 : OpTrace} {p1 p2 : ℕ}
    (h1 : t1.Balanced p1) (h2 : t2.Balanced p2) :
    (t1.append t2).Balanced (max p1 p2) := fun s hmv => by
  rw [eval_append]
  obtain ⟨hm1, hl1, ha1, hp1⟩ := h1 s hmv
  obtain ⟨hm2, hl2, ha2, hp2⟩ := h2 (OpTrace.eval s t1) hm1
  refine ⟨hm2, hl2.trans hl1, ha2.trans ha1, hp2.trans ?_⟩
  rw [hl1]
  refine max_le ?_ ?_
  · exact hp1.trans (max_le_max_left _ (Nat.add_le_add_left (le_max_left _ _) _))
  · exact (Nat.add_le_add_left (le_max_right _ _) _).trans (le_max_right _ _)

lemma balanced_noAlloc {op : OpStep}
    (hno : ∀ t w, op ≠ .alloc t w ∧ op ≠ .free t w) :
    (OpTrace.single op).Balanced 0 := fun s hmv => by
  cases op with
  | alloc t w => exact ((hno t w).1 rfl).elim
  | free t w => exact ((hno t w).2 rfl).elim
  | wordOps _ | scanRow _ _ | probe _ _ | writeColor _ _ | writeAnswer _ =>
      simp [OpTrace.single, OpTrace.eval, stepOp, hmv]

lemma balanced_step_noAlloc {op : OpStep} {next : OpTrace} {peakAdd : ℕ}
    (hno : ∀ t w, op ≠ .alloc t w ∧ op ≠ .free t w)
    (hnext : next.Balanced peakAdd) :
    (OpTrace.step op next).Balanced peakAdd := fun s hmv => by
  cases op with
  | alloc t w => exact ((hno t w).1 rfl).elim
  | free t w => exact ((hno t w).2 rfl).elim
  | wordOps _ | scanRow _ _ | probe _ _ | writeColor _ _ | writeAnswer _ =>
      simp only [OpTrace.eval, stepOp]
      exact hnext _ hmv

lemma balanced_withArray {tag words peakBody : ℕ} {body : OpTrace}
    (hb : body.Balanced peakBody) :
    (OpTrace.withArray tag words body).Balanced (words + peakBody) := fun s hmv => by
  unfold OpTrace.withArray
  by_cases h0 : words = 0
  · rw [ite_eq_left h0, h0, zero_add]
    exact hb s hmv
  · rw [ite_eq_right h0]
    simp only [OpTrace.eval, eval_append, OpTrace.single]
    set s1 : OpState :=
      { s with
        steps := s.steps + words + 1
        live := s.live + words
        peak := max s.peak (s.live + words)
        allocs := (tag, words) :: s.allocs }
    have hstep1 : stepOp s (.alloc tag words) = s1 := by
      simp only [stepOp]; rw [ite_eq_right h0]
    rw [hstep1]
    obtain ⟨hm, hl, ha, hp⟩ := hb s1 hmv
    set s2 := OpTrace.eval s1 body
    have hfree : stepOp s2 (.free tag words) =
        { s2 with steps := s2.steps + 1, live := s2.live - words, allocs := s.allocs } := by
      simp only [stepOp]
      rw [ha]
      dsimp only [s1]
      have hpos : 0 < words := Nat.pos_of_ne_zero h0
      have hle : words ≤ s2.live := by rw [hl]; dsimp only [s1]; omega
      simp [hpos, hle]
    rw [hfree]
    refine ⟨hm, by rw [hl]; dsimp only [s1]; omega, rfl, ?_⟩
    dsimp only
    refine hp.trans ?_
    dsimp only [s1]
    refine max_le (max_le (le_max_left _ _) ?_) ?_
    · exact (Nat.add_le_add_left (Nat.le_add_right words peakBody) _).trans (le_max_right _ _)
    · rw [Nat.add_assoc]; exact le_max_right _ _

lemma balanced_withFrame {tag fw peakBody : ℕ} {body : OpTrace}
    (hb : body.Balanced peakBody) :
    (OpTrace.withFrame tag fw body).Balanced (fw + peakBody) := fun s hmv => by
  unfold OpTrace.withFrame
  simp only [OpTrace.eval]
  set sEnter : OpState :=
    { s with steps := s.steps + 1, live := s.live + fw, peak := max s.peak (s.live + fw) }
  obtain ⟨hm, hl, ha, hp⟩ := hb sEnter hmv
  set sMid := OpTrace.eval sEnter body
  have hok : (sMid.memValid && decide (sMid.allocs = s.allocs) && decide (fw ≤ sMid.live)) = true := by
    have hle : fw ≤ sMid.live := by rw [hl]; dsimp only [sEnter]; omega
    simp [hm, ha, sEnter, hle]
  rw [ite_eq_left hok]
  refine ⟨hm, by rw [hl]; dsimp only [sEnter]; omega, ha, ?_⟩
  dsimp only
  refine hp.trans ?_
  dsimp only [sEnter]
  refine max_le (max_le (le_max_left _ _) ?_) ?_
  · exact (Nat.add_le_add_left (Nat.le_add_right fw peakBody) _).trans (le_max_right _ _)
  · rw [Nat.add_assoc]; exact le_max_right _ _

lemma emitColoringAux_stepCost {n r : ℕ} (c : Fin n → Fin r) (k : ℕ) (hk : k ≤ n) :
    (OpTrace.emitColoringAux c k hk).stepCost = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [OpTrace.emitColoringAux, OpTrace.stepCost]
      rw [ih (Nat.le_of_succ_le hk)]; omega

lemma emitColoring_stepCost {n r : ℕ} (c : Fin n → Fin r) :
    (OpTrace.emitColoring c).stepCost = n :=
  emitColoringAux_stepCost c n le_rfl

lemma emitColoringAux_balanced {n r : ℕ} (c : Fin n → Fin r) (k : ℕ) (hk : k ≤ n) :
    (OpTrace.emitColoringAux c k hk).Balanced 0 := by
  induction k with
  | zero => exact balanced_empty
  | succ k ih =>
      intro s hmv
      simp only [OpTrace.emitColoringAux, OpTrace.eval, stepOp]
      exact ih (Nat.le_of_succ_le hk) _ hmv

lemma emitColoring_balanced {n r : ℕ} (c : Fin n → Fin r) :
    (OpTrace.emitColoring c).Balanced 0 :=
  emitColoringAux_balanced c n le_rfl

lemma emitOptionColoring_balanced {n r : ℕ} (col : Option (Fin n → Fin r)) :
    (OpTrace.emitOptionColoring col).Balanced 0 := by
  cases col with
  | none =>
      intro s hmv
      simp [OpTrace.emitOptionColoring, OpTrace.single, OpTrace.eval, stepOp, hmv]
  | some c =>
      intro s hmv
      simp only [OpTrace.emitOptionColoring, OpTrace.eval, stepOp]
      exact emitColoring_balanced c _ hmv

lemma emitOptionColoring_stepCost {n r : ℕ} (col : Option (Fin n → Fin r)) :
    (OpTrace.emitOptionColoring col).stepCost = match col with | none => 1 | some _ => n + 1 := by
  cases col with
  | none => rfl
  | some c => simp [OpTrace.emitOptionColoring, OpTrace.stepCost, emitColoring_stepCost]; omega

lemma emitColoringAux_lookup {n r : ℕ} (c : Fin n → Fin r) :
    ∀ (k : ℕ) (hk : k ≤ n) (s : OpState) (v : Fin n),
      v.val < k →
      lookupWrite (OpTrace.eval s (OpTrace.emitColoringAux c k hk)).colorWrites v.val =
        some (c v).val := by
  intro k
  induction k with
  | zero => intro _ _ v hv; omega
  | succ k ih =>
      intro hk s v hv
      simp only [OpTrace.emitColoringAux, OpTrace.eval, stepOp]
      by_cases hvk : v.val < k
      · exact ih (Nat.le_of_succ_le hk) _ v hvk
      · have hveq : v.val = k := by omega
        have hpres : ∀ (j : ℕ) (hj : j ≤ n) (st : OpState),
            j ≤ k →
            lookupWrite (OpTrace.eval st (OpTrace.emitColoringAux c j hj)).colorWrites k =
              lookupWrite st.colorWrites k := by
          intro j
          induction j with
          | zero => intro _ _ _; rfl
          | succ j ihj =>
              intro hj st hjk
              simp only [OpTrace.emitColoringAux, OpTrace.eval, stepOp]
              rw [ihj (Nat.le_of_succ_le hj) _ (by omega)]
              unfold lookupWrite
              simp [show (j == k) = false by exact beq_false_of_ne (by omega)]
        rw [hveq, hpres k (Nat.le_of_succ_le hk) _ le_rfl]
        unfold lookupWrite
        have hfin : (⟨k, hk⟩ : Fin n) = v := Fin.ext hveq.symm
        simp [hfin]

lemma emitColoringAux_lastAnswer {n r : ℕ} (c : Fin n → Fin r) (k : ℕ) (hk : k ≤ n) (s : OpState) :
    (OpTrace.eval s (OpTrace.emitColoringAux c k hk)).lastAnswer = s.lastAnswer := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      simp only [OpTrace.emitColoringAux, OpTrace.eval, stepOp]
      exact ih (Nat.le_of_succ_le hk) _

lemma extractColoring_emitColoring {n r : ℕ} (c : Fin n → Fin r) (s : OpState) :
    extractColoring n r (OpTrace.eval s (OpTrace.emitColoring c)) = some c := by
  unfold extractColoring extractColoringWrites OpTrace.emitColoring
  have hall : ∀ v : Fin n, ∃ col,
      lookupWrite (OpTrace.eval s (OpTrace.emitColoringAux c n le_rfl)).colorWrites v.val = some col ∧
      col < r := fun v =>
    ⟨(c v).val, emitColoringAux_lookup c n le_rfl s v v.isLt, (c v).isLt⟩
  rw [dite_eq_left hall]
  congr 1
  funext v
  have hlu := emitColoringAux_lookup c n le_rfl s v v.isLt
  split
  · rename_i col hget
    rw [hlu] at hget
    have hcol : col = (c v).val := Option.some.inj hget.symm
    subst hcol
    rw [dite_eq_left (c v).isLt]
  · rename_i hget
    rw [hlu] at hget; cases hget

lemma extractOptionColoring_emit {n r : ℕ} (col : Option (Fin n → Fin r)) (s : OpState) :
    extractOptionColoring n r (OpTrace.eval s (OpTrace.emitOptionColoring col)) = some col := by
  cases col with
  | none =>
      simp [OpTrace.emitOptionColoring, OpTrace.single, OpTrace.eval, stepOp, extractOptionColoring]
  | some c =>
      unfold OpTrace.emitOptionColoring extractOptionColoring OpTrace.emitColoring
      simp only [OpTrace.eval, stepOp]
      rw [emitColoringAux_lastAnswer c n le_rfl]
      dsimp only
      have hext := extractColoring_emitColoring c { s with steps := s.steps + 1, lastAnswer := some true }
      unfold OpTrace.emitColoring at hext
      rw [hext]

lemma extractDecision_writeAnswer (ans : Bool) (s : OpState) :
    extractDecision (OpTrace.eval s (.single (.writeAnswer ans))) = some ans := rfl

lemma stepOp_free_colorWrites (s : OpState) (tag w : ℕ) :
    (stepOp s (.free tag w)).colorWrites = s.colorWrites := by
  simp only [stepOp]
  cases s.allocs with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨t, sz⟩
      dsimp only
      split_ifs <;> rfl

lemma stepOp_free_lastAnswer (s : OpState) (tag w : ℕ) :
    (stepOp s (.free tag w)).lastAnswer = s.lastAnswer := by
  simp only [stepOp]
  cases s.allocs with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨t, sz⟩
      dsimp only
      split_ifs <;> rfl

lemma extractColoring_free {n r : ℕ} (s : OpState) (tag w : ℕ) :
    extractColoring n r (stepOp s (.free tag w)) = extractColoring n r s := by
  unfold extractColoring
  rw [stepOp_free_colorWrites]

lemma extractOptionColoring_free {n r : ℕ} (s : OpState) (tag w : ℕ) :
    extractOptionColoring n r (stepOp s (.free tag w)) = extractOptionColoring n r s := by
  unfold extractOptionColoring
  rw [stepOp_free_lastAnswer, extractColoring_free]

lemma extractDecision_free (s : OpState) (tag w : ℕ) :
    extractDecision (stepOp s (.free tag w)) = extractDecision s :=
  stepOp_free_lastAnswer s tag w

lemma extractColoring_withArray {n r tag words : ℕ} {body : OpTrace} {s : OpState} {c : Fin n → Fin r}
    (h : ∀ st, extractColoring n r (OpTrace.eval st body) = some c) :
    extractColoring n r (OpTrace.eval s (OpTrace.withArray tag words body)) = some c := by
  unfold OpTrace.withArray
  by_cases h0 : words = 0
  · rw [ite_eq_left h0]; exact h s
  · rw [ite_eq_right h0]
    simp only [OpTrace.eval, eval_append, OpTrace.single]
    rw [extractColoring_free]
    exact h _

lemma extractOptionColoring_withArray {n r tag words : ℕ} {body : OpTrace} {s : OpState}
    {ans : Option (Fin n → Fin r)}
    (h : ∀ st, extractOptionColoring n r (OpTrace.eval st body) = some ans) :
    extractOptionColoring n r (OpTrace.eval s (OpTrace.withArray tag words body)) = some ans := by
  unfold OpTrace.withArray
  by_cases h0 : words = 0
  · rw [ite_eq_left h0]; exact h s
  · rw [ite_eq_right h0]
    simp only [OpTrace.eval, eval_append, OpTrace.single]
    rw [extractOptionColoring_free]
    exact h _

lemma extractDecision_withArray {tag words : ℕ} {body : OpTrace} {s : OpState} {ans : Bool}
    (h : ∀ st, extractDecision (OpTrace.eval st body) = some ans) :
    extractDecision (OpTrace.eval s (OpTrace.withArray tag words body)) = some ans := by
  unfold OpTrace.withArray
  by_cases h0 : words = 0
  · rw [ite_eq_left h0]; exact h s
  · rw [ite_eq_right h0]
    simp only [OpTrace.eval, eval_append, OpTrace.single]
    rw [extractDecision_free]
    exact h _

lemma extractColoring_withFrame {n r tag fw : ℕ} {body : OpTrace} {s : OpState} {c : Fin n → Fin r}
    (h : ∀ st, extractColoring n r (OpTrace.eval st body) = some c) :
    extractColoring n r (OpTrace.eval s (OpTrace.withFrame tag fw body)) = some c := by
  unfold OpTrace.withFrame
  simp only [OpTrace.eval]
  split_ifs
  · simpa [extractColoring] using h _
  · simpa [extractColoring] using h _

/-- Bundled structured accounting run for a coloring algorithm. -/
structure ColoringRun (n r : ℕ) where
  inputWords : ℕ
  trace : OpTrace
  deriving DecidableEq, Repr

def ColoringRun.finalState {n r : ℕ} (run : ColoringRun n r) : OpState :=
  OpTrace.eval (initState run.inputWords) run.trace

def ColoringRun.steps {n r : ℕ} (run : ColoringRun n r) : ℕ :=
  run.finalState.steps

def ColoringRun.peakWords {n r : ℕ} (run : ColoringRun n r) : ℕ :=
  run.finalState.peak

def ColoringRun.memValid {n r : ℕ} (run : ColoringRun n r) : Bool :=
  run.finalState.memValid && run.finalState.allocs.isEmpty

def ColoringRun.output {n r : ℕ} (run : ColoringRun n r) : Option (Fin n → Fin r) :=
  extractColoring n r run.finalState

lemma ColoringRun.steps_eq {n r : ℕ} (run : ColoringRun n r) :
    run.steps = run.trace.stepCost := by
  unfold ColoringRun.steps ColoringRun.finalState initState
  rw [eval_steps]; simp

lemma ColoringRun.peakWords_le_of_balanced {n r peakAdd : ℕ} (run : ColoringRun n r)
    (hb : run.trace.Balanced peakAdd) :
    run.peakWords ≤ run.inputWords + peakAdd := by
  unfold ColoringRun.peakWords ColoringRun.finalState initState
  have h := (hb (initState run.inputWords) rfl).2.2.2
  simpa [initState] using h

lemma ColoringRun.memValid_of_balanced {n r peakAdd : ℕ} (run : ColoringRun n r)
    (hb : run.trace.Balanced peakAdd) :
    run.memValid = true := by
  unfold ColoringRun.memValid ColoringRun.finalState
  have h := hb (initState run.inputWords) rfl
  rw [h.1, h.2.2.1]; rfl

/-- Bundled structured accounting run for an optional-coloring (construction-or-reject) algorithm. -/
structure OptionColoringRun (n r : ℕ) where
  inputWords : ℕ
  trace : OpTrace
  deriving DecidableEq, Repr

def OptionColoringRun.finalState {n r : ℕ} (run : OptionColoringRun n r) : OpState :=
  OpTrace.eval (initState run.inputWords) run.trace

def OptionColoringRun.steps {n r : ℕ} (run : OptionColoringRun n r) : ℕ :=
  run.finalState.steps

def OptionColoringRun.peakWords {n r : ℕ} (run : OptionColoringRun n r) : ℕ :=
  run.finalState.peak

def OptionColoringRun.memValid {n r : ℕ} (run : OptionColoringRun n r) : Bool :=
  run.finalState.memValid && run.finalState.allocs.isEmpty

def OptionColoringRun.output {n r : ℕ} (run : OptionColoringRun n r) : Option (Option (Fin n → Fin r)) :=
  extractOptionColoring n r run.finalState

lemma OptionColoringRun.steps_eq {n r : ℕ} (run : OptionColoringRun n r) :
    run.steps = run.trace.stepCost := by
  unfold OptionColoringRun.steps OptionColoringRun.finalState initState
  rw [eval_steps]; simp

lemma OptionColoringRun.peakWords_le_of_balanced {n r peakAdd : ℕ} (run : OptionColoringRun n r)
    (hb : run.trace.Balanced peakAdd) :
    run.peakWords ≤ run.inputWords + peakAdd := by
  unfold OptionColoringRun.peakWords OptionColoringRun.finalState initState
  have h := (hb (initState run.inputWords) rfl).2.2.2
  simpa [initState] using h

lemma OptionColoringRun.memValid_of_balanced {n r peakAdd : ℕ} (run : OptionColoringRun n r)
    (hb : run.trace.Balanced peakAdd) :
    run.memValid = true := by
  unfold OptionColoringRun.memValid OptionColoringRun.finalState
  have h := hb (initState run.inputWords) rfl
  rw [h.1, h.2.2.1]; rfl

/-- Bundled structured accounting run for a Boolean decision algorithm. -/
structure DecisionRun where
  inputWords : ℕ
  trace : OpTrace
  deriving DecidableEq, Repr

def DecisionRun.finalState (run : DecisionRun) : OpState :=
  OpTrace.eval (initState run.inputWords) run.trace

def DecisionRun.steps (run : DecisionRun) : ℕ :=
  run.finalState.steps

def DecisionRun.peakWords (run : DecisionRun) : ℕ :=
  run.finalState.peak

def DecisionRun.memValid (run : DecisionRun) : Bool :=
  run.finalState.memValid && run.finalState.allocs.isEmpty

def DecisionRun.output (run : DecisionRun) : Option Bool :=
  extractDecision run.finalState

lemma DecisionRun.steps_eq (run : DecisionRun) :
    run.steps = run.trace.stepCost := by
  unfold DecisionRun.steps DecisionRun.finalState initState
  rw [eval_steps]; simp

lemma DecisionRun.peakWords_le_of_balanced {peakAdd : ℕ} (run : DecisionRun)
    (hb : run.trace.Balanced peakAdd) :
    run.peakWords ≤ run.inputWords + peakAdd := by
  unfold DecisionRun.peakWords DecisionRun.finalState initState
  have h := (hb (initState run.inputWords) rfl).2.2.2
  simpa [initState] using h

lemma DecisionRun.memValid_of_balanced {peakAdd : ℕ} (run : DecisionRun)
    (hb : run.trace.Balanced peakAdd) :
    run.memValid = true := by
  unfold DecisionRun.memValid DecisionRun.finalState
  have h := hb (initState run.inputWords) rfl
  rw [h.1, h.2.2.1]; rfl

end KKMS.OpSemantics
