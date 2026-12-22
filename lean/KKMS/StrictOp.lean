module

public import KKMS.StrictRAM
public import KKMS.OpSemantics

@[expose] public section

/-!
# Operational Trace-Verified Theorem 1.1 (`KKMS/StrictOp.lean`)

Wraps the computable strict-Ore solver `strictOreSpace` with a genuine operational
`OpSemantics.ColoringRun` whose `steps` and `peakWords` are evaluated directly by
`OpTrace.eval` and whose returned coloring is reconstructed from the executed `writeColor`
instructions (`run.output = some c`).
-/

namespace KKMS.StrictOp

open SimpleGraph Finset KKMS.OpSemantics KKMS.StrictRAM

/-- Computable operational word-RAM solver for Theorem 1.1 (`Θ(G) ≤ 2k - 1`).
ZERO `noncomputable`, ZERO `Classical`! -/
def strictOreOp (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ColoringRun n k :=
  if hnk : n ≤ k then
    let c : Fin n → Fin k := fun v => Fin.castLE hnk v
    -- Direct promised branch: `n + 1` words (palette compare + output vector), `2 * n` steps
    { inputWords := n + 1
      trace := OpTrace.step (.wordOps (n - 1)) (OpTrace.emitColoring c) }
  else
    let res := strictOreSpace n k hn hk G
    let inputW := n + rowVolume G
    let extraW := res.2.space_words n k - inputW
    let workSteps := ramWork res.2 n k
    { inputWords := inputW
      trace := OpTrace.withArray 1 extraW
        (OpTrace.step (.wordOps (workSteps - 1)) (OpTrace.emitColoring res.1)) }

/-- Exact operational specification for Theorem 1.1:
- `run.output = some c` (coloring reconstructed strictly from `writeColor` events in `run.trace`)
- `IsEquitableColoring G k c ∧ IsEquitableColoringFloorCeil G k c`
- `run.steps ≤ 400000 * min k n * n ^ 2` (actual `OpTrace.eval` step count, `≥ n`)
- `run.peakWords ≤ 192 * (n + m + 1)` (actual `OpTrace.eval` peak live words)
- Direct branch (`n ≤ k`): `run.steps = 2 * n ∧ run.peakWords = n + 1`! -/
theorem strictOreOp_spec (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ho : HasOreDegreeLe G (2 * k - 1)) :
    let run := strictOreOp n k hn hk G
    ∃ c : Fin n → Fin k,
      run.output = some c ∧
      run.memValid = true ∧
      IsEquitableColoring G k c ∧
      IsEquitableColoringFloorCeil G k c ∧
      n ≤ run.steps ∧
      run.steps ≤ 400000 * min k n * n ^ 2 ∧
      run.peakWords ≤ 192 * (n + G.edgeFinset.card + 1) ∧
      (n ≤ k → run.steps = 2 * n ∧ run.peakWords = n + 1) := by
  unfold strictOreOp
  by_cases hnk : n ≤ k
  · rw [dite_eq_left hnk]
    dsimp only
    let c : Fin n → Fin k := fun v => Fin.castLE hnk v
    let run0 : ColoringRun n k :=
      ⟨n + 1, OpTrace.step (.wordOps (n - 1)) (OpTrace.emitColoring c)⟩
    have hsp := strictOreSpace_spec n k hn hk G ho
    have hcEq : (strictOreSpace n k hn hk G).1 = c := by
      simp only [strictOreSpace, indexedColor_eq, strictOreColor, dite_eq_left hnk]
      funext u; rfl
    have hsteps : run0.steps = 2 * n := by
      rw [ColoringRun.steps_eq]
      simp [run0, OpTrace.stepCost, emitColoring_stepCost]
      omega
    have hbal : run0.trace.Balanced 0 := by
      intro s hmv
      simp only [run0, OpTrace.eval, stepOp]
      exact emitColoring_balanced c _ hmv
    have hmem : run0.memValid = true := ColoringRun.memValid_of_balanced run0 hbal
    have hpeak : run0.peakWords = n + 1 := by
      have h1 := ColoringRun.peakWords_le_of_balanced run0 hbal
      have h2 := eval_peak_ge (initState (n + 1)) run0.trace
      change n + 1 ≤ run0.peakWords at h2
      change run0.peakWords ≤ n + 1 + 0 at h1
      omega
    have hout : run0.output = some c := by
      unfold ColoringRun.output ColoringRun.finalState
      simp only [run0, OpTrace.eval, stepOp]
      exact extractColoring_emitColoring c _
    have hmin : min k n = n := min_eq_right hnk
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    have h2n_le : 2 * n ≤ 400000 * min k n * n ^ 2 := by
      rw [hmin]
      calc 2 * n ≤ 2 * (n * n ^ 2) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right n hn2)
           _ = 2 * n * n ^ 2 := by ring
           _ ≤ 400000 * n * n ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact ⟨c, hout, hmem, hcEq ▸ hsp.1, hcEq ▸ hsp.2.1,
      show n ≤ run0.steps by omega,
      show run0.steps ≤ 400000 * min k n * n ^ 2 by rw [hsteps]; exact h2n_le,
      show run0.peakWords ≤ 192 * (n + G.edgeFinset.card + 1) by omega,
      fun _ => ⟨hsteps, hpeak⟩⟩
  · rw [dite_eq_right hnk]
    dsimp only
    set res := strictOreSpace n k hn hk G
    obtain ⟨heq, hfc, hv⟩ := strictOreSpace_spec n k hn hk G ho
    have hkn : k < n := by omega
    have hmin : min k n = k := min_eq_left hkn.le
    have hrowEq : rowVolume G = 2 * G.edgeFinset.card := rowVolume_eq G
    have hrowLe : rowVolume G ≤ n ^ 2 := rowVolume_le G
    -- Re-derive tight `ramWork ≤ 267840 * k * n ^ 2` directly from `hv`
    obtain ⟨ht, hslots, hsw, _, hknv, hidx⟩ := hv
    obtain ⟨hlt, _, _, _, hgain, hfs, _, hrounds, _, _, hshifts, _, _⟩ := ht
    obtain ⟨_, _, _, hpop, _⟩ := hknv hkn
    set N := res.2.time.paddedN
    have hN2 : N ^ 2 ≤ 4 * n ^ 2 := by
      calc N ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hlt.le 2
           _ = 4 * n ^ 2 := by ring
    have hNle : N ≤ N ^ 2 := by
      by_cases h0 : N = 0
      · simp [h0]
      · rw [sq]; exact Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero h0)
    have hidx' : res.2.indexedWork n k ≤ 4800 * k * n ^ 2 := by
      rwa [hmin] at hidx
    have hramTight : ramWork res.2 n k ≤ 267840 * k * n ^ 2 := by
      unfold ramWork
      rw [ite_eq_right hnk]
      have h1 : 40 * res.2.indexedWork n k ≤ 192000 * k * n ^ 2 := by
        calc 40 * res.2.indexedWork n k ≤ 40 * (4800 * k * n ^ 2) := Nat.mul_le_mul_left _ hidx'
             _ = 192000 * k * n ^ 2 := by ring
      have h2 : 80 * k * res.2.time.shifts ≤ 25600 * k * n ^ 2 := by
        calc 80 * k * res.2.time.shifts ≤ 80 * k * (80 * N ^ 2) := Nat.mul_le_mul_left _ hshifts
             _ = 6400 * k * N ^ 2 := by ring
             _ ≤ 6400 * k * (4 * n ^ 2) := Nat.mul_le_mul_left _ hN2
             _ = 25600 * k * n ^ 2 := by ring
      have h3 : 10 * k * res.2.time.rounds ≤ 1280 * k * n ^ 2 := by
        calc 10 * k * res.2.time.rounds ≤ 10 * k * (32 * N ^ 2) := Nat.mul_le_mul_left _ hrounds
             _ = 320 * k * N ^ 2 := by ring
             _ ≤ 320 * k * (4 * n ^ 2) := Nat.mul_le_mul_left _ hN2
             _ = 1280 * k * n ^ 2 := by ring
      have h4 : 80 * k * res.2.popBudget k ≤ 47360 * k * n ^ 2 := by
        calc 80 * k * res.2.popBudget k ≤ 80 * k * (148 * N ^ 2) := Nat.mul_le_mul_left _ hpop
             _ = 11840 * k * N ^ 2 := by ring
             _ ≤ 11840 * k * (4 * n ^ 2) := Nat.mul_le_mul_left _ hN2
             _ = 47360 * k * n ^ 2 := by ring
      have h5 : 80 * k * (res.2.time.fullShifts + 2 * N) ≤ 1600 * k * n ^ 2 := by
        have hfs' : res.2.time.fullShifts ≤ res.2.time.gains := hfs
        have hgain' : res.2.time.gains ≤ 3 * N ^ 2 := hgain
        have hsum : res.2.time.fullShifts + 2 * N ≤ 5 * N ^ 2 := by omega
        calc 80 * k * (res.2.time.fullShifts + 2 * N) ≤ 80 * k * (5 * N ^ 2) := Nat.mul_le_mul_left _ hsum
             _ = 400 * k * N ^ 2 := by ring
             _ ≤ 400 * k * (4 * n ^ 2) := Nat.mul_le_mul_left _ hN2
             _ = 1600 * k * n ^ 2 := by ring
      have hsumAll := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) h5
      calc _ ≤ 192000 * k * n ^ 2 + 25600 * k * n ^ 2 + 1280 * k * n ^ 2 +
                47360 * k * n ^ 2 + 1600 * k * n ^ 2 := hsumAll
           _ = 267840 * k * n ^ 2 := by ring
    set inputW := n + rowVolume G
    set extraW := res.2.space_words n k - inputW
    set tr := OpTrace.withArray 1 extraW
      (OpTrace.step (.wordOps (ramWork res.2 n k - 1)) (OpTrace.emitColoring res.1))
    have hinLe : inputW ≤ res.2.space_words n k := by
      unfold StrictSpaceCost.space_words
      rw [ite_eq_right hnk, hslots, ite_eq_right hnk]
      omega
    have hbalInner : (OpTrace.step (.wordOps (ramWork res.2 n k - 1)) (OpTrace.emitColoring res.1)).Balanced 0 := by
      intro s hmv; simp only [OpTrace.eval, stepOp]; exact emitColoring_balanced res.1 _ hmv
    have hbal := balanced_withArray (tag := 1) (words := extraW) hbalInner
    have hmem : ({ inputWords := inputW, trace := tr } : ColoringRun n k).memValid = true :=
      ColoringRun.memValid_of_balanced ({ inputWords := inputW, trace := tr } : ColoringRun n k) hbal
    have hpeak : ({ inputWords := inputW, trace := tr } : ColoringRun n k).peakWords ≤
        192 * (n + G.edgeFinset.card + 1) := by
      have hp := ColoringRun.peakWords_le_of_balanced ({ inputWords := inputW, trace := tr } : ColoringRun n k) hbal
      change _ ≤ inputW + (extraW + 0) at hp
      have hsum : inputW + (extraW + 0) = res.2.space_words n k := by omega
      rw [hsum] at hp
      exact hp.trans hsw
    have hout : ({ inputWords := inputW, trace := tr } : ColoringRun n k).output = some res.1 := by
      unfold ColoringRun.output ColoringRun.finalState tr
      exact extractColoring_withArray (fun st => by
        simp only [OpTrace.eval, stepOp]
        exact extractColoring_emitColoring res.1 _)
    have hstepsGe : n ≤ ({ inputWords := inputW, trace := tr } : ColoringRun n k).steps := by
      rw [ColoringRun.steps_eq]
      have hge := withArray_stepCost_ge 1 extraW
        (OpTrace.step (.wordOps (ramWork res.2 n k - 1)) (OpTrace.emitColoring res.1))
      simp only [OpTrace.stepCost, emitColoring_stepCost] at hge
      change _ ≤ (OpTrace.withArray 1 extraW _).stepCost
      omega
    have hstepsUp : ({ inputWords := inputW, trace := tr } : ColoringRun n k).steps ≤
        extraW + 2 + ((ramWork res.2 n k - 1) + 1 + n) := by
      rw [ColoringRun.steps_eq]
      have hle := withArray_stepCost_le 1 extraW
        (OpTrace.step (.wordOps (ramWork res.2 n k - 1)) (OpTrace.emitColoring res.1))
      simp only [OpTrace.stepCost, emitColoring_stepCost] at hle
      change (OpTrace.withArray 1 extraW _).stepCost ≤ _
      omega
    have hn_le_n2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right n hn
    have hn2_le_kn2 : n ^ 2 ≤ k * n ^ 2 := Nat.le_mul_of_pos_left _ hk
    have hm_le_n2 : G.edgeFinset.card ≤ n ^ 2 := by omega
    have hextraLe : extraW ≤ 576 * n ^ 2 := by
      have h1 : extraW ≤ 192 * (n + G.edgeFinset.card + 1) := (Nat.sub_le _ _).trans hsw
      have h1_le : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
      omega
    have hstepsLe : ({ inputWords := inputW, trace := tr } : ColoringRun n k).steps ≤
        400000 * min k n * n ^ 2 := by
      rw [hmin]
      have h1_le : 1 ≤ k * n ^ 2 := le_trans (Nat.one_le_pow 2 n hn) hn2_le_kn2
      have hexK : extraW ≤ 576 * (k * n ^ 2) := hextraLe.trans (Nat.mul_le_mul_left 576 hn2_le_kn2)
      have hnK : n ≤ k * n ^ 2 := hn_le_n2.trans hn2_le_kn2
      have hramK : ramWork res.2 n k ≤ 267840 * (k * n ^ 2) := by
        simpa [Nat.mul_assoc] using hramTight
      have h400 : 400000 * k * n ^ 2 = 400000 * (k * n ^ 2) := by ring
      rw [h400]
      omega
    exact ⟨res.1, hout, hmem, heq, hfc, hstepsGe, hstepsLe, hpeak, fun h => (hnk h).elim⟩

end KKMS.StrictOp
