module

public import KKMS.Basic
public import KKMS.StrictCut
public import KKMS.BatchBuckets

@[expose] public section

/-!
# Deterministic Cut Search Loop and Round Bounds (`Lemma 2.8`, `lem:rounds`)

Implements the deterministic cut search `runCutSearch` combining full-cut singleton/batch
moves, terminal reservation (`lem:reserve`), and short-cut Rules 1–3 (`prop:shortstop`),
and proves the full prefix invariant of **Lemma 2.8 (`lem:rounds`)**:
- termination strictly within `16 p²` rounds (`p = k * s`),
- at most `12 s²` short rounds (via the last-short-round potential cap `eq:cap` and
  tracking vertices of degree `k - 1` within each short interval),
- `fullShifts ≤ gain`, `moves ≤ rounds`, `moves ≤ shifts ≤ fullShifts + 3 * shortRounds`,
- `pairChecks ≤ shortRounds * (s * k²)`,
- `gain ≤ s * crossEdges G (V \ V₁) V₁ + s²` at a full stop, and `gain ≤ s²` at a short stop,
- complete stopping invariants for Section 3 (Proposition 2.6 + `eq:hbound`) and
  Section 4 (Proposition 2.7).
-/

namespace KKMS

open SimpleGraph Finset

section StrictRounds

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- Singleton gain expression (`eq:single`) for moving `x ∈ side` to the opposite side when
both sides are full. -/
def fullSingleGain (V side : Finset (Fin N)) (k s : ℕ) (x : Fin N) : ℤ :=
  (s : ℤ) * sideScore G V side k s x - 2 * ((side.card % s : ℕ) : ℤ) + 1
    - (if side.card = s then (1 : ℤ) else 0)

/-- Number of vertices of degree `k - 1` (in `V`) inside a subset `A`. -/
def degKm1Count (V A : Finset (Fin N)) (k : ℕ) : ℕ :=
  (A.filter (fun x => degIn G V x = k - 1)).card

lemma degKm1Count_le_card (V A : Finset (Fin N)) (k : ℕ) :
    degKm1Count G V A k ≤ A.card :=
  Finset.card_filter_le A _

lemma degKm1Count_erase_of_ne {V A : Finset (Fin N)} {k : ℕ} {x : Fin N}
    (hne : degIn G V x ≠ k - 1) :
    degKm1Count G V (A.erase x) k = degKm1Count G V A k := by
  unfold degKm1Count
  congr 1
  ext y
  simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hyA⟩, hdy⟩ => ⟨hyA, hdy⟩,
         fun ⟨hyA, hdy⟩ => ⟨⟨fun heq => hne (heq ▸ hdy), hyA⟩, hdy⟩⟩

lemma degKm1Count_erase_ge {V A : Finset (Fin N)} {k : ℕ} (x : Fin N) :
    degKm1Count G V A k ≤ degKm1Count G V (A.erase x) k + 1 := by
  unfold degKm1Count
  have hsub : A.filter (fun y => degIn G V y = k - 1) ⊆
      insert x ((A.erase x).filter (fun y => degIn G V y = k - 1)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    by_cases hyx : y = x
    · subst hyx; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hy.1⟩, hy.2⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

lemma degKm1Count_insert_ge (V A : Finset (Fin N)) (k : ℕ) (y : Fin N) :
    degKm1Count G V A k ≤ degKm1Count G V (insert y A) k := by
  unfold degKm1Count
  apply Finset.card_le_card
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨Finset.mem_insert_of_mem hz.1, hz.2⟩

lemma degKm1Count_rule3 {V A : Finset (Fin N)} {k : ℕ} {x y z : Fin N}
    (hdx : degIn G V x = k) (hk : 2 ≤ k)
    (hyA : y ∉ A) (hzA : z ∉ A) (hyz : y ≠ z)
    (hdy : degIn G V y = k - 1) (hdz : degIn G V z = k - 1) :
    degKm1Count G V (insert y (insert z (A.erase x))) k = degKm1Count G V A k + 2 := by
  have h1 := degKm1Count_erase_of_ne G (V := V) (A := A) (k := k) (x := x) (by omega)
  unfold degKm1Count at h1 ⊢
  have hfy : (insert y (insert z (A.erase x))).filter (fun w => degIn G V w = k - 1) =
      insert y (insert z ((A.erase x).filter (fun w => degIn G V w = k - 1))) := by
    rw [Finset.filter_insert, Finset.filter_insert]
    simp [hdy, hdz]
  rw [hfy]
  have hz_not : z ∉ (A.erase x).filter (fun w => degIn G V w = k - 1) := fun h =>
    hzA (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  have hy_not : y ∉ insert z ((A.erase x).filter (fun w => degIn G V w = k - 1)) := by
    simp only [mem_insert, not_or]
    exact ⟨hyz, fun h => hyA (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)⟩
  rw [Finset.card_insert_of_notMem hy_not, Finset.card_insert_of_notMem hz_not, h1]

/-- One deterministic round of the cut search (`Sections 2.3–2.4`). -/
def cutStep (V V₁ : Finset (Fin N)) (k s : ℕ) (pending : List (Fin N))
    (bins lows : CutBuckets.Pair N) : CutStepResult N :=
  let V₀ := V \ V₁
  if s ≤ V₀.card ∧ s ≤ V₁.card then
    -- One representative of every occupied score on each side.
    let singleOpt := (CutBuckets.all bins k).find? fun x =>
      if x ∈ V₁ then decide (0 < fullSingleGain G V V₁ k s x)
      else decide (0 < fullSingleGain G V V₀ k s x)
    match singleOpt with
    | some x =>
      if x ∈ V₁ then
        let g := (fullSingleGain G V V₁ k s x).toNat
        .fullSingle (V₁.erase x) g (decide (V₁.card = s))
      else
        let g := (fullSingleGain G V V₀ k s x).toNat
        .fullSingle (insert x V₁) g (decide (V₀.card = s))
    | none =>
      if s < 2 * (V₁.card % s) then
        let u := 2 * (V₁.card % s) - s + 1
        let (M, U) := CutBuckets.batch G V₁ k s u bins.1 lows.1
        if U.card = u then
          .fullBatch (V₁ \ U) u
        else
          let (T, _) := buildReservation G V V₁ k s M
          .stopFull T true
      else if s < 2 * (V₀.card % s) then
        let u := 2 * (V₀.card % s) - s + 1
        let (M, U) := CutBuckets.batch G V₀ k s u bins.2 lows.2
        if U.card = u then
          .fullBatch (V₁ ∪ U) u
        else
          let (T, _) := buildReservation G V V₀ k s M
          .stopFull T false
      else
        .stopFull ∅ true
  else
    -- One short side `A`
    let shortIsV1 := decide (V₁.card < s)
    let A := if V₁.card < s then V₁ else V₀
    let B := V \ A
    let toV1 (A' : Finset (Fin N)) : Finset (Fin N) :=
      if V₁.card < s then A' else V \ A'
    -- Rule 1: if `|A| > 1` and some `x ∈ A` has `h(x) ≥ 2`, move `x` to `B`
    let r1Opt :=
      if 1 < A.card then
        (CutBuckets.heads (if V₁.card < s then bins.1 else bins.2) k).find? (fun x => decide (2 ≤ sideScore G V A k s x))
      else none
    match r1Opt with
    | some x =>
      let g := s * (sideScore G V A k s x - 2).toNat
      .shortRule1 (toV1 (A.erase x)) g (decide (degIn G V x = k - 1))
        (ShortStack.enqueue G V {x} pending)
    | none =>
      -- Rule 2: if some `y ∈ B` has `h(y) > 0`, move `y` to `A`
      match (CutBuckets.heads (if V₁.card < s then bins.2 else bins.1) k).find? (fun y => decide (0 < sideScore G V B k s y)) with
      | some y =>
        let g := s * (sideScore G V B k s y).toNat
        .shortRule2 (toV1 (insert y A)) g (ShortStack.enqueue G V {y} pending)
      | none =>
        -- Rule 3: exchange center `x ∈ A` of degree `k` for two nonadjacent private degree-`(k-1)` neighbors
        match ShortStack.inspect G V A k pending with
        | (some (x, y, z), rest, checks) =>
          .shortRule3 (toV1 (insert y (insert z (A.erase x)))) checks
            (ShortStack.enqueue G V {x,y,z} rest)
        | (none, _, checks) =>
          .stopShort shortIsV1 checks

/-- State carried across cut-search rounds for exact Lemma 2.8 accounting. -/
structure SearchState (N : ℕ) where
  bins : CutBuckets.Pair N
  lows : CutBuckets.Pair N
  pending : List (Fin N)
  V₁ : Finset (Fin N)
  rounds : ℕ
  shortRounds : ℕ
  fullMoves : ℕ
  fullShifts : ℕ
  shortShifts : ℕ
  pairChecks : ℕ
  gain : ℕ
  doneIntervals : ℕ
  doneShortMoves : ℕ
  donePosMoves : ℕ
  inShort : Bool
  shortIsV1 : Bool
  curStartCard : ℕ
  curI : ℕ
  curR : ℕ
  curE : ℕ
  curP : ℕ

/-- Final result returned by `runCutSearch`. -/
structure CutSearchOut (N : ℕ) where
  isFull : Bool
  V₁ : Finset (Fin N)
  T : Finset (Fin N)
  excSide : Bool
  shortIsV1 : Bool
  rounds : ℕ
  shortRounds : ℕ
  moves : ℕ
  fullShifts : ℕ
  shifts : ℕ
  pairChecks : ℕ
  gain : ℕ

/-- Close an active short interval upon reaching a full round. -/
def closeShortInterval (st : SearchState N) : SearchState N :=
  if st.inShort then
    { st with
      doneIntervals := st.doneIntervals + 1
      doneShortMoves := st.doneShortMoves + (st.curI + st.curR + st.curE)
      donePosMoves := st.donePosMoves + st.curP
      pending := []
      inShort := false
      curStartCard := 0
      curI := 0
      curR := 0
      curE := 0
      curP := 0 }
  else st

/-- Fuel-bounded cut search loop (`fuel = 16 * (k * s)²`). -/
def cutSearchLoop (V : Finset (Fin N)) (k s : ℕ) :
    ℕ → SearchState N → CutSearchOut N
  | 0, st =>
    { isFull := false, V₁ := st.V₁, T := ∅, excSide := true, shortIsV1 := true
      rounds := st.rounds, shortRounds := st.shortRounds, moves := st.rounds
      fullShifts := st.fullShifts, shifts := st.fullShifts + st.shortShifts
      pairChecks := st.pairChecks, gain := st.gain }
  | fuel + 1, st =>
    match cutStep G V st.V₁ k s st.pending st.bins st.lows with
    | .fullSingle V₁' g enteredShort =>
      let st0 := closeShortInterval st
      let st1 : SearchState N :=
        { st0 with
          bins := CutBuckets.advance G V st.V₁ V₁' st.bins
          lows := CutBuckets.advanceLow G V st.V₁ V₁' k st.lows
          V₁ := V₁'
          rounds := st0.rounds + 1
          fullMoves := st0.fullMoves + 1
          fullShifts := st0.fullShifts + 1
          gain := st0.gain + g
          pending := ShortStack.start V enteredShort
          inShort := enteredShort
          shortIsV1 := decide (V₁'.card < s)
          curStartCard := if enteredShort then s - 1 else 0
          curI := 0, curR := 0, curE := 0, curP := 0 }
      cutSearchLoop V k s fuel st1
    | .fullBatch V₁' u =>
      let st0 := closeShortInterval st
      let st1 : SearchState N :=
        { st0 with
          bins := CutBuckets.advance G V st.V₁ V₁' st.bins
          lows := CutBuckets.advanceLow G V st.V₁ V₁' k st.lows
          V₁ := V₁'
          rounds := st0.rounds + 1
          fullMoves := st0.fullMoves + 1
          fullShifts := st0.fullShifts + u
          gain := st0.gain + u }
      cutSearchLoop V k s fuel st1
    | .shortRule1 V₁' g _ pending =>
      let dp := if 0 < g then 1 else 0
      let st1 : SearchState N :=
        { st with
          pending := pending
          bins := CutBuckets.advance G V st.V₁ V₁' st.bins
          lows := CutBuckets.advanceLow G V st.V₁ V₁' k st.lows
          V₁ := V₁'
          rounds := st.rounds + 1
          shortRounds := st.shortRounds + 1
          shortShifts := st.shortShifts + 1
          gain := st.gain + g
          curR := st.curR + 1
          curP := st.curP + dp }
      cutSearchLoop V k s fuel st1
    | .shortRule2 V₁' g pending =>
      let st1 : SearchState N :=
        { st with
          pending := pending
          bins := CutBuckets.advance G V st.V₁ V₁' st.bins
          lows := CutBuckets.advanceLow G V st.V₁ V₁' k st.lows
          V₁ := V₁'
          rounds := st.rounds + 1
          shortRounds := st.shortRounds + 1
          shortShifts := st.shortShifts + 1
          gain := st.gain + g
          curI := st.curI + 1
          curP := st.curP + 1 }
      cutSearchLoop V k s fuel st1
    | .shortRule3 V₁' checks pending =>
      let st1 : SearchState N :=
        { st with
          pending := pending
          bins := CutBuckets.advance G V st.V₁ V₁' st.bins
          lows := CutBuckets.advanceLow G V st.V₁ V₁' k st.lows
          V₁ := V₁'
          rounds := st.rounds + 1
          shortRounds := st.shortRounds + 1
          shortShifts := st.shortShifts + 3
          pairChecks := st.pairChecks + checks
          curE := st.curE + 1 }
      cutSearchLoop V k s fuel st1
    | .stopFull T excSide =>
      { isFull := true, V₁ := st.V₁, T := T, excSide := excSide, shortIsV1 := false
        rounds := st.rounds + 1
        shortRounds := st.shortRounds
        moves := st.rounds
        fullShifts := st.fullShifts
        shifts := st.fullShifts + st.shortShifts
        pairChecks := st.pairChecks
        gain := st.gain }
    | .stopShort shortIsV1 checks =>
      { isFull := false, V₁ := st.V₁, T := ∅, excSide := true, shortIsV1 := shortIsV1
        rounds := st.rounds + 1
        shortRounds := st.shortRounds + 1
        moves := st.rounds
        fullShifts := st.fullShifts
        shifts := st.fullShifts + st.shortShifts
        pairChecks := st.pairChecks + checks
        gain := st.gain }

/-- Top-level deterministic cut search (`Sections 2.2–2.5`). -/
def runCutSearch (V : Finset (Fin N)) (k s : ℕ) : CutSearchOut N :=
  let V₁0 := initSeed G V k s
  let initInShort := decide (V₁0.card < s)
  let st0 : SearchState N :=
    { V₁ := V₁0
      bins := CutBuckets.pair G V V₁0
      lows := CutBuckets.lows G V V₁0 k
      rounds := 0, shortRounds := 0, fullMoves := 0, fullShifts := 0
      shortShifts := 0, pairChecks := 0, gain := 0
      doneIntervals := 0, doneShortMoves := 0, donePosMoves := 0
      pending := ShortStack.start V initInShort
      inShort := initInShort, shortIsV1 := true
      curStartCard := if initInShort then V₁0.card else 0
      curI := 0, curR := 0, curE := 0, curP := 0 }
  cutSearchLoop G V k s (16 * (k * s) ^ 2) st0

/-- Prefix invariant of **Lemma 2.8 (`lem:rounds`)** maintained by `cutSearchLoop`. -/
structure SearchInv (V : Finset (Fin N)) (k s : ℕ) (Φ₀ : ℤ) (st : SearchState N) : Prop where
  buckets : st.bins = CutBuckets.pair G V st.V₁
  lowBuckets : st.lows = CutBuckets.lows G V st.V₁ k
  stack : ShortStack.Account G V (if st.shortIsV1 then st.V₁ else V \ st.V₁)
    k s st.doneIntervals st.shortRounds st.pairChecks st.inShort st.pending
  sub : st.V₁ ⊆ V
  ne1 : 1 ≤ st.V₁.card
  ne0 : 1 ≤ (V \ st.V₁).card
  phi_eq : cutPhi G V st.V₁ s = Φ₀ + (st.gain : ℤ)
  rounds_eq : st.rounds = st.fullMoves + st.shortRounds
  full_le_shifts : st.fullMoves ≤ st.fullShifts
  fullShifts_le : st.fullShifts ≤ st.gain
  shortShifts_ge : st.shortRounds ≤ st.shortShifts
  shortShifts_le : st.shortShifts ≤ 3 * st.shortRounds
  pairChecks_le : st.pairChecks ≤ st.shortRounds * (s * k ^ 2)
  shortRounds_eq : st.shortRounds = st.doneShortMoves + (st.curI + st.curR + st.curE)
  done_bound : st.doneShortMoves ≤ 2 * s * st.doneIntervals + 3 * st.donePosMoves
  intervals_le : st.doneIntervals + (if st.inShort then 1 else 0) ≤ 1 + st.gain / s
  posMoves_le : st.donePosMoves + st.curP ≤ st.gain / s
  shortRounds_cap : st.shortRounds ≤ 2 * s * (1 + s) + 3 * (s + 1)
  inShort_iff : st.inShort = false →
    s ≤ st.V₁.card ∧ s ≤ (V \ st.V₁).card ∧ st.curI = 0 ∧ st.curR = 0 ∧ st.curE = 0 ∧ st.curP = 0
  inShort_props : st.inShort = true →
    let A := if st.shortIsV1 then st.V₁ else V \ st.V₁
    1 ≤ A.card ∧ A.card ≤ s ∧ st.curStartCard ≤ s ∧
    A.card + st.curR = st.curStartCard + st.curI + st.curE ∧
    2 * st.curE ≤ degKm1Count G V A k + st.curP ∧
    st.curI ≤ st.curP

/-- Stopping guarantee for `CutSearchOut`. -/
def CutSearchPost (V : Finset (Fin N)) (k s : ℕ) (out : CutSearchOut N) : Prop :=
  let V₀ := V \ out.V₁
  out.V₁ ⊆ V ∧ 1 ≤ out.V₁.card ∧ 1 ≤ V₀.card ∧
  out.rounds ≤ 16 * (k * s) ^ 2 ∧
  out.rounds ≤ out.fullShifts + out.shortRounds + 1 ∧
  out.shortRounds ≤ 12 * s ^ 2 ∧
  out.moves ≤ out.rounds ∧
  out.moves ≤ out.shifts ∧
  out.shifts ≤ out.fullShifts + 3 * out.shortRounds ∧
  out.fullShifts ≤ out.gain ∧
  out.pairChecks ≤ out.shortRounds * (s * k ^ 2) ∧
  out.pairChecks ≤ V.card * (s + 1) + 6 * k * out.shortRounds ∧
  (if out.isFull then
    s ≤ V₀.card ∧ s ≤ out.V₁.card ∧
    out.gain ≤ s * crossEdges G V₀ out.V₁ + s ^ 2 ∧
    out.T ⊆ V ∧ IsIndep G out.T ∧
    (∀ x ∈ out.T, degIn G V x < k ∧
      degIn G V₀ x ≤ V₀.card / s ∧ degIn G out.V₁ x ≤ out.V₁.card / s) ∧
    (out.T ∩ V₀).card ≤ V₀.card % s ∧ (out.T ∩ out.V₁).card ≤ out.V₁.card % s ∧
    HasStrictOreOn G (V₀ \ out.T) (V₀.card / s) ∧
    HasStrictOreOn G (out.V₁ \ out.T) (out.V₁.card / s) ∧
    (∀ x ∈ V₀ \ out.T, degIn G V x < k → degIn G (V₀ \ out.T) x + 1 ≤ V₀.card / s) ∧
    (∀ x ∈ out.V₁ \ out.T, degIn G V x < k → degIn G (out.V₁ \ out.T) x + 1 ≤ out.V₁.card / s) ∧
    (∀ x ∈ V₀, sideScore G V V₀ k s x ≤ 1) ∧
    (∀ y ∈ out.V₁, sideScore G V out.V₁ k s y ≤ 1) ∧
    (∀ x ∈ V₀, ∀ y ∈ out.V₁, G.Adj x y →
      sideScore G V V₀ k s x + sideScore G V out.V₁ k s y ≤ 1) ∧
    (V₀.card % s = 0 ∧ out.V₁.card % s = 0 → out.T = ∅)
  else
    let A := if out.shortIsV1 then out.V₁ else V₀
    let B := V \ A
    1 ≤ A.card ∧ A.card < s ∧
    out.gain ≤ s ^ 2 ∧
    IsIndep G A ∧
    (∀ x ∈ A, k - 1 ≤ degIn G V x) ∧
    (∀ y ∈ B, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2) ∧
    (∀ x ∈ A, degIn G V x = k →
      ∀ y ∈ B, ∀ z ∈ B, y ≠ z →
      degIn G V y = k - 1 → degIn G V z = k - 1 →
      nbrsIn G A y = {x} → nbrsIn G A z = {x} → G.Adj y z))

/-- Prefix round bound from `SearchInv` (eq. `eq:roundbound`):
`st.rounds + 1 ≤ 16 * (k * s)²` strictly, so `cutSearchLoop` never exhausts fuel! -/
lemma SearchInv.rounds_lt_cap {V : Finset (Fin N)} {k s : ℕ} {Φ₀ : ℤ} {st : SearchState N}
    (hk : 2 ≤ k) (hs : 2 ≤ s) (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hPhi0_lb : -((k * s : ℤ) ^ 2) ≤ Φ₀)
    (hinv : SearchInv G V k s Φ₀ st) :
    st.rounds + 1 ≤ 16 * (k * s) ^ 2 := by
  set p := k * s
  have hbounds := cutPhi_bounds G hk hs hVcard hOre hinv.sub
  have hgain_le : st.gain ≤ 2 * p ^ 2 := by
    have h1 := hinv.phi_eq
    have h2 := hbounds.2
    have h3 : (st.gain : ℤ) ≤ 2 * (p : ℤ) ^ 2 := by
      have hpz : (p : ℤ) = (k : ℤ) * (s : ℤ) := by unfold p; push_cast; rfl
      rw [hpz]; linarith
    exact_mod_cast h3
  have hcur_bound : st.curI + st.curR + st.curE ≤
      2 * s * (if st.inShort then 1 else 0) + 3 * st.curP := by
    cases hin : st.inShort
    · obtain ⟨_, _, hi, hr, he, hp⟩ := hinv.inShort_iff hin
      simp [hi, hr, he, hp]
    · obtain ⟨hA1, hAs, hsc, hsz, h2e, hip⟩ := hinv.inShort_props hin
      have hd_le : degKm1Count G V (if st.shortIsV1 then st.V₁ else V \ st.V₁) k ≤ s :=
        le_trans (degKm1Count_le_card G V _ k) hAs
      simp only [↓reduceIte, mul_one]
      omega
  have hshort_le : st.shortRounds ≤ 2 * s * (1 + st.gain / s) + 3 * (st.gain / s) := by
    have h1 := hinv.shortRounds_eq
    have h2 := hinv.done_bound
    have h3 := hinv.intervals_le
    have h4 := hinv.posMoves_le
    have hmul : 2 * s * (st.doneIntervals + (if st.inShort then 1 else 0)) ≤
        2 * s * (1 + st.gain / s) := Nat.mul_le_mul_left (2 * s) h3
    have hdist : 2 * s * (st.doneIntervals + (if st.inShort then 1 else 0)) =
        2 * s * st.doneIntervals + 2 * s * (if st.inShort then 1 else 0) :=
      Nat.mul_add (2 * s) _ _
    omega
  have hs_div : s * (st.gain / s) ≤ st.gain := Nat.mul_div_le st.gain s
  have hdiv_le : st.gain / s ≤ st.gain := Nat.div_le_self st.gain s
  have h2s_le_p : 2 * s ≤ p := Nat.mul_le_mul_right s hk
  have hp_ge4 : 4 ≤ p := by nlinarith
  have hfull_le : st.fullMoves ≤ st.gain := le_trans hinv.full_le_shifts hinv.fullShifts_le
  have hrounds_le : st.rounds ≤ st.gain + 2 * s + 2 * (s * (st.gain / s)) + 3 * (st.gain / s) := by
    have h1 := hinv.rounds_eq
    have h2 : 2 * s * (1 + st.gain / s) = 2 * s + 2 * (s * (st.gain / s)) := by ring
    omega
  have hfinal : st.rounds + 1 ≤ 1 + p + 6 * st.gain := by omega
  have h16 : 1 + p + 6 * (2 * p ^ 2) ≤ 16 * p ^ 2 := by nlinarith
  omega

/-- Closing a short interval preserves `SearchInv` (when both sides are now full). -/
lemma closeShortInterval_inv {V : Finset (Fin N)} {k s : ℕ} {Φ₀ : ℤ} {st : SearchState N}
    (hinv : SearchInv G V k s Φ₀ st)
    (hfull0 : s ≤ (V \ st.V₁).card) (hfull1 : s ≤ st.V₁.card) :
    SearchInv G V k s Φ₀ (closeShortInterval st) ∧ (closeShortInterval st).inShort = false := by
  unfold closeShortInterval
  cases hin : st.inShort
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hinv, hin⟩
  · simp only [↓reduceIte]
    obtain ⟨hA1, hAs, hsc, hsz, h2e, hip⟩ := hinv.inShort_props hin
    have hd_le : degKm1Count G V (if st.shortIsV1 then st.V₁ else V \ st.V₁) k ≤ s :=
      le_trans (degKm1Count_le_card G V _ k) hAs
    have hcur_le : st.curI + st.curR + st.curE ≤ 2 * s + 3 * st.curP := by omega
    refine ⟨{
      buckets := hinv.buckets
      lowBuckets := hinv.lowBuckets
      stack := hinv.stack.finish hin
      sub := hinv.sub, ne1 := hinv.ne1, ne0 := hinv.ne0, phi_eq := hinv.phi_eq
      rounds_eq := hinv.rounds_eq, full_le_shifts := hinv.full_le_shifts
      fullShifts_le := hinv.fullShifts_le, shortShifts_ge := hinv.shortShifts_ge
      shortShifts_le := hinv.shortShifts_le, pairChecks_le := hinv.pairChecks_le
      shortRounds_eq := by simpa using hinv.shortRounds_eq
      done_bound := by
        dsimp only
        have h1 := hinv.done_bound
        have : 2 * s * (st.doneIntervals + 1) = 2 * s * st.doneIntervals + 2 * s := by ring
        omega
      intervals_le := by
        dsimp only
        have h1 := hinv.intervals_le
        simp only [hin, ↓reduceIte, Bool.false_eq_true, add_zero] at h1 ⊢
        exact h1
      posMoves_le := by simpa using hinv.posMoves_le
      shortRounds_cap := hinv.shortRounds_cap
      inShort_iff := fun _ => ⟨hfull1, hfull0, rfl, rfl, rfl, rfl⟩
      inShort_props := fun h => by cases h }, trivial⟩

/-- Full-side singleton move branch of `cutSearchLoop_spec`. -/
lemma cutSearchStep_fullSingle_spec {V : Finset (Fin N)} {k s : ℕ} {Φ₀ : ℤ} {fuel : ℕ}
    {st : SearchState N} {x : Fin N}
    (hk : 2 ≤ k) (hs : 2 ≤ s) (hVcard : V.card = k * s)
    (hinv : SearchInv G V k s Φ₀ st)
    (hfuel : 16 * (k * s) ^ 2 ≤ fuel + 1 + st.rounds)
    (hfull : s ≤ (V \ st.V₁).card ∧ s ≤ st.V₁.card)
    (hsopt : (CutBuckets.all st.bins k).find? (fun x =>
      if x ∈ st.V₁ then decide (0 < fullSingleGain G V st.V₁ k s x)
      else decide (0 < fullSingleGain G V (V \ st.V₁) k s x)) = some x)
    (ih : ∀ st' : SearchState N, SearchInv G V k s Φ₀ st' →
      16 * (k * s) ^ 2 ≤ fuel + st'.rounds →
      CutSearchPost G V k s (cutSearchLoop G V k s fuel st')) :
    CutSearchPost G V k s (cutSearchLoop G V k s (fuel + 1) st) := by
  set V₀ := V \ st.V₁
  have hV₀_sub : V₀ ⊆ V := Finset.sdiff_subset
  have hV₀_sdiff : V \ V₀ = st.V₁ := Finset.sdiff_sdiff_eq_self hinv.sub
  dsimp only [cutSearchLoop]
  obtain ⟨hinv0, hin0⟩ := closeShortInterval_inv G hinv hfull.1 hfull.2
  set st0 := closeShortInterval st
  have hst0_V1 : st0.V₁ = st.V₁ := by unfold st0 closeShortInterval; split_ifs <;> rfl
  have hxV : x ∈ V := CutBuckets.all_mem G hinv.buckets hinv.sub (List.mem_of_find?_eq_some hsopt)
  have hpred := List.find?_some hsopt
  by_cases hx1 : x ∈ st.V₁
  · have hpos : 0 < fullSingleGain G V st.V₁ k s x := by simpa [hx1] using hpred
    have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows =
        .fullSingle (st.V₁.erase x) (fullSingleGain G V st.V₁ k s x).toNat
          (decide (st.V₁.card = s)) := by
      unfold cutStep
      simp only [V₀, hfull, and_self, ↓reduceIte, hsopt, hx1]
    rw [hstep_eq]
    set g := (fullSingleGain G V st.V₁ k s x).toNat
    set ent := decide (st.V₁.card = s)
    set V₁' := st.V₁.erase x
    have hV₁'_sub : V₁' ⊆ V := Subset.trans (Finset.erase_subset x st.V₁) hinv.sub
    have hV₁'_card : V₁'.card = st.V₁.card - 1 := Finset.card_erase_of_mem hx1
    have hV₀'_card : (V \ V₁').card = V₀.card + 1 := by
      have h1 : V \ V₁' = insert x V₀ := by
        ext z; simp only [V₁', V₀, mem_sdiff, mem_erase, mem_insert]
        constructor
        · rintro ⟨hzV, hnot⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr ⟨hzV, fun hz1 => hnot ⟨hzx, hz1⟩⟩
        · rintro (rfl | ⟨hzV, hz1⟩)
          · exact ⟨hxV, fun h => h.1 rfl⟩
          · exact ⟨hzV, fun h => hz1 h.2⟩
      rw [h1, Finset.card_insert_of_notMem (by simp [V₀, hx1])]
    have hgain_eq : cutPhi G V V₁' s - cutPhi G V st.V₁ s = (g : ℤ) := by
      have hsg := singleton_full_gain G hk hs hVcard hinv.sub hfull.1 hfull.2 hx1
      have hg_cast : (g : ℤ) = fullSingleGain G V st.V₁ k s x :=
        Int.toNat_of_nonneg (le_of_lt hpos)
      rw [hg_cast]; exact hsg
    have hg_pos : 1 ≤ g := by omega
    have hg_ent : ent = true → s ≤ g := by
      intro hent
      have hcard_s : st.V₁.card = s := of_decide_eq_true hent
      have hmod0 : st.V₁.card % s = 0 := by rw [hcard_s, Nat.mod_self]
      have hfg : fullSingleGain G V st.V₁ k s x = (s : ℤ) * sideScore G V st.V₁ k s x := by
        unfold fullSingleGain; rw [hmod0]; simp [hcard_s]
      have hsc_pos : 1 ≤ sideScore G V st.V₁ k s x := by rw [hfg] at hpos; nlinarith
      have : (s : ℤ) ≤ fullSingleGain G V st.V₁ k s x := by rw [hfg]; nlinarith
      omega
    apply ih
    · refine {
        buckets := CutBuckets.advance_eq G hinv.sub hV₁'_sub hinv.buckets
        lowBuckets := CutBuckets.advanceLow_eq G hinv.sub hV₁'_sub hinv.lowBuckets
        stack := ShortStack.beginInterval ent hinv0.stack.total (hinv0.stack.idle hin0)
        sub := hV₁'_sub, ne1 := by dsimp only; omega, ne0 := by dsimp only; omega
        phi_eq := by dsimp only; have := hinv0.phi_eq; rw [hst0_V1] at this; push_cast; linarith
        rounds_eq := by dsimp only; simp [hinv0.rounds_eq]; omega
        full_le_shifts := by dsimp only; have := hinv0.full_le_shifts; omega
        fullShifts_le := by dsimp only; have := hinv0.fullShifts_le; omega
        shortShifts_ge := hinv0.shortShifts_ge
        shortShifts_le := hinv0.shortShifts_le
        pairChecks_le := hinv0.pairChecks_le
        shortRounds_eq := by
          dsimp only
          have h1 := hinv0.shortRounds_eq
          have ⟨_, _, hi, hr, he, _⟩ := hinv0.inShort_iff hin0
          simp [h1, hi, hr, he]
        done_bound := hinv0.done_bound
        intervals_le := by
          dsimp only
          have h1 := hinv0.intervals_le
          simp only [hin0, Bool.false_eq_true, ↓reduceIte, add_zero] at h1
          cases hent : ent
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact le_trans h1 (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) 1)
          · simp only [↓reduceIte]
            have hsg := hg_ent hent
            have hdiv_step : st0.gain / s + 1 ≤ (st0.gain + g) / s := by
              calc st0.gain / s + 1 = (st0.gain + s) / s := by
                    rw [Nat.add_div_right _ (by omega)]
                _ ≤ (st0.gain + g) / s := Nat.div_le_div_right (by omega)
            omega
        posMoves_le := by
          dsimp only
          have h1 := hinv0.posMoves_le
          have ⟨_, _, _, _, _, hp⟩ := hinv0.inShort_iff hin0
          simp only [hp, add_zero] at h1 ⊢
          exact le_trans h1 (Nat.div_le_div_right (by omega))
        shortRounds_cap := hinv0.shortRounds_cap
        inShort_iff := fun hnot => by
          dsimp only at hnot ⊢
          have hne : st.V₁.card ≠ s := by intro heq; simp [ent, heq] at hnot
          exact ⟨by omega, by omega, rfl, rfl, rfl, rfl⟩
        inShort_props := fun hent => by
          dsimp only at hent ⊢
          have hcard_s : st.V₁.card = s := of_decide_eq_true hent
          have hV1'_lt : V₁'.card < s := by omega
          simp only [decide_eq_true hV1'_lt, ↓reduceIte, hent]
          exact ⟨by omega, by omega, by omega, by omega, by omega, le_rfl⟩ }
    · have hr0 : st0.rounds = st.rounds := (by unfold st0 closeShortInterval; split_ifs <;> rfl); dsimp only; omega
  · have hx0 : x ∈ V₀ := Finset.mem_sdiff.mpr ⟨hxV, hx1⟩
    have hpos : 0 < fullSingleGain G V V₀ k s x := by simpa [hx1] using hpred
    have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows =
        .fullSingle (insert x st.V₁) (fullSingleGain G V V₀ k s x).toNat
          (decide (V₀.card = s)) := by
      unfold cutStep
      simp only [V₀, hfull, and_self, ↓reduceIte, hsopt, hx1]
    rw [hstep_eq]
    set g := (fullSingleGain G V V₀ k s x).toNat
    set ent := decide (V₀.card = s)
    set V₁' := insert x st.V₁
    have hV₁'_sub : V₁' ⊆ V := Finset.insert_subset hxV hinv.sub
    have hV₁'_card : V₁'.card = st.V₁.card + 1 := Finset.card_insert_of_notMem hx1
    have hV₀'_eq : V \ V₁' = V₀.erase x := by
      ext z; simp only [V₁', V₀, mem_sdiff, mem_insert, mem_erase]; tauto
    have hV₀'_card : (V \ V₁').card = V₀.card - 1 := by
      rw [hV₀'_eq, Finset.card_erase_of_mem hx0]
    have hgain_eq : cutPhi G V V₁' s - cutPhi G V st.V₁ s = (g : ℤ) := by
      have hsg := singleton_full_gain G hk hs hVcard hV₀_sub
        (by rw [hV₀_sdiff]; exact hfull.2) hfull.1 hx0
      rw [cutPhi_sdiff G hinv.sub s, ← hV₀'_eq, cutPhi_sdiff G hV₁'_sub s] at hsg
      have hg_cast : (g : ℤ) = fullSingleGain G V V₀ k s x :=
        Int.toNat_of_nonneg (le_of_lt hpos)
      rw [hg_cast]; exact hsg
    have hg_pos : 1 ≤ g := by omega
    have hg_ent : ent = true → s ≤ g := by
      intro hent
      have hcard_s : V₀.card = s := of_decide_eq_true hent
      have hmod0 : V₀.card % s = 0 := by rw [hcard_s, Nat.mod_self]
      have hfg : fullSingleGain G V V₀ k s x = (s : ℤ) * sideScore G V V₀ k s x := by
        unfold fullSingleGain; rw [hmod0]; simp [hcard_s]
      have hsc_pos : 1 ≤ sideScore G V V₀ k s x := by rw [hfg] at hpos; nlinarith
      have : (s : ℤ) ≤ fullSingleGain G V V₀ k s x := by rw [hfg]; nlinarith
      omega
    apply ih
    · refine {
        buckets := CutBuckets.advance_eq G hinv.sub hV₁'_sub hinv.buckets
        lowBuckets := CutBuckets.advanceLow_eq G hinv.sub hV₁'_sub hinv.lowBuckets
        stack := ShortStack.beginInterval ent hinv0.stack.total (hinv0.stack.idle hin0)
        sub := hV₁'_sub, ne1 := by dsimp only; omega, ne0 := by dsimp only; omega
        phi_eq := by dsimp only; have := hinv0.phi_eq; rw [hst0_V1] at this; push_cast; linarith
        rounds_eq := by dsimp only; simp [hinv0.rounds_eq]; omega
        full_le_shifts := by dsimp only; have := hinv0.full_le_shifts; omega
        fullShifts_le := by dsimp only; have := hinv0.fullShifts_le; omega
        shortShifts_ge := hinv0.shortShifts_ge
        shortShifts_le := hinv0.shortShifts_le
        pairChecks_le := hinv0.pairChecks_le
        shortRounds_eq := by
          dsimp only
          have h1 := hinv0.shortRounds_eq
          have ⟨_, _, hi, hr, he, _⟩ := hinv0.inShort_iff hin0
          simp [h1, hi, hr, he]
        done_bound := hinv0.done_bound
        intervals_le := by
          dsimp only
          have h1 := hinv0.intervals_le
          simp only [hin0, Bool.false_eq_true, ↓reduceIte, add_zero] at h1
          cases hent : ent
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact le_trans h1 (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) 1)
          · simp only [↓reduceIte]
            have hsg := hg_ent hent
            have hdiv_step : st0.gain / s + 1 ≤ (st0.gain + g) / s := by
              calc st0.gain / s + 1 = (st0.gain + s) / s := by
                    rw [Nat.add_div_right _ (by omega)]
                _ ≤ (st0.gain + g) / s := Nat.div_le_div_right (by omega)
            omega
        posMoves_le := by
          dsimp only
          have h1 := hinv0.posMoves_le
          have ⟨_, _, _, _, _, hp⟩ := hinv0.inShort_iff hin0
          simp only [hp, add_zero] at h1 ⊢
          exact le_trans h1 (Nat.div_le_div_right (by omega))
        shortRounds_cap := hinv0.shortRounds_cap
        inShort_iff := fun hnot => by
          dsimp only at hnot ⊢
          have hne : V₀.card ≠ s := by intro heq; simp [ent, heq] at hnot
          exact ⟨by omega, by omega, rfl, rfl, rfl, rfl⟩
        inShort_props := fun hent => by
          dsimp only at hent ⊢
          have hcard_s : V₀.card = s := of_decide_eq_true hent
          have hV1'_ge : ¬ V₁'.card < s := by omega
          simp only [decide_eq_false hV1'_ge, Bool.false_eq_true, ↓reduceIte, hent]
          exact ⟨by omega, by omega, by omega, by omega, by omega, le_rfl⟩ }
    · have hr0 : st0.rounds = st.rounds := (by unfold st0 closeShortInterval; split_ifs <;> rfl); dsimp only; omega

/-- Full-side batch / full-stop branch of `cutSearchLoop_spec`. -/
lemma cutSearchStep_fullNoSingle_spec {V : Finset (Fin N)} {k s : ℕ} {Φ₀ : ℤ} {fuel : ℕ}
    {st : SearchState N}
    (hk : 2 ≤ k) (hs : 2 ≤ s) (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hPhi0_lb : -((k * s : ℤ) ^ 2) ≤ Φ₀)
    (hPhi0_ge : (s : ℤ) - (s : ℤ) ^ 2 ≤ Φ₀)
    (hinv : SearchInv G V k s Φ₀ st)
    (hfuel : 16 * (k * s) ^ 2 ≤ fuel + 1 + st.rounds)
    (hfull : s ≤ (V \ st.V₁).card ∧ s ≤ st.V₁.card)
    (hsopt : (CutBuckets.all st.bins k).find? (fun x =>
      if x ∈ st.V₁ then decide (0 < fullSingleGain G V st.V₁ k s x)
      else decide (0 < fullSingleGain G V (V \ st.V₁) k s x)) = none)
    (ih : ∀ st' : SearchState N, SearchInv G V k s Φ₀ st' →
      16 * (k * s) ^ 2 ≤ fuel + st'.rounds →
      CutSearchPost G V k s (cutSearchLoop G V k s fuel st')) :
    CutSearchPost G V k s (cutSearchLoop G V k s (fuel + 1) st) := by
  set V₀ := V \ st.V₁
  have hV₀_sub : V₀ ⊆ V := Finset.sdiff_subset
  have hV₀_sdiff : V \ V₀ = st.V₁ := Finset.sdiff_sdiff_eq_self hinv.sub
  dsimp only [cutSearchLoop]
  obtain ⟨hinv0, hin0⟩ := closeShortInterval_inv G hinv hfull.1 hfull.2
  set st0 := closeShortInterval st
  have hst0_V1 : st0.V₁ = st.V₁ := by unfold st0 closeShortInterval; split_ifs <;> rfl
  have hno1 : ∀ x ∈ st.V₁, fullSingleGain G V st.V₁ k s x ≤ 0 := by
    intro x hx
    have ht : st.bins.1 = CutBuckets.build G V st.V₁ := congrArg Prod.fst hinv.buckets
    obtain ⟨y,hy,he⟩ := CutBuckets.cover G hOre hinv.sub ht s hx
    have hym := CutBuckets.member G ht hy
    have hnone := List.find?_eq_none.mp hsopt y (List.mem_append.mpr (Or.inl hy))
    simp only [hym, ↓reduceIte, decide_eq_true_eq, not_lt, fullSingleGain, he] at hnone
    exact hnone
  have hno0 : ∀ x ∈ V₀, fullSingleGain G V V₀ k s x ≤ 0 := by
    intro x hx
    have ht : st.bins.2 = CutBuckets.build G V V₀ := congrArg Prod.snd hinv.buckets
    obtain ⟨y,hy,he⟩ := CutBuckets.cover G hOre hV₀_sub ht s hx
    have hym := (mem_sdiff.mp (CutBuckets.member G ht hy)).2
    have hnone := List.find?_eq_none.mp hsopt y (List.mem_append.mpr (Or.inr hy))
    simp only [hym, ↓reduceIte, decide_eq_true_eq, not_lt] at hnone
    change fullSingleGain G V V₀ k s y ≤ 0 at hnone
    unfold fullSingleGain at hnone
    rw [he] at hnone
    exact hnone
  have hhb1 := hbound_of_no_singleton G hs hfull.2 hno1
  have hhb0 := hbound_of_no_singleton G hs hfull.1 hno0
  have hrem_dich : (V₀.card % s = 0 ∧ st.V₁.card % s = 0) ∨
      V₀.card % s + st.V₁.card % s = s := by
    have hsum : V₀.card + st.V₁.card = k * s := by
      rw [Finset.card_sdiff_of_subset hinv.sub, hVcard]
      have : st.V₁.card ≤ k * s := by rw [← hVcard]; exact Finset.card_le_card hinv.sub
      omega
    have hd0 := Nat.div_add_mod V₀.card s
    have hd1 := Nat.div_add_mod st.V₁.card s
    have hm0 := Nat.mod_lt V₀.card (by omega : 0 < s)
    have hm1 := Nat.mod_lt st.V₁.card (by omega : 0 < s)
    by_cases h0 : V₀.card % s + st.V₁.card % s = 0
    · left; omega
    · right
      have hmul : s * (V₀.card / s + st.V₁.card / s) +
          (V₀.card % s + st.V₁.card % s) = s * k := by
        have h1 := Nat.mul_add s (V₀.card / s) (st.V₁.card / s)
        have h2 := mul_comm s k
        omega
      have hle : V₀.card / s + st.V₁.card / s ≤ k :=
        Nat.le_of_mul_le_mul_left (by omega : s * (V₀.card / s + st.V₁.card / s) ≤ s * k) (by omega)
      have hdvd : s ∣ V₀.card % s + st.V₁.card % s := by
        refine ⟨k - (V₀.card / s + st.V₁.card / s), ?_⟩
        have := Nat.mul_sub_left_distrib s k (V₀.card / s + st.V₁.card / s)
        omega
      rcases hdvd with ⟨c, hc⟩
      have hc1 : c = 1 := by
        have hpos : 1 ≤ c := by
          by_contra h
          have hc0 : c = 0 := by omega
          rw [hc0, mul_zero] at hc; omega
        have hlt : c < 2 := by
          by_contra h
          have h2c : 2 * s ≤ s * c := by
            have := Nat.mul_le_mul_left s (by omega : 2 ≤ c); linarith
          omega
        omega
      rw [hc1, mul_one] at hc
      exact hc
  have hgain_full_cap : st.gain ≤ s * crossEdges G V₀ st.V₁ + s ^ 2 := by
    have hphi_le : cutPhi G V st.V₁ s ≤ (s : ℤ) * (crossEdges G V₀ st.V₁ : ℤ) := by
      unfold cutPhi
      have hp_nn : (0 : ℤ) ≤ (V₀.card : ℤ) * (st.V₁.card : ℤ) := by positivity
      have h1_nn : (0 : ℤ) ≤ (max ((s : ℤ) - (V₀.card : ℤ)) 0) ^ 2 := sq_nonneg _
      have h2_nn : (0 : ℤ) ≤ (max ((s : ℤ) - (st.V₁.card : ℤ)) 0) ^ 2 := sq_nonneg _
      linarith
    have h1 := hinv.phi_eq
    have : (st.gain : ℤ) ≤ (s : ℤ) * (crossEdges G V₀ st.V₁ : ℤ) + (s : ℤ) ^ 2 := by linarith
    exact_mod_cast this
  by_cases hr1 : s < 2 * (st.V₁.card % s)
  · have hr0_le : 2 * (V₀.card % s) ≤ s := by rcases hrem_dich with ⟨h0, h1⟩ | hs' <;> omega
    have hh1_le1 := hhb1.2 hr1
    have hh0_le0 := hhb0.1 hr0_le
    set u := 2 * (st.V₁.card % s) - s + 1
    have hbm := CutBuckets.batch_spec G (t := st.bins.1) (l := st.lows.1) hOre hinv.sub
      (congrArg Prod.fst hinv.buckets) (congrArg Prod.fst hinv.lowBuckets) s u
    cases hgb : CutBuckets.batch G st.V₁ k s u st.bins.1 st.lows.1 with
    | mk M U =>
      rw [hgb] at hbm
      dsimp only at hbm
      have hcert : BatchProperties G V st.V₁ k s u M U := hbm
      obtain ⟨hMU, hU_sub, hU_le, hU_ind, _, hU_sc, _⟩ := hbm
      by_cases hUeq : U.card = u
      · have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows = .fullBatch (st.V₁ \ U) u := by
          unfold cutStep
          simp only [V₀, hfull, and_self, ↓reduceIte, hsopt, hr1, u, hgb, hUeq]
        rw [hstep_eq]
        obtain ⟨hfull1', hfull0', hgain_eq⟩ :=
          batch_full_gain G hs hVcard hinv.sub hfull.1 hfull.2 hr1 hU_sub hU_ind hUeq hU_sc
        have hu_pos : 1 ≤ u := by omega
        apply ih
        · refine {
            sub := Subset.trans Finset.sdiff_subset hinv.sub
            ne1 := by dsimp only; omega, ne0 := by dsimp only; omega
            phi_eq := by
              dsimp only
              have := hinv0.phi_eq; rw [hst0_V1] at this
              rw [hUeq] at hgain_eq; push_cast; linarith
            rounds_eq := by dsimp only; simp [hinv0.rounds_eq]; omega
            full_le_shifts := by dsimp only; have := hinv0.full_le_shifts; omega
            fullShifts_le := by dsimp only; have := hinv0.fullShifts_le; omega
            shortShifts_ge := hinv0.shortShifts_ge
            shortShifts_le := hinv0.shortShifts_le
            pairChecks_le := hinv0.pairChecks_le
            buckets := CutBuckets.advance_eq G hinv.sub (Subset.trans sdiff_subset hinv.sub) hinv.buckets
            lowBuckets := CutBuckets.advanceLow_eq G hinv.sub (Subset.trans sdiff_subset hinv.sub) hinv.lowBuckets
            stack := hinv0.stack.stay hin0 _
            shortRounds_eq := hinv0.shortRounds_eq
            done_bound := hinv0.done_bound
            intervals_le := by
              dsimp only
              have h1 := hinv0.intervals_le
              simp only [hin0, Bool.false_eq_true, ↓reduceIte, add_zero] at h1 ⊢
              exact le_trans h1 (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) 1)
            posMoves_le := by
              dsimp only
              have h1 := hinv0.posMoves_le
              exact le_trans h1 (Nat.div_le_div_right (by omega))
            shortRounds_cap := hinv0.shortRounds_cap
            inShort_iff := fun _ =>
              ⟨hfull1', hfull0', (hinv0.inShort_iff hin0).2.2.1,
               (hinv0.inShort_iff hin0).2.2.2.1,
               (hinv0.inShort_iff hin0).2.2.2.2.1,
               (hinv0.inShort_iff hin0).2.2.2.2.2⟩
            inShort_props := fun h => by dsimp only at h; rw [hin0] at h; cases h }
        · have hr0 : st0.rounds = st.rounds := (by unfold st0 closeShortInterval; split_ifs <;> rfl); dsimp only; omega
      · have hUlt : U.card < u := by omega
        have hres := buildReservation_of_batch G hk hs hVcard hOre hinv.sub hfull.2 hfull.1
          hr1 hh1_le1 hcert hUlt
        cases hbr : buildReservation G V st.V₁ k s M with
        | mk T Uch =>
          rw [hbr] at hres
          obtain ⟨hTsub1, hTind, hTcard, hTdeg, hOre1T, hlow1T⟩ := hres
          have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows = .stopFull T true := by
            unfold cutStep
            simp only [V₀, hfull, and_self, ↓reduceIte, hsopt, hr1, u, hgb, hUeq, hbr]
          rw [hstep_eq]
          obtain ⟨hOre0, hlow0⟩ := nonexceptional_side_props G (by omega) hOre hV₀_sub hh0_le0
          have hT_disj0 : Disjoint T V₀ := Disjoint.mono_left hTsub1 Finset.disjoint_sdiff
          have hV0_diffT : V₀ \ T = V₀ := Finset.sdiff_eq_self_of_disjoint hT_disj0.symm
          have hrounds_le := hinv.rounds_lt_cap G hk hs hVcard hOre hPhi0_lb
          have hshort_le : st.shortRounds ≤ 12 * s ^ 2 := by
            have := hinv.shortRounds_cap; nlinarith
          dsimp only [CutSearchPost]
          refine ⟨hinv.sub, hinv.ne1, hinv.ne0, hrounds_le,
                  by have := hinv.rounds_eq; have := hinv.full_le_shifts; omega,
                  hshort_le,
                  by omega, by have := hinv.rounds_eq; have := hinv.full_le_shifts; have := hinv.shortShifts_ge; omega,
                  by have := hinv.shortShifts_le; omega,
                  hinv.fullShifts_le, hinv.pairChecks_le, hinv.stack.total, ?_⟩
          simp only [↓reduceIte]
          refine ⟨hfull.1, hfull.2, hgain_full_cap, Subset.trans hTsub1 hinv.sub, hTind,
                  fun x hx => ⟨(hTdeg x hx).1, (hTdeg x hx).2.2, (hTdeg x hx).2.1⟩,
                  by rw [Finset.disjoint_iff_inter_eq_empty.mp hT_disj0]; simp,
                  by rw [Finset.inter_eq_left.mpr hTsub1]; omega,
                  by rw [hV0_diffT]; exact hOre0, hOre1T,
                  by rw [hV0_diffT]; exact hlow0, hlow1T,
                  fun x hx => le_trans (hh0_le0 x hx) (by omega), hh1_le1,
                  fun x hx y hy _ => by have h0 := hh0_le0 x hx; have h1 := hh1_le1 y hy; change sideScore G V (V \ st.V₁) k s x ≤ 0 at h0; omega,
                  fun ⟨_, h1⟩ => by omega⟩
  · by_cases hr0 : s < 2 * (V₀.card % s)
    · have hr1_le : 2 * (st.V₁.card % s) ≤ s := by omega
      have hh0_le1 := hhb0.2 hr0
      have hh1_le0 := hhb1.1 hr1_le
      set u := 2 * (V₀.card % s) - s + 1
      have hbm := CutBuckets.batch_spec G (t := st.bins.2) (l := st.lows.2) hOre hV₀_sub
        (congrArg Prod.snd hinv.buckets) (congrArg Prod.snd hinv.lowBuckets) s u
      cases hgb : CutBuckets.batch G V₀ k s u st.bins.2 st.lows.2 with
      | mk M U =>
        rw [hgb] at hbm
        dsimp only at hbm
        have hcert : BatchProperties G V V₀ k s u M U := hbm
        obtain ⟨hMU, hU_sub, hU_le, hU_ind, _, hU_sc, _⟩ := hbm
        by_cases hUeq : U.card = u
        · have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows = .fullBatch (st.V₁ ∪ U) u := by
            unfold cutStep
            simp only [V₀, hfull, and_self, ↓reduceIte, hsopt, hr1, hr0, u, hgb, hUeq]
          rw [hstep_eq]
          obtain ⟨hfull0', hfull1', hgain_eq⟩ :=
            batch_full_gain G hs hVcard hV₀_sub
              (by rw [hV₀_sdiff]; exact hfull.2) hfull.1 hr0 hU_sub hU_ind hUeq hU_sc
          have hV1'_sub : st.V₁ ∪ U ⊆ V := Finset.union_subset hinv.sub (Subset.trans hU_sub hV₀_sub)
          have hV0'_eq : V \ (st.V₁ ∪ U) = V₀ \ U := by
            ext z; simp only [V₀, mem_sdiff, mem_union]
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩,
                   fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
          have hV1'_eq : V \ (V₀ \ U) = st.V₁ ∪ U := by
            rw [← hV0'_eq, Finset.sdiff_sdiff_eq_self hV1'_sub]
          rw [hV1'_eq] at hfull1'
          rw [cutPhi_sdiff G hinv.sub s, ← hV0'_eq, cutPhi_sdiff G hV1'_sub s, hUeq] at hgain_eq
          have hu_pos : 1 ≤ u := by omega
          apply ih
          · refine {
              sub := hV1'_sub, ne1 := by dsimp only; omega, ne0 := by dsimp only; rw [hV0'_eq]; omega
              phi_eq := by dsimp only; have := hinv0.phi_eq; rw [hst0_V1] at this; push_cast; linarith
              rounds_eq := by dsimp only; simp [hinv0.rounds_eq]; omega
              full_le_shifts := by dsimp only; have := hinv0.full_le_shifts; omega
              fullShifts_le := by dsimp only; have := hinv0.fullShifts_le; omega
              shortShifts_ge := hinv0.shortShifts_ge
              shortShifts_le := hinv0.shortShifts_le
              pairChecks_le := hinv0.pairChecks_le
              buckets := CutBuckets.advance_eq G hinv.sub hV1'_sub hinv.buckets
              lowBuckets := CutBuckets.advanceLow_eq G hinv.sub hV1'_sub hinv.lowBuckets
              stack := hinv0.stack.stay hin0 _
              shortRounds_eq := hinv0.shortRounds_eq
              done_bound := hinv0.done_bound
              intervals_le := by
                dsimp only
                have h1 := hinv0.intervals_le
                simp only [hin0, Bool.false_eq_true, ↓reduceIte, add_zero] at h1 ⊢
                exact le_trans h1 (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) 1)
              posMoves_le := by
                dsimp only
                have h1 := hinv0.posMoves_le
                exact le_trans h1 (Nat.div_le_div_right (by omega))
              shortRounds_cap := hinv0.shortRounds_cap
              inShort_iff := fun _ =>
                ⟨hfull1', by rw [hV0'_eq]; exact hfull0', (hinv0.inShort_iff hin0).2.2.1,
                 (hinv0.inShort_iff hin0).2.2.2.1,
                 (hinv0.inShort_iff hin0).2.2.2.2.1,
                 (hinv0.inShort_iff hin0).2.2.2.2.2⟩
              inShort_props := fun h => by dsimp only at h; rw [hin0] at h; cases h }
          · have hr0 : st0.rounds = st.rounds := (by unfold st0 closeShortInterval; split_ifs <;> rfl); dsimp only; omega
        · have hUlt : U.card < u := by omega
          have hres := buildReservation_of_batch G hk hs hVcard hOre hV₀_sub hfull.1
            (by rw [hV₀_sdiff]; exact hfull.2) hr0 hh0_le1 hcert hUlt
          cases hbr : buildReservation G V V₀ k s M with
          | mk T Uch =>
            rw [hbr] at hres
            obtain ⟨hTsub0, hTind, hTcard, hTdeg, hOre0T, hlow0T⟩ := hres
            have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows = .stopFull T false := by
              unfold cutStep
              simp only [V₀, hfull, and_self, ↓reduceIte, hsopt, hr1, hr0, u, hgb, hUeq, hbr]
            rw [hstep_eq]
            obtain ⟨hOre1, hlow1⟩ := nonexceptional_side_props G (by omega) hOre hinv.sub hh1_le0
            have hT_disj1 : Disjoint T st.V₁ := Disjoint.mono_left hTsub0 Finset.sdiff_disjoint
            have hV1_diffT : st.V₁ \ T = st.V₁ := Finset.sdiff_eq_self_of_disjoint hT_disj1.symm
            have hrounds_le := hinv.rounds_lt_cap G hk hs hVcard hOre hPhi0_lb
            have hshort_le : st.shortRounds ≤ 12 * s ^ 2 := by
              have := hinv.shortRounds_cap; nlinarith
            dsimp only [CutSearchPost]
            refine ⟨hinv.sub, hinv.ne1, hinv.ne0, hrounds_le,
                    by have := hinv.rounds_eq; have := hinv.full_le_shifts; omega,
                    hshort_le,
                    by omega, by have := hinv.rounds_eq; have := hinv.full_le_shifts; have := hinv.shortShifts_ge; omega,
                    by have := hinv.shortShifts_le; omega,
                    hinv.fullShifts_le, hinv.pairChecks_le, hinv.stack.total, ?_⟩
            simp only [↓reduceIte]
            refine ⟨hfull.1, hfull.2, hgain_full_cap, Subset.trans hTsub0 hV₀_sub, hTind,
                    fun x hx => ⟨(hTdeg x hx).1, (hTdeg x hx).2.1, by
                      have := (hTdeg x hx).2.2; rwa [hV₀_sdiff] at this⟩,
                    by rw [Finset.inter_eq_left.mpr hTsub0]; change T.card ≤ V₀.card % s; have := Nat.mod_lt V₀.card (by omega : 0 < s); omega,
                    by rw [Finset.disjoint_iff_inter_eq_empty.mp hT_disj1]; simp,
                    hOre0T, by rw [hV1_diffT]; exact hOre1,
                    hlow0T, by rw [hV1_diffT]; exact hlow1,
                    hh0_le1, fun y hy => le_trans (hh1_le0 y hy) (by omega),
                    fun x hx y hy _ => by have h0 := hh0_le1 x hx; have h1 := hh1_le0 y hy; change sideScore G V (V \ st.V₁) k s x ≤ 1 at h0; omega,
                    fun ⟨h0, _⟩ => by change V₀.card % s = 0 at h0; omega⟩
    · have hh0_le0 := hhb0.1 (by omega)
      have hh1_le0 := hhb1.1 (by omega)
      have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows = .stopFull ∅ true := by
        unfold cutStep
        simp only [V₀, hfull, and_self, ↓reduceIte, hsopt, hr1, hr0]
      rw [hstep_eq]
      obtain ⟨hOre0, hlow0⟩ := nonexceptional_side_props G (by omega) hOre hV₀_sub hh0_le0
      obtain ⟨hOre1, hlow1⟩ := nonexceptional_side_props G (by omega) hOre hinv.sub hh1_le0
      have hrounds_le := hinv.rounds_lt_cap G hk hs hVcard hOre hPhi0_lb
      have hshort_le : st.shortRounds ≤ 12 * s ^ 2 := by
        have := hinv.shortRounds_cap; nlinarith
      dsimp only [CutSearchPost]
      refine ⟨hinv.sub, hinv.ne1, hinv.ne0, hrounds_le,
              by have := hinv.rounds_eq; have := hinv.full_le_shifts; omega,
              hshort_le,
              by omega, by have := hinv.rounds_eq; have := hinv.full_le_shifts; have := hinv.shortShifts_ge; omega,
              by have := hinv.shortShifts_le; omega,
              hinv.fullShifts_le, hinv.pairChecks_le, hinv.stack.total, ?_⟩
      simp only [↓reduceIte]
      refine ⟨hfull.1, hfull.2, hgain_full_cap, Finset.empty_subset V,
              fun _ h => by simp at h, fun _ h => by simp at h,
              by simp, by simp,
              by rw [Finset.sdiff_empty]; exact hOre0, by rw [Finset.sdiff_empty]; exact hOre1,
              by rw [Finset.sdiff_empty]; exact hlow0, by rw [Finset.sdiff_empty]; exact hlow1,
              fun x hx => le_trans (hh0_le0 x hx) (by omega),
              fun y hy => le_trans (hh1_le0 y hy) (by omega),
              fun x hx y hy _ => by have h0 := hh0_le0 x hx; have h1 := hh1_le0 y hy; change sideScore G V (V \ st.V₁) k s x ≤ 0 at h0; omega,
              fun _ => trivial⟩

/-- Short-side branch of `cutSearchLoop_spec`. -/
lemma cutSearchStep_short_spec {V : Finset (Fin N)} {k s : ℕ} {Φ₀ : ℤ} {fuel : ℕ}
    {st : SearchState N}
    (hk : 2 ≤ k) (hs : 2 ≤ s) (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hPhi0_lb : -((k * s : ℤ) ^ 2) ≤ Φ₀)
    (hPhi0_ge : (s : ℤ) - (s : ℤ) ^ 2 ≤ Φ₀)
    (hcap : ∀ A : Finset (Fin N), A ⊆ V → 1 ≤ A.card → A.card ≤ s →
      cutPhi G V A s - Φ₀ ≤ (s : ℤ) ^ 2)
    (hinv : SearchInv G V k s Φ₀ st)
    (hfuel : 16 * (k * s) ^ 2 ≤ fuel + 1 + st.rounds)
    (hfull : ¬ (s ≤ (V \ st.V₁).card ∧ s ≤ st.V₁.card))
    (ih : ∀ st' : SearchState N, SearchInv G V k s Φ₀ st' →
      16 * (k * s) ^ 2 ≤ fuel + st'.rounds →
      CutSearchPost G V k s (cutSearchLoop G V k s fuel st')) :
    CutSearchPost G V k s (cutSearchLoop G V k s (fuel + 1) st) := by
  set V₀ := V \ st.V₁
  have hV₀_sub : V₀ ⊆ V := Finset.sdiff_subset
  dsimp only [cutSearchLoop]
  have hinShort : st.inShort = true := by
    cases h : st.inShort
    · exfalso
      obtain ⟨h1, h0, _⟩ := hinv.inShort_iff h
      exact hfull ⟨h0, h1⟩
    · rfl
  have hcard_sum : V₀.card + st.V₁.card = k * s := by
    rw [Finset.card_sdiff_of_subset hinv.sub, hVcard]
    have : st.V₁.card ≤ k * s := by rw [← hVcard]; exact Finset.card_le_card hinv.sub
    omega
  have h2s : 2 * s ≤ k * s := Nat.mul_le_mul_right s hk
  have hshort_id : st.shortIsV1 = decide (st.V₁.card < s) := by
    obtain ⟨_, hAs, _⟩ := hinv.inShort_props hinShort
    by_cases h1 : st.V₁.card < s
    · simp only [decide_eq_true h1]
      cases hs1 : st.shortIsV1
      · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hAs
        change V₀.card ≤ s at hAs; omega
      · rfl
    · simp only [decide_eq_false h1]
      have h0lt : V₀.card < s := by omega
      cases hs1 : st.shortIsV1
      · rfl
      · simp only [hs1, ↓reduceIte] at hAs; omega
  set A := if st.V₁.card < s then st.V₁ else V₀
  set B := V \ A
  have hA_eq_inv : (if st.shortIsV1 then st.V₁ else V₀) = A := by
    rw [hshort_id]
    by_cases h1 : st.V₁.card < s
    · simp [A, h1]
    · simp [A, h1]
  have hAV : A ⊆ V := by
    by_cases h1 : st.V₁.card < s
    · simp [A, h1, hinv.sub]
    · simp [A, h1, hV₀_sub]
  have hA1 : 1 ≤ A.card := by
    by_cases h1 : st.V₁.card < s
    · simp [A, h1, hinv.ne1]
    · simp only [A, h1, ↓reduceIte]; exact hinv.ne0
  have hAs : A.card < s := by
    by_cases h1 : st.V₁.card < s
    · simp [A, h1]
    · simp only [A, h1, ↓reduceIte]; omega
  have hPhi_A : cutPhi G V A s = cutPhi G V st.V₁ s := by
    by_cases h1 : st.V₁.card < s
    · simp [A, h1]
    · simp only [A, h1, ↓reduceIte]; exact cutPhi_sdiff G hinv.sub s
  have hgain_le_s2 : st.gain ≤ s ^ 2 := by
    have h1 := hcap A hAV hA1 (le_of_lt hAs)
    rw [hPhi_A, hinv.phi_eq] at h1
    have : (st.gain : ℤ) ≤ (s : ℤ) ^ 2 := by linarith
    exact_mod_cast this
  have hstart_le : st.doneIntervals + 1 ≤ 1 + s := by
    have h1 := hinv.intervals_le
    rw [hinShort] at h1; simp only [↓reduceIte] at h1
    have hdiv : st.gain / s ≤ s := by
      calc st.gain / s ≤ s ^ 2 / s := Nat.div_le_div_right hgain_le_s2
        _ = s := by rw [sq, Nat.mul_div_cancel s (by omega)]
    omega
  have hpos_le_s : st.donePosMoves + st.curP ≤ s := by
    have h1 := hinv.posMoves_le
    have hdiv : st.gain / s ≤ s := by
      calc st.gain / s ≤ s ^ 2 / s := Nat.div_le_div_right hgain_le_s2
        _ = s := by rw [sq, Nat.mul_div_cancel s (by omega)]
    omega
  obtain ⟨_, _, hsc, hsz, h2e, hip⟩ := hinv.inShort_props hinShort
  have hstack := hinv.stack
  rw [hA_eq_inv] at hsz h2e hstack
  let toV1 (A' : Finset (Fin N)) : Finset (Fin N) :=
    if st.V₁.card < s then A' else V \ A'
  have htoV1_props : ∀ A' : Finset (Fin N), A' ⊆ V →
      toV1 A' ⊆ V ∧
      (if st.shortIsV1 then toV1 A' else V \ toV1 A') = A' ∧
      cutPhi G V (toV1 A') s = cutPhi G V A' s := by
    intro A' hA'
    by_cases h1 : st.V₁.card < s
    · have hs1 : st.shortIsV1 = true := by rw [hshort_id, decide_eq_true h1]
      simp [toV1, h1, hs1, hA']
    · have hs1 : st.shortIsV1 = false := by rw [hshort_id, decide_eq_false h1]
      simp only [toV1, h1, hs1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hA', cutPhi_sdiff G hA' s⟩
  have htA : (if st.V₁.card < s then st.bins.1 else st.bins.2) = CutBuckets.build G V A := by
    rw [hinv.buckets]
    by_cases h : st.V₁.card < s <;> simp [CutBuckets.pair, A, V₀, h]
  have htB : (if st.V₁.card < s then st.bins.2 else st.bins.1) = CutBuckets.build G V B := by
    rw [hinv.buckets]
    by_cases h : st.V₁.card < s
    · simp [CutBuckets.pair, A, B, h]
    · simp [CutBuckets.pair, A, B, V₀, h, Finset.sdiff_sdiff_eq_self hinv.sub]
  set r1Opt := if 1 < A.card then
    (CutBuckets.heads (if st.V₁.card < s then st.bins.1 else st.bins.2) k).find? (fun x => decide (2 ≤ sideScore G V A k s x)) else none
  cases hr1 : r1Opt with
  | some x =>
    have hAgt1 : 1 < A.card := by by_contra hle; simp [r1Opt, hle] at hr1
    have hfind1 : (CutBuckets.heads (if st.V₁.card < s then st.bins.1 else st.bins.2) k).find? (fun x => decide (2 ≤ sideScore G V A k s x)) = some x := by
      simpa [r1Opt, hAgt1] using hr1
    have hxA : x ∈ A := CutBuckets.member G htA (List.mem_of_find?_eq_some hfind1)
    have hsc_x : 2 ≤ sideScore G V A k s x := by simpa using List.find?_some hfind1
    have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows =
        .shortRule1 (toV1 (A.erase x)) (s * (sideScore G V A k s x - 2).toNat)
          (decide (degIn G V x = k - 1)) (ShortStack.enqueue G V {x} st.pending) := by
      unfold cutStep
      simp only [V₀, hfull, ↓reduceIte, A, toV1, r1Opt, hr1]
    rw [hstep_eq]
    set g := s * (sideScore G V A k s x - 2).toNat
    set dp := if 0 < g then 1 else 0
    set A' := A.erase x
    have hA'_sub : A' ⊆ V := Subset.trans (Finset.erase_subset x A) hAV
    have hA'_card : A'.card = A.card - 1 := Finset.card_erase_of_mem hxA
    obtain ⟨hV1'_sub, hA'_rec, hPhi'⟩ := htoV1_props A' hA'_sub
    have hgain_eq : cutPhi G V (toV1 A') s - cutPhi G V st.V₁ s = (g : ℤ) := by
      rw [hPhi', ← hPhi_A, short_rule1_gain G hk hVcard hAV hAgt1 hAs hxA]
      have hnn : (0 : ℤ) ≤ sideScore G V A k s x - 2 := by omega
      have hcast : ((sideScore G V A k s x - 2).toNat : ℤ) = sideScore G V A k s x - 2 :=
        Int.toNat_of_nonneg hnn
      unfold g; push_cast; rw [hcast]
    have h2e' : 2 * st.curE ≤ degKm1Count G V A' k + (st.curP + dp) := by
      by_cases hg0 : 0 < g
      · have hdp1 : dp = 1 := by simp [dp, hg0]
        have hdeg := degKm1Count_erase_ge G (V := V) (A := A) (k := k) x
        change degKm1Count G V A k ≤ degKm1Count G V A' k + 1 at hdeg
        omega
      · have hg_eq0 : g = 0 := by omega
        have hsc2 : sideScore G V A k s x = 2 := by
          have : (sideScore G V A k s x - 2).toNat = 0 := by
            have : s * (sideScore G V A k s x - 2).toNat = 0 := hg_eq0
            rcases mul_eq_zero.mp this with h | h <;> omega
          omega
        have hne_km1 : degIn G V x ≠ k - 1 := by
          unfold sideScore at hsc2
          rw [Nat.div_eq_of_lt hAs] at hsc2
          omega
        change 2 * st.curE ≤ degKm1Count G V (A.erase x) k + (st.curP + dp)
        rw [degKm1Count_erase_of_ne G hne_km1]
        omega
    have hcur_bound' : st.curI + (st.curR + 1) + st.curE ≤ 2 * s + 3 * (st.curP + dp) := by
      have hd_le : degKm1Count G V A' k ≤ s := le_trans (degKm1Count_le_card G V A' k) (by omega)
      omega
    have hV0'_card : 1 ≤ (V \ toV1 A').card := by
      have : A'.card + (V \ A').card = k * s := by
        rw [Finset.card_sdiff_of_subset hA'_sub, hVcard]
        have : A'.card ≤ k * s := by omega
        omega
      by_cases h1 : st.V₁.card < s
      · simp only [toV1, h1, ↓reduceIte]; omega
      · simp only [toV1, h1, ↓reduceIte, Finset.sdiff_sdiff_eq_self hA'_sub]; omega
    have hV1'_card : 1 ≤ (toV1 A').card := by
      have : A'.card + (V \ A').card = k * s := by
        rw [Finset.card_sdiff_of_subset hA'_sub, hVcard]
        have : A'.card ≤ k * s := by omega
        omega
      by_cases h1 : st.V₁.card < s
      · simp only [toV1, h1, ↓reduceIte]; omega
      · simp only [toV1, h1, ↓reduceIte]; omega
    apply ih
    · refine {
        buckets := CutBuckets.advance_eq G hinv.sub hV1'_sub hinv.buckets
        lowBuckets := CutBuckets.advanceLow_eq G hinv.sub hV1'_sub hinv.lowBuckets
        stack := by
          dsimp only
          rw [hA'_rec]
          apply hstack.single hinShort (by omega) hOre hstart_le (hAV hxA)
          intro u hu
          simp only [A', mem_union, mem_sdiff, mem_erase, mem_singleton] at hu ⊢
          tauto
        sub := hV1'_sub, ne1 := hV1'_card, ne0 := hV0'_card
        phi_eq := by dsimp only; have := hinv.phi_eq; push_cast; linarith
        rounds_eq := by dsimp only; simp [hinv.rounds_eq]; omega
        full_le_shifts := hinv.full_le_shifts
        fullShifts_le := by dsimp only; exact le_trans hinv.fullShifts_le (by omega)
        shortShifts_ge := by dsimp only; have := hinv.shortShifts_ge; omega
        shortShifts_le := by dsimp only; have := hinv.shortShifts_le; omega
        pairChecks_le := by dsimp only; exact le_trans hinv.pairChecks_le (Nat.mul_le_mul_right _ (by omega))
        shortRounds_eq := by dsimp only; have := hinv.shortRounds_eq; omega
        done_bound := hinv.done_bound
        intervals_le := by
          dsimp only
          exact le_trans hinv.intervals_le
            (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) 1)
        posMoves_le := by
          dsimp only
          have h1 := hinv.posMoves_le
          by_cases hg0 : 0 < g
          · have hdp1 : dp = 1 := by simp [dp, hg0]
            have hsg : s ≤ g := by
              have : 1 ≤ (sideScore G V A k s x - 2).toNat := by
                by_contra h0; have : (sideScore G V A k s x - 2).toNat = 0 := by omega
                simp [g, this] at hg0
              exact Nat.le_mul_of_pos_right s this
            have hdiv_step : st.gain / s + 1 ≤ (st.gain + g) / s := by
              calc st.gain / s + 1 = (st.gain + s) / s := by rw [Nat.add_div_right _ (by omega)]
                _ ≤ (st.gain + g) / s := Nat.div_le_div_right (by omega)
            omega
          · simp only [hg0, ↓reduceIte, add_zero]
            exact le_trans h1 (Nat.div_le_div_right (by omega))
        shortRounds_cap := by
          dsimp only
          have h1 := hinv.shortRounds_eq
          have h2 := hinv.done_bound
          have hdp_le1 : dp ≤ 1 := by unfold dp; split_ifs <;> omega
          have hmul : 2 * s * (st.doneIntervals + 1) ≤ 2 * s * (1 + s) :=
            Nat.mul_le_mul_left (2 * s) hstart_le
          have hdist : 2 * s * (st.doneIntervals + 1) = 2 * s * st.doneIntervals + 2 * s := by ring
          omega
        inShort_iff := fun h => by dsimp only at h; rw [hinShort] at h; cases h
        inShort_props := fun _ => by
          dsimp only
          rw [hA'_rec]
          exact ⟨by omega, by omega, hsc, by omega, h2e', by omega⟩ }
    · dsimp only; omega
  | none =>
    have hno1 : 1 < A.card → ∀ x ∈ A, sideScore G V A k s x < 2 := by
      intro hgt x hx
      have hnone : (CutBuckets.heads (if st.V₁.card < s then st.bins.1 else st.bins.2) k).find? (fun x => decide (2 ≤ sideScore G V A k s x)) = none := by
        simpa [r1Opt, hgt] using hr1
      obtain ⟨u,hu,he⟩ := CutBuckets.cover G hOre hAV htA s hx
      have := List.find?_eq_none.mp hnone u hu
      simpa [he] using this
    cases hr2 : (CutBuckets.heads (if st.V₁.card < s then st.bins.2 else st.bins.1) k).find? (fun y => decide (0 < sideScore G V B k s y)) with
    | some y =>
      have hyB : y ∈ B := CutBuckets.member G htB (List.mem_of_find?_eq_some hr2)
      have hsc_y : 0 < sideScore G V B k s y := by simpa using List.find?_some hr2
      have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows =
          .shortRule2 (toV1 (insert y A)) (s * (sideScore G V B k s y).toNat)
            (ShortStack.enqueue G V {y} st.pending) := by
        unfold cutStep
        simp only [V₀, hfull, ↓reduceIte, A, B, toV1, r1Opt, hr1, hr2]
      rw [hstep_eq]
      set g := s * (sideScore G V B k s y).toNat
      set A' := insert y A
      have hyV : y ∈ V := (Finset.mem_sdiff.mp hyB).1
      have hyA : y ∉ A := (Finset.mem_sdiff.mp hyB).2
      have hA'_sub : A' ⊆ V := Finset.insert_subset hyV hAV
      have hA'_card : A'.card = A.card + 1 := Finset.card_insert_of_notMem hyA
      obtain ⟨hV1'_sub, hA'_rec, hPhi'⟩ := htoV1_props A' hA'_sub
      have hgain_eq : cutPhi G V (toV1 A') s - cutPhi G V st.V₁ s = (g : ℤ) := by
        rw [hPhi', ← hPhi_A, short_rule2_gain G hk hVcard hAV hA1 hAs hyB]
        have hcast : ((sideScore G V B k s y).toNat : ℤ) = sideScore G V B k s y :=
          Int.toNat_of_nonneg (le_of_lt hsc_y)
        unfold g; push_cast; rw [hcast]
      have hsg : s ≤ g := by
        have h1 : 1 ≤ (sideScore G V B k s y).toNat := by omega
        exact Nat.le_mul_of_pos_right s h1
      have h2e' : 2 * st.curE ≤ degKm1Count G V A' k + (st.curP + 1) := by
        have hdeg := degKm1Count_insert_ge G V A k y
        change degKm1Count G V A k ≤ degKm1Count G V A' k at hdeg
        omega
      have hcur_bound' : (st.curI + 1) + st.curR + st.curE ≤ 2 * s + 3 * (st.curP + 1) := by
        have hd_le : degKm1Count G V A' k ≤ s := le_trans (degKm1Count_le_card G V A' k) (by omega)
        omega
      have hV0'_card : 1 ≤ (V \ toV1 A').card := by
        have : A'.card + (V \ A').card = k * s := by
          rw [Finset.card_sdiff_of_subset hA'_sub, hVcard]
          have : A'.card ≤ k * s := by omega
          omega
        by_cases h1 : st.V₁.card < s
        · simp only [toV1, h1, ↓reduceIte]; omega
        · simp only [toV1, h1, ↓reduceIte, Finset.sdiff_sdiff_eq_self hA'_sub]; omega
      have hV1'_card : 1 ≤ (toV1 A').card := by
        have : A'.card + (V \ A').card = k * s := by
          rw [Finset.card_sdiff_of_subset hA'_sub, hVcard]
          have : A'.card ≤ k * s := by omega
          omega
        by_cases h1 : st.V₁.card < s
        · simp only [toV1, h1, ↓reduceIte]; omega
        · simp only [toV1, h1, ↓reduceIte]; omega
      apply ih
      · refine {
          buckets := CutBuckets.advance_eq G hinv.sub hV1'_sub hinv.buckets
          lowBuckets := CutBuckets.advanceLow_eq G hinv.sub hV1'_sub hinv.lowBuckets
          stack := by
            dsimp only
            rw [hA'_rec]
            apply hstack.single hinShort (by omega) hOre hstart_le hyV
            intro u hu
            simp only [A', mem_union, mem_sdiff, mem_insert, mem_singleton] at hu ⊢
            tauto
          sub := hV1'_sub, ne1 := hV1'_card, ne0 := hV0'_card
          phi_eq := by dsimp only; have := hinv.phi_eq; push_cast; linarith
          rounds_eq := by dsimp only; simp [hinv.rounds_eq]; omega
          full_le_shifts := hinv.full_le_shifts
          fullShifts_le := by dsimp only; exact le_trans hinv.fullShifts_le (by omega)
          shortShifts_ge := by dsimp only; have := hinv.shortShifts_ge; omega
          shortShifts_le := by dsimp only; have := hinv.shortShifts_le; omega
          pairChecks_le := by dsimp only; exact le_trans hinv.pairChecks_le (Nat.mul_le_mul_right _ (by omega))
          shortRounds_eq := by dsimp only; have := hinv.shortRounds_eq; omega
          done_bound := hinv.done_bound
          intervals_le := by
            dsimp only
            exact le_trans hinv.intervals_le
              (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) 1)
          posMoves_le := by
            dsimp only
            have h1 := hinv.posMoves_le
            have hdiv_step : st.gain / s + 1 ≤ (st.gain + g) / s := by
              calc st.gain / s + 1 = (st.gain + s) / s := by rw [Nat.add_div_right _ (by omega)]
                _ ≤ (st.gain + g) / s := Nat.div_le_div_right (by omega)
            omega
          shortRounds_cap := by
            dsimp only
            have h1 := hinv.shortRounds_eq
            have h2 := hinv.done_bound
            have hmul : 2 * s * (st.doneIntervals + 1) ≤ 2 * s * (1 + s) :=
              Nat.mul_le_mul_left (2 * s) hstart_le
            have hdist : 2 * s * (st.doneIntervals + 1) = 2 * s * st.doneIntervals + 2 * s := by ring
            omega
          inShort_iff := fun h => by dsimp only at h; rw [hinShort] at h; cases h
          inShort_props := fun _ => by
            dsimp only
            rw [hA'_rec]
            exact ⟨by omega, by omega, hsc, by omega, h2e', by omega⟩ }
      · dsimp only; omega
    | none =>
      have hno2 : ∀ y ∈ B, sideScore G V B k s y ≤ 0 := by
        intro y hy
        obtain ⟨u,hu,he⟩ := CutBuckets.cover G hOre (show B ⊆ V from sdiff_subset) htB s hy
        have := List.find?_eq_none.mp hr2 u hu
        simpa [he] using this
      have hPhi_ge_A : (s : ℤ) - (s : ℤ) ^ 2 ≤ cutPhi G V A s := by
        rw [hPhi_A, hinv.phi_eq]; omega
      obtain ⟨hindA, hdA, hdB⟩ :=
        short_rules12_fail_props G hk hs hVcard hOre hAV hA1 hAs hPhi_ge_A hno1 hno2
      have hcov := (hstack.live hinShort).2.2.1
      have hr3_spec := ShortStack.inspect_spec G V A st.pending hcov
      have hb := hstack.inspect_bounds hinShort hstart_le
      cases hr3 : ShortStack.inspect G V A k st.pending with
      | mk opt rem =>
        obtain ⟨rest, checks⟩ := rem
        rw [hr3] at hr3_spec hb
        have hch_le : checks ≤ V.card := hb.1
        have hch_sk2 : checks ≤ s * k ^ 2 := by
          rw [hVcard, mul_comm] at hch_le
          exact hch_le.trans (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))
        cases opt with
        | some xyz =>
          obtain ⟨x, y, z⟩ := xyz
          obtain ⟨hxA, hdx, hy, hz, hyz_ne, hyz_nadj, _⟩ :=
            ShortStack.hit G V A (hr3_spec.2.2 x y z rfl).1
          have hyB : y ∈ B := mem_sdiff.mpr ⟨hy.1, hy.2.1⟩
          have hzB : z ∈ B := mem_sdiff.mpr ⟨hz.1, hz.2.1⟩
          obtain ⟨hdy, hny⟩ := hy.2.2
          obtain ⟨hdz, hnz⟩ := hz.2.2
          have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows =
              .shortRule3 (toV1 (insert y (insert z (A.erase x)))) checks
                (ShortStack.enqueue G V {x,y,z} rest) := by
            unfold cutStep
            simp only [V₀, hfull, ↓reduceIte, A, B, toV1, r1Opt, hr1, hr2, hr3]
          rw [hstep_eq]
          set A' := insert y (insert z (A.erase x))
          obtain ⟨hA'_sub0, hA'_card, _, hPhiA'⟩ :=
            short_rule3_gain G hk hVcard hAV hAs hindA hxA hdx hyB hzB hyz_ne hyz_nadj
              hdy hdz hny hnz
          have hA'_sub : A' ⊆ V := hA'_sub0
          change A'.card = A.card + 1 at hA'_card
          obtain ⟨hV1'_sub, hA'_rec, hPhi'⟩ := htoV1_props A' hA'_sub
          have hdegKm1' := degKm1Count_rule3 G hdx hk (Finset.mem_sdiff.mp hyB).2
            (Finset.mem_sdiff.mp hzB).2 hyz_ne hdy hdz
          change degKm1Count G V A' k = degKm1Count G V A k + 2 at hdegKm1'
          have h2e' : 2 * (st.curE + 1) ≤ degKm1Count G V A' k + st.curP := by omega
          have hcur_bound' : st.curI + st.curR + (st.curE + 1) ≤ 2 * s + 3 * st.curP := by
            have hd_le : degKm1Count G V A' k ≤ s := le_trans (degKm1Count_le_card G V A' k) (by omega)
            omega
          have hA'_tot : A'.card + (V \ A').card = k * s := by
            rw [Finset.card_sdiff_of_subset hA'_sub, hVcard]
            have : A'.card ≤ k * s := by omega
            omega
          have hV0'_card : 1 ≤ (V \ toV1 A').card := by
            by_cases h1 : st.V₁.card < s
            · simp only [toV1, h1, ↓reduceIte]; omega
            · simp only [toV1, h1, ↓reduceIte]; rw [Finset.sdiff_sdiff_eq_self hA'_sub]; omega
          have hV1'_card : 1 ≤ (toV1 A').card := by
            by_cases h1 : st.V₁.card < s
            · simp only [toV1, h1, ↓reduceIte]; omega
            · simp only [toV1, h1, ↓reduceIte]; omega
          apply ih
          · refine {
              buckets := CutBuckets.advance_eq G hinv.sub hV1'_sub hinv.buckets
              lowBuckets := CutBuckets.advanceLow_eq G hinv.sub hV1'_sub hinv.lowBuckets
              stack := by
                dsimp only
                rw [hA'_rec]
                exact hstack.triple hinShort hk hOre hstart_le hVcard hAV hAs hindA hr3
              sub := hV1'_sub, ne1 := hV1'_card, ne0 := hV0'_card
              phi_eq := by dsimp only; rw [hPhi', hPhiA', hPhi_A, hinv.phi_eq]
              rounds_eq := by dsimp only; simp [hinv.rounds_eq]; omega
              full_le_shifts := hinv.full_le_shifts
              fullShifts_le := hinv.fullShifts_le
              shortShifts_ge := by dsimp only; have := hinv.shortShifts_ge; omega
              shortShifts_le := by dsimp only; have := hinv.shortShifts_le; omega
              pairChecks_le := by
                dsimp only
                have h1 := hinv.pairChecks_le
                have : (st.shortRounds + 1) * (s * k ^ 2) = st.shortRounds * (s * k ^ 2) + s * k ^ 2 := by ring
                omega
              shortRounds_eq := by dsimp only; have := hinv.shortRounds_eq; omega
              done_bound := hinv.done_bound
              intervals_le := hinv.intervals_le
              posMoves_le := hinv.posMoves_le
              shortRounds_cap := by
                dsimp only
                have h1 := hinv.shortRounds_eq
                have h2 := hinv.done_bound
                have hmul : 2 * s * (st.doneIntervals + 1) ≤ 2 * s * (1 + s) :=
                  Nat.mul_le_mul_left (2 * s) hstart_le
                have hdist : 2 * s * (st.doneIntervals + 1) = 2 * s * st.doneIntervals + 2 * s := by ring
                omega
              inShort_iff := fun h => by dsimp only at h; rw [hinShort] at h; cases h
              inShort_props := fun _ => by
                dsimp only
                rw [hA'_rec]
                exact ⟨by omega, by omega, hsc, by omega, h2e', hip⟩ }
          · dsimp only; omega
        | none =>
          have hstep_eq : cutStep G V st.V₁ k s st.pending st.bins st.lows = .stopShort (decide (st.V₁.card < s)) checks := by
            unfold cutStep
            simp only [V₀, hfull, ↓reduceIte, A, B, r1Opt, hr1, hr2, hr3]
          rw [hstep_eq]
          have hrounds_le := hinv.rounds_lt_cap G hk hs hVcard hOre hPhi0_lb
          have hshort_le : st.shortRounds + 1 ≤ 12 * s ^ 2 := by
            have := hinv.shortRounds_cap; nlinarith
          have hpair_le : st.pairChecks + checks ≤ (st.shortRounds + 1) * (s * k ^ 2) := by
            have h1 := hinv.pairChecks_le
            have : (st.shortRounds + 1) * (s * k ^ 2) = st.shortRounds * (s * k ^ 2) + s * k ^ 2 := by ring
            omega
          have hpaid : st.pairChecks + checks ≤ V.card * (s + 1) + 6 * k * (st.shortRounds + 1) :=
            hb.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)
          have hnone3 := (findShortRule3_spec G (V := V) (A := A) (k := k)).2.2 (hr3_spec.2.1.mp rfl)
          dsimp only [CutSearchPost]
          refine ⟨hinv.sub, hinv.ne1, hinv.ne0, hrounds_le,
                  by have := hinv.rounds_eq; have := hinv.full_le_shifts; omega,
                  hshort_le,
                  by omega, by have := hinv.rounds_eq; have := hinv.full_le_shifts; have := hinv.shortShifts_ge; omega,
                  by have := hinv.shortShifts_le; omega,
                  hinv.fullShifts_le, hpair_le, hpaid, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hA_eq_dec : (if decide (st.V₁.card < s) = true then st.V₁ else V \ st.V₁) = A := by
            by_cases h1 : st.V₁.card < s <;> simp [A, V₀, h1]
          rw [hA_eq_dec]
          exact ⟨hA1, hAs, hgain_le_s2, hindA, hdA, hdB, hnone3⟩

/-- Main inductive step proving `cutSearchLoop` satisfies `CutSearchPost` whenever
`fuel + st.rounds ≥ 16 * (k * s)²` and `SearchInv` holds. -/
lemma cutSearchLoop_spec {V : Finset (Fin N)} {k s : ℕ} {Φ₀ : ℤ}
    (hk : 2 ≤ k) (hs : 2 ≤ s) (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hPhi0_lb : -((k * s : ℤ) ^ 2) ≤ Φ₀)
    (hPhi0_ge : (s : ℤ) - (s : ℤ) ^ 2 ≤ Φ₀)
    (hcap : ∀ A : Finset (Fin N), A ⊆ V → 1 ≤ A.card → A.card ≤ s →
      cutPhi G V A s - Φ₀ ≤ (s : ℤ) ^ 2) :
    ∀ (fuel : ℕ) (st : SearchState N),
      SearchInv G V k s Φ₀ st →
      16 * (k * s) ^ 2 ≤ fuel + st.rounds →
      CutSearchPost G V k s (cutSearchLoop G V k s fuel st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hfuel
    exfalso
    have hlt := hinv.rounds_lt_cap G hk hs hVcard hOre hPhi0_lb
    omega
  | succ fuel ih =>
    intro st hinv hfuel
    by_cases hfull : s ≤ (V \ st.V₁).card ∧ s ≤ st.V₁.card
    · cases hsopt : (CutBuckets.all st.bins k).find? (fun x =>
          if x ∈ st.V₁ then decide (0 < fullSingleGain G V st.V₁ k s x)
          else decide (0 < fullSingleGain G V (V \ st.V₁) k s x)) with
      | some x =>
        exact cutSearchStep_fullSingle_spec G hk hs hVcard hinv hfuel hfull hsopt ih
      | none =>
        exact cutSearchStep_fullNoSingle_spec G hk hs hVcard hOre hPhi0_lb hPhi0_ge hinv hfuel hfull hsopt ih
    · exact cutSearchStep_short_spec G hk hs hVcard hOre hPhi0_lb hPhi0_ge hcap hinv hfuel hfull ih

/-- Master specification of `runCutSearch` (**Propositions 2.6, 2.7 & Lemma 2.8**). -/
theorem runCutSearch_spec {V : Finset (Fin N)} {k s : ℕ}
    (hk : 2 ≤ k) (hs : 2 ≤ s) (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hmax : ∃ x ∈ V, k - 1 ≤ degIn G V x) :
    CutSearchPost G V k s (runCutSearch G V k s) := by
  unfold runCutSearch
  dsimp only
  obtain ⟨hsub, hge1, hle_s, hind, hPhi0_ge, hcap⟩ := initSeed_spec G hk hs hVcard hOre hmax
  set V₁0 := initSeed G V k s
  set Φ₀ := cutPhi G V V₁0 s
  have hPhi0_lb := (cutPhi_bounds G hk hs hVcard hOre hsub).1
  have h2s : 2 * s ≤ k * s := Nat.mul_le_mul_right s hk
  have hne0 : 1 ≤ (V \ V₁0).card := by
    rw [Finset.card_sdiff_of_subset hsub, hVcard]; omega
  apply cutSearchLoop_spec G hk hs hVcard hOre hPhi0_lb hPhi0_ge hcap
  · refine {
      buckets := rfl
      lowBuckets := rfl
      stack := ShortStack.beginInterval _ (Nat.zero_le _) (Nat.zero_le _)
      sub := hsub, ne1 := hge1, ne0 := hne0
      phi_eq := by dsimp only; simp
      rounds_eq := rfl, full_le_shifts := le_rfl, fullShifts_le := le_rfl
      shortShifts_ge := le_rfl, shortShifts_le := by simp, pairChecks_le := by simp
      shortRounds_eq := rfl, done_bound := by simp
      intervals_le := by dsimp only; by_cases h : V₁0.card < s <;> simp [h]
      posMoves_le := by simp
      shortRounds_cap := Nat.zero_le _
      inShort_iff := fun hnot => by
        dsimp only at hnot
        have hge : s ≤ V₁0.card := by by_contra hlt; simp [Nat.lt_of_not_ge hlt] at hnot
        have h0ge : s ≤ (V \ V₁0).card := by
          rw [Finset.card_sdiff_of_subset hsub, hVcard]; omega
        exact ⟨hge, h0ge, rfl, rfl, rfl, rfl⟩
      inShort_props := fun h => by
        dsimp only at h ⊢
        simp only [h, ↓reduceIte]
        exact ⟨hge1, hle_s, hle_s, by simp, by simp, le_rfl⟩ }
  · omega

end StrictRounds

end KKMS
