module

public import KKMS.FiveTwoPayer
public import KKMS.FourOreOnePayer
public import KKMS.FixedChainLoop
public import KKMS.SoloFive
public import KKMS.CompUtil

@[expose] public section

/-!
# Section 8.10 (`sec:threepay`) & Full `r = 5 ∧ Δ ≤ 5` Solver (`KKMS/FiveColorExact.lean`)

Implements and proves completely (self-contained) Section 8.10 (`sec:threepay`) and the FULL
`r = 5 ∧ Δ(G) ≤ 5` equitable coloring construction:
- **Part 1 (`lift_clique4_fin4`, `liftClique4`)**: 4-color Hall lift for 4-clique deletion with
  optional extra prohibition (`iX` forbidden at the unique vertex adjacent to the preserved move
  witness `w0` of internal degree 3!).
- **Part 2 (`addEdge_clique4_ports`)**: 3-coloring + bridge-edge `K_{3,3}`-avoidance lemma when
  splicing two ports of a deleted 4-clique `{c, v1, v2, v3}`.
- **Part 3 (`clique4Count5`, `solveTwoAccFive`)**: full `a = 2, r = 5` repair (`K_{3,3}` cleaning
  via `FixedChainLoop.cleanAllBicliques_spec` + 4-clique reduction count returning Equal or `a ≥ 3`).
- **Part 4 (`repairNearFiveExact`, `solveResidualFiveExact`, `solveOrdinaryFiveExact`,
  `solveOrdinaryFiveExactEquitable`, `solveFiveExact_full`)**: complete `r = 5 ∧ Δ ≤ 5` solver
  combining `SoloFive.one` (`a = 1`), `solveTwoAccFive` (`a = 2`), `FiveTwoPayer.solveThreeAccFive`
  (`a = 3`), `FixedOneInacc.solveOneInacc_spec` (`a = 4`), `section6Solve 5`, and
  `BicliqueTransfer.solveByComponents_certificate`!
-/

namespace KKMS.FiveColorExact

open SimpleGraph Finset RepairFour FixedBalance FixedPhase FixedChains FixedChainLoop
  FourOreClean FourOreCleanTwo FourOreTwoPayer FiveTwoPayer CompUtil

variable {N : ℕ}

/-! ### Part 1: 4-Color Hall Lift with Optional Extra Move Prohibition -/

/-- Hall's theorem for 4 lists `L : Fin 4 → Finset (Fin 4)` where at most one list has size `≥ 2`,
the other three have size `≥ 3`, and the total union has size `4` (every color appears in at least
one list): yields a bijection `σ : Fin 4 → Fin 4` with `∀ i, σ i ∈ L i`! -/
lemma lift_clique4_fin4 (L : Fin 4 → Finset (Fin 4))
    (hge2 : ∀ i : Fin 4, 2 ≤ (L i).card)
    (hge3 : ∃ i0 : Fin 4, ∀ i : Fin 4, i ≠ i0 → 3 ≤ (L i).card)
    (hcov : ∀ k : Fin 4, ∃ i : Fin 4, k ∈ L i) :
    ∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧ ∀ i : Fin 4, σ i ∈ L i := by
  have hHall : SatisfiesHall L := by
    intro S
    have hSle4 : S.card ≤ 4 := by have := card_le_univ S; simpa using this
    by_cases h0 : S.card = 0
    · omega
    by_cases h1 : S.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      simp only [Finset.singleton_biUnion]; have := hge2 i; omega
    by_cases h4 : S.card = 4
    · have hSu : S = univ := eq_univ_of_card S (by simpa using h4)
      have hUeq : S.biUnion L = univ := by
        ext k; simp only [hSu, mem_biUnion, mem_univ, true_and, iff_true]; exact hcov k
      rw [hUeq, card_univ, Fintype.card_fin]; omega
    · -- `S.card ∈ {2, 3}`: since `2 ≤ S.card`, `S` contains some `i ≠ i0`, so `(S.biUnion L).card ≥ (L i).card ≥ 3 ≥ S.card`!
      obtain ⟨i0, hi0⟩ := hge3
      have hex : ∃ i ∈ S, i ≠ i0 := by
        by_contra hnone; push Not at hnone
        have hsub : S ⊆ {i0} := fun i hi => mem_singleton.mpr (hnone i hi)
        have := card_le_card hsub; rw [card_singleton] at this; omega
      obtain ⟨i, hiS, hine⟩ := hex
      have hsub : L i ⊆ S.biUnion L := subset_biUnion_of_mem L hiS
      have hle := card_le_card hsub; have h3 := hi0 i hine; omega
  obtain ⟨σ, _, hinj, hmem⟩ := (findDistinctReps_spec L).2 hHall
  exact ⟨σ, hinj, hmem⟩

/-- Computable 4-color Hall lift for 4-clique deletion (`liftClique4_fn`). -/
def liftClique4_fn (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (U : Finset (Fin N)) (vs : Fin 4 → Fin N) (cols : Fin 4 → Fin 5)
    (extra : Fin 4 → Option (Fin 4)) (g : Fin N → Fin 5) : Fin N → Fin 5 :=
  let forb (i : Fin 4) : Finset (Fin 4) :=
    (univ : Finset (Fin 4)).filter (fun k => (∃ u ∈ nbrsIn H U (vs i), g u = cols k) ∨ extra i = some k)
  let L (i : Fin 4) : Finset (Fin 4) := univ \ forb i
  match findDistinctReps L with
  | some σ =>
      Function.update (Function.update (Function.update (Function.update g (vs 0) (cols (σ 0)))
        (vs 1) (cols (σ 1))) (vs 2) (cols (σ 2))) (vs 3) (cols (σ 3))
  | none => g

/-- Spec for `liftClique4_fn`: lifts a proper 5-coloring `g` of `H` on `U` to
`U' = insert (vs 0) (insert (vs 1) (insert (vs 2) (insert (vs 3) U)))` using `cols` bijectively! -/
lemma liftClique4_fn_spec (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {U : Finset (Fin N)} {vs : Fin 4 → Fin N} {cols : Fin 4 → Fin 5}
    {extra : Fin 4 → Option (Fin 4)} {g : Fin N → Fin 5}
    (hNotU : ∀ i : Fin 4, vs i ∉ U)
    (hVsInj : Function.Injective vs)
    (hColsInj : Function.Injective cols)
    (hprop : IsProperOn H U 5 g)
    (hDeg1 : ∀ i : Fin 4, ((nbrsIn H U (vs i)).filter (fun u => ∃ k : Fin 4, g u = cols k)).card ≤ 1)
    (hOneExtra : ∃ i0 : Fin 4, ∀ i : Fin 4, i ≠ i0 → extra i = none)
    (hNotAllForb : ∀ k : Fin 4, ∃ i : Fin 4,
      (∀ u ∈ nbrsIn H U (vs i), g u ≠ cols k) ∧ extra i ≠ some k) :
    let U' := insert (vs 0) (insert (vs 1) (insert (vs 2) (insert (vs 3) U)))
    let g' := liftClique4_fn H U vs cols extra g
    IsProperOn H U' 5 g' ∧
      (∀ u ∈ U, g' u = g u) ∧
      (∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧ ∀ i : Fin 4, g' (vs i) = cols (σ i) ∧ extra i ≠ some (σ i)) ∧
      (∀ j : Fin 4, (colorClassOn U' g' (cols j)).card = (colorClassOn U g (cols j)).card + 1) ∧
      (∀ col : Fin 5, (∀ j : Fin 4, col ≠ cols j) → colorClassOn U' g' col = colorClassOn U g col) := by
  dsimp only
  let forb (i : Fin 4) : Finset (Fin 4) :=
    (univ : Finset (Fin 4)).filter (fun k => (∃ u ∈ nbrsIn H U (vs i), g u = cols k) ∨ extra i = some k)
  let L (i : Fin 4) : Finset (Fin 4) := univ \ forb i
  have hForbPort : ∀ i : Fin 4, ((univ : Finset (Fin 4)).filter (fun k => ∃ u ∈ nbrsIn H U (vs i), g u = cols k)).card ≤ 1 := fun i => by
    refine card_le_one.mpr fun k1 hk1 k2 hk2 => ?_
    obtain ⟨u1, hu1, hg1⟩ := (mem_filter.mp hk1).2
    obtain ⟨u2, hu2, hg2⟩ := (mem_filter.mp hk2).2
    have huEq : u1 = u2 := card_le_one.mp (hDeg1 i)
      u1 (mem_filter.mpr ⟨hu1, ⟨k1, hg1⟩⟩) u2 (mem_filter.mpr ⟨hu2, ⟨k2, hg2⟩⟩)
    exact hColsInj (hg1.symm.trans (huEq ▸ hg2))
  have hLge : ∀ i : Fin 4, (extra i = none → 3 ≤ (L i).card) ∧ 2 ≤ (L i).card := fun i => by
    have hPort := hForbPort i
    have hCardL : (L i).card = 4 - (forb i).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hFsub : forb i ⊆ (univ : Finset (Fin 4)).filter (fun k => ∃ u ∈ nbrsIn H U (vs i), g u = cols k) ∪
        (match extra i with | none => ∅ | some k => {k}) := fun k hk => by
      rcases (mem_filter.mp hk).2 with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
      · exact mem_union_right _ (by rw [h2]; exact mem_singleton_self k)
    have hExCard : (match extra i with | none => (∅ : Finset (Fin 4)) | some k => {k}).card ≤ 1 := by
      cases extra i <;> simp
    have hFle2 : (forb i).card ≤ 2 := (card_le_card hFsub).trans ((card_union_le _ _).trans (by omega))
    refine ⟨fun hnone => ?_, by omega⟩
    have hFle1 : (forb i).card ≤ 1 := by
      have hle := (card_le_card hFsub).trans (card_union_le _ _)
      rw [hnone] at hle; simp at hle; omega
    omega
  obtain ⟨i0, hi0⟩ := hOneExtra
  have hHall : SatisfiesHall L := by
    intro S
    have hSle4 : S.card ≤ 4 := by have := card_le_univ S; simpa using this
    by_cases h0 : S.card = 0
    · omega
    by_cases h1 : S.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      simp only [Finset.singleton_biUnion]; have := (hLge i).2; omega
    by_cases h4 : S.card = 4
    · have hSu : S = univ := eq_univ_of_card S (by simpa using h4)
      have hUeq : S.biUnion L = univ := by
        ext k; simp only [hSu, mem_biUnion, mem_univ, true_and, iff_true]
        obtain ⟨i, hi1, hi2⟩ := hNotAllForb k
        refine ⟨i, mem_sdiff.mpr ⟨mem_univ k, fun hf => ?_⟩⟩
        rcases (mem_filter.mp hf).2 with ⟨u, hu, hgu⟩ | hex
        · exact hi1 u hu hgu
        · exact hi2 hex
      rw [hUeq, card_univ, Fintype.card_fin]; omega
    · have hex : ∃ i ∈ S, i ≠ i0 := by
        by_contra hnone; push Not at hnone
        have hsub : S ⊆ {i0} := fun i hi => mem_singleton.mpr (hnone i hi)
        have := card_le_card hsub; rw [card_singleton] at this; omega
      obtain ⟨i, hiS, hine⟩ := hex
      have hsub : L i ⊆ S.biUnion L := subset_biUnion_of_mem L hiS
      have hle := card_le_card hsub; have h3 := (hLge i).1 (hi0 i hine); omega
  obtain ⟨σ0, hσ0eq, hσ0Inj, hσ0Mem⟩ := (findDistinctReps_spec L).2 hHall
  have hfgEq : liftClique4_fn H U vs cols extra g =
      Function.update (Function.update (Function.update (Function.update g (vs 0) (cols (σ0 0)))
        (vs 1) (cols (σ0 1))) (vs 2) (cols (σ0 2))) (vs 3) (cols (σ0 3)) := by
    unfold liftClique4_fn
    change (match findDistinctReps L with
      | some σ =>
          Function.update (Function.update (Function.update (Function.update g (vs 0) (cols (σ 0)))
            (vs 1) (cols (σ 1))) (vs 2) (cols (σ 2))) (vs 3) (cols (σ 3))
      | none => g) = _
    rw [hσ0eq]
  rw [hfgEq]
  set σ := σ0
  have hσInj : Function.Injective σ := hσ0Inj
  have hσMem : ∀ i : Fin 4, σ i ∈ L i := hσ0Mem
  set g' : Fin N → Fin 5 :=
    Function.update (Function.update (Function.update (Function.update g (vs 0) (cols (σ 0)))
      (vs 1) (cols (σ 1))) (vs 2) (cols (σ 2))) (vs 3) (cols (σ 3))
  have hg'vs : ∀ i : Fin 4, g' (vs i) = cols (σ i) := fun i => by
    fin_cases i
    · simp [g', show vs 0 ≠ vs 1 from fun e => by have := hVsInj e; omega,
               show vs 0 ≠ vs 2 from fun e => by have := hVsInj e; omega,
               show vs 0 ≠ vs 3 from fun e => by have := hVsInj e; omega]
    · simp [g', show vs 1 ≠ vs 2 from fun e => by have := hVsInj e; omega,
               show vs 1 ≠ vs 3 from fun e => by have := hVsInj e; omega]
    · simp [g', show vs 2 ≠ vs 3 from fun e => by have := hVsInj e; omega]
    · simp [g']
  have hg'U : ∀ u ∈ U, g' u = g u := fun u hu => by
    have h0 : u ≠ vs 0 := fun e => hNotU 0 (e ▸ hu)
    have h1 : u ≠ vs 1 := fun e => hNotU 1 (e ▸ hu)
    have h2 : u ≠ vs 2 := fun e => hNotU 2 (e ▸ hu)
    have h3 : u ≠ vs 3 := fun e => hNotU 3 (e ▸ hu)
    simp [g', h0, h1, h2, h3]
  have hAvoid : ∀ i : Fin 4, (∀ u ∈ nbrsIn H U (vs i), g u ≠ cols (σ i)) ∧ extra i ≠ some (σ i) := fun i => by
    have hnotF := (mem_sdiff.mp (hσMem i)).2
    simp only [forb, mem_filter, mem_univ, true_and, not_or, not_exists, not_and] at hnotF
    exact hnotF
  set U' := insert (vs 0) (insert (vs 1) (insert (vs 2) (insert (vs 3) U)))
  have hMemU' : ∀ x, x ∈ U' ↔ (∃ i : Fin 4, x = vs i) ∨ x ∈ U := fun x => by
    simp only [U', mem_insert]; constructor
    · rintro (rfl | rfl | rfl | rfl | hxU)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inl ⟨3, rfl⟩
      · exact Or.inr hxU
    · rintro (⟨i, rfl⟩ | hxU)
      · fin_cases i <;> simp
      · simp [hxU]
  have hprop' : IsProperOn H U' 5 g' := fun x hx y hy hxy heq => by
    rcases (hMemU' x).mp hx with ⟨i, rfl⟩ | hxU <;> rcases (hMemU' y).mp hy with ⟨j, rfl⟩ | hyU
    · rw [hg'vs i, hg'vs j] at heq
      have hij : i = j := hσInj (hColsInj heq)
      exact H.loopless.irrefl _ (hij ▸ hxy)
    · rw [hg'vs i, hg'U y hyU] at heq
      exact (hAvoid i).1 y ((mem_nbrsIn H).mpr ⟨hyU, hxy⟩) heq.symm
    · rw [hg'U x hxU, hg'vs j] at heq
      exact (hAvoid j).1 x ((mem_nbrsIn H).mpr ⟨hxU, hxy.symm⟩) heq
    · rw [hg'U x hxU, hg'U y hyU] at heq
      exact hprop x hxU y hyU hxy heq
  have hSurj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσInj
  have hcards : ∀ j : Fin 4, (colorClassOn U' g' (cols j)).card = (colorClassOn U g (cols j)).card + 1 := fun j => by
    obtain ⟨i, rfl⟩ := hSurj j
    have hEq : colorClassOn U' g' (cols (σ i)) = insert (vs i) (colorClassOn U g (cols (σ i))) := by
      ext x; simp only [colorClassOn, mem_filter, mem_insert, hMemU']
      constructor
      · rintro ⟨⟨k, rfl⟩ | hxU, hgx⟩
        · rw [hg'vs k] at hgx; exact Or.inl (congrArg vs (hσInj (hColsInj hgx)))
        · exact Or.inr ⟨hxU, (hg'U x hxU).symm.trans hgx⟩
      · rintro (rfl | ⟨hxU, hgx⟩)
        · exact ⟨Or.inl ⟨i, rfl⟩, hg'vs i⟩
        · exact ⟨Or.inr hxU, (hg'U x hxU).trans hgx⟩
    have hni : vs i ∉ colorClassOn U g (cols (σ i)) := fun h => hNotU i (mem_filter.mp h).1
    rw [hEq, card_insert_of_notMem hni]
  have hother : ∀ col : Fin 5, (∀ j : Fin 4, col ≠ cols j) → colorClassOn U' g' col = colorClassOn U g col := fun col hne => by
    ext x; simp only [colorClassOn, mem_filter, hMemU']
    constructor
    · rintro ⟨⟨k, rfl⟩ | hxU, hgx⟩
      · rw [hg'vs k] at hgx; exact (hne (σ k) hgx.symm).elim
      · exact ⟨hxU, (hg'U x hxU).symm.trans hgx⟩
    · rintro ⟨hxU, hgx⟩; exact ⟨Or.inr hxU, (hg'U x hxU).trans hgx⟩
  exact ⟨hprop', hg'U, ⟨σ, hσInj, fun i => ⟨hg'vs i, (hAvoid i).2⟩⟩, hcards, hother⟩

/-- Existential wrapper preserving `liftClique4`. -/
lemma liftClique4 (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {U : Finset (Fin N)} {vs : Fin 4 → Fin N} {cols : Fin 4 → Fin 5}
    {extra : Fin 4 → Option (Fin 4)} {g : Fin N → Fin 5}
    (hNotU : ∀ i : Fin 4, vs i ∉ U)
    (hVsInj : Function.Injective vs)
    (hColsInj : Function.Injective cols)
    (hprop : IsProperOn H U 5 g)
    (hDeg1 : ∀ i : Fin 4, ((nbrsIn H U (vs i)).filter (fun u => ∃ k : Fin 4, g u = cols k)).card ≤ 1)
    (hOneExtra : ∃ i0 : Fin 4, ∀ i : Fin 4, i ≠ i0 → extra i = none)
    (hNotAllForb : ∀ k : Fin 4, ∃ i : Fin 4,
      (∀ u ∈ nbrsIn H U (vs i), g u ≠ cols k) ∧ extra i ≠ some k) :
    let U' := insert (vs 0) (insert (vs 1) (insert (vs 2) (insert (vs 3) U)))
    ∃ g' : Fin N → Fin 5,
      IsProperOn H U' 5 g' ∧
      (∀ u ∈ U, g' u = g u) ∧
      (∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧ ∀ i : Fin 4, g' (vs i) = cols (σ i) ∧ extra i ≠ some (σ i)) ∧
      (∀ j : Fin 4, (colorClassOn U' g' (cols j)).card = (colorClassOn U g (cols j)).card + 1) ∧
      (∀ col : Fin 5, (∀ j : Fin 4, col ≠ cols j) → colorClassOn U' g' col = colorClassOn U g col) :=
  ⟨liftClique4_fn H U vs cols extra g,
    liftClique4_fn_spec H hNotU hVsInj hColsInj hprop hDeg1 hOneExtra hNotAllForb⟩

/-! ### Part 2: Port-Pair Splicing Preserving 3-Colorability & `NoBiclique H' D' 3` (`_refs/main.tex` lines 3155–3168) -/

/-- Computable `O(1)` check whether a component `Q` is a `K_{3,3}` biclique. -/
def isK33Comp (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (Q : Finset (Fin N)) : Bool :=
  match findFin (fun x => x ∈ Q) with
  | none => false
  | some ⟨x0, _⟩ =>
      let B := nbrsIn H Q x0
      let A := Q \ B
      decide (Q.card = 6 ∧ A.card = 3 ∧ B.card = 3 ∧
        (∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y) ∧
        ∀ a ∈ A, ∀ b ∈ B, H.Adj a b)

/-- Computable `O(N^2)` check that `H[D']` contains no `K_{3,3}` component (exact under `Δ ≤ 3`). -/
def hasNoK33 (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (D' : Finset (Fin N)) : Bool :=
  !((componentsOf H D').any (isK33Comp H))

private lemma mem_foldr_union_exists {α : Type*} [DecidableEq α] (cs : List (Finset α)) (x : α)
    (hx : x ∈ cs.foldr (· ∪ ·) ∅) : ∃ C ∈ cs, x ∈ C := by
  induction cs with
  | nil => simp at hx
  | cons C tl ih =>
      simp only [List.foldr_cons, mem_union] at hx
      rcases hx with hC | htl
      · exact ⟨C, List.mem_cons_self, hC⟩
      · obtain ⟨C', hC'm, hx'⟩ := ih htl
        exact ⟨C', List.mem_cons_of_mem _ hC'm, hx'⟩

private lemma hasNoK33_eq_true_iff (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {D' : Finset (Fin N)} (hDeg3 : ∀ u ∈ D', degIn H D' u ≤ 3) :
    hasNoK33 H D' = true ↔ NoBiclique H D' 3 := by
  have hReachSub : ∀ {S1 S2 : Finset (Fin N)} {a b : Fin N},
      S1 ⊆ D' → (∀ x ∈ S2, ∀ y ∈ D', H.Adj x y → y ∈ S2) → a ∈ S2 → ReachIn H S1 a b → b ∈ S2 := by
    intro S1 S2 a b hS1 hCl ha hR
    induction hR with
    | refl _ => exact ha
    | step _ hz hadj ih => exact hCl _ ih _ (hS1 hz) hadj
  unfold hasNoK33
  simp only [Bool.not_eq_true', List.any_eq_false]
  constructor
  · intro hAll Q hQ
    have hcl := bicliqueComp_closed H (by decide : 1 ≤ 3) hDeg3 hQ
    obtain ⟨hQD', A, B, dAB, hUAB, cA, cB, iA, iB, hall⟩ := hQ
    obtain ⟨a0, ha0A⟩ := card_pos.mp (by omega : 0 < A.card)
    have ha0Q : a0 ∈ Q := hUAB ▸ mem_union_left _ ha0A
    have hcs := componentsOf_spec H D'
    obtain ⟨Q', hQ'm, ha0Q'⟩ := mem_foldr_union_exists (componentsOf H D') a0 (hcs.2.2.symm ▸ hQD' ha0Q)
    obtain ⟨hQ'D', _, hQ'cl, hQ'conn⟩ := hcs.1 Q' hQ'm
    have hQQ' : Q' = Q := by
      ext x; constructor
      · intro hx; exact hReachSub hQ'D' hcl.2.2.1 ha0Q (hQ'conn a0 ha0Q' x hx)
      · intro hx; exact hReachSub hQD' hQ'cl ha0Q' (hcl.2.2.2 a0 ha0Q x hx)
    have hFalse := hAll Q' hQ'm
    rw [hQQ'] at hFalse
    unfold isK33Comp at hFalse
    cases hfx : findFin (fun x => x ∈ Q) with
    | none => exact (findFin_eq_none_iff _).mp hfx a0 ha0Q
    | some wx =>
      obtain ⟨x0, hx0Q⟩ := wx
      rw [hfx] at hFalse; dsimp only at hFalse
      have hQc : Q.card = 6 := by rw [← hUAB, card_union_of_disjoint dAB, cA, cB]
      rcases mem_union.mp (hUAB.symm ▸ hx0Q) with hx0A | hx0B
      · have hNB : nbrsIn H Q x0 = B := by
          ext y; simp only [mem_nbrsIn, ← hUAB, mem_union]
          constructor
          · rintro ⟨hyA | hyB, hxy⟩
            · exact (iA x0 hx0A y hyA hxy).elim
            · exact hyB
          · intro hyB; exact ⟨Or.inr hyB, hall x0 hx0A y hyB⟩
        have hQA : Q \ B = A := by
          rw [← hUAB]; exact union_sdiff_cancel_right dAB
        rw [hNB, hQA] at hFalse
        exact hFalse (decide_eq_true ⟨hQc, cA, cB, iA, iB, hall⟩)
      · have hNA : nbrsIn H Q x0 = A := by
          ext y; simp only [mem_nbrsIn, ← hUAB, mem_union]
          constructor
          · rintro ⟨hyA | hyB, hxy⟩
            · exact hyA
            · exact (iB x0 hx0B y hyB hxy).elim
          · intro hyA; exact ⟨Or.inl hyA, (hall y hyA x0 hx0B).symm⟩
        have hQB : Q \ A = B := by
          rw [← hUAB]; exact union_sdiff_cancel_left dAB
        rw [hNA, hQB] at hFalse
        have hall' : ∀ b ∈ B, ∀ a ∈ A, H.Adj b a := fun b hb a ha => (hall a ha b hb).symm
        exact hFalse (decide_eq_true ⟨hQc, cB, cA, iB, iA, hall'⟩)
  · intro hNoBic Q hQm
    cases hEq : isK33Comp H Q with
    | false => simp
    | true =>
      exfalso
      unfold isK33Comp at hEq
      cases hfx : findFin (fun x => x ∈ Q) with
      | none => rw [hfx] at hEq; cases hEq
      | some wx =>
        rw [hfx] at hEq; dsimp only at hEq
        simp only [decide_eq_true_eq] at hEq
        obtain ⟨_, cA, cB, iA, iB, hall⟩ := hEq
        have hQD' : Q ⊆ D' := ((componentsOf_spec H D').1 Q hQm).1
        have hBsub : nbrsIn H Q wx.1 ⊆ Q := fun z hz => ((mem_nbrsIn H).mp hz).1
        exact hNoBic Q ⟨hQD', Q \ nbrsIn H Q wx.1, nbrsIn H Q wx.1,
          sdiff_disjoint, sdiff_union_of_subset hBsub, cA, cB, iA, iB, hall⟩

/-- Computable helper testing `addEdge H qa qb` and falling back to bridging `qc`. -/
def trySplicePair (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (D' : Finset (Fin N)) (f0 : Fin N → Fin 3) (qa qb qc : Fin N) : Fin N × Fin N :=
  if hasNoK33 (addEdge H qa qb) D' then (qa, qb)
  else if f0 qc = f0 qa then (qc, qb)
  else (qc, qa)

/-- Computable port-pair splicer for 4-clique deletion (`choose_clique4_splice_fn`). -/
def choose_clique4_splice_fn (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (D' : Finset (Fin N)) (f0 : Fin N → Fin 3) (p1 p2 p3 : Fin N) : Fin N × Fin N :=
  if f0 p1 ≠ f0 p2 then trySplicePair H D' f0 p1 p2 p3
  else trySplicePair H D' f0 p1 p3 p2

/-- Spec for `choose_clique4_splice_fn`. -/
private lemma choose_clique4_splice_fn_spec (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {D : Finset (Fin N)} {v1 v2 v3 p1 p2 p3 : Fin N} {f0 : Fin N → Fin 3}
    (hProp : IsProperOn H D 3 f0)
    (hDeg3 : ∀ u ∈ D, degIn H D u ≤ 3)
    (hNoBic : NoBiclique H D 3)
    (hv1 : v1 ∈ D) (hv2 : v2 ∈ D) (hv3 : v3 ∈ D)
    (h12 : H.Adj v1 v2) (h13 : H.Adj v1 v3) (h23 : H.Adj v2 v3)
    (hp1D' : p1 ∈ ((D.erase v1).erase v2).erase v3)
    (hp2D' : p2 ∈ ((D.erase v1).erase v2).erase v3)
    (hp3D' : p3 ∈ ((D.erase v1).erase v2).erase v3)
    (hvp1 : H.Adj v1 p1) (hvp2 : H.Adj v2 p2) (hvp3 : H.Adj v3 p3) :
    let D' := ((D.erase v1).erase v2).erase v3
    let pr := choose_clique4_splice_fn H D' f0 p1 p2 p3
    pr.1 ∈ ({p1, p2, p3} : Finset (Fin N)) ∧ pr.2 ∈ ({p1, p2, p3} : Finset (Fin N)) ∧
      pr.1 ≠ pr.2 ∧
      IsProperOn (addEdge H pr.1 pr.2) D' 3 f0 ∧
      NoBiclique (addEdge H pr.1 pr.2) D' 3 ∧
      (∀ u ∈ D', degIn (addEdge H pr.1 pr.2) D' u ≤ degIn H D u) ∧
      (∀ u ∈ D', u ≠ pr.1 → u ≠ pr.2 → nbrsIn (addEdge H pr.1 pr.2) D' u = nbrsIn H D' u) := by
  dsimp only
  set D' := ((D.erase v1).erase v2).erase v3
  have hD'sub : D' ⊆ D := Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _))
  have hPortDeg : ∀ (pa pb : Fin N), pa ∈ ({p1, p2, p3} : Finset (Fin N)) → pb ∈ ({p1, p2, p3} : Finset (Fin N)) →
      pa ≠ pb → (∀ u ∈ D', degIn (addEdge H pa pb) D' u ≤ degIn H D u) ∧
      (∀ u ∈ D', u ≠ pa → u ≠ pb → nbrsIn (addEdge H pa pb) D' u = nbrsIn H D' u) := fun pa pb hpa hpb hpab => by
    have hLost : ∀ p ∈ ({p1, p2, p3} : Finset (Fin N)), ∃ v ∈ D, v ∉ D' ∧ H.Adj p v := fun p hp => by
      rcases mem_insert.mp hp with rfl | h1
      · exact ⟨v1, hv1, fun h => (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase h))).1 rfl, hvp1.symm⟩
      · rcases mem_insert.mp h1 with rfl | h2
        · exact ⟨v2, hv2, fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl, hvp2.symm⟩
        · rw [mem_singleton.mp h2]; exact ⟨v3, hv3, fun h => (mem_erase.mp h).1 rfl, hvp3.symm⟩
    have hUnch : ∀ u ∈ D', u ≠ pa → u ≠ pb → nbrsIn (addEdge H pa pb) D' u = nbrsIn H D' u := fun u _ h1 h2 => by
      ext z; simp only [mem_nbrsIn]; dsimp only [addEdge]
      constructor
      · rintro ⟨hz, h | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩; exact ⟨hz, h⟩; exact (h1 rfl).elim; exact (h2 rfl).elim
      · rintro ⟨hz, h⟩; exact ⟨hz, Or.inl h⟩
    refine ⟨fun u hu => ?_, hUnch⟩
    by_cases hua : u = pa
    · subst u
      obtain ⟨v, hvD, hvND', hpv⟩ := hLost pa hpa
      have hsub : nbrsIn (addEdge H pa pb) D' pa ⊆ insert pb ((nbrsIn H D pa).erase v) := fun z hz => by
        obtain ⟨hzD', h1⟩ := (mem_nbrsIn _).mp hz
        rcases h1 with h | ⟨_, ⟨_, rfl⟩ | ⟨h2, _⟩⟩
        · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hvND' (e ▸ hzD'), (mem_nbrsIn H).mpr ⟨hD'sub hzD', h⟩⟩)
        · exact mem_insert_self _ _
        · exact (hpab h2).elim
      have hvN : v ∈ nbrsIn H D pa := (mem_nbrsIn H).mpr ⟨hvD, hpv⟩
      have h1 := (card_le_card hsub).trans (card_insert_le _ _)
      rw [card_erase_of_mem hvN] at h1
      have hpos : 1 ≤ (nbrsIn H D pa).card := card_pos.mpr ⟨v, hvN⟩
      unfold degIn; omega
    · by_cases hub : u = pb
      · subst u
        obtain ⟨v, hvD, hvND', hpv⟩ := hLost pb hpb
        have hsub : nbrsIn (addEdge H pa pb) D' pb ⊆ insert pa ((nbrsIn H D pb).erase v) := fun z hz => by
          obtain ⟨hzD', h1⟩ := (mem_nbrsIn _).mp hz
          rcases h1 with h | ⟨_, ⟨h2, _⟩ | ⟨_, rfl⟩⟩
          · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hvND' (e ▸ hzD'), (mem_nbrsIn H).mpr ⟨hD'sub hzD', h⟩⟩)
          · exact (hpab h2.symm).elim
          · exact mem_insert_self _ _
        have hvN : v ∈ nbrsIn H D pb := (mem_nbrsIn H).mpr ⟨hvD, hpv⟩
        have h1 := (card_le_card hsub).trans (card_insert_le _ _)
        rw [card_erase_of_mem hvN] at h1
        have hpos : 1 ≤ (nbrsIn H D pb).card := card_pos.mpr ⟨v, hvN⟩
        unfold degIn; omega
      · unfold degIn; rw [hUnch u hu hua hub]; exact degIn_mono H hD'sub u
  have hPropAdd : ∀ pa pb, f0 pa ≠ f0 pb → IsProperOn (addEdge H pa pb) D' 3 f0 := fun pa pb hne a ha b hb hab => by
    rcases hab with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hProp a (hD'sub ha) b (hD'sub hb) h
    · exact hne
    · exact hne.symm
  have hNotAllEq : ¬ (f0 p1 = f0 p2 ∧ f0 p1 = f0 p3) := fun ⟨h1, h2⟩ => by
    have c12 : f0 v1 ≠ f0 v2 := hProp v1 hv1 v2 hv2 h12
    have c13 : f0 v1 ≠ f0 v3 := hProp v1 hv1 v3 hv3 h13
    have c23 : f0 v2 ≠ f0 v3 := hProp v2 hv2 v3 hv3 h23
    have hp1c : f0 p1 ≠ f0 v1 := (hProp v1 hv1 p1 (hD'sub hp1D') hvp1).symm
    have hp2c : f0 p2 ≠ f0 v2 := (hProp v2 hv2 p2 (hD'sub hp2D') hvp2).symm
    have hp3c : f0 p3 ≠ f0 v3 := (hProp v3 hv3 p3 (hD'sub hp3D') hvp3).symm
    have hcov : f0 p1 = f0 v1 ∨ f0 p1 = f0 v2 ∨ f0 p1 = f0 v3 :=
      FourOreTwoPayer.fin3_cover c12 c13 c23 (f0 p1)
    rcases hcov with h | h | h
    · exact hp1c h
    · exact hp2c (h1.symm.trans h)
    · exact hp3c (h2.symm.trans h)
  have hTry : ∀ (qa qb qc va vb vc : Fin N),
      qa ∈ ({p1, p2, p3} : Finset (Fin N)) → qb ∈ ({p1, p2, p3} : Finset (Fin N)) → qc ∈ ({p1, p2, p3} : Finset (Fin N)) →
      va ∈ D → vb ∈ D → vc ∈ D → va ∉ D' → vb ∉ D' → vc ∉ D' → va ≠ vc → vb ≠ vc →
      H.Adj va qa → H.Adj vb qb → H.Adj vc qc → f0 qa ≠ f0 qb →
      let pr := trySplicePair H D' f0 qa qb qc
      pr.1 ∈ ({p1, p2, p3} : Finset (Fin N)) ∧ pr.2 ∈ ({p1, p2, p3} : Finset (Fin N)) ∧
        pr.1 ≠ pr.2 ∧ IsProperOn (addEdge H pr.1 pr.2) D' 3 f0 ∧ NoBiclique (addEdge H pr.1 pr.2) D' 3 := by
    intro qa qb qc va vb vc hqa hqb hqc hva hvb hvc hvaN hvbN hvcN hvac hvbc hvaq hvbq hvcq hfqab
    dsimp only; unfold trySplicePair
    have hqab : qa ≠ qb := fun e => hfqab (congrArg f0 e)
    have hDeg1 : ∀ u ∈ D', degIn (addEdge H qa qb) D' u ≤ 3 := fun u hu =>
      ((hPortDeg qa qb hqa hqb hqab).1 u hu).trans (hDeg3 u (hD'sub hu))
    cases hnk : hasNoK33 (addEdge H qa qb) D' with
    | true =>
      simp only [ite_true]
      exact ⟨hqa, hqb, hqab, hPropAdd qa qb hfqab, (hasNoK33_eq_true_iff (addEdge H qa qb) hDeg1).mp hnk⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hNo1 : ¬ NoBiclique (addEdge H qa qb) D' 3 := fun hnb => by
        have ht := (hasNoK33_eq_true_iff (addEdge H qa qb) hDeg1).mpr hnb
        rw [hnk] at ht; cases ht
      unfold NoBiclique at hNo1; push Not at hNo1
      obtain ⟨Q, hQ⟩ := hNo1
      have ⟨_, hQdeg3, hQcl, _⟩ := bicliqueComp_closed (addEdge H qa qb) (by decide : 1 ≤ 3) hDeg1 hQ
      have hqcNotQ : qc ∉ Q := fun hqcQ => by
        have hqc3 : degIn (addEdge H qa qb) D' qc = 3 := by
          have h1 := degIn_mono (addEdge H qa qb) hQ.1 qc
          have h2 := hDeg1 qc (hQ.1 hqcQ); have h3 := hQdeg3 qc hqcQ; omega
        by_cases hca : qc = qa
        · rcases hca.symm with rfl
          have hsub : nbrsIn (addEdge H qa qb) D' qa ⊆ insert qb (((nbrsIn H D qa).erase va).erase vc) := fun z hz => by
            obtain ⟨hzD', h1⟩ := (mem_nbrsIn _).mp hz
            rcases h1 with h | ⟨_, ⟨_, rfl⟩ | ⟨h2, _⟩⟩
            · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hvcN (e ▸ hzD'),
                mem_erase.mpr ⟨fun e => hvaN (e ▸ hzD'), (mem_nbrsIn H).mpr ⟨hD'sub hzD', h⟩⟩⟩)
            · exact mem_insert_self _ _
            · exact (hqab h2).elim
          have hvaIn : va ∈ nbrsIn H D qa := (mem_nbrsIn H).mpr ⟨hva, hvaq.symm⟩
          have hvcIn : vc ∈ (nbrsIn H D qa).erase va := mem_erase.mpr ⟨hvac.symm, (mem_nbrsIn H).mpr ⟨hvc, hvcq.symm⟩⟩
          have hle := (card_le_card hsub).trans (card_insert_le _ _)
          rw [card_erase_of_mem hvcIn, card_erase_of_mem hvaIn] at hle
          have h3 := hDeg3 qa (hD'sub (hQ.1 hqcQ)); unfold degIn at hqc3 h3; omega
        · by_cases hcb : qc = qb
          · rcases hcb.symm with rfl
            have hsub : nbrsIn (addEdge H qa qb) D' qb ⊆ insert qa (((nbrsIn H D qb).erase vb).erase vc) := fun z hz => by
              obtain ⟨hzD', h1⟩ := (mem_nbrsIn _).mp hz
              rcases h1 with h | ⟨_, ⟨h2, _⟩ | ⟨_, rfl⟩⟩
              · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hvcN (e ▸ hzD'),
                  mem_erase.mpr ⟨fun e => hvbN (e ▸ hzD'), (mem_nbrsIn H).mpr ⟨hD'sub hzD', h⟩⟩⟩)
              · exact (hqab h2.symm).elim
              · exact mem_insert_self _ _
            have hvbIn : vb ∈ nbrsIn H D qb := (mem_nbrsIn H).mpr ⟨hvb, hvbq.symm⟩
            have hvcIn : vc ∈ (nbrsIn H D qb).erase vb := mem_erase.mpr ⟨hvbc.symm, (mem_nbrsIn H).mpr ⟨hvc, hvcq.symm⟩⟩
            have hle := (card_le_card hsub).trans (card_insert_le _ _)
            rw [card_erase_of_mem hvcIn, card_erase_of_mem hvbIn] at hle
            have h3 := hDeg3 qb (hD'sub (hQ.1 hqcQ)); unfold degIn at hqc3 h3; omega
          · have hEq := (hPortDeg qa qb hqa hqb hqab).2 qc (hQ.1 hqcQ) hca hcb
            have hsub : nbrsIn H D' qc ⊆ (nbrsIn H D qc).erase vc := fun z hz =>
              mem_erase.mpr ⟨fun e => hvcN (e ▸ ((mem_nbrsIn H).mp hz).1), (mem_nbrsIn H).mpr ⟨hD'sub ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩⟩
            have hvcIn : vc ∈ nbrsIn H D qc := (mem_nbrsIn H).mpr ⟨hvc, hvcq.symm⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hvcIn] at hle
            have h3 := hDeg3 qc (hD'sub (hQ.1 hqcQ)); unfold degIn at hqc3 h3; rw [hEq] at hqc3; omega
      have hBothInQ : qa ∈ Q ∧ qb ∈ Q := by
        by_contra hNotBoth
        apply hNoBic Q
        obtain ⟨hQD', A, B, dAB, hUAB, cA, cB, iA, iB, hall⟩ := hQ
        refine ⟨Subset.trans hQD' hD'sub, A, B, dAB, hUAB, cA, cB,
          fun a ha b hb h => iA a ha b hb (Or.inl h), fun a ha b hb h => iB a ha b hb (Or.inl h), fun a ha b hb => ?_⟩
        rcases hall a ha b hb with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact h
        · exact (hNotBoth ⟨hUAB ▸ mem_union_left _ ha, hUAB ▸ mem_union_right _ hb⟩).elim
        · exact (hNotBoth ⟨hUAB ▸ mem_union_right _ hb, hUAB ▸ mem_union_left _ ha⟩).elim
      have hQclH : ∀ x ∈ Q, ∀ y ∈ D', H.Adj x y → y ∈ Q := fun x hx y hy hxy => hQcl x hx y hy (Or.inl hxy)
      have hFinishBridge : ∀ (qe : Fin N), qe ∈ ({p1, p2, p3} : Finset (Fin N)) → qe ∈ Q → f0 qc ≠ f0 qe →
          qc ∈ ({p1, p2, p3} : Finset (Fin N)) ∧ qe ∈ ({p1, p2, p3} : Finset (Fin N)) ∧
          qc ≠ qe ∧ IsProperOn (addEdge H qc qe) D' 3 f0 ∧ NoBiclique (addEdge H qc qe) D' 3 := fun qe hqeMem hqeQ hfqce => by
        have hqce : qc ≠ qe := fun e => hfqce (congrArg f0 e)
        refine ⟨hqc, hqeMem, hqce, hPropAdd qc qe hfqce, ?_⟩
        intro Q2 ⟨hQ2D', A2, B2, dAB2, hUAB2, cA2, cB2, iA2, iB2, hall2⟩
        have hBridge : ∀ (X Y : Finset (Fin N)), Disjoint X Y → X ∪ Y = Q2 → X.card = 3 → Y.card = 3 →
            (∀ x ∈ X, ∀ y ∈ Y, (addEdge H qc qe).Adj x y) → qe ∈ X → qc ∈ Y → False := by
          intro X Y dXY hU cX cY hall hqeX hqcY
          obtain ⟨a, ha⟩ := card_pos.mp (by rw [card_erase_of_mem hqeX, cX]; omega : 0 < (X.erase qe).card)
          obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem hqcY, cY]; omega : 0 < (Y.erase qc).card)
          have hane : a ≠ qe := (mem_erase.mp ha).1; have haX := mem_of_mem_erase ha
          have hbne : b ≠ qc := (mem_erase.mp hb).1; have hbY := mem_of_mem_erase hb
          have h1 : H.Adj qe b := by
            rcases hall qe hqeX b hbY with h | ⟨_, ⟨h1', _⟩ | ⟨_, h2'⟩⟩; exact h; exact (hqce h1'.symm).elim; exact (hbne h2').elim
          have h2 : H.Adj b a := by
            rcases (hall a haX b hbY).symm with h | ⟨_, ⟨h1', _⟩ | ⟨h1', _⟩⟩; exact h; exact (hbne h1').elim; exact (Finset.disjoint_left.mp dXY hqeX (h1' ▸ hbY)).elim
          have h3 : H.Adj a qc := by
            rcases hall a haX qc hqcY with h | ⟨_, ⟨_, h2'⟩ | ⟨h1', _⟩⟩; exact h; exact (hqce h2').elim; exact (hane h1').elim
          have hbQ : b ∈ Q := hQclH qe hqeQ b (hQ2D' (hU ▸ mem_union_right _ hbY)) h1
          have haQ : a ∈ Q := hQclH b hbQ a (hQ2D' (hU ▸ mem_union_left _ haX)) h2
          exact hqcNotQ (hQclH a haQ qc (hQ2D' (hU ▸ mem_union_right _ hqcY)) h3)
        by_cases h1 : qe ∈ A2 ∧ qc ∈ B2
        · exact hBridge A2 B2 dAB2 hUAB2 cA2 cB2 hall2 h1.1 h1.2
        by_cases h2 : qe ∈ B2 ∧ qc ∈ A2
        · exact hBridge B2 A2 dAB2.symm (by rw [union_comm]; exact hUAB2) cB2 cA2 (fun b hb a ha => (hall2 a ha b hb).symm) h2.1 h2.2
        apply hNoBic Q2
        refine ⟨Subset.trans hQ2D' hD'sub, A2, B2, dAB2, hUAB2, cA2, cB2,
          fun a ha b hb h => iA2 a ha b hb (Or.inl h), fun a ha b hb h => iB2 a ha b hb (Or.inl h), fun a ha b hb => ?_⟩
        rcases hall2 a ha b hb with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact h
        · exact (h2 ⟨hb, ha⟩).elim
        · exact (h1 ⟨ha, hb⟩).elim
      by_cases h1 : f0 qc = f0 qa
      · rw [ite_eq_left h1]
        exact hFinishBridge qb hqb hBothInQ.2 (fun e => hfqab (h1.symm.trans e))
      · rw [ite_eq_right h1]
        exact hFinishBridge qa hqa hBothInQ.1 h1
  have hv1N : v1 ∉ D' := fun h => (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase h))).1 rfl
  have hv2N : v2 ∉ D' := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have hv3N : v3 ∉ D' := fun h => (mem_erase.mp h).1 rfl
  have h12ne : v1 ≠ v2 := H.ne_of_adj h12
  have h13ne : v1 ≠ v3 := H.ne_of_adj h13
  have h23ne : v2 ≠ v3 := H.ne_of_adj h23
  unfold choose_clique4_splice_fn
  by_cases h12f : f0 p1 ≠ f0 p2
  · rw [ite_eq_left h12f]
    have ⟨hpa, hpb, hpab, hpr, hnb⟩ :=
      hTry p1 p2 p3 v1 v2 v3 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
        (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hv1 hv2 hv3 hv1N hv2N hv3N h13ne h23ne hvp1 hvp2 hvp3 h12f
    exact ⟨hpa, hpb, hpab, hpr, hnb, (hPortDeg _ _ hpa hpb hpab).1, (hPortDeg _ _ hpa hpb hpab).2⟩
  · rw [ite_eq_right h12f]
    push Not at h12f
    have h13f : f0 p1 ≠ f0 p3 := fun e => hNotAllEq ⟨h12f, e⟩
    have ⟨hpa, hpb, hpab, hpr, hnb⟩ :=
      hTry p1 p3 p2 v1 v3 v2 (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        (mem_insert_of_mem (mem_insert_self _ _)) hv1 hv3 hv2 hv1N hv3N hv2N h12ne h23ne.symm hvp1 hvp3 hvp2 h13f
    exact ⟨hpa, hpb, hpab, hpr, hnb, (hPortDeg _ _ hpa hpb hpab).1, (hPortDeg _ _ hpa hpb hpab).2⟩

/-! ### Part 3: Section 8.10 (`sec:threepay`) 4-Clique Reduction Count & `solveTwoAccFive` -/

/-- State for Section 8.10 (`r = 5, a = 2, Δ ≤ 5`) 4-clique reduction count (`|S| = s - 1, |C| = q, |D| = 3q + 1`). -/
private def Clique4State (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (V S C D : Finset (Fin N)) (s q : ℕ) : Prop :=
  S ⊆ V ∧ C ⊆ V ∧ D ⊆ V ∧
  Disjoint S C ∧ Disjoint S D ∧ Disjoint C D ∧
  S.card + 1 = s ∧ C.card = q ∧ D.card = 3 * q + 1 ∧
  IsIndep G S ∧ IsIndep G C ∧
  (C.filter (fun c => degIn G S c = 0)).Nonempty ∧
  (∀ u1 u2, G.Adj u1 u2 → H.Adj u1 u2) ∧
  (∀ x ∈ S ∪ C, ∀ y, H.Adj x y ↔ G.Adj x y) ∧
  (∃ f0 : Fin N → Fin 3, IsProperOn H D 3 f0) ∧
  NoBiclique H D 3 ∧
  (∀ y ∈ D, degIn H D y ≤ 3) ∧
  (∀ y ∈ D, 1 ≤ degIn G S y ∧ degIn H C y + degIn H D y ≤ 4)

/-- Outcome of `clique4Count5`: either an Equal 5-coloring on `U = S ∪ C ∪ D` with class sizes `(s, q, q, q, q)`,
OR a Near 5-coloring on `U` with `iS`-class `= S`, `|iX| = q`, one of `{i1, i2, i3}` of size `q + 1`,
a mark `m0 ∈ iX` missing `S`, AND a vertex `w0 ∈ D` of `degIn H D w0 = 3` in `{i1, i2, i3}` missing `iX`! -/
private def Clique4Result (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (S C D : Finset (Fin N)) (s q : ℕ) (iS iX i1 i2 i3 : Fin 5) : Prop :=
  let U := S ∪ C ∪ D
  (∃ g : Fin N → Fin 5, IsProperOn H U 5 g ∧
    S ⊆ colorClassOn U g iS ∧
    (colorClassOn U g iS).card = s ∧
    (colorClassOn U g iX).card = q ∧
    (colorClassOn U g i1).card = q ∧
    (colorClassOn U g i2).card = q ∧
    (colorClassOn U g i3).card = q) ∨
  (∃ (g : Fin N → Fin 5) (iL iW : Fin 5) (w0 m0 : Fin N),
    iL ∈ ({i1, i2, i3} : Finset (Fin 5)) ∧ iW ∈ ({i1, i2, i3} : Finset (Fin 5)) ∧
    IsProperOn H U 5 g ∧
    colorClassOn U g iS = S ∧
    (colorClassOn U g iX).card = q ∧
    (colorClassOn U g iL).card = q + 1 ∧
    (∀ j ∈ ({i1, i2, i3} : Finset (Fin 5)), j ≠ iL → (colorClassOn U g j).card = q) ∧
    m0 ∈ colorClassOn U g iX ∧ degIn G S m0 = 0 ∧
    w0 ∈ D ∧ g w0 = iW ∧ degIn H D w0 = 3 ∧ 1 ≤ degIn G C w0 ∧
    ∀ u ∈ colorClassOn U g iX, ¬ H.Adj w0 u)

/-- Helper: `IsThreeColorableOn H D` implies `NoClique H D 3` (4 vertices cannot be properly 3-colored). -/
private lemma noClique3_of_proper3 (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {D : Finset (Fin N)} {f0 : Fin N → Fin 3} (hprop : IsProperOn H D 3 f0) :
    NoClique H D 3 := fun Q ⟨hQD, hQc, hQcl⟩ => by
  have hinj : Set.InjOn f0 (↑Q : Set (Fin N)) := fun a ha b hb heq => by
    by_contra hne; exact hprop a (hQD ha) b (hQD hb) (hQcl a ha b hb hne) heq
  have hle : Q.card ≤ (univ : Finset (Fin 3)).card := card_le_card_of_injOn f0 (fun _ _ => mem_univ _) hinj
  rw [card_univ, Fintype.card_fin] at hle; omega

/-- Computable output of `clique4Count5_fn`. -/
inductive Clique4Out (N : ℕ) where
  | eqCol (g : Fin N → Fin 5)
  | nearCol (g : Fin N → Fin 5) (iL iW : Fin 5) (w0 m0 : Fin N)

/-- Outcome predicate for `clique4Count5_fn`. -/
private def Clique4ResultOf (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (S C D : Finset (Fin N)) (s q : ℕ) (iS iX i1 i2 i3 : Fin 5) : Clique4Out N → Prop
  | Clique4Out.eqCol g =>
      let U := S ∪ C ∪ D
      IsProperOn H U 5 g ∧
        S ⊆ colorClassOn U g iS ∧
        (colorClassOn U g iS).card = s ∧
        (colorClassOn U g iX).card = q ∧
        (colorClassOn U g i1).card = q ∧
        (colorClassOn U g i2).card = q ∧
        (colorClassOn U g i3).card = q
  | Clique4Out.nearCol g iL iW w0 m0 =>
      let U := S ∪ C ∪ D
      iL ∈ ({i1, i2, i3} : Finset (Fin 5)) ∧ iW ∈ ({i1, i2, i3} : Finset (Fin 5)) ∧
        IsProperOn H U 5 g ∧
        colorClassOn U g iS = S ∧
        (colorClassOn U g iX).card = q ∧
        (colorClassOn U g iL).card = q + 1 ∧
        (∀ j ∈ ({i1, i2, i3} : Finset (Fin 5)), j ≠ iL → (colorClassOn U g j).card = q) ∧
        m0 ∈ colorClassOn U g iX ∧ degIn G S m0 = 0 ∧
        w0 ∈ D ∧ g w0 = iW ∧ degIn H D w0 = 3 ∧ 1 ≤ degIn G C w0 ∧
        ∀ u ∈ colorClassOn U g iX, ¬ H.Adj w0 u

/-- Computable Section 8.10 4-clique reduction count (`clique4Count5_fn`). -/
def clique4Count5_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (iS iX i1 i2 i3 : Fin 5) :
    (q : ℕ) → (H : SimpleGraph (Fin N)) → [DecidableRel H.Adj] → (Fin N → Fin 3) →
    Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Clique4Out N
  | 0, _, _, _, _, _, _ => Clique4Out.eqCol (fun _ => iS)
  | q + 1, H, _, f0, S, C, D =>
      let Marks := C.filter (fun c => degIn G S c = 0)
      -- Rule 1A: payer `y ∈ D` misses `C`
      match findFin (fun y => y ∈ D ∧ degIn G C y = 0) with
      | some ⟨y, _⟩ =>
          match findFin (fun m0 => m0 ∈ Marks) with
          | none => Clique4Out.eqCol (fun _ => iS)
          | some ⟨m0, _⟩ =>
              let f := ((divOracleThree N).solve H (D.erase y) (q + 1)).1
              Clique4Out.eqCol (coloring_of_five_parts_gen_fn (insert m0 S) (insert y (C.erase m0))
                (colorClassOn (D.erase y) f 0) (colorClassOn (D.erase y) f 1) iS iX i1 i2 i3)
      | none =>
      -- Rule 1B: solo `y ∈ D` at a mark `m ∈ Marks`
      match findFin2 (fun m y => m ∈ Marks ∧ y ∈ D ∧ G.Adj y m ∧ degIn G C y = 1) with
      | some ⟨(m, y), _⟩ =>
          let f := ((divOracleThree N).solve H (D.erase y) (q + 1)).1
          Clique4Out.eqCol (coloring_of_five_parts_gen_fn (insert m S) (insert y (C.erase m))
            (colorClassOn (D.erase y) f 0) (colorClassOn (D.erase y) f 1) iS iX i1 i2 i3)
      | none =>
      -- Discharging: pick mark `m0 ∈ Marks` and unmarked `c ∈ C \ Marks` with `≥ 3` solos
      match findFin (fun m0 => m0 ∈ Marks),
            findFin (fun c => c ∈ C \ Marks ∧ 3 ≤ (D.filter (fun y => G.Adj y c ∧ degIn G C y = 1)).card) with
      | some ⟨m0, _⟩, some ⟨c, _⟩ =>
          let Sc := D.filter (fun y => G.Adj y c ∧ degIn G C y = 1)
          -- Case A: nonadjacent solo pair `v, w ∈ Sc` with `degIn H D w = 3`
          match findFin2 (fun v w => v ∈ Sc ∧ w ∈ Sc ∧ v ≠ w ∧ ¬ H.Adj v w ∧ degIn H D w = 3) with
          | some ⟨(v, w), _⟩ =>
              let f := ((divOracleThree N).solve H (D.erase v) (q + 1)).1
              let col3 : Fin 3 → Fin 5 := fun j => match j with | 0 => i1 | 1 => i2 | 2 => i3
              match findFin (fun j0 : Fin 3 => ∀ z ∈ colorClassOn (D.erase v) f j0, ¬ H.Adj c z) with
              | some ⟨j0, _⟩ =>
                  let A_X := insert v (C.erase c)
                  Clique4Out.nearCol
                    (fun x => if x ∈ S then iS else if x ∈ A_X then iX else if x = c then col3 j0 else col3 (f x))
                    (col3 j0) (col3 (f w)) w m0
              | none =>
                  let Dmod := insert c ((D.erase v).erase w)
                  let f' := Function.update f c (f w)
                  Clique4Out.eqCol (coloring_of_five_parts_gen_fn (insert m0 S)
                    (insert v (insert w ((C.erase c).erase m0)))
                    (colorClassOn Dmod f' 0) (colorClassOn Dmod f' 1) iS iX i1 i2 i3)
          | none =>
          -- Case B: nonadjacent solo pair `v, w ∈ Sc`
          match findFin2 (fun v w => v ∈ Sc ∧ w ∈ Sc ∧ v ≠ w ∧ ¬ H.Adj v w) with
          | some ⟨(v, w), _⟩ =>
              let Dmod := insert c ((D.erase v).erase w)
              let f := ((divOracleThree N).solve H Dmod (q + 1)).1
              Clique4Out.eqCol (coloring_of_five_parts_gen_fn (insert m0 S)
                (insert v (insert w ((C.erase c).erase m0)))
                (colorClassOn Dmod f 0) (colorClassOn Dmod f 1) iS iX i1 i2 i3)
          | none =>
          -- Case C: all solos form a triangle `{v1, v2, v3}` → 4-clique reduction + lift!
          match findFin (fun v1 => v1 ∈ Sc) with
          | none => Clique4Out.eqCol (fun _ => iS)
          | some ⟨v1, _⟩ =>
            match findFin (fun v2 => v2 ∈ Sc.erase v1) with
            | none => Clique4Out.eqCol (fun _ => iS)
            | some ⟨v2, _⟩ =>
              match findFin (fun v3 => v3 ∈ (Sc.erase v1).erase v2) with
              | none => Clique4Out.eqCol (fun _ => iS)
              | some ⟨v3, _⟩ =>
                let C' := C.erase c
                let D' := ((D.erase v1).erase v2).erase v3
                let U' := S ∪ C' ∪ D'
                let vs : Fin 4 → Fin N := fun i => match i with | 0 => c | 1 => v1 | 2 => v2 | 3 => v3
                let cols : Fin 4 → Fin 5 := fun j => match j with | 0 => iX | 1 => i1 | 2 => i2 | 3 => i3
                let subRes :=
                  match findFin (fun p => p ∈ nbrsIn H D' v1),
                        findFin (fun p => p ∈ nbrsIn H D' v2),
                        findFin (fun p => p ∈ nbrsIn H D' v3) with
                  | some ⟨p1, _⟩, some ⟨p2, _⟩, some ⟨p3, _⟩ =>
                      let pr := choose_clique4_splice_fn H D' f0 p1 p2 p3
                      clique4Count5_fn G iS iX i1 i2 i3 q (addEdge H pr.1 pr.2) f0 S C' D'
                  | _, _, _ =>
                      clique4Count5_fn G iS iX i1 i2 i3 q H f0 S C' D'
                match subRes with
                | Clique4Out.eqCol g' =>
                    Clique4Out.eqCol (liftClique4_fn H U' vs cols (fun _ => none) g')
                | Clique4Out.nearCol g' iL iW w0 m0' =>
                    Clique4Out.nearCol
                      (liftClique4_fn H U' vs cols (fun i => if H.Adj w0 (vs i) then some 0 else none) g')
                      iL iW w0 m0'
      | _, _ => Clique4Out.eqCol (fun _ => iS)

set_option maxHeartbeats 3000000 in
/-- **Section 8.10 4-Clique Reduction Count Spec (`clique4Count5_fn_spec`)**. -/
private theorem clique4Count5_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ} {iS iX i1 i2 i3 : Fin 5}
    (_hs : 1 ≤ s) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSX : iS ≠ iX) (hS1 : iS ≠ i1) (hS2 : iS ≠ i2) (hS3 : iS ≠ i3)
    (hX1 : iX ≠ i1) (hX2 : iX ≠ i2) (hX3 : iX ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    ∀ (q : ℕ) (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (f0 : Fin N → Fin 3) (C D : Finset (Fin N)),
      Clique4State G H V S C D s q → IsProperOn H D 3 f0 →
      Clique4ResultOf G H S C D s q iS iX i1 i2 i3 (clique4Count5_fn G iS iX i1 i2 i3 q H f0 S C D) := by
  intro q
  induction q with
  | zero =>
    intro H _ f0 C D hSt _
    obtain ⟨_, _, _, _, _, _, _, hCc, _, _, _, ⟨m, hm⟩, _⟩ := hSt
    have := card_pos.mpr ⟨m, (mem_filter.mp hm).1⟩; omega
  | succ q ih =>
    intro H _ f0 C D hSt hf0
    obtain ⟨hSv, hCv, hDv, dSC, dSD, dCD, hSc, hCc, hDc, hSi, hCi, ⟨m0_ex, hm0_ex⟩,
      hMono, hOut, _, hNoBic, hD3, hDspec⟩ := hSt
    set U := S ∪ C ∪ D
    have hH_S : ∀ x ∈ S, ∀ y, H.Adj x y ↔ G.Adj x y := fun x hx => hOut x (mem_union_left _ hx)
    have hH_C : ∀ x ∈ C, ∀ y, H.Adj x y ↔ G.Adj x y := fun x hx => hOut x (mem_union_right _ hx)
    have hSiH : IsIndep H S := fun a ha b hb h => hSi a ha b hb ((hH_S a ha b).mp h)
    have hCiH : IsIndep H C := fun a ha b hb h => hCi a ha b hb ((hH_C a ha b).mp h)
    have hNoCl : NoClique H D 3 := noClique3_of_proper3 H hf0
    have hBal3 : ∀ (D' : Finset (Fin N)), D' ⊆ D → D'.card = 3 * (q + 1) →
        IsEqualOn H D' 3 ((divOracleThree N).solve H D' (q + 1)).1 := fun D' hsub hc =>
      (divOracleThree N).spec H D' (q + 1) hc (fun x hx => (degIn_mono H hsub x).trans (hD3 x (hsub hx)))
        (fun Q hQ => hNoCl Q ⟨Subset.trans hQ.1 hsub, hQ.2⟩)
        (fun _ Q hQ => hNoBic Q ⟨Subset.trans hQ.1 hsub, hQ.2⟩)
    have hEqFrom5 : ∀ {A_S A_X : Finset (Fin N)} {D' : Finset (Fin N)} {f : Fin N → Fin 3},
        A_S ∪ A_X ∪ D' = U → S ⊆ A_S →
        Disjoint A_S A_X → Disjoint A_S D' → Disjoint A_X D' →
        IsIndep H A_S → IsIndep H A_X →
        A_S.card = s → A_X.card = q + 1 → D'.card = 3 * (q + 1) → IsEqualOn H D' 3 f →
        Clique4ResultOf G H S C D s (q + 1) iS iX i1 i2 i3
          (Clique4Out.eqCol (coloring_of_five_parts_gen_fn A_S A_X (colorClassOn D' f 0) (colorClassOn D' f 1) iS iX i1 i2 i3)) := by
      intro A_S A_X D' f hCov hSsub dSX' dSD' dXD' iAS iAX cS' cX' cD' hfEq
      set P0 := colorClassOn D' f 0; set P1 := colorClassOn D' f 1; set P2 := colorClassOn D' f 2
      have hP012 : P0 ∪ P1 ∪ P2 = D' := by
        ext x; simp only [P0, P1, P2, colorClassOn, mem_union, mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hx
          rcases FourOreTwoPayer.fin3_cover (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) (f x) with h | h | h
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr ⟨hx, h⟩)
          · exact Or.inr ⟨hx, h⟩
      have hIndP : ∀ j : Fin 3, IsIndep H (colorClassOn D' f j) := fun j a ha b hb hab =>
        hfEq.1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hDisjP : ∀ a b : Fin 3, a ≠ b → Disjoint (colorClassOn D' f a) (colorClassOn D' f b) :=
        fun a b hne => Finset.disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hCov5 : A_S ∪ A_X ∪ P0 ∪ P1 ∪ P2 = U := by
        rw [union_assoc (A_S ∪ A_X) P0 P1, union_assoc (A_S ∪ A_X) (P0 ∪ P1) P2, hP012]; exact hCov
      have ⟨hgP, hS', hX', h1', h2', h3'⟩ := coloring_of_five_parts_gen_fn_spec H
        (iS := iS) (iY := iX) (iX := i1) (i1 := i2) (i2 := i3)
        hSX hS1 hS2 hS3 hX1 hX2 hX3 h12 h13 h23 hCov5
        dSX' (Disjoint.mono_right (filter_subset _ _) dSD') (Disjoint.mono_right (filter_subset _ _) dSD')
        (Disjoint.mono_right (filter_subset _ _) dSD') (Disjoint.mono_right (filter_subset _ _) dXD')
        (Disjoint.mono_right (filter_subset _ _) dXD') (Disjoint.mono_right (filter_subset _ _) dXD')
        (hDisjP 0 1 (by decide)) (hDisjP 0 2 (by decide)) (hDisjP 1 2 (by decide))
        iAS iAX (hIndP 0) (hIndP 1) (hIndP 2)
      exact ⟨hgP, hS'.symm ▸ hSsub, by rw [hS']; exact cS', by rw [hX']; exact cX',
        by rw [h1']; exact equalOn_class_card (by decide) cD' hfEq 0,
        by rw [h2']; exact equalOn_class_card (by decide) cD' hfEq 1,
        by rw [h3']; exact equalOn_class_card (by decide) cD' hfEq 2⟩
    unfold clique4Count5_fn
    dsimp only
    set Marks := C.filter (fun c => degIn G S c = 0)
    -- ==================== RULE 1A: PAYER `y ∈ D` MISSES `C`! ====================
    cases hR1A : findFin (fun y => y ∈ D ∧ degIn G C y = 0) with
    | some wy =>
      dsimp only
      obtain ⟨y, hyD, hyMiss⟩ := wy
      cases hfm0 : findFin (fun m0 => m0 ∈ Marks) with
      | none => exfalso; exact (findFin_eq_none_iff _).mp hfm0 m0_ex hm0_ex
      | some wm0 =>
      dsimp only
      obtain ⟨m0, hm0⟩ := wm0
      obtain ⟨hm0C, hm0S⟩ := mem_filter.mp hm0
      have hD'c : (D.erase y).card = 3 * (q + 1) := by rw [card_erase_of_mem hyD, hDc]; omega
      set f := ((divOracleThree N).solve H (D.erase y) (q + 1)).1
      have hfEq : IsEqualOn H (D.erase y) 3 f := hBal3 (D.erase y) (erase_subset _ _) hD'c
      have hm0NS : m0 ∉ S := Finset.disjoint_right.mp dSC hm0C
      have hyNC : y ∉ C.erase m0 := fun h => Finset.disjoint_left.mp dCD (mem_of_mem_erase h) hyD
      exact hEqFrom5 (A_S := insert m0 S) (A_X := insert y (C.erase m0)) (D' := D.erase y) (f := f)
        (by ext z; simp only [U, mem_union, mem_insert, mem_erase]; by_cases hzm : z = m0; subst z; simp [hm0C]; by_cases hzy : z = y; subst z; simp [hyD]; simp [hzm, hzy])
        (subset_insert _ _)
        (Finset.disjoint_left.mpr fun z h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hC
          · exact Finset.disjoint_left.mp dCD hm0C hyD
          · exact (mem_erase.mp hC).1 rfl
          · exact Finset.disjoint_left.mp dSD hS hyD
          · exact Finset.disjoint_left.mp dSC hS (mem_of_mem_erase hC))
        (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_left.mp dCD hm0C (mem_of_mem_erase h2); exact Finset.disjoint_left.mp dSD hS (mem_of_mem_erase h2))
        (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hC; exact (mem_erase.mp h2).1 rfl; exact Finset.disjoint_left.mp dCD (mem_of_mem_erase hC) (mem_of_mem_erase h2))
        (fun a ha b hb hab => by
          rcases mem_insert.mp ha with ha0 | ha' <;> rcases mem_insert.mp hb with hb0 | hb'
          · rw [ha0, hb0] at hab; exact H.loopless.irrefl _ hab
          · rw [ha0] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', (hH_C m0 hm0C b).mp hab⟩⟩; unfold degIn at hm0S; omega
          · rw [hb0] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', (hH_C m0 hm0C a).mp hab.symm⟩⟩; unfold degIn at hm0S; omega
          · exact hSiH a ha' b hb' hab)
        (fun a ha b hb hab => by
          rcases mem_insert.mp ha with ha0 | ha' <;> rcases mem_insert.mp hb with hb0 | hb'
          · rw [ha0, hb0] at hab; exact H.loopless.irrefl _ hab
          · rw [ha0] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hb', ((hH_C b (mem_of_mem_erase hb') y).mp hab.symm).symm⟩⟩; unfold degIn at hyMiss; omega
          · rw [hb0] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ha', ((hH_C a (mem_of_mem_erase ha') y).mp hab).symm⟩⟩; unfold degIn at hyMiss; omega
          · exact hCiH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
        (by rw [card_insert_of_notMem hm0NS]; omega)
        (by rw [card_insert_of_notMem hyNC, card_erase_of_mem hm0C, hCc]; omega) hD'c hfEq
    | none =>
    dsimp only
    have hHitC : ∀ y ∈ D, 1 ≤ degIn G C y := fun y hy =>
      Nat.pos_of_ne_zero fun h0 => (findFin_eq_none_iff _).mp hR1A y ⟨hy, h0⟩
    -- ==================== RULE 1B: SOLO `y ∈ D` AT A MARK `m ∈ Marks`! ====================
    cases hR1B : findFin2 (fun m y => m ∈ Marks ∧ y ∈ D ∧ G.Adj y m ∧ degIn G C y = 1) with
    | some wmy =>
      dsimp only
      obtain ⟨⟨m, y⟩, hmM, hyD, hym, hy1⟩ := wmy
      dsimp only at hmM hyD hym hy1
      obtain ⟨hmC, hmS⟩ := mem_filter.mp hmM
      have hD'c : (D.erase y).card = 3 * (q + 1) := by rw [card_erase_of_mem hyD, hDc]; omega
      set f := ((divOracleThree N).solve H (D.erase y) (q + 1)).1
      have hfEq : IsEqualOn H (D.erase y) 3 f := hBal3 (D.erase y) (erase_subset _ _) hD'c
      have hyNoOther : ∀ z ∈ C.erase m, ¬ H.Adj y z := fun z hz hyz =>
        (mem_erase.mp hz).1 (card_le_one.mp (by unfold degIn at hy1; omega)
          z ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, ((hH_C z (mem_of_mem_erase hz) y).mp hyz.symm).symm⟩)
          m ((mem_nbrsIn G).mpr ⟨hmC, hym⟩))
      have hmNS : m ∉ S := Finset.disjoint_right.mp dSC hmC
      have hyNC : y ∉ C.erase m := fun h => Finset.disjoint_left.mp dCD (mem_of_mem_erase h) hyD
      exact hEqFrom5 (A_S := insert m S) (A_X := insert y (C.erase m)) (D' := D.erase y) (f := f)
        (by ext z; simp only [U, mem_union, mem_insert, mem_erase]; by_cases hzm : z = m; subst z; simp [hmC]; by_cases hzy : z = y; subst z; simp [hyD]; simp [hzm, hzy])
        (subset_insert _ _)
        (Finset.disjoint_left.mpr fun z h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hC
          · exact Finset.disjoint_left.mp dCD hmC hyD
          · exact (mem_erase.mp hC).1 rfl
          · exact Finset.disjoint_left.mp dSD hS hyD
          · exact Finset.disjoint_left.mp dSC hS (mem_of_mem_erase hC))
        (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_left.mp dCD hmC (mem_of_mem_erase h2); exact Finset.disjoint_left.mp dSD hS (mem_of_mem_erase h2))
        (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hC; exact (mem_erase.mp h2).1 rfl; exact Finset.disjoint_left.mp dCD (mem_of_mem_erase hC) (mem_of_mem_erase h2))
        (fun a ha b hb hab => by
          rcases mem_insert.mp ha with ha0 | ha' <;> rcases mem_insert.mp hb with hb0 | hb'
          · rw [ha0, hb0] at hab; exact H.loopless.irrefl _ hab
          · rw [ha0] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', (hH_C m hmC b).mp hab⟩⟩; unfold degIn at hmS; omega
          · rw [hb0] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', (hH_C m hmC a).mp hab.symm⟩⟩; unfold degIn at hmS; omega
          · exact hSiH a ha' b hb' hab)
        (fun a ha b hb hab => by
          rcases mem_insert.mp ha with ha0 | ha' <;> rcases mem_insert.mp hb with hb0 | hb'
          · rw [ha0, hb0] at hab; exact H.loopless.irrefl _ hab
          · rw [ha0] at hab; exact hyNoOther b hb' hab
          · rw [hb0] at hab; exact hyNoOther a ha' hab.symm
          · exact hCiH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
        (by rw [card_insert_of_notMem hmNS]; omega)
        (by rw [card_insert_of_notMem hyNC, card_erase_of_mem hmC, hCc]; omega) hD'c hfEq
    | none =>
    dsimp only
    have hMSolo : ∀ m ∈ Marks, ∀ y ∈ D, G.Adj y m → degIn G C y ≠ 1 := fun m hm y hy hym h1 =>
      (findFin2_eq_none_iff _).mp hR1B m y ⟨hm, hy, hym, h1⟩
    -- ==================== DISCHARGING: SOME UNMARKED `c ∈ C \ Marks` HAS `≥ 3` SOLOS! ====================
    have hUnmarkLe4 : ∀ c ∈ C \ Marks, degIn G D c ≤ 4 := fun c hc => by
      obtain ⟨hcC, hcNM⟩ := mem_sdiff.mp hc
      have hcS1 : 1 ≤ degIn G S c := by simp only [Marks, mem_filter, hcC, true_and] at hcNM; omega
      have hsub : nbrsIn G S c ∪ nbrsIn G D c ⊆ nbrsIn G V c :=
        union_subset (fun z hz => (mem_nbrsIn G).mpr ⟨hSv ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
          (fun z hz => (mem_nbrsIn G).mpr ⟨hDv ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
      have hdisj : Disjoint (nbrsIn G S c) (nbrsIn G D c) :=
        Finset.disjoint_left.mpr fun z a b => Finset.disjoint_left.mp dSD ((mem_nbrsIn G).mp a).1 ((mem_nbrsIn G).mp b).1
      have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj] at hle
      have h5 := hDeg5 c (hCv hcC); unfold degIn at h5 hcS1 ⊢; omega
    have hEx3Solos : ∃ c ∈ C \ Marks, 3 ≤ (D.filter (fun y => G.Adj y c ∧ degIn G C y = 1)).card := by
      by_contra hNone; push Not at hNone
      set Sols := D.filter (fun y => degIn G C y = 1)
      have hPay : 2 * D.card ≤ crossEdges G C D + crossEdges G C Sols := FixedCounting.payments G D C hHitC
      have hEach : ∀ c ∈ C, degIn G D c + degIn G Sols c ≤ 6 := fun c hc => by
        have hSolsEq : nbrsIn G Sols c = D.filter (fun y => G.Adj y c ∧ degIn G C y = 1) := by
          ext y; simp only [Sols, mem_nbrsIn, mem_filter]
          exact ⟨fun ⟨⟨hyD, hy1⟩, hcy⟩ => ⟨hyD, hcy.symm, hy1⟩, fun ⟨hyD, hyc, hy1⟩ => ⟨⟨hyD, hy1⟩, hyc.symm⟩⟩
        by_cases hcM : c ∈ Marks
        · have hS0 : degIn G Sols c = 0 := by
            unfold degIn; rw [hSolsEq, card_eq_zero]; ext y; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro hyD hyc hy1; exact hMSolo c hcM y hyD hyc hy1
          have h5 := (degIn_mono G hDv c).trans (hDeg5 c (hCv hc)); omega
        · have hcU : c ∈ C \ Marks := mem_sdiff.mpr ⟨hc, hcM⟩
          have hle4 := hUnmarkLe4 c hcU
          have hle2 : degIn G Sols c ≤ 2 := by unfold degIn; rw [hSolsEq]; have := hNone c hcU; omega
          omega
      have hSum : crossEdges G C D + crossEdges G C Sols ≤ 6 * C.card := by
        unfold crossEdges; rw [← sum_add_distrib]
        calc _ ≤ ∑ _c ∈ C, 6 := sum_le_sum hEach
          _ = 6 * C.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      omega
    cases hfm0 : findFin (fun m0 => m0 ∈ Marks) with
    | none => exfalso; exact (findFin_eq_none_iff _).mp hfm0 m0_ex hm0_ex
    | some wm0 =>
    cases hfc : findFin (fun c => c ∈ C \ Marks ∧ 3 ≤ (D.filter (fun y => G.Adj y c ∧ degIn G C y = 1)).card) with
    | none =>
        exfalso; obtain ⟨c0, hc0U, hc03⟩ := hEx3Solos
        exact (findFin_eq_none_iff _).mp hfc c0 ⟨hc0U, hc03⟩
    | some wc =>
    obtain ⟨m0, hm0⟩ := wm0
    obtain ⟨c, hcU, hSol3⟩ := wc
    dsimp only
    have hcC : c ∈ C := (mem_sdiff.mp hcU).1
    have hcm0 : m0 ≠ c := fun e => (mem_sdiff.mp hcU).2 (e ▸ hm0)
    have ⟨hm0C, hm0S⟩ := mem_filter.mp hm0
    set Sc := D.filter (fun y => G.Adj y c ∧ degIn G C y = 1)
    have hNoOtherC : ∀ y ∈ Sc, ∀ z ∈ C.erase c, ¬ H.Adj y z := fun y hy z hz hyz =>
      (mem_erase.mp hz).1 (card_le_one.mp (by have := (mem_filter.mp hy).2.2; unfold degIn at this; omega)
        z ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, ((hH_C z (mem_of_mem_erase hz) y).mp hyz.symm).symm⟩)
        c ((mem_nbrsIn G).mpr ⟨hcC, (mem_filter.mp hy).2.1⟩))
    -- ==================== CASE A: NONADJACENT SOLO PAIR `v, w ∈ Sc` WITH `degIn H D w = 3`! ====================
    cases hPref : findFin2 (fun v w => v ∈ Sc ∧ w ∈ Sc ∧ v ≠ w ∧ ¬ H.Adj v w ∧ degIn H D w = 3) with
    | some wvw =>
      obtain ⟨⟨v, w⟩, hvSc, hwSc, hvw, hvwNA, hwD3⟩ := wvw
      dsimp only
      dsimp only at hvSc hwSc hvw hvwNA hwD3
      have hvD : v ∈ D := (mem_filter.mp hvSc).1
      have hwD : w ∈ D := (mem_filter.mp hwSc).1
      have hD'c : (D.erase v).card = 3 * (q + 1) := by rw [card_erase_of_mem hvD, hDc]; omega
      set f := ((divOracleThree N).solve H (D.erase v) (q + 1)).1
      have hfEq : IsEqualOn H (D.erase v) 3 f := hBal3 (D.erase v) (erase_subset _ _) hD'c
      have hwD' : w ∈ D.erase v := mem_erase.mpr ⟨hvw.symm, hwD⟩
      have hcD'le3 : degIn H (D.erase v) c ≤ 3 := by
        have hsub : insert v (nbrsIn H (D.erase v) c) ⊆ nbrsIn G D c :=
          insert_subset ((mem_nbrsIn G).mpr ⟨hvD, (mem_filter.mp hvSc).2.1.symm⟩)
            (fun z hz => (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ((mem_nbrsIn H).mp hz).1, (hH_C c hcC z).mp ((mem_nbrsIn H).mp hz).2⟩)
        have hvN : v ∉ nbrsIn H (D.erase v) c := fun h => (mem_erase.mp ((mem_nbrsIn H).mp h).1).1 rfl
        have h1 := card_le_card hsub; rw [card_insert_of_notMem hvN] at h1
        have h4 := hUnmarkLe4 c hcU; unfold degIn at h4 ⊢; omega
      let col3 : Fin 3 → Fin 5 := fun j => match j with | 0 => i1 | 1 => i2 | 2 => i3
      have hcol3Inj : Function.Injective col3 := fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp [col3] at hab ⊢ <;>
          first | exact (h12 hab).elim | exact (h13 hab).elim | exact (h23 hab).elim |
            exact (h12 hab.symm).elim | exact (h13 hab.symm).elim | exact (h23 hab.symm).elim
      have hcol3In : ∀ j : Fin 3, col3 j ∈ ({i1, i2, i3} : Finset (Fin 5)) := fun j => by fin_cases j <;> simp [col3]
      cases hMissCol : findFin (fun j0 : Fin 3 => ∀ z ∈ colorClassOn (D.erase v) f j0, ¬ H.Adj c z) with
      | some wj0 =>
        obtain ⟨j0, hj0⟩ := wj0
        dsimp only
        set A_X := insert v (C.erase c)
        set P0 := colorClassOn (D.erase v) f 0
        set P1 := colorClassOn (D.erase v) f 1
        set P2 := colorClassOn (D.erase v) f 2
        let g : Fin N → Fin 5 := fun x =>
          if x ∈ S then iS else if x ∈ A_X then iX else if x = c then col3 j0 else col3 (f x)
        have hSc_eq : colorClassOn U g iS = S := by
          ext x; simp only [colorClassOn, mem_filter, U, g]
          by_cases hxS : x ∈ S
          · simp [hxS, mem_union]
          · by_cases hxAX : x ∈ A_X
            · simp [hxS, hxAX, hSX.symm]
            · by_cases hxc : x = c
              · subst x
                have hne : col3 j0 ≠ iS := by fin_cases j0 <;> simp [col3, hS1.symm, hS2.symm, hS3.symm]
                simp [hxS, hxAX, hne]
              · have hne : col3 (f x) ≠ iS := by
                  rcases FourOreTwoPayer.fin3_cover (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) (f x) with h | h | h
                  · rw [h]; exact hS1.symm
                  · rw [h]; exact hS2.symm
                  · rw [h]; exact hS3.symm
                simp [hxS, hxAX, hxc, hne]
        have hXc_eq : colorClassOn U g iX = A_X := by
          ext x; simp only [colorClassOn, mem_filter, U, g]
          by_cases hxS : x ∈ S
          · have hxNAX : x ∉ A_X := fun h => by
              rcases mem_insert.mp h with rfl | hC
              · exact Finset.disjoint_left.mp dSD hxS hvD
              · exact Finset.disjoint_left.mp dSC hxS (mem_of_mem_erase hC)
            simp [hxS, hxNAX, hSX]
          · by_cases hxAX : x ∈ A_X
            · have hxU : x ∈ S ∪ C ∪ D := by
                rcases mem_insert.mp hxAX with rfl | hC
                · exact mem_union_right _ hvD
                · exact mem_union_left _ (mem_union_right _ (mem_of_mem_erase hC))
              rw [ite_eq_right hxS, ite_eq_left hxAX]; exact iff_of_true ⟨hxU, rfl⟩ hxAX
            · by_cases hxc : x = c
              · subst x
                have hne : col3 j0 ≠ iX := by fin_cases j0 <;> simp [col3, hX1.symm, hX2.symm, hX3.symm]
                simp [hxS, hxAX, hne]
              · have hne : col3 (f x) ≠ iX := by
                  rcases FourOreTwoPayer.fin3_cover (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) (f x) with h | h | h
                  · rw [h]; exact hX1.symm
                  · rw [h]; exact hX2.symm
                  · rw [h]; exact hX3.symm
                simp [hxS, hxAX, hxc, hne]
        have hPj_eq : ∀ j : Fin 3, colorClassOn U g (col3 j) =
            if j = j0 then insert c (colorClassOn (D.erase v) f j) else colorClassOn (D.erase v) f j := fun j => by
          ext x; simp only [colorClassOn, mem_filter, U, g]
          by_cases hxS : x ∈ S
          · have hne : iS ≠ col3 j := by fin_cases j <;> simp [col3, hS1, hS2, hS3]
            have hxND : x ∉ D.erase v := fun h => Finset.disjoint_left.mp dSD hxS (mem_of_mem_erase h)
            have hxc : x ≠ c := fun e => Finset.disjoint_left.mp dSC hxS (e ▸ hcC)
            by_cases hjj0 : j = j0
            · rw [ite_eq_left hjj0, ite_eq_left hxS]; simp [hne, hxc, hxND]
            · rw [ite_eq_right hjj0, ite_eq_left hxS]; simp [hne, hxND]
          · by_cases hxAX : x ∈ A_X
            · have hne : iX ≠ col3 j := by fin_cases j <;> simp [col3, hX1, hX2, hX3]
              have hxc : x ≠ c := by rintro rfl; rcases mem_insert.mp hxAX with h | h; exact Finset.disjoint_left.mp dCD hcC (h ▸ hvD); exact (mem_erase.mp h).1 rfl
              have hxND : x ∉ D.erase v := fun h => by
                rcases mem_insert.mp hxAX with rfl | hC; exact (mem_erase.mp h).1 rfl; exact Finset.disjoint_left.mp dCD (mem_of_mem_erase hC) (mem_of_mem_erase h)
              by_cases hjj0 : j = j0
              · rw [ite_eq_left hjj0, ite_eq_right hxS, ite_eq_left hxAX]; simp [hne, hxc, hxND]
              · rw [ite_eq_right hjj0, ite_eq_right hxS, ite_eq_left hxAX]; simp [hne, hxND]
            · by_cases hxc : x = c
              · subst x
                have hcU : c ∈ S ∪ C ∪ D := mem_union_left _ (mem_union_right _ hcC)
                have hcND : c ∉ D.erase v := fun h => Finset.disjoint_left.mp dCD hcC (mem_of_mem_erase h)
                by_cases hjj0 : j = j0
                · rw [ite_eq_left hjj0, ite_eq_right hxS, ite_eq_right hxAX, ite_eq_left rfl]
                  exact iff_of_true ⟨hcU, by rw [hjj0]⟩ (mem_insert_self _ _)
                · rw [ite_eq_right hjj0, ite_eq_right hxS, ite_eq_right hxAX, ite_eq_left rfl]
                  simp [hcND, show col3 j0 ≠ col3 j from fun e => hjj0 (hcol3Inj e).symm]
              · have hxD' : x ∈ S ∪ C ∪ D ↔ x ∈ D.erase v := by
                  have hxNC : x ∉ C := fun h => hxAX (mem_insert_of_mem (mem_erase.mpr ⟨hxc, h⟩))
                  have hxv : x ≠ v := fun e => hxAX (e ▸ mem_insert_self _ _)
                  simp [mem_union, mem_erase, hxS, hxNC, hxv]
                by_cases hjj0 : j = j0
                · rw [ite_eq_left hjj0, ite_eq_right hxS, ite_eq_right hxAX, ite_eq_right hxc, hxD']; simp [hxc, hcol3Inj.eq_iff]
                · rw [ite_eq_right hjj0, ite_eq_right hxS, ite_eq_right hxAX, ite_eq_right hxc, hxD']; simp [hcol3Inj.eq_iff]
        have hIndP : ∀ j : Fin 3, IsIndep H (colorClassOn U g (col3 j)) := fun j => by
          rw [hPj_eq j]; split_ifs with hjj
          · intro a ha b hb hab
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact H.loopless.irrefl _ hab
            · exact hj0 b (hjj ▸ hb') hab
            · exact hj0 a (hjj ▸ ha') hab.symm
            · exact hfEq.1 a (mem_filter.mp ha').1 b (mem_filter.mp hb').1 hab ((mem_filter.mp ha').2.trans (mem_filter.mp hb').2.symm)
          · exact fun a ha b hb hab => hfEq.1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
        have hIndOf : ∀ col : Fin 5, IsIndep H (colorClassOn U g col) := fun col => by
          have hcov : col = iS ∨ col = iX ∨ col = col3 0 ∨ col = col3 1 ∨ col = col3 2 :=
            FourOreTwoPayer.fin5_cover hSX hS1 hS2 hS3 hX1 hX2 hX3 h12 h13 h23 col
          rcases hcov with rfl | rfl | rfl | rfl | rfl
          · rw [hSc_eq]; exact hSiH
          · rw [hXc_eq]; intro a ha b hb hab
            rcases mem_insert.mp ha with hav | ha' <;> rcases mem_insert.mp hb with hbv | hb'
            · rw [hav, hbv] at hab; exact H.loopless.irrefl _ hab
            · rw [hav] at hab; exact hNoOtherC v hvSc b hb' hab
            · rw [hbv] at hab; exact hNoOtherC v hvSc a ha' hab.symm
            · exact hCiH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
          · exact hIndP 0
          · exact hIndP 1
          · exact hIndP 2
        have hgP : IsProperOn H U 5 g := proper_of_indep_classes' H U g hIndOf
        have hcNotD' : ∀ j, c ∉ colorClassOn (D.erase v) f j := fun j h => Finset.disjoint_left.mp dCD hcC (mem_of_mem_erase (mem_filter.mp h).1)
        have hvNC : v ∉ C.erase c := fun h => Finset.disjoint_left.mp dCD (mem_of_mem_erase h) hvD
        have hgw : g w = col3 (f w) := by
          have hwNS : w ∉ S := Finset.disjoint_right.mp dSD hwD
          have hwNAX : w ∉ A_X := fun h => by
            rcases mem_insert.mp h with h1 | hC
            · exact hvw h1.symm
            · exact Finset.disjoint_left.mp dCD (mem_of_mem_erase hC) hwD
          have hwc : w ≠ c := fun e => Finset.disjoint_left.mp dCD hcC (e ▸ hwD)
          simp [g, hwNS, hwNAX, hwc]
        refine ⟨hcol3In j0, hcol3In (f w), hgP, hSc_eq,
          by rw [hXc_eq, card_insert_of_notMem hvNC, card_erase_of_mem hcC, hCc]; omega,
          by rw [hPj_eq j0, ite_eq_left rfl, card_insert_of_notMem (hcNotD' j0), equalOn_class_card (by decide) hD'c hfEq j0],
          fun j hj hjne => ?_,
          hXc_eq.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hcm0, hm0C⟩), hm0S, hwD, hgw, hwD3, hHitC w hwD, fun u hu hwu => ?_⟩
        · have hex : ∃ k : Fin 3, j = col3 k := by
            rcases mem_insert.mp hj with rfl | h1; exact ⟨0, rfl⟩
            rcases mem_insert.mp h1 with rfl | h2; exact ⟨1, rfl⟩
            exact ⟨2, (mem_singleton.mp h2)⟩
          obtain ⟨k, rfl⟩ := hex
          have hkne : k ≠ j0 := fun e => hjne (congrArg col3 e)
          rw [hPj_eq k, ite_eq_right hkne]; exact equalOn_class_card (by decide) hD'c hfEq k
        · rw [hXc_eq] at hu
          rcases mem_insert.mp hu with rfl | huC
          · exact hvwNA hwu.symm
          · exact hNoOtherC w hwSc u huC hwu
      | none =>
        dsimp only
        have hMissCol : ∀ j0 : Fin 3, ∃ z ∈ colorClassOn (D.erase v) f j0, H.Adj c z := fun j0 => by
          by_contra hn; push Not at hn; exact (findFin_eq_none_iff _).mp hMissCol j0 hn
        have hEach1 : ∀ j : Fin 3, (nbrsIn H (colorClassOn (D.erase v) f j) c).card = 1 := fun j => by
          have hge1 : ∀ k : Fin 3, 1 ≤ (nbrsIn H (colorClassOn (D.erase v) f k) c).card := fun k => by
            obtain ⟨z, hz, hcz⟩ := hMissCol k; exact card_pos.mpr ⟨z, (mem_nbrsIn H).mpr ⟨hz, hcz⟩⟩
          have hsum : (nbrsIn H (colorClassOn (D.erase v) f 0) c).card +
              (nbrsIn H (colorClassOn (D.erase v) f 1) c).card +
              (nbrsIn H (colorClassOn (D.erase v) f 2) c).card = degIn H (D.erase v) c := by
            have hd01 : Disjoint (nbrsIn H (colorClassOn (D.erase v) f 0) c) (nbrsIn H (colorClassOn (D.erase v) f 1) c) :=
              Finset.disjoint_left.mpr fun z a b => (by decide : (0 : Fin 3) ≠ 1) ((mem_filter.mp ((mem_nbrsIn H).mp a).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn H).mp b).1).2)
            have hd012 : Disjoint (nbrsIn H (colorClassOn (D.erase v) f 0) c ∪ nbrsIn H (colorClassOn (D.erase v) f 1) c)
                (nbrsIn H (colorClassOn (D.erase v) f 2) c) := Finset.disjoint_left.mpr fun z a b => by
              rcases mem_union.mp a with h | h
              · exact (by decide : (0 : Fin 3) ≠ 2) ((mem_filter.mp ((mem_nbrsIn H).mp h).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn H).mp b).1).2)
              · exact (by decide : (1 : Fin 3) ≠ 2) ((mem_filter.mp ((mem_nbrsIn H).mp h).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn H).mp b).1).2)
            have hU3 : nbrsIn H (colorClassOn (D.erase v) f 0) c ∪ nbrsIn H (colorClassOn (D.erase v) f 1) c ∪
                nbrsIn H (colorClassOn (D.erase v) f 2) c = nbrsIn H (D.erase v) c := by
              ext z; simp only [mem_union, mem_nbrsIn, colorClassOn, mem_filter]
              constructor
              · rintro ((⟨⟨h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) | ⟨⟨h1, _⟩, h2⟩) <;> exact ⟨h1, h2⟩
              · rintro ⟨h1, h2⟩
                rcases FourOreTwoPayer.fin3_cover (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) (f z) with h | h | h
                · exact Or.inl (Or.inl ⟨⟨h1, h⟩, h2⟩)
                · exact Or.inl (Or.inr ⟨⟨h1, h⟩, h2⟩)
                · exact Or.inr ⟨⟨h1, h⟩, h2⟩
            unfold degIn; rw [← hU3, card_union_of_disjoint hd012, card_union_of_disjoint hd01]
          have h0 := hge1 0; have h1 := hge1 1; have h2 := hge1 2
          rcases FourOreTwoPayer.fin3_cover (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) j with rfl | rfl | rfl <;> omega
        have hcwH : H.Adj c w := (hH_C c hcC w).mpr (mem_filter.mp hwSc).2.1.symm
        have hcOnlyW : ∀ z ∈ (colorClassOn (D.erase v) f (f w)).erase w, ¬ H.Adj c z := fun z hz hcz =>
          (mem_erase.mp hz).1 (card_le_one.mp (by have := hEach1 (f w); omega)
            z ((mem_nbrsIn H).mpr ⟨mem_of_mem_erase hz, hcz⟩) w ((mem_nbrsIn H).mpr ⟨mem_filter.mpr ⟨hwD', rfl⟩, hcwH⟩))
        set Dmod := insert c ((D.erase v).erase w)
        let f' : Fin N → Fin 3 := Function.update f c (f w)
        have hDmodC : Dmod.card = 3 * (q + 1) := by
          have hcND : c ∉ (D.erase v).erase w := fun h => Finset.disjoint_left.mp dCD hcC (mem_of_mem_erase (mem_of_mem_erase h))
          rw [card_insert_of_notMem hcND, card_erase_of_mem hwD', hD'c]; omega
        have hf'Eq : IsEqualOn H Dmod 3 f' := by
          have hCl : ∀ j : Fin 3, colorClassOn Dmod f' j =
              if j = f w then insert c ((colorClassOn (D.erase v) f j).erase w) else colorClassOn (D.erase v) f j := fun j => by
            ext z; simp only [Dmod, colorClassOn, mem_filter, mem_insert, mem_erase, f', Function.update]
            by_cases hj : j = f w
            · by_cases hzc : z = c
              · simp [hj, hzc]
              · by_cases hzw : z = w
                · simp [hj, hzw]
                · simp [hj, hzc, hzw]
            · by_cases hzc : z = c
              · simp [hj, hzc, Ne.symm hj, show c ∉ D from Finset.disjoint_left.mp dCD hcC]
              · by_cases hzw : z = w
                · simp [hj, hzw, Ne.symm hj]
                · simp [hj, hzc, hzw]
          refine ⟨proper_of_indep_classes' H Dmod f' fun j => ?_, fun a b => ?_⟩
          · rw [hCl j]; split_ifs with hj
            · subst hj; intro x hx y hy hxy
              rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
              · exact H.loopless.irrefl _ hxy
              · exact hcOnlyW y hy' hxy
              · exact hcOnlyW x hx' hxy.symm
              · exact hfEq.1 x (mem_filter.mp (mem_of_mem_erase hx')).1 y (mem_filter.mp (mem_of_mem_erase hy')).1 hxy
                  ((mem_filter.mp (mem_of_mem_erase hx')).2.trans (mem_filter.mp (mem_of_mem_erase hy')).2.symm)
            · exact fun x hx y hy hxy => hfEq.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
          · have hcs : ∀ j : Fin 3, (colorClassOn Dmod f' j).card = q + 1 := fun j => by
              rw [hCl j]; split_ifs with hj
              · subst hj
                have hcN : c ∉ (colorClassOn (D.erase v) f (f w)).erase w := fun h => Finset.disjoint_left.mp dCD hcC (mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase h)).1)
                have hwCl : w ∈ colorClassOn (D.erase v) f (f w) := mem_filter.mpr ⟨hwD', rfl⟩
                rw [card_insert_of_notMem hcN, card_erase_of_mem hwCl, equalOn_class_card (by decide) hD'c hfEq (f w)]; omega
              · exact equalOn_class_card (by decide) hD'c hfEq j
            rw [hcs a, hcs b]
        have hm0NS : m0 ∉ S := Finset.disjoint_right.mp dSC hm0C
        have hwNC : w ∉ (C.erase c).erase m0 := fun h => Finset.disjoint_left.mp dCD (mem_of_mem_erase (mem_of_mem_erase h)) hwD
        have hvNC : v ∉ insert w ((C.erase c).erase m0) := by simp only [mem_insert]; rintro (rfl | h); exact hvw rfl; exact Finset.disjoint_left.mp dCD (mem_of_mem_erase (mem_of_mem_erase h)) hvD
        exact hEqFrom5 (A_S := insert m0 S) (A_X := insert v (insert w ((C.erase c).erase m0))) (D' := Dmod) (f := f')
          (by ext z; simp only [Dmod, U, mem_union, mem_insert, mem_erase]
              by_cases hzm : z = m0; subst z; simp [hm0C]; by_cases hzc : z = c; subst z; simp [hcC]
              by_cases hzv : z = v; subst z; simp [hvD]; by_cases hzw : z = w; subst z; simp [hwD]; simp [hzm, hzc, hzv, hzw])
          (subset_insert _ _)
          (Finset.disjoint_left.mpr fun z h1 h2 => by
            simp only [mem_insert] at h1 h2
            rcases h1 with rfl | hS <;> rcases h2 with rfl | (rfl | hC)
            · exact Finset.disjoint_left.mp dCD hm0C hvD
            · exact Finset.disjoint_left.mp dCD hm0C hwD
            · exact (mem_erase.mp hC).1 rfl
            · exact Finset.disjoint_left.mp dSD hS hvD
            · exact Finset.disjoint_left.mp dSD hS hwD
            · exact Finset.disjoint_left.mp dSC hS (mem_of_mem_erase (mem_of_mem_erase hC)))
          (Finset.disjoint_left.mpr fun z h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hD
            · exact hcm0 rfl
            · exact Finset.disjoint_left.mp dCD hm0C (mem_of_mem_erase (mem_of_mem_erase hD))
            · exact Finset.disjoint_left.mp dSC hS hcC
            · exact Finset.disjoint_left.mp dSD hS (mem_of_mem_erase (mem_of_mem_erase hD)))
          (Finset.disjoint_left.mpr fun z h1 h2 => by
            simp only [Dmod, mem_insert] at h1 h2
            rcases h1 with rfl | (rfl | hC) <;> rcases h2 with rfl | hD
            · exact Finset.disjoint_left.mp dCD hcC hvD
            · exact (mem_erase.mp (mem_of_mem_erase hD)).1 rfl
            · exact Finset.disjoint_left.mp dCD hcC hwD
            · exact (mem_erase.mp hD).1 rfl
            · exact (mem_erase.mp (mem_of_mem_erase hC)).1 rfl
            · exact Finset.disjoint_left.mp dCD (mem_of_mem_erase (mem_of_mem_erase hC)) (mem_of_mem_erase (mem_of_mem_erase hD)))
          (fun a ha b hb hab => by
            rcases mem_insert.mp ha with ham0 | ha' <;> rcases mem_insert.mp hb with hbm0 | hb'
            · rw [ham0, hbm0] at hab; exact H.loopless.irrefl _ hab
            · rw [ham0] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', (hH_C m0 hm0C b).mp hab⟩⟩; unfold degIn at hm0S; omega
            · rw [hbm0] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', (hH_C m0 hm0C a).mp hab.symm⟩⟩; unfold degIn at hm0S; omega
            · exact hSiH a ha' b hb' hab)
          (fun a ha b hb hab => by
            rcases mem_insert.mp ha with hav | ha1 <;> rcases mem_insert.mp hb with hbv | hb1
            · rw [hav, hbv] at hab; exact H.loopless.irrefl _ hab
            · rw [hav] at hab
              rcases mem_insert.mp hb1 with hbw | hb2
              · rw [hbw] at hab; exact hvwNA hab
              · exact hNoOtherC v hvSc b (mem_of_mem_erase hb2) hab
            · rw [hbv] at hab
              rcases mem_insert.mp ha1 with haw | ha2
              · rw [haw] at hab; exact hvwNA hab.symm
              · exact hNoOtherC v hvSc a (mem_of_mem_erase ha2) hab.symm
            · rcases mem_insert.mp ha1 with haw | ha2 <;> rcases mem_insert.mp hb1 with hbw | hb2
              · rw [haw, hbw] at hab; exact H.loopless.irrefl _ hab
              · rw [haw] at hab; exact hNoOtherC w hwSc b (mem_of_mem_erase hb2) hab
              · rw [hbw] at hab; exact hNoOtherC w hwSc a (mem_of_mem_erase ha2) hab.symm
              · exact hCiH a (mem_of_mem_erase (mem_of_mem_erase ha2)) b (mem_of_mem_erase (mem_of_mem_erase hb2)) hab)
          (by rw [card_insert_of_notMem hm0NS]; omega)
          (by have hCge2 : 2 ≤ C.card := one_lt_card.mpr ⟨c, hcC, m0, hm0C, hcm0.symm⟩
              rw [card_insert_of_notMem hvNC, card_insert_of_notMem hwNC, card_erase_of_mem (mem_erase.mpr ⟨hcm0, hm0C⟩), card_erase_of_mem hcC, hCc]; omega)
          hDmodC hf'Eq
    | none =>
    dsimp only
    have hPref : ∀ v ∈ Sc, ∀ w ∈ Sc, v ≠ w → ¬ H.Adj v w → degIn H D w ≠ 3 := fun v hv w hw hne hna h3 =>
      (findFin2_eq_none_iff _).mp hPref v w ⟨hv, hw, hne, hna, h3⟩
    -- ==================== CASE B: NONADJACENT SOLO PAIR `v, w ∈ Sc` (NO `deg_D = 3` PREF) → BALANCE `(D \ {v, w}) + c`! ====================
    cases hPair : findFin2 (fun v w => v ∈ Sc ∧ w ∈ Sc ∧ v ≠ w ∧ ¬ H.Adj v w) with
    | some wvw =>
      obtain ⟨⟨v, w⟩, hvSc, hwSc, hvw, hvwNA⟩ := wvw
      dsimp only
      dsimp only at hvSc hwSc hvw hvwNA
      have hvD : v ∈ D := (mem_filter.mp hvSc).1
      have hwD : w ∈ D := (mem_filter.mp hwSc).1
      set Dmod := insert c ((D.erase v).erase w)
      have hcND : c ∉ (D.erase v).erase w := fun h => Finset.disjoint_left.mp dCD hcC (mem_of_mem_erase (mem_of_mem_erase h))
      have hDmodC : Dmod.card = 3 * (q + 1) := by
        rw [card_insert_of_notMem hcND, card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hwD⟩), card_erase_of_mem hvD, hDc]; omega
      -- `degIn H Dmod c ≤ 2` (since `c` lost `v, w` from `≤ 4` neighbors in `D`), and every `u ∈ Dmod \ {c}` has `degIn H Dmod u ≤ 3`!
      have hcDeg2 : degIn H Dmod c ≤ 2 := by
        have hsub : insert v (insert w (nbrsIn H Dmod c)) ⊆ nbrsIn G D c :=
          insert_subset ((mem_nbrsIn G).mpr ⟨hvD, (mem_filter.mp hvSc).2.1.symm⟩)
            (insert_subset ((mem_nbrsIn G).mpr ⟨hwD, (mem_filter.mp hwSc).2.1.symm⟩)
              (fun z hz => by
                obtain ⟨hzM, hcz⟩ := (mem_nbrsIn H).mp hz
                rcases mem_insert.mp hzM with rfl | hzE
                · exact (H.loopless.irrefl _ hcz).elim
                · exact (mem_nbrsIn G).mpr ⟨mem_of_mem_erase (mem_of_mem_erase hzE), (hH_C c hcC z).mp hcz⟩))
        have hwN : w ∉ nbrsIn H Dmod c := fun h => by
          rcases mem_insert.mp ((mem_nbrsIn H).mp h).1 with h1 | h2
          · exact Finset.disjoint_left.mp dCD hcC (h1 ▸ hwD)
          · exact (mem_erase.mp h2).1 rfl
        have hvN : v ∉ insert w (nbrsIn H Dmod c) := by
          simp only [mem_insert]
          rintro (rfl | h); exact hvw rfl
          rcases mem_insert.mp ((mem_nbrsIn H).mp h).1 with h1 | h2
          · exact Finset.disjoint_left.mp dCD hcC (h1 ▸ hvD)
          · exact (mem_erase.mp (mem_of_mem_erase h2)).1 rfl
        have h1 := card_le_card hsub; rw [card_insert_of_notMem hvN, card_insert_of_notMem hwN] at h1
        have h4 := hUnmarkLe4 c hcU; unfold degIn at h4 ⊢; omega
      have hDegMod3 : ∀ u ∈ Dmod, degIn H Dmod u ≤ 3 := fun u hu => by
        rcases mem_insert.mp hu with rfl | huE
        · omega
        · have huD : u ∈ D := mem_of_mem_erase (mem_of_mem_erase huE)
          by_cases huc : H.Adj u c
          · by_cases hu3 : degIn H D u = 3
            · -- By `degIn H C u + degIn H D u ≤ 4`, `u` is a solo at `c`, so by failed `hPref`, `u` sees `v` AND `w`!
              have huC1 : degIn G C u = 1 := by
                have hEq : nbrsIn H C u = nbrsIn G C u := by ext z; simp only [mem_nbrsIn]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ((hH_C z h1 u).mp h2.symm).symm⟩, fun ⟨h1, h2⟩ => ⟨h1, ((hH_C z h1 u).mpr h2.symm).symm⟩⟩
                have h1 := hHitC u huD; have h2 := (hDspec u huD).2; unfold degIn at h1 h2 hu3 ⊢; rw [hEq] at h2; omega
              have huSc : u ∈ Sc := mem_filter.mpr ⟨huD, ((hH_C c hcC u).mp huc.symm).symm, huC1⟩
              have huv : H.Adj v u := by by_contra hna; exact hPref v hvSc u huSc (mem_erase.mp (mem_of_mem_erase huE)).1.symm hna hu3
              have huw : H.Adj w u := by by_contra hna; exact hPref w hwSc u huSc (mem_erase.mp huE).1.symm hna hu3
              have hsub : nbrsIn H Dmod u ⊆ insert c (((nbrsIn H D u).erase v).erase w) := fun z hz => by
                obtain ⟨hzM, huz⟩ := (mem_nbrsIn H).mp hz
                rcases mem_insert.mp hzM with rfl | hzE
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hzE).1, mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hzE)).1,
                    (mem_nbrsIn H).mpr ⟨mem_of_mem_erase (mem_of_mem_erase hzE), huz⟩⟩⟩)
              have hvIn : v ∈ nbrsIn H D u := (mem_nbrsIn H).mpr ⟨hvD, huv.symm⟩
              have hwIn : w ∈ (nbrsIn H D u).erase v := mem_erase.mpr ⟨hvw.symm, (mem_nbrsIn H).mpr ⟨hwD, huw.symm⟩⟩
              have h1 := (card_le_card hsub).trans (card_insert_le _ _)
              rw [card_erase_of_mem hwIn, card_erase_of_mem hvIn] at h1
              unfold degIn at hu3 ⊢; omega
            · have hle2 : degIn H D u ≤ 2 := by have := hD3 u huD; omega
              have hsub : nbrsIn H Dmod u ⊆ insert c (nbrsIn H D u) := fun z hz => by
                obtain ⟨hzM, huz⟩ := (mem_nbrsIn H).mp hz
                rcases mem_insert.mp hzM with rfl | hzE; exact mem_insert_self _ _
                exact mem_insert_of_mem ((mem_nbrsIn H).mpr ⟨mem_of_mem_erase (mem_of_mem_erase hzE), huz⟩)
              exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by unfold degIn at hle2; omega))
          · have hsub : nbrsIn H Dmod u ⊆ nbrsIn H D u := fun z hz => by
              obtain ⟨hzM, huz⟩ := (mem_nbrsIn H).mp hz
              rcases mem_insert.mp hzM with rfl | hzE; exact (huc huz).elim
              exact (mem_nbrsIn H).mpr ⟨mem_of_mem_erase (mem_of_mem_erase hzE), huz⟩
            exact (card_le_card hsub).trans (hD3 u huD)
      -- Neither `K_4` nor `K_{3,3}` can contain `c` (since `degIn H Dmod c ≤ 2`) or lie in `(D.erase v).erase w ⊆ D`!
      have hNoClMod : NoClique H Dmod 3 := fun Q hQ => by
        by_cases hcQ : c ∈ Q
        · have h3 := (cliqueComp_closed H hDegMod3 hQ).1 c hcQ
          have hle := (degIn_mono H hQ.1 c).trans hcDeg2; omega
        · exact hNoCl Q ⟨fun z hz => by
            rcases mem_insert.mp (hQ.1 hz) with rfl | hE; exact (hcQ hz).elim; exact mem_of_mem_erase (mem_of_mem_erase hE), hQ.2⟩
      have hNoBicMod : NoBiclique H Dmod 3 := fun Q hQ => by
        by_cases hcQ : c ∈ Q
        · have h3 := (bicliqueComp_closed H (by decide) hDegMod3 hQ).2.1 c hcQ
          have hle := (degIn_mono H hQ.1 c).trans hcDeg2; omega
        · exact hNoBic Q ⟨fun z hz => by
            rcases mem_insert.mp (hQ.1 hz) with rfl | hE; exact (hcQ hz).elim; exact mem_of_mem_erase (mem_of_mem_erase hE), hQ.2⟩
      have hfEq := (divOracleThree N).spec H Dmod (q + 1) hDmodC hDegMod3 hNoClMod (fun _ => hNoBicMod)
      have hm0NS : m0 ∉ S := Finset.disjoint_right.mp dSC hm0C
      have hwNC : w ∉ (C.erase c).erase m0 := fun h => Finset.disjoint_left.mp dCD (mem_of_mem_erase (mem_of_mem_erase h)) hwD
      have hvNC : v ∉ insert w ((C.erase c).erase m0) := by simp only [mem_insert]; rintro (rfl | h); exact hvw rfl; exact Finset.disjoint_left.mp dCD (mem_of_mem_erase (mem_of_mem_erase h)) hvD
      exact hEqFrom5 (A_S := insert m0 S) (A_X := insert v (insert w ((C.erase c).erase m0))) (D' := Dmod)
        (f := ((divOracleThree N).solve H Dmod (q + 1)).1)
        (by ext z; simp only [Dmod, U, mem_union, mem_insert, mem_erase]
            by_cases hzm : z = m0; subst z; simp [hm0C]; by_cases hzc : z = c; subst z; simp [hcC]
            by_cases hzv : z = v; subst z; simp [hvD]; by_cases hzw : z = w; subst z; simp [hwD]; simp [hzm, hzc, hzv, hzw])
        (subset_insert _ _)
        (Finset.disjoint_left.mpr fun z h1 h2 => by
          simp only [mem_insert] at h1 h2
          rcases h1 with rfl | hS <;> rcases h2 with rfl | (rfl | hC)
          · exact Finset.disjoint_left.mp dCD hm0C hvD
          · exact Finset.disjoint_left.mp dCD hm0C hwD
          · exact (mem_erase.mp hC).1 rfl
          · exact Finset.disjoint_left.mp dSD hS hvD
          · exact Finset.disjoint_left.mp dSD hS hwD
          · exact Finset.disjoint_left.mp dSC hS (mem_of_mem_erase (mem_of_mem_erase hC)))
        (Finset.disjoint_left.mpr fun z h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hD
          · exact hcm0 rfl
          · exact Finset.disjoint_left.mp dCD hm0C (mem_of_mem_erase (mem_of_mem_erase hD))
          · exact Finset.disjoint_left.mp dSC hS hcC
          · exact Finset.disjoint_left.mp dSD hS (mem_of_mem_erase (mem_of_mem_erase hD)))
        (Finset.disjoint_left.mpr fun z h1 h2 => by
          simp only [Dmod, mem_insert] at h1 h2
          rcases h1 with rfl | (rfl | hC) <;> rcases h2 with rfl | hD
          · exact Finset.disjoint_left.mp dCD hcC hvD
          · exact (mem_erase.mp (mem_of_mem_erase hD)).1 rfl
          · exact Finset.disjoint_left.mp dCD hcC hwD
          · exact (mem_erase.mp hD).1 rfl
          · exact (mem_erase.mp (mem_of_mem_erase hC)).1 rfl
          · exact Finset.disjoint_left.mp dCD (mem_of_mem_erase (mem_of_mem_erase hC)) (mem_of_mem_erase (mem_of_mem_erase hD)))
        (fun a ha b hb hab => by
          rcases mem_insert.mp ha with ham0 | ha' <;> rcases mem_insert.mp hb with hbm0 | hb'
          · rw [ham0, hbm0] at hab; exact H.loopless.irrefl _ hab
          · rw [ham0] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', (hH_C m0 hm0C b).mp hab⟩⟩; unfold degIn at hm0S; omega
          · rw [hbm0] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', (hH_C m0 hm0C a).mp hab.symm⟩⟩; unfold degIn at hm0S; omega
          · exact hSiH a ha' b hb' hab)
        (fun a ha b hb hab => by
          rcases mem_insert.mp ha with hav | ha1 <;> rcases mem_insert.mp hb with hbv | hb1
          · rw [hav, hbv] at hab; exact H.loopless.irrefl _ hab
          · rw [hav] at hab
            rcases mem_insert.mp hb1 with hbw | hb2
            · rw [hbw] at hab; exact hvwNA hab
            · exact hNoOtherC v hvSc b (mem_of_mem_erase hb2) hab
          · rw [hbv] at hab
            rcases mem_insert.mp ha1 with haw | ha2
            · rw [haw] at hab; exact hvwNA hab.symm
            · exact hNoOtherC v hvSc a (mem_of_mem_erase ha2) hab.symm
          · rcases mem_insert.mp ha1 with haw | ha2 <;> rcases mem_insert.mp hb1 with hbw | hb2
            · rw [haw, hbw] at hab; exact H.loopless.irrefl _ hab
            · rw [haw] at hab; exact hNoOtherC w hwSc b (mem_of_mem_erase hb2) hab
            · rw [hbw] at hab; exact hNoOtherC w hwSc a (mem_of_mem_erase ha2) hab.symm
            · exact hCiH a (mem_of_mem_erase (mem_of_mem_erase ha2)) b (mem_of_mem_erase (mem_of_mem_erase hb2)) hab)
        (by rw [card_insert_of_notMem hm0NS]; omega)
        (by have hCge2 : 2 ≤ C.card := one_lt_card.mpr ⟨c, hcC, m0, hm0C, hcm0.symm⟩
            rw [card_insert_of_notMem hvNC, card_insert_of_notMem hwNC, card_erase_of_mem (mem_erase.mpr ⟨hcm0, hm0C⟩), card_erase_of_mem hcC, hCc]; omega)
        hDmodC hfEq
    | none =>
    dsimp only
    -- ==================== CASE C: ALL SOLOS AT `c` FORM A TRIANGLE `{v1, v2, v3}` → 4-CLIQUE REDUCTION + LIFT! ====================
    have hPair : ∀ v ∈ Sc, ∀ w ∈ Sc, v ≠ w → H.Adj v w := fun v hv w hw hne => by
      by_contra hna; exact (findFin2_eq_none_iff _).mp hPair v w ⟨hv, hw, hne, hna⟩
    cases hfv1 : findFin (fun v1 => v1 ∈ Sc) with
    | none =>
        exfalso; obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < Sc.card)
        exact (findFin_eq_none_iff _).mp hfv1 x0 hx0
    | some wv1 =>
    obtain ⟨v1, hv1S⟩ := wv1
    dsimp only
    cases hfv2 : findFin (fun v2 => v2 ∈ Sc.erase v1) with
    | none =>
        exfalso; obtain ⟨x0, hx0⟩ := card_pos.mp (by rw [card_erase_of_mem hv1S]; omega : 0 < (Sc.erase v1).card)
        exact (findFin_eq_none_iff _).mp hfv2 x0 hx0
    | some wv2 =>
    obtain ⟨v2, hv2S'⟩ := wv2
    dsimp only
    have hv12ne : v1 ≠ v2 := (mem_erase.mp hv2S').1.symm; have hv2S := mem_of_mem_erase hv2S'
    cases hfv3 : findFin (fun v3 => v3 ∈ (Sc.erase v1).erase v2) with
    | none =>
        exfalso; obtain ⟨x0, hx0⟩ := card_pos.mp (by rw [card_erase_of_mem hv2S', card_erase_of_mem hv1S]; omega : 0 < ((Sc.erase v1).erase v2).card)
        exact (findFin_eq_none_iff _).mp hfv3 x0 hx0
    | some wv3 =>
    obtain ⟨v3, hv3S'⟩ := wv3
    dsimp only
    have hv23ne : v2 ≠ v3 := (mem_erase.mp hv3S').1.symm
    have hv13ne : v1 ≠ v3 := (mem_erase.mp (mem_of_mem_erase hv3S')).1.symm
    have hv3S := mem_of_mem_erase (mem_of_mem_erase hv3S')
    have hv1D := (mem_filter.mp hv1S).1; have hv2D := (mem_filter.mp hv2S).1; have hv3D := (mem_filter.mp hv3S).1
    have h12H : H.Adj v1 v2 := hPair v1 hv1S v2 hv2S hv12ne
    have h13H : H.Adj v1 v3 := hPair v1 hv1S v3 hv3S hv13ne
    have h23H : H.Adj v2 v3 := hPair v2 hv2S v3 hv3S hv23ne
    set C' := C.erase c
    set D' := ((D.erase v1).erase v2).erase v3
    set U' := S ∪ C' ∪ D'
    have hD'sub : D' ⊆ D := Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _))
    have hcPort1 : (nbrsIn H D' c).card ≤ 1 := by
      have hsub : nbrsIn H D' c ⊆ (((nbrsIn G D c).erase v1).erase v2).erase v3 := fun z hz => by
        obtain ⟨hzD', hcz⟩ := (mem_nbrsIn H).mp hz
        exact mem_erase.mpr ⟨(mem_erase.mp hzD').1, mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hzD')).1,
          mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hzD'))).1,
            (mem_nbrsIn G).mpr ⟨hD'sub hzD', (hH_C c hcC z).mp hcz⟩⟩⟩⟩
      have h1 : v1 ∈ nbrsIn G D c := (mem_nbrsIn G).mpr ⟨hv1D, (mem_filter.mp hv1S).2.1.symm⟩
      have h2 : v2 ∈ (nbrsIn G D c).erase v1 := mem_erase.mpr ⟨hv12ne.symm, (mem_nbrsIn G).mpr ⟨hv2D, (mem_filter.mp hv2S).2.1.symm⟩⟩
      have h3 : v3 ∈ ((nbrsIn G D c).erase v1).erase v2 := mem_erase.mpr ⟨hv23ne.symm, mem_erase.mpr ⟨hv13ne.symm, (mem_nbrsIn G).mpr ⟨hv3D, (mem_filter.mp hv3S).2.1.symm⟩⟩⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem h3, card_erase_of_mem h2, card_erase_of_mem h1] at hle
      have h4 := hUnmarkLe4 c hcU; unfold degIn at h4; omega
    have hvPort1 : ∀ (v a b : Fin N), v ∈ Sc → a ∈ D → b ∈ D → a ∉ D' → b ∉ D' → a ≠ b → H.Adj v a → H.Adj v b →
        (nbrsIn H D' v).card ≤ 1 := fun v a b hvS haD hbD haN hbN hab hva hvb => by
      have hsub : insert a (insert b (nbrsIn H D' v)) ⊆ nbrsIn H D v :=
        insert_subset ((mem_nbrsIn H).mpr ⟨haD, hva⟩) (insert_subset ((mem_nbrsIn H).mpr ⟨hbD, hvb⟩)
          (fun z hz => (mem_nbrsIn H).mpr ⟨hD'sub ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩))
      have hbN' : b ∉ nbrsIn H D' v := fun h => hbN ((mem_nbrsIn H).mp h).1
      have haN' : a ∉ insert b (nbrsIn H D' v) := by simp only [mem_insert]; rintro (rfl | h); exact hab rfl; exact haN ((mem_nbrsIn H).mp h).1
      have hle := card_le_card hsub; rw [card_insert_of_notMem haN', card_insert_of_notMem hbN'] at hle
      have h3 := hD3 v (mem_filter.mp hvS).1; unfold degIn at h3; omega
    have hv1N : v1 ∉ D' := fun h => (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase h))).1 rfl
    have hv2N : v2 ∉ D' := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
    have hv3N : v3 ∉ D' := fun h => (mem_erase.mp h).1 rfl
    have hp1le1 : (nbrsIn H D' v1).card ≤ 1 := hvPort1 v1 v2 v3 hv1S hv2D hv3D hv2N hv3N hv23ne h12H h13H
    have hp2le1 : (nbrsIn H D' v2).card ≤ 1 := hvPort1 v2 v1 v3 hv2S hv1D hv3D hv1N hv3N hv13ne h12H.symm h23H
    have hp3le1 : (nbrsIn H D' v3).card ≤ 1 := hvPort1 v3 v1 v2 hv3S hv1D hv2D hv1N hv2N hv12ne h13H.symm h23H.symm
    let vs : Fin 4 → Fin N := fun i => match i with | 0 => c | 1 => v1 | 2 => v2 | 3 => v3
    let cols : Fin 4 → Fin 5 := fun j => match j with | 0 => iX | 1 => i1 | 2 => i2 | 3 => i3
    have hVsInj : Function.Injective vs := fun a b hab => by
      have hcv1 : c ≠ v1 := fun e => Finset.disjoint_left.mp dCD hcC (e ▸ hv1D)
      have hcv2 : c ≠ v2 := fun e => Finset.disjoint_left.mp dCD hcC (e ▸ hv2D)
      have hcv3 : c ≠ v3 := fun e => Finset.disjoint_left.mp dCD hcC (e ▸ hv3D)
      fin_cases a <;> fin_cases b <;> simp [vs] at hab ⊢ <;>
        first | exact (hcv1 hab).elim | exact (hcv2 hab).elim | exact (hcv3 hab).elim |
          exact (hv12ne hab).elim | exact (hv13ne hab).elim | exact (hv23ne hab).elim |
          exact (hcv1 hab.symm).elim | exact (hcv2 hab.symm).elim | exact (hcv3 hab.symm).elim |
          exact (hv12ne hab.symm).elim | exact (hv13ne hab.symm).elim | exact (hv23ne hab.symm).elim
    have hColsInj : Function.Injective cols := fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp [cols] at hab ⊢ <;>
        first | exact (hX1 hab).elim | exact (hX2 hab).elim | exact (hX3 hab).elim |
          exact (h12 hab).elim | exact (h13 hab).elim | exact (h23 hab).elim |
          exact (hX1 hab.symm).elim | exact (hX2 hab.symm).elim | exact (hX3 hab.symm).elim |
          exact (h12 hab.symm).elim | exact (h13 hab.symm).elim | exact (h23 hab.symm).elim
    have hiSNeCols : ∀ j : Fin 4, iS ≠ cols j := fun j => by fin_cases j; exact hSX; exact hS1; exact hS2; exact hS3
    have hNotU' : ∀ i : Fin 4, vs i ∉ U' := fun i => by
      fin_cases i
      · simp only [vs, U', C', D', mem_union, mem_erase, not_or]
        exact ⟨⟨Finset.disjoint_right.mp dSC hcC, fun h => h.1 rfl⟩, fun h => Finset.disjoint_left.mp dCD hcC h.2.2.2⟩
      · simp only [vs, U', C', D', mem_union, mem_erase, not_or]
        exact ⟨⟨Finset.disjoint_right.mp dSD hv1D, fun h => Finset.disjoint_left.mp dCD h.2 hv1D⟩, fun h => h.2.2.1 rfl⟩
      · simp only [vs, U', C', D', mem_union, mem_erase, not_or]
        exact ⟨⟨Finset.disjoint_right.mp dSD hv2D, fun h => Finset.disjoint_left.mp dCD h.2 hv2D⟩, fun h => h.2.1 rfl⟩
      · simp only [vs, U', C', D', mem_union, mem_erase, not_or]
        exact ⟨⟨Finset.disjoint_right.mp dSD hv3D, fun h => Finset.disjoint_left.mp dCD h.2 hv3D⟩, fun h => h.1 rfl⟩
    have hUeq : insert (vs 0) (insert (vs 1) (insert (vs 2) (insert (vs 3) U'))) = U := by
      ext x; simp only [vs, U', U, C', D', mem_insert, mem_union, mem_erase]
      by_cases h0 : x = c; · subst x; simp [hcC]
      · by_cases h1 : x = v1; · subst x; simp [hv1D]
        · by_cases h2 : x = v2; · subst x; simp [hv2D]
          · by_cases h3 : x = v3; · subst x; simp [hv3D]
            · simp [h0, h1, h2, h3]
    have hPortInD' : ∀ (g' : Fin N → Fin 5), S ⊆ colorClassOn U' g' iS →
        ∀ i : Fin 4, ∀ u ∈ nbrsIn H U' (vs i), (∃ k : Fin 4, g' u = cols k) → u ∈ nbrsIn H D' (vs i) := fun g' hSin i u hu ⟨k, hgk⟩ => by
      obtain ⟨huU', hvu⟩ := (mem_nbrsIn H).mp hu
      rcases mem_union.mp huU' with huSC | huD'
      · rcases mem_union.mp huSC with huS | huC'
        · exact (hiSNeCols k ((mem_filter.mp (hSin huS)).2.symm.trans hgk)).elim
        · fin_cases i
          · exact (hCiH c hcC u (mem_of_mem_erase huC') hvu).elim
          · exact (hNoOtherC v1 hv1S u huC' hvu).elim
          · exact (hNoOtherC v2 hv2S u huC' hvu).elim
          · exact (hNoOtherC v3 hv3S u huC' hvu).elim
      · exact (mem_nbrsIn H).mpr ⟨huD', hvu⟩
    have hDeg1Loc : ∀ (g' : Fin N → Fin 5), S ⊆ colorClassOn U' g' iS →
        ∀ i : Fin 4, ((nbrsIn H U' (vs i)).filter (fun u => ∃ k : Fin 4, g' u = cols k)).card ≤ 1 := fun g' hSin i => by
      have hsub : (nbrsIn H U' (vs i)).filter (fun u => ∃ k : Fin 4, g' u = cols k) ⊆ nbrsIn H D' (vs i) :=
        fun u hu => hPortInD' g' hSin i u (mem_filter.mp hu).1 (mem_filter.mp hu).2
      refine (card_le_card hsub).trans ?_
      fin_cases i; exact hcPort1; exact hp1le1; exact hp2le1; exact hp3le1
    -- Unified lift helper for ANY reduced graph `H'`!
    have hLiftSub : ∀ (H' : SimpleGraph (Fin N)) [DecidableRel H'.Adj],
        (∀ a b, H.Adj a b → H'.Adj a b) →
        Clique4State G H' V S C' D' s q →
        IsProperOn H' D' 3 f0 →
        (∀ (g' : Fin N → Fin 5), IsProperOn H' U' 5 g' →
          ∀ (p1' : Fin N), p1' ∈ nbrsIn H D' v1 → ∀ (p2' : Fin N), p2' ∈ nbrsIn H D' v2 →
          ∀ (p3' : Fin N), p3' ∈ nbrsIn H D' v3 →
            ¬ (g' p1' = g' p2' ∧ g' p1' = g' p3') ∧
            (∀ w0 ∈ D', (∀ u ∈ colorClassOn U' g' iX, ¬ H'.Adj w0 u) →
                (w0 = p1' → g' p2' = iX → g' p3' = iX → False) ∧
                (w0 = p2' → g' p1' = iX → g' p3' = iX → False) ∧
                (w0 = p3' → g' p1' = iX → g' p2' = iX → False))) →
        (∀ y ∈ D', degIn H' D' y = 3 → degIn H D y = 3 ∧ (nbrsIn H ({v1, v2, v3} : Finset (Fin N)) y).card ≤ 1) →
        Clique4ResultOf G H S C D s (q + 1) iS iX i1 i2 i3
          (match clique4Count5_fn G iS iX i1 i2 i3 q H' f0 S C' D' with
           | Clique4Out.eqCol g' => Clique4Out.eqCol (liftClique4_fn H U' vs cols (fun _ => none) g')
           | Clique4Out.nearCol g' iL iW w0 m0' =>
               Clique4Out.nearCol
                 (liftClique4_fn H U' vs cols (fun i => if H.Adj w0 (vs i) then some 0 else none) g')
                 iL iW w0 m0') := by
      intro H' _ hH'mono hH'st hf0' hH'forb hH'newEdge
      have hsub := ih H' f0 C' D' hH'st hf0'
      cases hrec : clique4Count5_fn G iS iX i1 i2 i3 q H' f0 S C' D' with
      | eqCol g' =>
        rw [hrec] at hsub
        obtain ⟨hg'P, hSin, hSc', hXc', h1c', h2c', h3c'⟩ := hsub
        have hg'PH : IsProperOn H U' 5 g' := fun a ha b hb h => hg'P a ha b hb (hH'mono a b h)
        have hNotAll : ∀ k : Fin 4, ∃ i : Fin 4, (∀ u ∈ nbrsIn H U' (vs i), g' u ≠ cols k) ∧ (none : Option (Fin 4)) ≠ some k := fun k => by
          by_contra hAll; push Not at hAll
          have hex : ∀ i : Fin 4, ∃ u ∈ nbrsIn H U' (vs i), g' u = cols k := fun i => by
            by_contra hn; push Not at hn; cases hAll i hn
          obtain ⟨p1, hp1, hg1'⟩ := hex 1; obtain ⟨p2, hp2, hg2'⟩ := hex 2; obtain ⟨p3, hp3, hg3'⟩ := hex 3
          exact (hH'forb g' hg'P p1 (hPortInD' g' hSin 1 p1 hp1 ⟨k, hg1'⟩)
            p2 (hPortInD' g' hSin 2 p2 hp2 ⟨k, hg2'⟩) p3 (hPortInD' g' hSin 3 p3 hp3 ⟨k, hg3'⟩)).1
            ⟨hg1'.trans hg2'.symm, hg1'.trans hg3'.symm⟩
        have ⟨hgP, _, _, hcards, hother⟩ :=
          liftClique4_fn_spec H hNotU' hVsInj hColsInj hg'PH (hDeg1Loc g' hSin) ⟨0, fun _ _ => rfl⟩ hNotAll
        rw [hUeq] at hgP hcards hother
        exact ⟨hgP, by rw [hother iS hiSNeCols]; exact hSin, by rw [hother iS hiSNeCols]; exact hSc',
          by have h0 := hcards 0; simp only [cols] at h0; rw [h0, hXc'],
          by have h1 := hcards 1; simp only [cols] at h1; rw [h1, h1c'],
          by have h2 := hcards 2; simp only [cols] at h2; rw [h2, h2c'],
          by have h3 := hcards 3; simp only [cols] at h3; rw [h3, h3c']⟩
      | nearCol g' iL iW w0 m0' =>
        rw [hrec] at hsub
        obtain ⟨hiL, hiW, hg'P, hSeq', hXc', hLc', hRestc', hm0'X, hm0'S, hw0D', hgw0, hw0D'3, hw0C'1, hw0MissX⟩ := hsub
        have hg'PH : IsProperOn H U' 5 g' := fun a ha b hb h => hg'P a ha b hb (hH'mono a b h)
        have hSin : S ⊆ colorClassOn U' g' iS := hSeq' ▸ Subset.refl _
        have ⟨hw0D3, hw0Tri1⟩ := hH'newEdge w0 hw0D' hw0D'3
        have hw0NotC : ¬ H.Adj w0 c := fun hwc => by
          have hCsub : insert c (nbrsIn G C' w0) ⊆ nbrsIn H C w0 :=
            insert_subset ((mem_nbrsIn H).mpr ⟨hcC, hwc⟩)
              (fun z hz => (mem_nbrsIn H).mpr ⟨mem_of_mem_erase ((mem_nbrsIn G).mp hz).1,
                hMono _ _ ((mem_nbrsIn G).mp hz).2⟩)
          have hcNot : c ∉ nbrsIn G C' w0 := fun h => (mem_erase.mp ((mem_nbrsIn G).mp h).1).1 rfl
          have h2 : 2 ≤ degIn H C w0 := by
            have hle := card_le_card hCsub; rw [card_insert_of_notMem hcNot] at hle
            unfold degIn at hw0C'1 ⊢; omega
          have := (hDspec w0 (hD'sub hw0D')).2; omega
        let extra : Fin 4 → Option (Fin 4) := fun i => if H.Adj w0 (vs i) then some 0 else none
        have hOneEx : ∃ i0 : Fin 4, ∀ i : Fin 4, i ≠ i0 → extra i = none := by
          by_cases h1 : H.Adj w0 v1
          · refine ⟨1, fun i hine => ?_⟩
            have hna : ¬ H.Adj w0 (vs i) := fun hadj => by
              fin_cases i
              · exact hw0NotC hadj
              · exact hine rfl
              · have h2 : ({v1, v2} : Finset (Fin N)) ⊆ nbrsIn H ({v1, v2, v3} : Finset (Fin N)) w0 :=
                  insert_subset ((mem_nbrsIn H).mpr ⟨mem_insert_self _ _, h1⟩) (singleton_subset_iff.mpr ((mem_nbrsIn H).mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hadj⟩))
                have := card_le_card h2; rw [card_pair hv12ne] at this; omega
              · have h2 : ({v1, v3} : Finset (Fin N)) ⊆ nbrsIn H ({v1, v2, v3} : Finset (Fin N)) w0 :=
                  insert_subset ((mem_nbrsIn H).mpr ⟨mem_insert_self _ _, h1⟩) (singleton_subset_iff.mpr ((mem_nbrsIn H).mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hadj⟩))
                have := card_le_card h2; rw [card_pair hv13ne] at this; omega
            simp [extra, hna]
          · by_cases h2 : H.Adj w0 v2
            · refine ⟨2, fun i hine => ?_⟩
              have hna : ¬ H.Adj w0 (vs i) := fun hadj => by
                fin_cases i
                · exact hw0NotC hadj
                · exact h1 hadj
                · exact hine rfl
                · have hsub : ({v2, v3} : Finset (Fin N)) ⊆ nbrsIn H ({v1, v2, v3} : Finset (Fin N)) w0 :=
                    insert_subset ((mem_nbrsIn H).mpr ⟨mem_insert_of_mem (mem_insert_self _ _), h2⟩) (singleton_subset_iff.mpr ((mem_nbrsIn H).mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hadj⟩))
                  have := card_le_card hsub; rw [card_pair hv23ne] at this; omega
              simp [extra, hna]
            · refine ⟨3, fun i hine => ?_⟩
              have hna : ¬ H.Adj w0 (vs i) := fun hadj => by
                fin_cases i; exact hw0NotC hadj; exact h1 hadj; exact h2 hadj; exact hine rfl
              simp [extra, hna]
        have hNotAll : ∀ k : Fin 4, ∃ i : Fin 4, (∀ u ∈ nbrsIn H U' (vs i), g' u ≠ cols k) ∧ extra i ≠ some k := fun k => by
          by_contra hAll; push Not at hAll
          have hForb : ∀ i : Fin 4, (∃ u ∈ nbrsIn H U' (vs i), g' u = cols k) ∨ extra i = some k := fun i => by
            by_contra hn; push Not at hn; exact hn.2 (hAll i hn.1)
          by_cases hk0 : k = 0
          · subst hk0
            have hP : ∀ i : Fin 4, i ≠ 0 → ∃ p ∈ nbrsIn H D' (vs i), g' p = iX ∨ p = w0 := fun i hi0 => by
              rcases hForb i with ⟨u, hu, hgu⟩ | hex
              · exact ⟨u, hPortInD' g' hSin i u hu ⟨0, hgu⟩, Or.inl hgu⟩
              · simp only [extra] at hex; split_ifs at hex with hadj
                · exact ⟨w0, (mem_nbrsIn H).mpr ⟨hw0D', hadj.symm⟩, Or.inr rfl⟩
            obtain ⟨p1, hp1, h1⟩ := hP 1 (by decide)
            obtain ⟨p2, hp2, h2⟩ := hP 2 (by decide)
            obtain ⟨p3, hp3, h3⟩ := hP 3 (by decide)
            have hFb := hH'forb g' hg'P p1 hp1 p2 hp2 p3 hp3
            have hNo2 : ∀ a b : Fin 4, a ≠ b → H.Adj w0 (vs a) → H.Adj w0 (vs b) → False := fun a b hab ha hb => by
              obtain ⟨i0, hi0⟩ := hOneEx
              by_cases ha0 : a = i0
              · have := hi0 b (ha0 ▸ hab.symm); simp [extra, hb] at this
              · have := hi0 a ha0; simp [extra, ha] at this
            rcases h1 with h1X | h1w <;> rcases h2 with h2X | h2w <;> rcases h3 with h3X | h3w
            · exact hFb.1 ⟨h1X.trans h2X.symm, h1X.trans h3X.symm⟩
            · exact (hFb.2 w0 hw0D' hw0MissX).2.2 h3w.symm h1X h2X
            · exact (hFb.2 w0 hw0D' hw0MissX).2.1 h2w.symm h1X h3X
            · exact hNo2 2 3 (by decide) (h2w ▸ ((mem_nbrsIn H).mp hp2).2.symm) (h3w ▸ ((mem_nbrsIn H).mp hp3).2.symm)
            · exact (hFb.2 w0 hw0D' hw0MissX).1 h1w.symm h2X h3X
            · exact hNo2 1 3 (by decide) (h1w ▸ ((mem_nbrsIn H).mp hp1).2.symm) (h3w ▸ ((mem_nbrsIn H).mp hp3).2.symm)
            · exact hNo2 1 2 (by decide) (h1w ▸ ((mem_nbrsIn H).mp hp1).2.symm) (h2w ▸ ((mem_nbrsIn H).mp hp2).2.symm)
            · exact hNo2 1 2 (by decide) (h1w ▸ ((mem_nbrsIn H).mp hp1).2.symm) (h2w ▸ ((mem_nbrsIn H).mp hp2).2.symm)
          · have hex : ∀ i : Fin 4, ∃ u ∈ nbrsIn H U' (vs i), g' u = cols k := fun i => by
              rcases hForb i with h | h; exact h
              simp only [extra] at h; split_ifs at h; exact (hk0 (Option.some.inj h).symm).elim
            obtain ⟨p1, hp1, hg1⟩ := hex 1; obtain ⟨p2, hp2, hg2⟩ := hex 2; obtain ⟨p3, hp3, hg3⟩ := hex 3
            exact (hH'forb g' hg'P p1 (hPortInD' g' hSin 1 p1 hp1 ⟨k, hg1⟩)
              p2 (hPortInD' g' hSin 2 p2 hp2 ⟨k, hg2⟩) p3 (hPortInD' g' hSin 3 p3 hp3 ⟨k, hg3⟩)).1
              ⟨hg1.trans hg2.symm, hg1.trans hg3.symm⟩
        have ⟨hgP, hgEqU', ⟨σ, _, hσ⟩, hcards, hother⟩ :=
          liftClique4_fn_spec H hNotU' hVsInj hColsInj hg'PH (hDeg1Loc g' hSin) hOneEx hNotAll
        rw [hUeq] at hgP hcards hother
        have hw0U' : w0 ∈ U' := mem_union_right _ hw0D'
        have hm0'U : m0' ∈ U := by
          rw [← hUeq]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mp hm0'X).1)))
        refine ⟨hiL, hiW, hgP, (hother iS hiSNeCols).trans hSeq',
          by have h0 := hcards 0; simp only [cols] at h0; rw [h0, hXc'], ?_, fun j hj hjne => ?_,
          mem_filter.mpr ⟨hm0'U, (hgEqU' m0' (mem_filter.mp hm0'X).1).trans (mem_filter.mp hm0'X).2⟩,
          hm0'S, hD'sub hw0D', (hgEqU' w0 hw0U').trans hgw0, hw0D3,
          le_trans hw0C'1 (degIn_mono G (erase_subset c C) w0), fun u hu hwu => ?_⟩
        · rcases mem_insert.mp hiL with h1 | h1
          · rw [h1] at hLc' ⊢; have h := hcards 1; simp only [cols] at h; rw [h, hLc']
          · rcases mem_insert.mp h1 with h2 | h2
            · rw [h2] at hLc' ⊢; have h := hcards 2; simp only [cols] at h; rw [h, hLc']
            · have h3 := mem_singleton.mp h2; rw [h3] at hLc' ⊢; have h := hcards 3; simp only [cols] at h; rw [h, hLc']
        · rcases mem_insert.mp hj with h1 | h1
          · rw [h1] at hjne ⊢; have h := hcards 1; simp only [cols] at h; rw [h, hRestc' i1 (mem_insert_self _ _) hjne]
          · rcases mem_insert.mp h1 with h2 | h2
            · rw [h2] at hjne ⊢; have h := hcards 2; simp only [cols] at h; rw [h, hRestc' i2 (mem_insert_of_mem (mem_insert_self _ _)) hjne]
            · have h3 := mem_singleton.mp h2; rw [h3] at hjne ⊢; have h := hcards 3; simp only [cols] at h; rw [h, hRestc' i3 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hjne]
        · obtain ⟨huU, hguX⟩ := mem_filter.mp hu
          change u ∈ U at huU
          rw [← hUeq] at huU
          rcases mem_insert.mp huU with rfl | hu1
          · exact hw0NotC hwu
          · rcases mem_insert.mp hu1 with rfl | hu2
            · have h0 : σ 1 = 0 := hColsInj ((hσ 1).1.symm.trans hguX)
              exact (hσ 1).2 (by simp [extra, h0]; exact hwu)
            · rcases mem_insert.mp hu2 with rfl | hu3
              · have h0 : σ 2 = 0 := hColsInj ((hσ 2).1.symm.trans hguX)
                exact (hσ 2).2 (by simp [extra, h0]; exact hwu)
              · rcases mem_insert.mp hu3 with rfl | huU'
                · have h0 : σ 3 = 0 := hColsInj ((hσ 3).1.symm.trans hguX)
                  exact (hσ 3).2 (by simp [extra, h0]; exact hwu)
                · exact hw0MissX u (mem_filter.mpr ⟨huU', (hgEqU' u huU').symm.trans hguX⟩) (hH'mono w0 u hwu)
    -- Base invariant helper for reduced graph `H'`!
    have hBaseSt : ∀ (H' : SimpleGraph (Fin N)) [DecidableRel H'.Adj],
        (∀ a b, H.Adj a b → H'.Adj a b) →
        (∀ x ∈ S ∪ C', ∀ y, H'.Adj x y ↔ H.Adj x y) →
        IsProperOn H' D' 3 f0 → NoBiclique H' D' 3 →
        (∀ y ∈ D', degIn H' D' y ≤ degIn H D y) →
        Clique4State G H' V S C' D' s q := fun H' _ hmo hout' hpr' hnb' hdle' =>
      ⟨hSv, Subset.trans (erase_subset _ _) hCv, Subset.trans hD'sub hDv,
        Disjoint.mono_right (erase_subset _ _) dSC, Disjoint.mono_right hD'sub dSD,
        Disjoint.mono (erase_subset _ _) hD'sub dCD,
        hSc, by rw [card_erase_of_mem hcC, hCc]; omega,
        by rw [card_erase_of_mem (mem_erase.mpr ⟨hv23ne.symm, mem_erase.mpr ⟨hv13ne.symm, hv3D⟩⟩),
               card_erase_of_mem (mem_erase.mpr ⟨hv12ne.symm, hv2D⟩), card_erase_of_mem hv1D, hDc]; omega,
        hSi, fun a ha b hb => hCi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb),
        ⟨m0, mem_filter.mpr ⟨mem_erase.mpr ⟨hcm0, hm0C⟩, hm0S⟩⟩,
        fun a b h => hmo a b (hMono a b h),
        fun x hx y => (hout' x hx y).trans (hOut x (by rcases mem_union.mp hx with h | h; exact mem_union_left _ h; exact mem_union_right _ (mem_of_mem_erase h)) y),
        ⟨f0, hpr'⟩, hnb', fun y hy => (hdle' y hy).trans (hD3 y (hD'sub hy)), fun y hy => by
          have h1 := (hDspec y (hD'sub hy)).1
          have h2 := (hDspec y (hD'sub hy)).2
          have hCeq : degIn H' C' y ≤ degIn H C y := by
            have hsub : nbrsIn H' C' y ⊆ nbrsIn H C y := fun z hz =>
              (mem_nbrsIn H).mpr ⟨mem_of_mem_erase ((mem_nbrsIn H').mp hz).1,
                ((hout' z (mem_union_right _ ((mem_nbrsIn H').mp hz).1) y).mp ((mem_nbrsIn H').mp hz).2.symm).symm⟩
            exact card_le_card hsub
          have h3 := hdle' y hy; omega⟩
    have hNotAll3 : ¬ ((nbrsIn H D' v1).Nonempty ∧ (nbrsIn H D' v2).Nonempty ∧ (nbrsIn H D' v3).Nonempty) →
        Clique4ResultOf G H S C D s (q + 1) iS iX i1 i2 i3
          (match clique4Count5_fn G iS iX i1 i2 i3 q H f0 S C' D' with
           | Clique4Out.eqCol g' => Clique4Out.eqCol (liftClique4_fn H U' vs cols (fun _ => none) g')
           | Clique4Out.nearCol g' iL iW w0 m0' =>
               Clique4Out.nearCol
                 (liftClique4_fn H U' vs cols (fun i => if H.Adj w0 (vs i) then some 0 else none) g')
                 iL iW w0 m0') := fun hNo3 =>
      hLiftSub H (fun _ _ h => h)
        (hBaseSt H (fun _ _ h => h) (fun _ _ _ => Iff.rfl) (fun a ha b hb => hf0 a (hD'sub ha) b (hD'sub hb))
          (fun Q hQ => hNoBic Q ⟨Subset.trans hQ.1 hD'sub, hQ.2⟩) (fun y _ => degIn_mono H hD'sub y))
        (fun a ha b hb => hf0 a (hD'sub ha) b (hD'sub hb))
        (fun _ _ p1' hp1' p2' hp2' p3' hp3' => (hNo3 ⟨⟨p1', hp1'⟩, ⟨p2', hp2'⟩, ⟨p3', hp3'⟩⟩).elim)
        (fun y hyD' hy3 => by
          have hyD3 : degIn H D y = 3 := by have h1 := degIn_mono H hD'sub y; have h2 := hD3 y (hD'sub hyD'); omega
          have hDisj : Disjoint (nbrsIn H D' y) (nbrsIn H ({v1, v2, v3} : Finset (Fin N)) y) :=
            Finset.disjoint_left.mpr fun z h1 h2 => by
              rcases mem_insert.mp ((mem_nbrsIn H).mp h2).1 with rfl | h; exact hv1N ((mem_nbrsIn H).mp h1).1
              rcases mem_insert.mp h with rfl | h'; exact hv2N ((mem_nbrsIn H).mp h1).1
              exact hv3N ((mem_singleton.mp h') ▸ ((mem_nbrsIn H).mp h1).1)
          have hSub : nbrsIn H D' y ∪ nbrsIn H ({v1, v2, v3} : Finset (Fin N)) y ⊆ nbrsIn H D y :=
            union_subset (fun z hz => (mem_nbrsIn H).mpr ⟨hD'sub ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩)
              (fun z hz => (mem_nbrsIn H).mpr ⟨by rcases mem_insert.mp ((mem_nbrsIn H).mp hz).1 with rfl | h; exact hv1D; rcases mem_insert.mp h with rfl | h'; exact hv2D; exact (mem_singleton.mp h') ▸ hv3D, ((mem_nbrsIn H).mp hz).2⟩)
          have hle := card_le_card hSub; rw [card_union_of_disjoint hDisj] at hle
          unfold degIn at hy3 hyD3; exact ⟨hyD3, by omega⟩)
    cases hfp1 : findFin (fun p => p ∈ nbrsIn H D' v1) with
    | none => dsimp only; exact hNotAll3 (fun ⟨⟨p1, hp1⟩, _⟩ => (findFin_eq_none_iff _).mp hfp1 p1 hp1)
    | some wp1 =>
    obtain ⟨p1, hp1⟩ := wp1
    cases hfp2 : findFin (fun p => p ∈ nbrsIn H D' v2) with
    | none => dsimp only; exact hNotAll3 (fun ⟨_, ⟨p2, hp2⟩, _⟩ => (findFin_eq_none_iff _).mp hfp2 p2 hp2)
    | some wp2 =>
    obtain ⟨p2, hp2⟩ := wp2
    cases hfp3 : findFin (fun p => p ∈ nbrsIn H D' v3) with
    | none => dsimp only; exact hNotAll3 (fun ⟨_, _, ⟨p3, hp3⟩⟩ => (findFin_eq_none_iff _).mp hfp3 p3 hp3)
    | some wp3 =>
    obtain ⟨p3, hp3⟩ := wp3
    dsimp only
    obtain ⟨hp1D', hvp1⟩ := (mem_nbrsIn H).mp hp1
    obtain ⟨hp2D', hvp2⟩ := (mem_nbrsIn H).mp hp2
    obtain ⟨hp3D', hvp3⟩ := (mem_nbrsIn H).mp hp3
    have hsp := choose_clique4_splice_fn_spec H hf0 hD3 hNoBic hv1D hv2D hv3D h12H h13H h23H hp1D' hp2D' hp3D' hvp1 hvp2 hvp3
    dsimp only at hsp
    rcases hpreq : choose_clique4_splice_fn H D' f0 p1 p2 p3 with ⟨pa, pb⟩
    dsimp only
    rw [hpreq] at hsp
    dsimp only at hsp
    obtain ⟨hpa, hpb, hpab, hpr', hnb', hdle', hUnch⟩ := hsp
    have hpaD' : pa ∈ D' := by rcases mem_insert.mp hpa with rfl | h1; exact hp1D'; rcases mem_insert.mp h1 with rfl | h2; exact hp2D'; exact (mem_singleton.mp h2) ▸ hp3D'
    have hpbD' : pb ∈ D' := by rcases mem_insert.mp hpb with rfl | h1; exact hp1D'; rcases mem_insert.mp h1 with rfl | h2; exact hp2D'; exact (mem_singleton.mp h2) ▸ hp3D'
    have hH'adj : (addEdge H pa pb).Adj pa pb := Or.inr ⟨hpab, Or.inl ⟨rfl, rfl⟩⟩
    refine hLiftSub (addEdge H pa pb) (fun _ _ h => Or.inl h)
      (hBaseSt (addEdge H pa pb) (fun _ _ h => Or.inl h) (fun x hx y => by
        have hxpa : x ≠ pa := fun e => by rcases mem_union.mp hx with hS | hC'; exact Finset.disjoint_left.mp dSD hS (hD'sub (e ▸ hpaD')); exact Finset.disjoint_left.mp dCD (mem_of_mem_erase hC') (hD'sub (e ▸ hpaD'))
        have hxpb : x ≠ pb := fun e => by rcases mem_union.mp hx with hS | hC'; exact Finset.disjoint_left.mp dSD hS (hD'sub (e ▸ hpbD')); exact Finset.disjoint_left.mp dCD (mem_of_mem_erase hC') (hD'sub (e ▸ hpbD'))
        constructor
        · rintro (h | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩); exact h; exact (hxpa rfl).elim; exact (hxpb rfl).elim
        · exact Or.inl) hpr' hnb' hdle') hpr' ?_ ?_
    · intro g' hg'P p1' hp1' p2' hp2' p3' hp3'
      have e1 : p1' = p1 := card_le_one.mp hp1le1 p1' hp1' p1 hp1
      have e2 : p2' = p2 := card_le_one.mp hp2le1 p2' hp2' p2 hp2
      have e3 : p3' = p3 := card_le_one.mp hp3le1 p3' hp3' p3 hp3
      subst p1' p2' p3'
      have hpaU : pa ∈ U' := mem_union_right _ hpaD'
      have hpbU : pb ∈ U' := mem_union_right _ hpbD'
      have hne_ab : g' pa ≠ g' pb := hg'P pa hpaU pb hpbU hH'adj
      refine ⟨fun ⟨h12', h13'⟩ => ?_, fun w0 hw0D' hw0Miss => ?_⟩
      · rcases mem_insert.mp hpa with rfl | h1 <;> rcases mem_insert.mp hpb with rfl | h2
        · exact hpab rfl
        · rcases mem_insert.mp h2 with rfl | h3; exact hne_ab h12'; exact hne_ab (mem_singleton.mp h3 ▸ h13')
        · rcases mem_insert.mp h1 with rfl | h3; exact hne_ab h12'.symm; exact hne_ab (mem_singleton.mp h3 ▸ h13'.symm)
        · rcases mem_insert.mp h1 with rfl | h3 <;> rcases mem_insert.mp h2 with rfl | h4
          · exact hpab rfl
          · exact hne_ab (mem_singleton.mp h4 ▸ h12'.symm.trans h13')
          · exact hne_ab (mem_singleton.mp h3 ▸ h13'.symm.trans h12')
          · exact hpab ((mem_singleton.mp h3).trans (mem_singleton.mp h4).symm)
      · have hCheck : ∀ (u1 u2 u3 : Fin N), u1 ∈ D' → u2 ∈ D' → u3 ∈ D' →
            pa ∈ ({u1, u2, u3} : Finset (Fin N)) → pb ∈ ({u1, u2, u3} : Finset (Fin N)) →
            w0 = u1 → g' u2 = iX → g' u3 = iX → False := fun u1 u2 u3 hu1 hu2 hu3 hpa' hpb' hw1 h2X h3X => by
          rcases mem_insert.mp hpa' with ha1 | h1 <;> rcases mem_insert.mp hpb' with hb1 | h2
          · exact hpab (ha1.trans hb1.symm)
          · rcases mem_insert.mp h2 with hb2 | h3
            · exact hw0Miss u2 (mem_filter.mpr ⟨mem_union_right _ hu2, h2X⟩) (by rw [hw1, ← ha1, ← hb2]; exact hH'adj)
            · exact hw0Miss u3 (mem_filter.mpr ⟨mem_union_right _ hu3, h3X⟩) (by rw [hw1, ← ha1, ← mem_singleton.mp h3]; exact hH'adj)
          · rcases mem_insert.mp h1 with ha2 | h3
            · exact hw0Miss u2 (mem_filter.mpr ⟨mem_union_right _ hu2, h2X⟩) (by rw [hw1, ← hb1, ← ha2]; exact hH'adj.symm)
            · exact hw0Miss u3 (mem_filter.mpr ⟨mem_union_right _ hu3, h3X⟩) (by rw [hw1, ← hb1, ← mem_singleton.mp h3]; exact hH'adj.symm)
          · rcases mem_insert.mp h1 with ha2 | h3 <;> rcases mem_insert.mp h2 with hb2 | h4
            · exact hpab (ha2.trans hb2.symm)
            · exact hne_ab (by rw [ha2, mem_singleton.mp h4]; exact h2X.trans h3X.symm)
            · exact hne_ab (by rw [mem_singleton.mp h3, hb2]; exact h3X.trans h2X.symm)
            · exact hpab ((mem_singleton.mp h3).trans (mem_singleton.mp h4).symm)
        exact ⟨hCheck p1 p2 p3 hp1D' hp2D' hp3D' hpa hpb,
          hCheck p2 p1 p3 hp2D' hp1D' hp3D' (by rcases mem_insert.mp hpa with rfl | h; exact mem_insert_of_mem (mem_insert_self _ _); rcases mem_insert.mp h with rfl | h2; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_insert_of_mem h2))
            (by rcases mem_insert.mp hpb with rfl | h; exact mem_insert_of_mem (mem_insert_self _ _); rcases mem_insert.mp h with rfl | h2; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_insert_of_mem h2)),
          hCheck p3 p1 p2 hp3D' hp1D' hp2D' (by rcases mem_insert.mp hpa with rfl | h; exact mem_insert_of_mem (mem_insert_self _ _); rcases mem_insert.mp h with rfl | h2; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)); exact mem_singleton.mp h2 ▸ mem_insert_self _ _)
            (by rcases mem_insert.mp hpb with rfl | h; exact mem_insert_of_mem (mem_insert_self _ _); rcases mem_insert.mp h with rfl | h2; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)); exact mem_singleton.mp h2 ▸ mem_insert_self _ _)⟩
    · intro y hyD' hy3
      have hyD3 : degIn H D y = 3 := by
        have h1 : degIn (addEdge H pa pb) D' y ≤ degIn H D y := hdle' y hyD'
        have h2 := hD3 y (hD'sub hyD'); omega
      refine ⟨hyD3, ?_⟩
      have hDisj : Disjoint (nbrsIn H D' y) (nbrsIn H ({v1, v2, v3} : Finset (Fin N)) y) :=
        Finset.disjoint_left.mpr fun z h1 h2 => by
          rcases mem_insert.mp ((mem_nbrsIn H).mp h2).1 with rfl | h; exact hv1N ((mem_nbrsIn H).mp h1).1
          rcases mem_insert.mp h with rfl | h'; exact hv2N ((mem_nbrsIn H).mp h1).1
          exact hv3N ((mem_singleton.mp h') ▸ ((mem_nbrsIn H).mp h1).1)
      have hSub : nbrsIn H D' y ∪ nbrsIn H ({v1, v2, v3} : Finset (Fin N)) y ⊆ nbrsIn H D y :=
        union_subset (fun z hz => (mem_nbrsIn H).mpr ⟨hD'sub ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩)
          (fun z hz => (mem_nbrsIn H).mpr ⟨by rcases mem_insert.mp ((mem_nbrsIn H).mp hz).1 with rfl | h; exact hv1D; rcases mem_insert.mp h with rfl | h'; exact hv2D; exact (mem_singleton.mp h') ▸ hv3D, ((mem_nbrsIn H).mp hz).2⟩)
      have hle := card_le_card hSub; rw [card_union_of_disjoint hDisj] at hle
      have hInc : degIn (addEdge H pa pb) D' y ≤ degIn H D' y + 1 := by
        by_cases hya : y = pa
        · subst y
          have hs : nbrsIn (addEdge H pa pb) D' pa ⊆ insert pb (nbrsIn H D' pa) := fun z hz => by
            rcases ((mem_nbrsIn _).mp hz).2 with h | ⟨_, ⟨_, rfl⟩ | ⟨h2, _⟩⟩
            exact mem_insert_of_mem ((mem_nbrsIn H).mpr ⟨((mem_nbrsIn _).mp hz).1, h⟩); exact mem_insert_self _ _; exact (hpab h2).elim
          exact (card_le_card hs).trans (card_insert_le _ _)
        · by_cases hyb : y = pb
          · subst y
            have hs : nbrsIn (addEdge H pa pb) D' pb ⊆ insert pa (nbrsIn H D' pb) := fun z hz => by
              rcases ((mem_nbrsIn _).mp hz).2 with h | ⟨_, ⟨h2, _⟩ | ⟨_, rfl⟩⟩
              exact mem_insert_of_mem ((mem_nbrsIn H).mpr ⟨((mem_nbrsIn _).mp hz).1, h⟩); exact (hpab h2.symm).elim; exact mem_insert_self _ _
            exact (card_le_card hs).trans (card_insert_le _ _)
          · unfold degIn; rw [hUnch y hyD' hya hyb]; exact Nat.le_succ _
      unfold degIn at hy3 hyD3 hInc; omega

/-- Computable enumeration of the three colors of `Fin 5` distinct from `iS` and `iX`. -/
def otherThreeOfFive_fn (iS iX : Fin 5) : Fin 5 × Fin 5 × Fin 5 :=
  match (List.finRange 5).filter (fun c => decide (c ≠ iS ∧ c ≠ iX)) with
  | i1 :: i2 :: i3 :: _ => (i1, i2, i3)
  | _ => (0, 1, 2)

lemma otherThreeOfFive_fn_spec {iS iX : Fin 5} (hSX : iS ≠ iX) :
    let (i1, i2, i3) := otherThreeOfFive_fn iS iX
    iS ≠ i1 ∧ iS ≠ i2 ∧ iS ≠ i3 ∧ iX ≠ i1 ∧ iX ≠ i2 ∧ iX ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
  fin_cases iS <;> fin_cases iX <;> first | exact (hSX rfl).elim | decide

/-- Computable `a = 2, r = 5, Δ ≤ 5` solver (`solveTwoAccFive_fn`). -/
def solveTwoAccFive_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (g0 : Fin N → Fin 5) (s : ℕ) (iS iL : Fin 5) : Fin N → Fin 5 :=
  match FixedPhase.shift G V g0 iS iL with
  | some g => g
  | none =>
    let Acc := accessibleClasses G V 5 g0 iS
    if hB3 : (univ \ Acc).card = 3 then
      match (List.finRange 5).find? (fun c => decide (c ∈ Acc.erase iS)) with
      | none => g0
      | some iX =>
        let t : LeafRouting.Tree 5 := ⟨fun _ => iS, fun k => if k = iS then 0 else 1⟩
        match cleanAllBicliques G (s := s) (divOracleThree N) (by decide : 3 ≤ 3)
            V (FixedPhase.payers G V g0 iS) Acc hB3 iS iX t g0 with
        | .exit (.equal f) _ => f
        | .exit (.wider f _ _) _ => f
        | .done c' D' _ =>
          let S' := colorClassOn (V \ D') c' iS
          let X' := colorClassOn (V \ D') c' iX
          let t3 := otherThreeOfFive_fn iS iX
          let f0 := brooksColor G D' 3 (by decide)
          match clique4Count5_fn G iS iX t3.1 t3.2.1 t3.2.2 s G f0 S' X' D' with
          | .eqCol g => g
          | .nearCol g _ _ _ _ => g
    else g0

theorem solveTwoAccFive_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {g0 : Fin N → Fin 5} {s : ℕ} {iS iL : Fin 5}
    (hs : 1 ≤ s) (_hcard : V.card = 5 * s)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hNear : FixedPhase.Near G V g0 s iS iL)
    (hAcc2 : (accessibleClasses G V 5 g0 iS).card = 2) :
    IsEqualOn G V 5 (solveTwoAccFive_fn G V g0 s iS iL) ∨
      ∃ iS' iL' : Fin 5, FixedPhase.Near G V (solveTwoAccFive_fn G V g0 s iS iL) s iS' iL' ∧
        3 ≤ (accessibleClasses G V 5 (solveTwoAccFive_fn G V g0 s iS iL) iS').card := by
  unfold solveTwoAccFive_fn
  cases hsh0 : FixedPhase.shift G V g0 iS iL with
  | some g => exact Or.inl ((FixedPhase.shift_spec G hNear).2 g hsh0)
  | none =>
    dsimp only
    have hLacc : iL ∉ accessibleClasses G V 5 g0 iS := (FixedPhase.shift_spec G hNear).1.mp hsh0
    set Acc := accessibleClasses G V 5 g0 iS
    have hSpec := accessibleClasses_spec G V 5 g0 iS
    have hiSAcc : iS ∈ Acc := hSpec.1
    have hB3 : (univ \ Acc).card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hAcc2]
    rw [dite_eq_left hB3]
    have hSt0 : PhaseState G V Acc iS 3 s g0 (FixedPhase.payers G V g0 iS) := by
      have h := nearToPhaseState G hNear hsh0 (by change 2 ≤ (univ \ Acc).card; omega)
      change PhaseState G V Acc iS (univ \ Acc).card s g0 (FixedPhase.payers G V g0 iS) at h
      rwa [hB3] at h
    have hNoCl0 : NoClique G (FixedPhase.payers G V g0 iS) 3 := fun Q ⟨hQD, hQc, hQcl⟩ => by
      have hinj : Set.InjOn g0 (↑Q : Set (Fin N)) := fun a ha b hb heq => by
        by_contra hne; exact hNear.proper a (mem_filter.mp (hQD ha)).1 b (mem_filter.mp (hQD hb)).1 (hQcl a ha b hb hne) heq
      have hmaps : ∀ x ∈ Q, g0 x ∈ univ \ Acc := fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp (hQD hx)).2⟩
      have := card_le_card_of_injOn g0 hmaps hinj; omega
    have hEr1 : (Acc.erase iS).card = 1 := by rw [card_erase_of_mem hiSAcc, hAcc2]
    cases hfX : (List.finRange 5).find? (fun c => decide (c ∈ Acc.erase iS)) with
    | none =>
      exfalso
      obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (Acc.erase iS).card)
      have hb := List.find?_eq_none.mp hfX c0 (List.mem_finRange c0)
      simp [hc0] at hb
    | some iX =>
      dsimp only
      have hiXEr : iX ∈ Acc.erase iS := by have := List.find?_some hfX; simpa using this
      have hiXAcc : iX ∈ Acc := mem_of_mem_erase hiXEr
      have hSX : iS ≠ iX := (mem_erase.mp hiXEr).1.symm
      have hiXEq : Acc.erase iS = {iX} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hiXEr) (by rw [card_singleton]; omega)).symm
      have hAccEq : Acc = {iS, iX} := by rw [← insert_erase hiSAcc, hiXEq]
      have hEdgeXS : AccessTree.edge G (V \ FixedPhase.payers G V g0 iS) g0 iX iS := by
        obtain ⟨p, _, hmp, hp1, hp0, hplast⟩ := hSpec.2.2 iX hiXAcc
        have hp2 : 2 ≤ p.length := by
          by_contra hlt; have h1 : p.length = 1 := by omega
          have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
          rw [hp0, hplast] at this; exact hSX this.symm
        have hstep := hmp.2 (p.length - 2) (by omega)
        have hlast : p[p.length - 2 + 1]'(by omega) = iS := by convert hplast using 2; omega
        set prev := p[p.length - 2]'(by omega)
        obtain ⟨u, hprevNeS, huP, huNoS⟩ := hstep
        rw [hlast] at hprevNeS huNoS
        have hprevAcc : prev ∈ Acc := by
          by_contra hn; obtain ⟨w, hwS, huw⟩ := hSpec.2.1 prev hn iS hiSAcc u huP; exact huNoS w hwS huw
        rw [hAccEq] at hprevAcc
        have hprevX : prev = iX := mem_singleton.mp ((mem_insert.mp hprevAcc).resolve_left hprevNeS)
        have huVD : u ∈ colorClassOn (V \ FixedPhase.payers G V g0 iS) g0 iX := by
          have huX : u ∈ colorClassOn V g0 iX := by rw [← hprevX]; exact huP
          obtain ⟨huV, hgu⟩ := mem_filter.mp huX
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨huV, fun hp => (mem_filter.mp hp).2 (by rw [hgu]; exact hiXAcc)⟩, hgu⟩
        exact (AccessTree.edge_iff G (V \ FixedPhase.payers G V g0 iS) g0 iX iS).mpr
          ⟨u, hSX.symm, huVD, fun w hw => huNoS w (mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩)⟩
      let t : LeafRouting.Tree 5 := ⟨fun _ => iS, fun k => if k = iS then 0 else 1⟩
      have hTreeValid : LeafRouting.Valid Acc iS (AccessTree.edge G (V \ FixedPhase.payers G V g0 iS) g0) t :=
        ⟨hiSAcc, fun k hk => by
          rw [hiXEq] at hk; have hkX : k = iX := mem_singleton.mp hk; subst hkX
          exact ⟨hiSAcc, hEdgeXS, by simp [t, hSX.symm]⟩⟩
      have hiXNotInt : iX ∉ LeafRouting.internal Acc iS t := by
        simp only [LeafRouting.internal, mem_image]
        rintro ⟨k, _, hkt⟩; exact hSX hkt
      have hClean := cleanAllBicliques_spec G (divOracleThree N) (hB := hB3) (t := t) (by decide : 3 ≤ 3)
        hSt0 hDeg5 hNoCl0 (Or.inr ⟨hiXEr, hTreeValid, hiXNotInt⟩)
      cases hres : cleanAllBicliques G (s := s) (divOracleThree N) (by decide : 3 ≤ 3) V (FixedPhase.payers G V g0 iS) Acc hB3 iS iX t g0 with
      | exit ex calls =>
        rw [hres] at hClean
        cases ex with
        | equal f => dsimp only; exact Or.inl hClean.1
        | wider f iS' iL' => dsimp only; exact Or.inr ⟨iS', iL', hClean.1.1, by have := hClean.1.2; omega⟩
      | done c' D' _ =>
        rw [hres] at hClean
        obtain ⟨st', hCleanD', hTerm', _, _⟩ := hClean
        dsimp only
        set S' := colorClassOn (V \ D') c' iS
        set X' := colorClassOn (V \ D') c' iX
        have hVpart : S' ∪ X' ∪ D' = V := by
          ext x; simp only [S', X', colorClassOn, mem_union, mem_filter, mem_sdiff]
          constructor
          · rintro ((⟨⟨hxV, _⟩, _⟩ | ⟨⟨hxV, _⟩, _⟩) | hxD); exact hxV; exact hxV; exact st'.sub hxD
          · intro hxV; by_cases hxD : x ∈ D'
            · exact Or.inr hxD
            · have hxA := st'.colA x (mem_sdiff.mpr ⟨hxV, hxD⟩)
              rw [hAccEq] at hxA
              rcases mem_insert.mp hxA with h1 | h2
              · exact Or.inl (Or.inl ⟨⟨hxV, hxD⟩, h1⟩)
              · exact Or.inl (Or.inr ⟨⟨hxV, hxD⟩, mem_singleton.mp h2⟩)
        have hother := otherThreeOfFive_fn_spec hSX
        rcases ht3 : otherThreeOfFive_fn iS iX with ⟨i1, i2, i3⟩
        rw [ht3] at hother
        obtain ⟨hS1, hS2, hS3, hX1, hX2, hX3, h12, h13, h23⟩ := hother
        dsimp only
        have hDegD'3 : ∀ y ∈ D', degIn G D' y ≤ 3 := st'.deg_in_D G hDeg5
        set f0 := brooksColor G D' 3 (by decide)
        have hf0 : IsProperOn G D' 3 f0 :=
          brooksColor_spec G (by decide : 3 ≤ 3)
            (fun a ha b hb _ => by have := hDegD'3 a ha; have := hDegD'3 b hb; omega)
            (fun Q hQD hQc hcl => hCleanD'.1 Q ⟨hQD, hQc, hcl⟩)
        have hMarkX' : (X'.filter (fun x => degIn G S' x = 0)).Nonempty := by
          rcases hTerm' with ⟨hA1, _⟩ | ⟨_, hVal', _⟩
          · exfalso; have : Acc.card = 1 := by rw [hA1, card_singleton]
            omega
          · obtain ⟨u, _, huX', huNoS'⟩ := (AccessTree.edge_iff G (V \ D') c' iX iS).mp (hVal'.2 iX hiXEr).2.1
            refine ⟨u, mem_filter.mpr ⟨huX', ?_⟩⟩
            rw [degIn, card_eq_zero]; ext w; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
            exact fun hw => huNoS' w hw
        have hStC4 : Clique4State G G V S' X' D' s s := by
          refine ⟨Subset.trans (filter_subset _ _) sdiff_subset, Subset.trans (filter_subset _ _) sdiff_subset, st'.sub,
            Finset.disjoint_left.mpr fun z h1 h2 => hSX ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2),
            Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 h2,
            Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 h2,
            st'.short, st'.full iX hiXEr, st'.dcard,
            fun a ha b hb hab => st'.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm),
            fun a ha b hb hab => st'.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm),
            hMarkX', fun _ _ h => h, fun _ _ _ => Iff.rfl, ⟨f0, hf0⟩, hCleanD'.2, hDegD'3, fun y hy => ?_⟩
          obtain ⟨wS, hwS, hywS⟩ := st'.contacts y hy iS hiSAcc
          have hS1' : 1 ≤ degIn G S' y := card_pos.mpr ⟨wS, (mem_nbrsIn G).mpr ⟨hwS, hywS⟩⟩
          have hsub : nbrsIn G S' y ∪ nbrsIn G X' y ∪ nbrsIn G D' y ⊆ nbrsIn G V y :=
            union_subset (union_subset (fun z hz => (mem_nbrsIn G).mpr ⟨sdiff_subset (mem_filter.mp ((mem_nbrsIn G).mp hz).1).1, ((mem_nbrsIn G).mp hz).2⟩)
              (fun z hz => (mem_nbrsIn G).mpr ⟨sdiff_subset (mem_filter.mp ((mem_nbrsIn G).mp hz).1).1, ((mem_nbrsIn G).mp hz).2⟩))
              (fun z hz => (mem_nbrsIn G).mpr ⟨st'.sub ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
          have hd1 : Disjoint (nbrsIn G S' y) (nbrsIn G X' y) := Finset.disjoint_left.mpr fun z a b =>
            hSX ((mem_filter.mp ((mem_nbrsIn G).mp a).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn G).mp b).1).2)
          have hd2 : Disjoint (nbrsIn G S' y ∪ nbrsIn G X' y) (nbrsIn G D' y) := Finset.disjoint_left.mpr fun z a b => by
            rcases mem_union.mp a with h | h <;> exact (mem_sdiff.mp (mem_filter.mp ((mem_nbrsIn G).mp h).1).1).2 ((mem_nbrsIn G).mp b).1
          have hle := card_le_card hsub; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hle
          have h5 := hDeg5 y (st'.sub hy); unfold degIn at h5 hS1' ⊢; omega
        have hC4 := clique4Count5_fn_spec G hs hDeg5 hSX hS1 hS2 hS3 hX1 hX2 hX3 h12 h13 h23 s G f0 X' D' hStC4 hf0
        cases hcout : clique4Count5_fn G iS iX i1 i2 i3 s G f0 S' X' D' with
        | eqCol g =>
          rw [hcout] at hC4
          obtain ⟨hgP, _, hSc', hXc', h1c', h2c', h3c'⟩ := hC4
          rw [hVpart] at hgP hSc' hXc' h1c' h2c' h3c'
          have hcs : ∀ col : Fin 5, (colorClassOn V g col).card = s := fun col => by
            have hcov : col = iS ∨ col = iX ∨ col = i1 ∨ col = i2 ∨ col = i3 :=
              FourOreTwoPayer.fin5_cover hSX hS1 hS2 hS3 hX1 hX2 hX3 h12 h13 h23 col
            rcases hcov with rfl | rfl | rfl | rfl | rfl; exact hSc'; exact hXc'; exact h1c'; exact h2c'; exact h3c'
          exact Or.inl ⟨hgP, fun a b => by rw [hcs a, hcs b]⟩
        | nearCol g iL' iW w0 m0 =>
          rw [hcout] at hC4
          obtain ⟨hiL', hiW, hgP, hSeq', hXc', hLc', hRestc', hm0X, hm0S, hw0D', hgw0, _, _, hw0MissX⟩ := hC4
          rw [hVpart] at hgP hSeq' hXc' hLc' hRestc' hm0X hw0MissX
          have hiSNeL : iS ≠ iL' := by rcases mem_insert.mp hiL' with rfl | h; exact hS1; rcases mem_insert.mp h with rfl | h'; exact hS2; exact (mem_singleton.mp h') ▸ hS3
          have hNear' : FixedPhase.Near G V g s iS iL' :=
            ⟨hgP, hiSNeL, by rw [hSeq']; exact st'.short, hLc', fun j hjS hjL => by
              have hcov : j = iS ∨ j = iX ∨ j = i1 ∨ j = i2 ∨ j = i3 :=
                FourOreTwoPayer.fin5_cover hSX hS1 hS2 hS3 hX1 hX2 hX3 h12 h13 h23 j
              rcases hcov with rfl | rfl | rfl | rfl | rfl
              · exact (hjS rfl).elim
              · exact hXc'
              · exact hRestc' j (mem_insert_self _ _) hjL
              · exact hRestc' j (mem_insert_of_mem (mem_insert_self _ _)) hjL
              · exact hRestc' j (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hjL⟩
          set Acc' := accessibleClasses G V 5 g iS
          have hSp' := accessibleClasses_spec G V 5 g iS
          have h1 : iS ∈ Acc' := hSp'.1
          have h2 : iX ∈ Acc' := by
            by_contra hn; obtain ⟨z, hzS, hmz⟩ := hSp'.2.1 iX hn iS h1 m0 hm0X
            have hzS' : z ∈ S' := by rw [← hSeq']; exact hzS
            have := card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hzS', hmz⟩⟩; unfold degIn at hm0S; omega
          have h3 : iW ∈ Acc' := by
            by_contra hn; obtain ⟨z, hzX, hwz⟩ := hSp'.2.1 iW hn iX h2 w0 (mem_filter.mpr ⟨st'.sub hw0D', hgw0⟩)
            exact hw0MissX z hzX hwz
          have hSW : iS ≠ iW := by rcases mem_insert.mp hiW with rfl | h; exact hS1; rcases mem_insert.mp h with rfl | h'; exact hS2; exact (mem_singleton.mp h') ▸ hS3
          have hXW : iX ≠ iW := by rcases mem_insert.mp hiW with rfl | h; exact hX1; rcases mem_insert.mp h with rfl | h'; exact hX2; exact (mem_singleton.mp h') ▸ hX3
          have hsub : ({iS, iX, iW} : Finset (Fin 5)) ⊆ Acc' := insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3))
          have h3c : ({iS, iX, iW} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hSX, hSW]), card_pair hXW]
          exact Or.inr ⟨iS, iL', hNear', by have := card_le_card hsub; change 3 ≤ Acc'.card; omega⟩

/-- **Complete `a = 2, r = 5, Δ ≤ 5` Solver (`solveTwoAccFive`)**:
Cleans `K_{3,3}` via `FixedChainLoop.cleanAllBicliques_spec` and then runs `clique4Count5`, returning
either an Equal 5-coloring OR a Near 5-coloring with `≥ 3` accessible classes! -/
theorem solveTwoAccFive (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {g0 : Fin N → Fin 5} {s : ℕ} {iS iL : Fin 5}
    (hs : 1 ≤ s) (hcard : V.card = 5 * s)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hNear : FixedPhase.Near G V g0 s iS iL)
    (hAcc2 : (accessibleClasses G V 5 g0 iS).card = 2) :
    ∃ g : Fin N → Fin 5, IsEqualOn G V 5 g ∨
      ∃ iS' iL' : Fin 5, FixedPhase.Near G V g s iS' iL' ∧ 3 ≤ (accessibleClasses G V 5 g iS').card :=
  ⟨solveTwoAccFive_fn G V g0 s iS iL, solveTwoAccFive_fn_spec G hs hcard hDeg5 hNear hAcc2⟩

/-! ### Part 4: Full `r = 5 ∧ Δ ≤ 5` Solver (`repairNearFiveExact` → `solveFiveExact_full`) -/

/-- Computable near 5-coloring repair loop across all 5 accessibility phases. -/
def repairNearFiveExact_loop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) :
    ℕ → (Fin N → Fin 5) → Fin 5 → Fin 5 → Fin N → Fin 5
  | 0, g, iS, iL => (FixedPhase.shift G V g iS iL).getD g
  | k + 1, g, iS, iL =>
      match FixedPhase.shift G V g iS iL with
      | some g' => g'
      | none =>
        let Acc := accessibleClasses G V 5 g iS
        if Acc.card ≤ 1 then
          match SoloFive.repair G V (colorClassOn V g iS) iS s with
          | none => g
          | some g' =>
              match (List.finRange 5).find? (fun c => decide ((colorClassOn V g' c).card = s + 1)) with
              | some iL' => repairNearFiveExact_loop G V s k g' iS iL'
              | none => g'
        else if Acc.card = 2 then
          let g' := solveTwoAccFive_fn G V g s iS iL
          match (List.finRange 5).find? (fun c => decide ((colorClassOn V g' c).card = s - 1)),
                (List.finRange 5).find? (fun c => decide ((colorClassOn V g' c).card = s + 1)) with
          | some iS', some iL' => repairNearFiveExact_loop G V s k g' iS' iL'
          | _, _ => g'
        else if Acc.card = 3 then
          solveThreeAccFive_fn G V g s iS iL
        else
          (FixedOneInacc.solveOneInacc G (s := s) V g iS iL).1

/-- Computable near 5-coloring repair (`repairNearFiveExact_fn`). -/
def repairNearFiveExact_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (g0 : Fin N → Fin 5) (iS0 iL0 : Fin 5) : Fin N → Fin 5 :=
  repairNearFiveExact_loop G V s 5 g0 iS0 iL0

theorem repairNearFiveExact_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} {g0 : Fin N → Fin 5} {iS0 iL0 : Fin 5}
    (hs : 1 ≤ s) (hcard : V.card = 5 * s) (hAdm : IsAdmissibleOn G V 5)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hK5 : ∀ Q ⊆ V, Q.card = 5 → ¬ IsCliqueIn G Q)
    (hNear0 : FixedPhase.Near G V g0 s iS0 iL0) :
    IsEqualOn G V 5 (repairNearFiveExact_fn G V s g0 iS0 iL0) := by
  suffices hStep : ∀ k : ℕ, ∀ (g : Fin N → Fin 5) (iS iL : Fin 5),
      5 - (accessibleClasses G V 5 g iS).card ≤ k →
      FixedPhase.Near G V g s iS iL →
      IsEqualOn G V 5 (repairNearFiveExact_loop G V s k g iS iL) by
    exact hStep 5 g0 iS0 iL0 (by omega) hNear0
  intro k
  induction k with
  | zero =>
    intro g iS iL hk hNear
    have hAcc5 : (accessibleClasses G V 5 g iS).card = 5 := by
      have hle : (accessibleClasses G V 5 g iS).card ≤ 5 := by have := card_le_univ (accessibleClasses G V 5 g iS); simpa using this
      omega
    have hAll : accessibleClasses G V 5 g iS = univ := eq_univ_of_card _ (by simpa using hAcc5)
    unfold repairNearFiveExact_loop
    cases hsh : FixedPhase.shift G V g iS iL with
    | none => exact ((FixedPhase.shift_spec G hNear).1.mp hsh (hAll ▸ mem_univ iL)).elim
    | some g' => exact (FixedPhase.shift_spec G hNear).2 g' hsh
  | succ k ih =>
    intro g iS iL hk hNear
    unfold repairNearFiveExact_loop
    cases hsh : FixedPhase.shift G V g iS iL with
    | some g' => exact (FixedPhase.shift_spec G hNear).2 g' hsh
    | none =>
      dsimp only
      have hLacc : iL ∉ accessibleClasses G V 5 g iS := (FixedPhase.shift_spec G hNear).1.mp hsh
      set Acc := accessibleClasses G V 5 g iS
      have hSpec := accessibleClasses_spec G V 5 g iS
      have hAccGe1 : 1 ≤ Acc.card := card_pos.mpr ⟨iS, hSpec.1⟩
      have hAccLe4 : Acc.card ≤ 4 := by
        have hsub : Acc ⊆ univ.erase iL := fun j hj => mem_erase.mpr ⟨fun e => hLacc (e ▸ hj), mem_univ j⟩
        have := card_le_card hsub; rw [card_erase_of_mem (mem_univ iL), card_univ, Fintype.card_fin] at this; exact this
      by_cases ha1 : Acc.card ≤ 1
      · rw [ite_eq_left ha1]
        obtain ⟨g', hrep, hres⟩ := SoloFive.one G hcard hDeg5 hK5 hNear ha1
        rw [hrep]
        dsimp only
        cases hfL : (List.finRange 5).find? (fun c => decide ((colorClassOn V g' c).card = s + 1)) with
        | none =>
          rcases hres with heq | ⟨iL0, hN0, _⟩
          · exact heq
          · exfalso
            have hb := List.find?_eq_none.mp hfL iL0 (List.mem_finRange iL0)
            simp [hN0.long] at hb
        | some iL' =>
          have hiL'c : (colorClassOn V g' iL').card = s + 1 := by have := List.find?_some hfL; simpa using this
          rcases hres with heq | ⟨iL0, hN0, ha2'⟩
          · exfalso
            have := equalOn_class_card (by decide : 1 ≤ 5) hcard heq iL'; omega
          · have hiEq : iL' = iL0 := by
              by_contra hne
              by_cases hS : iL' = iS
              · have := hN0.short; rw [← hS] at this; omega
              · have := hN0.full iL' hS hne; omega
            exact ih g' iS iL' (by omega) (hiEq ▸ hN0)
      · rw [ite_eq_right ha1]
        by_cases ha2 : Acc.card = 2
        · rw [ite_eq_left ha2]
          set g' := solveTwoAccFive_fn G V g s iS iL with hg'
          have hres := solveTwoAccFive_fn_spec G hs hcard hDeg5 hNear ha2
          rw [← hg'] at hres
          cases hfS : (List.finRange 5).find? (fun c => decide ((colorClassOn V g' c).card = s - 1)) with
          | none =>
            rcases hres with heq | ⟨iS0, iL0, hN0, _⟩
            · exact heq
            · exfalso
              have hb := List.find?_eq_none.mp hfS iS0 (List.mem_finRange iS0)
              have := hN0.short; simp [show (colorClassOn V g' iS0).card = s - 1 by omega] at hb
          | some iS' =>
            cases hfL : (List.finRange 5).find? (fun c => decide ((colorClassOn V g' c).card = s + 1)) with
            | none =>
              rcases hres with heq | ⟨iS0, iL0, hN0, _⟩
              · exact heq
              · exfalso
                have hb := List.find?_eq_none.mp hfL iL0 (List.mem_finRange iL0)
                simp [hN0.long] at hb
            | some iL' =>
              have hiSc : (colorClassOn V g' iS').card = s - 1 := by have := List.find?_some hfS; simpa using this
              have hiLc : (colorClassOn V g' iL').card = s + 1 := by have := List.find?_some hfL; simpa using this
              rcases hres with heq | ⟨iS0, iL0, hN0, ha3'⟩
              · exfalso
                have := equalOn_class_card (by decide : 1 ≤ 5) hcard heq iL'; omega
              · have hSeq : iS' = iS0 := by
                  by_contra hne
                  by_cases hL : iS' = iL0
                  · rw [hL] at hiSc; have := hN0.long; omega
                  · have := hN0.full iS' hne hL; omega
                have hLeq : iL' = iL0 := by
                  by_contra hne
                  by_cases hS : iL' = iS0
                  · rw [hS] at hiLc; have := hN0.short; omega
                  · have := hN0.full iL' hS hne; omega
                subst hSeq; subst hLeq
                exact ih g' iS' iL' (by omega) hN0
        · rw [ite_eq_right ha2]
          by_cases ha3 : Acc.card = 3
          · rw [ite_eq_left ha3]
            exact solveThreeAccFive_fn_spec G hs hcard hAdm hDeg5 hNear ha3
          · rw [ite_eq_right ha3]
            have ha4 : Acc.card = 4 := by omega
            have hCols1 : FixedPhase.colors G V g iS = {iL} := by
              have hsub : ({iL} : Finset (Fin 5)) ⊆ FixedPhase.colors G V g iS :=
                singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hLacc⟩)
              have hcard1 : (FixedPhase.colors G V g iS).card = 1 := by
                unfold FixedPhase.colors; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ha4]
              exact (eq_of_subset_of_card_le hsub (by rw [card_singleton]; omega)).symm
            exact (FixedOneInacc.solveOneInacc_spec G (by decide : 4 ≤ 5) hNear hDeg5 hCols1).1

/-- Repair ANY near 5-coloring of an irreducible `K_5`-free graph `G[V]` (`Δ ≤ 5`, `IsAdmissibleOn G V 5`)
into an **Equal 5-coloring** of `V` across all 5 phases (`a = 1, 2, 3, 4, 5`)! -/
theorem repairNearFiveExact (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} {g0 : Fin N → Fin 5} {iS0 iL0 : Fin 5}
    (hs : 1 ≤ s) (hcard : V.card = 5 * s) (hAdm : IsAdmissibleOn G V 5)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hK5 : ∀ Q ⊆ V, Q.card = 5 → ¬ IsCliqueIn G Q)
    (hNear0 : FixedPhase.Near G V g0 s iS0 iL0) :
    ∃ g : Fin N → Fin 5, IsEqualOn G V 5 g :=
  ⟨repairNearFiveExact_fn G V s g0 iS0 iL0, repairNearFiveExact_fn_spec G hs hcard hAdm hDeg5 hK5 hNear0⟩

/-- Computable edge-by-edge residual `r = 5 ∧ Δ ≤ 5 ∧ K_5`-free loop. -/
def solveResidualFiveExact_loop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) :
    List (Fin N × Fin N) → List (Fin N × Fin N) → (Fin N → Fin 5) → Fin N → Fin 5
  | [], _, c0 => c0
  | (u, v) :: tl, built, c0 =>
      let built' := (u, v) :: built
      let H' := graphOfEdgeList built'
      let c1 := holeRepairEdge H' V 5 u v c0
      let c1' :=
        match (List.finRange 5).find? (fun col => decide ((colorClassOn V c1 col).card = s - 1)),
              (List.finRange 5).find? (fun col => decide ((colorClassOn V c1 col).card = s + 1)) with
        | some iS, some iL => repairNearFiveExact_fn H' V s c1 iS iL
        | _, _ => c1
      solveResidualFiveExact_loop G V s tl built' c1'

/-- Computable residual `r = 5 ∧ Δ ≤ 5 ∧ K_5`-free solver. -/
def solveResidualFiveExact_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) : Fin N → Fin 5 :=
  solveResidualFiveExact_loop G V s (edgesInList G V) [] (initEqualColor V 5 (by decide))

theorem solveResidualFiveExact_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ}
    (hs : 1 ≤ s) (hcard : V.card = 5 * s)
    (hAdm : IsAdmissibleOn G V 5) (hDeg5 : ∀ v ∈ V, degIn G V v ≤ 5)
    (hK5 : ∀ Q ⊆ V, Q.card = 5 → ¬ IsCliqueIn G Q) :
    IsEqualOn G V 5 (solveResidualFiveExact_fn G V s) := by
  set es := edgesInList G V
  have hSubAdm : ∀ (built : List (Fin N × Fin N)), (∀ e ∈ built, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      let H := graphOfEdgeList built
      IsAdmissibleOn H V 5 ∧ (∀ v ∈ V, degIn H V v ≤ 5) ∧ (∀ Q ⊆ V, Q.card = 5 → ¬ IsCliqueIn H Q) := fun built hb => by
    have hle : ∀ u v, (graphOfEdgeList built).Adj u v → G.Adj u v := fun u v ⟨_, hm⟩ => by
      rcases hm with h | h; exact (hb (u, v) h).2.2; exact (hb (v, u) h).2.2.symm
    have hdegLe : ∀ v, degIn (graphOfEdgeList built) V v ≤ degIn G V v := fun v =>
      card_le_card fun z hz => (mem_nbrsIn G).mpr ⟨((mem_nbrsIn _).mp hz).1, hle v z ((mem_nbrsIn _).mp hz).2⟩
    refine ⟨⟨fun u hu v hv huv => by have := hAdm.1 u hu v hv (hle u v huv); have := hdegLe u; have := hdegLe v; omega,
      fun Q hQ hc hcl => hAdm.2.1 Q hQ hc fun a ha b hb hab => hle a b (hcl a ha b hb hab),
      fun A B hA hB hd ho h1 hlt hsum hall => hAdm.2.2 A B hA hB hd ho h1 hlt hsum fun a ha b hb => hle a b (hall a ha b hb)⟩,
      fun v hv => (hdegLe v).trans (hDeg5 v hv),
      fun Q hQ hc hcl => hK5 Q hQ hc fun a ha b hb hab => hle a b (hcl a ha b hb hab)⟩
  have hLoop : ∀ (rem built : List (Fin N × Fin N)) (c0 : Fin N → Fin 5),
      (∀ e ∈ built, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      (∀ e ∈ rem, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      (∀ e ∈ rem, e ∉ built ∧ (e.2, e.1) ∉ built) →
      rem.Nodup → (∀ e ∈ rem, e.1 < e.2) →
      IsEqualOn (graphOfEdgeList built) V 5 c0 →
      IsEqualOn (graphOfEdgeList (rem.reverse ++ built)) V 5 (solveResidualFiveExact_loop G V s rem built c0) := by
    intro rem; induction rem with
    | nil => intro built c0 _ _ _ _ _ hc; simpa [solveResidualFiveExact_loop] using hc
    | cons e tl ih =>
      obtain ⟨u, v⟩ := e; intro built c0 hbuilt hrest hfresh hnd hlt hc0
      set built' := (u, v) :: built
      have huv_m := hrest (u, v) List.mem_cons_self
      have hbuilt' : ∀ e' ∈ built', e'.1 ∈ V ∧ e'.2 ∈ V ∧ G.Adj e'.1 e'.2 := fun e' he' => by
        rcases List.mem_cons.mp he' with rfl | hm; exact huv_m; exact hbuilt e' hm
      set H' := graphOfEdgeList built'
      have ⟨hAdm', hDeg5', hK5'⟩ := hSubAdm built' hbuilt'
      have hne_uv : u ≠ v := G.ne_of_adj huv_m.2.2
      have huv_H' : H'.Adj u v := ⟨hne_uv, Or.inl List.mem_cons_self⟩
      have hdelEq : delEdge H' u v = graphOfEdgeList built := by
        ext a b; simp only [delEdge, H', built', graphOfEdgeList, List.mem_cons, Prod.mk.injEq]
        have hf := hfresh (u, v) List.mem_cons_self
        constructor
        · rintro ⟨⟨hab, (⟨rfl, rfl⟩ | h1) | (⟨rfl, rfl⟩ | h2)⟩, hnot⟩
          exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim; exact ⟨hab, Or.inl h1⟩
          exact (hnot (Or.inr ⟨rfl, rfl⟩)).elim; exact ⟨hab, Or.inr h2⟩
        · rintro ⟨hab, h1 | h2⟩
          exact ⟨⟨hab, Or.inl (Or.inr h1)⟩, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact hf.1 h1; exact hf.2 h1⟩
          exact ⟨⟨hab, Or.inr (Or.inr h2)⟩, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact hf.2 h2; exact hf.1 h2⟩
      set c1 := holeRepairEdge H' V 5 u v c0
      set c1' :=
        match (List.finRange 5).find? (fun col => decide ((colorClassOn V c1 col).card = s - 1)),
              (List.finRange 5).find? (fun col => decide ((colorClassOn V c1 col).card = s + 1)) with
        | some iS, some iL => repairNearFiveExact_fn H' V s c1 iS iL
        | _, _ => c1
      have hc1 : IsEqualOn H' V 5 c1' := by
        rcases holeRepairEdge_spec H' (by decide : 3 ≤ 5) hcard hAdm'.1 hAdm'.2.1
            huv_m.1 huv_m.2.1 huv_H' (hdelEq.symm ▸ hc0) with hEq | hNear
        · dsimp only [c1']
          cases hfL : (List.finRange 5).find? (fun col => decide ((colorClassOn V c1 col).card = s + 1)) with
          | none =>
            cases (List.finRange 5).find? (fun col => decide ((colorClassOn V c1 col).card = s - 1)) <;> exact hEq
          | some iL =>
            exfalso
            have hiLc : (colorClassOn V c1 iL).card = s + 1 := by have := List.find?_some hfL; simpa using this
            have heqc : (colorClassOn V c1 iL).card = s := equalOn_class_card (by decide : 1 ≤ 5) hcard hEq iL
            omega
        · obtain ⟨iS0, iL0, hcl⟩ := nearOn_base_card (by decide : 2 ≤ 5) hcard hNear
          have hN0 : FixedPhase.Near H' V c1 s iS0 iL0 := ⟨hNear.1, hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2⟩
          dsimp only [c1']
          cases hfS : (List.finRange 5).find? (fun col => decide ((colorClassOn V c1 col).card = s - 1)) with
          | none =>
            exfalso
            have hb := List.find?_eq_none.mp hfS iS0 (List.mem_finRange iS0)
            have := hN0.short; simp [show (colorClassOn V c1 iS0).card = s - 1 by omega] at hb
          | some iS =>
            cases hfL : (List.finRange 5).find? (fun col => decide ((colorClassOn V c1 col).card = s + 1)) with
            | none =>
              exfalso
              have hb := List.find?_eq_none.mp hfL iL0 (List.mem_finRange iL0)
              simp [hN0.long] at hb
            | some iL =>
              have hiSc : (colorClassOn V c1 iS).card = s - 1 := by have := List.find?_some hfS; simpa using this
              have hiLc : (colorClassOn V c1 iL).card = s + 1 := by have := List.find?_some hfL; simpa using this
              have hSeq : iS = iS0 := by
                by_contra hne
                by_cases hL : iS = iL0
                · rw [hL] at hiSc; have := hN0.long; omega
                · have := hN0.full iS hne hL; omega
              have hLeq : iL = iL0 := by
                by_contra hne
                by_cases hS : iL = iS0
                · rw [hS] at hiLc; have := hN0.short; omega
                · have := hN0.full iL hS hne; omega
              subst hSeq; subst hLeq
              exact repairNearFiveExact_fn_spec H' hs hcard hAdm' hDeg5' hK5' hN0
      have htl_fresh : ∀ e' ∈ tl, e' ∉ built' ∧ (e'.2, e'.1) ∉ built' := fun e' he' => by
        have ⟨hf1, hf2⟩ := hfresh e' (List.mem_cons_of_mem _ he')
        have hne1 : e' ≠ (u, v) := fun h => (List.nodup_cons.mp hnd).1 (h ▸ he')
        have hne2 : (e'.2, e'.1) ≠ (u, v) := fun h => by
          have hlt' := hlt e' (List.mem_cons_of_mem _ he'); have hlt0 : u < v := hlt (u, v) List.mem_cons_self
          have h1 : e'.2 = u := congrArg Prod.fst h; have h2 : e'.1 = v := congrArg Prod.snd h
          rw [h1, h2] at hlt'; omega
        exact ⟨fun hm => by rcases List.mem_cons.mp hm with h | h <;> contradiction,
               fun hm => by rcases List.mem_cons.mp hm with h | h <;> contradiction⟩
      have hrec := ih built' c1' hbuilt' (fun e' he' => hrest e' (List.mem_cons_of_mem _ he'))
        htl_fresh (List.nodup_cons.mp hnd).2 (fun e' he' => hlt e' (List.mem_cons_of_mem _ he')) hc1
      have hlist_eq : ((u, v) :: tl).reverse ++ built = tl.reverse ++ built' := by simp [built', List.reverse_cons, List.append_assoc]
      rw [hlist_eq]; exact hrec
  have hrest : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2 := fun e he => by
    simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort] at he
    obtain ⟨u, hu, v, hv, h⟩ := he; split_ifs at h with hlt; cases h; exact ⟨hu, hv, hlt.2⟩
  have hlt : ∀ e ∈ es, e.1 < e.2 := fun e he => by
    simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort] at he
    obtain ⟨u, _, v, _, h⟩ := he; split_ifs at h with hlt'; cases h; exact hlt'.1
  have hnd : es.Nodup := by
    have hnd_vs := V.sort_nodup (· ≤ ·)
    unfold es edgesInList; rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, hnd_vs.imp_of_mem fun {u1 u2} _ _ hne p hp1 hp2 => by
      obtain ⟨v1, _, hv1⟩ := List.mem_filterMap.mp hp1; obtain ⟨v2, _, hv2⟩ := List.mem_filterMap.mp hp2
      split_ifs at hv1 with h1; split_ifs at hv2 with h2; cases hv1; cases hv2; exact hne rfl⟩
    have hinj : ∀ (l : List (Fin N)), l.Nodup →
        (l.filterMap (fun v => if u < v ∧ G.Adj u v then some (u, v) else none)).Nodup := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ihl =>
        intro hnd_l; have ⟨ha_not, hnd_tl⟩ := List.nodup_cons.mp hnd_l
        simp only [List.filterMap_cons]; split_ifs with hok
        · refine List.nodup_cons.mpr ⟨fun hm => ?_, ihl hnd_tl⟩
          obtain ⟨b, hb, hbeq⟩ := List.mem_filterMap.mp hm; split_ifs at hbeq with hok'; cases hbeq; exact ha_not hb
        · exact ihl hnd_tl
    exact hinj _ hnd_vs
  have hc := hLoop es [] (initEqualColor V 5 (by decide)) (fun _ h => by simp at h) hrest (fun _ _ => by simp) hnd hlt
    (initEqualColor_spec V (by decide) hcard)
  refine ⟨fun u hu v hv huv => ?_, hc.2⟩
  have hne : u ≠ v := G.ne_of_adj huv
  have hmem : (u, v) ∈ es.reverse ∨ (v, u) ∈ es.reverse := by
    rcases lt_or_gt_of_ne hne with h1 | h2
    · left; rw [List.mem_reverse]; simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
      exact ⟨u, hu, v, hv, by simp [h1, huv]⟩
    · right; rw [List.mem_reverse]; simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
      exact ⟨v, hv, u, hu, by simp [h2, huv.symm]⟩
  exact hc.1 u hu v hv ⟨hne, by simpa using hmem⟩

/-- **Residual `r = 5 ∧ Δ ≤ 5 ∧ K_5`-free Equal 5-Coloring** via one-by-one edge insertion! -/
theorem solveResidualFiveExact_exists (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ}
    (hs : 1 ≤ s) (hcard : V.card = 5 * s)
    (hAdm : IsAdmissibleOn G V 5) (hDeg5 : ∀ v ∈ V, degIn G V v ≤ 5)
    (hK5 : ∀ Q ⊆ V, Q.card = 5 → ¬ IsCliqueIn G Q) :
    ∃ g : Fin N → Fin 5, IsEqualOn G V 5 g :=
  ⟨solveResidualFiveExact_fn G V s, solveResidualFiveExact_fn_spec G hs hcard hAdm hDeg5 hK5⟩

/-- Computable ordinary `r = 5 ∧ Δ ≤ 5` (`5 ∣ |V|`) solver via `section6Solve 5`. -/
def solveOrdinaryFiveExact_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) : Fin N → Fin 5 :=
  (section6Solve 5 (by decide) (fun G' _ V' s' => solveResidualFiveExact_fn G' V' s') (s + 1) G V s).1

theorem solveOrdinaryFiveExact_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} (hs : 1 ≤ s) (hcard : V.card = 5 * s)
    (hAdm : IsAdmissibleOn G V 5) (hDeg5 : ∀ v ∈ V, degIn G V v ≤ 5) :
    IsEqualOn G V 5 (solveOrdinaryFiveExact_fn G V s) :=
  (section6Solve_spec 5 (by decide) 5 (by decide)
    (fun G' _ V' s' => solveResidualFiveExact_fn G' V' s')
    (fun G' _ V' s' hs3 hVc hAdm' _ hdeg5 hnoK5 =>
      solveResidualFiveExact_fn_spec G' (by omega) hVc hAdm' hdeg5 hnoK5)
    (s + 1) G V s (by omega) hs hcard hAdm hDeg5).1

/-- **Complete Ordinary `r = 5 ∧ Δ ≤ 5` (`5 ∣ |V|`) Construction** via `section6Solve 5` (`dCap = 5`)! -/
theorem solveOrdinaryFiveExact_exists (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} (hs : 1 ≤ s) (hcard : V.card = 5 * s)
    (hAdm : IsAdmissibleOn G V 5) (hDeg5 : ∀ v ∈ V, degIn G V v ≤ 5) :
    ∃ g : Fin N → Fin 5, IsEqualOn G V 5 g :=
  ⟨solveOrdinaryFiveExact_fn G V s, solveOrdinaryFiveExact_fn_spec G hs hcard hAdm hDeg5⟩

/-- Computable ordinary `r = 5 ∧ Δ ≤ 5` equitable solver for arbitrary `C.card`. -/
def solveOrdinaryFiveExactEquitable_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : Finset (Fin N)) : Fin N → Fin 5 :=
  if C.card = 0 then fun _ => 0
  else
    let pad := (5 - C.card % 5) % 5
    let cp := solveOrdinaryFiveExact_fn (BicliqueTransfer.paddedGraph G pad)
      (BicliqueTransfer.paddedSet C pad) ((C.card + pad) / 5)
    fun v => cp (Fin.castAdd pad v)

theorem solveOrdinaryFiveExactEquitable_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C : Finset (Fin N)} (hAdm : IsAdmissibleOn G C 5) (hDeg5 : ∀ v ∈ C, degIn G C v ≤ 5) :
    BicliqueTransfer.IsEquitableOn G C 5 (solveOrdinaryFiveExactEquitable_fn G C) := by
  unfold solveOrdinaryFiveExactEquitable_fn
  by_cases h0 : C.card = 0
  · rw [ite_eq_left h0]
    have hCe : C = ∅ := Finset.card_eq_zero.mp h0; subst hCe
    exact ⟨fun _ h => by simp at h, fun _ _ => by simp [colorClassOn]⟩
  · rw [ite_eq_right h0]
    dsimp only
    set pad := (5 - C.card % 5) % 5
    have hpad_lt : pad < 5 := Nat.mod_lt _ (by decide)
    have hdiv5 : (C.card + pad) % 5 = 0 := by unfold pad; omega
    have hs1 : 1 ≤ (C.card + pad) / 5 := by omega
    have hps := BicliqueTransfer.paddedSet_spec G (C := C) (r := 5) hpad_lt
    have hcard_eq : (BicliqueTransfer.paddedSet C pad).card = 5 * ((C.card + pad) / 5) := by rw [hps.1]; omega
    have hcp := solveOrdinaryFiveExact_fn_spec (BicliqueTransfer.paddedGraph G pad) hs1 hcard_eq
      (hps.2.2.2.2.2.1 hAdm) (hps.2.2.2.2.1 5 hDeg5 (by omega))
    exact hps.2.2.2.2.2.2 _ hcp

/-- **Equitable Ordinary `r = 5 ∧ Δ ≤ 5` (arbitrary order `C.card`)** via `< 5`-vertex padding! -/
theorem solveOrdinaryFiveExactEquitable_exists (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C : Finset (Fin N)} (hAdm : IsAdmissibleOn G C 5) (hDeg5 : ∀ v ∈ C, degIn G C v ≤ 5) :
    ∃ g : Fin N → Fin 5, BicliqueTransfer.IsEquitableOn G C 5 g :=
  ⟨solveOrdinaryFiveExactEquitable_fn G C, solveOrdinaryFiveExactEquitable_fn_spec G hAdm hDeg5⟩

/-- Computable full `r = 5 ∧ Δ ≤ 5` equitable coloring solver. -/
def solveFiveExact_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) : Option (Fin N → Fin 5) :=
  (BicliqueTransfer.solveByComponents G V 5 (by decide) (solveOrdinaryFiveExactEquitable_fn G)).1

theorem solveFiveExact_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} (hDeg5 : ∀ v ∈ V, degIn G V v ≤ 5) :
    match solveFiveExact_fn G V with
    | some c => IsEquitableOn G V 5 c
    | none =>
        (∃ C ⊆ V, BicliqueTransfer.IsCliqueExceptionOn G 5 C) ∨
        (∃ B ⊆ V, BicliqueTransfer.IsOddShoreBicliqueOn G 5 B ∧ IsRigidOn G (V \ B) 5) := by
  have hOre : HasOreOn G V 10 := fun u hu v hv _ => by have := hDeg5 u hu; have := hDeg5 v hv; omega
  have hOrd : ∀ C ∈ componentsOf G V, BicliqueTransfer.classifyComp G 5 C = BicliqueTransfer.CompKind.ordinary →
      BicliqueTransfer.IsEquitableOn G C 5 (solveOrdinaryFiveExactEquitable_fn G C) := fun C hCm hkind => by
    obtain ⟨hCV, hCne, hCcl, hCconn⟩ := (componentsOf_spec G V).1 C hCm
    have hAdm := (BicliqueTransfer.classifyComp_spec G (by decide) hOre hCV hCne hCcl hCconn).2.2.2.2 hkind
    have hCdeg : ∀ v ∈ C, degIn G C v ≤ 5 := fun v hv => (degIn_mono G hCV v).trans (hDeg5 v (hCV hv))
    exact solveOrdinaryFiveExactEquitable_fn_spec G hAdm hCdeg
  have hcert := BicliqueTransfer.solveByComponents_certificate G (by decide : 3 ≤ 5) hOre
    (solveOrdinaryFiveExactEquitable_fn G) hOrd
  unfold solveFiveExact_fn
  cases hres : (BicliqueTransfer.solveByComponents G V 5 (by decide) (solveOrdinaryFiveExactEquitable_fn G)).1 with
  | none => exact hcert.1 hres
  | some c => exact hcert.2.1 c hres

/-- **FULL `r = 5 ∧ Δ ≤ 5` THEOREM**:
For EVERY graph `G[V]` with `Δ(G[V]) ≤ 5`, produces either an equitable 5-coloring of `V`,
a `K_6` clique component, OR an odd-shore `K_{m, 10-m}` (`K_{5,5}`) component whose complement is rigid! -/
theorem solveFiveExact_full (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} (hDeg5 : ∀ v ∈ V, degIn G V v ≤ 5) :
    (∃ c : Fin N → Fin 5, IsEquitableOn G V 5 c) ∨
    (∃ C ⊆ V, BicliqueTransfer.IsCliqueExceptionOn G 5 C) ∨
    (∃ B ⊆ V, BicliqueTransfer.IsOddShoreBicliqueOn G 5 B ∧ IsRigidOn G (V \ B) 5) := by
  have hs := solveFiveExact_fn_spec G hDeg5
  cases h : solveFiveExact_fn G V with
  | some c => rw [h] at hs; exact Or.inl ⟨c, hs⟩
  | none => rw [h] at hs; exact Or.inr hs

end KKMS.FiveColorExact
