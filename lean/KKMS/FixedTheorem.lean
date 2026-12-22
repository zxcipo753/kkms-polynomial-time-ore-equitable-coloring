module

public import KKMS.FixedReplayTwo
public import KKMS.FixedDescent
public import KKMS.FixedBoundary
public import KKMS.HoleMove
public import KKMS.CompensationRAM

@[expose] public section

/-! Section 9.11 (`sec:fdcost`): **100% Computable Full Unconditional Theorem 1.8 (Fixed-Palette Construction)**!
Assembles all computable Section 9 phase solvers (`b = 1` via `FixedOneInacc.solveOneInacc`,
`b ≥ 3` biclique cleaning via `FixedChainLoop.cleanAllBicliques`, `a = 1` via
`FixedLocalTest.solveOneAcc_fn`, leaf sweep `a ≥ b + 1` via `FixedLocalTest.testAllLeavesLocal_fn`,
boundary `a = b + 1` via `FixedBoundary.solveBoundary_fn`, helper environment `a ≥ b + 2` via
`FixedHelpers.initHelperEnv_fn`, `b ≥ 3` descent via `FixedDescent.solveDescent_fn`, and `b = 2`
replay via `FixedReplayTwo.solveReplayTwo_fn`) into:
1. `solvePhaseFixed_fn` & `solveNearFixed_fn`: 100% computable phase/near closures collecting every
   actually executed recursive `FixedSchedule.CallTree` (`≤ 1` per palette `b ∈ {3, ..., r - 1}`,
   with capacity contraction `b * s + 1 ≤ r * (s - 1)`).
2. `solveDivisibleStep_fn` & `divOracleFixed`: 100% computable strong recursion on `r ≥ 3`
   (base `r = 3` from `FixedBalance.divOracleThree`, step `r ≥ 4` via edge-by-edge
   `HoleMove.holeRepairEdge`) returning BOTH the equal `r`-coloring AND its actual executed
   `FixedSchedule.CallTree` (ZERO `noncomputable`, ZERO `Classical`, ZERO `.choose`, ZERO `idle`!).
3. `solveOrdinaryFixed_fn`: 100% computable arbitrary-order ordinary component solver
   (`V.card ≤ r` direct `O(n)` injective coloring; `r < V.card` computable `K_p` clique padding
   via `padGraph` to divisible order `V.card + p < 2 * V.card`), returning `(c, tr)` with proved
   `CallTree.Valid` and `CallTree.ConnectedValid` on the ACTUAL executed `CallTree` `tr`!
4. `solveFixedByComponents_fn` & `theorem1_8_fixed_palette`: full arbitrary (possibly disconnected)
   graphs with `Δ ≤ r` via `BicliqueTransfer.solveByComponents`, returning both the exact coloring
   decision and the list of actually executed ordinary-component `CallTree`s with tightened v4.0.0
   bounds `O(M^{18}(1 + rM)^{r - 3})` (`O_r(n^{r + 15})`), `O(n^6)` words, and connected-input
   `n^{O(1 + s log r)}` directly on the executed `CallTree`s! -/

namespace KKMS.FixedTheorem

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance
  FixedChains FixedChainLoop FixedLocalEngine FixedLocalTest FixedBoundary FixedHelpers
  FixedDescent FixedReplayCore FixedReplayTwo FixedSchedule BicliqueTransfer

variable {n r s : ℕ}

/-! ### 1. Automatic structural properties of the initial payer set `D = payers G V c S` -/

/-- When `b = 2`, the initial payer set `D = payers G V c S` is the union of two color classes
of the proper coloring `c`, hence automatically bipartite (`IsBipartiteOn G D`). -/
lemma initial_payers_bipartite (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {c : Fin n → Fin r} {S L : Fin r}
    (hnear : Near G V c s S L) (hsh : shift G V c S L = none)
    (hb2 : (FixedPhase.colors G V c S).card = 2) :
    IsBipartiteOn G (FixedPhase.payers G V c S) := by
  set A := accessibleClasses G V r c S
  set B := FixedPhase.colors G V c S
  set D := FixedPhase.payers G V c S
  have hLnotA : L ∉ A := (shift_spec G hnear).1.mp hsh
  have hLB : L ∈ B := mem_sdiff.mpr ⟨mem_univ L, hLnotA⟩
  have hErCard : (B.erase L).card = 1 := by rw [card_erase_of_mem hLB, hb2]
  obtain ⟨L2, hL2eq⟩ := card_eq_one.mp hErCard
  have hBeq : B = {L, L2} := by
    ext k; simp only [mem_insert, mem_singleton]
    by_cases hkL : k = L
    · subst k; simp [hLB]
    · have : k ∈ B.erase L ↔ k = L2 := by rw [hL2eq, mem_singleton]
      simp [hkL, ← this]
  refine ⟨colorClassOn V c L, fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, by rw [(mem_filter.mp hx).2]; exact hLnotA⟩,
    fun x hx y hy hxy => hnear.proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm),
    fun x hx y hy hxy => ?_⟩
  have hcx : c x = L2 := by
    obtain ⟨hxD, hxNotL⟩ := mem_sdiff.mp hx
    have hxB : c x ∈ B := mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hxD).2⟩
    rw [hBeq] at hxB
    exact mem_singleton.mp ((mem_insert.mp hxB).resolve_left fun e => hxNotL (mem_filter.mpr ⟨(mem_filter.mp hxD).1, e⟩))
  have hcy : c y = L2 := by
    obtain ⟨hyD, hyNotL⟩ := mem_sdiff.mp hy
    have hyB : c y ∈ B := mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hyD).2⟩
    rw [hBeq] at hyB
    exact mem_singleton.mp ((mem_insert.mp hyB).resolve_left fun e => hyNotL (mem_filter.mpr ⟨(mem_filter.mp hyD).1, e⟩))
  exact hnear.proper x (mem_filter.mp (mem_sdiff.mp hx).1).1 y (mem_filter.mp (mem_sdiff.mp hy).1).1 hxy (hcx.trans hcy.symm)

/-- For any `b = |colors G V c S|`, the initial payer set `D = payers G V c S` is properly
`b`-colored by `c`, hence automatically contains NO `(b + 1)`-clique (`NoClique G D b`)! -/
lemma initial_payers_noClique (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {c : Fin n → Fin r} {S L : Fin r}
    (hnear : Near G V c s S L) :
    NoClique G (FixedPhase.payers G V c S) (FixedPhase.colors G V c S).card := by
  intro Q ⟨hQD, hQcard, hQcl⟩
  have hMaps : Q.image c ⊆ FixedPhase.colors G V c S := by
    intro k hk; obtain ⟨x, hxQ, rfl⟩ := mem_image.mp hk
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp (hQD hxQ)).2⟩
  have hInj : Set.InjOn c (Q : Set (Fin n)) := fun x hx y hy heq => by
    by_contra hne
    exact hnear.proper x (mem_filter.mp (hQD hx)).1 y (mem_filter.mp (hQD hy)).1 (hQcl x hx y hy hne) heq
  have hle := card_le_card hMaps
  rw [card_image_of_injOn hInj, hQcard] at hle
  omega

/-- For `A = accessibleClasses G V r c S` and `D = payers G V c S`, every accessible color class
in `V \ D` equals its class in `V`, so `AccessTree.edge` agrees on `A`. -/
lemma edge_sdiff_payers_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {c : Fin n → Fin r} {S : Fin r}
    {i j : Fin r} (hi : i ∈ accessibleClasses G V r c S) (hj : j ∈ accessibleClasses G V r c S) :
    AccessTree.edge G (V \ FixedPhase.payers G V c S) c i j ↔ AccessTree.edge G V c i j := by
  have hEq : ∀ k ∈ accessibleClasses G V r c S,
      colorClassOn (V \ FixedPhase.payers G V c S) c k = colorClassOn V c k := fun k hk => by
    ext x; simp only [colorClassOn, FixedPhase.payers, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨hxV, _⟩, hcx⟩; exact ⟨hxV, hcx⟩
    · rintro ⟨hxV, hcx⟩; exact ⟨⟨hxV, fun h => h.2 (hcx.symm ▸ hk)⟩, hcx⟩
  rw [AccessTree.edge_iff, AccessTree.edge_iff]
  simp only [HasMoveArc, MoveWitness, hEq i hi, hEq j hj]

/-! ### 2. Computable single-phase closure (`solvePhaseFixed_fn`) & near-coloring closure (`solveNearFixed_fn`) -/

/-- Computable preprocessing helper for `solvePhaseFixed_fn` (biclique cleaning when `b ≥ 3`). -/
def solvePhasePrep_fn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V D : Finset (Fin n)) (A : Finset (Fin r)) {b : ℕ} (hBcard : (univ \ A).card = b)
    (S : Fin r) (t0 : Tree r) (c : Fin n → Fin r) (s : ℕ)
    (oracle : 3 ≤ b → DivOracle n b) :
    (PhaseExit n r × Option FixedSchedule.CallTree) ⊕ ((Fin n → Fin r) × Finset (Fin n) × Tree r) :=
  if hb3 : 3 ≤ b then
    if A = {S} then
      match cleanAllBicliques G (s := s) (oracle hb3) hb3 V D A hBcard S S t0 c with
      | .exit ex ot => .inl (ex, ot)
      | .done c1 D1 _ => .inr (c1, D1, t0)
    else
      let res0 := LeafRouting.route A S (AccessTree.edge G (V \ D) c) A.card t0
      let tInit := res0.1
      let H0 := res0.2.1
      match cleanAllBicliques G (s := s) (oracle hb3) hb3 V D A hBcard S H0 tInit c with
      | .exit ex ot => .inl (ex, ot)
      | .done c1 D1 _ => .inr (c1, D1, tInit)
  else .inr (c, D, t0)

lemma colors_card_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (c : Fin n → Fin r) (S : Fin r) :
    (univ \ accessibleClasses G V r c S).card = (FixedPhase.colors G V c S).card := rfl

/-- **100% Computable Single-Phase Closure (`solvePhaseFixed_fn`)**:
Given `(V, c, s, S, L)` and a divisible oracle for palette `b = |colors G V c S|` (needed ONLY
if `3 ≤ b`), executes the Section 9 phase algorithm and returns `(ex, ot)` where `ot` is the
actual executed recursive `CallTree` (if any). -/
def solvePhaseFixed_fn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (c : Fin n → Fin r) (s : ℕ) (S L : Fin r)
    (oracle : 3 ≤ (FixedPhase.colors G V c S).card → DivOracle n (FixedPhase.colors G V c S).card) :
    PhaseExit n r × Option FixedSchedule.CallTree :=
  let A := accessibleClasses G V r c S
  let B := FixedPhase.colors G V c S
  let b := B.card
  let D := FixedPhase.payers G V c S
  if b = 1 then
    (PhaseExit.equal (solveOneInacc G (s := s) V c S L).1, none)
  else if hb2 : 2 ≤ b then
    let hBcard : (univ \ A).card = b := colors_card_eq G V c S
    let t0 := AccessTree.tree G V c S
    match solvePhasePrep_fn G V D A hBcard S t0 c s oracle with
    | .inl res => res
    | .inr (c1, D1, t1) =>
      if A.card = 1 then
        solveOneAcc_fn G (s := s) V D1 A hBcard S t0 c1 hb2 oracle
      else
        let res1 := LeafRouting.route A S (AccessTree.edge G (V \ D1) c1) A.card t1
        let tL := res1.1
        match testAllLeavesLocal_fn G (s := s) V D1 A hBcard S tL c1 hb2 oracle with
        | some res => res
        | none =>
          if A.card = b + 1 then
            solveBoundary_fn G (s := s) V D1 A hBcard S c1 hb2 oracle
          else
            match initHelperEnv_fn G (s := s) V D1 A hBcard S c1 t1 hb2 oracle with
            | .inl res => res
            | .inr hs =>
              if hb3 : 3 ≤ b then
                solveDescent_fn G (s := s) V A hBcard hs hb3 (oracle hb3)
              else if hbEq2 : b = 2 then
                (solveReplayTwo_fn G s V A (hbEq2 ▸ hBcard) hs, none)
              else (PhaseExit.equal c1, none)
  else (PhaseExit.equal c, none)

set_option maxHeartbeats 1200000 in
theorem solvePhaseFixed_fn_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {c : Fin n → Fin r} {S L : Fin r}
    (hr : 4 ≤ r) (hnear : Near G V c s S L) (hsh : shift G V c S L = none)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hOddNoBic : Odd r → NoBiclique G V r)
    (oracle : 3 ≤ (FixedPhase.colors G V c S).card → DivOracle n (FixedPhase.colors G V c S).card) :
    let res := solvePhaseFixed_fn G V c s S L oracle
    res.1.Valid G V (accessibleClasses G V r c S) s ∧
    OracleTreeOk (FixedPhase.colors G V c S).card V.card s res.2 := by
  unfold solvePhaseFixed_fn
  dsimp only
  let A := accessibleClasses G V r c S
  let B := FixedPhase.colors G V c S
  let b := B.card
  let D := FixedPhase.payers G V c S
  have hLnotA : L ∉ A := (shift_spec G hnear).1.mp hsh
  have hLB : L ∈ B := mem_sdiff.mpr ⟨mem_univ L, hLnotA⟩
  have hbPos : 1 ≤ b := card_pos.mpr ⟨L, hLB⟩
  let hBcard : (univ \ A).card = b := colors_card_eq G V c S
  by_cases hb1 : b = 1
  · rw [ite_eq_left hb1]; dsimp only
    have hlong : B = {L} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hLB) (by rw [card_singleton]; omega)).symm
    exact ⟨(solveOneInacc_spec G hr hnear hd hlong).1, oracleTreeOk_none b V.card s⟩
  · have hb2 : 2 ≤ b := by omega
    rw [ite_eq_right hb1, dite_eq_left hb2]
    have st0 : PhaseState G V A S b s c D := nearToPhaseState G hnear hsh hb2
    let t0 := AccessTree.tree G V c S
    have ht0Valid : Valid A S (AccessTree.edge G (V \ D) c) t0 := by
      have hV := AccessTree.valid G V c S
      refine ⟨hV.1, fun w hw => ?_⟩
      obtain ⟨hpA, hE, hlt⟩ := hV.2 w hw
      exact ⟨hpA, (edge_sdiff_payers_iff G (mem_of_mem_erase hw) hpA).mpr hE, hlt⟩
    have hPrepSpec : match solvePhasePrep_fn G V D A hBcard S t0 c s oracle with
        | .inl res => res.1.Valid G V A s ∧ OracleTreeOk b V.card s res.2
        | .inr (c1, D1, t1) =>
          PhaseState G V A S b s c1 D1 ∧
          ((b = 2 → IsBipartiteOn G D1) ∧ (3 ≤ b → IsClean G D1 b)) ∧
          (2 ≤ A.card → Valid A S (AccessTree.edge G (V \ D1) c1) t1) := by
      unfold solvePhasePrep_fn
      by_cases hb3 : 3 ≤ b
      · rw [dite_eq_left hb3]
        have hnoc0 : NoClique G D b := initial_payers_noClique G hnear
        by_cases hA1 : A = {S}
        · rw [ite_eq_left hA1]
          have hclean := cleanAllBicliques_spec G (oracle hb3) (hB := hBcard) hb3 st0 hd hnoc0
            (t := t0) (H := S) (Or.inl ⟨hA1, rfl⟩)
          cases hres : cleanAllBicliques G (s := s) (oracle hb3) hb3 V D A hBcard S S t0 c with
          | exit ex ot =>
            rw [hres] at hclean; dsimp only at hclean ⊢
            exact ⟨hclean.1, oracleTreeOk_mono (card_le_card st0.sub) le_rfl hclean.2⟩
          | done c1 D1 _ =>
            rw [hres] at hclean; dsimp only at hclean ⊢
            exact ⟨hclean.1, ⟨fun h => by omega, fun _ => hclean.2.1⟩,
              fun h2 => by rw [hA1, card_singleton] at h2; omega⟩
        · rw [ite_eq_right hA1]
          have hA2 : 2 ≤ A.card := by
            have h1 : 1 ≤ A.card := card_pos.mpr ⟨S, st0.hSA⟩
            by_contra hlt
            have hEq1 : A.card = 1 := by omega
            exact hA1 (eq_of_subset_of_card_le (singleton_subset_iff.mpr st0.hSA) (by simp [hEq1])).symm
          obtain ⟨htInit, hH0, hH0leaf, _, _, _⟩ :=
            LeafRouting.leaves A S (AccessTree.edge G (V \ D) c) hA2 t0 ht0Valid
          have hclean := cleanAllBicliques_spec G (oracle hb3) (hB := hBcard) hb3 st0 hd hnoc0
            (Or.inr ⟨hH0, htInit, hH0leaf⟩)
          dsimp only
          cases hres : cleanAllBicliques G (s := s) (oracle hb3) hb3 V D A hBcard S
              (LeafRouting.route A S (AccessTree.edge G (V \ D) c) A.card t0).2.1
              (LeafRouting.route A S (AccessTree.edge G (V \ D) c) A.card t0).1 c with
          | exit ex ot =>
            rw [hres] at hclean; dsimp only at hclean ⊢
            exact ⟨hclean.1, oracleTreeOk_mono (card_le_card st0.sub) le_rfl hclean.2⟩
          | done c1 D1 _ =>
            rw [hres] at hclean; dsimp only at hclean ⊢
            obtain ⟨st1, hCl1, hTerm1, _, _⟩ := hclean
            have ht1 : Valid A S (AccessTree.edge G (V \ D1) c1)
                (LeafRouting.route A S (AccessTree.edge G (V \ D) c) A.card t0).1 :=
              (hTerm1.resolve_left fun ⟨h, _⟩ => hA1 h).2.1
            exact ⟨st1, ⟨fun h => by omega, fun _ => hCl1⟩, fun _ => ht1⟩
      · rw [dite_eq_right hb3]
        have hbEq2 : b = 2 := by omega
        exact ⟨st0, ⟨fun _ => initial_payers_bipartite G hnear hsh hbEq2, fun h => by omega⟩, fun _ => ht0Valid⟩
    cases hpr : solvePhasePrep_fn G V D A hBcard S t0 c s oracle with
    | inl res => rw [hpr] at hPrepSpec; exact hPrepSpec
    | inr triple =>
      rcases triple with ⟨c1, D1, t1⟩
      rw [hpr] at hPrepSpec; dsimp only at hPrepSpec ⊢
      obtain ⟨st1, hStruct1, ht1Fun⟩ := hPrepSpec
      by_cases hA1 : A.card = 1
      · rw [ite_eq_left hA1]
        have hAS : A = {S} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr st1.hSA) (by simp [hA1])).symm
        have hsp := solveOneAcc_fn_spec G (hB := hBcard) (t := t0) st1 hd hStruct1 hAS oracle
        exact ⟨hsp.1, oracleTreeOk_mono (card_le_card st1.sub) le_rfl hsp.2⟩
      · rw [ite_eq_right hA1]
        have hA2 : 2 ≤ A.card := by have := card_pos.mpr ⟨S, st1.hSA⟩; omega
        have ht1 := ht1Fun hA2
        let res1 := LeafRouting.route A S (AccessTree.edge G (V \ D1) c1) A.card t1
        let tL := res1.1
        let X0 := res1.2.1
        obtain ⟨htL, hX0, hX0leaf, _, hX0uniq, _⟩ := LeafRouting.leaves A S (AccessTree.edge G (V \ D1) c1) hA2 t1 ht1
        have htall := testAllLeavesLocal_fn_spec G (hB := hBcard) st1 hd hStruct1 htL hX0 hX0leaf hX0uniq oracle
        cases htlRes : testAllLeavesLocal_fn G (s := s) V D1 A hBcard S tL c1 hb2 oracle with
        | some res =>
          rw [htlRes] at htall; dsimp only at htall ⊢
          exact ⟨htall.1, oracleTreeOk_mono (card_le_card st1.sub) le_rfl htall.2⟩
        | none =>
          rw [htlRes] at htall; dsimp only at htall ⊢
          obtain ⟨hallPress, hLgeB, hAge⟩ := htall
          by_cases hAbnd : A.card = b + 1
          · rw [ite_eq_left hAbnd]
            have hOddR : Odd r := ⟨b, by have := st1.hAb; omega⟩
            have hFullPress : ∀ X ∈ A.erase S,
                2 * b * (movable G (V \ D1) c1 A X).card + 2 ≤ ∑ x ∈ movable G (V \ D1) c1 A X, degIn G D1 x := by
              set Leaves := (A.erase S).filter (fun X => X ∉ internal A S tL)
              have hErCard : (A.erase S).card = b := by rw [card_erase_of_mem st1.hSA, hAbnd]; omega
              have hEq : Leaves = A.erase S := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
              intro X hX
              have hXL : X ∉ internal A S tL := (mem_filter.mp (show X ∈ Leaves from hEq.symm ▸ hX)).2
              exact (hallPress X hX hXL).1
            have hsb := solveBoundary_fn_spec G (hB := hBcard) st1 hd hStruct1 hAbnd (hOddNoBic hOddR) hFullPress oracle
            exact ⟨hsb.1, oracleTreeOk_mono (card_le_card st1.sub) le_rfl hsb.2⟩
          · rw [ite_eq_right hAbnd]
            have hAge2 : b + 2 ≤ A.card := by omega
            have hih := initHelperEnv_fn_spec G (hB := hBcard) st1 hd hStruct1 hAge2 ht1 oracle
            cases hihRes : initHelperEnv_fn G (s := s) V D1 A hBcard S c1 t1 hb2 oracle with
            | inl res =>
              rw [hihRes] at hih; dsimp only at hih ⊢
              exact ⟨hih.1, oracleTreeOk_mono (card_le_card st1.sub) le_rfl hih.2⟩
            | inr hs =>
              rw [hihRes] at hih; dsimp only at hih ⊢
              obtain ⟨hhsVal, hhsD⟩ := hih
              by_cases hb3 : 3 ≤ b
              · rw [dite_eq_left hb3]
                have hsd := solveDescent_fn_spec G (hB := hBcard) hhsVal hb3 hd (oracle hb3)
                exact ⟨hsd.1, oracleTreeOk_mono (by rw [hhsD]; exact card_le_card st1.sub) le_rfl hsd.2⟩
              · have hbEq2 : b = 2 := by omega
                rw [dite_eq_right hb3, dite_eq_left hbEq2]; dsimp only
                have hhsVal2 : hs.Valid G V A 2 s := hbEq2 ▸ hhsVal
                exact ⟨solveReplayTwo_fn_spec G (hB := hbEq2 ▸ hBcard) hhsVal2 hd, oracleTreeOk_none b V.card s⟩

/-- Computable near-coloring closure loop (`solveNearFixed_loop`): strictly decreases
`b = |colors G V c S|` across phases and records every executed recursive `(b, tr)` call. -/
def solveNearFixed_loop (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (s : ℕ)
    (oracles : ∀ b : ℕ, 3 ≤ b → b < r → DivOracle n b) :
    ℕ → (Fin n → Fin r) → Fin r → Fin r → (Fin n → Fin r) × List (ℕ × FixedSchedule.CallTree)
  | 0, c, S, L =>
    match shift G V c S L with
    | some f => (f, [])
    | none => (c, [])
  | fuel + 1, c, S, L =>
    match shift G V c S L with
    | some f => (f, [])
    | none =>
      let b := (FixedPhase.colors G V c S).card
      if hblt : b < r then
        let res := solvePhaseFixed_fn G V c s S L (fun hb3 => oracles b hb3 hblt)
        let headCalls : List (ℕ × FixedSchedule.CallTree) :=
          match res.2 with
          | some tr => [(b, tr)]
          | none => []
        match res.1 with
        | .equal f => (f, headCalls)
        | .wider f S' L' =>
          let sub := solveNearFixed_loop G V s oracles fuel f S' L'
          (sub.1, headCalls ++ sub.2)
      else (c, [])

/-- **100% Computable Near-Coloring Closure (`solveNearFixed_fn`)**. -/
def solveNearFixed_fn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (c : Fin n → Fin r) (s : ℕ) (S L : Fin r)
    (oracles : ∀ b : ℕ, 3 ≤ b → b < r → DivOracle n b) :
    (Fin n → Fin r) × List (ℕ × FixedSchedule.CallTree) :=
  solveNearFixed_loop G V s oracles r c S L

theorem solveNearFixed_fn_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {c : Fin n → Fin r} {S L : Fin r}
    (hr : 4 ≤ r) (hnear : Near G V c s S L)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hOddNoBic : Odd r → NoBiclique G V r)
    (oracles : ∀ b : ℕ, 3 ≤ b → b < r → DivOracle n b) :
    let res := solveNearFixed_fn G V c s S L oracles
    IsEqualOn G V r res.1 ∧
    (res.2.map Prod.fst).Nodup ∧
    ∀ p ∈ res.2, 3 ≤ p.1 ∧ p.1 < r ∧ p.1 * s + 1 ≤ r * (s - 1) ∧ OracleTreeOk p.1 V.card s (some p.2) := by
  suffices h : ∀ (fuel : ℕ) (c : Fin n → Fin r) (S L : Fin r),
      Near G V c s S L → (FixedPhase.colors G V c S).card ≤ fuel →
      let res := solveNearFixed_loop G V s oracles fuel c S L
      IsEqualOn G V r res.1 ∧
      (res.2.map Prod.fst).Nodup ∧
      ∀ p ∈ res.2, 3 ≤ p.1 ∧ p.1 ≤ (FixedPhase.colors G V c S).card ∧
        p.1 < r ∧ p.1 * s + 1 ≤ r * (s - 1) ∧ OracleTreeOk p.1 V.card s (some p.2) by
    have h1 := h r c S L hnear (by simpa using card_le_univ (FixedPhase.colors G V c S))
    exact ⟨h1.1, h1.2.1, fun p hp => let q := h1.2.2 p hp; ⟨q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩⟩
  intro fuel
  induction fuel with
  | zero =>
    intro c S L hn hle
    unfold solveNearFixed_loop
    cases hsh : shift G V c S L with
    | some f => exact ⟨(shift_spec G hn).2 f hsh, List.nodup_nil, fun _ hp => nomatch hp⟩
    | none =>
      exfalso
      have hL : L ∈ FixedPhase.colors G V c S := mem_sdiff.mpr ⟨mem_univ _, (shift_spec G hn).1.mp hsh⟩
      have hpos : 1 ≤ (FixedPhase.colors G V c S).card := card_pos.mpr ⟨L, hL⟩
      omega
  | succ fuel ih =>
    intro c S L hn hle
    unfold solveNearFixed_loop
    cases hsh : shift G V c S L with
    | some f => exact ⟨(shift_spec G hn).2 f hsh, List.nodup_nil, fun _ hp => nomatch hp⟩
    | none =>
      set A := accessibleClasses G V r c S
      set b := (FixedPhase.colors G V c S).card
      have hblt : b < r := by
        have h1 : A.card + b = r := by
          have : FixedPhase.colors G V c S = univ \ A := rfl
          rw [show b = (univ \ A).card from rfl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
          have : A.card ≤ r := by simpa using card_le_univ A
          omega
        have hpos : 1 ≤ A.card := card_pos.mpr ⟨S, (accessibleClasses_spec G V r c S).1⟩
        omega
      rw [dite_eq_left hblt]; dsimp only
      have hcap : b * s + 1 ≤ r * (s - 1) := FixedPhase.capacity G hn hsh hd
      have hph := solvePhaseFixed_fn_spec G hr hn hsh hd hOddNoBic (fun hb3 => oracles b hb3 hblt)
      set res := solvePhaseFixed_fn G V c s S L (fun hb3 => oracles b hb3 hblt)
      have hheadOk : ∀ tr, res.2 = some tr → 3 ≤ b ∧ OracleTreeOk b V.card s (some tr) := fun tr htr => by
        have hok : OracleTreeOk b V.card s (some tr) := htr ▸ hph.2
        have h3 : 3 ≤ b := (hok (max 1 V.card) (max 1 s) 1 (le_max_left _ _) (le_max_left _ _) le_rfl
          (le_max_right _ _) (le_max_right _ _) tr rfl).1
        exact ⟨h3, hok⟩
      cases hEx : res.1 with
      | equal f =>
        have hEqf : IsEqualOn G V r f := by have := hph.1; rwa [hEx] at this
        cases hOt : res.2 with
        | none => exact ⟨hEqf, List.nodup_nil, fun _ hp => nomatch hp⟩
        | some tr =>
          obtain ⟨h3, hok⟩ := hheadOk tr hOt
          exact ⟨hEqf, by simp, fun p hp => by
            simp only [List.mem_singleton] at hp; rw [hp]
            exact ⟨h3, le_rfl, hblt, hcap, hok⟩⟩
      | wider f S' L' =>
        have hW : Near G V f s S' L' ∧ A.card < (accessibleClasses G V r f S').card := by
          have := hph.1; rwa [hEx] at this
        have hb'lt : (FixedPhase.colors G V f S').card < b := by
          have h1 : A.card + b = r := by
            rw [show b = (univ \ A).card from rfl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
            have : A.card ≤ r := by simpa using card_le_univ A
            omega
          have h2 : (accessibleClasses G V r f S').card + (FixedPhase.colors G V f S').card = r := by
            rw [FixedPhase.colors, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
            have : (accessibleClasses G V r f S').card ≤ r := by simpa using card_le_univ (accessibleClasses G V r f S')
            omega
          omega
        have hrec := ih f S' L' hW.1 (by omega)
        cases hOt : res.2 with
        | none =>
          dsimp only; rw [List.nil_append]
          exact ⟨hrec.1, hrec.2.1, fun p hp => let q := hrec.2.2 p hp; ⟨q.1, q.2.1.trans hb'lt.le, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩⟩
        | some tr =>
          dsimp only; rw [List.singleton_append]
          obtain ⟨h3, hok⟩ := hheadOk tr hOt
          have hbNotMem : b ∉ (solveNearFixed_loop G V s oracles fuel f S' L').2.map Prod.fst := by
            intro hm; obtain ⟨p, hp, hpb⟩ := List.mem_map.mp hm
            have := (hrec.2.2 p hp).2.1; omega
          refine ⟨hrec.1, List.nodup_cons.mpr ⟨hbNotMem, hrec.2.1⟩, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨h3, le_rfl, hblt, hcap, hok⟩
          · let q := hrec.2.2 p hp'
            exact ⟨q.1, q.2.1.trans hb'lt.le, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩

/-! ### 3. Computable `solveDivisibleStep_fn` & Strong Recursion `divOracleFixed` (ALL `r ≥ 3`) -/

/-- Computable equal `r`-coloring of any edgeless graph on `V` (`1 ≤ r`). -/
def equal_edgeless_fn (V : Finset (Fin n)) {r : ℕ} (hr : 1 ≤ r) : Fin n → Fin r :=
  let vs := V.sort (· ≤ ·)
  fun x => ⟨vs.idxOf x % r, Nat.mod_lt _ (by omega)⟩

lemma equal_edgeless_fn_spec (V : Finset (Fin n)) {r s : ℕ} (hr : 1 ≤ r) (hcard : V.card = r * s) :
    IsEqualOn (graphOfEdgeList ([] : List (Fin n × Fin n))) V r (equal_edgeless_fn V hr) := by
  let vs := V.sort (· ≤ ·)
  have hlen : vs.length = V.card := length_sort _
  have hnd : vs.Nodup := V.sort_nodup (· ≤ ·)
  refine ⟨fun _ _ _ _ ⟨_, h⟩ => by simp at h, fun i j => ?_⟩
  have hcnt : ∀ col : Fin r, (colorClassOn V (equal_edgeless_fn V hr) col).card = s := fun col => by
    have hbij : (colorClassOn V (equal_edgeless_fn V hr) col).card =
        ((Finset.range s).image (fun k => k * r + col.val)).card := by
      refine Finset.card_bij (fun x hx => vs.idxOf x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxV, hcx⟩ := mem_filter.mp hx
        have hxm : x ∈ vs := (mem_sort _).mpr hxV
        have hlt : vs.idxOf x < r * s := by rw [← hcard, ← hlen]; exact List.idxOf_lt_length_of_mem hxm
        have hmod : vs.idxOf x % r = col.val := congrArg Fin.val hcx
        refine mem_image.mpr ⟨vs.idxOf x / r, mem_range.mpr ?_, ?_⟩
        · exact Nat.div_lt_of_lt_mul hlt
        · have := Nat.div_add_mod (vs.idxOf x) r; rw [hmod, Nat.mul_comm] at this; exact this
      · intro x hx y hy heq
        have hxm : x ∈ vs := (mem_sort _).mpr (mem_filter.mp hx).1
        have hym : y ∈ vs := (mem_sort _).mpr (mem_filter.mp hy).1
        have hx1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hxm)
        have hy1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hym)
        rw [← hx1, ← hy1]; congr 1
      · intro idx hidx
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hidx
        have hklt := mem_range.mp hk
        have hlt : k * r + col.val < vs.length := by
          rw [hlen, hcard]
          calc k * r + col.val < k * r + r := Nat.add_lt_add_left col.isLt _
            _ = (k + 1) * r := by ring
            _ ≤ s * r := Nat.mul_le_mul_right r hklt
            _ = r * s := Nat.mul_comm s r
        refine ⟨vs[k * r + col.val]'hlt, mem_filter.mpr ⟨(mem_sort _).mp (List.getElem_mem hlt), ?_⟩,
          List.Nodup.idxOf_getElem hnd _ hlt⟩
        apply Fin.ext; dsimp only [equal_edgeless_fn]
        rw [List.Nodup.idxOf_getElem hnd _ hlt, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt col.isLt]
    rw [hbij, card_image_of_injective _ (fun a b hab => by
      have : a * r = b * r := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this), card_range]
  rw [hcnt i, hcnt j]

/-- Under `Δ(V) ≤ r`, `edgesInList G V` has length `≤ r * V.card` (matching `CallTree.Valid`!). -/
lemma edgesInList_length_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {r : ℕ} (hd : ∀ x ∈ V, degIn G V x ≤ r) :
    (edgesInList G V).length ≤ r * V.card := by
  unfold edgesInList
  set vs := V.sort (· ≤ ·)
  have hvsNd : vs.Nodup := V.sort_nodup (· ≤ ·)
  have hrow : ∀ u ∈ V, (vs.filterMap fun v => if u < v ∧ G.Adj u v then some (u, v) else none).length ≤ degIn G V u := by
    intro u _
    have hfm : ∀ (l : List (Fin n)),
        (l.filterMap fun v => if u < v ∧ G.Adj u v then some (u, v) else none).length =
        (l.filter fun v => decide (u < v ∧ G.Adj u v)).length := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases h : u < a ∧ G.Adj u a <;> simp [h, ih]
    rw [hfm vs]
    have hndF : (vs.filter fun v => decide (u < v ∧ G.Adj u v)).Nodup := hvsNd.filter _
    rw [← List.toFinset_card_of_nodup hndF]
    refine card_le_card fun v hv => ?_
    simp only [vs, List.mem_toFinset, List.mem_filter, mem_sort, decide_eq_true_eq] at hv
    exact (mem_nbrsIn G).mpr ⟨hv.1, hv.2.2⟩
  have hflat : ∀ (xs : List (Fin n)), (∀ u ∈ xs, u ∈ V) →
      (xs.flatMap fun u => vs.filterMap fun v => if u < v ∧ G.Adj u v then some (u, v) else none).length ≤ r * xs.length := by
    intro xs; induction xs with
    | nil => intro _; simp
    | cons u tl ih =>
      intro hxs
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := (hrow u (hxs u List.mem_cons_self)).trans (hd u (hxs u List.mem_cons_self))
      have h2 := ih (fun w hw => hxs w (List.mem_cons_of_mem _ hw))
      rw [Nat.mul_succ]; omega
  exact (hflat vs (fun u hu => (mem_sort _).mp hu)).trans (by rw [length_sort])

lemma frame_mono {a b : ℕ} (h : a ≤ b) : FixedSchedule.frame a ≤ FixedSchedule.frame b := by
  unfold FixedSchedule.frame
  have h2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h 2
  have h3 : a * a ^ 2 ≤ b * b ^ 2 := Nat.mul_le_mul h h2
  have h4 : a ^ 2 * a ^ 2 ≤ b ^ 2 * b ^ 2 := Nat.mul_le_mul h2 h2
  have h5 : a * (a ^ 2 * a ^ 2) ≤ b * (b ^ 2 * b ^ 2) := Nat.mul_le_mul h h4
  omega

/-- Computable edge-by-edge loop for `solveDivisibleStep_fn` (`r ≥ 4`), tagging every executed
recursive child call with its actual edge index `idx` and palette `b`. -/
def solveDivisibleStep_loop (V : Finset (Fin n)) {r : ℕ} (s : ℕ)
    (oracles : ∀ b : ℕ, 3 ≤ b → b < r → DivOracle n b) :
    List (Fin n × Fin n) → List (Fin n × Fin n) → ℕ → (Fin n → Fin r) →
    (Fin n → Fin r) × List (ℕ × ℕ × FixedSchedule.CallTree)
  | [], _, _, c => (c, [])
  | (u, v) :: tl, built, idx, c =>
    let built' := (u, v) :: built
    let H' := graphOfEdgeList built'
    let cRep := holeRepairEdge H' V r u v c
    let stepRes : (Fin n → Fin r) × List (ℕ × FixedSchedule.CallTree) :=
      match CompUtil.findFinset (univ : Finset (Fin r)) (fun S => (colorClassOn V cRep S).card + 1 = s),
            CompUtil.findFinset (univ : Finset (Fin r)) (fun L => (colorClassOn V cRep L).card = s + 1) with
      | some S, some L => solveNearFixed_fn H' V cRep s S L oracles
      | _, _ => (cRep, [])
    let tagged : List (ℕ × ℕ × FixedSchedule.CallTree) :=
      stepRes.2.map (fun p => (idx, p.1, p.2))
    let restRes := solveDivisibleStep_loop V s oracles tl built' (idx + 1) stepRes.1
    (restRes.1, tagged ++ restRes.2)

/-- **100% Computable Divisible Step (`solveDivisibleStep_fn`, `r ≥ 4`)**:
Returns BOTH the equal `r`-coloring AND the actual executed `FixedSchedule.CallTree`! -/
def solveDivisibleStep_fn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) {r : ℕ} (hr : 4 ≤ r) (s : ℕ)
    (oracles : ∀ b : ℕ, 3 ≤ b → b < r → DivOracle n b) :
    (Fin n → Fin r) × FixedSchedule.CallTree :=
  let c0 := equal_edgeless_fn V (by omega : 1 ≤ r)
  let res := solveDivisibleStep_loop V s oracles (edgesInList G V) [] 0 c0
  (res.1, FixedSchedule.CallTree.node r (max 1 (V.card ^ 18)) (max 1 (FixedSchedule.frame V.card)) res.2)

set_option maxHeartbeats 1200000 in
theorem solveDivisibleStep_fn_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {r s : ℕ} (hr : 4 ≤ r) (hcard : V.card = r * s)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hNoCl : NoClique G V r) (hOddNoBic : Odd r → NoBiclique G V r)
    (oracles : ∀ b : ℕ, 3 ≤ b → b < r → DivOracle n b) :
    let res := solveDivisibleStep_fn G V hr s oracles
    IsEqualOn G V r res.1 ∧
    (∀ N c, 1 ≤ N → 1 ≤ c → V.card ≤ N → FixedSchedule.CallTree.Valid N c r res.2) ∧
    (∀ N sTop c, 1 ≤ N → 1 ≤ sTop → 1 ≤ c → r ≤ N → V.card ≤ N → s ≤ sTop →
      FixedSchedule.CallTree.ConnectedValid N sTop c r res.2) := by
  have hLoop : ∀ (rest built : List (Fin n × Fin n)) (idx : ℕ) (c : Fin n → Fin r),
      (∀ e ∈ built, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      (∀ e ∈ rest, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      IsEqualOn (graphOfEdgeList built) V r c →
      let res := solveDivisibleStep_loop V s oracles rest built idx c
      IsEqualOn (graphOfEdgeList (rest.reverse ++ built)) V r res.1 ∧
      (res.2.map fun e => (e.1, e.2.1)).Nodup ∧
      ∀ e ∈ res.2, idx ≤ e.1 ∧ e.1 < idx + rest.length ∧
        3 ≤ e.2.1 ∧ e.2.1 < r ∧ e.2.1 * s + 1 ≤ r * (s - 1) ∧
        OracleTreeOk e.2.1 V.card s (some e.2.2) := by
    intro rest
    induction rest with
    | nil =>
      intro built idx c _ _ heq
      unfold solveDivisibleStep_loop
      exact ⟨by simpa using heq, List.nodup_nil, fun _ he => nomatch he⟩
    | cons e tl ih =>
      obtain ⟨u, v⟩ := e
      intro built idx c hbuilt hrest heq
      have ⟨huV, hvV, huvG⟩ := hrest (u, v) List.mem_cons_self
      have htl : ∀ e' ∈ tl, e'.1 ∈ V ∧ e'.2 ∈ V ∧ G.Adj e'.1 e'.2 :=
        fun e' he' => hrest e' (List.mem_cons_of_mem (u, v) he')
      set built' := (u, v) :: built
      have hbuilt' : ∀ e' ∈ built', e'.1 ∈ V ∧ e'.2 ∈ V ∧ G.Adj e'.1 e'.2 := by
        intro e' he'; rcases List.mem_cons.mp he' with rfl | h; exact ⟨huV, hvV, huvG⟩; exact hbuilt e' h
      set H' := graphOfEdgeList built'
      have hsubG : ∀ x y, H'.Adj x y → G.Adj x y := fun x y ⟨_, hm⟩ =>
        hm.elim (fun h => (hbuilt' (x, y) h).2.2) (fun h => (hbuilt' (y, x) h).2.2.symm)
      have hd' : ∀ x ∈ V, degIn H' V x ≤ r := fun x hx =>
        (card_le_card fun y hy => (mem_nbrsIn G).mpr ⟨((mem_nbrsIn H').mp hy).1, hsubG x y ((mem_nbrsIn H').mp hy).2⟩).trans (hd x hx)
      have hOre' : HasOreOn H' V (2 * r) := fun x hx y hy _ => by have := hd' x hx; have := hd' y hy; omega
      have hKfree' : ∀ Q ⊆ V, Q.card = r + 1 → ¬ IsCliqueIn H' Q := fun Q hQV hQc hcl =>
        hNoCl Q ⟨hQV, hQc, fun x hx y hy hne => hsubG x y (hcl x hx y hy hne)⟩
      have hOddNoBic' : Odd r → NoBiclique H' V r := fun hOdd Q ⟨hQV, A, B, hD, hU, hAc, hBc, hAi, hBi, hall⟩ =>
        hOddNoBic hOdd Q ⟨hQV, A, B, hD, hU, hAc, hBc,
          fun x hx y hy hxy => by
            have hsub : insert y B ⊆ nbrsIn G V x :=
              insert_subset ((mem_nbrsIn G).mpr ⟨hQV (hU ▸ mem_union_left _ hy), hxy⟩)
                (fun b hb => (mem_nbrsIn G).mpr ⟨hQV (hU ▸ mem_union_right _ hb), hsubG x b (hall x hx b hb)⟩)
            have hyNotB : y ∉ B := Finset.disjoint_left.mp hD hy
            have hle := (card_le_card hsub).trans (hd x (hQV (hU ▸ mem_union_left _ hx)))
            rw [card_insert_of_notMem hyNotB, hBc] at hle; omega,
          fun x hx y hy hxy => by
            have hsub : insert y A ⊆ nbrsIn G V x :=
              insert_subset ((mem_nbrsIn G).mpr ⟨hQV (hU ▸ mem_union_right _ hy), hxy⟩)
                (fun a ha => (mem_nbrsIn G).mpr ⟨hQV (hU ▸ mem_union_left _ ha), (hsubG a x (hall a ha x hx)).symm⟩)
            have hyNotA : y ∉ A := Finset.disjoint_right.mp hD hy
            have hle := (card_le_card hsub).trans (hd x (hQV (hU ▸ mem_union_right _ hx)))
            rw [card_insert_of_notMem hyNotA, hAc] at hle; omega,
          fun a ha b hb => hsubG a b (hall a ha b hb)⟩
      have huvH' : H'.Adj u v := ⟨G.ne_of_adj huvG, Or.inl List.mem_cons_self⟩
      have heqMinus : IsEqualOn (delEdge H' u v) V r c := by
        refine ⟨fun x hx y hy ⟨hxyH, hnotuv⟩ => ?_, heq.2⟩
        apply heq.1 x hx y hy
        obtain ⟨hne, hm⟩ := hxyH
        refine ⟨hne, ?_⟩
        rcases hm with h | h
        · rcases List.mem_cons.mp h with hEq | hOld
          · cases hEq; exact (hnotuv (Or.inl ⟨rfl, rfl⟩)).elim
          · exact Or.inl hOld
        · rcases List.mem_cons.mp h with hEq | hOld
          · cases hEq; exact (hnotuv (Or.inr ⟨rfl, rfl⟩)).elim
          · exact Or.inr hOld
      set cRep := holeRepairEdge H' V r u v c
      set stepRes : (Fin n → Fin r) × List (ℕ × FixedSchedule.CallTree) :=
        match CompUtil.findFinset (univ : Finset (Fin r)) (fun S => (colorClassOn V cRep S).card + 1 = s),
              CompUtil.findFinset (univ : Finset (Fin r)) (fun L => (colorClassOn V cRep L).card = s + 1) with
        | some S, some L => solveNearFixed_fn H' V cRep s S L oracles
        | _, _ => (cRep, [])
      have hStepSpec : IsEqualOn H' V r stepRes.1 ∧ (stepRes.2.map Prod.fst).Nodup ∧
          ∀ p ∈ stepRes.2, 3 ≤ p.1 ∧ p.1 < r ∧ p.1 * s + 1 ≤ r * (s - 1) ∧ OracleTreeOk p.1 V.card s (some p.2) := by
        dsimp only [stepRes]
        rcases holeRepairEdge_spec H' (by omega) hcard hOre' hKfree' huV hvV huvH' heqMinus with hEq' | hNear'
        · have hNoS : CompUtil.findFinset (univ : Finset (Fin r)) (fun S => (colorClassOn V cRep S).card + 1 = s) = none := by
            cases hf : CompUtil.findFinset (univ : Finset (Fin r)) (fun S => (colorClassOn V cRep S).card + 1 = s) with
            | none => rfl
            | some S =>
              exfalso
              have hS := (CompUtil.findFinset_some hf).2
              have hEqCard : (colorClassOn V cRep S).card = s := equal_class_card H' (by omega) hcard hEq' S
              omega
          rw [hNoS]
          exact ⟨hEq', List.nodup_nil, fun _ hp => nomatch hp⟩
        · obtain ⟨S0, L0, hSLne, hSc, hLc, hRest⟩ := nearOn_base_card (by omega) hcard hNear'
          have hSc' : (colorClassOn V cRep S0).card + 1 = s := hSc
          have hLc' : (colorClassOn V cRep L0).card = s + 1 := hLc
          have hRest' : ∀ k, k ≠ S0 → k ≠ L0 → (colorClassOn V cRep k).card = s := hRest
          have hSomeS : CompUtil.findFinset (univ : Finset (Fin r)) (fun S => (colorClassOn V cRep S).card + 1 = s) = some S0 := by
            cases hf : CompUtil.findFinset (univ : Finset (Fin r)) (fun S => (colorClassOn V cRep S).card + 1 = s) with
            | none => exact (CompUtil.findFinset_none hf S0 (mem_univ _) hSc').elim
            | some S1 =>
              have hS1 := (CompUtil.findFinset_some hf).2
              by_cases h1 : S1 = S0
              · rw [h1]
              · by_cases h2 : S1 = L0
                · rw [h2, hLc'] at hS1; omega
                · rw [hRest' S1 h1 h2] at hS1; omega
          have hSomeL : CompUtil.findFinset (univ : Finset (Fin r)) (fun L => (colorClassOn V cRep L).card = s + 1) = some L0 := by
            cases hf : CompUtil.findFinset (univ : Finset (Fin r)) (fun L => (colorClassOn V cRep L).card = s + 1) with
            | none => exact (CompUtil.findFinset_none hf L0 (mem_univ _) hLc').elim
            | some L1 =>
              have hL1 := (CompUtil.findFinset_some hf).2
              by_cases h1 : L1 = L0
              · rw [h1]
              · by_cases h2 : L1 = S0
                · rw [h2] at hL1; omega
                · rw [hRest' L1 h2 h1] at hL1; omega
          rw [hSomeS, hSomeL]
          exact solveNearFixed_fn_spec H' hr ⟨hNear'.1, hSLne, hSc', hLc', hRest'⟩ hd' hOddNoBic' oracles
      have hRestSpec := ih built' (idx + 1) stepRes.1 hbuilt' htl hStepSpec.1
      unfold solveDivisibleStep_loop
      dsimp only
      have hlist : ((u, v) :: tl).reverse ++ built = tl.reverse ++ built' := by
        simp [built', List.reverse_cons, List.append_assoc]
      rw [hlist]
      set tagged : List (ℕ × ℕ × FixedSchedule.CallTree) := stepRes.2.map (fun p => (idx, p.1, p.2))
      set restCalls := (solveDivisibleStep_loop V s oracles tl built' (idx + 1) stepRes.1).2
      have hTagNd : (tagged.map fun e => (e.1, e.2.1)).Nodup := by
        have hEqMap : tagged.map (fun e => (e.1, e.2.1)) = (stepRes.2.map Prod.fst).map (fun b => (idx, b)) := by
          simp [tagged, List.map_map, Function.comp_def]
        rw [hEqMap]
        exact hStepSpec.2.1.map (fun _ _ h => (Prod.mk.inj h).2)
      have hDisj : List.Disjoint (tagged.map fun e => (e.1, e.2.1)) (restCalls.map fun e => (e.1, e.2.1)) := by
        intro x hx1 hx2
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨e2, he2, heq12⟩ := List.mem_map.mp hx2
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp he1
        have h1 : e2.1 = idx := (Prod.mk.inj heq12).1
        have h2 : idx + 1 ≤ e2.1 := (hRestSpec.2.2 e2 he2).1
        omega
      refine ⟨hRestSpec.1, ?_, fun e he => ?_⟩
      · rw [List.map_append]
        exact List.nodup_append.mpr ⟨hTagNd, hRestSpec.2.1, fun a ha b hb hab => hDisj ha (hab ▸ hb)⟩
      · rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
          obtain ⟨h3, hblt, hcap, hok⟩ := hStepSpec.2.2 p hp
          exact ⟨le_rfl, by simp, h3, hblt, hcap, hok⟩
        · obtain ⟨hge, hlt, h3, hblt, hcap, hok⟩ := hRestSpec.2.2 e h2
          exact ⟨by omega, by simp; omega, h3, hblt, hcap, hok⟩
  have hrest : ∀ e ∈ edgesInList G V, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2 := by
    intro e he
    simp only [edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort] at he
    obtain ⟨u, hu, v, hv, h⟩ := he
    split_ifs at h with hlt; cases h; exact ⟨hu, hv, hlt.2⟩
  have hlenLe : (edgesInList G V).length ≤ r * V.card := edgesInList_length_le G hd
  have hLoopSpec := hLoop (edgesInList G V) [] 0 (equal_edgeless_fn V (by omega))
    (fun _ h => by simp at h) hrest (equal_edgeless_fn_spec V (by omega) hcard)
  unfold solveDivisibleStep_fn
  dsimp only
  have hEqG : IsEqualOn G V r (solveDivisibleStep_loop V s oracles (edgesInList G V) [] 0 (equal_edgeless_fn V (by omega))).1 := by
    refine ⟨fun u hu v hv huv => ?_, hLoopSpec.1.2⟩
    apply hLoopSpec.1.1 u hu v hv
    refine ⟨G.ne_of_adj huv, ?_⟩
    rcases lt_or_gt_of_ne (G.ne_of_adj huv) with hlt | hgt
    · left; simp only [List.append_nil, List.mem_reverse, edgesInList, List.mem_flatMap, List.mem_filterMap, mem_sort]
      exact ⟨u, hu, v, hv, by simp [hlt, huv]⟩
    · right; simp only [List.append_nil, List.mem_reverse, edgesInList, List.mem_flatMap, List.mem_filterMap, mem_sort]
      exact ⟨v, hv, u, hu, by simp [hgt, huv.symm]⟩
  have hsPosOfChild : ∀ e ∈ (solveDivisibleStep_loop V s oracles (edgesInList G V) [] 0 (equal_edgeless_fn V (by omega))).2, 1 ≤ s := by
    intro e he
    by_contra hs0
    have hsEq0 : s = 0 := by omega
    have hV0 : V = ∅ := card_eq_zero.mp (by rw [hcard, hsEq0]; simp)
    have hlt := (hLoopSpec.2.2 e he).2.1
    rw [hV0] at hlt; simp [edgesInList] at hlt
  refine ⟨hEqG, fun N c hN hc hVN => ?_, fun N sTop c hN hsTop hc hrN hVN hsLe => ?_⟩
  · refine CallTree.Valid.node r (max 1 (V.card ^ 18)) (max 1 (FixedSchedule.frame V.card)) _ (by omega)
      (le_max_left _ _) (max_le (Nat.mul_pos hc (Nat.one_le_pow 18 N hN))
        ((Nat.pow_le_pow_left hVN 18).trans (Nat.le_mul_of_pos_left _ hc)))
      (le_max_left _ _) (max_le (FixedSchedule.frame_pos hN) (frame_mono hVN))
      hLoopSpec.2.1 (fun e he => ?_) (fun e he => ?_)
    · obtain ⟨_, hlt, h3, hblt, _, _⟩ := hLoopSpec.2.2 e he
      exact ⟨lt_of_lt_of_le (by omega) (hlenLe.trans (Nat.mul_le_mul_left r hVN)), h3, hblt⟩
    · obtain ⟨_, _, _, _, _, hok⟩ := hLoopSpec.2.2 e he
      exact (hok N (max 1 s) c hN (le_max_left _ _) hc hVN (le_max_right _ _) e.2.2 rfl).2.1
  · refine CallTree.ConnectedValid.node r (max 1 (V.card ^ 18)) (max 1 (FixedSchedule.frame V.card)) _ (by omega) hrN
      (le_max_left _ _) (max_le (Nat.mul_pos hc (Nat.one_le_pow 18 N hN))
        ((Nat.pow_le_pow_left hVN 18).trans (Nat.le_mul_of_pos_left _ hc)))
      (le_max_left _ _) (max_le (FixedSchedule.frame_pos hN) (frame_mono hVN))
      hLoopSpec.2.1 (fun e he => ?_) (fun e he => ?_) (fun e he => ?_)
    · obtain ⟨_, hlt, h3, hblt, _, _⟩ := hLoopSpec.2.2 e he
      exact ⟨lt_of_lt_of_le (by omega) (hlenLe.trans (Nat.mul_le_mul_left r hVN)), h3, hblt⟩
    · obtain ⟨_, _, _, _, hcap, _⟩ := hLoopSpec.2.2 e he
      exact ⟨s, hsPosOfChild e he, hsLe, hcap⟩
    · obtain ⟨_, _, _, hblt, _, hok⟩ := hLoopSpec.2.2 e he
      exact (hok N sTop c hN hsTop hc hVN hsLe e.2.2 rfl).2.2 (by omega)

/-- Computable structural-fuel recursion powering `divOracleFixed` (ZERO `Nat.strongRecOn`!). -/
def divOracleFixed_go (n : ℕ) : (fuel : ℕ) → ∀ (r : ℕ), 3 ≤ r → r ≤ fuel → DivOracle n r
  | 0, _, hr, hle => absurd hle (by omega)
  | fuel + 1, r, hr, hle =>
    if h3 : r = 3 then h3 ▸ FixedBalance.divOracleThree n
    else
      let oracles : ∀ b : ℕ, 3 ≤ b → b < r → DivOracle n b :=
        fun b hb3 hblt => divOracleFixed_go n fuel b hb3 (by omega)
      { solve := fun G _ U q => solveDivisibleStep_fn G U (by omega) q oracles
        spec := fun G _ U q hcard hd hNoCl hOddNoBic =>
          (solveDivisibleStep_fn_spec G (by omega) hcard hd hNoCl hOddNoBic oracles).1
        valid := fun N c hN hc G _ U q hUN hcard hd hNoCl hOddNoBic =>
          (solveDivisibleStep_fn_spec G (by omega) hcard hd hNoCl hOddNoBic oracles).2.1 N c hN hc hUN
        connValid := fun N s c hN hs hc hrN G _ U q hUN hqs hcard hd hNoCl hOddNoBic =>
          (solveDivisibleStep_fn_spec G (by omega) hcard hd hNoCl hOddNoBic oracles).2.2 N s c hN hs hc hrN hUN hqs }

/-- **100% Computable Unconditional Fixed-Palette Divisible Oracle for EVERY `r ≥ 3`**!
ZERO `noncomputable`, ZERO `Classical`, ZERO `.choose`, ZERO `idle`! -/
def divOracleFixed (n : ℕ) (r : ℕ) (hr : 3 ≤ r) : DivOracle n r :=
  divOracleFixed_go n r r hr le_rfl

/-! ### 4. Computable Arbitrary-Order Ordinary Component Solver (`solveOrdinaryFixed_fn`) -/

/-- Computable `O(n)` injective equitable `r`-coloring whenever `V.card ≤ r`. -/
def solveSmallOrder_fn (V : Finset (Fin n)) {r : ℕ} (hr : 1 ≤ r) (hle : V.card ≤ r) : Fin n → Fin r :=
  let vs := V.sort (· ≤ ·)
  fun x =>
    if hx : x ∈ V then
      ⟨vs.idxOf x, lt_of_lt_of_le (by rw [← length_sort (s := V) (r := (· ≤ ·))]; exact List.idxOf_lt_length_of_mem ((mem_sort _).mpr hx)) hle⟩
    else ⟨0, by omega⟩

lemma solveSmallOrder_fn_spec (G : SimpleGraph (Fin n)) {V : Finset (Fin n)} {r : ℕ}
    (hr : 1 ≤ r) (hle : V.card ≤ r) :
    IsEquitableOn G V r (solveSmallOrder_fn V hr hle) := by
  let vs := V.sort (· ≤ ·)
  have hinj : Set.InjOn (solveSmallOrder_fn V hr hle) (V : Set (Fin n)) := fun x hx y hy heq => by
    have hx' : x ∈ V := hx
    have hy' : y ∈ V := hy
    simp only [solveSmallOrder_fn, dite_eq_left hx', dite_eq_left hy'] at heq
    have hidx : vs.idxOf x = vs.idxOf y := congrArg Fin.val heq
    have hx1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).mpr hx'))
    have hy1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).mpr hy'))
    rw [← hx1, ← hy1]; congr 1
  refine ⟨fun u hu v hv huv heq => G.ne_of_adj huv (hinj hu hv heq), fun i j => ?_⟩
  have hle1 : (colorClassOn V (solveSmallOrder_fn V hr hle) i).card ≤ 1 := card_le_one.mpr fun x hx y hy =>
    hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  omega

/-- Computable disjoint clique padding `G ⊔ K_p` on `Fin (n + r)` with automatic computable `DecidableRel`! -/
def padGraph (G : SimpleGraph (Fin n)) (r p : ℕ) : SimpleGraph (Fin (n + r)) where
  Adj x y :=
    if hx : x.val < n then
      if hy : y.val < n then G.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ else False
    else
      ¬ (y.val < n) ∧ x.val < n + p ∧ y.val < n + p ∧ x ≠ y
  symm := ⟨fun x y h => by
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp only [hx, hy, ↓reduceDIte] at h ⊢; exact h.symm
    · simp only [hx, hy, ↓reduceDIte] at h
    · simp only [hx, ↓reduceDIte] at h; exact (h.1 hy).elim
    · simp only [hx, ↓reduceDIte] at h; simp only [hy, ↓reduceDIte]; exact ⟨hx, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun x h => by
    by_cases hx : x.val < n
    · simp only [hx, ↓reduceDIte] at h; exact G.loopless.irrefl _ h
    · simp only [hx, ↓reduceDIte] at h; exact h.2.2.2 rfl⟩

instance padGraph_decidableRel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r p : ℕ) :
    DecidableRel (padGraph G r p).Adj := fun x y => by
  unfold padGraph; dsimp only; infer_instance

/-- **100% Computable Arbitrary-Order Ordinary Component Solver (`solveOrdinaryFixed_fn`)**:
Returns BOTH the equitable `r`-coloring AND the actual executed `FixedSchedule.CallTree`! -/
def solveOrdinaryFixed_fn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (r : ℕ) (hr : 3 ≤ r) : (Fin n → Fin r) × FixedSchedule.CallTree :=
  if hsmall : V.card ≤ r then
    (solveSmallOrder_fn V (by omega) hsmall, FixedSchedule.CallTree.node r 1 1 [])
  else
    let p := (r - V.card % r) % r
    let s := (V.card + p) / r
    let embV : Fin n ↪ Fin (n + r) := Fin.castAddEmb r
    let V1 : Finset (Fin (n + r)) := V.map embV
    let Pad : Finset (Fin (n + r)) := (Finset.univ : Finset (Fin (n + r))).filter (fun x => n ≤ x.val ∧ x.val < n + p)
    let Vpad := V1 ∪ Pad
    let res := (divOracleFixed (n + r) r hr).solve (padGraph G r p) Vpad s
    (fun u => res.1 (embV u), res.2)

set_option maxHeartbeats 1200000 in
theorem solveOrdinaryFixed_fn_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {r : ℕ} (hr : 3 ≤ r)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hNoCl : NoClique G V r) (hOddNoBic : Odd r → NoBiclique G V r) :
    let res := solveOrdinaryFixed_fn G V r hr
    IsEquitableOn G V r res.1 ∧
    (V.card ≤ r → res.2 = FixedSchedule.CallTree.node r 1 1 []) ∧
    (r < V.card →
      FixedSchedule.CallTree.Valid (2 * V.card) 1 r res.2 ∧
      FixedSchedule.CallTree.ConnectedValid (2 * V.card) ((V.card + r - 1) / r) 1 r res.2) := by
  unfold solveOrdinaryFixed_fn
  by_cases hsmall : V.card ≤ r
  · rw [dite_eq_left hsmall]; dsimp only
    exact ⟨solveSmallOrder_fn_spec G (by omega) hsmall, fun _ => rfl, fun h => by omega⟩
  · rw [dite_eq_right hsmall]; dsimp only
    have hlt : r < V.card := by omega
    set p := (r - V.card % r) % r
    have hpLt : p < r := Nat.mod_lt _ (by omega)
    have hDiv : r ∣ (V.card + p) := by
      dsimp only [p]
      by_cases hm : V.card % r = 0
      · rw [hm, Nat.sub_zero, Nat.mod_self, add_zero]; exact Nat.dvd_of_mod_eq_zero hm
      · have h1 : r - V.card % r < r := by omega
        rw [Nat.mod_eq_of_lt h1]
        refine ⟨V.card / r + 1, ?_⟩
        have hdm := Nat.div_add_mod V.card r
        have hltm := Nat.mod_lt V.card (by omega : 0 < r)
        rw [Nat.mul_add, Nat.mul_one]; omega
    set s := (V.card + p) / r
    have hsEq : V.card + p = r * s := (Nat.mul_div_cancel' hDiv).symm
    have hsCeil : s = (V.card + r - 1) / r := by
      have h1 : V.card + p = V.card + (r - V.card % r) % r := rfl
      by_cases hm : V.card % r = 0
      · have hp0 : p = 0 := by simp [p, hm]
        have hdiv0 : r ∣ V.card := Nat.dvd_of_mod_eq_zero hm
        obtain ⟨k, hk⟩ := hdiv0
        have : s = k := by rw [show s = (V.card + 0) / r by rw [← hp0], add_zero, hk, Nat.mul_div_right _ (by omega)]
        rw [this, hk]
        have hkpos : 1 ≤ k := by nlinarith
        have : r * k + r - 1 = r * k + (r - 1) := by omega
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : r - 1 < r), add_zero]
      · have hpm : p = r - V.card % r := Nat.mod_eq_of_lt (by omega)
        have hdm := Nat.div_add_mod V.card r
        have hmlt := Nat.mod_lt V.card (by omega : 0 < r)
        have hs1 : s = V.card / r + 1 := by
          have : V.card + p = r * (V.card / r + 1) := by rw [hpm, Nat.mul_add, Nat.mul_one]; omega
          rw [show s = (V.card + p) / r from rfl, this, Nat.mul_div_right _ (by omega)]
        have hs2 : (V.card + r - 1) / r = V.card / r + 1 := by
          have : V.card + r - 1 = r * (V.card / r + 1) + (V.card % r - 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : V.card % r - 1 < r), add_zero]
        omega
    let embV : Fin n ↪ Fin (n + r) := Fin.castAddEmb r
    set V1 : Finset (Fin (n + r)) := V.map embV
    set Pad : Finset (Fin (n + r)) := (Finset.univ : Finset (Fin (n + r))).filter (fun x => n ≤ x.val ∧ x.val < n + p)
    set Gpad := padGraph G r p
    set Vpad := V1 ∪ Pad
    have hDisjVP : Disjoint V1 Pad := Finset.disjoint_left.mpr fun x hxV hxP => by
      obtain ⟨u, _, rfl⟩ := mem_map.mp hxV
      exact Nat.not_le.mpr u.isLt (mem_filter.mp hxP).2.1
    have hV1card : V1.card = V.card := card_map _
    have hPadCard : Pad.card = p := by
      refine (Finset.card_bij (fun x _ => x.val - n)
        (fun x hx => mem_range.mpr (by have := (mem_filter.mp hx).2; omega))
        (fun x hx y hy heq => by have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; exact Fin.ext (by omega))
        (fun k hk => ⟨⟨n + k, by have := mem_range.mp hk; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by have := mem_range.mp hk; dsimp only; omega⟩, by simp⟩)).trans (card_range p)
    have hVpadCard : Vpad.card = r * s := by
      rw [card_union_of_disjoint hDisjVP, hV1card, hPadCard, hsEq]
    have hAdjEmb : ∀ u v : Fin n, Gpad.Adj (embV u) (embV v) ↔ G.Adj u v := fun u v => by
      simp only [Gpad, padGraph, embV, Fin.castAddEmb_apply, Fin.val_castAdd, u.isLt, v.isLt, ↓reduceDIte, Fin.eta]
    have hPadDeg : ∀ x ∈ Pad, degIn Gpad Vpad x ≤ p - 1 := fun x hx => by
      have hxGe : ¬ (x.val < n) := Nat.not_lt.mpr (mem_filter.mp hx).2.1
      have hsub : nbrsIn Gpad Vpad x ⊆ Pad.erase x := fun y hy => by
        obtain ⟨_, hxy⟩ := (mem_nbrsIn Gpad).mp hy
        simp only [Gpad, padGraph, hxGe, ↓reduceDIte] at hxy
        exact mem_erase.mpr ⟨hxy.2.2.2.symm, mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_lt hxy.1, hxy.2.2.1⟩⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hx, hPadCard])
    have hV1nbr : ∀ u ∈ V, nbrsIn Gpad Vpad (embV u) = (nbrsIn G V u).map embV := fun u _ => by
      ext y; simp only [mem_nbrsIn, mem_map]
      constructor
      · rintro ⟨hyVp, hxy⟩
        have hyLt : y.val < n := by
          simp only [Gpad, padGraph, embV, Fin.castAddEmb_apply, Fin.val_castAdd, u.isLt, ↓reduceDIte] at hxy
          by_cases hyl : y.val < n; exact hyl; simp [hyl] at hxy
        have hyEq : y = embV ⟨y.val, hyLt⟩ := Fin.ext rfl
        have hyV : (⟨y.val, hyLt⟩ : Fin n) ∈ V := by
          rcases mem_union.mp hyVp with hv1 | hvP
          · obtain ⟨w, hwV, hweq⟩ := mem_map.mp hv1
            exact (embV.injective (hweq.trans hyEq)) ▸ hwV
          · exact (Nat.not_le.mpr hyLt (mem_filter.mp hvP).2.1).elim
        exact ⟨⟨y.val, hyLt⟩, ⟨hyV, (hAdjEmb u ⟨y.val, hyLt⟩).mp (hyEq ▸ hxy)⟩, hyEq.symm⟩
      · rintro ⟨v, ⟨hvV, huv⟩, rfl⟩
        exact ⟨mem_union_left _ (mem_map_of_mem embV hvV), (hAdjEmb u v).mpr huv⟩
    have hdPad : ∀ x ∈ Vpad, degIn Gpad Vpad x ≤ r := fun x hx => by
      rcases mem_union.mp hx with hxV1 | hxP
      · obtain ⟨u, huV, rfl⟩ := mem_map.mp hxV1
        unfold degIn; rw [hV1nbr u huV, card_map]; exact hd u huV
      · exact (hPadDeg x hxP).trans (by omega)
    have hNoClPad : NoClique Gpad Vpad r := by
      intro Q ⟨hQV, hQc, hQcl⟩
      have hNoCross : ∀ x ∈ Q, ∀ y ∈ Q, x ∈ V1 → y ∈ Pad → False := fun x hx y hy hxV hyP => by
        have hne : x ≠ y := fun e => Finset.disjoint_left.mp hDisjVP hxV (e ▸ hyP)
        obtain ⟨u, _, rfl⟩ := mem_map.mp hxV
        have hxy := hQcl (embV u) hx y hy hne
        have hyNot : ¬ (y.val < n) := Nat.not_lt.mpr (mem_filter.mp hyP).2.1
        simp only [Gpad, padGraph, embV, Fin.castAddEmb_apply, Fin.val_castAdd, u.isLt, hyNot, ↓reduceDIte] at hxy
      obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < Q.card)
      rcases mem_union.mp (hQV hx0) with hx0V | hx0P
      · have hQsubV1 : Q ⊆ V1 := fun y hy => (mem_union.mp (hQV hy)).resolve_right (hNoCross x0 hx0 y hy hx0V)
        let Q0 := V.filter (fun u => embV u ∈ Q)
        have hQ0map : Q0.map embV = Q := by
          ext y; simp only [Q0, mem_map, mem_filter]
          constructor
          · rintro ⟨u, ⟨_, huQ⟩, rfl⟩; exact huQ
          · intro hyQ; obtain ⟨u, huV, rfl⟩ := mem_map.mp (hQsubV1 hyQ); exact ⟨u, ⟨huV, hyQ⟩, rfl⟩
        refine hNoCl Q0 ⟨filter_subset _ _, by rw [← card_map embV, hQ0map, hQc], fun u hu v hv hne => ?_⟩
        exact (hAdjEmb u v).mp (hQcl (embV u) (mem_filter.mp hu).2 (embV v) (mem_filter.mp hv).2 (fun e => hne (embV.injective e)))
      · have hQsubP : Q ⊆ Pad := fun y hy => (mem_union.mp (hQV hy)).resolve_left fun hyV => hNoCross y hy x0 hx0 hyV hx0P
        have := card_le_card hQsubP; rw [hQc, hPadCard] at this; omega
    have hOddNoBicPad : Odd r → NoBiclique Gpad Vpad r := by
      intro hOdd Q ⟨hQV, A, B, hD, hU, hAc, hBc, hAi, hBi, hall⟩
      have hQsubV1 : Q ⊆ V1 := fun x hx => (mem_union.mp (hQV hx)).resolve_right fun hxP => by
        have hdegX : r ≤ degIn Gpad Vpad x := by
          rcases mem_union.mp (hU.symm ▸ hx) with hxA | hxB
          · have hsub : B ⊆ nbrsIn Gpad Vpad x := fun b hb =>
              (mem_nbrsIn Gpad).mpr ⟨hQV (hU ▸ mem_union_right _ hb), hall x hxA b hb⟩
            have h1 := card_le_card hsub; unfold degIn; omega
          · have hsub : A ⊆ nbrsIn Gpad Vpad x := fun a ha =>
              (mem_nbrsIn Gpad).mpr ⟨hQV (hU ▸ mem_union_left _ ha), (hall a ha x hxB).symm⟩
            have h1 := card_le_card hsub; unfold degIn; omega
        have := hPadDeg x hxP; omega
      let Q0 := V.filter (fun u => embV u ∈ Q)
      let A0 := V.filter (fun u => embV u ∈ A)
      let B0 := V.filter (fun u => embV u ∈ B)
      have hAmap : A0.map embV = A := by
        ext y; simp only [A0, mem_map, mem_filter]
        exact ⟨fun ⟨_, ⟨_, h⟩, e⟩ => e ▸ h, fun hy => by
          obtain ⟨u, huV, rfl⟩ := mem_map.mp (hQsubV1 (hU ▸ mem_union_left _ hy)); exact ⟨u, ⟨huV, hy⟩, rfl⟩⟩
      have hBmap : B0.map embV = B := by
        ext y; simp only [B0, mem_map, mem_filter]
        exact ⟨fun ⟨_, ⟨_, h⟩, e⟩ => e ▸ h, fun hy => by
          obtain ⟨u, huV, rfl⟩ := mem_map.mp (hQsubV1 (hU ▸ mem_union_right _ hy)); exact ⟨u, ⟨huV, hy⟩, rfl⟩⟩
      refine hOddNoBic hOdd Q0 ⟨filter_subset _ _, A0, B0,
        Finset.disjoint_left.mpr fun u huA huB => Finset.disjoint_left.mp hD (mem_filter.mp huA).2 (mem_filter.mp huB).2,
        by ext u; simp only [Q0, A0, B0, mem_union, mem_filter, ← hU]; tauto,
        by rw [← card_map embV, hAmap, hAc], by rw [← card_map embV, hBmap, hBc],
        fun u hu v hv huv => hAi (embV u) (mem_filter.mp hu).2 (embV v) (mem_filter.mp hv).2 ((hAdjEmb u v).mpr huv),
        fun u hu v hv huv => hBi (embV u) (mem_filter.mp hu).2 (embV v) (mem_filter.mp hv).2 ((hAdjEmb u v).mpr huv),
        fun u hu v hv => (hAdjEmb u v).mp (hall (embV u) (mem_filter.mp hu).2 (embV v) (mem_filter.mp hv).2)⟩
    have hEqPad : IsEqualOn Gpad Vpad r ((divOracleFixed (n + r) r hr).solve Gpad Vpad s).1 :=
      (divOracleFixed (n + r) r hr).spec Gpad Vpad s hVpadCard hdPad hNoClPad hOddNoBicPad
    have hVpadLe2V : Vpad.card ≤ 2 * V.card := by rw [hVpadCard, ← hsEq]; omega
    have hValTr : FixedSchedule.CallTree.Valid (2 * V.card) 1 r ((divOracleFixed (n + r) r hr).solve Gpad Vpad s).2 :=
      (divOracleFixed (n + r) r hr).valid (2 * V.card) 1 (by omega) le_rfl Gpad Vpad s hVpadLe2V hVpadCard hdPad hNoClPad hOddNoBicPad
    have hConnTr : FixedSchedule.CallTree.ConnectedValid (2 * V.card) ((V.card + r - 1) / r) 1 r
        ((divOracleFixed (n + r) r hr).solve Gpad Vpad s).2 :=
      (divOracleFixed (n + r) r hr).connValid (2 * V.card) ((V.card + r - 1) / r) 1 (by omega)
        (Nat.div_pos (by omega) (by omega)) le_rfl (by omega) Gpad Vpad s hVpadLe2V (hsCeil ▸ le_rfl)
        hVpadCard hdPad hNoClPad hOddNoBicPad
    set cPad := ((divOracleFixed (n + r) r hr).solve Gpad Vpad s).1
    refine ⟨⟨fun u hu v hv huv => hEqPad.1 (embV u) (mem_union_left _ (mem_map_of_mem embV hu))
        (embV v) (mem_union_left _ (mem_map_of_mem embV hv)) ((hAdjEmb u v).mpr huv), fun i j => ?_⟩,
      fun h => by omega, fun _ => ⟨hValTr, hConnTr⟩⟩
    have hSplit : ∀ col : Fin r, (colorClassOn Vpad cPad col).card =
        (colorClassOn V (fun u => cPad (embV u)) col).card + (colorClassOn Pad cPad col).card := fun col => by
      unfold colorClassOn
      rw [filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hDisjVP)]
      congr 1
      rw [← card_map embV]
      congr 1; ext y; simp only [mem_map, mem_filter]
      exact ⟨fun ⟨hy1, hcy⟩ => by obtain ⟨u, huV, rfl⟩ := mem_map.mp hy1; exact ⟨u, ⟨huV, hcy⟩, rfl⟩,
        fun ⟨u, ⟨huV, hcu⟩, e⟩ => ⟨e ▸ mem_map_of_mem embV huV, e ▸ hcu⟩⟩
    have hPadLe1 : ∀ col : Fin r, (colorClassOn Pad cPad col).card ≤ 1 := fun col =>
      card_le_one.mpr fun x hx y hy => by
        by_contra hne
        have hxP := (mem_filter.mp hx).1; have hyP := (mem_filter.mp hy).1
        have hxNot : ¬ (x.val < n) := Nat.not_lt.mpr (mem_filter.mp hxP).2.1
        have hyNot : ¬ (y.val < n) := Nat.not_lt.mpr (mem_filter.mp hyP).2.1
        have hxyPad : Gpad.Adj x y := by
          simp only [Gpad, padGraph, hxNot, ↓reduceDIte]
          exact ⟨hyNot, (mem_filter.mp hxP).2.2, (mem_filter.mp hyP).2.2, hne⟩
        exact hEqPad.1 x (mem_union_right _ hxP) y (mem_union_right _ hyP) hxyPad
          ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have hEqIJ := hEqPad.2 i j
    rw [hSplit i, hSplit j] at hEqIJ
    dsimp only [embV] at hEqIJ
    have hi1 := hPadLe1 i; have hj1 := hPadLe1 j
    omega

/-! ### 5. **100% Computable Component-Wise Fixed-Palette Solver (`solveFixedByComponents_fn`)** -/

/-- **100% Computable Component-Wise Fixed-Palette Solver**:
Runs `BicliqueTransfer.solveByComponents` using computable `solveOrdinaryFixed_fn` on every
ordinary component, returning BOTH `Option (Fin n → Fin r)` AND the list of actually executed
ordinary-component `CallTree`s (`List (Finset (Fin n) × FixedSchedule.CallTree)`)! -/
def solveFixedByComponents_fn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (r : ℕ) (hr : 3 ≤ r) :
    Option (Fin n → Fin r) × List (Finset (Fin n) × FixedSchedule.CallTree) :=
  let cs := componentsOf G V
  let sol := solveByComponents G V r hr (fun C => (solveOrdinaryFixed_fn G C r hr).1)
  let trees := (cs.filter (fun C => decide (classifyComp G r C = CompKind.ordinary))).map
    (fun C => (C, (solveOrdinaryFixed_fn G C r hr).2))
  (sol.1, trees)

/-- Helper: `nodeCount ≤ totalTime` for every valid `CallTree` (since every node has `1 ≤ own`). -/
lemma CallTree.nodeCount_le_totalTime {N c r : ℕ} {tr : FixedSchedule.CallTree}
    (h : FixedSchedule.CallTree.Valid N c r tr) : tr.nodeCount ≤ tr.totalTime := by
  induction h with
  | node r own live cs _ hownPos _ _ _ _ _ _ ih =>
    simp only [CallTree.nodeCount, CallTree.totalTime]
    have hcs : ∀ (l : List (ℕ × ℕ × CallTree)),
        (∀ e ∈ l, e.2.2.nodeCount ≤ e.2.2.totalTime) → childrenNodeCount l ≤ childrenTime l := by
      intro l; induction l with
      | nil => intro _; simp [childrenNodeCount, childrenTime]
      | cons hd tl ihL =>
        intro hl; rcases hd with ⟨i, b, sub⟩
        simp only [childrenNodeCount, childrenTime]
        exact Nat.add_le_add (hl (i, b, sub) List.mem_cons_self) (ihL fun e he => hl e (List.mem_cons_of_mem _ he))
    exact Nat.add_le_add hownPos (hcs cs ih)

/-- Helper: `∑_i a_i ^ k ≤ (∑_i a_i) ^ k` for natural numbers (`1 ≤ k`). -/
lemma sum_pow_le_pow_sum (l : List ℕ) (k : ℕ) (hk : 1 ≤ k) :
    (l.map (· ^ k)).sum ≤ l.sum ^ k := by
  induction l with
  | nil => simp [Nat.zero_pow (by omega : 0 < k)]
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hpow : a ^ k + tl.sum ^ k ≤ (a + tl.sum) ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      clear ih hk
      induction m with
      | zero => simp
      | succ m ihm =>
        calc a ^ (m + 2) + tl.sum ^ (m + 2)
            = a ^ (m + 1) * a + tl.sum ^ (m + 1) * tl.sum := by simp [pow_succ]
          _ ≤ a ^ (m + 1) * (a + tl.sum) + tl.sum ^ (m + 1) * (a + tl.sum) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
                (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
          _ = (a ^ (m + 1) + tl.sum ^ (m + 1)) * (a + tl.sum) := by ring
          _ ≤ (a + tl.sum) ^ (m + 1) * (a + tl.sum) := Nat.mul_le_mul_right _ ihm
          _ = (a + tl.sum) ^ (m + 2) := by simp [pow_succ]
    exact (Nat.add_le_add_left ih _).trans hpow

/-- **Full Computable Unconditional Theorem 1.8 (`solveFixedByComponents_fn_spec`)**:
Proves BOTH exact characterization/coloring AND tightened v4.0.0 operational bounds directly on the
ACTUAL executed `CallTree`s returned by `solveFixedByComponents_fn`! -/
theorem solveFixedByComponents_fn_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {r : ℕ} (hr : 3 ≤ r) (hd : ∀ x ∈ V, degIn G V x ≤ r) :
    let res := solveFixedByComponents_fn G V r hr
    (EquitablyColorableOn G V r ↔
      ¬ ((∃ Q ⊆ V, IsCliqueExceptionOn G r Q) ∨
         (∃ B ⊆ V, IsOddShoreBicliqueOn G r B ∧ IsRigidOn G (V \ B) r))) ∧
    (res.1.isSome ↔ EquitablyColorableOn G V r) ∧
    (∀ c, res.1 = some c → IsEquitableOn G V r c) ∧
    (∀ entry ∈ res.2,
      entry.1 ⊆ V ∧ entry.1.Nonempty ∧
      (entry.1.card ≤ r → entry.2 = FixedSchedule.CallTree.node r 1 1 []) ∧
      (r < entry.1.card →
        FixedSchedule.CallTree.Valid (2 * entry.1.card) 1 r entry.2 ∧
        FixedSchedule.CallTree.ConnectedValid (2 * entry.1.card) ((entry.1.card + r - 1) / r) 1 r entry.2)) ∧
    (res.2.map (fun e => e.1.card)).sum ≤ V.card ∧
    (r < V.card →
      (res.2.map (fun e => e.2.totalTime)).sum ≤ (2 * V.card) ^ 18 * (1 + r * (2 * V.card)) ^ (r - 3) ∧
      (res.2.map (fun e => e.2.nodeCount)).sum ≤ (2 * V.card) ^ 18 * (1 + r * (2 * V.card)) ^ (r - 3) ∧
      (∀ e ∈ res.2, e.2.peakSpace ≤ 512 * V.card ^ 6)) := by
  have hOre : HasOreOn G V (2 * r) := fun u hu v hv _ => by have := hd u hu; have := hd v hv; omega
  have hcs := componentsOf_spec G V
  have hOrdProps : ∀ C ∈ componentsOf G V, classifyComp G r C = CompKind.ordinary →
      C ⊆ V ∧ C.Nonempty ∧ (∀ x ∈ C, degIn G C x ≤ r) ∧ NoClique G C r ∧ (Odd r → NoBiclique G C r) := by
    intro C hCm hord
    obtain ⟨hCV, hCne, hCcl, hCconn⟩ := hcs.1 C hCm
    have hClSpec := classifyComp_spec G hr hOre hCV hCne hCcl hCconn
    have hdC : ∀ x ∈ C, degIn G C x ≤ r := fun x hx => (degIn_mono G hCV x).trans (hd x (hCV hx))
    have hNoClC : NoClique G C r := by
      intro Q ⟨hQC, hQc, hQcl⟩
      have hQcomp := cliqueComp_closed G hdC ⟨hQC, hQc, hQcl⟩
      have hQeqC : Q = C := Subset.antisymm hQC fun y hy => by
        obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < Q.card)
        have hReach : ∀ z, ReachIn G C x0 z → z ∈ Q := fun z hrz => by
          induction hrz with
          | refl _ => exact hx0
          | step _ h2 hAdj ih => exact hQcomp.2.1 _ ih _ h2 hAdj
        exact hReach y (hCconn x0 (hQC hx0) y hy)
      have h1 : classifyComp G r C = CompKind.clique := hClSpec.1.mpr (hQeqC ▸ ⟨hQc, hQcl⟩)
      rw [h1] at hord; cases hord
    have hOddNoBicC : Odd r → NoBiclique G C r := by
      intro hOdd Q ⟨hQC, A, B, hD, hU, hAc, hBc, hAi, hBi, hall⟩
      have hQcomp := bicliqueComp_closed G (by omega) hdC ⟨hQC, A, B, hD, hU, hAc, hBc, hAi, hBi, hall⟩
      have hQeqC : Q = C := Subset.antisymm hQC fun y hy => by
        obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < Q.card)
        have hReach : ∀ z, ReachIn G C x0 z → z ∈ Q := fun z hrz => by
          induction hrz with
          | refl _ => exact hx0
          | step _ h2 hAdj ih => exact hQcomp.2.2.1 _ ih _ h2 hAdj
        exact hReach y (hCconn x0 (hQC hx0) y hy)
      have hBi : IsOddShoreBicliqueOn G r C :=
        ⟨A, B, hQeqC.symm.trans hU.symm, hD, hAc.symm ▸ hOdd, by omega, by omega, by omega, hall⟩
      obtain ⟨A', B', hEqBi⟩ := hClSpec.2.2.1.mpr hBi
      rw [hEqBi] at hord; cases hord
    exact ⟨hCV, hCne, hdC, hNoClC, hOddNoBicC⟩
  have hsolveOrd : ∀ C ∈ componentsOf G V, classifyComp G r C = CompKind.ordinary →
      IsEquitableOn G C r (solveOrdinaryFixed_fn G C r hr).1 := fun C hCm hord => by
    obtain ⟨_, _, hdC, hNoClC, hOddNoBicC⟩ := hOrdProps C hCm hord
    exact (solveOrdinaryFixed_fn_spec G hr hdC hNoClC hOddNoBicC).1
  have hcert := solveByComponents_certificate G hr hOre (fun C => (solveOrdinaryFixed_fn G C r hr).1) hsolveOrd
  set res := solveFixedByComponents_fn G V r hr
  have hChar : EquitablyColorableOn G V r ↔
      ¬ ((∃ Q ⊆ V, IsCliqueExceptionOn G r Q) ∨
         (∃ B ⊆ V, IsOddShoreBicliqueOn G r B ∧ IsRigidOn G (V \ B) r)) := by
    constructor
    · intro hEq hObs; exact not_equitablyColorableOn_of_obstruction G (by omega) hObs hEq
    · intro hNoObs
      cases hres : (solveByComponents G V r hr (fun C => (solveOrdinaryFixed_fn G C r hr).1)).1 with
      | some c => exact ⟨c, hcert.2.1 c hres⟩
      | none => exact (hNoObs (hcert.1 hres)).elim
  have hIsSome : res.1.isSome ↔ EquitablyColorableOn G V r := by
    constructor
    · intro hs
      cases hres : res.1 with
      | none => rw [hres] at hs; cases hs
      | some c => exact ⟨c, hcert.2.1 c hres⟩
    · intro hEq
      cases hres : res.1 with
      | some _ => rfl
      | none => exact (hChar.mp hEq (hcert.1 hres)).elim
  have hEntrySpec : ∀ entry ∈ res.2,
      entry.1 ⊆ V ∧ entry.1.Nonempty ∧
      (entry.1.card ≤ r → entry.2 = FixedSchedule.CallTree.node r 1 1 []) ∧
      (r < entry.1.card →
        FixedSchedule.CallTree.Valid (2 * entry.1.card) 1 r entry.2 ∧
        FixedSchedule.CallTree.ConnectedValid (2 * entry.1.card) ((entry.1.card + r - 1) / r) 1 r entry.2) := by
    intro entry hentry
    simp only [res, solveFixedByComponents_fn, List.mem_map, List.mem_filter, decide_eq_true_eq] at hentry
    obtain ⟨C, ⟨hCm, hord⟩, rfl⟩ := hentry
    obtain ⟨hCV, hCne, hdC, hNoClC, hOddNoBicC⟩ := hOrdProps C hCm hord
    have hsp := solveOrdinaryFixed_fn_spec G hr hdC hNoClC hOddNoBicC
    exact ⟨hCV, hCne, hsp.2.1, hsp.2.2⟩
  have hCardSum : (res.2.map (fun e => e.1.card)).sum ≤ V.card := by
    set ords := (componentsOf G V).filter (fun C => decide (classifyComp G r C = CompKind.ordinary))
    have hMapEq : res.2.map (fun e => e.1.card) = ords.map Finset.card := by
      simp [res, solveFixedByComponents_fn, ords, List.map_map, Function.comp_def]
    rw [hMapEq]
    have hpw : ords.Pairwise Disjoint := hcs.2.1.sublist (List.filter_sublist)
    have hsubV : ∀ C ∈ ords, C ⊆ V := fun C hC => (hcs.1 C (List.mem_filter.mp hC).1).1
    have haux : ∀ (l : List (Finset (Fin n))), l.Pairwise Disjoint → (∀ C ∈ l, C ⊆ V) →
        (l.map Finset.card).sum = (l.foldr (· ∪ ·) ∅).card ∧ l.foldr (· ∪ ·) ∅ ⊆ V := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons C tl ih =>
        intro hpw' hsub'
        obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hpw'
        obtain ⟨ihEq, ihSub⟩ := ih h2 (fun D hD => hsub' D (List.mem_cons_of_mem _ hD))
        have hDisjCTl : Disjoint C (tl.foldr (· ∪ ·) ∅) := by
          refine Finset.disjoint_left.mpr fun x hxC hxTl => ?_
          have hmem : ∀ (ls : List (Finset (Fin n))), x ∈ ls.foldr (· ∪ ·) ∅ → ∃ D ∈ ls, x ∈ D := by
            intro ls; induction ls with
            | nil => intro h; exact (notMem_empty x h).elim
            | cons D t iht =>
              intro h; rcases mem_union.mp h with h' | h''
              · exact ⟨D, List.mem_cons_self, h'⟩
              · obtain ⟨E, hE, hxE⟩ := iht h''; exact ⟨E, List.mem_cons_of_mem _ hE, hxE⟩
          obtain ⟨D, hD, hxD⟩ := hmem tl hxTl
          exact Finset.disjoint_left.mp (h1 D hD) hxC hxD
        exact ⟨by simp only [List.map_cons, List.sum_cons, List.foldr_cons, card_union_of_disjoint hDisjCTl, ihEq],
          union_subset (hsub' C List.mem_cons_self) ihSub⟩
    obtain ⟨hEqS, hSubS⟩ := haux ords hpw hsubV
    rw [hEqS]; exact card_le_card hSubS
  refine ⟨hChar, hIsSome, fun c hc => hcert.2.1 c hc, hEntrySpec, hCardSum, fun hrV => ?_⟩
  have hPerEntry : ∀ e ∈ res.2,
      e.2.totalTime ≤ (2 * e.1.card) ^ 18 * (1 + r * (2 * V.card)) ^ (r - 3) ∧
      e.2.nodeCount ≤ e.2.totalTime ∧
      e.2.peakSpace ≤ 512 * V.card ^ 6 := by
    intro e he
    obtain ⟨hCV, hCne, hSm, hLg⟩ := hEntrySpec e he
    have hCpos : 1 ≤ e.1.card := card_pos.mpr hCne
    have hCLeV : e.1.card ≤ V.card := card_le_card hCV
    by_cases hle : e.1.card ≤ r
    · rw [hSm hle]
      refine ⟨?_, le_rfl, ?_⟩
      · simp only [CallTree.totalTime, childrenTime, add_zero]
        exact Nat.mul_pos (Nat.one_le_pow 18 _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      · simp only [CallTree.peakSpace, childrenPeak, add_zero]
        have hVpos : 1 ≤ V.card ^ 6 := Nat.one_le_pow 6 V.card (by omega)
        omega
    · obtain ⟨hVal, _⟩ := hLg (by omega)
      have hfb := CallTree.fixed_bounds hCpos hr (by omega) hVal
      have hbase : 1 + r * (2 * e.1.card) ≤ 1 + r * (2 * V.card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.mul_le_mul_left 2 hCLeV)) 1
      have h1 : e.2.totalTime ≤ (2 * e.1.card) ^ 18 * (1 + r * (2 * e.1.card)) ^ (r - 3) := by
        simpa using hfb.1
      exact ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)),
        CallTree.nodeCount_le_totalTime hVal,
        hfb.2.2.trans (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hCLeV 6))⟩
  have hSumLe : ∀ (l : List (Finset (Fin n) × CallTree)),
      (∀ e ∈ l, e.2.totalTime ≤ (2 * e.1.card) ^ 18 * (1 + r * (2 * V.card)) ^ (r - 3)) →
      (l.map fun e => e.2.totalTime).sum ≤
        ((l.map fun e => 2 * e.1.card).map (· ^ 18)).sum * (1 + r * (2 * V.card)) ^ (r - 3) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (hl hd List.mem_cons_self) (ih fun e he => hl e (List.mem_cons_of_mem _ he))
  have hNodeSumLe : ∀ (l : List (Finset (Fin n) × CallTree)),
      (∀ e ∈ l, e.2.nodeCount ≤ e.2.totalTime) →
      (l.map fun e => e.2.nodeCount).sum ≤ (l.map fun e => e.2.totalTime).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hl; simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hl hd List.mem_cons_self) (ih fun e he => hl e (List.mem_cons_of_mem _ he))
  have hDoubleSum : (res.2.map fun e => 2 * e.1.card).sum = 2 * (res.2.map fun e => e.1.card).sum := by
    clear hPerEntry hEntrySpec hCardSum
    induction res.2 with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  have hTotBound : (res.2.map fun e => e.2.totalTime).sum ≤
      (2 * V.card) ^ 18 * (1 + r * (2 * V.card)) ^ (r - 3) := by
    calc (res.2.map fun e => e.2.totalTime).sum
        ≤ ((res.2.map fun e => 2 * e.1.card).map (· ^ 18)).sum * (1 + r * (2 * V.card)) ^ (r - 3) :=
            hSumLe res.2 (fun e he => (hPerEntry e he).1)
      _ ≤ (res.2.map fun e => 2 * e.1.card).sum ^ 18 * (1 + r * (2 * V.card)) ^ (r - 3) :=
            Nat.mul_le_mul_right _ (sum_pow_le_pow_sum _ 18 (by decide))
      _ ≤ (2 * V.card) ^ 18 * (1 + r * (2 * V.card)) ^ (r - 3) := by
            rw [hDoubleSum]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hCardSum) 18)
  exact ⟨hTotBound, (hNodeSumLe res.2 (fun e he => (hPerEntry e he).2.1)).trans hTotBound,
    fun e he => (hPerEntry e he).2.2⟩

end KKMS.FixedTheorem
