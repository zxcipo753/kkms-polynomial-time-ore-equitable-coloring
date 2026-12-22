module

public import KKMS.RepairFour
public import KKMS.StrictAlgorithm
public import KKMS.OreBridge

@[expose] public section

/-!
# Sections 8.3 & 10: Exact `O(n^3)` Decision and `O(n^20)` Construction at Equality (`KKMS/EqualityDecision.lean`)

This module proves:
1. Exact equivalence between Mathlib `SimpleGraph.ConnectedComponent` predicates in `KKMS.Spec`
   (`IsCliqueException`, `IsOddShoreBiclique`, `IsExceptionalComponent`, `HasEqualityObstruction`)
   and the computable `Finset` component classifier `BicliqueTransfer.classifyComp`.
2. **Theorem 1.3 (`theorem1_3_construction : KKMS.SpecGate.Theorem1_3_ConstructionStmt`)**:
   100% self-contained deterministic `O(n^20)` algorithm (`EqualityCost.Valid n`) covering all
   three domains `(i) r = 3`, `(ii) r = 4 ∧ maxDegree ≤ 4`, `(iii) ordinary order ≤ 2r or strict
   Ore < 2r` with full biclique compensation.
3. **Theorem 1.2 (`theorem1_2_decision_of_kkOre`)**:
   Deterministic `O(n^3)` decision algorithm (`DecisionCost.Valid n`) deciding equitable
   `r`-colorability under `Θ(G) ≤ 2r` (`r ≥ 3`), returning `false` iff `HasEqualityObstruction G r`,
   using `isBasicDecomposable` (at most one call!) + `ImbalanceRegular.isRigidOn_iff_hasBasicDecomp`
   + `KKOre` existence on ordinary subgraphs.
-/

namespace KKMS

open SimpleGraph Finset

namespace EqualityDecision

variable {N : ℕ}

/-! ### 1. Exact Bridge Between `Finset` Subset Predicates and `KKMS.Spec` (`Fin N`) -/

lemma degIn_univ_eq_degree (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (v : Fin N) :
    degIn G Finset.univ v = G.degree v := by
  exact KKMS.degIn_univ G v

lemma hasOreOn_univ_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (b : ℕ) :
    HasOreOn G Finset.univ b ↔ HasOreDegreeLe G b := by
  exact KKMS.hasOreOn_univ_iff G b

lemma isEquitableOn_univ_iff (G : SimpleGraph (Fin N)) (r : ℕ) (c : Fin N → Fin r) :
    BicliqueTransfer.IsEquitableOn G Finset.univ r c ↔ IsEquitableColoring G r c := by
  exact KKMS.isEquitableOn_univ_iff G r c

lemma equitablyColorableOn_univ_iff (G : SimpleGraph (Fin N)) (r : ℕ) :
    BicliqueTransfer.EquitablyColorableOn G Finset.univ r ↔ EquitablyColorable G r := by
  unfold BicliqueTransfer.EquitablyColorableOn EquitablyColorable
  exact ⟨fun ⟨c, hc⟩ => ⟨c, (isEquitableOn_univ_iff G r c).mp hc⟩,
         fun ⟨c, hc⟩ => ⟨c, (isEquitableOn_univ_iff G r c).mpr hc⟩⟩

lemma reachIn_univ_iff_reachable (G : SimpleGraph (Fin N)) (u v : Fin N) :
    ReachIn G Finset.univ u v ↔ G.Reachable u v := by
  exact KKMS.reachIn_univ_iff G u v

private lemma reachIn_mono {G : SimpleGraph (Fin N)} {U V : Finset (Fin N)}
    {u v : Fin N} (hUV : U ⊆ V) (h : ReachIn G U u v) : ReachIn G V u v := by
  induction h with
  | refl hu => exact .refl (hUV hu)
  | step _ hw he ih => exact .step ih (hUV hw) he

open scoped Classical in
/-- Exact correspondence between `C : G.ConnectedComponent` and `S ∈ componentsOf G Finset.univ`. -/
lemma connectedComponent_iff_mem_componentsOf (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (∀ C : G.ConnectedComponent,
      let S : Finset (Fin N) := Finset.univ.filter (fun v => G.connectedComponentMk v = C)
      S ∈ componentsOf G Finset.univ ∧ ∀ v : Fin N, v ∈ S ↔ v ∈ C.supp) ∧
    (∀ S ∈ componentsOf G Finset.univ,
      ∃ C : G.ConnectedComponent, ∀ v : Fin N, v ∈ S ↔ v ∈ C.supp) := by
  obtain ⟨hprops, _, hcov⟩ := componentsOf_spec G Finset.univ
  have hmem_foldr : ∀ (ls : List (Finset (Fin N))) (x : Fin N),
      x ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ D ∈ ls, x ∈ D := fun ls x => by
    induction ls with | nil => simp | cons D tl ih => simp [ih]
  have hsupp : ∀ (C : G.ConnectedComponent) (v : Fin N),
      v ∈ Finset.univ.filter (fun w => G.connectedComponentMk w = C) ↔ v ∈ C.supp := fun C v => by
    change _ ↔ G.connectedComponentMk v = C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hS_iff : ∀ S ∈ componentsOf G Finset.univ, ∀ u ∈ S,
      ∀ v : Fin N, v ∈ S ↔ v ∈ (G.connectedComponentMk u).supp := by
    intro S hSm u huS v
    obtain ⟨_, _, hScl, hSconn⟩ := hprops S hSm
    change v ∈ S ↔ G.connectedComponentMk v = G.connectedComponentMk u
    rw [SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hvS
      exact (reachIn_univ_iff_reachable G v u).mp (reachIn_mono (Finset.subset_univ S) (hSconn v hvS u huS))
    · intro hreach
      have hr : ReachIn G Finset.univ u v := (reachIn_univ_iff_reachable G u v).mpr hreach.symm
      have hstay : ∀ {a b}, ReachIn G Finset.univ a b → a ∈ S → b ∈ S := by
        intro a b hab; induction hab with
        | refl _ => intro ha; exact ha
        | step _ hb hadj ih => intro ha; exact hScl _ (ih ha) _ hb hadj
      exact hstay hr huS
  refine ⟨fun C => ?_, fun S hSm => ?_⟩
  · obtain ⟨u, hu⟩ := C.exists_rep
    change G.connectedComponentMk u = C at hu
    obtain ⟨S, hSm, huS⟩ := (hmem_foldr (componentsOf G Finset.univ) u).mp (hcov.symm ▸ Finset.mem_univ u)
    have hEq : S = Finset.univ.filter (fun v => G.connectedComponentMk v = C) := by
      ext v
      rw [hS_iff S hSm u huS v, hu, hsupp]
    exact ⟨hEq ▸ hSm, hsupp C⟩
  · obtain ⟨u, huS⟩ := (hprops S hSm).2.1
    exact ⟨G.connectedComponentMk u, hS_iff S hSm u huS⟩

/-- Bridge between `IsCliqueException G r C` and `IsCliqueExceptionOn G r S`. -/
lemma isCliqueException_iff_on (G : SimpleGraph (Fin N)) {r : ℕ}
    {C : G.ConnectedComponent} {S : Finset (Fin N)}
    (hSC : ∀ v : Fin N, v ∈ S ↔ v ∈ C.supp) :
    IsCliqueException G r C ↔ BicliqueTransfer.IsCliqueExceptionOn G r S := by
  classical
  obtain ⟨v, rfl⟩ := C.exists_rep
  have heq : S = compOf G Finset.univ v := by
    ext w
    rw [hSC w, compOf_univ_mem_iff]
    rfl
  subst S
  exact (isCliqueComp_iff_spec G r v).symm.trans (isCliqueComp_eq_true_iff G r _)

/-- Bridge between `IsOddShoreBiclique G r C` and `IsOddShoreBicliqueOn G r S` under `HasOreOn G S (2 * r)`. -/
lemma isOddShoreBiclique_iff_on (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {r : ℕ}
    {C : G.ConnectedComponent} {S : Finset (Fin N)}
    (hOreS : HasOreOn G S (2 * r))
    (hSC : ∀ v : Fin N, v ∈ S ↔ v ∈ C.supp) :
    IsOddShoreBiclique G r C ↔ BicliqueTransfer.IsOddShoreBicliqueOn G r S := by
  obtain ⟨v, rfl⟩ := C.exists_rep
  have heq : S = compOf G Finset.univ v := by
    ext w
    rw [hSC w, compOf_univ_mem_iff]
    rfl
  change IsOddShoreBiclique G r (G.connectedComponentMk v) ↔ BicliqueTransfer.IsOddShoreBicliqueOn G r S
  rw [← isOddBicliqueComp_iff_spec, ← heq, isOddBicliqueComp_eq_true_iff]
  constructor
  · rintro ⟨A, B, hd, hAB, ho, hA, hlt, hc, _, _, hj⟩
    exact ⟨A, B, hAB.symm, hd, ho, hA, hlt, hc, hj⟩
  · rintro ⟨A, B, hAB, hd, ho, hA, hlt, hc, hj⟩
    have hAS : A ⊆ S := hAB.symm ▸ Finset.subset_union_left
    have hBS : B ⊆ S := hAB.symm ▸ Finset.subset_union_right
    obtain ⟨ha, hb⟩ := biclique_saturated_component hOreS hAS hBS hA (by omega) hc hj
    refine ⟨A, B, hd, hAB.symm, ho, hA, hlt, hc, ?_, ?_, hj⟩
    · intro x hx y hy hxy
      exact Finset.disjoint_left.mp hd hy (ha x hx ▸ (mem_nbrsIn G).mpr ⟨hAS hy, hxy⟩)
    · intro x hx y hy hxy
      exact Finset.disjoint_right.mp hd hy (hb x hx ▸ (mem_nbrsIn G).mpr ⟨hBS hy, hxy⟩)

/-- Bridge between `IsRigidOn G R r` and `∃ (_ : Fintype (ordinaryVertexSet G r)), IsRigid (G.induce (ordinaryVertexSet G r)) r`. -/
lemma isRigidOn_iff_induce_isRigid (G : SimpleGraph (Fin N)) {r : ℕ} (hr : 1 ≤ r)
    {R : Finset (Fin N)} {S : Set (Fin N)} (hRS : ∀ v : Fin N, v ∈ R ↔ v ∈ S) :
    IsRigidOn G R r ↔ ∃ (_ : Fintype S), IsRigid (G.induce S) r := by
  classical
  let instS : Fintype S := Fintype.ofFinite S
  have e : {v : Fin N // v ∈ R} ≃ S :=
    { toFun := fun x => ⟨x.1, (hRS x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hRS x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Fintype.card S = R.card := by
    rw [← Fintype.card_coe R]; exact (Fintype.card_congr e).symm
  -- Lift/restrict colorings between `Fin N → Fin r` and `S → Fin r`!
  have hprop_iff : ∀ c : Fin N → Fin r,
      IsProperOn G R r c ↔ IsProperColoring (G.induce S) r (fun x : S => c x.1) := fun c => by
    constructor
    · intro hp x y hxy; exact hp x.1 ((hRS x.1).mpr x.2) y.1 ((hRS y.1).mpr y.2) hxy
    · intro hp u hu v hv huv; exact hp ⟨u, (hRS u).mp hu⟩ ⟨v, (hRS v).mp hv⟩ huv
  have hcc_card : ∀ (c : Fin N → Fin r) (i : Fin r),
      (colorClass (fun x : S => c x.1) i).card = (colorClassOn R c i).card := fun c i => by
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ?_)
    · exact Finset.mem_filter.mpr ⟨(hRS x.1).mpr x.2, (Finset.mem_filter.mp hx).2⟩
    · exact ⟨⟨v, (hRS v).mp (Finset.mem_filter.mp hv).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  have heq_iff : ∀ c : Fin N → Fin r,
      IsEqualOn G R r c ↔ IsEqualColoring (G.induce S) r (fun x : S => c x.1) := fun c => by
    constructor
    · intro ⟨hp, hc⟩; refine ⟨(hprop_iff c).mp hp, fun i j => ?_⟩; rw [hcc_card, hcc_card]; exact hc i j
    · intro ⟨hp, hc⟩; refine ⟨(hprop_iff c).mpr hp, fun i j => ?_⟩; rw [← hcc_card, ← hcc_card]; exact hc i j
  have h0 : Fin r := ⟨0, by omega⟩
  constructor
  · rintro ⟨⟨c0, hc0⟩, hall⟩
    refine ⟨instS, ?_, ⟨fun x => c0 x.1, (hprop_iff c0).mp hc0⟩, ?_⟩
    · rw [hcard]
      refine ⟨(colorClassOn R c0 h0).card, ?_⟩
      have hsum := (sum_colorClassOn_card R c0).symm
      rw [hsum, Finset.sum_congr rfl (fun i _ => (hall c0 hc0).2 i h0),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro f hf
      let c : Fin N → Fin r := fun v => if h : v ∈ S then f ⟨v, h⟩ else c0 v
      have hceq : (fun x : S => c x.1) = f := funext (fun x => dite_eq_left x.2)
      rw [← hceq]; exact (heq_iff c).mp (hall c ((hprop_iff c).mpr (hceq.symm ▸ hf)))
  · rintro ⟨instF, _, ⟨f0, hf0⟩, hall⟩
    have hinst : instF = instS := Subsingleton.elim _ _
    subst instF
    let c0 : Fin N → Fin r := fun v => if h : v ∈ S then f0 ⟨v, h⟩ else h0
    have hc0eq : (fun x : S => c0 x.1) = f0 := funext (fun x => dite_eq_left x.2)
    refine ⟨⟨c0, (hprop_iff c0).mpr (hc0eq.symm ▸ hf0)⟩, fun c hc => ?_⟩
    exact (heq_iff c).mpr (hall (fun x => c x.1) ((hprop_iff c).mp hc))

/-! ### 2. Domain (iii) Ordinary Solver & Theorem 1.3 (`Theorem1_3_ConstructionStmt`) -/

private lemma sorted_degree (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : Finset (Fin N)) (vs : List (Fin N)) (hvs : vs = C.sort (· ≤ ·))
    (H : SimpleGraph (Fin vs.length)) [DecidableRel H.Adj]
    (hH : ∀ i j, H.Adj i j ↔ G.Adj (vs.get i) (vs.get j)) (i : Fin vs.length) :
    H.degree i = degIn G C (vs.get i) := by
  have hnd : vs.Nodup := hvs.symm ▸ C.sort_nodup (· ≤ ·)
  have hm : ∀ v, v ∈ vs ↔ v ∈ C := fun v => by rw [hvs, Finset.mem_sort]
  rw [← degIn_univ H i]
  unfold degIn
  refine Finset.card_bij (fun j _ => vs.get j) ?_ ?_ ?_
  · intro j hj
    exact (mem_nbrsIn G).mpr ⟨(hm _).mp (List.getElem_mem j.isLt),
      (hH i j).mp ((mem_nbrsIn H).mp hj).2⟩
  · intro j _ k _ he
    exact (List.nodup_iff_injective_getElem.mp hnd) (a₁ := j) (a₂ := k) he
  · intro w hw
    have ⟨hwC, hadj⟩ := (mem_nbrsIn G).mp hw
    have hlt := List.idxOf_lt_length_of_mem ((hm w).mpr hwC)
    let j : Fin vs.length := ⟨vs.idxOf w, hlt⟩
    have hget : vs.get j = w := List.getElem_idxOf hlt
    refine ⟨j, (mem_nbrsIn H).mpr ⟨Finset.mem_univ _, (hH i j).mpr ?_⟩, hget⟩
    rw [hget]
    exact hadj

private lemma idxOf_inj {xs : List (Fin N)} {u v : Fin N} (hu : u ∈ xs) (hv : v ∈ xs)
    (heq : xs.idxOf u = xs.idxOf v) : u = v := by
  have hu' := List.idxOf_lt_length_of_mem hu
  have hv' := List.idxOf_lt_length_of_mem hv
  have hidx : (⟨xs.idxOf u, hu'⟩ : Fin xs.length) = ⟨xs.idxOf v, hv'⟩ := Fin.ext heq
  exact (List.getElem_idxOf hu').symm.trans ((congrArg xs.get hidx).trans (List.getElem_idxOf hv'))

/-- Equitable `r`-coloring of an ordinary component `C` whose order is `≤ 2 * r` OR which satisfies
the strict Ore bound `HasOreOn G C (2 * r - 1)`! -/
def solveSmallOrStrictEquitable (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : ℕ) (hr : 3 ≤ r) (C : Finset (Fin N)) : Fin N → Fin r :=
  if C.card = 0 then
    fun _ => ⟨0, by omega⟩
  else if C.card ≤ r then
    -- Distinct color per vertex via `C.sort (· ≤ ·)`!
    let vs := C.sort (· ≤ ·)
    fun v =>
      let idx := vs.idxOf v
      if h : idx < r then ⟨idx, h⟩ else ⟨0, by omega⟩
  else if C.card ≤ 2 * r then
    -- Pad `C` to order `2 * r` via `BicliqueTransfer.paddedGraph` + `PairColor.pairColor2r`!
    let pad := 2 * r - C.card
    let Gp := BicliqueTransfer.paddedGraph G pad
    let Cp := BicliqueTransfer.paddedSet C pad
    let cp := pairColor2r Gp Cp r (by omega)
    fun v => cp (Fin.castAdd pad v)
  else
    -- Strict Ore bound `Θ(G[C]) ≤ 2r - 1`: transfer to `Fin C.card` and run `strictOreColor`!
    let vs := C.sort (· ≤ ·)
    let m := vs.length
    if hm : 1 ≤ m then
      let Gc : SimpleGraph (Fin m) :=
        { Adj := fun i j => G.Adj vs[i] vs[j]
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
      haveI : DecidableRel Gc.Adj := fun i j => inferInstanceAs (Decidable (G.Adj vs[i] vs[j]))
      let col := (strictOreColor m r hm (by omega) Gc).1
      fun v =>
        let idx := vs.idxOf v
        if h : idx < m then col ⟨idx, h⟩ else ⟨0, by omega⟩
    else
      fun _ => ⟨0, by omega⟩

lemma solveSmallOrStrictEquitable_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {r : ℕ} (hr : 3 ≤ r) {C : Finset (Fin N)}
    (hAdm : IsAdmissibleOn G C r)
    (hDom : C.card ≤ 2 * r ∨ HasOreOn G C (2 * r - 1)) :
    BicliqueTransfer.IsEquitableOn G C r (solveSmallOrStrictEquitable G r hr C) := by
  unfold solveSmallOrStrictEquitable
  split_ifs with h0 hle_r hle_2r
  · have hCe : C = ∅ := Finset.card_eq_zero.mp h0
    subst hCe; exact ⟨fun _ h => by simp at h, fun _ _ => by simp [colorClassOn]⟩
  · -- `1 ≤ C.card ≤ r`: injective assignment of distinct colors to `C`!
    set vs := C.sort (· ≤ ·)
    have hlen : vs.length = C.card := Finset.length_sort _
    have hlt_r : ∀ v ∈ C, vs.idxOf v < r := fun v hv =>
      lt_of_lt_of_le (by rw [← hlen]; exact List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hv)) hle_r
    refine ⟨fun u hu v hv huv heq => ?_, fun i _ => ?_⟩
    · simp only [dite_eq_left (hlt_r u hu), dite_eq_left (hlt_r v hv), Fin.mk.injEq] at heq
      have huM : u ∈ vs := (Finset.mem_sort (· ≤ ·)).mpr hu
      have hvM : v ∈ vs := (Finset.mem_sort (· ≤ ·)).mpr hv
      exact (G.ne_of_adj huv) (idxOf_inj huM hvM heq)
    · have hle1 : (colorClassOn C (fun v => if h : vs.idxOf v < r then (⟨vs.idxOf v, h⟩ : Fin r) else ⟨0, by omega⟩) i).card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
        have ⟨haC, haI⟩ := Finset.mem_filter.mp ha; have ⟨hbC, hbI⟩ := Finset.mem_filter.mp hb
        simp only [dite_eq_left (hlt_r a haC), dite_eq_left (hlt_r b hbC)] at haI hbI
        have hidx : vs.idxOf a = vs.idxOf b := congrArg Fin.val (haI.trans hbI.symm)
        exact idxOf_inj (xs := vs) ((Finset.mem_sort (· ≤ ·)).mpr haC)
          ((Finset.mem_sort (· ≤ ·)).mpr hbC) hidx
      exact le_trans hle1 (Nat.succ_le_succ (Nat.zero_le _))
  · -- `r < C.card ≤ 2 * r`: pad by `pad = 2 * r - C.card < r` to order `2 * r`, run `pairColor2r`!
    set pad := 2 * r - C.card
    have hpad_lt : pad < r := by omega
    have hps := BicliqueTransfer.paddedSet_spec G (C := C) (r := r) hpad_lt
    have hpc := pairColor2r_spec (BicliqueTransfer.paddedGraph G pad) (by omega : 1 ≤ r)
      (by rw [hps.1]; omega) (hps.2.2.2.2.2.1 hAdm)
    exact hps.2.2.2.2.2.2 _ hpc
  · -- `2 * r < C.card`, so `HasOreOn G C (2 * r - 1)` holds! Transfer to `Fin m` + `strictOreColor`!
    have hStrict : HasOreOn G C (2 * r - 1) := hDom.resolve_left hle_2r
    have hm : 1 ≤ (C.sort (· ≤ ·)).length := by rw [Finset.length_sort]; omega
    simp only [dite_eq_left hm]
    let vs := C.sort (· ≤ ·)
    let m := vs.length
    have hnd : vs.Nodup := C.sort_nodup (· ≤ ·)
    let Gc : SimpleGraph (Fin m) :=
      { Adj := fun i j => G.Adj vs[i] vs[j]
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
    let instGc : DecidableRel Gc.Adj := fun i j => inferInstanceAs (Decidable (G.Adj vs[i] vs[j]))
    -- Show `HasOreDegreeLe Gc (2 * r - 1)` via degree bijection `Gc.degree i = degIn G C vs[i]`!
    have hdeg_eq : ∀ i : Fin m, Gc.degree i = degIn G C vs[i] := fun i => by
      exact sorted_degree G C vs rfl Gc (fun _ _ => Iff.rfl) i
    have hOreGc : HasOreDegreeLe Gc (2 * r - 1) := fun i j hij => by
      rw [hdeg_eq i, hdeg_eq j]
      exact hStrict vs[i] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt))
        vs[j] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem j.isLt)) hij
    have hsp := (strictOreColor_spec m r hm (by omega) Gc hOreGc).1
    let col := (strictOreColor m r hm (by omega) Gc).1
    let cOut : Fin N → Fin r := fun v => if h : vs.idxOf v < m then col ⟨vs.idxOf v, h⟩ else ⟨0, by omega⟩
    change BicliqueTransfer.IsEquitableOn G C r cOut
    have hidx_mem : ∀ v ∈ C, vs.idxOf v < m := fun v hv => List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hv)
    refine ⟨fun u hu v hv huv => ?_, fun a b => ?_⟩
    · simp only [cOut, dite_eq_left (hidx_mem u hu), dite_eq_left (hidx_mem v hv)]
      have hgu : vs[vs.idxOf u]'(hidx_mem u hu) = u := List.getElem_idxOf (hidx_mem u hu)
      have hgv : vs[vs.idxOf v]'(hidx_mem v hv) = v := List.getElem_idxOf (hidx_mem v hv)
      exact hsp.1 ⟨vs.idxOf u, hidx_mem u hu⟩ ⟨vs.idxOf v, hidx_mem v hv⟩ (by
        change G.Adj (vs[vs.idxOf u]'(hidx_mem u hu)) (vs[vs.idxOf v]'(hidx_mem v hv))
        rw [hgu, hgv]; exact huv)
    · have hcc_eq : ∀ a : Fin r, (colorClassOn C cOut a).card = (colorClass col a).card := fun a => by
        symm
        refine Finset.card_bij (fun i _ => vs[i]) ?_ ?_ ?_
        · intro i hi
          have hci := (Finset.mem_filter.mp hi).2
          have hiC : vs[i] ∈ C := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)
          refine Finset.mem_filter.mpr ⟨hiC, ?_⟩
          simp only [cOut, dite_eq_left (hidx_mem vs[i] hiC)]
          have hix : vs.idxOf vs[i] = i.1 := List.Nodup.idxOf_getElem hnd i.1 i.isLt
          have hfin : (⟨vs.idxOf vs[i], hidx_mem vs[i] hiC⟩ : Fin m) = i := Fin.ext hix
          rw [hfin]; exact hci
        · intro i1 _ i2 _ heq
          exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := i1) (a₂ := i2) heq))
        · intro v hv
          have ⟨hvC, hcv⟩ := Finset.mem_filter.mp hv
          simp only [cOut, dite_eq_left (hidx_mem v hvC)] at hcv
          exact ⟨⟨vs.idxOf v, hidx_mem v hvC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩, List.getElem_idxOf (hidx_mem v hvC)⟩
      rw [hcc_eq a, hcc_eq b]; exact hsp.2 a b

/-- **Unified Theorem 1.3 Construction Algorithm (`equalityConstructAlg`)**:
dispatches cleanly across all three guaranteed domains (i) `r = 3`, (ii) `r = 4 ∧ Δ ≤ 4`, and
(iii) ordinary order `≤ 2r` or strict Ore `< 2r`, using `BicliqueTransfer.solveByComponents`! -/
def equalityConstructAlg (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Option (Fin n → Fin r) × EqualityCost :=
  let zeroCost : EqualityCost := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  if hr : 3 ≤ r then
    if h3 : r = 3 then
      let res := BicliqueTransfer.solveDisconnectedThree G Finset.univ
      (res.1.map (fun c v => (c v).cast (by omega)), res.2)
    else if h4 : r = 4 ∧ ∀ v : Fin n, G.degree v ≤ 4 then
      let res := BicliqueTransfer.solveByComponents G Finset.univ 4 (by decide)
        (RepairFour.solveOrdinaryFourEquitable G)
      (res.1.map (fun c v => (c v).cast (by omega)), res.2)
    else
      BicliqueTransfer.solveByComponents G Finset.univ r hr (solveSmallOrStrictEquitable G r hr)
  else
    (none, zeroCost)

/-- **Theorem 1.3 (`KKMS.SpecGate.Theorem1_3_ConstructionStmt`)**: 100% self-contained proof with
zero external dependencies and zero custom axioms! -/
theorem theorem1_3_construction : KKMS.SpecGate.Theorem1_3_ConstructionStmt := by
  refine ⟨equalityConstructAlg, ?_⟩
  intro n r hn hr G _ hOre hDom
  have hOreOn : HasOreOn G Finset.univ (2 * r) := (hasOreOn_univ_iff G (2 * r)).mpr hOre
  have hcardU : (Finset.univ : Finset (Fin n)).card = n := by simp
  unfold equalityConstructAlg
  simp only [dite_eq_left hr]
  by_cases h3 : r = 3
  · subst h3
    simp only [↓reduceDIte]
    have hsp := BicliqueTransfer.solveDisconnectedThree_spec G hOreOn
    refine ⟨?_, ?_, ?_⟩
    · rw [Option.isSome_map]
      exact hsp.1.trans (equitablyColorableOn_univ_iff G 3)
    · intro c hc
      cases hres : (BicliqueTransfer.solveDisconnectedThree G Finset.univ).1 with
      | none => rw [hres] at hc; simp at hc
      | some c0 =>
        rw [hres] at hc; simp only [Option.map_some, Option.some.injEq] at hc; subst hc
        exact (isEquitableOn_univ_iff G 3 c0).mp (hsp.2.1 c0 hres)
    · simpa only [hcardU] using hsp.2.2 (by rw [hcardU]; exact hn)
  · simp only [dite_eq_right h3]
    by_cases h4 : r = 4 ∧ ∀ v : Fin n, G.degree v ≤ 4
    · simp only [dite_eq_left h4]
      obtain ⟨rfl, hdeg4⟩ := h4
      have hsp := BicliqueTransfer.solveByComponents_spec G (V := Finset.univ) (by decide : 3 ≤ 4) hOreOn
        (RepairFour.solveOrdinaryFourEquitable G) (fun C hCm hord => by
          obtain ⟨hCV, hCne, hCcl, hCconn⟩ := (componentsOf_spec G Finset.univ).1 C hCm
          have hAdm := (BicliqueTransfer.classifyComp_spec G (by decide) hOreOn hCV hCne hCcl hCconn).2.2.2.2 hord
          exact RepairFour.solveOrdinaryFourEquitable_spec G hAdm (fun v _ =>
            le_trans (degIn_mono G (Finset.subset_univ C) v) (by rw [degIn_univ_eq_degree]; exact hdeg4 v)))
      refine ⟨?_, ?_, ?_⟩
      · rw [Option.isSome_map]
        exact hsp.1.trans (equitablyColorableOn_univ_iff G 4)
      · intro c hc
        cases hres : (BicliqueTransfer.solveByComponents G Finset.univ 4 (by decide) (RepairFour.solveOrdinaryFourEquitable G)).1 with
        | none => rw [hres] at hc; simp at hc
        | some c0 =>
          rw [hres] at hc; simp only [Option.map_some, Option.some.injEq] at hc; subst hc
          exact (isEquitableOn_univ_iff G 4 c0).mp (hsp.2.1 c0 hres)
      · simpa only [hcardU] using hsp.2.2 (by rw [hcardU]; exact hn)
    · simp only [dite_eq_right h4]
      -- Domain (iii) MUST hold! (Because `r ≠ 3`, and if `r = 4 ∧ G.maxDegree ≤ 4`, `∀ v, G.degree v ≤ 4` held, contradicting `h4`!)
      have hDom3 : ∀ C : G.ConnectedComponent, ¬ IsExceptionalComponent G r C →
          (∃ (_ : Fintype C.supp), Fintype.card C.supp ≤ 2 * r) ∨
          (∃ (_ : Fintype C.supp) (_ : DecidableRel (G.induce C.supp).Adj),
            HasOreDegreeLe (G.induce C.supp) (2 * r - 1)) := by
        rcases hDom with rfl | ⟨rfl, hmax4⟩ | h3'
        · exact absurd rfl h3
        · exfalso; exact h4 ⟨rfl, fun v => le_trans (G.degree_le_maxDegree v) hmax4⟩
        · exact h3'
      have hsp := BicliqueTransfer.solveByComponents_spec G (V := Finset.univ) hr hOreOn
        (solveSmallOrStrictEquitable G r hr) (fun C hCm hord => by
          obtain ⟨hCV, hCne, hCcl, hCconn⟩ := (componentsOf_spec G Finset.univ).1 C hCm
          have hcl_sp := BicliqueTransfer.classifyComp_spec G hr hOreOn hCV hCne hCcl hCconn
          have hAdm := hcl_sp.2.2.2.2 hord
          obtain ⟨comp, hSC⟩ := (connectedComponent_iff_mem_componentsOf G).2 C hCm
          have hNotEx : ¬ IsExceptionalComponent G r comp := by
            rintro (hK | hB)
            · have hK' := (isCliqueException_iff_on G hSC).mp hK
              have hc := hcl_sp.1.mpr hK'; rw [hord] at hc; cases hc
            · have hB' := (isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hCV hOreOn) hSC).mp hB
              obtain ⟨A, B, hc⟩ := hcl_sp.2.2.1.mpr hB'; rw [hord] at hc; cases hc
          have hCdom : C.card ≤ 2 * r ∨ HasOreOn G C (2 * r - 1) := by
            rcases hDom3 comp hNotEx with ⟨instF, hle⟩ | ⟨instF, instD, hstr⟩
            · left
              have e : {v : Fin n // v ∈ C} ≃ comp.supp :=
                { toFun := fun x => ⟨x.1, (hSC x.1).mp x.2⟩
                  invFun := fun x => ⟨x.1, (hSC x.1).mpr x.2⟩
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl }
              have hcard_eq : C.card = @Fintype.card comp.supp instF := by
                rw [← Fintype.card_coe C]; exact @Fintype.card_congr _ _ _ instF e
              omega
            · right
              intro u hu v hv huv
              let instSupp : Fintype comp.supp := instF
              let instAdj : DecidableRel (G.induce comp.supp).Adj := instD
              have hdeg : ∀ w (hw : w ∈ C), degIn G C w = (G.induce comp.supp).degree ⟨w, (hSC w).mp hw⟩ := fun w hw => by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                unfold degIn
                symm
                refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
                · intro x hx
                  rw [SimpleGraph.mem_neighborFinset] at hx
                  have hadj : G.Adj w x.1 := hx
                  exact (mem_nbrsIn G).mpr ⟨(hSC x.1).mpr x.2, hadj⟩
                · intro y hy
                  have ⟨hyC, hwy⟩ := (mem_nbrsIn G).mp hy
                  refine ⟨⟨y, (hSC y).mp hyC⟩, ?_, rfl⟩
                  rw [SimpleGraph.mem_neighborFinset]; exact hwy
              rw [hdeg u hu, hdeg v hv]
              exact hstr ⟨u, (hSC u).mp hu⟩ ⟨v, (hSC v).mp hv⟩ huv
          exact solveSmallOrStrictEquitable_spec G hr hAdm hCdom)
      refine ⟨?_, ?_, ?_⟩
      · rw [hsp.1, equitablyColorableOn_univ_iff]
      · intro c hc; exact (isEquitableOn_univ_iff G r c).mp (hsp.2.1 c hc)
      · simpa only [hcardU] using hsp.2.2 (by rw [hcardU]; exact hn)

/-! ### 3. Theorem 1.2 (`O(n^3)` Exact Decision Algorithm) -/

/-- **Theorem 1.2 `O(n^3)` Decision Algorithm (`equalityDecisionAlg`)**:
scans components via `BicliqueTransfer.classifyComp`, rejects on any `K_{r+1}` component,
accepts immediately unless there is a unique odd-shore biclique component and `r ∣ |R|`, in
which case runs `isBasicDecomposable G R r` ONCE! -/
def equalityDecisionAlg (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Bool × DecisionCost :=
  if 3 ≤ r then
    let cs := componentsOf G Finset.univ
    if cs.any (fun C => decide (BicliqueTransfer.classifyComp G r C = BicliqueTransfer.CompKind.clique)) then
      (false, ⟨0, 0, 0⟩)
    else
      let bs := cs.filter (fun C =>
        match BicliqueTransfer.classifyComp G r C with
        | BicliqueTransfer.CompKind.oddBiclique _ _ => true
        | _ => false)
      if bs.length = 1 then
        let ords := cs.filter (fun C => decide (BicliqueTransfer.classifyComp G r C = BicliqueTransfer.CompKind.ordinary))
        let R := ords.foldr (· ∪ ·) ∅
        if R.card % r = 0 then
          let subResult := isBasicDecomposable G R r
          let isBasic := subResult.1
          let cost := subResult.2
          (!isBasic, cost)
        else
          (true, ⟨0, 0, 0⟩)
      else
        (true, ⟨0, 0, 0⟩)
  else
    (false, ⟨0, 0, 0⟩)

set_option maxHeartbeats 2400000 in
/-- The decision proof uses the imported existence theorem on the ordinary remainder. -/
theorem theorem1_2_decision_of_kkOre : KKMS.SpecGate.Theorem1_2_DecisionStmt := by
  refine ⟨equalityDecisionAlg, ?_⟩
  intro n r _ hr G _ hOre
  have hOreOn : HasOreOn G Finset.univ (2 * r) := (hasOreOn_univ_iff G (2 * r)).mpr hOre
  obtain ⟨hprops, hpw, hcov⟩ := componentsOf_spec G Finset.univ
  have hmem_foldr : ∀ (ls : List (Finset (Fin n))) (x : Fin n),
      x ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ D ∈ ls, x ∈ D := fun ls x => by
    induction ls with | nil => simp | cons D tl ih => simp [ih]
  simp only [equalityDecisionAlg, ite_eq_left hr]
  set cs := componentsOf G Finset.univ
  have componentSet (C : G.ConnectedComponent) :
      ∃ S ∈ cs, ∀ v : Fin n, v ∈ S ↔ v ∈ C.supp := by
    classical
    exact ⟨Finset.univ.filter (fun v => G.connectedComponentMk v = C),
      (connectedComponent_iff_mem_componentsOf G).1 C⟩
  set bs := cs.filter (fun C =>
    match BicliqueTransfer.classifyComp G r C with
    | BicliqueTransfer.CompKind.oddBiclique _ _ => true
    | _ => false)
  set ords := cs.filter (fun C => decide (BicliqueTransfer.classifyComp G r C = BicliqueTransfer.CompKind.ordinary))
  set R := ords.foldr (· ∪ ·) ∅
  have hzero_valid : (⟨0, 0, 0⟩ : DecisionCost).Valid n := by
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  -- Helper: `C ∈ bs` iff `C ∈ cs ∧ IsOddShoreBicliqueOn G r C`
  have hbs_iff : ∀ C, C ∈ bs ↔ C ∈ cs ∧ BicliqueTransfer.IsOddShoreBicliqueOn G r C := fun C => by
    simp only [bs, List.mem_filter]
    constructor
    · rintro ⟨hCm, hb⟩
      obtain ⟨hCV, hCne, hCcl, hCconn⟩ := hprops C hCm
      have hsp := BicliqueTransfer.classifyComp_spec G hr hOreOn hCV hCne hCcl hCconn
      cases hc : BicliqueTransfer.classifyComp G r C with
      | clique => rw [hc] at hb; cases hb
      | ordinary => rw [hc] at hb; cases hb
      | oddBiclique A B => exact ⟨hCm, hsp.2.2.1.mp ⟨A, B, hc⟩⟩
    · rintro ⟨hCm, hbi⟩
      obtain ⟨hCV, hCne, hCcl, hCconn⟩ := hprops C hCm
      obtain ⟨A, B, hc⟩ := (BicliqueTransfer.classifyComp_spec G hr hOreOn hCV hCne hCcl hCconn).2.2.1.mpr hbi
      exact ⟨hCm, by rw [hc]⟩
  have hcs_nodup : cs.Nodup := by
    suffices ∀ xs : List (Finset (Fin n)), xs.Pairwise Disjoint →
        (∀ C ∈ xs, C.Nonempty) → xs.Nodup from this cs hpw (fun C hC => (hprops C hC).2.1)
    intro xs
    induction xs with
    | nil => intro _ _; exact List.nodup_nil
    | cons C tl ih =>
      intro hpair hne
      have ⟨h1, h2⟩ := List.pairwise_cons.mp hpair
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h2 (fun D hD => hne D (List.mem_cons_of_mem C hD))⟩
      obtain ⟨x, hx⟩ := hne C List.mem_cons_self
      exact Finset.disjoint_left.mp (h1 C hm) hx hx
  by_cases hcl : cs.any (fun C => decide (BicliqueTransfer.classifyComp G r C = BicliqueTransfer.CompKind.clique)) = true
  · -- Branch 1: `K_{r+1}` component exists → returns `false`, BOTH `¬ EquitablyColorable` AND `HasEqualityObstruction`!
    simp only [hcl, ↓reduceIte]
    obtain ⟨C, hCm, hCcl⟩ := List.any_eq_true.mp hcl
    obtain ⟨hCV, hCne, hCcl', hCconn⟩ := hprops C hCm
    have hK := (BicliqueTransfer.classifyComp_spec G hr hOreOn hCV hCne hCcl' hCconn).1.mp (of_decide_eq_true hCcl)
    have hNotEq : ¬ EquitablyColorable G r := fun heq =>
      BicliqueTransfer.not_equitablyColorableOn_of_obstruction G (by omega) (Or.inl ⟨C, hCV, hK⟩)
        ((equitablyColorableOn_univ_iff G r).mpr heq)
    obtain ⟨comp, hSC⟩ := (connectedComponent_iff_mem_componentsOf G).2 C hCm
    have hObs : SpecGate.HasEqualityObstruction G r := Or.inl ⟨comp, (isCliqueException_iff_on G hSC).mpr hK⟩
    exact ⟨by simp [hNotEq], by simp [hObs], hzero_valid⟩
  · simp only [ite_eq_right hcl]
    have hno_cl : ∀ C ∈ cs, BicliqueTransfer.classifyComp G r C ≠ BicliqueTransfer.CompKind.clique := fun C hCm h => by
      apply hcl
      exact List.any_eq_true.mpr ⟨C, hCm, decide_eq_true h⟩
    have hno_K : ∀ C : G.ConnectedComponent, ¬ IsCliqueException G r C := fun comp hK => by
      obtain ⟨S, hSm, hSC⟩ := componentSet comp
      obtain ⟨hSV, hSne, hScl, hSconn⟩ := hprops S hSm
      exact hno_cl S hSm ((BicliqueTransfer.classifyComp_spec G hr hOreOn hSV hSne hScl hSconn).1.mpr
        ((isCliqueException_iff_on G hSC).mp hK))
    -- Characterize `R`: exact `Finset` matching `ordinaryVertexSet G r`!
    have hR_eq_ord : ∀ v : Fin n, v ∈ R ↔ v ∈ ordinaryVertexSet G r := fun v => by
      simp only [R, hmem_foldr, ords, List.mem_filter, decide_eq_true_eq, ordinaryVertexSet, Set.mem_ofPred_eq]
      obtain ⟨Sv, hSm, hSC⟩ := componentSet (G.connectedComponentMk v)
      have hvSv : v ∈ Sv := (hSC v).mpr rfl
      constructor
      · rintro ⟨C, ⟨hCm, hCord⟩, hvC⟩ hbi
        have hCeq : C = Sv := by
          by_contra hne
          exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw hCm hSm hne) hvC hvSv
        rw [hCeq] at hCord
        obtain ⟨hSV, hSne, hScl, hSconn⟩ := hprops Sv hSm
        obtain ⟨A, B, hbc⟩ := (BicliqueTransfer.classifyComp_spec G hr hOreOn hSV hSne hScl hSconn).2.2.1.mpr
          ((isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hSV hOreOn) hSC).mp hbi)
        rw [hCord] at hbc; cases hbc
      · intro hnotBi
        refine ⟨Sv, ⟨hSm, ?_⟩, hvSv⟩
        cases hc : BicliqueTransfer.classifyComp G r Sv with
        | clique => exact absurd hc (hno_cl Sv hSm)
        | ordinary => rfl
        | oddBiclique A B =>
          exfalso
          obtain ⟨hSV, hSne, hScl, hSconn⟩ := hprops Sv hSm
          exact hnotBi ((isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hSV hOreOn) hSC).mpr
            ((BicliqueTransfer.classifyComp_spec G hr hOreOn hSV hSne hScl hSconn).2.2.1.mp ⟨A, B, hc⟩))
    -- `R` is closed in `Finset.univ` (`G[R]` has no edges to `V \ R`) and `G[R]` is `r`-admissible!
    have hR_closed : ∀ u ∈ R, ∀ v : Fin n, G.Adj u v → v ∈ R := fun u hu v huv => by
      rw [hR_eq_ord] at hu ⊢
      have heq : G.connectedComponentMk v = G.connectedComponentMk u := SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable
      simpa [ordinaryVertexSet, heq] using hu
    -- Apply the local Ore bridge to `G[R]` to obtain an equitable `r`-coloring `cR` of `R`!
    have hex_cR : ∃ cR : Fin n → Fin r, BicliqueTransfer.IsEquitableOn G R r cR := by
      set vs := R.sort (· ≤ ·)
      set m := vs.length
      have hnd := R.sort_nodup (· ≤ ·)
      let HR : SimpleGraph (Fin m) :=
        { Adj := fun i j => G.Adj vs[i] vs[j]
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
      let instHR : DecidableRel HR.Adj := fun i j => inferInstanceAs (Decidable (G.Adj vs[i] vs[j]))
      -- Every `i : Fin m` has `HR.degree i = degIn G R vs[i] = G.degree vs[i]` (since `R` is closed!)
      have hdegR : ∀ i : Fin m, HR.degree i = degIn G R vs[i] := fun i => by
        exact sorted_degree G R vs rfl HR (fun _ _ => Iff.rfl) i
      have hAdmHR : IsAdmissible HR r := by
        refine ⟨fun i j hij => by
          rw [hdegR i, hdegR j]
          exact hasOreOn_mono_vertices (Finset.subset_univ R) hOreOn vs[i] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt))
            vs[j] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem j.isLt)) hij, ?_⟩
        intro compH hEx
        -- Transfer `compH` to its component `compG` in `G` via the embedding `i ↦ vs[i]` (`R` is closed in `G`!)
        obtain ⟨i0, hi0⟩ := compH.exists_rep
        change HR.connectedComponentMk i0 = compH at hi0
        let compG := G.connectedComponentMk vs[i0]
        have hcompG_ord : ¬ IsOddShoreBiclique G r compG := by
          have := (hR_eq_ord vs[i0]).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i0.isLt)); exact this
        have hcompG_notK : ¬ IsCliqueException G r compG := hno_K compG
        -- Build graph isomorphism `HR.induce compH.supp ≃g G.induce compG.supp`!
        have hmem_iff : ∀ j : Fin m, j ∈ compH.supp ↔ vs[j] ∈ compG.supp := fun j => by
          change HR.connectedComponentMk j = compH ↔ G.connectedComponentMk vs[j] = G.connectedComponentMk vs[i0]
          rw [← hi0, SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
          constructor
          · intro hj
            have hp := (KKMS.reachIn_univ_iff HR j i0).mpr hj
            have lift : ∀ {a b : Fin m}, ReachIn HR Finset.univ a b → G.Reachable vs[a] vs[b] := by
              intro a b h
              induction h with
              | refl _ => exact SimpleGraph.Reachable.refl _
              | step _ _ hadj ih =>
                exact ih.trans (SimpleGraph.Adj.reachable (by exact hadj))
            exact lift hp
          · intro hreach
            have hrG : ReachIn G Finset.univ vs[j] vs[i0] := (reachIn_univ_iff_reachable G _ _).mpr hreach
            have hstay : ∀ {u v : Fin n}, ReachIn G Finset.univ u v → u ∈ R →
                ∃ (hu : vs.idxOf u < m) (hv : vs.idxOf v < m), HR.Reachable ⟨vs.idxOf u, hu⟩ ⟨vs.idxOf v, hv⟩ := by
              intro u v hr; induction hr with
              | refl _ => intro huR; exact ⟨List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr huR),
                  List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr huR), SimpleGraph.Reachable.refl _⟩
              | @step a b _ _ hadj ih =>
                intro huR
                obtain ⟨hu, ha, hrec⟩ := ih huR
                have hga : vs[vs.idxOf a]'ha = a := List.getElem_idxOf ha
                have haR : a ∈ R := hga ▸ (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ha)
                have hbR : b ∈ R := hR_closed a haR b hadj
                have hb : vs.idxOf b < m := List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hbR)
                have hgb : vs[vs.idxOf b]'hb = b := List.getElem_idxOf hb
                have hab : HR.Adj ⟨vs.idxOf a, ha⟩ ⟨vs.idxOf b, hb⟩ := by
                  change G.Adj (vs[vs.idxOf a]'ha) (vs[vs.idxOf b]'hb)
                  rw [hga, hgb]
                  exact hadj
                exact ⟨hu, hb, hrec.trans hab.reachable⟩
            obtain ⟨hj', hi', hrH⟩ := hstay hrG ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem j.isLt))
            have hjeq : (⟨vs.idxOf vs[j], hj'⟩ : Fin m) = j := Fin.ext (List.Nodup.idxOf_getElem hnd j.1 j.isLt)
            have hieq : (⟨vs.idxOf vs[i0], hi'⟩ : Fin m) = i0 := Fin.ext (List.Nodup.idxOf_getElem hnd i0.1 i0.isLt)
            rw [hjeq, hieq] at hrH; exact hrH
        have hIso : HR.induce compH.supp ≃g G.induce compG.supp :=
          { toFun := fun x => ⟨vs[x.1], (hmem_iff x.1).mp x.2⟩
            invFun := fun y =>
              have hyR : y.1 ∈ R := by
                have hyC : G.connectedComponentMk y.1 = compG := y.2
                exact (hR_eq_ord y.1).mpr (by simpa [ordinaryVertexSet, hyC] using hcompG_ord)
              let idx : Fin m := ⟨vs.idxOf y.1, List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hyR)⟩
              ⟨idx, (hmem_iff idx).mpr (by
                have hidx : vs[idx] = y.1 := List.getElem_idxOf idx.isLt
                rw [hidx]; exact y.2)⟩
            left_inv := fun x => Subtype.ext (Fin.ext (List.Nodup.idxOf_getElem hnd x.1.1 x.1.isLt))
            right_inv := fun y => Subtype.ext (List.getElem_idxOf _)
            map_rel_iff' := fun {_ _} => Iff.rfl }
        rcases hEx with hK | ⟨k, hOdd, hk1, hklt, ⟨isoB⟩⟩
        · obtain ⟨eK⟩ := hK
          exact hcompG_notK ⟨hIso.symm.trans eK⟩
        · exact hcompG_ord ⟨k, hOdd, hk1, hklt, ⟨hIso.symm.trans isoB⟩⟩
      obtain ⟨col, hcol⟩ := KKMS.admissible_equitable HR hr hAdmHR
      let cR : Fin n → Fin r := fun v => if h : vs.idxOf v < m then col ⟨vs.idxOf v, h⟩ else ⟨0, by omega⟩
      have hidx_mem : ∀ v ∈ R, vs.idxOf v < m := fun v hv => List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hv)
      refine ⟨cR, fun u hu v hv huv => ?_, fun a b => ?_⟩
      · simp only [cR, dite_eq_left (hidx_mem u hu), dite_eq_left (hidx_mem v hv)]
        exact hcol.1 ⟨vs.idxOf u, hidx_mem u hu⟩ ⟨vs.idxOf v, hidx_mem v hv⟩
          (by
            change G.Adj (vs[vs.idxOf u]'(hidx_mem u hu)) (vs[vs.idxOf v]'(hidx_mem v hv))
            rw [List.getElem_idxOf, List.getElem_idxOf]; exact huv)
      · have hcc_eq : ∀ a : Fin r, (colorClassOn R cR a).card = (colorClass col a).card := fun a => by
          symm
          refine Finset.card_bij (fun i _ => vs[i]) ?_ ?_ ?_
          · intro i hi
            have hiR : vs[i] ∈ R := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)
            refine Finset.mem_filter.mpr ⟨hiR, ?_⟩
            simp only [cR, dite_eq_left (hidx_mem vs[i] hiR)]
            have hfin : (⟨vs.idxOf vs[i], hidx_mem vs[i] hiR⟩ : Fin m) = i := Fin.ext (List.Nodup.idxOf_getElem hnd i.1 i.isLt)
            rw [hfin]; exact (Finset.mem_filter.mp hi).2
          · intro i1 _ i2 _ heq
            exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := i1) (a₂ := i2) heq))
          · intro v hv
            have ⟨hvR, hcv⟩ := Finset.mem_filter.mp hv
            simp only [cR, dite_eq_left (hidx_mem v hvR)] at hcv
            exact ⟨⟨vs.idxOf v, hidx_mem v hvR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩, List.getElem_idxOf (hidx_mem v hvR)⟩
        rw [hcc_eq a, hcc_eq b]; exact hcol.2 a b
    -- Helper: `bs.length = 1 ↔ ∃! C : G.ConnectedComponent, IsOddShoreBiclique G r C`!
    have huniq_bi_iff : bs.length = 1 ↔ ∃! C : G.ConnectedComponent, IsOddShoreBiclique G r C := by
      constructor
      · intro h1
        cases hbs : bs with
        | nil => rw [hbs] at h1; simp at h1
        | cons B0 tl =>
          cases tl with
          | cons _ _ => rw [hbs] at h1; simp at h1
          | nil =>
            have hB0m := (hbs_iff B0).mp (hbs ▸ List.mem_cons_self)
            obtain ⟨comp0, hSC0⟩ := (connectedComponent_iff_mem_componentsOf G).2 B0 hB0m.1
            have hB0V := (hprops B0 hB0m.1).1
            refine ⟨comp0, (isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hB0V hOreOn) hSC0).mpr hB0m.2, fun comp' hbi' => ?_⟩
            obtain ⟨S', hS'm, hSC'⟩ := componentSet comp'
            have hS'V := (hprops S' hS'm).1
            have hS'in : S' ∈ bs := (hbs_iff S').mpr ⟨hS'm, (isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hS'V hOreOn) hSC').mp hbi'⟩
            rw [hbs, List.mem_singleton] at hS'in
            obtain ⟨u, hu⟩ := comp'.exists_rep
            change G.connectedComponentMk u = comp' at hu
            have huS' : u ∈ S' := (hSC' u).mpr hu
            have huB0 : u ∈ B0 := hS'in ▸ huS'
            have huC0 : G.connectedComponentMk u = comp0 := ((hSC0 u).mp huB0)
            exact hu.symm.trans huC0
      · rintro ⟨comp0, hbi0, huniq⟩
        obtain ⟨S0, hS0m, hSC0⟩ := componentSet comp0
        have hS0V := (hprops S0 hS0m).1
        have hS0in : S0 ∈ bs := (hbs_iff S0).mpr ⟨hS0m, (isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hS0V hOreOn) hSC0).mp hbi0⟩
        have hsub : bs.toFinset = {S0} := by
          ext B; simp only [List.mem_toFinset, Finset.mem_singleton]
          constructor
          · intro hBin
            have ⟨hBm, hBbi⟩ := (hbs_iff B).mp hBin
            obtain ⟨comp', hSC'⟩ := (connectedComponent_iff_mem_componentsOf G).2 B hBm
            have hBV := (hprops B hBm).1
            have heqC : comp' = comp0 := huniq comp' ((isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hBV hOreOn) hSC').mpr hBbi)
            subst heqC; ext v; rw [hSC' v, ← hSC0 v]
          · rintro rfl; exact hS0in
        have hbs_nd : bs.Nodup := hcs_nodup.filter _
        rw [← List.toFinset_card_of_nodup hbs_nd, hsub, Finset.card_singleton]
    -- Helper: whenever `¬ (bs.length = 1 ∧ IsRigidOn G R r)`, `EquitablyColorable G r` holds via `composeWithBicliques`!
    have hpos_of_nonObs : ¬ (bs.length = 1 ∧ IsRigidOn G R r) → EquitablyColorable G r := by
      intro hnoObs
      obtain ⟨cR, hcR⟩ := hex_cR
      -- Build the biclique pairs list `bpairs` corresponding to `bs` and invoke `BicliqueTransfer.composeWithBicliques_spec`!
      set bpairs := cs.filterMap (fun C =>
        match BicliqueTransfer.classifyComp G r C with
        | BicliqueTransfer.CompKind.oddBiclique A B => some (A, B)
        | _ => none)
      have hbp_len : bpairs.length = bs.length := by
        have hlen : ∀ xs : List (Finset (Fin n)),
            (xs.filterMap (fun C => match BicliqueTransfer.classifyComp G r C with
              | BicliqueTransfer.CompKind.oddBiclique A B => some (A, B) | _ => none)).length =
            (xs.filter (fun C => match BicliqueTransfer.classifyComp G r C with
              | BicliqueTransfer.CompKind.oddBiclique _ _ => true | _ => false)).length := by
          intro xs
          induction xs with
          | nil => rfl
          | cons C tl ih =>
            simp only [List.filterMap_cons, List.filter_cons]
            cases BicliqueTransfer.classifyComp G r C <;> simp [ih]
        exact hlen cs
      have hbp_props : ∀ p ∈ bpairs,
          p.1 ∪ p.2 ∈ cs ∧ Disjoint p.1 p.2 ∧ Odd p.1.card ∧ 1 ≤ p.1.card ∧
          p.1.card < 2 * r ∧ p.1.card + p.2.card = 2 * r ∧
          (∀ a ∈ p.1, nbrsIn G (p.1 ∪ p.2) a = p.2) ∧
          (∀ b ∈ p.2, nbrsIn G (p.1 ∪ p.2) b = p.1) ∧
          Disjoint R (p.1 ∪ p.2) ∧ (∀ u ∈ R, ∀ v ∈ p.1 ∪ p.2, ¬ G.Adj u v) := by
        intro p hp
        obtain ⟨C, hCm, hCeq⟩ := List.mem_filterMap.mp hp
        have hc : BicliqueTransfer.classifyComp G r C = BicliqueTransfer.CompKind.oddBiclique p.1 p.2 := by
          cases hc : BicliqueTransfer.classifyComp G r C <;> rw [hc] at hCeq <;> cases hCeq
          rfl
        obtain ⟨hCV, hCne, hCcl, hCconn⟩ := hprops C hCm
        have hsp := (BicliqueTransfer.classifyComp_spec G hr hOreOn hCV hCne hCcl hCconn).2.1 p.1 p.2 hc
        have hRC : Disjoint R C := by
          rw [Finset.disjoint_left]; intro z hzR hzC
          obtain ⟨D, hDm, hzD⟩ := (hmem_foldr ords z).mp hzR
          have ⟨hDm', hDord⟩ := List.mem_filter.mp hDm
          have hne : D ≠ C := fun h => by rw [h, hc] at hDord; simp at hDord
          exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw hDm' hCm hne) hzD hzC
        refine ⟨hsp.1 ▸ hCm, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1,
          hsp.1 ▸ hsp.2.2.2.2.2.2.1, hsp.1 ▸ hsp.2.2.2.2.2.2.2.1, hsp.1 ▸ hRC, fun u hu v hv huv => ?_⟩
        exact Finset.disjoint_left.mp (hsp.1 ▸ hRC) (hR_closed u hu v huv) hv
      have hbp_pw : (bpairs.map (fun p => p.1 ∪ p.2)).Pairwise Disjoint := by
        unfold bpairs
        apply BicliqueTransfer.pairwise_component_images _ _ cs hpw
        intro C hC p he
        cases hc : BicliqueTransfer.classifyComp G r C <;> rw [hc] at he <;> cases he
        obtain ⟨hCV, hCne, hCcl, hCconn⟩ := hprops C hC
        exact ((BicliqueTransfer.classifyComp_spec G hr hOreOn hCV hCne hCcl hCconn).2.1 _ _ hc).1.symm
      have hbp_no : ∀ p ∈ bpairs, ∀ q ∈ bpairs, p.1 ∪ p.2 ≠ q.1 ∪ q.2 →
          ∀ u ∈ p.1 ∪ p.2, ∀ v ∈ q.1 ∪ q.2, ¬ G.Adj u v := by
        intro p hp q hq hne u hu v hv huv
        have hpm := (hbp_props p hp).1; have hqm := (hbp_props q hq).1
        obtain ⟨_, _, hpcl, _⟩ := hprops _ hpm
        exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw hpm hqm hne)
          (hpcl u hu v (Finset.mem_univ v) huv) hv
      have hcov_all : R ∪ (bpairs.map (fun p => p.1 ∪ p.2)).foldr (· ∪ ·) ∅ = Finset.univ := by
        rw [← hcov]; ext v; simp only [Finset.mem_union, R, hmem_foldr]
        constructor
        · rintro (⟨C, hCo, hvC⟩ | ⟨S, hSm, hvS⟩)
          · exact ⟨C, (List.mem_filter.mp hCo).1, hvC⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hSm
            exact ⟨p.1 ∪ p.2, (hbp_props p hp).1, hvS⟩
        · rintro ⟨C, hCm, hvC⟩
          cases hc : BicliqueTransfer.classifyComp G r C with
          | clique => exact absurd hc (hno_cl C hCm)
          | ordinary => exact Or.inl ⟨C, List.mem_filter.mpr ⟨hCm, decide_eq_true hc⟩, hvC⟩
          | oddBiclique A B =>
            obtain ⟨hCV, hCne, hCcl, hCconn⟩ := hprops C hCm
            have hCeq' := (BicliqueTransfer.classifyComp_spec G hr hOreOn hCV hCne hCcl hCconn).2.1 A B hc
            exact Or.inr ⟨A ∪ B, List.mem_map.mpr ⟨(A, B), List.mem_filterMap.mpr ⟨C, hCm, by rw [hc]⟩, rfl⟩, hCeq'.1 ▸ hvC⟩
      have hcomp := BicliqueTransfer.composeWithBicliques_spec G hr
        (hasOreOn_mono_vertices (Finset.subset_univ R) hOreOn) hcR
        (fun p hp => (hbp_props p hp).2.2.2.2.2.2.2.2.1)
        (fun p hp => (hbp_props p hp).2.2.2.2.2.2.2.2.2)
        hbp_pw hbp_no
        (fun p hp => ⟨(hbp_props p hp).2.1, (hbp_props p hp).2.2.1, (hbp_props p hp).2.2.2.1,
          (hbp_props p hp).2.2.2.2.1, (hbp_props p hp).2.2.2.2.2.1,
          (hbp_props p hp).2.2.2.2.2.2.1, (hbp_props p hp).2.2.2.2.2.2.2.1⟩)
      cases hres : (BicliqueTransfer.composeWithBicliques G r hr R cR bpairs).1 with
      | some cOut =>
        rw [hcov_all] at hcomp
        exact (equitablyColorableOn_univ_iff G r).mp ⟨cOut, hcomp.2.1 cOut hres⟩
      | none =>
        exfalso
        have ⟨h1, hrig⟩ := hcomp.1.mp hres
        exact hnoObs ⟨hbp_len ▸ h1, hrig⟩
    -- Express the obstruction using the two quantities tested by the algorithm.
    have hRigSpec := isRigidOn_iff_induce_isRigid G (r := r) (by omega) hR_eq_ord
    have hObs_iff : SpecGate.HasEqualityObstruction G r ↔ bs.length = 1 ∧ IsRigidOn G R r := by
      constructor
      · rintro (⟨C, hK⟩ | ⟨hu, hrig⟩)
        · exact (hno_K C hK).elim
        · exact ⟨huniq_bi_iff.mpr hu, hRigSpec.mpr hrig⟩
      · rintro ⟨h1, hrig⟩
        exact Or.inr ⟨huniq_bi_iff.mp h1, hRigSpec.mp hrig⟩
    let correct (res : Bool × DecisionCost) : Prop :=
      (res.1 = true ↔ EquitablyColorable G r) ∧
      (res.1 = false ↔ SpecGate.HasEqualityObstruction G r) ∧ res.2.Valid n
    have hAccept (cost : DecisionCost) (hc : cost.Valid n)
        (hno : ¬ (bs.length = 1 ∧ IsRigidOn G R r)) : correct (true, cost) := by
      have hEq := hpos_of_nonObs hno
      have hNotObs : ¬ SpecGate.HasEqualityObstruction G r := fun h => hno (hObs_iff.mp h)
      exact ⟨by simp [hEq], by simp [hNotObs], hc⟩
    -- Expose the guards with exactly the same component list and vertex set as above.
    change correct (if bs.length = 1 then
        if R.card % r = 0 then
          (Bool.not (isBasicDecomposable G R r).1, (isBasicDecomposable G R r).2)
        else (true, ⟨0, 0, 0⟩)
      else (true, ⟨0, 0, 0⟩))
    by_cases hbs1 : bs.length = 1
    · rw [ite_eq_left hbs1]
      -- A clique of order r + 1 would be a whole component by saturation.
      have hRKfree : ∀ Q ⊆ R, Q.card = r + 1 → ¬ IsCliqueIn G Q := by
        intro Q _ hQc hclique
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        have hsat := clique_saturated_component (by omega : 1 ≤ r) hOreOn (Finset.subset_univ Q) hQc hclique
        have heq : compOf G Finset.univ v = Q := by
          ext w
          rw [mem_compOf_iff G (Finset.mem_univ v) w]
          constructor
          · intro hrw
            induction hrw with
            | refl _ => exact hv
            | step _ _ hyz ih =>
              have hzN : _ ∈ nbrsIn G Finset.univ _ := (mem_nbrsIn G).mpr ⟨Finset.mem_univ _, hyz⟩
              rw [hsat _ ih] at hzN
              exact Finset.mem_of_mem_erase hzN
          · intro hw
            by_cases h : v = w
            · subst w; exact .refl (Finset.mem_univ v)
            · exact .step (.refl (Finset.mem_univ v)) (Finset.mem_univ w) (hclique v hv w hw h)
        apply hno_K (G.connectedComponentMk v)
        rw [← isCliqueComp_iff_spec, heq, isCliqueComp_eq_true_iff]
        exact ⟨hQc, hclique⟩
      have hrig_iff := ImbalanceRegular.isRigidOn_iff_hasBasicDecomp G hr
        (hasOreOn_mono_vertices (Finset.subset_univ R) hOreOn) hRKfree
      by_cases hdiv : R.card % r = 0
      · rw [ite_eq_left hdiv]
        have hbd := isBasicDecomposable_spec G hr hRKfree
        have hcost_valid : (isBasicDecomposable G R r).2.Valid n := by
          have hRle : R.card ≤ n := by simpa using Finset.card_le_univ R
          have hconst : 6 * (2 * 5 ^ 11 - 2) ≤ 2 ^ 30 := by decide
          have hdiv_le : R.card ^ 3 / 2 ≤ n ^ 3 / 2 := Nat.div_le_div_right (Nat.pow_le_pow_left hRle 3)
          refine ⟨le_trans hbd.2.1 (Nat.mul_le_mul hconst hRle),
            le_trans hbd.2.2.1 (Nat.mul_le_mul (by decide : 2 ≤ 4) hRle), ?_⟩
          exact le_trans hbd.2.2.2 (Nat.add_le_add_right (le_trans hdiv_le (Nat.le_add_left _ _)) _)
        cases hisB : (isBasicDecomposable G R r).1 with
        | true =>
          have hrig := hrig_iff.mpr (hbd.1.mp hisB)
          have hObs := hObs_iff.mpr ⟨hbs1, hrig⟩
          obtain ⟨comp, hbi, huniq⟩ := huniq_bi_iff.mp hbs1
          obtain ⟨B, hBm, hSC⟩ := componentSet comp
          have hBV := (hprops B hBm).1
          have hBiB := (isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hBV hOreOn) hSC).mp hbi
          have hR_eq_sdiff : R = Finset.univ \ B := by
            ext v
            simp only [hR_eq_ord v, Finset.mem_sdiff, Finset.mem_univ, true_and, hSC v]
            change (¬ IsOddShoreBiclique G r (G.connectedComponentMk v)) ↔ G.connectedComponentMk v ≠ comp
            constructor
            · intro hnot heq
              apply hnot
              rw [heq]
              exact hbi
            · exact fun hne h => hne (huniq _ h)
          have hNotEq : ¬ EquitablyColorable G r := fun heq =>
            BicliqueTransfer.not_equitablyColorableOn_of_obstruction G (by omega : 1 ≤ r)
              (Or.inr ⟨B, hBV, hBiB, hR_eq_sdiff ▸ hrig⟩)
              ((equitablyColorableOn_univ_iff G r).mpr heq)
          exact ⟨by simp [hNotEq], by simp [hObs], hcost_valid⟩
        | false =>
          refine hAccept _ hcost_valid ?_
          intro h
          have ht := hbd.1.mpr (hrig_iff.mp h.2)
          rw [hisB] at ht
          cases ht
      · rw [ite_eq_right hdiv]
        exact hAccept _ hzero_valid (fun h => hdiv (equal_of_hasBasicDecomp G hr (hrig_iff.mp h.2).2).1)
    · rw [ite_eq_right hbs1]
      exact hAccept _ hzero_valid (fun h => hbs1 h.1)

theorem theorem1_2_decision : SpecGate.Theorem1_2_DecisionStmt :=
  theorem1_2_decision_of_kkOre

/-- Proposition 6.4. The two directions use the same result of the old decision procedure.
No search for a coloring, or invocation of that procedure, occurs in the new test. -/
theorem obstruction_iff {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) (hr : 3 ≤ r) (hOre : HasOreDegreeLe G (2 * r)) :
    SpecGate.HasEqualityObstruction G r ↔ ¬ KKMS.EquitablyColorable G r := by
  obtain ⟨a, ha⟩ := theorem1_2_decision
  obtain ⟨yes, no, _⟩ := ha n r hn hr G hOre
  rw [← yes, ← no]
  cases (a n r G).1 <;> simp

/-- Both kinds of deletion in Lemma 6.1, starting from the public component definition. -/
theorem hereditary {n r : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hr : 1 ≤ r)
    (hadm : IsAdmissible G r) (hsub : ∀ u v, H.Adj u v → G.Adj u v)
    (U : Finset (Fin n)) : IsAdmissibleOn H U r :=
  isAdmissibleOn_mono_vertices (Finset.subset_univ U)
    (isAdmissibleOn_mono_edges hsub ((isAdmissibleOn_univ_iff G hr).mpr hadm))

end EqualityDecision
end KKMS
