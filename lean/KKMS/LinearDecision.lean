module

public import KKMS.LinearPivot
public import KKMS.RowTraversal
public import KKMS.EqualityDecision

@[expose] public section

namespace KKMS.Linear

open SimpleGraph Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Scan a row, retaining its live neighbors. -/
def withinRow (C : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (G.neighborFinset v).filter (· ∈ C)

lemma withinRow_eq (C : Finset (Fin n)) (v : Fin n) :
    withinRow G C v = nbrsIn G C v := by
  ext w
  rw [withinRow, mem_filter, SimpleGraph.mem_neighborFinset, mem_nbrsIn, and_comm]

/-- The size check and one containment test implement equality to a stamped shore. -/
def agrees (C : Finset (Fin n)) (x : Fin n) (B : Finset (Fin n)) : Bool :=
  decide ((withinRow G C x).card = B.card ∧ withinRow G C x ⊆ B)

lemma agrees_iff (C : Finset (Fin n)) (x : Fin n) (B : Finset (Fin n)) :
    agrees G C x B = true ↔ nbrsIn G C x = B := by
  rw [agrees, decide_eq_true_iff, withinRow_eq]
  exact ⟨fun h => eq_of_subset_of_card_le h.2 h.1.ge, fun e => by rw [e]; exact ⟨rfl, Subset.rfl⟩⟩

def classify (r : ℕ) (C : Finset (Fin n)) : BicliqueTransfer.CompKind n :=
  if C.card = r + 1 ∧ ∀ v ∈ C, (withinRow G C v).card = r then .clique
  else if C.card = 2 * r then
    match C.sort (· ≤ ·) with
    | [] => .ordinary
    | v :: _ =>
      let B := withinRow G C v
      let A := C \ B
      if Odd A.card ∧ 1 ≤ A.card ∧ A.card < 2 * r ∧
          (∀ a ∈ A, agrees G C a B = true) ∧ (∀ b ∈ B, agrees G C b A = true) then
        .oddBiclique A B
      else .ordinary
  else .ordinary

lemma clique_test (r : ℕ) (C : Finset (Fin n)) :
    (C.card = r + 1 ∧ ∀ v ∈ C, (withinRow G C v).card = r) ↔
      (C.card = r + 1 ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) := by
  have hs (x : Fin n) : withinRow G C x ⊆ C.erase x := by
    rw [withinRow_eq]
    intro y hy
    obtain ⟨hyC, e⟩ := (mem_nbrsIn G).mp hy
    exact mem_erase.mpr ⟨fun h => G.loopless.irrefl x (h ▸ e), hyC⟩
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨hc, ?_⟩
    intro x hx y hy hxy
    have he := eq_of_subset_of_card_le (hs x) (by rw [card_erase_of_mem hx, hc, hd x hx]; omega)
    rw [withinRow_eq] at he
    exact ((mem_nbrsIn G).mp (he.symm ▸ mem_erase.mpr ⟨hxy.symm, hy⟩)).2
  · rintro ⟨hc, hcl⟩
    refine ⟨hc, ?_⟩
    intro x hx
    have he : withinRow G C x = C.erase x := by
      refine Finset.Subset.antisymm (hs x) ?_
      rw [withinRow_eq]
      intro y hy
      obtain ⟨hne, hyC⟩ := mem_erase.mp hy
      exact (mem_nbrsIn G).mpr ⟨hyC, hcl x hx y hyC hne.symm⟩
    rw [he, card_erase_of_mem hx, hc, Nat.add_sub_cancel]

theorem classify_eq (r : ℕ) :
    classify G r = BicliqueTransfer.classifyComp G r := by
  funext C
  unfold classify BicliqueTransfer.classifyComp
  by_cases hc : C.card = r + 1 ∧ ∀ v ∈ C, (withinRow G C v).card = r
  · rw [ite_eq_left hc, ite_eq_left ((clique_test G r C).mp hc)]
  rw [ite_eq_right hc, ite_eq_right (mt (clique_test G r C).mpr hc)]
  by_cases he : C.card = 2 * r
  · simp only [ite_eq_left he]
    cases C.sort (· ≤ ·) with
    | nil => rfl
    | cons v tl =>
      simp only [withinRow_eq, agrees_iff]
  · simp only [ite_eq_right he]

def trivialCost (slots pops : ℕ) : LinearDecisionCost := ⟨slots, pops, 0, 0, 0, 0⟩

def charge (slots pops images checks squares probes : ℕ) : LinearDecisionCost :=
  ⟨slots, pops, images, checks, squares, probes⟩

lemma charged {r pops images checks squares probes : ℕ}
    (_hn : 1 ≤ n) (hrn : r < n) (hc : pops ≤ n + rowVolume G)
    (hi : images ≤ 2 ^ 30 * n) (hd : checks ≤ 11 * images)
    (hq : squares ≤ 4 * rowVolume G) (hp : probes ≤ squares) :
    (charge (n + rowVolume G) pops images checks squares probes).Valid n r G.edgeFinset.card := by
  have h := rowVolume_eq G
  have hnot : ¬ n ≤ r := by omega
  simp only [LinearDecisionCost.Valid, LinearDecisionCost.work, LinearDecisionCost.space_words,
    charge, ite_eq_right hnot]
  omega

/-- One pass per connected template followed by the live-pivot test. -/
def rigidity (V : Finset (Fin n)) (r pops : ℕ) : Bool × LinearDecisionCost :=
  let slots := n + rowVolume G
  if ∀ v ∈ V, degIn G V v ≤ r then
    let t := removeAllTemplates G V r
    let c := finish G r t.1
    (c.ok, charge slots pops t.2.1 t.2.2 c.squares c.probes)
  else (false, trivialCost slots pops)

theorem rigidity_spec {V : Finset (Fin n)} {r pops : ℕ}
    (hn : 1 ≤ n) (hr : 3 ≤ r) (hrn : r < n) (hc : pops ≤ n + rowVolume G)
    (hOre : HasOreOn G V (2 * r))
    (hf : ∀ Q ⊆ V, Q.card = r + 1 → ¬ IsCliqueIn G Q) :
    let res := rigidity G V r pops
    (res.1 = true ↔ IsRigidOn G V r) ∧ res.2.Valid n r G.edgeFinset.card := by
  have hi := ImbalanceRegular.isRigidOn_iff_hasBasicDecomp G hr hOre hf
  unfold rigidity
  by_cases hd : ∀ v ∈ V, degIn G V v ≤ r
  · simp only [ite_eq_left hd]
    have ht := removeAllTemplates_spec G hr hd
    have hsub := ht.1
    have hp := finish_spec G hr
      (fun x hx => (degIn_mono G hsub x).trans (hd x (hsub hx)))
      (fun Q h => hf Q (Subset.trans h hsub)) ht.2.2.2.2
    have hsize : V.card ≤ n := by simpa using Finset.card_le_univ V
    have htr := ht.2.1.trans (Nat.mul_le_mul (by decide : 6 * (2 * 5 ^ 11 - 2) ≤ 2 ^ 30) hsize)
    refine ⟨?_, charged G hn hrn hc htr ht.2.2.1 hp.2.2 hp.2.1⟩
    exact hp.1.trans (ht.2.2.2.1.symm.trans
      (Iff.intro (fun h => hi.mpr ⟨hd, h⟩) (fun h => (hi.mp h).2)))
  · simp only [ite_eq_right hd]
    exact ⟨⟨(fun h => by cases h), fun h => (hd (hi.mp h).1).elim⟩,
      charged G hn hrn hc (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl⟩

/-- A tag supplies the two shores as well as the positive or negative classification. -/
def run (r pops : ℕ) (cs : List (Finset (Fin n)))
    (tag : Finset (Fin n) → BicliqueTransfer.CompKind n) : Bool × LinearDecisionCost :=
  let cost := trivialCost (n + rowVolume G) pops
  if cs.any (fun C => decide (tag C = BicliqueTransfer.CompKind.clique)) then (false, cost)
  else
    let bs := cs.filter (fun C =>
      match tag C with
      | BicliqueTransfer.CompKind.oddBiclique _ _ => true
      | _ => false)
    if bs.length = 1 then
      let R := (cs.filter (fun C => decide (tag C = BicliqueTransfer.CompKind.ordinary))).foldr (· ∪ ·) ∅
      if R.card % r = 0 then
        let t := rigidity G R r pops
        (!t.1, t.2)
      else (true, cost)
    else (true, cost)

def decision (n r : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    Bool × LinearDecisionCost :=
  if n ≤ r then (true, trivialCost n 0)
  else
    let t := components H
    run H r t.2 t.1 (classify H r)

open EqualityDecision (connectedComponent_iff_mem_componentsOf isOddShoreBiclique_iff_on
  isCliqueException_iff_on isRigidOn_iff_induce_isRigid)

set_option maxHeartbeats 1800000 in
/-- Compare the output with the component obstruction. Classification can now be
rewritten extensionally, leaving only the new rigidity call to justify. -/
theorem run_spec {r pops : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r) (hrn : r < n)
    (hc : pops ≤ n + rowVolume G) (hOre : HasOreDegreeLe G (2 * r)) :
    let res := run G r pops (componentsOf G univ) (BicliqueTransfer.classifyComp G r)
    (res.1 = false ↔ SpecGate.HasEqualityObstruction G r) ∧
      res.2.Valid n r G.edgeFinset.card := by
  have hOreOn : HasOreOn G Finset.univ (2 * r) := (hasOreOn_univ_iff G (2 * r)).mpr hOre
  obtain ⟨hprops, hpw, _⟩ := componentsOf_spec G Finset.univ
  have hmem_foldr : ∀ (ls : List (Finset (Fin n))) (x : Fin n),
      x ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ D ∈ ls, x ∈ D := fun ls x => by
    induction ls with | nil => simp | cons D tl ih => simp [ih]
  simp only [run]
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
  have hzero : (trivialCost (n + rowVolume G) pops).Valid n r G.edgeFinset.card :=
    charged G hn hrn hc (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl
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
  · simp only [hcl, ↓reduceIte]
    obtain ⟨C, hCm, hCcl⟩ := List.any_eq_true.mp hcl
    obtain ⟨hCV, hCne, hCcl', hCconn⟩ := hprops C hCm
    have hK := (BicliqueTransfer.classifyComp_spec G hr hOreOn hCV hCne hCcl' hCconn).1.mp (of_decide_eq_true hCcl)
    obtain ⟨comp, hSC⟩ := (connectedComponent_iff_mem_componentsOf G).2 C hCm
    have hObs : SpecGate.HasEqualityObstruction G r := Or.inl ⟨comp, (isCliqueException_iff_on G hSC).mpr hK⟩
    exact ⟨iff_of_true trivial hObs, hzero⟩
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
    have hRigSpec := isRigidOn_iff_induce_isRigid G (r := r) (by omega) hR_eq_ord
    have hObs_iff : SpecGate.HasEqualityObstruction G r ↔ bs.length = 1 ∧ IsRigidOn G R r := by
      constructor
      · rintro (⟨C, hK⟩ | ⟨hu, hrig⟩)
        · exact (hno_K C hK).elim
        · exact ⟨huniq_bi_iff.mpr hu, hRigSpec.mpr hrig⟩
      · rintro ⟨h1, hrig⟩
        exact Or.inr ⟨huniq_bi_iff.mp h1, hRigSpec.mp hrig⟩
    let correct (res : Bool × LinearDecisionCost) : Prop :=
      (res.1 = false ↔ SpecGate.HasEqualityObstruction G r) ∧ res.2.Valid n r G.edgeFinset.card
    let cost := trivialCost (n + rowVolume G) pops
    have accept (hno : ¬ (bs.length = 1 ∧ IsRigidOn G R r)) : correct (true, cost) :=
      ⟨iff_of_false (fun h => by cases h) (mt hObs_iff.mp hno), hzero⟩
    change correct (if bs.length = 1 then
        if R.card % r = 0 then
          (!(rigidity G R r pops).1, (rigidity G R r pops).2)
        else (true, cost)
      else (true, cost))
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
        have ht := rigidity_spec G hn hr hrn hc
          (hasOreOn_mono_vertices (Finset.subset_univ R) hOreOn) hRKfree
        have hneg : ∀ b : Bool, (!b) = false ↔ b = true := by intro b; cases b <;> decide
        have hconv : IsRigidOn G R r ↔ bs.length = 1 ∧ IsRigidOn G R r :=
          ⟨fun h => ⟨hbs1, h⟩, And.right⟩
        exact ⟨(hneg _).trans (ht.1.trans (hconv.trans hObs_iff.symm)), ht.2⟩
      · rw [ite_eq_right hdiv]
        exact accept (fun h => hdiv (equal_of_hasBasicDecomp G hr (hrig_iff.mp h.2).2).1)
    · rw [ite_eq_right hbs1]
      exact accept (fun h => hbs1 h.1)

theorem decision_spec (n r : ℕ) (hn : 1 ≤ n) (hr : 3 ≤ r)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hOre : HasOreDegreeLe H (2 * r)) :
    let res := decision n r H
    (res.1 = true ↔ KKMS.EquitablyColorable H r) ∧
    (res.1 = false ↔ SpecGate.HasEqualityObstruction H r) ∧
    res.2.Valid n r H.edgeFinset.card := by
  have hob := EqualityDecision.obstruction_iff H hn hr hOre
  unfold decision
  by_cases hd : n ≤ r
  · rw [ite_eq_left hd]
    have he : KKMS.EquitablyColorable H r := ⟨_, direct_coloring_equitable hd H⟩
    refine ⟨iff_of_true rfl he, iff_of_false (fun h => by cases h) (fun h => hob.mp h he), ?_⟩
    unfold trivialCost LinearDecisionCost.Valid LinearDecisionCost.work
      LinearDecisionCost.space_words
    dsimp only
    rw [ite_eq_left hd]
    refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, Nat.zero_le _,
      by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩
  · have ht := components_spec H
    simp only [ite_eq_right hd, ht.1, classify_eq]
    have hs := run_spec H hn hr (by omega) ht.2 hOre
    refine ⟨?_, hs⟩
    have hy : ∀ b : Bool, (b = false ↔ ¬ KKMS.EquitablyColorable H r) →
        (b = true ↔ KKMS.EquitablyColorable H r) := by
      intro b hb
      classical
      cases b with
      | false => exact iff_of_false (fun h => by cases h) (hb.mp rfl)
      | true => exact iff_of_true rfl (by by_contra h; have ht := hb.mpr h; cases ht)
    exact hy _ (hs.1.trans hob)

theorem theorem1_5_linear_decision : SpecGate.Theorem1_5_LinearDecisionStmt :=
  ⟨decision, decision_spec⟩

end KKMS.Linear
