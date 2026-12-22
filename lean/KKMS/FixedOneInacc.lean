module

public import KKMS.HelperChoice

@[expose] public section

/-! Section 9.2: One inaccessible color (`b = 1`, `a = r - 1 ≥ 3`, `Δ ≤ r`).
Implements:
1. Tree-path extraction avoiding every leaf and exporting any movable leaf member.
2. Path-tree adjustment (when the access tree has only one leaf, shifting the witness
   entering the root creates at least two leaves).
3. Leaf path testing via `orientTwoColor` + `lem_largepath` and balanced-path switching.
4. Dynamic exposure queue (`lem:queueone`) with helper-path switches, persistence of
   original helper paths along every recorded history, strict deficiency decrease,
   and contradiction on exhaustion via `HelperChoice.select_spec`. -/

namespace KKMS.FixedOneInacc

open SimpleGraph Finset FixedPhase LeafRouting AccessTree ExposureQueue HelperChoice

variable {n r s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)}

/-! ### 1. Tree paths avoiding leaves and exporting a movable leaf member -/

def treePath (S : Fin r) (t : Tree r) : ℕ → Fin r → List (Fin r)
  | 0, x => [x]
  | fuel + 1, x => if x = S then [S] else x :: treePath S t fuel (t.parent x)

lemma treePath_spec {A : Finset (Fin r)} {S : Fin r} {c : Fin n → Fin r} {t : Tree r}
    (ht : Valid A S (AccessTree.edge G V c) t) :
    ∀ (fuel : ℕ) (x : Fin r), x ∈ A → t.rank x ≤ fuel →
      let p := treePath S t fuel x
      p.Nodup ∧ (∃ (hp : 1 ≤ p.length), p[0] = x ∧ p[p.length - 1] = S) ∧
        IsMovePath G V c p ∧
        (∀ y ∈ p, y ∈ A) ∧
        (∀ y ∈ p, y = x ∨ y ∈ internal A S t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx hrk
    dsimp only
    by_cases hxS : x = S
    · subst x
      refine ⟨by simp [treePath], ⟨by simp [treePath], by simp [treePath], by simp [treePath]⟩,
        ⟨by simp [treePath], fun i hi => by simp [treePath] at hi⟩,
        fun y hy => by
          have : y = S := by simpa [treePath] using hy
          exact this ▸ hx,
        fun y hy => Or.inl (by simpa [treePath] using hy)⟩
    · exfalso
      have hlt := (ht.2 x (mem_erase.mpr ⟨hxS, hx⟩)).2.2
      omega
  | succ fuel ih =>
    intro x hx hrk
    dsimp only
    by_cases hxS : x = S
    · subst x
      have heq : treePath S t (fuel + 1) S = [S] := by simp [treePath]
      refine ⟨by rw [heq]; simp, ⟨by rw [heq]; simp, by simp [heq], by simp [heq]⟩,
        ⟨by rw [heq]; simp, fun i hi => by simp [heq] at hi⟩,
        fun y hy => by
          have : y = S := by simpa [heq] using hy
          exact this ▸ hx,
        fun y hy => Or.inl (by simpa [heq] using hy)⟩
    · have hxEr : x ∈ A.erase S := mem_erase.mpr ⟨hxS, hx⟩
      obtain ⟨hpA, hpedge, hprk⟩ := ht.2 x hxEr
      have hrec := ih (t.parent x) hpA (by omega)
      set q := treePath S t fuel (t.parent x)
      have heq : treePath S t (fuel + 1) x = x :: q := by simp [treePath, hxS, q]
      obtain ⟨hqnd, ⟨hqlen, hq0, hqlast⟩, hqmp, hqA, hqint⟩ := hrec
      have hrank_le : ∀ y ∈ q, t.rank y ≤ t.rank (t.parent x) := by
        clear hqnd hqlen hq0 hqlast hqmp hqA hqint heq
        suffices ∀ (m : ℕ) (z : Fin r), z ∈ A → t.rank z ≤ m →
            ∀ y ∈ treePath S t m z, t.rank y ≤ t.rank z from
          this fuel (t.parent x) hpA (by omega)
        intro m
        induction m with
        | zero =>
          intro z _ _ y hy
          have : y = z := by simpa [treePath] using hy
          rw [this]
        | succ m ihm =>
          intro z hz hzm y hy
          rw [treePath.eq_def] at hy
          dsimp only at hy
          by_cases hzS : z = S
          · rw [ite_eq_left hzS] at hy
            have : y = S := by simpa using hy
            rw [this, hzS]
          · rw [ite_eq_right hzS] at hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact le_rfl
            · obtain ⟨hzpA, _, hzprk⟩ := ht.2 z (mem_erase.mpr ⟨hzS, hz⟩)
              exact (ihm (t.parent z) hzpA (by omega) y hy').trans hzprk.le
      have hxnotq : x ∉ q := fun hxm => Nat.not_lt.mpr (hrank_le x hxm) hprk
      have hlen : 1 ≤ (treePath S t (fuel + 1) x).length := by rw [heq]; simp
      refine ⟨by rw [heq]; exact List.nodup_cons.mpr ⟨hxnotq, hqnd⟩, ⟨hlen, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp [heq]
      · have hqlen' : 1 ≤ q.length := hqlen
        have hget : (x :: q)[q.length]'(by simp) = q[q.length - 1]'(by omega) := by
          have hsub : q.length = (q.length - 1) + 1 := by omega
          calc (x :: q)[q.length]'(by simp) = (x :: q)[(q.length - 1) + 1]'(by simp; omega) := by congr 1
               _ = q[q.length - 1]'(by omega) := rfl
        simpa [heq] using hget.trans hqlast
      · rw [heq]
        refine ⟨List.nodup_cons.mpr ⟨hxnotq, hqnd⟩, fun i hi => ?_⟩
        cases i with
        | zero =>
          have hqlen' : 1 ≤ q.length := hqlen
          change HasMoveArc G V c x (q[0]'(by omega))
          rw [hq0]
          exact (AccessTree.edge_iff G V c x (t.parent x)).mp hpedge
        | succ j =>
          exact hqmp.2 j (by simp at hi; omega)
      · intro y hy
        rw [heq] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact hqA y hy'
      · intro y hy
        rw [heq] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl rfl
        · right
          rcases hqint y hy' with rfl | hyint
          · exact mem_image.mpr ⟨x, hxEr, rfl⟩
          · exact hyint

/-- Movable members of a class `Z` relative to an accessible set `A`:
vertices in `Z` missing some other class `j ∈ A`. -/
def movable (V : Finset (Fin n)) (c : Fin n → Fin r) (A : Finset (Fin r)) (Z : Fin r) :
    Finset (Fin n) :=
  (colorClassOn V c Z).filter fun x =>
    ∃ j ∈ A, j ≠ Z ∧ ∀ y ∈ colorClassOn V c j, ¬ G.Adj x y

lemma movable_sub (V : Finset (Fin n)) (c : Fin n → Fin r) (A : Finset (Fin r)) (Z : Fin r) :
    movable G V c A Z ⊆ colorClassOn V c Z := filter_subset _ _

lemma movable_nonempty_of_valid {A : Finset (Fin r)} {S Z : Fin r} {c : Fin n → Fin r}
    {t : Tree r} (ht : Valid A S (AccessTree.edge G V c) t) (hZ : Z ∈ A.erase S) :
    (movable G V c A Z).Nonempty := by
  obtain ⟨hpA, hpedge, _⟩ := ht.2 Z hZ
  obtain ⟨w, hne, hwZ, hmiss⟩ := (AccessTree.edge_iff G V c Z (t.parent Z)).mp hpedge
  exact ⟨w, mem_filter.mpr ⟨hwZ, t.parent Z, hpA, hne.symm, hmiss⟩⟩

/-- Export `m ∈ movable G V c A Z` along tree `t` (where `Z` is a leaf, `Z ∉ internal A S t`)
to shift the vacancy from `S` into `Z`, leaving `Z.erase m` short and `L` unchanged. -/
def exportLeaf (V : Finset (Fin n)) (c : Fin n → Fin r) (A : Finset (Fin r))
    (S : Fin r) (t : Tree r) (Z : Fin r) (m : Fin n) : Option (Fin n → Fin r) :=
  match (A.sort (· ≤ ·)).find? (fun j =>
      decide (j ≠ Z ∧ ∀ y ∈ colorClassOn V c j, ¬ G.Adj m y)) with
  | none => none
  | some j =>
    let p := treePath S t (t.rank j) j
    let c1 := applyMovePath G V c p
    some (Function.update c1 m j)

lemma exportLeaf_spec {A : Finset (Fin r)} {S L Z : Fin r} {c : Fin n → Fin r}
    {t : Tree r} (hnear : Near G V c s S L)
    (ht : Valid A S (AccessTree.edge G V c) t)
    (hLnotA : L ∉ A) (hZ : Z ∈ A.erase S) (hZleaf : Z ∉ internal A S t)
    {m : Fin n} (hm : m ∈ movable G V c A Z) :
    ∃ g, exportLeaf G V c A S t Z m = some g ∧
      IsProperOn G V r g ∧
      colorClassOn V g Z = (colorClassOn V c Z).erase m ∧
      colorClassOn V g L = colorClassOn V c L ∧
      (colorClassOn V g Z).card + 1 = s ∧
      (colorClassOn V g L).card = s + 1 ∧
      ∀ k, k ≠ Z → k ≠ L → (colorClassOn V g k).card = s := by
  obtain ⟨hmZ, j0, hj0A, hj0ne, hj0miss⟩ := mem_filter.mp hm
  have hmV : m ∈ V := (mem_filter.mp hmZ).1
  have hmc : c m = Z := (mem_filter.mp hmZ).2
  have hZS : Z ≠ S := (mem_erase.mp hZ).1
  have hZL : Z ≠ L := fun e => hLnotA (e ▸ (mem_erase.mp hZ).2)
  have hfind : ∃ j, (A.sort (· ≤ ·)).find? (fun j =>
      decide (j ≠ Z ∧ ∀ y ∈ colorClassOn V c j, ¬ G.Adj m y)) = some j := by
    cases hf : (A.sort (· ≤ ·)).find? (fun j =>
        decide (j ≠ Z ∧ ∀ y ∈ colorClassOn V c j, ¬ G.Adj m y)) with
    | some j => exact ⟨j, rfl⟩
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf j0 ((mem_sort _).mpr hj0A)
      exact hnone (decide_eq_true ⟨hj0ne, hj0miss⟩)
  obtain ⟨j, hjfind⟩ := hfind
  have hjA : j ∈ A := (mem_sort _).mp (List.mem_of_find?_eq_some hjfind)
  have hjprop : j ≠ Z ∧ ∀ y ∈ colorClassOn V c j, ¬ G.Adj m y :=
    of_decide_eq_true (by simpa using List.find?_some hjfind)
  obtain ⟨hjZ, hjmiss⟩ := hjprop
  have hjL : j ≠ L := fun e => hLnotA (e ▸ hjA)
  set p := treePath S t (t.rank j) j
  obtain ⟨hpnd, ⟨hplen, hp0, hplast⟩, hpmp, hpA, hpint⟩ := treePath_spec G ht (t.rank j) j hjA le_rfl
  have hZnotp : Z ∉ p := by
    intro hmem
    rcases hpint Z hmem with h1 | h2
    · exact hjZ h1.symm
    · exact hZleaf h2
  have hLnotp : L ∉ p := fun hmem => hLnotA (hpA L hmem)
  set c1 := applyMovePath G V c p
  obtain ⟨hc1prop, hc1same, hc1chg⟩ := applyMovePath_spec G hnear.proper hpmp hplen
  have hwit_props : ∀ (q : List (Fin r)), ∀ a ∈ movePathWitnesses G V c q,
      c a.1 ∈ q ∧ a.2 ∈ q.tail := by
    intro q
    induction q with
    | nil => intro a ha; cases ha
    | cons u tl ih =>
      cases tl with
      | nil => intro a ha; cases ha
      | cons v vs =>
        intro a ha
        unfold movePathWitnesses at ha
        cases hf : findMoveWitness G V c u v with
        | none => rw [hf] at ha; cases ha
        | some w =>
          rw [hf] at ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · have hws := findMoveWitness_spec G V c u v
            rw [hf] at hws
            exact ⟨(mem_filter.mp hws.2.1).2 ▸ List.mem_cons_self, List.mem_cons_self⟩
          · obtain ⟨h1, h2⟩ := ih a ha'
            exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem v h2⟩
  have hupd_mem : ∀ (ws : List (Fin n × Fin r)) (x : Fin n),
      applyUpdates c ws x ≠ c x → ∃ a ∈ ws, a.1 = x ∧ applyUpdates c ws x = a.2 := by
    intro ws x
    induction ws with
    | nil => intro h; exact (h rfl).elim
    | cons a as ih =>
      intro hne
      unfold applyUpdates at hne ⊢
      by_cases hxa : x = a.1
      · subst x
        rw [Function.update_self]
        exact ⟨a, List.mem_cons_self, rfl, rfl⟩
      · rw [Function.update_of_ne hxa] at hne ⊢
        obtain ⟨b, hb, hb1, hb2⟩ := ih hne
        exact ⟨b, List.mem_cons_of_mem a hb, hb1, hb2⟩
  have hc1_outside : ∀ x, c x ∉ p → c1 x = c x := by
    intro x hnot
    by_contra hne
    obtain ⟨a, ha, rfl, _⟩ := hupd_mem (movePathWitnesses G V c p) x hne
    exact hnot (hwit_props p a ha).1
  have hZsame : colorClassOn V c1 Z = colorClassOn V c Z := by
    ext x
    simp only [colorClassOn, mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases hcx : c x ∈ p
    · have hcxZ : c x ≠ Z := fun e => hZnotp (e ▸ hcx)
      have hc1xZ : c1 x ≠ Z := by
        intro e
        by_cases h1 : c1 x = c x
        · exact hcxZ (h1.symm.trans e)
        · obtain ⟨a, ha, _, ha2⟩ := hupd_mem (movePathWitnesses G V c p) x h1
          have hmem : a.2 ∈ p := List.mem_of_mem_tail (hwit_props p a ha).2
          exact hZnotp ((ha2.symm.trans e) ▸ hmem)
      exact iff_of_false hc1xZ hcxZ
    · rw [hc1_outside x hcx]
  have hLsame : colorClassOn V c1 L = colorClassOn V c L := by
    ext x
    simp only [colorClassOn, mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases hcx : c x ∈ p
    · have hcxL : c x ≠ L := fun e => hLnotp (e ▸ hcx)
      have hc1xL : c1 x ≠ L := by
        intro e
        by_cases h1 : c1 x = c x
        · exact hcxL (h1.symm.trans e)
        · obtain ⟨a, ha, _, ha2⟩ := hupd_mem (movePathWitnesses G V c p) x h1
          have hmem : a.2 ∈ p := List.mem_of_mem_tail (hwit_props p a ha).2
          exact hLnotp ((ha2.symm.trans e) ▸ hmem)
      exact iff_of_false hc1xL hcxL
    · rw [hc1_outside x hcx]
  have hjsub : colorClassOn V c1 j ⊆ colorClassOn V c j := by
    intro x hx
    obtain ⟨hxV, hc1j⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxV, ?_⟩
    by_cases h1 : c1 x = c x
    · exact h1.symm.trans hc1j
    · exfalso
      obtain ⟨a, ha, _, ha2⟩ := hupd_mem (movePathWitnesses G V c p) x h1
      have hmemtail : j ∈ p.tail := (ha2.symm.trans hc1j) ▸ (hwit_props p a ha).2
      have hplen' : 1 ≤ p.length := hplen
      have hp0' : p[0]'(by omega) = j := hp0
      have hpnd' : p.Nodup := hpnd
      have hpne : p ≠ [] := by intro h; rw [h] at hplen'; simp at hplen'
      obtain ⟨u, us, hpeq⟩ := List.exists_cons_of_ne_nil hpne
      have hu : u = j := by
        have h1 : (u :: us)[0] = p[0]'(by omega) := by simp [hpeq]
        exact h1.trans hp0'
      rw [hpeq, hu] at hpnd' hmemtail
      exact (List.nodup_cons.mp hpnd').1 hmemtail
  have hc1m : c1 m = Z := by
    have : m ∈ colorClassOn V c1 Z := hZsame.symm ▸ hmZ
    exact (mem_filter.mp this).2
  set g := Function.update c1 m j
  refine ⟨g, by unfold exportLeaf; rw [hjfind], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv hadj
    unfold g
    by_cases hum : u = m
    · subst u
      have hvm : v ≠ m := (G.ne_of_adj hadj).symm
      rw [Function.update_self, Function.update_of_ne hvm]
      intro e
      exact hjmiss v (hjsub (mem_filter.mpr ⟨hv, e.symm⟩)) hadj
    · by_cases hvm : v = m
      · subst v
        rw [Function.update_of_ne hum, Function.update_self]
        intro e
        exact hjmiss u (hjsub (mem_filter.mpr ⟨hu, e⟩)) hadj.symm
      · rw [Function.update_of_ne hum, Function.update_of_ne hvm]
        exact hc1prop u hu v hv hadj
  · rw [← hZsame]
    ext x
    simp only [colorClassOn, mem_filter, mem_erase, g]
    by_cases hxm : x = m
    · subst x; simp [hjZ]
    · simp [hxm]
  · rw [← hLsame]
    ext x
    simp only [colorClassOn, mem_filter, g]
    by_cases hxm : x = m
    · subst x; simp [Function.update_self, hjL, hc1m, hZL]
    · simp [Function.update_of_ne hxm]
  · have hZeq : colorClassOn V g Z = (colorClassOn V c Z).erase m := by
      rw [← hZsame]; ext x; simp only [colorClassOn, mem_filter, mem_erase, g]
      by_cases hxm : x = m
      · subst x; simp [hjZ]
      · simp [hxm]
    rw [hZeq, card_erase_of_mem hmZ, hnear.full Z hZS hZL]
    have hZpos : 1 ≤ (colorClassOn V c Z).card := card_pos.mpr ⟨m, hmZ⟩
    have := hnear.full Z hZS hZL
    omega
  · have hLeq : colorClassOn V g L = colorClassOn V c L := by
      rw [← hLsame]; ext x; simp only [colorClassOn, mem_filter, g]
      by_cases hxm : x = m
      · subst x; simp [Function.update_self, hjL, hc1m, hZL]
      · simp [Function.update_of_ne hxm]
    rw [hLeq, hnear.long]
  · intro k hkZ hkL
    have hk_eq : colorClassOn V g k =
        if k = j then insert m (colorClassOn V c1 j) else colorClassOn V c1 k := by
      ext x
      by_cases hkj : k = j
      · subst k; rw [ite_eq_left rfl]
        simp only [colorClassOn, mem_filter, mem_insert, g]
        by_cases hxm : x = m
        · subst x; simp [hmV]
        · simp [hxm]
      · rw [ite_eq_right hkj]
        simp only [colorClassOn, mem_filter, g]
        by_cases hxm : x = m
        · subst x; simp [Function.update_self, Ne.symm hkj, hc1m, Ne.symm hkZ]
        · simp [Function.update_of_ne hxm]
    rw [hk_eq]
    have hplen' : 1 ≤ p.length := hplen
    have hp0' : p[0]'(by omega) = j := hp0
    have hplast' : p[p.length - 1]'(by omega) = S := hplast
    by_cases hp2 : 2 ≤ p.length
    · obtain ⟨_, hdec, hinc, hrest⟩ := hc1chg hp2
      change (colorClassOn V c1 (p[0]'(by omega))).card + 1 = (colorClassOn V c (p[0]'(by omega))).card at hdec
      change (colorClassOn V c1 (p[p.length - 1]'(by omega))).card = (colorClassOn V c (p[p.length - 1]'(by omega))).card + 1 at hinc
      change ∀ k', k' ≠ p[0]'(by omega) → k' ≠ p[p.length - 1]'(by omega) →
        (colorClassOn V c1 k').card = (colorClassOn V c k').card at hrest
      rw [hp0'] at hdec hrest
      rw [hplast'] at hinc hrest
      by_cases hkj : k = j
      · subst k; rw [ite_eq_left rfl]
        have hmnotj : m ∉ colorClassOn V c1 j := fun hm' => hjZ.symm (hc1m.symm.trans (mem_filter.mp hm').2)
        rw [card_insert_of_notMem hmnotj]
        have hjS : j ≠ S := by
          intro rfl
          have hlen1 : p.length = 1 := by
            unfold p treePath
            cases t.rank j <;> simp
          omega
        have := hnear.full j hjS hjL
        omega
      · rw [ite_eq_right hkj]
        by_cases hkS : k = S
        · subst k; have := hnear.short; omega
        · rw [hrest k hkj hkS]; exact hnear.full k hkS hkL
    · have hp1 : p.length = 1 := by omega
      have hjS : j = S := by
        have e : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
        rw [hp0', hplast'] at e; exact e
      have hc1_eq : c1 = c := hc1same hp1
      rw [hc1_eq]
      by_cases hkj : k = j
      · subst k; rw [ite_eq_left rfl]
        have hmnotj : m ∉ colorClassOn V c j := fun hm' => hjZ.symm (hmc.symm.trans (mem_filter.mp hm').2)
        rw [card_insert_of_notMem hmnotj, hjS]
        exact hnear.short
      · rw [ite_eq_right hkj]
        exact hnear.full k (fun e => hkj (e.trans hjS.symm)) hkL

/-! ### 2. Leaf path test and two-color balancing -/

def testLeaf (V : Finset (Fin n)) (c : Fin n → Fin r) (A : Finset (Fin r))
    (S L : Fin r) (t : Tree r) (Z : Fin r) : Option (Fin n → Fin r) :=
  ((movable G V c A Z).sort (· ≤ ·)).findSome? fun m =>
    match exportLeaf G V c A S t Z m with
    | none => none
    | some g =>
      let U := colorClassOn V g Z ∪ colorClassOn V g L
      (orientTwoColor G U s).map fun P =>
        fun x => if x ∈ P then Z else if x ∈ U then L else g x

theorem testLeaf_spec {A : Finset (Fin r)} {S L Z : Fin r} {c : Fin n → Fin r}
    {t : Tree r} (hnear : Near G V c s S L)
    (ht : Valid A S (AccessTree.edge G V c) t)
    (hLnotA : L ∉ A) (hZ : Z ∈ A.erase S) (hZleaf : Z ∉ internal A S t) :
    (∀ f, testLeaf G (s := s) V c A S L t Z = some f → IsEqualOn G V r f) ∧
    (testLeaf G (s := s) V c A S L t Z = none →
      ∀ m ∈ movable G V c A Z,
        ¬ ∃ P : Finset (Fin n), P ⊆ (colorClassOn V c Z).erase m ∪ colorClassOn V c L ∧
          P.card = s ∧ IsIndep G P ∧
          IsIndep G (((colorClassOn V c Z).erase m ∪ colorClassOn V c L) \ P)) := by
  have hZL : Z ≠ L := fun e => hLnotA (e ▸ (mem_erase.mp hZ).2)
  constructor
  · intro f hf
    unfold testLeaf at hf
    obtain ⟨m, hm_mem, hm_some⟩ := List.exists_of_findSome?_eq_some hf
    have hm : m ∈ movable G V c A Z := (mem_sort _).mp hm_mem
    obtain ⟨g, hge, hgprop, _, _, hgZ, hgL, hgrest⟩ :=
      exportLeaf_spec G hnear ht hLnotA hZ hZleaf hm
    rw [hge] at hm_some
    dsimp only at hm_some
    set U := colorClassOn V g Z ∪ colorClassOn V g L
    have hdisj : Disjoint (colorClassOn V g Z) (colorClassOn V g L) :=
      disjoint_left.mpr fun x h1 h2 => hZL ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hUcard : U.card = 2 * s := by
      rw [card_union_of_disjoint hdisj]; omega
    have hUsub : U ⊆ V := union_subset (filter_subset _ _) (filter_subset _ _)
    cases ho : orientTwoColor G U s with
    | none => rw [ho] at hm_some; cases hm_some
    | some P =>
      rw [ho, Option.map_some] at hm_some
      cases hm_some
      have hPspec := orientTwoColor_spec G U s
      rw [ho] at hPspec
      obtain ⟨hPU, hPcard, hPi, hPci⟩ := hPspec
      have hUmem : ∀ x ∈ V, x ∈ U ↔ g x = Z ∨ g x = L := fun x hxV => by
        simp [U, colorClassOn, hxV]
      refine ⟨?_, ?_⟩
      · intro u hu v hv hadj
        dsimp only
        by_cases huP : u ∈ P <;> by_cases hvP : v ∈ P
        · exact (hPi u huP v hvP hadj).elim
        · rw [ite_eq_left huP, ite_eq_right hvP]
          by_cases hvU : v ∈ U
          · rw [ite_eq_left hvU]; exact hZL
          · rw [ite_eq_right hvU]
            intro e
            exact hvU ((hUmem v hv).mpr (Or.inl e.symm))
        · rw [ite_eq_right huP, ite_eq_left hvP]
          by_cases huU : u ∈ U
          · rw [ite_eq_left huU]; exact hZL.symm
          · rw [ite_eq_right huU]
            intro e
            exact huU ((hUmem u hu).mpr (Or.inl e))
        · rw [ite_eq_right huP, ite_eq_right hvP]
          by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
          · rw [ite_eq_left huU, ite_eq_left hvU]
            exact (hPci u (mem_sdiff.mpr ⟨huU, huP⟩) v (mem_sdiff.mpr ⟨hvU, hvP⟩) hadj).elim
          · rw [ite_eq_left huU, ite_eq_right hvU]
            intro e; exact hvU ((hUmem v hv).mpr (Or.inr e.symm))
          · rw [ite_eq_right huU, ite_eq_left hvU]
            intro e; exact huU ((hUmem u hu).mpr (Or.inr e))
          · rw [ite_eq_right huU, ite_eq_right hvU]
            exact hgprop u hu v hv hadj
      · have hcard : ∀ k : Fin r, (colorClassOn V
            (fun x => if x ∈ P then Z else if x ∈ U then L else g x) k).card = s := by
          intro k
          by_cases hkZ : k = Z
          · subst k
            have heq : colorClassOn V (fun x => if x ∈ P then Z else if x ∈ U then L else g x) Z = P := by
              ext x
              simp only [colorClassOn, mem_filter]
              by_cases hxP : x ∈ P
              · simp [hxP, hUsub (hPU hxP)]
              · simp only [hxP, ↓reduceIte]
                by_cases hxU : x ∈ U
                · simp [hxU, hZL.symm]
                · simp only [hxU, ↓reduceIte]
                  exact iff_of_false (fun ⟨hxV, hgx⟩ => hxU ((hUmem x hxV).mpr (Or.inl hgx))) (by simp)
            rw [heq, hPcard]
          · by_cases hkL : k = L
            · subst k
              have heq : colorClassOn V (fun x => if x ∈ P then Z else if x ∈ U then L else g x) L = U \ P := by
                ext x
                simp only [colorClassOn, mem_filter, mem_sdiff]
                by_cases hxP : x ∈ P
                · simp [hxP, hZL]
                · simp only [hxP, ↓reduceIte]
                  by_cases hxU : x ∈ U
                  · simp [hxU, hUsub hxU]
                  · simp only [hxU, ↓reduceIte]
                    exact iff_of_false (fun ⟨hxV, hgx⟩ => hxU ((hUmem x hxV).mpr (Or.inr hgx)))
                      (fun h => h.1)
              rw [heq, card_sdiff_of_subset hPU, hUcard, hPcard]
              omega
            · have heq : colorClassOn V (fun x => if x ∈ P then Z else if x ∈ U then L else g x) k =
                  colorClassOn V g k := by
                ext x
                simp only [colorClassOn, mem_filter]
                by_cases hxP : x ∈ P
                · simp [hxP, Ne.symm hkZ]
                  intro hxV hgx
                  have hxU := hPU hxP
                  rcases (hUmem x hxV).mp hxU with h | h <;> simp [h] at hgx <;> omega
                · simp only [hxP, ↓reduceIte]
                  by_cases hxU : x ∈ U
                  · simp [hxU, Ne.symm hkL]
                    intro hxV hgx
                    rcases (hUmem x hxV).mp hxU with h | h
                    · exact hkZ (hgx.symm.trans h)
                    · exact hkL (hgx.symm.trans h)
                  · simp [hxU]
              rw [heq, hgrest k hkZ hkL]
        intro i j
        rw [hcard i, hcard j]
  · intro hnone m hm
    unfold testLeaf at hnone
    have hnone_m := List.findSome?_eq_none_iff.mp hnone m ((mem_sort _).mpr hm)
    obtain ⟨g, hge, _, hgZeq, hgLeq, _, _, _⟩ :=
      exportLeaf_spec G hnear ht hLnotA hZ hZleaf hm
    rw [hge] at hnone_m
    dsimp only at hnone_m
    rw [hgZeq, hgLeq] at hnone_m
    have hspec := orientTwoColor_spec G ((colorClassOn V c Z).erase m ∪ colorClassOn V c L) s
    cases ho : orientTwoColor G ((colorClassOn V c Z).erase m ∪ colorClassOn V c L) s with
    | some P => rw [ho] at hnone_m; simp at hnone_m
    | none => rw [ho] at hspec; exact hspec

/-! ### 3. Path-tree adjustment: guaranteeing at least two leaves when `a ≥ 3` -/

/-- Concrete adjustment: if `(others I X).card < 2`, shift the witness of the unique child `U`
of `S` in `t` into `S`, returning either an equal coloring or a near coloring `(c', S')` with
a valid tree `t'` having `(internal A S' t').card + 2 ≤ A.card`. -/
def adjustTree (V : Finset (Fin n)) (c : Fin n → Fin r) (S L : Fin r) :
    Option (Fin n → Fin r) × (Fin n → Fin r) × Fin r × Tree r :=
  let A := accessibleClasses G V r c S
  let term := AccessTree.terminal G V c S
  let t := term.1
  let I := internal A S t
  if (others I term.2.1).card < 2 then
    match ((A.erase S).sort (· ≤ ·)).find? (fun u => decide (t.parent u = S)) with
    | none => (none, c, S, t)
    | some u =>
      match findMoveWitness G V c u S with
      | none => (none, c, S, t)
      | some w =>
        let c' := Function.update c w S
        match shift G V c' u L with
        | some g => (some g, c', u, t)
        | none =>
          let t' : Tree r :=
            ⟨fun x => if x = S then u else t.parent x,
             fun x => if x = u then 0 else if x = S then 1 else t.rank x⟩
          (none, c', u, t')
  else (none, c, S, t)

set_option maxHeartbeats 1200000 in
theorem adjustTree_spec {c : Fin n → Fin r} {S L : Fin r}
    (hr : 4 ≤ r) (hnear : Near G V c s S L)
    (hlong : FixedPhase.colors G V c S = {L}) :
    let res := adjustTree G V c S L
    (∀ g, res.1 = some g → IsEqualOn G V r g) ∧
    (res.1 = none →
      let c' := res.2.1
      let S' := res.2.2.1
      let t' := res.2.2.2
      let A := univ.erase L
      Near G V c' s S' L ∧
      accessibleClasses G V r c' S' = A ∧
      Valid A S' (AccessTree.edge G V c') t' ∧
      (internal A S' t').card + 2 ≤ A.card) := by
  set A := accessibleClasses G V r c S
  have hAeq : A = univ.erase L := by
    ext x
    simp only [mem_erase, mem_univ, and_true]
    have h1 : x ∈ FixedPhase.colors G V c S ↔ x = L := by rw [hlong, mem_singleton]
    simp only [FixedPhase.colors, mem_sdiff, mem_univ, true_and] at h1
    tauto
  have hAcard : A.card = r - 1 := by
    rw [hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin]
  have ha3 : 3 ≤ A.card := by omega
  have ha2 : 2 ≤ A.card := by omega
  set term := AccessTree.terminal G V c S
  set t := term.1
  set X := term.2.1
  set I := internal A S t
  obtain ⟨ht, hX, hXleaf, hP, huniq, _⟩ := AccessTree.terminal_spec G V c S ha2
  have hLnotA : L ∉ A := by rw [hAeq]; exact notMem_erase L univ
  have hIsub : I ⊆ A := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact (ht.2 z hz).1
  unfold adjustTree
  dsimp only
  change (∀ g, (if (others I X).card < 2 then _ else (none, c, S, t)).1 = some g → IsEqualOn G V r g) ∧ _
  by_cases hlt : (others I X).card < 2
  · rw [ite_eq_left hlt]
    -- Show S ∈ I, so there exists u ∈ A.erase S with t.parent u = S
    have hSI : S ∈ I := HelperChoice.root_mem ht ha2
    obtain ⟨u0, hu0, hu0p⟩ := mem_image.mp hSI
    have hfind : ∃ u, ((A.erase S).sort (· ≤ ·)).find? (fun u => decide (t.parent u = S)) = some u := by
      cases hf : ((A.erase S).sort (· ≤ ·)).find? (fun u => decide (t.parent u = S)) with
      | some u => exact ⟨u, rfl⟩
      | none =>
        exfalso
        have := List.find?_eq_none.mp hf u0 ((mem_sort _).mpr hu0)
        simp [hu0p] at this
    obtain ⟨u, hufind⟩ := hfind
    rw [hufind]
    dsimp only
    have huEr : u ∈ A.erase S := (mem_sort _).mp (List.mem_of_find?_eq_some hufind)
    have hup : t.parent u = S := of_decide_eq_true (by simpa using List.find?_some hufind)
    have huS : u ≠ S := (mem_erase.mp huEr).1
    have huA : u ∈ A := (mem_erase.mp huEr).2
    have huL : u ≠ L := fun e => hLnotA (e ▸ huA)
    have huEdge : AccessTree.edge G V c u S := hup ▸ (ht.2 u huEr).2.1
    cases hfw : findMoveWitness G V c u S with
    | none =>
      exfalso
      unfold AccessTree.edge at huEdge
      rw [hfw] at huEdge
      simp at huEdge
    | some w =>
      dsimp only
      have hwSpec := findMoveWitness_spec G V c u S
      rw [hfw] at hwSpec
      obtain ⟨_, hwu, hwmiss⟩ := hwSpec
      have hwV : w ∈ V := (mem_filter.mp hwu).1
      have hwc : c w = u := (mem_filter.mp hwu).2
      set c' := Function.update c w S
      have hnear' : Near G V c' s u L := by
        refine ⟨?_, huL, ?_, ?_, ?_⟩
        · intro x hx y hy hadj
          unfold c'
          by_cases hxw : x = w
          · subst x
            have hyw : y ≠ w := (G.ne_of_adj hadj).symm
            rw [Function.update_self, Function.update_of_ne hyw]
            intro e
            exact hwmiss y (mem_filter.mpr ⟨hy, e.symm⟩) hadj
          · by_cases hyw : y = w
            · subst y
              rw [Function.update_of_ne hxw, Function.update_self]
              intro e
              exact hwmiss x (mem_filter.mpr ⟨hx, e⟩) hadj.symm
            · rw [Function.update_of_ne hxw, Function.update_of_ne hyw]
              exact hnear.proper x hx y hy hadj
        · have huEq : colorClassOn V c' u = (colorClassOn V c u).erase w := by
            ext x; simp only [colorClassOn, mem_filter, mem_erase, c']
            by_cases hxw : x = w
            · subst x; simp [huS.symm]
            · simp [hxw]
          rw [huEq, card_erase_of_mem hwu, hnear.full u huS huL]
          have : 1 ≤ (colorClassOn V c u).card := card_pos.mpr ⟨w, hwu⟩
          have := hnear.full u huS huL
          omega
        · have hLeq : colorClassOn V c' L = colorClassOn V c L := by
            ext x; simp only [colorClassOn, mem_filter, c']
            by_cases hxw : x = w
            · subst x; simp [Function.update_self, hnear.ne, hwc, huL]
            · simp [Function.update_of_ne hxw]
          rw [hLeq, hnear.long]
        · intro j hju hjL
          by_cases hjS : j = S
          · subst j
            have hSeq : colorClassOn V c' S = insert w (colorClassOn V c S) := by
              ext x; simp only [colorClassOn, mem_filter, mem_insert, c']
              by_cases hxw : x = w
              · subst x; simp [Function.update_self, hwV]
              · simp [hxw]
            have hwnotS : w ∉ colorClassOn V c S := fun h => huS (hwc.symm.trans (mem_filter.mp h).2)
            rw [hSeq, card_insert_of_notMem hwnotS, hnear.short]
          · have hjeq : colorClassOn V c' j = colorClassOn V c j := by
              ext x; simp only [colorClassOn, mem_filter, c']
              by_cases hxw : x = w
              · subst x; simp [Function.update_self, Ne.symm hjS, hwc, Ne.symm hju]
              · simp [Function.update_of_ne hxw]
            rw [hjeq, hnear.full j hjS hjL]
      cases hsh : shift G V c' u L with
      | some g =>
        refine ⟨fun g' hg' => ?_, (fun h => by cases h)⟩
        cases hg'
        exact (shift_spec G hnear').2 g hsh
      | none =>
        refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
        dsimp only
        -- Show I.card = A.card - 1, so t.parent is injective on A.erase S, hence u is unique child of S
        have hXnotI : X ∉ I := hXleaf
        have hIins : insert X I ⊆ A := insert_subset (mem_erase.mp hX).2 hIsub
        have hothers : (others I X).card = r - (I.card + 1) := by
          rw [others, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_insert_of_notMem hXnotI]
        have hIcard : I.card = A.card - 1 := by
          have hle : I.card + 1 ≤ A.card := by
            have := card_le_card hIins
            rwa [card_insert_of_notMem hXnotI] at this
          omega
        have hinj : Set.InjOn t.parent (↑(A.erase S) : Set (Fin r)) := by
          have hcardeq : ((A.erase S).image t.parent).card = (A.erase S).card := by
            change I.card = (A.erase S).card
            rw [card_erase_of_mem ht.1, hIcard]
          exact Finset.injOn_of_card_image_eq hcardeq
        -- Show t' is valid on A rooted at u
        let t' : Tree r :=
          ⟨fun x => if x = S then u else t.parent x,
           fun x => if x = u then 0 else if x = S then 1 else t.rank x⟩
        have hSu_arc : HasMoveArc G V c' S u := by
          refine ⟨w, huS.symm, ?_, ?_⟩
          · exact mem_filter.mpr ⟨hwV, Function.update_self w S c⟩
          · intro y hy hadj
            obtain ⟨hyV, hyu⟩ := mem_filter.mp hy
            have hyw : y ≠ w := (G.ne_of_adj hadj).symm
            unfold c' at hyu; rw [Function.update_of_ne hyw] at hyu
            exact hnear.proper w hwV y hyV hadj (hwc.trans hyu.symm)
        have ht'_valid : Valid A u (AccessTree.edge G V c') t' := by
          refine ⟨huA, fun z hz => ?_⟩
          obtain ⟨hzu, hzA⟩ := mem_erase.mp hz
          by_cases hzS : z = S
          · subst z
            refine ⟨by simp only [t', ↓reduceIte]; exact huA, ?_, ?_⟩
            · simp only [t', ↓reduceIte]
              exact (AccessTree.edge_iff G V c' S u).mpr hSu_arc
            · simp [t', huS.symm]
          · have hzErS : z ∈ A.erase S := mem_erase.mpr ⟨hzS, hzA⟩
            obtain ⟨hzpA, hzpedge, hzprk⟩ := ht.2 z hzErS
            have hzpneS : t.parent z ≠ S := fun e => hzu (hinj hzErS huEr (e.trans hup.symm))
            have hparent_eq : t'.parent z = t.parent z := by simp [t', hzS]
            have hrank_z : t'.rank z = t.rank z := by simp [t', hzu, hzS]
            have hrank_lt : t'.rank (t.parent z) < t.rank z := by
              by_cases hzpu : t.parent z = u
              · rw [hzpu]; simp only [t', ↓reduceIte]
                have hSu_lt : t.rank S < t.rank u := hup ▸ (ht.2 u huEr).2.2
                have hzprk' : t.rank (t.parent z) < t.rank z := hzprk
                rw [hzpu] at hzprk'
                omega
              · simp only [t', ite_eq_right hzpu, ite_eq_right hzpneS]
                exact hzprk
            refine ⟨by rw [hparent_eq]; exact hzpA, ?_, by rw [hparent_eq, hrank_z]; exact hrank_lt⟩
            rw [hparent_eq]
            apply (AccessTree.edge_iff G V c' z (t.parent z)).mpr
            obtain ⟨v, hne, hvz, hvmiss⟩ := (AccessTree.edge_iff G V c z (t.parent z)).mp hzpedge
            have hvV : v ∈ V := (mem_filter.mp hvz).1
            have hvc : c v = z := (mem_filter.mp hvz).2
            have hvw : v ≠ w := fun e => hzu (hvc.symm.trans (e ▸ hwc))
            refine ⟨v, hne, mem_filter.mpr ⟨hvV, by unfold c'; rw [Function.update_of_ne hvw]; exact hvc⟩, ?_⟩
            intro y hy hadj
            obtain ⟨hyV, hyc'⟩ := mem_filter.mp hy
            unfold c' at hyc'
            by_cases hyw : y = w
            · subst y
              rw [Function.update_self] at hyc'
              exact hzpneS hyc'.symm
            · rw [Function.update_of_ne hyw] at hyc'
              exact hvmiss y (mem_filter.mpr ⟨hyV, hyc'⟩) hadj
        -- Every z ∈ A reaches u in c', and L ∉ accessibleClasses c' u (since shift = none)
        have hreach_u : ∀ z ∈ A, z ∈ accessibleClasses G V r c' u := by
          intro z hz
          obtain ⟨_, ⟨hplen, hp0, hplast⟩, hpmp, _, _⟩ :=
            treePath_spec G ht'_valid (t'.rank z) z hz le_rfl
          have hspec := accessibleClasses_spec G V r c' u
          set q := treePath u t' (t'.rank z) z
          have hq : ∀ (i : ℕ) (hi : i < q.length), q[q.length - 1 - i]'(by omega) ∈ accessibleClasses G V r c' u := by
            intro i
            induction i with
            | zero =>
              intro _
              have : q[q.length - 1 - 0]'(by omega) = u := by simpa using hplast
              rw [this]; exact hspec.1
            | succ i ihi =>
              intro hi
              have hnext := ihi (by omega)
              have harc := hpmp.2 (q.length - 1 - (i + 1)) (by omega)
              have hidx : q.length - 1 - (i + 1) + 1 = q.length - 1 - i := by omega
              by_contra hnot
              obtain ⟨x, _, hxm, hmiss⟩ := harc
              obtain ⟨y, hy, hadj⟩ := hspec.2.1 _ hnot _ hnext x hxm
              exact hmiss y (by simpa [hidx] using hy) hadj
          have h0 := hq (q.length - 1) (by omega)
          have hidx0 : q.length - 1 - (q.length - 1) = 0 := by omega
          have hp0' : q[0]'(by omega) = z := hp0
          simpa [hidx0, hp0'] using h0
        have hLnot_acc : L ∉ accessibleClasses G V r c' u := (shift_spec G hnear').1.mp hsh
        have hacc' : accessibleClasses G V r c' u = A := by
          ext z
          constructor
          · intro hz
            rw [hAeq]
            exact mem_erase.mpr ⟨fun e => hLnot_acc (e ▸ hz), mem_univ z⟩
          · exact hreach_u z
        have hSnotI' : S ∉ internal A u t' := by
          intro hmem
          obtain ⟨z, hz, hzp⟩ := mem_image.mp hmem
          obtain ⟨hzu, hzA⟩ := mem_erase.mp hz
          by_cases hzS : z = S
          · subst z; simp only [t', ↓reduceIte] at hzp; exact huS hzp
          · simp only [t', ite_eq_right hzS] at hzp
            exact hzu (hinj (mem_erase.mpr ⟨hzS, hzA⟩) huEr (hzp.trans hup.symm))
        have hXnotI' : X ∉ internal A u t' := by
          intro hmem
          obtain ⟨z, hz, hzp⟩ := mem_image.mp hmem
          obtain ⟨hzu, hzA⟩ := mem_erase.mp hz
          by_cases hzS : z = S
          · subst z
            simp only [t', ↓reduceIte] at hzp
            have hXneU : u ≠ X := by
              intro heq
              have hne : ((A.erase S).erase u).Nonempty := by
                apply card_pos.mp
                rw [card_erase_of_mem huEr, card_erase_of_mem ht.1]
                have hA3 : 3 ≤ A.card := ha3
                change 0 < A.card - 1 - 1
                omega
              obtain ⟨y, hy, hymin⟩ := exists_min_image ((A.erase S).erase u) t.rank hne
              obtain ⟨hyu, hyEr⟩ := mem_erase.mp hy
              obtain ⟨hypA, _, hyprk⟩ := ht.2 y hyEr
              have hypneS : t.parent y ≠ S := fun e => hyu (hinj hyEr huEr (e.trans hup.symm))
              have hypneu : t.parent y ≠ u := fun e => hXleaf (mem_image.mpr ⟨y, hyEr, e.trans heq⟩)
              have hypmem : t.parent y ∈ (A.erase S).erase u :=
                mem_erase.mpr ⟨hypneu, mem_erase.mpr ⟨hypneS, hypA⟩⟩
              exact Nat.not_lt.mpr (hymin _ hypmem) hyprk
            exact hXneU hzp
          · simp only [t', ite_eq_right hzS] at hzp
            exact hXleaf (mem_image.mpr ⟨z, mem_erase.mpr ⟨hzS, hzA⟩, hzp⟩)
        have hI'sub : internal A u t' ⊆ (A.erase S).erase X := by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
          have hyA : t'.parent z ∈ A := (ht'_valid.2 z hz).1
          exact mem_erase.mpr ⟨fun e => hXnotI' (e ▸ hy), mem_erase.mpr ⟨fun e => hSnotI' (e ▸ hy), hyA⟩⟩
        have hI'le : (internal A u t').card + 2 ≤ A.card := by
          have h1 : (internal A u t').card ≤ ((A.erase S).erase X).card := card_le_card hI'sub
          rw [card_erase_of_mem hX, card_erase_of_mem ht.1] at h1
          have hA3 : 3 ≤ A.card := ha3
          change (internal A u t').card ≤ A.card - 1 - 1 at h1
          omega
        refine ⟨hnear', hAeq ▸ hacc', hAeq ▸ ht'_valid, hAeq ▸ hI'le⟩
  · rw [ite_eq_right hlt]
    refine ⟨fun _ h => by simp at h, fun _ => ?_⟩
    dsimp only
    have hIins : insert X I ⊆ A := insert_subset (mem_erase.mp hX).2 hIsub
    have hothers : (others I X).card = r - (I.card + 1) := by
      rw [others, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem hXleaf]
    refine ⟨hnear, hAeq, hAeq ▸ ht, ?_⟩
    rw [← hAeq]
    have : I.card = (internal A S t).card := rfl
    omega

/-! ### 4. Path-test all leaves and balanced helper-path switching -/

/-- Test every leaf `Z ∈ A \ I` with `testLeaf`. -/
def testAllLeaves (V : Finset (Fin n)) (c : Fin n → Fin r) (A : Finset (Fin r))
    (S L : Fin r) (t : Tree r) : Option (Fin n → Fin r) :=
  ((A \ internal A S t).sort (· ≤ ·)).findSome? fun Z =>
    testLeaf G (s := s) V c A S L t Z

theorem testAllLeaves_spec {A : Finset (Fin r)} {S L : Fin r} {c : Fin n → Fin r}
    {t : Tree r} (hnear : Near G V c s S L)
    (ht : Valid A S (AccessTree.edge G V c) t) (ha : 2 ≤ A.card) (hLnotA : L ∉ A) :
    (∀ f, testAllLeaves G (s := s) V c A S L t = some f → IsEqualOn G V r f) ∧
    (testAllLeaves G (s := s) V c A S L t = none →
      ∀ Z ∈ A \ internal A S t,
        ∀ m ∈ movable G V c A Z,
          ¬ ∃ P : Finset (Fin n), P ⊆ (colorClassOn V c Z).erase m ∪ colorClassOn V c L ∧
            P.card = s ∧ IsIndep G P ∧
            IsIndep G (((colorClassOn V c Z).erase m ∪ colorClassOn V c L) \ P)) := by
  have hSI : S ∈ internal A S t := HelperChoice.root_mem ht ha
  constructor
  · intro f hf
    unfold testAllLeaves at hf
    obtain ⟨Z, hZmem, hZsome⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨hZA, hZnotI⟩ := mem_sdiff.mp ((mem_sort _).mp hZmem)
    have hZEr : Z ∈ A.erase S := mem_erase.mpr ⟨fun e => hZnotI (e ▸ hSI), hZA⟩
    exact (testLeaf_spec G hnear ht hLnotA hZEr hZnotI).1 f hZsome
  · intro hnone Z hZ
    unfold testAllLeaves at hnone
    have hZnone := List.findSome?_eq_none_iff.mp hnone Z ((mem_sort _).mpr hZ)
    obtain ⟨hZA, hZnotI⟩ := mem_sdiff.mp hZ
    have hZEr : Z ∈ A.erase S := mem_erase.mpr ⟨fun e => hZnotI (e ▸ hSI), hZA⟩
    exact (testLeaf_spec G hnear ht hLnotA hZEr hZnotI).2 hZnone

/-- Every `L`-vertex meets every accessible class, hence meets any given accessible class `Z`
at least once and at most twice when `Δ ≤ r` and `A = univ.erase L`. -/
lemma long_deg_in_leaf {A : Finset (Fin r)} {S L Z : Fin r} {c : Fin n → Fin r}
    (_hnear : Near G V c s S L) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hAeq : A = univ.erase L) (hZ : Z ∈ A)
    (hmeet : ∀ x ∈ colorClassOn V c L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c k, G.Adj x y)
    {y : Fin n} (hy : y ∈ colorClassOn V c L) :
    1 ≤ degIn G (colorClassOn V c Z) y ∧ degIn G (colorClassOn V c Z) y ≤ 2 := by
  have hyV : y ∈ V := (mem_filter.mp hy).1
  obtain ⟨z0, hz0, hyz0⟩ := hmeet y hy Z hZ
  refine ⟨card_pos.mpr ⟨z0, (mem_nbrsIn G).mpr ⟨hz0, hyz0⟩⟩, ?_⟩
  have hsub : A.erase Z ⊆ (nbrsIn G (V \ colorClassOn V c Z) y).image c := by
    intro k hk
    obtain ⟨hkZ, hkA⟩ := mem_erase.mp hk
    obtain ⟨w, hw, hyw⟩ := hmeet y hy k hkA
    obtain ⟨hwV, hwc⟩ := mem_filter.mp hw
    have hwnotZ : w ∉ colorClassOn V c Z := fun h => hkZ (hwc.symm.trans (mem_filter.mp h).2)
    exact mem_image.mpr ⟨w, (mem_nbrsIn G).mpr ⟨mem_sdiff.mpr ⟨hwV, hwnotZ⟩, hyw⟩, hwc⟩
  have h1 : (A.erase Z).card ≤ degIn G (V \ colorClassOn V c Z) y :=
    (card_le_card hsub).trans card_image_le
  have h2 := degIn_sdiff G (show colorClassOn V c Z ⊆ V from filter_subset _ V) y
  have h3 := hd y hyV
  have hAc : (A.erase Z).card = r - 2 := by
    rw [card_erase_of_mem hZ, hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin]
    omega
  have hApos : 2 ≤ r := by
    have : 1 ≤ A.card := card_pos.mpr ⟨Z, hZ⟩
    rw [hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin] at this
    omega
  omega

/-- Every immovable vertex `x ∈ Z \ movable G V c A Z` sees all `r - 2` other accessible classes,
so it has `degIn G (colorClassOn V c L) x ≤ 2` when `Δ ≤ r`. -/
lemma immov_deg_in_long {A : Finset (Fin r)} {L Z : Fin r} {c : Fin n → Fin r}
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hAeq : A = univ.erase L) (hZ : Z ∈ A)
    {x : Fin n} (hx : x ∈ colorClassOn V c Z \ movable G V c A Z) :
    degIn G (colorClassOn V c L) x ≤ 2 := by
  obtain ⟨hxZ, hximmov⟩ := mem_sdiff.mp hx
  have hxV : x ∈ V := (mem_filter.mp hxZ).1
  have hZL : Z ≠ L := by rw [hAeq] at hZ; exact (mem_erase.mp hZ).1
  have hsub : A.erase Z ⊆ (nbrsIn G (V \ colorClassOn V c L) x).image c := by
    intro k hk
    obtain ⟨hkZ, hkA⟩ := mem_erase.mp hk
    have hkL : k ≠ L := by rw [hAeq] at hkA; exact (mem_erase.mp hkA).1
    have hex : ∃ w ∈ colorClassOn V c k, G.Adj x w := by
      by_contra hno
      push Not at hno
      exact hximmov (mem_filter.mpr ⟨hxZ, k, hkA, hkZ, hno⟩)
    obtain ⟨w, hw, hxw⟩ := hex
    obtain ⟨hwV, hwc⟩ := mem_filter.mp hw
    have hwnotL : w ∉ colorClassOn V c L := fun h => hkL (hwc.symm.trans (mem_filter.mp h).2)
    exact mem_image.mpr ⟨w, (mem_nbrsIn G).mpr ⟨mem_sdiff.mpr ⟨hwV, hwnotL⟩, hxw⟩, hwc⟩
  have h1 : (A.erase Z).card ≤ degIn G (V \ colorClassOn V c L) x :=
    (card_le_card hsub).trans card_image_le
  have h2 := degIn_sdiff G (show colorClassOn V c L ⊆ V from filter_subset _ V) x
  have h3 := hd x hxV
  have hAc : (A.erase Z).card = r - 2 := by
    rw [card_erase_of_mem hZ, hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin]
    omega
  have hApos : 2 ≤ r := by
    have : 1 ≤ A.card := card_pos.mpr ⟨Z, hZ⟩
    rw [hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin] at this
    omega
  omega

/-- If a vertex `v ∈ L` has `degIn G Z1 v = 2`, then it has `degIn G Z2 v = 1` for every
other accessible class `Z2 ∈ A.erase Z1`. -/
lemma double_deg_other {A : Finset (Fin r)} {L Z1 Z2 : Fin r} {c : Fin n → Fin r}
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hAeq : A = univ.erase L)
    (hZ1 : Z1 ∈ A) (hZ2 : Z2 ∈ A) (hne : Z1 ≠ Z2)
    (hmeet : ∀ x ∈ colorClassOn V c L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c k, G.Adj x y)
    {v : Fin n} (hv : v ∈ colorClassOn V c L) (hd2 : degIn G (colorClassOn V c Z1) v = 2) :
    degIn G (colorClassOn V c Z2) v = 1 := by
  have hvV : v ∈ V := (mem_filter.mp hv).1
  obtain ⟨w0, hw0, hvw0⟩ := hmeet v hv Z2 hZ2
  have hge1 : 1 ≤ degIn G (colorClassOn V c Z2) v :=
    card_pos.mpr ⟨w0, (mem_nbrsIn G).mpr ⟨hw0, hvw0⟩⟩
  have hdisj : Disjoint (colorClassOn V c Z1) (colorClassOn V c Z2) :=
    disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  set U := colorClassOn V c Z1 ∪ colorClassOn V c Z2
  have hUsub : U ⊆ V := union_subset (filter_subset _ _) (filter_subset _ _)
  have hsub : (A.erase Z1).erase Z2 ⊆ (nbrsIn G (V \ U) v).image c := by
    intro k hk
    obtain ⟨hk2, hk1⟩ := mem_erase.mp hk
    obtain ⟨hk1', hkA⟩ := mem_erase.mp hk1
    obtain ⟨w, hw, hvw⟩ := hmeet v hv k hkA
    obtain ⟨hwV, hwc⟩ := mem_filter.mp hw
    have hwnotU : w ∉ U := by
      intro hmem
      rcases mem_union.mp hmem with h | h
      · exact hk1' (hwc.symm.trans (mem_filter.mp h).2)
      · exact hk2 (hwc.symm.trans (mem_filter.mp h).2)
    exact mem_image.mpr ⟨w, (mem_nbrsIn G).mpr ⟨mem_sdiff.mpr ⟨hwV, hwnotU⟩, hvw⟩, hwc⟩
  have h1 : ((A.erase Z1).erase Z2).card ≤ degIn G (V \ U) v :=
    (card_le_card hsub).trans card_image_le
  have h2 := degIn_sdiff G hUsub v
  have h3 := hd v hvV
  have hUdeg : degIn G U v = degIn G (colorClassOn V c Z1) v + degIn G (colorClassOn V c Z2) v := by
    unfold degIn nbrsIn U
    rw [filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisj)]
  have hZ2Er : Z2 ∈ A.erase Z1 := mem_erase.mpr ⟨hne.symm, hZ2⟩
  have hcard : ((A.erase Z1).erase Z2).card = r - 3 := by
    rw [card_erase_of_mem hZ2Er, card_erase_of_mem hZ1, hAeq,
      card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin]
    omega
  have hr3 : 3 ≤ r := by
    have h2' : 2 ≤ A.card := by
      have : ({Z1, Z2} : Finset (Fin r)) ⊆ A := insert_subset hZ1 (singleton_subset_iff.mpr hZ2)
      have hc := card_le_card this
      rw [card_pair hne] at hc; exact hc
    rw [hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin] at h2'
    omega
  omega

/-- Surplus component observation: if `testLeaf` failed on `X`, then the doubles
`D = {y ∈ L | degIn G X y = 2}` cannot be fully matched into `X`, so `M.used.card < D.card`. -/
theorem surplus_deficiency {A : Finset (Fin r)} {S L X : Fin r} {c : Fin n → Fin r}
    {t : Tree r} (hnear : Near G V c s S L) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (ht : Valid A S (AccessTree.edge G V c) t) (hAeq : A = univ.erase L)
    (hX : X ∈ A.erase S) (hXleaf : X ∉ internal A S t)
    (hmeet : ∀ x ∈ colorClassOn V c L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c k, G.Adj x y)
    (hfail : testLeaf G (s := s) V c A S L t X = none)
    {M : Matching n} (hM : Legal G ((colorClassOn V c L).filter fun y => degIn G (colorClassOn V c X) y = 2)
      (colorClassOn V c X) M) :
    M.used.card < ((colorClassOn V c L).filter fun y => degIn G (colorClassOn V c X) y = 2).card := by
  set TX := colorClassOn V c X
  set TL := colorClassOn V c L
  set D := TL.filter fun y => degIn G TX y = 2
  have hXA : X ∈ A := (mem_erase.mp hX).2
  have hXS : X ≠ S := (mem_erase.mp hX).1
  have hXL : X ≠ L := by rw [hAeq] at hXA; exact (mem_erase.mp hXA).1
  have hLnotA : L ∉ A := by rw [hAeq]; exact notMem_erase L univ
  have hdisj : Disjoint TX TL :=
    disjoint_left.mpr fun x h1 h2 => hXL ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hTi : IsIndep G TX := fun u hu v hv hadj =>
    hnear.proper u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 hadj
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have hLi : IsIndep G TL := fun u hu v hv hadj =>
    hnear.proper u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 hadj
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have hTXc : TX.card = s := hnear.full X hXS hXL
  have hTLc : TL.card = s + 1 := hnear.long
  have hLdeg : ∀ y ∈ TL, 1 ≤ degIn G TX y ∧ degIn G TX y ≤ 2 :=
    fun y hy => long_deg_in_leaf G hnear hd hAeq hXA hmeet hy
  have hNoBal := (testLeaf_spec G hnear ht hLnotA hX hXleaf).2 hfail
  -- Some connected component C of TX ∪ TL has (C ∩ TL).card > (C ∩ TX).card
  obtain ⟨hprops, hpw, hcov⟩ := componentsOf_spec G (TX ∪ TL)
  have hsumL : ((componentsOf G (TX ∪ TL)).map fun C => (C ∩ TL).card).sum = TL.card := by
    have hgen : ∀ (cs : List (Finset (Fin n))), cs.Pairwise Disjoint →
        (cs.map fun C => (C ∩ TL).card).sum = (cs.foldr (· ∪ ·) ∅ ∩ TL).card := by
      intro cs hpw'
      induction cs with
      | nil => simp
      | cons C tl ih =>
        obtain ⟨hdC, hpw''⟩ := List.pairwise_cons.mp hpw'
        simp only [List.map_cons, List.sum_cons, List.foldr_cons, union_inter_distrib_right]
        rw [ih hpw'', card_union_of_disjoint]
        apply Finset.disjoint_left.mpr
        intro x hx1 hx2
        have hxC := (mem_inter.mp hx1).1
        have hxFold := (mem_inter.mp hx2).1
        have hmem_fold : ∀ (ls : List (Finset (Fin n))), x ∈ ls.foldr (· ∪ ·) ∅ → ∃ K ∈ ls, x ∈ K := by
          intro ls; induction ls with
          | nil => intro h; cases h
          | cons K ks ihk =>
            intro h; rcases mem_union.mp h with h1 | h2
            · exact ⟨K, List.mem_cons_self, h1⟩
            · obtain ⟨K', hK', hxK'⟩ := ihk h2; exact ⟨K', List.mem_cons_of_mem _ hK', hxK'⟩
        obtain ⟨K, hK, hxK⟩ := hmem_fold tl hxFold
        exact Finset.disjoint_left.mp (hdC K hK) hxC hxK
    rw [hgen _ hpw, hcov, inter_eq_right.mpr subset_union_right]
  have hsumX : ((componentsOf G (TX ∪ TL)).map fun C => (C ∩ TX).card).sum = TX.card := by
    have hgen : ∀ (cs : List (Finset (Fin n))), cs.Pairwise Disjoint →
        (cs.map fun C => (C ∩ TX).card).sum = (cs.foldr (· ∪ ·) ∅ ∩ TX).card := by
      intro cs hpw'
      induction cs with
      | nil => simp
      | cons C tl ih =>
        obtain ⟨hdC, hpw''⟩ := List.pairwise_cons.mp hpw'
        simp only [List.map_cons, List.sum_cons, List.foldr_cons, union_inter_distrib_right]
        rw [ih hpw'', card_union_of_disjoint]
        apply Finset.disjoint_left.mpr
        intro x hx1 hx2
        have hxC := (mem_inter.mp hx1).1
        have hxFold := (mem_inter.mp hx2).1
        have hmem_fold : ∀ (ls : List (Finset (Fin n))), x ∈ ls.foldr (· ∪ ·) ∅ → ∃ K ∈ ls, x ∈ K := by
          intro ls; induction ls with
          | nil => intro h; cases h
          | cons K ks ihk =>
            intro h; rcases mem_union.mp h with h1 | h2
            · exact ⟨K, List.mem_cons_self, h1⟩
            · obtain ⟨K', hK', hxK'⟩ := ihk h2; exact ⟨K', List.mem_cons_of_mem _ hK', hxK'⟩
        obtain ⟨K, hK, hxK⟩ := hmem_fold tl hxFold
        exact Finset.disjoint_left.mp (hdC K hK) hxC hxK
    rw [hgen _ hpw, hcov, inter_eq_right.mpr subset_union_left]
  have hexC : ∃ C ∈ componentsOf G (TX ∪ TL), (C ∩ TX).card < (C ∩ TL).card := by
    by_contra hall
    push Not at hall
    have hle : ((componentsOf G (TX ∪ TL)).map fun C => (C ∩ TL).card).sum ≤
        ((componentsOf G (TX ∪ TL)).map fun C => (C ∩ TX).card).sum := by
      have hgen : ∀ (cs : List (Finset (Fin n))), (∀ C ∈ cs, (C ∩ TL).card ≤ (C ∩ TX).card) →
          (cs.map fun C => (C ∩ TL).card).sum ≤ (cs.map fun C => (C ∩ TX).card).sum := by
        intro cs; induction cs with
        | nil => intro _; simp
        | cons C tl ih =>
          intro h; simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (h C List.mem_cons_self) (ih fun K hK => h K (List.mem_cons_of_mem _ hK))
      exact hgen _ hall
    rw [hsumL, hsumX, hTXc, hTLc] at hle
    omega
  obtain ⟨C, hCmem, hCgt⟩ := hexC
  obtain ⟨hCsub, _, hCcl, hCconn⟩ := hprops C hCmem
  -- Every y ∈ C ∩ TL has degIn G TX y = 2, hence C ∩ TL ⊆ D
  have hCLsubD : C ∩ TL ⊆ D := by
    intro y hy
    obtain ⟨hyC, hyL⟩ := mem_inter.mp hy
    refine mem_filter.mpr ⟨hyL, ?_⟩
    have hbounds := hLdeg y hyL
    by_contra hne2
    have hdeg1 : degIn G TX y = 1 := by omega
    have hlp := lem_largepath G hdisj hTi hLi (by omega) hLdeg
      (movable_sub G V c A X) (movable_nonempty_of_valid G ht hX)
      (fun x hx => immov_deg_in_long G hd hAeq hXA hx)
      (fun m hm => hTXc.symm ▸ hNoBal m hm) hCsub hCcl hCconn hyC hyL hdeg1
    omega
  -- Every mate in M.used matching a vertex of C ∩ TL must lie in C ∩ TX
  have himg : (M.used ∩ (C ∩ TX)).image M.mate ⊆ D := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact (hM.hits x (mem_inter.mp hx).1).1
  have houtside : (M.used \ (C ∩ TX)).image M.mate ⊆ D \ (C ∩ TL) := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨hxM, hxnotC⟩ := mem_sdiff.mp hx
    obtain ⟨huD, hadj⟩ := hM.hits x hxM
    refine mem_sdiff.mpr ⟨huD, fun huCL => hxnotC ?_⟩
    exact mem_inter.mpr ⟨hCcl (M.mate x) (mem_inter.mp huCL).1 x
      (mem_union_left _ (hM.sub hxM)) hadj, hM.sub hxM⟩
  have h1 := card_le_card houtside
  have hinj1 : Set.InjOn M.mate (↑(M.used \ (C ∩ TX)) : Set (Fin n)) :=
    fun x hx y hy e => hM.inj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 e
  rw [card_image_iff.mpr hinj1, card_sdiff_of_subset hCLsubD] at h1
  have h2 : (M.used ∩ (C ∩ TX)).card ≤ (C ∩ TX).card := card_le_card inter_subset_right
  have hsplit : M.used.card = (M.used ∩ (C ∩ TX)).card + (M.used \ (C ∩ TX)).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun x h1' h2' =>
      (mem_sdiff.mp h2').2 (mem_inter.mp h1').2)]
    congr 1; ext x; by_cases hx : x ∈ C ∩ TX <;> simp [hx]
  have hCLle : (C ∩ TL).card ≤ D.card := card_le_card hCLsubD
  omega

/-! ### 5. Switching a helper component `C_H(v)` -/

/-- The connected component of `v` in `G[colorClassOn V c H ∪ colorClassOn V c L]`. -/
def helperComp (V : Finset (Fin n)) (c : Fin n → Fin r) (H L : Fin r) (v : Fin n) :
    Finset (Fin n) :=
  (componentsOf G (colorClassOn V c H ∪ colorClassOn V c L)).find? (fun C => decide (v ∈ C))
    |>.getD ∅

lemma helperComp_spec {H L : Fin r} {c : Fin n → Fin r} {v : Fin n}
    (hv : v ∈ colorClassOn V c L) :
    let C := helperComp G V c H L v
    C ⊆ colorClassOn V c H ∪ colorClassOn V c L ∧
    v ∈ C ∧
    (∀ x ∈ C, ∀ z ∈ colorClassOn V c H ∪ colorClassOn V c L, G.Adj x z → z ∈ C) ∧
    (∀ x ∈ C, ∀ z ∈ C, ReachIn G C x z) := by
  set U := colorClassOn V c H ∪ colorClassOn V c L
  obtain ⟨hprops, _, hcov⟩ := componentsOf_spec G U
  have hvU : v ∈ U := mem_union_right _ hv
  have hex : ∃ C ∈ componentsOf G U, v ∈ C := by
    rw [← hcov] at hvU
    have hgen : ∀ (ls : List (Finset (Fin n))), v ∈ ls.foldr (· ∪ ·) ∅ → ∃ C ∈ ls, v ∈ C := by
      intro ls; induction ls with
      | nil => intro h; exact (notMem_empty v h).elim
      | cons C tl ih =>
        intro h; rcases mem_union.mp h with h1 | h2
        · exact ⟨C, List.mem_cons_self, h1⟩
        · obtain ⟨K, hK, hvK⟩ := ih h2; exact ⟨K, List.mem_cons_of_mem _ hK, hvK⟩
    exact hgen _ hvU
  obtain ⟨C0, hC0mem, hvC0⟩ := hex
  unfold helperComp
  cases hf : (componentsOf G U).find? (fun C => decide (v ∈ C)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf C0 hC0mem
    simp [hvC0] at this
  | some C =>
    simp only [Option.getD_some]
    have hCmem := List.mem_of_find?_eq_some hf
    have hvC : v ∈ C := of_decide_eq_true (by simpa using List.find?_some hf)
    obtain ⟨hCsub, _, hCcl, hCconn⟩ := hprops C hCmem
    exact ⟨hCsub, hvC, hCcl, hCconn⟩

/-- Swap colors `H` and `L` on a balanced component `C` of `G[H ∪ L]`. -/
def swapComp (H L : Fin r) (C : Finset (Fin n)) (c : Fin n → Fin r) : Fin n → Fin r :=
  fun x => if x ∈ C then (if c x = H then L else H) else c x

/-- Find the unique degree-1 `H`-end of `C = helperComp G V c H L v`. -/
def helperEnd (V : Finset (Fin n)) (c : Fin n → Fin r) (H L : Fin r) (v : Fin n) : Fin n :=
  let C := helperComp G V c H L v
  let ends := (C ∩ colorClassOn V c H).filter fun x => degIn G C x = 1
  if h : ends.Nonempty then ends.min' h else v

set_option maxHeartbeats 1200000 in
/-- Properties of swapping `C = helperComp G V c H L v` when `testLeaf` failed on `H`. -/
theorem swapComp_spec {A : Finset (Fin r)} {S L X H : Fin r} {c : Fin n → Fin r}
    {t : Tree r} (hnear : Near G V c s S L) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (ht : Valid A S (AccessTree.edge G V c) t) (hAeq : A = univ.erase L)
    (hX : X ∈ A.erase S) (hH : H ∈ A.erase S) (hHleaf : H ∉ internal A S t) (hXH : X ≠ H)
    (hmeet : ∀ x ∈ colorClassOn V c L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c k, G.Adj x y)
    (hHfail : testLeaf G (s := s) V c A S L t H = none)
    {v : Fin n} (hvL : v ∈ colorClassOn V c L) (hvdX : degIn G (colorClassOn V c X) v = 2) :
    let C := helperComp G V c H L v
    let c' := swapComp H L C c
    let w := helperEnd G V c H L v
    w ∈ C ∩ colorClassOn V c H ∧ degIn G C w = 1 ∧
    Near G V c' s S L ∧
    (∀ k, k ≠ H → k ≠ L → colorClassOn V c' k = colorClassOn V c k) ∧
    (∀ y ∈ movable G V c A H, y ∉ C) ∧
    Valid A S (AccessTree.edge G V c') t ∧
    ((colorClassOn V c' L).filter fun y => degIn G (colorClassOn V c X) y = 2) =
      if degIn G (colorClassOn V c X) w = 2 then
        insert w (((colorClassOn V c L).filter fun y => degIn G (colorClassOn V c X) y = 2).erase v)
      else
        ((colorClassOn V c L).filter fun y => degIn G (colorClassOn V c X) y = 2).erase v := by
  have hXA : X ∈ A := (mem_erase.mp hX).2
  have hHA : H ∈ A := (mem_erase.mp hH).2
  have hHS : H ≠ S := (mem_erase.mp hH).1
  have hLnotA : L ∉ A := by rw [hAeq]; exact notMem_erase L univ
  have hHL : H ≠ L := fun e => hLnotA (e ▸ hHA)
  have hXL : X ≠ L := fun e => hLnotA (e ▸ hXA)
  set TH := colorClassOn V c H
  set TL := colorClassOn V c L
  set TX := colorClassOn V c X
  set C := helperComp G V c H L v
  have hdisj : Disjoint TH TL :=
    disjoint_left.mpr fun x h1 h2 => hHL ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hTi : IsIndep G TH := fun u hu v' hv' hadj =>
    hnear.proper u (mem_filter.mp hu).1 v' (mem_filter.mp hv').1 hadj
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv').2.symm)
  have hLi : IsIndep G TL := fun u hu v' hv' hadj =>
    hnear.proper u (mem_filter.mp hu).1 v' (mem_filter.mp hv').1 hadj
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv').2.symm)
  have hTHc : TH.card = s := hnear.full H hHS hHL
  have hTLc : TL.card = s + 1 := hnear.long
  have hLdeg : ∀ y ∈ TL, 1 ≤ degIn G TH y ∧ degIn G TH y ≤ 2 :=
    fun y hy => long_deg_in_leaf G hnear hd hAeq hHA hmeet hy
  have hvdH : degIn G TH v = 1 :=
    double_deg_other G hd hAeq hXA hHA hXH hmeet hvL hvdX
  obtain ⟨hCsub, hvC, hCcl, hCconn⟩ := helperComp_spec G (H := H) (L := L) hvL
  have hNoBal := (testLeaf_spec G hnear ht hLnotA hH hHleaf).2 hHfail
  obtain ⟨hCdisjMov, hCbal, hCLdeg, w0, hw0CH, hw0deg, hw0uniq⟩ :=
    lem_largepath G hdisj hTi hLi (by omega) hLdeg
      (movable_sub G V c A H) (movable_nonempty_of_valid G ht hH)
      (fun x hx => immov_deg_in_long G hd hAeq hHA hx)
      (fun m hm => hTHc.symm ▸ hNoBal m hm) hCsub hCcl hCconn hvC hvL hvdH
  -- Identify helperEnd with w0
  have hCbal' : (C ∩ TL).card = (C ∩ TH).card := hCbal
  have hw0deg' : degIn G C w0 = 1 := hw0deg
  have hw0uniq' : ∀ x ∈ C ∩ TH, x ≠ w0 → degIn G C x = 2 := hw0uniq
  have hends : (C ∩ TH).filter (fun x => degIn G C x = 1) = {w0} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hxCH, hxd⟩
      by_contra hne
      have := hw0uniq' x hxCH hne
      omega
    · rintro rfl; exact ⟨hw0CH, hw0deg'⟩
  have hw_eq : helperEnd G V c H L v = w0 := by
    unfold helperEnd
    dsimp only
    change (if h : ((C ∩ TH).filter fun x => degIn G C x = 1).Nonempty then _ else v) = w0
    rw [hends]
    simp
  set c' := swapComp H L C c
  have hCsubV : C ⊆ V := Subset.trans hCsub (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Exact color classes of c'
  have hOther : ∀ k, k ≠ H → k ≠ L → colorClassOn V c' k = colorClassOn V c k := by
    intro k hkH hkL
    ext x
    simp only [colorClassOn, mem_filter, c', swapComp]
    by_cases hxC : x ∈ C
    · rw [ite_eq_left hxC]
      have hcx : c x = H ∨ c x = L := by
        rcases mem_union.mp (hCsub hxC) with h | h
        · exact Or.inl (mem_filter.mp h).2
        · exact Or.inr (mem_filter.mp h).2
      by_cases hxH : c x = H
      · rw [ite_eq_left hxH]; simp [Ne.symm hkL, hxH, Ne.symm hkH]
      · rw [ite_eq_right hxH]
        have hxL : c x = L := hcx.resolve_left hxH
        simp [Ne.symm hkH, hxL, Ne.symm hkL]
    · rw [ite_eq_right hxC]
  have hH'eq : colorClassOn V c' H = (TH \ C) ∪ (C ∩ TL) := by
    ext x
    simp only [colorClassOn, mem_filter, mem_union, mem_sdiff, mem_inter, c', swapComp]
    by_cases hxC : x ∈ C
    · rw [ite_eq_left hxC]
      have hcx : c x = H ∨ c x = L := by
        rcases mem_union.mp (hCsub hxC) with h | h
        · exact Or.inl (mem_filter.mp h).2
        · exact Or.inr (mem_filter.mp h).2
      by_cases hxH : c x = H
      · rw [ite_eq_left hxH]; simp [hHL, hHL.symm, hxC, hxH, TH, TL, colorClassOn]
      · rw [ite_eq_right hxH]
        have hxL : c x = L := hcx.resolve_left hxH
        simp [hxC, hxL, hCsubV hxC, TL, colorClassOn]
    · rw [ite_eq_right hxC]; simp [hxC, TH, colorClassOn]
  have hL'eq : colorClassOn V c' L = (TL \ C) ∪ (C ∩ TH) := by
    ext x
    simp only [colorClassOn, mem_filter, mem_union, mem_sdiff, mem_inter, c', swapComp]
    by_cases hxC : x ∈ C
    · rw [ite_eq_left hxC]
      have hcx : c x = H ∨ c x = L := by
        rcases mem_union.mp (hCsub hxC) with h | h
        · exact Or.inl (mem_filter.mp h).2
        · exact Or.inr (mem_filter.mp h).2
      by_cases hxH : c x = H
      · rw [ite_eq_left hxH]; simp [hxC, hxH, hCsubV hxC, TH, colorClassOn]
      · rw [ite_eq_right hxH]
        have hxL : c x = L := hcx.resolve_left hxH
        simp [hHL, hxC, hxH, TH, colorClassOn]
    · rw [ite_eq_right hxC]; simp [hxC, TL, colorClassOn]
  -- Properness of c'
  have hprop' : IsProperOn G V r c' := by
    intro x hx y hy hadj heq
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
    · unfold c' swapComp at heq
      rw [ite_eq_left hxC, ite_eq_left hyC] at heq
      by_cases hxH : c x = H <;> by_cases hyH : c y = H
      · exact hnear.proper x hx y hy hadj (hxH.trans hyH.symm)
      · rw [ite_eq_left hxH, ite_eq_right hyH] at heq; exact hHL.symm heq
      · rw [ite_eq_right hxH, ite_eq_left hyH] at heq; exact hHL heq
      · have hxL : c x = L := (mem_union.mp (hCsub hxC)).elim
          (fun h => (hxH (mem_filter.mp h).2).elim) (fun h => (mem_filter.mp h).2)
        have hyL : c y = L := (mem_union.mp (hCsub hyC)).elim
          (fun h => (hyH (mem_filter.mp h).2).elim) (fun h => (mem_filter.mp h).2)
        exact hnear.proper x hx y hy hadj (hxL.trans hyL.symm)
    · -- x ∈ C, y ∉ C: c' x ∈ {H, L}, so if c' y = c' x then c y ∈ {H, L}, contradicting hCcl!
      unfold c' swapComp at heq
      rw [ite_eq_left hxC, ite_eq_right hyC] at heq
      have hyU : y ∈ TH ∪ TL := by
        by_cases hxH : c x = H
        · rw [ite_eq_left hxH] at heq; exact mem_union_right _ (mem_filter.mpr ⟨hy, heq.symm⟩)
        · rw [ite_eq_right hxH] at heq; exact mem_union_left _ (mem_filter.mpr ⟨hy, heq.symm⟩)
      exact hyC (hCcl x hxC y hyU hadj)
    · unfold c' swapComp at heq
      rw [ite_eq_right hxC, ite_eq_left hyC] at heq
      have hxU : x ∈ TH ∪ TL := by
        by_cases hyH : c y = H
        · rw [ite_eq_left hyH] at heq; exact mem_union_right _ (mem_filter.mpr ⟨hx, heq⟩)
        · rw [ite_eq_right hyH] at heq; exact mem_union_left _ (mem_filter.mpr ⟨hx, heq⟩)
      exact hxC (hCcl y hyC x hxU hadj.symm)
    · unfold c' swapComp at heq
      rw [ite_eq_right hxC, ite_eq_right hyC] at heq
      exact hnear.proper x hx y hy hadj heq
  -- Sizes of H' and L'
  have hH'c : (colorClassOn V c' H).card = s := by
    rw [hH'eq, card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1)]
    have h1 : (TH \ C).card + (C ∩ TH).card = TH.card := by
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1' h2' => (mem_sdiff.mp h1').2 (mem_inter.mp h2').1)]
      congr 1; ext x; by_cases hx : x ∈ C <;> simp [hx]
    omega
  have hL'c : (colorClassOn V c' L).card = s + 1 := by
    rw [hL'eq, card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1)]
    have h1 : (TL \ C).card + (C ∩ TL).card = TL.card := by
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1' h2' => (mem_sdiff.mp h1').2 (mem_inter.mp h2').1)]
      congr 1; ext x; by_cases hx : x ∈ C <;> simp [hx]
    omega
  have hnear' : Near G V c' s S L := by
    refine ⟨hprop', hnear.ne, ?_, hL'c, ?_⟩
    · rw [hOther S hHS.symm hnear.ne]; exact hnear.short
    · intro k hkS hkL
      by_cases hkH : k = H
      · subst hkH; exact hH'c
      · rw [hOther k hkH hkL]; exact hnear.full k hkS hkL
  -- Valid tree t preserved in c': H is a leaf so no parent equals H, and Mov H is untouched!
  have ht' : Valid A S (AccessTree.edge G V c') t := by
    refine ⟨ht.1, fun z hz => ?_⟩
    obtain ⟨hpA, hpedge, hprk⟩ := ht.2 z hz
    have hpneH : t.parent z ≠ H := fun e => hHleaf (mem_image.mpr ⟨z, hz, e⟩)
    have hpneL : t.parent z ≠ L := fun e => hLnotA (e ▸ hpA)
    refine ⟨hpA, ?_, hprk⟩
    apply (AccessTree.edge_iff G V c' z (t.parent z)).mpr
    obtain ⟨u, hne, huz, humiss⟩ := (AccessTree.edge_iff G V c z (t.parent z)).mp hpedge
    have huV : u ∈ V := (mem_filter.mp huz).1
    have huz' : u ∈ colorClassOn V c' z := by
      by_cases hzH : z = H
      · subst z
        have humov : u ∈ movable G V c A H := mem_filter.mpr ⟨huz, t.parent H, hpA, hne.symm, humiss⟩
        have hunotC : u ∉ C := Finset.disjoint_left.mp hCdisjMov.symm humov
        rw [hH'eq]; exact mem_union_left _ (mem_sdiff.mpr ⟨huz, hunotC⟩)
      · have hzL : z ≠ L := fun e => hLnotA (e ▸ (mem_erase.mp hz).2)
        rw [hOther z hzH hzL]; exact huz
    refine ⟨u, hne, huz', ?_⟩
    rw [hOther (t.parent z) hpneH hpneL]
    exact humiss
  -- Every internal vertex of C \ {v, w0} has degIn G TX = 1 (not 2!)
  have hIntL : ∀ y ∈ C ∩ TL, y ≠ v → degIn G TX y ≠ 2 := by
    intro y hy hne2 hyX2
    have hyC := (mem_inter.mp hy).1
    have hyL := (mem_inter.mp hy).2
    have hyH2 : degIn G TH y = 2 := by
      have h1 : degIn G C y = 2 := hCLdeg y hy hne2
      have heq : nbrsIn G C y = nbrsIn G TH y := by
        ext z; simp only [mem_nbrsIn]
        refine ⟨fun ⟨hzC, hadj⟩ => ⟨(mem_union.mp (hCsub hzC)).resolve_right
          (fun hzL => hLi y hyL z hzL hadj), hadj⟩,
          fun ⟨hzH, hadj⟩ => ⟨hCcl y hyC z (mem_union_left _ hzH) hadj, hadj⟩⟩
      unfold degIn; rw [← heq]; exact h1
    have hyH1 : degIn G TH y = 1 := double_deg_other G hd hAeq hXA hHA hXH hmeet hyL hyX2
    omega
  have hIntH : ∀ x ∈ C ∩ TH, x ≠ w0 → degIn G TX x ≠ 2 := by
    intro x hx hne hxX2
    have hxC := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxV : x ∈ V := (mem_filter.mp hxH).1
    have hxL2 : degIn G TL x = 2 := by
      have h1 : degIn G C x = 2 := hw0uniq' x hx hne
      have heq : nbrsIn G C x = nbrsIn G TL x := by
        ext z; simp only [mem_nbrsIn]
        refine ⟨fun ⟨hzC, hadj⟩ => ⟨(mem_union.mp (hCsub hzC)).resolve_left
          (fun hzH => hTi x hxH z hzH hadj), hadj⟩,
          fun ⟨hzL, hadj⟩ => ⟨hCcl x hxC z (mem_union_right _ hzL) hadj, hadj⟩⟩
      unfold degIn; rw [← heq]; exact h1
    have hximmov : x ∉ movable G V c A H := fun hm => Finset.disjoint_left.mp hCdisjMov hxC hm
    -- x sees all r - 2 other accessible classes, PLUS 2 in TL, PLUS 2 in TX ⇒ deg ≥ r + 1!
    have hdisjXL : Disjoint TX TL :=
      Finset.disjoint_left.mpr fun z h1 h2 => hXL ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    set U := TX ∪ TL
    have hUsub : U ⊆ V := union_subset (filter_subset _ _) (filter_subset _ _)
    have hsub : (A.erase H).erase X ⊆ (nbrsIn G (V \ U) x).image c := by
      intro k hk
      obtain ⟨hkX, hk1⟩ := mem_erase.mp hk
      obtain ⟨hkH, hkA⟩ := mem_erase.mp hk1
      have hkL : k ≠ L := fun e => hLnotA (e ▸ hkA)
      have hex : ∃ z ∈ colorClassOn V c k, G.Adj x z := by
        by_contra hno; push Not at hno
        exact hximmov (mem_filter.mpr ⟨hxH, k, hkA, hkH, hno⟩)
      obtain ⟨z, hz, hxz⟩ := hex
      obtain ⟨hzV, hzc⟩ := mem_filter.mp hz
      have hznotU : z ∉ U := by
        intro hmem
        rcases mem_union.mp hmem with h | h
        · exact hkX (hzc.symm.trans (mem_filter.mp h).2)
        · exact hkL (hzc.symm.trans (mem_filter.mp h).2)
      exact mem_image.mpr ⟨z, (mem_nbrsIn G).mpr ⟨mem_sdiff.mpr ⟨hzV, hznotU⟩, hxz⟩, hzc⟩
    have h1 : ((A.erase H).erase X).card ≤ degIn G (V \ U) x :=
      (card_le_card hsub).trans card_image_le
    have h2 := degIn_sdiff G hUsub x
    have h3 := hd x hxV
    have hUdeg : degIn G U x = degIn G TX x + degIn G TL x := by
      unfold degIn nbrsIn U
      rw [filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisjXL)]
    have hXErH : X ∈ A.erase H := mem_erase.mpr ⟨hXH, hXA⟩
    have hcard : ((A.erase H).erase X).card = r - 3 := by
      rw [card_erase_of_mem hXErH, card_erase_of_mem hHA, hAeq,
        card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin]
      omega
    have hr3 : 3 ≤ r := by
      have : ({X, H} : Finset (Fin r)) ⊆ A := insert_subset hXA (singleton_subset_iff.mpr hHA)
      have hc := card_le_card this
      rw [card_pair hXH] at hc
      rw [hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin] at hc
      omega
    omega
  -- Assemble all conclusions
  rw [hw_eq]
  refine ⟨hw0CH, hw0deg, hnear', hOther, fun y hy => disjoint_left.mp hCdisjMov.symm hy, ht', ?_⟩
  rw [hL'eq]
  by_cases hw2 : degIn G TX w0 = 2
  · rw [ite_eq_left hw2]
    ext y
    simp only [mem_filter, mem_union, mem_sdiff, mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨⟨hyL, hynotC⟩ | ⟨hyC, hyH⟩, hyX2⟩
      · right
        exact ⟨fun e => hynotC (e ▸ hvC), hyL, hyX2⟩
      · left
        by_contra hne
        exact hIntH y (mem_inter.mpr ⟨hyC, hyH⟩) hne hyX2
    · rintro (rfl | ⟨hyv, hyL, hyX2⟩)
      · exact ⟨Or.inr (mem_inter.mp hw0CH), hw2⟩
      · refine ⟨Or.inl ⟨hyL, fun hyC => hIntL y (mem_inter.mpr ⟨hyC, hyL⟩) hyv hyX2⟩, hyX2⟩
  · rw [ite_eq_right hw2]
    ext y
    simp only [mem_filter, mem_union, mem_sdiff, mem_inter, mem_erase]
    constructor
    · rintro ⟨⟨hyL, hynotC⟩ | ⟨hyC, hyH⟩, hyX2⟩
      · exact ⟨fun e => hynotC (e ▸ hvC), hyL, hyX2⟩
      · exfalso
        by_cases hne : y = w0
        · exact hw2 (hne ▸ hyX2)
        · exact hIntH y (mem_inter.mpr ⟨hyC, hyH⟩) hne hyX2
    · rintro ⟨hyv, hyL, hyX2⟩
      exact ⟨Or.inl ⟨hyL, fun hyC => hIntL y (mem_inter.mpr ⟨hyC, hyL⟩) hyv hyX2⟩, hyX2⟩

/-! ### 6. Persistence of original helper paths under disjoint helper switches -/

set_option maxHeartbeats 1200000 in
/-- Under a helper switch on `C_H(u)` (where `u ∈ D₀` and `z ∈ D₀` with `z ≠ u` stays in `L`),
if the post-switch coloring `c'` still fails `testLeaf` on every helper `H'`, then for EVERY
helper `H'`, the connected component `C₀(H', z)` is completely untouched in `c'`. -/
lemma switch_preserves_comp {A : Finset (Fin r)} {S L X H H' : Fin r} {c : Fin n → Fin r}
    {t : Tree r} (hnear : Near G V c s S L) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (ht : Valid A S (AccessTree.edge G V c) t) (hAeq : A = univ.erase L)
    (hX : X ∈ A.erase S) (hH : H ∈ A.erase S) (hHleaf : H ∉ internal A S t) (hXH : X ≠ H)
    (hH' : H' ∈ A.erase S) (hH'leaf : H' ∉ internal A S t) (hXH' : X ≠ H')
    (hmeet : ∀ x ∈ colorClassOn V c L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c k, G.Adj x y)
    (hHfail : testLeaf G (s := s) V c A S L t H = none)
    (hH'fail : testLeaf G (s := s) V c A S L t H' = none)
    {u z : Fin n} (huL : u ∈ colorClassOn V c L) (hudX : degIn G (colorClassOn V c X) u = 2)
    (hzL : z ∈ colorClassOn V c L) (hzdX : degIn G (colorClassOn V c X) z = 2) (huz : u ≠ z)
    (hc'meet : ∀ x ∈ colorClassOn V (swapComp H L (helperComp G V c H L u) c) L,
      ∀ k ∈ A, ∃ y ∈ colorClassOn V (swapComp H L (helperComp G V c H L u) c) k, G.Adj x y)
    (hc'H'fail : testLeaf G (s := s) V (swapComp H L (helperComp G V c H L u) c) A S L t H' = none)
    (hwX2 : degIn G (colorClassOn V c X) (helperEnd G V c H L u) = 2) :
    let C := helperComp G V c H L u
    let c' := swapComp H L C c
    let K := helperComp G V c H' L z
    Disjoint K C ∧ helperComp G V c' H' L z = K ∧ ∀ x ∈ K, c' x = c x := by
  have hXA : X ∈ A := (mem_erase.mp hX).2
  have hHA : H ∈ A := (mem_erase.mp hH).2
  have hH'A : H' ∈ A := (mem_erase.mp hH').2
  have hHS : H ≠ S := (mem_erase.mp hH).1
  have hH'S : H' ≠ S := (mem_erase.mp hH').1
  have hLnotA : L ∉ A := by rw [hAeq]; exact notMem_erase L univ
  have hHL : H ≠ L := fun e => hLnotA (e ▸ hHA)
  have hH'L : H' ≠ L := fun e => hLnotA (e ▸ hH'A)
  have hXL : X ≠ L := fun e => hLnotA (e ▸ hXA)
  set C := helperComp G V c H L u
  set c' := swapComp H L C c
  set K := helperComp G V c H' L z
  set w := helperEnd G V c H L u
  obtain ⟨hwCH, hwdeg, hnear', hOther', hMovDisj, ht', hD'eq⟩ :=
    swapComp_spec G hnear hd ht hAeq hX hH hHleaf hXH hmeet hHfail huL hudX
  obtain ⟨hCsub, huC, hCcl, hCconn⟩ := helperComp_spec G (H := H) (L := L) huL
  obtain ⟨hKsub, hzK, hKcl, hKconn⟩ := helperComp_spec G (H := H') (L := L) hzL
  -- Helper: lem_largepath on K in c
  have hKlp := by
    have hdisj : Disjoint (colorClassOn V c H') (colorClassOn V c L) :=
      disjoint_left.mpr fun x h1 h2 => hH'L ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hTi : IsIndep G (colorClassOn V c H') := fun a ha b hb hadj =>
      hnear.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hadj
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hLi : IsIndep G (colorClassOn V c L) := fun a ha b hb hadj =>
      hnear.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hadj
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hzdH' : degIn G (colorClassOn V c H') z = 1 :=
      double_deg_other G hd hAeq hXA hH'A hXH' hmeet hzL hzdX
    exact lem_largepath G hdisj hTi hLi (by rw [hnear.full H' hH'S hH'L, hnear.long])
      (fun y hy => long_deg_in_leaf G hnear hd hAeq hH'A hmeet hy)
      (movable_sub G V c A H') (movable_nonempty_of_valid G ht hH')
      (fun x hx => immov_deg_in_long G hd hAeq hH'A hx)
      (fun m hm => (hnear.full H' hH'S hH'L).symm ▸ (testLeaf_spec G hnear ht hLnotA hH' hH'leaf).2 hH'fail m hm)
      hKsub hKcl hKconn hzK hzL hzdH'
  -- Helper: lem_largepath on C in c
  have hClp := by
    have hdisj : Disjoint (colorClassOn V c H) (colorClassOn V c L) :=
      disjoint_left.mpr fun x h1 h2 => hHL ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hTi : IsIndep G (colorClassOn V c H) := fun a ha b hb hadj =>
      hnear.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hadj
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hLi : IsIndep G (colorClassOn V c L) := fun a ha b hb hadj =>
      hnear.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hadj
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hudH : degIn G (colorClassOn V c H) u = 1 :=
      double_deg_other G hd hAeq hXA hHA hXH hmeet huL hudX
    exact lem_largepath G hdisj hTi hLi (by rw [hnear.full H hHS hHL, hnear.long])
      (fun y hy => long_deg_in_leaf G hnear hd hAeq hHA hmeet hy)
      (movable_sub G V c A H) (movable_nonempty_of_valid G ht hH)
      (fun x hx => immov_deg_in_long G hd hAeq hHA hx)
      (fun m hm => (hnear.full H hHS hHL).symm ▸ (testLeaf_spec G hnear ht hLnotA hH hHleaf).2 hHfail m hm)
      hCsub hCcl hCconn huC huL hudH
  -- Step 1: Show Disjoint K C
  have hdisjKC : Disjoint K C := by
    by_cases hHH' : H = H'
    · subst hHH'
      -- K and C are distinct components of H ∪ L because z ≠ u and u is unique deg-1 L-end of C
      have hznotC : z ∉ C := by
        intro hzC
        have h2 := hClp.2.2.1 z (mem_inter.mpr ⟨hzC, hzL⟩) huz.symm
        have heq : nbrsIn G C z = nbrsIn G (colorClassOn V c H) z := by
          ext y; simp only [mem_nbrsIn]
          refine ⟨fun ⟨hyC, hadj⟩ => ⟨(mem_union.mp (hCsub hyC)).resolve_right
            (fun hyL => hnear.proper z (mem_filter.mp hzL).1 y (mem_filter.mp hyL).1 hadj
              ((mem_filter.mp hzL).2.trans (mem_filter.mp hyL).2.symm)), hadj⟩,
            fun ⟨hyH, hadj⟩ => ⟨hCcl z hzC y (mem_union_left _ hyH) hadj, hadj⟩⟩
        have h1 := double_deg_other G hd hAeq hXA hHA hXH hmeet hzL hzdX
        unfold degIn at h1 h2; rw [heq] at h2; omega
      apply Finset.disjoint_left.mpr
      intro x hxK hxC
      have hreach : ReachIn G K x z := hKconn x hxK z hzK
      -- Walk along K from x ∈ C to z, staying inside C by hCcl!
      have hstay : ∀ a b, ReachIn G K a b → a ∈ C → b ∈ C := by
        intro a b hr
        induction hr with
        | refl _ => exact id
        | step _ hqK hadj ih =>
          intro haC
          exact hCcl _ (ih haC) _ (hKsub hqK) hadj
      exact hznotC (hstay x z hreach hxC)
    · -- H ≠ H': any x ∈ K ∩ C must be in L (since H ≠ H' are disjoint classes!)
      apply Finset.disjoint_left.mpr
      intro x hxK hxC
      have hxL : x ∈ colorClassOn V c L := by
        rcases mem_union.mp (hKsub hxK) with hH'x | hLx
        · rcases mem_union.mp (hCsub hxC) with hHx | hLx
          · exact (hHH' ((mem_filter.mp hHx).2.symm.trans (mem_filter.mp hH'x).2)).elim
          · exact hLx
        · exact hLx
      -- In K, every vertex in K ∩ L other than z has degIn G H' = 2; in C, every vertex in C ∩ L other than u has degIn G H = 2!
      by_cases hxz : x = z
      · subst x
        -- x = z ∈ C ∩ L with z ≠ u ⇒ degIn G H z = 2, contradicting double_deg_other (degIn G H z = 1)!
        have h2 := hClp.2.2.1 z (mem_inter.mpr ⟨hxC, hxL⟩) huz.symm
        have heq : nbrsIn G C z = nbrsIn G (colorClassOn V c H) z := by
          ext y; simp only [mem_nbrsIn]
          refine ⟨fun ⟨hyC, hadj⟩ => ⟨(mem_union.mp (hCsub hyC)).resolve_right
            (fun hyL => hnear.proper z (mem_filter.mp hxL).1 y (mem_filter.mp hyL).1 hadj
              ((mem_filter.mp hxL).2.trans (mem_filter.mp hyL).2.symm)), hadj⟩,
            fun ⟨hyH, hadj⟩ => ⟨hCcl z hxC y (mem_union_left _ hyH) hadj, hadj⟩⟩
        have h1 := double_deg_other G hd hAeq hXA hHA hXH hmeet hzL hzdX
        unfold degIn at h1 h2; rw [heq] at h2; omega
      · -- x ≠ z ⇒ degIn G H' x = 2 ⇒ degIn G H x = 1 ⇒ x = u!
        have hxH'2 : degIn G (colorClassOn V c H') x = 2 := by
          have h2 := hKlp.2.2.1 x (mem_inter.mpr ⟨hxK, hxL⟩) hxz
          have heq : nbrsIn G K x = nbrsIn G (colorClassOn V c H') x := by
            ext y; simp only [mem_nbrsIn]
            refine ⟨fun ⟨hyK, hadj⟩ => ⟨(mem_union.mp (hKsub hyK)).resolve_right
              (fun hyL => hnear.proper x (mem_filter.mp hxL).1 y (mem_filter.mp hyL).1 hadj
                ((mem_filter.mp hxL).2.trans (mem_filter.mp hyL).2.symm)), hadj⟩,
              fun ⟨hyH', hadj⟩ => ⟨hKcl x hxK y (mem_union_left _ hyH') hadj, hadj⟩⟩
          unfold degIn at h2 ⊢; rw [← heq]; exact h2
        have hxH1 : degIn G (colorClassOn V c H) x = 1 :=
          double_deg_other G hd hAeq hH'A hHA (Ne.symm hHH') hmeet hxL hxH'2
        by_cases hxu : x = u
        · subst hxu
          -- u ∈ K ∩ L with u ≠ z ⇒ degIn G H' u = 2, contradicting double_deg_other (degIn G H' u = 1)!
          have huH'1 := double_deg_other G hd hAeq hXA hH'A hXH' hmeet huL hudX
          omega
        · have hxH2 : degIn G (colorClassOn V c H) x = 2 := by
            have h2 := hClp.2.2.1 x (mem_inter.mpr ⟨hxC, hxL⟩) hxu
            have heq : nbrsIn G C x = nbrsIn G (colorClassOn V c H) x := by
              ext y; simp only [mem_nbrsIn]
              refine ⟨fun ⟨hyC, hadj⟩ => ⟨(mem_union.mp (hCsub hyC)).resolve_right
                (fun hyL => hnear.proper x (mem_filter.mp hxL).1 y (mem_filter.mp hyL).1 hadj
                  ((mem_filter.mp hxL).2.trans (mem_filter.mp hyL).2.symm)), hadj⟩,
                fun ⟨hyH, hadj⟩ => ⟨hCcl x hxC y (mem_union_left _ hyH) hadj, hadj⟩⟩
            unfold degIn at h2 ⊢; rw [← heq]; exact h2
          omega
  -- Step 2: c' agrees with c on K
  have hagree : ∀ x ∈ K, c' x = c x := fun x hx =>
    ite_eq_right (disjoint_left.mp hdisjKC hx)
  have hzL' : z ∈ colorClassOn V c' L := by
    refine mem_filter.mpr ⟨(mem_filter.mp hzL).1, (hagree z hzK).trans (mem_filter.mp hzL).2⟩
  -- Step 3: Show K = helperComp G V c' H' L z
  set K' := helperComp G V c' H' L z
  obtain ⟨hK'sub, hzK', hK'cl, hK'conn⟩ := helperComp_spec G (H := H') (L := L) hzL'
  have hKsubK' : K ⊆ K' := by
    intro x hx
    have hreach := hKconn z hzK x hx
    have hstay : ∀ a b, ReachIn G K a b → a ∈ K' → b ∈ K' := by
      intro a b hr
      induction hr with
      | refl _ => exact id
      | @step p q _ hqK hadj ih =>
        intro haK'
        have hqU' : q ∈ colorClassOn V c' H' ∪ colorClassOn V c' L := by
          rcases mem_union.mp (hKsub hqK) with h1 | h2
          · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp h1).1, (hagree q hqK).trans (mem_filter.mp h1).2⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h2).1, (hagree q hqK).trans (mem_filter.mp h2).2⟩)
        exact hK'cl p (ih haK') q hqU' hadj
    exact hstay z x hreach hzK'
  -- Step 4: Show K' ⊆ K (no vertex of K' \ K can be adjacent to K!)
  have hK'eqK : K' = K := by
    apply Subset.antisymm _ hKsubK'
    by_contra hnotSub
    obtain ⟨y0, hy0K', hy0notK⟩ := Finset.not_subset.mp hnotSub
    -- Walk along K' from z ∈ K to y0 ∉ K to find the first edge (p ∈ K, q ∈ K' \ K)
    have hfirst : ∀ a b, ReachIn G K' a b → a ∈ K → b ∉ K →
        ∃ p ∈ K, ∃ q ∈ K', q ∉ K ∧ G.Adj p q := by
      intro a b hr
      induction hr with
      | refl _ => intro ha hna; exact (hna ha).elim
      | @step p q _ hqK' hadj ih =>
        intro ha hnb
        by_cases hpK : p ∈ K
        · exact ⟨p, hpK, q, hqK', hnb, hadj⟩
        · exact ih ha hpK
    obtain ⟨p, hpK, q, hqK', hqnotK, hpq⟩ := hfirst z y0 (hK'conn z hzK' y0 hy0K') hzK hy0notK
    -- Since q ∉ K and G.Adj p q with p ∈ K, q cannot be in colorClassOn V c H' ∪ colorClassOn V c L!
    have hqnotU : q ∉ colorClassOn V c H' ∪ colorClassOn V c L := fun hqU => hqnotK (hKcl p hpK q hqU hpq)
    -- Therefore c' q ≠ c q, so q ∈ C!
    have hqC : q ∈ C := by
      by_contra hqnotC
      have hcq : c' q = c q := ite_eq_right hqnotC
      rcases mem_union.mp (hK'sub hqK') with h1 | h2
      · exact hqnotU (mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp h1).1, hcq.symm.trans (mem_filter.mp h1).2⟩))
      · exact hqnotU (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp h2).1, hcq.symm.trans (mem_filter.mp h2).2⟩))
    -- Moreover, q ∈ C ∩ H (moving to L in c'), because if q ∈ C ∩ L then q ∈ colorClassOn V c L ⊆ U, contradiction!
    have hqH : q ∈ colorClassOn V c H :=
      (mem_union.mp (hCsub hqC)).resolve_right (fun hqL => hqnotU (mem_union_right _ hqL))
    have hqL' : q ∈ colorClassOn V c' L := by
      refine mem_filter.mpr ⟨(mem_filter.mp hqH).1, ?_⟩
      simp [c', swapComp, hqC, (mem_filter.mp hqH).2]
    -- Since q ∈ L(c') and G.Adj p q with p ∈ K ⊆ K', p must be in H'(c') = H'(c) (as H ≠ H' because q ∈ H and q ∉ H'!)
    have hHH' : H ≠ H' := fun e => hqnotU (mem_union_left _ (e ▸ hqH))
    have hpH' : p ∈ colorClassOn V c H' := by
      rcases mem_union.mp (hKsub hpK) with h1 | h2
      · exact h1
      · exfalso
        have hpL' : p ∈ colorClassOn V c' L :=
          mem_filter.mpr ⟨(mem_filter.mp h2).1, (hagree p hpK).trans (mem_filter.mp h2).2⟩
        exact hnear'.proper p (mem_filter.mp hpL').1 q (mem_filter.mp hqL').1 hpq
          ((mem_filter.mp hpL').2.trans (mem_filter.mp hqL').2.symm)
    -- Apply lem_largepath to K' in c' (where testLeaf failed on H'!)
    have hzdX' : degIn G (colorClassOn V c' X) z = 2 := by
      rw [hOther' X hXH hXL]; exact hzdX
    have hzdH' : degIn G (colorClassOn V c' H') z = 1 :=
      double_deg_other G hd hAeq hXA hH'A hXH' hc'meet hzL' hzdX'
    have hK'lp := by
      have hdisj : Disjoint (colorClassOn V c' H') (colorClassOn V c' L) :=
        disjoint_left.mpr fun x h1 h2 => hH'L ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hTi : IsIndep G (colorClassOn V c' H') := fun a ha b hb hadj =>
        hnear'.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hadj
          ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hLi : IsIndep G (colorClassOn V c' L) := fun a ha b hb hadj =>
        hnear'.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hadj
          ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      exact lem_largepath G hdisj hTi hLi (by rw [hnear'.full H' hH'S hH'L, hnear'.long])
        (fun y hy => long_deg_in_leaf G hnear' hd hAeq hH'A hc'meet hy)
        (movable_sub G V c' A H') (movable_nonempty_of_valid G ht' hH')
        (fun x hx => immov_deg_in_long G hd hAeq hH'A hx)
        (fun m hm => (hnear'.full H' hH'S hH'L).symm ▸ (testLeaf_spec G hnear' ht' hLnotA hH' hH'leaf).2 hc'H'fail m hm)
        hK'sub hK'cl hK'conn hzK' hzL' hzdH'
    -- q ∈ K' ∩ L(c') and q ≠ z (since z ∈ K and q ∉ K), so degIn G K' q = 2, hence degIn G H'(c) q = 2!
    have hqz : q ≠ z := fun e => hqnotK (e ▸ hzK)
    have hqK'2 : degIn G K' q = 2 := hK'lp.2.2.1 q (mem_inter.mpr ⟨hqK', hqL'⟩) hqz
    have hqH'2 : degIn G (colorClassOn V c H') q = 2 := by
      have h1 : nbrsIn G K' q = nbrsIn G (colorClassOn V c' H') q := by
        ext y; simp only [mem_nbrsIn]
        refine ⟨fun ⟨hyK', hadj⟩ => ⟨(mem_union.mp (hK'sub hyK')).resolve_right
          (fun hyL' => hnear'.proper q (mem_filter.mp hqL').1 y (mem_filter.mp hyL').1 hadj
            ((mem_filter.mp hqL').2.trans (mem_filter.mp hyL').2.symm)), hadj⟩,
          fun ⟨hyH', hadj⟩ => ⟨hK'cl q hqK' y (mem_union_left _ hyH') hadj, hadj⟩⟩
      rw [← hOther' H' hHH'.symm hH'L]
      unfold degIn at hqK'2 ⊢; rw [← h1]; exact hqK'2
    -- Wait: q ∈ C ∩ H was immovable in H (since Disjoint C (movable H)), so q met ALL r - 2 other accessible classes!
    -- If q = w (with degIn G X w = 2), then q has deg ≥ 2 (in X) + 2 (in H') + (r - 3 other accessible) = r + 1!
    -- If q ≠ w (internal in C ∩ H), then q has degIn G L q = 2, so deg ≥ 2 (in L) + 2 (in H') + (r - 3 other accessible) = r + 1!
    have hqimmov : q ∉ movable G V c A H := fun hm => disjoint_left.mp hClp.1 hqC hm
    have hqV : q ∈ V := (mem_filter.mp hqH).1
    by_cases hqw : q = w
    · subst hqw
      -- q = w has 2 neighbors in X, 2 neighbors in H', and ≥ 1 in each of (A \ {H, X, H'}) plus ≥ 1 in L(c) (since degIn C w = 1)!
      have hdisjXH' : Disjoint (colorClassOn V c X) (colorClassOn V c H') :=
        disjoint_left.mpr fun a h1 h2 => hXH' ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hdisjL : Disjoint (colorClassOn V c X ∪ colorClassOn V c H') (colorClassOn V c L) :=
        disjoint_left.mpr fun a h1 h2 => (mem_union.mp h1).elim
          (fun h => hXL ((mem_filter.mp h).2.symm.trans (mem_filter.mp h2).2))
          (fun h => hH'L ((mem_filter.mp h).2.symm.trans (mem_filter.mp h2).2))
      set U := (colorClassOn V c X ∪ colorClassOn V c H') ∪ colorClassOn V c L
      have hUsub : U ⊆ V := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      have hwdeg' : degIn G C w = 1 := hwdeg
      have hwL1 : 1 ≤ degIn G (colorClassOn V c L) w := by
        obtain ⟨y, hy⟩ := card_pos.mp (show 0 < degIn G C w by omega)
        obtain ⟨hyC, hwy⟩ := (mem_nbrsIn G).mp hy
        have hyL : y ∈ colorClassOn V c L :=
          (mem_union.mp (hCsub hyC)).resolve_left fun hyH =>
            hnear.proper w hqV y (mem_filter.mp hyH).1 hwy ((mem_filter.mp hqH).2.trans (mem_filter.mp hyH).2.symm)
        exact card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hyL, hwy⟩⟩
      have hsub : ((A.erase H).erase X).erase H' ⊆ (nbrsIn G (V \ U) w).image c := by
        intro k hk
        obtain ⟨hkH', hk1⟩ := mem_erase.mp hk
        obtain ⟨hkX, hk2⟩ := mem_erase.mp hk1
        obtain ⟨hkH, hkA⟩ := mem_erase.mp hk2
        have hkL : k ≠ L := fun e => hLnotA (e ▸ hkA)
        have hex : ∃ y ∈ colorClassOn V c k, G.Adj w y := by
          by_contra hno; push Not at hno
          exact hqimmov (mem_filter.mpr ⟨hqH, k, hkA, hkH, hno⟩)
        obtain ⟨y, hy, hwy⟩ := hex
        obtain ⟨hyV, hyc⟩ := mem_filter.mp hy
        have hynotU : y ∉ U := by
          intro hm
          rcases mem_union.mp hm with h1 | h2
          · rcases mem_union.mp h1 with h1a | h1b
            · exact hkX (hyc.symm.trans (mem_filter.mp h1a).2)
            · exact hkH' (hyc.symm.trans (mem_filter.mp h1b).2)
          · exact hkL (hyc.symm.trans (mem_filter.mp h2).2)
        exact mem_image.mpr ⟨y, (mem_nbrsIn G).mpr ⟨mem_sdiff.mpr ⟨hyV, hynotU⟩, hwy⟩, hyc⟩
      have h1 : (((A.erase H).erase X).erase H').card ≤ degIn G (V \ U) w :=
        (card_le_card hsub).trans card_image_le
      have h2 := degIn_sdiff G hUsub w
      have h3 := hd w hqV
      have hUdeg : degIn G U w = degIn G (colorClassOn V c X) w +
          degIn G (colorClassOn V c H') w + degIn G (colorClassOn V c L) w := by
        unfold degIn nbrsIn U
        rw [filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisjL),
          filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisjXH')]
      have hcard : (((A.erase H).erase X).erase H').card = r - 4 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hXH'.symm, mem_erase.mpr ⟨hHH'.symm, hH'A⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hXH, hXA⟩), card_erase_of_mem hHA,
          hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin]
        omega
      have hr4 : 4 ≤ r := by
        have h3' : ({X, H, H'} : Finset (Fin r)) ⊆ A :=
          insert_subset hXA (insert_subset hHA (singleton_subset_iff.mpr hH'A))
        have hc := card_le_card h3'
        rw [card_insert_of_notMem (by simp [hXH, hXH']), card_pair hHH'] at hc
        rw [hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin] at hc
        omega
      have hwX2' : degIn G (colorClassOn V c X) w = 2 := hwX2
      omega
    · -- q ≠ w: internal vertex of C ∩ H, so degIn G L q = 2 AND degIn G H' q = 2 AND sees all A \ {H, H'}!
      have hqL2 : degIn G (colorClassOn V c L) q = 2 := by
        obtain ⟨w1, hw1CH, hw1deg, hw1uniq⟩ := hClp.2.2.2
        have hwdeg' : degIn G C w = 1 := hwdeg
        have hw1eq : w1 = w := by
          by_contra hne'
          have h2' : degIn G C w = 2 := hw1uniq w hwCH (Ne.symm hne')
          omega
        have h2 : degIn G C q = 2 := hw1uniq q (mem_inter.mpr ⟨hqC, hqH⟩) (hw1eq.symm ▸ hqw)
        have heq : nbrsIn G C q = nbrsIn G (colorClassOn V c L) q := by
          ext y; simp only [mem_nbrsIn]
          refine ⟨fun ⟨hyC, hadj⟩ => ⟨(mem_union.mp (hCsub hyC)).resolve_left
            (fun hyH => hnear.proper q hqV y (mem_filter.mp hyH).1 hadj
              ((mem_filter.mp hqH).2.trans (mem_filter.mp hyH).2.symm)), hadj⟩,
            fun ⟨hyL, hadj⟩ => ⟨hCcl q hqC y (mem_union_right _ hyL) hadj, hadj⟩⟩
        unfold degIn at h2 ⊢; rw [← heq]; exact h2
      have hdisjH'L : Disjoint (colorClassOn V c H') (colorClassOn V c L) :=
        Finset.disjoint_left.mpr fun a h1 h2 => hH'L ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      set U := colorClassOn V c H' ∪ colorClassOn V c L
      have hUsub : U ⊆ V := union_subset (filter_subset _ _) (filter_subset _ _)
      have hsub : (A.erase H).erase H' ⊆ (nbrsIn G (V \ U) q).image c := by
        intro k hk
        obtain ⟨hkH', hk1⟩ := mem_erase.mp hk
        obtain ⟨hkH, hkA⟩ := mem_erase.mp hk1
        have hkL : k ≠ L := fun e => hLnotA (e ▸ hkA)
        have hex : ∃ y ∈ colorClassOn V c k, G.Adj q y := by
          by_contra hno; push Not at hno
          exact hqimmov (mem_filter.mpr ⟨hqH, k, hkA, hkH, hno⟩)
        obtain ⟨y, hy, hqy⟩ := hex
        obtain ⟨hyV, hyc⟩ := mem_filter.mp hy
        have hynotU : y ∉ U := by
          intro hm
          rcases mem_union.mp hm with h1 | h2
          · exact hkH' (hyc.symm.trans (mem_filter.mp h1).2)
          · exact hkL (hyc.symm.trans (mem_filter.mp h2).2)
        exact mem_image.mpr ⟨y, (mem_nbrsIn G).mpr ⟨mem_sdiff.mpr ⟨hyV, hynotU⟩, hqy⟩, hyc⟩
      have h1 : ((A.erase H).erase H').card ≤ degIn G (V \ U) q :=
        (card_le_card hsub).trans card_image_le
      have h2 := degIn_sdiff G hUsub q
      have h3 := hd q hqV
      have hUdeg : degIn G U q = degIn G (colorClassOn V c H') q + degIn G (colorClassOn V c L) q := by
        unfold degIn nbrsIn U
        rw [filter_union, card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisjH'L)]
      have hcard : ((A.erase H).erase H').card = r - 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hHH'.symm, hH'A⟩), card_erase_of_mem hHA,
          hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin]
        omega
      have hr3 : 3 ≤ r := by
        have h2' : ({H, H'} : Finset (Fin r)) ⊆ A := insert_subset hHA (singleton_subset_iff.mpr hH'A)
        have hc := card_le_card h2'
        rw [card_pair hHH'] at hc
        rw [hAeq, card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin] at hc
        omega
      omega
  exact ⟨hdisjKC, hK'eqK, hagree⟩

/-! ### 7. Dynamic Queue Search (`lem:queueone`) and Complete `b = 1` Phase Solver -/

/-- From a valid access tree `t` on `A = univ.erase L` and failed `shift G V c S L = none`,
the accessible set is exactly `A` and every `L`-vertex meets every accessible class `k ∈ A`. -/
lemma meet_of_valid_shift_none {A : Finset (Fin r)} {S L : Fin r} {c : Fin n → Fin r}
    {t : Tree r} (hnear : Near G V c s S L)
    (ht : Valid A S (AccessTree.edge G V c) t) (hAeq : A = univ.erase L)
    (hsh : shift G V c S L = none) :
    accessibleClasses G V r c S = A ∧
    ∀ x ∈ colorClassOn V c L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c k, G.Adj x y := by
  have hacc := accessibleClasses_spec G V r c S
  have hLnot : L ∉ accessibleClasses G V r c S := (shift_spec G hnear).1.mp hsh
  have hAsub : A ⊆ accessibleClasses G V r c S := by
    suffices ∀ m k, k ∈ A → t.rank k ≤ m → k ∈ accessibleClasses G V r c S from
      fun k hk => this (t.rank k) k hk le_rfl
    intro m
    induction m with
    | zero =>
      intro k hk hrk
      by_cases hkS : k = S
      · exact hkS ▸ hacc.1
      · have := (ht.2 k (mem_erase.mpr ⟨hkS, hk⟩)).2.2; omega
    | succ m ih =>
      intro k hk hrk
      by_cases hkS : k = S
      · exact hkS ▸ hacc.1
      · obtain ⟨hpA, hpedge, hprk⟩ := ht.2 k (mem_erase.mpr ⟨hkS, hk⟩)
        have hpAcc := ih (t.parent k) hpA (by omega)
        by_contra hkNot
        obtain ⟨u, _, hu, hmiss⟩ := (AccessTree.edge_iff G V c k (t.parent k)).mp hpedge
        obtain ⟨w, hw, huw⟩ := hacc.2.1 k hkNot (t.parent k) hpAcc u hu
        exact hmiss w hw huw
  have hAccEq : accessibleClasses G V r c S = A := by
    apply Subset.antisymm _ hAsub
    intro k hk
    rw [hAeq]
    exact mem_erase.mpr ⟨fun e => hLnot (e ▸ hk), mem_univ k⟩
  refine ⟨hAccEq, fun x hx k hk => ?_⟩
  exact hacc.2.1 L hLnot k (hAccEq.symm ▸ hk) x hx

/-- State recorded for each exposed double `u ∈ U`: a near coloring `col` obtained by
valid helper switches and a matching `mate` leaving `u` free. -/
structure QEntry (n r : ℕ) where
  col : Fin n → Fin r
  mate : Map n

abbrev QSaved (n r : ℕ) := Fin n → QEntry n r

/-- Invariant of the dynamic queue search of Lemma 9.2 (`lem:queueone`):
every exposed original double `u ∈ exposed D₀ M₀ T` has a saved state `(col, mate)` where:
- `col` is a valid near coloring preserving `S, X`, nonleaves `I`, and tree `t`,
- `testAllLeaves` failed on `col` (all leaves have balanced paths),
- `Dc.card = D₀.card`, `u ∈ D(col)`, and `mate` is a legal matching of `D(col)` into `X`
  with domain `M₀.used`, leaving `u` free and agreeing with `M₀.mate` on `M₀.used \ T`,
- **Persistence**: for EVERY `z ∈ {u} ∪ (M₀.used \ T).image M₀.mate` and EVERY helper `H`,
  the original helper component `helperComp G V c₀ H L z` is completely untouched in `col`! -/
structure QueueInv (V : Finset (Fin n)) (c₀ : Fin n → Fin r) (A : Finset (Fin r))
    (S L X : Fin r) (t : Tree r) (M₀ : Matching n) (T : Finset (Fin n))
    (saved : QSaved n r) : Prop where
  base : Legal G ((colorClassOn V c₀ L).filter fun y => degIn G (colorClassOn V c₀ X) y = 2)
    (colorClassOn V c₀ X) M₀
  seen : T ⊆ M₀.used
  valid : ∀ u ∈ exposed ((colorClassOn V c₀ L).filter fun y => degIn G (colorClassOn V c₀ X) y = 2) M₀ T,
    let c := (saved u).col
    let m := (saved u).mate
    let TX := colorClassOn V c₀ X
    let D₀ := (colorClassOn V c₀ L).filter fun y => degIn G TX y = 2
    let Dc := (colorClassOn V c L).filter fun y => degIn G TX y = 2
    Near G V c s S L ∧
    (∀ k ∈ insert X (internal A S t), colorClassOn V c k = colorClassOn V c₀ k) ∧
    Valid A S (AccessTree.edge G V c) t ∧
    (∀ x ∈ colorClassOn V c L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c k, G.Adj x y) ∧
    testAllLeaves G (s := s) V c A S L t = none ∧
    Dc.card = D₀.card ∧
    u ∈ Dc ∧
    Legal G Dc TX ⟨M₀.used, m⟩ ∧
    (∀ x ∈ M₀.used, m x ≠ u) ∧
    (∀ x ∈ M₀.used \ T, m x = M₀.mate x) ∧
    (∀ z, (z = u ∨ z ∈ (M₀.used \ T).image M₀.mate) →
      ∀ H ∈ (A \ internal A S t).erase X,
        helperComp G V c H L z = helperComp G V c₀ H L z ∧
        ∀ y ∈ helperComp G V c₀ H L z, c y = c₀ y)

/-- Result of one queue search round from `(c₀, M₀)`: either an equal coloring (`done`),
or a new near coloring with strictly smaller deficiency (`improved`), or exhausted (`stuck`,
proved impossible by `lem:queueone`). -/
inductive QueueRes (n r : ℕ) where
  | done (f : Fin n → Fin r)
  | improved (c' : Fin n → Fin r) (M' : Matching n)
  | stuck

/-- Try advancing from `(c_u, m_u)` with candidate exposed double `w` (either `u` itself or
`helperEnd` after switching helper `H`): check if `w` hits a free target `x ∈ X \ M₀.used`
(immediate improvement!) or hits a fresh matched target `x ∈ M₀.used \ T` (enqueue `M₀.mate x`). -/
def tryCandidate (_V : Finset (Fin n)) (TX : Finset (Fin n)) (M₀ : Matching n)
    (T : Finset (Fin n)) (_c_u : Fin n → Fin r) (_m_u : Map n) (w : Fin n) :
    Option (Fin n × Bool) :=
  match ((nbrsIn G TX w).sort (· ≤ ·)).find? (fun x => decide (x ∉ M₀.used)) with
  | some x => some (x, true)
  | none =>
    match ((nbrsIn G TX w).sort (· ≤ ·)).find? (fun x => decide (x ∈ M₀.used ∧ x ∉ T)) with
    | some x => some (x, false)
    | none => none

/-- One step of the dynamic queue loop: scan exposed `u ∈ U`, test leaving `u` in place and
switching each helper `H ∈ Hs` (checking for direct move from `L` and `testAllLeaves` after
each switch!). -/
def queueStep (V : Finset (Fin n)) (c₀ : Fin n → Fin r) (A : Finset (Fin r))
    (S L X : Fin r) (t : Tree r) (M₀ : Matching n) :
    ℕ → Finset (Fin n) → QSaved n r → QueueRes n r × ℕ
  | 0, _, _ => (.stuck, 0)
  | fuel + 1, T, saved =>
    let TX := colorClassOn V c₀ X
    let D₀ := (colorClassOn V c₀ L).filter fun y => degIn G TX y = 2
    let U := exposed D₀ M₀ T
    let Hs := (A \ internal A S t).erase X
    let checkU : Option (QueueRes n r ⊕ (Fin n × QEntry n r)) :=
      (U.sort (· ≤ ·)).findSome? fun u =>
        let e := saved u
        -- Branch 1: try leaving u in place
        match tryCandidate G V TX M₀ T e.col e.mate u with
        | some (x, true) =>
          some (Sum.inl (.improved e.col ⟨insert x M₀.used, Function.update e.mate x u⟩))
        | some (x, false) =>
          some (Sum.inr (x, ⟨e.col, Function.update e.mate x u⟩))
        | none =>
          -- Branch 2: try switching u's path in each helper H ∈ Hs
          (Hs.sort (· ≤ ·)).findSome? fun H =>
            let C := helperComp G V e.col H L u
            let c' := swapComp H L C e.col
            let w := helperEnd G V e.col H L u
            match shift G V c' S L with
            | some g => some (Sum.inl (.done g))
            | none =>
              match testAllLeaves G (s := s) V c' A S L t with
              | some g => some (Sum.inl (.done g))
              | none =>
                if degIn G TX w ≠ 2 then
                  -- Deficiency strictly decreased! Same matching M₀.used works on D(c') = D(e.col).erase u!
                  some (Sum.inl (.improved c' ⟨M₀.used, e.mate⟩))
                else
                  match tryCandidate G V TX M₀ T c' e.mate w with
                  | some (x, true) =>
                    some (Sum.inl (.improved c' ⟨insert x M₀.used, Function.update e.mate x w⟩))
                  | some (x, false) =>
                    some (Sum.inr (x, ⟨c', Function.update e.mate x w⟩))
                  | none => none
    match checkU with
    | none => (.stuck, 1)
    | some (Sum.inl res) => (res, 1)
    | some (Sum.inr (x, entry)) =>
      let next := queueStep V c₀ A S L X t M₀ fuel (insert x T)
        (Function.update saved (M₀.mate x) entry)
      (next.1, next.2 + 1)

set_option maxHeartbeats 2400000 in
/-- Soundness and non-exhaustion (`lem:queueone`) of `queueStep`:
when `M₀.used.card < D₀.card` and `(others (internal A S t) X).card ≥ 2`, `queueStep`
NEVER returns `.stuck` — it either finishes with an equal coloring or produces a new valid
near coloring + matching with strictly smaller deficiency! -/
theorem queueStep_spec {A : Finset (Fin r)} {S L X : Fin r} {c₀ : Fin n → Fin r}
    {t : Tree r} {M₀ : Matching n}
    (hnear₀ : Near G V c₀ s S L) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (ht₀ : Valid A S (AccessTree.edge G V c₀) t) (hAeq : A = univ.erase L)
    (hX : X ∈ A.erase S) (hXleaf : X ∉ internal A S t)
    (hP : t.parent X ∈ internal A S t)
    (huniq : ∀ y ∈ internal A S t, HasMoveArc G V c₀ X y → y = t.parent X)
    (hge2 : 2 ≤ (others (internal A S t) X).card)
    (hmeet₀ : ∀ x ∈ colorClassOn V c₀ L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c₀ k, G.Adj x y)
    (hfail₀ : testAllLeaves G (s := s) V c₀ A S L t = none)
    (hdef : M₀.used.card < ((colorClassOn V c₀ L).filter fun y => degIn G (colorClassOn V c₀ X) y = 2).card) :
    ∀ (fuel : ℕ) (T : Finset (Fin n)) (saved : QSaved n r),
      QueueInv G (s := s) V c₀ A S L X t M₀ T saved →
      M₀.used.card < fuel + T.card →
      let out := queueStep G (s := s) V c₀ A S L X t M₀ fuel T saved
      out.2 + T.card ≤ M₀.used.card + 1 ∧
      match out.1 with
      | .done g => IsEqualOn G V r g
      | .improved c' M' =>
        let TX := colorClassOn V c₀ X
        let Dc' := (colorClassOn V c' L).filter fun y => degIn G TX y = 2
        Near G V c' s S L ∧
        (∀ k ∈ insert X (internal A S t), colorClassOn V c' k = colorClassOn V c₀ k) ∧
        Valid A S (AccessTree.edge G V c') t ∧
        (∀ x ∈ colorClassOn V c' L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c' k, G.Adj x y) ∧
        testAllLeaves G (s := s) V c' A S L t = none ∧
        Legal G Dc' TX M' ∧
        Dc'.card - M'.used.card <
          ((colorClassOn V c₀ L).filter fun y => degIn G TX y = 2).card - M₀.used.card
      | .stuck => False := by
  have hXA : X ∈ A := (mem_erase.mp hX).2
  have hXS : X ≠ S := (mem_erase.mp hX).1
  have hLnotA : L ∉ A := by rw [hAeq]; exact notMem_erase L univ
  have hXL : X ≠ L := fun e => hLnotA (e ▸ hXA)
  have hAcard2 : 2 ≤ A.card := by
    have : ({S, X} : Finset (Fin r)) ⊆ A := insert_subset ht₀.1 (singleton_subset_iff.mpr hXA)
    exact (card_pair hXS.symm).symm.trans_le (card_le_card this)
  have hSI : S ∈ internal A S t := HelperChoice.root_mem ht₀ hAcard2
  set TX := colorClassOn V c₀ X
  set D₀ := (colorClassOn V c₀ L).filter fun y => degIn G TX y = 2
  set Hs := (A \ internal A S t).erase X
  intro fuel
  induction fuel with
  | zero =>
    intro T saved hinv hfuel
    have := card_le_card hinv.seen
    omega
  | succ fuel ih =>
    intro T saved hinv hfuel
    set U := exposed D₀ M₀ T
    have htry_spec : ∀ (c' : Fin n → Fin r) (m_u : Map n) (w : Fin n) (x : Fin n) (isFree : Bool),
        tryCandidate G V TX M₀ T c' m_u w = some (x, isFree) →
        x ∈ nbrsIn G TX w ∧ (isFree = true → x ∉ M₀.used) ∧ (isFree = false → x ∈ M₀.used ∧ x ∉ T) := by
      intro c' m_u w x isFree ht_eq
      unfold tryCandidate at ht_eq
      cases hf1 : ((nbrsIn G TX w).sort (· ≤ ·)).find? (fun y => decide (y ∉ M₀.used)) with
      | some y =>
        rw [hf1] at ht_eq; cases ht_eq
        exact ⟨(mem_sort _).mp (List.mem_of_find?_eq_some hf1),
          fun _ => of_decide_eq_true (by simpa using List.find?_some hf1), fun h => by cases h⟩
      | none =>
        rw [hf1] at ht_eq
        cases hf2 : ((nbrsIn G TX w).sort (· ≤ ·)).find? (fun y => decide (y ∈ M₀.used ∧ y ∉ T)) with
        | none => rw [hf2] at ht_eq; cases ht_eq
        | some y =>
          rw [hf2] at ht_eq; cases ht_eq
          exact ⟨(mem_sort _).mp (List.mem_of_find?_eq_some hf2),
            (fun h => by cases h), fun _ => of_decide_eq_true (by simpa using List.find?_some hf2)⟩
    have htry_none : ∀ (c' : Fin n → Fin r) (m_u : Map n) (w : Fin n),
        tryCandidate G V TX M₀ T c' m_u w = none → nbrsIn G TX w ⊆ T := by
      intro c' m_u w htn y hy
      unfold tryCandidate at htn
      cases hf1 : ((nbrsIn G TX w).sort (· ≤ ·)).find? (fun x => decide (x ∉ M₀.used)) with
      | some _ => rw [hf1] at htn; cases htn
      | none =>
        rw [hf1] at htn
        have hyM : y ∈ M₀.used := by
          by_contra hnot
          have := List.find?_eq_none.mp hf1 y ((mem_sort _).mpr hy)
          simp [hnot] at this
        cases hf2 : ((nbrsIn G TX w).sort (· ≤ ·)).find? (fun x => decide (x ∈ M₀.used ∧ x ∉ T)) with
        | some _ => rw [hf2] at htn; cases htn
        | none =>
          by_contra hyT
          have := List.find?_eq_none.mp hf2 y ((mem_sort _).mpr hy)
          simp [hyM, hyT] at this
    have hpatch_legal : ∀ (Dc' : Finset (Fin n)) (m : Map n) (w x : Fin n),
        Legal G Dc' TX ⟨M₀.used, m⟩ → w ∈ Dc' → (∀ y ∈ M₀.used, m y ≠ w) →
        x ∈ nbrsIn G TX w → Legal G Dc' TX ⟨insert x M₀.used, Function.update m x w⟩ := by
      intro Dc' m w x hL hw hfree hx
      obtain ⟨hxTX, hwx⟩ := (mem_nbrsIn G).mp hx
      refine ⟨insert_subset hxTX hL.sub, ?_, ?_⟩
      · intro y hy
        dsimp only
        by_cases hyx : y = x
        · subst y; rw [Function.update_self]; exact ⟨hw, hwx⟩
        · rw [Function.update_of_ne hyx]; exact hL.hits y ((mem_insert.mp hy).resolve_left hyx)
      · intro y hy z hz e
        dsimp only at e
        by_cases hyx : y = x
        · subst y; by_contra hxz
          rw [Function.update_self, Function.update_of_ne (Ne.symm hxz)] at e
          exact hfree z ((mem_insert.mp hz).resolve_left (Ne.symm hxz)) e.symm
        · have hy' := (mem_insert.mp hy).resolve_left hyx
          rw [Function.update_of_ne hyx] at e
          by_cases hzx : z = x
          · subst z; rw [Function.update_self] at e; exact (hfree y hy' e).elim
          · rw [Function.update_of_ne hzx] at e
            exact hL.inj hy' ((mem_insert.mp hz).resolve_left hzx) e
    have hextend_inv : ∀ (c' : Fin n → Fin r) (m : Map n) (w x : Fin n),
        let Dc' := (colorClassOn V c' L).filter fun y => degIn G TX y = 2
        Near G V c' s S L →
        (∀ k ∈ insert X (internal A S t), colorClassOn V c' k = colorClassOn V c₀ k) →
        Valid A S (AccessTree.edge G V c') t →
        (∀ a ∈ colorClassOn V c' L, ∀ k ∈ A, ∃ b ∈ colorClassOn V c' k, G.Adj a b) →
        testAllLeaves G (s := s) V c' A S L t = none →
        Dc'.card = D₀.card →
        w ∈ Dc' → Legal G Dc' TX ⟨M₀.used, m⟩ →
        (∀ y ∈ M₀.used, m y ≠ w) → (∀ y ∈ M₀.used \ T, m y = M₀.mate y) →
        (∀ z ∈ (M₀.used \ T).image M₀.mate, ∀ H ∈ Hs,
          helperComp G V c' H L z = helperComp G V c₀ H L z ∧
          ∀ y ∈ helperComp G V c₀ H L z, c' y = c₀ y) →
        x ∈ nbrsIn G TX w → x ∈ M₀.used → x ∉ T →
        QueueInv G (s := s) V c₀ A S L X t M₀ (insert x T)
          (Function.update saved (M₀.mate x) ⟨c', Function.update m x w⟩) := by
      intro c' m w x Dc' hn' hfix' ht' hmt' htl' hcard' hw' hLeg' hfree' hsame' hpers' hxN hxM hxnotT
      have hmx_eq : m x = M₀.mate x := hsame' x (mem_sdiff.mpr ⟨hxM, hxnotT⟩)
      have hmx_new : M₀.mate x ≠ w := hmx_eq ▸ hfree' x hxM
      have hprev : ∀ v ∈ exposed D₀ M₀ (insert x T), v ≠ M₀.mate x → v ∈ U := by
        intro v hv hne
        refine mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun e => ?_⟩
        obtain ⟨y, hy, hvy⟩ := mem_image.mp e
        have hyx : y ≠ x := fun he => hne (he ▸ hvy).symm
        exact (mem_sdiff.mp hv).2 (mem_image.mpr ⟨y, mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
          fun h' => (mem_sdiff.mp hy).2 ((mem_insert.mp h').resolve_left hyx)⟩, hvy⟩)
      have hsub_sdiff : M₀.used \ insert x T ⊆ M₀.used \ T :=
        fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (mem_insert_of_mem h)⟩
      refine ⟨hinv.base, insert_subset hxM hinv.seen, fun v hv => ?_⟩
      by_cases hvx : v = M₀.mate x
      · subst hvx
        simp only [Function.update_self]
        have hLeg2 := hpatch_legal Dc' m w x hLeg' hw' hfree' hxN
        rw [insert_eq_of_mem hxM] at hLeg2
        have hmx_in_Dc' : M₀.mate x ∈ Dc' := hmx_eq ▸ (hLeg'.hits x hxM).1
        refine ⟨hn', hfix', ht', hmt', htl', hcard', hmx_in_Dc', hLeg2, ?_, ?_, ?_⟩
        · intro y hy
          by_cases hyx : y = x
          · subst y; rw [Function.update_self]; exact hmx_new.symm
          · rw [Function.update_of_ne hyx, ← hmx_eq]
            exact fun e => hyx (hLeg'.inj hy hxM e)
        · intro y hy
          have hyx : y ≠ x := fun e => (mem_sdiff.mp hy).2 (e ▸ mem_insert_self x T)
          rw [Function.update_of_ne hyx]
          exact hsame' y (hsub_sdiff hy)
        · intro z hz H hH
          rcases hz with rfl | hz'
          · exact hpers' (M₀.mate x) (mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hxM, hxnotT⟩, rfl⟩) H hH
          · exact hpers' z (Finset.image_subset_image hsub_sdiff hz') H hH
      · simp only [Function.update_of_ne hvx]
        have hvu := hinv.valid v (hprev v hv hvx)
        refine ⟨hvu.1, hvu.2.1, hvu.2.2.1, hvu.2.2.2.1, hvu.2.2.2.2.1, hvu.2.2.2.2.2.1,
          hvu.2.2.2.2.2.2.1, hvu.2.2.2.2.2.2.2.1, hvu.2.2.2.2.2.2.2.2.1,
          fun y hy => hvu.2.2.2.2.2.2.2.2.2.1 y (hsub_sdiff hy),
          fun z hz H hH => hvu.2.2.2.2.2.2.2.2.2.2 z (hz.imp_right (Finset.image_subset_image hsub_sdiff ·)) H hH⟩
    unfold queueStep
    dsimp only
    set checkU : Option (QueueRes n r ⊕ (Fin n × QEntry n r)) :=
      (U.sort (· ≤ ·)).findSome? fun u =>
        let e := saved u
        match tryCandidate G V TX M₀ T e.col e.mate u with
        | some (x, true) =>
          some (Sum.inl (.improved e.col ⟨insert x M₀.used, Function.update e.mate x u⟩))
        | some (x, false) =>
          some (Sum.inr (x, ⟨e.col, Function.update e.mate x u⟩))
        | none =>
          (Hs.sort (· ≤ ·)).findSome? fun H =>
            let C := helperComp G V e.col H L u
            let c' := swapComp H L C e.col
            let w := helperEnd G V e.col H L u
            match shift G V c' S L with
            | some g => some (Sum.inl (.done g))
            | none =>
              match testAllLeaves G (s := s) V c' A S L t with
              | some g => some (Sum.inl (.done g))
              | none =>
                if degIn G TX w ≠ 2 then
                  some (Sum.inl (.improved c' ⟨M₀.used, e.mate⟩))
                else
                  match tryCandidate G V TX M₀ T c' e.mate w with
                  | some (x, true) =>
                    some (Sum.inl (.improved c' ⟨insert x M₀.used, Function.update e.mate x w⟩))
                  | some (x, false) =>
                    some (Sum.inr (x, ⟨c', Function.update e.mate x w⟩))
                  | none => none
    cases hchk : checkU with
    | some ans =>
      obtain ⟨u, hu_mem, hu_res⟩ := List.exists_of_findSome?_eq_some hchk
      have huU : u ∈ U := (mem_sort _).mp hu_mem
      have huV := hinv.valid u huU
      obtain ⟨hn_u, hfix_u, ht_u, hmt_u, htl_u, hcard_u, huDc, hLeg_u, hfree_u, hsame_u, hpers_u⟩ := huV
      have hTX_u : colorClassOn V (saved u).col X = TX := hfix_u X (mem_insert_self X _)
      dsimp only at hu_res
      cases htc1 : tryCandidate G V TX M₀ T (saved u).col (saved u).mate u with
      | some p =>
        rcases p with ⟨x, isFree⟩
        obtain ⟨hxN, hxFree, hxFresh⟩ := htry_spec _ _ u x isFree htc1
        cases isFree with
        | true =>
          rw [htc1] at hu_res; cases hu_res; dsimp only
          have hxnotM := hxFree rfl
          refine ⟨by have := card_le_card hinv.seen; omega, ?_⟩
          refine ⟨hn_u, hfix_u, ht_u, hmt_u, htl_u,
            hpatch_legal _ _ u x hLeg_u huDc hfree_u hxN, ?_⟩
          change ((colorClassOn V (saved u).col L).filter fun y => degIn G TX y = 2).card -
            (insert x M₀.used).card < D₀.card - M₀.used.card
          rw [card_insert_of_notMem hxnotM]
          have hc' : ((colorClassOn V (saved u).col L).filter fun y => degIn G TX y = 2).card = D₀.card := hcard_u
          have hdef' : M₀.used.card < D₀.card := hdef
          omega
        | false =>
          rw [htc1] at hu_res; cases hu_res; dsimp only
          obtain ⟨hxM, hxnotT⟩ := hxFresh rfl
          have hinv' := hextend_inv (saved u).col (saved u).mate u x hn_u hfix_u ht_u hmt_u htl_u
            hcard_u huDc hLeg_u hfree_u hsame_u (fun z hz => hpers_u z (Or.inr hz)) hxN hxM hxnotT
          have hTcard : (insert x T).card = T.card + 1 := card_insert_of_notMem hxnotT
          have hrec := ih (insert x T) (Function.update saved (M₀.mate x) ⟨(saved u).col, Function.update (saved u).mate x u⟩)
            hinv' (by omega)
          dsimp only at hrec
          exact ⟨by omega, hrec.2⟩
      | none =>
        rw [htc1] at hu_res
        obtain ⟨H, hH_mem, hH_res⟩ := List.exists_of_findSome?_eq_some hu_res
        have hHHs : H ∈ Hs := (mem_sort _).mp hH_mem
        have hHX : H ≠ X := (mem_erase.mp hHHs).1
        have hHA : H ∈ A := (mem_sdiff.mp (mem_erase.mp hHHs).2).1
        have hHnotI : H ∉ internal A S t := (mem_sdiff.mp (mem_erase.mp hHHs).2).2
        have hHS : H ≠ S := fun e => hHnotI (e ▸ hSI)
        have hHL : H ≠ L := fun e => hLnotA (e ▸ hHA)
        have hHEr : H ∈ A.erase S := mem_erase.mpr ⟨hHS, hHA⟩
        have hHfail_u : testLeaf G (s := s) V (saved u).col A S L t H = none :=
          List.findSome?_eq_none_iff.mp htl_u H ((mem_sort _).mpr (mem_erase.mp hHHs).2)
        obtain ⟨huL_u, hudX_u⟩ := mem_filter.mp huDc
        have hudX_u' : degIn G (colorClassOn V (saved u).col X) u = 2 := by rw [hTX_u]; exact hudX_u
        set C := helperComp G V (saved u).col H L u
        set c' := swapComp H L C (saved u).col
        set w := helperEnd G V (saved u).col H L u
        obtain ⟨hwCH, _, hn', hOther', _, ht', hD'eq⟩ :=
          swapComp_spec G hn_u hd ht_u hAeq hX hHEr hHnotI hHX.symm hmt_u hHfail_u huL_u hudX_u'
        rw [hTX_u] at hD'eq
        cases hsh : shift G V c' S L with
        | some g =>
          rw [hsh] at hH_res; cases hH_res; dsimp only
          exact ⟨by have := card_le_card hinv.seen; omega, (shift_spec G hn').2 g hsh⟩
        | none =>
          rw [hsh] at hH_res
          have hmt' := (meet_of_valid_shift_none G hn' ht' hAeq hsh).2
          cases htl' : testAllLeaves G (s := s) V c' A S L t with
          | some g =>
            rw [htl'] at hH_res; cases hH_res; dsimp only
            exact ⟨by have := card_le_card hinv.seen; omega,
              (testAllLeaves_spec G hn' ht' hAcard2 hLnotA).1 g htl'⟩
          | none =>
            rw [htl'] at hH_res
            have hfix' : ∀ k ∈ insert X (internal A S t), colorClassOn V c' k = colorClassOn V c₀ k := by
              intro k hk
              have hkH : k ≠ H := fun e => (mem_insert.mp (e ▸ hk)).elim hHX hHnotI
              have hkL : k ≠ L := fun e => (mem_insert.mp (e ▸ hk)).elim hXL.symm fun h =>
                hLnotA (by obtain ⟨z, hz, rfl⟩ := mem_image.mp h; exact (ht₀.2 z hz).1)
              exact (hOther' k hkH hkL).trans (hfix_u k hk)
            set Dc_u := (colorClassOn V (saved u).col L).filter fun y => degIn G TX y = 2
            set Dc' := (colorClassOn V c' L).filter fun y => degIn G TX y = 2
            have hLeg_erase : Legal G (Dc_u.erase u) TX ⟨M₀.used, (saved u).mate⟩ :=
              ⟨hLeg_u.sub, fun y hy => ⟨mem_erase.mpr ⟨hfree_u y hy, (hLeg_u.hits y hy).1⟩, (hLeg_u.hits y hy).2⟩,
                hLeg_u.inj⟩
            by_cases hwne2 : degIn G TX w ≠ 2
            · rw [ite_eq_left hwne2] at hH_res; cases hH_res; dsimp only
              have hDc'eq : Dc' = Dc_u.erase u := by
                have h2 : ¬ degIn G TX w = 2 := hwne2
                change ((colorClassOn V c' L).filter fun y => degIn G TX y = 2) =
                  if degIn G TX w = 2 then insert w (Dc_u.erase u) else Dc_u.erase u at hD'eq
                unfold Dc'; rw [hD'eq, ite_eq_right h2]
              have hDc'card : Dc'.card = D₀.card - 1 := by
                rw [hDc'eq, card_erase_of_mem huDc, hcard_u]
              refine ⟨by have := card_le_card hinv.seen; omega, ?_⟩
              refine ⟨hn', hfix', ht', hmt', htl',
                (show Legal G Dc' TX ⟨M₀.used, (saved u).mate⟩ by rw [hDc'eq]; exact hLeg_erase), ?_⟩
              have hdef' : M₀.used.card < D₀.card := hdef
              change Dc'.card - M₀.used.card < D₀.card - M₀.used.card
              rw [hDc'card]; omega
            · rw [ite_eq_right hwne2] at hH_res
              push Not at hwne2
              have hDc'eq : Dc' = insert w (Dc_u.erase u) := by
                change ((colorClassOn V c' L).filter fun y => degIn G TX y = 2) =
                  if degIn G TX w = 2 then insert w (Dc_u.erase u) else Dc_u.erase u at hD'eq
                unfold Dc'; rw [hD'eq, ite_eq_left hwne2]
              have hwnotL : w ∉ colorClassOn V (saved u).col L := fun hwL =>
                hHL ((mem_filter.mp (mem_inter.mp hwCH).2).2.symm.trans (mem_filter.mp hwL).2)
              have hwnotDc : w ∉ Dc_u := fun h => hwnotL (mem_filter.mp h).1
              have hwnotEr : w ∉ Dc_u.erase u := fun h => hwnotDc (mem_erase.mp h).2
              have hw_in_Dc' : w ∈ Dc' := by rw [hDc'eq]; exact mem_insert_self w _
              have hDc'card : Dc'.card = D₀.card := by
                rw [hDc'eq, card_insert_of_notMem hwnotEr, card_erase_of_mem huDc]
                have hpos : 1 ≤ Dc_u.card := card_pos.mpr ⟨u, huDc⟩
                have hc_u : Dc_u.card = D₀.card := hcard_u
                omega
              have hLeg_c' : Legal G Dc' TX ⟨M₀.used, (saved u).mate⟩ :=
                ⟨hLeg_erase.sub, fun y hy => ⟨by rw [hDc'eq]; exact mem_insert_of_mem (hLeg_erase.hits y hy).1,
                  (hLeg_erase.hits y hy).2⟩, hLeg_erase.inj⟩
              have hfree_w : ∀ y ∈ M₀.used, (saved u).mate y ≠ w := fun y hy e =>
                hwnotDc (e ▸ (hLeg_u.hits y hy).1)
              cases htc2 : tryCandidate G V TX M₀ T c' (saved u).mate w with
              | none => rw [htc2] at hH_res; cases hH_res
              | some p =>
                rcases p with ⟨x, isFree⟩
                obtain ⟨hxN, hxFree, hxFresh⟩ := htry_spec _ _ w x isFree htc2
                cases isFree with
                | true =>
                  rw [htc2] at hH_res; cases hH_res; dsimp only
                  have hxnotM := hxFree rfl
                  refine ⟨by have := card_le_card hinv.seen; omega, ?_⟩
                  refine ⟨hn', hfix', ht', hmt', htl',
                    hpatch_legal Dc' (saved u).mate w x hLeg_c' hw_in_Dc' hfree_w hxN, ?_⟩
                  have hdef' : M₀.used.card < D₀.card := hdef
                  change Dc'.card - (insert x M₀.used).card < D₀.card - M₀.used.card
                  rw [card_insert_of_notMem hxnotM, hDc'card]; omega
                | false =>
                  rw [htc2] at hH_res; cases hH_res; dsimp only
                  obtain ⟨hxM, hxnotT⟩ := hxFresh rfl
                  -- Prove persistence on (M₀.used \ T).image M₀.mate using switch_preserves_comp!
                  have hpers' : ∀ z ∈ (M₀.used \ T).image M₀.mate, ∀ H' ∈ Hs,
                      helperComp G V c' H' L z = helperComp G V c₀ H' L z ∧
                      ∀ y ∈ helperComp G V c₀ H' L z, c' y = c₀ y := by
                    intro z hz H' hH'
                    obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hz
                    have hy0M := (mem_sdiff.mp hy0).1
                    have hzEq : (saved u).mate y0 = M₀.mate y0 := hsame_u y0 hy0
                    have hzDc_u : M₀.mate y0 ∈ Dc_u := hzEq ▸ (hLeg_u.hits y0 hy0M).1
                    have huz : u ≠ M₀.mate y0 := fun e => hfree_u y0 hy0M (hzEq.trans e.symm)
                    have hH'X : H' ≠ X := (mem_erase.mp hH').1
                    have hH'A : H' ∈ A := (mem_sdiff.mp (mem_erase.mp hH').2).1
                    have hH'notI : H' ∉ internal A S t := (mem_sdiff.mp (mem_erase.mp hH').2).2
                    have hH'S : H' ≠ S := fun e => hH'notI (e ▸ hSI)
                    have hH'Er : H' ∈ A.erase S := mem_erase.mpr ⟨hH'S, hH'A⟩
                    have hH'fail_u : testLeaf G (s := s) V (saved u).col A S L t H' = none :=
                      List.findSome?_eq_none_iff.mp htl_u H' ((mem_sort _).mpr (mem_erase.mp hH').2)
                    have hH'fail_c' : testLeaf G (s := s) V c' A S L t H' = none :=
                      List.findSome?_eq_none_iff.mp htl' H' ((mem_sort _).mpr (mem_erase.mp hH').2)
                    obtain ⟨hzL_u, hzdX_u⟩ := mem_filter.mp hzDc_u
                    have hzdX_u' : degIn G (colorClassOn V (saved u).col X) (M₀.mate y0) = 2 := by
                      rw [hTX_u]; exact hzdX_u
                    have hwX2' : degIn G (colorClassOn V (saved u).col X) w = 2 := by rw [hTX_u]; exact hwne2
                    obtain ⟨_, hcomp1, hcol1⟩ := switch_preserves_comp G hn_u hd ht_u hAeq hX hHEr hHnotI
                      hHX.symm hH'Er hH'notI hH'X.symm hmt_u hHfail_u hH'fail_u huL_u hudX_u'
                      hzL_u hzdX_u' huz hmt' hH'fail_c' hwX2'
                    obtain ⟨hcomp0, hcol0⟩ := hpers_u (M₀.mate y0) (Or.inr hz) H' hH'
                    exact ⟨hcomp1.trans hcomp0, fun a ha => (hcol1 a (hcomp0.symm ▸ ha)).trans (hcol0 a ha)⟩
                  have hinv' := hextend_inv c' (saved u).mate w x hn' hfix' ht' hmt' htl'
                    hDc'card hw_in_Dc' hLeg_c' hfree_w hsame_u hpers' hxN hxM hxnotT
                  have hTcard : (insert x T).card = T.card + 1 := card_insert_of_notMem hxnotT
                  have hrec := ih (insert x T)
                    (Function.update saved (M₀.mate x) ⟨c', Function.update (saved u).mate x w⟩)
                    hinv' (by omega)
                  dsimp only at hrec
                  exact ⟨by omega, hrec.2⟩
    | none =>
      dsimp only
      refine ⟨by have := card_le_card hinv.seen; omega, ?_⟩
      exfalso
      have hTsubX : T ⊆ TX := Subset.trans hinv.seen hinv.base.sub
      have hU_more : T.card < U.card := by
        have hi : Set.InjOn M₀.mate (↑(M₀.used \ T) : Set (Fin n)) :=
          fun x hx y hy e => hinv.base.inj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 e
        have hs : (M₀.used \ T).image M₀.mate ⊆ D₀ := by
          intro v hv; obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
          exact (hinv.base.hits x (mem_sdiff.mp hx).1).1
        have h1 := card_le_card hinv.seen
        have h2 := card_le_card hs
        rw [card_image_iff.mpr hi, card_sdiff_of_subset hinv.seen] at h2
        have hUeq : U.card = D₀.card - (M₀.used.card - T.card) := by
          unfold U exposed
          rw [card_sdiff_of_subset hs, card_image_iff.mpr hi, card_sdiff_of_subset hinv.seen]
        omega
      have hsel := HelperChoice.select_spec G V c₀ hd hTsubX hXleaf hP huniq hge2 S
      set j := HelperChoice.select G V c₀ (others (internal A S t) X) T S
      obtain ⟨hjOth, hjSmall⟩ := hsel
      by_cases hjL : j = L
      · have hUsub : U ⊆ colorClassOn (candidates G V T) c₀ L := by
          intro u hu
          have hnone_u := List.findSome?_eq_none_iff.mp hchk u ((mem_sort _).mpr hu)
          dsimp only at hnone_u
          have htry1 : tryCandidate G V TX M₀ T (saved u).col (saved u).mate u = none := by
            cases htc : tryCandidate G V TX M₀ T (saved u).col (saved u).mate u with
            | none => rfl
            | some p => rcases p with ⟨x, b⟩; cases b <;> rw [htc] at hnone_u <;> simp at hnone_u
          have hsubT := htry_none _ _ u htry1
          obtain ⟨huL0, hud2⟩ := mem_filter.mp (mem_sdiff.mp hu).1
          have hdegT : 2 ≤ degIn G T u := hud2.ge.trans (card_le_card (show nbrsIn G TX u ⊆ nbrsIn G T u from
            fun x hx => (mem_nbrsIn G).mpr ⟨hsubT hx, ((mem_nbrsIn G).mp hx).2⟩))
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp huL0).1, hdegT⟩, (mem_filter.mp huL0).2⟩
        rw [hjL] at hjSmall
        exact (Nat.not_lt.mpr ((card_le_card hUsub).trans hjSmall)) hU_more
      · have hjHs : j ∈ Hs := by
          have hjA : j ∈ A := by rw [hAeq]; exact mem_erase.mpr ⟨hjL, mem_univ j⟩
          have hjnot : j ∉ insert X (internal A S t) := (mem_sdiff.mp hjOth).2
          exact mem_erase.mpr ⟨fun e => hjnot (mem_insert.mpr (Or.inl e)),
            mem_sdiff.mpr ⟨hjA, fun e => hjnot (mem_insert.mpr (Or.inr e))⟩⟩
        have hjA : j ∈ A := (mem_sdiff.mp (mem_erase.mp hjHs).2).1
        have hjnotI : j ∉ internal A S t := (mem_sdiff.mp (mem_erase.mp hjHs).2).2
        have hjS : j ≠ S := fun e => hjnotI (e ▸ hSI)
        have hjErS : j ∈ A.erase S := mem_erase.mpr ⟨hjS, hjA⟩
        have hXj : X ≠ j := (mem_erase.mp hjHs).1.symm
        have hjfail₀ : testLeaf G (s := s) V c₀ A S L t j = none :=
          List.findSome?_eq_none_iff.mp hfail₀ j ((mem_sort _).mpr (mem_erase.mp hjHs).2)
        let endMap : Fin n → Fin n := fun u => helperEnd G V c₀ j L u
        have hmaps : U.image endMap ⊆ colorClassOn (candidates G V T) c₀ j := by
          intro y hy
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
          have hnone_u := List.findSome?_eq_none_iff.mp hchk u ((mem_sort _).mpr hu)
          dsimp only at hnone_u
          have htry1 : tryCandidate G V TX M₀ T (saved u).col (saved u).mate u = none := by
            cases htc : tryCandidate G V TX M₀ T (saved u).col (saved u).mate u with
            | none => rfl
            | some p => rcases p with ⟨x, b⟩; cases b <;> rw [htc] at hnone_u <;> simp at hnone_u
          rw [htry1] at hnone_u
          have hnone_j := List.findSome?_eq_none_iff.mp hnone_u j ((mem_sort _).mpr hjHs)
          have huV := hinv.valid u hu
          obtain ⟨hcomp_eq, hcol_eq⟩ := huV.2.2.2.2.2.2.2.2.2.2 u (Or.inl rfl) j hjHs
          have hend_eq : helperEnd G V (saved u).col j L u = endMap u := by
            unfold helperEnd endMap
            dsimp only
            rw [hcomp_eq]
            have hce : helperComp G V c₀ j L u ∩ colorClassOn V (saved u).col j =
                helperComp G V c₀ j L u ∩ colorClassOn V c₀ j := by
              ext a; simp only [mem_inter, colorClassOn, mem_filter]
              exact and_congr_right fun ha => and_congr_right fun _ => by rw [hcol_eq a ha]
            rw [hce]; rfl
          set c' := swapComp j L (helperComp G V (saved u).col j L u) (saved u).col
          cases hsh : shift G V c' S L with
          | some _ => rw [hsh] at hnone_j; simp at hnone_j
          | none =>
            rw [hsh] at hnone_j
            cases htl : testAllLeaves G (s := s) V c' A S L t with
            | some _ => rw [htl] at hnone_j; simp at hnone_j
            | none =>
              rw [htl] at hnone_j
              by_cases hw2 : degIn G TX (helperEnd G V (saved u).col j L u) ≠ 2
              · rw [ite_eq_left hw2] at hnone_j; simp at hnone_j
              · rw [ite_eq_right hw2] at hnone_j
                push Not at hw2
                have htry2 : tryCandidate G V TX M₀ T c' (saved u).mate
                    (helperEnd G V (saved u).col j L u) = none := by
                  cases htc2 : tryCandidate G V TX M₀ T c' (saved u).mate
                      (helperEnd G V (saved u).col j L u) with
                  | none => rfl
                  | some p => rcases p with ⟨x, b⟩; cases b <;> rw [htc2] at hnone_j <;> simp at hnone_j
                have hsubT := htry_none _ _ _ htry2
                rw [hend_eq] at hw2 hsubT
                obtain ⟨huL0, hud2⟩ := mem_filter.mp (mem_sdiff.mp hu).1
                obtain ⟨hwCj, _, _, _, _, _, _⟩ :=
                  swapComp_spec G hnear₀ hd ht₀ hAeq hX hjErS hjnotI hXj hmeet₀ hjfail₀ huL0 hud2
                have hwj := (mem_inter.mp hwCj).2
                have hdegT : 2 ≤ degIn G T (endMap u) := hw2.ge.trans (card_le_card
                  (show nbrsIn G TX (endMap u) ⊆ nbrsIn G T (endMap u) from
                    fun x hx => (mem_nbrsIn G).mpr ⟨hsubT hx, ((mem_nbrsIn G).mp hx).2⟩))
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hwj).1, hdegT⟩, (mem_filter.mp hwj).2⟩
        have hinj : Set.InjOn endMap (↑U : Set (Fin n)) := by
          intro u₁ hu₁ u₂ hu₂ heq
          obtain ⟨hu₁L, hu₁d2⟩ := mem_filter.mp (mem_sdiff.mp hu₁).1
          obtain ⟨hu₂L, hu₂d2⟩ := mem_filter.mp (mem_sdiff.mp hu₂).1
          set C₁ := helperComp G V c₀ j L u₁
          set C₂ := helperComp G V c₀ j L u₂
          obtain ⟨hC₁sub, hu₁C₁, _, hC₁conn⟩ := helperComp_spec G (H := j) (L := L) hu₁L
          obtain ⟨hC₂sub, hu₂C₂, hC₂cl, _⟩ := helperComp_spec G (H := j) (L := L) hu₂L
          have hw₁C₁ : endMap u₁ ∈ C₁ := (mem_inter.mp
            (swapComp_spec G hnear₀ hd ht₀ hAeq hX hjErS hjnotI hXj hmeet₀ hjfail₀ hu₁L hu₁d2).1).1
          have hw₂C₂ : endMap u₂ ∈ C₂ := (mem_inter.mp
            (swapComp_spec G hnear₀ hd ht₀ hAeq hX hjErS hjnotI hXj hmeet₀ hjfail₀ hu₂L hu₂d2).1).1
          have hw₁C₂ : endMap u₁ ∈ C₂ := heq ▸ hw₂C₂
          have hstay : ∀ a b, ReachIn G C₁ a b → a ∈ C₂ → b ∈ C₂ := by
            intro a b hr
            induction hr with
            | refl _ => exact id
            | step _ hqC₁ hadj ih =>
              intro haC₂
              exact hC₂cl _ (ih haC₂) _ (hC₁sub hqC₁) hadj
          have hu₁C₂ : u₁ ∈ C₂ := hstay (endMap u₁) u₁ (hC₁conn _ hw₁C₁ _ hu₁C₁) hw₁C₂
          by_contra hne
          -- By lem_largepath on C₂, u₁ ∈ C₂ ∩ L with u₁ ≠ u₂ has degIn C₂ u₁ = 2, hence degIn j u₁ = 2!
          have hdisj : Disjoint (colorClassOn V c₀ j) (colorClassOn V c₀ L) :=
            disjoint_left.mpr fun a h1 h2 => hjL ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
          have hTi : IsIndep G (colorClassOn V c₀ j) := fun a ha b hb hadj =>
            hnear₀.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hadj
              ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
          have hLi : IsIndep G (colorClassOn V c₀ L) := fun a ha b hb hadj =>
            hnear₀.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hadj
              ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
          have hu₂dj : degIn G (colorClassOn V c₀ j) u₂ = 1 :=
            double_deg_other G hd hAeq hXA hjA hXj hmeet₀ hu₂L hu₂d2
          have hlp := lem_largepath G hdisj hTi hLi (by rw [hnear₀.full j hjS hjL, hnear₀.long])
            (fun y hy => long_deg_in_leaf G hnear₀ hd hAeq hjA hmeet₀ hy)
            (movable_sub G V c₀ A j) (movable_nonempty_of_valid G ht₀ hjErS)
            (fun x hx => immov_deg_in_long G hd hAeq hjA hx)
            (fun m hm => (hnear₀.full j hjS hjL).symm ▸ (testLeaf_spec G hnear₀ ht₀ hLnotA hjErS hjnotI).2 hjfail₀ m hm)
            hC₂sub hC₂cl (helperComp_spec G (H := j) (L := L) hu₂L).2.2.2 hu₂C₂ hu₂L hu₂dj
          have hu₁C₂2 : degIn G C₂ u₁ = 2 := hlp.2.2.1 u₁ (mem_inter.mpr ⟨hu₁C₂, hu₁L⟩) hne
          have hne_eq : nbrsIn G C₂ u₁ = nbrsIn G (colorClassOn V c₀ j) u₁ := by
            ext y; simp only [mem_nbrsIn]
            refine ⟨fun ⟨hyC, hadj⟩ => ⟨(mem_union.mp (hC₂sub hyC)).resolve_right
              (fun hyL => hLi u₁ hu₁L y hyL hadj), hadj⟩,
              fun ⟨hyj, hadj⟩ => ⟨hC₂cl u₁ hu₁C₂ y (mem_union_left _ hyj) hadj, hadj⟩⟩
          have hu₁dj1 := double_deg_other G hd hAeq hXA hjA hXj hmeet₀ hu₁L hu₁d2
          unfold degIn at hu₁C₂2 hu₁dj1; rw [hne_eq] at hu₁C₂2; omega
        have hcard := card_le_card hmaps
        rw [card_image_iff.mpr hinj] at hcard
        exact (Nat.not_lt.mpr (hcard.trans hjSmall)) hU_more

/-! ### 8. Complete Outer Deficiency-Decrease Loop & Full `b = 1` Solver -/

/-- Repeatedly run `queueStep`, strictly decreasing `Dc.card - M.used.card` at every round
until an equal coloring is returned. -/
def solveOneInaccLoop (V : Finset (Fin n)) (A : Finset (Fin r))
    (S L X : Fin r) (t : Tree r) :
    ℕ → (Fin n → Fin r) → Matching n → (Fin n → Fin r) × ℕ
  | 0, c, _ => (c, 0)
  | fuel + 1, c, M =>
    let res := queueStep G (s := s) V c A S L X t M (M.used.card + 1) ∅ (fun _ => ⟨c, M.mate⟩)
    match res.1 with
    | .done g => (g, res.2)
    | .improved c' M' =>
      let next := solveOneInaccLoop V A S L X t fuel c' M'
      (next.1, res.2 + next.2)
    | .stuck => (c, res.2)

/-- Full Section 9.2 solver for `b = 1` (`r ≥ 4`, `Δ ≤ r`, `FixedPhase.colors G V c S = {L}`):
adjusts the access tree to have at least two leaves, routes to a terminal leaf `X`, tests all
leaves, and runs the dynamic queue loop to obtain an equal `r`-coloring of `V`. -/
def solveOneInacc (V : Finset (Fin n)) (c : Fin n → Fin r) (S L : Fin r) :
    (Fin n → Fin r) × ℕ :=
  let adj := adjustTree G V c S L
  match adj.1 with
  | some g => (g, 1)
  | none =>
    let c1 := adj.2.1
    let S1 := adj.2.2.1
    let t1 := adj.2.2.2
    let A := univ.erase L
    let rt := LeafRouting.route A S1 (AccessTree.edge G V c1) A.card t1
    let t2 := rt.1
    let X := rt.2.1
    match testAllLeaves G (s := s) V c1 A S1 L t2 with
    | some g => (g, 1)
    | none =>
      let res := solveOneInaccLoop G (s := s) V A S1 L X t2 (s + 2) c1 ⟨∅, id⟩
      (res.1, res.2 + 1)

theorem solveOneInaccLoop_spec {A : Finset (Fin r)} {S L X : Fin r} {t : Tree r}
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hAeq : A = univ.erase L)
    (hX : X ∈ A.erase S) (hXleaf : X ∉ internal A S t)
    (hP : t.parent X ∈ internal A S t)
    (hge2 : 2 ≤ (others (internal A S t) X).card) :
    ∀ (fuel : ℕ) (c : Fin n → Fin r) (M : Matching n),
      Near G V c s S L →
      Valid A S (AccessTree.edge G V c) t →
      (∀ y ∈ internal A S t, HasMoveArc G V c X y → y = t.parent X) →
      (∀ x ∈ colorClassOn V c L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c k, G.Adj x y) →
      testAllLeaves G (s := s) V c A S L t = none →
      Legal G ((colorClassOn V c L).filter fun y => degIn G (colorClassOn V c X) y = 2)
        (colorClassOn V c X) M →
      ((colorClassOn V c L).filter fun y => degIn G (colorClassOn V c X) y = 2).card - M.used.card ≤ fuel →
      let res := solveOneInaccLoop G (s := s) V A S L X t fuel c M
      IsEqualOn G V r res.1 ∧ res.2 ≤ fuel * (s + 1) := by
  have hXA : X ∈ A := (mem_erase.mp hX).2
  have hXS : X ≠ S := (mem_erase.mp hX).1
  have hLnotA : L ∉ A := by rw [hAeq]; exact notMem_erase L univ
  have hXL : X ≠ L := fun e => hLnotA (e ▸ hXA)
  intro fuel
  induction fuel with
  | zero =>
    intro c M hnear ht _ hmeet hfail hM hle
    have hXfail : testLeaf G (s := s) V c A S L t X = none :=
      List.findSome?_eq_none_iff.mp hfail X ((mem_sort _).mpr (mem_sdiff.mpr ⟨hXA, hXleaf⟩))
    have hlt := surplus_deficiency G hnear hd ht hAeq hX hXleaf hmeet hXfail hM
    omega
  | succ fuel ih =>
    intro c M hnear ht huniq hmeet hfail hM hle
    have hXfail : testLeaf G (s := s) V c A S L t X = none :=
      List.findSome?_eq_none_iff.mp hfail X ((mem_sort _).mpr (mem_sdiff.mpr ⟨hXA, hXleaf⟩))
    have hdef := surplus_deficiency G hnear hd ht hAeq hX hXleaf hmeet hXfail hM
    have hMle : M.used.card ≤ s := by
      have := card_le_card hM.sub
      rwa [hnear.full X hXS hXL] at this
    have hinit : QueueInv G (s := s) V c A S L X t M ∅ (fun _ => ⟨c, M.mate⟩) := by
      refine ⟨hM, empty_subset _, fun u hu => ?_⟩
      obtain ⟨huD, hunot⟩ := mem_sdiff.mp hu
      refine ⟨hnear, fun _ _ => rfl, ht, hmeet, hfail, rfl, huD, hM, ?_, fun _ _ => rfl,
        fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩
      intro x hx e
      exact hunot (mem_image.mpr ⟨x, by simpa using hx, e⟩)
    have hstep := queueStep_spec G hnear hd ht hAeq hX hXleaf hP huniq hge2 hmeet hfail hdef
      (M.used.card + 1) ∅ (fun _ => ⟨c, M.mate⟩) hinit (by simp)
    dsimp only at hstep
    unfold solveOneInaccLoop
    dsimp only
    cases hq : (queueStep G (s := s) V c A S L X t M (M.used.card + 1) ∅ (fun _ => ⟨c, M.mate⟩)).1 with
    | stuck => rw [hq] at hstep; exact hstep.2.elim
    | done g =>
      dsimp only
      rw [hq] at hstep
      refine ⟨hstep.2, ?_⟩
      have h1 : (queueStep G (s := s) V c A S L X t M (M.used.card + 1) ∅ (fun _ => ⟨c, M.mate⟩)).2 ≤ M.used.card + 1 := by
        have := hstep.1; simp at this; omega
      have h2 : M.used.card + 1 ≤ s + 1 := by omega
      have h3 : 1 * (s + 1) ≤ (fuel + 1) * (s + 1) := Nat.mul_le_mul_right (s + 1) (Nat.succ_pos _)
      omega
    | improved c' M' =>
      dsimp only
      rw [hq] at hstep
      obtain ⟨hn', hfix', ht', hmt', htl', hM', hdrop⟩ := hstep.2
      have hTXeq : colorClassOn V c' X = colorClassOn V c X := hfix' X (mem_insert_self X _)
      have huniq' : ∀ y ∈ internal A S t, HasMoveArc G V c' X y → y = t.parent X := by
        intro y hy ⟨v, hne, hvX, hvmiss⟩
        apply huniq y hy
        refine ⟨v, hne, hTXeq ▸ hvX, fun w hw => hvmiss w (hfix' y (mem_insert_of_mem hy) ▸ hw)⟩
      have hM'' : Legal G ((colorClassOn V c' L).filter fun y => degIn G (colorClassOn V c' X) y = 2)
          (colorClassOn V c' X) M' := by simpa only [hTXeq] using hM'
      have hdrop' : ((colorClassOn V c' L).filter fun y => degIn G (colorClassOn V c' X) y = 2).card - M'.used.card <
          ((colorClassOn V c L).filter fun y => degIn G (colorClassOn V c X) y = 2).card - M.used.card := by
        simpa only [hTXeq] using hdrop
      have hrec := ih c' M' hn' ht' huniq' hmt' htl' hM'' (by omega)
      dsimp only at hrec
      refine ⟨hrec.1, ?_⟩
      have h1 : (queueStep G (s := s) V c A S L X t M (M.used.card + 1) ∅ (fun _ => ⟨c, M.mate⟩)).2 ≤ s + 1 := by
        have := hstep.1; simp at this; omega
      have hmul : (fuel + 1) * (s + 1) = fuel * (s + 1) + (s + 1) := by ring
      omega

theorem solveOneInacc_spec {c : Fin n → Fin r} {S L : Fin r}
    (hr : 4 ≤ r) (hnear : Near G V c s S L) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hlong : FixedPhase.colors G V c S = {L}) :
    let res := solveOneInacc G (s := s) V c S L
    IsEqualOn G V r res.1 ∧ res.2 ≤ (s + 2) * (s + 1) + 1 := by
  have hadj := adjustTree_spec G hr hnear hlong
  dsimp only at hadj
  unfold solveOneInacc
  dsimp only
  cases h1 : (adjustTree G V c S L).1 with
  | some g =>
    dsimp only
    rw [h1] at hadj
    exact ⟨hadj.1 g rfl, by omega⟩
  | none =>
    dsimp only
    rw [h1] at hadj
    obtain ⟨hn1, hacc1, ht1, hI1le⟩ := hadj.2 rfl
    set c1 := (adjustTree G V c S L).2.1
    set S1 := (adjustTree G V c S L).2.2.1
    set t1 := (adjustTree G V c S L).2.2.2
    set A := univ.erase L
    have hAcard : A.card = r - 1 := by
      rw [card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin]
    have ha2 : 2 ≤ A.card := by omega
    have hLnotA : L ∉ A := notMem_erase L univ
    have hf : (internal A S1 t1).card < A.card := by omega
    have hrt := LeafRouting.route_spec A S1 (AccessTree.edge G V c1) ha2 A.card t1 ht1 hf
    set t2 := (LeafRouting.route A S1 (AccessTree.edge G V c1) A.card t1).1
    set X := (LeafRouting.route A S1 (AccessTree.edge G V c1) A.card t1).2.1
    obtain ⟨ht2, hX, hXleaf, hP, huniqE, hI2le⟩ := hrt
    have hI2card : (internal A S1 t2).card + 2 ≤ A.card := by
      have h1' : (internal A S1 t2).card ≤ (internal A S1 t1).card := by
        change (internal A S1 (LeafRouting.route A S1 (AccessTree.edge G V c1) A.card t1).1).card ≤ _
        omega
      omega
    have hge2 : 2 ≤ (others (internal A S1 t2) X).card := by
      rw [others, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem hXleaf]
      omega
    have huniq : ∀ y ∈ internal A S1 t2, HasMoveArc G V c1 X y → y = t2.parent X :=
      fun y hy harc => huniqE y hy ((AccessTree.edge_iff G V c1 X y).mpr harc)
    have hmeet1 : ∀ x ∈ colorClassOn V c1 L, ∀ k ∈ A, ∃ y ∈ colorClassOn V c1 k, G.Adj x y := by
      intro x hx k hk
      have hacc := accessibleClasses_spec G V r c1 S1
      have hLnot : L ∉ accessibleClasses G V r c1 S1 := by rw [hacc1]; exact hLnotA
      exact hacc.2.1 L hLnot k (hacc1.symm ▸ hk) x hx
    cases htl : testAllLeaves G (s := s) V c1 A S1 L t2 with
    | some g =>
      dsimp only
      exact ⟨(testAllLeaves_spec G hn1 ht2 ha2 hLnotA).1 g htl, by omega⟩
    | none =>
      dsimp only
      have hM0 : Legal G ((colorClassOn V c1 L).filter fun y => degIn G (colorClassOn V c1 X) y = 2)
          (colorClassOn V c1 X) ⟨∅, id⟩ :=
        ⟨empty_subset _, (fun _ h => (notMem_empty _ h).elim), (fun _ h => (notMem_empty _ h).elim)⟩
      have hDle : ((colorClassOn V c1 L).filter fun y => degIn G (colorClassOn V c1 X) y = 2).card -
          (∅ : Finset (Fin n)).card ≤ s + 2 := by
        have h1' : ((colorClassOn V c1 L).filter fun y => degIn G (colorClassOn V c1 X) y = 2).card ≤
            (colorClassOn V c1 L).card := card_filter_le _ _
        rw [hn1.long] at h1'
        simp only [card_empty, Nat.sub_zero]
        omega
      have hloop := solveOneInaccLoop_spec G hd rfl hX hXleaf hP hge2 (s + 2) c1 ⟨∅, id⟩
        hn1 ht2 huniq hmeet1 htl hM0 hDle
      dsimp only at hloop
      have h2 : (solveOneInaccLoop G (s := s) V A S1 L X t2 (s + 2) c1 ⟨∅, id⟩).2 ≤ (s + 2) * (s + 1) := hloop.2
      exact ⟨hloop.1, by omega⟩

end KKMS.FixedOneInacc
