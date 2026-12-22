module

public import KKMS.Spec
public import KKMS.SpecGate
public import KKMS.Basic
public import KKMS.StrictPeel
public import KKMS.StrictCut
public import KKMS.StrictQuota
public import KKMS.StrictRounds
public import KKMS.StrictShort

@[expose] public section

/-!
# Cubic-Time Strict Ore Equitable Coloring Algorithm & Consequences (`Section 5`)

Assembles Sections 2–4 into the complete deterministic cubic-time algorithm:
1. Recursive `strictNode` (base cases, pendant-clique peel, greedy shortcut, cut search,
   full-stop quota completion, short-stop class construction).
2. **Proposition 5.1 (`prop:correct`)**, **Lemma 5.2 (`lem:sum`)**, and **Lemma 5.3 (`lem:probe`)**:
   exact correctness and all 16 Table 2 bounds (`StrictCost.Valid n`, uniformly in `k`).
3. **Theorem 1.1 (`thm:main`)** — both constructive `O(n^3)` algorithm on `Fin n` and
   universe-polymorphic existence on arbitrary `[Fintype V]`.
4. **Corollary 1.4 (`cor:factor`)** — deterministic `O(n^3)` `K_s`-factor.
5. **Corollary 1.5 (`cor:digraph`)** — deterministic polynomial-time equitable acyclic partition
   under directed Ore condition OHS 1 (`≤ n^2` moves + `O(n^3)` equitable coloring).
-/

namespace KKMS

open SimpleGraph Finset

section StrictAlgorithm

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-! ### 1. List-Based Equal Partition & Computable Pendant-Clique Extension -/

/-- A list of `k` pairwise-disjoint independent `s`-subsets partitioning `V`. -/
structure ClassPart (V : Finset (Fin N)) (k s : ℕ) (classes : List (Finset (Fin N))) : Prop where
  len : classes.length = k
  sub : ∀ C ∈ classes, C ⊆ V
  card_eq : ∀ C ∈ classes, C.card = s
  indep : ∀ C ∈ classes, IsIndep G C
  disj : classes.Pairwise Disjoint
  cover : classes.foldr (· ∪ ·) ∅ = V

lemma mem_foldr_union {l : List (Finset (Fin N))} {v : Fin N} :
    v ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ l, v ∈ C := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, mem_union, List.mem_cons, exists_eq_or_imp, ih]

lemma foldr_union_append (l₁ l₂ : List (Finset (Fin N))) :
    (l₁ ++ l₂).foldr (· ∪ ·) ∅ = l₁.foldr (· ∪ ·) ∅ ∪ l₂.foldr (· ∪ ·) ∅ := by
  induction l₁ with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.cons_append, List.foldr_cons, ih, Finset.union_assoc]

/-- Purely computable helper loop for extending `k` classes across a pendant `k`-clique `(Q, a)`. -/
def extendPendantGo (a : Fin N) (safeIdx : ℕ) :
    ℕ → List (Finset (Fin N)) → List (Fin N) → List (Finset (Fin N))
  | _, [], _ => []
  | idx, C :: cs, rem =>
    if idx = safeIdx then
      insert a C :: extendPendantGo a safeIdx (idx + 1) cs rem
    else
      match rem with
      | u :: us => insert u C :: extendPendantGo a safeIdx (idx + 1) cs us
      | [] => C :: extendPendantGo a safeIdx (idx + 1) cs []

/-- Purely computable extension of `k` classes on `V \ Q` across a pendant `k`-clique `(Q, a)`. -/
def extendPendantClasses (Q : Finset (Fin N)) (a : Fin N) (classes : List (Finset (Fin N))) :
    List (Finset (Fin N)) :=
  let safeIdx := classes.findIdx (fun C => decide (∀ y ∈ C, ¬ G.Adj a y))
  let others := (Q.erase a).sort (· ≤ ·)
  extendPendantGo a safeIdx 0 classes others

lemma extendPendantGo_spec {V Q : Finset (Fin N)} {a : Fin N} {k s : ℕ}
    (hs : 1 ≤ s) (hP : IsPendantClique G V Q a k) :
    ∀ (cs : List (Finset (Fin N))) (idx safeIdx : ℕ) (rem : List (Fin N)),
      rem.Nodup →
      (∀ u ∈ rem, u ∈ Q.erase a) →
      (∀ C ∈ cs, C ⊆ V \ Q ∧ C.card = s - 1 ∧ IsIndep G C) →
      cs.Pairwise Disjoint →
      (if idx ≤ safeIdx ∧ safeIdx < idx + cs.length then
        rem.length + 1 = cs.length ∧
        (∀ h : safeIdx - idx < cs.length, ∀ y ∈ cs[safeIdx - idx], ¬ G.Adj a y)
      else
        rem.length = cs.length) →
      let out := extendPendantGo a safeIdx idx cs rem
      out.length = cs.length ∧
      (∀ C ∈ out, C ⊆ V ∧ C.card = s ∧ IsIndep G C) ∧
      out.Pairwise Disjoint ∧
      out.foldr (· ∪ ·) ∅ =
        cs.foldr (· ∪ ·) ∅ ∪ rem.toFinset ∪
          (if idx ≤ safeIdx ∧ safeIdx < idx + cs.length then {a} else ∅) := by
  intro cs
  induction cs with
  | nil =>
    intro idx safeIdx rem _ _ _ _ hcond
    simp only [List.length_nil, add_zero] at hcond
    have hnot : ¬ (idx ≤ safeIdx ∧ safeIdx < idx) := by omega
    simp only [hnot, ↓reduceIte] at hcond ⊢
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero hcond
    subst hrem
    simp [extendPendantGo]
  | cons C cs ih =>
    intro idx safeIdx rem hnd hremQ hcs hpw hcond
    have hC_sub : C ⊆ V \ Q := (hcs C List.mem_cons_self).1
    have hC_card : C.card = s - 1 := (hcs C List.mem_cons_self).2.1
    have hC_ind : IsIndep G C := (hcs C List.mem_cons_self).2.2
    have hcs_tail : ∀ C' ∈ cs, C' ⊆ V \ Q ∧ C'.card = s - 1 ∧ IsIndep G C' :=
      fun C' hC' => hcs C' (List.mem_cons_of_mem C hC')
    rw [List.pairwise_cons] at hpw
    dsimp only [extendPendantGo]
    by_cases hhit : idx = safeIdx
    · -- Place `a` into `C`!
      subst hhit
      simp only [↓reduceIte]
      have hrange : idx ≤ idx ∧ idx < idx + (C :: cs).length := by
        simp only [List.length_cons]; omega
      simp only [eq_true hrange, ↓reduceIte] at hcond ⊢
      have hnot_tail : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + cs.length) := by omega
      have hsafeC : ∀ y ∈ C, ¬ G.Adj a y := by
        have h0 : idx - idx < (C :: cs).length := by simp only [List.length_cons]; omega
        have h := hcond.2 h0
        have heq0 : idx - idx = 0 := by omega
        simpa [heq0] using h
      have hih := ih (idx + 1) idx rem hnd hremQ hcs_tail hpw.2 (by
        simp only [eq_false hnot_tail, ↓reduceIte]
        have := hcond.1; simp only [List.length_cons] at this; omega)
      simp only [eq_false hnot_tail, ↓reduceIte, Finset.union_empty] at hih
      obtain ⟨hlen, hprops, hdisj_tail, hcov_tail⟩ := hih
      have ha_notC : a ∉ C := fun h => (Finset.mem_sdiff.mp (hC_sub h)).2 hP.att_mem
      have haC_props : insert a C ⊆ V ∧ (insert a C).card = s ∧ IsIndep G (insert a C) := by
        refine ⟨Finset.insert_subset (hP.subset hP.att_mem) (Subset.trans hC_sub Finset.sdiff_subset),
                by rw [Finset.card_insert_of_notMem ha_notC, hC_card]; omega, ?_⟩
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact G.loopless.irrefl _ hxy
        · exact hsafeC y hy' hxy
        · exact hsafeC x hx' hxy.symm
        · exact hC_ind x hx' y hy' hxy
      refine ⟨by simp [hlen], ?_, ?_, ?_⟩
      · intro D hD
        rcases List.mem_cons.mp hD with rfl | hD'
        · exact haC_props
        · exact hprops D hD'
      · rw [List.pairwise_cons]
        refine ⟨fun D hD => ?_, hdisj_tail⟩
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have hz_tail : z ∈ (extendPendantGo a idx (idx + 1) cs rem).foldr (· ∪ ·) ∅ :=
          mem_foldr_union.mpr ⟨D, hD, hz2⟩
        rw [hcov_tail, Finset.mem_union] at hz_tail
        rcases Finset.mem_insert.mp hz1 with hza | hzC
        · subst hza
          rcases hz_tail with hzcs | hzrem
          · obtain ⟨C', hC', hzC'⟩ := mem_foldr_union.mp hzcs
            exact (Finset.mem_sdiff.mp ((hcs_tail C' hC').1 hzC')).2 hP.att_mem
          · rw [List.mem_toFinset] at hzrem
            exact (Finset.mem_erase.mp (hremQ z hzrem)).1 rfl
        · rcases hz_tail with hzcs | hzrem
          · obtain ⟨C', hC', hzC'⟩ := mem_foldr_union.mp hzcs
            exact Finset.disjoint_left.mp (hpw.1 C' hC') hzC hzC'
          · rw [List.mem_toFinset] at hzrem
            exact (Finset.mem_sdiff.mp (hC_sub hzC)).2 (Finset.mem_of_mem_erase (hremQ z hzrem))
      · simp only [List.foldr_cons, hcov_tail]
        ext z; simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ((rfl | h1) | (h2 | h3))
          · exact Or.inr rfl
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inl (Or.inr h3)
        · rintro (((h1 | h2) | h3) | rfl)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
          · exact Or.inl (Or.inl rfl)
    · -- `idx ≠ safeIdx`: pop `u :: us` from `rem` and insert `u` into `C`!
      simp only [hhit, ↓reduceIte]
      have hrange_iff : (idx ≤ safeIdx ∧ safeIdx < idx + (C :: cs).length) ↔
          (idx + 1 ≤ safeIdx ∧ safeIdx < idx + 1 + cs.length) := by
        simp only [List.length_cons]; omega
      have hrem_pos : 1 ≤ rem.length := by
        by_cases hr : idx ≤ safeIdx ∧ safeIdx < idx + (C :: cs).length
        · simp only [eq_true hr, ↓reduceIte] at hcond
          have := hcond.1; simp only [List.length_cons] at hr this; omega
        · simp only [eq_false hr, ↓reduceIte] at hcond
          simp only [List.length_cons] at hcond; omega
      cases rem with
      | nil => simp at hrem_pos
      | cons u us =>
        rw [List.nodup_cons] at hnd
        have huQ : u ∈ Q.erase a := hremQ u List.mem_cons_self
        have husQ : ∀ v ∈ us, v ∈ Q.erase a := fun v hv => hremQ v (List.mem_cons_of_mem u hv)
        have hcond_tail : if idx + 1 ≤ safeIdx ∧ safeIdx < idx + 1 + cs.length then
            us.length + 1 = cs.length ∧
            (∀ h : safeIdx - (idx + 1) < cs.length, ∀ y ∈ cs[safeIdx - (idx + 1)], ¬ G.Adj a y)
          else us.length = cs.length := by
          by_cases hr : idx + 1 ≤ safeIdx ∧ safeIdx < idx + 1 + cs.length
          · have hr' : idx ≤ safeIdx ∧ safeIdx < idx + (C :: cs).length := hrange_iff.mpr hr
            simp only [eq_true hr', ↓reduceIte] at hcond
            simp only [eq_true hr, ↓reduceIte]
            refine ⟨by have := hcond.1; simp only [List.length_cons] at this; omega, ?_⟩
            intro hlt y hy
            have hlt' : safeIdx - idx < (C :: cs).length := by simp only [List.length_cons]; omega
            have h := hcond.2 hlt' y
            have hidx_eq : safeIdx - idx = (safeIdx - (idx + 1)) + 1 := by omega
            have hget : (C :: cs)[safeIdx - idx]'hlt' = cs[safeIdx - (idx + 1)]'hlt := by
              simp [hidx_eq]
            exact h (hget ▸ hy)
          · have hr' : ¬ (idx ≤ safeIdx ∧ safeIdx < idx + (C :: cs).length) := fun h => hr (hrange_iff.mp h)
            simp only [eq_false hr', ↓reduceIte] at hcond
            simp only [eq_false hr, ↓reduceIte]
            simp only [List.length_cons] at hcond; omega
        have hih := ih (idx + 1) safeIdx us hnd.2 husQ hcs_tail hpw.2 hcond_tail
        obtain ⟨hlen, hprops, hdisj_tail, hcov_tail⟩ := hih
        have hu_notC : u ∉ C := fun h => (Finset.mem_sdiff.mp (hC_sub h)).2 (Finset.mem_of_mem_erase huQ)
        have huC_props : insert u C ⊆ V ∧ (insert u C).card = s ∧ IsIndep G (insert u C) := by
          refine ⟨Finset.insert_subset (hP.subset (Finset.mem_of_mem_erase huQ))
                    (Subset.trans hC_sub Finset.sdiff_subset),
                  by rw [Finset.card_insert_of_notMem hu_notC, hC_card]; omega, ?_⟩
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact G.loopless.irrefl _ hxy
          · exact hP.other_no_ext G huQ y (hC_sub hy') hxy
          · exact hP.other_no_ext G huQ x (hC_sub hx') hxy.symm
          · exact hC_ind x hx' y hy' hxy
        refine ⟨by simp [hlen], ?_, ?_, ?_⟩
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hD'
          · exact huC_props
          · exact hprops D hD'
        · rw [List.pairwise_cons]
          refine ⟨fun D hD => ?_, hdisj_tail⟩
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hz_tail : z ∈ (extendPendantGo a safeIdx (idx + 1) cs us).foldr (· ∪ ·) ∅ :=
            mem_foldr_union.mpr ⟨D, hD, hz2⟩
          rw [hcov_tail, Finset.mem_union, Finset.mem_union] at hz_tail
          rcases Finset.mem_insert.mp hz1 with rfl | hzC
          · rcases hz_tail with (hzcs | hzus) | hza
            · obtain ⟨C', hC', hzC'⟩ := mem_foldr_union.mp hzcs
              exact (Finset.mem_sdiff.mp ((hcs_tail C' hC').1 hzC')).2 (Finset.mem_of_mem_erase huQ)
            · rw [List.mem_toFinset] at hzus; exact hnd.1 hzus
            · split_ifs at hza with hr
              · exact (Finset.mem_erase.mp huQ).1 (Finset.mem_singleton.mp hza)
              · simp at hza
          · rcases hz_tail with (hzcs | hzus) | hza
            · obtain ⟨C', hC', hzC'⟩ := mem_foldr_union.mp hzcs
              exact Finset.disjoint_left.mp (hpw.1 C' hC') hzC hzC'
            · rw [List.mem_toFinset] at hzus
              exact (Finset.mem_sdiff.mp (hC_sub hzC)).2 (Finset.mem_of_mem_erase (husQ z hzus))
            · split_ifs at hza with hr
              · exact (Finset.mem_sdiff.mp (hC_sub hzC)).2 (Finset.mem_singleton.mp hza ▸ hP.att_mem)
              · simp at hza
        · simp only [List.foldr_cons, hcov_tail, List.toFinset_cons]
          by_cases hr : idx + 1 ≤ safeIdx ∧ safeIdx < idx + 1 + cs.length
          · have hr' : idx ≤ safeIdx ∧ safeIdx < idx + (C :: cs).length := hrange_iff.mpr hr
            simp only [eq_true hr, eq_true hr', ↓reduceIte]
            ext z; simp only [mem_union, mem_insert, mem_singleton]
            constructor
            · rintro ((rfl | h1) | ((h2 | h3) | rfl))
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inl (Or.inl (Or.inl h1))
              · exact Or.inl (Or.inl (Or.inr h2))
              · exact Or.inl (Or.inr (Or.inr h3))
              · exact Or.inr rfl
            · rintro (((h1 | h2) | (rfl | h3)) | rfl)
              · exact Or.inl (Or.inr h1)
              · exact Or.inr (Or.inl (Or.inl h2))
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr (Or.inl (Or.inr h3))
              · exact Or.inr (Or.inr rfl)
          · have hr' : ¬ (idx ≤ safeIdx ∧ safeIdx < idx + (C :: cs).length) := fun h => hr (hrange_iff.mp h)
            simp only [eq_false hr, eq_false hr', ↓reduceIte, Finset.union_empty]
            ext z; simp only [mem_union, mem_insert]
            constructor
            · rintro ((rfl | h1) | (h2 | h3))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact Or.inr (Or.inr h3)
            · rintro ((h1 | h2) | (rfl | h3))
              · exact Or.inl (Or.inr h1)
              · exact Or.inr (Or.inl h2)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr (Or.inr h3)

lemma extendPendantClasses_spec {V Q : Finset (Fin N)} {a : Fin N} {k s : ℕ}
    {classes : List (Finset (Fin N))}
    (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hP : IsPendantClique G V Q a k)
    (hC : ClassPart G (V \ Q) k (s - 1) classes) :
    ClassPart G V k s (extendPendantClasses G Q a classes) := by
  unfold extendPendantClasses
  set safeIdx := classes.findIdx (fun C => decide (∀ y ∈ C, ¬ G.Adj a y))
  set others := (Q.erase a).sort (· ≤ ·)
  -- Since `a` has only 1 neighbor in `V \ Q` (`hP.att_ext_deg_eq_one`) and `classes.length = k ≥ 2`,
  -- at least one class in `classes` contains NO neighbor of `a`!
  have hex_safe : ∃ C ∈ classes, decide (∀ y ∈ C, ¬ G.Adj a y) = true := by
    by_contra hnone
    push Not at hnone
    have hbad : ∀ C ∈ classes, ∃ y ∈ C, G.Adj a y := by
      intro C hCmem
      have h : ¬ (∀ y ∈ C, ¬ G.Adj a y) := fun hall => hnone C hCmem (decide_eq_true hall)
      push Not at h
      exact h
    -- Since `k ≥ 2`, `classes` has at least two distinct disjoint classes `C₀, C₁`!
    cases hcl : classes with
    | nil => have := hC.len; rw [hcl] at this; simp at this; omega
    | cons C₀ rest =>
      cases rest with
      | nil => have := hC.len; rw [hcl] at this; simp at this; omega
      | cons C₁ tl =>
        obtain ⟨y₀, hy₀C, hay₀⟩ := hbad C₀ (by simp [hcl])
        obtain ⟨y₁, hy₁C, hay₁⟩ := hbad C₁ (by simp [hcl])
        have hdisj01 : Disjoint C₀ C₁ := by
          have hpw := hC.disj; rw [hcl, List.pairwise_cons] at hpw
          exact hpw.1 C₁ List.mem_cons_self
        have hne : y₀ ≠ y₁ := fun heq => Finset.disjoint_left.mp hdisj01 hy₀C (heq ▸ hy₁C)
        have hsub2 : ({y₀, y₁} : Finset (Fin N)) ⊆ nbrsIn G (V \ Q) a := by
          refine Finset.insert_subset ((mem_nbrsIn G).mpr ⟨hC.sub C₀ (by simp [hcl]) hy₀C, hay₀⟩)
            (Finset.singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hC.sub C₁ (by simp [hcl]) hy₁C, hay₁⟩))
        have hcard := Finset.card_le_card hsub2
        rw [Finset.card_pair hne] at hcard
        have hdeg1 := hP.att_ext_deg_eq_one G
        unfold degIn at hdeg1; omega
  have hsafe_lt : safeIdx < classes.length := List.findIdx_lt_length.mpr hex_safe
  have hsafe_prop : ∀ y ∈ classes[safeIdx]'hsafe_lt, ¬ G.Adj a y := by
    have h := List.findIdx_getElem (p := fun C => decide (∀ y ∈ C, ¬ G.Adj a y)) (xs := classes) (w := hsafe_lt)
    simpa using h
  have hoth_nd : others.Nodup := (Q.erase a).sort_nodup (· ≤ ·)
  have hoth_mem : ∀ u ∈ others, u ∈ Q.erase a := fun u hu => (Finset.mem_sort (· ≤ ·)).mp hu
  have hoth_len : others.length + 1 = classes.length := by
    rw [Finset.length_sort, Finset.card_erase_of_mem hP.att_mem, hP.card_eq, hC.len]; omega
  have h0 : 0 ≤ safeIdx ∧ safeIdx < 0 + classes.length := ⟨Nat.zero_le _, by omega⟩
  have hgo := extendPendantGo_spec G hs hP classes 0 safeIdx others hoth_nd hoth_mem
    (fun C hCm => ⟨hC.sub C hCm, hC.card_eq C hCm, hC.indep C hCm⟩) hC.disj (by
      simp only [eq_true h0, ↓reduceIte, Nat.sub_zero]
      exact ⟨hoth_len, fun _ => hsafe_prop⟩)
  simp only [eq_true h0, ↓reduceIte] at hgo
  obtain ⟨hlen, hprops, hdisj, hcov⟩ := hgo
  refine {
    len := by rw [hlen, hC.len]
    sub := fun C hCm => (hprops C hCm).1
    card_eq := fun C hCm => (hprops C hCm).2.1
    indep := fun C hCm => (hprops C hCm).2.2
    disj := hdisj
    cover := by
      rw [hcov, hC.cover]
      ext v
      simp only [mem_union, mem_sdiff, List.mem_toFinset, mem_singleton, others, Finset.mem_sort, mem_erase]
      constructor
      · rintro ((⟨hvV, _⟩ | ⟨_, hvQ⟩) | rfl)
        · exact hvV
        · exact hP.subset hvQ
        · exact hP.subset hP.att_mem
      · intro hvV
        by_cases hvQ : v ∈ Q
        · by_cases hva : v = a
          · exact Or.inr hva
          · exact Or.inl (Or.inr ⟨hva, hvQ⟩)
        · exact Or.inl (Or.inl ⟨hvV, hvQ⟩) }

/-! ### 2. Recursive Strict Algorithm & Subtree Cost Accounting (`Section 5`) -/

/-- Exact subtree counter ledger accumulated by `strictNode` (`Lemma 5.2`, `Lemma 5.3`). -/
structure NodeCost where
  nodes : ℕ
  widths : ℕ
  widthSq : ℕ
  widthPSq : ℕ
  crossings : ℕ
  gains : ℕ
  fullShifts : ℕ
  shortRounds : ℕ
  rounds : ℕ
  moves : ℕ
  shifts : ℕ
  steps : ℕ
  pairChecks : ℕ
  shortCharge : ℕ
  deriving DecidableEq, Repr

def NodeCost.leaf : NodeCost :=
  { nodes := 1, widths := 0, widthSq := 0, widthPSq := 0, crossings := 0, gains := 0
    fullShifts := 0, shortRounds := 0, rounds := 0, moves := 0, shifts := 0
    steps := 0, pairChecks := 0, shortCharge := 0 }

def NodeCost.addPeel (c : NodeCost) : NodeCost :=
  { c with nodes := c.nodes + 1 }

def NodeCost.addGreedy (c : NodeCost) (s p : ℕ) : NodeCost :=
  { c with
    nodes := c.nodes + 1
    widths := c.widths + s
    widthSq := c.widthSq + s ^ 2
    widthPSq := c.widthPSq + s * p ^ 2
    steps := c.steps + s }

def NodeCost.addShort (c : NodeCost) (k s : ℕ) (out : CutSearchOut N) (sSteps : ℕ) : NodeCost :=
  let p := k * s
  { nodes := c.nodes + 1
    widths := c.widths + s
    widthSq := c.widthSq + s ^ 2
    widthPSq := c.widthPSq + s * p ^ 2
    crossings := c.crossings
    gains := c.gains + out.gain
    fullShifts := c.fullShifts + out.fullShifts
    shortRounds := c.shortRounds + out.shortRounds
    rounds := c.rounds + out.rounds
    moves := c.moves + out.moves
    shifts := c.shifts + out.shifts
    steps := c.steps + sSteps
    pairChecks := c.pairChecks + out.pairChecks
    shortCharge := c.shortCharge + out.shortRounds * (s * k ^ 2) }

def NodeCost.combineFull (k s cr : ℕ) (out : CutSearchOut N) (qSteps : ℕ)
    (c0 c1 : NodeCost) : NodeCost :=
  let p := k * s
  { nodes := 1 + c0.nodes + c1.nodes
    widths := s + c0.widths + c1.widths
    widthSq := s ^ 2 + c0.widthSq + c1.widthSq
    widthPSq := s * p ^ 2 + c0.widthPSq + c1.widthPSq
    crossings := s * cr + c0.crossings + c1.crossings
    gains := out.gain + c0.gains + c1.gains
    fullShifts := out.fullShifts + c0.fullShifts + c1.fullShifts
    shortRounds := out.shortRounds + c0.shortRounds + c1.shortRounds
    rounds := out.rounds + c0.rounds + c1.rounds
    moves := out.moves + c0.moves + c1.moves
    shifts := out.shifts + c0.shifts + c1.shifts
    steps := qSteps + c0.steps + c1.steps
    pairChecks := out.pairChecks + c0.pairChecks + c1.pairChecks
    shortCharge := out.shortRounds * (s * k ^ 2) + c0.shortCharge + c1.shortCharge }

/-- A recursive call and the list retained while it runs. At a split the
reserved class is written to the output before visiting either child. -/
structure Child (N : ℕ) where
  active : Finset (Fin N)
  pending : Finset (Fin N)
  palette : ℕ
  width : ℕ

abbrev NodeAnswer (N : ℕ) := List (Finset (Fin N)) × NodeCost

/-- Choose a single frame once. The two interpreters below use precisely the
same child descriptors. The continuation specifies how to restore the
classes and combine the counters when the children finish. -/
def frame {α : Type} (V : Finset (Fin N)) (k s : ℕ)
    (stop : NodeAnswer N → α)
    (one : Child N → (NodeAnswer N → NodeAnswer N) → α)
    (two : Child N → Child N → (NodeAnswer N → NodeAnswer N → NodeAnswer N) → α) : α :=
  if k ≤ 1 then
    stop ([V], NodeCost.leaf)
  else if s ≤ 1 then
    stop ((V.sort (· ≤ ·)).map (fun v => {v}), NodeCost.leaf)
  else
    match findPendantClique G V k with
    | some (Q, a) =>
      one ⟨V \ Q, Q, k, s - 1⟩ fun res =>
        (extendPendantClasses G Q a res.1, res.2.addPeel)
    | none =>
      if (V.sort (· ≤ ·)).all (fun x => decide (degIn G V x ≤ k - 2)) then
        let S := greedyIndep G V s
        one ⟨V \ S, S, k - 1, s⟩ fun res =>
          (S :: res.1, res.2.addGreedy s (k * s))
      else
        let out := runCutSearch G V k s
        if out.isFull then
          let V₀ := V \ out.V₁
          let V₁ := out.V₁
          let q₀ := V₀.card / s
          let q₁ := V₁.card / s
          let cr := crossEdges G V₀ V₁
          if V₀.card % s = 0 ∧ V₁.card % s = 0 then
            two ⟨V₀, V₁, q₀, s⟩ ⟨V₁, ∅, q₁, s⟩ fun a b =>
              (a.1 ++ b.1, NodeCost.combineFull k s cr out 0 a.2 b.2)
          else
            let (S, qSteps) := completeQuotas G V V₁ out.T k s
            two ⟨V₀ \ S, V₁ \ S, q₀, s⟩ ⟨V₁ \ S, ∅, q₁, s⟩ fun a b =>
              (S :: (a.1 ++ b.1), NodeCost.combineFull k s cr out qSteps a.2 b.2)
        else
          let A := if out.shortIsV1 then out.V₁ else V \ out.V₁
          let (S, sSteps) := shortSideClass G V A k s
          one ⟨V \ S, S, k - 1, s⟩ fun res =>
            (S :: res.1, res.2.addShort k s out sSteps)

/-- A depth-first interpretation. Each call consumes one unit of depth fuel. -/
def strictNode (V : Finset (Fin N)) (k s : ℕ) : ℕ → NodeAnswer N
  | 0 => ([], NodeCost.leaf)
  | fuel + 1 =>
    frame G V k s id
      (fun a done => done (strictNode a.active a.palette a.width fuel))
      (fun a b done =>
        let left := strictNode a.active a.palette a.width fuel
        let right := strictNode b.active b.palette b.width fuel
        done left right)

/-- The pending set is empty when the second child begins. -/
def children (V : Finset (Fin N)) (k s : ℕ) : List (Child N) :=
  frame G V k s (fun _ => []) (fun a _ => [a]) (fun a b _ => [a,b])

def Child.Valid (V : Finset (Fin N)) (k : ℕ) (a : Child N) : Prop :=
  a.active ⊆ V ∧ a.pending ⊆ V ∧ Disjoint a.active a.pending ∧
  a.active.card < V.card ∧ 1 ≤ a.palette ∧ a.palette ≤ k ∧ 1 ≤ a.width ∧
  a.active.card = a.palette * a.width ∧ HasStrictOreOn G a.active a.palette

lemma unaryChild {V S : Finset (Fin N)} {k j u : ℕ} (hS : S ⊆ V)
    (hs : 1 ≤ S.card) (hj : 1 ≤ j) (hjk : j ≤ k) (hu : 1 ≤ u)
    (hc : (V \ S).card = j * u) (ho : HasStrictOreOn G (V \ S) j) :
    Child.Valid G V k ⟨V \ S, S, j, u⟩ := by
  have hv := card_sdiff_add_card_eq_card hS
  exact ⟨sdiff_subset, hS, sdiff_disjoint, show (V \ S).card < V.card by omega,
    hj, hjk, hu, hc, ho⟩

lemma binaryChildren {V A B : Finset (Fin N)} {k i j s : ℕ}
    (ha : A ⊆ V) (hb : B ⊆ V) (hd : Disjoint A B)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : i + j ≤ k) (hs : 1 ≤ s)
    (hc : A.card = i * s) (he : B.card = j * s)
    (ho : HasStrictOreOn G A i) (hp : HasStrictOreOn G B j) :
    ∀ c ∈ ([⟨A,B,i,s⟩, ⟨B,∅,j,s⟩] : List (Child N)), Child.Valid G V k c := by
  have h := card_le_card (union_subset ha hb)
  rw [card_union_of_disjoint hd] at h
  have ha' := Nat.mul_pos hi hs
  have hb' := Nat.mul_pos hj hs
  intro c hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ⟨ha, hb, hd, show A.card < V.card by omega, hi, show i ≤ k by omega, hs, hc, ho⟩
  · rw [List.mem_singleton.mp hm]
    exact ⟨hb, empty_subset _, Finset.disjoint_empty_right _, show B.card < V.card by omega,
      hj, show j ≤ k by omega, hs, he, hp⟩

/-- Inductive cost invariant maintained by `strictNode` (`Lemmas 5.2 & 5.3`). -/
structure NodeCostInv (V : Finset (Fin N)) (k s : ℕ) (c : NodeCost) : Prop where
  below : ∀ a ∈ children G V k s, Child.Valid G V k a
  nodes_le : c.nodes + 1 ≤ 2 * V.card
  widths_le : c.widths ≤ (2 * k - 1) * s
  widthSq_le : c.widthSq ≤ c.widths * s
  widthPSq_le : c.widthPSq ≤ c.widths * (k * s) ^ 2
  crossings_le : 2 * c.crossings ≤ s * twiceEdges G V
  gains_le : c.gains ≤ c.crossings + c.widthSq
  fullShifts_le : c.fullShifts ≤ c.gains
  shortRounds_le : c.shortRounds ≤ 12 * c.widthSq
  rounds_le : c.rounds ≤ c.fullShifts + c.shortRounds + c.nodes
  moves_le_rounds : c.moves ≤ c.rounds
  moves_le_shifts : c.moves ≤ c.shifts
  shifts_le : c.shifts ≤ c.fullShifts + 3 * c.shortRounds
  steps_le : c.steps ≤ 6 * c.widths
  pops_le : c.pairChecks ≤ N * (c.widths + c.nodes) + 6 * k * c.shortRounds
  pairChecks_le : c.pairChecks ≤ c.shortCharge
  shortCharge_le : c.shortCharge ≤ 12 * c.widthPSq

/-- Edge accounting helper for `twiceEdges` monotonicity on subsets. -/
lemma twiceEdges_mono {A B : Finset (Fin N)} (hAB : A ⊆ B) :
    twiceEdges G A ≤ twiceEdges G B := by
  unfold twiceEdges
  calc ∑ x ∈ A, degIn G A x
      ≤ ∑ x ∈ A, degIn G B x := Finset.sum_le_sum (fun x _ => degIn_mono G hAB x)
    _ ≤ ∑ x ∈ B, degIn G B x := Finset.sum_le_sum_of_subset hAB

/-- Edge accounting helper for splitting `V = V₀ ⊔ V₁`: `twiceEdges V₀ + twiceEdges V₁ + 2 * crossEdges V₀ V₁ = twiceEdges V`. -/
lemma twiceEdges_split {V V₁ : Finset (Fin N)} (hV₁ : V₁ ⊆ V) :
    twiceEdges G (V \ V₁) + twiceEdges G V₁ + 2 * crossEdges G (V \ V₁) V₁ = twiceEdges G V := by
  set V₀ := V \ V₁
  have hdisj : Disjoint V₀ V₁ := Finset.sdiff_disjoint
  have hunion : V₀ ∪ V₁ = V := Finset.sdiff_union_of_subset hV₁
  unfold twiceEdges
  rw [← hunion, Finset.sum_union hdisj]
  have h0 : ∑ x ∈ V₀, degIn G (V₀ ∪ V₁) x = ∑ x ∈ V₀, degIn G V₀ x + crossEdges G V₀ V₁ := by
    unfold crossEdges
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => degIn_union_disjoint G hdisj x)
  have h1 : ∑ x ∈ V₁, degIn G (V₀ ∪ V₁) x = crossEdges G V₀ V₁ + ∑ x ∈ V₁, degIn G V₁ x := by
    rw [crossEdges_comm]
    unfold crossEdges
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => degIn_union_disjoint G hdisj x)
  omega

/-- Every `v ∈ V` under `HasStrictOreOn G V k` (`1 ≤ k`) has `degIn G V v ≤ 2 * k - 2`. -/
lemma degIn_le_two_k_sub_two_of_strictOre {V : Finset (Fin N)} {k : ℕ}
    (hk : 1 ≤ k) (hOre : HasStrictOreOn G V k) {v : Fin N} (hv : v ∈ V) :
    degIn G V v ≤ 2 * k - 2 := by
  by_cases h0 : degIn G V v = 0
  · omega
  · have hpos : (nbrsIn G V v).Nonempty := Finset.card_pos.mp (by unfold degIn at h0; omega)
    obtain ⟨u, hu⟩ := hpos
    have ⟨huV, hvu⟩ := (mem_nbrsIn G).mp hu
    have hu_deg : 1 ≤ degIn G V u := Finset.card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨hv, hvu.symm⟩⟩
    have hsum := hOre v hv u huV hvu
    omega

set_option maxHeartbeats 6000000 in
/-- **Proposition 5.1 & Lemmas 5.2–5.3**: Full correctness and subtree cost specification of `strictNode`. -/
theorem strictNode_spec :
    ∀ (fuel : ℕ) (V : Finset (Fin N)) (k s : ℕ),
      V.card ≤ fuel → 1 ≤ k → 1 ≤ s → V.card = k * s → HasStrictOreOn G V k →
      let (classes, cost) := strictNode G V k s fuel
      ClassPart G V k s classes ∧ NodeCostInv G V k s cost := by
  intro fuel
  induction fuel with
  | zero =>
    intro V k s hfuel hk hs hVcard _
    have hpos : 1 ≤ k * s := Nat.mul_pos hk hs
    omega
  | succ fuel ih =>
    intro V k s hfuel hk hs hVcard hOre
    dsimp only [strictNode, frame, id]
    by_cases hk1 : k ≤ 1
    · -- Base case 1: `k = 1`
      simp only [hk1, ↓reduceIte]
      have hkeq : k = 1 := by omega
      have hVind : IsIndep G V := fun u hu v hv huv => by
        have hdu : 1 ≤ degIn G V u := Finset.card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨hv, huv⟩⟩
        have hdv : 1 ≤ degIn G V v := Finset.card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨hu, huv.symm⟩⟩
        have hsum := hOre u hu v hv huv
        omega
      refine ⟨{
        len := by simp [hkeq]
        sub := fun C hC => by simp at hC; rw [hC]
        card_eq := fun C hC => by simp at hC; rw [hC, hVcard, hkeq, one_mul]
        indep := fun C hC => by simp at hC; rw [hC]; exact hVind
        disj := List.pairwise_singleton _ _
        cover := by simp }, {
        below := by simp [children, frame, hk1]
        nodes_le := by dsimp [NodeCost.leaf]; rw [hVcard, hkeq, one_mul]; omega
        widths_le := Nat.zero_le _, widthSq_le := Nat.zero_le _, widthPSq_le := Nat.zero_le _
        crossings_le := Nat.zero_le _, gains_le := Nat.zero_le _, fullShifts_le := Nat.zero_le _
        shortRounds_le := Nat.zero_le _, rounds_le := Nat.zero_le _
        moves_le_rounds := Nat.zero_le _, moves_le_shifts := Nat.zero_le _
        shifts_le := Nat.zero_le _, steps_le := Nat.zero_le _
        pops_le := Nat.zero_le _, pairChecks_le := Nat.zero_le _, shortCharge_le := Nat.zero_le _ }⟩
    · simp only [hk1, ↓reduceIte]
      have hk2 : 2 ≤ k := by omega
      by_cases hs1 : s ≤ 1
      · -- Base case 2: `s = 1`
        simp only [hs1, ↓reduceIte]
        have hseq : s = 1 := by omega
        have hVcard_k : V.card = k := by rw [hVcard, hseq, mul_one]
        set vl := V.sort (· ≤ ·)
        have hnd : vl.Nodup := V.sort_nodup (· ≤ ·)
        refine ⟨{
          len := by simp [vl, hVcard_k]
          sub := fun C hC => by
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hC
            exact Finset.singleton_subset_iff.mpr ((Finset.mem_sort (· ≤ ·)).mp hv)
          card_eq := fun C hC => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hC; simp [hseq]
          indep := fun C hC => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hC
            intro a ha b hb hab
            rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
            exact G.loopless.irrefl _ hab
          disj := by
            rw [List.pairwise_map]
            exact hnd.imp (fun {a b} hne => Finset.disjoint_singleton.mpr hne)
          cover := by
            ext v
            rw [mem_foldr_union]
            constructor
            · rintro ⟨C, hC, hvC⟩
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hC
              rw [Finset.mem_singleton.mp hvC]
              exact (Finset.mem_sort (· ≤ ·)).mp hu
            · intro hvV
              exact ⟨{v}, List.mem_map.mpr ⟨v, (Finset.mem_sort (· ≤ ·)).mpr hvV, rfl⟩,
                     Finset.mem_singleton_self v⟩ }, {
          below := by simp [children, frame, hk1, hs1]
          nodes_le := by dsimp [NodeCost.leaf]; omega
          widths_le := Nat.zero_le _, widthSq_le := Nat.zero_le _, widthPSq_le := Nat.zero_le _
          crossings_le := Nat.zero_le _, gains_le := Nat.zero_le _, fullShifts_le := Nat.zero_le _
          shortRounds_le := Nat.zero_le _, rounds_le := Nat.zero_le _
          moves_le_rounds := Nat.zero_le _, moves_le_shifts := Nat.zero_le _
          shifts_le := Nat.zero_le _, steps_le := Nat.zero_le _
          pops_le := Nat.zero_le _, pairChecks_le := Nat.zero_le _, shortCharge_le := Nat.zero_le _ }⟩
      · simp only [hs1, ↓reduceIte]
        have hs2 : 2 ≤ s := by omega
        -- Check Branch 3: pendant clique peel
        cases hpeel : findPendantClique G V k with
        | some Qa =>
          obtain ⟨Q, a⟩ := Qa
          dsimp only
          have hP : IsPendantClique G V Q a k := findPendantClique_sound G hk2 hpeel
          have hcard' : (V \ Q).card = k * (s - 1) := by
            rw [Finset.card_sdiff_of_subset hP.subset, hVcard, hP.card_eq]
            have hmul : k * (s - 1) + k = k * s := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
            omega
          have hOre' : HasStrictOreOn G (V \ Q) k := hasStrictOreOn_mono G Finset.sdiff_subset hOre
          have hfuel' : (V \ Q).card ≤ fuel := by
            rw [hcard']
            have hmul : k * (s - 1) + k = k * s := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
            have hks : k * s ≤ fuel + 1 := hVcard ▸ hfuel
            omega
          have hrec := ih (V \ Q) k (s - 1) hfuel' hk (by omega) hcard' hOre'
          cases hres : strictNode G (V \ Q) k (s - 1) fuel with
          | mk cls' c' =>
            rw [hres] at hrec
            dsimp only
            obtain ⟨hC', hI'⟩ := hrec
            have hks_le : k * (s - 1) ≤ k * s := Nat.mul_le_mul_left k (Nat.sub_le s 1)
            refine ⟨extendPendantClasses_spec G hk2 hs hP hC', {
              below := by
                unfold children frame
                rw [ite_eq_right hk1, ite_eq_right hs1, hpeel]
                intro a ha
                rw [List.mem_singleton.mp ha]
                exact unaryChild G hP.subset (by rw [hP.card_eq]; omega) hk le_rfl
                  (by omega) hcard' hOre'
              nodes_le := by
                dsimp [NodeCost.addPeel]
                have := hI'.nodes_le
                have hmul : k * (s - 1) + k = k * s := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
                omega
              widths_le := le_trans hI'.widths_le (Nat.mul_le_mul_left (2 * k - 1) (Nat.sub_le s 1))
              widthSq_le := le_trans hI'.widthSq_le (Nat.mul_le_mul_left c'.widths (Nat.sub_le s 1))
              widthPSq_le := le_trans hI'.widthPSq_le
                (Nat.mul_le_mul_left c'.widths (Nat.pow_le_pow_left hks_le 2))
              crossings_le := le_trans hI'.crossings_le
                (Nat.mul_le_mul (Nat.sub_le s 1) (twiceEdges_mono G Finset.sdiff_subset))
              gains_le := hI'.gains_le, fullShifts_le := hI'.fullShifts_le
              shortRounds_le := hI'.shortRounds_le
              rounds_le := by dsimp [NodeCost.addPeel]; have := hI'.rounds_le; omega
              moves_le_rounds := hI'.moves_le_rounds, moves_le_shifts := hI'.moves_le_shifts
              shifts_le := hI'.shifts_le, steps_le := hI'.steps_le
              pops_le := hI'.pops_le.trans (Nat.add_le_add_right
                (Nat.mul_le_mul_left _ (show c'.widths + c'.nodes ≤ c'.widths + (c'.nodes + 1) by omega)) _)
              pairChecks_le := hI'.pairChecks_le, shortCharge_le := hI'.shortCharge_le }⟩
        | none =>
          dsimp only
          have hnoPendant : ∀ Q0 a0, ¬ IsPendantClique G V Q0 a0 k := fun Q0 a0 hP0 => by
            have := findPendantClique_complete G hk2 hP0
            rw [hpeel] at this; simp at this
          -- Check Branch 4: greedy shortcut (`Δ(V) ≤ k - 2`)
          by_cases hall : (V.sort (· ≤ ·)).all (fun x => decide (degIn G V x ≤ k - 2)) = true
          · simp only [hall, ↓reduceIte]
            have hdeg_all : ∀ x ∈ V, degIn G V x ≤ k - 2 := by
              intro x hx
              have := List.all_eq_true.mp hall x ((Finset.mem_sort (· ≤ ·)).mpr hx)
              simpa using this
            have hOre_km1 : HasStrictOreOn G V (k - 1) := fun u hu v hv _ => by
              have := hdeg_all u hu; have := hdeg_all v hv; omega
            have hlt_gr : (k - 1) * (s - 1) < V.card := by
              rw [hVcard]
              have h1 : (k - 1) * (s - 1) ≤ (k - 1) * s := Nat.mul_le_mul_left _ (Nat.sub_le s 1)
              have h2 : (k - 1) * s + s = k * s := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
              omega
            obtain ⟨hSsub, hScard, hSind⟩ :=
              greedyIndep_spec G (V := V) (j := k - 1) (by omega) hOre_km1 s V Subset.rfl (Or.inr hlt_gr)
            set S := greedyIndep G V s
            have hcard' : (V \ S).card = (k - 1) * s := by
              rw [Finset.card_sdiff_of_subset hSsub, hVcard, hScard]
              have h2 : (k - 1) * s + s = k * s := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
              omega
            have hOre' : HasStrictOreOn G (V \ S) (k - 1) := hasStrictOreOn_mono G Finset.sdiff_subset hOre_km1
            have hfuel' : (V \ S).card ≤ fuel := by
              rw [hcard']
              have h2 : (k - 1) * s + s = k * s := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
              have hks : k * s ≤ fuel + 1 := hVcard ▸ hfuel
              omega
            have hrec := ih (V \ S) (k - 1) s hfuel' (by omega) hs hcard' hOre'
            cases hres : strictNode G (V \ S) (k - 1) s fuel with
            | mk cls' c' =>
              rw [hres] at hrec
              dsimp only
              obtain ⟨hC', hI'⟩ := hrec
              have hks_le : (k - 1) * s ≤ k * s := Nat.mul_le_mul_right s (Nat.sub_le k 1)
              have hW_step : (2 * (k - 1) - 1) * s + s ≤ (2 * k - 1) * s := by
                have h1 : (2 * (k - 1) - 1) + 1 ≤ 2 * k - 1 := by omega
                calc (2 * (k - 1) - 1) * s + s = ((2 * (k - 1) - 1) + 1) * s := (Nat.add_one_mul _ s).symm
                  _ ≤ (2 * k - 1) * s := Nat.mul_le_mul_right s h1
              refine ⟨{
                len := by simp [hC'.len]; omega
                sub := fun C hCm => (List.mem_cons.mp hCm).elim (fun h => h ▸ hSsub)
                  (fun h => Subset.trans (hC'.sub C h) Finset.sdiff_subset)
                card_eq := fun C hCm => (List.mem_cons.mp hCm).elim (fun h => h ▸ hScard) (hC'.card_eq C)
                indep := fun C hCm => (List.mem_cons.mp hCm).elim (fun h => h ▸ hSind) (hC'.indep C)
                disj := List.pairwise_cons.mpr ⟨fun C hCm =>
                  Disjoint.mono_right (hC'.sub C hCm) Finset.disjoint_sdiff, hC'.disj⟩
                cover := by simp only [List.foldr_cons, hC'.cover]; exact Finset.union_sdiff_of_subset hSsub }, {
                below := by
                  simp only [children, frame, ite_eq_right hk1, ite_eq_right hs1, hpeel, ite_eq_left hall]
                  intro a ha
                  rw [List.mem_singleton.mp ha]
                  exact unaryChild G hSsub (by rw [hScard]; exact hs) (by omega) (Nat.sub_le _ _) hs hcard' hOre'
                nodes_le := by
                  dsimp [NodeCost.addGreedy]
                  have := hI'.nodes_le
                  have h2 : (k - 1) * s + s = k * s := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
                  omega
                widths_le := by dsimp [NodeCost.addGreedy]; have := hI'.widths_le; omega
                widthSq_le := by
                  dsimp [NodeCost.addGreedy]
                  have := hI'.widthSq_le
                  have hdist : (c'.widths + s) * s = c'.widths * s + s ^ 2 := by ring
                  omega
                widthPSq_le := by
                  dsimp [NodeCost.addGreedy]
                  have h1 := le_trans hI'.widthPSq_le
                    (Nat.mul_le_mul_left c'.widths (Nat.pow_le_pow_left hks_le 2))
                  have hdist : (c'.widths + s) * (k * s) ^ 2 = c'.widths * (k * s) ^ 2 + s * (k * s) ^ 2 := by ring
                  omega
                crossings_le := le_trans hI'.crossings_le
                  (Nat.mul_le_mul_left s (twiceEdges_mono G Finset.sdiff_subset))
                gains_le := by dsimp [NodeCost.addGreedy]; have := hI'.gains_le; omega
                fullShifts_le := hI'.fullShifts_le
                shortRounds_le := by dsimp [NodeCost.addGreedy]; have := hI'.shortRounds_le; omega
                rounds_le := by dsimp [NodeCost.addGreedy]; have := hI'.rounds_le; omega
                moves_le_rounds := hI'.moves_le_rounds, moves_le_shifts := hI'.moves_le_shifts
                shifts_le := hI'.shifts_le
                steps_le := by dsimp [NodeCost.addGreedy]; have := hI'.steps_le; omega
                pops_le := hI'.pops_le.trans (Nat.add_le_add
                  (Nat.mul_le_mul_left _ (show c'.widths + c'.nodes ≤ c'.widths + s + (c'.nodes + 1) by omega))
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le k 1))))
                pairChecks_le := hI'.pairChecks_le
                shortCharge_le := by dsimp [NodeCost.addGreedy]; have := hI'.shortCharge_le; omega }⟩
          · -- `∃ x ∈ V, k - 1 ≤ degIn G V x`: run cut search!
            simp only [Bool.eq_false_iff.mpr hall, Bool.false_eq_true, ↓reduceIte]
            have hmax : ∃ x ∈ V, k - 1 ≤ degIn G V x := by
              by_contra hno; push Not at hno
              apply hall
              rw [List.all_eq_true]
              intro x hx
              have := hno x ((Finset.mem_sort (· ≤ ·)).mp hx)
              simp only [decide_eq_true_eq]; omega
            have hpost := runCutSearch_spec G hk2 hs2 hVcard hOre hmax
            set out := runCutSearch G V k s
            have hout_eq : runCutSearch G V k s = out := rfl
            obtain ⟨hV1sub, hne1, hne0, _hrounds_cap, hout_rounds, hshort_cap, hmoves_r, hmoves_s,
                    hshifts_le, hfullSh_le, hpair_le, hpop, hbranch⟩ := hpost
            have hVNpop : V.card ≤ N := by simpa using card_le_univ V
            have hpopN : out.pairChecks ≤ N * (s + 1) + 6 * k * out.shortRounds :=
              hpop.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hVNpop) _)
            set V₀ := V \ out.V₁
            set V₁ := out.V₁
            have hcard_sum : V₀.card + V₁.card = k * s := by
              rw [Finset.card_sdiff_of_subset hV1sub, hVcard]
              have : V₁.card ≤ k * s := by rw [← hVcard]; exact Finset.card_le_card hV1sub
              omega
            have hshortCh_bound : out.shortRounds * (s * k ^ 2) ≤ 12 * (s * (k * s) ^ 2) := by
              have h1 := Nat.mul_le_mul_right (s * k ^ 2) hshort_cap
              have h2 : 12 * s ^ 2 * (s * k ^ 2) = 12 * (s * (k * s) ^ 2) := by ring
              omega
            by_cases hfull : out.isFull = true
            · -- Full stop (`Branch 5`)
              simp only [hfull, ↓reduceIte] at hbranch ⊢
              obtain ⟨hfull0, hfull1, hgain_cap, hTsub, hTind, hTdeg, hTcap0, hTcap1,
                      hOre0T, hOre1T, hlow0T, hlow1T, hh0, hh1, hcross, hTempty⟩ := hbranch
              set q₀ := V₀.card / s
              set q₁ := V₁.card / s
              set r₀ := V₀.card % s
              set r₁ := V₁.card % s
              set cr := crossEdges G V₀ V₁
              have hdiv0 : s * q₀ + r₀ = V₀.card := Nat.div_add_mod V₀.card s
              have hdiv1 : s * q₁ + r₁ = V₁.card := Nat.div_add_mod V₁.card s
              have hm0 : r₀ < s := Nat.mod_lt V₀.card (by omega : 0 < s)
              have hm1 : r₁ < s := Nat.mod_lt V₁.card (by omega : 0 < s)
              have hq0_pos : 1 ≤ q₀ := Nat.div_pos hfull0 (by omega)
              have hq1_pos : 1 ≤ q₁ := Nat.div_pos hfull1 (by omega)
              by_cases hrem0 : r₀ = 0 ∧ r₁ = 0
              · -- Subbranch 5a: exact split (`r₀ = r₁ = 0`, `q₀ + q₁ = k`, `out.T = ∅`)
                simp only [hrem0, and_self, ↓reduceIte]
                have hT0 : out.T = ∅ := hTempty hrem0
                have hqsum : q₀ + q₁ = k := by
                  have h1 : s * (q₀ + q₁) = s * k := by
                    have := Nat.mul_add s q₀ q₁
                    have := mul_comm s k
                    omega
                  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) h1
                have hV0c : V₀.card = q₀ * s := by rw [← hdiv0, hrem0.1, add_zero, mul_comm]
                have hV1c : V₁.card = q₁ * s := by rw [← hdiv1, hrem0.2, add_zero, mul_comm]
                have hOre0 : HasStrictOreOn G V₀ q₀ := by
                  rw [hT0, Finset.sdiff_empty] at hOre0T; exact hOre0T
                have hOre1 : HasStrictOreOn G V₁ q₁ := by
                  rw [hT0, Finset.sdiff_empty] at hOre1T; exact hOre1T
                have hrec0 := ih V₀ q₀ s (by omega) hq0_pos hs hV0c hOre0
                have hrec1 := ih V₁ q₁ s (by omega) hq1_pos hs hV1c hOre1
                cases hres0 : strictNode G V₀ q₀ s fuel with
                | mk cls0 c0 =>
                  cases hres1 : strictNode G V₁ q₁ s fuel with
                  | mk cls1 c1 =>
                    rw [hres0] at hrec0; rw [hres1] at hrec1
                    dsimp only
                    obtain ⟨hC0, hI0⟩ := hrec0
                    obtain ⟨hC1, hI1⟩ := hrec1
                    have hq0_le : q₀ * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
                    have hq1_le : q₁ * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
                    refine ⟨{
                      len := by rw [List.length_append, hC0.len, hC1.len, hqsum]
                      sub := fun C hCm => by
                        rcases List.mem_append.mp hCm with h0 | h1
                        · exact Subset.trans (hC0.sub C h0) Finset.sdiff_subset
                        · exact Subset.trans (hC1.sub C h1) hV1sub
                      card_eq := fun C hCm => (List.mem_append.mp hCm).elim (hC0.card_eq C) (hC1.card_eq C)
                      indep := fun C hCm => (List.mem_append.mp hCm).elim (hC0.indep C) (hC1.indep C)
                      disj := List.pairwise_append.mpr ⟨hC0.disj, hC1.disj, fun C0 h0 C1 h1 =>
                        Disjoint.mono (hC0.sub C0 h0) (hC1.sub C1 h1) Finset.sdiff_disjoint⟩
                      cover := by rw [foldr_union_append, hC0.cover, hC1.cover]; exact Finset.sdiff_union_of_subset hV1sub }, {
                      below := by
                        simp only [children, frame, ite_eq_right hk1, ite_eq_right hs1, hpeel, ite_eq_right hall,
                          hout_eq, ite_eq_left hfull, show out.V₁ = V₁ from rfl,
                          show (V \ V₁).card % s = r₀ from rfl, show V₁.card % s = r₁ from rfl,
                          ite_eq_left hrem0]
                        exact binaryChildren G sdiff_subset hV1sub sdiff_disjoint hq0_pos hq1_pos
                          hqsum.le hs hV0c hV1c hOre0 hOre1
                      nodes_le := by dsimp [NodeCost.combineFull]; have := hI0.nodes_le; have := hI1.nodes_le; omega
                      widths_le := by
                        dsimp [NodeCost.combineFull]
                        have h0 := hI0.widths_le; have h1 := hI1.widths_le
                        have hsum : s + (2 * q₀ - 1) * s + (2 * q₁ - 1) * s = (2 * k - 1) * s := by
                          have : 1 + (2 * q₀ - 1) + (2 * q₁ - 1) = 2 * k - 1 := by omega
                          calc s + (2 * q₀ - 1) * s + (2 * q₁ - 1) * s
                              = (1 + (2 * q₀ - 1) + (2 * q₁ - 1)) * s := by ring
                            _ = (2 * k - 1) * s := by rw [this]
                        omega
                      widthSq_le := by
                        dsimp [NodeCost.combineFull]
                        have := hI0.widthSq_le; have := hI1.widthSq_le
                        have : (s + c0.widths + c1.widths) * s = s ^ 2 + c0.widths * s + c1.widths * s := by ring
                        omega
                      widthPSq_le := by
                        dsimp [NodeCost.combineFull]
                        have h0 := le_trans hI0.widthPSq_le (Nat.mul_le_mul_left c0.widths (Nat.pow_le_pow_left hq0_le 2))
                        have h1 := le_trans hI1.widthPSq_le (Nat.mul_le_mul_left c1.widths (Nat.pow_le_pow_left hq1_le 2))
                        have : (s + c0.widths + c1.widths) * (k * s) ^ 2 =
                            s * (k * s) ^ 2 + c0.widths * (k * s) ^ 2 + c1.widths * (k * s) ^ 2 := by ring
                        omega
                      crossings_le := by
                        dsimp [NodeCost.combineFull]
                        have h0 := hI0.crossings_le; have h1 := hI1.crossings_le
                        have hsp : twiceEdges G V₀ + twiceEdges G V₁ + 2 * cr = twiceEdges G V :=
                          twiceEdges_split G hV1sub
                        have hdist : s * twiceEdges G V₀ + s * twiceEdges G V₁ + 2 * (s * cr) =
                            s * twiceEdges G V := by rw [← hsp]; ring
                        omega
                      gains_le := by dsimp [NodeCost.combineFull]; have := hI0.gains_le; have := hI1.gains_le; omega
                      fullShifts_le := by dsimp [NodeCost.combineFull]; have := hI0.fullShifts_le; have := hI1.fullShifts_le; omega
                      shortRounds_le := by dsimp [NodeCost.combineFull]; have := hI0.shortRounds_le; have := hI1.shortRounds_le; omega
                      rounds_le := by dsimp [NodeCost.combineFull]; have := hI0.rounds_le; have := hI1.rounds_le; omega
                      moves_le_rounds := by dsimp [NodeCost.combineFull]; have := hI0.moves_le_rounds; have := hI1.moves_le_rounds; omega
                      moves_le_shifts := by dsimp [NodeCost.combineFull]; have := hI0.moves_le_shifts; have := hI1.moves_le_shifts; omega
                      shifts_le := by dsimp [NodeCost.combineFull]; have := hI0.shifts_le; have := hI1.shifts_le; omega
                      steps_le := by dsimp [NodeCost.combineFull]; have := hI0.steps_le; have := hI1.steps_le; omega
                      pops_le := by
                        have h0 := hI0.pops_le.trans (Nat.add_le_add_left
                          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (by omega : q₀ ≤ k))) _)
                        have h1 := hI1.pops_le.trans (Nat.add_le_add_left
                          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (by omega : q₁ ≤ k))) _)
                        dsimp only [NodeCost.combineFull]
                        exact (Nat.add_le_add (Nat.add_le_add hpopN h0) h1).trans (by apply le_of_eq; ring)
                      pairChecks_le := by dsimp [NodeCost.combineFull]; have := hI0.pairChecks_le; have := hI1.pairChecks_le; omega
                      shortCharge_le := by dsimp [NodeCost.combineFull]; have := hI0.shortCharge_le; have := hI1.shortCharge_le; omega }⟩
              · -- Subbranch 5b: quota completion (`r₀ + r₁ = s`, `q₀ + q₁ + 1 = k`)
                simp only [hrem0, ↓reduceIte]
                have hrem_s : r₀ + r₁ = s := by
                  have hmul : s * (q₀ + q₁) + (r₀ + r₁) = s * k := by
                    have := Nat.mul_add s q₀ q₁; have := mul_comm s k; omega
                  have hle : q₀ + q₁ ≤ k :=
                    Nat.le_of_mul_le_mul_left (by omega : s * (q₀ + q₁) ≤ s * k) (by omega)
                  have hdvd : s ∣ r₀ + r₁ := by
                    refine ⟨k - (q₀ + q₁), ?_⟩
                    have := Nat.mul_sub_left_distrib s k (q₀ + q₁); omega
                  rcases hdvd with ⟨c, hc⟩
                  have hc1 : c = 1 := by
                    have hpos : 1 ≤ c := by
                      by_contra h; have : c = 0 := by omega
                      rw [this, mul_zero] at hc; omega
                    have hlt : c < 2 := by
                      by_contra h
                      have : 2 * s ≤ s * c := by have := Nat.mul_le_mul_left s (by omega : 2 ≤ c); linarith
                      omega
                    omega
                  rw [hc1, mul_one] at hc; exact hc
                have hqsum : q₀ + q₁ + 1 = k := by
                  have h1 : s * (q₀ + q₁ + 1) = s * k := by
                    have : s * (q₀ + q₁ + 1) = s * q₀ + s * q₁ + s := by ring
                    have := mul_comm s k
                    omega
                  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) h1
                have hqspec := completeQuotas_spec G hk2 hs2 hVcard hOre hV1sub hfull0 hfull1
                  hrem_s hTsub hTind (fun x hx => (hTdeg x hx).1) (fun x hx => (hTdeg x hx).2.1)
                  (fun x hx => (hTdeg x hx).2.2) hTcap0 hTcap1 hOre0T hOre1T
                  hlow0T hlow1T hh0 hh1 hcross
                cases hqres : completeQuotas G V V₁ out.T k s with
                | mk S qSteps =>
                  rw [hqres] at hqspec
                  obtain ⟨_hTS, hSsub, hSind, hScard, _hSV0, _hSV1, hV0Sc, hV1Sc, hOre0S, hOre1S, hqSteps_le⟩ := hqspec
                  have hV0Sc' : (V₀ \ S).card = q₀ * s := by rw [hV0Sc, mul_comm]
                  have hV1Sc' : (V₁ \ S).card = q₁ * s := by rw [hV1Sc, mul_comm]
                  have hrec0 := ih (V₀ \ S) q₀ s (by have : (V₀ \ S).card ≤ V₀.card := Finset.card_le_card Finset.sdiff_subset; omega)
                    hq0_pos hs hV0Sc' hOre0S
                  have hrec1 := ih (V₁ \ S) q₁ s (by have : (V₁ \ S).card ≤ V₁.card := Finset.card_le_card Finset.sdiff_subset; omega)
                    hq1_pos hs hV1Sc' hOre1S
                  cases hres0 : strictNode G (V₀ \ S) q₀ s fuel with
                  | mk cls0 c0 =>
                    cases hres1 : strictNode G (V₁ \ S) q₁ s fuel with
                    | mk cls1 c1 =>
                      rw [hres0] at hrec0; rw [hres1] at hrec1
                      dsimp only
                      obtain ⟨hC0, hI0⟩ := hrec0
                      obtain ⟨hC1, hI1⟩ := hrec1
                      have hq0_le : q₀ * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
                      have hq1_le : q₁ * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
                      refine ⟨{
                        len := by simp [hC0.len, hC1.len]; omega
                        sub := fun C hCm => by
                          rcases List.mem_cons.mp hCm with rfl | hrest
                          · exact hSsub
                          · rcases List.mem_append.mp hrest with h0 | h1
                            · exact Subset.trans (hC0.sub C h0) (Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
                            · exact Subset.trans (hC1.sub C h1) (Subset.trans Finset.sdiff_subset hV1sub)
                        card_eq := fun C hCm => (List.mem_cons.mp hCm).elim (fun h => h ▸ hScard)
                          (fun h => (List.mem_append.mp h).elim (hC0.card_eq C) (hC1.card_eq C))
                        indep := fun C hCm => (List.mem_cons.mp hCm).elim (fun h => h ▸ hSind)
                          (fun h => (List.mem_append.mp h).elim (hC0.indep C) (hC1.indep C))
                        disj := List.pairwise_cons.mpr ⟨fun C hCm => by
                          rcases List.mem_append.mp hCm with h0 | h1
                          · exact Disjoint.mono_right (hC0.sub C h0) Finset.disjoint_sdiff
                          · exact Disjoint.mono_right (hC1.sub C h1) Finset.disjoint_sdiff,
                          List.pairwise_append.mpr ⟨hC0.disj, hC1.disj, fun C0 h0 C1 h1 =>
                            Disjoint.mono (Subset.trans (hC0.sub C0 h0) Finset.sdiff_subset)
                              (Subset.trans (hC1.sub C1 h1) Finset.sdiff_subset) Finset.sdiff_disjoint⟩⟩
                        cover := by
                          simp only [List.foldr_cons, foldr_union_append, hC0.cover, hC1.cover]
                          ext v; simp only [mem_union, mem_sdiff, V₀]
                          exact ⟨fun h => h.elim (fun hv => hSsub hv) (fun h' => h'.elim (fun ⟨⟨hv, _⟩, _⟩ => hv) (fun ⟨hv, _⟩ => hV1sub hv)),
                                 fun hv => if hS : v ∈ S then Or.inl hS
                                   else if h1 : v ∈ V₁ then Or.inr (Or.inr ⟨h1, hS⟩)
                                   else Or.inr (Or.inl ⟨⟨hv, h1⟩, hS⟩)⟩ }, {
                        below := by
                          simp only [children, frame, ite_eq_right hk1, ite_eq_right hs1, hpeel, ite_eq_right hall,
                            hout_eq, ite_eq_left hfull, show out.V₁ = V₁ from rfl,
                            show (V \ V₁).card % s = r₀ from rfl, show V₁.card % s = r₁ from rfl,
                            ite_eq_right hrem0, hqres]
                          exact binaryChildren G (Subset.trans sdiff_subset sdiff_subset)
                            (Subset.trans sdiff_subset hV1sub)
                            (Disjoint.mono sdiff_subset sdiff_subset sdiff_disjoint)
                            hq0_pos hq1_pos (by rw [← hqsum]; exact Nat.le_succ _) hs hV0Sc' hV1Sc' hOre0S hOre1S
                        nodes_le := by
                          dsimp [NodeCost.combineFull]
                          have := hI0.nodes_le; have := hI1.nodes_le
                          have hle0 : (V₀ \ S).card ≤ V₀.card := Finset.card_le_card Finset.sdiff_subset
                          have hle1 : (V₁ \ S).card ≤ V₁.card := Finset.card_le_card Finset.sdiff_subset
                          omega
                        widths_le := by
                          dsimp [NodeCost.combineFull]
                          have h0 := hI0.widths_le; have h1 := hI1.widths_le
                          have hsum : s + (2 * q₀ - 1) * s + (2 * q₁ - 1) * s ≤ (2 * k - 1) * s := by
                            have : 1 + (2 * q₀ - 1) + (2 * q₁ - 1) ≤ 2 * k - 1 := by omega
                            calc s + (2 * q₀ - 1) * s + (2 * q₁ - 1) * s
                                = (1 + (2 * q₀ - 1) + (2 * q₁ - 1)) * s := by ring
                              _ ≤ (2 * k - 1) * s := Nat.mul_le_mul_right s this
                          omega
                        widthSq_le := by
                          dsimp [NodeCost.combineFull]
                          have := hI0.widthSq_le; have := hI1.widthSq_le
                          have : (s + c0.widths + c1.widths) * s = s ^ 2 + c0.widths * s + c1.widths * s := by ring
                          omega
                        widthPSq_le := by
                          dsimp [NodeCost.combineFull]
                          have h0 := le_trans hI0.widthPSq_le (Nat.mul_le_mul_left c0.widths (Nat.pow_le_pow_left hq0_le 2))
                          have h1 := le_trans hI1.widthPSq_le (Nat.mul_le_mul_left c1.widths (Nat.pow_le_pow_left hq1_le 2))
                          have : (s + c0.widths + c1.widths) * (k * s) ^ 2 =
                              s * (k * s) ^ 2 + c0.widths * (k * s) ^ 2 + c1.widths * (k * s) ^ 2 := by ring
                          omega
                        crossings_le := by
                          dsimp [NodeCost.combineFull]
                          have h0 := le_trans hI0.crossings_le (Nat.mul_le_mul_left s (twiceEdges_mono G Finset.sdiff_subset))
                          have h1 := le_trans hI1.crossings_le (Nat.mul_le_mul_left s (twiceEdges_mono G Finset.sdiff_subset))
                          have hsp : twiceEdges G V₀ + twiceEdges G V₁ + 2 * cr = twiceEdges G V :=
                            twiceEdges_split G hV1sub
                          have hdist : s * twiceEdges G V₀ + s * twiceEdges G V₁ + 2 * (s * cr) =
                              s * twiceEdges G V := by rw [← hsp]; ring
                          omega
                        gains_le := by dsimp [NodeCost.combineFull]; have := hI0.gains_le; have := hI1.gains_le; omega
                        fullShifts_le := by dsimp [NodeCost.combineFull]; have := hI0.fullShifts_le; have := hI1.fullShifts_le; omega
                        shortRounds_le := by dsimp [NodeCost.combineFull]; have := hI0.shortRounds_le; have := hI1.shortRounds_le; omega
                        rounds_le := by dsimp [NodeCost.combineFull]; have := hI0.rounds_le; have := hI1.rounds_le; omega
                        moves_le_rounds := by dsimp [NodeCost.combineFull]; have := hI0.moves_le_rounds; have := hI1.moves_le_rounds; omega
                        moves_le_shifts := by dsimp [NodeCost.combineFull]; have := hI0.moves_le_shifts; have := hI1.moves_le_shifts; omega
                        shifts_le := by dsimp [NodeCost.combineFull]; have := hI0.shifts_le; have := hI1.shifts_le; omega
                        steps_le := by dsimp [NodeCost.combineFull]; have := hI0.steps_le; have := hI1.steps_le; omega
                        pops_le := by
                          have h0 := hI0.pops_le.trans (Nat.add_le_add_left
                            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (by omega : q₀ ≤ k))) _)
                          have h1 := hI1.pops_le.trans (Nat.add_le_add_left
                            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (by omega : q₁ ≤ k))) _)
                          dsimp only [NodeCost.combineFull]
                          exact (Nat.add_le_add (Nat.add_le_add hpopN h0) h1).trans (by apply le_of_eq; ring)
                        pairChecks_le := by dsimp [NodeCost.combineFull]; have := hI0.pairChecks_le; have := hI1.pairChecks_le; omega
                        shortCharge_le := by dsimp [NodeCost.combineFull]; have := hI0.shortCharge_le; have := hI1.shortCharge_le; omega }⟩
            · -- Short stop (`Branch 6`)
              simp only [Bool.eq_false_iff.mpr hfull, Bool.false_eq_true, ↓reduceIte] at hbranch ⊢
              set A := if out.shortIsV1 then out.V₁ else V \ out.V₁
              have hAV : A ⊆ V := by
                by_cases h1 : out.shortIsV1
                · simp only [A, h1, ↓reduceIte]; exact hV1sub
                · simp only [A, Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]; exact Finset.sdiff_subset
              obtain ⟨_hA1, hAs, hgain_s2, hindA, hdA, hdB, hnoR3⟩ := hbranch
              have hsspec := shortSideClass_spec G hk2 hVcard hOre hAV hAs hindA hdA hdB
                (fun c hc hdc y hy z hz hne hna hdy hdz hny hnz =>
                  hna (hnoR3 c hc hdc y hy z hz hne hdy hdz hny hnz)) hnoPendant
              cases hsres : shortSideClass G V A k s with
              | mk S sSteps =>
                rw [hsres] at hsspec
                obtain ⟨hSsub, hSind, hScard, hOre', hsSteps_le⟩ := hsspec
                have hcard' : (V \ S).card = (k - 1) * s := by
                  rw [Finset.card_sdiff_of_subset hSsub, hVcard, hScard]
                  have : (k - 1) * s + s = k * s := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
                  omega
                have hfuel' : (V \ S).card ≤ fuel := by
                  rw [hcard']
                  have : (k - 1) * s + s = k * s := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
                  have hks : k * s ≤ fuel + 1 := hVcard ▸ hfuel
                  omega
                have hrec := ih (V \ S) (k - 1) s hfuel' (by omega) hs hcard' hOre'
                cases hres' : strictNode G (V \ S) (k - 1) s fuel with
                | mk cls' c' =>
                  rw [hres'] at hrec
                  dsimp only
                  obtain ⟨hC', hI'⟩ := hrec
                  have hks_le : (k - 1) * s ≤ k * s := Nat.mul_le_mul_right s (Nat.sub_le k 1)
                  have hW_step : (2 * (k - 1) - 1) * s + s ≤ (2 * k - 1) * s := by
                    have h1 : (2 * (k - 1) - 1) + 1 ≤ 2 * k - 1 := by omega
                    calc (2 * (k - 1) - 1) * s + s = ((2 * (k - 1) - 1) + 1) * s := (Nat.add_one_mul _ s).symm
                      _ ≤ (2 * k - 1) * s := Nat.mul_le_mul_right s h1
                  refine ⟨{
                    len := by simp [hC'.len]; omega
                    sub := fun C hCm => (List.mem_cons.mp hCm).elim (fun h => h ▸ hSsub)
                      (fun h => Subset.trans (hC'.sub C h) Finset.sdiff_subset)
                    card_eq := fun C hCm => (List.mem_cons.mp hCm).elim (fun h => h ▸ hScard) (hC'.card_eq C)
                    indep := fun C hCm => (List.mem_cons.mp hCm).elim (fun h => h ▸ hSind) (hC'.indep C)
                    disj := List.pairwise_cons.mpr ⟨fun C hCm =>
                      Disjoint.mono_right (hC'.sub C hCm) Finset.disjoint_sdiff, hC'.disj⟩
                    cover := by simp only [List.foldr_cons, hC'.cover]; exact Finset.union_sdiff_of_subset hSsub }, {
                    below := by
                      simp only [children, frame, ite_eq_right hk1, ite_eq_right hs1, hpeel, ite_eq_right hall,
                        hout_eq, ite_eq_right hfull,
                        show (if out.shortIsV1 then out.V₁ else V \ out.V₁) = A from rfl, hsres]
                      intro a ha
                      rw [List.mem_singleton.mp ha]
                      exact unaryChild G hSsub (by rw [hScard]; exact hs) (by omega) (Nat.sub_le _ _) hs hcard' hOre'
                    nodes_le := by
                      dsimp [NodeCost.addShort]
                      have := hI'.nodes_le
                      have : (k - 1) * s + s = k * s := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
                      omega
                    widths_le := by dsimp [NodeCost.addShort]; have := hI'.widths_le; omega
                    widthSq_le := by
                      dsimp [NodeCost.addShort]
                      have := hI'.widthSq_le
                      have : (c'.widths + s) * s = c'.widths * s + s ^ 2 := by ring
                      omega
                    widthPSq_le := by
                      dsimp [NodeCost.addShort]
                      have h1 := le_trans hI'.widthPSq_le
                        (Nat.mul_le_mul_left c'.widths (Nat.pow_le_pow_left hks_le 2))
                      have : (c'.widths + s) * (k * s) ^ 2 = c'.widths * (k * s) ^ 2 + s * (k * s) ^ 2 := by ring
                      omega
                    crossings_le := le_trans hI'.crossings_le
                      (Nat.mul_le_mul_left s (twiceEdges_mono G Finset.sdiff_subset))
                    gains_le := by dsimp [NodeCost.addShort]; have := hI'.gains_le; omega
                    fullShifts_le := by dsimp [NodeCost.addShort]; have := hI'.fullShifts_le; omega
                    shortRounds_le := by dsimp [NodeCost.addShort]; have := hI'.shortRounds_le; omega
                    rounds_le := by dsimp [NodeCost.addShort]; have := hI'.rounds_le; omega
                    moves_le_rounds := by dsimp [NodeCost.addShort]; have := hI'.moves_le_rounds; omega
                    moves_le_shifts := by dsimp [NodeCost.addShort]; have := hI'.moves_le_shifts; omega
                    shifts_le := by dsimp [NodeCost.addShort]; have := hI'.shifts_le; omega
                    steps_le := by dsimp [NodeCost.addShort]; have := hI'.steps_le; omega
                    pops_le := by
                      have h0 := hI'.pops_le.trans (Nat.add_le_add_left
                        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (Nat.sub_le k 1))) _)
                      dsimp only [NodeCost.addShort]
                      exact (Nat.add_le_add h0 hpopN).trans (by apply le_of_eq; ring)
                    pairChecks_le := by dsimp [NodeCost.addShort]; have := hI'.pairChecks_le; omega
                    shortCharge_le := by dsimp [NodeCost.addShort]; have := hI'.shortCharge_le; omega }⟩

/-! ### 3. Converting `ClassPart` to a Coloring & Full Table 2 `StrictCost` Assembly -/

/-- Convert a list of `k` classes partitioning `Fin N` into a color map `Fin N → Fin k`. -/
def classesToColoring (k : ℕ) (hk : 1 ≤ k) (classes : List (Finset (Fin N))) (v : Fin N) : Fin k :=
  let idx := classes.findIdx (fun C => decide (v ∈ C))
  if h : idx < k then ⟨idx, h⟩ else ⟨0, hk⟩

omit [DecidableRel G.Adj] in
lemma classesToColoring_spec {k s : ℕ} {classes : List (Finset (Fin N))}
    (hk : 1 ≤ k) (hC : ClassPart G Finset.univ k s classes) :
    let c := classesToColoring k hk classes
    IsProperColoring G k c ∧ ∀ i : Fin k, (colorClass c i).card = s := by
  set c := classesToColoring k hk classes
  have hmem_iff : ∀ (v : Fin N) (i : Fin k),
      c v = i ↔ v ∈ classes[i.val]'(hC.len.symm ▸ i.isLt) := by
    intro v i
    have hv_ex : ∃ C ∈ classes, decide (v ∈ C) = true := by
      have hv : v ∈ classes.foldr (· ∪ ·) ∅ := by rw [hC.cover]; exact Finset.mem_univ v
      obtain ⟨C, hCm, hvC⟩ := mem_foldr_union.mp hv
      exact ⟨C, hCm, decide_eq_true hvC⟩
    set idx := classes.findIdx (fun C => decide (v ∈ C))
    have hidx_lt : idx < classes.length := List.findIdx_lt_length.mpr hv_ex
    have hidx_k : idx < k := hC.len ▸ hidx_lt
    have hv_idx : v ∈ classes[idx]'hidx_lt := by
      have h := List.findIdx_getElem (p := fun C => decide (v ∈ C)) (xs := classes) (w := hidx_lt)
      simpa using h
    have hc_eq : c v = ⟨idx, hidx_k⟩ := by
      unfold c classesToColoring; simp [idx, hidx_k]
    constructor
    · intro hci
      have hval : idx = i.val := congrArg Fin.val (hc_eq.symm.trans hci)
      simpa [hval] using hv_idx
    · intro hvi
      have heq_idx : idx = i.val := by
        by_contra hne
        have hdisj : Disjoint (classes[idx]'hidx_lt) (classes[i.val]'(hC.len.symm ▸ i.isLt)) := by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hC.disj idx i.val hidx_lt (hC.len.symm ▸ i.isLt) hlt
          · exact (List.pairwise_iff_getElem.mp hC.disj i.val idx (hC.len.symm ▸ i.isLt) hidx_lt hgt).symm
        exact Finset.disjoint_left.mp hdisj hv_idx hvi
      rw [hc_eq]
      exact Fin.ext heq_idx
  refine ⟨?_, ?_⟩
  · intro u v huv heq
    have hu : u ∈ classes[(c u).val]'(hC.len.symm ▸ (c u).isLt) := (hmem_iff u (c u)).mp rfl
    have hv : v ∈ classes[(c u).val]'(hC.len.symm ▸ (c u).isLt) := (hmem_iff v (c u)).mp heq.symm
    exact hC.indep _ (List.getElem_mem _) u hu v hv huv
  · intro i
    have hcc : colorClass c i = classes[i.val]'(hC.len.symm ▸ i.isLt) := by
      ext v; simp only [colorClass, mem_filter, mem_univ, true_and]
      exact hmem_iff v i
    rw [hcc]
    exact hC.card_eq _ (List.getElem_mem _)

/-- Convert `NodeCost` on a padded graph of order `N` to the Table 2 `StrictCost` ledger. -/
def toStrictCost (N : ℕ) (nc : NodeCost) : StrictCost :=
  let probes := 32 * N ^ 2 * nc.nodes + 16 * N ^ 2 * nc.steps +
    N * nc.shortRounds + N * nc.shifts + 2 * N * nc.fullShifts + nc.pairChecks
  let work := probes + N * (nc.rounds + nc.shifts) + N ^ 2 * (nc.nodes + nc.widths)
  { paddedN := N
    nodes := nc.nodes
    widths := nc.widths
    crossings := nc.crossings
    gains := nc.gains
    fullShifts := nc.fullShifts
    shortRounds := nc.shortRounds
    rounds := nc.rounds
    moves := nc.moves
    shifts := nc.shifts
    steps := nc.steps
    pairChecks := nc.pairChecks
    shortCharge := nc.shortCharge
    probes := probes
    work := work }

/-- **Lemma 5.2 & Lemma 5.3 (`lem:sum`, `lem:probe`)**: All 16 Table 2 bounds hold for `toStrictCost`. -/
lemma toStrictCost_valid {n k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hN_eq : N = k * s) (hN_lt : N < 2 * n)
    (hOre : HasStrictOreOn G Finset.univ k)
    {nc : NodeCost} (hI : NodeCostInv G Finset.univ k s nc) :
    (toStrictCost N nc).Valid n := by
  have hN_pos : 1 ≤ N := by rw [hN_eq]; exact Nat.mul_pos hk hs
  have hcardU : (Finset.univ : Finset (Fin N)).card = N := by simp
  have hnodes : nc.nodes ≤ 2 * N := by have := hI.nodes_le; rw [hcardU] at this; omega
  have hwidths : nc.widths ≤ 2 * N := by
    have h1 := hI.widths_le
    have h2 : (2 * k - 1) * s ≤ 2 * (k * s) := by
      have : (2 * k - 1) * s ≤ (2 * k) * s := Nat.mul_le_mul_right s (by omega)
      linarith
    omega
  have hs_le_N : s ≤ N := by rw [hN_eq]; exact Nat.le_mul_of_pos_left s hk
  have hwidthSq : nc.widthSq ≤ 2 * N ^ 2 := by
    calc nc.widthSq ≤ nc.widths * s := hI.widthSq_le
      _ ≤ (2 * N) * N := Nat.mul_le_mul hwidths hs_le_N
      _ = 2 * N ^ 2 := by ring
  have hwidthPSq : nc.widthPSq ≤ 2 * N ^ 3 := by
    calc nc.widthPSq ≤ nc.widths * (k * s) ^ 2 := hI.widthPSq_le
      _ = nc.widths * N ^ 2 := by rw [hN_eq]
      _ ≤ (2 * N) * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hwidths
      _ = 2 * N ^ 3 := by ring
  have hcrossings : nc.crossings ≤ N ^ 2 := by
    have htw : twiceEdges G Finset.univ ≤ 2 * N * (k - 1) := by
      unfold twiceEdges
      calc ∑ v ∈ (Finset.univ : Finset (Fin N)), degIn G Finset.univ v
          ≤ ∑ _v ∈ (Finset.univ : Finset (Fin N)), (2 * k - 2) :=
            Finset.sum_le_sum (fun v _ => degIn_le_two_k_sub_two_of_strictOre G hk hOre (Finset.mem_univ v))
        _ = N * (2 * k - 2) := by simp
        _ = 2 * N * (k - 1) := by
          have hk2 : 2 * k - 2 = 2 * (k - 1) := by omega
          rw [hk2]; ring
    have h1 := hI.crossings_le
    have h2 : s * twiceEdges G Finset.univ ≤ 2 * N ^ 2 := by
      calc s * twiceEdges G Finset.univ
          ≤ s * (2 * N * (k - 1)) := Nat.mul_le_mul_left s htw
        _ ≤ s * (2 * N * k) := Nat.mul_le_mul_left s (Nat.mul_le_mul_left (2 * N) (Nat.sub_le k 1))
        _ = 2 * N * (k * s) := by ring
        _ = 2 * N ^ 2 := by rw [← hN_eq]; ring
    omega
  have hgains : nc.gains ≤ 3 * N ^ 2 := by have := hI.gains_le; omega
  have hfullShifts : nc.fullShifts ≤ nc.gains := hI.fullShifts_le
  have hshortRounds : nc.shortRounds ≤ 24 * N ^ 2 := by have := hI.shortRounds_le; omega
  have hN_le_N2 : N ≤ N ^ 2 := by
    calc N = N * 1 := (Nat.mul_one N).symm
      _ ≤ N * N := Nat.mul_le_mul_left N hN_pos
      _ = N ^ 2 := (sq N).symm
  have hrounds : nc.rounds ≤ 32 * N ^ 2 := by have := hI.rounds_le; omega
  have hshifts : nc.shifts ≤ 80 * N ^ 2 := by have := hI.shifts_le; omega
  have hsteps : nc.steps ≤ 12 * N := by have := hI.steps_le; omega
  have hshortCharge : nc.shortCharge ≤ 24 * N ^ 3 := by have := hI.shortCharge_le; omega
  have hpairChecks : nc.pairChecks ≤ nc.shortCharge := hI.pairChecks_le
  have hprobes : (toStrictCost N nc).probes ≤ 512 * N ^ 3 := by
    dsimp [toStrictCost]
    have h1 : 32 * N ^ 2 * nc.nodes ≤ 64 * N ^ 3 := by
      calc 32 * N ^ 2 * nc.nodes ≤ 32 * N ^ 2 * (2 * N) := Nat.mul_le_mul_left _ hnodes
        _ = 64 * N ^ 3 := by ring
    have h2 : 16 * N ^ 2 * nc.steps ≤ 192 * N ^ 3 := by
      calc 16 * N ^ 2 * nc.steps ≤ 16 * N ^ 2 * (12 * N) := Nat.mul_le_mul_left _ hsteps
        _ = 192 * N ^ 3 := by ring
    have h3 : N * nc.shortRounds ≤ 24 * N ^ 3 := by
      calc N * nc.shortRounds ≤ N * (24 * N ^ 2) := Nat.mul_le_mul_left _ hshortRounds
        _ = 24 * N ^ 3 := by ring
    have h4 : N * nc.shifts ≤ 80 * N ^ 3 := by
      calc N * nc.shifts ≤ N * (80 * N ^ 2) := Nat.mul_le_mul_left _ hshifts
        _ = 80 * N ^ 3 := by ring
    have h5 : 2 * N * nc.fullShifts ≤ 6 * N ^ 3 := by
      calc 2 * N * nc.fullShifts ≤ 2 * N * (3 * N ^ 2) := Nat.mul_le_mul_left _ (le_trans hfullShifts hgains)
        _ = 6 * N ^ 3 := by ring
    omega
  have hwork : (toStrictCost N nc).work ≤ 1024 * N ^ 3 := by
    dsimp [toStrictCost]
    have h1 : N * (nc.rounds + nc.shifts) ≤ 112 * N ^ 3 := by
      calc N * (nc.rounds + nc.shifts) ≤ N * (112 * N ^ 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 112 * N ^ 3 := by ring
    have h2 : N ^ 2 * (nc.nodes + nc.widths) ≤ 4 * N ^ 3 := by
      calc N ^ 2 * (nc.nodes + nc.widths) ≤ N ^ 2 * (4 * N) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * N ^ 3 := by ring
    dsimp [toStrictCost] at hprobes
    omega
  refine ⟨hN_lt, hnodes, hwidths, hcrossings, hgains, hfullShifts, hshortRounds, hrounds,
          hI.moves_le_rounds, hI.moves_le_shifts, hshifts, hsteps, hpairChecks, hshortCharge,
          hprobes, hwork⟩

end StrictAlgorithm

/-! ### 4. Theorem 1.1 (`thm:main` — Constructive `O(n^3)` & Universe-Polymorphic Existence) -/

/-- Top-level deterministic `O(n^3)` strict-Ore equitable `k`-coloring algorithm (`Theorem 1.1`). -/
def strictOreColor (n k : ℕ) (_hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Fin n → Fin k) × StrictCost :=
  if hnk : n ≤ k then
    (fun u => ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnk⟩,
     { paddedN := n, nodes := 0, widths := 0, crossings := 0, gains := 0, fullShifts := 0,
       shortRounds := 0, rounds := 0, moves := 0, shifts := 0, steps := 0,
       pairChecks := 0, shortCharge := 0, probes := 0, work := 0 })
  else
    let s := (n + k - 1) / k
    let N := k * s
    let Gpad := paddedGraph (N := N) G
    let (classes, nc) := strictNode Gpad Finset.univ k s N
    let cpad := classesToColoring k hk classes
    let c : Fin n → Fin k := fun u =>
      if hu : u.val < N then cpad ⟨u.val, hu⟩ else ⟨0, hk⟩
    (c, toStrictCost N nc)

/-- Specification of `strictOreColor`. -/
theorem strictOreColor_spec (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * k - 1)) :
    let res := strictOreColor n k hn hk G
    IsEquitableColoring G k res.1 ∧
    IsEquitableColoringFloorCeil G k res.1 ∧
    res.2.Valid n := by
  unfold strictOreColor
  by_cases hnk : n ≤ k
  · simp only [hnk, ↓reduceDIte]
    have heq := direct_coloring_equitable hnk G
    refine ⟨heq, (isEquitableColoring_iff_floorCeil G hk _).mp heq, ?_⟩
    dsimp only [StrictCost.Valid]
    refine ⟨by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl,
            Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, Nat.zero_le _, Nat.zero_le _,
            le_rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · simp only [hnk, ↓reduceDIte]
    have hkn : k < n := by omega
    obtain ⟨hnN, hN_lt_nk, hN_lt_2n, hs2⟩ := padSize_bounds hn hk hkn
    set s := (n + k - 1) / k
    set N := k * s
    set Gpad := paddedGraph (N := N) G
    have hOrePad : HasOreDegreeLe Gpad (2 * k - 1) :=
      paddedGraph_hasOre hnN (by omega) G hOre
    have hOreUniv : HasStrictOreOn Gpad Finset.univ k := by
      intro u _ v _ huv
      have hdu : degIn Gpad Finset.univ u = Gpad.degree u := degIn_univ Gpad u
      have hdv : degIn Gpad Finset.univ v = Gpad.degree v := degIn_univ Gpad v
      rw [hdu, hdv]
      exact hOrePad u v huv
    have hcardU : (Finset.univ : Finset (Fin N)).card = k * s := by simp [N]
    have hspec := strictNode_spec Gpad N Finset.univ k s (by simp) hk (by omega) hcardU hOreUniv
    cases hres : strictNode Gpad Finset.univ k s N with
    | mk classes nc =>
      rw [hres] at hspec
      dsimp only
      obtain ⟨hC, hI⟩ := hspec
      obtain ⟨hprop, hcard_cls⟩ := classesToColoring_spec Gpad hk hC
      have hc_eq : (fun u : Fin n => if hu : u.val < N then classesToColoring k hk classes ⟨u.val, hu⟩ else ⟨0, hk⟩) =
          (fun u : Fin n => classesToColoring k hk classes ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnN⟩) := by
        funext u
        simp only [Nat.lt_of_lt_of_le u.isLt hnN, ↓reduceDIte]
      rw [hc_eq]
      have heq := unpad_coloring_equitable hnN G (classesToColoring k hk classes) hprop hcard_cls
      exact ⟨heq, (isEquitableColoring_iff_floorCeil G hk _).mp heq,
             toStrictCost_valid Gpad hk (by omega) rfl hN_lt_2n hOreUniv hI⟩

/-- **Theorem 1.1 (`thm:main`)**: Constructive `O(n^3)` strict-Ore equitable coloring theorem. -/
theorem theorem1_1_strictOre : KKMS.SpecGate.Theorem1_StrictOreStmt :=
  ⟨strictOreColor, strictOreColor_spec⟩

private def pullGraph {V : Type*} {n : ℕ} (G : SimpleGraph V) (e : V ≃ Fin n) :
    SimpleGraph (Fin n) := G.comap e.symm

private instance instDecidableRelPullGraph {V : Type*} {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) :
    DecidableRel (pullGraph G e).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj (e.symm a) (e.symm b)))

/-- **Theorem 1.1 (Universe-Polymorphic Existence on Arbitrary Finite Vertex Types)**. -/
theorem theorem1_1_existence.{u} : KKMS.SpecGate.Theorem1_StrictOreExistenceStmt.{u} := by
  intro V _ G _ k hk hOre
  set n := Fintype.card V
  by_cases hn0 : n = 0
  · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    refine ⟨fun v => hEmpty.elim v, ⟨fun u => hEmpty.elim u, fun i j => ?_⟩⟩
    have h0 : (colorClass (fun v : V => hEmpty.elim v) i).card = 0 := by
      unfold colorClass
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v; exact hEmpty.elim v
    omega
  · have hn : 1 ≤ n := by omega
    let e : V ≃ Fin n := Fintype.equivFin V
    let G' : SimpleGraph (Fin n) := pullGraph G e
    have hdeg_eq : ∀ x : Fin n, G'.degree x = G.degree (e.symm x) := by
      intro x
      classical
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
      · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy
      · intro y₁ _ y₂ _ h; exact e.symm.injective h
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        rw [SimpleGraph.mem_neighborFinset]
        show G.Adj (e.symm x) (e.symm (e w))
        simpa using hw
    have hOre' : HasOreDegreeLe G' (2 * k - 1) := by
      intro u v huv
      rw [hdeg_eq u, hdeg_eq v]
      exact hOre (e.symm u) (e.symm v) huv
    obtain ⟨heq', _, _⟩ := strictOreColor_spec n k hn hk G' hOre'
    set c' := (strictOreColor n k hn hk G').1
    refine ⟨fun v => c' (e v), ⟨?_, ?_⟩⟩
    · intro u v huv
      apply heq'.1 (e u) (e v)
      show G.Adj (e.symm (e u)) (e.symm (e v))
      simpa using huv
    · intro i j
      have hcc_eq : ∀ t : Fin k, (colorClass (fun v => c' (e v)) t).card = (colorClass c' t).card := by
        intro t
        refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
        · intro v hv; simp only [colorClass, mem_filter, mem_univ, true_and] at hv ⊢; exact hv
        · intro v₁ _ v₂ _ h; exact e.injective h
        · intro x hx
          simp only [colorClass, mem_filter, mem_univ, true_and] at hx
          exact ⟨e.symm x, by simp only [colorClass, mem_filter, mem_univ, true_and, e.apply_symm_apply]; exact hx,
                 e.apply_symm_apply x⟩
      rw [hcc_eq i, hcc_eq j]
      exact heq'.2 i j

/-! ### 5. Corollary 1.4 (`cor:factor`, Cubic-Time `K_s`-Factor) -/

/-- Deterministic `O(n^3)` `K_s`-factor algorithm via complementation + `strictOreColor`. -/
def cliqueFactorAlg (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (J : SimpleGraph (Fin (k * s))) [DecidableRel J.Adj] :
    (Fin (k * s) → Fin k) × StrictCost :=
  strictOreColor (k * s) k (Nat.mul_pos hk hs) hk Jᶜ

/-- **Corollary 1.4 (`cor:factor`)**. -/
theorem corollary1_4_cliqueFactor : KKMS.SpecGate.Corollary1_4_CliqueFactorStmt := by
  refine ⟨cliqueFactorAlg, ?_⟩
  intro k s hk hs J _ hdegJ
  have hn : 1 ≤ k * s := Nat.mul_pos hk hs
  have hdegC : ∀ u : Fin (k * s), Jᶜ.degree u + J.degree u = k * s - 1 := by
    intro u
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (Jᶜ.neighborFinset u) (J.neighborFinset u) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rw [SimpleGraph.mem_neighborFinset] at h1 h2
      exact h1.2 h2
    have hunion : Jᶜ.neighborFinset u ∪ J.neighborFinset u = Finset.univ.erase u := by
      ext v
      simp only [mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, mem_erase, mem_univ, and_true]
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hadj : J.Adj u v <;> simp [huv, Ne.symm huv, hadj]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
  have hOreC : HasOreDegreeLe Jᶜ (2 * k - 1) := by
    intro u v huv
    have hne : u ≠ v := huv.1
    have hnadj : ¬ J.Adj u v := huv.2
    have hu := hdegC u
    have hv := hdegC v
    have hJ := hdegJ u v hne hnadj
    omega
  obtain ⟨heq, hfc, hval⟩ := strictOreColor_spec (k * s) k hn hk Jᶜ hOreC
  refine ⟨⟨?_, ?_⟩, hval⟩
  · intro i
    have h1 := hfc.2 i
    simp only [Fintype.card_fin] at h1
    have hdiv : (k * s) / k = s := Nat.mul_div_right s (by omega)
    have hceil : (k * s + k - 1) / k = s := by
      have : k * s + k - 1 = k * s + (k - 1) := by omega
      rw [this, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (by omega : k - 1 < k), add_zero]
    rw [hdiv, hceil] at h1
    rcases h1 with h | h <;> exact h
  · intro u v hne hcol
    by_contra hnadj
    exact heq.1 u v ⟨hne, hnadj⟩ hcol

/-! ### 6. Corollary 1.5 (`cor:digraph`, Directed Ore Condition OHS 1) -/

section DigraphOHS1

variable {n : ℕ}

/-- Move vertex `v` to position `0` in an ordering `ord : Fin n → Fin n`. -/
def moveToFront (hn : 1 ≤ n) (ord : Fin n → Fin n) (v : Fin n) : Fin n → Fin n :=
  fun u =>
    if u = v then ⟨0, hn⟩
    else if h : (ord u).val < (ord v).val then ⟨(ord u).val + 1, by omega⟩
    else ord u

/-- Move vertex `v` to position `n - 1` in an ordering `ord : Fin n → Fin n`. -/
def moveToBack (hn : 1 ≤ n) (ord : Fin n → Fin n) (v : Fin n) : Fin n → Fin n :=
  fun u =>
    if u = v then ⟨n - 1, by omega⟩
    else if (ord v).val < (ord u).val then ⟨(ord u).val - 1, by omega⟩
    else ord u

lemma moveToFront_inj (hn : 1 ≤ n) {ord : Fin n → Fin n} (hinj : Function.Injective ord) (v : Fin n) :
    Function.Injective (moveToFront hn ord v) := by
  intro a b hab
  unfold moveToFront at hab
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact ha.trans hb.symm
  · simp only [ha, hb, ↓reduceIte] at hab
    split_ifs at hab with h
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have h0 : (ord b).val = 0 := (congrArg Fin.val hab).symm
      have hvb : (ord v).val = 0 := by omega
      exact absurd (hinj (Fin.ext (h0.trans hvb.symm))) hb
  · simp only [ha, hb, ↓reduceIte] at hab
    split_ifs at hab with h
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have h0 : (ord a).val = 0 := congrArg Fin.val hab
      have hva : (ord v).val = 0 := by omega
      exact absurd (hinj (Fin.ext (h0.trans hva.symm))) ha
  · simp only [ha, hb, ↓reduceIte] at hab
    split_ifs at hab with h1 h2 h2
    · have := congrArg Fin.val hab; dsimp at this
      exact hinj (Fin.ext (by omega))
    · have := congrArg Fin.val hab; dsimp at this
      have : (ord b).val = (ord v).val := by omega
      exact absurd (hinj (Fin.ext this)) hb
    · have := congrArg Fin.val hab; dsimp at this
      have : (ord a).val = (ord v).val := by omega
      exact absurd (hinj (Fin.ext this)) ha
    · exact hinj hab

lemma moveToBack_inj (hn : 1 ≤ n) {ord : Fin n → Fin n} (hinj : Function.Injective ord) (v : Fin n) :
    Function.Injective (moveToBack hn ord v) := by
  intro a b hab
  unfold moveToBack at hab
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact ha.trans hb.symm
  · simp only [ha, hb, ↓reduceIte] at hab
    split_ifs at hab with h
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have h1 : (ord b).val = n - 1 := (congrArg Fin.val hab).symm
      have hv1 : (ord v).val = n - 1 := by omega
      exact absurd (hinj (Fin.ext (h1.trans hv1.symm))) hb
  · simp only [ha, hb, ↓reduceIte] at hab
    split_ifs at hab with h
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have h1 : (ord a).val = n - 1 := congrArg Fin.val hab
      have hv1 : (ord v).val = n - 1 := by omega
      exact absurd (hinj (Fin.ext (h1.trans hv1.symm))) ha
  · simp only [ha, hb, ↓reduceIte] at hab
    split_ifs at hab with h1 h2 h2
    · have := congrArg Fin.val hab; dsimp at this
      exact hinj (Fin.ext (by omega))
    · have := congrArg Fin.val hab; dsimp at this
      have : (ord b).val = (ord v).val := by omega
      exact absurd (hinj (Fin.ext this)) hb
    · have := congrArg Fin.val hab; dsimp at this
      have : (ord a).val = (ord v).val := by omega
      exact absurd (hinj (Fin.ext this)) ha
    · exact hinj hab

lemma moveToFront_lt_iff (hn : 1 ≤ n) {ord : Fin n → Fin n} (hinj : Function.Injective ord)
    {v x y : Fin n} (hx : x ≠ v) (hy : y ≠ v) :
    (moveToFront hn ord v x).val < (moveToFront hn ord v y).val ↔ (ord x).val < (ord y).val := by
  unfold moveToFront
  simp only [hx, hy, ↓reduceIte]
  have hxv : (ord x).val ≠ (ord v).val := fun h => hx (hinj (Fin.ext h))
  have hyv : (ord y).val ≠ (ord v).val := fun h => hy (hinj (Fin.ext h))
  split_ifs <;> simp only [] <;> omega

lemma moveToBack_lt_iff (hn : 1 ≤ n) {ord : Fin n → Fin n} (hinj : Function.Injective ord)
    {v x y : Fin n} (hx : x ≠ v) (hy : y ≠ v) :
    (moveToBack hn ord v x).val < (moveToBack hn ord v y).val ↔ (ord x).val < (ord y).val := by
  unfold moveToBack
  simp only [hx, hy, ↓reduceIte]
  have hxv : (ord x).val ≠ (ord v).val := fun h => hx (hinj (Fin.ext h))
  have hyv : (ord y).val ≠ (ord v).val := fun h => hy (hinj (Fin.ext h))
  split_ifs <;> simp only [] <;> omega

lemma moveToFront_v_lt (hn : 1 ≤ n) {ord : Fin n → Fin n} (hinj : Function.Injective ord)
    {v u : Fin n} (hu : u ≠ v) :
    (moveToFront hn ord v v).val < (moveToFront hn ord v u).val := by
  unfold moveToFront
  simp only [↓reduceIte, hu]
  have huv : (ord u).val ≠ (ord v).val := fun h => hu (hinj (Fin.ext h))
  split_ifs <;> (try dsimp only) <;> omega

lemma moveToBack_lt_v (hn : 1 ≤ n) {ord : Fin n → Fin n} (hinj : Function.Injective ord)
    {v u : Fin n} (hu : u ≠ v) :
    (moveToBack hn ord v u).val < (moveToBack hn ord v v).val := by
  unfold moveToBack
  simp only [↓reduceIte, hu]
  have huv : (ord u).val ≠ (ord v).val := fun h => hu (hinj (Fin.ext h))
  split_ifs <;> (try dsimp only) <;> omega

/-- Number of backward arcs incident to `v` under ordering `ord`. -/
def backInc (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    (ord : Fin n → Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => D.adj v u ∧ (ord u).val < (ord v).val)).card +
  (Finset.univ.filter (fun u => D.adj u v ∧ (ord v).val < (ord u).val)).card

/-- Total number of backward arcs of `D` under ordering `ord`. -/
def totalBackArcs (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    (ord : Fin n → Fin n) : ℕ :=
  ∑ x : Fin n, (Finset.univ.filter (fun y => D.adj x y ∧ (ord y).val < (ord x).val)).card

lemma totalBackArcs_le_sq (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    (ord : Fin n → Fin n) : totalBackArcs D ord ≤ n ^ 2 := by
  unfold totalBackArcs
  calc ∑ x : Fin n, (Finset.univ.filter (fun y => D.adj x y ∧ (ord y).val < (ord x).val)).card
      ≤ ∑ _x : Fin n, n := Finset.sum_le_sum (fun x _ => by
        calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp)
    _ = n ^ 2 := by simp [sq]

lemma totalBackArcs_split (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    (ord : Fin n → Fin n) (v : Fin n) :
    totalBackArcs D ord =
      backInc D ord v +
      ∑ x ∈ Finset.univ.erase v,
        ((Finset.univ.erase v).filter (fun y => D.adj x y ∧ (ord y).val < (ord x).val)).card := by
  unfold totalBackArcs backInc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  -- For each `x ≠ v`, split `univ.filter P` into `y = v` vs `y ∈ univ.erase v`!
  have hinner : ∀ x ∈ Finset.univ.erase v,
      (Finset.univ.filter (fun y => D.adj x y ∧ (ord y).val < (ord x).val)).card =
      (if D.adj x v ∧ (ord v).val < (ord x).val then 1 else 0) +
      ((Finset.univ.erase v).filter (fun y => D.adj x y ∧ (ord y).val < (ord x).val)).card := by
    intro x _
    have hsplit : Finset.univ.filter (fun y => D.adj x y ∧ (ord y).val < (ord x).val) =
        (if D.adj x v ∧ (ord v).val < (ord x).val then {v} else ∅) ∪
        (Finset.univ.erase v).filter (fun y => D.adj x y ∧ (ord y).val < (ord x).val) := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_union, mem_erase, and_true]
      split_ifs with h
      · simp only [mem_singleton]
        constructor
        · intro hy; by_cases hyv : y = v
          · exact Or.inl hyv
          · exact Or.inr ⟨hyv, hy⟩
        · rintro (rfl | ⟨_, hy⟩)
          · exact h
          · exact hy
      · simp only [notMem_empty, false_or]
        exact ⟨fun hy => ⟨fun hyv => h (hyv ▸ hy), hy⟩, And.right⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hne : y ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hy2).1).1
      split_ifs at hy1
      · exact hne (Finset.mem_singleton.mp hy1)
      · simp at hy1
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hsum_v : ∑ x ∈ Finset.univ.erase v, (if D.adj x v ∧ (ord v).val < (ord x).val then 1 else 0) =
      (Finset.univ.filter (fun u => D.adj u v ∧ (ord v).val < (ord u).val)).card := by
    rw [← Finset.card_filter]
    congr 1; ext u; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨And.right, fun h => ⟨fun huv => D.loopless v (huv ▸ h.1), h⟩⟩
  rw [hsum_v]
  omega

lemma totalBackArcs_moveToFront (hn : 1 ≤ n) (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    {ord : Fin n → Fin n} (hinj : Function.Injective ord) (v : Fin n) :
    totalBackArcs D (moveToFront hn ord v) + backInc D ord v = totalBackArcs D ord + D.inDegree v := by
  have h1 := totalBackArcs_split D ord v
  have h2 := totalBackArcs_split D (moveToFront hn ord v) v
  have hrem : ∑ x ∈ Finset.univ.erase v,
      ((Finset.univ.erase v).filter (fun y => D.adj x y ∧ (moveToFront hn ord v y).val < (moveToFront hn ord v x).val)).card =
      ∑ x ∈ Finset.univ.erase v,
      ((Finset.univ.erase v).filter (fun y => D.adj x y ∧ (ord y).val < (ord x).val)).card := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    congr 1; ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy, hxy, hlt⟩
      exact ⟨hy, hxy, (moveToFront_lt_iff hn hinj (Finset.mem_erase.mp hy).1 (Finset.mem_erase.mp hx).1).mp hlt⟩
    · rintro ⟨hy, hxy, hlt⟩
      exact ⟨hy, hxy, (moveToFront_lt_iff hn hinj (Finset.mem_erase.mp hy).1 (Finset.mem_erase.mp hx).1).mpr hlt⟩
  have hbi : backInc D (moveToFront hn ord v) v = D.inDegree v := by
    unfold backInc LooplessDigraph.inDegree
    have h0 : Finset.univ.filter (fun u => D.adj v u ∧ (moveToFront hn ord v u).val < (moveToFront hn ord v v).val) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ ⟨hadj, hlt⟩
      have huv : u ≠ v := fun h => D.loopless v (h ▸ hadj)
      have := moveToFront_v_lt hn hinj huv
      omega
    have h1' : Finset.univ.filter (fun u => D.adj u v ∧ (moveToFront hn ord v v).val < (moveToFront hn ord v u).val) =
        Finset.univ.filter (fun u => D.adj u v) := by
      ext u; simp only [mem_filter, mem_univ, true_and]
      exact ⟨And.left, fun hadj => ⟨hadj, moveToFront_v_lt hn hinj (fun h => D.loopless v (h ▸ hadj))⟩⟩
    rw [h0, h1', Finset.card_empty, zero_add]
  omega

lemma totalBackArcs_moveToBack (hn : 1 ≤ n) (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    {ord : Fin n → Fin n} (hinj : Function.Injective ord) (v : Fin n) :
    totalBackArcs D (moveToBack hn ord v) + backInc D ord v = totalBackArcs D ord + D.outDegree v := by
  have h1 := totalBackArcs_split D ord v
  have h2 := totalBackArcs_split D (moveToBack hn ord v) v
  have hrem : ∑ x ∈ Finset.univ.erase v,
      ((Finset.univ.erase v).filter (fun y => D.adj x y ∧ (moveToBack hn ord v y).val < (moveToBack hn ord v x).val)).card =
      ∑ x ∈ Finset.univ.erase v,
      ((Finset.univ.erase v).filter (fun y => D.adj x y ∧ (ord y).val < (ord x).val)).card := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    congr 1; ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy, hxy, hlt⟩
      exact ⟨hy, hxy, (moveToBack_lt_iff hn hinj (Finset.mem_erase.mp hy).1 (Finset.mem_erase.mp hx).1).mp hlt⟩
    · rintro ⟨hy, hxy, hlt⟩
      exact ⟨hy, hxy, (moveToBack_lt_iff hn hinj (Finset.mem_erase.mp hy).1 (Finset.mem_erase.mp hx).1).mpr hlt⟩
  have hbi : backInc D (moveToBack hn ord v) v = D.outDegree v := by
    unfold backInc LooplessDigraph.outDegree
    have h0 : Finset.univ.filter (fun u => D.adj u v ∧ (moveToBack hn ord v v).val < (moveToBack hn ord v u).val) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ ⟨hadj, hlt⟩
      have huv : u ≠ v := fun h => D.loopless v (h ▸ hadj)
      have := moveToBack_lt_v hn hinj huv
      omega
    have h1' : Finset.univ.filter (fun u => D.adj v u ∧ (moveToBack hn ord v u).val < (moveToBack hn ord v v).val) =
        Finset.univ.filter (fun u => D.adj v u) := by
      ext u; simp only [mem_filter, mem_univ, true_and]
      exact ⟨And.left, fun hadj => ⟨hadj, moveToBack_lt_v hn hinj (fun h => D.loopless v (h ▸ hadj))⟩⟩
    rw [h0, h1', Finset.card_empty, add_zero]
  omega

/-- Iterative reordering loop reducing `totalBackArcs` until `backInc D ord v ≤ D.mu v` for all `v`. -/
def reorderLoop (hn : 1 ≤ n) (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    ℕ → (Fin n → Fin n) → ℕ → (Fin n → Fin n) × ℕ
  | 0, ord, moves => (ord, moves)
  | fuel + 1, ord, moves =>
    match (List.finRange n).find? (fun v => decide (D.mu v < backInc D ord v)) with
    | none => (ord, moves)
    | some v =>
      let ord' := if D.inDegree v ≤ D.outDegree v then moveToFront hn ord v else moveToBack hn ord v
      reorderLoop hn D fuel ord' (moves + 1)

lemma reorderLoop_spec (hn : 1 ≤ n) (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    ∀ (fuel : ℕ) (ord : Fin n → Fin n) (moves : ℕ),
      Function.Injective ord →
      totalBackArcs D ord ≤ fuel →
      let (ord', moves') := reorderLoop hn D fuel ord moves
      Function.Injective ord' ∧
      (∀ v : Fin n, backInc D ord' v ≤ D.mu v) ∧
      moves' ≤ moves + totalBackArcs D ord := by
  intro fuel
  induction fuel with
  | zero =>
    intro ord moves hinj h0
    dsimp only [reorderLoop]
    refine ⟨hinj, fun v => ?_, by omega⟩
    have hsplit := totalBackArcs_split D ord v
    omega
  | succ fuel ih =>
    intro ord moves hinj hle
    dsimp only [reorderLoop]
    cases hf : (List.finRange n).find? (fun v => decide (D.mu v < backInc D ord v)) with
    | none =>
      dsimp only
      refine ⟨hinj, fun v => ?_, by omega⟩
      have hnone := List.find?_eq_none.mp hf v (List.mem_finRange v)
      simpa using hnone
    | some v =>
      dsimp only
      have hgt : D.mu v < backInc D ord v := by simpa using List.find?_some hf
      by_cases hio : D.inDegree v ≤ D.outDegree v
      · simp only [hio, ↓reduceIte]
        have hdec := totalBackArcs_moveToFront hn D hinj v
        have hmu : D.mu v = D.inDegree v := by unfold LooplessDigraph.mu; omega
        have hrec := ih (moveToFront hn ord v) (moves + 1) (moveToFront_inj hn hinj v) (by omega)
        cases hloop : reorderLoop hn D fuel (moveToFront hn ord v) (moves + 1) with
        | mk ord' moves' =>
          rw [hloop] at hrec; dsimp only
          exact ⟨hrec.1, hrec.2.1, by omega⟩
      · simp only [hio, ↓reduceIte]
        have hdec := totalBackArcs_moveToBack hn D hinj v
        have hmu : D.mu v = D.outDegree v := by unfold LooplessDigraph.mu; omega
        have hrec := ih (moveToBack hn ord v) (moves + 1) (moveToBack_inj hn hinj v) (by omega)
        cases hloop : reorderLoop hn D fuel (moveToBack hn ord v) (moves + 1) with
        | mk ord' moves' =>
          rw [hloop] at hrec; dsimp only
          exact ⟨hrec.1, hrec.2.1, by omega⟩

/-- Underlying simple graph of backward arcs of `D` under `ord`. -/
def backArcGraph (D : LooplessDigraph (Fin n)) (ord : Fin n → Fin n) : SimpleGraph (Fin n) where
  Adj x y := (D.adj x y ∧ (ord y).val < (ord x).val) ∨ (D.adj y x ∧ (ord x).val < (ord y).val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact D.loopless x h1⟩

instance instDecidableRelBackArcGraph (D : LooplessDigraph (Fin n)) [DecidableRel D.adj]
    (ord : Fin n → Fin n) : DecidableRel (backArcGraph D ord).Adj := fun x y => by
  unfold backArcGraph; dsimp only; infer_instance

/-- Deterministic polynomial-time algorithm for Corollary 1.5 (Directed Ore OHS 1). -/
def digraphOHS1Alg (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (D : LooplessDigraph (Fin n)) [DecidableRel D.adj] :
    (Fin n → Fin k) × ℕ × StrictCost :=
  let (ord, moves) := reorderLoop hn D (n ^ 2) id 0
  let Gback := backArcGraph D ord
  let (c, cost) := strictOreColor n k hn (by omega) Gback
  (c, moves, cost)

/-- **Corollary 1.5 (`cor:digraph`, Directed Ore Condition OHS 1)**. -/
theorem corollary1_5_digraphOHS1 : KKMS.SpecGate.Corollary1_5_DigraphOHS1Stmt := by
  refine ⟨digraphOHS1Alg, ?_⟩
  intro n k hn hk D _ hmu
  unfold digraphOHS1Alg
  have hre := reorderLoop_spec hn D (n ^ 2) id 0 Function.injective_id (totalBackArcs_le_sq D id)
  cases hres1 : reorderLoop hn D (n ^ 2) id 0 with
  | mk ord moves =>
    rw [hres1] at hre
    dsimp only
    obtain ⟨hinj, hback_le, hmoves_le⟩ := hre
    set Gback := backArcGraph D ord
    have hdeg_le : ∀ v : Fin n, Gback.degree v ≤ D.mu v := by
      intro v
      classical
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : Gback.neighborFinset v ⊆
          Finset.univ.filter (fun u => D.adj v u ∧ (ord u).val < (ord v).val) ∪
          Finset.univ.filter (fun u => D.adj u v ∧ (ord v).val < (ord u).val) := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        simp only [mem_union, mem_filter, mem_univ, true_and]
        exact hu
      have hle : (Gback.neighborFinset v).card ≤ backInc D ord v :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      exact le_trans hle (hback_le v)
    have hOreB : HasOreDegreeLe Gback (2 * k - 1) := by
      intro x y hxy
      have hdx := hdeg_le x
      have hdy := hdeg_le y
      rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := hmu x y h1; omega
      · have := hmu y x h1; omega
    have hcol := strictOreColor_spec n k hn (by omega) Gback hOreB
    cases hres2 : strictOreColor n k hn (by omega) Gback with
    | mk c cost =>
      rw [hres2] at hcol
      dsimp only
      obtain ⟨heq, _, hval⟩ := hcol
      refine ⟨⟨?_, heq.2⟩, le_trans hmoves_le (by have := totalBackArcs_le_sq D id; omega), hval⟩
      intro i
      -- Every arc inside color class `i` goes strictly forward in `ord`!
      have hfwd : ∀ u v : Fin n, c u = i → c v = i → D.adj u v → (ord u).val < (ord v).val := by
        intro u v hcu hcv huv
        have hne : u ≠ v := fun h => D.loopless u (h ▸ huv)
        have hord_ne : (ord u).val ≠ (ord v).val := fun h => hne (hinj (Fin.ext h))
        by_contra hnot
        have hlt : (ord v).val < (ord u).val := by omega
        exact heq.1 u v (Or.inl ⟨huv, hlt⟩) (hcu.trans hcv.symm)
      -- By induction on `DigraphPathIn`, every directed path inside class `i` strictly increases `ord`!
      have hpath_lt : ∀ {u w : Fin n} {m : ℕ},
          DigraphPathIn D {x : Fin n | c x = i} u w m → (ord u).val < (ord w).val := by
        intro u w m hp
        induction hp with
        | step hu hv huv => exact hfwd _ _ hu hv huv
        | @cons u' v' w' m' hu huv hrest ih =>
          have hv : c v' = i := by
            cases hrest with
            | step hv' _ _ => exact hv'
            | cons hv' _ _ => exact hv'
          exact lt_trans (hfwd u' v' hu hv huv) ih
      intro v m _ hp
      exact lt_irrefl (ord v).val (hpath_lt hp)

end DigraphOHS1

end KKMS


