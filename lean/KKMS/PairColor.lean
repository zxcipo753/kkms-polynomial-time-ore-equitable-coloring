module

public import KKMS.EqualityCore

@[expose] public section

/-!
# Computable Admissibility and Order-`2r` Pair Augmentations (`Section 6.1`, `lem:pair`)

1. `isAdmissibleOnBool` and its exact equivalence `isAdmissibleOnBool_eq_true_iff` with
   `IsAdmissibleOn G V r`.
2. **Lemma 6.2 (`lem:pair`)**: On an `r`-admissible graph of order `2r` (`r ≥ 1`), constructs an
   equal `r`-coloring `pairColor2r` by `r` complement matching augmentations of length at most five.
-/

namespace KKMS

open SimpleGraph Finset

section PairColor

variable {N : ℕ}

private lemma mem_foldr_union_pc {α : Type*} [DecidableEq α] {l : List (Finset α)} {x : α} :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ l, x ∈ C := by
  induction l with
  | nil => simp
  | cons C cs ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨D, hD, hx⟩)
      · exact ⟨C, Or.inl rfl, h⟩
      · exact ⟨D, Or.inr hD, hx⟩
    · rintro ⟨D, rfl | hD, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨D, hD, hx⟩

/-! ### 1. Computable Admissibility Checker on Subset `V` -/

/-- Computable admissibility check on subset `V`: checks `Θ(G[V]) ≤ 2r` and that no connected
component of `G[V]` is `K_{r+1}` or an odd-shore biclique `K_{m, 2r - m}`. -/
def isAdmissibleOnBool (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) : Bool :=
  decide (∀ u ∈ V, ∀ v ∈ V, G.Adj u v → degIn G V u + degIn G V v ≤ 2 * r) &&
  (componentsOf G V).all (fun C => !isCliqueComp G r C && !isOddBicliqueComp G r C)

lemma isAdmissibleOnBool_eq_true_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (hr : 1 ≤ r) :
    isAdmissibleOnBool G V r = true ↔ IsAdmissibleOn G V r := by
  unfold isAdmissibleOnBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
  obtain ⟨hprops, _, hcov⟩ := componentsOf_spec G V
  constructor
  · rintro ⟨hOre, hNoExc⟩
    refine ⟨hOre, ?_, ?_⟩
    · intro Q hQV hQc hcl
      obtain ⟨v, hvQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      have hvV : v ∈ V := hQV hvQ
      have hv_in : v ∈ (componentsOf G V).foldr (· ∪ ·) ∅ := hcov.symm ▸ hvV
      obtain ⟨C, hCm, hvC⟩ := mem_foldr_union_pc.mp hv_in
      obtain ⟨hCV, _, hCcl, hCconn⟩ := hprops C hCm
      have hsat := clique_saturated_component hr hOre hQV hQc hcl
      have hreach_Q : ∀ z, ReachIn G C v z → z ∈ Q := by
        intro z hrz
        induction hrz with
        | refl _ => exact hvQ
        | @step y w _ hwC hyw ih =>
          have hwN : w ∈ nbrsIn G V y := (mem_nbrsIn G).mpr ⟨hCV hwC, hyw⟩
          rw [hsat y ih] at hwN
          exact Finset.mem_of_mem_erase hwN
      have hCQ : C = Q := by
        ext x
        constructor
        · intro hxC; exact hreach_Q x (hCconn v hvC x hxC)
        · intro hxQ
          by_cases hxv : x = v
          · subst hxv; exact hvC
          · exact hCcl v hvC x (hQV hxQ) (hcl v hvQ x hxQ (Ne.symm hxv))
      have h1 := (hNoExc C hCm).1
      rw [hCQ] at h1
      have h2 : isCliqueComp G r Q = true := (isCliqueComp_eq_true_iff G r Q).mpr ⟨hQc, hcl⟩
      rw [h2] at h1; simp at h1
    · intro A B hAV hBV hdisj hodd hA1 hAlt hsum hbi
      have hB1 : 1 ≤ B.card := by omega
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      obtain ⟨hsatA, hsatB⟩ := biclique_saturated_component hOre hAV hBV hA1 hB1 hsum hbi
      have ha_in : a₀ ∈ (componentsOf G V).foldr (· ∪ ·) ∅ := hcov.symm ▸ hAV ha₀
      obtain ⟨C, hCm, haC⟩ := mem_foldr_union_pc.mp ha_in
      obtain ⟨hCV, _, hCcl, hCconn⟩ := hprops C hCm
      have hreach_AB : ∀ z, ReachIn G C a₀ z → z ∈ A ∪ B := by
        intro z hrz
        induction hrz with
        | refl _ => exact Finset.mem_union_left _ ha₀
        | @step y w _ hwC hyw ih =>
          have hwN : w ∈ nbrsIn G V y := (mem_nbrsIn G).mpr ⟨hCV hwC, hyw⟩
          rcases Finset.mem_union.mp ih with hyA | hyB
          · rw [hsatA y hyA] at hwN; exact Finset.mem_union_right _ hwN
          · rw [hsatB y hyB] at hwN; exact Finset.mem_union_left _ hwN
      have hCAB : C = A ∪ B := by
        ext x
        constructor
        · intro hxC; exact hreach_AB x (hCconn a₀ haC x hxC)
        · intro hxAB
          rcases Finset.mem_union.mp hxAB with hxA | hxB
          · have hbC : b₀ ∈ C := hCcl a₀ haC b₀ (hBV hb₀) (hbi a₀ ha₀ b₀ hb₀)
            exact hCcl b₀ hbC x (hAV hxA) (hbi x hxA b₀ hb₀).symm
          · exact hCcl a₀ haC x (hBV hxB) (hbi a₀ ha₀ x hxB)
      have hindA : IsIndep G A := fun a₁ ha₁ a₂ ha₂ hadj =>
        Finset.disjoint_left.mp hdisj ha₂ (hsatA a₁ ha₁ ▸ (mem_nbrsIn G).mpr ⟨hAV ha₂, hadj⟩)
      have hindB : IsIndep G B := fun b₁ hb₁ b₂ hb₂ hadj =>
        Finset.disjoint_right.mp hdisj hb₂ (hsatB b₁ hb₁ ▸ (mem_nbrsIn G).mpr ⟨hBV hb₂, hadj⟩)
      have h1 := (hNoExc C hCm).2
      rw [hCAB] at h1
      have h2 : isOddBicliqueComp G r (A ∪ B) = true :=
        (isOddBicliqueComp_eq_true_iff G r (A ∪ B)).mpr
          ⟨A, B, hdisj, rfl, hodd, hA1, hAlt, hsum, hindA, hindB, hbi⟩
      rw [h2] at h1; simp at h1
  · rintro ⟨hOre, hNoCl, hNoBi⟩
    refine ⟨hOre, fun C hCm => ⟨?_, ?_⟩⟩
    · cases hc : isCliqueComp G r C
      · rfl
      · obtain ⟨hCc, hcl⟩ := (isCliqueComp_eq_true_iff G r C).mp hc
        exact absurd hcl (hNoCl C (hprops C hCm).1 hCc)
    · cases hb : isOddBicliqueComp G r C
      · rfl
      · obtain ⟨A, B, hdisj, hunion, hodd, hA1, hAlt, hsum, _, _, hbi⟩ :=
          (isOddBicliqueComp_eq_true_iff G r C).mp hb
        have hCV := (hprops C hCm).1
        have hAV : A ⊆ V := Subset.trans (hunion ▸ Finset.subset_union_left) hCV
        have hBV : B ⊆ V := Subset.trans (hunion ▸ Finset.subset_union_right) hCV
        exact absurd hbi (hNoBi A B hAV hBV hdisj hodd hA1 hAlt hsum)

/-! ### 2. Matching Primitives & Lemma 6.2 (`lem:pair`) -/

/-- Set of vertices covered by a list of matched pairs. -/
def pairVerts (M : List (Fin N × Fin N)) : Finset (Fin N) :=
  M.foldr (fun p acc => insert p.1 (insert p.2 acc)) ∅

lemma pairVerts_nil : pairVerts ([] : List (Fin N × Fin N)) = ∅ := rfl

lemma pairVerts_cons (p : Fin N × Fin N) (ps : List (Fin N × Fin N)) :
    pairVerts (p :: ps) = insert p.1 (insert p.2 (pairVerts ps)) := rfl

/-- A valid nonedge matching in `G[V]` (matching in the complement `J`). -/
def IsPairMatch (G : SimpleGraph (Fin N)) (V : Finset (Fin N))
    (M : List (Fin N × Fin N)) : Prop :=
  (∀ p ∈ M, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) ∧
  (pairVerts M).card = 2 * M.length

lemma pairVerts_card_le (M : List (Fin N × Fin N)) : (pairVerts M).card ≤ 2 * M.length := by
  induction M with
  | nil => simp [pairVerts_nil]
  | cons p ps ih =>
    rw [pairVerts_cons, List.length_cons]
    have h1 := Finset.card_insert_le p.1 (insert p.2 (pairVerts ps))
    have h2 := Finset.card_insert_le p.2 (pairVerts ps)
    omega

lemma mem_pairVerts_iff (M : List (Fin N × Fin N)) (x : Fin N) :
    x ∈ pairVerts M ↔ ∃ p ∈ M, x = p.1 ∨ x = p.2 := by
  induction M with
  | nil => simp [pairVerts_nil]
  | cons p ps ih =>
    rw [pairVerts_cons, Finset.mem_insert, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | rfl | ⟨q, hq, h⟩)
      · exact ⟨p, List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨p, List.mem_cons_self, Or.inr rfl⟩
      · exact ⟨q, List.mem_cons_of_mem p hq, h⟩
    · rintro ⟨q, hq, h⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨q, hq', h⟩)

lemma isPairMatch_cons_iff {G : SimpleGraph (Fin N)} {V : Finset (Fin N)}
    {p : Fin N × Fin N} {ps : List (Fin N × Fin N)} :
    IsPairMatch G V (p :: ps) ↔
      p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧
      p.1 ∉ pairVerts ps ∧ p.2 ∉ pairVerts ps ∧ IsPairMatch G V ps := by
  constructor
  · intro h
    have hp := h.1 p List.mem_cons_self
    have hsub : ∀ q ∈ ps, q.1 ∈ V ∧ q.2 ∈ V ∧ q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2 :=
      fun q hq => h.1 q (List.mem_cons_of_mem p hq)
    have hle := pairVerts_card_le ps
    have hc : (insert p.1 (insert p.2 (pairVerts ps))).card = 2 * (ps.length + 1) := h.2
    have h1 := Finset.card_insert_le p.1 (insert p.2 (pairVerts ps))
    have h2 := Finset.card_insert_le p.2 (pairVerts ps)
    have hps_card : (pairVerts ps).card = 2 * ps.length := by omega
    have hnot2 : p.2 ∉ pairVerts ps := by
      intro hm; rw [Finset.insert_eq_of_mem hm] at hc; have := Finset.card_insert_le p.1 (pairVerts ps); omega
    have hnot1 : p.1 ∉ pairVerts ps := by
      intro hm
      have hm' : p.1 ∈ insert p.2 (pairVerts ps) := Finset.mem_insert_of_mem hm
      rw [Finset.insert_eq_of_mem hm'] at hc; omega
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hnot1, hnot2, hsub, hps_card⟩
  · rintro ⟨h1, h2, hne, hna, hn1, hn2, hsub, hpsc⟩
    refine ⟨fun q hq => by rcases List.mem_cons.mp hq with rfl | hq'; exact ⟨h1, h2, hne, hna⟩; exact hsub q hq', ?_⟩
    rw [pairVerts_cons, List.length_cons]
    have hn1' : p.1 ∉ insert p.2 (pairVerts ps) := by simp [hne, hn1]
    rw [Finset.card_insert_of_notMem hn1', Finset.card_insert_of_notMem hn2, hpsc]
    omega

lemma pairVerts_subset {G : SimpleGraph (Fin N)} {V : Finset (Fin N)}
    {M : List (Fin N × Fin N)} (hM : IsPairMatch G V M) :
    pairVerts M ⊆ V := by
  intro x hx
  obtain ⟨p, hp, rfl | rfl⟩ := (mem_pairVerts_iff M x).mp hx
  · exact (hM.1 p hp).1
  · exact (hM.1 p hp).2.1

/-- Erase element at index `idx` from a list. -/
def listRemoveIdx {α : Type*} : List α → ℕ → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: listRemoveIdx xs n

lemma listRemoveIdx_length {α : Type*} : ∀ (l : List α) (i : ℕ), i < l.length →
    (listRemoveIdx l i).length + 1 = l.length
  | [], _, h => by simp at h
  | _ :: _, 0, _ => by simp [listRemoveIdx]
  | _ :: xs, n + 1, h => by
    simp only [listRemoveIdx, List.length_cons] at h ⊢
    have := listRemoveIdx_length xs n (by omega)
    omega

lemma getElem_listRemoveIdx_of_lt {α : Type*} :
    ∀ (l : List α) (i j : ℕ) (hi : i < l.length) (_hj : j < l.length) (_hij : i < j)
      (hi' : i < (listRemoveIdx l j).length),
      (listRemoveIdx l j)[i]'hi' = l[i]'hi
  | [], _, _, hi, _, _, _ => by simp at hi
  | _ :: _, _, 0, _, _, hij, _ => by omega
  | _ :: _, 0, _ + 1, _, _, _, _ => rfl
  | _ :: xs, i' + 1, j' + 1, hi, hj, hij, hi' =>
    getElem_listRemoveIdx_of_lt xs i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
      (by simp [listRemoveIdx] at hi'; omega)

lemma getElem_mem_listRemoveIdx {α : Type*} :
    ∀ (l : List α) (i j : ℕ) (_hi : i < l.length) (hj : j < l.length), i ≠ j →
      l[j]'hj ∈ listRemoveIdx l i
  | [], _, _, hi, _, _ => by simp at hi
  | _ :: _, 0, 0, _, _, hij => absurd rfl hij
  | _ :: _, 0, _ + 1, _, _, _ => List.getElem_mem _
  | _ :: _, _ + 1, 0, _, _, _ => List.mem_cons_self
  | y :: xs, i' + 1, j' + 1, hi, hj, hij =>
    List.mem_cons_of_mem y (getElem_mem_listRemoveIdx xs i' j'
      (by simp at hi; omega) (by simp at hj; omega) (by omega))

lemma pairVerts_removeIdx_eq {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} :
    ∀ (M : List (Fin N × Fin N)) (i : ℕ) (hi : i < M.length),
      IsPairMatch G V M →
      let p := M[i]'hi
      IsPairMatch G V (listRemoveIdx M i) ∧
      p.1 ∉ pairVerts (listRemoveIdx M i) ∧
      p.2 ∉ pairVerts (listRemoveIdx M i) ∧
      pairVerts M = insert p.1 (insert p.2 (pairVerts (listRemoveIdx M i)))
  | [], _, hi, _ => by simp at hi
  | q :: qs, 0, _, hM => by
    obtain ⟨_, _, _, _, hn1, hn2, hqs⟩ := isPairMatch_cons_iff.mp hM
    exact ⟨hqs, hn1, hn2, rfl⟩
  | q :: qs, n + 1, hi, hM => by
    obtain ⟨hq1, hq2, hqne, hqna, hqn1, hqn2, hqs⟩ := isPairMatch_cons_iff.mp hM
    have hi' : n < qs.length := by simp only [List.length_cons] at hi; omega
    obtain ⟨hrem, hp1, hp2, hveq⟩ := pairVerts_removeIdx_eq qs n hi' hqs
    set p := qs[n]'hi'
    have hq1_not : q.1 ∉ pairVerts (listRemoveIdx qs n) := fun h =>
      hqn1 (hveq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hq2_not : q.2 ∉ pairVerts (listRemoveIdx qs n) := fun h =>
      hqn2 (hveq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hp1_nq1 : p.1 ≠ q.1 := fun h => hqn1 (hveq ▸ (h ▸ Finset.mem_insert_self p.1 _))
    have hp1_nq2 : p.1 ≠ q.2 := fun h => hqn2 (hveq ▸ (h ▸ Finset.mem_insert_self p.1 _))
    have hp2_nq1 : p.2 ≠ q.1 := fun h => hqn1 (hveq ▸ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p.2 _)))
    have hp2_nq2 : p.2 ≠ q.2 := fun h => hqn2 (hveq ▸ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p.2 _)))
    refine ⟨isPairMatch_cons_iff.mpr ⟨hq1, hq2, hqne, hqna, hq1_not, hq2_not, hrem⟩, ?_, ?_, ?_⟩
    · simp only [listRemoveIdx, pairVerts_cons, Finset.mem_insert, not_or]
      exact ⟨hp1_nq1, hp1_nq2, hp1⟩
    · simp only [listRemoveIdx, pairVerts_cons, Finset.mem_insert, not_or]
      exact ⟨hp2_nq1, hp2_nq2, hp2⟩
    · simp only [listRemoveIdx, pairVerts_cons, hveq]
      ext z; simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | rfl | rfl | hm)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
      · rintro (rfl | rfl | rfl | rfl | hm)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))

/-- The 8 orientations for a length-5 augmentation across pairs `(u, u')` and `(v, v')`. -/
def pairOrients (u u' v v' : Fin N) : List ((Fin N × Fin N) × (Fin N × Fin N)) :=
  [((u, u'), (v, v')), ((u, u'), (v', v)), ((u', u), (v, v')), ((u', u), (v', v)),
   ((v, v'), (u, u')), ((v, v'), (u', u)), ((v', v), (u, u')), ((v', v), (u', u))]

/-- Helper: length-5 augmentation across two distinct pairs `i < j` is always a valid `IsPairMatch`. -/
private lemma pairAugment5_sound (G : SimpleGraph (Fin N))
    {V : Finset (Fin N)} {M : List (Fin N × Fin N)} (hM : IsPairMatch G V M)
    {x y : Fin N} (hxV : x ∈ V) (hyV : y ∈ V) (hxy_ne : x ≠ y)
    (hxNotM : x ∉ pairVerts M) (hyNotM : y ∉ pairVerts M)
    {i j : ℕ} (hi : i < M.length) (hj : j < M.length) (hij : i < j)
    {a a' b b' : Fin N}
    (hor : ((a, a'), (b, b')) ∈ pairOrients (M[i]'hi).1 (M[i]'hi).2 (M[j]'hj).1 (M[j]'hj).2)
    (hok : ¬ G.Adj x a' ∧ ¬ G.Adj a b ∧ ¬ G.Adj b' y) :
    let M2 := listRemoveIdx (listRemoveIdx M j) i
    IsPairMatch G V ((x, a') :: (a, b) :: (b', y) :: M2) ∧
    ((x, a') :: (a, b) :: (b', y) :: M2).length = M.length + 1 := by
  obtain ⟨hremJ, hv1_notJ, hv2_notJ, hveqJ⟩ := pairVerts_removeIdx_eq M j hj hM
  have hremJ_len : (listRemoveIdx M j).length + 1 = M.length := listRemoveIdx_length M j hj
  have hi_remJ : i < (listRemoveIdx M j).length := by omega
  have hget_remJ : (listRemoveIdx M j)[i]'hi_remJ = M[i]'hi :=
    getElem_listRemoveIdx_of_lt M i j hi hj hij hi_remJ
  obtain ⟨hremIJ, hu1_not, hu2_not, hveqIJ⟩ := pairVerts_removeIdx_eq (listRemoveIdx M j) i hi_remJ hremJ
  rw [hget_remJ] at hu1_not hu2_not hveqIJ
  set M2 := listRemoveIdx (listRemoveIdx M j) i
  have hM2_len : M2.length + 2 = M.length := by
    have h := listRemoveIdx_length (listRemoveIdx M j) i hi_remJ
    change M2.length + 1 = (listRemoveIdx M j).length at h
    omega
  set u := (M[i]'hi).1; set u' := (M[i]'hi).2
  set v := (M[j]'hj).1; set v' := (M[j]'hj).2
  have hpu := hM.1 (M[i]'hi) (List.getElem_mem _)
  have hpv := hM.1 (M[j]'hj) (List.getElem_mem _)
  have hveq_all : pairVerts M = insert v (insert v' (insert u (insert u' (pairVerts M2)))) := by
    rw [hveqJ, hveqIJ]
  have hnotM2 : ∀ z ∈ ({x, y, u, u', v, v'} : Finset (Fin N)), z ∉ pairVerts M2 := by
    intro z hz hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hxNotM (hveq_all ▸ by simp [hm])
    · exact hyNotM (hveq_all ▸ by simp [hm])
    · exact hu1_not hm
    · exact hu2_not hm
    · exact hv1_notJ (hveqIJ ▸ by simp [hm])
    · exact hv2_notJ (hveqIJ ▸ by simp [hm])
  have h4_eq : ({a, a', b, b'} : Finset (Fin N)) = {u, u', v, v'} := by
    unfold pairOrients at hor
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hor
    rcases hor with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    all_goals
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      try exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  have h4_card : ({u, u', v, v'} : Finset (Fin N)).card = 4 := by
    have hcardM : (pairVerts M).card = 4 + (pairVerts M2).card := by rw [hM.2, hremIJ.2]; omega
    have hle4 : ({u, u', v, v'} : Finset (Fin N)).card ≤ 4 := by
      have h1 := Finset.card_insert_le u {u', v, v'}
      have h2 := Finset.card_insert_le u' {v, v'}
      have h3 := Finset.card_insert_le v {v'}
      simp only [Finset.card_singleton] at h3; omega
    have hsub : pairVerts M ⊆ {u, u', v, v'} ∪ pairVerts M2 := by
      rw [hveq_all]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | hm <;> simp [*]
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hx4 : x ∉ ({a, a', b, b'} : Finset (Fin N)) := by
    rw [h4_eq]; intro hm
    exact hxNotM (hveq_all ▸ by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl | rfl <;> simp)
  have hy4 : y ∉ ({a, a', b, b'} : Finset (Fin N)) := by
    rw [h4_eq]; intro hm
    exact hyNotM (hveq_all ▸ by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl | rfl <;> simp)
  have h4_aab : ({a, a', b, b'} : Finset (Fin N)).card = 4 := h4_eq.symm ▸ h4_card
  have ha_n3 : a ∉ ({a', b, b'} : Finset (Fin N)) := fun hm => by
    rw [Finset.insert_eq_of_mem hm] at h4_aab
    have := Finset.card_insert_le a' {b, b'}; have := Finset.card_insert_le b {b'}; simp at *; omega
  rw [Finset.card_insert_of_notMem ha_n3] at h4_aab
  have ha'_n2 : a' ∉ ({b, b'} : Finset (Fin N)) := fun hm => by
    rw [Finset.insert_eq_of_mem hm] at h4_aab
    have := Finset.card_insert_le b {b'}; simp at *; omega
  rw [Finset.card_insert_of_notMem ha'_n2] at h4_aab
  have hbb' : b ≠ b' := fun hm => by subst hm; simp at h4_aab
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx4 hy4 ha_n3 ha'_n2
  have hmemV : ∀ w ∈ ({a, a', b, b'} : Finset (Fin N)), w ∈ V := by
    intro w hw; rw [h4_eq] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hpu.1
    · exact hpu.2.1
    · exact hpv.1
    · exact hpv.2.1
  have hnotM2_ab : ∀ w ∈ ({a, a', b, b'} : Finset (Fin N)), w ∉ pairVerts M2 := by
    intro w hw; rw [h4_eq] at hw
    apply hnotM2 w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  have hM3a : IsPairMatch G V ((b', y) :: M2) :=
    isPairMatch_cons_iff.mpr ⟨hmemV b' (by simp), hyV, Ne.symm hy4.2.2.2, hok.2.2,
      hnotM2_ab b' (by simp), hnotM2 y (by simp), hremIJ⟩
  have hM3b : IsPairMatch G V ((a, b) :: (b', y) :: M2) :=
    isPairMatch_cons_iff.mpr ⟨hmemV a (by simp), hmemV b (by simp), ha_n3.2.1, hok.2.1,
      by simp [pairVerts_cons, ha_n3.2.2, Ne.symm hy4.1, hnotM2_ab a (by simp)],
      by simp [pairVerts_cons, hbb', Ne.symm hy4.2.2.1, hnotM2_ab b (by simp)], hM3a⟩
  have hM3c : IsPairMatch G V ((x, a') :: (a, b) :: (b', y) :: M2) :=
    isPairMatch_cons_iff.mpr ⟨hxV, hmemV a' (by simp), hx4.2.1, hok.1,
      by simp [pairVerts_cons, hx4.1, hx4.2.2.1, hx4.2.2.2, hxy_ne, hnotM2 x (by simp)],
      by simp [pairVerts_cons, Ne.symm ha_n3.1, ha'_n2.1, ha'_n2.2, Ne.symm hy4.2.1, hnotM2_ab a' (by simp)], hM3b⟩
  exact ⟨hM3c, by simp; omega⟩

/-- Helper: completeness of Steps 1–3 (`lem:pair`) — if Steps 1, 2, 3 all fail on an admissible
graph of order `2r` (`M.length < r`), derive `False` via `K_{r+1}` or odd-shore `K_{m, 2r - m}`! -/
private lemma pairAugment5_complete (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 1 ≤ r) (hVc : V.card = 2 * r)
    (hAdm : IsAdmissibleOn G V r) {M : List (Fin N × Fin N)}
    (hM : IsPairMatch G V M) (hMlt : M.length < r)
    {x y : Fin N} (hx_sd : x ∈ V \ pairVerts M) (hy_sd : y ∈ V \ pairVerts M) (hxy_ne : x ≠ y)
    (hunm_clique : ∀ u ∈ V \ pairVerts M, ∀ v ∈ V \ pairVerts M, u ≠ v → G.Adj u v)
    (hno3 : ∀ p ∈ M, ¬ (¬ G.Adj x p.1 ∧ ¬ G.Adj p.2 y) ∧ ¬ (¬ G.Adj x p.2 ∧ ¬ G.Adj p.1 y))
    (hno5 : ∀ i j : ℕ, (hi : i < M.length) → (hj : j < M.length) → i ≠ j →
      ∀ a a' b b' : Fin N,
        ((a = (M[i]'hi).1 ∧ a' = (M[i]'hi).2) ∨ (a = (M[i]'hi).2 ∧ a' = (M[i]'hi).1)) →
        ((b = (M[j]'hj).1 ∧ b' = (M[j]'hj).2) ∨ (b = (M[j]'hj).2 ∧ b' = (M[j]'hj).1)) →
        ¬ (¬ G.Adj x a' ∧ ¬ G.Adj a b ∧ ¬ G.Adj b' y)) : False := by
  have hPV_sub : pairVerts M ⊆ V := pairVerts_subset hM
  have hxV : x ∈ V := (Finset.mem_sdiff.mp hx_sd).1
  have hxNotM : x ∉ pairVerts M := (Finset.mem_sdiff.mp hx_sd).2
  have hyV : y ∈ V := (Finset.mem_sdiff.mp hy_sd).1
  have hyNotM : y ∉ pairVerts M := (Finset.mem_sdiff.mp hy_sd).2
  let nonAdj (z : Fin N) : Finset (Fin N) := (V.erase z).filter (fun w => ¬ G.Adj z w)
  have hnonAdj_card : ∀ z ∈ V, (nonAdj z).card + degIn G V z = 2 * r - 1 := by
    intro z hz
    have hdisj : Disjoint (nonAdj z) (nbrsIn G V z) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_filter.mp h1).2 ((mem_nbrsIn G).mp h2).2
    have hunion : nonAdj z ∪ nbrsIn G V z = V.erase z := by
      ext w
      simp only [nonAdj, Finset.mem_union, Finset.mem_filter, mem_nbrsIn, Finset.mem_erase]
      constructor
      · rintro (⟨⟨hne, hwV⟩, _⟩ | ⟨hwV, hzw⟩)
        · exact ⟨hne, hwV⟩
        · exact ⟨(G.ne_of_adj hzw).symm, hwV⟩
      · rintro ⟨hne, hwV⟩
        by_cases hadj : G.Adj z w
        · exact Or.inr ⟨hwV, hadj⟩
        · exact Or.inl ⟨⟨hne, hwV⟩, hadj⟩
    unfold degIn
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hz, hVc]
  have hxy_adj : G.Adj x y := hunm_clique x hx_sd y hy_sd hxy_ne
  have hsum_J : 2 * r - 2 ≤ (nonAdj x).card + (nonAdj y).card := by
    have := hnonAdj_card x hxV; have := hnonAdj_card y hyV; have := hAdm.1 x hxV y hyV hxy_adj; omega
  have hnx_sub : nonAdj x ⊆ pairVerts M := by
    intro w hw
    have ⟨hne, hwV⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hw).1
    have hna := (Finset.mem_filter.mp hw).2
    by_contra hnotM
    exact hna (hunm_clique x hx_sd w (Finset.mem_sdiff.mpr ⟨hwV, hnotM⟩) hne.symm)
  have hny_sub : nonAdj y ⊆ pairVerts M := by
    intro w hw
    have ⟨hne, hwV⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hw).1
    have hna := (Finset.mem_filter.mp hw).2
    by_contra hnotM
    exact hna (hunm_clique y hy_sd w (Finset.mem_sdiff.mpr ⟨hwV, hnotM⟩) hne.symm)
  let pairInc (p : Fin N × Fin N) : ℕ :=
    (if ¬ G.Adj x p.1 then 1 else 0) + (if ¬ G.Adj x p.2 then 1 else 0) +
    (if ¬ G.Adj y p.1 then 1 else 0) + (if ¬ G.Adj y p.2 then 1 else 0)
  have hpairInc_le2 : ∀ p ∈ M, pairInc p ≤ 2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hno3 p hp
    dsimp only [pairInc]
    by_cases hx1 : G.Adj x p.1 <;> by_cases hx2 : G.Adj x p.2 <;>
      by_cases hy1 : G.Adj y p.1 <;> by_cases hy2 : G.Adj y p.2
    all_goals simp only [hx1, hx2, hy1, hy2, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    all_goals first | omega | (exfalso; exact h1 ⟨hx1, fun h => hy2 h.symm⟩) | (exfalso; exact h2 ⟨hx2, fun h => hy1 h.symm⟩)
  -- Helper: split `(pairVerts (p :: ps) ∩ S).card` cleanly for ANY finset `S`!
  have hstep_inter : ∀ (p : Fin N × Fin N) (ps : List (Fin N × Fin N)) (S : Finset (Fin N)),
      p.1 ≠ p.2 → p.1 ∉ pairVerts ps → p.2 ∉ pairVerts ps →
      (pairVerts (p :: ps) ∩ S).card =
      (if p.1 ∈ S then 1 else 0) + (if p.2 ∈ S then 1 else 0) + (pairVerts ps ∩ S).card := by
    intro p ps S hpne hn1 hn2
    rw [pairVerts_cons]
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
    · rw [Finset.insert_inter_of_mem h1, Finset.insert_inter_of_mem h2,
          Finset.card_insert_of_notMem (by simp [hpne, hn1]), Finset.card_insert_of_notMem (by simp [hn2])]
      simp only [h1, h2, ↓reduceIte]; omega
    · rw [Finset.insert_inter_of_mem h1, Finset.insert_inter_of_notMem h2,
          Finset.card_insert_of_notMem (by simp [hn1])]
      simp only [h1, h2, ↓reduceIte]; omega
    · rw [Finset.insert_inter_of_notMem h1, Finset.insert_inter_of_mem h2,
          Finset.card_insert_of_notMem (by simp [hn2])]
      simp only [h1, h2, ↓reduceIte]; omega
    · rw [Finset.insert_inter_of_notMem h1, Finset.insert_inter_of_notMem h2]
      simp only [h1, h2, ↓reduceIte]; omega
  have hsum_eq : (nonAdj x).card + (nonAdj y).card = (M.map pairInc).sum := by
    have hgen : ∀ (L : List (Fin N × Fin N)), IsPairMatch G V L →
        x ∉ pairVerts L → y ∉ pairVerts L →
        (pairVerts L ∩ nonAdj x).card + (pairVerts L ∩ nonAdj y).card = (L.map pairInc).sum := by
      intro L
      induction L with
      | nil => intro _ _ _; simp [pairVerts_nil]
      | cons p ps ihL =>
        intro hL hxL hyL
        obtain ⟨hp1V, hp2V, hpne, _, hpn1, hpn2, hps⟩ := isPairMatch_cons_iff.mp hL
        rw [pairVerts_cons, Finset.mem_insert, Finset.mem_insert, not_or, not_or] at hxL hyL
        have hrec := ihL hps hxL.2.2 hyL.2.2
        rw [hstep_inter p ps (nonAdj x) hpne hpn1 hpn2, hstep_inter p ps (nonAdj y) hpne hpn1 hpn2,
            List.map_cons, List.sum_cons]
        have hmx1 : p.1 ∈ nonAdj x ↔ ¬ G.Adj x p.1 := by
          simp [nonAdj, hp1V, Ne.symm hxL.1]
        have hmx2 : p.2 ∈ nonAdj x ↔ ¬ G.Adj x p.2 := by
          simp [nonAdj, hp2V, Ne.symm hxL.2.1]
        have hmy1 : p.1 ∈ nonAdj y ↔ ¬ G.Adj y p.1 := by
          simp [nonAdj, hp1V, Ne.symm hyL.1]
        have hmy2 : p.2 ∈ nonAdj y ↔ ¬ G.Adj y p.2 := by
          simp [nonAdj, hp2V, Ne.symm hyL.2.1]
        simp only [hmx1, hmx2, hmy1, hmy2]
        have hp_eq : pairInc p = (if ¬ G.Adj x p.1 then 1 else 0) + (if ¬ G.Adj x p.2 then 1 else 0) +
            (if ¬ G.Adj y p.1 then 1 else 0) + (if ¬ G.Adj y p.2 then 1 else 0) := rfl
        omega
    have h1 := hgen M hM hxNotM hyNotM
    rw [Finset.inter_eq_right.mpr hnx_sub, Finset.inter_eq_right.mpr hny_sub] at h1
    exact h1
  have hsum_le_gen : ∀ L : List (Fin N × Fin N), (∀ p ∈ L, pairInc p ≤ 2) → (L.map pairInc).sum ≤ 2 * L.length := by
    intro L; induction L with
    | nil => intro _; simp
    | cons p ps ihL =>
      intro h
      have h1 := h p List.mem_cons_self
      have h2 := ihL (fun q hq => h q (List.mem_cons_of_mem p hq))
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have hsum_le : (M.map pairInc).sum ≤ 2 * M.length := hsum_le_gen M hpairInc_le2
  have hMlen_eq : M.length = r - 1 := by omega
  have hpairInc_eq2 : ∀ p ∈ M, pairInc p = 2 := by
    have hgen : ∀ L : List (Fin N × Fin N), (∀ p ∈ L, pairInc p ≤ 2) →
        (L.map pairInc).sum = 2 * L.length → ∀ p ∈ L, pairInc p = 2 := by
      intro L; induction L with
      | nil => intro _ _ _ h; simp at h
      | cons q qs ihL =>
        intro hle heq p hp
        have hq := hle q List.mem_cons_self
        have hqs_le := fun z hz => hle z (List.mem_cons_of_mem q hz)
        have hqs_sum := hsum_le_gen qs hqs_le
        simp only [List.map_cons, List.sum_cons, List.length_cons] at heq
        rcases List.mem_cons.mp hp with rfl | hp'
        · omega
        · exact ihL hqs_le (by omega) p hp'
    exact hgen M hpairInc_le2 (by omega)
  let A := (pairVerts M).filter (fun z => ¬ G.Adj x z ∧ G.Adj y z)
  let B := (pairVerts M).filter (fun z => G.Adj x z ∧ ¬ G.Adj y z)
  let C := (pairVerts M).filter (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z)
  let D := (pairVerts M).filter (fun z => G.Adj x z ∧ G.Adj y z)
  have hpair_class : ∀ p ∈ M,
      (p.1 ∈ A ∧ p.2 ∈ A) ∨ (p.1 ∈ B ∧ p.2 ∈ B) ∨
      (p.1 ∈ C ∧ p.2 ∈ D) ∨ (p.1 ∈ D ∧ p.2 ∈ C) := by
    intro p hp
    have h2 := hpairInc_eq2 p hp
    obtain ⟨hno1, hno2⟩ := hno3 p hp
    have hp1M : p.1 ∈ pairVerts M := (mem_pairVerts_iff M p.1).mpr ⟨p, hp, Or.inl rfl⟩
    have hp2M : p.2 ∈ pairVerts M := (mem_pairVerts_iff M p.2).mpr ⟨p, hp, Or.inr rfl⟩
    dsimp only [pairInc] at h2
    by_cases hx1 : G.Adj x p.1 <;> by_cases hx2 : G.Adj x p.2 <;>
      by_cases hy1 : G.Adj y p.1 <;> by_cases hy2 : G.Adj y p.2
    all_goals simp only [A, B, C, D, Finset.mem_filter, hp1M, hp2M,
      hx1, hx2, hy1, hy2, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      and_self, and_false, false_and, or_false, false_or] at h2 ⊢
    all_goals first | trivial | omega | (exfalso; exact hno1 ⟨hx1, fun h => hy2 h.symm⟩) | (exfalso; exact hno2 ⟨hx2, fun h => hy1 h.symm⟩)
  have hadj_AD_BD : ∀ u ∈ A ∪ D, ∀ v ∈ B ∪ D, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    by_contra hna
    have huM : u ∈ pairVerts M := by
      rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_filter.mp h).1
    have hvM : v ∈ pairVerts M := by
      rcases Finset.mem_union.mp hv with h | h <;> exact (Finset.mem_filter.mp h).1
    obtain ⟨p, hpM, hup⟩ := (mem_pairVerts_iff M u).mp huM
    obtain ⟨q, hqM, hvq⟩ := (mem_pairVerts_iff M v).mp hvM
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpM
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hqM
    have hij : i ≠ j := by
      intro heq; subst heq
      have hpc := hpair_class (M[i]'hi) (List.getElem_mem _)
      rcases hup with rfl | rfl <;> rcases hvq with rfl | rfl
      · exact huv rfl
      · rcases Finset.mem_union.mp hu with hu' | hu' <;> rcases Finset.mem_union.mp hv with hv' | hv' <;>
          simp only [A, B, C, D, Finset.mem_filter] at hu' hv' hpc <;> tauto
      · rcases Finset.mem_union.mp hu with hu' | hu' <;> rcases Finset.mem_union.mp hv with hv' | hv' <;>
          simp only [A, B, C, D, Finset.mem_filter] at hu' hv' hpc <;> tauto
      · exact huv rfl
    let a' := if u = (M[i]'hi).1 then (M[i]'hi).2 else (M[i]'hi).1
    let b' := if v = (M[j]'hj).1 then (M[j]'hj).2 else (M[j]'hj).1
    have ha_or : (u = (M[i]'hi).1 ∧ a' = (M[i]'hi).2) ∨ (u = (M[i]'hi).2 ∧ a' = (M[i]'hi).1) := by
      rcases hup with h | h
      · left; exact ⟨h, by simp [a', h]⟩
      · right; by_cases h1 : u = (M[i]'hi).1
        · exact absurd (h1.symm.trans h) (hM.1 _ (List.getElem_mem _)).2.2.1
        · exact ⟨h, by simp [a', h1]⟩
    have hb_or : (v = (M[j]'hj).1 ∧ b' = (M[j]'hj).2) ∨ (v = (M[j]'hj).2 ∧ b' = (M[j]'hj).1) := by
      rcases hvq with h | h
      · left; exact ⟨h, by simp [b', h]⟩
      · right; by_cases h1 : v = (M[j]'hj).1
        · exact absurd (h1.symm.trans h) (hM.1 _ (List.getElem_mem _)).2.2.1
        · exact ⟨h, by simp [b', h1]⟩
    have hxa' : ¬ G.Adj x a' := by
      have hpc := hpair_class (M[i]'hi) (List.getElem_mem _)
      have hdisj : ∀ z, (z ∈ A → ¬ G.Adj x z ∧ G.Adj y z) ∧ (z ∈ B → G.Adj x z ∧ ¬ G.Adj y z) ∧
          (z ∈ C → ¬ G.Adj x z ∧ ¬ G.Adj y z) ∧ (z ∈ D → G.Adj x z ∧ G.Adj y z) := fun z =>
        ⟨fun h => (Finset.mem_filter.mp h).2, fun h => (Finset.mem_filter.mp h).2,
         fun h => (Finset.mem_filter.mp h).2, fun h => (Finset.mem_filter.mp h).2⟩
      have hpair' : (u ∈ A ∧ a' ∈ A) ∨ (u ∈ B ∧ a' ∈ B) ∨ (u ∈ C ∧ a' ∈ D) ∨ (u ∈ D ∧ a' ∈ C) := by
        rcases ha_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2] at hpc; exact hpc
        · rw [← h1, ← h2] at hpc
          rcases hpc with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩
          · exact Or.inl ⟨p2, p1⟩
          · exact Or.inr (Or.inl ⟨p2, p1⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨p2, p1⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨p2, p1⟩))
      rcases Finset.mem_union.mp hu with huA | huD
      · have hux := (hdisj u).1 huA
        rcases hpair' with ⟨_, ha'A⟩ | ⟨huB, _⟩ | ⟨huC, _⟩ | ⟨huD', _⟩
        · exact ((hdisj a').1 ha'A).1
        · exact absurd ((hdisj u).2.1 huB).1 hux.1
        · exact absurd hux.2 ((hdisj u).2.2.1 huC).2
        · exact absurd ((hdisj u).2.2.2 huD').1 hux.1
      · have hux := (hdisj u).2.2.2 huD
        rcases hpair' with ⟨huA', _⟩ | ⟨huB, _⟩ | ⟨huC, _⟩ | ⟨_, ha'C⟩
        · exact absurd hux.1 ((hdisj u).1 huA').1
        · exact absurd hux.2 ((hdisj u).2.1 huB).2
        · exact absurd hux.1 ((hdisj u).2.2.1 huC).1
        · exact ((hdisj a').2.2.1 ha'C).1
    have hby' : ¬ G.Adj b' y := by
      have hpc := hpair_class (M[j]'hj) (List.getElem_mem _)
      have hdisj : ∀ z, (z ∈ A → ¬ G.Adj x z ∧ G.Adj y z) ∧ (z ∈ B → G.Adj x z ∧ ¬ G.Adj y z) ∧
          (z ∈ C → ¬ G.Adj x z ∧ ¬ G.Adj y z) ∧ (z ∈ D → G.Adj x z ∧ G.Adj y z) := fun z =>
        ⟨fun h => (Finset.mem_filter.mp h).2, fun h => (Finset.mem_filter.mp h).2,
         fun h => (Finset.mem_filter.mp h).2, fun h => (Finset.mem_filter.mp h).2⟩
      have hpair' : (v ∈ A ∧ b' ∈ A) ∨ (v ∈ B ∧ b' ∈ B) ∨ (v ∈ C ∧ b' ∈ D) ∨ (v ∈ D ∧ b' ∈ C) := by
        rcases hb_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2] at hpc; exact hpc
        · rw [← h1, ← h2] at hpc
          rcases hpc with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩
          · exact Or.inl ⟨p2, p1⟩
          · exact Or.inr (Or.inl ⟨p2, p1⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨p2, p1⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨p2, p1⟩))
      intro hadj
      have hyb' : G.Adj y b' := hadj.symm
      rcases Finset.mem_union.mp hv with hvB | hvD
      · have hvx := (hdisj v).2.1 hvB
        rcases hpair' with ⟨hvA, _⟩ | ⟨_, hb'B⟩ | ⟨hvC, _⟩ | ⟨hvD', _⟩
        · exact absurd hvx.1 ((hdisj v).1 hvA).1
        · exact ((hdisj b').2.1 hb'B).2 hyb'
        · exact absurd hvx.1 ((hdisj v).2.2.1 hvC).1
        · exact absurd ((hdisj v).2.2.2 hvD').2 hvx.2
      · have hvx := (hdisj v).2.2.2 hvD
        rcases hpair' with ⟨hvA, _⟩ | ⟨hvB', _⟩ | ⟨hvC, _⟩ | ⟨_, hb'C⟩
        · exact absurd hvx.1 ((hdisj v).1 hvA).1
        · exact absurd hvx.2 ((hdisj v).2.1 hvB').2
        · exact absurd hvx.1 ((hdisj v).2.2.1 hvC).1
        · exact ((hdisj b').2.2.1 hb'C).2 hyb'
    exact hno5 i j hi hj hij u a' v b' ha_or hb_or ⟨hxa', hna, hby'⟩
  have hABCD_sum : A.card + B.card + C.card + D.card = 2 * r - 2 := by
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr (fun z h1 h2 => by
      simp only [A, B, Finset.mem_filter] at h1 h2; exact h1.2.1 h2.2.1)
    have hdisjCD : Disjoint C D := Finset.disjoint_left.mpr (fun z h1 h2 => by
      simp only [C, D, Finset.mem_filter] at h1 h2; exact h1.2.1 h2.2.1)
    have hdisj_all : Disjoint (A ∪ B) (C ∪ D) := Finset.disjoint_left.mpr (fun z h1 h2 => by
      simp only [A, B, C, D, Finset.mem_union, Finset.mem_filter] at h1 h2; tauto)
    have hunion : (A ∪ B) ∪ (C ∪ D) = pairVerts M := by
      ext z; simp only [A, B, C, D, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((h | h) | (h | h)) <;> exact h.1
      · intro hm; by_cases hx1 : G.Adj x z <;> by_cases hy1 : G.Adj y z <;> simp [hm, hx1, hy1]
    have hsum : (A.card + B.card) + (C.card + D.card) = 2 * r - 2 := by
      rw [← Finset.card_union_of_disjoint hdisjAB, ← Finset.card_union_of_disjoint hdisjCD,
          ← Finset.card_union_of_disjoint hdisj_all, hunion, hM.2, hMlen_eq]; omega
    omega
  have hpair_counts : Even A.card ∧ Even B.card ∧ C.card = D.card := by
    have hgen : ∀ L : List (Fin N × Fin N), IsPairMatch G V L →
        (∀ p ∈ L, (p.1 ∈ A ∧ p.2 ∈ A) ∨ (p.1 ∈ B ∧ p.2 ∈ B) ∨
                  (p.1 ∈ C ∧ p.2 ∈ D) ∨ (p.1 ∈ D ∧ p.2 ∈ C)) →
        Even (pairVerts L ∩ A).card ∧ Even (pairVerts L ∩ B).card ∧
        (pairVerts L ∩ C).card = (pairVerts L ∩ D).card := by
      intro L; induction L with
      | nil => intro _ _; simp [pairVerts_nil]
      | cons p ps ihL =>
        intro hL hpc
        obtain ⟨_, _, hpne, _, hpn1, hpn2, hps⟩ := isPairMatch_cons_iff.mp hL
        obtain ⟨hEA, hEB, hCD⟩ := ihL hps (fun q hq => hpc q (List.mem_cons_of_mem p hq))
        rw [hstep_inter p ps A hpne hpn1 hpn2, hstep_inter p ps B hpne hpn1 hpn2,
            hstep_inter p ps C hpne hpn1 hpn2, hstep_inter p ps D hpne hpn1 hpn2]
        have hdisj : ∀ z, (z ∈ A → z ∉ B ∧ z ∉ C ∧ z ∉ D) ∧
            (z ∈ B → z ∉ A ∧ z ∉ C ∧ z ∉ D) ∧
            (z ∈ C → z ∉ A ∧ z ∉ B ∧ z ∉ D) ∧
            (z ∈ D → z ∉ A ∧ z ∉ B ∧ z ∉ C) := fun z => by
          simp only [A, B, C, D, Finset.mem_filter]; tauto
        rcases hpc p List.mem_cons_self with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have d1 := (hdisj p.1).1 h1; have d2 := (hdisj p.2).1 h2
          simp only [h1, h2, d1, d2, ↓reduceIte, add_zero, zero_add]
          exact ⟨by obtain ⟨t, ht⟩ := hEA; exact ⟨t + 1, by omega⟩, hEB, hCD⟩
        · have d1 := (hdisj p.1).2.1 h1; have d2 := (hdisj p.2).2.1 h2
          simp only [h1, h2, d1, d2, ↓reduceIte, add_zero, zero_add]
          exact ⟨hEA, by obtain ⟨t, ht⟩ := hEB; exact ⟨t + 1, by omega⟩, hCD⟩
        · have d1 := (hdisj p.1).2.2.1 h1; have d2 := (hdisj p.2).2.2.2 h2
          simp only [h1, h2, d1, d2, ↓reduceIte, add_zero, zero_add]
          exact ⟨hEA, hEB, by omega⟩
        · have d1 := (hdisj p.1).2.2.2 h1; have d2 := (hdisj p.2).2.2.1 h2
          simp only [h1, h2, d1, d2, ↓reduceIte, add_zero, zero_add]
          exact ⟨hEA, hEB, by omega⟩
    have h1 := hgen M hM hpair_class
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at h1
    exact h1
  have hV_eq : V = insert x (insert y (pairVerts M)) := by
    have hsub : insert x (insert y (pairVerts M)) ⊆ V :=
      Finset.insert_subset hxV (Finset.insert_subset hyV hPV_sub)
    have hcard : (insert x (insert y (pairVerts M))).card = 2 * r := by
      rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxNotM]),
          Finset.card_insert_of_notMem hyNotM, hM.2, hMlen_eq]; omega
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  by_cases hDne : D.Nonempty
  · obtain ⟨z, hzD⟩ := hDne
    have hzM : z ∈ pairVerts M := (Finset.mem_filter.mp hzD).1
    have hxz : G.Adj x z := (Finset.mem_filter.mp hzD).2.1
    have hyz : G.Adj y z := (Finset.mem_filter.mp hzD).2.2
    have hzV : z ∈ V := hPV_sub hzM
    have hnz_sub : nonAdj z ⊆ C := by
      intro w hw
      have ⟨hne, hwV⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hw).1
      have hna := (Finset.mem_filter.mp hw).2
      have hw' := hV_eq ▸ hwV
      simp only [Finset.mem_insert] at hw'
      rcases hw' with rfl | rfl | hwM
      · exact absurd hxz.symm hna
      · exact absurd hyz.symm hna
      · by_cases hxw : G.Adj x w <;> by_cases hyw : G.Adj y w
        · exact absurd (hadj_AD_BD z (Finset.mem_union_right _ hzD) w
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwM, hxw, hyw⟩)) hne.symm) hna
        · exact absurd (hadj_AD_BD z (Finset.mem_union_right _ hzD) w
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwM, hxw, hyw⟩)) hne.symm) hna
        · exact absurd (hadj_AD_BD w (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwM, hxw, hyw⟩)) z
            (Finset.mem_union_right _ hzD) hne).symm hna
        · exact Finset.mem_filter.mpr ⟨hwM, hxw, hyw⟩
    have hnz_le : (nonAdj z).card ≤ C.card := Finset.card_le_card hnz_sub
    have hnx_eq : (nonAdj x).card = A.card + C.card := by
      have hAC_disj : Disjoint A C := Finset.disjoint_left.mpr (fun w h1 h2 => by
        simp only [A, C, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2)
      have hAC_eq : nonAdj x = A ∪ C := by
        ext w; simp only [nonAdj, A, C, Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨⟨hne, hwV⟩, hna⟩
          have hwM : w ∈ pairVerts M := hnx_sub (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hwV⟩, hna⟩)
          by_cases hyw : G.Adj y w
          · exact Or.inl ⟨hwM, hna, hyw⟩
          · exact Or.inr ⟨hwM, hna, hyw⟩
        · rintro (⟨hwM, hna, _⟩ | ⟨hwM, hna, _⟩) <;>
            exact ⟨⟨fun h => hxNotM (h ▸ hwM), hPV_sub hwM⟩, hna⟩
      rw [hAC_eq, Finset.card_union_of_disjoint hAC_disj]
    have hny_eq : (nonAdj y).card = B.card + C.card := by
      have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr (fun w h1 h2 => by
        simp only [B, C, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1)
      have hBC_eq : nonAdj y = B ∪ C := by
        ext w; simp only [nonAdj, B, C, Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨⟨hne, hwV⟩, hna⟩
          have hwM : w ∈ pairVerts M := hny_sub (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hwV⟩, hna⟩)
          by_cases hxw : G.Adj x w
          · exact Or.inl ⟨hwM, hxw, hna⟩
          · exact Or.inr ⟨hwM, hxw, hna⟩
        · rintro (⟨hwM, _, hna⟩ | ⟨hwM, _, hna⟩) <;>
            exact ⟨⟨fun h => hyNotM (h ▸ hwM), hPV_sub hwM⟩, hna⟩
      rw [hBC_eq, Finset.card_union_of_disjoint hBC_disj]
    have hxz_sum : 2 * r - 2 ≤ (nonAdj x).card + (nonAdj z).card := by
      have := hnonAdj_card x hxV; have := hnonAdj_card z hzV; have := hAdm.1 x hxV z hzV hxz; omega
    have hyz_sum : 2 * r - 2 ≤ (nonAdj y).card + (nonAdj z).card := by
      have := hnonAdj_card y hyV; have := hnonAdj_card z hzV; have := hAdm.1 y hyV z hzV hyz; omega
    have hDc : D.card = r - 1 := by omega
    refine hAdm.2.1 (insert x (insert y D))
      (Finset.insert_subset hxV (Finset.insert_subset hyV (Subset.trans (Finset.filter_subset _ _) hPV_sub)))
      ?_ ?_
    · have hxD : x ∉ D := fun h => hxNotM (Finset.filter_subset _ _ h)
      have hyD : y ∉ D := fun h => hyNotM (Finset.filter_subset _ _ h)
      rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxD]),
          Finset.card_insert_of_notMem hyD, hDc]; omega
    · intro u hu v hv huv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | rfl | huD <;> rcases hv with rfl | rfl | hvD
      · exact absurd rfl huv
      · exact hxy_adj
      · exact (Finset.mem_filter.mp hvD).2.1
      · exact hxy_adj.symm
      · exact absurd rfl huv
      · exact (Finset.mem_filter.mp hvD).2.2
      · exact (Finset.mem_filter.mp huD).2.1.symm
      · exact (Finset.mem_filter.mp huD).2.2.symm
      · exact hadj_AD_BD u (Finset.mem_union_right _ huD) v (Finset.mem_union_right _ hvD) huv
  · have hD0 : D.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hDne)
    have hxA : x ∉ A := fun h => hxNotM (Finset.filter_subset _ _ h)
    have hyB : y ∉ B := fun h => hyNotM (Finset.filter_subset _ _ h)
    have hxB : x ∉ B := fun h => hxNotM (Finset.filter_subset _ _ h)
    have hyA : y ∉ A := fun h => hyNotM (Finset.filter_subset _ _ h)
    have hdisjAB : Disjoint (insert x A) (insert y B) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_insert] at h1 h2
      rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
      · exact hxy_ne rfl
      · exact hxB h2'
      · exact hyA h1'
      · simp only [A, B, Finset.mem_filter] at h1' h2'; exact h1'.2.1 h2'.2.1
    have hAx_card : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hxA
    have hBy_card : (insert y B).card = B.card + 1 := Finset.card_insert_of_notMem hyB
    have hodd : Odd (insert x A).card := by
      obtain ⟨t, ht⟩ := hpair_counts.1
      exact ⟨t, by omega⟩
    refine hAdm.2.2 (insert x A) (insert y B)
      (Finset.insert_subset hxV (Subset.trans (Finset.filter_subset _ _) hPV_sub))
      (Finset.insert_subset hyV (Subset.trans (Finset.filter_subset _ _) hPV_sub))
      hdisjAB hodd (by omega) (by omega) (by omega) ?_
    intro a ha b hb
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | haA <;> rcases hb with rfl | hbB
    · exact hxy_adj
    · exact (Finset.mem_filter.mp hbB).2.1
    · exact (Finset.mem_filter.mp haA).2.2.symm
    · have hab : a ≠ b := fun h => by subst h; simp only [A, B, Finset.mem_filter] at haA hbB; exact haA.2.1 hbB.2.1
      exact hadj_AD_BD a (Finset.mem_union_left _ haA) b (Finset.mem_union_left _ hbB) hab

/-- Try a length-1, length-3, or length-5 augmentation in the complement of `G[V]` (`lem:pair`). -/
def pairAugmentStep (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (M : List (Fin N × Fin N)) : Option (List (Fin N × Fin N)) :=
  let unm := (V \ pairVerts M).sort (· ≤ ·)
  match unm.findSome? (fun x =>
      (unm.find? (fun y => decide (x ≠ y ∧ ¬ G.Adj x y))).map (fun y => (x, y))) with
  | some (x, y) => some ((x, y) :: M)
  | none =>
    match unm with
    | x :: y :: _ =>
      let idxs := List.range M.length
      let step3 := idxs.findSome? fun i =>
        if hi : i < M.length then
          let (u, u') := M[i]'hi
          if ¬ G.Adj x u ∧ ¬ G.Adj u' y then
            some ((x, u) :: (u', y) :: listRemoveIdx M i)
          else if ¬ G.Adj x u' ∧ ¬ G.Adj u y then
            some ((x, u') :: (u, y) :: listRemoveIdx M i)
          else none
        else none
      match step3 with
      | some M' => some M'
      | none =>
        idxs.findSome? fun j =>
          if hj : j < M.length then
            (List.range j).findSome? fun i =>
              if hi : i < M.length then
                let (u, u') := M[i]'hi
                let (v, v') := M[j]'hj
                let M2 := listRemoveIdx (listRemoveIdx M j) i
                (pairOrients u u' v v').findSome? fun ((a, a'), (b, b')) =>
                  if ¬ G.Adj x a' ∧ ¬ G.Adj a b ∧ ¬ G.Adj b' y then
                    some ((x, a') :: (a, b) :: (b', y) :: M2)
                  else none
              else none
          else none
    | _ => none

/-- **Lemma 6.2 (`lem:pair`, Step Specification)**: On an `r`-admissible graph of order `2r`,
any matching of `< r` nonedges augments by 1. -/
lemma pairAugmentStep_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 1 ≤ r) (hVc : V.card = 2 * r)
    (hAdm : IsAdmissibleOn G V r) {M : List (Fin N × Fin N)}
    (hM : IsPairMatch G V M) (hMlt : M.length < r) :
    ∃ M' : List (Fin N × Fin N),
      pairAugmentStep G V M = some M' ∧
      IsPairMatch G V M' ∧ M'.length = M.length + 1 := by
  unfold pairAugmentStep
  set unm := (V \ pairVerts M).sort (· ≤ ·)
  have hPV_sub : pairVerts M ⊆ V := pairVerts_subset hM
  have hunm_len : unm.length = 2 * r - 2 * M.length := by
    rw [Finset.length_sort, Finset.card_sdiff_of_subset hPV_sub, hVc, hM.2]
  have hunm_mem : ∀ z, z ∈ unm ↔ z ∈ V \ pairVerts M := fun z => Finset.mem_sort (· ≤ ·)
  dsimp only
  cases hs1 : unm.findSome? (fun x =>
      (unm.find? (fun y => decide (x ≠ y ∧ ¬ G.Adj x y))).map (fun y => (x, y))) with
  | some xy =>
    obtain ⟨x, y⟩ := xy
    dsimp only
    obtain ⟨x', hx', hmap⟩ := List.exists_of_findSome?_eq_some hs1
    cases hfy : unm.find? (fun y => decide (x' ≠ y ∧ ¬ G.Adj x' y)) with
    | none => rw [hfy] at hmap; simp at hmap
    | some y' =>
      rw [hfy] at hmap; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      have hprop : x' ≠ y' ∧ ¬ G.Adj x' y' := by simpa using List.find?_some hfy
      have hx_sd := Finset.mem_sdiff.mp ((hunm_mem x').mp hx')
      have hy_sd := Finset.mem_sdiff.mp ((hunm_mem y').mp (List.mem_of_find?_eq_some hfy))
      exact ⟨(x', y') :: M, rfl, isPairMatch_cons_iff.mpr
        ⟨hx_sd.1, hy_sd.1, hprop.1, hprop.2, hx_sd.2, hy_sd.2, hM⟩, rfl⟩
  | none =>
    dsimp only
    have hunm_clique : ∀ x ∈ V \ pairVerts M, ∀ y ∈ V \ pairVerts M, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      by_contra hna
      have hnone := List.findSome?_eq_none_iff.mp hs1 x ((hunm_mem x).mpr hx)
      cases hfy : unm.find? (fun w => decide (x ≠ w ∧ ¬ G.Adj x w)) with
      | some _ => rw [hfy] at hnone; simp at hnone
      | none =>
        have := List.find?_eq_none.mp hfy y ((hunm_mem y).mpr hy)
        simp [hxy, hna] at this
    cases hunm_eq : unm with
    | nil => rw [hunm_eq] at hunm_len; simp at hunm_len; omega
    | cons x rest =>
      cases hrest_eq : rest with
      | nil => rw [hunm_eq, hrest_eq] at hunm_len; simp at hunm_len; omega
      | cons y tl =>
        dsimp only
        have hnd_unm : unm.Nodup := (V \ pairVerts M).sort_nodup (· ≤ ·)
        rw [hunm_eq, hrest_eq] at hnd_unm
        have hxy_ne : x ≠ y := by
          rw [List.nodup_cons] at hnd_unm
          exact fun h => hnd_unm.1 (by simp [h])
        have hx_sd : x ∈ V \ pairVerts M := (hunm_mem x).mp (by rw [hunm_eq]; exact List.mem_cons_self)
        have hy_sd : y ∈ V \ pairVerts M := (hunm_mem y).mp (by rw [hunm_eq, hrest_eq]; simp)
        have hxV : x ∈ V := (Finset.mem_sdiff.mp hx_sd).1
        have hxNotM : x ∉ pairVerts M := (Finset.mem_sdiff.mp hx_sd).2
        have hyV : y ∈ V := (Finset.mem_sdiff.mp hy_sd).1
        have hyNotM : y ∉ pairVerts M := (Finset.mem_sdiff.mp hy_sd).2
        set idxs := List.range M.length
        set step3 := idxs.findSome? fun i =>
          if hi : i < M.length then
            let (u, u') := M[i]'hi
            if ¬ G.Adj x u ∧ ¬ G.Adj u' y then
              some ((x, u) :: (u', y) :: listRemoveIdx M i)
            else if ¬ G.Adj x u' ∧ ¬ G.Adj u y then
              some ((x, u') :: (u, y) :: listRemoveIdx M i)
            else none
          else none
        cases hs3 : step3 with
        | some M' =>
          dsimp only
          obtain ⟨i, hi_mem, hi_some⟩ := List.exists_of_findSome?_eq_some hs3
          have hi : i < M.length := List.mem_range.mp hi_mem
          simp only [hi, ↓reduceDIte] at hi_some
          set u := (M[i]'hi).1; set u' := (M[i]'hi).2
          have hpm := hM.1 (M[i]'hi) (List.getElem_mem _)
          have huu' : u ≠ u' := hpm.2.2.1
          obtain ⟨hrem, hu_not, hu'_not, hveq⟩ := pairVerts_removeIdx_eq M i hi hM
          have hrem_len : (listRemoveIdx M i).length + 1 = M.length := listRemoveIdx_length M i hi
          have hx_not_rem : x ∉ pairVerts (listRemoveIdx M i) := fun h =>
            hxNotM (hveq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          have hy_not_rem : y ∉ pairVerts (listRemoveIdx M i) := fun h =>
            hyNotM (hveq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          have hxu : x ≠ u := fun h => hxNotM (hveq ▸ (h ▸ Finset.mem_insert_self u _))
          have hxu' : x ≠ u' := fun h => hxNotM (hveq ▸ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self u' _)))
          have hyu : y ≠ u := fun h => hyNotM (hveq ▸ (h ▸ Finset.mem_insert_self u _))
          have hyu' : y ≠ u' := fun h => hyNotM (hveq ▸ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self u' _)))
          split_ifs at hi_some with h1 h2
          · simp only [Option.some.injEq] at hi_some; subst hi_some
            have hM1 : IsPairMatch G V ((u', y) :: listRemoveIdx M i) :=
              isPairMatch_cons_iff.mpr ⟨hpm.2.1, hyV, hyu'.symm, h1.2, hu'_not, hy_not_rem, hrem⟩
            have hx_not1 : x ∉ pairVerts ((u', y) :: listRemoveIdx M i) := by
              rw [pairVerts_cons]; simp [hxu', hxy_ne, hx_not_rem]
            have hu_not1 : u ∉ pairVerts ((u', y) :: listRemoveIdx M i) := by
              rw [pairVerts_cons]; simp only [Finset.mem_insert, not_or]
              exact ⟨huu', hyu.symm, hu_not⟩
            exact ⟨_, rfl, isPairMatch_cons_iff.mpr ⟨hxV, hpm.1, hxu, h1.1, hx_not1, hu_not1, hM1⟩, by simp; omega⟩
          · simp only [Option.some.injEq] at hi_some; subst hi_some
            have hM1 : IsPairMatch G V ((u, y) :: listRemoveIdx M i) :=
              isPairMatch_cons_iff.mpr ⟨hpm.1, hyV, hyu.symm, h2.2, hu_not, hy_not_rem, hrem⟩
            have hx_not1 : x ∉ pairVerts ((u, y) :: listRemoveIdx M i) := by
              rw [pairVerts_cons]; simp [hxu, hxy_ne, hx_not_rem]
            have hu'_not1 : u' ∉ pairVerts ((u, y) :: listRemoveIdx M i) := by
              rw [pairVerts_cons]; simp only [Finset.mem_insert, not_or]
              exact ⟨huu'.symm, hyu'.symm, hu'_not⟩
            exact ⟨_, rfl, isPairMatch_cons_iff.mpr ⟨hxV, hpm.2.1, hxu', h2.1, hx_not1, hu'_not1, hM1⟩, by simp; omega⟩
        | none =>
          dsimp only
          have hno3 : ∀ p ∈ M, ¬ (¬ G.Adj x p.1 ∧ ¬ G.Adj p.2 y) ∧ ¬ (¬ G.Adj x p.2 ∧ ¬ G.Adj p.1 y) := by
            intro p hp
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
            have hnone := List.findSome?_eq_none_iff.mp hs3 i (List.mem_range.mpr hi)
            simp only [hi, ↓reduceDIte] at hnone
            split_ifs at hnone with h1 h2
            exact ⟨h1, h2⟩
          cases hs5 : idxs.findSome? (fun j =>
              if hj : j < M.length then
                (List.range j).findSome? fun i =>
                  if hi : i < M.length then
                    let (u, u') := M[i]'hi
                    let (v, v') := M[j]'hj
                    let M2 := listRemoveIdx (listRemoveIdx M j) i
                    (pairOrients u u' v v').findSome? fun ((a, a'), (b, b')) =>
                      if ¬ G.Adj x a' ∧ ¬ G.Adj a b ∧ ¬ G.Adj b' y then
                        some ((x, a') :: (a, b) :: (b', y) :: M2)
                      else none
                  else none
              else none) with
          | some M' =>
            obtain ⟨j, hj_mem, hj_some⟩ := List.exists_of_findSome?_eq_some hs5
            have hj : j < M.length := List.mem_range.mp hj_mem
            simp only [hj, ↓reduceDIte] at hj_some
            obtain ⟨i, hi_mem, hi_some⟩ := List.exists_of_findSome?_eq_some hj_some
            have hij : i < j := List.mem_range.mp hi_mem
            have hi : i < M.length := lt_trans hij hj
            simp only [hi, ↓reduceDIte] at hi_some
            obtain ⟨⟨⟨a, a'⟩, ⟨b, b'⟩⟩, hor, hcond⟩ := List.exists_of_findSome?_eq_some hi_some
            split_ifs at hcond with hok
            simp only [Option.some.injEq] at hcond; subst hcond
            obtain ⟨hM', hlen'⟩ := pairAugment5_sound G hM hxV hyV hxy_ne hxNotM hyNotM hi hj hij hor hok
            exact ⟨_, rfl, hM', hlen'⟩
          | none =>
            exfalso
            apply pairAugment5_complete G hr hVc hAdm hM hMlt hx_sd hy_sd hxy_ne hunm_clique hno3
            intro i j hi hj hij a a' b b' ha hb hbad
            have hfail : ∀ p q : ℕ, (hp : p < M.length) → (hq : q < M.length) → p < q →
                ∀ o ∈ pairOrients (M[p]'hp).1 (M[p]'hp).2 (M[q]'hq).1 (M[q]'hq).2,
                  ¬ (¬ G.Adj x o.1.2 ∧ ¬ G.Adj o.1.1 o.2.1 ∧ ¬ G.Adj o.2.2 y) := by
              intro p q hp hq hpq o ho hok
              have h1 := List.findSome?_eq_none_iff.mp hs5 q (List.mem_range.mpr hq)
              simp only [hq, ↓reduceDIte] at h1
              have h2 := List.findSome?_eq_none_iff.mp h1 p (List.mem_range.mpr hpq)
              simp only [hp, ↓reduceDIte] at h2
              have h3 := List.findSome?_eq_none_iff.mp h2 o ho
              simp only [eq_true hok, ↓reduceIte] at h3
              simp at h3
            rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
            · apply hfail i j hi hj hlt ((a, a'), (b, b')) _ hbad
              unfold pairOrients
              rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            · apply hfail j i hj hi hgt ((a, a'), (b, b')) _ hbad
              unfold pairOrients
              rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Iterate `pairAugmentStep` `steps` times to build a perfect matching of size `r` in `G[V]ᶜ`. -/
def pairMatchLoop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V : Finset (Fin N)) :
    ℕ → List (Fin N × Fin N) → List (Fin N × Fin N)
  | 0, M => M
  | steps + 1, M =>
    match pairAugmentStep G V M with
    | some M' => pairMatchLoop G V steps M'
    | none => M

/-- **Lemma 6.2 (`lem:pair`)**: Constructive equal `r`-coloring of an `r`-admissible graph of order `2r`. -/
def pairColor2r (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (hr : 1 ≤ r) : Fin N → Fin r :=
  let M := pairMatchLoop G V r []
  fun v =>
    let idx := M.findIdx (fun p => decide (v = p.1 ∨ v = p.2))
    if h : idx < r then ⟨idx, h⟩ else ⟨0, hr⟩

/-- Specification of `pairColor2r`: produces an equal `r`-coloring of `G[V]` (each class of size `2`). -/
theorem pairColor2r_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 1 ≤ r) (hVc : V.card = 2 * r)
    (hAdm : IsAdmissibleOn G V r) :
    IsEqualOn G V r (pairColor2r G V r hr) := by
  have hloop : ∀ (steps : ℕ) (M : List (Fin N × Fin N)),
      IsPairMatch G V M → M.length + steps ≤ r →
      IsPairMatch G V (pairMatchLoop G V steps M) ∧
      (pairMatchLoop G V steps M).length = M.length + steps := by
    intro steps
    induction steps with
    | zero => intro M hM _; exact ⟨hM, by simp [pairMatchLoop]⟩
    | succ steps ih =>
      intro M hM hle
      dsimp only [pairMatchLoop]
      obtain ⟨M', hstep, hM', hlen'⟩ := pairAugmentStep_spec G hr hVc hAdm hM (by omega)
      rw [hstep]
      dsimp only
      have hrec := ih M' hM' (by omega)
      exact ⟨hrec.1, by omega⟩
  have hM0 : IsPairMatch G V ([] : List (Fin N × Fin N)) := ⟨fun _ h => by simp at h, by simp [pairVerts_nil]⟩
  obtain ⟨hM, hMlen0⟩ := hloop r [] hM0 (by simp)
  set M := pairMatchLoop G V r []
  have hMlen : M.length = r := by simpa using hMlen0
  have hPV_eq : pairVerts M = V :=
    Finset.eq_of_subset_of_card_le (pairVerts_subset hM) (by rw [hM.2, hMlen, hVc])
  have hdisj_idx : ∀ (i j : ℕ) (hi : i < M.length) (hj : j < M.length) (v : Fin N),
      (v = (M[i]'hi).1 ∨ v = (M[i]'hi).2) → (v = (M[j]'hj).1 ∨ v = (M[j]'hj).2) → i = j := by
    intro i j hi hj v hv1 hv2
    by_contra hij
    obtain ⟨_, hp1, hp2, _⟩ := pairVerts_removeIdx_eq M i hi hM
    have hmem_rem : M[j]'hj ∈ listRemoveIdx M i := getElem_mem_listRemoveIdx M i j hi hj hij
    have hv_in : v ∈ pairVerts (listRemoveIdx M i) := (mem_pairVerts_iff _ v).mpr ⟨M[j]'hj, hmem_rem, hv2⟩
    rcases hv1 with rfl | rfl
    · exact hp1 hv_in
    · exact hp2 hv_in
  have hcol_iff : ∀ v ∈ V, ∀ i : Fin r,
      pairColor2r G V r hr v = i ↔
        v = (M[i.val]'(hMlen.symm ▸ i.isLt)).1 ∨ v = (M[i.val]'(hMlen.symm ▸ i.isLt)).2 := by
    intro v hv i
    have hex : ∃ p ∈ M, decide (v = p.1 ∨ v = p.2) = true := by
      obtain ⟨p, hp, hvp⟩ := (mem_pairVerts_iff M v).mp (hPV_eq.symm ▸ hv)
      exact ⟨p, hp, decide_eq_true hvp⟩
    set idx := M.findIdx (fun p => decide (v = p.1 ∨ v = p.2))
    have hidx_lt : idx < M.length := List.findIdx_lt_length.mpr hex
    have hidx_r : idx < r := hMlen ▸ hidx_lt
    have hv_idx : v = (M[idx]'hidx_lt).1 ∨ v = (M[idx]'hidx_lt).2 := by
      have h := List.findIdx_getElem (p := fun p => decide (v = p.1 ∨ v = p.2)) (xs := M) (w := hidx_lt)
      rw [decide_eq_true_eq] at h
      exact h
    have hc_eq : pairColor2r G V r hr v = ⟨idx, hidx_r⟩ := by
      unfold pairColor2r
      change (if h : idx < r then (⟨idx, h⟩ : Fin r) else ⟨0, hr⟩) = ⟨idx, hidx_r⟩
      rw [dite_eq_left hidx_r]
    constructor
    · intro hci
      have hval : idx = i.val := congrArg Fin.val (hc_eq.symm.trans hci)
      simpa [hval] using hv_idx
    · intro hvi
      have hval := hdisj_idx idx i.val hidx_lt (hMlen.symm ▸ i.isLt) v hv_idx hvi
      rw [hc_eq]; exact Fin.ext hval
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv hcol
    set i := pairColor2r G V r hr u
    have hu_i := (hcol_iff u hu i).mp rfl
    have hv_i := (hcol_iff v hv i).mp hcol.symm
    have hp := hM.1 (M[i.val]'(hMlen.symm ▸ i.isLt)) (List.getElem_mem _)
    rcases hu_i with h1 | h1 <;> rcases hv_i with h2 | h2
    · exact G.loopless.irrefl _ ((h1.trans h2.symm) ▸ huv)
    · exact hp.2.2.2 (h1 ▸ h2 ▸ huv)
    · exact hp.2.2.2 (h1 ▸ h2 ▸ huv).symm
    · exact G.loopless.irrefl _ ((h1.trans h2.symm) ▸ huv)
  · have hcc_card : ∀ i : Fin r, (colorClassOn V (pairColor2r G V r hr) i).card = 2 := by
      intro i
      set p := M[i.val]'(hMlen.symm ▸ i.isLt)
      have hp := hM.1 p (List.getElem_mem _)
      have hcc : colorClassOn V (pairColor2r G V r hr) i = {p.1, p.2} := by
        ext v
        simp only [colorClassOn, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hvV, hcv⟩; exact (hcol_iff v hvV i).mp hcv
        · rintro (rfl | rfl)
          · exact ⟨hp.1, (hcol_iff p.1 hp.1 i).mpr (Or.inl rfl)⟩
          · exact ⟨hp.2.1, (hcol_iff p.2 hp.2.1 i).mpr (Or.inr rfl)⟩
      rw [hcc, Finset.card_pair hp.2.2.1]
    intro i j; rw [hcc_card i, hcc_card j]

end PairColor

end KKMS
