module

public import KKMS.FixedLocalTest

@[expose] public section

/-! Section 9.6 (`sec:helpers`): Keeping enough helpers (`lem:helpers`) for `a ≥ b + 2`.
Provides:
- `usableClass`: helper class `H` minus at most one designated movable witness (`H^\circ`).
- `buildReachTree`: BFS reachability extension of a valid rooted tree on `T0 ⊆ A`.
- `shiftAlongTree`: vacancy shift along a valid tree route `P → ... → S`, reversing the route.
- `HelperEnv`: persistent helper environment (`X`, `Hs` with `|Hs| ≥ b`, `omitW`, eq. (9.3) bounds,
  terminality for every `Z ∈ insert X Hs`) closed under one-helper updates via `updateHelperEnv`!
- `initHelperEnv` (**Lemma 9.6**): constructs a `HelperEnv` or returns a `PhaseExit` (`calls ≤ 1`). -/

namespace KKMS.FixedHelpers

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance
  FixedChains FixedChainLoop FixedLocalEngine FixedLocalTest

variable {n r s b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-! ### 1. Usable helper classes (`H^\circ`) -/

def usableClass (U : Finset (Fin n)) (c : Fin n → Fin r)
    (omitW : Fin r → Option (Fin n)) (H : Fin r) : Finset (Fin n) :=
  match omitW H with
  | none => colorClassOn U c H
  | some w => (colorClassOn U c H).erase w

lemma usableClass_subset (U : Finset (Fin n)) (c : Fin n → Fin r)
    (omitW : Fin r → Option (Fin n)) (H : Fin r) :
    usableClass U c omitW H ⊆ colorClassOn U c H := by
  unfold usableClass; cases omitW H with
  | none => exact Subset.rfl
  | some w => exact erase_subset w _

lemma mem_usableClass_of_not_movable {U : Finset (Fin n)} {c : Fin n → Fin r}
    {A : Finset (Fin r)} {omitW : Fin r → Option (Fin n)} {H : Fin r} {p : Fin n}
    (homit : ∀ w, omitW H = some w → w ∈ movable G U c A H)
    (hpH : p ∈ colorClassOn U c H) (hpImmov : p ∉ movable G U c A H) :
    p ∈ usableClass U c omitW H := by
  unfold usableClass
  cases h : omitW H with
  | none => exact hpH
  | some w =>
    exact mem_erase.mpr ⟨fun e => hpImmov (e ▸ homit w h), hpH⟩

/-! ### 2. Reachability tree extension (`buildReachTree`) & `LeafRouting` extras -/

def maxRankOn (T : Finset (Fin r)) (rk : Fin r → ℕ) : ℕ :=
  T.sup rk

private lemma le_maxRankOn {T : Finset (Fin r)} {rk : Fin r → ℕ} {x : Fin r} (hx : x ∈ T) :
    rk x ≤ maxRankOn T rk :=
  le_sup (f := rk) hx

def expandOnce (A : Finset (Fin r)) (root : Fin r) (E : Fin r → Fin r → Prop) [DecidableRel E]
    (T : Finset (Fin r)) (t : Tree r) : Finset (Fin r) × Tree r :=
  let next := (A \ T).filter (fun x => (T.filter (E x)).Nonempty)
  let M := maxRankOn T t.rank + 1
  let par := fun x => if x ∈ next then DenseLift.pick (T.filter (E x)) root else t.parent x
  let rk := fun x => if x ∈ next then M else t.rank x
  (T ∪ next, ⟨par, rk⟩)

private lemma expandOnce_spec (A : Finset (Fin r)) (root : Fin r)
    (E : Fin r → Fin r → Prop) [DecidableRel E]
    {T : Finset (Fin r)} {t : Tree r} (hTA : T ⊆ A) (ht : Valid T root E t) :
    let res := expandOnce A root E T t
    T ⊆ res.1 ∧ res.1 ⊆ A ∧ Valid res.1 root E res.2 ∧
    (∀ x ∈ T, res.2.parent x = t.parent x ∧ res.2.rank x = t.rank x) ∧
    (∀ x ∈ res.1 \ T, maxRankOn T t.rank < res.2.rank x) ∧
    (∀ x ∈ A \ T, (∃ y ∈ T, E x y) → x ∈ res.1) := by
  set next := (A \ T).filter (fun x => (T.filter (E x)).Nonempty)
  set M := maxRankOn T t.rank + 1
  have hnextSub : next ⊆ A \ T := filter_subset _ _
  have hDisj : Disjoint T next := Disjoint.mono_right hnextSub disjoint_sdiff_self_right
  have hTsub : T ⊆ T ∪ next := subset_union_left
  have hSubA : T ∪ next ⊆ A := union_subset hTA (Subset.trans hnextSub sdiff_subset)
  have hAgree : ∀ x ∈ T, (expandOnce A root E T t).2.parent x = t.parent x ∧
      (expandOnce A root E T t).2.rank x = t.rank x := fun x hx => by
    have hnot : x ∉ next := Finset.disjoint_left.mp hDisj hx
    dsimp only [expandOnce]; exact ⟨ite_eq_right hnot, ite_eq_right hnot⟩
  refine ⟨hTsub, hSubA, ⟨hTsub ht.1, ?_⟩, hAgree, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxNe, hxU⟩ := mem_erase.mp hx
    rcases mem_union.mp hxU with hxT | hxN
    · obtain ⟨hpT, hE, hlt⟩ := ht.2 x (mem_erase.mpr ⟨hxNe, hxT⟩)
      have h1 := hAgree x hxT
      have h2 := hAgree (t.parent x) hpT
      refine ⟨hTsub (h1.1.symm ▸ hpT), h1.1.symm ▸ hE, ?_⟩
      rw [h1.1, h2.2, h1.2]; exact hlt
    · have hne : (T.filter (E x)).Nonempty := (mem_filter.mp hxN).2
      have hpPick := DenseLift.picked hne root
      obtain ⟨hpT, hEp⟩ := mem_filter.mp hpPick
      have hpar : (expandOnce A root E T t).2.parent x = DenseLift.pick (T.filter (E x)) root := by
        dsimp only [expandOnce]; exact ite_eq_left hxN
      have hrkx : (expandOnce A root E T t).2.rank x = M := by
        dsimp only [expandOnce]; exact ite_eq_left hxN
      refine ⟨hTsub (hpar.symm ▸ hpT), hpar.symm ▸ hEp, ?_⟩
      rw [hpar, (hAgree _ hpT).2, hrkx]
      have := le_maxRankOn (rk := t.rank) hpT; omega
  · intro x hx
    have hxN : x ∈ next := (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
    have hrk : (expandOnce A root E T t).2.rank x = M := by
      dsimp only [expandOnce]; exact ite_eq_left hxN
    rw [hrk]; omega
  · intro x hx ⟨y, hyT, hxy⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hx, ⟨y, mem_filter.mpr ⟨hyT, hxy⟩⟩⟩)


/-- Computable BFS reachability loop extending `(T1, t1)` inside `A`. -/
def buildReachTree_loop (A : Finset (Fin r)) (root : Fin r) (E : Fin r → Fin r → Prop) [DecidableRel E] :
    ℕ → Finset (Fin r) → Tree r → Finset (Fin r) × Tree r
  | 0, T1, t1 => (T1, t1)
  | k + 1, T1, t1 =>
    let res := expandOnce A root E T1 t1
    if res.1.card = T1.card then (T1, t1)
    else buildReachTree_loop A root E k res.1 res.2

/-- Computable BFS reachability tree extension (`buildReachTree_fn`). -/
def buildReachTree_fn (A : Finset (Fin r)) (root : Fin r) (E : Fin r → Fin r → Prop) [DecidableRel E]
    (T0 : Finset (Fin r)) (t0 : Tree r) : Finset (Fin r) × Tree r :=
  buildReachTree_loop A root E A.card T0 t0

lemma buildReachTree_fn_spec (A : Finset (Fin r)) (root : Fin r) (E : Fin r → Fin r → Prop) [DecidableRel E]
    {T0 : Finset (Fin r)} {t0 : Tree r} (hT0A : T0 ⊆ A) (ht0 : Valid T0 root E t0) :
    let res := buildReachTree_fn A root E T0 t0
    T0 ⊆ res.1 ∧ res.1 ⊆ A ∧ Valid res.1 root E res.2 ∧
    (∀ x ∈ T0, res.2.parent x = t0.parent x ∧ res.2.rank x = t0.rank x) ∧
    (∀ x ∈ res.1 \ T0, maxRankOn T0 t0.rank < res.2.rank x) ∧
    (∀ x ∈ A \ res.1, ∀ y ∈ res.1, ¬ E x y) := by
  have h : ∀ k (T1 : Finset (Fin r)) (t1 : Tree r),
      T0 ⊆ T1 → T1 ⊆ A → Valid T1 root E t1 →
      (∀ x ∈ T0, t1.parent x = t0.parent x ∧ t1.rank x = t0.rank x) →
      (∀ x ∈ T1 \ T0, maxRankOn T0 t0.rank < t1.rank x) →
      A.card - T1.card ≤ k →
      let res := buildReachTree_loop A root E k T1 t1
      T0 ⊆ res.1 ∧ res.1 ⊆ A ∧ Valid res.1 root E res.2 ∧
      (∀ x ∈ T0, res.2.parent x = t0.parent x ∧ res.2.rank x = t0.rank x) ∧
      (∀ x ∈ res.1 \ T0, maxRankOn T0 t0.rank < res.2.rank x) ∧
      (∀ x ∈ A \ res.1, ∀ y ∈ res.1, ¬ E x y) := by
    intro k
    induction k with
    | zero =>
      intro T1 t1 h01 h1A ht1 hag hgt hle
      unfold buildReachTree_loop
      dsimp only
      have hcard : T1.card = A.card := le_antisymm (card_le_card h1A) (by omega)
      have heq : T1 = A := eq_of_subset_of_card_le h1A hcard.ge
      exact ⟨h01, h1A, ht1, hag, hgt, fun x hx => by rw [heq, sdiff_self] at hx; simp at hx⟩
    | succ k ih =>
      intro T1 t1 h01 h1A ht1 hag hgt hle
      obtain ⟨h12, h2A, ht2, hag2, hgt2, hmax2⟩ := expandOnce_spec A root E h1A ht1
      set T2 := (expandOnce A root E T1 t1).1
      set t2 := (expandOnce A root E T1 t1).2
      unfold buildReachTree_loop
      dsimp only
      by_cases hEq : T2.card = T1.card
      · rw [ite_eq_left hEq]
        have hT2eq : T2 = T1 := (eq_of_subset_of_card_le h12 hEq.le).symm
        refine ⟨h01, h1A, ht1, hag, hgt, fun x hx y hy hxy => ?_⟩
        have hx2 : x ∈ T2 := hmax2 x hx ⟨y, hy, hxy⟩
        rw [hT2eq] at hx2; exact (mem_sdiff.mp hx).2 hx2
      · rw [ite_eq_right hEq]
        have hlt : T1.card < T2.card := lt_of_le_of_ne (card_le_card h12) (Ne.symm hEq)
        have hMle : maxRankOn T0 t0.rank ≤ maxRankOn T1 t1.rank := by
          apply Finset.sup_le; intro x hx0
          rw [← (hag x hx0).2]; exact le_maxRankOn (h01 hx0)
        refine ih T2 t2 (Subset.trans h01 h12) h2A ht2
          (fun x hx0 => ⟨(hag2 x (h01 hx0)).1.trans (hag x hx0).1, (hag2 x (h01 hx0)).2.trans (hag x hx0).2⟩)
          (fun x hx => ?_) (by omega)
        by_cases hx1 : x ∈ T1
        · rw [(hag2 x hx1).2]; exact hgt x (mem_sdiff.mpr ⟨hx1, (mem_sdiff.mp hx).2⟩)
        · exact lt_of_le_of_lt hMle (hgt2 x (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hx1⟩))
  exact h A.card T0 t0 Subset.rfl hT0A ht0 (fun _ _ => ⟨rfl, rfl⟩)
    (fun x hx => by simp at hx) (Nat.sub_le _ _)

/-- **BFS reachability tree extension** (legacy wrapper). -/
theorem buildReachTree (A : Finset (Fin r)) (root : Fin r) (E : Fin r → Fin r → Prop) [DecidableRel E]
    {T0 : Finset (Fin r)} {t0 : Tree r} (hT0A : T0 ⊆ A) (ht0 : Valid T0 root E t0) :
    ∃ (T : Finset (Fin r)) (t : Tree r),
      T0 ⊆ T ∧ T ⊆ A ∧ Valid T root E t ∧
      (∀ x ∈ T0, t.parent x = t0.parent x ∧ t.rank x = t0.rank x) ∧
      (∀ x ∈ T \ T0, maxRankOn T0 t0.rank < t.rank x) ∧
      (∀ x ∈ A \ T, ∀ y ∈ T, ¬ E x y) :=
  let res := buildReachTree_fn A root E T0 t0
  ⟨res.1, res.2, buildReachTree_fn_spec A root E hT0A ht0⟩

/-- Computable maximum-rank element selector on a finite set `S : Finset (Fin r)`. -/
def maxRankElem (S : Finset (Fin r)) (rk : Fin r → ℕ) : Option (Fin r) :=
  (S.sort (· ≤ ·)).foldl (fun acc x =>
    match acc with
    | none => some x
    | some y => if rk y < rk x then some x else some y) none

lemma maxRankElem_spec {S : Finset (Fin r)} (rk : Fin r → ℕ) (hne : S.Nonempty) :
    ∃ x, maxRankElem S rk = some x ∧ x ∈ S ∧ ∀ y ∈ S, rk y ≤ rk x := by
  have hfold : ∀ (l : List (Fin r)) (init : Option (Fin r)),
      (∀ a, init = some a → a ∈ S) →
      (∀ a ∈ l, a ∈ S) →
      (init.isSome ∨ l ≠ []) →
      ∃ x, l.foldl (fun acc z =>
        match acc with
        | none => some z
        | some y => if rk y < rk z then some z else some y) init = some x ∧
        x ∈ S ∧
        (∀ a, init = some a → rk a ≤ rk x) ∧
        (∀ y ∈ l, rk y ≤ rk x) := by
    intro l
    induction l with
    | nil =>
      intro init hinit _ hne'
      cases init with
      | none => simp at hne'
      | some a =>
        exact ⟨a, rfl, hinit a rfl, fun _ h => by injection h with e; subst e; exact le_rfl, fun _ h => by cases h⟩
    | cons hd tl ih =>
      intro init hinit hl _
      have hhdS : hd ∈ S := hl hd List.mem_cons_self
      have htlS : ∀ a ∈ tl, a ∈ S := fun a ha => hl a (List.mem_cons_of_mem _ ha)
      simp only [List.foldl_cons]
      cases init with
      | none =>
        obtain ⟨x, hfx, hxS, h1, h2⟩ := ih (some hd) (fun _ h => by injection h with e; subst e; exact hhdS) htlS (Or.inl rfl)
        refine ⟨x, hfx, hxS, (fun _ h => by cases h), fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with hyhd | hytl
        · rw [hyhd]; exact h1 hd rfl
        · exact h2 y hytl
      | some a =>
        have haS : a ∈ S := hinit a rfl
        dsimp only
        by_cases hlt : rk a < rk hd
        · rw [ite_eq_left hlt]
          obtain ⟨x, hfx, hxS, h1, h2⟩ := ih (some hd) (fun _ h => by injection h with e; subst e; exact hhdS) htlS (Or.inl rfl)
          refine ⟨x, hfx, hxS, fun b hb => ?_, fun y hy => ?_⟩
          · injection hb with e; subst e; exact (Nat.le_of_lt hlt).trans (h1 hd rfl)
          · rcases List.mem_cons.mp hy with hyhd | hytl
            · rw [hyhd]; exact h1 hd rfl
            · exact h2 y hytl
        · rw [ite_eq_right hlt]
          obtain ⟨x, hfx, hxS, h1, h2⟩ := ih (some a) (fun _ h => by injection h with e; subst e; exact haS) htlS (Or.inl rfl)
          refine ⟨x, hfx, hxS, h1, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hytl
          · exact (Nat.not_lt.mp hlt).trans (h1 a rfl)
          · exact h2 y hytl
  have hneL : S.sort (· ≤ ·) ≠ [] := by
    obtain ⟨a, ha⟩ := hne
    intro hnil; have := (Finset.mem_sort (· ≤ ·)).mpr ha; rw [hnil] at this; simp at this
  obtain ⟨x, hfx, hxS, _, hall⟩ := hfold (S.sort (· ≤ ·)) none (fun _ h => by cases h)
    (fun a ha => (Finset.mem_sort (· ≤ ·)).mp ha) (Or.inr hneL)
  exact ⟨x, hfx, hxS, fun y hy => hall y ((Finset.mem_sort (· ≤ ·)).mpr hy)⟩

lemma valid_tree_subset_closed {A T : Finset (Fin r)} {root : Fin r} {E : Fin r → Fin r → Prop}
    {tAll : Tree r} (htAll : Valid A root E tAll) (hrootT : root ∈ T)
    (hclosed : ∀ x ∈ A \ T, ∀ y ∈ T, ¬ E x y) :
    A ⊆ T := by
  intro x hxA
  suffices h : ∀ m (z : Fin r), z ∈ A → tAll.rank z ≤ m → z ∈ T from h (tAll.rank x) x hxA le_rfl
  intro m
  induction m with
  | zero =>
    intro z hzA hrk
    by_cases hzR : z = root
    · exact hzR ▸ hrootT
    · have := (htAll.2 z (mem_erase.mpr ⟨hzR, hzA⟩)).2.2; omega
  | succ m ih =>
    intro z hzA hrk
    by_cases hzR : z = root
    · exact hzR ▸ hrootT
    · obtain ⟨hpA, hEz, hlt⟩ := htAll.2 z (mem_erase.mpr ⟨hzR, hzA⟩)
      have hpT : tAll.parent z ∈ T := ih (tAll.parent z) hpA (by omega)
      by_contra hzNotT
      exact hclosed z (mem_sdiff.mpr ⟨hzA, hzNotT⟩) (tAll.parent z) hpT hEz

lemma parent_in_reachNoZ {A T : Finset (Fin r)} {root Z : Fin r} {E : Fin r → Fin r → Prop}
    {tAll : Tree r} (htAll : Valid A root E tAll) (hZ : Z ∈ A.erase root) (hrootT : root ∈ T)
    (hclosed : ∀ x ∈ (A.erase Z) \ T, ∀ y ∈ T, ¬ E x y) :
    tAll.parent Z ∈ T := by
  suffices h : ∀ m (z : Fin r), z ∈ A → tAll.rank z < tAll.rank Z → tAll.rank z ≤ m → z ∈ T by
    have hp := htAll.2 Z hZ
    exact h (tAll.rank (tAll.parent Z)) (tAll.parent Z) hp.1 hp.2.2 le_rfl
  intro m
  induction m with
  | zero =>
    intro z hzA _ hrk
    by_cases hzR : z = root
    · exact hzR ▸ hrootT
    · have := (htAll.2 z (mem_erase.mpr ⟨hzR, hzA⟩)).2.2; omega
  | succ m ih =>
    intro z hzA hltZ hrk
    by_cases hzR : z = root
    · exact hzR ▸ hrootT
    · have hzNeZ : z ≠ Z := fun e => by rw [e] at hltZ; omega
      obtain ⟨hpA, hEz, hlt⟩ := htAll.2 z (mem_erase.mpr ⟨hzR, hzA⟩)
      have hpT : tAll.parent z ∈ T := ih (tAll.parent z) hpA (by omega) (by omega)
      by_contra hzNotT
      exact hclosed z (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzNeZ, hzA⟩, hzNotT⟩) (tAll.parent z) hpT hEz

lemma root_rank_lt {A : Finset (Fin r)} {root : Fin r} {E : Fin r → Fin r → Prop}
    {t : Tree r} (ht : Valid A root E t) :
    ∀ z ∈ A.erase root, t.rank root < t.rank z := by
  suffices h : ∀ m (z : Fin r), z ∈ A.erase root → t.rank z ≤ m → t.rank root < t.rank z by
    intro z hz; exact h (t.rank z) z hz le_rfl
  intro m
  induction m with
  | zero => intro z hz hrk; have := (ht.2 z hz).2.2; omega
  | succ m ih =>
    intro z hz hrk
    obtain ⟨hpA, _, hlt⟩ := ht.2 z hz
    by_cases hpR : t.parent z = root
    · rw [hpR] at hlt; exact hlt
    · have := ih (t.parent z) (mem_erase.mpr ⟨hpR, hpA⟩) (by omega); omega

/-- Strengthened readout of `LeafRouting.route`: the selected leaf's parent is `deepest`,
and `internal` shrinks monotonically (`internal u ⊆ internal t`). -/
lemma route_deepest_and_mono (A : Finset (Fin r)) (root : Fin r) (E : Fin r → Fin r → Prop) [DecidableRel E]
    (ha : 2 ≤ A.card) :
    ∀ (fuel : ℕ) (t : Tree r), Valid A root E t → (internal A root t).card < fuel →
      let res := route A root E fuel t
      res.1.parent res.2.1 = deepest A root res.1 ∧
      internal A root res.1 ⊆ internal A root t := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hf; omega
  | succ fuel ih =>
    intro t ht hf
    rw [LeafRouting.route]
    by_cases hn : (wanted A root E t).Nonempty
    · rw [ite_eq_left hn]
      exact ⟨(mem_filter.mp (DenseLift.picked hn root)).2.1, Subset.rfl⟩
    · rw [ite_eq_right hn]
      have hs := redirect_spec A root E ht ha hn
      obtain ⟨hdp, hsub⟩ := ih (redirect A root E t) hs.1 (by have := hs.2.2; omega)
      exact ⟨hdp, Subset.trans hsub (Subset.trans hs.2.1 (erase_subset _ _))⟩

lemma tree_preserved_one_helper {U U1 : Finset (Fin n)} {A : Finset (Fin r)} {S H : Fin r}
    {c c1 : Fin n → Fin r} {tH : Tree r}
    (htH : Valid A S (AccessTree.edge G U c) tH) (hHleaf : H ∉ internal A S tH)
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn U1 c1 k = colorClassOn U c k)
    (hMovKeep : movable G U c A H ⊆ colorClassOn U1 c1 H) :
    Valid A S (AccessTree.edge G U1 c1) tH := by
  refine ⟨htH.1, fun z hz => ?_⟩
  obtain ⟨hpA, hE, hlt⟩ := htH.2 z hz
  have hpNeH : tH.parent z ≠ H := fun e => hHleaf (mem_image.mpr ⟨z, hz, e⟩)
  have hpEq : colorClassOn U1 c1 (tH.parent z) = colorClassOn U c (tH.parent z) :=
    hOtherEq (tH.parent z) (mem_erase.mpr ⟨hpNeH, hpA⟩)
  refine ⟨hpA, ?_, hlt⟩
  apply (AccessTree.edge_iff G U1 c1 z (tH.parent z)).mpr
  obtain ⟨u, hne, huz, humiss⟩ := (AccessTree.edge_iff G U c z (tH.parent z)).mp hE
  refine ⟨u, hne, ?_, fun y hy => humiss y (hpEq ▸ hy)⟩
  by_cases hzH : z = H
  · subst z
    have huMov : u ∈ movable G U c A H := mem_filter.mpr ⟨huz, tH.parent H, hpA, hne.symm, humiss⟩
    exact hMovKeep huMov
  · rw [hOtherEq z (mem_erase.mpr ⟨hzH, (mem_erase.mp hz).2⟩)]; exact huz

/-! ### 3. Vacancy shift along a valid tree route (`shiftAlongTree`) -/


/-- Computable vacancy shift loop along a valid tree route `P → ... → S`. -/
def shiftAlongTree_loop (U : Finset (Fin n)) (S : Fin r) (t : Tree r) :
    ℕ → Fin r → (Fin n → Fin r) → (Fin n → Fin r) × Option (Fin n) × Tree r × Finset (Fin r)
  | 0, P, c => (c, none, t, {P, S})
  | m + 1, P, c =>
    let Q := t.parent P
    match CompUtil.findFinset (colorClassOn U c P) (fun w => ∀ u ∈ colorClassOn U c Q, ¬ G.Adj w u) with
    | none => (c, none, t, {P, S})
    | some wP =>
      if Q = S then
        let c' := Function.update c wP S
        let tRev : Tree r := ⟨fun _ => P, fun k => if k = P then 0 else 1⟩
        (c', some wP, tRev, {P, S})
      else
        let res := shiftAlongTree_loop U S t m Q c
        let c1 := res.1
        let wEnt := res.2.1
        let tRev1 := res.2.2.1
        let Route1 := res.2.2.2
        let c' := Function.update c1 wP Q
        let Route := insert P Route1
        let tRev : Tree r := ⟨fun z => if z = Q then P else tRev1.parent z,
          fun z => if z = P then 0 else tRev1.rank z + 1⟩
        (c', wEnt, tRev, Route)

/-- Computable vacancy shift along a valid tree route from `P ∈ A.erase S` to `S`. -/
def shiftAlongTree_fn (U : Finset (Fin n)) (S : Fin r) (t : Tree r) (P : Fin r) (c : Fin n → Fin r) :
    (Fin n → Fin r) × Option (Fin n) × Tree r × Finset (Fin r) :=
  shiftAlongTree_loop G U S t (t.rank P) P c

set_option maxHeartbeats 1800000 in
theorem shiftAlongTree_fn_spec {U : Finset (Fin n)} {A : Finset (Fin r)} {S : Fin r} {c : Fin n → Fin r}
    {t : Tree r} (hcolA : ∀ x ∈ U, c x ∈ A) (hprop : IsProperOn G U r c)
    (hshort : (colorClassOn U c S).card + 1 = s)
    (hfull : ∀ k ∈ A.erase S, (colorClassOn U c k).card = s)
    (ht : Valid A S (AccessTree.edge G U c) t) :
    ∀ {P : Fin r}, P ∈ A.erase S →
    let res := shiftAlongTree_fn G U S t P c
    let c' := res.1
    let tRev := res.2.2.1
    let Route := res.2.2.2
    ∃ wEnt : Fin n,
      res.2.1 = some wEnt ∧
      (∀ x ∈ U, c' x ∈ A) ∧ IsProperOn G U r c' ∧
      (colorClassOn U c' P).card + 1 = s ∧
      (∀ k ∈ A.erase P, (colorClassOn U c' k).card = s) ∧
      (∃ wOut ∈ colorClassOn U c P, colorClassOn U c' P = (colorClassOn U c P).erase wOut ∧
        (wOut = wEnt ∨ ∃ j ∈ Route \ {P, S}, wOut ∈ colorClassOn U c' j)) ∧
      wEnt ∈ colorClassOn U c' S ∧
      P ∈ Route ∧ S ∈ Route ∧ Route ⊆ A ∧
      (∀ z ∈ Route, t.rank z ≤ t.rank P) ∧
      (∀ z ∈ Route.erase P, z ∈ internal A S t) ∧
      (∀ z ∈ Route.erase S, t.parent z ∈ Route) ∧
      Valid Route P (AccessTree.edge G U c') tRev ∧
      S ∉ internal Route P tRev ∧
      (∀ z ∈ Route.erase P, ∃ w ∈ colorClassOn U c' z,
        (∀ u ∈ colorClassOn U c' (tRev.parent z), ¬ G.Adj w u) ∧
        (tRev.parent z = P → w ∈ colorClassOn U c P) ∧
        (z = S → w = wEnt)) ∧
      (∀ k ∈ A \ Route, colorClassOn U c' k = colorClassOn U c k) ∧
      (∀ k ∈ Route \ {P, S}, ∀ u ∈ colorClassOn U c k,
        (∃ j ∈ Route \ {P, S}, u ∈ colorClassOn U c' j) ∨ u = wEnt) := by
  have h : ∀ m {P : Fin r}, P ∈ A.erase S → t.rank P ≤ m →
      let res := shiftAlongTree_loop G U S t m P c
      let c' := res.1
      let tRev := res.2.2.1
      let Route := res.2.2.2
      ∃ wEnt : Fin n,
        res.2.1 = some wEnt ∧
        (∀ x ∈ U, c' x ∈ A) ∧ IsProperOn G U r c' ∧
        (colorClassOn U c' P).card + 1 = s ∧
        (∀ k ∈ A.erase P, (colorClassOn U c' k).card = s) ∧
        (∃ wOut ∈ colorClassOn U c P, colorClassOn U c' P = (colorClassOn U c P).erase wOut ∧
          (wOut = wEnt ∨ ∃ j ∈ Route \ {P, S}, wOut ∈ colorClassOn U c' j)) ∧
        wEnt ∈ colorClassOn U c' S ∧
        P ∈ Route ∧ S ∈ Route ∧ Route ⊆ A ∧
        (∀ z ∈ Route, t.rank z ≤ t.rank P) ∧
        (∀ z ∈ Route.erase P, z ∈ internal A S t) ∧
        (∀ z ∈ Route.erase S, t.parent z ∈ Route) ∧
        Valid Route P (AccessTree.edge G U c') tRev ∧
        S ∉ internal Route P tRev ∧
        (∀ z ∈ Route.erase P, ∃ w ∈ colorClassOn U c' z,
          (∀ u ∈ colorClassOn U c' (tRev.parent z), ¬ G.Adj w u) ∧
          (tRev.parent z = P → w ∈ colorClassOn U c P) ∧
          (z = S → w = wEnt)) ∧
        (∀ k ∈ A \ Route, colorClassOn U c' k = colorClassOn U c k) ∧
        (∀ k ∈ Route \ {P, S}, ∀ u ∈ colorClassOn U c k,
          (∃ j ∈ Route \ {P, S}, u ∈ colorClassOn U c' j) ∨ u = wEnt) := by
    intro m
    induction m with
    | zero =>
      intro P hP hrk
      have := (ht.2 P hP).2.2; omega
    | succ m ih =>
      intro P hP hrk
      obtain ⟨hPneS, hPA⟩ := mem_erase.mp hP
      obtain ⟨hQA, hPQedge, hQlt⟩ := ht.2 P hP
      set Q := t.parent P
      have hQint : Q ∈ internal A S t := mem_image.mpr ⟨P, hP, rfl⟩
      unfold shiftAlongTree_loop
      dsimp only
      cases hwPf : CompUtil.findFinset (colorClassOn U c P) (fun w => ∀ u ∈ colorClassOn U c Q, ¬ G.Adj w u) with
      | none =>
        exfalso
        obtain ⟨w0, _, hw0P, hw0miss⟩ := (AccessTree.edge_iff G U c P Q).mp hPQedge
        exact CompUtil.findFinset_none hwPf w0 hw0P hw0miss
      | some wP =>
        dsimp only
        obtain ⟨hwPP, hwPmiss⟩ := CompUtil.findFinset_some hwPf
        have hwPU : wP ∈ U := (mem_filter.mp hwPP).1
        by_cases hQS : Q = S
        · rw [ite_eq_left hQS]; dsimp only
          set c' : Fin n → Fin r := Function.update c wP S
          have hc'A : ∀ x ∈ U, c' x ∈ A := fun x hx => by
            by_cases hxw : x = wP
            · subst x; simp [c', ht.1]
            · simp [c', Function.update_of_ne hxw, hcolA x hx]
          have hc'prop : IsProperOn G U r c' := by
            intro x hx y hy hxy
            by_cases hxw : x = wP
            · subst x; have hyw : y ≠ wP := (G.ne_of_adj hxy).symm
              simp only [c', Function.update_self, Function.update_of_ne hyw]
              exact fun e => hwPmiss y (hQS ▸ mem_filter.mpr ⟨hy, e.symm⟩) hxy
            · by_cases hyw : y = wP
              · subst y; simp only [c', Function.update_of_ne hxw, Function.update_self]
                exact fun e => hwPmiss x (hQS ▸ mem_filter.mpr ⟨hx, e⟩) hxy.symm
              · simp only [c', Function.update_of_ne hxw, Function.update_of_ne hyw]; exact hprop x hx y hy hxy
          have hc'P : colorClassOn U c' P = (colorClassOn U c P).erase wP := by
            ext z; simp only [colorClassOn, mem_filter, mem_erase, c']
            by_cases hzw : z = wP
            · subst z; simp [hPneS.symm]
            · rw [Function.update_of_ne hzw]; simp [hzw]
          have hc'S : colorClassOn U c' S = insert wP (colorClassOn U c S) := by
            ext z; simp only [colorClassOn, mem_filter, mem_insert, c']
            by_cases hzw : z = wP
            · subst z; simp [hwPU]
            · rw [Function.update_of_ne hzw]; simp [hzw]
          have hc'other : ∀ k, k ≠ P → k ≠ S → colorClassOn U c' k = colorClassOn U c k := fun k hkP hkS => by
            ext z; simp only [colorClassOn, mem_filter, c']
            by_cases hzw : z = wP
            · subst z; simp [hkS.symm, (mem_filter.mp hwPP).2, hkP.symm]
            · rw [Function.update_of_ne hzw]
          have hwPnotS : wP ∉ colorClassOn U c S := fun h => hPneS ((mem_filter.mp hwPP).2.symm.trans (mem_filter.mp h).2)
          have hwPmissP' : ∀ u ∈ colorClassOn U c' P, ¬ G.Adj wP u := fun u hu hwu => by
            rw [hc'P] at hu
            exact hprop wP hwPU u (mem_filter.mp (mem_of_mem_erase hu)).1 hwu
              ((mem_filter.mp hwPP).2.trans (mem_filter.mp (mem_of_mem_erase hu)).2.symm)
          let tRev : Tree r := ⟨fun _ => P, fun k => if k = P then 0 else 1⟩
          refine ⟨wP, rfl, hc'A, hc'prop, ?_, ?_, ⟨wP, hwPP, hc'P, Or.inl rfl⟩,
            hc'S ▸ mem_insert_self wP _,
            mem_insert_self P _, mem_insert_of_mem (mem_singleton_self S),
            insert_subset hPA (singleton_subset_iff.mpr ht.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hc'P, card_erase_of_mem hwPP]; have h1 := hfull P hP
            have hpos : 1 ≤ (colorClassOn U c P).card := card_pos.mpr ⟨wP, hwPP⟩; omega
          · intro k hk
            obtain ⟨hkP, hkA⟩ := mem_erase.mp hk
            by_cases hkS : k = S
            · subst k; rw [hc'S, card_insert_of_notMem hwPnotS]; omega
            · rw [hc'other k hkP hkS]; exact hfull k (mem_erase.mpr ⟨hkS, hkA⟩)
          · intro z hz; rcases mem_insert.mp hz with rfl | hzS
            · exact le_rfl
            · rw [mem_singleton.mp hzS, ← hQS]; omega
          · intro z hz; obtain ⟨hzP, hzPS⟩ := mem_erase.mp hz
            have hzS : z = S := mem_singleton.mp ((mem_insert.mp hzPS).resolve_left hzP)
            subst z; exact hQS ▸ hQint
          · intro z hz; obtain ⟨hzS, hzPS⟩ := mem_erase.mp hz
            have hzP : z = P := (mem_insert.mp hzPS).resolve_right (fun h => hzS (mem_singleton.mp h))
            subst z; change Q ∈ ({P, S} : Finset (Fin r)); rw [hQS]; exact mem_insert_of_mem (mem_singleton_self S)
          · refine ⟨mem_insert_self P _, fun z hz => ?_⟩
            obtain ⟨hzP, hzPS⟩ := mem_erase.mp hz
            have hzS : z = S := mem_singleton.mp ((mem_insert.mp hzPS).resolve_left hzP)
            subst z
            refine ⟨mem_insert_self P _, (AccessTree.edge_iff G U c' S P).mpr ⟨wP, hPneS.symm, hc'S ▸ mem_insert_self wP _, hwPmissP'⟩, ?_⟩
            simp [hPneS.symm]
          · intro h; obtain ⟨z, _, hz⟩ := mem_image.mp h; exact hPneS hz
          · intro z hz
            obtain ⟨hzP, hzPS⟩ := mem_erase.mp hz
            have hzS : z = S := mem_singleton.mp ((mem_insert.mp hzPS).resolve_left hzP)
            subst z
            exact ⟨wP, hc'S ▸ mem_insert_self wP _, hwPmissP', fun _ => hwPP, fun _ => rfl⟩
          · intro k hk; obtain ⟨_, hkNot⟩ := mem_sdiff.mp hk
            exact hc'other k (fun e => hkNot (by rw [e]; exact mem_insert_self P _))
              (fun e => hkNot (by rw [e]; exact mem_insert_of_mem (mem_singleton_self S)))
          · intro k hk; rw [sdiff_self] at hk; simp at hk
        · rw [ite_eq_right hQS]; dsimp only
          have hQer : Q ∈ A.erase S := mem_erase.mpr ⟨hQS, hQA⟩
          obtain ⟨wEnt, hwEntEq, hc1A, hc1prop, hc1Qshort, hc1full,
            ⟨wOut1, hwOut1Q, hc1Qeq, hwOut1Loc⟩, hwEntS1, hQR1, hSR1, hR1A, hR1rk, hR1int, hR1par,
            htRev1, hSnotInt1, hWit1, hOff1, hMid1⟩ := ih hQer (by omega)
          set res1 := shiftAlongTree_loop G U S t m Q c
          set c1 := res1.1
          set tRev1 := res1.2.2.1
          set Route1 := res1.2.2.2
          have hPnotR1 : P ∉ Route1 := fun h => by have := hR1rk P h; omega
          have hc1Peq : colorClassOn U c1 P = colorClassOn U c P :=
            hOff1 P (mem_sdiff.mpr ⟨hPA, hPnotR1⟩)
          have hwPP1 : wP ∈ colorClassOn U c1 P := hc1Peq ▸ hwPP
          have hPQne : P ≠ Q := fun e => hPnotR1 (e ▸ hQR1)
          let c' : Fin n → Fin r := Function.update c1 wP Q
          have hc'A : ∀ x ∈ U, c' x ∈ A := fun x hx => by
            by_cases hxw : x = wP
            · subst x; simp [c', hQA]
            · simp [c', Function.update_of_ne hxw, hc1A x hx]
          have hc'prop : IsProperOn G U r c' := by
            intro x hx y hy hxy
            by_cases hxw : x = wP
            · subst x; have hyw : y ≠ wP := (G.ne_of_adj hxy).symm
              simp only [c', Function.update_self, Function.update_of_ne hyw]
              intro e
              have hyQ1 : y ∈ colorClassOn U c1 Q := mem_filter.mpr ⟨hy, e.symm⟩
              rw [hc1Qeq] at hyQ1
              exact hwPmiss y (mem_of_mem_erase hyQ1) hxy
            · by_cases hyw : y = wP
              · subst y; simp only [c', Function.update_of_ne hxw, Function.update_self]
                intro e
                have hxQ1 : x ∈ colorClassOn U c1 Q := mem_filter.mpr ⟨hx, e⟩
                rw [hc1Qeq] at hxQ1
                exact hwPmiss x (mem_of_mem_erase hxQ1) hxy.symm
              · simp only [c', Function.update_of_ne hxw, Function.update_of_ne hyw]; exact hc1prop x hx y hy hxy
          have hc'P : colorClassOn U c' P = (colorClassOn U c P).erase wP := by
            rw [← hc1Peq]; ext z; simp only [colorClassOn, mem_filter, mem_erase, c']
            by_cases hzw : z = wP
            · subst z; simp [hPQne.symm]
            · rw [Function.update_of_ne hzw]; simp [hzw]
          have hc'Q : colorClassOn U c' Q = insert wP (colorClassOn U c1 Q) := by
            ext z; simp only [colorClassOn, mem_filter, mem_insert, c']
            by_cases hzw : z = wP
            · subst z; simp [hwPU]
            · rw [Function.update_of_ne hzw]; simp [hzw]
          have hc'other : ∀ k, k ≠ P → k ≠ Q → colorClassOn U c' k = colorClassOn U c1 k := fun k hkP hkQ => by
            ext z; simp only [colorClassOn, mem_filter, c']
            by_cases hzw : z = wP
            · subst z; simp [hkQ.symm, (mem_filter.mp hwPP1).2, hkP.symm]
            · rw [Function.update_of_ne hzw]
          have hwPnotQ1 : wP ∉ colorClassOn U c1 Q := fun h => hPQne ((mem_filter.mp hwPP1).2.symm.trans (mem_filter.mp h).2)
          have hwPmissP' : ∀ u ∈ colorClassOn U c' P, ¬ G.Adj wP u := fun u hu hwu => by
            rw [hc'P] at hu
            exact hprop wP hwPU u (mem_filter.mp (mem_of_mem_erase hu)).1 hwu
              ((mem_filter.mp hwPP).2.trans (mem_filter.mp (mem_of_mem_erase hu)).2.symm)
          set Route := insert P Route1
          set tRev : Tree r := ⟨fun z => if z = Q then P else tRev1.parent z,
            fun z => if z = P then 0 else tRev1.rank z + 1⟩
          have hQmid : Q ∈ Route \ {P, S} := mem_sdiff.mpr ⟨mem_insert_of_mem hQR1, by
            simp only [mem_insert, mem_singleton]; push Not; exact ⟨hPQne.symm, hQS⟩⟩
          have hWit : ∀ z ∈ Route.erase P, ∃ w ∈ colorClassOn U c' z,
              (∀ u ∈ colorClassOn U c' (tRev.parent z), ¬ G.Adj w u) ∧
              (tRev.parent z = P → w ∈ colorClassOn U c P) ∧
              (z = S → w = wEnt) := fun z hz => by
            have hzR1 : z ∈ Route1 := (mem_insert.mp (mem_erase.mp hz).2).resolve_left (mem_erase.mp hz).1
            by_cases hzQ : z = Q
            · subst z
              refine ⟨wP, hc'Q ▸ mem_insert_self wP _, ?_, fun _ => hwPP, fun e => (hQS e).elim⟩
              simp only [tRev]; exact hwPmissP'
            · obtain ⟨w, hwz1, hwmiss1, hwQ1, hwS1⟩ := hWit1 z (mem_erase.mpr ⟨hzQ, hzR1⟩)
              have hparEq : tRev.parent z = tRev1.parent z := by simp [tRev, hzQ]
              have hparNeP : tRev1.parent z ≠ P := fun e => hPnotR1 (e ▸ (htRev1.2 z (mem_erase.mpr ⟨hzQ, hzR1⟩)).1)
              refine ⟨w, (hc'other z (mem_erase.mp hz).1 hzQ).symm ▸ hwz1, ?_, fun e => (hparNeP (hparEq ▸ e)).elim, hwS1⟩
              rw [hparEq]
              by_cases hpQ : tRev1.parent z = Q
              · rw [hpQ, hc'Q]; intro u hu hwu
                rcases mem_insert.mp hu with rfl | huQ1
                · exact hwPmiss w (hwQ1 hpQ) hwu.symm
                · exact hwmiss1 u (hpQ.symm ▸ huQ1) hwu
              · rw [hc'other _ hparNeP hpQ]; exact hwmiss1
          have hValidRev : Valid Route P (AccessTree.edge G U c') tRev := by
            refine ⟨mem_insert_self P _, fun z hz => ?_⟩
            have hzR1 : z ∈ Route1 := (mem_insert.mp (mem_erase.mp hz).2).resolve_left (mem_erase.mp hz).1
            obtain ⟨w, hwz, hwmiss, _, _⟩ := hWit z hz
            by_cases hzQ : z = Q
            · subst z
              refine ⟨by simp [tRev, Route], ?_, ?_⟩
              · simp only [tRev] at hwmiss ⊢
                exact (AccessTree.edge_iff G U c' Q P).mpr ⟨w, hPQne.symm, hwz, hwmiss⟩
              · simp [tRev, hPQne.symm]
            · obtain ⟨hpR1, _, hplt⟩ := htRev1.2 z (mem_erase.mpr ⟨hzQ, hzR1⟩)
              have hpNeP : tRev1.parent z ≠ P := fun e => hPnotR1 (e ▸ hpR1)
              have hparNez : z ≠ tRev1.parent z := fun e => by rw [← e] at hplt; omega
              refine ⟨by simp only [tRev, ite_eq_right hzQ]; exact mem_insert_of_mem hpR1, ?_, ?_⟩
              · simp only [tRev, ite_eq_right hzQ] at hwmiss ⊢
                exact (AccessTree.edge_iff G U c' z (tRev1.parent z)).mpr ⟨w, hparNez, hwz, hwmiss⟩
              · simp only [tRev, ite_eq_right hzQ, ite_eq_right hpNeP, ite_eq_right (mem_erase.mp hz).1]; omega
          have hwEntS' : wEnt ∈ colorClassOn U c' S := (hc'other S hPneS.symm (Ne.symm hQS)).symm ▸ hwEntS1
          refine ⟨wEnt, hwEntEq, hc'A, hc'prop, ?_, ?_, ⟨wP, hwPP, hc'P, Or.inr ⟨Q, hQmid, hc'Q ▸ mem_insert_self wP _⟩⟩,
            hwEntS', mem_insert_self P _, mem_insert_of_mem hSR1, insert_subset hPA hR1A,
            ?_, ?_, ?_, hValidRev, ?_, hWit, ?_, ?_⟩
          · rw [hc'P, card_erase_of_mem hwPP]; have h1 := hfull P hP
            have hpos : 1 ≤ (colorClassOn U c P).card := card_pos.mpr ⟨wP, hwPP⟩; omega
          · intro k hk
            obtain ⟨hkP, hkA⟩ := mem_erase.mp hk
            by_cases hkQ : k = Q
            · subst k; rw [hc'Q, card_insert_of_notMem hwPnotQ1]; omega
            · rw [hc'other k hkP hkQ]; exact hc1full k (mem_erase.mpr ⟨hkQ, hkA⟩)
          · intro z hz; rcases mem_insert.mp hz with rfl | hz1
            · exact le_rfl
            · have := hR1rk z hz1; omega
          · intro z hz
            have hzR1 : z ∈ Route1 := (mem_insert.mp (mem_erase.mp hz).2).resolve_left (mem_erase.mp hz).1
            by_cases hzQ : z = Q
            · exact hzQ ▸ hQint
            · exact hR1int z (mem_erase.mpr ⟨hzQ, hzR1⟩)
          · intro z hz
            obtain ⟨hzS, hzR⟩ := mem_erase.mp hz
            rcases mem_insert.mp hzR with rfl | hzR1
            · exact mem_insert_of_mem hQR1
            · exact mem_insert_of_mem (hR1par z (mem_erase.mpr ⟨hzS, hzR1⟩))
          · intro hSInt; obtain ⟨z, hz, hzp⟩ := mem_image.mp hSInt
            have hzR1 : z ∈ Route1 := (mem_insert.mp (mem_erase.mp hz).2).resolve_left (mem_erase.mp hz).1
            by_cases hzQ : z = Q
            · simp only [tRev, ite_eq_left hzQ] at hzp; exact hPneS hzp
            · simp only [tRev, ite_eq_right hzQ] at hzp
              exact hSnotInt1 (mem_image.mpr ⟨z, mem_erase.mpr ⟨hzQ, hzR1⟩, hzp⟩)
          · intro k hk
            obtain ⟨hkA, hkNotR⟩ := mem_sdiff.mp hk
            have hkP : k ≠ P := fun e => hkNotR (e ▸ mem_insert_self P _)
            have hkQ : k ≠ Q := fun e => hkNotR (e ▸ mem_insert_of_mem hQR1)
            have hkNotR1 : k ∉ Route1 := fun h => hkNotR (mem_insert_of_mem h)
            rw [hc'other k hkP hkQ]; exact hOff1 k (mem_sdiff.mpr ⟨hkA, hkNotR1⟩)
          · intro k hk u hu
            obtain ⟨hkR, hkNotPS⟩ := mem_sdiff.mp hk
            have hkP : k ≠ P := fun e => hkNotPS (by rw [e]; exact mem_insert_self P _)
            have hkS : k ≠ S := fun e => hkNotPS (by rw [e]; exact mem_insert_of_mem (mem_singleton_self S))
            have hkR1 : k ∈ Route1 := (mem_insert.mp hkR).resolve_left hkP
            by_cases hkQ : k = Q
            · subst k
              by_cases huOut : u = wOut1
              · subst u
                rcases hwOut1Loc with rfl | ⟨j, hj, hjIn⟩
                · exact Or.inr rfl
                · left
                  obtain ⟨hjR1, hjNotQS⟩ := mem_sdiff.mp hj
                  have hjQ : j ≠ Q := fun e => hjNotQS (by rw [e]; exact mem_insert_self Q _)
                  have hjS : j ≠ S := fun e => hjNotQS (by rw [e]; exact mem_insert_of_mem (mem_singleton_self S))
                  have hjP : j ≠ P := fun e => hPnotR1 (e ▸ hjR1)
                  refine ⟨j, mem_sdiff.mpr ⟨mem_insert_of_mem hjR1, by simp [hjP, hjS]⟩,
                    (hc'other j hjP hjQ).symm ▸ hjIn⟩
              · left
                refine ⟨Q, hQmid, hc'Q ▸ mem_insert_of_mem (hc1Qeq.symm ▸ mem_erase.mpr ⟨huOut, hu⟩)⟩
            · have hkMid1 : k ∈ Route1 \ {Q, S} := mem_sdiff.mpr ⟨hkR1, by simp [hkQ, hkS]⟩
              rcases hMid1 k hkMid1 u hu with ⟨j, hj, hjIn⟩ | rfl
              · left
                obtain ⟨hjR1, hjNotQS⟩ := mem_sdiff.mp hj
                have hjQ : j ≠ Q := fun e => hjNotQS (by rw [e]; exact mem_insert_self Q _)
                have hjS : j ≠ S := fun e => hjNotQS (by rw [e]; exact mem_insert_of_mem (mem_singleton_self S))
                have hjP : j ≠ P := fun e => hPnotR1 (e ▸ hjR1)
                exact ⟨j, mem_sdiff.mpr ⟨mem_insert_of_mem hjR1, by simp [hjP, hjS]⟩,
                  (hc'other j hjP hjQ).symm ▸ hjIn⟩
              · exact Or.inr rfl
  intro P hP; exact h (t.rank P) hP le_rfl

/-- **Vacancy shift along a valid tree route** (legacy wrapper). -/
theorem shiftAlongTree {U : Finset (Fin n)} {A : Finset (Fin r)} {S : Fin r} {c : Fin n → Fin r}
    {t : Tree r} (hcolA : ∀ x ∈ U, c x ∈ A) (hprop : IsProperOn G U r c)
    (hshort : (colorClassOn U c S).card + 1 = s)
    (hfull : ∀ k ∈ A.erase S, (colorClassOn U c k).card = s)
    (ht : Valid A S (AccessTree.edge G U c) t) :
    ∀ {P : Fin r}, P ∈ A.erase S →
    ∃ (c' : Fin n → Fin r) (wEnt : Fin n) (tRev : Tree r) (Route : Finset (Fin r)),
      (∀ x ∈ U, c' x ∈ A) ∧ IsProperOn G U r c' ∧
      (colorClassOn U c' P).card + 1 = s ∧
      (∀ k ∈ A.erase P, (colorClassOn U c' k).card = s) ∧
      (∃ wOut ∈ colorClassOn U c P, colorClassOn U c' P = (colorClassOn U c P).erase wOut ∧
        (wOut = wEnt ∨ ∃ j ∈ Route \ {P, S}, wOut ∈ colorClassOn U c' j)) ∧
      wEnt ∈ colorClassOn U c' S ∧
      P ∈ Route ∧ S ∈ Route ∧ Route ⊆ A ∧
      (∀ z ∈ Route, t.rank z ≤ t.rank P) ∧
      (∀ z ∈ Route.erase P, z ∈ internal A S t) ∧
      (∀ z ∈ Route.erase S, t.parent z ∈ Route) ∧
      Valid Route P (AccessTree.edge G U c') tRev ∧
      S ∉ internal Route P tRev ∧
      (∀ z ∈ Route.erase P, ∃ w ∈ colorClassOn U c' z,
        (∀ u ∈ colorClassOn U c' (tRev.parent z), ¬ G.Adj w u) ∧
        (tRev.parent z = P → w ∈ colorClassOn U c P) ∧
        (z = S → w = wEnt)) ∧
      (∀ k ∈ A \ Route, colorClassOn U c' k = colorClassOn U c k) ∧
      (∀ k ∈ Route \ {P, S}, ∀ u ∈ colorClassOn U c k,
        (∃ j ∈ Route \ {P, S}, u ∈ colorClassOn U c' j) ∨ u = wEnt) := by
  intro P hP
  obtain ⟨wEnt, _, hrest⟩ := shiftAlongTree_fn_spec G hcolA hprop hshort hfull ht hP
  exact ⟨(shiftAlongTree_fn G U S t P c).1, wEnt, (shiftAlongTree_fn G U S t P c).2.2.1,
    (shiftAlongTree_fn G U S t P c).2.2.2, hrest⟩

/-! ### 4. Persistent helper environment (`HelperEnv`) & one-helper maintenance -/

/-- Structural mode certifying terminality across one-helper changes. -/
inductive HelperMode (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V D : Finset (Fin n))
    (A : Finset (Fin r)) (b : ℕ) (S X : Fin r) (Hs : Finset (Fin r)) (c : Fin n → Fin r) : Prop where
  | direct (t : Tree r) :
      Valid A S (AccessTree.edge G (V \ D) c) t →
      (∀ Z ∈ insert X Hs, Z ∉ internal A S t) →
      HelperMode G V D A b S X Hs c
  | group (tO : Tree r) (P Lstar oP oL : Fin r) :
      Hs.card = b →
      P ∈ insert X Hs → Lstar ∈ insert X Hs → P ≠ Lstar →
      oP ∈ A \ insert X Hs → oL ∈ A \ insert X Hs →
      Valid (A \ insert X Hs) S (AccessTree.edge G (V \ D) c) tO →
      AccessTree.edge G (V \ D) c P oP →
      AccessTree.edge G (V \ D) c Lstar oL →
      HelperMode G V D A b S X Hs c

/-- **Persistent helper environment** (`eq:helpers` + full group terminality + closure under one-helper updates). -/
structure HelperEnv (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (V : Finset (Fin n)) (A : Finset (Fin r)) (b s : ℕ) : Type where
  S : Fin r
  c : Fin n → Fin r
  D : Finset (Fin n)
  X : Fin r
  Hs : Finset (Fin r)
  omitW : Fin r → Option (Fin n)
  Osets : Finset (Finset (Fin n))
  st : PhaseState G V A S b s c D
  hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b)
  hX : X ∈ A.erase S
  hHs : Hs ⊆ A.erase S
  hXnotHs : X ∉ Hs
  hHge : b ≤ Hs.card
  /-- Any designated omitted witness `omitW H = some w` misses a FIXED class outside `insert X Hs`! -/
  hOmitFixed : ∀ H ∈ Hs, ∀ w, omitW H = some w →
    w ∈ colorClassOn (V \ D) c H ∧ ∃ k ∈ A \ insert X Hs, ∀ u ∈ colorClassOn (V \ D) c k, ¬ G.Adj w u
  hOsetsCard : Osets.card = A.card - Hs.card - 2
  hOsetsDisj : Set.PairwiseDisjoint (Osets : Set (Finset (Fin n))) id
  hOsetsSub : ∀ T ∈ Osets, ∀ u ∈ T,
    u ∈ V \ D ∧ (c u ∉ insert X Hs ∨ ∃ H ∈ Hs, omitW H = some u)
  hOsetsHit : ∀ x ∈ colorClassOn (V \ D) c X, ∀ T ∈ Osets, ∃ y ∈ T, G.Adj x y
  mode : HelperMode G V D A b S X Hs c
  hAllTerm : ∀ Z ∈ insert X Hs, ∃ tZ : Tree r,
    Valid A S (AccessTree.edge G (V \ D) c) tZ ∧ Z ∉ internal A S tZ

lemma HelperEnv.omit_movable {V : Finset (Fin n)} {A : Finset (Fin r)}
    (env : HelperEnv G V A b s) {H : Fin r} (hH : H ∈ env.Hs) {w : Fin n}
    (hom : env.omitW H = some w) : w ∈ movable G (V \ env.D) env.c A H := by
  obtain ⟨hwH, k, hkOut, hwmiss⟩ := env.hOmitFixed H hH w hom
  exact mem_filter.mpr ⟨hwH, k, (mem_sdiff.mp hkOut).1,
    fun e => (mem_sdiff.mp hkOut).2 (e ▸ mem_insert_of_mem hH), hwmiss⟩

/-- **Eq. (9.3) (`eq:helpers`)**: both degree bounds follow directly from `HelperEnv`! -/
theorem HelperEnv.degree_bounds {V : Finset (Fin n)} {A : Finset (Fin r)}
    (env : HelperEnv G V A b s) (hd : ∀ x ∈ V, degIn G V x ≤ r) :
    let U := V \ env.D
    (∀ x ∈ colorClassOn U env.c env.X,
      degIn G env.D x + ∑ H ∈ env.Hs, degIn G (usableClass U env.c env.omitW H) x ≤ b + env.Hs.card + 2) ∧
    (∀ x ∈ colorClassOn U env.c env.X \ movable G U env.c A env.X,
      degIn G env.D x + ∑ H ∈ env.Hs, degIn G (colorClassOn U env.c H) x ≤ b + env.Hs.card + 1) := by
  set U := V \ env.D
  have hXHsSub : insert env.X env.Hs ⊆ A := insert_subset (mem_of_mem_erase env.hX)
    (Subset.trans env.hHs (erase_subset _ _))
  have hHsLeA : env.Hs.card + 2 ≤ A.card := by
    have h1 := card_le_card (insert_subset env.hX env.hHs)
    rw [card_insert_of_notMem env.hXnotHs, card_erase_of_mem env.st.hSA] at h1
    have hpos : 1 ≤ A.card := card_pos.mpr ⟨env.S, env.st.hSA⟩; omega
  constructor
  · intro x hxX
    have hxV : x ∈ V := sdiff_subset (mem_filter.mp hxX).1
    have hdv := hd x hxV
    set UH := env.Hs.biUnion (fun H => usableClass U env.c env.omitW H)
    set UO := env.Osets.biUnion id
    have hUHsub : UH ⊆ U := biUnion_subset.mpr fun H _ => Subset.trans (usableClass_subset U env.c env.omitW H) (filter_subset _ _)
    have hUOsub : UO ⊆ U := biUnion_subset.mpr fun T hT u hu => (env.hOsetsSub T hT u hu).1
    have hDisjUHO : Disjoint UH UO := by
      refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
      obtain ⟨H, hH, huH⟩ := mem_biUnion.mp hu1
      obtain ⟨T, hT, huT⟩ := mem_biUnion.mp hu2
      have hcu : env.c u = H := (mem_filter.mp (usableClass_subset U env.c env.omitW H huH)).2
      rcases (env.hOsetsSub T hT u huT).2 with hnot | ⟨H', hH', hom⟩
      · exact hnot (hcu ▸ mem_insert_of_mem hH)
      · have hHH' : H = H' := hcu.symm.trans (mem_filter.mp (env.hOmitFixed H' hH' u hom).1).2
        subst H'
        unfold usableClass at huH; rw [hom] at huH; exact (mem_erase.mp huH).1 rfl
    have hDegSumH : ∑ H ∈ env.Hs, degIn G (usableClass U env.c env.omitW H) x = degIn G UH x := by
      unfold degIn nbrsIn
      have heq : UH.filter (G.Adj x) = env.Hs.biUnion (fun H => (usableClass U env.c env.omitW H).filter (G.Adj x)) := by
        ext u; simp only [UH, mem_filter, mem_biUnion]
        exact ⟨fun ⟨⟨H, hH, hu⟩, hadj⟩ => ⟨H, hH, hu, hadj⟩, fun ⟨H, hH, hu, hadj⟩ => ⟨⟨H, hH, hu⟩, hadj⟩⟩
      rw [heq, card_biUnion]
      intro H1 _ H2 _ hne
      refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
      have h1 := (mem_filter.mp (usableClass_subset U env.c env.omitW H1 (mem_filter.mp hu1).1)).2
      have h2 := (mem_filter.mp (usableClass_subset U env.c env.omitW H2 (mem_filter.mp hu2).1)).2
      exact hne (h1.symm.trans h2)
    have hDegO : env.Osets.card ≤ degIn G UO x := by
      calc env.Osets.card = ∑ _T ∈ env.Osets, 1 := by simp
        _ ≤ ∑ T ∈ env.Osets, degIn G T x := sum_le_sum fun T hT => by
            obtain ⟨y, hyT, hxy⟩ := env.hOsetsHit x hxX T hT
            exact card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hyT, hxy⟩⟩
        _ = degIn G UO x := by
            unfold degIn nbrsIn
            have heq : UO.filter (G.Adj x) = env.Osets.biUnion (fun T => T.filter (G.Adj x)) := by
              ext u; simp only [UO, mem_filter, mem_biUnion, id_eq]
              exact ⟨fun ⟨⟨T, hT, hu⟩, hadj⟩ => ⟨T, hT, hu, hadj⟩, fun ⟨T, hT, hu, hadj⟩ => ⟨⟨T, hT, hu⟩, hadj⟩⟩
            rw [heq, card_biUnion]
            intro T1 hT1 T2 hT2 hne
            exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (env.hOsetsDisj hT1 hT2 hne)
    have hDisjAll : degIn G UH x + degIn G UO x ≤ degIn G U x := by
      unfold degIn nbrsIn
      rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hDisjUHO)]
      exact card_le_card (union_subset (filter_subset_filter _ hUHsub) (filter_subset_filter _ hUOsub))
    have hVsp : degIn G U x + degIn G env.D x = degIn G V x := degIn_sdiff G env.st.sub x
    have hAb := env.st.hAb
    have hOc := env.hOsetsCard
    omega
  · intro x hx
    obtain ⟨hxX, hxImmov⟩ := mem_sdiff.mp hx
    have hxV : x ∈ V := sdiff_subset (mem_filter.mp hxX).1
    have hdv := hd x hxV
    have hfib : degIn G U x = ∑ k ∈ A, degIn G (colorClassOn U env.c k) x := by
      unfold degIn
      have heq : nbrsIn G U x = (nbrsIn G U x).filter (fun w => env.c w ∈ A) := by
        ext w; simp only [mem_filter, mem_nbrsIn]
        exact ⟨fun h => ⟨h, env.st.colA w h.1⟩, fun h => h.1⟩
      rw [heq, ← sum_card_fiberwise_eq_card_filter (nbrsIn G U x) A env.c]
      refine sum_congr rfl fun k _ => ?_
      congr 1; ext w; simp [colorClassOn, mem_nbrsIn]; tauto
    set Rest := A \ insert env.X env.Hs
    have hRestHit : Rest.card ≤ ∑ k ∈ Rest, degIn G (colorClassOn U env.c k) x := by
      calc Rest.card = ∑ _k ∈ Rest, 1 := by simp
        _ ≤ ∑ k ∈ Rest, degIn G (colorClassOn U env.c k) x := sum_le_sum fun k hk => by
            have hkA : k ∈ A := (mem_sdiff.mp hk).1
            have hkNeX : k ≠ env.X := fun e => (mem_sdiff.mp hk).2 (e ▸ mem_insert_self _ _)
            have hex : ∃ y ∈ colorClassOn U env.c k, G.Adj x y := by
              by_contra hno; push Not at hno
              exact hxImmov (mem_filter.mpr ⟨hxX, k, hkA, hkNeX, hno⟩)
            obtain ⟨y, hy, hxy⟩ := hex
            exact card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hy, hxy⟩⟩
    have hHsSubA : env.Hs ⊆ A := Subset.trans env.hHs (erase_subset _ _)
    have hDisjHR : Disjoint env.Hs Rest := Finset.disjoint_left.mpr fun k hk1 hk2 =>
      (mem_sdiff.mp hk2).2 (mem_insert_of_mem hk1)
    have hSumLe : (∑ H ∈ env.Hs, degIn G (colorClassOn U env.c H) x) +
        (∑ k ∈ Rest, degIn G (colorClassOn U env.c k) x) ≤ degIn G U x := by
      rw [hfib, ← sum_union hDisjHR]
      exact sum_le_sum_of_subset (union_subset hHsSubA sdiff_subset)
    have hRestCard : Rest.card = A.card - (env.Hs.card + 1) := by
      rw [card_sdiff_of_subset hXHsSub, card_insert_of_notMem env.hXnotHs]
    have hVsp : degIn G U x + degIn G env.D x = degIn G V x := degIn_sdiff G env.st.sub x
    have hAb := env.st.hAb
    omega


/-! ### 4b. Computable pure-data `HelperState`, `updateHelperEnv_fn`, and `initHelperEnv_fn` -/

/-- Pure-data structural mode for computable helper maintenance. -/
inductive HelperModeData (r : ℕ) : Type where
  | direct (t : Tree r)
  | group (tO : Tree r) (P Lstar oP oL : Fin r)

/-- Pure-data persistent helper state (zero `Prop` fields, 100% computable). -/
structure HelperState (n r : ℕ) : Type where
  S : Fin r
  c : Fin n → Fin r
  D : Finset (Fin n)
  X : Fin r
  Hs : Finset (Fin r)
  omitW : Fin r → Option (Fin n)
  modeData : HelperModeData r
  treeOf : Fin r → Tree r

/-- Validity predicate linking pure-data `HelperState` to `HelperEnv`, `modeData`, and `treeOf`. -/
def HelperState.Valid (V : Finset (Fin n)) (A : Finset (Fin r)) (b s : ℕ)
    (hs : HelperState n r) : Prop :=
  Nonempty { env : HelperEnv G V A b s //
    env.S = hs.S ∧ env.c = hs.c ∧ env.D = hs.D ∧ env.X = hs.X ∧
    env.Hs = hs.Hs ∧ env.omitW = hs.omitW } ∧
  (match hs.modeData with
    | .direct t =>
      LeafRouting.Valid A hs.S (AccessTree.edge G (V \ hs.D) hs.c) t ∧
      ∀ Z ∈ insert hs.X hs.Hs, Z ∉ internal A hs.S t
    | .group tO P Lstar oP oL =>
      hs.Hs.card = b ∧
      P ∈ insert hs.X hs.Hs ∧ Lstar ∈ insert hs.X hs.Hs ∧ P ≠ Lstar ∧
      oP ∈ A \ insert hs.X hs.Hs ∧ oL ∈ A \ insert hs.X hs.Hs ∧
      LeafRouting.Valid (A \ insert hs.X hs.Hs) hs.S (AccessTree.edge G (V \ hs.D) hs.c) tO ∧
      AccessTree.edge G (V \ hs.D) hs.c P oP ∧
      AccessTree.edge G (V \ hs.D) hs.c Lstar oL) ∧
  (∀ Z ∈ insert hs.X hs.Hs,
    LeafRouting.Valid A hs.S (AccessTree.edge G (V \ hs.D) hs.c) (hs.treeOf Z) ∧
    Z ∉ internal A hs.S (hs.treeOf Z))

/-- Computable Mode-2 candidate terminal tree for a single `Z ∈ insert X Hs`. -/
def groupTreeForZ (U1 : Finset (Fin n)) (A : Finset (Fin r)) (S X : Fin r) (Hs : Finset (Fin r))
    (c1 : Fin n → Fin r) (tO tAll : Tree r) (Z : Fin r) : Finset (Fin r) × Tree r :=
  let O := A \ insert X Hs
  let res := buildReachTree_fn (A.erase Z) S (AccessTree.edge G U1 c1) O tO
  let ReachNoZ := res.1
  let tNoZ := res.2
  let T1 := insert Z ReachNoZ
  let M1 := maxRankOn ReachNoZ tNoZ.rank + 1
  let t1 : Tree r := ⟨fun x => if x = Z then tAll.parent Z else tNoZ.parent x,
    fun x => if x = Z then M1 else tNoZ.rank x⟩
  (T1, t1)

/-- Computable Mode-2 terminality checker returning either `Sum.inl (ex, ot)` or a computable `treeOf`. -/
def checkGroupModeTerminality_fn (V D1 : Finset (Fin n)) (A : Finset (Fin r))
    (hB : (univ \ A).card = b) (S X : Fin r) (Hs : Finset (Fin r))
    (c1 : Fin n → Fin r) (hb : 2 ≤ b) (tO tAll : Tree r)
    (oracle : 3 ≤ b → DivOracle n b) :
    Sum (PhaseExit n r × Option FixedSchedule.CallTree) (Fin r → Tree r) :=
  let U1 := V \ D1
  match ((insert X Hs).sort (· ≤ ·)).findSome? (fun Z =>
    let gZ := groupTreeForZ G U1 A S X Hs c1 tO tAll Z
    let T1 := gZ.1
    let t1 := gZ.2
    if T1 = A then none
    else
      let res2 := buildReachTree_fn A S (AccessTree.edge G U1 c1) T1 t1
      let t2 := res2.2
      match maxRankElem (A \ T1) t2.rank with
      | none => none
      | some Lblk => localTestOnTerminal_fn G (s := s) V D1 A hB S Lblk t2 c1 hb oracle) with
  | some res => Sum.inl res
  | none => Sum.inr (fun Z => (groupTreeForZ G U1 A S X Hs c1 tO tAll Z).2)

set_option maxHeartbeats 1200000 in
lemma checkGroupModeTerminality_fn_spec {V D1 : Finset (Fin n)} {A : Finset (Fin r)}
    {hB : (univ \ A).card = b} {S X P Lstar oP oL : Fin r} {Hs : Finset (Fin r)}
    {c1 : Fin n → Fin r} {tO tAll : Tree r}
    (st1 : PhaseState G V A S b s c1 D1) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct1 : (b = 2 → IsBipartiteOn G D1) ∧ (3 ≤ b → IsClean G D1 b))
    (hX : X ∈ A.erase S) (hHs : Hs ⊆ A.erase S) (hXnotHs : X ∉ Hs) (hHcard : Hs.card = b)
    (hP : P ∈ insert X Hs) (hL : Lstar ∈ insert X Hs) (hPL : P ≠ Lstar)
    (hoP : oP ∈ A \ insert X Hs) (hoL : oL ∈ A \ insert X Hs)
    (htO1 : Valid (A \ insert X Hs) S (AccessTree.edge G (V \ D1) c1) tO)
    (hExitP1 : AccessTree.edge G (V \ D1) c1 P oP)
    (hExitL1 : AccessTree.edge G (V \ D1) c1 Lstar oL)
    (htAll : Valid A S (AccessTree.edge G (V \ D1) c1) tAll)
    (oracle : 3 ≤ b → DivOracle n b) :
    match checkGroupModeTerminality_fn G (s := s) V D1 A hB S X Hs c1 st1.hb tO tAll oracle with
    | Sum.inl (ex, ot) => ex.Valid G V A s ∧ OracleTreeOk b D1.card s ot
    | Sum.inr treeOf =>
      ∀ Z ∈ insert X Hs,
        Valid A S (AccessTree.edge G (V \ D1) c1) (treeOf Z) ∧ Z ∉ internal A S (treeOf Z) := by
  set U1 := V \ D1
  set O := A \ insert X Hs
  have hXHsSub : insert X Hs ⊆ A := insert_subset (mem_of_mem_erase hX) (Subset.trans hHs (erase_subset _ _))
  -- Common properties of `groupTreeForZ` for any `Z ∈ insert X Hs`:
  have hZprops : ∀ Z ∈ insert X Hs,
      let gZ := groupTreeForZ G U1 A S X Hs c1 tO tAll Z
      let res := buildReachTree_fn (A.erase Z) S (AccessTree.edge G U1 c1) O tO
      O ⊆ res.1 ∧ res.1 ⊆ A.erase Z ∧ Valid res.1 S (AccessTree.edge G U1 c1) res.2 ∧
      (∀ x ∈ (A.erase Z) \ res.1, ∀ y ∈ res.1, ¬ AccessTree.edge G U1 c1 x y) ∧
      gZ.1 ⊆ A ∧ Valid gZ.1 S (AccessTree.edge G U1 c1) gZ.2 ∧
      (gZ.1 = A → Z ∉ internal A S gZ.2) := by
    intro Z hZgrp
    have hZneS : Z ≠ S := by
      rcases mem_insert.mp hZgrp with rfl | hZHs
      · exact (mem_erase.mp hX).1
      · exact (mem_erase.mp (hHs hZHs)).1
    have hZA : Z ∈ A := hXHsSub hZgrp
    have hOsubErZ : O ⊆ A.erase Z := fun k hk =>
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp hk).2 (e ▸ hZgrp), (mem_sdiff.mp hk).1⟩
    obtain ⟨hOsubR, hRsubErZ, htNoZ, _, _, hClosedNoZ⟩ :=
      buildReachTree_fn_spec (A.erase Z) S (AccessTree.edge G U1 c1) hOsubErZ htO1
    set res := buildReachTree_fn (A.erase Z) S (AccessTree.edge G U1 c1) O tO
    set ReachNoZ := res.1
    set tNoZ := res.2
    have hpInR : tAll.parent Z ∈ ReachNoZ :=
      parent_in_reachNoZ htAll (mem_erase.mpr ⟨hZneS, hZA⟩) (hOsubR htO1.1) hClosedNoZ
    have hZnotR : Z ∉ ReachNoZ := fun h => (mem_erase.mp (hRsubErZ h)).1 rfl
    set T1 := insert Z ReachNoZ
    set M1 := maxRankOn ReachNoZ tNoZ.rank + 1
    set t1 : Tree r := ⟨fun x => if x = Z then tAll.parent Z else tNoZ.parent x,
      fun x => if x = Z then M1 else tNoZ.rank x⟩
    have ht1 : Valid T1 S (AccessTree.edge G U1 c1) t1 := by
      refine ⟨mem_insert_of_mem htNoZ.1, fun x hx => ?_⟩
      obtain ⟨hxNeS, hxT1⟩ := mem_erase.mp hx
      by_cases hxZ : x = Z
      · subst x
        have hpNeZ : tAll.parent Z ≠ Z := fun e => hZnotR (e ▸ hpInR)
        refine ⟨by simp [t1, T1, hpInR], by simp [t1]; exact (htAll.2 Z (mem_erase.mpr ⟨hZneS, hZA⟩)).2.1, ?_⟩
        simp only [t1, M1, ite_true, ite_eq_right hpNeZ]
        have := le_maxRankOn (rk := tNoZ.rank) hpInR; omega
      · have hxR : x ∈ ReachNoZ := (mem_insert.mp hxT1).resolve_left hxZ
        obtain ⟨hpR, hEx, hlt⟩ := htNoZ.2 x (mem_erase.mpr ⟨hxNeS, hxR⟩)
        have hpNeZ : tNoZ.parent x ≠ Z := fun e => hZnotR (e ▸ hpR)
        refine ⟨by simp [t1, T1, hxZ, hpR], by simp [t1, hxZ, hEx], ?_⟩
        simp only [t1, ite_eq_right hxZ, ite_eq_right hpNeZ]; exact hlt
    have hT1subA : T1 ⊆ A := insert_subset hZA (Subset.trans hRsubErZ (erase_subset _ _))
    refine ⟨hOsubR, hRsubErZ, htNoZ, hClosedNoZ, hT1subA, ht1, fun hT1eqA hInt => ?_⟩
    obtain ⟨x, hx, hxp⟩ := mem_image.mp hInt
    change t1.parent x = Z at hxp
    have hT1eqA' : T1 = A := hT1eqA
    by_cases hxZ : x = Z
    · simp only [t1, ite_eq_left hxZ] at hxp
      exact hZnotR (hxp ▸ hpInR)
    · have hxT1' : x ∈ T1 := hT1eqA'.symm ▸ (mem_erase.mp hx).2
      have hxR : x ∈ ReachNoZ := (mem_insert.mp hxT1').resolve_left hxZ
      simp only [t1, ite_eq_right hxZ] at hxp
      exact hZnotR (hxp ▸ (htNoZ.2 x (mem_erase.mpr ⟨(mem_erase.mp hx).1, hxR⟩)).1)
  -- Helper proving that whenever `T1 ≠ A`, the inner check MUST return `some (ex, ot)` with valid proof!
  have hNeExit : ∀ Z ∈ insert X Hs,
      let gZ := groupTreeForZ G U1 A S X Hs c1 tO tAll Z
      let T1 := gZ.1
      let t1 := gZ.2
      T1 ≠ A →
      let res2 := buildReachTree_fn A S (AccessTree.edge G U1 c1) T1 t1
      let t2 := res2.2
      ∃ Lblk, maxRankElem (A \ T1) t2.rank = some Lblk ∧
        ∃ ex ot, localTestOnTerminal_fn G (s := s) V D1 A hB S Lblk t2 c1 st1.hb oracle = some (ex, ot) ∧
          ex.Valid G V A s ∧ OracleTreeOk b D1.card s ot := by
    intro Z hZgrp
    dsimp only
    obtain ⟨hOsubR, hRsubErZ, htNoZ, hClosedNoZ, hT1subA, ht1, _⟩ := hZprops Z hZgrp
    set res := buildReachTree_fn (A.erase Z) S (AccessTree.edge G U1 c1) O tO
    set ReachNoZ := res.1
    set gZ := groupTreeForZ G U1 A S X Hs c1 tO tAll Z
    set T1 := gZ.1
    set t1 := gZ.2
    intro hT1neA
    have hBlkNe : (A \ T1).Nonempty := by
      by_contra hEmpty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hEmpty
      exact hT1neA (Subset.antisymm hT1subA hEmpty)
    obtain ⟨hT1sub2, hT2subA, ht2, hag2, hgt2, hClosed2⟩ :=
      buildReachTree_fn_spec A S (AccessTree.edge G U1 c1) hT1subA ht1
    set res2 := buildReachTree_fn A S (AccessTree.edge G U1 c1) T1 t1
    set T2 := res2.1
    set t2 := res2.2
    have hT2eqA : T2 = A := Subset.antisymm hT2subA (valid_tree_subset_closed htAll (hT1sub2 ht1.1) hClosed2)
    obtain ⟨Lblk, hLblkEq, hLblkMem, hLblkMax⟩ := maxRankElem_spec t2.rank hBlkNe
    have hLblkA : Lblk ∈ A := (mem_sdiff.mp hLblkMem).1
    have hLblkNotT1 : Lblk ∉ T1 := (mem_sdiff.mp hLblkMem).2
    have hLblkNeS : Lblk ≠ S := fun e => hLblkNotT1 (e ▸ ht1.1)
    have hLblkLeaf : Lblk ∉ internal A S t2 := by
      intro hInt; obtain ⟨x, hx, hxp⟩ := mem_image.mp hInt
      have hlt : t2.rank Lblk < t2.rank x := hxp ▸ (ht2.2 x (hT2eqA.symm ▸ hx)).2.2
      by_cases hxT1 : x ∈ T1
      · have h1 := hgt2 Lblk (hT2eqA.symm ▸ hLblkMem)
        have h2 : t2.rank x = t1.rank x := (hag2 x hxT1).2
        have h3 := le_maxRankOn (rk := t1.rank) hxT1; omega
      · have := hLblkMax x (mem_sdiff.mpr ⟨(mem_erase.mp hx).2, hxT1⟩); omega
    have hexInR : ∃ w ∈ (insert X Hs).erase Z, w ∈ ReachNoZ := by
      by_cases hPZ : P = Z
      · refine ⟨Lstar, mem_erase.mpr ⟨fun e => hPL (hPZ.trans e.symm), hL⟩, ?_⟩
        by_contra hnot
        exact hClosedNoZ Lstar (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => hPL (hPZ.trans e.symm), hXHsSub hL⟩, hnot⟩)
          oL (hOsubR hoL) hExitL1
      · refine ⟨P, mem_erase.mpr ⟨hPZ, hP⟩, ?_⟩
        by_contra hnot
        exact hClosedNoZ P (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hPZ, hXHsSub hP⟩, hnot⟩)
          oP (hOsubR hoP) hExitP1
    obtain ⟨wInR, hwErZ, hwR⟩ := hexInR
    have hBlkSub : A \ T1 ⊆ ((insert X Hs).erase Z).erase wInR := by
      intro x hx
      obtain ⟨hxA, hxNotT1⟩ := mem_sdiff.mp hx
      have hxNotR : x ∉ ReachNoZ := fun h => hxNotT1 (mem_insert_of_mem h)
      have hxNeZ : x ≠ Z := fun e => hxNotT1 (e ▸ mem_insert_self Z _)
      have hxNeW : x ≠ wInR := fun e => hxNotR (e ▸ hwR)
      have hxGrp : x ∈ insert X Hs := by
        by_contra hnot; exact hxNotR (hOsubR (mem_sdiff.mpr ⟨hxA, hnot⟩))
      exact mem_erase.mpr ⟨hxNeW, mem_erase.mpr ⟨hxNeZ, hxGrp⟩⟩
    have hBlkLe : (A \ T1).card ≤ b - 1 := by
      have h1 := card_le_card hBlkSub
      rw [card_erase_of_mem hwErZ, card_erase_of_mem hZgrp, card_insert_of_notMem hXnotHs, hHcard] at h1
      exact h1
    have hTargetsSub : (A.erase Lblk).filter (AccessTree.edge G U1 c1 Lblk) ⊆ insert Z ((A \ T1).erase Lblk) := by
      intro y hy
      obtain ⟨hyEr, hyE⟩ := mem_filter.mp hy
      by_cases hyZ : y = Z
      · rw [hyZ]; exact mem_insert_self Z _
      · apply mem_insert_of_mem
        refine mem_erase.mpr ⟨(mem_erase.mp hyEr).1, mem_sdiff.mpr ⟨(mem_erase.mp hyEr).2, fun hyT1 => ?_⟩⟩
        have hyR : y ∈ ReachNoZ := (mem_insert.mp hyT1).resolve_left hyZ
        exact hClosedNoZ Lblk (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => hLblkNotT1 (e ▸ mem_insert_self Z _), hLblkA⟩,
          fun h => hLblkNotT1 (mem_insert_of_mem h)⟩) y hyR hyE
    have hTargetsLt : ((A.erase Lblk).filter (AccessTree.edge G U1 c1 Lblk)).card < b := by
      have h1 := (card_le_card hTargetsSub).trans (card_insert_le _ _)
      rw [card_erase_of_mem hLblkMem] at h1
      have hpos : 1 ≤ (A \ T1).card := card_pos.mpr ⟨Lblk, hLblkMem⟩
      have := st1.hb; omega
    have hAS : A ≠ {S} := fun e => by rw [e] at hX; simp at hX
    have hloc := localTestOnTerminal_fn_spec G (hB := hB) st1 hd hStruct1
      (Or.inr ⟨mem_erase.mpr ⟨hLblkNeS, hLblkA⟩, hT2eqA ▸ ht2, hLblkLeaf⟩) oracle
    cases hlt : localTestOnTerminal_fn G (s := s) V D1 A hB S Lblk t2 c1 st1.hb oracle with
    | some p =>
      rw [hlt] at hloc; dsimp only at hloc
      exact ⟨Lblk, hLblkEq, p.1, p.2, hlt, hloc.1, hloc.2⟩
    | none =>
      exfalso
      rw [hlt] at hloc
      obtain ⟨hexh⟩ := hloc
      rw [ite_eq_right hAS] at hexh
      have hOut : b ≤ ((A.erase Lblk).filter (AccessTree.edge G U1 c1 Lblk)).card :=
        (pressure_of_exhaust G st1 hd (mem_erase.mpr ⟨hLblkNeS, hLblkA⟩) hexh).2.2
      omega
  unfold checkGroupModeTerminality_fn
  dsimp only
  cases hf : ((insert X Hs).sort (· ≤ ·)).findSome? (fun Z =>
      let gZ := groupTreeForZ G U1 A S X Hs c1 tO tAll Z
      let T1 := gZ.1
      let t1 := gZ.2
      if T1 = A then none
      else
        let res2 := buildReachTree_fn A S (AccessTree.edge G U1 c1) T1 t1
        let t2 := res2.2
        match maxRankElem (A \ T1) t2.rank with
        | none => none
        | some Lblk => localTestOnTerminal_fn G (s := s) V D1 A hB S Lblk t2 c1 st1.hb oracle) with
  | some p =>
    rcases p with ⟨ex, ot⟩
    dsimp only
    obtain ⟨Z, hZmem, hZres⟩ := List.exists_of_findSome?_eq_some hf
    have hZgrp : Z ∈ insert X Hs := (Finset.mem_sort (· ≤ ·)).mp hZmem
    dsimp only at hZres
    split_ifs at hZres with hEq
    obtain ⟨Lblk, hLblkEq, ex', ot', hlocEq, hExV, hot⟩ := hNeExit Z hZgrp hEq
    rw [hLblkEq] at hZres; dsimp only at hZres; rw [hlocEq] at hZres
    simp only [Option.some.injEq, Prod.mk.injEq] at hZres
    obtain ⟨rfl, rfl⟩ := hZres
    exact ⟨hExV, hot⟩
  | none =>
    dsimp only
    intro Z hZgrp
    obtain ⟨_, _, _, _, _, ht1, hZleaf⟩ := hZprops Z hZgrp
    have hT1eqA : (groupTreeForZ G U1 A S X Hs c1 tO tAll Z).1 = A := by
      by_contra hNe
      have hfn := List.findSome?_eq_none_iff.mp hf Z ((Finset.mem_sort (· ≤ ·)).mpr hZgrp)
      dsimp only at hfn
      rw [ite_eq_right hNe] at hfn
      obtain ⟨Lblk, hLblkEq, ex', ot', hlocEq, _, _⟩ := hNeExit Z hZgrp hNe
      rw [hLblkEq] at hfn; dsimp only at hfn; rw [hlocEq] at hfn
      simp at hfn
    exact ⟨by convert ht1 using 1; exact hT1eqA.symm, hZleaf hT1eqA⟩

/-- Computable helper-group persistent update (`updateHelperEnv_fn`). -/
def updateHelperEnv_fn (V : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (hs : HelperState n r) (H : Fin r) (c1 : Fin n → Fin r) (D1 : Finset (Fin n))
    (hb : 2 ≤ b) (oracle : 3 ≤ b → DivOracle n b) :
    Sum (PhaseExit n r × Option FixedSchedule.CallTree) (HelperState n r) :=
  match hs.modeData with
  | .direct t =>
    Sum.inr { hs with c := c1, D := D1, modeData := .direct t, treeOf := fun _ => t }
  | .group tO P Lstar oP oL =>
    let tH := hs.treeOf H
    match checkGroupModeTerminality_fn G (s := s) V D1 A hB hs.S hs.X hs.Hs c1 hb tO tH oracle with
    | Sum.inl res => Sum.inl res
    | Sum.inr treeOf' =>
      Sum.inr { hs with c := c1, D := D1, modeData := .group tO P Lstar oP oL, treeOf := treeOf' }

theorem updateHelperEnv_fn_spec {V D1 : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {hs : HelperState n r} {c1 : Fin n → Fin r} {H : Fin r}
    (hval : hs.Valid G V A b s) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hH : H ∈ hs.Hs)
    (st1 : PhaseState G V A hs.S b s c1 D1)
    (hStruct1 : (b = 2 → IsBipartiteOn G D1) ∧ (3 ≤ b → IsClean G D1 b))
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ D1) c1 k = colorClassOn (V \ hs.D) hs.c k)
    (hMovKeep : movable G (V \ hs.D) hs.c A H ⊆ colorClassOn (V \ D1) c1 H)
    (oracle : 3 ≤ b → DivOracle n b) :
    match updateHelperEnv_fn G (s := s) V A hB hs H c1 D1 st1.hb oracle with
    | Sum.inl (ex, ot) => ex.Valid G V A s ∧ OracleTreeOk b D1.card s ot
    | Sum.inr hs1 =>
      hs1.Valid G V A b s ∧
      hs1.S = hs.S ∧ hs1.c = c1 ∧ hs1.D = D1 ∧ hs1.X = hs.X ∧
      hs1.Hs = hs.Hs ∧ hs1.omitW = hs.omitW := by
  obtain ⟨⟨⟨env, hS, hc, hD, hX, hHs, hOmit⟩⟩, hMode, hTrees⟩ := hval
  have hHenv : H ∈ env.Hs := hHs.symm ▸ hH
  have st1' : PhaseState G V A env.S b s c1 D1 := hS.symm ▸ st1
  have hOtherEq' : ∀ k ∈ A.erase H, colorClassOn (V \ D1) c1 k = colorClassOn (V \ env.D) env.c k := by
    rw [hc, hD]; exact hOtherEq
  have hMovKeep' : movable G (V \ env.D) env.c A H ⊆ colorClassOn (V \ D1) c1 H := by
    rw [hc, hD]; exact hMovKeep
  set U := V \ env.D
  set U1 := V \ D1
  have hOmitFixed1 : ∀ H' ∈ env.Hs, ∀ w, env.omitW H' = some w →
      w ∈ colorClassOn U1 c1 H' ∧ ∃ k ∈ A \ insert env.X env.Hs, ∀ u ∈ colorClassOn U1 c1 k, ¬ G.Adj w u := by
    intro H' hH' w hom
    obtain ⟨hwH', k, hkOut, hwmiss⟩ := env.hOmitFixed H' hH' w hom
    have hwIn1 : w ∈ colorClassOn U1 c1 H' := by
      by_cases hEq : H' = H
      · subst H'; exact hMovKeep' (env.omit_movable G hH' hom)
      · rw [hOtherEq' H' (mem_erase.mpr ⟨hEq, mem_of_mem_erase (env.hHs hH')⟩)]; exact hwH'
    have hkNeH : k ≠ H := fun e => (mem_sdiff.mp hkOut).2 (e ▸ mem_insert_of_mem hHenv)
    have hkEq : colorClassOn U1 c1 k = colorClassOn U env.c k :=
      hOtherEq' k (mem_erase.mpr ⟨hkNeH, (mem_sdiff.mp hkOut).1⟩)
    exact ⟨hwIn1, k, hkOut, fun u hu => hwmiss u (hkEq ▸ hu)⟩
  have hOsetsSub1 : ∀ T ∈ env.Osets, ∀ u ∈ T,
      u ∈ U1 ∧ (c1 u ∉ insert env.X env.Hs ∨ ∃ H' ∈ env.Hs, env.omitW H' = some u) := by
    intro T hT u hu
    obtain ⟨huU, huProp⟩ := env.hOsetsSub T hT u hu
    rcases huProp with hnot | ⟨H', hH', hom⟩
    · have hcuA : env.c u ∈ A := env.st.colA u huU
      have hcuNeH : env.c u ≠ H := fun e => hnot (e ▸ mem_insert_of_mem hHenv)
      have huIn1 : u ∈ colorClassOn U1 c1 (env.c u) := by
        rw [hOtherEq' (env.c u) (mem_erase.mpr ⟨hcuNeH, hcuA⟩)]
        exact mem_filter.mpr ⟨huU, rfl⟩
      exact ⟨(mem_filter.mp huIn1).1, Or.inl ((mem_filter.mp huIn1).2.symm ▸ hnot)⟩
    · have huIn1 : u ∈ colorClassOn U1 c1 H' := (hOmitFixed1 H' hH' u hom).1
      exact ⟨(mem_filter.mp huIn1).1, Or.inr ⟨H', hH', hom⟩⟩
  have hXeq : colorClassOn U1 c1 env.X = colorClassOn U env.c env.X :=
    hOtherEq' env.X (mem_erase.mpr ⟨fun e => env.hXnotHs (e ▸ hHenv), mem_of_mem_erase env.hX⟩)
  unfold updateHelperEnv_fn
  cases hmd : hs.modeData with
  | direct t =>
    rw [hmd] at hMode; dsimp only
    obtain ⟨ht, hNoIn⟩ := hMode
    have ht1 : Valid A hs.S (AccessTree.edge G (V \ D1) c1) t :=
      tree_preserved_one_helper G ht (hNoIn H (mem_insert_of_mem hH)) hOtherEq hMovKeep
    have ht1' : Valid A env.S (AccessTree.edge G U1 c1) t := hS.symm ▸ ht1
    have hNoIn' : ∀ Z ∈ insert env.X env.Hs, Z ∉ internal A env.S t := by
      rw [hS, hX, hHs]; exact hNoIn
    refine ⟨⟨⟨⟨⟨env.S, c1, D1, env.X, env.Hs, env.omitW, env.Osets, st1', hStruct1,
      env.hX, env.hHs, env.hXnotHs, env.hHge, hOmitFixed1, env.hOsetsCard, env.hOsetsDisj,
      hOsetsSub1, fun x hx => env.hOsetsHit x (hXeq ▸ hx),
      HelperMode.direct t ht1' hNoIn', fun Z hZ => ⟨t, ht1', hNoIn' Z hZ⟩⟩,
      hS, rfl, rfl, hX, hHs, hOmit⟩⟩, ⟨ht1, hNoIn⟩, fun Z hZ => ⟨ht1, hNoIn Z hZ⟩⟩,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | group tO P Lstar oP oL =>
    rw [hmd] at hMode; dsimp only
    obtain ⟨hHcard, hP, hL, hPL, hoP, hoL, htO, hExitP, hExitL⟩ := hMode
    obtain ⟨htH, hHleaf⟩ := hTrees H (mem_insert_of_mem hH)
    have htH1 : Valid A hs.S (AccessTree.edge G (V \ D1) c1) (hs.treeOf H) :=
      tree_preserved_one_helper G htH hHleaf hOtherEq hMovKeep
    set O := A \ insert hs.X hs.Hs
    have hOeq : ∀ k ∈ O, colorClassOn (V \ D1) c1 k = colorClassOn (V \ hs.D) hs.c k := fun k hk =>
      hOtherEq k (mem_erase.mpr ⟨fun e => (mem_sdiff.mp hk).2 (e ▸ mem_insert_of_mem hH), (mem_sdiff.mp hk).1⟩)
    have hEdgePres : ∀ z ∈ A, ∀ y ∈ O, AccessTree.edge G (V \ hs.D) hs.c z y → AccessTree.edge G (V \ D1) c1 z y := by
      intro z hzA y hyO hE
      obtain ⟨u, hne, huz, humiss⟩ := (AccessTree.edge_iff G (V \ hs.D) hs.c z y).mp hE
      apply (AccessTree.edge_iff G (V \ D1) c1 z y).mpr
      refine ⟨u, hne, ?_, fun w hw => humiss w ((hOeq y hyO) ▸ hw)⟩
      by_cases hzH : z = H
      · subst z; exact hMovKeep (mem_filter.mpr ⟨huz, y, (mem_sdiff.mp hyO).1, hne.symm, humiss⟩)
      · rw [hOtherEq z (mem_erase.mpr ⟨hzH, hzA⟩)]; exact huz
    have hXhs : hs.X ∈ A.erase hs.S := by rw [← hS, ← hX]; exact env.hX
    have hHshs : hs.Hs ⊆ A.erase hs.S := by rw [← hS, ← hHs]; exact env.hHs
    have hXnotHshs : hs.X ∉ hs.Hs := by rw [← hX, ← hHs]; exact env.hXnotHs
    have hXHsSub : insert hs.X hs.Hs ⊆ A := insert_subset (mem_of_mem_erase hXhs)
      (Subset.trans hHshs (erase_subset _ _))
    have htO1 : Valid O hs.S (AccessTree.edge G (V \ D1) c1) tO :=
      ⟨htO.1, fun z hz => let ⟨hp, hE, hlt⟩ := htO.2 z hz
        ⟨hp, hEdgePres z (mem_sdiff.mp (mem_of_mem_erase hz)).1 (tO.parent z) hp hE, hlt⟩⟩
    have hExitP1 : AccessTree.edge G (V \ D1) c1 P oP := hEdgePres P (hXHsSub hP) oP hoP hExitP
    have hExitL1 : AccessTree.edge G (V \ D1) c1 Lstar oL := hEdgePres Lstar (hXHsSub hL) oL hoL hExitL
    have hcg := checkGroupModeTerminality_fn_spec G (hB := hB) st1 hd hStruct1 hXhs hHshs hXnotHshs
      hHcard hP hL hPL hoP hoL htO1 hExitP1 hExitL1 htH1 oracle
    cases hres : checkGroupModeTerminality_fn G (s := s) V D1 A hB hs.S hs.X hs.Hs c1 st1.hb tO (hs.treeOf H) oracle with
    | inl exOt =>
      rw [hres] at hcg; exact hcg
    | inr treeOf' =>
      rw [hres] at hcg; dsimp only
      have hAllOk' : ∀ Z ∈ insert env.X env.Hs, ∃ tZ : Tree r,
          Valid A env.S (AccessTree.edge G U1 c1) tZ ∧ Z ∉ internal A env.S tZ := fun Z hZ => by
        rw [hX, hHs] at hZ
        obtain ⟨h1, h2⟩ := hcg Z hZ
        exact ⟨treeOf' Z, hS.symm ▸ h1, hS.symm ▸ h2⟩
      have hmode' : HelperMode G V D1 A b env.S env.X env.Hs c1 := by
        rw [hS, hX, hHs]
        exact HelperMode.group tO P Lstar oP oL hHcard hP hL hPL hoP hoL htO1 hExitP1 hExitL1
      refine ⟨⟨⟨⟨⟨env.S, c1, D1, env.X, env.Hs, env.omitW, env.Osets, st1', hStruct1,
        env.hX, env.hHs, env.hXnotHs, env.hHge, hOmitFixed1, env.hOsetsCard, env.hOsetsDisj,
        hOsetsSub1, fun x hx => env.hOsetsHit x (hXeq ▸ hx), hmode', hAllOk'⟩,
        hS, rfl, rfl, hX, hHs, hOmit⟩⟩,
        ⟨hHcard, hP, hL, hPL, hoP, hoL, htO1, hExitP1, hExitL1⟩, hcg⟩,
        rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Reusable group-terminality check (Mode 2): given a valid tree `tAll` on `A` and two disjoint
exits `P → oP`, `Lstar → oL` from `Ggrp = insert X Hs` (`|Hs| = b`) into `O = A \ Ggrp`,
EITHER returns a valid `PhaseExit` (`calls ≤ 1`), OR certifies every `Z ∈ Ggrp` is terminal! -/
private lemma checkGroupModeTerminality {V D1 : Finset (Fin n)} {A : Finset (Fin r)}
    {hB : (univ \ A).card = b} {S X P Lstar oP oL : Fin r} {Hs : Finset (Fin r)}
    {c1 : Fin n → Fin r} {tO tAll : Tree r}
    (st1 : PhaseState G V A S b s c1 D1) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct1 : (b = 2 → IsBipartiteOn G D1) ∧ (3 ≤ b → IsClean G D1 b))
    (hX : X ∈ A.erase S) (hHs : Hs ⊆ A.erase S) (hXnotHs : X ∉ Hs) (hHcard : Hs.card = b)
    (hP : P ∈ insert X Hs) (hL : Lstar ∈ insert X Hs) (hPL : P ≠ Lstar)
    (hoP : oP ∈ A \ insert X Hs) (hoL : oL ∈ A \ insert X Hs)
    (htO1 : Valid (A \ insert X Hs) S (AccessTree.edge G (V \ D1) c1) tO)
    (hExitP1 : AccessTree.edge G (V \ D1) c1 P oP)
    (hExitL1 : AccessTree.edge G (V \ D1) c1 Lstar oL)
    (htAll : Valid A S (AccessTree.edge G (V \ D1) c1) tAll)
    (oracle : 3 ≤ b → DivOracle n b) :
    (∃ (ex : PhaseExit n r) (calls : ℕ), ex.Valid G V A s ∧ calls ≤ 1) ∨
    (∀ Z ∈ insert X Hs, ∃ tZ : Tree r,
      Valid A S (AccessTree.edge G (V \ D1) c1) tZ ∧ Z ∉ internal A S tZ) := by
  set U1 := V \ D1
  set O := A \ insert X Hs
  have hXHsSub : insert X Hs ⊆ A := insert_subset (mem_of_mem_erase hX) (Subset.trans hHs (erase_subset _ _))
  by_cases hAllOk : ∀ Z ∈ insert X Hs, ∃ tZ : Tree r,
      Valid A S (AccessTree.edge G U1 c1) tZ ∧ Z ∉ internal A S tZ
  · exact Or.inr hAllOk
  · push Not at hAllOk
    obtain ⟨Z, hZgrp, hZno⟩ := hAllOk
    have hZneS : Z ≠ S := by
      rcases mem_insert.mp hZgrp with rfl | hZHs
      · exact (mem_erase.mp hX).1
      · exact (mem_erase.mp (hHs hZHs)).1
    have hZA : Z ∈ A := hXHsSub hZgrp
    have hOsubErZ : O ⊆ A.erase Z := fun k hk =>
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp hk).2 (e ▸ hZgrp), (mem_sdiff.mp hk).1⟩
    obtain ⟨ReachNoZ, tNoZ, hOsubR, hRsubErZ, htNoZ, _, _, hClosedNoZ⟩ :=
      buildReachTree (A.erase Z) S (AccessTree.edge G U1 c1) hOsubErZ htO1
    have hpInR : tAll.parent Z ∈ ReachNoZ :=
      parent_in_reachNoZ htAll (mem_erase.mpr ⟨hZneS, hZA⟩) (hOsubR htO1.1) hClosedNoZ
    have hZnotR : Z ∉ ReachNoZ := fun h => (mem_erase.mp (hRsubErZ h)).1 rfl
    set T1 := insert Z ReachNoZ
    let M1 := maxRankOn ReachNoZ tNoZ.rank + 1
    let t1 : Tree r := ⟨fun x => if x = Z then tAll.parent Z else tNoZ.parent x,
      fun x => if x = Z then M1 else tNoZ.rank x⟩
    have ht1 : Valid T1 S (AccessTree.edge G U1 c1) t1 := by
      refine ⟨mem_insert_of_mem htNoZ.1, fun x hx => ?_⟩
      obtain ⟨hxNeS, hxT1⟩ := mem_erase.mp hx
      by_cases hxZ : x = Z
      · subst x
        have hpNeZ : tAll.parent Z ≠ Z := fun e => hZnotR (e ▸ hpInR)
        refine ⟨by simp [t1, T1, hpInR], by simp [t1]; exact (htAll.2 Z (mem_erase.mpr ⟨hZneS, hZA⟩)).2.1, ?_⟩
        simp only [t1, M1, ite_true, ite_eq_right hpNeZ]
        have := le_maxRankOn (rk := tNoZ.rank) hpInR; omega
      · have hxR : x ∈ ReachNoZ := (mem_insert.mp hxT1).resolve_left hxZ
        obtain ⟨hpR, hEx, hlt⟩ := htNoZ.2 x (mem_erase.mpr ⟨hxNeS, hxR⟩)
        have hpNeZ : tNoZ.parent x ≠ Z := fun e => hZnotR (e ▸ hpR)
        refine ⟨by simp [t1, T1, hxZ, hpR], by simp [t1, hxZ, hEx], ?_⟩
        simp only [t1, ite_eq_right hxZ, ite_eq_right hpNeZ]; exact hlt
    have hT1subA : T1 ⊆ A := insert_subset hZA (Subset.trans hRsubErZ (erase_subset _ _))
    have hBlkNe : (A \ T1).Nonempty := by
      by_contra hEmpty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hEmpty
      have hT1eqA : T1 = A := Subset.antisymm hT1subA hEmpty
      have hZleaf : Z ∉ internal A S t1 := by
        intro hInt; obtain ⟨x, hx, hxp⟩ := mem_image.mp hInt
        by_cases hxZ : x = Z
        · simp only [t1, ite_eq_left hxZ] at hxp
          exact hZnotR (hxp ▸ hpInR)
        · have hxT1' : x ∈ T1 := hT1eqA.symm ▸ (mem_erase.mp hx).2
          have hxR : x ∈ ReachNoZ := (mem_insert.mp hxT1').resolve_left hxZ
          simp only [t1, ite_eq_right hxZ] at hxp
          exact hZnotR (hxp ▸ (htNoZ.2 x (mem_erase.mpr ⟨(mem_erase.mp hx).1, hxR⟩)).1)
      exact hZleaf (hZno t1 (hT1eqA ▸ ht1))
    obtain ⟨T2, t2, hT1sub2, hT2subA, ht2, hag2, hgt2, hClosed2⟩ :=
      buildReachTree A S (AccessTree.edge G U1 c1) hT1subA ht1
    have hT2eqA : T2 = A := Subset.antisymm hT2subA (valid_tree_subset_closed htAll (hT1sub2 ht1.1) hClosed2)
    obtain ⟨Lblk, hLblkMem, hLblkMax⟩ := exists_max_image (A \ T1) t2.rank hBlkNe
    have hLblkA : Lblk ∈ A := (mem_sdiff.mp hLblkMem).1
    have hLblkNotT1 : Lblk ∉ T1 := (mem_sdiff.mp hLblkMem).2
    have hLblkNeS : Lblk ≠ S := fun e => hLblkNotT1 (e ▸ ht1.1)
    have hLblkLeaf : Lblk ∉ internal A S t2 := by
      intro hInt; obtain ⟨x, hx, hxp⟩ := mem_image.mp hInt
      have hlt : t2.rank Lblk < t2.rank x := hxp ▸ (ht2.2 x (hT2eqA.symm ▸ hx)).2.2
      by_cases hxT1 : x ∈ T1
      · have h1 := hgt2 Lblk (hT2eqA.symm ▸ hLblkMem)
        have h2 : t2.rank x = t1.rank x := (hag2 x hxT1).2
        have h3 := le_maxRankOn (rk := t1.rank) hxT1; omega
      · have := hLblkMax x (mem_sdiff.mpr ⟨(mem_erase.mp hx).2, hxT1⟩); omega
    have hexInR : ∃ w ∈ (insert X Hs).erase Z, w ∈ ReachNoZ := by
      by_cases hPZ : P = Z
      · refine ⟨Lstar, mem_erase.mpr ⟨fun e => hPL (hPZ.trans e.symm), hL⟩, ?_⟩
        by_contra hnot
        exact hClosedNoZ Lstar (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => hPL (hPZ.trans e.symm), hXHsSub hL⟩, hnot⟩)
          oL (hOsubR hoL) hExitL1
      · refine ⟨P, mem_erase.mpr ⟨hPZ, hP⟩, ?_⟩
        by_contra hnot
        exact hClosedNoZ P (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hPZ, hXHsSub hP⟩, hnot⟩)
          oP (hOsubR hoP) hExitP1
    obtain ⟨wInR, hwErZ, hwR⟩ := hexInR
    have hBlkSub : A \ T1 ⊆ ((insert X Hs).erase Z).erase wInR := by
      intro x hx
      obtain ⟨hxA, hxNotT1⟩ := mem_sdiff.mp hx
      have hxNotR : x ∉ ReachNoZ := fun h => hxNotT1 (mem_insert_of_mem h)
      have hxNeZ : x ≠ Z := fun e => hxNotT1 (e ▸ mem_insert_self Z _)
      have hxNeW : x ≠ wInR := fun e => hxNotR (e ▸ hwR)
      have hxGrp : x ∈ insert X Hs := by
        by_contra hnot; exact hxNotR (hOsubR (mem_sdiff.mpr ⟨hxA, hnot⟩))
      exact mem_erase.mpr ⟨hxNeW, mem_erase.mpr ⟨hxNeZ, hxGrp⟩⟩
    have hBlkLe : (A \ T1).card ≤ b - 1 := by
      have h1 := card_le_card hBlkSub
      rw [card_erase_of_mem hwErZ, card_erase_of_mem hZgrp, card_insert_of_notMem hXnotHs, hHcard] at h1
      exact h1
    have hTargetsSub : (A.erase Lblk).filter (AccessTree.edge G U1 c1 Lblk) ⊆ insert Z ((A \ T1).erase Lblk) := by
      intro y hy
      obtain ⟨hyEr, hyE⟩ := mem_filter.mp hy
      by_cases hyZ : y = Z
      · rw [hyZ]; exact mem_insert_self Z _
      · apply mem_insert_of_mem
        refine mem_erase.mpr ⟨(mem_erase.mp hyEr).1, mem_sdiff.mpr ⟨(mem_erase.mp hyEr).2, fun hyT1 => ?_⟩⟩
        have hyR : y ∈ ReachNoZ := (mem_insert.mp hyT1).resolve_left hyZ
        exact hClosedNoZ Lblk (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => hLblkNotT1 (e ▸ mem_insert_self Z _), hLblkA⟩,
          fun h => hLblkNotT1 (mem_insert_of_mem h)⟩) y hyR hyE
    have hTargetsLt : ((A.erase Lblk).filter (AccessTree.edge G U1 c1 Lblk)).card < b := by
      have h1 := (card_le_card hTargetsSub).trans (card_insert_le _ _)
      rw [card_erase_of_mem hLblkMem] at h1
      have hpos : 1 ≤ (A \ T1).card := card_pos.mpr ⟨Lblk, hLblkMem⟩
      have := st1.hb; omega
    have hAS : A ≠ {S} := fun e => by rw [e] at hX; simp at hX
    rcases localTestOnTerminal G (hB := hB) st1 hd hStruct1
        (Or.inr ⟨mem_erase.mpr ⟨hLblkNeS, hLblkA⟩, hT2eqA ▸ ht2, hLblkLeaf⟩) oracle with hex | hne
    · exact Or.inl hex
    · exfalso
      obtain ⟨hexh⟩ := hne
      rw [ite_eq_right hAS] at hexh
      have hOut : b ≤ ((A.erase Lblk).filter (AccessTree.edge G U1 c1 Lblk)).card :=
        (pressure_of_exhaust G st1 hd (mem_erase.mpr ⟨hLblkNeS, hLblkA⟩) hexh).2.2
      omega

/-- **Helper-group terminality check & persistent update (`updateHelperEnv`)**:
Given a new legal `(c1, D1)` obtained by modifying ONLY ONE helper `H ∈ env.Hs` and `D`,
EITHER returns a valid `PhaseExit` (`calls ≤ 1`), OR updates `env` to `(c1, D1)` keeping `(S, X, Hs, omitW)` fixed! -/
theorem updateHelperEnv {V D1 : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {c1 : Fin n → Fin r} {H : Fin r}
    (env : HelperEnv G V A b s) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hH : H ∈ env.Hs)
    (st1 : PhaseState G V A env.S b s c1 D1)
    (hStruct1 : (b = 2 → IsBipartiteOn G D1) ∧ (3 ≤ b → IsClean G D1 b))
    (hOtherEq : ∀ k ∈ A.erase H, colorClassOn (V \ D1) c1 k = colorClassOn (V \ env.D) env.c k)
    (hMovKeep : movable G (V \ env.D) env.c A H ⊆ colorClassOn (V \ D1) c1 H)
    (oracle : 3 ≤ b → DivOracle n b) :
    (∃ (ex : PhaseExit n r) (calls : ℕ), ex.Valid G V A s ∧ calls ≤ 1) ∨
    Nonempty { env1 : HelperEnv G V A b s //
      env1.S = env.S ∧ env1.c = c1 ∧ env1.D = D1 ∧ env1.X = env.X ∧
      env1.Hs = env.Hs ∧ env1.omitW = env.omitW } := by
  set U := V \ env.D
  set U1 := V \ D1
  have hOmitFixed1 : ∀ H' ∈ env.Hs, ∀ w, env.omitW H' = some w →
      w ∈ colorClassOn U1 c1 H' ∧ ∃ k ∈ A \ insert env.X env.Hs, ∀ u ∈ colorClassOn U1 c1 k, ¬ G.Adj w u := by
    intro H' hH' w hom
    obtain ⟨hwH', k, hkOut, hwmiss⟩ := env.hOmitFixed H' hH' w hom
    have hwIn1 : w ∈ colorClassOn U1 c1 H' := by
      by_cases hEq : H' = H
      · subst H'; exact hMovKeep (env.omit_movable G hH' hom)
      · rw [hOtherEq H' (mem_erase.mpr ⟨hEq, mem_of_mem_erase (env.hHs hH')⟩)]; exact hwH'
    have hkNeH : k ≠ H := fun e => (mem_sdiff.mp hkOut).2 (e ▸ mem_insert_of_mem hH)
    have hkEq : colorClassOn U1 c1 k = colorClassOn U env.c k :=
      hOtherEq k (mem_erase.mpr ⟨hkNeH, (mem_sdiff.mp hkOut).1⟩)
    exact ⟨hwIn1, k, hkOut, fun u hu => hwmiss u (hkEq ▸ hu)⟩
  have hOsetsSub1 : ∀ T ∈ env.Osets, ∀ u ∈ T,
      u ∈ U1 ∧ (c1 u ∉ insert env.X env.Hs ∨ ∃ H' ∈ env.Hs, env.omitW H' = some u) := by
    intro T hT u hu
    obtain ⟨huU, huProp⟩ := env.hOsetsSub T hT u hu
    rcases huProp with hnot | ⟨H', hH', hom⟩
    · have hcuA : env.c u ∈ A := env.st.colA u huU
      have hcuNeH : env.c u ≠ H := fun e => hnot (e ▸ mem_insert_of_mem hH)
      have huIn1 : u ∈ colorClassOn U1 c1 (env.c u) := by
        rw [hOtherEq (env.c u) (mem_erase.mpr ⟨hcuNeH, hcuA⟩)]
        exact mem_filter.mpr ⟨huU, rfl⟩
      exact ⟨(mem_filter.mp huIn1).1, Or.inl ((mem_filter.mp huIn1).2.symm ▸ hnot)⟩
    · have huIn1 : u ∈ colorClassOn U1 c1 H' := (hOmitFixed1 H' hH' u hom).1
      exact ⟨(mem_filter.mp huIn1).1, Or.inr ⟨H', hH', hom⟩⟩
  have hXeq : colorClassOn U1 c1 env.X = colorClassOn U env.c env.X :=
    hOtherEq env.X (mem_erase.mpr ⟨fun e => env.hXnotHs (e ▸ hH), mem_of_mem_erase env.hX⟩)
  obtain ⟨tH, htH, hHleaf⟩ := env.hAllTerm H (mem_insert_of_mem hH)
  have htH1 : Valid A env.S (AccessTree.edge G U1 c1) tH :=
    tree_preserved_one_helper G htH hHleaf hOtherEq hMovKeep
  cases env.mode with
  | direct t ht hNoIn =>
    have ht1 : Valid A env.S (AccessTree.edge G U1 c1) t :=
      tree_preserved_one_helper G ht (hNoIn H (mem_insert_of_mem hH)) hOtherEq hMovKeep
    right
    exact ⟨⟨⟨env.S, c1, D1, env.X, env.Hs, env.omitW, env.Osets, st1, hStruct1,
      env.hX, env.hHs, env.hXnotHs, env.hHge, hOmitFixed1, env.hOsetsCard, env.hOsetsDisj,
      hOsetsSub1, fun x hx => env.hOsetsHit x (hXeq ▸ hx),
      HelperMode.direct t ht1 hNoIn, fun Z hZ => ⟨t, ht1, hNoIn Z hZ⟩⟩,
      rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | group tO P Lstar oP oL hHcard hP hL hPL hoP hoL htO hExitP hExitL =>
    set O := A \ insert env.X env.Hs
    have hOeq : ∀ k ∈ O, colorClassOn U1 c1 k = colorClassOn U env.c k := fun k hk =>
      hOtherEq k (mem_erase.mpr ⟨fun e => (mem_sdiff.mp hk).2 (e ▸ mem_insert_of_mem hH), (mem_sdiff.mp hk).1⟩)
    have hEdgePres : ∀ z ∈ A, ∀ y ∈ O, AccessTree.edge G U env.c z y → AccessTree.edge G U1 c1 z y := by
      intro z hzA y hyO hE
      obtain ⟨u, hne, huz, humiss⟩ := (AccessTree.edge_iff G U env.c z y).mp hE
      apply (AccessTree.edge_iff G U1 c1 z y).mpr
      refine ⟨u, hne, ?_, fun w hw => humiss w ((hOeq y hyO) ▸ hw)⟩
      by_cases hzH : z = H
      · subst z; exact hMovKeep (mem_filter.mpr ⟨huz, y, (mem_sdiff.mp hyO).1, hne.symm, humiss⟩)
      · rw [hOtherEq z (mem_erase.mpr ⟨hzH, hzA⟩)]; exact huz
    have hXHsSub : insert env.X env.Hs ⊆ A := insert_subset (mem_of_mem_erase env.hX)
      (Subset.trans env.hHs (erase_subset _ _))
    have htO1 : Valid O env.S (AccessTree.edge G U1 c1) tO :=
      ⟨htO.1, fun z hz => let ⟨hp, hE, hlt⟩ := htO.2 z hz
        ⟨hp, hEdgePres z (mem_sdiff.mp (mem_of_mem_erase hz)).1 (tO.parent z) hp hE, hlt⟩⟩
    have hExitP1 : AccessTree.edge G U1 c1 P oP := hEdgePres P (hXHsSub hP) oP hoP hExitP
    have hExitL1 : AccessTree.edge G U1 c1 Lstar oL := hEdgePres Lstar (hXHsSub hL) oL hoL hExitL
    rcases checkGroupModeTerminality G (hB := hB) st1 hd hStruct1 env.hX env.hHs env.hXnotHs
        hHcard hP hL hPL hoP hoL htO1 hExitP1 hExitL1 htH1 oracle with hex | hAllOk
    · exact Or.inl hex
    · right
      exact ⟨⟨⟨env.S, c1, D1, env.X, env.Hs, env.omitW, env.Osets, st1, hStruct1,
        env.hX, env.hHs, env.hXnotHs, env.hHge, hOmitFixed1, env.hOsetsCard, env.hOsetsDisj,
        hOsetsSub1, fun x hx => env.hOsetsHit x (hXeq ▸ hx),
        HelperMode.group tO P Lstar oP oL hHcard hP hL hPL hoP hoL htO1 hExitP1 hExitL1,
        hAllOk⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩


/-! ### 5. Lemma 9.6 (`initHelperEnv_fn`): Computable initial `HelperState` for `a ≥ b + 2` -/
/-- Helper: build a Case-1 `HelperEnv` directly from a tree `t` with `≥ b + 1` leaves
where `X0` points only to `t.parent X0` among `internal A S t`. -/
private def makeCase1Env {V D : Finset (Fin n)} {A : Finset (Fin r)} {S X0 : Fin r}
    {c : Fin n → Fin r} {t : Tree r}
    (st : PhaseState G V A S b s c D)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (ht : Valid A S (AccessTree.edge G (V \ D) c) t)
    (hX0 : X0 ∈ A.erase S) (hX0leaf : X0 ∉ internal A S t)
    (hX0par : t.parent X0 ∈ internal A S t)
    (hX0uniq : ∀ y ∈ internal A S t, AccessTree.edge G (V \ D) c X0 y → y = t.parent X0)
    (hLge : b + 1 ≤ ((A.erase S).filter (· ∉ internal A S t)).card) :
    HelperEnv G V A b s := by
  set U := V \ D
  set Leaves := (A.erase S).filter (· ∉ internal A S t)
  set Hs := Leaves.erase X0
  set IntRest := (internal A S t).erase (t.parent X0)
  have hX0inL : X0 ∈ Leaves := mem_filter.mpr ⟨hX0, hX0leaf⟩
  have hHsSub : Hs ⊆ A.erase S := Subset.trans (erase_subset _ _) (filter_subset _ _)
  have hHge : b ≤ Hs.card := by rw [card_erase_of_mem hX0inL]; omega
  have hIntSubA : internal A S t ⊆ A := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy; exact (ht.2 z hz).1
  have hSInt : S ∈ internal A S t := by
    obtain ⟨z, hz, hmin⟩ := exists_min_image (A.erase S) t.rank ⟨X0, hX0⟩
    have hpA := (ht.2 z hz).1; have hplt := (ht.2 z hz).2.2
    have hpS : t.parent z = S := by
      by_contra hne; have := hmin (t.parent z) (mem_erase.mpr ⟨hne, hpA⟩); omega
    exact mem_image.mpr ⟨z, hz, hpS⟩
  have hX0hit : ∀ x ∈ colorClassOn U c X0, ∀ k ∈ IntRest, ∃ y ∈ colorClassOn U c k, G.Adj x y := fun x hx k hk => by
    by_contra hno; push Not at hno
    have hE : AccessTree.edge G U c X0 k := (AccessTree.edge_iff G U c X0 k).mpr
      ⟨x, fun e => hX0leaf (e ▸ mem_of_mem_erase hk), hx, hno⟩
    exact (mem_erase.mp hk).1 (hX0uniq k (mem_of_mem_erase hk) hE)
  have hX0ne : (colorClassOn U c X0).Nonempty := card_pos.mp (by
    have h1 : (colorClassOn U c X0).card = s := st.full X0 hX0
    have h2 : (colorClassOn U c S).card + 1 = s := st.short; omega)
  have hInj : Set.InjOn (fun k => colorClassOn U c k) (IntRest : Set (Fin r)) := fun k1 hk1 k2 hk2 heq => by
    dsimp only at heq
    obtain ⟨x0, hx0⟩ := hX0ne
    obtain ⟨y, hy1, _⟩ := hX0hit x0 hx0 k1 hk1
    have hy2 : y ∈ colorClassOn U c k2 := heq ▸ hy1
    exact (mem_filter.mp hy1).2.symm.trans (mem_filter.mp hy2).2
  set Osets := IntRest.image (fun k => colorClassOn U c k)
  have hIntCard : (internal A S t).card + Leaves.card = A.card := by
    have hpart : A = internal A S t ∪ Leaves := by
      ext k; simp only [Leaves, mem_union, mem_filter, mem_erase]
      constructor
      · intro hkA
        by_cases hkI : k ∈ internal A S t; exact Or.inl hkI
        exact Or.inr ⟨⟨fun e => hkI (e ▸ hSInt), hkA⟩, hkI⟩
      · rintro (hkI | ⟨⟨_, hkA⟩, _⟩); exact hIntSubA hkI; exact hkA
    have hdisj : Disjoint (internal A S t) Leaves :=
      Finset.disjoint_left.mpr fun k hkI hkL => (mem_filter.mp hkL).2 hkI
    rw [← card_union_of_disjoint hdisj, ← hpart]
  have hOsetsCard : Osets.card = A.card - Hs.card - 2 := by
    rw [card_image_of_injOn hInj, card_erase_of_mem hX0par, card_erase_of_mem hX0inL]
    have hposI : 1 ≤ (internal A S t).card := card_pos.mpr ⟨t.parent X0, hX0par⟩
    have hposL : 1 ≤ Leaves.card := card_pos.mpr ⟨X0, hX0inL⟩
    omega
  have hOsetsDisj : Set.PairwiseDisjoint (Osets : Set (Finset (Fin n))) id := by
    intro T1 hT1 T2 hT2 hne
    obtain ⟨k1, _, rfl⟩ := mem_image.mp hT1
    obtain ⟨k2, _, rfl⟩ := mem_image.mp hT2
    have hk12 : k1 ≠ k2 := fun e => hne (e ▸ rfl)
    exact Finset.disjoint_left.mpr fun u hu1 hu2 => hk12 ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
  have hInsEq : insert X0 Hs = Leaves := insert_erase hX0inL
  refine ⟨S, c, D, X0, Hs, fun _ => none, Osets, st, hStruct, hX0, hHsSub, notMem_erase _ _, hHge,
    fun _ _ _ h => by simp at h, hOsetsCard, hOsetsDisj, ?_, ?_,
    HelperMode.direct t ht (fun Z hZ => (mem_filter.mp (show Z ∈ Leaves from hInsEq ▸ hZ)).2),
    fun Z hZ => ⟨t, ht, (mem_filter.mp (show Z ∈ Leaves from hInsEq ▸ hZ)).2⟩⟩
  · intro T hT u hu
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hT
    refine ⟨(mem_filter.mp hu).1, Or.inl fun hIn => ?_⟩
    rw [hInsEq, (mem_filter.mp hu).2] at hIn
    exact (mem_filter.mp hIn).2 (mem_of_mem_erase hk)
  · intro x hx T hT
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hT
    exact hX0hit x hx k hk


def findCase2a (U : Finset (Fin n)) (c : Fin n → Fin r)
    (F O : Finset (Fin r)) : Option (Fin r × Fin r) :=
  (F.sort (· ≤ ·)).findSome? fun Lstar =>
    (O.sort (· ≤ ·)).findSome? fun oL =>
      if AccessTree.edge G U c Lstar oL then some (Lstar, oL) else none

def findMissD (U D : Finset (Fin n)) (A : Finset (Fin r)) (c' : Fin n → Fin r) :
    Option (Fin n × Fin r) :=
  (D.sort (· ≤ ·)).findSome? fun y =>
    (A.sort (· ≤ ·)).findSome? fun J =>
      if ∀ u ∈ colorClassOn U c' J, ¬ G.Adj y u then some (y, J) else none

/-- Computable Lemma 9.6 (`lem:helpers`) initializer: for `a ≥ b + 2`, returns either
`Sum.inl (ex, ot)` (`ex.Valid G V A s ∧ OracleTreeOk b D.card s ot`) or a valid `HelperState`. -/
def initHelperEnv_fn (V D : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S : Fin r) (c : Fin n → Fin r) (t0 : Tree r) (hb : 2 ≤ b)
    (oracle : 3 ≤ b → DivOracle n b) :
    Sum (PhaseExit n r × Option FixedSchedule.CallTree) (HelperState n r) :=
  let U := V \ D
  let res := route A S (AccessTree.edge G U c) A.card t0
  let t := res.1
  let X0 := res.2.1
  match testAllLeavesLocal_fn G (s := s) V D A hB S t c hb oracle with
  | some exOt => Sum.inl exOt
  | none =>
    let F := (A.erase S).filter (· ∉ internal A S t)
    if b + 1 ≤ F.card then
      Sum.inr ⟨S, c, D, X0, F.erase X0, fun _ => none, .direct t, fun _ => t⟩
    else
      let P := t.parent X0
      let O := (internal A S t).erase P
      match findCase2a G U c F O with
      | some (Lstar, oL) =>
        let Hs := (insert P F).erase X0
        match checkGroupModeTerminality_fn G (s := s) V D A hB S X0 Hs c hb t t oracle with
        | Sum.inl exOt => Sum.inl exOt
        | Sum.inr treeOf' =>
          Sum.inr ⟨S, c, D, X0, Hs, fun _ => none, .group t P Lstar (t.parent P) oL, treeOf'⟩
      | none =>
        let t1 : Tree r := ⟨fun z => if z ∈ F then P else t.parent z,
          fun z => if z ∈ F then t.rank P + 1 else t.rank z⟩
        match CompUtil.findFinset (O.erase S) (fun q => q ∉ internal A S t1) with
        | some _ =>
          let res2 := route A S (AccessTree.edge G U c) A.card t1
          match testAllLeavesLocal_fn G (s := s) V D A hB S res2.1 c hb oracle with
          | some exOt => Sum.inl exOt
          | none =>
            let F2 := (A.erase S).filter (· ∉ internal A S res2.1)
            Sum.inr ⟨S, c, D, res2.2.1, F2.erase res2.2.1, fun _ => none, .direct res2.1, fun _ => res2.1⟩
        | none =>
          let sh := shiftAlongTree_fn G U S t P c
          let c' := sh.1
          let wEntOpt := sh.2.1
          let tRev := sh.2.2.1
          let t' : Tree r := ⟨fun z => if z ∈ F then P else tRev.parent z,
            fun z => if z ∈ F then tRev.rank P + 1 else tRev.rank z⟩
          match findMissD G U D A c' with
          | some (y, J) =>
            let bal := balanceDel_of_local_fn G D b s hb y oracle
            let c'' := if J = P then c' else (shiftAlongTree_fn G U P t' J c').1
            let c2 := Function.update c'' y J
            Sum.inl (PhaseExit.equal (mergeColor (D.erase y) A hB c2 bal.1), bal.2)
          | none =>
            let Hs := insert S (F.erase X0)
            let omitW : Fin r → Option (Fin n) := fun k => if k = S then wEntOpt else none
            Sum.inr ⟨P, c', D, X0, Hs, omitW, .direct t', fun _ => t'⟩

set_option maxHeartbeats 2400000 in
theorem initHelperEnv_fn_spec {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S : Fin r} {c : Fin n → Fin r} {t0 : Tree r}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (hAge : b + 2 ≤ A.card) (ht0 : Valid A S (AccessTree.edge G (V \ D) c) t0)
    (oracle : 3 ≤ b → DivOracle n b) :
    match initHelperEnv_fn G (s := s) V D A hB S c t0 st.hb oracle with
    | Sum.inl (ex, ot) => ex.Valid G V A s ∧ OracleTreeOk b D.card s ot
    | Sum.inr hs => hs.Valid G V A b s ∧ hs.D = D := by
  set U := V \ D
  have hA2 : 2 ≤ A.card := by have := st.hb; omega
  have hIntLt0 : (internal A S t0).card < A.card := by
    have h1 : (internal A S t0).card ≤ (A.erase S).card := card_image_le
    rw [card_erase_of_mem st.hSA] at h1; omega
  set res := route A S (AccessTree.edge G U c) A.card t0
  obtain ⟨ht, hX0, hX0leaf, hX0par, hX0uniq, _⟩ := leaves A S (AccessTree.edge G U c) hA2 t0 ht0
  obtain ⟨hX0deep, _⟩ := route_deepest_and_mono A S (AccessTree.edge G U c) hA2 A.card t0 ht0 hIntLt0
  set t := res.1
  set X0 := res.2.1
  have htl := testAllLeavesLocal_fn_spec G (hB := hB) st hd hStruct ht hX0 hX0leaf hX0uniq oracle
  unfold initHelperEnv_fn
  dsimp only
  cases htlRes : testAllLeavesLocal_fn G (s := s) V D A hB S t c st.hb oracle with
  | some exOt =>
    rw [htlRes] at htl; exact htl
  | none =>
    rw [htlRes] at htl; dsimp only
    obtain ⟨hall, hLgeB, _⟩ := htl
    set F := (A.erase S).filter (· ∉ internal A S t)
    by_cases hCase1 : b + 1 ≤ F.card
    · rw [ite_eq_left hCase1]; dsimp only
      set env1 := makeCase1Env G st hStruct ht hX0 hX0leaf hX0par hX0uniq hCase1
      have hX0inF : X0 ∈ F := mem_filter.mpr ⟨hX0, hX0leaf⟩
      have hInsEq : insert X0 (F.erase X0) = F := insert_erase hX0inF
      have hNoIn : ∀ Z ∈ insert X0 (F.erase X0), Z ∉ internal A S t := fun Z hZ =>
        (mem_filter.mp (show Z ∈ F from hInsEq ▸ hZ)).2
      exact ⟨⟨⟨⟨env1, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ⟨ht, hNoIn⟩, fun Z hZ => ⟨ht, hNoIn Z hZ⟩⟩, rfl⟩
    · rw [ite_eq_right hCase1]
      have hFcard : F.card = b := by omega
      set P := t.parent X0
      have hIntSubA : internal A S t ⊆ A := fun y hy => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hy; exact (ht.2 z hz).1
      have hSInt : S ∈ internal A S t := by
        obtain ⟨z, hz, hmin⟩ := exists_min_image (A.erase S) t.rank ⟨X0, hX0⟩
        have hpA := (ht.2 z hz).1; have hplt := (ht.2 z hz).2.2
        have hpS : t.parent z = S := by
          by_contra hne; have := hmin (t.parent z) (mem_erase.mpr ⟨hne, hpA⟩); omega
        exact mem_image.mpr ⟨z, hz, hpS⟩
      have hIntCard : (internal A S t).card + F.card = A.card := by
        have hpart : A = internal A S t ∪ F := by
          ext k; simp only [F, mem_union, mem_filter, mem_erase]
          constructor
          · intro hkA; by_cases hkI : k ∈ internal A S t; exact Or.inl hkI
            exact Or.inr ⟨⟨fun e => hkI (e ▸ hSInt), hkA⟩, hkI⟩
          · rintro (hkI | ⟨⟨_, hkA⟩, _⟩); exact hIntSubA hkI; exact hkA
        have hdisj : Disjoint (internal A S t) F := Finset.disjoint_left.mpr fun k hkI hkF => (mem_filter.mp hkF).2 hkI
        rw [← card_union_of_disjoint hdisj, ← hpart]
      have hIntGe2 : 2 ≤ (internal A S t).card := by omega
      -- Since `P = deepest A S t` and `|internal| ≥ 2`, `P ≠ S`!
      have hPneS : P ≠ S := by
        have hne : ((internal A S t).erase S).Nonempty := card_pos.mp (by rw [card_erase_of_mem hSInt]; omega)
        obtain ⟨z, hz⟩ := hne
        have hlt : t.rank S < t.rank z := root_rank_lt ht z (mem_erase.mpr ⟨(mem_erase.mp hz).1, hIntSubA (mem_of_mem_erase hz)⟩)
        have hle : t.rank z ≤ t.rank P := by
          rw [hX0deep]; exact (deepest_spec A S t st.hSA hA2).2 z (mem_of_mem_erase hz)
        intro e; rw [e] at hle; omega
      have hPA : P ∈ A := hIntSubA hX0par
      have hPnotF : P ∉ F := fun h => (mem_filter.mp h).2 hX0par
      have hX0inF : X0 ∈ F := mem_filter.mpr ⟨hX0, hX0leaf⟩
      set O := (internal A S t).erase P
      have hSO : S ∈ O := mem_erase.mpr ⟨hPneS.symm, hSInt⟩
      have hOeq : O = A \ insert P F := by
        ext k; simp only [O, F, mem_erase, mem_sdiff, mem_insert, mem_filter]
        constructor
        · rintro ⟨hkP, hkI⟩; exact ⟨hIntSubA hkI, by rintro (rfl | ⟨_, hnot⟩); exact hkP rfl; exact hnot hkI⟩
        · rintro ⟨hkA, hnot⟩
          have hkP : k ≠ P := fun e => hnot (Or.inl e)
          have hkI : k ∈ internal A S t := by
            by_contra hno
            have hkS : k ≠ S := fun e => hno (e ▸ hSInt)
            exact hnot (Or.inr ⟨⟨hkS, hkA⟩, hno⟩)
          exact ⟨hkP, hkI⟩
      -- `t` routes `O` inside `O` to `S`!
      have htO : Valid O S (AccessTree.edge G U c) t := by
        refine ⟨hSO, fun z hz => ?_⟩
        obtain ⟨hzS, hzO⟩ := mem_erase.mp hz
        obtain ⟨hpA, hE, hlt⟩ := ht.2 z (mem_erase.mpr ⟨hzS, hIntSubA (mem_of_mem_erase hzO)⟩)
        have hpInt : t.parent z ∈ internal A S t := mem_image.mpr ⟨z, mem_erase.mpr ⟨hzS, hIntSubA (mem_of_mem_erase hzO)⟩, rfl⟩
        have hpNeP : t.parent z ≠ P := by
          intro e
          have hle : t.rank z ≤ t.rank P := by
            rw [hX0deep]; exact (deepest_spec A S t st.hSA hA2).2 z (mem_of_mem_erase hzO)
          rw [e] at hlt; omega
        exact ⟨mem_erase.mpr ⟨hpNeP, hpInt⟩, hE, hlt⟩
      have hX0hitO : ∀ x ∈ colorClassOn U c X0, ∀ k ∈ O, ∃ y ∈ colorClassOn U c k, G.Adj x y := fun x hx k hk => by
        by_contra hno; push Not at hno
        have hE : AccessTree.edge G U c X0 k := (AccessTree.edge_iff G U c X0 k).mpr
          ⟨x, fun e => hX0leaf (e ▸ mem_of_mem_erase hk), hx, hno⟩
        exact (mem_erase.mp hk).1 (hX0uniq k (mem_of_mem_erase hk) hE)
      cases h2a : findCase2a G U c F O with
      | some Lo =>
        rcases Lo with ⟨Lstar, oL⟩
        dsimp only
        unfold findCase2a at h2a
        obtain ⟨L', hL'mem, hL'res⟩ := List.exists_of_findSome?_eq_some h2a
        have hL'F : L' ∈ F := (Finset.mem_sort (· ≤ ·)).mp hL'mem
        obtain ⟨o', ho'mem, ho'res⟩ := List.exists_of_findSome?_eq_some hL'res
        have ho'O : o' ∈ O := (Finset.mem_sort (· ≤ ·)).mp ho'mem
        split_ifs at ho'res with hExitL'
        simp only [Option.some.injEq, Prod.mk.injEq] at ho'res
        have hLstarF : Lstar ∈ F := ho'res.1 ▸ hL'F
        have hoL : oL ∈ O := ho'res.2 ▸ ho'O
        have hExitL : AccessTree.edge G U c Lstar oL := ho'res.1 ▸ ho'res.2 ▸ hExitL'
        set Hs := (insert P F).erase X0
        have hInsEq : insert X0 Hs = insert P F := insert_erase (mem_insert_of_mem hX0inF)
        have hHsSub : Hs ⊆ A.erase S := fun k hk => by
          obtain ⟨_, hkPF⟩ := mem_erase.mp hk
          rcases mem_insert.mp hkPF with rfl | hkF
          · exact mem_erase.mpr ⟨hPneS, hPA⟩
          · exact (mem_filter.mp hkF).1
        have hHcard : Hs.card = b := by
          rw [card_erase_of_mem (mem_insert_of_mem hX0inF), card_insert_of_notMem hPnotF, hFcard]; omega
        have hPErS : P ∈ A.erase S := mem_erase.mpr ⟨hPneS, hPA⟩
        have hoP : t.parent P ∈ O := by
          have hpInt : t.parent P ∈ internal A S t := mem_image.mpr ⟨P, hPErS, rfl⟩
          have hpNeP : t.parent P ≠ P := fun e => by have := (ht.2 P hPErS).2.2; rw [e] at this; omega
          exact mem_erase.mpr ⟨hpNeP, hpInt⟩
        have hExitP : AccessTree.edge G U c P (t.parent P) := (ht.2 P hPErS).2.1
        have hOeq' : O = A \ insert X0 Hs := by rw [hInsEq]; exact hOeq
        have hcg := checkGroupModeTerminality_fn_spec G (hB := hB) st hd hStruct hX0 hHsSub (notMem_erase _ _)
          hHcard (hInsEq ▸ mem_insert_self P F) (hInsEq ▸ mem_insert_of_mem hLstarF)
          (fun (e : P = Lstar) => hPnotF (e ▸ hLstarF)) (hOeq' ▸ hoP) (hOeq' ▸ hoL) (hOeq' ▸ htO)
          hExitP hExitL ht oracle
        cases hcgRes : checkGroupModeTerminality_fn G (s := s) V D A hB S X0 Hs c st.hb t t oracle with
        | inl exOt => rw [hcgRes] at hcg; exact hcg
        | inr treeOf' =>
          rw [hcgRes] at hcg; dsimp only
          have hAllOk : ∀ Z ∈ insert X0 Hs, ∃ tZ : Tree r,
              Valid A S (AccessTree.edge G U c) tZ ∧ Z ∉ internal A S tZ :=
            fun Z hZ => ⟨treeOf' Z, hcg Z hZ⟩
          have hX0ne : (colorClassOn U c X0).Nonempty := card_pos.mp (by
            have h1 : (colorClassOn U c X0).card = s := st.full X0 hX0
            have h2 : (colorClassOn U c S).card + 1 = s := st.short; omega)
          have hInj : Set.InjOn (fun k => colorClassOn U c k) ((O.erase S) : Set (Fin r)) := fun k1 hk1 k2 hk2 heq => by
            dsimp only at heq
            obtain ⟨x0, hx0⟩ := hX0ne
            obtain ⟨y, hy1, _⟩ := hX0hitO x0 hx0 k1 (mem_of_mem_erase hk1)
            have hy2 : y ∈ colorClassOn U c k2 := heq ▸ hy1
            exact (mem_filter.mp hy1).2.symm.trans (mem_filter.mp hy2).2
          set Osets := (O.erase S).image (fun k => colorClassOn U c k)
          have hOsetsCard : Osets.card = A.card - Hs.card - 2 := by
            rw [card_image_of_injOn hInj, card_erase_of_mem hSO, card_erase_of_mem hX0par, hHcard]; omega
          have hOsetsDisj : Set.PairwiseDisjoint (Osets : Set (Finset (Fin n))) id := by
            intro T1 hT1 T2 hT2 hne
            obtain ⟨k1, _, rfl⟩ := mem_image.mp hT1
            obtain ⟨k2, _, rfl⟩ := mem_image.mp hT2
            exact Finset.disjoint_left.mpr fun u hu1 hu2 =>
              (fun (e : k1 = k2) => hne (e ▸ rfl)) ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
          let env2a : HelperEnv G V A b s := by
            refine ⟨S, c, D, X0, Hs, fun _ => none, Osets, st, hStruct, hX0, hHsSub, notMem_erase _ _,
              hHcard.ge, fun _ _ _ h => by simp at h, hOsetsCard, hOsetsDisj, ?_, ?_,
              HelperMode.group t P Lstar (t.parent P) oL hHcard (hInsEq ▸ mem_insert_self P F)
                (hInsEq ▸ mem_insert_of_mem hLstarF) (fun e => hPnotF (e ▸ hLstarF))
                (hOeq' ▸ hoP) (hOeq' ▸ hoL) (hOeq' ▸ htO) hExitP hExitL, hAllOk⟩
            · intro T hT u hu
              obtain ⟨k, hk, rfl⟩ := mem_image.mp hT
              have hkO : k ∈ A \ insert X0 Hs := hOeq' ▸ mem_of_mem_erase hk
              exact ⟨(mem_filter.mp hu).1, Or.inl ((mem_filter.mp hu).2.symm ▸ (mem_sdiff.mp hkO).2)⟩
            · intro x hx T hT
              obtain ⟨k, hk, rfl⟩ := mem_image.mp hT
              exact hX0hitO x hx k (mem_of_mem_erase hk)
          exact ⟨⟨⟨⟨env2a, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
            ⟨hHcard, hInsEq ▸ mem_insert_self P F, hInsEq ▸ mem_insert_of_mem hLstarF,
             fun e => hPnotF (e ▸ hLstarF), hOeq' ▸ hoP, hOeq' ▸ hoL, hOeq' ▸ htO, hExitP, hExitL⟩, hcg⟩, rfl⟩
      | none =>
        dsimp only
        have hCase2a : ∀ Lstar ∈ F, ∀ oL ∈ O, ¬ AccessTree.edge G U c Lstar oL := by
          intro Lstar hLF oL hoL hE
          unfold findCase2a at h2a
          have h1 := List.findSome?_eq_none_iff.mp h2a Lstar ((Finset.mem_sort (· ≤ ·)).mpr hLF)
          have h2 := List.findSome?_eq_none_iff.mp h1 oL ((Finset.mem_sort (· ≤ ·)).mpr hoL)
          simp [hE] at h2
        have hFtoP : ∀ L ∈ F, AccessTree.edge G U c L P := fun L hLF => by
          have hLout : b ≤ ((A.erase L).filter (AccessTree.edge G U c L)).card :=
            (hall L (mem_filter.mp hLF).1 (mem_filter.mp hLF).2).2.2
          have hSub : (A.erase L).filter (AccessTree.edge G U c L) ⊆ (insert P F).erase L := by
            intro y hy
            obtain ⟨hyEr, hyE⟩ := mem_filter.mp hy
            refine mem_erase.mpr ⟨(mem_erase.mp hyEr).1, ?_⟩
            by_contra hyNotPF
            exact hCase2a L hLF y (hOeq.symm ▸ mem_sdiff.mpr ⟨(mem_erase.mp hyEr).2, hyNotPF⟩) hyE
          have hCardEq : ((insert P F).erase L).card = b := by
            rw [card_erase_of_mem (mem_insert_of_mem hLF), card_insert_of_notMem hPnotF, hFcard]; omega
          have hEq : (A.erase L).filter (AccessTree.edge G U c L) = (insert P F).erase L :=
            eq_of_subset_of_card_le hSub (by omega)
          have hPmem : P ∈ (A.erase L).filter (AccessTree.edge G U c L) := by
            rw [hEq]; exact mem_erase.mpr ⟨fun e => hPnotF (e ▸ hLF), mem_insert_self P F⟩
          exact (mem_filter.mp hPmem).2
        -- Reattach all leaves in `F` directly to `P`!
        let t1 : Tree r := ⟨fun z => if z ∈ F then P else t.parent z,
          fun z => if z ∈ F then t.rank P + 1 else t.rank z⟩
        have ht1 : Valid A S (AccessTree.edge G U c) t1 := by
          refine ⟨st.hSA, fun z hz => ?_⟩
          by_cases hzF : z ∈ F
          · refine ⟨by simp [t1, hzF, hPA], by simp [t1, hzF, hFtoP z hzF], ?_⟩
            simp only [t1, ite_eq_left hzF, ite_eq_right hPnotF]; omega
          · obtain ⟨hpA, hE, hlt⟩ := ht.2 z hz
            have hpNotF : t.parent z ∉ F := fun h => (mem_filter.mp h).2 (mem_image.mpr ⟨z, hz, rfl⟩)
            refine ⟨by simp [t1, hzF, hpA], by simp [t1, hzF, hE], ?_⟩
            simp only [t1, ite_eq_right hzF, ite_eq_right hpNotF]; exact hlt
        cases hEx : CompUtil.findFinset (O.erase S) (fun q => q ∉ internal A S t1) with
        | some q =>
          dsimp only
          obtain ⟨hqO, hqLeaf1⟩ := CompUtil.findFinset_some hEx
          have hIntLt1 : (internal A S t1).card < A.card := by
            have h1 : (internal A S t1).card ≤ (A.erase S).card := card_image_le
            rw [card_erase_of_mem st.hSA] at h1; omega
          set res2 := route A S (AccessTree.edge G U c) A.card t1
          obtain ⟨ht2, hX2, hX2leaf, hX2par, hX2uniq, _⟩ := leaves A S (AccessTree.edge G U c) hA2 t1 ht1
          obtain ⟨_, hMono2⟩ := route_deepest_and_mono A S (AccessTree.edge G U c) hA2 A.card t1 ht1 hIntLt1
          have htl2 := testAllLeavesLocal_fn_spec G (hB := hB) st hd hStruct ht2 hX2 hX2leaf hX2uniq oracle
          cases htl2Res : testAllLeavesLocal_fn G (s := s) V D A hB S res2.1 c st.hb oracle with
          | some exOt => rw [htl2Res] at htl2; exact htl2
          | none =>
            rw [htl2Res] at htl2; dsimp only
            have hFnotInt1 : ∀ L ∈ F, L ∉ internal A S t1 := fun L hLF hInt => by
              obtain ⟨z, hz, hzp⟩ := mem_image.mp hInt
              by_cases hzF : z ∈ F
              · simp only [t1, ite_eq_left hzF] at hzp; exact hPnotF (hzp ▸ hLF)
              · simp only [t1, ite_eq_right hzF] at hzp
                exact (mem_filter.mp hLF).2 (mem_image.mpr ⟨z, hz, hzp⟩)
            have hSubL2 : insert q F ⊆ (A.erase S).filter (· ∉ internal A S res2.1) := by
              intro z hz
              rcases mem_insert.mp hz with rfl | hzF
              · exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hqO).1, hIntSubA (mem_of_mem_erase (mem_of_mem_erase hqO))⟩,
                  fun h => hqLeaf1 (hMono2 h)⟩
              · exact mem_filter.mpr ⟨(mem_filter.mp hzF).1, fun h => hFnotInt1 z hzF (hMono2 h)⟩
            have hqNotF : q ∉ F := fun h => (mem_filter.mp h).2 (mem_of_mem_erase (mem_of_mem_erase hqO))
            have hL2ge : b + 1 ≤ ((A.erase S).filter (· ∉ internal A S res2.1)).card := by
              have h1 := card_le_card hSubL2
              rw [card_insert_of_notMem hqNotF, hFcard] at h1; omega
            set env2 := makeCase1Env G st hStruct ht2 hX2 hX2leaf hX2par hX2uniq hL2ge
            set F2 := (A.erase S).filter (· ∉ internal A S res2.1)
            have hX2inF2 : res2.2.1 ∈ F2 := mem_filter.mpr ⟨hX2, hX2leaf⟩
            have hIns2 : insert res2.2.1 (F2.erase res2.2.1) = F2 := insert_erase hX2inF2
            have hNoIn2 : ∀ Z ∈ insert res2.2.1 (F2.erase res2.2.1), Z ∉ internal A S res2.1 := fun Z hZ =>
              (mem_filter.mp (show Z ∈ F2 from hIns2 ▸ hZ)).2
            exact ⟨⟨⟨⟨env2, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ⟨ht2, hNoIn2⟩, fun Z hZ => ⟨ht2, hNoIn2 Z hZ⟩⟩, rfl⟩
        | none =>
          dsimp only
          have hExtra : ∀ q ∈ O.erase S, q ∈ internal A S t1 := fun q hq => by
            by_contra hnot; exact CompUtil.findFinset_none hEx q hq hnot
          obtain ⟨wEnt, hwEntEq, hc'A, hc'prop, hc'Pshort, hc'full, ⟨wOut, _, hc'Peq, _⟩,
            hwEntS, hPR, hSR, hRA, hRrk, hRint, hRpar, htRev, hSnotIntR, hWit, hOff, hMid⟩ :=
            shiftAlongTree_fn_spec G st.colA st.proper st.short st.full ht (mem_erase.mpr ⟨hPneS, hPA⟩)
          set sh := shiftAlongTree_fn G U S t P c
          set c' := sh.1
          set wEntOpt := sh.2.1
          set tRev := sh.2.2.1
          set Route := sh.2.2.2
          have hRouteEq : Route = insert P O := by
            apply Subset.antisymm
            · intro z hz
              by_cases hzP : z = P; exact hzP ▸ mem_insert_self P O
              exact mem_insert_of_mem (mem_erase.mpr ⟨hzP, hRint z (mem_erase.mpr ⟨hzP, hz⟩)⟩)
            · by_contra hNotSub
              have hDiffNe : ((insert P O) \ Route).Nonempty := by
                rw [nonempty_iff_ne_empty]; intro hE; exact hNotSub (sdiff_eq_empty_iff_subset.mp hE)
              obtain ⟨q, hqMem, hqMax⟩ := exists_max_image ((insert P O) \ Route) t.rank hDiffNe
              obtain ⟨hqPO, hqNotR⟩ := mem_sdiff.mp hqMem
              have hqNeP : q ≠ P := fun e => hqNotR (e ▸ hPR)
              have hqNeS : q ≠ S := fun e => hqNotR (e ▸ hSR)
              have hqO : q ∈ O.erase S := mem_erase.mpr ⟨hqNeS, (mem_insert.mp hqPO).resolve_left hqNeP⟩
              obtain ⟨z, hzErS, hzp⟩ := mem_image.mp (hExtra q hqO)
              have hzNotF : z ∉ F := fun h => by simp only [t1, ite_eq_left h] at hzp; exact hqNeP hzp.symm
              simp only [t1, ite_eq_right hzNotF] at hzp
              have hzPO : z ∈ insert P O := by
                have hzI : z ∈ internal A S t := by
                  by_contra hno; exact hzNotF (mem_filter.mpr ⟨hzErS, hno⟩)
                by_cases hzP : z = P; exact hzP ▸ mem_insert_self P O
                exact mem_insert_of_mem (mem_erase.mpr ⟨hzP, hzI⟩)
              have hlt : t.rank q < t.rank z := hzp ▸ (ht.2 z hzErS).2.2
              have hzInR : z ∈ Route := by
                by_contra hzNotR
                have := hqMax z (mem_sdiff.mpr ⟨hzPO, hzNotR⟩); omega
              exact hqNotR (hzp ▸ hRpar z (mem_erase.mpr ⟨(mem_erase.mp hzErS).1, hzInR⟩))
          -- Build full reversed tree `t'` on `A` rooted at `P`!
          have hDisjFR : Disjoint F Route := by
            rw [hRouteEq]
            exact Finset.disjoint_left.mpr fun k hkF hkPO => by
              rcases mem_insert.mp hkPO with rfl | hkO
              · exact hPnotF hkF
              · exact (mem_filter.mp hkF).2 (mem_of_mem_erase hkO)
          let t' : Tree r := ⟨fun z => if z ∈ F then P else tRev.parent z,
            fun z => if z ∈ F then tRev.rank P + 1 else tRev.rank z⟩
          have ht' : Valid A P (AccessTree.edge G U c') t' := by
            refine ⟨hPA, fun z hz => ?_⟩
            obtain ⟨hzP, hzA⟩ := mem_erase.mp hz
            by_cases hzF : z ∈ F
            · refine ⟨by simp [t', hzF, hPA], ?_, ?_⟩
              · simp only [t', ite_eq_left hzF]
                obtain ⟨u, hne, huz, humiss⟩ := (AccessTree.edge_iff G U c z P).mp (hFtoP z hzF)
                have hzOff : colorClassOn U c' z = colorClassOn U c z :=
                  hOff z (mem_sdiff.mpr ⟨hzA, Finset.disjoint_left.mp hDisjFR hzF⟩)
                exact (AccessTree.edge_iff G U c' z P).mpr ⟨u, hne, hzOff.symm ▸ huz,
                  fun w hw => humiss w (mem_of_mem_erase (hc'Peq ▸ hw))⟩
              · simp only [t', ite_eq_left hzF, ite_eq_right hPnotF]; omega
            · have hzR : z ∈ Route := by
                rw [hRouteEq]
                by_cases hzI : z ∈ internal A S t
                · exact mem_insert_of_mem (mem_erase.mpr ⟨hzP, hzI⟩)
                · exact (hzF (mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hzI (e ▸ hSInt), hzA⟩, hzI⟩)).elim
              obtain ⟨hpR, hE, hlt⟩ := htRev.2 z (mem_erase.mpr ⟨hzP, hzR⟩)
              have hpNotF : tRev.parent z ∉ F := Finset.disjoint_right.mp hDisjFR hpR
              refine ⟨by simp [t', hzF, hRA hpR], by simp only [t', ite_eq_right hzF]; exact hE, ?_⟩
              simp only [t', ite_eq_right hzF, ite_eq_right hpNotF]; exact hlt
          cases hMd : findMissD G U D A c' with
          | some yJ =>
            rcases yJ with ⟨y, J⟩
            dsimp only
            unfold findMissD at hMd
            obtain ⟨y', hy'mem, hy'res⟩ := List.exists_of_findSome?_eq_some hMd
            have hy'D : y' ∈ D := (Finset.mem_sort (· ≤ ·)).mp hy'mem
            obtain ⟨J', hJ'mem, hJ'res⟩ := List.exists_of_findSome?_eq_some hy'res
            have hJ'A : J' ∈ A := (Finset.mem_sort (· ≤ ·)).mp hJ'mem
            split_ifs at hJ'res with hymiss'
            simp only [Option.some.injEq, Prod.mk.injEq] at hJ'res
            have hyD : y ∈ D := hJ'res.1 ▸ hy'D
            have hJA : J ∈ A := hJ'res.2 ▸ hJ'A
            have hymiss : ∀ u ∈ colorClassOn U c' J, ¬ G.Adj y u := hJ'res.1 ▸ hJ'res.2 ▸ hymiss'
            have hbal := balanceDel_of_local_fn_spec G st.hb st.dcard
              (fun z hz => st.deg_in_D G hd z hz) hStruct hyD oracle
            set bal := balanceDel_of_local_fn G D b s st.hb y oracle
            have hg : IsEqualOn G (D.erase y) b bal.1 := hbal.1
            set g := bal.1
            set c'' : Fin n → Fin r := if J = P then c' else (shiftAlongTree_fn G U P t' J c').1
            have hc''spec : (∀ x ∈ U, c'' x ∈ A) ∧ IsProperOn G U r c'' ∧
                (colorClassOn U c'' J).card + 1 = s ∧
                (∀ k ∈ A.erase J, (colorClassOn U c'' k).card = s) ∧
                ∀ u ∈ colorClassOn U c'' J, ¬ G.Adj y u := by
              by_cases hJP : J = P
              · subst J; simp only [c'', ite_eq_left rfl]; exact ⟨hc'A, hc'prop, hc'Pshort, hc'full, hymiss⟩
              · simp only [c'', ite_eq_right hJP]
                obtain ⟨_, _, hc''A, hc''prop, hc''Jshort, hc''full, ⟨_, _, hc''Jeq, _⟩, _⟩ :=
                  shiftAlongTree_fn_spec G hc'A hc'prop hc'Pshort hc'full ht' (mem_erase.mpr ⟨hJP, hJA⟩)
                exact ⟨hc''A, hc''prop, hc''Jshort, hc''full,
                  fun u hu => hymiss u (mem_of_mem_erase (hc''Jeq ▸ hu))⟩
            obtain ⟨hc''A, hc''prop, hc''Jshort, hc''full, hymiss''⟩ := hc''spec
            let c2 : Fin n → Fin r := Function.update c'' y J
            have hyNotU : y ∉ U := fun h => (mem_sdiff.mp h).2 hyD
            have hVdiff : V \ (D.erase y) = insert y U := by
              ext z; simp only [U, mem_sdiff, mem_insert, mem_erase]
              by_cases hzy : z = y
              · subst z; simp [st.sub hyD]
              · simp [hzy]
            have hc2prop : IsProperOn G (V \ (D.erase y)) r c2 := by
              rw [hVdiff]; intro x hx z hz hxz
              rcases mem_insert.mp hx with hxy' | hxU <;> rcases mem_insert.mp hz with hzy' | hzU
              · subst x; subst z; exact (G.loopless.irrefl _ hxz).elim
              · subst x; have hzy : z ≠ y := (G.ne_of_adj hxz).symm
                simp only [c2, Function.update_self, Function.update_of_ne hzy]
                exact fun e => hymiss'' z (mem_filter.mpr ⟨hzU, e.symm⟩) hxz
              · subst z; have hxy : x ≠ y := G.ne_of_adj hxz
                simp only [c2, Function.update_of_ne hxy, Function.update_self]
                exact fun e => hymiss'' x (mem_filter.mpr ⟨hxU, e⟩) hxz.symm
              · have hxy : x ≠ y := fun e => hyNotU (e ▸ hxU)
                have hzy : z ≠ y := fun e => hyNotU (e ▸ hzU)
                simp only [c2, Function.update_of_ne hxy, Function.update_of_ne hzy]
                exact hc''prop x hxU z hzU hxz
            have hc2A : ∀ z ∈ V \ (D.erase y), c2 z ∈ A := fun z hz => by
              rw [hVdiff] at hz
              rcases mem_insert.mp hz with hzy' | hzU
              · subst z; simp [c2, hJA]
              · have hzy : z ≠ y := fun e => hyNotU (e ▸ hzU)
                simp [c2, Function.update_of_ne hzy]; exact hc''A z hzU
            obtain ⟨hFp, hFA, hFB⟩ := mergeColor_spec G (Subset.trans (erase_subset _ _) st.sub) hc2A hc2prop hg.1
            have hDerc : (D.erase y).card = b * s := by rw [card_erase_of_mem hyD, st.dcard]; omega
            have hgCard : ∀ j : Fin b, (colorClassOn (D.erase y) g j).card = s :=
              equal_class_card G (by have := st.hb; omega) hDerc hg
            refine ⟨⟨hFp, ?_⟩, hbal.2⟩
            have hcard : ∀ k : Fin r, (colorClassOn V (mergeColor (D.erase y) A hB c2 g) k).card = s := fun k => by
              by_cases hkA : k ∈ A
              · rw [hFA k hkA, hVdiff]
                by_cases hkJ : k = J
                · subst k
                  have heq : colorClassOn (insert y U) c2 J = insert y (colorClassOn U c'' J) := by
                    ext z; simp only [colorClassOn, mem_filter, mem_insert, c2]
                    by_cases hzy : z = y
                    · subst z; simp
                    · rw [Function.update_of_ne hzy]; simp [hzy]
                  have hynot' : y ∉ colorClassOn U c'' J := fun h => hyNotU (mem_filter.mp h).1
                  rw [heq, card_insert_of_notMem hynot']; omega
                · have heq : colorClassOn (insert y U) c2 k = colorClassOn U c'' k := by
                    ext z; simp only [colorClassOn, mem_filter, mem_insert, c2]
                    by_cases hzy : z = y
                    · subst z; simp [Ne.symm hkJ, hyNotU]
                    · rw [Function.update_of_ne hzy]; simp [hzy]
                  rw [heq]; exact hc''full k (mem_erase.mpr ⟨hkJ, hkA⟩)
              · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB hkA
                rw [hFB j, hgCard j]
            intro i j; rw [hcard i, hcard j]
          | none =>
            dsimp only
            have hMiss : ∀ y ∈ D, ∀ J ∈ A, ∃ u ∈ colorClassOn U c' J, G.Adj y u := by
              intro y hyD J hJA
              by_contra hno; push Not at hno
              unfold findMissD at hMd
              have h1 := List.findSome?_eq_none_iff.mp hMd y ((Finset.mem_sort (· ≤ ·)).mpr hyD)
              have h2 := List.findSome?_eq_none_iff.mp h1 J ((Finset.mem_sort (· ≤ ·)).mpr hJA)
              rw [ite_eq_left hno] at h2
              cases h2
            have st' : PhaseState G V A P b s c' D :=
              ⟨st.sub, st.dcard, hPA, st.hAb, st.hb, hc'A, hc'prop, hc'Pshort, hc'full, hMiss⟩
            set Hs := insert S (F.erase X0)
            have hSnotF : S ∉ F := fun h => (mem_filter.mp h).2 hSInt
            have hX0neS : X0 ≠ S := (mem_erase.mp hX0).1
            have hX0neP : X0 ≠ P := fun e => hPnotF (e ▸ hX0inF)
            have hHsSub : Hs ⊆ A.erase P := fun k hk => by
              rcases mem_insert.mp hk with rfl | hkF
              · exact mem_erase.mpr ⟨hPneS.symm, st.hSA⟩
              · exact mem_erase.mpr ⟨fun e => hPnotF (e ▸ mem_of_mem_erase hkF), mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase hkF)).1⟩
            have hX0notHs : X0 ∉ Hs := fun h => (mem_insert.mp h).elim hX0neS (notMem_erase _ _)
            have hHcard : Hs.card = b := by
              rw [card_insert_of_notMem (fun h => hSnotF (mem_of_mem_erase h)), card_erase_of_mem hX0inF, hFcard]
              have := st.hb; omega
            have hInsEq : insert X0 Hs = insert S F := by
              ext k; simp only [Hs, mem_insert, mem_erase]
              by_cases hkX0 : k = X0
              · subst k; simp [hX0inF]
              · simp [hkX0]
            have hNoIn : ∀ Z ∈ insert X0 Hs, Z ∉ internal A P t' := fun Z hZ hInt => by
              rw [hInsEq] at hZ
              obtain ⟨z, hz, hzp⟩ := mem_image.mp hInt
              by_cases hzF : z ∈ F
              · simp only [t', ite_eq_left hzF] at hzp
                rcases mem_insert.mp hZ with rfl | hZF
                · exact hPneS hzp
                · exact hPnotF (hzp ▸ hZF)
              · simp only [t', ite_eq_right hzF] at hzp
                have hzR : z ∈ Route.erase P := by
                  refine mem_erase.mpr ⟨(mem_erase.mp hz).1, ?_⟩
                  rw [hRouteEq]
                  have hzI : z ∈ internal A S t := by
                    by_contra hno; exact hzF (mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hno (e ▸ hSInt), (mem_erase.mp hz).2⟩, hno⟩)
                  exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hz).1, hzI⟩)
                rcases mem_insert.mp hZ with rfl | hZF
                · exact hSnotIntR (mem_image.mpr ⟨z, hzR, hzp⟩)
                · exact Finset.disjoint_left.mp hDisjFR hZF (hzp ▸ (htRev.2 z hzR).1)
            set omitW : Fin r → Option (Fin n) := fun k => if k = S then wEntOpt else none
            have hOmitFixed : ∀ H ∈ Hs, ∀ w, omitW H = some w →
                w ∈ colorClassOn U c' H ∧ ∃ k ∈ A \ insert X0 Hs, ∀ u ∈ colorClassOn U c' k, ¬ G.Adj w u := by
              intro H _ w hom
              by_cases hHS : H = S
              · subst H; simp only [omitW, ite_eq_left rfl, hwEntEq, Option.some.injEq] at hom; subst w
                obtain ⟨w1, hw1S, hw1miss, _, hw1eq⟩ := hWit S (mem_erase.mpr ⟨hPneS.symm, hSR⟩)
                have hweq : w1 = wEnt := hw1eq rfl; subst hweq
                have hpR : tRev.parent S ∈ Route := (htRev.2 S (mem_erase.mpr ⟨hPneS.symm, hSR⟩)).1
                have hpNeS : tRev.parent S ≠ S := fun e => by
                  have := (htRev.2 S (mem_erase.mpr ⟨hPneS.symm, hSR⟩)).2.2; rw [e] at this; omega
                refine ⟨hw1S, tRev.parent S, mem_sdiff.mpr ⟨hRA hpR, fun hIn => ?_⟩, hw1miss⟩
                rw [hInsEq] at hIn
                rcases mem_insert.mp hIn with h1 | h2
                · exact hpNeS h1
                · exact Finset.disjoint_left.mp hDisjFR h2 hpR
              · simp [omitW, hHS] at hom
            -- Build `Osets` from OLD classes of `O.erase S`!
            have hX0ne : (colorClassOn U c X0).Nonempty := card_pos.mp (by
              have h1 : (colorClassOn U c X0).card = s := st.full X0 hX0
              have h2 : (colorClassOn U c S).card + 1 = s := st.short; omega)
            have hInj : Set.InjOn (fun k => colorClassOn U c k) ((O.erase S) : Set (Fin r)) := fun k1 hk1 k2 hk2 heq => by
              dsimp only at heq
              obtain ⟨x0, hx0⟩ := hX0ne
              obtain ⟨y, hy1, _⟩ := hX0hitO x0 hx0 k1 (mem_of_mem_erase hk1)
              have hy2 : y ∈ colorClassOn U c k2 := heq ▸ hy1
              exact (mem_filter.mp hy1).2.symm.trans (mem_filter.mp hy2).2
            set Osets := (O.erase S).image (fun k => colorClassOn U c k)
            have hOsetsCard : Osets.card = A.card - Hs.card - 2 := by
              rw [card_image_of_injOn hInj, card_erase_of_mem hSO, card_erase_of_mem hX0par, hHcard]; omega
            have hOsetsDisj : Set.PairwiseDisjoint (Osets : Set (Finset (Fin n))) id := by
              intro T1 hT1 T2 hT2 hne
              obtain ⟨k1, _, rfl⟩ := mem_image.mp hT1
              obtain ⟨k2, _, rfl⟩ := mem_image.mp hT2
              exact Finset.disjoint_left.mpr fun u hu1 hu2 =>
                (fun (e : k1 = k2) => hne (e ▸ rfl)) ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)
            have hX0eq' : colorClassOn U c' X0 = colorClassOn U c X0 :=
              hOff X0 (mem_sdiff.mpr ⟨mem_of_mem_erase hX0, Finset.disjoint_left.mp hDisjFR hX0inF⟩)
            have hMidEq : Route \ {P, S} = O.erase S := by
              rw [hRouteEq]; ext k; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
              constructor
              · rintro ⟨rfl | hkO, hnot⟩
                · exact (hnot (Or.inl rfl)).elim
                · exact ⟨fun e => hnot (Or.inr e), hkO⟩
              · rintro ⟨hkS, hkO⟩
                exact ⟨Or.inr hkO, fun h => h.elim (mem_erase.mp hkO).1 hkS⟩
            let env2b : HelperEnv G V A b s := by
              refine ⟨P, c', D, X0, Hs, omitW, Osets, st', hStruct, mem_erase.mpr ⟨hX0neP, mem_of_mem_erase hX0⟩,
                hHsSub, hX0notHs, hHcard.ge, hOmitFixed, hOsetsCard, hOsetsDisj, ?_, ?_,
                HelperMode.direct t' ht' hNoIn, fun Z hZ => ⟨t', ht', hNoIn Z hZ⟩⟩
              · intro T hT u hu
                obtain ⟨k, hk, rfl⟩ := mem_image.mp hT
                refine ⟨(mem_filter.mp hu).1, ?_⟩
                rcases hMid k (hMidEq.symm ▸ hk) u hu with ⟨j, hj, hjIn⟩ | rfl
                · left; rw [(mem_filter.mp hjIn).2, hInsEq]
                  intro hIn; rcases mem_insert.mp hIn with h1 | h2
                  · exact (mem_erase.mp (hMidEq ▸ hj)).1 h1
                  · exact Finset.disjoint_left.mp hDisjFR h2 (mem_sdiff.mp hj).1
                · exact Or.inr ⟨S, mem_insert_self S _, by simp [omitW, hwEntEq]⟩
              · intro x hx T hT
                obtain ⟨k, hk, rfl⟩ := mem_image.mp hT
                exact hX0hitO x (hX0eq' ▸ hx) k (mem_of_mem_erase hk)
            exact ⟨⟨⟨⟨env2b, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ⟨ht', hNoIn⟩, fun Z hZ => ⟨ht', hNoIn Z hZ⟩⟩, rfl⟩

/-- Legacy wrapper for `initHelperEnv`. -/
theorem initHelperEnv {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S : Fin r} {c : Fin n → Fin r} {t0 : Tree r}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (hAge : b + 2 ≤ A.card) (ht0 : Valid A S (AccessTree.edge G (V \ D) c) t0)
    (oracle : 3 ≤ b → DivOracle n b) :
    (∃ (ex : PhaseExit n r) (calls : ℕ), ex.Valid G V A s ∧ calls ≤ 1) ∨
    Nonempty (HelperEnv G V A b s) := by
  have h := initHelperEnv_fn_spec G (hB := hB) st hd hStruct hAge ht0 oracle
  cases hr : initHelperEnv_fn G (s := s) V D A hB S c t0 st.hb oracle with
  | inl p => rw [hr] at h; exact Or.inl ⟨p.1, 1, h.1, le_rfl⟩
  | inr hs =>
    rw [hr] at h
    obtain ⟨⟨env, _⟩⟩ := h.1.1
    exact Or.inr ⟨env⟩

end KKMS.FixedHelpers
