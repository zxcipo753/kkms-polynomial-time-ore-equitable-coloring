module

public import KKMS.ExposureQueue

@[expose] public section

/-! The count at the end of the one-inaccessible-color queue.
For any proposed contact set C in the terminal class, compute a leaf
with too few double endpoints to receive all the exposed vertices.
The count uses the original partition. -/

namespace KKMS.HelperChoice

open Finset SimpleGraph LeafRouting ExposureQueue DenseLift

variable {n r : ℕ}

def others (I : Finset (Fin r)) (X : Fin r) := univ \ insert X I

lemma root_mem {A : Finset (Fin r)} {S : Fin r} {E : Fin r → Fin r → Prop}
    {t : Tree r} (h : Valid A S E t) (ha : 2 ≤ A.card) : S ∈ internal A S t := by
  have hn : (A.erase S).Nonempty := card_pos.mp (by rw [card_erase_of_mem h.1]; omega)
  obtain ⟨x,hx,hmin⟩ := exists_min_image (A.erase S) t.rank hn
  obtain ⟨hp,_,hlt⟩ := h.2 x hx
  have he : t.parent x = S := by
    by_contra hn'
    exact (Nat.not_lt.mpr (hmin _ (mem_erase.mpr ⟨hn',hp⟩))) hlt
  exact mem_image.mpr ⟨x,hx,he⟩

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (V : Finset (Fin n))
    (f : Fin n → Fin r)

def candidates (C : Finset (Fin n)) := V.filter fun y => 2 ≤ degIn G C y

def select (J : Finset (Fin r)) (C : Finset (Fin n)) (S : Fin r) : Fin r :=
  let Q := candidates G V C
  pick (J.filter fun i => (colorClassOn Q f i).card ≤ C.card) S

/-- Each vertex of X sees every nonleaf other than possibly its parent.
The remaining degree is available to the long class and helper leaves. -/
lemma row_bound {I : Finset (Fin r)} {X P : Fin r} {x : Fin n}
    (hd : ∀ u ∈ V, degIn G V u ≤ r) (hx : x ∈ colorClassOn V f X)
    (hl : X ∉ I) (hp : P ∈ I) (hu : ∀ i ∈ I, HasMoveArc G V f X i → i = P)
    {B : Finset (Fin n)} (hb : B ⊆ V) (hc : ∀ u ∈ B, f u ∈ others I X) :
    degIn G B x ≤ (others I X).card + 2 := by
  have hsub : I.erase P ⊆ (nbrsIn G (V \ B) x).image f := by
    intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    have hxne : X ≠ i := fun e => hl (e.symm ▸ hi')
    have hm : ∃ y ∈ colorClassOn V f i, G.Adj x y := by
      by_contra hn
      exact hne (hu i hi' ⟨x,hxne,hx,fun y hy he => hn ⟨y,hy,he⟩⟩)
    obtain ⟨y,hy,he⟩ := hm
    obtain ⟨hyV,hyf⟩ := mem_filter.mp hy
    have hout : y ∉ B := fun h =>
      (mem_sdiff.mp (hc y h)).2 (mem_insert_of_mem (hyf.symm ▸ hi'))
    exact mem_image.mpr ⟨y,(mem_nbrsIn G).mpr ⟨mem_sdiff.mpr ⟨hyV,hout⟩,he⟩,hyf⟩
  have hcnt : (I.erase P).card ≤ degIn G (V \ B) x :=
    (card_le_card hsub).trans card_image_le
  rw [card_erase_of_mem hp] at hcnt
  have hs := degIn_sdiff G hb x
  have hd' := hd x (mem_filter.mp hx).1
  rw [others,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_insert_of_notMem hl]
  omega

theorem select_spec {I : Finset (Fin r)} {X P : Fin r} {C : Finset (Fin n)}
    (hd : ∀ u ∈ V, degIn G V u ≤ r) (hc : C ⊆ colorClassOn V f X)
    (hl : X ∉ I) (hp : P ∈ I) (hu : ∀ i ∈ I, HasMoveArc G V f X i → i = P)
    (hj : 2 ≤ (others I X).card) (S : Fin r) :
    let j := select G V f (others I X) C S
    j ∈ others I X ∧ (colorClassOn (candidates G V C) f j).card ≤ C.card := by
  let J := others I X
  let Q := candidates G V C
  let B := Q.filter fun y => f y ∈ J
  have hv : B ⊆ V := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hrows (x : Fin n) (hx : x ∈ C) : degIn G B x ≤ J.card + 2 :=
    row_bound G V f hd (hc hx) hl hp hu hv (fun _ h => (mem_filter.mp h).2)
  have hedge : 2 * B.card ≤ (J.card + 2) * C.card := by
    calc _ = ∑ _y ∈ B, (2 : ℕ) := by simp [mul_comm]
         _ ≤ crossEdges G B C :=
           sum_le_sum fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
         _ = crossEdges G C B := crossEdges_comm G B C
         _ ≤ ∑ _x ∈ C, (J.card + 2) := sum_le_sum hrows
         _ = _ := by simp [mul_comm]
  have hex : (J.filter fun i => (colorClassOn Q f i).card ≤ C.card).Nonempty := by
    by_contra hn
    have hmany : J.card * (C.card + 1) ≤ B.card := by
      calc _ = ∑ _i ∈ J, (C.card+1) := by simp
           _ ≤ ∑ i ∈ J, (colorClassOn Q f i).card := by
             apply sum_le_sum
             intro i hi
             exact Nat.lt_of_not_ge (fun he => hn ⟨i,mem_filter.mpr ⟨hi,he⟩⟩)
           _ = B.card := sum_card_fiberwise_eq_card_filter (s := Q) (t := J) (g := f)
    change 2 ≤ J.card at hj
    apply FixedCounting.queue_impossible (h := J.card - 1) (u := C.card + 1) (c := C.card)
      (δ := 1) (by omega) (by decide) le_rfl
    rw [show J.card - 1 + 1 = J.card by omega,show J.card - 1 + 3 = J.card + 2 by omega,
      Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 hmany).trans hedge
  exact mem_filter.mp (picked hex S)

/-- All exposed doubles still have their two hits in the final cut. -/
lemma exposed_count (X : Finset (Fin n)) (L : Fin r) :
    let D := (colorClassOn V f L).filter fun y => degIn G X y = 2
    let out := solve G D X
    let U := exposed D out.1 out.2.1
    let C := boundary G X U
    C.card + (D.card - out.1.used.card) ≤ U.card ∧
      U ⊆ colorClassOn (candidates G V C) f L := by
  intro D out U C
  refine ⟨(solve_spec G D X).2.2.2.1, ?_⟩
  intro y hy
  obtain ⟨hyL,hd⟩ := mem_filter.mp (mem_sdiff.mp hy).1
  obtain ⟨hyV,hf⟩ := mem_filter.mp hyL
  have hsub : nbrsIn G X y ⊆ nbrsIn G C y := by
    intro x hx
    obtain ⟨hxX,he⟩ := (mem_nbrsIn G).mp hx
    have hxb : x ∈ C := mem_filter.mpr ⟨hxX,⟨y,(mem_nbrsIn G).mpr ⟨hy,he.symm⟩⟩⟩
    exact (mem_nbrsIn G).mpr ⟨hxb,he⟩
  have hdeg : 2 ≤ degIn G C y := hd.ge.trans (show degIn G X y ≤ degIn G C y from card_le_card hsub)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hyV,hdeg⟩,hf⟩

def helper (S L : Fin r) :=
  let t := AccessTree.terminal G V f S
  let X := colorClassOn V f t.2.1
  let D := (colorClassOn V f L).filter fun y => degIn G X y = 2
  let out := solve G D X
  let U := exposed D out.1 out.2.1
  let I := internal (accessibleClasses G V r f S) S t.1
  select G V f (others I t.2.1) (boundary G X U) S

set_option maxHeartbeats 600000 in
/-- For the computed tree and cut, either fewer than two leaves remain,
all initial doubles have mates, or we select a distinct accessible leaf
where distinct ends cannot all have two neighbors in the cut. -/
theorem helper_spec (S L : Fin r) (hd : ∀ u ∈ V, degIn G V u ≤ r)
    (ha : 2 ≤ (accessibleClasses G V r f S).card)
    (hlong : FixedPhase.colors G V f S = {L}) :
    let A := accessibleClasses G V r f S
    let t := AccessTree.terminal G V f S
    let I := internal A S t.1
    let X := colorClassOn V f t.2.1
    let D := (colorClassOn V f L).filter fun y => degIn G X y = 2
    let out := solve G D X
    let U := exposed D out.1 out.2.1
    let C := boundary G X U
    let j := helper G V f S L
    (others I t.2.1).card < 2 ∨ D.card ≤ out.1.used.card ∨
      (j ∈ A.erase S ∧ j ≠ t.2.1 ∧ j ∉ I ∧
        (colorClassOn (candidates G V C) f j).card ≤ C.card ∧ C.card < U.card) := by
  intro A t I X D out U C j
  by_cases hn : (others I t.2.1).card < 2
  · exact Or.inl hn
  by_cases hm : D.card ≤ out.1.used.card
  · exact Or.inr (Or.inl hm)
  obtain ⟨ht,_,hx,hp,hu,_⟩ := AccessTree.terminal_spec G V f S ha
  have hc : C ⊆ colorClassOn V f t.2.1 := filter_subset _ _
  have hsel : j ∈ others I t.2.1 ∧ (colorClassOn (candidates G V C) f j).card ≤ C.card :=
    select_spec G V f hd hc hx hp hu (le_of_not_gt hn) S
  have hcut : C.card + (D.card - out.1.used.card) ≤ U.card ∧
      U ⊆ colorClassOn (candidates G V C) f L := exposed_count G V f X L
  have hsmall : C.card < U.card := by have := hcut.1; omega
  have hnj : j ∉ insert t.2.1 I := (mem_sdiff.mp hsel.1).2
  have hni : j ∉ I := fun he => hnj (mem_insert_of_mem he)
  have hja : j ∈ A := by
    by_contra he
    have hj : j ∈ FixedPhase.colors G V f S := mem_sdiff.mpr ⟨mem_univ _,he⟩
    rw [hlong] at hj
    have hsub := hcut.2
    rw [← mem_singleton.mp hj] at hsub
    exact (Nat.not_lt.mpr ((card_le_card hsub).trans hsel.2)) hsmall
  have hsI : S ∈ I := root_mem ht ha
  have hjs : j ≠ S := fun he => hni (he.symm ▸ hsI)
  exact Or.inr (Or.inr ⟨mem_erase.mpr ⟨hjs,hja⟩,
    fun he => hnj (mem_insert.mpr (Or.inl he)), hni,hsel.2,hsmall⟩)

/-- Test recorded endpoints in order. An endpoint outside the helper,
a missing contact, and a repeated endpoint are separately detectable. -/
def conflicts (C U : Finset (Fin n)) (j : Fin r) (p : Fin n → Fin n) :=
  let target := colorClassOn (candidates G V C) f j
  U.filter fun u => p u ∉ target ∨ ∃ v ∈ U, u ≠ v ∧ p u = p v

theorem conflicts_spec {C U : Finset (Fin n)} {j : Fin r}
    (hsmall : (colorClassOn (candidates G V C) f j).card ≤ C.card)
    (hmore : C.card < U.card) (p : Fin n → Fin n) :
    (conflicts G V f C U j p).Nonempty := by
  let T := colorClassOn (candidates G V C) f j
  by_contra hn
  have hmaps : U.image p ⊆ T := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    by_contra h
    exact hn ⟨u,mem_filter.mpr ⟨hu,Or.inl h⟩⟩
  have hi : Set.InjOn p (↑U : Set (Fin n)) := by
    intro u hu v hv he
    by_contra hne
    exact hn ⟨u,mem_filter.mpr ⟨hu,Or.inr ⟨v,hv,hne,he⟩⟩⟩
  have hle := card_le_card hmaps
  rw [card_image_iff.mpr hi] at hle
  exact (Nat.not_lt.mpr (hle.trans hsmall)) hmore

end KKMS.HelperChoice
