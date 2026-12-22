module

public import KKMS.RepairFour
public import KKMS.AccessTree

@[expose] public section

/-! The single accessible class at five colors. The payer side is
four-bounded, and remains admissible after any one departure. -/

namespace KKMS.SoloFive

open Finset SimpleGraph RepairFour

variable {n s m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V S : Finset (Fin n)}

def pair (V S : Finset (Fin n)) : Option (Fin n × Fin n × Fin n) :=
  ((V \ S).sort (· ≤ ·)).findSome? fun v =>
    (findSoloPartner G V S v).map (fun p => (v, p))

theorem pair_spec (hm : 1 ≤ m) (hc : V.card = (m + 1) * s)
    (hd : ∀ u ∈ V, degIn G V u ≤ m + 1)
    (hk : ∀ Q ⊆ V, Q.card = m + 1 → ¬ IsCliqueIn G Q)
    (h : CleanState G V s S) :
    ∃ v w z, pair G V S = some (v, w, z) ∧
      v ∈ V \ S ∧ w ∈ V \ S ∧ v ≠ w ∧ ¬ G.Adj v w ∧
      IsSoloAt G S v z ∧ IsSoloAt G S w z := by
  let D := V \ S
  let T := D.filter fun v => degIn G S v = 1
  cases hp : pair G V S with
  | some t =>
    obtain ⟨v, w, z⟩ := t
    refine ⟨v, w, z, rfl, ?_⟩
    unfold pair at hp
    obtain ⟨u, hu, he⟩ := List.exists_of_findSome?_eq_some hp
    cases hf : findSoloPartner G V S u with
    | none => rw [hf] at he; cases he
    | some p =>
      obtain ⟨x, y⟩ := p
      rw [hf] at he
      have hs := findSoloPartner_spec G V S u
      rw [hf] at hs
      cases he
      exact ⟨(mem_sort _).mp hu, hs⟩
  | none =>
    exfalso
    unfold pair at hp
    have hall (u) (hu : u ∈ D) : findSoloPartner G V S u = none := by
      have he := List.findSome?_eq_none_iff.mp hp u ((mem_sort _).mpr hu)
      cases hf : findSoloPartner G V S u with
      | none => rfl
      | some p => rw [hf] at he; cases he
    have htv : T ⊆ V := fun _ ht => sdiff_subset (mem_filter.mp ht).1
    have hcap (z) (hz : z ∈ S) : degIn G T z < m := by
      by_contra hn
      obtain ⟨Q, hq, hsize⟩ := exists_subset_card_eq (le_of_not_gt hn : m ≤ (nbrsIn G T z).card)
      have hq' (x) (hx : x ∈ Q) : x ∈ D ∧ IsSoloAt G S x z := by
        obtain ⟨ht, he⟩ := (mem_nbrsIn G).mp (hq hx)
        exact ⟨(mem_filter.mp ht).1, hz, he.symm, (mem_filter.mp ht).2⟩
      have hzq : z ∉ Q := fun hm' => (mem_sdiff.mp (hq' z hm').1).2 hz
      apply hk (insert z Q) (insert_subset (h.1 hz) (fun _ hx => htv ((mem_nbrsIn G).mp (hq hx)).1))
        (by rw [card_insert_of_notMem hzq, hsize])
      intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact ((mem_nbrsIn G).mp (hq hy')).2
      · exact ((mem_nbrsIn G).mp (hq hx')).2.symm
      · have hmiss := findSoloPartner_spec G V S x
        rw [hall x (hq' x hx').1] at hmiss
        exact hmiss z hz (hq' x hx').2 y (hq' y hy').1 hne.symm (hq' y hy').2
    have hpay : 2 * D.card ≤ crossEdges G S D + crossEdges G S T :=
      FixedCounting.payments G D S h.2.2.2
    have hle : crossEdges G S D + crossEdges G S T ≤ 2 * (m * S.card) := by
      unfold crossEdges
      rw [← sum_add_distrib]
      calc _ ≤ ∑ _z ∈ S, 2 * m := by
              apply sum_le_sum
              intro z hz
              have h1 : degIn G D z ≤ m + 1 := (degIn_mono G sdiff_subset z).trans (hd z (h.1 hz))
              have h2 := hcap z hz
              omega
           _ = _ := by rw [sum_const, smul_eq_mul]; ring
    have hc' : D.card = m * S.card + m + 1 := by
      unfold D
      rw [card_sdiff_of_subset h.1, hc, ← h.2.1, Nat.succ_mul, Nat.mul_succ]
      omega
    omega

theorem child (hc : V.card = 5 * s)
    (hd : ∀ u ∈ V, degIn G V u ≤ 5)
    (hk : ∀ Q ⊆ V, Q.card = 5 → ¬ IsCliqueIn G Q)
    (h : CleanState G V s S) {v} (hv : v ∈ V \ S) :
    let W := (V \ S).erase v
    W.card = 4 * s ∧ IsAdmissibleOn G W 4 ∧ ∀ u ∈ W, degIn G W u ≤ 4 := by
  let W := (V \ S).erase v
  have hsub : W ⊆ V := Subset.trans (erase_subset _ _) sdiff_subset
  have hsize : W.card = 4 * s := by
    unfold W
    rw [card_erase_of_mem hv, card_sdiff_of_subset h.1, hc]
    have := h.2.1
    omega
  have hd' (x) (hx : x ∈ W) : degIn G W x ≤ 4 := by
    have h1 := hd x (hsub hx)
    have h2 := degIn_sdiff G h.1 x
    have h3 := h.2.2.2 x (mem_of_mem_erase hx)
    exact (degIn_mono G (erase_subset v (V \ S)) x).trans (by omega)
  refine ⟨hsize, ⟨fun x hx y hy _ => by change degIn G W x + degIn G W y ≤ 2 * 4; have := hd' x hx; have := hd' y hy; omega,
    fun Q hq => hk Q (Subset.trans hq hsub), ?_⟩, hd'⟩
  intro A B hA hB _ hOdd hpos hlt hsum hall
  obtain ⟨a, ha⟩ := card_pos.mp hpos
  obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < B.card)
  have hleA : A.card ≤ 4 := (card_le_card (show A ⊆ nbrsIn G W b from
    fun x hx => (mem_nbrsIn G).mpr ⟨hA hx, (hall x hx b hb).symm⟩)).trans (hd' b (hB hb))
  have hleB : B.card ≤ 4 := (card_le_card (show B ⊆ nbrsIn G W a from
    fun x hx => (mem_nbrsIn G).mpr ⟨hB hx, hall a ha x hx⟩)).trans (hd' a (hA ha))
  obtain ⟨k, hk'⟩ := hOdd
  omega

def repair (V S : Finset (Fin n)) (i : Fin 5) (s : ℕ) : Option (Fin n → Fin 5) :=
  match pair G V S with
  | none => none
  | some (v,w,z) =>
    let f := (solveOrdinaryFour G ((V \ S).erase v) s).1
    soloExit G V S i v w z f

theorem repair_spec (hc : V.card = 5 * s)
    (hd : ∀ u ∈ V, degIn G V u ≤ 5)
    (hk : ∀ Q ⊆ V, Q.card = 5 → ¬ IsCliqueIn G Q)
    (h : CleanState G V s S) (i : Fin 5) :
    ∃ g, repair G V S i s = some g ∧ (IsEqualOn G V 5 g ∨
      ∃ j, FixedPhase.Near G V g s i j ∧ 2 ≤ (accessibleClasses G V 5 g i).card) := by
  have hs : 1 ≤ s := by have := h.2.1; omega
  obtain ⟨v, w, z, he, hv, hw, hvw, hn, hvz, hwz⟩ :=
    pair_spec G (m := 4) (by decide) hc hd hk h
  obtain ⟨hsize, ha, hdeg⟩ := child G hc hd hk h hv
  have hsub := solveOrdinaryFour_spec G hs hsize ha hdeg
  have hf : IsEqualOn G ((V \ S).erase v) 4 (solveOrdinaryFour G ((V \ S).erase v) s).1 := by
    cases he' : solveOrdinaryFour G ((V \ S).erase v) s with
    | mk g t =>
      obtain ⟨a,b,d⟩ := t
      rw [he'] at hsub
      exact hsub.1
  obtain ⟨g, hg, hres⟩ := soloExit_spec G (iS := i) (m := 4) (by decide) hs h
    hv hw hvw hn hvz hwz (hd z (h.1 hvz.1)) hsize hf
  unfold repair
  rw [he]
  refine ⟨g, hg, hres.imp_right ?_⟩
  rintro ⟨j, ⟨hp, hn', h1, h2, h3⟩, ha'⟩
  exact ⟨j, ⟨hp, hn', h1, h2, h3⟩, ha'⟩

theorem one (hc : V.card = 5 * s) (hd : ∀ u ∈ V, degIn G V u ≤ 5)
    (hk : ∀ Q ⊆ V, Q.card = 5 → ¬ IsCliqueIn G Q)
    {f : Fin n → Fin 5} {i j} (h : FixedPhase.Near G V f s i j)
    (ha : (accessibleClasses G V 5 f i).card ≤ 1) :
    ∃ g, repair G V (colorClassOn V f i) i s = some g ∧ (IsEqualOn G V 5 g ∨
      ∃ k, FixedPhase.Near G V g s i k ∧ 2 ≤ (accessibleClasses G V 5 g i).card) := by
  apply repair_spec G hc hd hk
  have hs := accessibleClasses_spec G V 5 f i
  have he : accessibleClasses G V 5 f i = {i} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hs.1) (by rw [card_singleton]; exact ha)).symm
  refine ⟨filter_subset _ _, h.short,
    fun u hu v hv huv => h.proper u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 huv
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm), ?_⟩
  intro u hu
  obtain ⟨huV, hnot⟩ := mem_sdiff.mp hu
  have hm : f u ∉ accessibleClasses G V 5 f i := fun hmem =>
    hnot (mem_filter.mpr ⟨huV, mem_singleton.mp (he ▸ hmem)⟩)
  obtain ⟨w, hw, huw⟩ := hs.2.1 _ hm _ hs.1 u (mem_filter.mpr ⟨huV, rfl⟩)
  exact card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, huw⟩⟩

end KKMS.SoloFive
