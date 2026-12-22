module

public import KKMS.FixedChainLoop
public import KKMS.DenseLift
public import KKMS.FixedCounting
public import KKMS.CompUtil

@[expose] public section

/-! Section 9.4 (`sec:fdlocal`), Lemma 9.5 (`lem:common`), and Lemma 9.6 (`lem:certificate`):
The abstract local deletion engine (supporting both unmodified tests `W = ∅, I = ∅` and
reserve-augmented tests in Section 9.5), port-edge enforcement for `b = 2` and `b ≥ 3`,
single and common lifts via `DenseLift`, and the exhaustion counting certificate. -/

namespace KKMS.CompUtil
open Finset

/-- Computable `O(|S|)` scan finding the smallest element of `S` satisfying decidable `P`. -/
def findFinset {α : Type*} [LinearOrder α] (S : Finset α) (P : α → Prop) [DecidablePred P] :
    Option α :=
  (S.sort (· ≤ ·)).find? (fun x => decide (P x))

lemma findFinset_some {α : Type*} [LinearOrder α] {S : Finset α} {P : α → Prop} [DecidablePred P]
    {x : α} (h : findFinset S P = some x) : x ∈ S ∧ P x := by
  unfold findFinset at h
  refine ⟨(Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some h), ?_⟩
  have hp := List.find?_some h
  simpa using hp

lemma findFinset_none {α : Type*} [LinearOrder α] {S : Finset α} {P : α → Prop} [DecidablePred P]
    (h : findFinset S P = none) : ∀ x ∈ S, ¬ P x := by
  intro x hx hpx
  unfold findFinset at h
  have hb := List.find?_eq_none.mp h x ((Finset.mem_sort (· ≤ ·)).mpr hx)
  simp [hpx] at hb

end KKMS.CompUtil

namespace KKMS.FixedLocalEngine

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance
  FixedChains FixedChainLoop

variable {n r s b : ℕ}

/-! ### 1. Enforced edge addition and preservation of bipartiteness / cleanliness -/

/-- Add the undirected edge `{u, v}` (when `u ≠ v`) to a simple graph `G`. -/
def addEdge (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨hne, _⟩
    · exact G.loopless.irrefl x h
    · exact hne rfl⟩

instance instDecidableRelAddEdge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    DecidableRel (addEdge G u v).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))))

lemma addEdge_adj_of_adj (G : SimpleGraph (Fin n)) {u v x y : Fin n} (h : G.Adj x y) :
    (addEdge G u v).Adj x y := Or.inl h

lemma addEdge_adj_self (G : SimpleGraph (Fin n)) {u v : Fin n} (hne : u ≠ v) :
    (addEdge G u v).Adj u v := Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩

lemma nbrsIn_addEdge_of_ne (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    {u v x : Fin n} (hxu : x ≠ u) (hxv : x ≠ v) :
    nbrsIn (addEdge G u v) S x = nbrsIn G S x := by
  ext y; rw [mem_nbrsIn, mem_nbrsIn]; simp only [addEdge]
  constructor
  · rintro ⟨hyS, h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩
    · exact ⟨hyS, h⟩
    · exact (hxu h1).elim
    · exact (hxv h1).elim
  · rintro ⟨hyS, h⟩; exact ⟨hyS, Or.inl h⟩

lemma nbrsIn_addEdge_left (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    (u v : Fin n) :
    nbrsIn (addEdge G u v) S u ⊆ insert v (nbrsIn G S u) := by
  intro y hy
  obtain ⟨hyS, h | ⟨hne, ⟨_, hyv⟩ | ⟨huv, hyu⟩⟩⟩ := (mem_nbrsIn (addEdge G u v)).mp hy
  · exact mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨hyS, h⟩)
  · subst y; exact mem_insert_self v _
  · exact (hne hyu.symm).elim

lemma nbrsIn_addEdge_right (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    (u v : Fin n) :
    nbrsIn (addEdge G u v) S v ⊆ insert u (nbrsIn G S v) := by
  intro y hy
  obtain ⟨hyS, h | ⟨hne, ⟨hvu, hyv⟩ | ⟨_, hyu⟩⟩⟩ := (mem_nbrsIn (addEdge G u v)).mp hy
  · exact mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨hyS, h⟩)
  · exact (hne hyv.symm).elim
  · subst y; exact mem_insert_self u _

lemma degIn_addEdge_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
    (u v x : Fin n) :
    degIn (addEdge G u v) S x ≤ degIn G S x + if x = u ∨ x = v then 1 else 0 := by
  by_cases hxu : x = u
  · subst x; rw [ite_eq_left (Or.inl rfl)]
    exact (card_le_card (nbrsIn_addEdge_left G S u v)).trans (card_insert_le _ _)
  · by_cases hxv : x = v
    · subst x; rw [ite_eq_left (Or.inr rfl)]
      exact (card_le_card (nbrsIn_addEdge_right G S u v)).trans (card_insert_le _ _)
    · rw [ite_eq_right (by tauto), add_zero]; unfold degIn
      rw [nbrsIn_addEdge_of_ne G S hxu hxv]

/-- **Rule 1 (`b = 2`)**: If `p1 - u1 - u2 - p2` is a 3-edge path in a bipartite set `D`,
then `p1 ≠ p2` and `addEdge G p1 p2` remains bipartite on `D \ {u1, u2}`. -/
lemma isBipartiteOn_addEdge_of_path3 (G : SimpleGraph (Fin n)) {D : Finset (Fin n)}
    {p1 u1 u2 p2 : Fin n} (hbip : IsBipartiteOn G D)
    (hp1D : p1 ∈ D) (hu1D : u1 ∈ D) (hu2D : u2 ∈ D) (hp2D : p2 ∈ D)
    (h1 : G.Adj p1 u1) (h2 : G.Adj u1 u2) (h3 : G.Adj u2 p2) :
    p1 ≠ p2 ∧ IsBipartiteOn (addEdge G p1 p2) (D \ {u1, u2}) := by
  obtain ⟨P, hPD, hPi, hQi⟩ := hbip
  -- Show `p1 ∈ P ↔ p2 ∉ P`
  have hopp : ∀ a ∈ D, ∀ y ∈ D, G.Adj a y → (a ∈ P ↔ y ∉ P) := fun a ha y hy hay => by
    constructor
    · intro haP hyP; exact hPi a haP y hyP hay
    · intro hyNotP; by_contra haNotP
      exact hQi a (mem_sdiff.mpr ⟨ha, haNotP⟩) y (mem_sdiff.mpr ⟨hy, hyNotP⟩) hay
  have h12 : p1 ∈ P ↔ u2 ∈ P := by
    have := hopp p1 hp1D u1 hu1D h1
    have := hopp u1 hu1D u2 hu2D h2
    tauto
  have h1p2 : p1 ∈ P ↔ p2 ∉ P := by
    have := hopp u2 hu2D p2 hp2D h3
    tauto
  have hne : p1 ≠ p2 := fun e => by subst e; tauto
  refine ⟨hne, P ∩ (D \ {u1, u2}), inter_subset_right, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxP : x ∈ P := (mem_inter.mp hx).1
    have hyP : y ∈ P := (mem_inter.mp hy).1
    rcases hxy with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hPi x hxP y hyP h
    · exact h1p2.mp hxP hyP
    · exact h1p2.mp hyP hxP
  · intro x hx y hy hxy
    have hxD : x ∈ D := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    have hyD : y ∈ D := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
    have hxNotP : x ∉ P := fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)
    have hyNotP : y ∉ P := fun h => (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hy).1⟩)
    rcases hxy with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hQi x (mem_sdiff.mpr ⟨hxD, hxNotP⟩) y (mem_sdiff.mpr ⟨hyD, hyNotP⟩) h
    · exact hxNotP (h1p2.mpr hyNotP)
    · exact hyNotP (h1p2.mpr hxNotP)

/-- Helper: if `Q` is a special component of `(addEdge G p1 p2)[D']` while `G[D']` is clean,
then `p1, p2 ∈ Q`, `¬ G.Adj p1 p2`, `degIn G D' p1 = b - 1`, `degIn G D' p2 = b - 1`, and
every `x ∈ Q \ {p1, p2}` has `degIn G D' x = b`. -/
lemma special_in_addEdge_props (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D' Q : Finset (Fin n)} {p1 p2 : Fin n} (hb : 3 ≤ b)
    (hClean : IsClean G D' b) (hp1D' : p1 ∈ D') (hp2D' : p2 ∈ D') (hne : p1 ≠ p2)
    (hdeg' : ∀ x ∈ D', degIn (addEdge G p1 p2) D' x ≤ b)
    (hQ : IsSpecialComp (addEdge G p1 p2) D' Q b) :
    p1 ∈ Q ∧ p2 ∈ Q ∧ ¬ G.Adj p1 p2 ∧
    degIn G D' p1 = b - 1 ∧ degIn G D' p2 = b - 1 ∧
    ∀ x ∈ Q, x ≠ p1 → x ≠ p2 → degIn G D' x = b := by
  set G1 := addEdge G p1 p2
  have hQp := specialComp_props G1 (by omega) hdeg' hQ
  -- If `¬ (p1 ∈ Q ∧ p2 ∈ Q ∧ ¬ G.Adj p1 p2)`, then `G1` agrees with `G` on `Q`, contradicting `hClean`!
  have hmust : p1 ∈ Q ∧ p2 ∈ Q ∧ ¬ G.Adj p1 p2 := by
    by_contra hno
    have hsameQ : ∀ x ∈ Q, ∀ y ∈ Q, G1.Adj x y → G.Adj x y := fun x hx y hy hxy => by
      rcases hxy with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h
      · by_contra hna; exact hno ⟨hx, hy, hna⟩
      · by_contra hna; exact hno ⟨hy, hx, fun h => hna h.symm⟩
    have hQorig : IsSpecialComp G D' Q b := by
      rcases hQ with ⟨hsub, hcard, hcl⟩ | ⟨hsub, X, Y, hXY, hU, hXc, hYc, hXi, hYi, hall⟩
      · exact Or.inl ⟨hsub, hcard, fun x hx y hy hne' => hsameQ x hx y hy (hcl x hx y hy hne')⟩
      · refine Or.inr ⟨hsub, X, Y, hXY, hU, hXc, hYc,
          fun x hx y hy hxy => hXi x hx y hy (Or.inl hxy),
          fun x hx y hy hxy => hYi x hx y hy (Or.inl hxy),
          fun x hx y hy => hsameQ x (hU ▸ mem_union_left _ hx) y (hU ▸ mem_union_right _ hy) (hall x hx y hy)⟩
    exact hQorig.elim (hClean.1 Q) (hClean.2 Q)
  obtain ⟨hp1Q, hp2Q, hnotAdj⟩ := hmust
  have hnbr1 : nbrsIn G1 D' p1 = insert p2 (nbrsIn G D' p1) := by
    ext y; rw [mem_nbrsIn, mem_insert, mem_nbrsIn]
    constructor
    · rintro ⟨hyD', h | ⟨hne', ⟨_, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr ⟨hyD', h⟩
      · exact Or.inl rfl
      · exact (hne' rfl).elim
    · rintro (rfl | ⟨hyD', h⟩)
      · exact ⟨hp2D', addEdge_adj_self G hne⟩
      · exact ⟨hyD', Or.inl h⟩
  have hnbr2 : nbrsIn G1 D' p2 = insert p1 (nbrsIn G D' p2) := by
    ext y; rw [mem_nbrsIn, mem_insert, mem_nbrsIn]
    constructor
    · rintro ⟨hyD', h | ⟨hne', ⟨rfl, rfl⟩ | ⟨_, rfl⟩⟩⟩
      · exact Or.inr ⟨hyD', h⟩
      · exact (hne' rfl).elim
      · exact Or.inl rfl
    · rintro (rfl | ⟨hyD', h⟩)
      · exact ⟨hp1D', (addEdge_adj_self G hne).symm⟩
      · exact ⟨hyD', Or.inl h⟩
  have hp2not1 : p2 ∉ nbrsIn G D' p1 := fun h => hnotAdj ((mem_nbrsIn G).mp h).2
  have hp1not2 : p1 ∉ nbrsIn G D' p2 := fun h => hnotAdj ((mem_nbrsIn G).mp h).2.symm
  have hd1 : degIn G D' p1 = b - 1 := by
    have h1 := hQp.2.2.1 p1 hp1Q; unfold degIn at h1 ⊢
    rw [hnbr1, card_insert_of_notMem hp2not1] at h1; omega
  have hd2 : degIn G D' p2 = b - 1 := by
    have h2 := hQp.2.2.1 p2 hp2Q; unfold degIn at h2 ⊢
    rw [hnbr2, card_insert_of_notMem hp1not2] at h2; omega
  refine ⟨hp1Q, hp2Q, hnotAdj, hd1, hd2, fun x hx hxp1 hxp2 => ?_⟩
  have hx1 := hQp.2.2.1 x hx; unfold degIn at hx1 ⊢
  rwa [nbrsIn_addEdge_of_ne G D' hxp1 hxp2] at hx1

/-- **Rule 3 (`b ≥ 3`)**: When deleting a `b`-clique `T` from a clean side `D` (`Δ(D) ≤ b`)
where every `v ∈ T` has a unique port in `D' = D \ T`, there exist two distinct ports `p1, p2 ∈ D'`
of `T` such that `addEdge G p1 p2` is STILL clean on `D'`! -/
theorem rule3_exists_clean_edge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D T : Finset (Fin n)} (hb : 3 ≤ b)
    (hClean : IsClean G D b) (hdeg : ∀ x ∈ D, degIn G D x ≤ b)
    (hTD : T ⊆ D) (hTc : T.card = b) (hTcl : IsCliqueIn G T)
    (hPorts : ∀ v ∈ T, ∃ p ∈ D \ T, G.Adj v p) :
    ∃ p1 ∈ D \ T, ∃ p2 ∈ D \ T, p1 ≠ p2 ∧
      (∃ v1 ∈ T, G.Adj v1 p1) ∧ (∃ v2 ∈ T, G.Adj v2 p2) ∧
      IsClean (addEdge G p1 p2) (D \ T) b := by
  set D' := D \ T
  have hClean' : IsClean G D' b :=
    ⟨noClique_subset G sdiff_subset hClean.1, noBiclique_subset G sdiff_subset hClean.2⟩
  -- For any `p ∈ D'` adjacent to `T`, `degIn G D' p + degIn G T p = degIn G D p ≤ b`!
  have hdegSplit : ∀ x ∈ D', degIn G D' x + degIn G T x = degIn G D x := fun x _ => by
    have := degIn_sdiff G hTD x; exact this
  have hdegAdd : ∀ p1 ∈ D', ∀ p2 ∈ D', (∃ v1 ∈ T, G.Adj v1 p1) → (∃ v2 ∈ T, G.Adj v2 p2) →
      ∀ x ∈ D', degIn (addEdge G p1 p2) D' x ≤ b := by
    intro p1 hp1 p2 hp2 ⟨v1, hv1T, hv1p1⟩ ⟨v2, hv2T, hv2p2⟩ x hx
    have hle := degIn_addEdge_le G D' p1 p2 x
    have hsp := hdegSplit x hx
    have hdx := hdeg x (sdiff_subset hx)
    by_cases h1 : x = p1
    · subst x; rw [ite_eq_left (Or.inl rfl)] at hle
      have hpos : 1 ≤ degIn G T p1 := card_pos.mpr ⟨v1, (mem_nbrsIn G).mpr ⟨hv1T, hv1p1.symm⟩⟩
      omega
    · by_cases h2 : x = p2
      · subst x; rw [ite_eq_left (Or.inr rfl)] at hle
        have hpos : 1 ≤ degIn G T p2 := card_pos.mpr ⟨v2, (mem_nbrsIn G).mpr ⟨hv2T, hv2p2.symm⟩⟩
        omega
      · rw [ite_eq_right (by tauto)] at hle; omega
  -- First find two DISTINCT ports `p1 ≠ p2` of `T` in `D'` (a single common port would give `K_{b+1} ⊆ D`!)
  obtain ⟨v0, hv0T⟩ : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨p1, hp1D', hv0p1⟩ := hPorts v0 hv0T
  have hexP2 : ∃ p2 ∈ D', p2 ≠ p1 ∧ ∃ v2 ∈ T, G.Adj v2 p2 := by
    by_contra hno; push Not at hno
    -- Then every `v ∈ T` is adjacent to `p1`, so `insert p1 T` is a `(b+1)`-clique in `D`!
    have hall : ∀ v ∈ T, G.Adj v p1 := fun v hv => by
      obtain ⟨p, hpD', hvp⟩ := hPorts v hv
      have : p = p1 := by by_contra hne; exact hno p hpD' hne v hv hvp
      exact this ▸ hvp
    have hp1notT : p1 ∉ T := (mem_sdiff.mp hp1D').2
    refine hClean.1 (insert p1 T) ⟨insert_subset (sdiff_subset hp1D') hTD,
      by rw [card_insert_of_notMem hp1notT, hTc], ?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hxT <;> rcases mem_insert.mp hy with rfl | hyT
    · exact (hxy rfl).elim
    · exact (hall y hyT).symm
    · exact hall x hxT
    · exact hTcl x hxT y hyT hxy
  obtain ⟨p2, hp2D', hp2ne1, v2, hv2T, hv2p2⟩ := hexP2
  by_cases h1Clean : IsClean (addEdge G p1 p2) D' b
  · exact ⟨p1, hp1D', p2, hp2D', hp2ne1.symm, ⟨v0, hv0T, hv0p1⟩, ⟨v2, hv2T, hv2p2⟩, h1Clean⟩
  · -- `addEdge G p1 p2` has a special component `Q1` on `D'`!
    have hexQ1 : ∃ Q1, IsSpecialComp (addEdge G p1 p2) D' Q1 b := by
      by_contra hno; push Not at hno
      exact h1Clean ⟨fun Q hQ => hno Q (Or.inl hQ), fun Q hQ => hno Q (Or.inr hQ)⟩
    obtain ⟨Q1, hQ1⟩ := hexQ1
    have hdeg1 := hdegAdd p1 hp1D' p2 hp2D' ⟨v0, hv0T, hv0p1⟩ ⟨v2, hv2T, hv2p2⟩
    obtain ⟨hp1Q1, hp2Q1, hnot12, hd1, hd2, hdRest⟩ :=
      special_in_addEdge_props G hb hClean' hp1D' hp2D' hp2ne1.symm hdeg1 hQ1
    -- `p1` and `p2` each have at most 1 neighbor in `T`, and `x ∈ Q1 \ {p1, p2}` has 0!
    have hT1 : degIn G T p1 ≤ 1 := by have := hdegSplit p1 hp1D'; have := hdeg p1 (sdiff_subset hp1D'); omega
    have hT2 : degIn G T p2 ≤ 1 := by have := hdegSplit p2 hp2D'; have := hdeg p2 (sdiff_subset hp2D'); omega
    have hTRest : ∀ x ∈ Q1, x ≠ p1 → x ≠ p2 → degIn G T x = 0 := fun x hx h1 h2 => by
      have hxD' : x ∈ D' := hQ1.elim (fun h => h.1) (fun h => h.1) hx
      have := hdegSplit x hxD'; have := hdeg x (sdiff_subset hxD'); have := hdRest x hx h1 h2; omega
    -- Since `T.card = b ≥ 3`, pick `v3 ∈ T \ (nbrsIn G T p1 ∪ nbrsIn G T p2)`!
    have hcovCard : (nbrsIn G T p1 ∪ nbrsIn G T p2).card ≤ 2 :=
      (card_union_le _ _).trans (by unfold degIn at hT1 hT2; omega)
    have hpos3 : 0 < (T \ (nbrsIn G T p1 ∪ nbrsIn G T p2)).card := by
      have hsub : nbrsIn G T p1 ∪ nbrsIn G T p2 ⊆ T :=
        union_subset (filter_subset _ _) (filter_subset _ _)
      rw [card_sdiff_of_subset hsub, hTc]; omega
    obtain ⟨v3, hv3⟩ := card_pos.mp hpos3
    obtain ⟨hv3T, hv3not⟩ := mem_sdiff.mp hv3
    obtain ⟨p3, hp3D', hv3p3⟩ := hPorts v3 hv3T
    have hp3notQ1 : p3 ∉ Q1 := by
      intro hp3Q1
      by_cases h31 : p3 = p1
      · exact hv3not (mem_union_left _ ((mem_nbrsIn G).mpr ⟨hv3T, h31 ▸ hv3p3.symm⟩))
      · by_cases h32 : p3 = p2
        · exact hv3not (mem_union_right _ ((mem_nbrsIn G).mpr ⟨hv3T, h32 ▸ hv3p3.symm⟩))
        · have h0 := hTRest p3 hp3Q1 h31 h32
          have hpos : 1 ≤ degIn G T p3 := card_pos.mpr ⟨v3, (mem_nbrsIn G).mpr ⟨hv3T, hv3p3.symm⟩⟩
          omega
    have hp1ne3 : p1 ≠ p3 := fun e => hp3notQ1 (e ▸ hp1Q1)
    have hp2ne3 : p2 ≠ p3 := fun e => hp3notQ1 (e ▸ hp2Q1)
    refine ⟨p1, hp1D', p3, hp3D', hp1ne3, ⟨v0, hv0T, hv0p1⟩, ⟨v3, hv3T, hv3p3⟩, ?_⟩
    -- Prove `IsClean (addEdge G p1 p3) D' b` by bridge contradiction!
    by_contra h2notClean
    have hexQ2 : ∃ Q2, IsSpecialComp (addEdge G p1 p3) D' Q2 b := by
      by_contra hno; push Not at hno
      exact h2notClean ⟨fun Q hQ => hno Q (Or.inl hQ), fun Q hQ => hno Q (Or.inr hQ)⟩
    obtain ⟨Q2, hQ2⟩ := hexQ2
    have hdeg2 := hdegAdd p1 hp1D' p3 hp3D' ⟨v0, hv0T, hv0p1⟩ ⟨v3, hv3T, hv3p3⟩
    obtain ⟨hp1Q2, _, _, _, _, _⟩ :=
      special_in_addEdge_props G hb hClean' hp1D' hp3D' hp1ne3 hdeg2 hQ2
    have hQ1p := specialComp_props (addEdge G p1 p2) (by omega) hdeg1 hQ1
    have hQ2p := specialComp_props (addEdge G p1 p3) (by omega) hdeg2 hQ2
    -- `p1` has `b - 1 ≥ 2` neighbors in `Q1` in `G` (since `p2` is the only edge of `G1 \ G`); pick one `z`!
    have hzPos : 0 < (nbrsIn (addEdge G p1 p2) Q1 p1 \ {p2}).card := by
      have h1 : (nbrsIn (addEdge G p1 p2) Q1 p1).card = b := hQ1p.2.2.2.1 p1 hp1Q1
      have hsub : ({p2} : Finset (Fin n)) ⊆ nbrsIn (addEdge G p1 p2) Q1 p1 :=
        singleton_subset_iff.mpr ((mem_nbrsIn _).mpr ⟨hp2Q1, addEdge_adj_self G hp2ne1.symm⟩)
      rw [card_sdiff_of_subset hsub, h1, card_singleton]; omega
    obtain ⟨z, hz⟩ := card_pos.mp hzPos
    obtain ⟨hzNbr, hzNe2⟩ := mem_sdiff.mp hz
    have hzNe2' : z ≠ p2 := fun e => hzNe2 (mem_singleton.mpr e)
    obtain ⟨hzQ1, hp1z1⟩ := (mem_nbrsIn _).mp hzNbr
    have hzNe1 : z ≠ p1 := ((addEdge G p1 p2).ne_of_adj hp1z1).symm
    have hp1zG : G.Adj p1 z := by
      rcases hp1z1 with h | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩
      · exact h
      · exact (hzNe2' h).elim
      · exact (hp2ne1.symm h).elim
    have hzQ2 : z ∈ Q2 := hQ2p.2.2.2.2.1 p1 hp1Q2 z (hQ1p.1 hzQ1) (Or.inl hp1zG)
    -- `Q1.erase p1` is connected in `addEdge G p1 p2`, hence in `G`, hence in `addEdge G p1 p3`!
    have hconn2 : ∀ x ∈ Q1.erase p1, ∀ y ∈ Q1.erase p1, ReachIn (addEdge G p1 p3) (Q1.erase p1) x y := by
      intro x hx y hy
      have hr1 := specialComp_erase_connected (addEdge G p1 p2) hb hQ1 p1 x hx y hy
      clear hy
      induction hr1 with
      | refl h => exact ReachIn.refl h
      | @step a c' hreach hc' hadj ih =>
        have ha : a ∈ Q1.erase p1 := by cases hreach with | refl h => exact h | step _ h _ => exact h
        have haNe1 : a ≠ p1 := (mem_erase.mp ha).1
        have hcNe1 : c' ≠ p1 := (mem_erase.mp hc').1
        have hadjG : G.Adj a c' := by
          rcases hadj with h | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
          · exact h
          · exact (haNe1 h).elim
          · exact (hcNe1 h).elim
        exact ReachIn.step ih hc' (Or.inl hadjG)
    have hQ1erSubD' : Q1.erase p1 ⊆ D' := Subset.trans (erase_subset p1 Q1) hQ1p.1
    have hQ1erSubQ2 : Q1.erase p1 ⊆ Q2 :=
      subset_of_conn_inter_closed (addEdge G p1 p3) hQ1erSubD' hconn2 hQ2p.2.2.2.2.1
        (mem_erase.mpr ⟨hzNe1, hzQ1⟩) hzQ2
    have hp2Q2 : p2 ∈ Q2 := hQ1erSubQ2 (mem_erase.mpr ⟨hp2ne1, hp2Q1⟩)
    -- Contradiction: `degIn (addEdge G p1 p3) D' p2 = degIn G D' p2 = b - 1 < b`, yet `p2 ∈ Q2` gives `= b`!
    have hd2_2 : degIn (addEdge G p1 p3) D' p2 = b := hQ2p.2.2.1 p2 hp2Q2
    unfold degIn at hd2_2 hd2
    rw [nbrsIn_addEdge_of_ne G D' hp2ne1 hp2ne3] at hd2_2
    omega

/-! ### 1b. Computable boolean checkers for cleanliness, cliques, and solos -/

/-- Computable cleanliness check (`IsClean G D b`) on a bounded-degree set `D`. -/
def isCleanBool (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : Finset (Fin n)) (b : ℕ) : Bool :=
  (componentsOf G D).all (fun Q => !isSpecialCompBool G Q b)

lemma isCleanBool_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {D : Finset (Fin n)}
    (hb : 1 ≤ b) (hdeg : ∀ x ∈ D, degIn G D x ≤ b) :
    isCleanBool G D b = true ↔ IsClean G D b := by
  unfold isCleanBool
  obtain ⟨hprops, _, _⟩ := componentsOf_spec G D
  constructor
  · intro hall
    rw [List.all_eq_true] at hall
    refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩
    · have hcl := cliqueComp_closed G hdeg hQ
      have hQne : Q.Nonempty := card_pos.mp (by have := hQ.2.1; omega)
      have hmem := mem_componentsOf_of_closed_conn G hQ.1 hQne hcl.2.1 hcl.2.2
      have hnot := hall Q hmem
      have htrue : isCliqueCompBool G Q b = true := (isCliqueCompBool_iff G hQ.1).mpr hQ
      simp [isSpecialCompBool, htrue] at hnot
    · have hcl := bicliqueComp_closed G hb hdeg hQ
      have hQne : Q.Nonempty := card_pos.mp (by omega)
      have hmem := mem_componentsOf_of_closed_conn G hQ.1 hQne hcl.2.2.1 hcl.2.2.2
      have hnot := hall Q hmem
      have htrue : isBicliqueCompBool G Q b = true := (isBicliqueCompBool_iff G hb hQ.1).mpr hQ
      simp [isSpecialCompBool, htrue] at hnot
  · intro hcl
    rw [List.all_eq_true]
    intro Q hQ
    simp only [Bool.not_eq_true', isSpecialCompBool, Bool.or_eq_false_iff]
    have hQD : Q ⊆ D := (hprops Q hQ).1
    constructor
    · cases h1 : isCliqueCompBool G Q b with
      | false => rfl
      | true => exact (hcl.1 Q ((isCliqueCompBool_iff G hQD).mp h1)).elim
    · cases h2 : isBicliqueCompBool G Q b with
      | false => rfl
      | true => exact (hcl.2 Q ((isBicliqueCompBool_iff G hb hQD).mp h2)).elim

/-- Computable clique predicate on a finite vertex subset `T`. -/
def isCliqueBool (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n)) : Bool :=
  decide (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y)

lemma isCliqueBool_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n)) :
    isCliqueBool G T = true ↔ IsCliqueIn G T := by
  unfold isCliqueBool IsCliqueIn; simp

/-- Polynomial-time finder for a `b`-clique `T ⊆ S` when `S.card ≤ b + 1` (at most `b + 1` candidates!). -/
def findCliqueOfCard (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (b : ℕ) : Option (Finset (Fin n)) :=
  if S.card = b then
    if isCliqueBool G S then some S else none
  else if S.card = b + 1 then
    (S.sort (· ≤ ·)).findSome? fun x =>
      let T := S.erase x
      if isCliqueBool G T then some T else none
  else none

lemma findCliqueOfCard_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)} (hSle : S.card ≤ b + 1) :
    match findCliqueOfCard G S b with
    | some T => T ⊆ S ∧ T.card = b ∧ IsCliqueIn G T
    | none => ¬ ∃ T : Finset (Fin n), T ⊆ S ∧ T.card = b ∧ IsCliqueIn G T := by
  unfold findCliqueOfCard
  by_cases hEq : S.card = b
  · rw [ite_eq_left hEq]
    cases hcl : isCliqueBool G S with
    | true =>
      simp only [↓reduceIte]
      exact ⟨Subset.rfl, hEq, (isCliqueBool_iff G S).mp hcl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rintro ⟨T, hTS, hTc, hTcl⟩
      have hEqT : T = S := eq_of_subset_of_card_le hTS (by omega)
      subst hEqT
      have := (isCliqueBool_iff G T).mpr hTcl
      simp [hcl] at this
  · rw [ite_eq_right hEq]
    by_cases hEq1 : S.card = b + 1
    · rw [ite_eq_left hEq1]
      cases hf : (S.sort (· ≤ ·)).findSome? (fun x =>
          let T := S.erase x
          if isCliqueBool G T then some T else none) with
      | some T =>
        obtain ⟨x, hxMem, hxRes⟩ := List.exists_of_findSome?_eq_some hf
        have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mp hxMem
        dsimp only at hxRes
        split_ifs at hxRes with hcl
        injection hxRes with hTeq; subst hTeq
        exact ⟨erase_subset x S, by rw [card_erase_of_mem hxS, hEq1]; omega,
          (isCliqueBool_iff G (S.erase x)).mp hcl⟩
      | none =>
        rintro ⟨T, hTS, hTc, hTcl⟩
        have hdiffCard : (S \ T).card = 1 := by rw [card_sdiff_of_subset hTS, hEq1, hTc]; omega
        obtain ⟨x, hxDiff⟩ := card_eq_one.mp hdiffCard
        have hxMem : x ∈ S \ T := hxDiff.symm ▸ mem_singleton_self x
        have hxS : x ∈ S := (mem_sdiff.mp hxMem).1
        have hTeq : T = S.erase x := by
          ext y; simp only [mem_erase]
          constructor
          · intro hyT
            exact ⟨fun e => (mem_sdiff.mp hxMem).2 (e ▸ hyT), hTS hyT⟩
          · rintro ⟨hyx, hyS⟩
            by_contra hyNotT
            have : y ∈ S \ T := mem_sdiff.mpr ⟨hyS, hyNotT⟩
            rw [hxDiff, mem_singleton] at this
            exact hyx this
        have hfn := List.findSome?_eq_none_iff.mp hf x ((Finset.mem_sort (· ≤ ·)).mpr hxS)
        have hclT : isCliqueBool G (S.erase x) = true := (isCliqueBool_iff G (S.erase x)).mpr (hTeq ▸ hTcl)
        simp [hclT] at hfn
    · rw [ite_eq_right hEq1]
      rintro ⟨T, hTS, hTc, _⟩
      have := card_le_card hTS
      omega

/-- Computable set of solos in `D \ I` at a vertex `c ∈ C`. -/
def solosAt (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D I C : Finset (Fin n)) (c : Fin n) : Finset (Fin n) :=
  (D \ I).filter fun y => G.Adj y c ∧ ∀ c' ∈ C.erase c, ¬ G.Adj y c'

private lemma sort_getElem_mem {m k : ℕ} {S : Finset (Fin k)} (hS : (S.sort (· ≤ ·)).length = m) (i : Fin m) :
    (S.sort (· ≤ ·))[i.val]'(by omega) ∈ S :=
  (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)

private lemma sort_getElem_inj {m k : ℕ} {S : Finset (Fin k)} (hS : (S.sort (· ≤ ·)).length = m)
    {i j : Fin m} (h : (S.sort (· ≤ ·))[i.val]'(by omega) = (S.sort (· ≤ ·))[j.val]'(by omega)) :
    i = j := by
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)

private lemma sort_exists_index {m k : ℕ} {S : Finset (Fin k)} (hS : (S.sort (· ≤ ·)).length = m)
    {z : Fin k} (hz : z ∈ S) :
    ∃ i : Fin m, (S.sort (· ≤ ·))[i.val]'(by omega) = z := by
  have hmem : z ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hz
  obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨idx, by omega⟩, hval⟩

private lemma sort_find_eq_some {m k : ℕ} {S : Finset (Fin k)} (hS : (S.sort (· ≤ ·)).length = m)
    (i : Fin m) :
    (List.finRange m).find? (fun j => decide ((S.sort (· ≤ ·))[j.val]'(by omega) = (S.sort (· ≤ ·))[i.val]'(by omega))) = some i := by
  cases hf : (List.finRange m).find? (fun j => decide ((S.sort (· ≤ ·))[j.val]'(by omega) = (S.sort (· ≤ ·))[i.val]'(by omega))) with
  | none =>
    have hnone := List.find?_eq_none.mp hf i (List.mem_finRange i)
    simp at hnone
  | some j =>
    have hjs := List.find?_some hf
    simp only [decide_eq_true_eq] at hjs
    exact congrArg some (sort_getElem_inj hS hjs)

private lemma sort_find_eq_none {m k : ℕ} {S : Finset (Fin k)} (hS : (S.sort (· ≤ ·)).length = m)
    {z : Fin k} (hz : z ∉ S) :
    (List.finRange m).find? (fun j => decide ((S.sort (· ≤ ·))[j.val]'(by omega) = z)) = none := by
  rw [List.find?_eq_none]
  intro j _
  simp only [decide_eq_true_eq]
  intro heq
  exact hz (heq ▸ sort_getElem_mem hS j)

/-! ### 2. Local deletion state, records, and Lemma 9.5 (`lem:common`) lifting -/

/-- Local invariants of Section 9.4 (equation (9.1) + cleanliness/bipartiteness). -/
structure LocalState (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D C M W I : Finset (Fin n)) (b q : ℕ) : Prop where
  hb : 2 ≤ b
  hDC : Disjoint D C
  hDW : Disjoint D W
  hCW : Disjoint C W
  hMC : M ⊆ C
  hID : I ⊆ D
  hIiso : ∀ y ∈ I, nbrsIn G D y = ∅ ∧ nbrsIn G C y = ∅
  hDcard : D.card = b * q + 1
  hDdeg : ∀ y ∈ D, degIn G D y ≤ b
  hCdeg : ∀ c ∈ C \ M, degIn G D c ≤ b + 1
  hTot : ∀ y ∈ D \ I, degIn G D y + degIn G C y + degIn G W y ≤ b + 1
  hCind : IsIndep G C
  hWind : IsIndep G W
  hCWno : ∀ c ∈ C, ∀ w ∈ W, ¬ G.Adj c w
  hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b)

/-- One recorded local clique deletion `(T, c)` transitioning `(Gbefore, Dbefore, Cbefore)`
to `(Gafter, Dbefore \ T, Cbefore.erase c)`. -/
structure DelRec (n : ℕ) where
  T : Finset (Fin n)
  c : Fin n
  Gbefore : SimpleGraph (Fin n)
  Gafter : SimpleGraph (Fin n)
  Dbefore : Finset (Fin n)
  Cbefore : Finset (Fin n)
  decBefore : DecidableRel Gbefore.Adj

/-- Structural validity of a single deletion record `rec`, containing everything needed for
both single lifting (`liftStep`) and common lifting (`commonLiftStep`, Lemma 9.5). -/
def DelRecValid (W I : Finset (Fin n)) (b : ℕ) (rec : DelRec n) : Prop :=
  let D' := rec.Dbefore \ rec.T
  let C' := rec.Cbefore.erase rec.c
  let U' := D' ∪ C' ∪ W
  Disjoint rec.Dbefore rec.Cbefore ∧ Disjoint rec.Dbefore W ∧ Disjoint rec.Cbefore W ∧
  rec.T ⊆ rec.Dbefore \ I ∧ rec.T.card = b ∧
  rec.c ∈ rec.Cbefore ∧
  (∀ v ∈ rec.T, rec.Gbefore.Adj v rec.c) ∧
  (∀ v ∈ rec.T, ∀ c' ∈ C', ¬ rec.Gbefore.Adj v c') ∧
  (∀ x ∈ insert rec.c rec.T, ∀ y ∈ insert rec.c rec.T, x ≠ y → rec.Gbefore.Adj x y) ∧
  -- Each removed vertex has at most 1 neighbor (its port) in `U'`
  (∀ x ∈ insert rec.c rec.T, ∀ p1 ∈ U', ∀ p2 ∈ U', rec.Gbefore.Adj x p1 → rec.Gbefore.Adj x p2 → p1 = p2) ∧
  -- `Gafter` keeps all edges of `Gbefore` on `U'`
  (∀ x ∈ U', ∀ y ∈ U', rec.Gbefore.Adj x y → rec.Gafter.Adj x y) ∧
  -- `Gafter` agrees with `Gbefore` on all edges touching `C'`
  (∀ x ∈ U', ∀ c' ∈ C', rec.Gafter.Adj x c' ↔ rec.Gbefore.Adj x c') ∧
  -- Port rule: either some `x ∈ insert c T` has no neighbor in `U'`, or two ports are adjacent in `Gafter`
  ((∃ x ∈ insert rec.c rec.T, ∀ p ∈ U', ¬ rec.Gbefore.Adj x p) ∨
   (∃ x1 ∈ insert rec.c rec.T, ∃ x2 ∈ insert rec.c rec.T,
     ∃ p1 ∈ U', ∃ p2 ∈ U', rec.Gbefore.Adj x1 p1 ∧ rec.Gbefore.Adj x2 p2 ∧ rec.Gafter.Adj p1 p2)) ∧
  -- Common-lift monotonicity for `b ≥ 3`: any `w ∈ D'` with `b` neighbors in `D'` and a neighbor in `C'`
  -- under `Gafter` keeps the same properties under `Gbefore` and has at most 1 neighbor in `insert c T`!
  (3 ≤ b → ∀ w ∈ D', (∃ S : Finset (Fin n), S ⊆ D' ∧ S.card = b ∧ ∀ y ∈ S, rec.Gafter.Adj w y) →
    (∃ c' ∈ C', rec.Gafter.Adj w c') →
    (∃ S0 : Finset (Fin n), S0 ⊆ rec.Dbefore ∧ S0.card = b ∧ ∀ y ∈ S0, rec.Gbefore.Adj w y) ∧
    (∃ c' ∈ rec.Cbefore, rec.Gbefore.Adj w c') ∧
    (∀ x1 ∈ insert rec.c rec.T, ∀ x2 ∈ insert rec.c rec.T,
      rec.Gbefore.Adj w x1 → rec.Gbefore.Adj w x2 → x1 = x2))

/-- Validity of a reverse-chronological deletion list `recs` (newest deletion at head)
connecting `(G0, D0, C0)` down to `(Gcur, Dcur, Ccur)`. -/
def DelChainValid (W I : Finset (Fin n)) (b : ℕ) :
    SimpleGraph (Fin n) → SimpleGraph (Fin n) → Finset (Fin n) → Finset (Fin n) →
    Finset (Fin n) → Finset (Fin n) → List (DelRec n) → Prop
  | G0, Gcur, D0, Dcur, C0, Ccur, [] => G0 = Gcur ∧ D0 = Dcur ∧ C0 = Ccur
  | G0, Gcur, D0, Dcur, C0, Ccur, dr :: tl =>
    DelRecValid W I b dr ∧
    dr.Gafter = Gcur ∧
    dr.Dbefore \ dr.T = Dcur ∧
    dr.Cbefore.erase dr.c = Ccur ∧
    DelChainValid W I b G0 dr.Gbefore D0 dr.Dbefore C0 dr.Cbefore tl

/-- Computable single lift step (Lemma 9.5 part 1). -/
def liftStep_fn (W : Finset (Fin n)) (b : ℕ) (rec : DelRec n) (Lset : Finset (Fin r))
    (f : Fin n → Fin r) : Fin n → Fin r :=
  letI : DecidableRel rec.Gbefore.Adj := rec.decBefore
  let D' := rec.Dbefore \ rec.T
  let C' := rec.Cbefore.erase rec.c
  let U' := D' ∪ C' ∪ W
  let K := insert rec.c rec.T
  let ks := K.sort (· ≤ ·)
  let ls := Lset.sort (· ≤ ·)
  if hks : ks.length = b + 1 then
    if hls : ls.length = b + 1 then
      if hb : 2 ≤ b then
        let vOf : Fin (b + 1) → Fin n := fun i => ks[i.val]'(by omega)
        let cOf : Fin (b + 1) → Fin r := fun α => ls[α.val]'(by omega)
        let L : Fin (b + 1) → Finset (Fin (b + 1)) := fun i =>
          univ.filter fun α => ∀ p ∈ U', rec.Gbefore.Adj (vOf i) p → f p ≠ cOf α
        let i0 : Fin (b + 1) := ⟨0, by omega⟩
        let j0 : Fin (b + 1) := ⟨1, by omega⟩
        let π := (DenseLift.assign L i0 j0).1
        fun z =>
          match (List.finRange (b + 1)).find? (fun i => decide (vOf i = z)) with
          | some i => cOf (π i)
          | none => f z
      else f
    else f
  else f

set_option maxHeartbeats 1200000 in
/-- Specification of `liftStep_fn` (Lemma 9.5 part 1). -/
theorem liftStep_fn_spec {W I : Finset (Fin n)} {rec : DelRec n} {Lset : Finset (Fin r)}
    {f : Fin n → Fin r} (hb : 2 ≤ b) (hLcard : Lset.card = b + 1)
    (hrec : DelRecValid W I b rec)
    (hf : IsProperOn rec.Gafter ((rec.Dbefore \ rec.T) ∪ rec.Cbefore.erase rec.c ∪ W) r f) :
    let f' := liftStep_fn W b rec Lset f
    (∀ z, z ∉ insert rec.c rec.T → f' z = f z) ∧
    IsProperOn rec.Gbefore (rec.Dbefore ∪ rec.Cbefore ∪ W) r f' ∧
    (∀ α ∈ Lset, (colorClassOn (insert rec.c rec.T) f' α).card = 1) ∧
    (∀ z ∈ insert rec.c rec.T, f' z ∈ Lset) := by
  let : DecidableRel rec.Gbefore.Adj := rec.decBefore
  obtain ⟨hDC, hDW, hCW, hTsub, hTcard, hcC, _, _, _, hPortUniq, hGmono, _, hPortRule, _⟩ := hrec
  set D' := rec.Dbefore \ rec.T
  set C' := rec.Cbefore.erase rec.c
  set U' := D' ∪ C' ∪ W
  set K := insert rec.c rec.T
  have hcNotT : rec.c ∉ rec.T := fun h => Finset.disjoint_left.mp hDC (sdiff_subset (hTsub h)) hcC
  have hKcard : K.card = b + 1 := by rw [card_insert_of_notMem hcNotT, hTcard]
  have hks : (K.sort (· ≤ ·)).length = b + 1 := by rw [Finset.length_sort]; exact hKcard
  have hls : (Lset.sort (· ≤ ·)).length = b + 1 := by rw [Finset.length_sort]; exact hLcard
  have hUnionEq : rec.Dbefore ∪ rec.Cbefore ∪ W = K ∪ U' := by
    ext x; simp only [K, U', D', C', mem_union, mem_insert, mem_sdiff, mem_erase]
    have hTsubD : rec.T ⊆ rec.Dbefore := Subset.trans hTsub sdiff_subset
    constructor
    · rintro ((hxD | hxC) | hxW)
      · by_cases hxT : x ∈ rec.T; exact Or.inl (Or.inr hxT); exact Or.inr (Or.inl (Or.inl ⟨hxD, hxT⟩))
      · by_cases hxc : x = rec.c; exact Or.inl (Or.inl hxc); exact Or.inr (Or.inl (Or.inr ⟨hxc, hxC⟩))
      · exact Or.inr (Or.inr hxW)
    · rintro ((rfl | hxT) | ((⟨hxD, _⟩ | ⟨_, hxC⟩) | hxW))
      · exact Or.inl (Or.inr hcC)
      · exact Or.inl (Or.inl (hTsubD hxT))
      · exact Or.inl (Or.inl hxD)
      · exact Or.inl (Or.inr hxC)
      · exact Or.inr hxW
  let vOf : Fin (b + 1) → Fin n := fun i => (K.sort (· ≤ ·))[i.val]'(by omega)
  let cOf : Fin (b + 1) → Fin r := fun α => (Lset.sort (· ≤ ·))[α.val]'(by omega)
  let L : Fin (b + 1) → Finset (Fin (b + 1)) := fun i =>
    univ.filter fun α => ∀ p ∈ U', rec.Gbefore.Adj (vOf i) p → f p ≠ cOf α
  have hLsize : ∀ i : Fin (b + 1), b + 1 ≤ (L i).card + 1 := fun i => by
    by_cases hex : ∃ p ∈ U', rec.Gbefore.Adj (vOf i) p
    · obtain ⟨p, hpU', hadj⟩ := hex
      by_cases hfp : f p ∈ Lset
      · obtain ⟨α0, hα0⟩ := sort_exists_index hls hfp
        have hsub : univ.erase α0 ⊆ L i := fun α hα => by
          refine mem_filter.mpr ⟨mem_univ α, fun q hq hadjq => ?_⟩
          have hqp : q = p := hPortUniq (vOf i) (sort_getElem_mem hks i) q hq p hpU' hadjq hadj
          subst q
          intro e
          have h2 : α = α0 := sort_getElem_inj hls (e.symm.trans hα0.symm)
          exact (mem_erase.mp hα).1 h2
        have hc := card_le_card hsub
        rw [card_erase_of_mem (mem_univ α0), card_univ, Fintype.card_fin] at hc; omega
      · have heq : L i = univ := by
          ext α; simp only [L, mem_filter, mem_univ, true_and, iff_true]
          intro q hq hadjq e
          have hqp : q = p := hPortUniq (vOf i) (sort_getElem_mem hks i) q hq p hpU' hadjq hadj
          subst q; exact hfp (e ▸ sort_getElem_mem hls α)
        rw [heq, card_univ, Fintype.card_fin]; omega
    · push Not at hex
      have heq : L i = univ := by
        ext α; simp only [L, mem_filter, mem_univ, true_and, iff_true]
        intro q hq hadjq; exact (hex q hq hadjq).elim
      rw [heq, card_univ, Fintype.card_fin]; omega
  have hLcover : ∀ α : Fin (b + 1), ∃ i : Fin (b + 1), α ∈ L i := fun α => by
    rcases hPortRule with ⟨x, hxK, hnoP⟩ | ⟨x1, hx1K, x2, hx2K, p1, hp1U', p2, hp2U', hadj1, hadj2, hp12⟩
    · obtain ⟨i, hi⟩ := sort_exists_index hks hxK
      refine ⟨i, mem_filter.mpr ⟨mem_univ α, fun p hp hadj => ?_⟩⟩
      exact (hnoP p hp (hi ▸ hadj)).elim
    · have hneCol : f p1 ≠ f p2 := hf p1 hp1U' p2 hp2U' hp12
      by_cases h1 : f p1 = cOf α
      · obtain ⟨i2, hi2⟩ := sort_exists_index hks hx2K
        refine ⟨i2, mem_filter.mpr ⟨mem_univ α, fun q hq hadjq => ?_⟩⟩
        have hq2 : q = p2 := hPortUniq x2 hx2K q hq p2 hp2U' (hi2 ▸ hadjq) hadj2
        rw [hq2, ← h1]; exact hneCol.symm
      · obtain ⟨i1, hi1⟩ := sort_exists_index hks hx1K
        refine ⟨i1, mem_filter.mpr ⟨mem_univ α, fun q hq hadjq => ?_⟩⟩
        have hq1 : q = p1 := hPortUniq x1 hx1K q hq p1 hp1U' (hi1 ▸ hadjq) hadj1
        rw [hq1]; exact h1
  let i0 : Fin (b + 1) := ⟨0, by omega⟩
  let j0 : Fin (b + 1) := ⟨1, by omega⟩
  have hij : i0 ≠ j0 := by intro e; have := congrArg Fin.val e; simp [i0, j0] at this
  have hi0ne : (L i0).Nonempty := card_pos.mp (by have := hLsize i0; omega)
  obtain ⟨hinj, hmemL, _⟩ := DenseLift.assign_spec L i0 j0 hij hi0ne (fun x _ => hLsize x) hLcover
  let π := (DenseLift.assign L i0 j0).1
  have hbij : Function.Bijective π := Finite.injective_iff_bijective.mp hinj
  have hfn_eq : liftStep_fn W b rec Lset f = fun z =>
      match (List.finRange (b + 1)).find? (fun i => decide (vOf i = z)) with
      | some i => cOf (π i)
      | none => f z := by
    unfold liftStep_fn
    dsimp only
    rw [dite_eq_left hks, dite_eq_left hls, dite_eq_left hb]
  have hval_in : ∀ i : Fin (b + 1), liftStep_fn W b rec Lset f (vOf i) = cOf (π i) := fun i => by
    rw [hfn_eq]; dsimp only
    rw [sort_find_eq_some hks i]
  have hval_out : ∀ z, z ∉ K → liftStep_fn W b rec Lset f z = f z := fun z hz => by
    rw [hfn_eq]; dsimp only
    rw [sort_find_eq_none hks hz]
  refine ⟨hval_out, ?_, ?_, ?_⟩
  · rw [hUnionEq]
    intro x hx y hy hxy
    by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
    · obtain ⟨ix, rfl⟩ := sort_exists_index hks hxK
      obtain ⟨iy, rfl⟩ := sort_exists_index hks hyK
      rw [hval_in ix, hval_in iy]
      intro e
      have hixiy : ix = iy := hinj (sort_getElem_inj hls e)
      subst hixiy; exact rec.Gbefore.loopless.irrefl _ hxy
    · obtain ⟨ix, rfl⟩ := sort_exists_index hks hxK
      have hyU' : y ∈ U' := (mem_union.mp hy).resolve_left hyK
      rw [hval_in ix, hval_out y hyK]
      exact ((mem_filter.mp (hmemL ix)).2 y hyU' hxy).symm
    · obtain ⟨iy, rfl⟩ := sort_exists_index hks hyK
      have hxU' : x ∈ U' := (mem_union.mp hx).resolve_left hxK
      rw [hval_out x hxK, hval_in iy]
      exact (mem_filter.mp (hmemL iy)).2 x hxU' hxy.symm
    · have hxU' : x ∈ U' := (mem_union.mp hx).resolve_left hxK
      have hyU' : y ∈ U' := (mem_union.mp hy).resolve_left hyK
      rw [hval_out x hxK, hval_out y hyK]
      exact hf x hxU' y hyU' (hGmono x hxU' y hyU' hxy)
  · intro α hα
    obtain ⟨j, hj⟩ := sort_exists_index hls hα
    obtain ⟨i, hi⟩ := hbij.2 j
    have hEq : colorClassOn K (liftStep_fn W b rec Lset f) α = {vOf i} := by
      ext z; simp only [colorClassOn, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hzK, hfz⟩
        obtain ⟨iz, rfl⟩ := sort_exists_index hks hzK
        rw [hval_in iz] at hfz
        have h1 : π iz = j := sort_getElem_inj hls (hfz.trans hj.symm)
        have h2 : iz = i := hinj (h1.trans hi.symm)
        rw [h2]
      · rintro rfl
        refine ⟨sort_getElem_mem hks i, ?_⟩
        rw [hval_in i, hi]; exact hj
    rw [hEq, card_singleton]
  · intro z hz
    obtain ⟨iz, rfl⟩ := sort_exists_index hks hz
    rw [hval_in iz]
    exact sort_getElem_mem hls (π iz)

/-- **Single lift step (Lemma 9.5 part 1)**: given a proper coloring `f` on `rec.Gafter` over `U'`,
extend `f` to `insert rec.c rec.T` using each color of `Lset` (`|Lset| = b + 1`) exactly once! -/
theorem liftStep {W I : Finset (Fin n)} {rec : DelRec n} {Lset : Finset (Fin r)}
    {f : Fin n → Fin r} (hb : 2 ≤ b) (hLcard : Lset.card = b + 1)
    (hrec : DelRecValid W I b rec)
    (hf : IsProperOn rec.Gafter ((rec.Dbefore \ rec.T) ∪ rec.Cbefore.erase rec.c ∪ W) r f) :
    ∃ f' : Fin n → Fin r,
      (∀ z, z ∉ insert rec.c rec.T → f' z = f z) ∧
      IsProperOn rec.Gbefore (rec.Dbefore ∪ rec.Cbefore ∪ W) r f' ∧
      (∀ α ∈ Lset, (colorClassOn (insert rec.c rec.T) f' α).card = 1) ∧
      (∀ z ∈ insert rec.c rec.T, f' z ∈ Lset) :=
  ⟨liftStep_fn W b rec Lset f, liftStep_fn_spec hb hLcard hrec hf⟩

/-- Computable common lift step (Lemma 9.5 part 2, `b ≥ 3`). -/
def commonLiftStep_fn (W : Finset (Fin n)) (b : ℕ) (rec : DelRec n) (Lset : Finset (Fin r))
    (w : Fin n) (f1 f2 : Fin n → Fin r) : Fin n → Fin r :=
  letI : DecidableRel rec.Gbefore.Adj := rec.decBefore
  let D' := rec.Dbefore \ rec.T
  let C' := rec.Cbefore.erase rec.c
  let U' := D' ∪ C' ∪ W
  let K := insert rec.c rec.T
  let ks := K.sort (· ≤ ·)
  let ls := Lset.sort (· ≤ ·)
  if hks : ks.length = b + 1 then
    if hls : ls.length = b + 1 then
      if hb : 3 ≤ b then
        let vOf : Fin (b + 1) → Fin n := fun i => ks[i.val]'(by omega)
        let cOf : Fin (b + 1) → Fin r := fun α => ls[α.val]'(by omega)
        let L1 : Fin (b + 1) → Finset (Fin (b + 1)) := fun i =>
          univ.filter fun α => ∀ p ∈ U', rec.Gbefore.Adj (vOf i) p → f1 p ≠ cOf α
        let L2 : Fin (b + 1) → Finset (Fin (b + 1)) := fun i =>
          univ.filter fun α => ∀ p ∈ U', rec.Gbefore.Adj (vOf i) p → f2 p ≠ cOf α
        let iW : Fin (b + 1) :=
          ((List.finRange (b + 1)).find? (fun i => decide (rec.Gbefore.Adj w (vOf i)))).getD ⟨0, by omega⟩
        let jW : Fin (b + 1) := ⟨(iW.val + 1) % (b + 1), Nat.mod_lt _ (by omega)⟩
        let π := (DenseLift.assign (fun x => L1 x ∩ L2 x) iW jW).1
        fun z =>
          match (List.finRange (b + 1)).find? (fun i => decide (vOf i = z)) with
          | some i => cOf (π i)
          | none => f1 z
      else f1
    else f1
  else f1

set_option maxHeartbeats 1600000 in
/-- Specification of `commonLiftStep_fn` (Lemma 9.5 part 2, `b ≥ 3`). -/
theorem commonLiftStep_fn_spec {W I : Finset (Fin n)} {rec : DelRec n} {Lset : Finset (Fin r)}
    {f1 f2 : Fin n → Fin r} {w : Fin n} (hb : 3 ≤ b) (hLcard : Lset.card = b + 1)
    (hrec : DelRecValid W I b rec)
    (hwD' : w ∈ rec.Dbefore \ rec.T)
    (hwDeg : ∃ S : Finset (Fin n), S ⊆ rec.Dbefore \ rec.T ∧ S.card = b ∧ ∀ y ∈ S, rec.Gafter.Adj w y)
    (hwC' : ∃ c' ∈ rec.Cbefore.erase rec.c, rec.Gafter.Adj w c')
    (hf1 : IsProperOn rec.Gafter ((rec.Dbefore \ rec.T) ∪ rec.Cbefore.erase rec.c ∪ W) r f1)
    (hf2 : IsProperOn rec.Gafter ((rec.Dbefore \ rec.T) ∪ rec.Cbefore.erase rec.c ∪ W) r f2)
    (hsame : ∀ z, z ≠ w → f1 z = f2 z) :
    let assign := commonLiftStep_fn W b rec Lset w f1 f2
    let K := insert rec.c rec.T
    let f1' := fun z => if z ∈ K then assign z else f1 z
    let f2' := fun z => if z ∈ K then assign z else f2 z
    IsProperOn rec.Gbefore (rec.Dbefore ∪ rec.Cbefore ∪ W) r f1' ∧
    IsProperOn rec.Gbefore (rec.Dbefore ∪ rec.Cbefore ∪ W) r f2' ∧
    (∀ α ∈ Lset, (colorClassOn K assign α).card = 1) ∧
    (∀ z ∈ K, assign z ∈ Lset) ∧
    (∃ S0 : Finset (Fin n), S0 ⊆ rec.Dbefore ∧ S0.card = b ∧ ∀ y ∈ S0, rec.Gbefore.Adj w y) ∧
    (∃ c' ∈ rec.Cbefore, rec.Gbefore.Adj w c') := by
  let : DecidableRel rec.Gbefore.Adj := rec.decBefore
  obtain ⟨hDC, hDW, hCW, hTsub, hTcard, hcC, _, _, _, hPortUniq, hGmono, _, hPortRule, hCommon⟩ := hrec
  obtain ⟨hS0, hC0, hwAtMost1⟩ := hCommon hb w hwD' hwDeg hwC'
  set D' := rec.Dbefore \ rec.T
  set C' := rec.Cbefore.erase rec.c
  set U' := D' ∪ C' ∪ W
  set K := insert rec.c rec.T
  have hcNotT : rec.c ∉ rec.T := fun h => Finset.disjoint_left.mp hDC (sdiff_subset (hTsub h)) hcC
  have hKcard : K.card = b + 1 := by rw [card_insert_of_notMem hcNotT, hTcard]
  have hks : (K.sort (· ≤ ·)).length = b + 1 := by rw [Finset.length_sort]; exact hKcard
  have hls : (Lset.sort (· ≤ ·)).length = b + 1 := by rw [Finset.length_sort]; exact hLcard
  have hUnionEq : rec.Dbefore ∪ rec.Cbefore ∪ W = K ∪ U' := by
    ext x; simp only [K, U', D', C', mem_union, mem_insert, mem_sdiff, mem_erase]
    have hTsubD : rec.T ⊆ rec.Dbefore := Subset.trans hTsub sdiff_subset
    constructor
    · rintro ((hxD | hxC) | hxW)
      · by_cases hxT : x ∈ rec.T; exact Or.inl (Or.inr hxT); exact Or.inr (Or.inl (Or.inl ⟨hxD, hxT⟩))
      · by_cases hxc : x = rec.c; exact Or.inl (Or.inl hxc); exact Or.inr (Or.inl (Or.inr ⟨hxc, hxC⟩))
      · exact Or.inr (Or.inr hxW)
    · rintro ((rfl | hxT) | ((⟨hxD, _⟩ | ⟨_, hxC⟩) | hxW))
      · exact Or.inl (Or.inr hcC)
      · exact Or.inl (Or.inl (hTsubD hxT))
      · exact Or.inl (Or.inl hxD)
      · exact Or.inl (Or.inr hxC)
      · exact Or.inr hxW
  let vOf : Fin (b + 1) → Fin n := fun i => (K.sort (· ≤ ·))[i.val]'(by omega)
  let cOf : Fin (b + 1) → Fin r := fun α => (Lset.sort (· ≤ ·))[α.val]'(by omega)
  let L1 : Fin (b + 1) → Finset (Fin (b + 1)) := fun i =>
    univ.filter fun α => ∀ p ∈ U', rec.Gbefore.Adj (vOf i) p → f1 p ≠ cOf α
  let L2 : Fin (b + 1) → Finset (Fin (b + 1)) := fun i =>
    univ.filter fun α => ∀ p ∈ U', rec.Gbefore.Adj (vOf i) p → f2 p ≠ cOf α
  have hmkSize : ∀ (f : Fin n → Fin r) (i : Fin (b + 1)),
      b + 1 ≤ (univ.filter fun α : Fin (b + 1) => ∀ p ∈ U', rec.Gbefore.Adj (vOf i) p → f p ≠ cOf α).card + 1 := by
    intro f i
    by_cases hex : ∃ p ∈ U', rec.Gbefore.Adj (vOf i) p
    · obtain ⟨p, hpU', hadj⟩ := hex
      by_cases hfp : f p ∈ Lset
      · obtain ⟨α0, hα0⟩ := sort_exists_index hls hfp
        have hsub : univ.erase α0 ⊆ univ.filter fun α => ∀ q ∈ U', rec.Gbefore.Adj (vOf i) q → f q ≠ cOf α := by
          intro α hα; refine mem_filter.mpr ⟨mem_univ α, fun q hq hadjq e => ?_⟩
          have hqp : q = p := hPortUniq (vOf i) (sort_getElem_mem hks i) q hq p hpU' hadjq hadj
          subst q
          have h2 : α = α0 := sort_getElem_inj hls (e.symm.trans hα0.symm)
          exact (mem_erase.mp hα).1 h2
        have hc := card_le_card hsub
        rw [card_erase_of_mem (mem_univ α0), card_univ, Fintype.card_fin] at hc; omega
      · have heq : (univ.filter fun α => ∀ q ∈ U', rec.Gbefore.Adj (vOf i) q → f q ≠ cOf α) = univ := by
          ext α; simp only [mem_filter, mem_univ, true_and, iff_true]
          intro q hq hadjq e
          have hqp : q = p := hPortUniq (vOf i) (sort_getElem_mem hks i) q hq p hpU' hadjq hadj
          subst q; exact hfp (e ▸ sort_getElem_mem hls α)
        rw [heq, card_univ, Fintype.card_fin]; omega
    · push Not at hex
      have heq : (univ.filter fun α => ∀ q ∈ U', rec.Gbefore.Adj (vOf i) q → f q ≠ cOf α) = univ := by
        ext α; simp only [mem_filter, mem_univ, true_and, iff_true]
        intro q hq hadjq; exact (hex q hq hadjq).elim
      rw [heq, card_univ, Fintype.card_fin]; omega
  have hmkCover : ∀ (f : Fin n → Fin r), IsProperOn rec.Gafter U' r f →
      ∀ α : Fin (b + 1), ∃ i : Fin (b + 1), α ∈ univ.filter fun α => ∀ p ∈ U', rec.Gbefore.Adj (vOf i) p → f p ≠ cOf α := by
    intro f hf α
    rcases hPortRule with ⟨x, hxK, hnoP⟩ | ⟨x1, hx1K, x2, hx2K, p1, hp1U', p2, hp2U', hadj1, hadj2, hp12⟩
    · obtain ⟨i, hi⟩ := sort_exists_index hks hxK
      refine ⟨i, mem_filter.mpr ⟨mem_univ α, fun p hp hadj => ?_⟩⟩
      exact (hnoP p hp (hi ▸ hadj)).elim
    · have hneCol : f p1 ≠ f p2 := hf p1 hp1U' p2 hp2U' hp12
      by_cases h1 : f p1 = cOf α
      · obtain ⟨i2, hi2⟩ := sort_exists_index hks hx2K
        refine ⟨i2, mem_filter.mpr ⟨mem_univ α, fun q hq hadjq => ?_⟩⟩
        rw [hPortUniq x2 hx2K q hq p2 hp2U' (hi2 ▸ hadjq) hadj2, ← h1]; exact hneCol.symm
      · obtain ⟨i1, hi1⟩ := sort_exists_index hks hx1K
        refine ⟨i1, mem_filter.mpr ⟨mem_univ α, fun q hq hadjq => ?_⟩⟩
        rw [hPortUniq x1 hx1K q hq p1 hp1U' (hi1 ▸ hadjq) hadj1]; exact h1
  let iW : Fin (b + 1) :=
    ((List.finRange (b + 1)).find? (fun i => decide (rec.Gbefore.Adj w (vOf i)))).getD ⟨0, by omega⟩
  have hsameRow : ∀ i : Fin (b + 1), i ≠ iW → L1 i = L2 i := fun i hi => by
    have hnoW : ¬ rec.Gbefore.Adj w (vOf i) := by
      intro hadj
      cases hfW : (List.finRange (b + 1)).find? (fun j => decide (rec.Gbefore.Adj w (vOf j))) with
      | none =>
        have hnone := List.find?_eq_none.mp hfW i (List.mem_finRange i)
        simp [hadj] at hnone
      | some j =>
        have hjadj : rec.Gbefore.Adj w (vOf j) := by
          have hs := List.find?_some hfW; simpa only [decide_eq_true_eq] using hs
        have hiW_eq : iW = j := by simp [iW, hfW]
        have heqVal : vOf i = vOf j :=
          hwAtMost1 (vOf i) (sort_getElem_mem hks i) (vOf j) (sort_getElem_mem hks j) hadj hjadj
        exact hi (hiW_eq ▸ sort_getElem_inj hks heqVal)
    ext α; simp only [L1, L2, mem_filter, mem_univ, true_and]
    refine forall_congr' fun p => forall_congr' fun _ => forall_congr' fun hadj => ?_
    have hpw : p ≠ w := fun e => hnoW (e ▸ hadj.symm)
    rw [hsame p hpw]
  let jW : Fin (b + 1) := ⟨(iW.val + 1) % (b + 1), Nat.mod_lt _ (by omega)⟩
  have hijW : iW ≠ jW := by
    intro e; have hv := congrArg Fin.val e; dsimp only [jW] at hv
    have hlt := iW.isLt
    by_cases h1 : iW.val + 1 < b + 1
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have : iW.val + 1 = b + 1 := by omega
      rw [this, Nat.mod_self] at hv; omega
  obtain ⟨hinj, hmem12, _⟩ :=
    DenseLift.common L1 L2 iW jW hijW (by omega) (hmkSize f1) (hmkSize f2) hsameRow
      (hmkCover f1 hf1) (hmkCover f2 hf2)
  let π := (DenseLift.assign (fun x => L1 x ∩ L2 x) iW jW).1
  have hbij : Function.Bijective π := Finite.injective_iff_bijective.mp hinj
  have hfn_eq : commonLiftStep_fn W b rec Lset w f1 f2 = fun z =>
      match (List.finRange (b + 1)).find? (fun i => decide (vOf i = z)) with
      | some i => cOf (π i)
      | none => f1 z := by
    unfold commonLiftStep_fn
    dsimp only
    rw [dite_eq_left hks, dite_eq_left hls, dite_eq_left hb]
  have hval_in : ∀ i : Fin (b + 1), commonLiftStep_fn W b rec Lset w f1 f2 (vOf i) = cOf (π i) := fun i => by
    rw [hfn_eq]; dsimp only
    rw [sort_find_eq_some hks i]
  have hval_in' : ∀ i : Fin (b + 1),
      commonLiftStep_fn W b rec Lset w f1 f2 ((K.sort (· ≤ ·))[i.val]'(by omega)) = cOf (π i) := hval_in
  have hprop_of : ∀ (f : Fin n → Fin r), IsProperOn rec.Gafter U' r f →
      (∀ i : Fin (b + 1), π i ∈ univ.filter fun α => ∀ p ∈ U', rec.Gbefore.Adj (vOf i) p → f p ≠ cOf α) →
      IsProperOn rec.Gbefore (rec.Dbefore ∪ rec.Cbefore ∪ W) r
        (fun z => if z ∈ K then commonLiftStep_fn W b rec Lset w f1 f2 z else f z) := by
    intro f hf hmemF
    rw [hUnionEq]
    intro x hx y hy hxy
    by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
    · obtain ⟨ix, rfl⟩ := sort_exists_index hks hxK
      obtain ⟨iy, rfl⟩ := sort_exists_index hks hyK
      dsimp only
      rw [ite_eq_left hxK, ite_eq_left hyK, hval_in' ix, hval_in' iy]
      intro e
      have hixiy : ix = iy := hinj (sort_getElem_inj hls e)
      subst hixiy; exact rec.Gbefore.loopless.irrefl _ hxy
    · obtain ⟨ix, rfl⟩ := sort_exists_index hks hxK
      have hyU' : y ∈ U' := (mem_union.mp hy).resolve_left hyK
      dsimp only
      rw [ite_eq_left hxK, ite_eq_right hyK, hval_in' ix]
      exact ((mem_filter.mp (hmemF ix)).2 y hyU' hxy).symm
    · obtain ⟨iy, rfl⟩ := sort_exists_index hks hyK
      have hxU' : x ∈ U' := (mem_union.mp hx).resolve_left hxK
      dsimp only
      rw [ite_eq_right hxK, ite_eq_left hyK, hval_in' iy]
      exact (mem_filter.mp (hmemF iy)).2 x hxU' hxy.symm
    · have hxU' : x ∈ U' := (mem_union.mp hx).resolve_left hxK
      have hyU' : y ∈ U' := (mem_union.mp hy).resolve_left hyK
      simp only [ite_eq_right hxK, ite_eq_right hyK]
      exact hf x hxU' y hyU' (hGmono x hxU' y hyU' hxy)
  refine ⟨hprop_of f1 hf1 (fun i => (hmem12 i).1), hprop_of f2 hf2 (fun i => (hmem12 i).2),
    ?_, ?_, hS0, hC0⟩
  · intro α hα
    obtain ⟨j, hj⟩ := sort_exists_index hls hα
    obtain ⟨i, hi⟩ := hbij.2 j
    have hEq : colorClassOn K (commonLiftStep_fn W b rec Lset w f1 f2) α = {vOf i} := by
      ext z; simp only [colorClassOn, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hzK, hfz⟩
        obtain ⟨iz, rfl⟩ := sort_exists_index hks hzK
        rw [hval_in iz] at hfz
        have h1 : π iz = j := sort_getElem_inj hls (hfz.trans hj.symm)
        have h2 : iz = i := hinj (h1.trans hi.symm)
        rw [h2]
      · rintro rfl
        refine ⟨sort_getElem_mem hks i, ?_⟩
        rw [hval_in i, hi]; exact hj
    rw [hEq, card_singleton]
  · intro z hz
    obtain ⟨iz, rfl⟩ := sort_exists_index hks hz
    rw [hval_in iz]
    exact sort_getElem_mem hls (π iz)

/-- **Common lift step (Lemma 9.5 part 2, `b ≥ 3`)**: given TWO proper colorings `f1, f2` on
`rec.Gafter` over `U'` differing ONLY at a vertex `w ∈ D'` with `b` neighbors in `D'` and a
neighbor in `C'`, ONE SINGLE coloring of `insert rec.c rec.T` extends BOTH `f1` and `f2`! -/
theorem commonLiftStep {W I : Finset (Fin n)} {rec : DelRec n} {Lset : Finset (Fin r)}
    {f1 f2 : Fin n → Fin r} {w : Fin n} (hb : 3 ≤ b) (hLcard : Lset.card = b + 1)
    (hrec : DelRecValid W I b rec)
    (hwD' : w ∈ rec.Dbefore \ rec.T)
    (hwDeg : ∃ S : Finset (Fin n), S ⊆ rec.Dbefore \ rec.T ∧ S.card = b ∧ ∀ y ∈ S, rec.Gafter.Adj w y)
    (hwC' : ∃ c' ∈ rec.Cbefore.erase rec.c, rec.Gafter.Adj w c')
    (hf1 : IsProperOn rec.Gafter ((rec.Dbefore \ rec.T) ∪ rec.Cbefore.erase rec.c ∪ W) r f1)
    (hf2 : IsProperOn rec.Gafter ((rec.Dbefore \ rec.T) ∪ rec.Cbefore.erase rec.c ∪ W) r f2)
    (hsame : ∀ z, z ≠ w → f1 z = f2 z) :
    ∃ assign : Fin n → Fin r,
      let K := insert rec.c rec.T
      let f1' := fun z => if z ∈ K then assign z else f1 z
      let f2' := fun z => if z ∈ K then assign z else f2 z
      IsProperOn rec.Gbefore (rec.Dbefore ∪ rec.Cbefore ∪ W) r f1' ∧
      IsProperOn rec.Gbefore (rec.Dbefore ∪ rec.Cbefore ∪ W) r f2' ∧
      (∀ α ∈ Lset, (colorClassOn K assign α).card = 1) ∧
      (∀ z ∈ K, assign z ∈ Lset) ∧
      (∃ S0 : Finset (Fin n), S0 ⊆ rec.Dbefore ∧ S0.card = b ∧ ∀ y ∈ S0, rec.Gbefore.Adj w y) ∧
      (∃ c' ∈ rec.Cbefore, rec.Gbefore.Adj w c') :=
  ⟨commonLiftStep_fn W b rec Lset w f1 f2,
    commonLiftStep_fn_spec hb hLcard hrec hwD' hwDeg hwC' hf1 hf2 hsame⟩

/-- Computable chain lift (`liftChain_fn`). -/
def liftChain_fn (W : Finset (Fin n)) (b : ℕ) (Lset : Finset (Fin r)) :
    List (DelRec n) → (Fin n → Fin r) → (Fin n → Fin r)
  | [], f => f
  | r0 :: tl, f => liftChain_fn W b Lset tl (liftStep_fn W b r0 Lset f)

/-- Specification of `liftChain_fn`. -/
theorem liftChain_fn_spec {W I : Finset (Fin n)} {G0 Gcur : SimpleGraph (Fin n)}
    {D0 Dcur C0 Ccur : Finset (Fin n)} {recs : List (DelRec n)} {Lset : Finset (Fin r)}
    (hb : 2 ≤ b) (hLcard : Lset.card = b + 1)
    (hchain : DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs) :
    ∀ f : Fin n → Fin r,
      IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r f →
      let f0 := liftChain_fn W b Lset recs f
      (∀ z ∈ Dcur ∪ Ccur ∪ W, f0 z = f z) ∧
      IsProperOn G0 (D0 ∪ C0 ∪ W) r f0 ∧
      (∀ α ∈ Lset, (colorClassOn (D0 ∪ C0 ∪ W) f0 α).card =
        (colorClassOn (Dcur ∪ Ccur ∪ W) f α).card + recs.length) ∧
      (∀ k, k ∉ Lset → colorClassOn (D0 ∪ C0 ∪ W) f0 k = colorClassOn (Dcur ∪ Ccur ∪ W) f k) := by
  induction recs generalizing Gcur Dcur Ccur with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := hchain
    intro f hf
    exact ⟨fun _ _ => rfl, hf, fun _ _ => by simp [liftChain_fn], fun _ _ => rfl⟩
  | cons rec tl ih =>
    obtain ⟨hrec, rfl, rfl, rfl, htl⟩ := hchain
    intro f hf
    obtain ⟨hf1out, hf1prop, hf1L, hf1inL⟩ := liftStep_fn_spec hb hLcard hrec hf
    set f1 := liftStep_fn W b rec Lset f
    set K := insert rec.c rec.T
    set U' := (rec.Dbefore \ rec.T) ∪ rec.Cbefore.erase rec.c ∪ W
    have hDisjKU' : Disjoint K U' := by
      obtain ⟨hDC, hDW, hCW, hTsub, _, hcC, _⟩ := hrec
      refine Finset.disjoint_left.mpr fun x hxK hxU' => ?_
      rcases mem_insert.mp hxK with rfl | hxT
      · rcases mem_union.mp hxU' with hx1 | hxW
        · rcases mem_union.mp hx1 with hxD' | hxC'
          · exact Finset.disjoint_left.mp hDC (sdiff_subset hxD') hcC
          · exact (mem_erase.mp hxC').1 rfl
        · exact Finset.disjoint_left.mp hCW hcC hxW
      · rcases mem_union.mp hxU' with hx1 | hxW
        · rcases mem_union.mp hx1 with hxD' | hxC'
          · exact (mem_sdiff.mp hxD').2 hxT
          · exact Finset.disjoint_left.mp hDC (sdiff_subset (hTsub hxT)) (mem_of_mem_erase hxC')
        · exact Finset.disjoint_left.mp hDW (sdiff_subset (hTsub hxT)) hxW
    have hUnionEq : rec.Dbefore ∪ rec.Cbefore ∪ W = K ∪ U' := by
      obtain ⟨_, _, _, hTsub, _, hcC, _⟩ := hrec
      ext x; simp only [K, U', mem_union, mem_insert, mem_sdiff, mem_erase]
      have hTsubD : rec.T ⊆ rec.Dbefore := Subset.trans hTsub sdiff_subset
      constructor
      · rintro ((hxD | hxC) | hxW)
        · by_cases hxT : x ∈ rec.T; exact Or.inl (Or.inr hxT); exact Or.inr (Or.inl (Or.inl ⟨hxD, hxT⟩))
        · by_cases hxc : x = rec.c; exact Or.inl (Or.inl hxc); exact Or.inr (Or.inl (Or.inr ⟨hxc, hxC⟩))
        · exact Or.inr (Or.inr hxW)
      · rintro ((rfl | hxT) | ((⟨hxD, _⟩ | ⟨_, hxC⟩) | hxW))
        · exact Or.inl (Or.inr hcC)
        · exact Or.inl (Or.inl (hTsubD hxT))
        · exact Or.inl (Or.inl hxD)
        · exact Or.inl (Or.inr hxC)
        · exact Or.inr hxW
    have hf1agree : ∀ z ∈ U', f1 z = f z := fun z hz => hf1out z (Finset.disjoint_right.mp hDisjKU' hz)
    have hclass_U' : ∀ k : Fin r, colorClassOn U' f1 k = colorClassOn U' f k := fun k => by
      ext z; simp only [colorClassOn, mem_filter]
      exact and_congr_right fun hz => by rw [hf1agree z hz]
    obtain ⟨hf0agree, hf0prop, hf0L, hf0notL⟩ := ih htl f1 hf1prop
    refine ⟨fun z hz => (hf0agree z (hUnionEq ▸ mem_union_right _ hz)).trans (hf1agree z hz),
      hf0prop, ?_, ?_⟩
    · intro α hα
      dsimp only [liftChain_fn]
      rw [hf0L α hα, hUnionEq]
      have heq : colorClassOn (K ∪ U') f1 α = colorClassOn K f1 α ∪ colorClassOn U' f1 α := by
        ext z; simp [colorClassOn]; tauto
      have hdisj : Disjoint (colorClassOn K f1 α) (colorClassOn U' f1 α) :=
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) hDisjKU'
      rw [heq, card_union_of_disjoint hdisj, hf1L α hα, hclass_U' α, List.length_cons]; omega
    · intro k hk
      dsimp only [liftChain_fn]
      rw [hf0notL k hk, hUnionEq]
      have heq : colorClassOn (K ∪ U') f1 k = colorClassOn U' f1 k := by
        ext z; simp only [colorClassOn, mem_filter, mem_union]
        exact ⟨fun ⟨hz, hfz⟩ => ⟨hz.resolve_left (fun hzK => hk (hfz ▸ hf1inL z hzK)), hfz⟩,
          fun ⟨hz, hfz⟩ => ⟨Or.inr hz, hfz⟩⟩
      rw [heq, hclass_U' k]

/-- Chain induction for `liftStep`: lift a proper coloring `f` on `Gcur` through `recs` back to `G0`,
growing every color in `Lset` (`|Lset| = b + 1`) by `+ recs.length` and leaving colors outside `Lset`
and vertices in `Dcur ∪ Ccur ∪ W` completely unchanged! -/
theorem liftChain {W I : Finset (Fin n)} {G0 Gcur : SimpleGraph (Fin n)}
    {D0 Dcur C0 Ccur : Finset (Fin n)} {recs : List (DelRec n)} {Lset : Finset (Fin r)}
    (hb : 2 ≤ b) (hLcard : Lset.card = b + 1)
    (hchain : DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs) :
    ∀ f : Fin n → Fin r,
      IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r f →
      ∃ f0 : Fin n → Fin r,
        (∀ z ∈ Dcur ∪ Ccur ∪ W, f0 z = f z) ∧
        IsProperOn G0 (D0 ∪ C0 ∪ W) r f0 ∧
        (∀ α ∈ Lset, (colorClassOn (D0 ∪ C0 ∪ W) f0 α).card =
          (colorClassOn (Dcur ∪ Ccur ∪ W) f α).card + recs.length) ∧
        (∀ k, k ∉ Lset → colorClassOn (D0 ∪ C0 ∪ W) f0 k = colorClassOn (Dcur ∪ Ccur ∪ W) f k) :=
  fun f hf => ⟨liftChain_fn W b Lset recs f, liftChain_fn_spec hb hLcard hchain f hf⟩

/-- Computable common chain lift (`commonLiftChain_fn`, Lemma 9.5 part 2, `b ≥ 3`). -/
def commonLiftChain_fn (W : Finset (Fin n)) (b : ℕ) (Lset : Finset (Fin r)) (w : Fin n) :
    List (DelRec n) → (Fin n → Fin r) → (Fin n → Fin r) → (Fin n → Fin r) × (Fin n → Fin r)
  | [], f1, f2 => (f1, f2)
  | r0 :: tl, f1, f2 =>
    let K := insert r0.c r0.T
    let assign := commonLiftStep_fn W b r0 Lset w f1 f2
    let f1' := fun z => if z ∈ K then assign z else f1 z
    let f2' := fun z => if z ∈ K then assign z else f2 z
    commonLiftChain_fn W b Lset w tl f1' f2'

/-- Specification of `commonLiftChain_fn`. -/
theorem commonLiftChain_fn_spec {W I : Finset (Fin n)} {G0 Gcur : SimpleGraph (Fin n)}
    {D0 Dcur C0 Ccur : Finset (Fin n)} {recs : List (DelRec n)} {Lset : Finset (Fin r)}
    {w : Fin n} (hb : 3 ≤ b) (hLcard : Lset.card = b + 1)
    (hchain : DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs) :
    w ∈ Dcur →
    (∃ S : Finset (Fin n), S ⊆ Dcur ∧ S.card = b ∧ ∀ y ∈ S, Gcur.Adj w y) →
    (∃ c' ∈ Ccur, Gcur.Adj w c') →
    ∀ f1 f2 : Fin n → Fin r,
      IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r f1 →
      IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r f2 →
      (∀ z, z ≠ w → f1 z = f2 z) →
      let res := commonLiftChain_fn W b Lset w recs f1 f2
      (∀ z ∈ Dcur ∪ Ccur ∪ W, res.1 z = f1 z ∧ res.2 z = f2 z) ∧
      (∀ z, z ≠ w → res.1 z = res.2 z) ∧
      IsProperOn G0 (D0 ∪ C0 ∪ W) r res.1 ∧
      IsProperOn G0 (D0 ∪ C0 ∪ W) r res.2 ∧
      (∀ α ∈ Lset, (colorClassOn (D0 ∪ C0 ∪ W) res.1 α).card =
        (colorClassOn (Dcur ∪ Ccur ∪ W) f1 α).card + recs.length) ∧
      (∀ k, k ∉ Lset → colorClassOn (D0 ∪ C0 ∪ W) res.1 k = colorClassOn (Dcur ∪ Ccur ∪ W) f1 k) := by
  induction recs generalizing Gcur Dcur Ccur with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := hchain
    intro _ _ _ f1 f2 hf1 hf2 hsame
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, hsame, hf1, hf2, fun _ _ => by simp [commonLiftChain_fn], fun _ _ => rfl⟩
  | cons rec tl ih =>
    obtain ⟨hrec, rfl, rfl, rfl, htl⟩ := hchain
    intro hwD' hwDeg hwC' f1 f2 hf1 hf2 hsame
    obtain ⟨hf1'p, hf2'p, hL1, hinL, hS0, hC0⟩ :=
      commonLiftStep_fn_spec hb hLcard hrec hwD' hwDeg hwC' hf1 hf2 hsame
    set assign := commonLiftStep_fn W b rec Lset w f1 f2
    set K := insert rec.c rec.T
    set U' := (rec.Dbefore \ rec.T) ∪ rec.Cbefore.erase rec.c ∪ W
    set f1' := fun z => if z ∈ K then assign z else f1 z
    set f2' := fun z => if z ∈ K then assign z else f2 z
    have hDisjKU' : Disjoint K U' := by
      obtain ⟨hDC, hDW, hCW, hTsub, _, hcC, _⟩ := hrec
      refine Finset.disjoint_left.mpr fun x hxK hxU' => ?_
      rcases mem_insert.mp hxK with rfl | hxT
      · rcases mem_union.mp hxU' with hx1 | hxW
        · rcases mem_union.mp hx1 with hxD' | hxC'
          · exact Finset.disjoint_left.mp hDC (sdiff_subset hxD') hcC
          · exact (mem_erase.mp hxC').1 rfl
        · exact Finset.disjoint_left.mp hCW hcC hxW
      · rcases mem_union.mp hxU' with hx1 | hxW
        · rcases mem_union.mp hx1 with hxD' | hxC'
          · exact (mem_sdiff.mp hxD').2 hxT
          · exact Finset.disjoint_left.mp hDC (sdiff_subset (hTsub hxT)) (mem_of_mem_erase hxC')
        · exact Finset.disjoint_left.mp hDW (sdiff_subset (hTsub hxT)) hxW
    have hUnionEq : rec.Dbefore ∪ rec.Cbefore ∪ W = K ∪ U' := by
      obtain ⟨_, _, _, hTsub, _, hcC, _⟩ := hrec
      ext x; simp only [K, U', mem_union, mem_insert, mem_sdiff, mem_erase]
      have hTsubD : rec.T ⊆ rec.Dbefore := Subset.trans hTsub sdiff_subset
      constructor
      · rintro ((hxD | hxC) | hxW)
        · by_cases hxT : x ∈ rec.T; exact Or.inl (Or.inr hxT); exact Or.inr (Or.inl (Or.inl ⟨hxD, hxT⟩))
        · by_cases hxc : x = rec.c; exact Or.inl (Or.inl hxc); exact Or.inr (Or.inl (Or.inr ⟨hxc, hxC⟩))
        · exact Or.inr (Or.inr hxW)
      · rintro ((rfl | hxT) | ((⟨hxD, _⟩ | ⟨_, hxC⟩) | hxW))
        · exact Or.inl (Or.inr hcC)
        · exact Or.inl (Or.inl (hTsubD hxT))
        · exact Or.inl (Or.inl hxD)
        · exact Or.inl (Or.inr hxC)
        · exact Or.inr hxW
    have hsame' : ∀ z, z ≠ w → f1' z = f2' z := fun z hzw => by
      by_cases hzK : z ∈ K
      · simp [f1', f2', hzK]
      · simp [f1', f2', hzK, hsame z hzw]
    obtain ⟨hagr0, hsame0, hf1₀p, hf2₀p, hL0, hnotL0⟩ :=
      ih htl (sdiff_subset hwD') hS0 hC0 f1' f2' hf1'p hf2'p hsame'
    have hf1'agree : ∀ z ∈ U', f1' z = f1 z ∧ f2' z = f2 z := fun z hz => by
      have hzNotK : z ∉ K := Finset.disjoint_right.mp hDisjKU' hz
      simp [f1', f2', hzNotK]
    have hclass_U' : ∀ k : Fin r, colorClassOn U' f1' k = colorClassOn U' f1 k := fun k => by
      ext z; simp only [colorClassOn, mem_filter]
      exact and_congr_right fun hz => by rw [(hf1'agree z hz).1]
    have hclass_K : ∀ k : Fin r, colorClassOn K f1' k = colorClassOn K assign k := fun k => by
      ext z; simp only [colorClassOn, mem_filter, f1']
      exact and_congr_right fun hz => by rw [ite_eq_left hz]
    refine ⟨fun z hz => let h0 := hagr0 z (hUnionEq ▸ mem_union_right _ hz)
                        let h1 := hf1'agree z hz
                        ⟨h0.1.trans h1.1, h0.2.trans h1.2⟩,
      hsame0, hf1₀p, hf2₀p, ?_, ?_⟩
    · intro α hα
      dsimp only [commonLiftChain_fn]
      rw [hL0 α hα, hUnionEq]
      have heq : colorClassOn (K ∪ U') f1' α = colorClassOn K f1' α ∪ colorClassOn U' f1' α := by
        ext z; simp [colorClassOn]; tauto
      have hdisj : Disjoint (colorClassOn K f1' α) (colorClassOn U' f1' α) :=
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) hDisjKU'
      rw [heq, card_union_of_disjoint hdisj, hclass_K α, hL1 α hα, hclass_U' α, List.length_cons]; omega
    · intro k hk
      dsimp only [commonLiftChain_fn]
      rw [hnotL0 k hk, hUnionEq]
      have heq : colorClassOn (K ∪ U') f1' k = colorClassOn U' f1' k := by
        ext z; simp only [colorClassOn, mem_filter, mem_union]
        exact ⟨fun ⟨hz, hfz⟩ => ⟨hz.resolve_left (fun hzK => hk (by
          simp only [f1', ite_eq_left hzK] at hfz; exact hfz ▸ hinL z hzK)), hfz⟩,
          fun ⟨hz, hfz⟩ => ⟨Or.inr hz, hfz⟩⟩
      rw [heq, hclass_U' k]

/-- Chain induction for `commonLiftStep` (Lemma 9.5 part 2, `b ≥ 3`):
lift TWO proper colorings `f1, f2` on `Gcur` differing ONLY at `w ∈ Dcur` (with `b` neighbors
in `Dcur` and a neighbor in `Ccur`) via the SAME assignment on all deleted cliques, so
`∀ z ≠ w, f1₀ z = f2₀ z`! -/
theorem commonLiftChain {W I : Finset (Fin n)} {G0 Gcur : SimpleGraph (Fin n)}
    {D0 Dcur C0 Ccur : Finset (Fin n)} {recs : List (DelRec n)} {Lset : Finset (Fin r)}
    {w : Fin n} (hb : 3 ≤ b) (hLcard : Lset.card = b + 1)
    (hchain : DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs) :
    w ∈ Dcur →
    (∃ S : Finset (Fin n), S ⊆ Dcur ∧ S.card = b ∧ ∀ y ∈ S, Gcur.Adj w y) →
    (∃ c' ∈ Ccur, Gcur.Adj w c') →
    ∀ f1 f2 : Fin n → Fin r,
      IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r f1 →
      IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r f2 →
      (∀ z, z ≠ w → f1 z = f2 z) →
      ∃ f1₀ f2₀ : Fin n → Fin r,
        (∀ z ∈ Dcur ∪ Ccur ∪ W, f1₀ z = f1 z ∧ f2₀ z = f2 z) ∧
        (∀ z, z ≠ w → f1₀ z = f2₀ z) ∧
        IsProperOn G0 (D0 ∪ C0 ∪ W) r f1₀ ∧
        IsProperOn G0 (D0 ∪ C0 ∪ W) r f2₀ ∧
        (∀ α ∈ Lset, (colorClassOn (D0 ∪ C0 ∪ W) f1₀ α).card =
          (colorClassOn (Dcur ∪ Ccur ∪ W) f1 α).card + recs.length) ∧
        (∀ k, k ∉ Lset → colorClassOn (D0 ∪ C0 ∪ W) f1₀ k = colorClassOn (Dcur ∪ Ccur ∪ W) f1 k) :=
  fun hwD hwDeg hwC f1 f2 hf1 hf2 hsame =>
    let res := commonLiftChain_fn W b Lset w recs f1 f2
    ⟨res.1, res.2, commonLiftChain_fn_spec hb hLcard hchain hwD hwDeg hwC f1 f2 hf1 hf2 hsame⟩

/-! ### 3. Local deletion engine (`runLocalEngine_exists`) and Lemma 9.6 (`lem:certificate`) -/

/-- Outcome of the local deletion engine from `(G0, D0, C0, M, W, I, b, q0)`.
Every non-exhausted branch yields a reduced `(Gcur, Dcur, Ccur, q, recs)` together with a
ready-to-lift equal `b`-coloring using `≤ 1` recursive oracle call (0 calls when `b = 2`). -/
inductive LocalOutcome (G0 : SimpleGraph (Fin n)) [DecidableRel G0.Adj]
    (D0 C0 M W I : Finset (Fin n)) (b q0 : ℕ) : Prop where
  | miss (Gcur : SimpleGraph (Fin n)) [DecidableRel Gcur.Adj] (Dcur Ccur : Finset (Fin n)) (q : ℕ) (recs : List (DelRec n))
      (v : Fin n) (g : Fin n → Fin b) (calls : ℕ) :
      DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs →
      q + recs.length = q0 →
      Dcur.card = b * q + 1 → Ccur.card + recs.length = C0.card →
      M ⊆ Ccur → I ⊆ Dcur →
      v ∈ Dcur \ I → (∀ c ∈ Ccur, ¬ Gcur.Adj v c) →
      (∀ y ∈ Dcur \ I, ∀ c ∈ Ccur, Gcur.Adj y c → G0.Adj y c) →
      (∀ w ∈ W, ∀ c ∈ Ccur, ¬ Gcur.Adj w c) →
      IsIndep Gcur Ccur → IsIndep Gcur W →
      (∀ y ∈ Dcur \ I, (∀ c ∈ Ccur, ¬ Gcur.Adj y c) → (W.filter (Gcur.Adj y)).card ≤ b + 1) →
      IsEqualOn Gcur (Dcur.erase v) b g → calls ≤ 1 →
      LocalOutcome G0 D0 C0 M W I b q0
  | markSolo (Gcur : SimpleGraph (Fin n)) [DecidableRel Gcur.Adj] (Dcur Ccur : Finset (Fin n)) (q : ℕ) (recs : List (DelRec n))
      (v m : Fin n) (g : Fin n → Fin b) (calls : ℕ) :
      DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs →
      q + recs.length = q0 →
      Dcur.card = b * q + 1 → Ccur.card + recs.length = C0.card →
      M ⊆ Ccur → I ⊆ Dcur →
      v ∈ Dcur \ I → m ∈ M →
      Gcur.Adj v m → (∀ c ∈ Ccur.erase m, ¬ Gcur.Adj v c) →
      (∀ w ∈ W, ∀ c ∈ Ccur, ¬ Gcur.Adj w c) →
      IsIndep Gcur Ccur → IsIndep Gcur W →
      (W.filter (Gcur.Adj v)).card ≤ b →
      IsEqualOn Gcur (Dcur.erase v) b g → calls ≤ 1 →
      LocalOutcome G0 D0 C0 M W I b q0
  | twoSoloSame (Gcur : SimpleGraph (Fin n)) [DecidableRel Gcur.Adj] (Dcur Ccur : Finset (Fin n)) (q : ℕ) (recs : List (DelRec n))
      (v w c : Fin n) (g : Fin n → Fin b) (j : Fin b) (calls : ℕ) :
      3 ≤ b →
      DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs →
      q + recs.length = q0 →
      Dcur.card = b * q + 1 → Ccur.card + recs.length = C0.card →
      M ⊆ Ccur → I ⊆ Dcur →
      v ∈ Dcur \ I → w ∈ Dcur \ I → c ∈ Ccur \ M →
      v ≠ w → ¬ Gcur.Adj v w →
      Gcur.Adj v c → (∀ c' ∈ Ccur.erase c, ¬ Gcur.Adj v c') →
      Gcur.Adj w c → (∀ c' ∈ Ccur.erase c, ¬ Gcur.Adj w c') →
      (∃ S : Finset (Fin n), S ⊆ Dcur ∧ S.card = b ∧ ∀ y ∈ S, Gcur.Adj w y) →
      (∀ u ∈ W, ¬ Gcur.Adj w u) → (W.filter (Gcur.Adj v)).card ≤ b →
      (∀ u ∈ W, ∀ c' ∈ Ccur, ¬ Gcur.Adj u c') →
      IsIndep Gcur Ccur → IsIndep Gcur W →
      IsEqualOn Gcur (Dcur.erase v) b g →
      (∀ x ∈ colorClassOn (Dcur.erase v) g j, ¬ Gcur.Adj c x) → calls ≤ 1 →
      LocalOutcome G0 D0 C0 M W I b q0
  | twoSoloReplace (Gcur : SimpleGraph (Fin n)) [DecidableRel Gcur.Adj] (Dcur Ccur : Finset (Fin n)) (q : ℕ) (recs : List (DelRec n))
      (v w c : Fin n) (g' : Fin n → Fin b) (calls : ℕ) :
      DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs →
      q + recs.length = q0 →
      Dcur.card = b * q + 1 → Ccur.card + recs.length = C0.card →
      M ⊆ Ccur → I ⊆ Dcur →
      v ∈ Dcur \ I → w ∈ Dcur \ I → c ∈ Ccur \ M →
      v ≠ w → ¬ Gcur.Adj v w →
      Gcur.Adj v c → (∀ c' ∈ Ccur.erase c, ¬ Gcur.Adj v c') →
      Gcur.Adj w c → (∀ c' ∈ Ccur.erase c, ¬ Gcur.Adj w c') →
      (W.filter (Gcur.Adj v)).card + (W.filter (Gcur.Adj w)).card ≤ 2 * b →
      (∀ u ∈ W, ∀ c' ∈ Ccur, ¬ Gcur.Adj u c') →
      IsIndep Gcur Ccur → IsIndep Gcur W →
      IsEqualOn Gcur (insert c ((Dcur.erase v).erase w)) b g' → calls ≤ 1 →
      LocalOutcome G0 D0 C0 M W I b q0
  | exhausted (Gcur : SimpleGraph (Fin n)) [DecidableRel Gcur.Adj] (Dcur Ccur : Finset (Fin n)) (q : ℕ) (recs : List (DelRec n)) :
      DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs →
      q + recs.length = q0 →
      Dcur.card = b * q + 1 → Ccur.card + recs.length = C0.card →
      M ⊆ Ccur → I ⊆ Dcur →
      Dcur ⊆ D0 → Ccur ⊆ C0 →
      (∀ y ∈ Dcur, ∀ c' ∈ Ccur, Gcur.Adj y c' ↔ G0.Adj y c') →
      (∀ y ∈ D0 \ Dcur, ∀ c' ∈ Ccur, ¬ G0.Adj y c') →
      (∀ y ∈ Dcur \ I, ∃ c' ∈ Ccur, Gcur.Adj y c') →
      (∀ m ∈ M, ∀ y ∈ Dcur \ I, ¬ (Gcur.Adj y m ∧ ∀ c' ∈ Ccur.erase m, ¬ Gcur.Adj y c')) →
      (∀ c' ∈ Ccur \ M,
        ((Dcur \ I).filter fun y => Gcur.Adj y c' ∧ ∀ c'' ∈ Ccur.erase c', ¬ Gcur.Adj y c'').card ≤ b - 1) →
      (∀ c' ∈ Ccur \ M, ((Dcur).filter (Gcur.Adj c')).card ≤ b + 1) →
      (∀ y ∈ Dcur, (Dcur.filter (Gcur.Adj y)).card ≤ b) →
      (∀ y ∈ Dcur \ I, (Dcur.filter (Gcur.Adj y)).card + (Ccur.filter (Gcur.Adj y)).card +
        (W.filter (Gcur.Adj y)).card ≤ b + 1) →
      (b = 2 → IsBipartiteOn Gcur Dcur) →
      (3 ≤ b → IsClean Gcur Dcur b) →
      -- **Lemma 9.6 (`eq:certificate`)**
      2 * (D0.card - I.card) ≤ 2 * b * (C0.card - M.card) + ∑ x ∈ M, (D0.filter (G0.Adj x)).card →
      LocalOutcome G0 D0 C0 M W I b q0

/-- Computable data-level outcome of the local deletion engine from `(G0, D0, C0, M, W, I, b, q0)`.
Carries the actual executed optional `FixedSchedule.CallTree` (`none` when `b = 2` or 0 calls). -/
inductive LocalOut (n b : ℕ) : Type where
  | miss (Gcur : SimpleGraph (Fin n)) (decCur : DecidableRel Gcur.Adj)
      (Dcur Ccur : Finset (Fin n)) (q : ℕ) (recs : List (DelRec n))
      (v : Fin n) (g : Fin n → Fin b) (ot : Option FixedSchedule.CallTree)
  | markSolo (Gcur : SimpleGraph (Fin n)) (decCur : DecidableRel Gcur.Adj)
      (Dcur Ccur : Finset (Fin n)) (q : ℕ) (recs : List (DelRec n))
      (v m : Fin n) (g : Fin n → Fin b) (ot : Option FixedSchedule.CallTree)
  | twoSoloSame (Gcur : SimpleGraph (Fin n)) (decCur : DecidableRel Gcur.Adj)
      (Dcur Ccur : Finset (Fin n)) (q : ℕ) (recs : List (DelRec n))
      (v w c : Fin n) (g : Fin n → Fin b) (j : Fin b) (ot : Option FixedSchedule.CallTree)
  | twoSoloReplace (Gcur : SimpleGraph (Fin n)) (decCur : DecidableRel Gcur.Adj)
      (Dcur Ccur : Finset (Fin n)) (q : ℕ) (recs : List (DelRec n))
      (v w c : Fin n) (g' : Fin n → Fin b) (ot : Option FixedSchedule.CallTree)
  | exhausted (Gcur : SimpleGraph (Fin n)) (decCur : DecidableRel Gcur.Adj)
      (Dcur Ccur : Finset (Fin n)) (q : ℕ) (recs : List (DelRec n))

/-- Validity predicate for `LocalOut`, preserving every invariant of `LocalOutcome` and linking
the optional recursive oracle `CallTree` to `OracleTreeOk b D0.card q0`. -/
def LocalOut.Valid (G0 : SimpleGraph (Fin n)) [DecidableRel G0.Adj]
    (D0 C0 M W I : Finset (Fin n)) (b q0 : ℕ) : LocalOut n b → Prop
  | .miss Gcur decCur Dcur Ccur q recs v g ot =>
      letI : DecidableRel Gcur.Adj := decCur
      DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs ∧
      q + recs.length = q0 ∧
      Dcur.card = b * q + 1 ∧ Ccur.card + recs.length = C0.card ∧
      M ⊆ Ccur ∧ I ⊆ Dcur ∧
      v ∈ Dcur \ I ∧ (∀ c ∈ Ccur, ¬ Gcur.Adj v c) ∧
      (∀ y ∈ Dcur \ I, ∀ c ∈ Ccur, Gcur.Adj y c → G0.Adj y c) ∧
      (∀ w ∈ W, ∀ c ∈ Ccur, ¬ Gcur.Adj w c) ∧
      IsIndep Gcur Ccur ∧ IsIndep Gcur W ∧
      (∀ y ∈ Dcur \ I, (∀ c ∈ Ccur, ¬ Gcur.Adj y c) → (W.filter (Gcur.Adj y)).card ≤ b + 1) ∧
      IsEqualOn Gcur (Dcur.erase v) b g ∧ OracleTreeOk b D0.card q0 ot
  | .markSolo Gcur decCur Dcur Ccur q recs v m g ot =>
      letI : DecidableRel Gcur.Adj := decCur
      DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs ∧
      q + recs.length = q0 ∧
      Dcur.card = b * q + 1 ∧ Ccur.card + recs.length = C0.card ∧
      M ⊆ Ccur ∧ I ⊆ Dcur ∧
      v ∈ Dcur \ I ∧ m ∈ M ∧
      Gcur.Adj v m ∧ (∀ c ∈ Ccur.erase m, ¬ Gcur.Adj v c) ∧
      (∀ w ∈ W, ∀ c ∈ Ccur, ¬ Gcur.Adj w c) ∧
      IsIndep Gcur Ccur ∧ IsIndep Gcur W ∧
      (W.filter (Gcur.Adj v)).card ≤ b ∧
      IsEqualOn Gcur (Dcur.erase v) b g ∧ OracleTreeOk b D0.card q0 ot
  | .twoSoloSame Gcur decCur Dcur Ccur q recs v w c g j ot =>
      letI : DecidableRel Gcur.Adj := decCur
      3 ≤ b ∧
      DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs ∧
      q + recs.length = q0 ∧
      Dcur.card = b * q + 1 ∧ Ccur.card + recs.length = C0.card ∧
      M ⊆ Ccur ∧ I ⊆ Dcur ∧
      v ∈ Dcur \ I ∧ w ∈ Dcur \ I ∧ c ∈ Ccur \ M ∧
      v ≠ w ∧ ¬ Gcur.Adj v w ∧
      Gcur.Adj v c ∧ (∀ c' ∈ Ccur.erase c, ¬ Gcur.Adj v c') ∧
      Gcur.Adj w c ∧ (∀ c' ∈ Ccur.erase c, ¬ Gcur.Adj w c') ∧
      (∃ S : Finset (Fin n), S ⊆ Dcur ∧ S.card = b ∧ ∀ y ∈ S, Gcur.Adj w y) ∧
      (∀ u ∈ W, ¬ Gcur.Adj w u) ∧ (W.filter (Gcur.Adj v)).card ≤ b ∧
      (∀ u ∈ W, ∀ c' ∈ Ccur, ¬ Gcur.Adj u c') ∧
      IsIndep Gcur Ccur ∧ IsIndep Gcur W ∧
      IsEqualOn Gcur (Dcur.erase v) b g ∧
      (∀ x ∈ colorClassOn (Dcur.erase v) g j, ¬ Gcur.Adj c x) ∧
      OracleTreeOk b D0.card q0 ot
  | .twoSoloReplace Gcur decCur Dcur Ccur q recs v w c g' ot =>
      letI : DecidableRel Gcur.Adj := decCur
      DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs ∧
      q + recs.length = q0 ∧
      Dcur.card = b * q + 1 ∧ Ccur.card + recs.length = C0.card ∧
      M ⊆ Ccur ∧ I ⊆ Dcur ∧
      v ∈ Dcur \ I ∧ w ∈ Dcur \ I ∧ c ∈ Ccur \ M ∧
      v ≠ w ∧ ¬ Gcur.Adj v w ∧
      Gcur.Adj v c ∧ (∀ c' ∈ Ccur.erase c, ¬ Gcur.Adj v c') ∧
      Gcur.Adj w c ∧ (∀ c' ∈ Ccur.erase c, ¬ Gcur.Adj w c') ∧
      (W.filter (Gcur.Adj v)).card + (W.filter (Gcur.Adj w)).card ≤ 2 * b ∧
      (∀ u ∈ W, ∀ c' ∈ Ccur, ¬ Gcur.Adj u c') ∧
      IsIndep Gcur Ccur ∧ IsIndep Gcur W ∧
      IsEqualOn Gcur (insert c ((Dcur.erase v).erase w)) b g' ∧
      OracleTreeOk b D0.card q0 ot
  | .exhausted Gcur decCur Dcur Ccur q recs =>
      letI : DecidableRel Gcur.Adj := decCur
      DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs ∧
      q + recs.length = q0 ∧
      Dcur.card = b * q + 1 ∧ Ccur.card + recs.length = C0.card ∧
      M ⊆ Ccur ∧ I ⊆ Dcur ∧
      Dcur ⊆ D0 ∧ Ccur ⊆ C0 ∧
      (∀ y ∈ Dcur, ∀ c' ∈ Ccur, Gcur.Adj y c' ↔ G0.Adj y c') ∧
      (∀ y ∈ D0 \ Dcur, ∀ c' ∈ Ccur, ¬ G0.Adj y c') ∧
      (∀ y ∈ Dcur \ I, ∃ c' ∈ Ccur, Gcur.Adj y c') ∧
      (∀ m ∈ M, ∀ y ∈ Dcur \ I, ¬ (Gcur.Adj y m ∧ ∀ c' ∈ Ccur.erase m, ¬ Gcur.Adj y c')) ∧
      (∀ c' ∈ Ccur \ M,
        ((Dcur \ I).filter fun y => Gcur.Adj y c' ∧ ∀ c'' ∈ Ccur.erase c', ¬ Gcur.Adj y c'').card ≤ b - 1) ∧
      (∀ c' ∈ Ccur \ M, ((Dcur).filter (Gcur.Adj c')).card ≤ b + 1) ∧
      (∀ y ∈ Dcur, (Dcur.filter (Gcur.Adj y)).card ≤ b) ∧
      (∀ y ∈ Dcur \ I, (Dcur.filter (Gcur.Adj y)).card + (Ccur.filter (Gcur.Adj y)).card +
        (W.filter (Gcur.Adj y)).card ≤ b + 1) ∧
      (b = 2 → IsBipartiteOn Gcur Dcur) ∧
      (3 ≤ b → IsClean Gcur Dcur b) ∧
      2 * (D0.card - I.card) ≤ 2 * b * (C0.card - M.card) + ∑ x ∈ M, (D0.filter (G0.Adj x)).card

/-- Computable balancer for `D.erase v` on a clean (`b ≥ 3`) or bipartite (`b = 2`) side. -/
def balanceDel_of_local_fn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Finset (Fin n)) (b q : ℕ) (hb : 2 ≤ b) (v : Fin n)
    (oracle : 3 ≤ b → DivOracle n b) :
    (Fin n → Fin b) × Option FixedSchedule.CallTree :=
  if hb3 : 3 ≤ b then
    balanceCleanDel G (oracle hb3) D q v
  else
    have hb2 : b = 2 := by omega
    (fun x => Fin.cast hb2.symm (balanceTwo G (D.erase v) q x), none)

lemma balanceDel_of_local_fn_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : Finset (Fin n)} {q : ℕ} {v : Fin n}
    (hb : 2 ≤ b) (hDcard : D.card = b * q + 1) (hDdeg : ∀ y ∈ D, degIn G D y ≤ b)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b)) (hvD : v ∈ D)
    (oracle : 3 ≤ b → DivOracle n b) :
    let res := balanceDel_of_local_fn G D b q hb v oracle
    IsEqualOn G (D.erase v) b res.1 ∧ OracleTreeOk b D.card q res.2 := by
  unfold balanceDel_of_local_fn
  by_cases hb3 : 3 ≤ b
  · rw [dite_eq_left hb3]
    exact balanceCleanDel_spec G (oracle hb3) hb3 hDcard hDdeg (hStruct.2 hb3) hvD
  · rw [dite_eq_right hb3]
    have hb2 : b = 2 := by omega
    subst hb2
    obtain ⟨P, hPD, hPi, hQi⟩ := hStruct.1 rfl
    have hErCard : (D.erase v).card = 2 * q := by rw [card_erase_of_mem hvD, hDcard]; omega
    have hErDeg : ∀ x ∈ D.erase v, degIn G (D.erase v) x ≤ 2 := fun x hx =>
      (degIn_mono G (erase_subset v D) x).trans (hDdeg x (mem_of_mem_erase hx))
    have hErBip : IsBipartiteOn G (D.erase v) :=
      ⟨P.erase v, erase_subset_erase v hPD,
        fun x hx y hy => hPi x (mem_of_mem_erase hx) y (mem_of_mem_erase hy),
        fun x hx y hy => hQi x (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hx).1, fun h =>
          (mem_sdiff.mp hx).2 (mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hx).1).1, h⟩)⟩)
          y (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hy).1, fun h =>
          (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).1, h⟩)⟩)⟩
    exact ⟨balanceTwo_spec G hErCard hErBip hErDeg, oracleTreeOk_none 2 D.card q⟩

/-- Legacy wrapper for `balanceDel_of_local`. -/
lemma balanceDel_of_local (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : Finset (Fin n)} {q : ℕ} {v : Fin n}
    (hb : 2 ≤ b) (hDcard : D.card = b * q + 1) (hDdeg : ∀ y ∈ D, degIn G D y ≤ b)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b)) (hvD : v ∈ D)
    (oracle : 3 ≤ b → DivOracle n b) :
    ∃ g : Fin n → Fin b, ∃ calls : ℕ, IsEqualOn G (D.erase v) b g ∧ calls ≤ 1 := by
  have h := balanceDel_of_local_fn_spec G hb hDcard hDdeg hStruct hvD oracle
  exact ⟨(balanceDel_of_local_fn G D b q hb v oracle).1, 1, h.1, le_rfl⟩

/-! ### 3b. Computable step finders & Rule 1/2/3 edge chooser -/

def findMiss (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D I C : Finset (Fin n)) : Option (Fin n) :=
  CompUtil.findFinset (D \ I) (fun v => ∀ c ∈ C, ¬ G.Adj v c)

lemma findMiss_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D I C : Finset (Fin n)) :
    match findMiss G D I C with
    | some v => v ∈ D \ I ∧ ∀ c ∈ C, ¬ G.Adj v c
    | none => ∀ v ∈ D \ I, ∃ c ∈ C, G.Adj v c := by
  unfold findMiss
  cases h : CompUtil.findFinset (D \ I) (fun v => ∀ c ∈ C, ¬ G.Adj v c) with
  | some v => exact CompUtil.findFinset_some h
  | none =>
    intro v hv
    have hno := CompUtil.findFinset_none h v hv
    push Not at hno; exact hno

def findMarkSolo (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D I C M : Finset (Fin n)) : Option (Fin n × Fin n) :=
  (M.sort (· ≤ ·)).findSome? fun m =>
    (CompUtil.findFinset (D \ I) (fun v => G.Adj v m ∧ ∀ c ∈ C.erase m, ¬ G.Adj v c)).map (fun v => (v, m))

lemma findMarkSolo_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D I C M : Finset (Fin n)) :
    match findMarkSolo G D I C M with
    | some (v, m) => v ∈ D \ I ∧ m ∈ M ∧ G.Adj v m ∧ ∀ c ∈ C.erase m, ¬ G.Adj v c
    | none => ∀ m ∈ M, ∀ v ∈ D \ I, ¬ (G.Adj v m ∧ ∀ c ∈ C.erase m, ¬ G.Adj v c) := by
  unfold findMarkSolo
  cases h : (M.sort (· ≤ ·)).findSome? fun m =>
      (CompUtil.findFinset (D \ I) (fun v => G.Adj v m ∧ ∀ c ∈ C.erase m, ¬ G.Adj v c)).map (fun v => (v, m)) with
  | some vm =>
    rcases vm with ⟨v, m⟩
    obtain ⟨m', hmMem, hmRes⟩ := List.exists_of_findSome?_eq_some h
    have hm'M : m' ∈ M := (Finset.mem_sort (· ≤ ·)).mp hmMem
    cases hv : CompUtil.findFinset (D \ I) (fun v => G.Adj v m' ∧ ∀ c ∈ C.erase m', ¬ G.Adj v c) with
    | none => rw [hv] at hmRes; simp at hmRes
    | some v' =>
      rw [hv] at hmRes
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmRes
      obtain ⟨rfl, rfl⟩ := hmRes
      obtain ⟨hvDI, hvm', hvonly⟩ := CompUtil.findFinset_some hv
      exact ⟨hvDI, hm'M, hvm', hvonly⟩
  | none =>
    intro m hmM v hvDI hprop
    have hfn := List.findSome?_eq_none_iff.mp h m ((Finset.mem_sort (· ≤ ·)).mpr hmM)
    cases hv : CompUtil.findFinset (D \ I) (fun v => G.Adj v m ∧ ∀ c ∈ C.erase m, ¬ G.Adj v c) with
    | some _ => rw [hv] at hfn; simp at hfn
    | none => exact CompUtil.findFinset_none hv v hvDI hprop

def findTwoSolo (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D I C M : Finset (Fin n)) (b : ℕ) : Option (Fin n × Fin n × Fin n) :=
  if 3 ≤ b then
    ((C \ M).sort (· ≤ ·)).findSome? fun c =>
      let Sol := solosAt G D I C c
      (Sol.sort (· ≤ ·)).findSome? fun w =>
        if degIn G D w = b then
          (Sol.sort (· ≤ ·)).findSome? fun v =>
            if v ≠ w ∧ ¬ G.Adj v w then some (c, v, w) else none
        else none
  else none

lemma findTwoSolo_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D I C M : Finset (Fin n)) (b : ℕ) :
    match findTwoSolo G D I C M b with
    | some (c, v, w) =>
      3 ≤ b ∧ c ∈ C \ M ∧ v ∈ D \ I ∧ w ∈ D \ I ∧
      v ≠ w ∧ ¬ G.Adj v w ∧
      G.Adj v c ∧ (∀ c' ∈ C.erase c, ¬ G.Adj v c') ∧
      G.Adj w c ∧ (∀ c' ∈ C.erase c, ¬ G.Adj w c') ∧
      degIn G D w = b
    | none =>
      ¬ (3 ≤ b ∧ ∃ c ∈ C \ M, ∃ v ∈ D \ I, ∃ w ∈ D \ I,
        v ≠ w ∧ ¬ G.Adj v w ∧
        G.Adj v c ∧ (∀ c' ∈ C.erase c, ¬ G.Adj v c') ∧
        G.Adj w c ∧ (∀ c' ∈ C.erase c, ¬ G.Adj w c') ∧
        degIn G D w = b) := by
  unfold findTwoSolo
  by_cases hb3 : 3 ≤ b
  · rw [ite_eq_left hb3]
    cases h : ((C \ M).sort (· ≤ ·)).findSome? fun c =>
        let Sol := solosAt G D I C c
        (Sol.sort (· ≤ ·)).findSome? fun w =>
          if degIn G D w = b then
            (Sol.sort (· ≤ ·)).findSome? fun v =>
              if v ≠ w ∧ ¬ G.Adj v w then some (c, v, w) else none
          else none with
    | some cvw =>
      rcases cvw with ⟨c, v, w⟩
      obtain ⟨c', hc'Mem, hc'Res⟩ := List.exists_of_findSome?_eq_some h
      have hc'CM : c' ∈ C \ M := (Finset.mem_sort (· ≤ ·)).mp hc'Mem
      obtain ⟨w', hw'Mem, hw'Res⟩ := List.exists_of_findSome?_eq_some hc'Res
      have hw'Sol : w' ∈ solosAt G D I C c' := (Finset.mem_sort (· ≤ ·)).mp hw'Mem
      split_ifs at hw'Res with hw'deg
      obtain ⟨v', hv'Mem, hv'Res⟩ := List.exists_of_findSome?_eq_some hw'Res
      have hv'Sol : v' ∈ solosAt G D I C c' := (Finset.mem_sort (· ≤ ·)).mp hv'Mem
      split_ifs at hv'Res with hvw
      simp only [Option.some.injEq, Prod.mk.injEq] at hv'Res
      obtain ⟨rfl, rfl, rfl⟩ := hv'Res
      obtain ⟨hvDI, hvc, hvonly⟩ := mem_filter.mp hv'Sol
      obtain ⟨hwDI, hwc, hwonly⟩ := mem_filter.mp hw'Sol
      exact ⟨hb3, hc'CM, hvDI, hwDI, hvw.1, hvw.2, hvc, hvonly, hwc, hwonly, hw'deg⟩
    | none =>
      rintro ⟨_, c, hcCM, v, hvDI, w, hwDI, hne, hna, hvc, hvonly, hwc, hwonly, hwdeg⟩
      have h1 := List.findSome?_eq_none_iff.mp h c ((Finset.mem_sort (· ≤ ·)).mpr hcCM)
      have hwSol : w ∈ solosAt G D I C c := mem_filter.mpr ⟨hwDI, hwc, hwonly⟩
      have hvSol : v ∈ solosAt G D I C c := mem_filter.mpr ⟨hvDI, hvc, hvonly⟩
      have h2 := List.findSome?_eq_none_iff.mp h1 w ((Finset.mem_sort (· ≤ ·)).mpr hwSol)
      rw [ite_eq_left hwdeg] at h2
      have h3 := List.findSome?_eq_none_iff.mp h2 v ((Finset.mem_sort (· ≤ ·)).mpr hvSol)
      simp [hne, hna] at h3
  · rw [ite_eq_right hb3]
    rintro ⟨h3, _⟩; exact hb3 h3

def findCliqueDel (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D I C M : Finset (Fin n)) (b : ℕ) : Option (Fin n × Finset (Fin n)) :=
  ((C \ M).sort (· ≤ ·)).findSome? fun c =>
    (findCliqueOfCard G (solosAt G D I C c) b).map (fun T => (c, T))

lemma findCliqueDel_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D I C M : Finset (Fin n)} (hCdeg : ∀ c ∈ C \ M, degIn G D c ≤ b + 1) :
    match findCliqueDel G D I C M b with
    | some (c, T) =>
      c ∈ C \ M ∧ T ⊆ D \ I ∧ T.card = b ∧ IsCliqueIn G T ∧
      ∀ v ∈ T, G.Adj v c ∧ ∀ c' ∈ C.erase c, ¬ G.Adj v c'
    | none =>
      ¬ ∃ c ∈ C \ M, ∃ T : Finset (Fin n),
        T ⊆ D \ I ∧ T.card = b ∧ IsCliqueIn G T ∧
        ∀ v ∈ T, G.Adj v c ∧ ∀ c' ∈ C.erase c, ¬ G.Adj v c' := by
  unfold findCliqueDel
  have hSolLe : ∀ c ∈ C \ M, (solosAt G D I C c).card ≤ b + 1 := fun c hc => by
    have hsub : solosAt G D I C c ⊆ nbrsIn G D c := fun y hy =>
      (mem_nbrsIn G).mpr ⟨sdiff_subset (mem_filter.mp hy).1, (mem_filter.mp hy).2.1.symm⟩
    exact (card_le_card hsub).trans (hCdeg c hc)
  cases h : ((C \ M).sort (· ≤ ·)).findSome? fun c =>
      (findCliqueOfCard G (solosAt G D I C c) b).map (fun T => (c, T)) with
  | some cT =>
    rcases cT with ⟨c, T⟩
    obtain ⟨c', hc'Mem, hc'Res⟩ := List.exists_of_findSome?_eq_some h
    have hc'CM : c' ∈ C \ M := (Finset.mem_sort (· ≤ ·)).mp hc'Mem
    have hfc := findCliqueOfCard_spec G (hSolLe c' hc'CM)
    cases hf : findCliqueOfCard G (solosAt G D I C c') b with
    | none => simp [hf] at hc'Res
    | some T' =>
      rw [hf] at hfc
      simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc'Res
      obtain ⟨rfl, rfl⟩ := hc'Res
      exact ⟨hc'CM, Subset.trans hfc.1 (filter_subset _ _), hfc.2.1, hfc.2.2,
        fun v hv => (mem_filter.mp (hfc.1 hv)).2⟩
  | none =>
    rintro ⟨c, hcCM, T, hTsub, hTc, hTcl, hTsol⟩
    have hfn := List.findSome?_eq_none_iff.mp h c ((Finset.mem_sort (· ≤ ·)).mpr hcCM)
    have hfc := findCliqueOfCard_spec G (hSolLe c hcCM)
    cases hf : findCliqueOfCard G (solosAt G D I C c) b with
    | some _ => simp [hf] at hfn
    | none =>
      rw [hf] at hfc
      exact hfc ⟨T, fun v hv => mem_filter.mpr ⟨hTsub hv, hTsol v hv⟩, hTc, hTcl⟩

/-- Computable Rule 1/2/3 port-edge selector for local clique deletion `(c, T)`. -/
def chooseDelEdge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D C W : Finset (Fin n)) (b : ℕ) (c : Fin n) (T : Finset (Fin n)) : Option (Fin n × Fin n) :=
  let D' := D \ T
  let C' := C.erase c
  let U' := D' ∪ C' ∪ W
  if ∀ x ∈ insert c T, ∃ p ∈ U', G.Adj x p then
    if b = 2 then
      match T.sort (· ≤ ·) with
      | [u1, u2] =>
        match CompUtil.findFinset D' (fun p1 => G.Adj u1 p1),
              CompUtil.findFinset D' (fun p2 => G.Adj u2 p2) with
        | some p1, some p2 => some (p1, p2)
        | _, _ =>
          match CompUtil.findFinset D' (fun pc => G.Adj c pc),
                (T.sort (· ≤ ·)).findSome? (fun v1 => CompUtil.findFinset W (fun wp => G.Adj v1 wp)) with
          | some pc, some wp => some (wp, pc)
          | _, _ => none
      | _ => none
    else
      match (T.sort (· ≤ ·)).findSome? (fun v1 => CompUtil.findFinset W (fun wp => G.Adj v1 wp)) with
      | some wp =>
        match CompUtil.findFinset D' (fun pc => G.Adj c pc) with
        | some pc => some (wp, pc)
        | none => none
      | none =>
        (D'.sort (· ≤ ·)).findSome? fun p1 =>
          if ∃ v1 ∈ T, G.Adj v1 p1 then
            (D'.sort (· ≤ ·)).findSome? fun p2 =>
              if p1 ≠ p2 ∧ (∃ v2 ∈ T, G.Adj v2 p2) ∧ isCleanBool (addEdge G p1 p2) D' b then
                some (p1, p2)
              else none
          else none
  else none

set_option maxHeartbeats 2000000 in
lemma chooseDelEdge_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D C M W I : Finset (Fin n)} {q : ℕ} {c : Fin n} {T : Finset (Fin n)}
    (st : LocalState G D C M W I b (q + 1))
    (hcCM : c ∈ C \ M) (hTsub : T ⊆ D \ I) (hTcard : T.card = b) (hTcl : IsCliqueIn G T)
    (hTsol : ∀ v ∈ T, G.Adj v c ∧ ∀ c' ∈ C.erase c, ¬ G.Adj v c') :
    match chooseDelEdge G D C W b c T with
    | none =>
      LocalState G (D \ T) (C.erase c) M W I b q ∧ DelRecValid W I b ⟨T, c, G, G, D, C, ‹_›⟩
    | some (u, v) =>
      letI := instDecidableRelAddEdge G u v
      LocalState (addEdge G u v) (D \ T) (C.erase c) M W I b q ∧
      DelRecValid W I b ⟨T, c, G, addEdge G u v, D, C, ‹_›⟩ := by
  have hTD : T ⊆ D := Subset.trans hTsub sdiff_subset
  have hcC : c ∈ C := (mem_sdiff.mp hcCM).1
  have hcNotM : c ∉ M := (mem_sdiff.mp hcCM).2
  set D' := D \ T
  set C' := C.erase c
  set U' := D' ∪ C' ∪ W
  have hKcl : ∀ x ∈ insert c T, ∀ y ∈ insert c T, x ≠ y → G.Adj x y := fun x hx y hy hne => by
    rcases mem_insert.mp hx with rfl | hxT <;> rcases mem_insert.mp hy with rfl | hyT
    · exact (hne rfl).elim
    · exact (hTsol y hyT).1.symm
    · exact (hTsol x hxT).1
    · exact hTcl x hxT y hyT hne
  have hPortDeg : ∀ x ∈ insert c T, degIn G U' x ≤ 1 := by
    intro x hx
    rcases mem_insert.mp hx with hxc | hxT
    · subst x
      have hcU' : nbrsIn G U' c = nbrsIn G D' c := by
        ext y; simp only [mem_nbrsIn, U', mem_union]
        constructor
        · rintro ⟨(hyD' | hyC') | hyW, hcy⟩
          · exact ⟨hyD', hcy⟩
          · exact (st.hCind c hcC y (mem_of_mem_erase hyC') hcy).elim
          · exact (st.hCWno c hcC y hyW hcy).elim
        · rintro ⟨hyD', hcy⟩; exact ⟨Or.inl (Or.inl hyD'), hcy⟩
      unfold degIn; rw [hcU']
      have hsp : degIn G D' c + degIn G T c = degIn G D c := degIn_sdiff G hTD c
      have hTnb : nbrsIn G T c = T := by
        ext y; simp only [mem_nbrsIn]
        exact ⟨fun h => h.1, fun h => ⟨h, (hTsol y h).1.symm⟩⟩
      have hdegT : degIn G T c = b := by unfold degIn; rw [hTnb, hTcard]
      have hcD := st.hCdeg c hcCM; unfold degIn at hsp hdegT hcD; omega
    · have hvU' : nbrsIn G U' x = nbrsIn G D' x ∪ nbrsIn G W x := by
        ext y; simp only [mem_nbrsIn, U', mem_union]
        constructor
        · rintro ⟨(hyD' | hyC') | hyW, hxy⟩
          · exact Or.inl ⟨hyD', hxy⟩
          · exact ((hTsol x hxT).2 y hyC' hxy).elim
          · exact Or.inr ⟨hyW, hxy⟩
        · rintro (⟨hyD', hxy⟩ | ⟨hyW, hxy⟩)
          · exact ⟨Or.inl (Or.inl hyD'), hxy⟩
          · exact ⟨Or.inr hyW, hxy⟩
      have hdisjDW' : Disjoint (nbrsIn G D' x) (nbrsIn G W x) :=
        Disjoint.mono (Subset.trans (filter_subset _ _) sdiff_subset) (filter_subset _ _) st.hDW
      unfold degIn; rw [hvU', card_union_of_disjoint hdisjDW']
      have hsp : degIn G D' x + degIn G T x = degIn G D x := degIn_sdiff G hTD x
      have hTnb : nbrsIn G T x = T.erase x := by
        ext y; simp only [mem_nbrsIn, mem_erase]
        exact ⟨fun ⟨hyT, hxy⟩ => ⟨(G.ne_of_adj hxy).symm, hyT⟩,
          fun ⟨hyx, hyT⟩ => ⟨hyT, hTcl x hxT y hyT hyx.symm⟩⟩
      have hdegT : degIn G T x = b - 1 := by
        unfold degIn; rw [hTnb, card_erase_of_mem hxT, hTcard]
      have hC1 : 1 ≤ degIn G C x := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨hcC, (hTsol x hxT).1⟩⟩
      have ht := st.hTot x (hTsub hxT)
      have hb := st.hb
      unfold degIn at hsp hdegT hC1 ht; omega
  have hPortUniq : ∀ x ∈ insert c T, ∀ p1 ∈ U', ∀ p2 ∈ U', G.Adj x p1 → G.Adj x p2 → p1 = p2 := by
    intro x hx p1 hp1 p2 hp2 h1 h2
    exact card_le_one.mp (hPortDeg x hx) p1 ((mem_nbrsIn G).mpr ⟨hp1, h1⟩)
      p2 ((mem_nbrsIn G).mpr ⟨hp2, h2⟩)
  have hNoEdge : (∃ x ∈ insert c T, ∀ p ∈ U', ¬ G.Adj x p) →
      LocalState G D' C' M W I b q ∧ DelRecValid W I b ⟨T, c, G, G, D, C, ‹_›⟩ := by
    intro hmissPort
    have hID' : I ⊆ D' := fun y hy =>
      mem_sdiff.mpr ⟨st.hID hy, fun hyT => (mem_sdiff.mp (hTsub hyT)).2 hy⟩
    have hMC' : M ⊆ C' := fun m hm =>
      mem_erase.mpr ⟨fun e => hcNotM (e ▸ hm), st.hMC hm⟩
    have hD'card : D'.card = b * q + 1 := by
      rw [card_sdiff_of_subset hTD, st.hDcard, hTcard]; ring_nf; omega
    refine ⟨⟨st.hb,
      Disjoint.mono sdiff_subset (erase_subset c C) st.hDC,
      Disjoint.mono sdiff_subset Subset.rfl st.hDW,
      Disjoint.mono (erase_subset c C) Subset.rfl st.hCW,
      hMC', hID',
      fun y hy => ⟨by
        ext z; simp only [mem_nbrsIn, notMem_empty, iff_false]
        rintro ⟨hzD', hyz⟩
        have : z ∈ nbrsIn G D y := (mem_nbrsIn G).mpr ⟨sdiff_subset hzD', hyz⟩
        rw [(st.hIiso y hy).1] at this; simp at this,
      by
        ext z; simp only [mem_nbrsIn, notMem_empty, iff_false]
        rintro ⟨hzC', hyz⟩
        have : z ∈ nbrsIn G C y := (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hzC', hyz⟩
        rw [(st.hIiso y hy).2] at this; simp at this⟩,
      hD'card,
      fun y hy => (degIn_mono G sdiff_subset y).trans (st.hDdeg y (sdiff_subset hy)),
      fun c' hc' => (degIn_mono G sdiff_subset c').trans
        (st.hCdeg c' (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hc').1, (mem_sdiff.mp hc').2⟩)),
      fun y hy => by
        have h1 : degIn G D' y ≤ degIn G D y := degIn_mono G sdiff_subset y
        have h2 : degIn G C' y ≤ degIn G C y := degIn_mono G (erase_subset c C) y
        have h3 := st.hTot y (mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩)
        omega,
      fun x hx y hy => st.hCind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy),
      st.hWind,
      fun c' hc' w hw => st.hCWno c' (mem_of_mem_erase hc') w hw,
      ⟨fun hb2 => by
        obtain ⟨P, hPD, hPi, hQi⟩ := st.hStruct.1 hb2
        exact ⟨P ∩ D', inter_subset_right,
          fun x hx y hy => hPi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1,
          fun x hx y hy => hQi x (mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp hx).1, fun h =>
            (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)⟩)
            y (mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp hy).1, fun h =>
            (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hy).1⟩)⟩)⟩,
      fun hb3 => ⟨noClique_subset G sdiff_subset (st.hStruct.2 hb3).1,
        noBiclique_subset G sdiff_subset (st.hStruct.2 hb3).2⟩⟩⟩,
      ⟨st.hDC, st.hDW, st.hCW, hTsub, hTcard, hcC,
        fun v hv => (hTsol v hv).1, fun v hv c' hc' => (hTsol v hv).2 c' hc',
        hKcl, hPortUniq, fun _ _ _ _ h => h, fun _ _ _ _ => Iff.rfl,
        Or.inl hmissPort, fun _ w hwD' ⟨S, hSD', hSc, hSw⟩ ⟨c', hc', hwc'⟩ => by
          have hwNotI : w ∉ I := fun hwI => by
            have : c' ∈ nbrsIn G C w := (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hwc'⟩
            rw [(st.hIiso w hwI).2] at this; simp at this
          have hwDegD' : degIn G D' w = b := le_antisymm
            ((degIn_mono G sdiff_subset w).trans (st.hDdeg w (sdiff_subset hwD')))
            (hSc ▸ card_le_card (fun y hy => (mem_nbrsIn G).mpr ⟨hSD' hy, hSw y hy⟩))
          have hwDegD : degIn G D w = b := le_antisymm (st.hDdeg w (sdiff_subset hwD'))
            (hwDegD' ▸ degIn_mono G sdiff_subset w)
          have hwNoT : ∀ v ∈ T, ¬ G.Adj w v := fun v hv hwv => by
            have hsp : degIn G D' w + degIn G T w = degIn G D w := degIn_sdiff G hTD w
            have hpos : 1 ≤ degIn G T w := card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨hv, hwv⟩⟩
            omega
          have hwNoC : ¬ G.Adj w c := fun hwc => by
            have ht := st.hTot w (mem_sdiff.mpr ⟨sdiff_subset hwD', hwNotI⟩)
            have h2 : 2 ≤ degIn G C w := by
              have hsub : ({c, c'} : Finset (Fin n)) ⊆ nbrsIn G C w :=
                insert_subset ((mem_nbrsIn G).mpr ⟨hcC, hwc⟩)
                  (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hwc'⟩))
              have := card_le_card hsub; rwa [card_pair (mem_erase.mp hc').1.symm] at this
            omega
          exact ⟨⟨S, Subset.trans hSD' sdiff_subset, hSc, hSw⟩, ⟨c', mem_of_mem_erase hc', hwc'⟩,
            fun x1 hx1 _ _ h1 _ => by
              rcases mem_insert.mp hx1 with rfl | hx1T
              · exact (hwNoC h1).elim
              · exact (hwNoT x1 hx1T h1).elim⟩⟩⟩
  have hDegAddDD : ∀ p1 ∈ D', ∀ p2 ∈ D', (∃ v1 ∈ T, G.Adj v1 p1) → (∃ v2 ∈ T, G.Adj v2 p2) →
      ∀ y ∈ D', degIn (addEdge G p1 p2) D' y ≤ degIn G D y := by
    intro p1 _ p2 _ ⟨v1, hv1T, hv1p1⟩ ⟨v2, hv2T, hv2p2⟩ y _
    have hle := degIn_addEdge_le G D' p1 p2 y
    have hsp : degIn G D' y + degIn G T y = degIn G D y := degIn_sdiff G hTD y
    by_cases h1 : y = p1
    · subst y; rw [ite_eq_left (Or.inl rfl)] at hle
      have hpos : 1 ≤ degIn G T p1 := card_pos.mpr ⟨v1, (mem_nbrsIn G).mpr ⟨hv1T, hv1p1.symm⟩⟩
      omega
    · by_cases h2 : y = p2
      · subst y; rw [ite_eq_left (Or.inr rfl)] at hle
        have hpos : 1 ≤ degIn G T p2 := card_pos.mpr ⟨v2, (mem_nbrsIn G).mpr ⟨hv2T, hv2p2.symm⟩⟩
        omega
      · rw [ite_eq_right (by tauto)] at hle; omega
  have hAddDD : ∀ p1 ∈ D', ∀ p2 ∈ D', p1 ≠ p2 →
      (∃ v1 ∈ T, G.Adj v1 p1) → (∃ v2 ∈ T, G.Adj v2 p2) →
      (b = 2 → IsBipartiteOn (addEdge G p1 p2) D') →
      (3 ≤ b → IsClean (addEdge G p1 p2) D' b) →
      LocalState (addEdge G p1 p2) D' C' M W I b q ∧
      DelRecValid W I b ⟨T, c, G, addEdge G p1 p2, D, C, ‹_›⟩ := by
    intro p1 hp1D' p2 hp2D' hne hv1 hv2 hbip' hcl'
    obtain ⟨v1, hv1T, hv1p1⟩ := hv1
    obtain ⟨v2, hv2T, hv2p2⟩ := hv2
    set G' := addEdge G p1 p2
    have hID' : I ⊆ D' := fun y hy =>
      mem_sdiff.mpr ⟨st.hID hy, fun hyT => (mem_sdiff.mp (hTsub hyT)).2 hy⟩
    have hMC' : M ⊆ C' := fun m hm =>
      mem_erase.mpr ⟨fun e => hcNotM (e ▸ hm), st.hMC hm⟩
    have hD'card : D'.card = b * q + 1 := by
      rw [card_sdiff_of_subset hTD, st.hDcard, hTcard]; ring_nf; omega
    have hp1NotI : p1 ∉ I := fun h => by
      have : v1 ∈ nbrsIn G D p1 := (mem_nbrsIn G).mpr ⟨hTD hv1T, hv1p1.symm⟩
      rw [(st.hIiso p1 h).1] at this; simp at this
    have hp2NotI : p2 ∉ I := fun h => by
      have : v2 ∈ nbrsIn G D p2 := (mem_nbrsIn G).mpr ⟨hTD hv2T, hv2p2.symm⟩
      rw [(st.hIiso p2 h).1] at this; simp at this
    have hDegD'le : ∀ y ∈ D', degIn G' D' y ≤ degIn G D y :=
      hDegAddDD p1 hp1D' p2 hp2D' ⟨v1, hv1T, hv1p1⟩ ⟨v2, hv2T, hv2p2⟩
    have hAdjOutside : ∀ x y, (x ∉ D' ∨ y ∉ D') → (G'.Adj x y ↔ G.Adj x y) := fun x y hout => by
      simp only [G', addEdge]; constructor
      · rintro (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact h
        · exact (hout.elim (fun h => h hp1D') (fun h => h hp2D')).elim
        · exact (hout.elim (fun h => h hp2D') (fun h => h hp1D')).elim
      · exact Or.inl
    have hC'same : ∀ y ∈ D', nbrsIn G' C' y = nbrsIn G C' y := fun y _ => by
      ext z; simp only [mem_nbrsIn]
      exact and_congr_right fun hz => hAdjOutside y z (Or.inr (fun h =>
        Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase hz)))
    have hWsame : ∀ y ∈ D', nbrsIn G' W y = nbrsIn G W y := fun y _ => by
      ext z; simp only [mem_nbrsIn]
      exact and_congr_right fun hz => hAdjOutside y z (Or.inr (fun h =>
        Finset.disjoint_left.mp st.hDW (sdiff_subset h) hz))
    refine ⟨⟨st.hb,
      Disjoint.mono sdiff_subset (erase_subset c C) st.hDC,
      Disjoint.mono sdiff_subset Subset.rfl st.hDW,
      Disjoint.mono (erase_subset c C) Subset.rfl st.hCW,
      hMC', hID',
      fun y hy => ⟨by
        have hne1 : y ≠ p1 := fun e => hp1NotI (e ▸ hy)
        have hne2 : y ≠ p2 := fun e => hp2NotI (e ▸ hy)
        rw [nbrsIn_addEdge_of_ne G D' hne1 hne2]
        ext z; simp only [mem_nbrsIn, notMem_empty, iff_false]
        rintro ⟨hzD', hyz⟩
        have : z ∈ nbrsIn G D y := (mem_nbrsIn G).mpr ⟨sdiff_subset hzD', hyz⟩
        rw [(st.hIiso y hy).1] at this; simp at this,
      by
        rw [hC'same y (hID' hy)]
        ext z; simp only [mem_nbrsIn, notMem_empty, iff_false]
        rintro ⟨hzC', hyz⟩
        have : z ∈ nbrsIn G C y := (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hzC', hyz⟩
        rw [(st.hIiso y hy).2] at this; simp at this⟩,
      hD'card,
      fun y hy => (hDegD'le y hy).trans (st.hDdeg y (sdiff_subset hy)),
      fun c' hc' => by
        have hc'notD' : c' ∉ D' := fun h =>
          Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase (mem_sdiff.mp hc').1)
        have heq : nbrsIn G' D' c' = nbrsIn G D' c' := by
          ext z; simp only [mem_nbrsIn]; exact and_congr_right fun _ => hAdjOutside c' z (Or.inl hc'notD')
        unfold degIn; rw [heq]
        exact (degIn_mono G sdiff_subset c').trans
          (st.hCdeg c' (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hc').1, (mem_sdiff.mp hc').2⟩)),
      fun y hy => by
        have hyD' : y ∈ D' := (mem_sdiff.mp hy).1
        have h1 := hDegD'le y hyD'
        have h2 : degIn G' C' y ≤ degIn G C y := by
          unfold degIn; rw [hC'same y hyD']; exact degIn_mono G (erase_subset c C) y
        have h3 : degIn G' W y = degIn G W y := by unfold degIn; rw [hWsame y hyD']
        have h4 := st.hTot y (mem_sdiff.mpr ⟨sdiff_subset hyD', (mem_sdiff.mp hy).2⟩)
        change degIn G' D' y + degIn G' C' y + degIn G' W y ≤ b + 1
        omega,
      fun x hx y hy hxy => st.hCind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
        ((hAdjOutside x y (Or.inl (fun h => Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase hx)))).mp hxy),
      fun x hx y hy hxy => st.hWind x hx y hy
        ((hAdjOutside x y (Or.inl (fun h => Finset.disjoint_left.mp st.hDW (sdiff_subset h) hx))).mp hxy),
      fun c' hc' w hw h => st.hCWno c' (mem_of_mem_erase hc') w hw
        ((hAdjOutside c' w (Or.inl (fun h' => Finset.disjoint_left.mp st.hDC (sdiff_subset h') (mem_of_mem_erase hc')))).mp h),
      ⟨hbip', hcl'⟩⟩,
      ⟨st.hDC, st.hDW, st.hCW, hTsub, hTcard, hcC,
        fun v hv => (hTsol v hv).1, fun v hv c' hc' => (hTsol v hv).2 c' hc',
        hKcl, hPortUniq, fun _ _ _ _ h => addEdge_adj_of_adj G h,
        fun x _ c' hc' => hAdjOutside x c' (Or.inr (fun h =>
          Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase hc'))),
        Or.inr ⟨v1, mem_insert_of_mem hv1T, v2, mem_insert_of_mem hv2T,
          p1, mem_union_left _ (mem_union_left _ hp1D'),
          p2, mem_union_left _ (mem_union_left _ hp2D'),
          hv1p1, hv2p2, addEdge_adj_self G hne⟩,
        fun _ w hwD' ⟨S, hSD', hSc, hSw⟩ ⟨c', hc', hwc'⟩ => by
          have hwc'G : G.Adj w c' := (hAdjOutside w c' (Or.inr (fun h =>
            Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase hc')))).mp hwc'
          have hwNotI : w ∉ I := fun hwI => by
            have : c' ∈ nbrsIn G C w := (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hwc'G⟩
            rw [(st.hIiso w hwI).2] at this; simp at this
          have hwDeg' : degIn G' D' w = b := le_antisymm
            ((hDegD'le w hwD').trans (st.hDdeg w (sdiff_subset hwD')))
            (hSc ▸ card_le_card (fun y hy => (mem_nbrsIn G').mpr ⟨hSD' hy, hSw y hy⟩))
          have hwDegD : degIn G D w = b := le_antisymm (st.hDdeg w (sdiff_subset hwD'))
            (hwDeg' ▸ hDegD'le w hwD')
          have hwNoC : ¬ G.Adj w c := fun hwc => by
            have ht := st.hTot w (mem_sdiff.mpr ⟨sdiff_subset hwD', hwNotI⟩)
            have h2 : 2 ≤ degIn G C w := by
              have hsub : ({c, c'} : Finset (Fin n)) ⊆ nbrsIn G C w :=
                insert_subset ((mem_nbrsIn G).mpr ⟨hcC, hwc⟩)
                  (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hwc'G⟩))
              have := card_le_card hsub; rwa [card_pair (mem_erase.mp hc').1.symm] at this
            omega
          have hwTle1 : degIn G T w ≤ 1 := by
            have hle : degIn G' D' w ≤ degIn G D' w + if w = p1 ∨ w = p2 then 1 else 0 :=
              degIn_addEdge_le G D' p1 p2 w
            have hsp : degIn G D' w + degIn G T w = degIn G D w := degIn_sdiff G hTD w
            split_ifs at hle <;> omega
          exact ⟨⟨nbrsIn G D w, filter_subset _ _, hwDegD, fun y hy => ((mem_nbrsIn G).mp hy).2⟩,
            ⟨c', mem_of_mem_erase hc', hwc'G⟩,
            fun x1 hx1 x2 hx2 h1 h2 => by
              have h1T : x1 ∈ T := (mem_insert.mp hx1).resolve_left (fun e => by change x1 = c at e; exact hwNoC (e ▸ h1))
              have h2T : x2 ∈ T := (mem_insert.mp hx2).resolve_left (fun e => by change x2 = c at e; exact hwNoC (e ▸ h2))
              exact card_le_one.mp hwTle1 x1 ((mem_nbrsIn G).mpr ⟨h1T, h1⟩)
                x2 ((mem_nbrsIn G).mpr ⟨h2T, h2⟩)⟩⟩⟩
  have hAddWD : ∀ wp ∈ W, ∀ pc ∈ D', (∃ v1 ∈ T, G.Adj v1 wp) → G.Adj c pc →
      LocalState (addEdge G wp pc) D' C' M W I b q ∧
      DelRecValid W I b ⟨T, c, G, addEdge G wp pc, D, C, ‹_›⟩ := by
    intro wp hwpW pc hpcD' ⟨v1, hv1T, hv1wp⟩ hcpc
    set G' := addEdge G wp pc
    have hne : wp ≠ pc := fun e => Finset.disjoint_left.mp st.hDW (sdiff_subset (e ▸ hpcD')) hwpW
    have hID' : I ⊆ D' := fun y hy =>
      mem_sdiff.mpr ⟨st.hID hy, fun hyT => (mem_sdiff.mp (hTsub hyT)).2 hy⟩
    have hMC' : M ⊆ C' := fun m hm =>
      mem_erase.mpr ⟨fun e => hcNotM (e ▸ hm), st.hMC hm⟩
    have hD'card : D'.card = b * q + 1 := by
      rw [card_sdiff_of_subset hTD, st.hDcard, hTcard]; ring_nf; omega
    have hSameD' : ∀ x ∈ D', ∀ y ∈ D', G'.Adj x y ↔ G.Adj x y := fun x hx y hy => by
      simp only [G', addEdge]; constructor
      · rintro (h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩)
        · exact h
        · exact (Finset.disjoint_left.mp st.hDW (sdiff_subset hx) hwpW).elim
        · exact (Finset.disjoint_left.mp st.hDW (sdiff_subset hy) hwpW).elim
      · exact Or.inl
    have hSameNotW : ∀ x y, x ∉ W → y ∉ W → (G'.Adj x y ↔ G.Adj x y) := fun x y hx hy => by
      simp only [G', addEdge]; constructor
      · rintro (h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩); exact h; exact (hx hwpW).elim; exact (hy hwpW).elim
      · exact Or.inl
    have hSameNotD' : ∀ x y, x ∉ D' → y ∉ D' → (G'.Adj x y ↔ G.Adj x y) := fun x y hx hy => by
      simp only [G', addEdge]; constructor
      · rintro (h | ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩); exact h; exact (hy hpcD').elim; exact (hx hpcD').elim
      · exact Or.inl
    have hnbrD'eq : ∀ y ∈ D', nbrsIn G' D' y = nbrsIn G D' y := fun y hy => by
      ext z; simp only [mem_nbrsIn]; exact and_congr_right fun hz => hSameD' y hy z hz
    have hnbrC'eq : ∀ y ∈ D', nbrsIn G' C' y = nbrsIn G C' y := fun y hy => by
      ext z; simp only [mem_nbrsIn]
      exact and_congr_right fun hz => hSameNotW y z
        (fun h => Finset.disjoint_left.mp st.hDW (sdiff_subset hy) h)
        (fun h => Finset.disjoint_left.mp st.hCW (mem_of_mem_erase hz) h)
    refine ⟨⟨st.hb,
      Disjoint.mono sdiff_subset (erase_subset c C) st.hDC,
      Disjoint.mono sdiff_subset Subset.rfl st.hDW,
      Disjoint.mono (erase_subset c C) Subset.rfl st.hCW,
      hMC', hID',
      fun y hy => ⟨by
        rw [hnbrD'eq y (hID' hy)]
        ext z; simp only [mem_nbrsIn, notMem_empty, iff_false]
        rintro ⟨hzD', hyz⟩
        have : z ∈ nbrsIn G D y := (mem_nbrsIn G).mpr ⟨sdiff_subset hzD', hyz⟩
        rw [(st.hIiso y hy).1] at this; simp at this,
      by
        rw [hnbrC'eq y (hID' hy)]
        ext z; simp only [mem_nbrsIn, notMem_empty, iff_false]
        rintro ⟨hzC', hyz⟩
        have : z ∈ nbrsIn G C y := (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hzC', hyz⟩
        rw [(st.hIiso y hy).2] at this; simp at this⟩,
      hD'card,
      fun y hy => by unfold degIn; rw [hnbrD'eq y hy]; exact (degIn_mono G sdiff_subset y).trans (st.hDdeg y (sdiff_subset hy)),
      fun c' hc' => by
        have heq : nbrsIn G' D' c' = nbrsIn G D' c' := by
          ext z; simp only [mem_nbrsIn]
          exact and_congr_right fun hz => hSameNotW c' z
            (fun h => Finset.disjoint_left.mp st.hCW (mem_of_mem_erase (mem_sdiff.mp hc').1) h)
            (fun h => Finset.disjoint_left.mp st.hDW (sdiff_subset hz) h)
        unfold degIn; rw [heq]
        exact (degIn_mono G sdiff_subset c').trans
          (st.hCdeg c' (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hc').1, (mem_sdiff.mp hc').2⟩)),
      fun y hy => by
        have hyD' : y ∈ D' := (mem_sdiff.mp hy).1
        have hD1 : degIn G' D' y ≤ degIn G D y := by
          unfold degIn; rw [hnbrD'eq y hyD']; exact degIn_mono G sdiff_subset y
        have htot := st.hTot y (mem_sdiff.mpr ⟨sdiff_subset hyD', (mem_sdiff.mp hy).2⟩)
        by_cases hypc : y = pc
        · subst y
          have hCdrop : degIn G' C' pc + 1 ≤ degIn G C pc := by
            have hsub : insert c (nbrsIn G' C' pc) ⊆ nbrsIn G C pc := by
              intro z hz; rcases mem_insert.mp hz with rfl | hz'
              · exact (mem_nbrsIn G).mpr ⟨hcC, hcpc.symm⟩
              · rw [hnbrC'eq pc hyD'] at hz'
                exact (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ((mem_nbrsIn G).mp hz').1, ((mem_nbrsIn G).mp hz').2⟩
            have hcnot : c ∉ nbrsIn G' C' pc := fun h => (mem_erase.mp ((mem_nbrsIn G').mp h).1).1 rfl
            have hc1 := card_le_card hsub; rw [card_insert_of_notMem hcnot] at hc1; exact hc1
          have hWinc : degIn G' W pc ≤ degIn G W pc + 1 := by
            have := degIn_addEdge_le G W wp pc pc; rw [ite_eq_left (Or.inr rfl)] at this; exact this
          change degIn G' D' pc + degIn G' C' pc + degIn G' W pc ≤ b + 1
          omega
        · have hC1 : degIn G' C' y ≤ degIn G C y := by
            unfold degIn; rw [hnbrC'eq y hyD']; exact degIn_mono G (erase_subset c C) y
          have hW1 : degIn G' W y = degIn G W y := by
            unfold degIn
            rw [nbrsIn_addEdge_of_ne G W (fun e : y = wp => Finset.disjoint_left.mp st.hDW (sdiff_subset hyD') (e ▸ hwpW)) hypc]
          change degIn G' D' y + degIn G' C' y + degIn G' W y ≤ b + 1
          omega,
      fun x hx y hy hxy => st.hCind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
        ((hSameNotW x y (fun h => Finset.disjoint_left.mp st.hCW (mem_of_mem_erase hx) h)
          (fun h => Finset.disjoint_left.mp st.hCW (mem_of_mem_erase hy) h)).mp hxy),
      fun x hx y hy hxy => st.hWind x hx y hy
        ((hSameNotD' x y (fun h => Finset.disjoint_left.mp st.hDW (sdiff_subset h) hx)
          (fun h => Finset.disjoint_left.mp st.hDW (sdiff_subset h) hy)).mp hxy),
      fun c' hc' w hw hxy => st.hCWno c' (mem_of_mem_erase hc') w hw
        ((hSameNotD' c' w (fun h => Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase hc'))
          (fun h => Finset.disjoint_left.mp st.hDW (sdiff_subset h) hw)).mp hxy),
      ⟨fun hb2 => by
        obtain ⟨P, hPD, hPi, hQi⟩ := st.hStruct.1 hb2
        exact ⟨P ∩ D', inter_subset_right,
          fun x hx y hy hxy => hPi x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
            ((hSameD' x (mem_inter.mp hx).2 y (mem_inter.mp hy).2).mp hxy),
          fun x hx y hy hxy => hQi x (mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp hx).1, fun h =>
            (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩)⟩)
            y (mem_sdiff.mpr ⟨sdiff_subset (mem_sdiff.mp hy).1, fun h =>
            (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hy).1⟩)⟩)
            ((hSameD' x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1).mp hxy)⟩,
      fun hb3 => by
        have hclG := st.hStruct.2 hb3
        refine ⟨fun Q hQ => hclG.1 Q ⟨Subset.trans hQ.1 sdiff_subset, hQ.2.1,
          fun x hx y hy hne' => (hSameD' x (hQ.1 hx) y (hQ.1 hy)).mp (hQ.2.2 x hx y hy hne')⟩,
          fun Q hQ => ?_⟩
        obtain ⟨hQD', X, Y, hXY, hU, hXc, hYc, hXi, hYi, hall⟩ := hQ
        exact hclG.2 Q ⟨Subset.trans hQD' sdiff_subset, X, Y, hXY, hU, hXc, hYc,
          fun x hx y hy hxy => hXi x hx y hy ((hSameD' x (hQD' (hU ▸ mem_union_left _ hx))
            y (hQD' (hU ▸ mem_union_left _ hy))).mpr hxy),
          fun x hx y hy hxy => hYi x hx y hy ((hSameD' x (hQD' (hU ▸ mem_union_right _ hx))
            y (hQD' (hU ▸ mem_union_right _ hy))).mpr hxy),
          fun x hx y hy => (hSameD' x (hQD' (hU ▸ mem_union_left _ hx))
            y (hQD' (hU ▸ mem_union_right _ hy))).mp (hall x hx y hy)⟩⟩⟩,
      ⟨st.hDC, st.hDW, st.hCW, hTsub, hTcard, hcC,
        fun v hv => (hTsol v hv).1, fun v hv c' hc' => (hTsol v hv).2 c' hc',
        hKcl, hPortUniq, fun _ _ _ _ h => addEdge_adj_of_adj G h,
        fun x hx c' hc' => by
          rcases mem_union.mp hx with h12 | hxW
          · rcases mem_union.mp h12 with hxD' | hxC'
            · exact hSameNotW x c' (fun h => Finset.disjoint_left.mp st.hDW (sdiff_subset hxD') h)
                (fun h => Finset.disjoint_left.mp st.hCW (mem_of_mem_erase hc') h)
            · exact hSameNotW x c' (fun h => Finset.disjoint_left.mp st.hCW (mem_of_mem_erase hxC') h)
                (fun h => Finset.disjoint_left.mp st.hCW (mem_of_mem_erase hc') h)
          · exact hSameNotD' x c' (fun h => Finset.disjoint_left.mp st.hDW (sdiff_subset h) hxW)
              (fun h => Finset.disjoint_left.mp st.hDC (sdiff_subset h) (mem_of_mem_erase hc')),
        Or.inr ⟨v1, mem_insert_of_mem hv1T, c, mem_insert_self c T,
          wp, mem_union_right _ hwpW,
          pc, mem_union_left _ (mem_union_left _ hpcD'),
          hv1wp, hcpc, addEdge_adj_self G hne⟩,
        fun _ w hwD' ⟨S, hSD', hSc, hSw⟩ ⟨c', hc', hwc'⟩ => by
          have hwc'G : G.Adj w c' := (hSameNotW w c'
            (fun h => Finset.disjoint_left.mp st.hDW (sdiff_subset hwD') h)
            (fun h => Finset.disjoint_left.mp st.hCW (mem_of_mem_erase hc') h)).mp hwc'
          have hwNotI : w ∉ I := fun hwI => by
            have : c' ∈ nbrsIn G C w := (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hwc'G⟩
            rw [(st.hIiso w hwI).2] at this; simp at this
          have hSwG : ∀ y ∈ S, G.Adj w y := fun y hy => (hSameD' w hwD' y (hSD' hy)).mp (hSw y hy)
          have hwDegD' : degIn G D' w = b := le_antisymm
            ((degIn_mono G sdiff_subset w).trans (st.hDdeg w (sdiff_subset hwD')))
            (hSc ▸ card_le_card (fun y hy => (mem_nbrsIn G).mpr ⟨hSD' hy, hSwG y hy⟩))
          have hwDegD : degIn G D w = b := le_antisymm (st.hDdeg w (sdiff_subset hwD'))
            (hwDegD' ▸ degIn_mono G sdiff_subset w)
          have hwNoT : ∀ v ∈ T, ¬ G.Adj w v := fun v hv hwv => by
            have hsp : degIn G D' w + degIn G T w = degIn G D w := degIn_sdiff G hTD w
            have hpos : 1 ≤ degIn G T w := card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨hv, hwv⟩⟩
            omega
          have hwNoC : ¬ G.Adj w c := fun hwc => by
            have ht := st.hTot w (mem_sdiff.mpr ⟨sdiff_subset hwD', hwNotI⟩)
            have h2 : 2 ≤ degIn G C w := by
              have hsub : ({c, c'} : Finset (Fin n)) ⊆ nbrsIn G C w :=
                insert_subset ((mem_nbrsIn G).mpr ⟨hcC, hwc⟩)
                  (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hwc'G⟩))
              have := card_le_card hsub; rwa [card_pair (mem_erase.mp hc').1.symm] at this
            omega
          exact ⟨⟨S, Subset.trans hSD' sdiff_subset, hSc, hSwG⟩, ⟨c', mem_of_mem_erase hc', hwc'G⟩,
            fun x1 hx1 _ _ h1 _ => by
              rcases mem_insert.mp hx1 with rfl | hx1T
              · exact (hwNoC h1).elim
              · exact (hwNoT x1 hx1T h1).elim⟩⟩⟩
  unfold chooseDelEdge
  dsimp only
  by_cases hallP : ∀ x ∈ insert c T, ∃ p ∈ U', G.Adj x p
  · rw [ite_eq_left hallP]
    have hexPc : ∃ pc ∈ D', G.Adj c pc := by
      obtain ⟨pc, hpcU', hcpc⟩ := hallP c (mem_insert_self c T)
      rcases mem_union.mp hpcU' with h12 | h
      · rcases mem_union.mp h12 with h | h
        · exact ⟨pc, h, hcpc⟩
        · exact (st.hCind c hcC pc (mem_of_mem_erase h) hcpc).elim
      · exact (st.hCWno c hcC pc h hcpc).elim
    by_cases hb2 : b = 2
    · rw [ite_eq_left hb2]
      have hlen2 : (T.sort (· ≤ ·)).length = 2 := by rw [Finset.length_sort]; omega
      cases htsort : T.sort (· ≤ ·) with
      | nil => rw [htsort] at hlen2; simp at hlen2
      | cons u1 tl1 =>
        cases tl1 with
        | nil => rw [htsort] at hlen2; simp at hlen2
        | cons u2 tl2 =>
          cases tl2 with
          | cons _ _ => rw [htsort] at hlen2; simp at hlen2
          | nil =>
            dsimp only
            have hnd : ([u1, u2] : List (Fin n)).Nodup := htsort ▸ T.sort_nodup (· ≤ ·)
            have hu12ne : u1 ≠ u2 := by simpa using hnd
            have hTeq : T = {u1, u2} := by
              ext x; rw [← Finset.mem_sort (· ≤ ·), htsort]; simp
            have hu1T : u1 ∈ T := hTeq ▸ mem_insert_self u1 {u2}
            have hu2T : u2 ∈ T := hTeq ▸ mem_insert_of_mem (mem_singleton_self u2)
            cases hp1 : CompUtil.findFinset D' (fun p1 => G.Adj u1 p1) with
            | some p1 =>
              cases hp2 : CompUtil.findFinset D' (fun p2 => G.Adj u2 p2) with
              | some p2 =>
                dsimp only
                obtain ⟨hp1D', hu1p1⟩ := CompUtil.findFinset_some hp1
                obtain ⟨hp2D', hu2p2⟩ := CompUtil.findFinset_some hp2
                have h3 := isBipartiteOn_addEdge_of_path3 G (st.hStruct.1 hb2)
                  (sdiff_subset hp1D') (hTD hu1T) (hTD hu2T) (sdiff_subset hp2D')
                  hu1p1.symm (hTcl u1 hu1T u2 hu2T hu12ne) hu2p2
                have hD'eq : D' = D \ {u1, u2} := by simp [D', hTeq]
                exact hAddDD p1 hp1D' p2 hp2D' h3.1 ⟨u1, hu1T, hu1p1⟩ ⟨u2, hu2T, hu2p2⟩
                  (fun _ => hD'eq ▸ h3.2) (fun hb3 => by omega)
              | none =>
                dsimp only
                have hexW : ∃ v1 ∈ T, ∃ wp ∈ W, G.Adj v1 wp := by
                  obtain ⟨p2, hp2U', hu2p2⟩ := hallP u2 (mem_insert_of_mem hu2T)
                  rcases mem_union.mp hp2U' with h12 | h
                  · rcases mem_union.mp h12 with h | h
                    · exact (CompUtil.findFinset_none hp2 p2 h hu2p2).elim
                    · exact ((hTsol u2 hu2T).2 p2 h hu2p2).elim
                  · exact ⟨u2, hu2T, p2, h, hu2p2⟩
                cases hpc : CompUtil.findFinset D' (fun pc => G.Adj c pc) with
                | none =>
                  obtain ⟨pc, hpcD', hcpc⟩ := hexPc
                  exact (CompUtil.findFinset_none hpc pc hpcD' hcpc).elim
                | some pc =>
                  obtain ⟨hpcD', hcpc⟩ := CompUtil.findFinset_some hpc
                  cases hwp : ([u1, u2] : List (Fin n)).findSome? (fun v1 => CompUtil.findFinset W (fun wp => G.Adj v1 wp)) with
                  | none =>
                    obtain ⟨v1, hv1T, wp, hwpW, hv1wp⟩ := hexW
                    have hv1L : v1 ∈ ([u1, u2] : List (Fin n)) := htsort ▸ (Finset.mem_sort (· ≤ ·)).mpr hv1T
                    have hfn := List.findSome?_eq_none_iff.mp hwp v1 hv1L
                    exact (CompUtil.findFinset_none hfn wp hwpW hv1wp).elim
                  | some wp =>
                    dsimp only
                    obtain ⟨v1, hv1Mem, hv1Res⟩ := List.exists_of_findSome?_eq_some hwp
                    obtain ⟨hwpW, hv1wp⟩ := CompUtil.findFinset_some hv1Res
                    have hv1T : v1 ∈ T := (Finset.mem_sort (· ≤ ·)).mp (htsort.symm ▸ hv1Mem)
                    exact hAddWD wp hwpW pc hpcD' ⟨v1, hv1T, hv1wp⟩ hcpc
            | none =>
              dsimp only
              have hexW : ∃ v1 ∈ T, ∃ wp ∈ W, G.Adj v1 wp := by
                obtain ⟨p1, hp1U', hu1p1⟩ := hallP u1 (mem_insert_of_mem hu1T)
                rcases mem_union.mp hp1U' with h12 | h
                · rcases mem_union.mp h12 with h | h
                  · exact (CompUtil.findFinset_none hp1 p1 h hu1p1).elim
                  · exact ((hTsol u1 hu1T).2 p1 h hu1p1).elim
                · exact ⟨u1, hu1T, p1, h, hu1p1⟩
              cases hpc : CompUtil.findFinset D' (fun pc => G.Adj c pc) with
              | none =>
                obtain ⟨pc, hpcD', hcpc⟩ := hexPc
                exact (CompUtil.findFinset_none hpc pc hpcD' hcpc).elim
              | some pc =>
                obtain ⟨hpcD', hcpc⟩ := CompUtil.findFinset_some hpc
                cases hwp : ([u1, u2] : List (Fin n)).findSome? (fun v1 => CompUtil.findFinset W (fun wp => G.Adj v1 wp)) with
                | none =>
                  obtain ⟨v1, hv1T, wp, hwpW, hv1wp⟩ := hexW
                  have hv1L : v1 ∈ ([u1, u2] : List (Fin n)) := htsort ▸ (Finset.mem_sort (· ≤ ·)).mpr hv1T
                  have hfn := List.findSome?_eq_none_iff.mp hwp v1 hv1L
                  exact (CompUtil.findFinset_none hfn wp hwpW hv1wp).elim
                | some wp =>
                  dsimp only
                  obtain ⟨v1, hv1Mem, hv1Res⟩ := List.exists_of_findSome?_eq_some hwp
                  obtain ⟨hwpW, hv1wp⟩ := CompUtil.findFinset_some hv1Res
                  have hv1T : v1 ∈ T := (Finset.mem_sort (· ≤ ·)).mp (htsort.symm ▸ hv1Mem)
                  exact hAddWD wp hwpW pc hpcD' ⟨v1, hv1T, hv1wp⟩ hcpc
    · rw [ite_eq_right hb2]
      have hb3 : 3 ≤ b := by have := st.hb; omega
      cases hwp : (T.sort (· ≤ ·)).findSome? (fun v1 => CompUtil.findFinset W (fun wp => G.Adj v1 wp)) with
      | some wp =>
        dsimp only
        obtain ⟨v1, hv1Mem, hv1Res⟩ := List.exists_of_findSome?_eq_some hwp
        obtain ⟨hwpW, hv1wp⟩ := CompUtil.findFinset_some hv1Res
        cases hpc : CompUtil.findFinset D' (fun pc => G.Adj c pc) with
        | none =>
          obtain ⟨pc, hpcD', hcpc⟩ := hexPc
          exact (CompUtil.findFinset_none hpc pc hpcD' hcpc).elim
        | some pc =>
          dsimp only
          obtain ⟨hpcD', hcpc⟩ := CompUtil.findFinset_some hpc
          exact hAddWD wp hwpW pc hpcD' ⟨v1, (Finset.mem_sort (· ≤ ·)).mp hv1Mem, hv1wp⟩ hcpc
      | none =>
        dsimp only
        have hnoW : ∀ v ∈ T, ∀ wp ∈ W, ¬ G.Adj v wp := fun v hv wp hwpW =>
          CompUtil.findFinset_none (List.findSome?_eq_none_iff.mp hwp v ((Finset.mem_sort (· ≤ ·)).mpr hv)) wp hwpW
        have hPortsD' : ∀ v ∈ T, ∃ p ∈ D', G.Adj v p := fun v hv => by
          obtain ⟨p, hpU', hvp⟩ := hallP v (mem_insert_of_mem hv)
          rcases mem_union.mp hpU' with h12 | h
          · rcases mem_union.mp h12 with h | h
            · exact ⟨p, h, hvp⟩
            · exact ((hTsol v hv).2 p h hvp).elim
          · exact (hnoW v hv p h hvp).elim
        cases hr3 : (D'.sort (· ≤ ·)).findSome? (fun p1 =>
            if ∃ v1 ∈ T, G.Adj v1 p1 then
              (D'.sort (· ≤ ·)).findSome? fun p2 =>
                if p1 ≠ p2 ∧ (∃ v2 ∈ T, G.Adj v2 p2) ∧ isCleanBool (addEdge G p1 p2) D' b then
                  some (p1, p2)
                else none
            else none) with
        | some pq =>
          rcases pq with ⟨p1, p2⟩
          dsimp only
          obtain ⟨p1', hp1'Mem, hp1'Res⟩ := List.exists_of_findSome?_eq_some hr3
          have hp1'D' : p1' ∈ D' := (Finset.mem_sort (· ≤ ·)).mp hp1'Mem
          split_ifs at hp1'Res with hv1
          obtain ⟨p2', hp2'Mem, hp2'Res⟩ := List.exists_of_findSome?_eq_some hp1'Res
          have hp2'D' : p2' ∈ D' := (Finset.mem_sort (· ≤ ·)).mp hp2'Mem
          split_ifs at hp2'Res with hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hp2'Res
          obtain ⟨rfl, rfl⟩ := hp2'Res
          have hdegAdd : ∀ y ∈ D', degIn (addEdge G p1' p2') D' y ≤ b := fun y hy =>
            (hDegAddDD p1' hp1'D' p2' hp2'D' hv1 hcond.2.1 y hy).trans (st.hDdeg y (sdiff_subset hy))
          have hcl' : IsClean (addEdge G p1' p2') D' b :=
            (isCleanBool_iff (addEdge G p1' p2') (by omega) hdegAdd).mp hcond.2.2
          exact hAddDD p1' hp1'D' p2' hp2'D' hcond.1 hv1 hcond.2.1 (fun h => by omega) (fun _ => hcl')
        | none =>
          exfalso
          obtain ⟨p1, hp1D', p2, hp2D', hne, hv1, hv2, hcl'⟩ :=
            rule3_exists_clean_edge G hb3 (st.hStruct.2 hb3) st.hDdeg hTD hTcard hTcl hPortsD'
          have hdegAdd : ∀ y ∈ D', degIn (addEdge G p1 p2) D' y ≤ b := fun y hy =>
            (hDegAddDD p1 hp1D' p2 hp2D' hv1 hv2 y hy).trans (st.hDdeg y (sdiff_subset hy))
          have hcb : isCleanBool (addEdge G p1 p2) D' b = true :=
            (isCleanBool_iff (addEdge G p1 p2) (by omega) hdegAdd).mpr hcl'
          have h1 := List.findSome?_eq_none_iff.mp hr3 p1 ((Finset.mem_sort (· ≤ ·)).mpr hp1D')
          rw [ite_eq_left hv1] at h1
          have h2 := List.findSome?_eq_none_iff.mp h1 p2 ((Finset.mem_sort (· ≤ ·)).mpr hp2D')
          simp [hne, hv2, hcb] at h2
  · rw [ite_eq_right hallP]
    push Not at hallP
    exact hNoEdge hallP

def findLast (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D I C M : Finset (Fin n)) (b : ℕ) : Option (Fin n) :=
  CompUtil.findFinset (C \ M) (fun c => b ≤ (solosAt G D I C c).card)

def findPairB2 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Finset (Fin n)) (c : Fin n) (q1 : ℕ) (Solos : Finset (Fin n)) :
    Option (Fin n × Fin n × Finset (Fin n)) :=
  (Solos.sort (· ≤ ·)).findSome? fun v =>
    (Solos.sort (· ≤ ·)).findSome? fun w =>
      if v ≠ w then
        match orientTwoColor G (insert c ((D.erase v).erase w)) q1 with
        | some P => some (v, w, P)
        | none => none
      else none

def findNonadjPair (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Solos : Finset (Fin n)) : Option (Fin n × Fin n) :=
  (Solos.sort (· ≤ ·)).findSome? fun v =>
    (Solos.sort (· ≤ ·)).findSome? fun w =>
      if v ≠ w ∧ ¬ G.Adj v w then some (v, w) else none

/-- Computable local deletion engine loop (`runLocalEngine_loop`). -/
def runLocalEngine_loop (M W I : Finset (Fin n)) (b : ℕ) (hb : 2 ≤ b)
    (oracle : 3 ≤ b → DivOracle n b) :
    ℕ → (G : SimpleGraph (Fin n)) → [DecidableRel G.Adj] →
    Finset (Fin n) → Finset (Fin n) → List (DelRec n) → LocalOut n b
  | 0, G, _, D, C, recs =>
    match findMiss G D I C with
    | some v =>
      let res := balanceDel_of_local_fn G D b 0 hb v oracle
      .miss G ‹_› D C 0 recs v res.1 res.2
    | none =>
      match findMarkSolo G D I C M with
      | some (v, m) =>
        let res := balanceDel_of_local_fn G D b 0 hb v oracle
        .markSolo G ‹_› D C 0 recs v m res.1 res.2
      | none => .exhausted G ‹_› D C 0 recs
  | q + 1, G, _, D, C, recs =>
    match findMiss G D I C with
    | some v =>
      let res := balanceDel_of_local_fn G D b (q + 1) hb v oracle
      .miss G ‹_› D C (q + 1) recs v res.1 res.2
    | none =>
      match findMarkSolo G D I C M with
      | some (v, m) =>
        let res := balanceDel_of_local_fn G D b (q + 1) hb v oracle
        .markSolo G ‹_› D C (q + 1) recs v m res.1 res.2
      | none =>
        match findTwoSolo G D I C M b with
        | some (c, v, w) =>
          let res := balanceDel_of_local_fn G D b (q + 1) hb v oracle
          match CompUtil.findFin (fun j : Fin b => ∀ x ∈ colorClassOn (D.erase v) res.1 j, ¬ G.Adj c x) with
          | some ⟨j, _⟩ => .twoSoloSame G ‹_› D C (q + 1) recs v w c res.1 j res.2
          | none => .twoSoloReplace G ‹_› D C (q + 1) recs v w c (Function.update res.1 c (res.1 w)) res.2
        | none =>
          match findCliqueDel G D I C M b with
          | some (c, T) =>
            let D' := D \ T
            let C' := C.erase c
            match chooseDelEdge G D C W b c T with
            | none =>
              runLocalEngine_loop M W I b hb oracle q G D' C' (⟨T, c, G, G, D, C, ‹_›⟩ :: recs)
            | some (u, v) =>
              letI := instDecidableRelAddEdge G u v
              runLocalEngine_loop M W I b hb oracle q (addEdge G u v) D' C'
                (⟨T, c, G, addEdge G u v, D, C, ‹_›⟩ :: recs)
          | none =>
            match findLast G D I C M b with
            | some c =>
              let Solos := solosAt G D I C c
              if hb2 : b = 2 then
                match findPairB2 G D c (q + 1) Solos with
                | some (v, w, P) =>
                  let g' : Fin n → Fin b := fun x =>
                    Fin.cast hb2.symm (if x ∈ P then (0 : Fin 2) else (1 : Fin 2))
                  .twoSoloReplace G ‹_› D C (q + 1) recs v w c g' none
                | none => .exhausted G ‹_› D C (q + 1) recs
              else
                match findNonadjPair G Solos with
                | some (v, w) =>
                  have hb3 : 3 ≤ b := by omega
                  let Dstar := insert c ((D.erase v).erase w)
                  let res := (oracle hb3).solve G Dstar (q + 1)
                  .twoSoloReplace G ‹_› D C (q + 1) recs v w c res.1 (some res.2)
                | none => .exhausted G ‹_› D C (q + 1) recs
            | none => .exhausted G ‹_› D C (q + 1) recs

/-- Computable top-level entry point for the local deletion engine (Section 9.4). -/
def runLocalEngine_fn (G0 : SimpleGraph (Fin n)) [DecidableRel G0.Adj]
    (D0 C0 M W I : Finset (Fin n)) (b q0 : ℕ) (hb : 2 ≤ b)
    (oracle : 3 ≤ b → DivOracle n b) : LocalOut n b :=
  runLocalEngine_loop M W I b hb oracle q0 G0 D0 C0 []

/-- Shared Lemma 9.6 (`eq:certificate`) proof helper for both `q = 0` and `q + 1` exhausted branches. -/
private lemma certificate_of_exhausted (G0 G : SimpleGraph (Fin n))
    [DecidableRel G0.Adj] [DecidableRel G.Adj]
    {D0 C0 D C M W I : Finset (Fin n)} {q0 q recLen : ℕ}
    (hD0card : D0.card = b * q0 + 1)
    (st : LocalState G D C M W I b q)
    (hq : q + recLen = q0) (hCcard : C.card + recLen = C0.card)
    (hDsub : D ⊆ D0)
    (hAdjC : ∀ y ∈ D, ∀ c' ∈ C, G.Adj y c' ↔ G0.Adj y c')
    (hmiss : ∀ v ∈ D \ I, ∃ c ∈ C, G.Adj v c)
    (hms : ∀ m ∈ M, ∀ v ∈ D \ I, ¬ (G.Adj v m ∧ ∀ c ∈ C.erase m, ¬ G.Adj v c))
    (hsolLe : ∀ c' ∈ C \ M, ((D \ I).filter fun y => G.Adj y c' ∧ ∀ c'' ∈ C.erase c', ¬ G.Adj y c'').card ≤ b - 1) :
    2 * (D0.card - I.card) ≤ 2 * b * (C0.card - M.card) + ∑ x ∈ M, (D0.filter (G0.Adj x)).card := by
  set P := D \ I
  set U := C \ M
  have hCU : C = U ∪ M := (sdiff_union_of_subset st.hMC).symm
  have hdisjUM : Disjoint U M := Finset.sdiff_disjoint
  have hp : ∀ y ∈ P, 1 ≤ degIn G C y := fun y hy => by
    obtain ⟨c', hc', hyc⟩ := hmiss y hy; exact card_pos.mpr ⟨c', (mem_nbrsIn G).mpr ⟨hc', hyc⟩⟩
  have hu : ∀ x ∈ U, degIn G P x ≤ b + 1 := fun x hx =>
    (degIn_mono G sdiff_subset x).trans (st.hCdeg x hx)
  have hs : ∀ x ∈ U, degIn G (P.filter fun y => degIn G C y = 1) x ≤ b - 1 := fun x hx => by
    have hsub : nbrsIn G (P.filter fun y => degIn G C y = 1) x ⊆
        P.filter fun y => G.Adj y x ∧ ∀ c'' ∈ C.erase x, ¬ G.Adj y c'' := by
      intro y hy
      obtain ⟨hyF, hxy⟩ := (mem_nbrsIn G).mp hy
      obtain ⟨hyP, hdeg1⟩ := mem_filter.mp hyF
      refine mem_filter.mpr ⟨hyP, hxy.symm, fun c'' hc'' hyc'' => ?_⟩
      obtain ⟨hne, hc''C⟩ := mem_erase.mp hc''
      have h2 : ({x, c''} : Finset (Fin n)) ⊆ nbrsIn G C y :=
        insert_subset ((mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hx).1, hxy.symm⟩)
          (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hc''C, hyc''⟩))
      have hc2 := card_le_card h2; rw [card_pair hne.symm] at hc2
      unfold degIn at hdeg1; omega
    exact (card_le_card hsub).trans (hsolLe x hx)
  have hm : ∀ x ∈ M, degIn G P x ≤ (D0.filter (G0.Adj x)).card ∧
      degIn G (P.filter fun y => degIn G C y = 1) x = 0 := fun x hxM => by
    refine ⟨?_, ?_⟩
    · have hsub : nbrsIn G P x ⊆ D0.filter (G0.Adj x) := fun y hy => by
        obtain ⟨hyP, hxy⟩ := (mem_nbrsIn G).mp hy
        exact mem_filter.mpr ⟨hDsub (sdiff_subset hyP), ((hAdjC y (sdiff_subset hyP) x (st.hMC hxM)).mp hxy.symm).symm⟩
      exact card_le_card hsub
    · unfold degIn; rw [card_eq_zero]; ext y; simp only [mem_nbrsIn, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨hyP, hdeg1⟩, hxy⟩
      have hnot := hms x hxM y hyP
      have hex : ∃ c'' ∈ C.erase x, G.Adj y c'' := by
        by_contra hno; push Not at hno; exact hnot ⟨hxy.symm, hno⟩
      obtain ⟨c'', hc'', hyc''⟩ := hex
      obtain ⟨hne, hc''C⟩ := mem_erase.mp hc''
      have h2 : ({x, c''} : Finset (Fin n)) ⊆ nbrsIn G C y :=
        insert_subset ((mem_nbrsIn G).mpr ⟨st.hMC hxM, hxy.symm⟩)
          (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hc''C, hyc''⟩))
      have hc2 := card_le_card h2; rw [card_pair hne.symm] at hc2
      omega
  have hc := FixedCounting.certificate G P C U M (fun x => (D0.filter (G0.Adj x)).card)
    b (by have := st.hb; omega) hCU hdisjUM hp hu hs hm
  have hPcard : P.card = D.card - I.card := card_sdiff_of_subset st.hID
  have hUcard : U.card = C.card - M.card := card_sdiff_of_subset st.hMC
  have hMleC : M.card ≤ C.card := card_le_card st.hMC
  have hIleD : I.card ≤ D.card := card_le_card st.hID
  have hDc : D.card = b * q + 1 := st.hDcard
  rw [hPcard, hUcard] at hc
  have hmul : b * q0 = b * q + b * recLen := by rw [← hq, Nat.mul_add]
  have h2b : 2 * b * (C0.card - M.card) = 2 * b * (C.card - M.card) + 2 * (b * recLen) := by
    have hsub : C0.card - M.card = (C.card - M.card) + recLen := by omega
    rw [hsub, Nat.mul_add]; ring
  omega

set_option maxHeartbeats 2800000 in
/-- Specification of `runLocalEngine_fn` (Section 9.4 + Lemma 9.6 `lem:certificate`):
proves every invariant of `LocalOut.Valid`, including `OracleTreeOk b D0.card q0` on every
returned optional `CallTree`. -/
theorem runLocalEngine_fn_spec (G0 : SimpleGraph (Fin n)) [DecidableRel G0.Adj]
    {D0 C0 M W I : Finset (Fin n)} {q0 : ℕ}
    (st0 : LocalState G0 D0 C0 M W I b q0) (oracle : 3 ≤ b → DivOracle n b) :
    (runLocalEngine_fn G0 D0 C0 M W I b q0 st0.hb oracle).Valid G0 D0 C0 M W I b q0 := by
  have hgen : ∀ q (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D C : Finset (Fin n))
      (recs : List (DelRec n)),
      LocalState G D C M W I b q →
      DelChainValid W I b G0 G D0 D C0 C recs →
      q + recs.length = q0 →
      C.card + recs.length = C0.card →
      D ⊆ D0 → C ⊆ C0 →
      (∀ y ∈ D, ∀ c' ∈ C, G.Adj y c' ↔ G0.Adj y c') →
      (∀ y ∈ D0 \ D, ∀ c' ∈ C, ¬ G0.Adj y c') →
      (runLocalEngine_loop M W I b st0.hb oracle q G D C recs).Valid G0 D0 C0 M W I b q0 := by
    intro q
    induction q with
    | zero =>
      intro G _ D C recs st hchain hq hCcard hDsub hCsub hAdjC hDelNoC
      unfold runLocalEngine_loop
      have hfm := findMiss_spec G D I C
      cases hm : findMiss G D I C with
      | some v =>
        dsimp only; rw [hm] at hfm
        obtain ⟨hv, hvmiss⟩ := hfm
        have hbal := balanceDel_of_local_fn_spec G st0.hb st.hDcard st.hDdeg st.hStruct (sdiff_subset hv) oracle
        exact ⟨hchain, hq, st.hDcard, hCcard, st.hMC, st.hID, hv, hvmiss,
          fun y hy c' hc' h => (hAdjC y (sdiff_subset hy) c' hc').mp h,
          fun w hw c' hc' h => st.hCWno c' hc' w hw h.symm, st.hCind, st.hWind,
          fun y hy _ => by have := st.hTot y hy; have : (W.filter (G.Adj y)).card = degIn G W y := rfl; omega,
          hbal.1, oracleTreeOk_mono (card_le_card hDsub) (by omega) hbal.2⟩
      | none =>
        dsimp only; rw [hm] at hfm
        have hfms := findMarkSolo_spec G D I C M
        cases hms : findMarkSolo G D I C M with
        | some vm =>
          rcases vm with ⟨v, m⟩
          dsimp only; rw [hms] at hfms
          obtain ⟨hv, hmM, hvm, hvonly⟩ := hfms
          have hbal := balanceDel_of_local_fn_spec G st0.hb st.hDcard st.hDdeg st.hStruct (sdiff_subset hv) oracle
          have hWle : (W.filter (G.Adj v)).card ≤ b := by
            have ht := st.hTot v hv
            have hCpos : 1 ≤ degIn G C v := card_pos.mpr ⟨m, (mem_nbrsIn G).mpr ⟨st.hMC hmM, hvm⟩⟩
            have hWeq : (W.filter (G.Adj v)).card = degIn G W v := rfl
            omega
          exact ⟨hchain, hq, st.hDcard, hCcard, st.hMC, st.hID, hv, hmM, hvm, hvonly,
            fun w hw c' hc' h => st.hCWno c' hc' w hw h.symm, st.hCind, st.hWind, hWle,
            hbal.1, oracleTreeOk_mono (card_le_card hDsub) (by omega) hbal.2⟩
        | none =>
          dsimp only; rw [hms] at hfms
          have hsolLe : ∀ c' ∈ C \ M, ((D \ I).filter fun y => G.Adj y c' ∧ ∀ c'' ∈ C.erase c', ¬ G.Adj y c'').card ≤ b - 1 := by
            intro c' _
            have hle : ((D \ I).filter fun y => G.Adj y c' ∧ ∀ c'' ∈ C.erase c', ¬ G.Adj y c'').card ≤ D.card :=
              card_le_card (Subset.trans (filter_subset _ _) sdiff_subset)
            have := st.hDcard; have := st.hb; omega
          have hcert := certificate_of_exhausted G0 G st0.hDcard st hq hCcard hDsub hAdjC hfm hfms hsolLe
          exact ⟨hchain, hq, st.hDcard, hCcard, st.hMC, st.hID, hDsub, hCsub, hAdjC, hDelNoC,
            hfm, hfms, hsolLe,
            fun c' hc' => by simpa [degIn, nbrsIn] using st.hCdeg c' hc',
            fun y hy => by simpa [degIn, nbrsIn] using st.hDdeg y hy,
            fun y hy => by simpa [degIn, nbrsIn] using st.hTot y hy,
            st.hStruct.1, st.hStruct.2, hcert⟩
    | succ q ih =>
      intro G _ D C recs st hchain hq hCcard hDsub hCsub hAdjC hDelNoC
      unfold runLocalEngine_loop
      have hfm := findMiss_spec G D I C
      cases hm : findMiss G D I C with
      | some v =>
        dsimp only; rw [hm] at hfm
        obtain ⟨hv, hvmiss⟩ := hfm
        have hbal := balanceDel_of_local_fn_spec G st0.hb st.hDcard st.hDdeg st.hStruct (sdiff_subset hv) oracle
        exact ⟨hchain, hq, st.hDcard, hCcard, st.hMC, st.hID, hv, hvmiss,
          fun y hy c' hc' h => (hAdjC y (sdiff_subset hy) c' hc').mp h,
          fun w hw c' hc' h => st.hCWno c' hc' w hw h.symm, st.hCind, st.hWind,
          fun y hy _ => by have := st.hTot y hy; have : (W.filter (G.Adj y)).card = degIn G W y := rfl; omega,
          hbal.1, oracleTreeOk_mono (card_le_card hDsub) (by omega) hbal.2⟩
      | none =>
        dsimp only; rw [hm] at hfm
        have hfms := findMarkSolo_spec G D I C M
        cases hms : findMarkSolo G D I C M with
        | some vm =>
          rcases vm with ⟨v, m⟩
          dsimp only; rw [hms] at hfms
          obtain ⟨hv, hmM, hvm, hvonly⟩ := hfms
          have hbal := balanceDel_of_local_fn_spec G st0.hb st.hDcard st.hDdeg st.hStruct (sdiff_subset hv) oracle
          have hWle : (W.filter (G.Adj v)).card ≤ b := by
            have ht := st.hTot v hv
            have hCpos : 1 ≤ degIn G C v := card_pos.mpr ⟨m, (mem_nbrsIn G).mpr ⟨st.hMC hmM, hvm⟩⟩
            have hWeq : (W.filter (G.Adj v)).card = degIn G W v := rfl
            omega
          exact ⟨hchain, hq, st.hDcard, hCcard, st.hMC, st.hID, hv, hmM, hvm, hvonly,
            fun w hw c' hc' h => st.hCWno c' hc' w hw h.symm, st.hCind, st.hWind, hWle,
            hbal.1, oracleTreeOk_mono (card_le_card hDsub) (by omega) hbal.2⟩
        | none =>
          dsimp only; rw [hms] at hfms
          have hfts := findTwoSolo_spec G D I C M b
          cases hts : findTwoSolo G D I C M b with
          | some cvw =>
            rcases cvw with ⟨c, v, w⟩
            dsimp only; rw [hts] at hfts
            obtain ⟨hb3, hcCM, hv, hw, hvwne, hvwno, hvc, hvonly, hwc, hwonly, hwdeg⟩ := hfts
            have hbal := balanceDel_of_local_fn_spec G st0.hb st.hDcard st.hDdeg st.hStruct (sdiff_subset hv) oracle
            set res := balanceDel_of_local_fn G D b (q + 1) st0.hb v oracle
            have hg : IsEqualOn G (D.erase v) b res.1 := hbal.1
            have hot : OracleTreeOk b D0.card q0 res.2 := oracleTreeOk_mono (card_le_card hDsub) (by omega) hbal.2
            have hDercard : (D.erase v).card = b * (q + 1) := by
              rw [card_erase_of_mem (sdiff_subset hv), st.hDcard]; omega
            have hbalCard : ∀ j : Fin b, (colorClassOn (D.erase v) res.1 j).card = q + 1 :=
              equal_class_card G (by omega) hDercard hg
            have hwW : ∀ u ∈ W, ¬ G.Adj w u := fun u hu hwu => by
              have ht := st.hTot w hw
              have hC1 : 1 ≤ degIn G C w := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hcCM).1, hwc⟩⟩
              have hW1 : 1 ≤ degIn G W w := card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨hu, hwu⟩⟩
              omega
            have hvW : (W.filter (G.Adj v)).card ≤ b := by
              have ht := st.hTot v hv
              have hC1 : 1 ≤ degIn G C v := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hcCM).1, hvc⟩⟩
              have hWeq : (W.filter (G.Adj v)).card = degIn G W v := rfl
              omega
            cases hj : CompUtil.findFin (fun j : Fin b => ∀ x ∈ colorClassOn (D.erase v) res.1 j, ¬ G.Adj c x) with
            | some wj =>
              obtain ⟨j, hjSpec⟩ := wj
              dsimp only
              exact ⟨hb3, hchain, hq, st.hDcard, hCcard, st.hMC, st.hID, hv, hw, hcCM, hvwne, hvwno,
                hvc, hvonly, hwc, hwonly,
                ⟨nbrsIn G D w, filter_subset _ _, hwdeg, fun y hy => ((mem_nbrsIn G).mp hy).2⟩,
                hwW, hvW, fun u hu c' hc' h => st.hCWno c' hc' u hu h.symm,
                st.hCind, st.hWind, hg, hjSpec, hot⟩
            | none =>
              dsimp only
              have hjmiss : ∀ j : Fin b, ∃ x ∈ colorClassOn (D.erase v) res.1 j, G.Adj c x := fun j => by
                by_contra hno; push Not at hno
                exact (CompUtil.findFin_eq_none_iff _).mp hj j hno
              have hwDer : w ∈ D.erase v := mem_erase.mpr ⟨hvwne.symm, sdiff_subset hw⟩
              have hcDegEr : degIn G (D.erase v) c ≤ b := by
                have h1 := st.hCdeg c hcCM
                have hvin : v ∈ nbrsIn G D c := (mem_nbrsIn G).mpr ⟨sdiff_subset hv, hvc.symm⟩
                have heq : nbrsIn G (D.erase v) c = (nbrsIn G D c).erase v := by
                  ext x; simp [mem_nbrsIn]; tauto
                unfold degIn at h1 ⊢; rw [heq, card_erase_of_mem hvin]; omega
              have hcUniqW : ∀ x ∈ (colorClassOn (D.erase v) res.1 (res.1 w)).erase w, ¬ G.Adj c x := by
                intro x hx hcx
                obtain ⟨hxw, hxG⟩ := mem_erase.mp hx
                have hsub : (univ : Finset (Fin b)).erase (res.1 w) ⊆
                    (nbrsIn G ((D.erase v) \ colorClassOn (D.erase v) res.1 (res.1 w)) c).image res.1 := by
                  intro j hj'; obtain ⟨hjne, _⟩ := mem_erase.mp hj'
                  obtain ⟨y, hy, hcy⟩ := hjmiss j; obtain ⟨hyDer, hyg⟩ := mem_filter.mp hy
                  have hynot : y ∉ colorClassOn (D.erase v) res.1 (res.1 w) :=
                    fun h => hjne (hyg.symm.trans (mem_filter.mp h).2)
                  exact mem_image.mpr ⟨y, (mem_nbrsIn G).mpr ⟨mem_sdiff.mpr ⟨hyDer, hynot⟩, hcy⟩, hyg⟩
                have h1 : b - 1 ≤ degIn G ((D.erase v) \ colorClassOn (D.erase v) res.1 (res.1 w)) c := by
                  have := (card_le_card hsub).trans card_image_le
                  rw [card_erase_of_mem (mem_univ (res.1 w)), card_univ, Fintype.card_fin] at this; exact this
                have h2 : 2 ≤ degIn G (colorClassOn (D.erase v) res.1 (res.1 w)) c := by
                  have hpair : ({w, x} : Finset (Fin n)) ⊆ nbrsIn G (colorClassOn (D.erase v) res.1 (res.1 w)) c :=
                    insert_subset ((mem_nbrsIn G).mpr ⟨mem_filter.mpr ⟨hwDer, rfl⟩, hwc.symm⟩)
                      (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hxG, hcx⟩))
                  have := card_le_card hpair; rwa [card_pair hxw.symm] at this
                have h3 := degIn_sdiff G (show colorClassOn (D.erase v) res.1 (res.1 w) ⊆ D.erase v from filter_subset _ _) c
                omega
              set g' := Function.update res.1 c (res.1 w)
              set D'' := insert c ((D.erase v).erase w)
              have hcnotD : c ∉ D := Finset.disjoint_right.mp st.hDC (mem_sdiff.mp hcCM).1
              have hg'eq : IsEqualOn G D'' b g' := by
                refine ⟨?_, ?_⟩
                · intro x hx y hy hxy
                  by_cases hxc : x = c
                  · subst x; have hyc : y ≠ c := (G.ne_of_adj hxy).symm
                    have hyEr := (mem_insert.mp hy).resolve_left hyc
                    simp only [g', Function.update_self, Function.update_of_ne hyc]
                    intro e; exact hcUniqW y (mem_erase.mpr ⟨(mem_erase.mp hyEr).1,
                      mem_filter.mpr ⟨(mem_erase.mp hyEr).2, e.symm⟩⟩) hxy
                  · by_cases hyc : y = c
                    · subst y; have hxEr := (mem_insert.mp hx).resolve_left hxc
                      simp only [g', Function.update_of_ne hxc, Function.update_self]
                      intro e; exact hcUniqW x (mem_erase.mpr ⟨(mem_erase.mp hxEr).1,
                        mem_filter.mpr ⟨(mem_erase.mp hxEr).2, e⟩⟩) hxy.symm
                    · simp only [g', Function.update_of_ne hxc, Function.update_of_ne hyc]
                      exact hg.1 x (mem_of_mem_erase ((mem_insert.mp hx).resolve_left hxc))
                        y (mem_of_mem_erase ((mem_insert.mp hy).resolve_left hyc)) hxy
                · have hcard' : ∀ j : Fin b, (colorClassOn D'' g' j).card = q + 1 := fun j => by
                    by_cases hj' : j = res.1 w
                    · subst j
                      have heq : colorClassOn D'' g' (res.1 w) = insert c ((colorClassOn (D.erase v) res.1 (res.1 w)).erase w) := by
                        ext x; simp only [colorClassOn, mem_filter, D'', mem_insert, mem_erase, g']
                        by_cases hxc : x = c; subst x; simp
                        simp [hxc]; tauto
                      have hcnot : c ∉ (colorClassOn (D.erase v) res.1 (res.1 w)).erase w :=
                        fun h => hcnotD (mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase h)).1)
                      have hwmem : w ∈ colorClassOn (D.erase v) res.1 (res.1 w) := mem_filter.mpr ⟨hwDer, rfl⟩
                      rw [heq, card_insert_of_notMem hcnot, card_erase_of_mem hwmem, hbalCard (res.1 w)]
                      omega
                    · have heq : colorClassOn D'' g' j = colorClassOn (D.erase v) res.1 j := by
                        ext x; simp only [colorClassOn, mem_filter, D'', mem_insert, mem_erase, g']
                        by_cases hxc : x = c
                        · subst x; simp [Function.update_self, Ne.symm hj', hcnotD]
                        · by_cases hxw : x = w
                          · subst x; simp [hxc, Ne.symm hj']
                          · simp [hxc, hxw]
                      rw [heq, hbalCard j]
                  intro i j; rw [hcard' i, hcard' j]
              have hWsum : (W.filter (G.Adj v)).card + (W.filter (G.Adj w)).card ≤ 2 * b := by
                have h0 : (W.filter (G.Adj w)).card = 0 := by
                  rw [card_eq_zero]; ext u; simp only [mem_filter, notMem_empty, iff_false]
                  rintro ⟨hu, hwu⟩; exact hwW u hu hwu
                omega
              exact ⟨hchain, hq, st.hDcard, hCcard, st.hMC, st.hID, hv, hw, hcCM, hvwne, hvwno,
                hvc, hvonly, hwc, hwonly, hWsum,
                fun u hu c' hc' h => st.hCWno c' hc' u hu h.symm, st.hCind, st.hWind, hg'eq, hot⟩
          | none =>
            dsimp only; rw [hts] at hfts
            have hfcl := findCliqueDel_spec G (I := I) st.hCdeg
            cases hcl : findCliqueDel G D I C M b with
            | some cT =>
              rcases cT with ⟨c, T⟩
              dsimp only; rw [hcl] at hfcl
              obtain ⟨hcCM, hTsub, hTcard, hTcl, hTsol⟩ := hfcl
              have hcC : c ∈ C := (mem_sdiff.mp hcCM).1
              have hce := chooseDelEdge_spec G st hcCM hTsub hTcard hTcl hTsol
              cases hed : chooseDelEdge G D C W b c T with
              | none =>
                dsimp only; rw [hed] at hce
                obtain ⟨hst', hrecV⟩ := hce
                have hC'card : (C.erase c).card + (⟨T, c, G, G, D, C, ‹_›⟩ :: recs).length = C0.card := by
                  rw [card_erase_of_mem hcC, List.length_cons]
                  have hpos : 1 ≤ C.card := card_pos.mpr ⟨c, hcC⟩; omega
                have hAdjC' : ∀ y ∈ D \ T, ∀ c' ∈ C.erase c, G.Adj y c' ↔ G0.Adj y c' := fun y hy c' hc' =>
                  hAdjC y (sdiff_subset hy) c' (mem_of_mem_erase hc')
                have hDelNoC' : ∀ y ∈ D0 \ (D \ T), ∀ c' ∈ C.erase c, ¬ G0.Adj y c' := fun y hy c' hc' => by
                  obtain ⟨hyD0, hyNotD'⟩ := mem_sdiff.mp hy
                  by_cases hyD : y ∈ D
                  · have hyT : y ∈ T := by by_contra h; exact hyNotD' (mem_sdiff.mpr ⟨hyD, h⟩)
                    exact fun h => (hTsol y hyT).2 c' hc' ((hAdjC y hyD c' (mem_of_mem_erase hc')).mpr h)
                  · exact hDelNoC y (mem_sdiff.mpr ⟨hyD0, hyD⟩) c' (mem_of_mem_erase hc')
                exact ih G (D \ T) (C.erase c) (⟨T, c, G, G, D, C, ‹_›⟩ :: recs) hst'
                  ⟨hrecV, rfl, rfl, rfl, hchain⟩ (by simp; omega) hC'card
                  (Subset.trans sdiff_subset hDsub) (Subset.trans (erase_subset c C) hCsub)
                  hAdjC' hDelNoC'
              | some uv =>
                rcases uv with ⟨u, v⟩
                dsimp only; rw [hed] at hce
                let := instDecidableRelAddEdge G u v
                obtain ⟨hst', hrecV⟩ := hce
                have hC'card : (C.erase c).card + (⟨T, c, G, addEdge G u v, D, C, ‹_›⟩ :: recs).length = C0.card := by
                  rw [card_erase_of_mem hcC, List.length_cons]
                  have hpos : 1 ≤ C.card := card_pos.mpr ⟨c, hcC⟩; omega
                have hAdjC' : ∀ y ∈ D \ T, ∀ c' ∈ C.erase c, (addEdge G u v).Adj y c' ↔ G0.Adj y c' := fun y hy c' hc' =>
                  (hrecV.2.2.2.2.2.2.2.2.2.2.2.1 y (mem_union_left _ (mem_union_left _ hy)) c' hc').trans
                    (hAdjC y (sdiff_subset hy) c' (mem_of_mem_erase hc'))
                have hDelNoC' : ∀ y ∈ D0 \ (D \ T), ∀ c' ∈ C.erase c, ¬ G0.Adj y c' := fun y hy c' hc' => by
                  obtain ⟨hyD0, hyNotD'⟩ := mem_sdiff.mp hy
                  by_cases hyD : y ∈ D
                  · have hyT : y ∈ T := by by_contra h; exact hyNotD' (mem_sdiff.mpr ⟨hyD, h⟩)
                    exact fun h => (hTsol y hyT).2 c' hc' ((hAdjC y hyD c' (mem_of_mem_erase hc')).mpr h)
                  · exact hDelNoC y (mem_sdiff.mpr ⟨hyD0, hyD⟩) c' (mem_of_mem_erase hc')
                exact ih (addEdge G u v) (D \ T) (C.erase c) (⟨T, c, G, addEdge G u v, D, C, ‹_›⟩ :: recs) hst'
                  ⟨hrecV, rfl, rfl, rfl, hchain⟩ (by simp; omega) hC'card
                  (Subset.trans sdiff_subset hDsub) (Subset.trans (erase_subset c C) hCsub)
                  hAdjC' hDelNoC'
            | none =>
              dsimp only; rw [hcl] at hfcl
              cases hfl : findLast G D I C M b with
              | some c =>
                dsimp only
                obtain ⟨hcCM, hSolGe⟩ := CompUtil.findFinset_some hfl
                set Solos := solosAt G D I C c
                have hcC : c ∈ C := (mem_sdiff.mp hcCM).1
                have hcNotD : c ∉ D := Finset.disjoint_right.mp st.hDC hcC
                by_cases hb2 : b = 2
                · rw [dite_eq_left hb2]
                  subst hb2
                  have hSolInd : IsIndep G Solos := fun v hv w hw hvw => by
                    have hne : v ≠ w := G.ne_of_adj hvw
                    refine hfcl ⟨c, hcCM, {v, w},
                      insert_subset (mem_filter.mp hv).1 (singleton_subset_iff.mpr (mem_filter.mp hw).1),
                      card_pair hne, ?_, fun z hz => ?_⟩
                    · intro x hx y hy hxy
                      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
                      · exact (hxy rfl).elim
                      · rw [mem_singleton.mp hy']; exact hvw
                      · rw [mem_singleton.mp hx']; exact hvw.symm
                      · rw [mem_singleton.mp hx', mem_singleton.mp hy'] at hxy; exact (hxy rfl).elim
                    · rcases mem_insert.mp hz with rfl | hz'
                      · exact (mem_filter.mp hv).2
                      · rw [mem_singleton.mp hz']; exact (mem_filter.mp hw).2
                  have hSolSub : Solos ⊆ nbrsIn G D c := fun y hy =>
                    (mem_nbrsIn G).mpr ⟨sdiff_subset (mem_filter.mp hy).1, (mem_filter.mp hy).2.1.symm⟩
                  have hSolLe3 : Solos.card ≤ 3 := (card_le_card hSolSub).trans (st.hCdeg c hcCM)
                  have hSolCard : Solos.card = 2 ∨ Solos.card = 3 := by omega
                  have hTwoCase : Solos.card = 2 → ∀ z ∈ nbrsIn G D c, z ∉ Solos → degIn G D z ≤ 1 := by
                    intro _ z hz hzNot
                    obtain ⟨hzD, hcz⟩ := (mem_nbrsIn G).mp hz
                    have hzNotI : z ∉ I := fun hzI => by
                      have : c ∈ nbrsIn G C z := (mem_nbrsIn G).mpr ⟨hcC, hcz.symm⟩
                      rw [(st.hIiso z hzI).2] at this; simp at this
                    have hCge2 : 2 ≤ degIn G C z := by
                      have : ∃ c' ∈ C.erase c, G.Adj z c' := by
                        by_contra hno; push Not at hno
                        exact hzNot (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzD, hzNotI⟩, hcz.symm, hno⟩)
                      obtain ⟨c', hc', hzc'⟩ := this
                      have hsub : ({c, c'} : Finset (Fin n)) ⊆ nbrsIn G C z :=
                        insert_subset ((mem_nbrsIn G).mpr ⟨hcC, hcz.symm⟩)
                          (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hzc'⟩))
                      have := card_le_card hsub; rwa [card_pair (mem_erase.mp hc').1.symm] at this
                    have ht := st.hTot z (mem_sdiff.mpr ⟨hzD, hzNotI⟩); omega
                  cases hfp2 : findPairB2 G D c (q + 1) Solos with
                  | some vwP =>
                    rcases vwP with ⟨v, w, P⟩
                    dsimp only
                    unfold findPairB2 at hfp2
                    obtain ⟨v', hv'Mem, hv'Res⟩ := List.exists_of_findSome?_eq_some hfp2
                    have hv'Sol : v' ∈ Solos := (Finset.mem_sort (· ≤ ·)).mp hv'Mem
                    obtain ⟨w', hw'Mem, hw'Res⟩ := List.exists_of_findSome?_eq_some hv'Res
                    have hw'Sol : w' ∈ Solos := (Finset.mem_sort (· ≤ ·)).mp hw'Mem
                    split_ifs at hw'Res with hvwne
                    have hor := orientTwoColor_spec G (insert c ((D.erase v').erase w')) (q + 1)
                    cases ho : orientTwoColor G (insert c ((D.erase v').erase w')) (q + 1) with
                    | none => rw [ho] at hw'Res; cases hw'Res
                    | some P' =>
                      rw [ho] at hw'Res hor
                      simp only [Option.some.injEq, Prod.mk.injEq] at hw'Res
                      obtain ⟨rfl, rfl, rfl⟩ := hw'Res
                      obtain ⟨hPsub, hPcard, hPi, hQi⟩ := hor
                      set D'' := insert c ((D.erase v').erase w')
                      let g' : Fin n → Fin 2 := fun x => if x ∈ P' then (0 : Fin 2) else (1 : Fin 2)
                      have hD''card : D''.card = 2 * (q + 1) := by
                        have hvD : v' ∈ D := sdiff_subset (mem_filter.mp hv'Sol).1
                        have hwD : w' ∈ D := sdiff_subset (mem_filter.mp hw'Sol).1
                        rw [card_insert_of_notMem (fun h => hcNotD (mem_of_mem_erase (mem_of_mem_erase h))),
                          card_erase_of_mem (mem_erase.mpr ⟨hvwne.symm, hwD⟩), card_erase_of_mem hvD, st.hDcard]
                        omega
                      have hg'eq : IsEqualOn G D'' 2 g' := by
                        refine ⟨?_, ?_⟩
                        · intro x hx y hy hxy
                          by_cases hxP : x ∈ P' <;> by_cases hyP : y ∈ P'
                          · exact (hPi x hxP y hyP hxy).elim
                          · simp [g', hxP, hyP]
                          · simp [g', hxP, hyP]
                          · exact (hQi x (mem_sdiff.mpr ⟨hx, hxP⟩) y (mem_sdiff.mpr ⟨hy, hyP⟩) hxy).elim
                        · have hc0 : colorClassOn D'' g' 0 = P' := by
                            ext x; simp only [colorClassOn, mem_filter, g']
                            by_cases hxP : x ∈ P'
                            · simp [hxP, hPsub hxP]
                            · simp [hxP]
                          have hc1 : colorClassOn D'' g' 1 = D'' \ P' := by
                            ext x; simp only [colorClassOn, mem_filter, mem_sdiff, g']
                            by_cases hxP : x ∈ P' <;> simp [hxP]
                          have hcard : ∀ i : Fin 2, (colorClassOn D'' g' i).card = q + 1 := fun i => by
                            fin_cases i
                            · change (colorClassOn D'' g' 0).card = q + 1; rw [hc0, hPcard]
                            · change (colorClassOn D'' g' 1).card = q + 1
                              rw [hc1, card_sdiff_of_subset hPsub, hD''card, hPcard]; omega
                          intro i j; rw [hcard i, hcard j]
                      have hWsum : (W.filter (G.Adj v')).card + (W.filter (G.Adj w')).card ≤ 2 * 2 := by
                        have htv := st.hTot v' (mem_filter.mp hv'Sol).1
                        have htw := st.hTot w' (mem_filter.mp hw'Sol).1
                        have hCv : 1 ≤ degIn G C v' := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨hcC, (mem_filter.mp hv'Sol).2.1⟩⟩
                        have hCw : 1 ≤ degIn G C w' := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨hcC, (mem_filter.mp hw'Sol).2.1⟩⟩
                        have hWv : (W.filter (G.Adj v')).card = degIn G W v' := rfl
                        have hWw : (W.filter (G.Adj w')).card = degIn G W w' := rfl
                        omega
                      exact ⟨hchain, hq, st.hDcard, hCcard, st.hMC, st.hID,
                        (mem_filter.mp hv'Sol).1, (mem_filter.mp hw'Sol).1, hcCM, hvwne,
                        hSolInd v' hv'Sol w' hw'Sol,
                        (mem_filter.mp hv'Sol).2.1, (mem_filter.mp hv'Sol).2.2,
                        (mem_filter.mp hw'Sol).2.1, (mem_filter.mp hw'Sol).2.2,
                        hWsum, fun u hu c' hc' h => st.hCWno c' hc' u hu h.symm,
                        st.hCind, st.hWind, hg'eq, oracleTreeOk_none 2 D0.card q0⟩
                  | none =>
                    exfalso
                    obtain ⟨v, hvSol, w, hwSol, hvwne, P, hPsub, hPcard, hPi, hQi⟩ :=
                      KKMS.lem_solos G st.hDcard (st.hStruct.1 rfl) st.hDdeg hcNotD
                        (st.hCdeg c hcCM) hSolSub hSolInd hSolCard hTwoCase
                    unfold findPairB2 at hfp2
                    have h1 := List.findSome?_eq_none_iff.mp hfp2 v ((Finset.mem_sort (· ≤ ·)).mpr hvSol)
                    have h2 := List.findSome?_eq_none_iff.mp h1 w ((Finset.mem_sort (· ≤ ·)).mpr hwSol)
                    rw [ite_eq_left hvwne] at h2
                    have hor := orientTwoColor_spec G (insert c ((D.erase v).erase w)) (q + 1)
                    cases ho : orientTwoColor G (insert c ((D.erase v).erase w)) (q + 1) with
                    | some _ => simp [ho] at h2
                    | none => rw [ho] at hor; exact hor ⟨P, hPsub, hPcard, hPi, hQi⟩
                · rw [dite_eq_right hb2]
                  have hb3 : 3 ≤ b := by have := st.hb; omega
                  cases hnp : findNonadjPair G Solos with
                  | none =>
                    exfalso
                    have hclAll : ∀ v ∈ Solos, ∀ w ∈ Solos, v ≠ w → G.Adj v w := by
                      intro v hv w hw hne
                      by_contra hna
                      unfold findNonadjPair at hnp
                      have h1 := List.findSome?_eq_none_iff.mp hnp v ((Finset.mem_sort (· ≤ ·)).mpr hv)
                      have h2 := List.findSome?_eq_none_iff.mp h1 w ((Finset.mem_sort (· ≤ ·)).mpr hw)
                      simp [hne, hna] at h2
                    obtain ⟨T, hTsubS, hTc⟩ := exists_subset_card_eq hSolGe
                    exact hfcl ⟨c, hcCM, T, Subset.trans hTsubS (filter_subset _ _), hTc,
                      fun x hx y hy hxy => hclAll x (hTsubS hx) y (hTsubS hy) hxy,
                      fun x hx => (mem_filter.mp (hTsubS hx)).2⟩
                  | some vw =>
                    rcases vw with ⟨v, w⟩
                    dsimp only
                    unfold findNonadjPair at hnp
                    obtain ⟨v', hv'Mem, hv'Res⟩ := List.exists_of_findSome?_eq_some hnp
                    have hvSol : v' ∈ Solos := (Finset.mem_sort (· ≤ ·)).mp hv'Mem
                    obtain ⟨w', hw'Mem, hw'Res⟩ := List.exists_of_findSome?_eq_some hv'Res
                    have hwSol : w' ∈ Solos := (Finset.mem_sort (· ≤ ·)).mp hw'Mem
                    split_ifs at hw'Res with hvwcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hw'Res
                    obtain ⟨rfl, rfl⟩ := hw'Res
                    obtain ⟨hvwne, hvwno⟩ := hvwcond
                    have hvD : v' ∈ D := sdiff_subset (mem_filter.mp hvSol).1
                    have hwD : w' ∈ D := sdiff_subset (mem_filter.mp hwSol).1
                    set Dstar := insert c ((D.erase v').erase w')
                    have hDstarCard : Dstar.card = b * (q + 1) := by
                      have hbq : 3 ≤ b * (q + 1) := by
                        calc 3 ≤ b * 1 := by omega
                          _ ≤ b * (q + 1) := Nat.mul_le_mul_left b (by omega)
                      rw [card_insert_of_notMem (fun h => hcNotD (mem_of_mem_erase (mem_of_mem_erase h))),
                        card_erase_of_mem (mem_erase.mpr ⟨hvwne.symm, hwD⟩), card_erase_of_mem hvD, st.hDcard]
                      omega
                    have hcDegStar : degIn G Dstar c ≤ b - 1 := by
                      have hsub : nbrsIn G Dstar c = ((nbrsIn G D c).erase v').erase w' := by
                        ext x; simp only [mem_nbrsIn, Dstar, mem_insert, mem_erase]
                        constructor
                        · rintro ⟨rfl | ⟨hxw, hxv, hxD⟩, hcx⟩
                          · exact (G.loopless.irrefl _ hcx).elim
                          · exact ⟨hxw, hxv, hxD, hcx⟩
                        · rintro ⟨hxw, hxv, hxD, hcx⟩; exact ⟨Or.inr ⟨hxw, hxv, hxD⟩, hcx⟩
                      unfold degIn; rw [hsub, card_erase_of_mem (mem_erase.mpr ⟨hvwne.symm, (mem_nbrsIn G).mpr ⟨hwD, (mem_filter.mp hwSol).2.1.symm⟩⟩),
                        card_erase_of_mem ((mem_nbrsIn G).mpr ⟨hvD, (mem_filter.mp hvSol).2.1.symm⟩)]
                      have := st.hCdeg c hcCM; unfold degIn at this; omega
                    have hDstarDeg : ∀ x ∈ Dstar, degIn G Dstar x ≤ b := by
                      intro x hx
                      rcases mem_insert.mp hx with rfl | hxEr
                      · omega
                      · have hxD : x ∈ D := mem_of_mem_erase (mem_of_mem_erase hxEr)
                        by_cases hxc : G.Adj x c
                        · by_cases hxDegB : degIn G D x = b
                          · have hxNotI : x ∉ I := fun hxI => by
                              have : c ∈ nbrsIn G C x := (mem_nbrsIn G).mpr ⟨hcC, hxc⟩
                              rw [(st.hIiso x hxI).2] at this; simp at this
                            have hxOnly : ∀ c' ∈ C.erase c, ¬ G.Adj x c' := fun c' hc' hxc' => by
                              have ht := st.hTot x (mem_sdiff.mpr ⟨hxD, hxNotI⟩)
                              have h2 : 2 ≤ degIn G C x := by
                                have hsub : ({c, c'} : Finset (Fin n)) ⊆ nbrsIn G C x :=
                                  insert_subset ((mem_nbrsIn G).mpr ⟨hcC, hxc⟩)
                                    (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', hxc'⟩))
                                have := card_le_card hsub; rwa [card_pair (mem_erase.mp hc').1.symm] at this
                              omega
                            have hxvAdj : G.Adj x v' := by
                              by_contra hno
                              exact hfts ⟨hb3, c, hcCM, v', (mem_filter.mp hvSol).1, x,
                                mem_sdiff.mpr ⟨hxD, hxNotI⟩, (mem_erase.mp (mem_erase.mp hxEr).2).1.symm,
                                fun h => hno h.symm, (mem_filter.mp hvSol).2.1, (mem_filter.mp hvSol).2.2,
                                hxc, hxOnly, hxDegB⟩
                            have hsub : nbrsIn G Dstar x ⊆ insert c ((nbrsIn G D x).erase v') := by
                              intro y hy; obtain ⟨hyS, hxy⟩ := (mem_nbrsIn G).mp hy
                              rcases mem_insert.mp hyS with hyc | hyEr
                              · subst y; exact mem_insert_self c _
                              · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hyEr).2).1,
                                  (mem_nbrsIn G).mpr ⟨mem_of_mem_erase (mem_of_mem_erase hyEr), hxy⟩⟩)
                            have hcnot : c ∉ (nbrsIn G D x).erase v' := fun h => hcNotD ((mem_nbrsIn G).mp (mem_of_mem_erase h)).1
                            have hvin : v' ∈ nbrsIn G D x := (mem_nbrsIn G).mpr ⟨hvD, hxvAdj⟩
                            have hle := card_le_card hsub
                            rw [card_insert_of_notMem hcnot, card_erase_of_mem hvin] at hle
                            unfold degIn at hxDegB ⊢; omega
                          · have hsub : nbrsIn G Dstar x ⊆ insert c (nbrsIn G D x) := by
                              intro y hy; obtain ⟨hyS, hxy⟩ := (mem_nbrsIn G).mp hy
                              rcases mem_insert.mp hyS with hyc | hyEr
                              · subst y; exact mem_insert_self c _
                              · exact mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase (mem_of_mem_erase hyEr), hxy⟩)
                            have hle := (card_le_card hsub).trans (card_insert_le _ _)
                            have := st.hDdeg x hxD; unfold degIn at this hxDegB ⊢; omega
                        · have hsub : nbrsIn G Dstar x ⊆ nbrsIn G D x := by
                            intro y hy; obtain ⟨hyS, hxy⟩ := (mem_nbrsIn G).mp hy
                            rcases mem_insert.mp hyS with hyc | hyEr
                            · subst y; exact (hxc hxy).elim
                            · exact (mem_nbrsIn G).mpr ⟨mem_of_mem_erase (mem_of_mem_erase hyEr), hxy⟩
                          exact (card_le_card hsub).trans (st.hDdeg x hxD)
                    have hDstarClean : IsClean G Dstar b := by
                      have hCleanD := st.hStruct.2 hb3
                      have hNoSp : ∀ Q, IsSpecialComp G Dstar Q b → False := fun Q hQ => by
                        by_cases hcQ : c ∈ Q
                        · have := (specialComp_props G (by omega) hDstarDeg hQ).2.2.1 c hcQ; omega
                        · have hQsubD : Q ⊆ D := fun z hz => by
                            have hzS := hQ.elim (fun h => h.1) (fun h => h.1) hz
                            exact mem_of_mem_erase (mem_of_mem_erase ((mem_insert.mp hzS).resolve_left (fun e => hcQ (e ▸ hz))))
                          rcases hQ with ⟨_, h1, h2⟩ | ⟨_, X, Y, h1, h2, h3, h4, h5, h6, h7⟩
                          · exact hCleanD.1 Q ⟨hQsubD, h1, h2⟩
                          · exact hCleanD.2 Q ⟨hQsubD, X, Y, h1, h2, h3, h4, h5, h6, h7⟩
                      exact ⟨fun Q hQ => hNoSp Q (Or.inl hQ), fun Q hQ => hNoSp Q (Or.inr hQ)⟩
                    have hg' := (oracle hb3).spec G Dstar (q + 1) hDstarCard hDstarDeg hDstarClean.1 (fun _ => hDstarClean.2)
                    have hotStar : OracleTreeOk b D0.card q0 (some ((oracle hb3).solve G Dstar (q + 1)).2) := by
                      intro N s' c' hN hs' hc' hD0N hq0s' tr htr
                      injection htr with hEq; subst hEq
                      have hDstLe : Dstar.card ≤ N := by
                        have h1 : D.card ≤ D0.card := card_le_card hDsub
                        have h2 := st.hDcard
                        omega
                      exact ⟨hb3,
                        (oracle hb3).valid N c' hN hc' G Dstar (q + 1) hDstLe hDstarCard hDstarDeg hDstarClean.1 (fun _ => hDstarClean.2),
                        fun hbN => (oracle hb3).connValid N s' c' hN hs' hc' hbN G Dstar (q + 1) hDstLe (by omega) hDstarCard hDstarDeg hDstarClean.1 (fun _ => hDstarClean.2)⟩
                    have hWsum : (W.filter (G.Adj v')).card + (W.filter (G.Adj w')).card ≤ 2 * b := by
                      have htv := st.hTot v' (mem_filter.mp hvSol).1
                      have htw := st.hTot w' (mem_filter.mp hwSol).1
                      have hCv : 1 ≤ degIn G C v' := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨hcC, (mem_filter.mp hvSol).2.1⟩⟩
                      have hCw : 1 ≤ degIn G C w' := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨hcC, (mem_filter.mp hwSol).2.1⟩⟩
                      have hWv : (W.filter (G.Adj v')).card = degIn G W v' := rfl
                      have hWw : (W.filter (G.Adj w')).card = degIn G W w' := rfl
                      omega
                    exact ⟨hchain, hq, st.hDcard, hCcard, st.hMC, st.hID,
                      (mem_filter.mp hvSol).1, (mem_filter.mp hwSol).1, hcCM, hvwne, hvwno,
                      (mem_filter.mp hvSol).2.1, (mem_filter.mp hvSol).2.2,
                      (mem_filter.mp hwSol).2.1, (mem_filter.mp hwSol).2.2,
                      hWsum, fun u hu c' hc' h => st.hCWno c' hc' u hu h.symm,
                      st.hCind, st.hWind, hg', hotStar⟩
              | none =>
                dsimp only
                have hsolLe : ∀ c' ∈ C \ M, ((D \ I).filter fun y => G.Adj y c' ∧ ∀ c'' ∈ C.erase c', ¬ G.Adj y c'').card ≤ b - 1 := by
                  intro c' hc'
                  have hnot := CompUtil.findFinset_none hfl c' hc'
                  change ¬ b ≤ (solosAt G D I C c').card at hnot
                  unfold solosAt at hnot; omega
                have hcert := certificate_of_exhausted G0 G st0.hDcard st hq hCcard hDsub hAdjC hfm hfms hsolLe
                exact ⟨hchain, hq, st.hDcard, hCcard, st.hMC, st.hID, hDsub, hCsub, hAdjC, hDelNoC,
                  hfm, hfms, hsolLe,
                  fun c' hc' => by simpa [degIn, nbrsIn] using st.hCdeg c' hc',
                  fun y hy => by simpa [degIn, nbrsIn] using st.hDdeg y hy,
                  fun y hy => by simpa [degIn, nbrsIn] using st.hTot y hy,
                  st.hStruct.1, st.hStruct.2, hcert⟩
  exact hgen q0 G0 D0 C0 [] st0 ⟨rfl, rfl, rfl⟩ (by simp) (by simp) Subset.rfl Subset.rfl
    (fun _ _ _ _ => Iff.rfl) (fun y hy => by simp at hy)

/-- Legacy wrapper for `runLocalEngine_exists` derived directly from `runLocalEngine_fn_spec`. -/
theorem runLocalEngine_exists (G0 : SimpleGraph (Fin n)) [DecidableRel G0.Adj]
    {D0 C0 M W I : Finset (Fin n)} {q0 : ℕ}
    (st0 : LocalState G0 D0 C0 M W I b q0) (oracle : 3 ≤ b → DivOracle n b) :
    LocalOutcome G0 D0 C0 M W I b q0 := by
  have h := runLocalEngine_fn_spec G0 st0 oracle
  cases hout : runLocalEngine_fn G0 D0 C0 M W I b q0 st0.hb oracle with
  | miss Gcur decCur Dcur Ccur q recs v g ot =>
    rw [hout] at h
    let : DecidableRel Gcur.Adj := decCur
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ := h
    exact LocalOutcome.miss Gcur Dcur Ccur q recs v g 1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 le_rfl
  | markSolo Gcur decCur Dcur Ccur q recs v m g ot =>
    rw [hout] at h
    let : DecidableRel Gcur.Adj := decCur
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ := h
    exact LocalOutcome.markSolo Gcur Dcur Ccur q recs v m g 1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 le_rfl
  | twoSoloSame Gcur decCur Dcur Ccur q recs v w c g j ot =>
    rw [hout] at h
    let : DecidableRel Gcur.Adj := decCur
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, _⟩ := h
    exact LocalOutcome.twoSoloSame Gcur Dcur Ccur q recs v w c g j 1 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 le_rfl
  | twoSoloReplace Gcur decCur Dcur Ccur q recs v w c g' ot =>
    rw [hout] at h
    let : DecidableRel Gcur.Adj := decCur
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, _⟩ := h
    exact LocalOutcome.twoSoloReplace Gcur Dcur Ccur q recs v w c g' 1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 le_rfl
  | exhausted Gcur decCur Dcur Ccur q recs =>
    rw [hout] at h
    let : DecidableRel Gcur.Adj := decCur
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := h
    exact LocalOutcome.exhausted Gcur Dcur Ccur q recs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19

end KKMS.FixedLocalEngine
