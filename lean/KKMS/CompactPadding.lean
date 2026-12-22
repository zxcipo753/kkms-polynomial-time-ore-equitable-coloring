module

public import KKMS.StrictAlgorithm
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace KKMS

open SimpleGraph Finset

theorem rowVolume_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    rowVolume G = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

theorem rowVolume_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    rowVolume G ≤ n ^ 2 := by
  calc rowVolume G ≤ ∑ _x : Fin n, n := by
         apply Finset.sum_le_sum
         intro x _
         rw [← degIn_univ, degIn, nbrsIn]
         exact (Finset.card_filter_le univ (fun y => G.Adj x y)).trans (by simp)
       _ = n ^ 2 := by simp [sq]

namespace Compact

variable {n N : ℕ}

/-- Only one list of active padding labels per node. -/
def padding (n : ℕ) (V : Finset (Fin N)) : Finset (Fin N) :=
  V.filter (fun x => ¬ x.val < n)

/-- The list is traversed in order. An owner is skipped, without storing its row. -/
def scan (live : List (Fin N)) (x : Fin N) : List (Fin N) :=
  live.filter (fun y => decide (y ≠ x))

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma padding_row (V : Finset (Fin N)) {x : Fin N} (hx : ¬ x.val < n) :
    nbrsIn (paddedGraph G) V x = (padding n V).erase x := by
  ext y
  rw [mem_nbrsIn, mem_erase, padding, mem_filter]
  constructor
  · rintro ⟨hy, h⟩
    have hn : ¬ y.val < n := fun hlt => paddedGraph_adj_ge_lt G hx hlt h
    exact ⟨((paddedGraph_adj_ge_ge G hx hn).mp h).symm, hy, hn⟩
  · rintro ⟨hne, hy, hn⟩
    exact ⟨hy, (paddedGraph_adj_ge_ge G hx hn).mpr hne.symm⟩

lemma scan_spec (V : Finset (Fin N)) {x : Fin N} (hx : ¬ x.val < n) (y : Fin N) :
    y ∈ scan ((padding n V).sort (· ≤ ·)) x ↔ y ∈ nbrsIn (paddedGraph G) V x := by
  rw [padding_row G V hx]
  simp [scan, and_comm]

lemma padding_degree {V : Finset (Fin N)} {x : Fin N} (hx : x ∈ padding n V) :
    degIn (paddedGraph G) V x = (padding n V).card - 1 := by
  rw [degIn, padding_row G V (mem_filter.mp hx).2, card_erase_of_mem hx]

/-- Section 5 uses the *local* palette, which can be much smaller than the root one. -/
theorem padding_le {V : Finset (Fin N)} {k : ℕ} (hk : 1 ≤ k)
    (h : HasStrictOreOn (paddedGraph G) V k) : (padding n V).card ≤ k := by
  by_contra hbad
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (padding n V).card)
  have ax := mem_filter.mp hx
  have ay := mem_filter.mp hy
  have e := h x ax.1 y ay.1 ((paddedGraph_adj_ge_ge G ax.2 ay.2).mpr hne)
  rw [padding_degree G hx, padding_degree G hy] at e
  omega

/-- Hence neither endpoint of an incidence at a degree-k center is padding. -/
theorem incidence_original {V : Finset (Fin N)} {k : ℕ} (hk : 1 ≤ k)
    (h : HasStrictOreOn (paddedGraph G) V k) {x y : Fin N} (hx : x ∈ V)
    (hd : degIn (paddedGraph G) V x = k)
    (e : (paddedGraph G).Adj x y) : x.val < n ∧ y.val < n := by
  have lt : x.val < n := by
    by_contra hge
    have hp : x ∈ padding n V := mem_filter.mpr ⟨hx, hge⟩
    rw [padding_degree G hp] at hd
    have := padding_le G hk h
    omega
  exact ⟨lt, by by_contra hn; exact paddedGraph_adj_lt_ge G lt hn e⟩

def liftVertex (h : n ≤ N) (x : Fin n) : Fin N := ⟨x.val, x.isLt.trans_le h⟩

/-- Filter original rows once. There is no loop over pairs of padding labels. -/
def originalRow (h : n ≤ N) (V : Finset (Fin N)) (x : Fin n) : Finset (Fin n) :=
  (G.neighborFinset x).filter (fun y => liftVertex h y ∈ V)

lemma originalRow_spec (h : n ≤ N) (V : Finset (Fin N)) (x : Fin n) :
    (originalRow G h V x).image (liftVertex h) =
      nbrsIn (paddedGraph G) V (liftVertex h x) := by
  ext y
  rw [mem_image, mem_nbrsIn]
  have hx : (liftVertex h x).val < n := x.isLt
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hz', hV⟩ := mem_filter.mp hz
    have hlt : (liftVertex h z).val < n := z.isLt
    exact ⟨hV, (paddedGraph_adj_lt_lt G hx hlt).mpr ((G.mem_neighborFinset x z).mp hz')⟩
  · rintro ⟨hy, e⟩
    have hlt : y.val < n := by
      by_contra hge
      exact paddedGraph_adj_lt_ge G hx hge e
    exact ⟨⟨y.val, hlt⟩, mem_filter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((paddedGraph_adj_lt_lt G hx hlt).mp e), hy⟩, rfl⟩

lemma originalRow_total (h : n ≤ N) (V : Finset (Fin N)) :
    (∑ x : Fin n, (originalRow G h V x).card) ≤ rowVolume G := by
  apply Finset.sum_le_sum
  intro x _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- Pending siblings, peeled cliques and the active node use distinct labels.
A split, a peel and a single-child reduction all replace the top by at most two
disjoint subsets. Empty pieces can be dropped by the pop rule. -/
inductive Frontier (N : ℕ) : List (Finset (Fin N)) → Prop
  | start : Frontier N [univ]
  | pop {U L} : Frontier N (U :: L) → Frontier N L
  | push {U L A B} : Frontier N (U :: L) → A ⊆ U → B ⊆ U → Disjoint A B →
      Frontier N (A :: B :: L)

lemma frontier_disjoint {L : List (Finset (Fin N))} (h : Frontier N L) :
    L.Pairwise Disjoint := by
  induction h with
  | start => simp
  | pop _ ih => exact (List.pairwise_cons.mp ih).2
  | push _ ha hb hd ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp ih
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
      ⟨fun Q hQ => Disjoint.mono_left hb (hf Q hQ), ht⟩⟩
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact hd
    · exact Disjoint.mono_left ha (hf Q hQ)

theorem frontier_slots {L : List (Finset (Fin N))} (h : Frontier N L) :
    (L.map Finset.card).sum ≤ N := by
  induction h with
  | start => simp
  | pop _ ih =>
    simp only [List.map_cons, List.sum_cons] at ih
    omega
  | @push U L A B _ ha hb hd ih =>
    have hle := card_le_card (show A ∪ B ⊆ U from Finset.union_subset ha hb)
    rw [card_union_of_disjoint hd] at hle
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

end Compact

end KKMS
