module

public import KKMS.CompactPadding

@[expose] public section

/-! A representation of the induced rows with a single shared set of
padding labels. The index for the root supplies the adjacency decisions
taken by strictNode, including its recursive calls. -/

namespace KKMS.Compact

open SimpleGraph Finset

variable {n N : ℕ}

/-- One row per original vertex. No entry of the vector is a padding row. -/
structure Index (n N : ℕ) where
  original : Vector (Finset (Fin n)) n
  shared : Finset (Fin N)

def Index.get (D : Index n N) (x : Fin n) : Finset (Fin n) :=
  D.original[x.val]'x.isLt

def Index.row (D : Index n N) (h : n ≤ N) (x : Fin N) : Finset (Fin N) :=
  if hx : x.val < n then (D.get ⟨x.val, hx⟩).image (liftVertex h)
  else D.shared.erase x

def Index.slots (D : Index n N) : ℕ :=
  (∑ x : Fin n, (D.get x).card) + D.shared.card

lemma shared_capacity (h : n ≤ N) (V : Finset (Fin N)) :
    (padding n V).card ≤ N - n := by
  let L := (univ : Finset (Fin n)).image (liftVertex h)
  have hi : Function.Injective (liftVertex h) :=
    fun _ _ e => Fin.ext (by simpa [liftVertex] using congrArg Fin.val e)
  have hl : L.card = n := by
    unfold L
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  have hd : Disjoint L (padding n V) := by
    apply Finset.disjoint_left.mpr
    intro y hy hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hp).2 x.isLt
  have hc : (L ∪ padding n V).card ≤ N := by simpa using card_le_univ (L ∪ padding n V)
  rw [card_union_of_disjoint hd, hl] at hc
  omega

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def build (h : n ≤ N) (V : Finset (Fin N)) : Index n N :=
  ⟨Vector.ofFn (originalRow G h V), padding n V⟩

lemma read_original (h : n ≤ N) (V : Finset (Fin N)) (x : Fin n) :
    (build G h V).get x = originalRow G h V x := by
  simp [build, Index.get]

theorem read_row (h : n ≤ N) (V : Finset (Fin N)) (x : Fin N) :
    (build G h V).row h x = nbrsIn (paddedGraph G) V x := by
  unfold Index.row
  by_cases hx : x.val < n
  · rw [dite_eq_left hx, read_original]
    exact originalRow_spec G h V ⟨x.val, hx⟩
  rw [dite_eq_right hx]
  exact (padding_row G V hx).symm

lemma index_slots (h : n ≤ N) (V : Finset (Fin N)) :
    (build G h V).slots ≤ 2 * G.edgeFinset.card + (N - n) := by
  rw [Index.slots, ← rowVolume_eq]
  simp only [read_original]
  exact Nat.add_le_add (originalRow_total G h V) (shared_capacity h V)

/-- The computational inputs are the compact index and the two labels.
The graph equality proof disappears when computing a decision. -/
@[instance_reducible] def decideFrom (h : n ≤ N) (D : Index n N)
    (he : ∀ x, D.row h x = nbrsIn (paddedGraph G) univ x) :
    DecidableRel (paddedGraph (N := N) G).Adj := fun x y =>
  if hm : y ∈ D.row h x then
    isTrue (by rw [he x] at hm; exact ((mem_nbrsIn _).mp hm).2)
  else isFalse (fun e => hm (by rw [he x]; exact (mem_nbrsIn _).mpr ⟨mem_univ _, e⟩))

@[instance_reducible] def rootOracle (h : n ≤ N) : DecidableRel (paddedGraph (N := N) G).Adj :=
  decideFrom G h (build G h univ) (read_row G h univ)

/-- Use this index throughout the descent, including on pendant deletions
and the two sides of full cuts. -/
def rootNode (h : n ≤ N) (k s : ℕ) : List (Finset (Fin N)) × NodeCost :=
  @strictNode N (paddedGraph G) (rootOracle G h) univ k s N

theorem rootNode_eq (h : n ≤ N) (k s : ℕ) :
    rootNode G h k s = strictNode (paddedGraph (N := N) G) univ k s N := by
  have he : rootOracle G h = instDecidableRelPaddedGraph (N := N) G :=
    Subsingleton.elim _ _
  rw [rootNode, he]

end KKMS.Compact
