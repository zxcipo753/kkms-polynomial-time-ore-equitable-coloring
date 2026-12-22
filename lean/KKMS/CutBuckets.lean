module

public import KKMS.IntervalStack

@[expose] public section

/-! Singleton candidates for both cut tests. A row has a fixed key
until the vertex changes side or one of its neighbors moves. The offset
depending on the size of the side is applied only at inspection. -/

namespace KKMS.CutBuckets

open Finset SimpleGraph

variable {N k : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  {V A B : Finset (Fin N)}

abbrev Table (N : ℕ) := ℤ → Finset (Fin N)
abbrev Pair (N : ℕ) := Table N × Table N

def key (V A : Finset (Fin N)) (x : Fin N) : ℤ :=
  2 * (degIn G A x : ℤ) - (degIn G V x : ℤ)

def build (V A : Finset (Fin N)) : Table N :=
  fun i => A.filter fun x => key G V A x = i

def pair (V A : Finset (Fin N)) : Pair N :=
  (build G V A, build G V (V \ A))

def changed (V A B : Finset (Fin N)) : Finset (Fin N) :=
  ShortStack.rows G V ((A \ B) ∪ (B \ A))

lemma changed_eq (ha : A ⊆ V) (hb : B ⊆ V) :
    changed G V A B = ShortStack.touched G V A B :=
  ShortStack.rows_eq (union_subset (Subset.trans sdiff_subset ha) (Subset.trans sdiff_subset hb))

theorem changed_bound (hk : 1 ≤ k) (ho : HasStrictOreOn G V k) (ha : A ⊆ V) (hb : B ⊆ V) :
    (changed G V A B).card ≤ 2 * k * ((A \ B) ∪ (B \ A)).card := by
  rw [changed_eq G ha hb]
  exact ShortStack.push_bound G V A hk ho ha hb

def rekey (V A B : Finset (Fin N)) (t : Table N) : Table N :=
  let D := changed G V A B
  fun i => (t i \ D) ∪ D.filter (fun x => x ∈ B ∧ key G V B x = i)

lemma unaffected (ha : A ⊆ V) (hb : B ⊆ V) {x} (hv : x ∈ V) (hx : x ∉ changed G V A B) :
    (x ∈ A ↔ x ∈ B) ∧ key G V A x = key G V B x := by
  rw [changed_eq G ha hb] at hx
  let D := (A \ B) ∪ (B \ A)
  have hmem (y : Fin N) (hn : y ∉ D) : y ∈ A ↔ y ∈ B :=
    ⟨fun h => Classical.byContradiction (fun h' => hn (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h,h'⟩)))),
     fun h => Classical.byContradiction (fun h' => hn (mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h,h'⟩))))⟩
  have hd : D ⊆ V := union_subset (Subset.trans sdiff_subset ha) (Subset.trans sdiff_subset hb)
  refine ⟨hmem x (fun h => hx (mem_filter.mpr ⟨hd h,Or.inl h⟩)), ?_⟩
  have he : nbrsIn G A x = nbrsIn G B x := by
      ext y
      rw [mem_nbrsIn, mem_nbrsIn]
      by_cases h : G.Adj x y
      · have hn : y ∉ D := fun hy => hx (mem_filter.mpr ⟨hv,Or.inr ⟨y,hy,h.symm⟩⟩)
        rw [hmem y hn]
      · exact iff_of_false (fun e => h e.2) (fun e => h e.2)
  unfold key degIn
  rw [he]


theorem rekey_eq (ha : A ⊆ V) (hb : B ⊆ V) :
    rekey G V A B (build G V A) = build G V B := by
  funext i
  ext x
  simp only [rekey, build, mem_union, mem_sdiff, mem_filter]
  by_cases hx : x ∈ changed G V A B
  · tauto
  by_cases hv : x ∈ V
  · obtain ⟨hm,hk⟩ := unaffected G ha hb hv hx
    rw [hm,hk]
    tauto
  · have hn : x ∉ A := fun h => hv (ha h)
    have hn' : x ∉ B := fun h => hv (hb h)
    tauto

def advance (V A B : Finset (Fin N)) (t : Pair N) : Pair N :=
  (rekey G V A B t.1, rekey G V (V \ A) (V \ B) t.2)

theorem advance_eq (ha : A ⊆ V) (hb : B ⊆ V) {t : Pair N} (ht : t = pair G V A) :
    advance G V A B t = pair G V B := by
  subst t
  exact Prod.ext (rekey_eq G ha hb) (rekey_eq G (A := V \ A) (B := V \ B) sdiff_subset sdiff_subset)

def representative (t : Table N) (k j : ℕ) : Option (Fin N) :=
  let R := t ((j : ℤ) - 2 * k)
  if h : R.Nonempty then some (R.min' h) else none

def heads (t : Table N) (k : ℕ) : List (Fin N) :=
  (List.range (4 * k + 1)).filterMap (representative t k)

def all (t : Pair N) (k : ℕ) := heads t.1 k ++ heads t.2 k

lemma heads_length (t : Table N) (k : ℕ) : (heads t k).length ≤ 4 * k + 1 := by
  unfold heads
  exact (List.length_filterMap_le _ _).trans (by rw [List.length_range])

theorem all_length (t : Pair N) (k : ℕ) : (all t k).length ≤ 8 * k + 2 := by
  rw [all, List.length_append]
  have h := heads_length t.1 k
  have h' := heads_length t.2 k
  omega

lemma member {t : Table N} (ht : t = build G V A) {x} (hx : x ∈ heads t k) :
    x ∈ A := by
  obtain ⟨j,_,he⟩ := List.mem_filterMap.mp hx
  rw [ht] at he
  unfold representative at he
  dsimp only at he
  split at he
  · rename_i h
    cases he
    exact (mem_filter.mp (min'_mem _ h)).1
  · cases he

theorem cover (ho : HasStrictOreOn G V k) (ha : A ⊆ V) {t : Table N}
    (ht : t = build G V A) (s : ℕ) {x} (hx : x ∈ A) :
    ∃ y ∈ heads t k, sideScore G V A k s y = sideScore G V A k s x := by
  have hd : degIn G V x ≤ 2 * k := by
    by_cases h : degIn G V x = 0
    · omega
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨hyV,he⟩ := (mem_nbrsIn G).mp hy
    have := ho x (ha hx) y hyV he
    omega
  let j := (key G V A x + 2 * k).toNat
  have hm := degIn_mono G ha x
  have hj : j < 4 * k + 1 ∧ (j : ℤ) - 2 * k = key G V A x := by
    unfold j key
    omega
  subst t
  let R := build G V A ((j : ℤ) - 2 * k)
  have hR : R.Nonempty := ⟨x, mem_filter.mpr ⟨hx,hj.2.symm⟩⟩
  refine ⟨R.min' hR, List.mem_filterMap.mpr ⟨j, List.mem_range.mpr hj.1, ?_⟩, ?_⟩
  · unfold representative
    exact dite_eq_left hR
  · have e : key G V A (R.min' hR) = key G V A x :=
      (mem_filter.mp (show R.min' hR ∈ R from min'_mem _ hR)).2.trans hj.2
    unfold key at e
    unfold sideScore
    rw [e]

lemma all_mem {t : Pair N} (ht : t = pair G V A) (ha : A ⊆ V)
    {x} (hx : x ∈ all t k) : x ∈ V := by
  rw [ht] at hx
  rcases List.mem_append.mp hx with h | h
  · exact ha (member G (V := V) (A := A) rfl h)
  · exact (mem_sdiff.mp (member G (V := V) (A := V \ A) rfl h)).1

end KKMS.CutBuckets
