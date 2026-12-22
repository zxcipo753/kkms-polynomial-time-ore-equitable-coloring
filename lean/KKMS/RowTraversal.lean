module

public import KKMS.CompactPadding
public import KKMS.BicliqueTransfer

@[expose] public section

/-! A single vertex scan, expanding the row of each vertex just once. An occurrence
already visited is discarded on pop. Thus the work list need not be deduplicated.
The order on each input row fixes ties and has no role in the work estimate. -/

namespace KKMS.Linear

open SimpleGraph Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def volume (U : Finset (Fin n)) : ℕ := ∑ x ∈ U, G.degree x

lemma volume_sub {C U : Finset (Fin n)} (h : C ⊆ U) :
    volume G C + volume G (U \ C) = volume G U := by
  have hd : Disjoint C (U \ C) := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  unfold volume
  rw [← Finset.sum_union hd, union_sdiff_of_subset h]

lemma volume_erase {C S : Finset (Fin n)} {x : Fin n} (hx : x ∈ C) (hs : x ∉ S) :
    G.degree x + volume G (C \ insert x S) = volume G (C \ S) := by
  have he : C \ insert x S = (C \ S).erase x := by
    ext y
    simp only [mem_sdiff, mem_insert, mem_erase]
    constructor
    · exact fun h => ⟨fun e => h.2 (Or.inl e), h.1, fun h' => h.2 (Or.inr h')⟩
    · exact fun h => ⟨h.2.1, fun e => h.2.2 (e.resolve_left h.1)⟩
  rw [he]
  exact Finset.add_sum_erase (C \ S) (fun y => G.degree y) (mem_sdiff.mpr ⟨hx, hs⟩)

def row (x : Fin n) : List (Fin n) := (G.neighborFinset x).sort (· ≤ ·)

lemma row_mem (x y : Fin n) : y ∈ row G x ↔ G.Adj x y := by
  rw [row, Finset.mem_sort, SimpleGraph.mem_neighborFinset]

lemma row_size (x : Fin n) : (row G x).length = G.degree x := by
  rw [row, Finset.length_sort, SimpleGraph.card_neighborFinset_eq_degree]

def flood (V : Finset (Fin n)) :
    ℕ → Finset (Fin n) → List (Fin n) → Finset (Fin n) × ℕ
  | 0, seen, _ => (seen, 0)
  | _ + 1, seen, [] => (seen, 0)
  | t + 1, seen, x :: xs =>
    let res := if x ∈ V ∧ x ∉ seen then
        flood V t (insert x seen) (row G x ++ xs)
      else flood V t seen xs
    (res.1, 1 + res.2)

structure Search (V : Finset (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (q : List (Fin n)) : Prop where
  seen : S ⊆ compOf G V v
  queued : ∀ y ∈ q, y ∈ V → y ∈ compOf G V v
  root : v ∈ S ∨ v ∈ q
  boundary : ∀ x ∈ S, ∀ y ∈ V, G.Adj x y → y ∈ S ∨ y ∈ q

variable {V S : Finset (Fin n)} {v x : Fin n} {xs : List (Fin n)}

lemma at_end (hv : v ∈ V) (h : Search G V v S []) : S = compOf G V v := by
  apply Finset.Subset.antisymm h.seen
  intro y hy
  have hr := (mem_compOf_iff G hv y).mp hy
  clear hy
  induction hr with
  | refl _ => exact h.root.resolve_right (by simp)
  | step _ hz he ih => exact (h.boundary _ ih _ hz he).resolve_right (by simp)

lemma expand (hv : v ∈ V) (h : Search G V v S (x :: xs)) (hx : x ∈ V) :
    Search G V v (insert x S) (row G x ++ xs) := by
  have hxc := h.queued x List.mem_cons_self hx
  have keep (y : Fin n) (hy : y ∈ S ∨ y ∈ x :: xs) :
      y ∈ insert x S ∨ y ∈ row G x ++ xs := by
    rcases hy with hy | hy
    · exact Or.inl (mem_insert_of_mem hy)
    rcases List.mem_cons.mp hy with e | ht
    · exact Or.inl (mem_insert.mpr (Or.inl e))
    · exact Or.inr (List.mem_append.mpr (Or.inr ht))
  refine ⟨insert_subset hxc h.seen, ?_, keep v h.root, ?_⟩
  · intro y hy hyV
    rcases List.mem_append.mp hy with hr | ht
    · exact compOf_closed G hv x hxc y hyV ((row_mem G x y).mp hr)
    · exact h.queued y (List.mem_cons_of_mem x ht) hyV
  · intro a ha y hy e
    rcases mem_insert.mp ha with rfl | ha
    · exact Or.inr (List.mem_append.mpr (Or.inl ((row_mem G _ _).mpr e)))
    · exact keep y (h.boundary a ha y hy e)

lemma discard (hv : v ∈ V) (h : Search G V v S (x :: xs)) (hx : ¬ (x ∈ V ∧ x ∉ S)) :
    Search G V v S xs := by
  have keep (y : Fin n) (hy : y ∈ V) (h1 : y ∈ S ∨ y ∈ x :: xs) : y ∈ S ∨ y ∈ xs := by
    rcases h1 with hs | hm
    · exact Or.inl hs
    rcases List.mem_cons.mp hm with rfl | ht
    · exact Or.inl (by by_contra hno; exact hx ⟨hy, hno⟩)
    · exact Or.inr ht
  exact ⟨h.seen, fun y hy => h.queued y (List.mem_cons_of_mem x hy), keep v hv h.root,
    fun a ha y hy e => keep y hy (h.boundary a ha y hy e)⟩

theorem flood_spec (hv : v ∈ V) (fuel : ℕ) (seen : Finset (Fin n)) (q : List (Fin n))
    (h : Search G V v seen q)
    (hf : q.length + volume G (compOf G V v \ seen) ≤ fuel) :
    let res := flood G V fuel seen q
    res.1 = compOf G V v ∧ res.2 ≤ q.length + volume G (compOf G V v \ seen) := by
  induction fuel generalizing seen q with
  | zero =>
    cases q with
    | nil => exact ⟨at_end G hv h, Nat.zero_le _⟩
    | cons x xs => rw [List.length_cons] at hf; omega
  | succ t ih =>
    cases q with
    | nil => exact ⟨at_end G hv h, Nat.zero_le _⟩
    | cons x xs =>
      rw [List.length_cons] at hf
      by_cases hx : x ∈ V ∧ x ∉ seen
      · have hd := volume_erase G (h.queued x List.mem_cons_self hx.1) hx.2
        have hh := ih (insert x seen) (row G x ++ xs) (expand G hv h hx.1)
          (by rw [List.length_append, row_size]; omega)
        simp only [flood, ite_eq_left hx, List.length_cons]
        refine ⟨hh.1, ?_⟩
        have hb := hh.2
        rw [List.length_append, row_size] at hb
        omega
      · have hh := ih seen xs (discard G hv h hx) (by omega)
        simp only [flood, ite_eq_right hx, List.length_cons]
        exact ⟨hh.1, by have := hh.2; omega⟩

def visit (budget : ℕ) (U : Finset (Fin n)) (u : Fin n) :=
  flood G U (budget + 1) ∅ [u]

lemma visit_spec {budget : ℕ} (hb : rowVolume G ≤ budget) (hv : v ∈ V) :
    (visit G budget V v).1 = compOf G V v ∧
    (visit G budget V v).2 ≤ 1 + volume G (compOf G V v) := by
  have hq : Search G V v ∅ [v] := by
    refine ⟨empty_subset _, ?_, Or.inr List.mem_cons_self, by simp⟩
    intro y hy _
    rw [List.mem_singleton.mp hy]
    exact compOf_self_mem G hv
  have hs : volume G (compOf G V v) ≤ budget := by
    apply le_trans _ hb
    exact Finset.sum_le_sum_of_subset (subset_univ (compOf G V v))
  have ha := flood_spec G hv (budget + 1) ∅ [v] hq (by simp only [sdiff_empty, List.length_singleton]; omega)
  simpa only [visit, sdiff_empty, List.length_singleton] using ha

/-- The global fuel is computed once. It bounds each traversal but is never itself
iterated over when the list of pending vertices is empty. -/
def traverse (budget : ℕ) : List (Fin n) → Finset (Fin n) → List (Finset (Fin n)) × ℕ
  | [], _ => ([], 0)
  | u :: us, U =>
    if u ∈ U then
      let found := visit G budget U u
      let rest := traverse budget us (U \ found.1)
      (found.1 :: rest.1, found.2 + rest.2)
    else traverse budget us U

lemma first_live {U : Finset (Fin n)} {u : Fin n} {us : List (Fin n)}
    (ho : (u :: us).Pairwise (· ≤ ·)) (hu : u ∈ U) (hc : ∀ x ∈ U, x ∈ u :: us) :
    ∃ tl, U.sort (· ≤ ·) = u :: tl := by
  have hm := (Finset.mem_sort (· ≤ ·)).mpr hu
  have hs := U.pairwise_sort (· ≤ ·)
  cases he : U.sort (· ≤ ·) with
  | nil => rw [he] at hm; cases hm
  | cons x tl =>
    rw [he] at hm hs
    have hx : x ∈ U := (Finset.mem_sort (· ≤ ·)).mp (by rw [he]; exact List.mem_cons_self)
    have hxu : x ≤ u := by
      rcases List.mem_cons.mp hm with e | ht
      · exact le_of_eq e.symm
      · exact (List.pairwise_cons.mp hs).1 u ht
    have hux : u ≤ x := by
      rcases List.mem_cons.mp (hc x hx) with e | ht
      · exact le_of_eq e.symm
      · exact (List.pairwise_cons.mp ho).1 x ht
    exact ⟨tl, by rw [le_antisymm hxu hux]⟩

theorem traverse_spec {budget : ℕ} (hb : rowVolume G ≤ budget) (vs : List (Fin n))
    (U : Finset (Fin n)) (fuel : ℕ) (hf : U.card ≤ fuel)
    (ho : vs.Pairwise (· ≤ ·)) (hc : ∀ x ∈ U, x ∈ vs) :
    let res := traverse G budget vs U
    res.1 = componentsLoop G fuel U ∧ res.2 ≤ U.card + volume G U := by
  induction vs generalizing U fuel with
  | nil =>
    have he : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
      have := hc x hx
      cases this)
    subst U
    cases fuel <;> simp [traverse, componentsLoop]
  | cons u us ih =>
    have ht := (List.pairwise_cons.mp ho).2
    by_cases hu : u ∈ U
    · have huC := compOf_self_mem G hu
      have hsub := compOf_subset G U u
      have hsize : (U \ compOf G U u).card < U.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun e =>
          (mem_sdiff.mp (show u ∈ U \ compOf G U u from by rw [e]; exact hu)).2 huC⟩)
      cases fuel with
      | zero => omega
      | succ t =>
        obtain ⟨tl, hfirst⟩ := first_live ho hu hc
        have hrec := ih (U \ compOf G U u) t (by omega) ht (fun y hy =>
          (List.mem_cons.mp (hc y (mem_sdiff.mp hy).1)).resolve_left
            (fun e => (mem_sdiff.mp hy).2 (e.symm ▸ huC)))
        have hvisit := visit_spec G hb hu
        simp only [traverse, ite_eq_left hu, hvisit.1, componentsLoop, hfirst]
        refine ⟨congrArg (List.cons (compOf G U u)) hrec.1, ?_⟩
        have hvol := volume_sub G hsub
        have h1 := hvisit.2
        have h2 := hrec.2
        omega
    · simp only [traverse, ite_eq_right hu]
      exact ih U fuel hf ht (fun y hy => (List.mem_cons.mp (hc y hy)).resolve_left
        (fun e => hu (e ▸ hy)))

def components := traverse G (rowVolume G) (univ.sort (· ≤ ·)) univ

theorem components_spec :
    (components G).1 = componentsOf G univ ∧ (components G).2 ≤ n + rowVolume G := by
  have h := traverse_spec G (le_refl (rowVolume G)) (univ.sort (· ≤ ·)) univ
    (univ : Finset (Fin n)).card le_rfl (univ.pairwise_sort (· ≤ ·))
    (fun _ hx => (Finset.mem_sort (· ≤ ·)).mpr hx)
  have hc : (univ : Finset (Fin n)).card = n := by simp
  exact ⟨h.1, h.2.trans (Nat.add_le_add_right hc.le _)⟩

end KKMS.Linear
