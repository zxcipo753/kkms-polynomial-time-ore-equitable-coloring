module

public import KKMS.TwoColorOrient

@[expose] public section

/-!
# Computable Polynomial-Time Witness Selection Utilities (`KKMS/CompUtil.lean`)

Provides 100% computable (ZERO `noncomputable`, ZERO `Classical`) finite search, argmax/argmin,
subset selection, and BFS bipartition extraction primitives so all algorithmic solvers in
Sections 8 and 9 run as genuine executable Lean `def`s in polynomial time.
-/

namespace KKMS.CompUtil

open SimpleGraph Finset

/-- Computable `O(N)` scan picking the smallest element of a nonempty `S : Finset (Fin N)`. -/
def pickFin {N : ℕ} (S : Finset (Fin N)) (h : S.Nonempty) : { x : Fin N // x ∈ S } :=
  match hfind : (List.finRange N).find? (fun x => decide (x ∈ S)) with
  | some x => ⟨x, by have := List.find?_some hfind; simpa using this⟩
  | none => False.elim (by
      obtain ⟨x, hx⟩ := h
      have := List.find?_eq_none.mp hfind x (List.mem_finRange x)
      simp [hx] at this)

/-- Computable `O(N)` scan finding a `Fin N` satisfying a decidable predicate `P`. -/
def findFin {N : ℕ} (P : Fin N → Prop) [DecidablePred P] : Option { x : Fin N // P x } :=
  match hfind : (List.finRange N).find? (fun x => decide (P x)) with
  | some x => some ⟨x, by have := List.find?_some hfind; simpa using this⟩
  | none => none

lemma findFin_eq_none_iff {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    findFin P = none ↔ ∀ x : Fin N, ¬ P x := by
  unfold findFin
  split
  · rename_i x hfind
    refine iff_of_false (fun h => by cases h) (fun hall => ?_)
    have hx := List.find?_some hfind
    simp only [decide_eq_true_eq] at hx
    exact hall x hx
  · rename_i hfind
    refine iff_of_true rfl fun x hx => ?_
    have hb := List.find?_eq_none.mp hfind x (List.mem_finRange x)
    simp [hx] at hb

/-- Computable `O(N)` scan returning the unique witness of an existential `∃ x : Fin N, P x`. -/
def pickFinPred {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (h : ∃ x : Fin N, P x) :
    { x : Fin N // P x } :=
  match hfind : findFin P with
  | some w => w
  | none => False.elim (by
      obtain ⟨x, hx⟩ := h
      exact (findFin_eq_none_iff P).mp hfind x hx)

/-- Computable `O(N^2)` scan finding a pair `(x, y) : Fin N × Fin N` satisfying `P x y`. -/
def findFin2 {N : ℕ} (P : Fin N → Fin N → Prop) [∀ x y, Decidable (P x y)] :
    Option { p : Fin N × Fin N // P p.1 p.2 } :=
  match hfind : (List.finRange N).findSome? (fun x =>
      ((List.finRange N).find? (fun y => decide (P x y))).map (fun y => (x, y))) with
  | some p =>
      some ⟨p, by
        obtain ⟨x, _, hmap⟩ := List.exists_of_findSome?_eq_some hfind
        cases hy : (List.finRange N).find? (fun y => decide (P x y)) with
        | none => rw [hy] at hmap; simp at hmap
        | some y =>
            rw [hy] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
            subst hmap
            have := List.find?_some hy; simpa using this⟩
  | none => none

private lemma findSome?_eq_none_forall {α β : Type*} {f : α → Option β} {l : List α}
    (h : l.findSome? f = none) : ∀ x ∈ l, f x = none := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
      simp only [List.findSome?_cons] at h
      cases hfa : f a with
      | some _ => rw [hfa] at h; cases h
      | none =>
          rw [hfa] at h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxR
          · exact hfa
          · exact ih h x hxR

lemma findFin2_eq_none_iff {N : ℕ} (P : Fin N → Fin N → Prop) [∀ x y, Decidable (P x y)] :
    findFin2 P = none ↔ ∀ x y : Fin N, ¬ P x y := by
  unfold findFin2
  split
  · rename_i p hfind
    refine iff_of_false (fun h => by cases h) (fun hall => ?_)
    obtain ⟨x, _, hmap⟩ := List.exists_of_findSome?_eq_some hfind
    cases hy : (List.finRange N).find? (fun y => decide (P x y)) with
    | none => rw [hy] at hmap; simp at hmap
    | some y =>
        have hP := List.find?_some hy; simp only [decide_eq_true_eq] at hP
        exact hall x y hP
  · rename_i hfind
    refine iff_of_true rfl fun x y hxy => ?_
    have hx := findSome?_eq_none_forall hfind x (List.mem_finRange x)
    cases hy : (List.finRange N).find? (fun b => decide (P x b)) with
    | some _ => rw [hy] at hx; simp at hx
    | none =>
        have hb := List.find?_eq_none.mp hy y (List.mem_finRange y)
        simp [hxy] at hb

def pickFin2 {N : ℕ} (P : Fin N → Fin N → Prop) [∀ x y, Decidable (P x y)]
    (h : ∃ x y : Fin N, P x y) : { p : Fin N × Fin N // P p.1 p.2 } :=
  match hf : findFin2 P with
  | some w => w
  | none => False.elim (by
      obtain ⟨x, y, hxy⟩ := h
      exact (findFin2_eq_none_iff P).mp hf x y hxy)

/-- Computable `O(N^3)` scan finding a triple `(x, y, z)` satisfying `P x y z`. -/
def findFin3 {N : ℕ} (P : Fin N → Fin N → Fin N → Prop) [∀ x y z, Decidable (P x y z)] :
    Option { t : Fin N × Fin N × Fin N // P t.1 t.2.1 t.2.2 } :=
  match findFin (fun x : Fin N => ∃ y z : Fin N, P x y z) with
  | none => none
  | some ⟨x, hx⟩ =>
      let ⟨⟨y, z⟩, hyz⟩ := pickFin2 (fun y z => P x y z) hx
      some ⟨(x, y, z), hyz⟩

lemma findFin3_eq_none_iff {N : ℕ} (P : Fin N → Fin N → Fin N → Prop) [∀ x y z, Decidable (P x y z)] :
    findFin3 P = none ↔ ∀ x y z : Fin N, ¬ P x y z := by
  unfold findFin3
  cases hf : findFin (fun x : Fin N => ∃ y z : Fin N, P x y z) with
  | none =>
      refine iff_of_true rfl fun x y z h => ?_
      exact (findFin_eq_none_iff _).mp hf x ⟨y, z, h⟩
  | some w =>
      refine iff_of_false (fun h => by cases h) (fun hall => ?_)
      obtain ⟨y, z, hyz⟩ := w.2
      exact hall w.1 y z hyz

def pickFin3 {N : ℕ} (P : Fin N → Fin N → Fin N → Prop) [∀ x y z, Decidable (P x y z)]
    (h : ∃ x y z : Fin N, P x y z) : { t : Fin N × Fin N × Fin N // P t.1 t.2.1 t.2.2 } :=
  match hf : findFin3 P with
  | some w => w
  | none => False.elim (by
      obtain ⟨x, y, z, hxyz⟩ := h
      exact (findFin3_eq_none_iff P).mp hf x y z hxyz)

/-- Computable `O(|l|)` scan in any list `l : List α` for an element satisfying `P`. -/
def findInList {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    Option { x : α // x ∈ l ∧ P x } :=
  match l with
  | [] => none
  | a :: rest =>
      if ha : P a then some ⟨a, List.mem_cons_self, ha⟩
      else (findInList rest P).map fun w => ⟨w.1, List.mem_cons_of_mem a w.2.1, w.2.2⟩

lemma findInList_eq_none_iff {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    findInList l P = none ↔ ∀ x ∈ l, ¬ P x := by
  induction l with
  | nil => simp [findInList]
  | cons a rest ih =>
      simp only [findInList]
      by_cases ha : P a
      · rw [dite_eq_left ha]
        exact iff_of_false (fun h => by cases h) (fun hall => hall a List.mem_cons_self ha)
      · rw [dite_eq_right ha]
        cases hrest : findInList rest P with
        | none =>
            simp only [Option.map_none, true_iff]
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxR
            · exact ha
            · exact ih.mp hrest x hxR
        | some w =>
            simp only [Option.map_some, reduceCtorEq, false_iff, not_forall, not_not]
            exact ⟨w.1, List.mem_cons_of_mem a w.2.1, w.2.2⟩

def pickInList {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (h : ∃ x ∈ l, P x) : { x : α // x ∈ l ∧ P x } :=
  match hf : findInList l P with
  | some w => w
  | none => False.elim (by
      obtain ⟨x, hxl, hpx⟩ := h
      exact (findInList_eq_none_iff l P).mp hf x hxl hpx)

/-- Computable `O(N)` selection of `k` elements from `S : Finset (Fin N)` when `k ≤ S.card`. -/
def pickFinK {N : ℕ} (S : Finset (Fin N)) (k : ℕ) (hk : k ≤ S.card) :
    { Q : Finset (Fin N) // Q ⊆ S ∧ Q.card = k } :=
  let l := ((List.finRange N).filter (fun x => decide (x ∈ S))).take k
  ⟨l.toFinset, by
    have hfiltNd : ((List.finRange N).filter (fun x => decide (x ∈ S))).Nodup :=
      (List.nodup_finRange N).filter _
    have hfiltFin : ((List.finRange N).filter (fun x => decide (x ∈ S))).toFinset = S := by
      ext x; simp
    have hfiltLen : ((List.finRange N).filter (fun x => decide (x ∈ S))).length = S.card := by
      rw [← List.toFinset_card_of_nodup hfiltNd, hfiltFin]
    refine ⟨fun x hx => ?_, ?_⟩
    · have hm := List.mem_of_mem_take (List.mem_toFinset.mp hx)
      have := (List.mem_filter.mp hm).2; simpa using this
    · rw [List.toFinset_card_of_nodup (hfiltNd.take), List.length_take, hfiltLen]
      exact Nat.min_eq_left hk⟩

/-- Computable `O(N)` argmax on nonempty `S : Finset (Fin N)`. -/
def pickMaxBy {N : ℕ} (S : Finset (Fin N)) (h : S.Nonempty) (f : Fin N → ℕ) :
    { x : Fin N // x ∈ S ∧ ∀ y ∈ S, f y ≤ f x } :=
  pickFinPred (fun x : Fin N => x ∈ S ∧ ∀ y ∈ S, f y ≤ f x) (by
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S f h
    exact ⟨x, hx, hmax⟩)

/-- Computable `O(N)` argmin on nonempty `S : Finset (Fin N)`. -/
def pickMinBy {N : ℕ} (S : Finset (Fin N)) (h : S.Nonempty) (f : Fin N → ℕ) :
    { x : Fin N // x ∈ S ∧ ∀ y ∈ S, f x ≤ f y } :=
  pickFinPred (fun x : Fin N => x ∈ S ∧ ∀ y ∈ S, f x ≤ f y) (by
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S f h
    exact ⟨x, hx, hmin⟩)

/-- Computable `k`-subset enumeration on a list `l` (no duplicates), returning all `k`-element subsets as `Finset`s. -/
def kSubsets {α : Type*} [DecidableEq α] : ℕ → List α → List (Finset α)
  | 0, _ => [∅]
  | _ + 1, [] => []
  | k + 1, a :: rest =>
      (kSubsets k rest).map (insert a) ++ kSubsets (k + 1) rest

lemma kSubsets_spec {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (l : List α), l.Nodup →
      ∀ Q : Finset α, Q ∈ kSubsets k l ↔ Q ⊆ l.toFinset ∧ Q.card = k := by
  intro k
  induction k with
  | zero =>
      intro l _ Q
      simp only [kSubsets, List.mem_singleton, Finset.card_eq_zero]
      exact ⟨fun h => ⟨h ▸ Finset.empty_subset _, h⟩, fun ⟨_, h⟩ => h⟩
  | succ k ihk =>
      intro l
      induction l with
      | nil =>
          intro _ Q
          simp only [kSubsets, List.not_mem_nil, false_iff, not_and]
          intro hsub hcard
          have := Finset.card_le_card hsub; simp only [List.toFinset_nil, Finset.card_empty] at this; omega
      | cons a rest ihl =>
          intro hnd Q
          have haNot : a ∉ rest := (List.nodup_cons.mp hnd).1
          have hndR : rest.Nodup := (List.nodup_cons.mp hnd).2
          simp only [kSubsets, List.mem_append, List.mem_map, ihk rest hndR, ihl hndR]
          constructor
          · rintro (⟨Q0, ⟨hsub0, hcard0⟩, rfl⟩ | ⟨hsub, hcard⟩)
            · have haNotQ0 : a ∉ Q0 := fun h => haNot (List.mem_toFinset.mp (hsub0 h))
              refine ⟨fun x hx => ?_, by rw [Finset.card_insert_of_notMem haNotQ0, hcard0]⟩
              rcases Finset.mem_insert.mp hx with rfl | hx0
              · exact List.mem_toFinset.mpr List.mem_cons_self
              · exact List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp (hsub0 hx0)))
            · exact ⟨fun x hx => List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp (hsub hx))), hcard⟩
          · rintro ⟨hsub, hcard⟩
            by_cases haQ : a ∈ Q
            · left
              refine ⟨Q.erase a, ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem haQ, hcard]; omega⟩,
                Finset.insert_erase haQ⟩
              have hx1 := List.mem_toFinset.mp (hsub (Finset.mem_of_mem_erase hx))
              rcases List.mem_cons.mp hx1 with rfl | hxR
              · exact ((Finset.mem_erase.mp hx).1 rfl).elim
              · exact List.mem_toFinset.mpr hxR
            · right
              refine ⟨fun x hx => ?_, hcard⟩
              have hx1 := List.mem_toFinset.mp (hsub hx)
              rcases List.mem_cons.mp hx1 with rfl | hxR
              · exact (haQ hx).elim
              · exact List.mem_toFinset.mpr hxR

/-- Computable `O(|S|^k)` scan for a `k`-subset `Q ⊆ S` satisfying decidable `P Q`. -/
def findSubFinsetCard {N : ℕ} (S : Finset (Fin N)) (k : ℕ)
    (P : Finset (Fin N) → Prop) [DecidablePred P] :
    Option { Q : Finset (Fin N) // Q ⊆ S ∧ Q.card = k ∧ P Q } :=
  let l := (List.finRange N).filter (fun x => decide (x ∈ S))
  have hnd : l.Nodup := (List.nodup_finRange N).filter _
  have hfin : l.toFinset = S := by ext x; simp [l]
  match findInList (kSubsets k l) P with
  | none => none
  | some ⟨Q, hQm, hPQ⟩ =>
      let ⟨hsub, hcard⟩ := (kSubsets_spec k l hnd Q).mp hQm
      some ⟨Q, hfin ▸ hsub, hcard, hPQ⟩

lemma findSubFinsetCard_eq_none_iff {N : ℕ} (S : Finset (Fin N)) (k : ℕ)
    (P : Finset (Fin N) → Prop) [DecidablePred P] :
    findSubFinsetCard S k P = none ↔ ∀ Q ⊆ S, Q.card = k → ¬ P Q := by
  unfold findSubFinsetCard
  set l := (List.finRange N).filter (fun x => decide (x ∈ S))
  have hnd : l.Nodup := (List.nodup_finRange N).filter _
  have hfin : l.toFinset = S := by ext x; simp [l]
  cases hf : findInList (kSubsets k l) P with
  | none =>
      dsimp only
      rw [show findInList (kSubsets k l) P = none from hf]
      refine iff_of_true rfl fun Q hQS hQc hPQ => ?_
      have hQm : Q ∈ kSubsets k l := (kSubsets_spec k l hnd Q).mpr ⟨hfin.symm ▸ hQS, hQc⟩
      exact (findInList_eq_none_iff _ _).mp hf Q hQm hPQ
  | some w =>
      dsimp only
      rw [show findInList (kSubsets k l) P = some w from hf]
      refine iff_of_false (fun h => by cases h) (fun hall => ?_)
      obtain ⟨hsub, hcard⟩ := (kSubsets_spec k l hnd w.1).mp w.2.1
      exact hall w.1 (hfin ▸ hsub) hcard w.2.2

def pickSubFinsetCard {N : ℕ} (S : Finset (Fin N)) (k : ℕ)
    (P : Finset (Fin N) → Prop) [DecidablePred P]
    (h : ∃ Q ⊆ S, Q.card = k ∧ P Q) :
    { Q : Finset (Fin N) // Q ⊆ S ∧ Q.card = k ∧ P Q } :=
  match hf : findSubFinsetCard S k P with
  | some w => w
  | none => False.elim (by
      obtain ⟨Q, hQS, hQc, hPQ⟩ := h
      exact (findSubFinsetCard_eq_none_iff S k P).mp hf Q hQS hQc hPQ)

/-- Computable `O(|D|^2)` bipartition of any bipartite induced subgraph `G[D]` via componentwise
`TwoColorOrient.bipartiteShores`. -/
def bipartiteTwoColor {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : Finset (Fin N))
    (hbip : ∃ P : Finset (Fin N), P ⊆ D ∧ IsIndep G P ∧ IsIndep G (D \ P)) :
    { P : Finset (Fin N) // P ⊆ D ∧ IsIndep G P ∧ IsIndep G (D \ P) } :=
  let comps := componentsOf G D
  let P : Finset (Fin N) := comps.foldr (fun C acc =>
    match bipartiteShores G C with
    | some (A, _) => A ∪ acc
    | none => acc) ∅
  ⟨P, by
    have hsp := componentsOf_spec G D
    obtain ⟨P0, hP0D, hP0i, hQ0i⟩ := hbip
    have hcompSh : ∀ C ∈ comps, ∃ A B : Finset (Fin N),
        bipartiteShores G C = some (A, B) ∧
        Disjoint A B ∧ A ∪ B = C ∧ IsIndep G A ∧ IsIndep G B := by
      intro C hCm
      obtain ⟨hCD, _, _, hCconn⟩ := hsp.1 C hCm
      have hbs := bipartiteShores_spec G hCconn
      cases hsh : bipartiteShores G C with
      | some AB =>
          rw [hsh] at hbs
          exact ⟨AB.1, AB.2, rfl, hbs.1, hbs.2.1, hbs.2.2.1, hbs.2.2.2.1⟩
      | none =>
          rw [hsh] at hbs
          exfalso
          refine hbs ⟨C ∩ P0, C \ P0, Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2,
            ?_, fun x hx y hy => hP0i x (mem_inter.mp hx).2 y (mem_inter.mp hy).2,
            fun x hx y hy => hQ0i x (mem_sdiff.mpr ⟨hCD (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)
              y (mem_sdiff.mpr ⟨hCD (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩)⟩
          ext x; simp only [mem_union, mem_inter, mem_sdiff]; by_cases hxP : x ∈ P0 <;> simp [hxP]
    have hfold : ∀ (ls : List (Finset (Fin N))),
        (∀ C ∈ ls, C ∈ comps) →
        ∀ x : Fin N, x ∈ ls.foldr (fun C acc =>
          match bipartiteShores G C with
          | some (A, _) => A ∪ acc
          | none => acc) ∅ ↔ ∃ C ∈ ls, ∃ A B, bipartiteShores G C = some (A, B) ∧ x ∈ A := by
      intro ls
      induction ls with
      | nil => intro _ x; simp
      | cons C rest ih =>
          intro hsub x
          obtain ⟨A, B, hsh, _, _, _, _⟩ := hcompSh C (hsub C List.mem_cons_self)
          simp only [List.foldr_cons, hsh, mem_union, ih (fun K hK => hsub K (List.mem_cons_of_mem C hK)) x]
          constructor
          · rintro (hxA | ⟨K, hKr, AK, BK, hshK, hxAK⟩)
            · exact ⟨C, List.mem_cons_self, A, B, hsh, hxA⟩
            · exact ⟨K, List.mem_cons_of_mem C hKr, AK, BK, hshK, hxAK⟩
          · rintro ⟨K, hKm, AK, BK, hshK, hxAK⟩
            rcases List.mem_cons.mp hKm with rfl | hKr
            · rw [hsh] at hshK; cases hshK; exact Or.inl hxAK
            · exact Or.inr ⟨K, hKr, AK, BK, hshK, hxAK⟩
    have hmemP : ∀ x : Fin N, x ∈ P ↔ ∃ C ∈ comps, ∃ A B, bipartiteShores G C = some (A, B) ∧ x ∈ A :=
      hfold comps (fun _ h => h)
    have hmemUnion : ∀ (ls : List (Finset (Fin N))) (x : Fin N),
        x ∈ ls.foldr (fun a b => a ∪ b) ∅ ↔ ∃ C ∈ ls, x ∈ C := by
      intro ls; induction ls with
      | nil => intro x; simp
      | cons C rest ih =>
          intro x; simp only [List.foldr_cons, mem_union, ih x]
          exact ⟨fun h => h.elim (fun h1 => ⟨C, List.mem_cons_self, h1⟩)
              (fun ⟨K, hK, hx⟩ => ⟨K, List.mem_cons_of_mem C hK, hx⟩),
            fun ⟨K, hK, hx⟩ => (List.mem_cons.mp hK).elim (fun e => Or.inl (e ▸ hx))
              (fun hKr => Or.inr ⟨K, hKr, hx⟩)⟩
    have hPD : P ⊆ D := by
      intro x hx
      obtain ⟨C, hCm, A, B, hsh, hxA⟩ := (hmemP x).mp hx
      obtain ⟨A', B', hsh', _, hAB', _, _⟩ := hcompSh C hCm
      rw [hsh] at hsh'; cases hsh'
      exact (hsp.1 C hCm).1 (hAB' ▸ mem_union_left B hxA)
    have hsameComp : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y →
        ∀ C ∈ comps, x ∈ C → y ∈ C := fun x _ y hy hxy C hCm hxC =>
      (hsp.1 C hCm).2.2.1 x hxC y hy hxy
    have hPi : IsIndep G P := by
      intro x hx y hy hxy
      obtain ⟨Cx, hCxm, Ax, Bx, hshx, hxAx⟩ := (hmemP x).mp hx
      obtain ⟨Cy, hCym, Ay, By, hshy, hyAy⟩ := (hmemP y).mp hy
      obtain ⟨Ax', Bx', hshx', _, hABx, hAxi, _⟩ := hcompSh Cx hCxm
      rw [hshx] at hshx'; cases hshx'
      obtain ⟨Ay', By', hshy', _, hABy, _, _⟩ := hcompSh Cy hCym
      rw [hshy] at hshy'; cases hshy'
      have hxCx : x ∈ Cx := hABx ▸ mem_union_left Bx hxAx
      have hyCx : y ∈ Cx := hsameComp x (hPD hx) y (hPD hy) hxy Cx hCxm hxCx
      have hyCy : y ∈ Cy := hABy ▸ mem_union_left By hyAy
      have hCxCy : Cx = Cy := by
        by_contra hne
        have hdisj : Disjoint Cx Cy := by
          have : ∀ {l : List (Finset (Fin N))}, l.Pairwise Disjoint →
              ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Disjoint a b := by
            intro l hl; induction hl with
            | nil => intro _ h; cases h
            | cons ha _ ih =>
                intro a h1 b h2 hab
                rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
                · exact (hab rfl).elim
                · exact ha b h2'
                · exact (ha a h1').symm
                · exact ih a h1' b h2' hab
          exact this hsp.2.1 Cx hCxm Cy hCym hne
        exact Finset.disjoint_left.mp hdisj hyCx hyCy
      subst hCxCy
      rw [hshx] at hshy; cases hshy
      exact hAxi x hxAx y hyAy hxy
    have hQi : IsIndep G (D \ P) := by
      intro x hx y hy hxy
      have hxD := (mem_sdiff.mp hx).1; have hxNP := (mem_sdiff.mp hx).2
      have hyD := (mem_sdiff.mp hy).1; have hyNP := (mem_sdiff.mp hy).2
      obtain ⟨Cx, hCxm, hxCx⟩ := (hmemUnion comps x).mp (hsp.2.2.symm ▸ hxD)
      have hyCx : y ∈ Cx := hsameComp x hxD y hyD hxy Cx hCxm hxCx
      obtain ⟨A, B, hsh, _, hAB, _, hBi⟩ := hcompSh Cx hCxm
      have hxB : x ∈ B := (mem_union.mp (hAB.symm ▸ hxCx)).resolve_left fun hxA =>
        hxNP ((hmemP x).mpr ⟨Cx, hCxm, A, B, hsh, hxA⟩)
      have hyB : y ∈ B := (mem_union.mp (hAB.symm ▸ hyCx)).resolve_left fun hyA =>
        hyNP ((hmemP y).mpr ⟨Cx, hCxm, A, B, hsh, hyA⟩)
      exact hBi x hxB y hyB hxy
    exact ⟨hPD, hPi, hQi⟩⟩

end KKMS.CompUtil
