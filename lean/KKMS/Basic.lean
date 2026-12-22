module

public import KKMS.Spec
public import KKMS.SpecGate
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Core Graph Helpers, Greedy Selection, Padding, and Sharpness

Provides:
1. Subset-based graph primitives (`nbrsIn`, `degIn`, `closedNbrsIn`, `IsIndep`,
   `HasStrictOreOn`, `crossEdges`, `internalEdges`) and double-counting lemmas.
2. Equivalence of `IsEquitableColoring` and `IsEquitableColoringFloorCeil`.
3. **Lemma 2.1 (`lem:greedy`)**: independence of high vertices, minimum-degree bound,
   and computable greedy independent set selection `greedyIndep`.
4. **Lemma 2.2 (`lem:padding`)**: padding a strict Ore instance to order `N = k * s < 2n`
   and unpadding an equal `k`-coloring to an equitable `k`-coloring.
5. **Proposition 1.6 (`prop:sharp`)**: full sharpness proof for `K_{k+1}`, `K_{m, 2k - m}`,
   and the star tree `K_{1, 2k - 1}`.
-/

namespace KKMS

open SimpleGraph Finset

/-! ### 1. Equivalence of Equitable Coloring Formulations -/

lemma sum_colorClass_card {V : Type*} [Fintype V] {k : ℕ} (c : V → Fin k) :
    ∑ i : Fin k, (colorClass c i).card = Fintype.card V := by
  classical
  simpa [colorClass] using
    (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (c x))).symm

lemma sum_indicator_ne {k : ℕ} (i : Fin k) :
    ∑ j : Fin k, (if j = i then (0 : ℕ) else 1) = k - 1 := by
  have hcard : (Finset.univ.erase i).card = k - 1 := by
    simp [Finset.card_erase_of_mem]
  calc ∑ j : Fin k, (if j = i then (0 : ℕ) else 1)
      = ∑ j ∈ Finset.univ.erase i, (if j = i then (0 : ℕ) else 1) +
          (if i = i then (0 : ℕ) else 1) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    _ = ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) + 0 := by
        simp only [↓reduceIte]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        simp [(Finset.mem_erase.mp hj).1]
    _ = k - 1 := by simp [hcard]

lemma ceil_div_le_floor_succ (n k : ℕ) (hk : 1 ≤ k) :
    (n + k - 1) / k ≤ n / k + 1 := by
  have hdiv := Nat.div_add_mod n k
  have hmod := Nat.mod_lt n (by omega : 0 < k)
  have hdiv2 := Nat.div_add_mod (n + k - 1) k
  by_contra hlt
  have hge : n / k + 2 ≤ (n + k - 1) / k := by omega
  have hmul : k * (n / k + 2) ≤ k * ((n + k - 1) / k) := Nat.mul_le_mul_left k hge
  have hexp : k * (n / k + 2) = k * (n / k) + 2 * k := by ring
  omega

/-- For `k ≥ 1`, `IsEquitableColoring` is equivalent to `IsEquitableColoringFloorCeil`. -/
theorem isEquitableColoring_iff_floorCeil {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (c : V → Fin k) :
    IsEquitableColoring G k c ↔ IsEquitableColoringFloorCeil G k c := by
  constructor
  · rintro ⟨hprop, heq⟩
    refine ⟨hprop, fun i => ?_⟩
    set n := Fintype.card V
    set ci := (colorClass c i).card
    have hsum : ∑ j : Fin k, (colorClass c j).card = n := sum_colorClass_card c
    have hupper : k * ci ≤ n + (k - 1) := by
      have h1 : ∑ _j : Fin k, ci ≤ ∑ j : Fin k, ((colorClass c j).card + if j = i then 0 else 1) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hji : j = i
        · subst hji; simp [ci]
        · simp [hji]; exact heq i j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Finset.sum_add_distrib, hsum, sum_indicator_ne i] at h1
      exact h1
    have hlower : n ≤ k * ci + (k - 1) := by
      have h1 : ∑ j : Fin k, (colorClass c j).card ≤ ∑ j : Fin k, (ci + if j = i then 0 else 1) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hji : j = i
        · subst hji; simp [ci]
        · simp [hji]; exact heq j i
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, sum_indicator_ne i] at h1
      exact h1
    have hq_le : n / k ≤ ci := by
      have hdiv := Nat.div_add_mod n k
      have hmod := Nat.mod_lt n (by omega : 0 < k)
      by_contra hlt
      have hge : ci + 1 ≤ n / k := by omega
      have hmul : k * (ci + 1) ≤ k * (n / k) := Nat.mul_le_mul_left k hge
      have hexp : k * (ci + 1) = k * ci + k := by ring
      omega
    have hq_ge : ci ≤ (n + k - 1) / k := by
      have hdiv := Nat.div_add_mod (n + k - 1) k
      have hmod := Nat.mod_lt (n + k - 1) (by omega : 0 < k)
      by_contra hlt
      have hge : (n + k - 1) / k + 1 ≤ ci := by omega
      have hmul : k * ((n + k - 1) / k + 1) ≤ k * ci := Nat.mul_le_mul_left k hge
      have hexp : k * ((n + k - 1) / k + 1) = k * ((n + k - 1) / k) + k := by ring
      omega
    have hceil := ceil_div_le_floor_succ n k hk
    omega
  · rintro ⟨hprop, hfc⟩
    refine ⟨hprop, fun i j => ?_⟩
    set n := Fintype.card V
    have hceil := ceil_div_le_floor_succ n k hk
    have hle : n / k ≤ (n + k - 1) / k := Nat.div_le_div_right (by omega)
    rcases hfc i with hi | hi <;> rcases hfc j with hj | hj <;> omega

/-! ### 2. Subset Graph Primitives on `Fin N` -/

section SubsetGraph

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- Neighbors of `x` inside vertex subset `U`. -/
def nbrsIn (U : Finset (Fin N)) (x : Fin N) : Finset (Fin N) :=
  U.filter (fun y => G.Adj x y)

/-- Degree of `x` inside vertex subset `U`. -/
def degIn (U : Finset (Fin N)) (x : Fin N) : ℕ :=
  (nbrsIn G U x).card

/-- Closed neighborhood of a set `S` inside `V`: vertices of `V` in `S` or adjacent to `S`. -/
def closedNbrsIn (V S : Finset (Fin N)) : Finset (Fin N) :=
  V.filter (fun y => y ∈ S ∨ ∃ x ∈ S, G.Adj x y)

/-- Open neighborhood of `S` inside `V` (`closedNbrsIn G V S \ S`). -/
def openNbrsIn (V S : Finset (Fin N)) : Finset (Fin N) :=
  (closedNbrsIn G V S) \ S

/-- Independence of a vertex subset `S`. -/
def IsIndep (S : Finset (Fin N)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

/-- The strict `j`-bound (`Θ(G[V]) ≤ 2j - 1`) on subset `V`. -/
def HasStrictOreOn (V : Finset (Fin N)) (j : ℕ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, G.Adj x y → degIn G V x + degIn G V y ≤ 2 * j - 1

/-- Number of edges between disjoint subsets `A` and `B` (sum of `B`-degrees over `A`). -/
def crossEdges (A B : Finset (Fin N)) : ℕ :=
  ∑ x ∈ A, degIn G B x

/-- Twice the number of internal edges in `A`: `∑ x ∈ A, degIn G A x`. -/
def twiceEdges (A : Finset (Fin N)) : ℕ :=
  ∑ x ∈ A, degIn G A x

/-- Number of internal edges in `A`. -/
def internalEdges (A : Finset (Fin N)) : ℕ :=
  twiceEdges G A / 2

lemma mem_nbrsIn {U : Finset (Fin N)} {x y : Fin N} :
    y ∈ nbrsIn G U x ↔ y ∈ U ∧ G.Adj x y := by
  simp [nbrsIn]

lemma degIn_mono {U W : Finset (Fin N)} (hUW : U ⊆ W) (x : Fin N) :
    degIn G U x ≤ degIn G W x := by
  apply Finset.card_le_card
  intro y hy
  simp only [nbrsIn, mem_filter] at hy ⊢
  exact ⟨hUW hy.1, hy.2⟩

lemma degIn_univ (x : Fin N) : degIn G Finset.univ x = G.degree x := by
  classical
  rw [degIn, nbrsIn, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset]

lemma hasStrictOreOn_univ_iff (j : ℕ) :
    HasStrictOreOn G Finset.univ j ↔ HasOreDegreeLe G (2 * j - 1) := by
  constructor
  · intro h u v huv
    simpa [degIn_univ] using h u (mem_univ u) v (mem_univ v) huv
  · intro h u _ v _ huv
    simpa [degIn_univ] using h u v huv

lemma hasStrictOreOn_mono {U V : Finset (Fin N)} (hUV : U ⊆ V) {j : ℕ}
    (hV : HasStrictOreOn G V j) : HasStrictOreOn G U j := by
  intro x hx y hy hxy
  have h1 := degIn_mono G hUV x
  have h2 := degIn_mono G hUV y
  have h3 := hV x (hUV hx) y (hUV hy) hxy
  omega

lemma degIn_union_disjoint {A B : Finset (Fin N)} (hdisj : Disjoint A B) (x : Fin N) :
    degIn G (A ∪ B) x = degIn G A x + degIn G B x := by
  unfold degIn nbrsIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

lemma degIn_insert_of_notMem {A : Finset (Fin N)} {x y : Fin N} (hx : x ∉ A) :
    degIn G (insert x A) y = degIn G A y + if G.Adj y x then 1 else 0 := by
  unfold degIn nbrsIn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [hx]
  · simp

lemma degIn_erase {A : Finset (Fin N)} {x y : Fin N} (hx : x ∈ A) :
    degIn G (A.erase x) y + (if G.Adj y x then 1 else 0) = degIn G A y := by
  have h := degIn_insert_of_notMem G (A := A.erase x) (x := x) (y := y) (Finset.notMem_erase x A)
  rw [Finset.insert_erase hx] at h
  omega

lemma degIn_sdiff {A B : Finset (Fin N)} (hBA : B ⊆ A) (x : Fin N) :
    degIn G (A \ B) x + degIn G B x = degIn G A x := by
  have h := degIn_union_disjoint G (A := A \ B) (B := B) Finset.sdiff_disjoint x
  rw [Finset.sdiff_union_of_subset hBA] at h
  omega

lemma degIn_eq_zero_of_isIndep {S : Finset (Fin N)} (hS : IsIndep G S) {x : Fin N} (hx : x ∈ S) :
    degIn G S x = 0 := by
  unfold degIn nbrsIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y hy
  exact hS x hx y hy

lemma degIn_le_card {U : Finset (Fin N)} (x : Fin N) : degIn G U x ≤ U.card := by
  exact Finset.card_filter_le U _

lemma degIn_lt_card_of_mem {U : Finset (Fin N)} {x : Fin N} (hx : x ∈ U) :
    degIn G U x + 1 ≤ U.card := by
  have hsub : nbrsIn G U x ⊆ U.erase x := by
    intro y hy
    simp only [nbrsIn, mem_filter, mem_erase] at hy ⊢
    exact ⟨fun heq => G.loopless.irrefl x (heq ▸ hy.2), hy.1⟩
  have hcard : degIn G U x ≤ (U.erase x).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hcard
  have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

lemma crossEdges_comm (A B : Finset (Fin N)) :
    crossEdges G A B = crossEdges G B A := by
  unfold crossEdges degIn nbrsIn
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ G.Adj y x := fun hyx => h hyx.symm
    simp [h, h']

lemma crossEdges_union_left {A₁ A₂ B : Finset (Fin N)} (hdisj : Disjoint A₁ A₂) :
    crossEdges G (A₁ ∪ A₂) B = crossEdges G A₁ B + crossEdges G A₂ B := by
  unfold crossEdges
  exact Finset.sum_union hdisj

lemma crossEdges_union_right {A B₁ B₂ : Finset (Fin N)} (hdisj : Disjoint B₁ B₂) :
    crossEdges G A (B₁ ∪ B₂) = crossEdges G A B₁ + crossEdges G A B₂ := by
  rw [crossEdges_comm, crossEdges_union_left G hdisj, crossEdges_comm G B₁, crossEdges_comm G B₂]

lemma crossEdges_empty_left (B : Finset (Fin N)) : crossEdges G ∅ B = 0 := by
  simp [crossEdges]

lemma crossEdges_empty_right (A : Finset (Fin N)) : crossEdges G A ∅ = 0 := by
  rw [crossEdges_comm]; simp [crossEdges]

lemma crossEdges_singleton_left (x : Fin N) (B : Finset (Fin N)) :
    crossEdges G {x} B = degIn G B x := by
  simp [crossEdges]

lemma crossEdges_singleton_right (A : Finset (Fin N)) (x : Fin N) :
    crossEdges G A {x} = degIn G A x := by
  rw [crossEdges_comm, crossEdges_singleton_left]

lemma twiceEdges_eq_zero_of_isIndep {A : Finset (Fin N)} (hA : IsIndep G A) :
    twiceEdges G A = 0 := by
  unfold twiceEdges
  apply Finset.sum_eq_zero
  intro x hx
  exact degIn_eq_zero_of_isIndep G hA hx

lemma even_twiceEdges (A : Finset (Fin N)) : Even (twiceEdges G A) := by
  induction A using Finset.induction_on with
  | empty => simp [twiceEdges]
  | @insert x A hx ih =>
    unfold twiceEdges
    rw [Finset.sum_insert hx]
    have hself : degIn G (insert x A) x = degIn G A x := by
      rw [degIn_insert_of_notMem G hx]
      simp
    have hrest : ∑ y ∈ A, degIn G (insert x A) y =
        twiceEdges G A + degIn G A x := by
      unfold twiceEdges
      calc ∑ y ∈ A, degIn G (insert x A) y
          = ∑ y ∈ A, (degIn G A y + if G.Adj y x then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro y _
              exact degIn_insert_of_notMem G hx
        _ = (∑ y ∈ A, degIn G A y) + ∑ y ∈ A, (if G.Adj y x then 1 else 0) :=
              Finset.sum_add_distrib
        _ = (∑ y ∈ A, degIn G A y) + degIn G A x := by
              congr 1
              unfold degIn nbrsIn
              rw [Finset.card_filter]
              apply Finset.sum_congr rfl
              intro y _
              by_cases h : G.Adj x y
              · simp [h, h.symm]
              · have h' : ¬ G.Adj y x := fun hyx => h hyx.symm
                simp [h, h']
    rw [hself, hrest]
    rcases ih with ⟨m, hm⟩
    exact ⟨m + degIn G A x, by omega⟩

lemma two_mul_internalEdges (A : Finset (Fin N)) :
    2 * internalEdges G A = twiceEdges G A := by
  rcases even_twiceEdges G A with ⟨m, hm⟩
  unfold internalEdges
  omega

lemma crossEdges_add_twiceEdges {V A : Finset (Fin N)} (hAV : A ⊆ V) :
    crossEdges G A (V \ A) + twiceEdges G A = ∑ x ∈ A, degIn G V x := by
  unfold crossEdges twiceEdges
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact degIn_sdiff G hAV x

/-- Moving a subset `U ⊆ A` to `B` (disjoint from `A`): exact crossing-edge change formula
when `U` is independent (first step of Lemma 2.4). -/
lemma crossEdges_move_indep {A B U : Finset (Fin N)} (hdisj : Disjoint A B) (hUA : U ⊆ A)
    (hU : IsIndep G U) :
    (crossEdges G (A \ U) (B ∪ U) : ℤ) - (crossEdges G A B : ℤ) =
      ∑ x ∈ U, (2 * (degIn G A x : ℤ) - (degIn G (A ∪ B) x : ℤ)) := by
  have hdisj_AU_U : Disjoint (A \ U) U := Finset.sdiff_disjoint
  have hdisj_B_U : Disjoint B U := Disjoint.symm (Disjoint.mono_left hUA hdisj)
  have h1 : crossEdges G (A \ U) (B ∪ U) = crossEdges G (A \ U) B + crossEdges G (A \ U) U :=
    crossEdges_union_right G hdisj_B_U
  have h2 : crossEdges G A B = crossEdges G (A \ U) B + crossEdges G U B := by
    have hUeq : (A \ U) ∪ U = A := Finset.sdiff_union_of_subset hUA
    conv_lhs => rw [← hUeq]
    exact crossEdges_union_left G hdisj_AU_U
  have h3 : crossEdges G (A \ U) U = ∑ x ∈ U, degIn G A x := by
    rw [crossEdges_comm]
    unfold crossEdges
    apply Finset.sum_congr rfl
    intro x hx
    have hdeg := degIn_sdiff G hUA x
    have hz := degIn_eq_zero_of_isIndep G hU hx
    omega
  have h4 : crossEdges G U B = ∑ x ∈ U, degIn G B x := rfl
  have h5 : ∀ x ∈ U, (degIn G (A ∪ B) x : ℤ) = (degIn G A x : ℤ) + (degIn G B x : ℤ) := by
    intro x _
    have := degIn_union_disjoint G hdisj x
    omega
  rw [h1, h2, h3, h4]
  push_cast
  have hsub : (∑ x ∈ U, (degIn G A x : ℤ)) - (∑ x ∈ U, (degIn G B x : ℤ)) =
      ∑ x ∈ U, (2 * (degIn G A x : ℤ) - (degIn G (A ∪ B) x : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have := h5 x hx
    omega
  linarith

lemma card_closedNbrsIn_singleton_le {V : Finset (Fin N)} {x : Fin N} (hx : x ∈ V) :
    (closedNbrsIn G V {x}).card = degIn G V x + 1 := by
  have heq : closedNbrsIn G V {x} = insert x (nbrsIn G V x) := by
    ext y
    simp only [closedNbrsIn, nbrsIn, mem_filter, mem_singleton, mem_insert, exists_eq_left]
    constructor
    · rintro ⟨hyV, rfl | hxy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hyV, hxy⟩
    · rintro (rfl | ⟨hyV, hxy⟩)
      · exact ⟨hx, Or.inl rfl⟩
      · exact ⟨hyV, Or.inr hxy⟩
  rw [heq, Finset.card_insert_of_notMem]
  · rfl
  · simp [nbrsIn]

lemma card_closedNbrsIn_le_sum {V S : Finset (Fin N)} (hSV : S ⊆ V) :
    (closedNbrsIn G V S).card ≤ ∑ x ∈ S, (degIn G V x + 1) := by
  have hsub : closedNbrsIn G V S ⊆ S.biUnion (fun x => closedNbrsIn G V {x}) := by
    intro y hy
    simp only [closedNbrsIn, mem_filter, mem_biUnion, mem_singleton, exists_eq_left] at hy ⊢
    rcases hy.2 with hyS | ⟨x, hxS, hxy⟩
    · exact ⟨y, hyS, hy.1, Or.inl rfl⟩
    · exact ⟨x, hxS, hy.1, Or.inr hxy⟩
  calc (closedNbrsIn G V S).card
      ≤ (S.biUnion (fun x => closedNbrsIn G V {x})).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, (closedNbrsIn G V {x}).card := Finset.card_biUnion_le
    _ = ∑ x ∈ S, (degIn G V x + 1) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact card_closedNbrsIn_singleton_le G (hSV hx)

lemma closedNbrsIn_mono_right {V S₁ S₂ : Finset (Fin N)} (h : S₁ ⊆ S₂) :
    closedNbrsIn G V S₁ ⊆ closedNbrsIn G V S₂ := by
  intro y hy
  simp only [closedNbrsIn, mem_filter] at hy ⊢
  refine ⟨hy.1, ?_⟩
  rcases hy.2 with hy1 | ⟨x, hx1, hxy⟩
  · exact Or.inl (h hy1)
  · exact Or.inr ⟨x, h hx1, hxy⟩

lemma closedNbrsIn_union_right (V S₁ S₂ : Finset (Fin N)) :
    closedNbrsIn G V (S₁ ∪ S₂) = closedNbrsIn G V S₁ ∪ closedNbrsIn G V S₂ := by
  ext y
  simp only [closedNbrsIn, mem_filter, mem_union]
  constructor
  · rintro ⟨hyV, (h1 | h2) | ⟨x, hx1 | hx2, hxy⟩⟩
    · exact Or.inl ⟨hyV, Or.inl h1⟩
    · exact Or.inr ⟨hyV, Or.inl h2⟩
    · exact Or.inl ⟨hyV, Or.inr ⟨x, hx1, hxy⟩⟩
    · exact Or.inr ⟨hyV, Or.inr ⟨x, hx2, hxy⟩⟩
  · rintro (⟨hyV, h1 | ⟨x, hx1, hxy⟩⟩ | ⟨hyV, h2 | ⟨x, hx2, hxy⟩⟩)
    · exact ⟨hyV, Or.inl (Or.inl h1)⟩
    · exact ⟨hyV, Or.inr ⟨x, Or.inl hx1, hxy⟩⟩
    · exact ⟨hyV, Or.inl (Or.inr h2)⟩
    · exact ⟨hyV, Or.inr ⟨x, Or.inr hx2, hxy⟩⟩

/-! ### 3. Lemma 2.1 (`lem:greedy`) -/

/-- Part 1 of Lemma 2.1: In a graph satisfying the `j`-bound, vertices of degree `≥ j`
form an independent set. -/
lemma isIndep_high_of_strictOre {V : Finset (Fin N)} {j : ℕ}
    (hOre : HasStrictOreOn G V j) :
    IsIndep G (V.filter (fun x => j ≤ degIn G V x)) := by
  intro x hx y hy hxy
  simp only [mem_filter] at hx hy
  have hsum := hOre x hx.1 y hy.1 hxy
  have hx1 : 1 ≤ degIn G V x := Finset.card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hy.1, hxy⟩⟩
  have h1 := hx.2
  have h2 := hy.2
  omega

/-- Every vertex in a strict `1`-bound subset has degree `0` (so the whole set is independent). -/
lemma isIndep_of_strictOre_one {V : Finset (Fin N)} (hOre : HasStrictOreOn G V 1) :
    IsIndep G V := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ degIn G V x := Finset.card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hy, hxy⟩⟩
  have hy1 : 1 ≤ degIn G V y := Finset.card_pos.mpr ⟨x, (mem_nbrsIn G).mpr ⟨hx, hxy.symm⟩⟩
  have hsum := hOre x hx y hy hxy
  omega

/-- Part 2 of Lemma 2.1: Every nonempty induced subgraph of a `j`-bound graph (`j ≥ 1`)
has a vertex of degree at most `j - 1`. -/
lemma exists_low_deg_of_strictOre {V U : Finset (Fin N)} {j : ℕ} (hj : 1 ≤ j)
    (hOre : HasStrictOreOn G V j) (hUV : U ⊆ V) (hU : U.Nonempty) :
    ∃ x ∈ U, degIn G U x ≤ j - 1 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := hU
  have hdx : 1 ≤ degIn G U x := by have := h x hx; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hdx
  rw [mem_nbrsIn] at hy
  have h1 := h x hx
  have h2 := h y hy.1
  have hOreU := hasStrictOreOn_mono G hUV hOre
  have hsum := hOreU x hx y hy.1 hy.2
  omega

/-- Deterministic selection of a minimum-degree vertex in `U` (first in increasing `Fin N` order). -/
def minDegVertex (U : Finset (Fin N)) (hU : U.Nonempty) : Fin N :=
  let L := U.sort (· ≤ ·)
  have hL : L ≠ [] := by
    intro hemp
    obtain ⟨x, hx⟩ := hU
    have : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hx
    simp [hemp] at this
  L.foldl (fun best v => if degIn G U v < degIn G U best then v else best) (L.head hL)

lemma minDegVertex_mem (U : Finset (Fin N)) (hU : U.Nonempty) :
    minDegVertex G U hU ∈ U := by
  unfold minDegVertex
  set L := U.sort (· ≤ ·)
  have hL : L ≠ [] := by
    intro hemp
    obtain ⟨x, hx⟩ := hU
    have : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hx
    simp [hemp] at this
  have hfold : ∀ (l : List (Fin N)) (acc : Fin N),
      acc ∈ U → (∀ z ∈ l, z ∈ U) →
      l.foldl (fun best v => if degIn G U v < degIn G U best then v else best) acc ∈ U := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons a t ih =>
      intro acc hacc hall
      simp only [List.foldl_cons]
      apply ih
      · split_ifs
        · exact hall a (by simp)
        · exact hacc
      · intro z hz; exact hall z (by simp [hz])
  apply hfold
  · exact (Finset.mem_sort (· ≤ ·)).mp (List.head_mem hL)
  · intro z hz; exact (Finset.mem_sort (· ≤ ·)).mp hz

lemma minDegVertex_le (U : Finset (Fin N)) (hU : U.Nonempty) :
    ∀ z ∈ U, degIn G U (minDegVertex G U hU) ≤ degIn G U z := by
  unfold minDegVertex
  set L := U.sort (· ≤ ·)
  have hL : L ≠ [] := by
    intro hemp
    obtain ⟨x, hx⟩ := hU
    have : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hx
    simp [hemp] at this
  have hfold_le : ∀ (l : List (Fin N)) (acc : Fin N),
      degIn G U (l.foldl (fun best v => if degIn G U v < degIn G U best then v else best) acc) ≤
        degIn G U acc ∧
      ∀ z ∈ l,
        degIn G U (l.foldl (fun best v => if degIn G U v < degIn G U best then v else best) acc) ≤
          degIn G U z := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons]
      split_ifs with hlt
      · obtain ⟨h1, h2⟩ := ih a
        refine ⟨le_trans h1 (le_of_lt hlt), fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact h1
        · exact h2 z hz'
      · obtain ⟨h1, h2⟩ := ih acc
        refine ⟨h1, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_trans h1 (Nat.le_of_not_lt hlt)
        · exact h2 z hz'
  intro z hz
  have hzL : z ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hz
  exact (hfold_le L (L.head hL)).2 z hzL

/-- Computable greedy independent set selection (Lemma 2.1, Part 3).
Returns an independent subset of `U` of size `t` whenever `U.card > j * (t - 1)`. -/
def greedyIndep (U : Finset (Fin N)) : ℕ → Finset (Fin N)
  | 0 => ∅
  | t + 1 =>
    if hU : U.Nonempty then
      let x := minDegVertex G U hU
      insert x (greedyIndep (U \ closedNbrsIn G U {x}) t)
    else ∅

/-- Correctness of `greedyIndep` (Lemma 2.1): from `U ⊆ V` with `HasStrictOreOn G V j`,
`j ≥ 1`, and `U.card > j * (t - 1)` (for `t ≥ 1`), `greedyIndep G U t` is an independent
subset of `U` of size `t`. -/
lemma greedyIndep_spec {V : Finset (Fin N)} {j : ℕ} (hj : 1 ≤ j)
    (hOre : HasStrictOreOn G V j) :
    ∀ (t : ℕ) (U : Finset (Fin N)),
      U ⊆ V →
      (t = 0 ∨ j * (t - 1) < U.card) →
      greedyIndep G U t ⊆ U ∧
      (greedyIndep G U t).card = t ∧
      IsIndep G (greedyIndep G U t) := by
  intro t
  induction t with
  | zero =>
    intro U _ _
    simp [greedyIndep, IsIndep]
  | succ t ih =>
    intro U hUV hcard
    have hgt : j * t < U.card := by
      rcases hcard with h0 | hgt
      · omega
      · simpa using hgt
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    set x := minDegVertex G U hU
    have hxU : x ∈ U := minDegVertex_mem G U hU
    obtain ⟨w, hwU, hdw⟩ := exists_low_deg_of_strictOre G hj hOre hUV hU
    have hdx : degIn G U x ≤ j - 1 := le_trans (minDegVertex_le G U hU w hwU) hdw
    set U' := U \ closedNbrsIn G U {x}
    have hU'sub : U' ⊆ U := Finset.sdiff_subset
    have hU'V : U' ⊆ V := Subset.trans hU'sub hUV
    have hcl_card : (closedNbrsIn G U {x}).card ≤ j := by
      rw [card_closedNbrsIn_singleton_le G hxU]; omega
    have hcl_sub : closedNbrsIn G U {x} ⊆ U := Finset.filter_subset _ U
    have hU'_card : U'.card = U.card - (closedNbrsIn G U {x}).card :=
      Finset.card_sdiff_of_subset hcl_sub
    have hcard' : t = 0 ∨ j * (t - 1) < U'.card := by
      by_cases ht : t = 0
      · exact Or.inl ht
      · right
        have hmul : j * (t - 1) + j = j * t := by
          cases t with
          | zero => contradiction
          | succ t' => simp [Nat.mul_succ]
        omega
    obtain ⟨hsub', hsz', hind'⟩ := ih U' hU'V hcard'
    have hx_notMem_U' : x ∉ U' := by
      intro hx'
      have hnot := (Finset.mem_sdiff.mp hx').2
      exact hnot (Finset.mem_filter.mpr ⟨hxU, Or.inl (Finset.mem_singleton_self x)⟩)
    have hx_notMem : x ∉ greedyIndep G U' t := fun h => hx_notMem_U' (hsub' h)
    have hx_no_adj : ∀ y ∈ greedyIndep G U' t, ¬ G.Adj x y := by
      intro y hy hadj
      have hyU' : y ∈ U' := hsub' hy
      simp only [U', mem_sdiff, closedNbrsIn, mem_filter, mem_singleton, exists_eq_left] at hyU'
      exact hyU'.2 ⟨hyU'.1, Or.inr hadj⟩
    have heq : greedyIndep G U (t + 1) = insert x (greedyIndep G U' t) := by
      simp [greedyIndep, hU, x, U']
    rw [heq]
    refine ⟨Finset.insert_subset hxU (Subset.trans hsub' hU'sub), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx_notMem, hsz']
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact G.loopless.irrefl _ hab
      · exact hx_no_adj b hb' hab
      · exact hx_no_adj a ha' hab.symm
      · exact hind' a ha' b hb' hab

end SubsetGraph

/-! ### 4. Lemma 2.2 (`lem:padding`) -/

/-- Padded order parameters `(N, s)` for `n` vertices and `k` colors (`1 ≤ k < n`):
`s = ⌈n/k⌉ = (n + k - 1) / k`, `N = k * s`. -/
def padSize (n k : ℕ) : ℕ :=
  k * ((n + k - 1) / k)

/-- Padded graph on `Fin N` (`N ≥ n`): copies `G` on vertices `< n` and places a disjoint
clique on the padding vertices `≥ n`. -/
def paddedGraph {n N : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin N) where
  Adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else False
    else
      if _hv : v.val < n then False else u ≠ v
  symm := ⟨fun u v h => by
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, ↓reduceDIte] at h ⊢; exact h.symm
    · simp only [hu, hv, ↓reduceDIte] at h
    · simp only [hu, hv, ↓reduceDIte] at h
    · simp only [hu, hv, ↓reduceDIte] at h ⊢; exact Ne.symm h⟩
  loopless := ⟨fun u h => by
    by_cases hu : u.val < n
    · simp only [hu, ↓reduceDIte] at h; exact G.loopless.irrefl _ h
    · simp only [hu, ↓reduceDIte] at h; exact h rfl⟩

instance instDecidableRelPaddedGraph {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : DecidableRel (paddedGraph (N := N) G).Adj := fun u v => by
  unfold paddedGraph
  dsimp only
  split_ifs
  · infer_instance
  · exact isFalse id
  · exact isFalse id
  · infer_instance

lemma paddedGraph_adj_lt_lt {n N : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin N}
    (hu : u.val < n) (hv : v.val < n) :
    (paddedGraph (N := N) G).Adj u v ↔ G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
  show (if hu' : u.val < n then
      if hv' : v.val < n then G.Adj ⟨u.val, hu'⟩ ⟨v.val, hv'⟩ else False
    else if _ : v.val < n then False else u ≠ v) ↔ G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
  simp [hu, hv]

lemma paddedGraph_adj_lt_ge {n N : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin N}
    (hu : u.val < n) (hv : ¬ v.val < n) :
    ¬ (paddedGraph (N := N) G).Adj u v := by
  show ¬ (if hu' : u.val < n then
      if hv' : v.val < n then G.Adj ⟨u.val, hu'⟩ ⟨v.val, hv'⟩ else False
    else if _ : v.val < n then False else u ≠ v)
  simp [hu, hv]

lemma paddedGraph_adj_ge_lt {n N : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin N}
    (hu : ¬ u.val < n) (hv : v.val < n) :
    ¬ (paddedGraph (N := N) G).Adj u v := by
  show ¬ (if hu' : u.val < n then
      if hv' : v.val < n then G.Adj ⟨u.val, hu'⟩ ⟨v.val, hv'⟩ else False
    else if _ : v.val < n then False else u ≠ v)
  simp [hu, hv]

lemma paddedGraph_adj_ge_ge {n N : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin N}
    (hu : ¬ u.val < n) (hv : ¬ v.val < n) :
    (paddedGraph (N := N) G).Adj u v ↔ u ≠ v := by
  show (if hu' : u.val < n then
      if hv' : v.val < n then G.Adj ⟨u.val, hu'⟩ ⟨v.val, hv'⟩ else False
    else if _ : v.val < n then False else u ≠ v) ↔ u ≠ v
  simp [hu, hv]

lemma padSize_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    let s := (n + k - 1) / k
    let N := k * s
    n ≤ N ∧ N < n + k ∧ N < 2 * n ∧ 2 ≤ s := by
  intro s N
  have hdiv : k * s + (n + k - 1) % k = n + k - 1 := Nat.div_add_mod (n + k - 1) k
  have hmod : (n + k - 1) % k < k := Nat.mod_lt (n + k - 1) (by omega : 0 < k)
  have hle : n ≤ N := by omega
  have hlt1 : N < n + k := by omega
  have hlt2 : N < 2 * n := by omega
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs1 : s ≤ 1 := by omega
    have : N ≤ k := by
      calc N = k * s := rfl
        _ ≤ k * 1 := Nat.mul_le_mul_left k hs1
        _ = k := Nat.mul_one k
    omega
  exact ⟨hle, hlt1, hlt2, hs2⟩

lemma paddedGraph_degree_lt {n N : ℕ} (hnN : n ≤ N) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u : Fin N) (hu : u.val < n) :
    (paddedGraph (N := N) G).degree u = G.degree ⟨u.val, hu⟩ := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hlt_of_mem : ∀ v ∈ (paddedGraph (N := N) G).neighborFinset u, v.val < n := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    by_contra hge
    exact paddedGraph_adj_lt_ge G hu hge hv
  refine Finset.card_bij (fun v hv => ⟨v.val, hlt_of_mem v hv⟩) ?_ ?_ ?_
  · intro v hv
    have hv_lt := hlt_of_mem v hv
    rw [SimpleGraph.mem_neighborFinset] at hv ⊢
    exact (paddedGraph_adj_lt_lt G hu hv_lt).mp hv
  · intro v₁ _ v₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨⟨w.val, Nat.lt_of_lt_of_le w.isLt hnN⟩, ?_, Fin.ext rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact (paddedGraph_adj_lt_lt G hu w.isLt).mpr hw

lemma paddedGraph_degree_ge {n N : ℕ} (hnN : n ≤ N) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u : Fin N) (hu : ¬ u.val < n) :
    (paddedGraph (N := N) G).degree u = N - n - 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (paddedGraph (N := N) G).neighborFinset u =
      (Finset.univ.filter (fun v : Fin N => ¬ v.val < n)).erase u := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter]
    by_cases hv : v.val < n
    · constructor
      · intro h; exact False.elim (paddedGraph_adj_ge_lt G hu hv h)
      · intro h; exact False.elim (h.2.2 hv)
    · rw [paddedGraph_adj_ge_ge G hu hv]
      exact ⟨fun h => ⟨Ne.symm h, Finset.mem_univ v, hv⟩, fun h => Ne.symm h.1⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)]
  have hpart : (Finset.univ.filter (fun v : Fin N => v.val < n)).card +
      (Finset.univ.filter (fun v : Fin N => ¬ v.val < n)).card = N := by
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun v => v.val < n)
  have hlt_card : (Finset.univ.filter (fun v : Fin N => v.val < n)).card = n := by
    conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
    refine Finset.card_bij (fun v hv => (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : Fin n)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro w _
      exact ⟨⟨w.val, Nat.lt_of_lt_of_le w.isLt hnN⟩, by simp [w.isLt], Fin.ext rfl⟩
  omega

/-- Lemma 2.2 (Padding preserves the strict `k`-bound). -/
lemma paddedGraph_hasOre {n N k : ℕ} (hnN : n ≤ N) (hpad : N - n < k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * k - 1)) :
    HasOreDegreeLe (paddedGraph (N := N) G) (2 * k - 1) := by
  intro u v huv
  by_cases hu : u.val < n <;> by_cases hv : v.val < n
  · rw [paddedGraph_degree_lt hnN G u hu, paddedGraph_degree_lt hnN G v hv]
    exact hOre _ _ ((paddedGraph_adj_lt_lt G hu hv).mp huv)
  · exact False.elim (paddedGraph_adj_lt_ge G hu hv huv)
  · exact False.elim (paddedGraph_adj_ge_lt G hu hv huv)
  · rw [paddedGraph_degree_ge hnN G u hu, paddedGraph_degree_ge hnN G v hv]
    omega

/-- Lemma 2.2 (Unpadding an equal `k`-coloring of the padded graph gives an equitable
`k`-coloring of `G`). -/
lemma unpad_coloring_equitable {n N k s : ℕ} (hnN : n ≤ N)
    (G : SimpleGraph (Fin n)) (c : Fin N → Fin k)
    (hprop : IsProperColoring (paddedGraph (N := N) G) k c)
    (heq : ∀ i : Fin k, (colorClass c i).card = s) :
    IsEquitableColoring G k (fun u => c ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnN⟩) := by
  set c' : Fin n → Fin k := fun u => c ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnN⟩
  refine ⟨?_, ?_⟩
  · intro u v huv
    apply hprop ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnN⟩ ⟨v.val, Nat.lt_of_lt_of_le v.isLt hnN⟩
    exact (paddedGraph_adj_lt_lt (N := N) G (u := ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnN⟩)
      (v := ⟨v.val, Nat.lt_of_lt_of_le v.isLt hnN⟩) u.isLt v.isLt).mpr huv
  · have hcard_bounds : ∀ i : Fin k, s - 1 ≤ (colorClass c' i).card ∧ (colorClass c' i).card ≤ s := by
      intro i
      set A := (colorClass c i).filter (fun v : Fin N => v.val < n)
      set B := (colorClass c i).filter (fun v : Fin N => ¬ v.val < n)
      have hAB : A.card + B.card = s := by
        rw [← heq i]
        exact Finset.card_filter_add_card_filter_not _
      have hA_eq : A.card = (colorClass c' i).card := by
        refine Finset.card_bij (fun v hv => (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : Fin n)) ?_ ?_ ?_
        · intro v hv
          have hv1 := (Finset.mem_filter.mp hv).1
          simp only [colorClass, mem_filter, mem_univ, true_and, c'] at hv1 ⊢
          exact hv1
        · intro _ _ _ _ heq'; exact Fin.ext (Fin.mk.inj heq')
        · intro w hw
          simp only [colorClass, mem_filter, mem_univ, true_and, c'] at hw
          refine ⟨⟨w.val, Nat.lt_of_lt_of_le w.isLt hnN⟩, ?_, Fin.ext rfl⟩
          simp only [A, colorClass, mem_filter, mem_univ, true_and]
          exact ⟨hw, w.isLt⟩
      have hB_le : B.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro x hx y hy
        by_contra hne
        simp only [B, colorClass, mem_filter, mem_univ, true_and] at hx hy
        have hadj : (paddedGraph (N := N) G).Adj x y :=
          (paddedGraph_adj_ge_ge G hx.2 hy.2).mpr hne
        exact hprop x y hadj (hx.1.trans hy.1.symm)
      omega
    intro i j
    have hi := hcard_bounds i
    have hj := hcard_bounds j
    omega

/-- Direct coloring when `n ≤ k`: assign each vertex `u : Fin n` its own color `⟨u.val, _⟩`. -/
lemma direct_coloring_equitable {n k : ℕ} (hnk : n ≤ k) (G : SimpleGraph (Fin n)) :
    IsEquitableColoring G k (fun u : Fin n => ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnk⟩) := by
  set c : Fin n → Fin k := fun u => ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnk⟩
  refine ⟨?_, ?_⟩
  · intro u v huv heq
    have : u = v := Fin.ext (Fin.mk.inj heq)
    exact G.loopless.irrefl u (this ▸ huv)
  · intro i j
    have hle : (colorClass c i).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      simp only [colorClass, mem_filter, mem_univ, true_and, c] at hx hy
      have h1 : x.val = i.val := congrArg Fin.val hx
      have h2 : y.val = i.val := congrArg Fin.val hy
      exact Fin.ext (h1.trans h2.symm)
    omega

/-! ### 5. Proposition 1.6 (`prop:sharp`, Sharpness) -/

lemma completeGraph_connected {m : ℕ} (hm : 1 ≤ m) :
    (completeGraph (Fin m)).Connected := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable h

lemma completeGraph_hasOre (k : ℕ) :
    HasOreDegreeLe (completeGraph (Fin (k + 1))) (2 * k) := by
  classical
  have hdeg : ∀ u : Fin (k + 1), (completeGraph (Fin (k + 1))).degree u = k := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : (completeGraph (Fin (k + 1))).neighborFinset u = Finset.univ.erase u := by
      ext v
      simp [ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  intro u v _
  rw [hdeg u, hdeg v]
  omega

lemma completeGraph_not_equitablyColorable (k : ℕ) :
    ¬ EquitablyColorable (completeGraph (Fin (k + 1))) k := by
  rintro ⟨c, hprop, _⟩
  have hinj : Function.Injective c := by
    intro u v heq
    by_contra hne
    exact hprop u v hne heq
  have hle := Fintype.card_le_of_injective c hinj
  simp [Fintype.card_fin] at hle

lemma completeBipartiteGraph_connected {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).Connected := by
  have : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl ⟨0, ha⟩⟩
  refine ⟨fun u v => ?_⟩
  match u, v with
  | Sum.inl x, Sum.inr y =>
    exact SimpleGraph.Adj.reachable (by simp [completeBipartiteGraph])
  | Sum.inr x, Sum.inl y =>
    exact SimpleGraph.Adj.reachable (by simp [completeBipartiteGraph])
  | Sum.inl x, Sum.inl y =>
    exact (SimpleGraph.Adj.reachable (show (completeBipartiteGraph (Fin a) (Fin b)).Adj
        (Sum.inl x) (Sum.inr ⟨0, hb⟩) by simp [completeBipartiteGraph])).trans
      (SimpleGraph.Adj.reachable (show (completeBipartiteGraph (Fin a) (Fin b)).Adj
        (Sum.inr ⟨0, hb⟩) (Sum.inl y) by simp [completeBipartiteGraph]))
  | Sum.inr x, Sum.inr y =>
    exact (SimpleGraph.Adj.reachable (show (completeBipartiteGraph (Fin a) (Fin b)).Adj
        (Sum.inr x) (Sum.inl ⟨0, ha⟩) by simp [completeBipartiteGraph])).trans
      (SimpleGraph.Adj.reachable (show (completeBipartiteGraph (Fin a) (Fin b)).Adj
        (Sum.inl ⟨0, ha⟩) (Sum.inr y) by simp [completeBipartiteGraph]))

lemma completeBipartiteGraph_degree_inl {a b : ℕ} (x : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).degree (Sum.inl x) = b := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (completeBipartiteGraph (Fin a) (Fin b)).neighborFinset (Sum.inl x) =
      Finset.univ.image Sum.inr := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    cases v with
    | inl z => simp [completeBipartiteGraph]
    | inr y => simp [completeBipartiteGraph]
  rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

lemma completeBipartiteGraph_degree_inr {a b : ℕ} (y : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).degree (Sum.inr y) = a := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (completeBipartiteGraph (Fin a) (Fin b)).neighborFinset (Sum.inr y) =
      Finset.univ.image Sum.inl := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    cases v with
    | inl x => simp [completeBipartiteGraph]
    | inr z => simp [completeBipartiteGraph]
  rw [heq, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

lemma completeBipartiteGraph_hasOre {k m : ℕ} (hm : m ≤ 2 * k) :
    HasOreDegreeLe (completeBipartiteGraph (Fin m) (Fin (2 * k - m))) (2 * k) := by
  intro u v huv
  cases u with
  | inl x =>
    cases v with
    | inl _ => simp [completeBipartiteGraph] at huv
    | inr y =>
      rw [completeBipartiteGraph_degree_inl, completeBipartiteGraph_degree_inr]
      omega
  | inr y =>
    cases v with
    | inr _ => simp [completeBipartiteGraph] at huv
    | inl x =>
      rw [completeBipartiteGraph_degree_inr, completeBipartiteGraph_degree_inl]
      omega

lemma completeBipartiteGraph_not_equitablyColorable {k m : ℕ} (hk : 1 ≤ k)
    (hm_odd : Odd m) (hm_lt : m < 2 * k) :
    ¬ EquitablyColorable (completeBipartiteGraph (Fin m) (Fin (2 * k - m))) k := by
  rintro ⟨c, hprop, heq⟩
  have hfc := (isEquitableColoring_iff_floorCeil _ hk c).mp ⟨hprop, heq⟩
  have hcardV : Fintype.card (Fin m ⊕ Fin (2 * k - m)) = 2 * k := by
    simp [Fintype.card_sum, Fintype.card_fin]
    omega
  have hall2 : ∀ i : Fin k, (colorClass c i).card = 2 := by
    intro i
    have h := hfc.2 i
    rw [hcardV] at h
    have hdiv1 : 2 * k / k = 2 := Nat.mul_div_left 2 (by omega)
    have hdiv2 : (2 * k + k - 1) / k = 2 := by
      have h1 : 2 * k + k - 1 = k * 2 + (k - 1) := by omega
      rw [h1, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt (by omega : k - 1 < k)]
    omega
  set L : Finset (Fin m ⊕ Fin (2 * k - m)) := Finset.univ.image Sum.inl
  have hLcard : L.card = m := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hsumL : ∑ i : Fin k, (colorClass c i ∩ L).card = m := by
    have hpart : (Finset.univ : Finset (Fin k)).biUnion (fun i => colorClass c i ∩ L) = L := by
      ext v
      simp only [mem_biUnion, mem_univ, true_and, mem_inter, colorClass, mem_filter]
      exact ⟨fun ⟨_, _, hvL⟩ => hvL, fun hvL => ⟨c v, rfl, hvL⟩⟩
    calc ∑ i : Fin k, (colorClass c i ∩ L).card
        = ((Finset.univ : Finset (Fin k)).biUnion (fun i => colorClass c i ∩ L)).card := by
            symm
            apply Finset.card_biUnion
            intro i _ j _ hij
            show Disjoint (colorClass c i ∩ L) (colorClass c j ∩ L)
            rw [Finset.disjoint_left]
            intro v hvi hvj
            simp only [mem_inter, colorClass, mem_filter, mem_univ, true_and] at hvi hvj
            exact hij (hvi.1.symm.trans hvj.1)
      _ = L.card := by rw [hpart]
      _ = m := hLcard
  have heven_term : ∀ i : Fin k, Even (colorClass c i ∩ L).card := by
    intro i
    by_cases hne : (colorClass c i ∩ L).Nonempty
    · obtain ⟨v, hv⟩ := hne
      simp only [mem_inter, colorClass, mem_filter, mem_univ, true_and] at hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv.2
      have hsub : colorClass c i ⊆ L := by
        intro w hw
        simp only [colorClass, mem_filter, mem_univ, true_and] at hw
        cases w with
        | inl x' => exact Finset.mem_image.mpr ⟨x', Finset.mem_univ _, rfl⟩
        | inr y =>
          exfalso
          exact hprop (Sum.inl x) (Sum.inr y) (by simp [completeBipartiteGraph])
            (hv.1.trans hw.symm)
      rw [Finset.inter_eq_left.mpr hsub, hall2 i]
      exact ⟨1, rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact ⟨0, rfl⟩
  have hm_even : Even m := by
    rw [← hsumL]
    have hsum_even : ∀ s : Finset (Fin k),
        (∀ i ∈ s, Even (colorClass c i ∩ L).card) →
        Even (∑ i ∈ s, (colorClass c i ∩ L).card) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, rfl⟩
      | @insert a t ha ih =>
        intro hall
        rw [Finset.sum_insert ha]
        exact Even.add (hall a (mem_insert_self a t))
          (ih (fun i hi => hall i (mem_insert_of_mem hi)))
    exact hsum_even Finset.univ (fun i _ => heven_term i)
  rcases hm_odd with ⟨a, ha⟩
  rcases hm_even with ⟨b, hb⟩
  omega

lemma star_isTree (k : ℕ) (hk : 1 ≤ k) :
    (completeBipartiteGraph (Fin 1) (Fin (2 * k - 1))).IsTree := by
  refine ⟨completeBipartiteGraph_connected (by omega) (by omega), ?_⟩
  intro u p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hstep : ∀ a b : Fin 1 ⊕ Fin (2 * k - 1),
      (completeBipartiteGraph (Fin 1) (Fin (2 * k - 1))).Adj a b →
      (a = Sum.inl 0 ∧ b.isRight) ∨ (a.isRight ∧ b = Sum.inl 0) := by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl _ => simp [completeBipartiteGraph] at hab
      | inr y =>
        left
        exact ⟨congrArg Sum.inl (Subsingleton.elim x 0), rfl⟩
    | inr x =>
      cases b with
      | inr _ => simp [completeBipartiteGraph] at hab
      | inl y =>
        right
        exact ⟨rfl, congrArg Sum.inl (Subsingleton.elim y 0)⟩
  cases p with
  | nil => simp at hlen
  | cons h1 p1 =>
    rename_i v1
    cases p1 with
    | nil => simp at hlen
    | cons h2 p2 =>
      rename_i v2
      cases p2 with
      | nil => simp at hlen
      | cons h3 p3 =>
        rename_i v3
        have hnodup_tail : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
            (SimpleGraph.Walk.cons h3 p3))).support.tail.Nodup := hp.support_nodup
        rcases hstep u v1 h1 with ⟨rfl, hv1⟩ | ⟨hu_r, rfl⟩
        · rcases hstep v1 v2 h2 with ⟨hv1', _⟩ | ⟨_, rfl⟩
          · rw [hv1'] at hv1; simp at hv1
          · have hmem : Sum.inl (0 : Fin 1) ∈ p3.support := SimpleGraph.Walk.end_mem_support p3
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
                       List.mem_cons] at hnodup_tail
            exact hnodup_tail.2.1 hmem
        · rcases hstep (Sum.inl 0) v2 h2 with ⟨_, hv2⟩ | ⟨habs, _⟩
          · rcases hstep v2 v3 h3 with ⟨hv2', _⟩ | ⟨_, rfl⟩
            · rw [hv2'] at hv2; simp at hv2
            · simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
                         List.mem_cons] at hnodup_tail
              have hmem0 : Sum.inl (0 : Fin 1) ∈ p3.support := SimpleGraph.Walk.start_mem_support p3
              exact hnodup_tail.1 (Or.inr hmem0)
          · simp at habs

/-- Complete proof of **Proposition 1.6** (`Proposition1_6_SharpnessStmt`). -/
theorem proposition1_6_sharpness : SpecGate.Proposition1_6_SharpnessStmt := by
  intro k hk
  refine ⟨⟨completeGraph_connected (by omega), completeGraph_hasOre k,
           completeGraph_not_equitablyColorable k⟩,
          fun m hm_odd hm_ge hm_lt =>
            ⟨completeBipartiteGraph_connected hm_ge (by omega),
             completeBipartiteGraph_hasOre (by omega),
             completeBipartiteGraph_not_equitablyColorable hk hm_odd hm_lt⟩,
          ⟨star_isTree k hk,
           by simp [Fintype.card_sum, Fintype.card_fin]; omega,
           completeBipartiteGraph_hasOre (by omega),
           completeBipartiteGraph_not_equitablyColorable hk ⟨0, by omega⟩ (by omega)⟩⟩

end KKMS
