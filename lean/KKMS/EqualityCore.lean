module

public import KKMS.Basic

@[expose] public section

/-!
# Equality Core Primitives: Saturation, Components, Exceptions, and Hall's `distinct` (`Section 6`)

Provides the foundational computable algorithms and exact textbook bridge lemmas for Parts II–III:
1. Subset predicates `HasOreOn`, `IsCliqueIn`, `IsAdmissibleOn`, `IsProperOn`, `IsEqualOn`,
   `IsNearOn`, `IsEquitableOn`, and graph mutation helpers (`addEdge`, `delEdge`).
2. **Lemma 6.1 (`lem:saturation`)**: admissibility is hereditary under vertex and edge deletion;
   any `K_{r+1}` or odd-shore `K_{m, 2r-m}` subgraph under `Θ ≤ 2r` is automatically an entire
   connected component; maximum degree of an admissible graph is at most `2r - 2`.
3. Computable connected components (`compOf`, `componentsOf`) and quadratic exception tests
   (`isCliqueComp`, `isOddBicliqueComp`), with exact equivalence to `KKMS.IsAdmissible`.
4. **Hall's `distinct` (`findDistinctReps`)**: computable `O(m^2 r)` Kuhn augmenting-path solver
   with both soundness and Hall completeness, plus `directListLift`.
-/

namespace KKMS

open SimpleGraph Finset

section SubsetEquality

variable {N : ℕ}

/-! ### 1. Subset Predicates, Graph Edits, and Lemma 6.1 (`lem:saturation`) -/

/-- Ore degree bound `Θ(G[V]) ≤ b` on an active vertex subset `V ⊆ Fin N`. -/
def HasOreOn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (b : ℕ) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, G.Adj u v → degIn G V u + degIn G V v ≤ b

/-- `Q` is a clique in `G`. -/
def IsCliqueIn (G : SimpleGraph (Fin N)) (Q : Finset (Fin N)) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v

/-- `G[V]` is `r`-admissible (`Θ(G[V]) ≤ 2r`, no `(r+1)`-clique, no odd-shore `K_{m, 2r-m}`). -/
def IsAdmissibleOn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) : Prop :=
  HasOreOn G V (2 * r) ∧
  (∀ Q : Finset (Fin N), Q ⊆ V → Q.card = r + 1 → ¬ IsCliqueIn G Q) ∧
  (∀ A B : Finset (Fin N), A ⊆ V → B ⊆ V → Disjoint A B →
    Odd A.card → 1 ≤ A.card → A.card < 2 * r → A.card + B.card = 2 * r →
    ¬ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)

/-- Color class of `c` restricted to `V`. -/
def colorClassOn {r : ℕ} (V : Finset (Fin N)) (c : Fin N → Fin r) (i : Fin r) : Finset (Fin N) :=
  V.filter (fun v => c v = i)

/-- Proper `r`-coloring on subset `V`. -/
def IsProperOn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, G.Adj u v → c u ≠ c v

/-- Equal `r`-coloring on subset `V`. -/
def IsEqualOn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) : Prop :=
  IsProperOn G V r c ∧ ∀ i j : Fin r, (colorClassOn V c i).card = (colorClassOn V c j).card

/-- Near `r`-coloring on subset `V`. -/
def IsNearOn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) : Prop :=
  IsProperOn G V r c ∧
    ∃ (s : ℕ) (iS iL : Fin r), iS ≠ iL ∧
      (colorClassOn V c iS).card + 1 = s ∧
      (colorClassOn V c iL).card = s + 1 ∧
      ∀ j : Fin r, j ≠ iS → j ≠ iL → (colorClassOn V c j).card = s

/-- Equitable `r`-coloring on subset `V`. -/
def IsEquitableOn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) : Prop :=
  IsProperOn G V r c ∧ ∀ i j : Fin r, (colorClassOn V c i).card ≤ (colorClassOn V c j).card + 1

lemma colorClassOn_univ {r : ℕ} (c : Fin N → Fin r) (i : Fin r) :
    colorClassOn (Finset.univ : Finset (Fin N)) c i = colorClass c i := rfl

lemma hasOreOn_univ_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (b : ℕ) :
    HasOreOn G Finset.univ b ↔ HasOreDegreeLe G b := by
  constructor
  · intro h u v huv
    rw [← degIn_univ G u, ← degIn_univ G v]
    exact h u (Finset.mem_univ u) v (Finset.mem_univ v) huv
  · intro h u _ v _ huv
    rw [degIn_univ G u, degIn_univ G v]
    exact h u v huv

lemma isProperOn_univ_iff (G : SimpleGraph (Fin N)) (r : ℕ) (c : Fin N → Fin r) :
    IsProperOn G Finset.univ r c ↔ IsProperColoring G r c := by
  constructor
  · intro h u v huv; exact h u (Finset.mem_univ u) v (Finset.mem_univ v) huv
  · intro h u _ v _ huv; exact h u v huv

lemma isEqualOn_univ_iff (G : SimpleGraph (Fin N)) (r : ℕ) (c : Fin N → Fin r) :
    IsEqualOn G Finset.univ r c ↔ IsEqualColoring G r c := by
  simp [IsEqualOn, IsEqualColoring, isProperOn_univ_iff, colorClassOn_univ]

lemma isNearOn_univ_iff (G : SimpleGraph (Fin N)) (r : ℕ) (c : Fin N → Fin r) :
    IsNearOn G Finset.univ r c ↔ IsNearColoring G r c := by
  simp [IsNearOn, IsNearColoring, isProperOn_univ_iff, colorClassOn_univ]

lemma isEquitableOn_univ_iff (G : SimpleGraph (Fin N)) (r : ℕ) (c : Fin N → Fin r) :
    IsEquitableOn G Finset.univ r c ↔ IsEquitableColoring G r c := by
  simp [IsEquitableOn, IsEquitableColoring, isProperOn_univ_iff, colorClassOn_univ]

lemma sum_colorClassOn_card {r : ℕ} (V : Finset (Fin N)) (c : Fin N → Fin r) :
    ∑ i : Fin r, (colorClassOn V c i).card = V.card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := V) (t := (Finset.univ : Finset (Fin r))) (g := c)
  simpa [colorClassOn] using h

lemma equalOn_class_card {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {r s : ℕ}
    {c : Fin N → Fin r} (hr : 1 ≤ r) (hcard : V.card = r * s) (heq : IsEqualOn G V r c)
    (i : Fin r) : (colorClassOn V c i).card = s := by
  have hsum := sum_colorClassOn_card V c
  have hconst : ∑ j : Fin r, (colorClassOn V c j).card = r * (colorClassOn V c i).card := by
    calc ∑ j : Fin r, (colorClassOn V c j).card
        = ∑ _j : Fin r, (colorClassOn V c i).card := Finset.sum_congr rfl (fun j _ => heq.2 j i)
      _ = r * (colorClassOn V c i).card := by simp
  have hmul : r * (colorClassOn V c i).card = r * s := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hmul

lemma nearOn_base_card {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {r s : ℕ}
    {c : Fin N → Fin r} (hr : 2 ≤ r) (hcard : V.card = r * s) (hnear : IsNearOn G V r c) :
    ∃ iS iL : Fin r, iS ≠ iL ∧
      (colorClassOn V c iS).card + 1 = s ∧
      (colorClassOn V c iL).card = s + 1 ∧
      ∀ j : Fin r, j ≠ iS → j ≠ iL → (colorClassOn V c j).card = s := by
  obtain ⟨_, t, iS, iL, hne, hS, hL, hrest⟩ := hnear
  have hsum := sum_colorClassOn_card V c
  have hcalc : ∑ j : Fin r, (colorClassOn V c j).card = r * t := by
    have hmemS : iS ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ iS
    have hmemL : iL ∈ (Finset.univ : Finset (Fin r)).erase iS := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ iL⟩
    rw [← Finset.add_sum_erase _ _ hmemS, ← Finset.add_sum_erase _ _ hmemL]
    have hother : ∑ j ∈ ((Finset.univ : Finset (Fin r)).erase iS).erase iL, (colorClassOn V c j).card =
        (r - 2) * t := by
      calc ∑ j ∈ ((Finset.univ : Finset (Fin r)).erase iS).erase iL, (colorClassOn V c j).card
          = ∑ _j ∈ ((Finset.univ : Finset (Fin r)).erase iS).erase iL, t :=
            Finset.sum_congr rfl (fun j hj => hrest j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              (Finset.mem_erase.mp hj).1)
        _ = (((Finset.univ : Finset (Fin r)).erase iS).erase iL).card * t := by simp
        _ = (r - 2) * t := by
            rw [Finset.card_erase_of_mem hmemL, Finset.card_erase_of_mem hmemS, Finset.card_univ, Fintype.card_fin,
                Nat.sub_sub]
    rw [hother]
    have hmul : (r - 2) * t + 2 * t = r * t := by
      have : r - 2 + 2 = r := by omega
      calc (r - 2) * t + 2 * t = (r - 2 + 2) * t := (Nat.add_mul _ _ _).symm
        _ = r * t := by rw [this]
    omega
  have hts : t = s := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (by omega : r * t = r * s)
  subst hts
  exact ⟨iS, iL, hne, hS, hL, hrest⟩

lemma degIn_mono_graph {G G' : SimpleGraph (Fin N)} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hsub : ∀ u v, G'.Adj u v → G.Adj u v) (U : Finset (Fin N)) (x : Fin N) :
    degIn G' U x ≤ degIn G U x := by
  unfold degIn nbrsIn
  exact Finset.card_le_card (fun y hy => by
    simp only [mem_filter] at hy ⊢; exact ⟨hy.1, hsub x y hy.2⟩)

lemma hasOreOn_mono_vertices {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {U V : Finset (Fin N)} {b : ℕ} (hUV : U ⊆ V) (hOre : HasOreOn G V b) :
    HasOreOn G U b := fun u hu v hv huv => by
  have h1 := degIn_mono G hUV u
  have h2 := degIn_mono G hUV v
  have h3 := hOre u (hUV hu) v (hUV hv) huv
  omega

lemma hasOreOn_mono_edges {G G' : SimpleGraph (Fin N)} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {V : Finset (Fin N)} {b : ℕ} (hsub : ∀ u v, G'.Adj u v → G.Adj u v) (hOre : HasOreOn G V b) :
    HasOreOn G' V b := fun u hu v hv huv => by
  have h1 := degIn_mono_graph hsub V u
  have h2 := degIn_mono_graph hsub V v
  have h3 := hOre u hu v hv (hsub u v huv)
  omega

/-- **Lemma 6.1 (`lem:saturation`, Vertex Deletion)**: Admissibility is hereditary under vertex deletion. -/
lemma isAdmissibleOn_mono_vertices {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {U V : Finset (Fin N)} {r : ℕ} (hUV : U ⊆ V) (hAdm : IsAdmissibleOn G V r) :
    IsAdmissibleOn G U r := by
  refine ⟨hasOreOn_mono_vertices hUV hAdm.1, ?_, ?_⟩
  · intro Q hQU hQc hcl
    exact hAdm.2.1 Q (Subset.trans hQU hUV) hQc hcl
  · intro A B hAU hBU hdisj hodd hA1 hAlt hsum hbi
    exact hAdm.2.2 A B (Subset.trans hAU hUV) (Subset.trans hBU hUV) hdisj hodd hA1 hAlt hsum hbi

/-- **Lemma 6.1 (`lem:saturation`, Edge Deletion)**: Admissibility is hereditary under edge deletion. -/
lemma isAdmissibleOn_mono_edges {G G' : SimpleGraph (Fin N)} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hsub : ∀ u v, G'.Adj u v → G.Adj u v) (hAdm : IsAdmissibleOn G V r) :
    IsAdmissibleOn G' V r := by
  refine ⟨hasOreOn_mono_edges hsub hAdm.1, ?_, ?_⟩
  · intro Q hQV hQc hcl
    exact hAdm.2.1 Q hQV hQc (fun u hu v hv hne => hsub u v (hcl u hu v hv hne))
  · intro A B hAV hBV hdisj hodd hA1 hAlt hsum hbi
    exact hAdm.2.2 A B hAV hBV hdisj hodd hA1 hAlt hsum (fun a ha b hb => hsub a b (hbi a ha b hb))

/-- Saturation of an `(r+1)`-clique under `HasOreOn G V (2 * r)`: every vertex in `Q` has
`nbrsIn G V x = Q.erase x` (so `Q` is isolated from `V \ Q`). -/
lemma clique_saturated_component {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {V Q : Finset (Fin N)} {r : ℕ} (hr : 1 ≤ r) (hOre : HasOreOn G V (2 * r))
    (hQV : Q ⊆ V) (hQc : Q.card = r + 1) (hcl : IsCliqueIn G Q) :
    ∀ x ∈ Q, nbrsIn G V x = Q.erase x := by
  have hsub : ∀ x ∈ Q, Q.erase x ⊆ nbrsIn G V x := by
    intro x hx y hy
    rw [Finset.mem_erase] at hy
    exact (mem_nbrsIn G).mpr ⟨hQV hy.2, hcl x hx y hy.2 hy.1.symm⟩
  have hge : ∀ x ∈ Q, r ≤ degIn G V x := by
    intro x hx
    have h1 := Finset.card_le_card (hsub x hx)
    rw [Finset.card_erase_of_mem hx, hQc] at h1
    exact h1
  intro x hx
  have hother : ∃ y ∈ Q, y ≠ x := by
    have hne : (Q.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx, hQc]; omega)
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
  obtain ⟨y, hyQ, hyx⟩ := hother
  have hsum := hOre x (hQV hx) y (hQV hyQ) (hcl x hx y hyQ hyx.symm)
  have hdx := hge x hx
  have hdy := hge y hyQ
  have hdx_eq : degIn G V x = r := by omega
  exact (Finset.eq_of_subset_of_card_le (hsub x hx) (by
    rw [Finset.card_erase_of_mem hx, hQc]; unfold degIn at hdx_eq; omega)).symm

/-- Saturation of a `K_{m, 2r-m}` subgraph under `HasOreOn G V (2 * r)`:
every `a ∈ A` has `nbrsIn G V a = B` and every `b ∈ B` has `nbrsIn G V b = A`. -/
lemma biclique_saturated_component {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {V A B : Finset (Fin N)} {r : ℕ} (hOre : HasOreOn G V (2 * r))
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hA1 : 1 ≤ A.card) (hB1 : 1 ≤ B.card)
    (hsum : A.card + B.card = 2 * r) (hbi : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    (∀ a ∈ A, nbrsIn G V a = B) ∧ (∀ b ∈ B, nbrsIn G V b = A) := by
  have hsubA : ∀ a ∈ A, B ⊆ nbrsIn G V a := fun a ha b hb => (mem_nbrsIn G).mpr ⟨hBV hb, hbi a ha b hb⟩
  have hsubB : ∀ b ∈ B, A ⊆ nbrsIn G V b := fun b hb a ha => (mem_nbrsIn G).mpr ⟨hAV ha, (hbi a ha b hb).symm⟩
  have hgeA : ∀ a ∈ A, B.card ≤ degIn G V a := fun a ha => Finset.card_le_card (hsubA a ha)
  have hgeB : ∀ b ∈ B, A.card ≤ degIn G V b := fun b hb => Finset.card_le_card (hsubB b hb)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  constructor
  · intro a ha
    have h1 := hOre a (hAV ha) b₀ (hBV hb₀) (hbi a ha b₀ hb₀)
    have h2 := hgeA a ha; have h3 := hgeB b₀ hb₀
    unfold degIn at h1 h2 h3
    exact (Finset.eq_of_subset_of_card_le (hsubA a ha) (by omega)).symm
  · intro b hb
    have h1 := hOre a₀ (hAV ha₀) b (hBV hb) (hbi a₀ ha₀ b hb)
    have h2 := hgeA a₀ ha₀; have h3 := hgeB b hb
    unfold degIn at h1 h2 h3
    exact (Finset.eq_of_subset_of_card_le (hsubB b hb) (by omega)).symm

/-- **Lemma 6.3 (Part 1, `lem:fold`)**: An admissible graph (`r ≥ 1`) has maximum degree at most `2r - 2`. -/
lemma degIn_le_two_r_sub_two_of_admissible {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 1 ≤ r) (hAdm : IsAdmissibleOn G V r)
    {x : Fin N} (hx : x ∈ V) : degIn G V x ≤ 2 * r - 2 := by
  by_contra hgt
  have hge : 2 * r - 1 ≤ degIn G V x := by omega
  have hpos : 0 < (nbrsIn G V x).card := by unfold degIn at hge; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have ⟨hyV, hxy⟩ := (mem_nbrsIn G).mp hy
  have hdy : 1 ≤ degIn G V y := Finset.card_pos.mpr ⟨x, (mem_nbrsIn G).mpr ⟨hx, hxy.symm⟩⟩
  have hsum := hAdm.1 x hx y hyV hxy
  have hdx_eq : degIn G V x = 2 * r - 1 := by omega
  -- Then `A = {x}` and `B = nbrsIn G V x` form an odd-shore star `K_{1, 2r - 1}`!
  refine hAdm.2.2 {x} (nbrsIn G V x) (Finset.singleton_subset_iff.mpr hx)
    (fun w hw => ((mem_nbrsIn G).mp hw).1) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Finset.disjoint_singleton_left]; intro hxmem
    exact G.loopless.irrefl x ((mem_nbrsIn G).mp hxmem).2
  · simp
  · simp
  · simp; omega
  · simp only [Finset.card_singleton]; unfold degIn at hdx_eq; omega
  · intro a ha b hb
    rw [Finset.mem_singleton.mp ha]
    exact ((mem_nbrsIn G).mp hb).2

/-- Add undirected edge `{x, y}` to `G` (no-op if `x = y`). -/
def addEdge (G : SimpleGraph (Fin N)) (x y : Fin N) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∨ (x ≠ y ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)))
  symm := ⟨fun u v h => by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨hne, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
    · exact G.loopless.irrefl u h
    · exact hne h2
    · exact hne h2.symm⟩

instance instDecidableRelAddEdge (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x y : Fin N) :
    DecidableRel (addEdge G x y).Adj := fun u v => by
  unfold addEdge; dsimp only; infer_instance

/-- Delete undirected edge `{x, y}` from `G`. -/
def delEdge (G : SimpleGraph (Fin N)) (x y : Fin N) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  symm := ⟨fun u v ⟨h, hne⟩ => ⟨h.symm, fun h' => hne (by tauto)⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

instance instDecidableRelDelEdge (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x y : Fin N) :
    DecidableRel (delEdge G x y).Adj := fun u v => by
  unfold delEdge; dsimp only; infer_instance

lemma degIn_addEdge_le (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {x y : Fin N} (V : Finset (Fin N)) (u : Fin N) :
    degIn (addEdge G x y) V u ≤ degIn G V u + (if u = x ∨ u = y then 1 else 0) := by
  by_cases hxy : u = x ∨ u = y
  · simp only [eq_true hxy, ↓reduceIte]
    have hsub : nbrsIn (addEdge G x y) V u ⊆ insert (if u = x then y else x) (nbrsIn G V u) := by
      intro v hv
      rw [mem_nbrsIn] at hv
      rw [Finset.mem_insert, mem_nbrsIn]
      rcases hv.2 with hadj | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hv.1, hadj⟩
      · exact Or.inl (by simp)
      · exact Or.inl (by simp [Ne.symm hne])
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  · simp only [eq_false hxy, ↓reduceIte, add_zero]
    have hsub : nbrsIn (addEdge G x y) V u ⊆ nbrsIn G V u := by
      intro v hv
      rw [mem_nbrsIn] at hv ⊢
      rcases hv.2 with hadj | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact ⟨hv.1, hadj⟩
      · exact absurd (Or.inl rfl) hxy
      · exact absurd (Or.inr rfl) hxy
    exact Finset.card_le_card hsub

lemma degIn_addEdge_other (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {x y : Fin N} (V : Finset (Fin N)) {u : Fin N} (hux : u ≠ x) (huy : u ≠ y) :
    degIn (addEdge G x y) V u = degIn G V u := by
  unfold degIn; congr 1; ext v
  rw [mem_nbrsIn, mem_nbrsIn]
  constructor
  · rintro ⟨hv, hadj | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩
    · exact ⟨hv, hadj⟩
    · exact absurd rfl hux
    · exact absurd rfl huy
  · rintro ⟨hv, hadj⟩; exact ⟨hv, Or.inl hadj⟩

/-! ### 2. Computable Connected Components & Quadratic Exception Tests -/

/-- Expand a vertex set `S ⊆ V` by one adjacency step inside `V`. -/
def stepReach (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) : Finset (Fin N) :=
  S ∪ openNbrsIn G V S

lemma stepReach_subset (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} (hSV : S ⊆ V) : stepReach G V S ⊆ V := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact hSV h
  · unfold openNbrsIn closedNbrsIn at h
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1

lemma subset_stepReach (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) : S ⊆ stepReach G V S := Finset.subset_union_left

/-- Iterated reachability closure inside `V`. -/
def reachLoop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V : Finset (Fin N)) :
    ℕ → Finset (Fin N) → Finset (Fin N)
  | 0, S => S
  | fuel + 1, S =>
    let S' := stepReach G V S
    if S' = S then S else reachLoop G V fuel S'

/-- Connected component of `v` in `G[V]` (empty if `v ∉ V`). -/
def compOf (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  if v ∈ V then reachLoop G V V.card {v} else ∅

/-- Reachability inside subset `V` via a path of vertices in `V`. -/
inductive ReachIn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) : Fin N → Fin N → Prop
  | refl {x : Fin N} : x ∈ V → ReachIn G V x x
  | step {x y z : Fin N} : ReachIn G V x y → z ∈ V → G.Adj y z → ReachIn G V x z

lemma reachIn_symm {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {x y : Fin N}
    (h : ReachIn G V x y) : ReachIn G V y x := by
  have htrans : ∀ {p q r : Fin N}, ReachIn G V p q → ReachIn G V q r → ReachIn G V p r := by
    intro p q r hpq hqr
    induction hqr with
    | refl _ => exact hpq
    | step _ hz hdz ih2 => exact ReachIn.step ih2 hz hdz
  induction h with
  | refl hx => exact ReachIn.refl hx
  | @step b c hab hc hbc ih =>
    have hbV : b ∈ V := by
      cases hab with
      | refl h => exact h
      | step _ h _ => exact h
    exact htrans (ReachIn.step (ReachIn.refl hc) hbV hbc.symm) ih

lemma reachIn_trans {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {x y z : Fin N}
    (hxy : ReachIn G V x y) (hyz : ReachIn G V y z) : ReachIn G V x z := by
  induction hyz with
  | refl _ => exact hxy
  | step _ hw hdw ih => exact ReachIn.step ih hw hdw

lemma reachIn_univ_iff (G : SimpleGraph (Fin N)) (x y : Fin N) :
    ReachIn G Finset.univ x y ↔ G.Reachable x y := by
  constructor
  · intro h
    induction h with
    | refl _ => exact SimpleGraph.Reachable.refl _
    | step _ _ hadj ih => exact ih.trans hadj.reachable
  · rintro ⟨w⟩
    induction w with
    | nil => exact ReachIn.refl (Finset.mem_univ _)
    | @cons a b c hab _ ih =>
      exact reachIn_trans (ReachIn.step (ReachIn.refl (Finset.mem_univ a)) (Finset.mem_univ b) hab) ih

lemma reachLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (v : Fin N) :
    ∀ (fuel : ℕ) (S : Finset (Fin N)),
      S ⊆ V →
      (∀ x ∈ S, ReachIn G V v x) →
      V.card - S.card ≤ fuel →
      let C := reachLoop G V fuel S
      S ⊆ C ∧ C ⊆ V ∧
      (∀ x ∈ C, ReachIn G V v x) ∧
      (∀ x ∈ C, ∀ y ∈ V, G.Adj x y → y ∈ C) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S hSV hR hfuel
    dsimp only [reachLoop]
    have hSVeq : S = V := Finset.eq_of_subset_of_card_le hSV (by omega)
    refine ⟨Subset.rfl, hSV, hR, fun x _ y hy _ => hSVeq.symm ▸ hy⟩
  | succ fuel ih =>
    intro S hSV hR hfuel
    dsimp only [reachLoop]
    set S' := stepReach G V S
    by_cases heq : S' = S
    · simp only [eq_true heq, ↓reduceIte]
      refine ⟨Subset.rfl, hSV, hR, fun x hx y hy hxy => ?_⟩
      have hyS' : y ∈ S' := by
        by_cases hyS : y ∈ S
        · exact Finset.mem_union_left _ hyS
        · apply Finset.mem_union.mpr; right; unfold openNbrsIn closedNbrsIn
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hy, Or.inr ⟨x, hx, hxy⟩⟩, hyS⟩
      exact heq ▸ hyS'
    · simp only [eq_false heq, ↓reduceIte]
      have hSS' : S ⊆ S' := subset_stepReach G V S
      have hS'V : S' ⊆ V := stepReach_subset G hSV
      have hlt : S.card < S'.card := by
        have hss : S ⊂ S' := Finset.ssubset_iff_subset_ne.mpr ⟨hSS', Ne.symm heq⟩
        exact Finset.card_lt_card hss
      have hR' : ∀ x ∈ S', ReachIn G V v x := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hR x h
        · unfold openNbrsIn closedNbrsIn at h
          have h1 := Finset.mem_sdiff.mp h
          obtain ⟨hxV, hxS | ⟨w, hwS, hwx⟩⟩ := Finset.mem_filter.mp h1.1
          · exact absurd hxS h1.2
          · exact ReachIn.step (hR w hwS) hxV hwx
      have hrec := ih S' hS'V hR' (by omega)
      exact ⟨Subset.trans hSS' hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩

lemma mem_compOf_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {v : Fin N} (hv : v ∈ V) (x : Fin N) :
    x ∈ compOf G V v ↔ ReachIn G V v x := by
  unfold compOf
  simp only [eq_true hv, ↓reduceIte]
  have hspec := reachLoop_spec G V v V.card {v} (Finset.singleton_subset_iff.mpr hv)
    (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact ReachIn.refl hv) (by omega)
  obtain ⟨hsub, _, hR, hclosed⟩ := hspec
  constructor
  · exact hR x
  · intro hrx
    induction hrx with
    | refl _ => exact hsub (Finset.mem_singleton_self v)
    | step _ hz hadj ih => exact hclosed _ ih _ hz hadj

lemma compOf_subset (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (v : Fin N) : compOf G V v ⊆ V := by
  unfold compOf
  split_ifs with hv
  · exact (reachLoop_spec G V v V.card {v} (Finset.singleton_subset_iff.mpr hv)
      (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact ReachIn.refl hv) (by omega)).2.1
  · exact Finset.empty_subset V

lemma compOf_self_mem (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {v : Fin N} (hv : v ∈ V) : v ∈ compOf G V v :=
  (mem_compOf_iff G hv v).mpr (ReachIn.refl hv)

lemma compOf_closed (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {v : Fin N} (hv : v ∈ V) :
    ∀ x ∈ compOf G V v, ∀ y ∈ V, G.Adj x y → y ∈ compOf G V v := by
  intro x hx y hy hxy
  exact (mem_compOf_iff G hv y).mpr (ReachIn.step ((mem_compOf_iff G hv x).mp hx) hy hxy)

lemma compOf_eq_of_mem (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {v u : Fin N} (hv : v ∈ V) (hu : u ∈ compOf G V v) :
    compOf G V u = compOf G V v := by
  have huV : u ∈ V := compOf_subset G V v hu
  have hvu : ReachIn G V v u := (mem_compOf_iff G hv u).mp hu
  ext w
  rw [mem_compOf_iff G huV w, mem_compOf_iff G hv w]
  exact ⟨reachIn_trans hvu, reachIn_trans (reachIn_symm hvu)⟩

lemma compOf_univ_mem_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (v x : Fin N) :
    x ∈ compOf G Finset.univ v ↔ G.connectedComponentMk x = G.connectedComponentMk v := by
  rw [mem_compOf_iff G (Finset.mem_univ v) x, reachIn_univ_iff,
      SimpleGraph.ConnectedComponent.eq]
  exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩

/-- Connected component partition loop on `V ⊆ Fin N`. -/
def componentsLoop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ℕ → Finset (Fin N) → List (Finset (Fin N))
  | 0, _ => []
  | fuel + 1, U =>
    match U.sort (· ≤ ·) with
    | [] => []
    | v :: _ =>
      let C := compOf G U v
      C :: componentsLoop G fuel (U \ C)

/-- All connected components of `G[V]` as a list of pairwise disjoint nonempty finsets covering `V`. -/
def componentsOf (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) : List (Finset (Fin N)) :=
  componentsLoop G V.card V

/-- Specification of `componentsOf`: pairwise disjoint, nonempty, connected, closed, covering `V`. -/
lemma componentsLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∀ (fuel : ℕ) (U : Finset (Fin N)),
      U.card ≤ fuel →
      let cs := componentsLoop G fuel U
      (∀ C ∈ cs, C ⊆ U ∧ C.Nonempty ∧
        (∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C) ∧
        (∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y)) ∧
      cs.Pairwise Disjoint ∧
      cs.foldr (· ∪ ·) ∅ = U := by
  intro fuel
  induction fuel with
  | zero =>
    intro U hU
    have hUe : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hUe
    simp [componentsLoop]
  | succ fuel ih =>
    intro U hU
    dsimp only [componentsLoop]
    cases hs : U.sort (· ≤ ·) with
    | nil =>
      have hUe : U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have := (Finset.mem_sort (· ≤ ·)).mpr hx
        rw [hs] at this; simp at this
      subst hUe
      simp
    | cons v tl =>
      have hvU : v ∈ U := (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
      set C := compOf G U v
      have hCU : C ⊆ U := compOf_subset G U v
      have hvC : v ∈ C := compOf_self_mem G hvU
      have hCne : C.Nonempty := ⟨v, hvC⟩
      have hCcl : ∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C := compOf_closed G hvU
      have hCconn : ∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y := by
        have hreach_in_C : ∀ {a b : Fin N}, a ∈ C → ReachIn G U a b → ReachIn G C a b := by
          intro a b ha hrb
          induction hrb with
          | refl _ => exact ReachIn.refl ha
          | @step q r _ hrU hqr ih2 =>
            have hqC : q ∈ C := by
              cases ih2 with
              | refl h => exact h
              | step _ h _ => exact h
            exact ReachIn.step ih2 (hCcl q hqC r hrU hqr) hqr
        intro x hx y hy
        have hxv : ReachIn G U x v := reachIn_symm ((mem_compOf_iff G hvU x).mp hx)
        have hvy : ReachIn G U v y := (mem_compOf_iff G hvU y).mp hy
        exact hreach_in_C hx (reachIn_trans hxv hvy)
      have hcard_lt : (U \ C).card ≤ fuel := by
        rw [Finset.card_sdiff_of_subset hCU]
        have : 1 ≤ C.card := Finset.card_pos.mpr hCne
        omega
      have hrec := ih (U \ C) hcard_lt
      obtain ⟨hprops, hpw, hcov⟩ := hrec
      refine ⟨?_, ?_, ?_⟩
      · intro D hD
        rcases List.mem_cons.mp hD with rfl | hD'
        · exact ⟨hCU, hCne, hCcl, hCconn⟩
        · obtain ⟨hDU, hDne, hDcl, hDconn⟩ := hprops D hD'
          refine ⟨Subset.trans hDU Finset.sdiff_subset, hDne, ?_, hDconn⟩
          intro x hxD y hyU hxy
          have hxNotC : x ∉ C := (Finset.mem_sdiff.mp (hDU hxD)).2
          have hyNotC : y ∉ C := fun hyC => hxNotC (hCcl y hyC x (Finset.sdiff_subset (hDU hxD)) hxy.symm)
          exact hDcl x hxD y (Finset.mem_sdiff.mpr ⟨hyU, hyNotC⟩) hxy
      · rw [List.pairwise_cons]
        exact ⟨fun D hD => Disjoint.mono_right (hprops D hD).1 Finset.disjoint_sdiff, hpw⟩
      · simp only [List.foldr_cons]
        rw [show componentsLoop G fuel (U \ compOf G U v) = componentsLoop G fuel (U \ C) from rfl, hcov]
        exact Finset.union_sdiff_of_subset hCU

lemma componentsOf_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V : Finset (Fin N)) :
    let cs := componentsOf G V
    (∀ C ∈ cs, C ⊆ V ∧ C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ V, G.Adj x y → y ∈ C) ∧
      (∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y)) ∧
    cs.Pairwise Disjoint ∧
    cs.foldr (· ∪ ·) ∅ = V :=
  componentsLoop_spec G V.card V le_rfl

/-- Quadratic check whether component `C` is a clique `K_{r+1}`. -/
def isCliqueComp (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : ℕ) (C : Finset (Fin N)) : Bool :=
  decide (C.card = r + 1 ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)

/-- Quadratic check whether component `C` is an odd-shore biclique `K_{m, 2r - m}` (`1 ≤ m < 2r`, odd `m`). -/
def isOddBicliqueComp (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : ℕ) (C : Finset (Fin N)) : Bool :=
  match C.sort (· ≤ ·) with
  | [] => false
  | v :: _ =>
    let B := nbrsIn G C v
    let A := C \ B
    decide (C.card = 2 * r ∧ A.card % 2 = 1 ∧ 1 ≤ A.card ∧ A.card < 2 * r ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)

lemma isCliqueComp_eq_true_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : ℕ) (C : Finset (Fin N)) :
    isCliqueComp G r C = true ↔ C.card = r + 1 ∧ IsCliqueIn G C := by
  unfold isCliqueComp IsCliqueIn
  simp

lemma isOddBicliqueComp_eq_true_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : ℕ) (C : Finset (Fin N)) :
    isOddBicliqueComp G r C = true ↔
      ∃ A B : Finset (Fin N), Disjoint A B ∧ A ∪ B = C ∧
        Odd A.card ∧ 1 ≤ A.card ∧ A.card < 2 * r ∧ A.card + B.card = 2 * r ∧
        IsIndep G A ∧ IsIndep G B ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  unfold isOddBicliqueComp
  cases hs : C.sort (· ≤ ·) with
  | nil =>
    have hCe : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have := (Finset.mem_sort (· ≤ ·)).mpr hx; rw [hs] at this; simp at this
    subst hCe
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro A _ _ hAB _ hA1 _ _ _ _ _
    have hAe : A = ∅ := Finset.subset_empty.mp (hAB ▸ Finset.subset_union_left)
    rw [hAe] at hA1; simp at hA1
  | cons v tl =>
    have hvC : v ∈ C := (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
    set B := nbrsIn G C v
    set A := C \ B
    have hBC : B ⊆ C := fun w hw => ((mem_nbrsIn G).mp hw).1
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hCc, hodd, hA1, hAlt, hindA, hindB, hbi⟩
      refine ⟨A, B, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hBC,
              Nat.odd_iff.mpr hodd, hA1, hAlt, ?_, hindA, hindB, hbi⟩
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hBC, hCc]
    · rintro ⟨A', B', hdisj', hunion', hodd', hA1', hAlt', hsum', hindA', hindB', hbi'⟩
      have hCc : C.card = 2 * r := by
        rw [← hunion', Finset.card_union_of_disjoint hdisj', hsum']
      have hvAB : v ∈ A' ∨ v ∈ B' := Finset.mem_union.mp (hunion' ▸ hvC)
      rcases hvAB with hvA' | hvB'
      · have hBeq : B = B' := by
          ext w; simp only [B, mem_nbrsIn]
          constructor
          · rintro ⟨hwC, hvw⟩
            rcases Finset.mem_union.mp (hunion' ▸ hwC) with hwA' | hwB'
            · exact absurd hvw (hindA' v hvA' w hwA')
            · exact hwB'
          · intro hwB'
            exact ⟨hunion' ▸ Finset.mem_union_right _ hwB', hbi' v hvA' w hwB'⟩
        have hAeq : A = A' := by
          rw [show A = C \ B from rfl, hBeq, ← hunion', Finset.union_sdiff_cancel_right hdisj']
        rw [show C \ nbrsIn G C v = A from rfl, show nbrsIn G C v = B from rfl, hAeq, hBeq]
        exact ⟨hCc, Nat.odd_iff.mp hodd', hA1', hAlt', hindA', hindB', hbi'⟩
      · have hBeq : B = A' := by
          ext w; simp only [B, mem_nbrsIn]
          constructor
          · rintro ⟨hwC, hvw⟩
            rcases Finset.mem_union.mp (hunion' ▸ hwC) with hwA' | hwB'
            · exact hwA'
            · exact absurd hvw (hindB' v hvB' w hwB')
          · intro hwA'
            exact ⟨hunion' ▸ Finset.mem_union_left _ hwA', (hbi' w hwA' v hvB').symm⟩
        have hAeq : A = B' := by
          rw [show A = C \ B from rfl, hBeq, ← hunion', Finset.union_sdiff_cancel_left hdisj']
        rw [show C \ nbrsIn G C v = A from rfl, show nbrsIn G C v = B from rfl, hAeq, hBeq]
        have hB'odd : B'.card % 2 = 1 := by
          have := Nat.odd_iff.mp hodd'; omega
        exact ⟨hCc, hB'odd, by omega, by omega, hindB', hindA', fun b hb a ha => (hbi' a ha b hb).symm⟩

/-- Bridge: `IsCliqueException G r C` iff `compOf G univ v` passes `isCliqueComp`. -/
lemma isCliqueComp_iff_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : ℕ) (v : Fin N) :
    isCliqueComp G r (compOf G Finset.univ v) = true ↔
      IsCliqueException G r (G.connectedComponentMk v) := by
  classical
  set C := compOf G Finset.univ v
  have hmem : ∀ x : Fin N, x ∈ C ↔ x ∈ (G.connectedComponentMk v).supp := fun x => by
    rw [compOf_univ_mem_iff]; rfl
  rw [isCliqueComp_eq_true_iff]
  constructor
  · rintro ⟨hCc, hcl⟩
    have hcard_supp : Fintype.card (G.connectedComponentMk v).supp = r + 1 := by
      have heq : (Finset.univ : Finset (G.connectedComponentMk v).supp).card = C.card := by
        refine Finset.card_bij (fun x _ => x.val) (fun x _ => (hmem x.val).mpr x.prop)
          (fun x₁ _ x₂ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, (hmem y).mp hy⟩, Finset.mem_univ _, rfl⟩)
      rw [← Finset.card_univ, heq, hCc]
    let e : (G.connectedComponentMk v).supp ≃ Fin (r + 1) :=
      Fintype.equivFinOfCardEq hcard_supp
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro x y
    simp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj, SimpleGraph.induce_adj]
    constructor
    · intro hne
      have hne' : x.val ≠ y.val := fun h => hne (congrArg e (Subtype.ext h))
      exact hcl x.val ((hmem x.val).mpr x.prop) y.val ((hmem y.val).mpr y.prop) hne'
    · intro hadj heq
      have hxy : x = y := e.injective heq
      exact G.loopless.irrefl x.val (hxy ▸ hadj)
  · rintro ⟨iso⟩
    have hcard_supp : Fintype.card (G.connectedComponentMk v).supp = r + 1 := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fin]
    have hCc : C.card = r + 1 := by
      rw [← hcard_supp, ← Finset.card_univ]
      refine Finset.card_bij (fun y hy => (⟨y, (hmem y).mp hy⟩ : (G.connectedComponentMk v).supp))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.val, (hmem x.val).mpr x.prop, rfl⟩)
    refine ⟨hCc, fun x hx y hy hxy => ?_⟩
    have h1 : (⟨x, (hmem x).mp hx⟩ : (G.connectedComponentMk v).supp) ≠ ⟨y, (hmem y).mp hy⟩ :=
      fun h => hxy (congrArg Subtype.val h)
    have h2 : iso ⟨x, (hmem x).mp hx⟩ ≠ iso ⟨y, (hmem y).mp hy⟩ := fun h => h1 (iso.injective h)
    exact iso.map_rel_iff.mp h2

/-- Bridge: `IsOddShoreBiclique G r C` iff `compOf G univ v` passes `isOddBicliqueComp`. -/
lemma isOddBicliqueComp_iff_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : ℕ) (v : Fin N) :
    isOddBicliqueComp G r (compOf G Finset.univ v) = true ↔
      IsOddShoreBiclique G r (G.connectedComponentMk v) := by
  classical
  set C := compOf G Finset.univ v
  have hmem : ∀ x : Fin N, x ∈ C ↔ x ∈ (G.connectedComponentMk v).supp := fun x => by
    rw [compOf_univ_mem_iff]; rfl
  rw [isOddBicliqueComp_eq_true_iff]
  constructor
  · rintro ⟨A, B, hdisj, hunion, hodd, hA1, hAlt, hsum, hindA, hindB, hbi⟩
    refine ⟨A.card, hodd, hA1, hAlt, ?_⟩
    have hBeq : B.card = 2 * r - A.card := by omega
    let eA : {x : Fin N // x ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (by simp)
    let eB : {x : Fin N // x ∈ B} ≃ Fin (2 * r - A.card) := Fintype.equivFinOfCardEq (by simp [hBeq])
    let toFun : (G.connectedComponentMk v).supp → Fin A.card ⊕ Fin (2 * r - A.card) := fun x =>
      if hxA : x.val ∈ A then Sum.inl (eA ⟨x.val, hxA⟩)
      else Sum.inr (eB ⟨x.val, by
        have hxC : x.val ∈ C := (hmem x.val).mpr x.prop
        rcases Finset.mem_union.mp (hunion ▸ hxC) with h | h
        · exact absurd h hxA
        · exact h⟩)
    let invFun : Fin A.card ⊕ Fin (2 * r - A.card) → (G.connectedComponentMk v).supp := fun s =>
      match s with
      | Sum.inl i => ⟨(eA.symm i).val, (hmem _).mp (hunion ▸ Finset.mem_union_left _ (eA.symm i).prop)⟩
      | Sum.inr j => ⟨(eB.symm j).val, (hmem _).mp (hunion ▸ Finset.mem_union_right _ (eB.symm j).prop)⟩
    have hleft : Function.LeftInverse invFun toFun := by
      intro x
      dsimp only [toFun, invFun]
      split_ifs with hxA
      · ext; simp
      · ext; simp
    have hright : Function.RightInverse invFun toFun := by
      intro s
      cases s with
      | inl i =>
        dsimp only [toFun, invFun]
        simp only [(eA.symm i).prop, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
      | inr j =>
        dsimp only [toFun, invFun]
        have hnotA : (eB.symm j).val ∉ A := Finset.disjoint_right.mp hdisj (eB.symm j).prop
        simp only [hnotA, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    refine ⟨{ toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := ?_ }⟩
    intro x y
    dsimp only [Equiv.coe_fn_mk, toFun, SimpleGraph.induce_adj]
    split_ifs with hxA hyA hyA
    · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true,
        and_false, false_and, or_self, false_iff]
      exact hindA x.val hxA y.val hyA
    · have hyB : y.val ∈ B := (Finset.mem_union.mp (hunion ▸ (hmem y.val).mpr y.prop)).resolve_left hyA
      simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or, true_iff]
      exact hbi x.val hxA y.val hyB
    · have hxB : x.val ∈ B := (Finset.mem_union.mp (hunion ▸ (hmem x.val).mpr x.prop)).resolve_left hxA
      simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
        Sum.isLeft_inl, and_self, or_true, true_iff]
      exact (hbi y.val hyA x.val hxB).symm
    · have hxB : x.val ∈ B := (Finset.mem_union.mp (hunion ▸ (hmem x.val).mpr x.prop)).resolve_left hxA
      have hyB : y.val ∈ B := (Finset.mem_union.mp (hunion ▸ (hmem y.val).mpr y.prop)).resolve_left hyA
      simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
        and_false, false_and, or_self, false_iff]
      exact hindB x.val hxB y.val hyB
  · rintro ⟨m, hodd, hm1, hmlt, ⟨iso⟩⟩
    let A : Finset (Fin N) := C.filter (fun x =>
      if hx : x ∈ (G.connectedComponentMk v).supp then (iso ⟨x, hx⟩).isLeft else false)
    let B : Finset (Fin N) := C \ A
    have hAC : A ⊆ C := Finset.filter_subset _ _
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    have hunion : A ∪ B = C := Finset.union_sdiff_of_subset hAC
    have hAcard : A.card = m := by
      rw [← Fintype.card_fin m, ← Finset.card_univ]
      refine Finset.card_bij (fun x hx => by
          have hxs : x ∈ (G.connectedComponentMk v).supp := (hmem x).mp (hAC hx)
          have hl : (iso ⟨x, hxs⟩).isLeft = true := by
            have := (Finset.mem_filter.mp hx).2; simpa [hxs] using this
          exact (iso ⟨x, hxs⟩).getLeft hl)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ hget
        have hxs₁ : x₁ ∈ (G.connectedComponentMk v).supp := (hmem x₁).mp (hAC hx₁)
        have hxs₂ : x₂ ∈ (G.connectedComponentMk v).supp := (hmem x₂).mp (hAC hx₂)
        have hl₁ : (iso ⟨x₁, hxs₁⟩).isLeft = true := by
          have := (Finset.mem_filter.mp hx₁).2; simpa [hxs₁] using this
        have hl₂ : (iso ⟨x₂, hxs₂⟩).isLeft = true := by
          have := (Finset.mem_filter.mp hx₂).2; simpa [hxs₂] using this
        have hiso : iso ⟨x₁, hxs₁⟩ = iso ⟨x₂, hxs₂⟩ := by
          cases h1 : iso ⟨x₁, hxs₁⟩ with
          | inr _ => simp [h1] at hl₁
          | inl a₁ =>
            cases h2 : iso ⟨x₂, hxs₂⟩ with
            | inr _ => simp [h2] at hl₂
            | inl a₂ =>
              simp only [h1, h2, Sum.getLeft_inl] at hget
              rw [hget]
        exact congrArg Subtype.val (iso.injective hiso)
      · intro i _
        let x := iso.symm (Sum.inl i)
        have hxA : x.val ∈ A := by
          rw [Finset.mem_filter]
          refine ⟨(hmem x.val).mpr x.prop, ?_⟩
          simp [x.prop, x]
        refine ⟨x.val, hxA, ?_⟩
        simp [x]
    have hCcard : C.card = 2 * r := by
      have hcard_supp : Fintype.card (G.connectedComponentMk v).supp = 2 * r := by
        rw [Fintype.card_congr iso.toEquiv, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
      rw [← hcard_supp, ← Finset.card_univ]
      refine Finset.card_bij (fun y hy => (⟨y, (hmem y).mp hy⟩ : (G.connectedComponentMk v).supp))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.val, (hmem x.val).mpr x.prop, rfl⟩)
    have hsum : A.card + B.card = 2 * r := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hCcard]
    have hAleft : ∀ a ∈ A, ∃ ha : a ∈ (G.connectedComponentMk v).supp, (iso ⟨a, ha⟩).isLeft = true := by
      intro a ha
      have haS : a ∈ (G.connectedComponentMk v).supp := (hmem a).mp (hAC ha)
      have hf := (Finset.mem_filter.mp ha).2
      exact ⟨haS, by simpa [haS] using hf⟩
    have hBright : ∀ b ∈ B, ∃ hb : b ∈ (G.connectedComponentMk v).supp, (iso ⟨b, hb⟩).isRight = true := by
      intro b hb
      have hbC : b ∈ C := (Finset.mem_sdiff.mp hb).1
      have hbNotA : b ∉ A := (Finset.mem_sdiff.mp hb).2
      have hbS : b ∈ (G.connectedComponentMk v).supp := (hmem b).mp hbC
      have hnotL : (iso ⟨b, hbS⟩).isLeft ≠ true := fun hl =>
        hbNotA (Finset.mem_filter.mpr ⟨hbC, by simp [hbS, hl]⟩)
      cases h : iso ⟨b, hbS⟩ with
      | inl _ => simp [h] at hnotL
      | inr _ => exact ⟨hbS, by simp [h]⟩
    refine ⟨A, B, hdisj, hunion, hAcard ▸ hodd, by omega, by omega, hsum, ?_, ?_, ?_⟩
    · intro a₁ ha₁ a₂ ha₂ hadj
      obtain ⟨h1, hl1⟩ := hAleft a₁ ha₁
      obtain ⟨h2, hl2⟩ := hAleft a₂ ha₂
      have hrel : (completeBipartiteGraph (Fin m) (Fin (2 * r - m))).Adj (iso ⟨a₁, h1⟩) (iso ⟨a₂, h2⟩) :=
        iso.map_rel_iff.mpr hadj
      simp only [completeBipartiteGraph_adj] at hrel
      cases h_1 : iso ⟨a₁, h1⟩ <;> cases h_2 : iso ⟨a₂, h2⟩ <;> simp_all
    · intro b₁ hb₁ b₂ hb₂ hadj
      obtain ⟨h1, hr1⟩ := hBright b₁ hb₁
      obtain ⟨h2, hr2⟩ := hBright b₂ hb₂
      have hrel : (completeBipartiteGraph (Fin m) (Fin (2 * r - m))).Adj (iso ⟨b₁, h1⟩) (iso ⟨b₂, h2⟩) :=
        iso.map_rel_iff.mpr hadj
      simp only [completeBipartiteGraph_adj] at hrel
      cases h_1 : iso ⟨b₁, h1⟩ <;> cases h_2 : iso ⟨b₂, h2⟩ <;> simp_all
    · intro a ha b hb
      obtain ⟨h1, hl1⟩ := hAleft a ha
      obtain ⟨h2, hr2⟩ := hBright b hb
      have hrel : (completeBipartiteGraph (Fin m) (Fin (2 * r - m))).Adj (iso ⟨a, h1⟩) (iso ⟨b, h2⟩) := by
        simp only [completeBipartiteGraph_adj]
        exact Or.inl ⟨hl1, hr2⟩
      exact iso.map_rel_iff.mp hrel

/-- Master bridge theorem: `IsAdmissibleOn G Finset.univ r ↔ IsAdmissible G r` (`1 ≤ r`). -/
theorem isAdmissibleOn_univ_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) :
    IsAdmissibleOn G Finset.univ r ↔ IsAdmissible G r := by
  constructor
  · rintro ⟨hOre, hNoCl, hNoBi⟩
    refine ⟨(hasOreOn_univ_iff G (2 * r)).mp hOre, fun C hExc => ?_⟩
    obtain ⟨v, rfl⟩ := C.exists_rep
    rcases hExc with hCl | hBi
    · have ht := (isCliqueComp_iff_spec G r v).mpr hCl
      obtain ⟨hc, hcl⟩ := (isCliqueComp_eq_true_iff G r _).mp ht
      exact hNoCl (compOf G Finset.univ v) (Finset.subset_univ _) hc hcl
    · have ht := (isOddBicliqueComp_iff_spec G r v).mpr hBi
      obtain ⟨A, B, hdisj, _, hodd, hA1, hAlt, hsum, _, _, hbi⟩ := (isOddBicliqueComp_eq_true_iff G r _).mp ht
      exact hNoBi A B (Finset.subset_univ _) (Finset.subset_univ _) hdisj hodd hA1 hAlt hsum hbi
  · rintro ⟨hOre, hNoExc⟩
    have hOreU : HasOreOn G Finset.univ (2 * r) := (hasOreOn_univ_iff G (2 * r)).mpr hOre
    refine ⟨hOreU, ?_, ?_⟩
    · intro Q _ hQc hcl
      obtain ⟨v, hvQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      have hsat := clique_saturated_component hr hOreU (Finset.subset_univ Q) hQc hcl
      -- Show `compOf G univ v = Q`, contradicting `hNoExc`!
      have hcomp_eq : compOf G Finset.univ v = Q := by
        ext x
        rw [mem_compOf_iff G (Finset.mem_univ v) x]
        constructor
        · intro hrx
          induction hrx with
          | refl _ => exact hvQ
          | step _ _ hyz ih =>
            have hzN : _ ∈ nbrsIn G Finset.univ _ := (mem_nbrsIn G).mpr ⟨Finset.mem_univ _, hyz⟩
            rw [hsat _ ih] at hzN
            exact Finset.mem_of_mem_erase hzN
        · intro hxQ
          by_cases hxv : x = v
          · subst hxv; exact ReachIn.refl (Finset.mem_univ _)
          · exact ReachIn.step (ReachIn.refl (Finset.mem_univ v)) (Finset.mem_univ x) (hcl v hvQ x hxQ (Ne.symm hxv))
      have hCl : IsCliqueException G r (G.connectedComponentMk v) := by
        rw [← isCliqueComp_iff_spec, hcomp_eq, isCliqueComp_eq_true_iff]
        exact ⟨hQc, hcl⟩
      exact hNoExc (G.connectedComponentMk v) (Or.inl hCl)
    · intro A B _ _ hdisj hodd hA1 hAlt hsum hbi
      have hB1 : 1 ≤ B.card := by omega
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      obtain ⟨hsatA, hsatB⟩ := biclique_saturated_component hOreU
        (Finset.subset_univ A) (Finset.subset_univ B) hA1 hB1 hsum hbi
      have hcomp_eq : compOf G Finset.univ a₀ = A ∪ B := by
        ext x
        rw [mem_compOf_iff G (Finset.mem_univ a₀) x]
        constructor
        · intro hrx
          induction hrx with
          | refl _ => exact Finset.mem_union_left _ ha₀
          | step _ _ hyz ih =>
            have hzN : _ ∈ nbrsIn G Finset.univ _ := (mem_nbrsIn G).mpr ⟨Finset.mem_univ _, hyz⟩
            rcases Finset.mem_union.mp ih with hyA | hyB
            · rw [hsatA _ hyA] at hzN; exact Finset.mem_union_right _ hzN
            · rw [hsatB _ hyB] at hzN; exact Finset.mem_union_left _ hzN
        · intro hxAB
          rcases Finset.mem_union.mp hxAB with hxA | hxB
          · exact ReachIn.step (ReachIn.step (ReachIn.refl (Finset.mem_univ a₀)) (Finset.mem_univ b₀)
              (hbi a₀ ha₀ b₀ hb₀)) (Finset.mem_univ x) (hbi x hxA b₀ hb₀).symm
          · exact ReachIn.step (ReachIn.refl (Finset.mem_univ a₀)) (Finset.mem_univ x) (hbi a₀ ha₀ x hxB)
      have hindA : IsIndep G A := fun a₁ ha₁ a₂ ha₂ hadj =>
        Finset.disjoint_left.mp hdisj ha₂ (hsatA a₁ ha₁ ▸ (mem_nbrsIn G).mpr ⟨Finset.mem_univ a₂, hadj⟩)
      have hindB : IsIndep G B := fun b₁ hb₁ b₂ hb₂ hadj =>
        Finset.disjoint_right.mp hdisj hb₂ (hsatB b₁ hb₁ ▸ (mem_nbrsIn G).mpr ⟨Finset.mem_univ b₂, hadj⟩)
      have hBi : IsOddShoreBiclique G r (G.connectedComponentMk a₀) := by
        rw [← isOddBicliqueComp_iff_spec, hcomp_eq, isOddBicliqueComp_eq_true_iff]
        exact ⟨A, B, hdisj, rfl, hodd, hA1, hAlt, hsum, hindA, hindB, hbi⟩
      exact hNoExc (G.connectedComponentMk a₀) (Or.inr hBi)

end SubsetEquality

/-! ### 3. Hall's `distinct` (`findDistinctReps`) via Computable Kuhn Augmenting-Path Search -/

section HallDistinct

variable {m r : ℕ}

/-- A valid partial matching `M : Fin m → Option (Fin r)` for list family `L : Fin m → Finset (Fin r)`. -/
def IsPartialMatch (L : Fin m → Finset (Fin r)) (M : Fin m → Option (Fin r)) : Prop :=
  (∀ u c, M u = some c → c ∈ L u) ∧
  (∀ u₁ u₂ c, M u₁ = some c → M u₂ = some c → u₁ = u₂)

/-- Find the unique left vertex matched to color `c` under `M`, if any. -/
def matchOwner (M : Fin m → Option (Fin r)) (c : Fin r) : Option (Fin m) :=
  (List.finRange m).find? (fun w => decide (M w = some c))

lemma matchOwner_eq_some_iff {M : Fin m → Option (Fin r)}
    (hinj : ∀ u₁ u₂ c, M u₁ = some c → M u₂ = some c → u₁ = u₂)
    (c : Fin r) (w : Fin m) :
    matchOwner M c = some w ↔ M w = some c := by
  unfold matchOwner
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · intro hMw
    cases hfind : (List.finRange m).find? (fun x => decide (M x = some c)) with
    | none =>
      have := List.find?_eq_none.mp hfind w (List.mem_finRange w)
      simp [hMw] at this
    | some w' =>
      have hMw' : M w' = some c := by simpa using List.find?_some hfind
      exact congrArg some (hinj w' w c hMw' hMw)

lemma matchOwner_eq_none_iff (M : Fin m → Option (Fin r)) (c : Fin r) :
    matchOwner M c = none ↔ ∀ w : Fin m, M w ≠ some c := by
  unfold matchOwner
  rw [List.find?_eq_none]
  constructor
  · intro h w hMw
    have := h w (List.mem_finRange w)
    simp [hMw] at this
  · intro h w _
    simp [h w]

mutual
/-- Kuhn DFS augmentation starting from left vertex `u`. -/
def kuhnAugment (L : Fin m → Finset (Fin r)) (M : Fin m → Option (Fin r)) :
    ℕ → Finset (Fin m) → Fin m → Sum (List (Fin m × Fin r)) (Finset (Fin m))
  | 0, vis, _ => Sum.inr vis
  | fuel + 1, vis, u =>
    kuhnTryColors L M fuel (insert u vis) u ((L u).sort (· ≤ ·))

/-- Kuhn DFS helper trying candidate colors `cs` from left vertex `u`. -/
def kuhnTryColors (L : Fin m → Finset (Fin r)) (M : Fin m → Option (Fin r)) :
    ℕ → Finset (Fin m) → Fin m → List (Fin r) → Sum (List (Fin m × Fin r)) (Finset (Fin m))
  | _, vis, _, [] => Sum.inr vis
  | fuel, vis, u, c :: cs =>
    match matchOwner M c with
    | none => Sum.inl [(u, c)]
    | some w =>
      if w ∈ vis then
        kuhnTryColors L M fuel vis u cs
      else
        match kuhnAugment L M fuel vis w with
        | Sum.inl path => Sum.inl ((u, c) :: path)
        | Sum.inr vis' => kuhnTryColors L M fuel vis' u cs
end

/-- Valid alternating augmenting path starting at `u` for partial matching `M`. -/
inductive IsAugPath (L : Fin m → Finset (Fin r)) (M : Fin m → Option (Fin r)) :
    Finset (Fin m) → Fin m → List (Fin m × Fin r) → Prop
  | last {vis : Finset (Fin m)} {u : Fin m} {c : Fin r} :
      u ∉ vis → c ∈ L u → (∀ w, M w ≠ some c) → IsAugPath L M vis u [(u, c)]
  | cons {vis : Finset (Fin m)} {u w : Fin m} {c : Fin r} {rest : List (Fin m × Fin r)} :
      u ∉ vis → c ∈ L u → M w = some c →
      IsAugPath L M (insert u vis) w rest →
      IsAugPath L M vis u ((u, c) :: rest)

/-- Apply an augmenting path to a partial matching `M`. -/
def applyAugPath (M : Fin m → Option (Fin r)) : List (Fin m × Fin r) → (Fin m → Option (Fin r))
  | [] => M
  | (u, c) :: rest => Function.update (applyAugPath M rest) u (some c)

lemma isAugPath_notMem_vis {L : Fin m → Finset (Fin r)} {M : Fin m → Option (Fin r)}
    {vis : Finset (Fin m)} {u : Fin m} {path : List (Fin m × Fin r)}
    (hp : IsAugPath L M vis u path) :
    ∀ p ∈ path, p.1 ∉ vis := by
  induction hp with
  | last hu _ _ =>
    intro p hp; rw [List.mem_singleton.mp hp]; exact hu
  | cons hu _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hu
    · exact fun h => ih p hp' (Finset.mem_insert_of_mem h)

lemma isAugPath_mono_vis {L : Fin m → Finset (Fin r)} {M : Fin m → Option (Fin r)}
    {vis₁ vis₂ : Finset (Fin m)} {u : Fin m} {path : List (Fin m × Fin r)}
    (hsub : vis₁ ⊆ vis₂) (hp : IsAugPath L M vis₂ u path) :
    IsAugPath L M vis₁ u path := by
  induction hp generalizing vis₁ with
  | last hu hc hfree => exact IsAugPath.last (fun h => hu (hsub h)) hc hfree
  | cons hu hc hMw _ ih =>
    exact IsAugPath.cons (fun h => hu (hsub h)) hc hMw (ih (Finset.insert_subset_insert _ hsub))

/-- Applying a valid augmenting path starting at an unmatched `u` preserves `IsPartialMatch`
and adds `u` to the matched domain while preserving every previously matched vertex! -/
lemma applyAugPath_spec {L : Fin m → Finset (Fin r)} {M : Fin m → Option (Fin r)}
    (hM : IsPartialMatch L M) {vis : Finset (Fin m)} {u : Fin m} {path : List (Fin m × Fin r)}
    (hp : IsAugPath L M vis u path) :
    let M' := applyAugPath M path
    (∀ x c, M' x = some c → c ∈ L x) ∧
    (∀ x, (M' x).isSome ↔ x = u ∨ (M x).isSome) ∧
    (∀ x₁ x₂ c, M' x₁ = some c → M' x₂ = some c → x₁ = x₂) ∧
    (∀ x, x ∉ path.map Prod.fst → M' x = M x) := by
  have hstrong : ∀ {vis : Finset (Fin m)} {u : Fin m} {path : List (Fin m × Fin r)},
      IsAugPath L M vis u path →
      let M' := applyAugPath M path
      (∀ x c, M' x = some c → c ∈ L x) ∧
      (∀ x, M' x ≠ none ↔ x = u ∨ M x ≠ none) ∧
      (∀ x₁ x₂ c, M' x₁ = some c → M' x₂ = some c → x₁ = x₂) ∧
      (∀ x, x ∉ path.map Prod.fst → M' x = M x) ∧
      (∀ c, M u = some c → ∀ x, M' x ≠ some c) := by
    intro vis u path hp
    induction hp with
    | @last vis u c hu hc hfree =>
      dsimp only [applyAugPath]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x c' hx
        by_cases hxu : x = u
        · subst hxu; simp only [Function.update_self, Option.some.injEq] at hx; exact hx ▸ hc
        · rw [Function.update_of_ne hxu] at hx; exact hM.1 x c' hx
      · intro x
        by_cases hxu : x = u
        · subst hxu; simp
        · simp [hxu]
      · intro x₁ x₂ c' h1 h2
        by_cases hx1 : x₁ = u <;> by_cases hx2 : x₂ = u
        · exact hx1.trans hx2.symm
        · subst hx1; simp only [Function.update_self, Option.some.injEq] at h1
          rw [Function.update_of_ne hx2] at h2; exact absurd (h1 ▸ h2) (hfree x₂)
        · subst hx2; simp only [Function.update_self, Option.some.injEq] at h2
          rw [Function.update_of_ne hx1] at h1; exact absurd (h2 ▸ h1) (hfree x₁)
        · rw [Function.update_of_ne hx1] at h1; rw [Function.update_of_ne hx2] at h2
          exact hM.2 x₁ x₂ c' h1 h2
      · intro x hx
        have hxu : x ≠ u := fun h => hx (by simp [h])
        exact Function.update_of_ne hxu _ _
      · intro c0 hMu x hx
        by_cases hxu : x = u
        · rw [hxu, Function.update_self, Option.some.injEq] at hx
          exact hfree u (hx ▸ hMu)
        · rw [Function.update_of_ne hxu] at hx
          exact hxu (hM.2 x u c0 hx hMu)
    | @cons vis u w c rest hu hc hMw hrest ih =>
      obtain ⟨hL', hdom', hinj', hstay', hfree_w⟩ := ih
      have hu_not_rest : u ∉ rest.map Prod.fst := by
        intro hmem
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
        exact isAugPath_notMem_vis hrest p hp (hpeq.symm ▸ Finset.mem_insert_self u vis)
      have hfree_c : ∀ x, applyAugPath M rest x ≠ some c := hfree_w c hMw
      dsimp only [applyAugPath]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x c' hx
        by_cases hxu : x = u
        · subst hxu; simp only [Function.update_self, Option.some.injEq] at hx; exact hx ▸ hc
        · rw [Function.update_of_ne hxu] at hx; exact hL' x c' hx
      · intro x
        by_cases hxu : x = u
        · subst hxu; simp
        · rw [Function.update_of_ne hxu, hdom' x]
          have hMw_ne : M w ≠ none := by simp [hMw]
          constructor
          · rintro (rfl | h)
            · exact Or.inr hMw_ne
            · exact Or.inr h
          · rintro (h | h)
            · exact absurd h hxu
            · exact Or.inr h
      · intro x₁ x₂ c' h1 h2
        by_cases hx1 : x₁ = u <;> by_cases hx2 : x₂ = u
        · exact hx1.trans hx2.symm
        · subst hx1; simp only [Function.update_self, Option.some.injEq] at h1
          rw [Function.update_of_ne hx2] at h2; exact absurd (h1 ▸ h2) (hfree_c x₂)
        · subst hx2; simp only [Function.update_self, Option.some.injEq] at h2
          rw [Function.update_of_ne hx1] at h1; exact absurd (h2 ▸ h1) (hfree_c x₁)
        · rw [Function.update_of_ne hx1] at h1; rw [Function.update_of_ne hx2] at h2
          exact hinj' x₁ x₂ c' h1 h2
      · intro x hx
        simp only [List.map_cons, List.mem_cons, not_or] at hx
        rw [Function.update_of_ne hx.1]
        exact hstay' x hx.2
      · intro c0 hMu x hx
        by_cases hxu : x = u
        · rw [hxu, Function.update_self, Option.some.injEq] at hx
          have huw : u = w := hM.2 u w c0 hMu (hx ▸ hMw)
          have hw_in : w ∈ rest.map Prod.fst := by
            cases hrest with
            | last _ _ _ => simp
            | cons _ _ _ _ => simp
          exact hu_not_rest (huw ▸ hw_in)
        · rw [Function.update_of_ne hxu] at hx
          have hMu_rest : applyAugPath M rest u = some c0 := (hstay' u hu_not_rest).trans hMu
          exact hxu (hinj' x u c0 hx hMu_rest)
  obtain ⟨h1, h2, h3, h4, _⟩ := hstrong hp
  exact ⟨h1, fun x => by simp only [Option.isSome_iff_ne_none]; exact h2 x, h3, h4⟩

/-- Mutual soundness and Hall-obstruction closure specification of `kuhnAugment` and `kuhnTryColors`. -/
lemma kuhn_spec (L : Fin m → Finset (Fin r)) (M : Fin m → Option (Fin r))
    (hM : IsPartialMatch L M) :
    ∀ fuel : ℕ,
      (∀ (vis : Finset (Fin m)) (u : Fin m),
        u ∉ vis → m - vis.card ≤ fuel →
        match kuhnAugment L M fuel vis u with
        | Sum.inl path => IsAugPath L M vis u path
        | Sum.inr vis' =>
          vis ⊆ vis' ∧ u ∈ vis' ∧
          ∀ v ∈ vis' \ vis, ∀ c ∈ L v, ∃ w ∈ vis', M w = some c) ∧
      (∀ (vis : Finset (Fin m)) (u : Fin m) (cs : List (Fin r)),
        u ∈ vis → m - vis.card ≤ fuel →
        (∀ c ∈ cs, c ∈ L u) →
        match kuhnTryColors L M fuel vis u cs with
        | Sum.inl path => ∃ c ∈ cs, ∃ path', path = (u, c) :: path' ∧
            ((path' = [] ∧ ∀ w, M w ≠ some c) ∨
             ∃ w, M w = some c ∧ IsAugPath L M vis w path')
        | Sum.inr vis' =>
          vis ⊆ vis' ∧
          (∀ c ∈ cs, ∃ w ∈ vis', M w = some c) ∧
          ∀ v ∈ vis' \ vis, ∀ c ∈ L v, ∃ w ∈ vis', M w = some c) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro vis u hu hle
      have hlt : vis.card < m := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ vis, fun heq => hu (by rw [heq]; exact Finset.mem_univ u)⟩)
        simpa using this
      omega
    · intro vis u cs huV hle hcs
      induction cs with
      | nil =>
        rw [kuhnTryColors]
        exact ⟨Subset.rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
      | cons c cs ihc =>
        rw [kuhnTryColors]
        cases hown : matchOwner M c with
        | none =>
          exact ⟨c, List.mem_cons_self, [], rfl, Or.inl ⟨rfl, (matchOwner_eq_none_iff M c).mp hown⟩⟩
        | some w =>
          have hMw : M w = some c := (matchOwner_eq_some_iff hM.2 c w).mp hown
          have hwV : w ∈ vis := by
            by_contra hwNot
            have hlt : vis.card < m := by
              have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.subset_univ vis, fun heq => hwNot (by rw [heq]; exact Finset.mem_univ w)⟩)
              simpa using this
            omega
          simp only [eq_true hwV, ↓reduceIte]
          have hrec := ihc (fun x hx => hcs x (List.mem_cons_of_mem c hx))
          cases htc : kuhnTryColors L M 0 vis u cs with
          | inl path =>
            rw [htc] at hrec
            obtain ⟨c', hc', path', hpeq, hrest⟩ := hrec
            exact ⟨c', List.mem_cons_of_mem c hc', path', hpeq, hrest⟩
          | inr vis' =>
            rw [htc] at hrec
            obtain ⟨hsub, hcov, hnew⟩ := hrec
            refine ⟨hsub, fun c' hc' => ?_, hnew⟩
            rcases List.mem_cons.mp hc' with rfl | hc''
            · exact ⟨w, hsub hwV, hMw⟩
            · exact hcov c' hc''
  | succ fuel ih =>
    obtain ⟨_, ihTry⟩ := ih
    have hAug : ∀ (vis : Finset (Fin m)) (u : Fin m),
        u ∉ vis → m - vis.card ≤ fuel + 1 →
        match kuhnAugment L M (fuel + 1) vis u with
        | Sum.inl path => IsAugPath L M vis u path
        | Sum.inr vis' =>
          vis ⊆ vis' ∧ u ∈ vis' ∧
          ∀ v ∈ vis' \ vis, ∀ c ∈ L v, ∃ w ∈ vis', M w = some c := by
      intro vis u hu hle
      rw [kuhnAugment]
      have hcard' : (insert u vis).card = vis.card + 1 := Finset.card_insert_of_notMem hu
      have hrec := ihTry (insert u vis) u ((L u).sort (· ≤ ·)) (Finset.mem_insert_self u vis)
        (by omega) (fun c hc => (Finset.mem_sort (· ≤ ·)).mp hc)
      cases htc : kuhnTryColors L M fuel (insert u vis) u ((L u).sort (· ≤ ·)) with
      | inl path =>
        rw [htc] at hrec
        obtain ⟨c, hc, path', rfl, hcase⟩ := hrec
        have hcL : c ∈ L u := (Finset.mem_sort (· ≤ ·)).mp hc
        rcases hcase with ⟨rfl, hfree⟩ | ⟨w, hMw, hpw⟩
        · exact IsAugPath.last hu hcL hfree
        · exact IsAugPath.cons hu hcL hMw hpw
      | inr vis' =>
        rw [htc] at hrec
        obtain ⟨hsub, hcov, hnew⟩ := hrec
        refine ⟨Subset.trans (Finset.subset_insert u vis) hsub,
                hsub (Finset.mem_insert_self u vis), fun v hv c hc => ?_⟩
        by_cases hvu : v = u
        · subst hvu; exact hcov c ((Finset.mem_sort (· ≤ ·)).mpr hc)
        · have hv' : v ∈ vis' \ insert u vis := by
            rw [Finset.mem_sdiff] at hv ⊢
            exact ⟨hv.1, fun h => by rcases Finset.mem_insert.mp h with rfl | h' <;> tauto⟩
          exact hnew v hv' c hc
    refine ⟨hAug, ?_⟩
    intro vis u cs huV hle hcs
    induction cs generalizing vis with
    | nil =>
      rw [kuhnTryColors]
      exact ⟨Subset.rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | cons c cs ihc =>
      rw [kuhnTryColors]
      cases hown : matchOwner M c with
      | none =>
        exact ⟨c, List.mem_cons_self, [], rfl, Or.inl ⟨rfl, (matchOwner_eq_none_iff M c).mp hown⟩⟩
      | some w =>
        have hMw : M w = some c := (matchOwner_eq_some_iff hM.2 c w).mp hown
        by_cases hwV : w ∈ vis
        · simp only [eq_true hwV, ↓reduceIte]
          have hrec := ihc vis huV hle (fun x hx => hcs x (List.mem_cons_of_mem c hx))
          cases htc : kuhnTryColors L M (fuel + 1) vis u cs with
          | inl path =>
            rw [htc] at hrec
            obtain ⟨c', hc', path', hpeq, hrest⟩ := hrec
            exact ⟨c', List.mem_cons_of_mem c hc', path', hpeq, hrest⟩
          | inr vis' =>
            rw [htc] at hrec
            obtain ⟨hsub, hcov, hnew⟩ := hrec
            refine ⟨hsub, fun c' hc' => ?_, hnew⟩
            rcases List.mem_cons.mp hc' with rfl | hc''
            · exact ⟨w, hsub hwV, hMw⟩
            · exact hcov c' hc''
        · simp only [eq_false hwV, ↓reduceIte]
          have haug := hAug vis w hwV hle
          cases ha : kuhnAugment L M (fuel + 1) vis w with
          | inl path =>
            dsimp only
            rw [ha] at haug
            exact ⟨c, List.mem_cons_self, path, rfl, Or.inr ⟨w, hMw, haug⟩⟩
          | inr vis₁ =>
            dsimp only
            rw [ha] at haug
            obtain ⟨hsub1, hw1, hnew1⟩ := haug
            have hle1 : m - vis₁.card ≤ fuel + 1 := by
              have := Finset.card_le_card hsub1; omega
            have hrec := ihc vis₁ (hsub1 huV) hle1 (fun x hx => hcs x (List.mem_cons_of_mem c hx))
            cases htc : kuhnTryColors L M (fuel + 1) vis₁ u cs with
            | inl path =>
              rw [htc] at hrec
              obtain ⟨c', hc', path', hpeq, hcase⟩ := hrec
              refine ⟨c', List.mem_cons_of_mem c hc', path', hpeq, ?_⟩
              rcases hcase with hfree | ⟨w', hMw', hpw'⟩
              · exact Or.inl hfree
              · exact Or.inr ⟨w', hMw', isAugPath_mono_vis hsub1 hpw'⟩
            | inr vis₂ =>
              rw [htc] at hrec
              obtain ⟨hsub2, hcov2, hnew2⟩ := hrec
              refine ⟨Subset.trans hsub1 hsub2, fun c' hc' => ?_, fun v hv c' hc' => ?_⟩
              · rcases List.mem_cons.mp hc' with rfl | hc''
                · exact ⟨w, hsub2 hw1, hMw⟩
                · exact hcov2 c' hc''
              · by_cases hv1 : v ∈ vis₁
                · obtain ⟨w', hw', hMw'⟩ := hnew1 v (Finset.mem_sdiff.mpr ⟨hv1, (Finset.mem_sdiff.mp hv).2⟩) c' hc'
                  exact ⟨w', hsub2 hw', hMw'⟩
                · exact hnew2 v (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hv1⟩) c' hc'

/-- Hall's condition for list family `L : Fin m → Finset (Fin r)`. -/
def SatisfiesHall (L : Fin m → Finset (Fin r)) : Prop :=
  ∀ S : Finset (Fin m), S.card ≤ (S.biUnion L).card

/-- Iterate Kuhn augmentation over left vertices `0, 1, ..., m - 1`. -/
def hallLoop (L : Fin m → Finset (Fin r)) :
    List (Fin m) → (Fin m → Option (Fin r)) → Option (Fin m → Option (Fin r))
  | [], M => some M
  | u :: us, M =>
    if (M u).isSome then
      hallLoop L us M
    else
      match kuhnAugment L M m ∅ u with
      | Sum.inl path => hallLoop L us (applyAugPath M path)
      | Sum.inr _ => none

/-- **Hall's `distinct` procedure (`findDistinctReps`)**: computes an injective system of
distinct representatives `f : Fin m → Fin r` with `f i ∈ L i`, succeeding whenever Hall's
condition holds. -/
def findDistinctReps (L : Fin m → Finset (Fin r)) : Option (Fin m → Fin r) :=
  match hallLoop L (List.finRange m) (fun _ => none) with
  | none => none
  | some M =>
    if h : ∀ i : Fin m, (M i).isSome then
      some (fun i => (M i).get (h i))
    else
      none

lemma hallLoop_spec (L : Fin m → Finset (Fin r)) :
    ∀ (us : List (Fin m)) (M : Fin m → Option (Fin r)),
      IsPartialMatch L M →
      match hallLoop L us M with
      | some M' =>
        IsPartialMatch L M' ∧
        (∀ x, (M x).isSome → (M' x).isSome) ∧
        (∀ u ∈ us, (M' u).isSome)
      | none => ¬ SatisfiesHall L := by
  intro us
  induction us with
  | nil =>
    intro M hM
    dsimp only [hallLoop]
    exact ⟨hM, fun _ h => h, fun _ h => by simp at h⟩
  | cons u us ih =>
    intro M hM
    dsimp only [hallLoop]
    by_cases hMu : (M u).isSome
    · simp only [eq_true hMu, ↓reduceIte]
      have hrec := ih M hM
      cases hl : hallLoop L us M with
      | none => rw [hl] at hrec; exact hrec
      | some M' =>
        rw [hl] at hrec
        refine ⟨hrec.1, hrec.2.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hrec.2.1 x hMu
        · exact hrec.2.2 x hx'
    · simp only [eq_false hMu, ↓reduceIte]
      have haug := (kuhn_spec L M hM m).1 ∅ u (Finset.notMem_empty u) (by simp)
      cases ha : kuhnAugment L M m ∅ u with
      | inl path =>
        dsimp only
        rw [ha] at haug
        obtain ⟨hL', hdom', hinj', _⟩ := applyAugPath_spec hM haug
        have hM1 : IsPartialMatch L (applyAugPath M path) := ⟨hL', hinj'⟩
        have hrec := ih (applyAugPath M path) hM1
        cases hl : hallLoop L us (applyAugPath M path) with
        | none => rw [hl] at hrec; exact hrec
        | some M' =>
          rw [hl] at hrec
          refine ⟨hrec.1, fun x hx => hrec.2.1 x ((hdom' x).mpr (Or.inr hx)), fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hrec.2.1 x ((hdom' x).mpr (Or.inl rfl))
          · exact hrec.2.2 x hx'
      | inr vis =>
        dsimp only
        rw [ha] at haug
        obtain ⟨_, huV, hcl⟩ := haug
        -- `vis` directly violates Hall's condition: every `c ∈ vis.biUnion L` is matched to a unique `w ∈ vis.erase u`!
        intro hHall
        have hMu_none : M u = none := Option.not_isSome_iff_eq_none.mp hMu
        have hcard_le : (vis.biUnion L).card ≤ (vis.erase u).card := by
          have hex : ∀ c ∈ vis.biUnion L, ∃ w ∈ vis.erase u, M w = some c := by
            intro c hc
            obtain ⟨v, hv, hcv⟩ := Finset.mem_biUnion.mp hc
            obtain ⟨w, hw, hMw⟩ := hcl v (Finset.mem_sdiff.mpr ⟨hv, Finset.notMem_empty v⟩) c hcv
            have hwu : w ≠ u := fun h => by rw [h, hMu_none] at hMw; simp at hMw
            exact ⟨w, Finset.mem_erase.mpr ⟨hwu, hw⟩, hMw⟩
          let g : Fin m → Finset (Fin r) := fun w => match M w with | none => ∅ | some c => {c}
          have hsub : vis.biUnion L ⊆ (vis.erase u).biUnion g := by
            intro c hc
            obtain ⟨w, hw, hMw⟩ := hex c hc
            exact Finset.mem_biUnion.mpr ⟨w, hw, by simp [g, hMw]⟩
          calc (vis.biUnion L).card
              ≤ ((vis.erase u).biUnion g).card := Finset.card_le_card hsub
            _ ≤ ∑ w ∈ vis.erase u, (g w).card := Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ vis.erase u, 1 := Finset.sum_le_sum (fun w _ => by dsimp only [g]; cases M w <;> simp)
            _ = (vis.erase u).card := by simp
        have herase : (vis.erase u).card + 1 = vis.card := by
          rw [Finset.card_erase_of_mem huV]
          have : 1 ≤ vis.card := Finset.card_pos.mpr ⟨u, huV⟩
          omega
        have hH := hHall vis
        omega

/-- **Exact specification of Hall's `distinct` (`findDistinctReps`)**:
sound on every `some f`, and guaranteed to return `some f` whenever Hall's condition holds! -/
theorem findDistinctReps_spec (L : Fin m → Finset (Fin r)) :
    (∀ f, findDistinctReps L = some f → Function.Injective f ∧ ∀ i, f i ∈ L i) ∧
    (SatisfiesHall L → ∃ f, findDistinctReps L = some f ∧ Function.Injective f ∧ ∀ i, f i ∈ L i) := by
  have hM0 : IsPartialMatch L (fun _ => none) := ⟨fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
  have hloop := hallLoop_spec L (List.finRange m) (fun _ => none) hM0
  unfold findDistinctReps
  cases hl : hallLoop L (List.finRange m) (fun _ => none) with
  | none =>
    rw [hl] at hloop
    exact ⟨fun _ h => by simp at h, fun hHall => absurd hHall hloop⟩
  | some M =>
    rw [hl] at hloop
    obtain ⟨hM, _, hall⟩ := hloop
    have hdom : ∀ i : Fin m, (M i).isSome := fun i => hall i (List.mem_finRange i)
    simp only [hdom, implies_true, ↓reduceDIte]
    set f : Fin m → Fin r := fun i => (M i).get (hdom i)
    have hf_some : ∀ i, M i = some (f i) := fun i => by simp [f]
    have hfinj : Function.Injective f := fun i j hij =>
      hM.2 i j (f j) (hij ▸ hf_some i) (hf_some j)
    have hfmem : ∀ i, f i ∈ L i := fun i => hM.1 i (f i) (hf_some i)
    exact ⟨fun f' h => by cases h; exact ⟨hfinj, hfmem⟩, fun _ => ⟨f, rfl, hfinj, hfmem⟩⟩

/-- Placing a prescribed list assignment is independent of the matching
algorithm. The row index is the position in the ordered deleted set. -/
def place {N r : ℕ} (Q : Finset (Fin N)) (c : Fin N → Fin r) (f : Fin r → Fin r) :
    Fin N → Fin r := fun v =>
  if v ∈ Q then
    let idx := (Q.sort (· ≤ ·)).idxOf v
    if hi : idx < r then f ⟨idx, hi⟩ else c v
  else c v

theorem place_spec {N r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q : Finset (Fin N)} {c : Fin N → Fin r} {f : Fin r → Fin r}
    (hQV : Q ⊆ V) (hQc : Q.card = r) (hprop : IsProperOn G (V \ Q) r c)
    (hfinj : Function.Injective f)
    (hlist : ∀ i : Fin r, f i ∈ Finset.univ \
      (nbrsIn G (V \ Q) ((Q.sort (· ≤ ·))[i.val]'(by rw [Finset.length_sort, hQc]; exact i.isLt))).image c) :
    (∀ v ∉ Q, place Q c f v = c v) ∧ IsProperOn G V r (place Q c f) ∧
      ∀ i : Fin r, (colorClassOn V (place Q c f) i).card =
        (colorClassOn (V \ Q) c i).card + 1 := by
  set ql := Q.sort (· ≤ ·)
  have hlen : ql.length = r := by rw [Finset.length_sort, hQc]
  have hnd : ql.Nodup := Q.sort_nodup (· ≤ ·)
  let L : Fin r → Finset (Fin r) := fun i =>
    let q := ql[i.val]'(hlen.symm ▸ i.isLt)
    Finset.univ \ (nbrsIn G (V \ Q) q).image c
  have hfmem : ∀ i, f i ∈ L i := hlist
  set c' : Fin N → Fin r := fun v =>
    if v ∈ Q then
      let idx := ql.idxOf v
      if hi : idx < r then f ⟨idx, hi⟩ else c v
    else c v
  have hc'_out : ∀ v ∉ Q, c' v = c v := fun v hv => by simp [c', hv]
  have hc'_in : ∀ (i : Fin r), c' (ql[i.val]'(hlen.symm ▸ i.isLt)) = f i := by
    intro i
    set q := ql[i.val]'(hlen.symm ▸ i.isLt)
    have hqQ : q ∈ Q := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hidx : ql.idxOf q = i.val := List.Nodup.idxOf_getElem hnd i.val (hlen.symm ▸ i.isLt)
    simp only [c', hqQ, ↓reduceIte, hidx, i.isLt, ↓reduceDIte]
  have hc'_injQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → c' u ≠ c' v := by
    intro u hu v hv huv
    have huql : u ∈ ql := (Finset.mem_sort (· ≤ ·)).mpr hu
    have hvql : v ∈ ql := (Finset.mem_sort (· ≤ ·)).mpr hv
    have hui : ql.idxOf u < r := hlen ▸ List.idxOf_lt_length_of_mem huql
    have hvi : ql.idxOf v < r := hlen ▸ List.idxOf_lt_length_of_mem hvql
    have hu_eq : c' u = f ⟨ql.idxOf u, hui⟩ := by simp [c', hu, hui]
    have hv_eq : c' v = f ⟨ql.idxOf v, hvi⟩ := by simp [c', hv, hvi]
    rw [hu_eq, hv_eq]
    intro heq
    have hidx_eq : ql.idxOf u = ql.idxOf v := congrArg Fin.val (hfinj heq)
    have : u = v := by
      have h1 := List.getElem_idxOf (hlen.symm ▸ hui)
      have h2 := List.getElem_idxOf (hlen.symm ▸ hvi)
      rw [← h1, ← h2]; simp [hidx_eq]
    exact huv this
  have hprop' : IsProperOn G V r c' := by
    intro u hu v hv huv
    by_cases huQ : u ∈ Q <;> by_cases hvQ : v ∈ Q
    · exact hc'_injQ u huQ v hvQ (G.ne_of_adj huv)
    · have huql : u ∈ ql := (Finset.mem_sort (· ≤ ·)).mpr huQ
      have hui : ql.idxOf u < r := hlen ▸ List.idxOf_lt_length_of_mem huql
      have hu_eq : c' u = f ⟨ql.idxOf u, hui⟩ := by simp [c', huQ, hui]
      have hmem := hfmem ⟨ql.idxOf u, hui⟩
      have hget : ql[ql.idxOf u]'(hlen.symm ▸ hui) = u := List.getElem_idxOf (hlen.symm ▸ hui)
      simp only [L, hget, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hmem
      rw [hu_eq, hc'_out v hvQ]
      intro hcol
      exact hmem ⟨v, (mem_nbrsIn G).mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hvQ⟩, huv⟩, hcol.symm⟩
    · have hvql : v ∈ ql := (Finset.mem_sort (· ≤ ·)).mpr hvQ
      have hvi : ql.idxOf v < r := hlen ▸ List.idxOf_lt_length_of_mem hvql
      have hv_eq : c' v = f ⟨ql.idxOf v, hvi⟩ := by simp [c', hvQ, hvi]
      have hmem := hfmem ⟨ql.idxOf v, hvi⟩
      have hget : ql[ql.idxOf v]'(hlen.symm ▸ hvi) = v := List.getElem_idxOf (hlen.symm ▸ hvi)
      simp only [L, hget, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hmem
      rw [hc'_out u huQ, hv_eq]
      intro hcol
      exact hmem ⟨u, (mem_nbrsIn G).mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huQ⟩, huv.symm⟩, hcol⟩
    · rw [hc'_out u huQ, hc'_out v hvQ]
      exact hprop u (Finset.mem_sdiff.mpr ⟨hu, huQ⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvQ⟩) huv
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  have hcard' : ∀ i : Fin r, (colorClassOn V c' i).card = (colorClassOn (V \ Q) c i).card + 1 := by
    intro i
    obtain ⟨j, hfj⟩ := hfsurj i
    set q := ql[j.val]'(hlen.symm ▸ j.isLt)
    have hqQ : q ∈ Q := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hcq : c' q = i := (hc'_in j).trans hfj
    have hcc : colorClassOn V c' i = insert q (colorClassOn (V \ Q) c i) := by
      ext v
      simp only [colorClassOn, Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvV, hcv⟩
        by_cases hvQ : v ∈ Q
        · left
          by_contra hvq
          exact hc'_injQ v hvQ q hqQ hvq (hcv.trans hcq.symm)
        · right; exact ⟨⟨hvV, hvQ⟩, (hc'_out v hvQ).symm.trans hcv⟩
      · rintro (rfl | ⟨⟨hvV, hvQ⟩, hcv⟩)
        · exact ⟨hQV hqQ, hcq⟩
        · exact ⟨hvV, (hc'_out v hvQ).trans hcv⟩
    have hqnot : q ∉ colorClassOn (V \ Q) c i := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hqQ
    rw [hcc, Finset.card_insert_of_notMem hqnot]
  exact ⟨hc'_out, hprop', hcard'⟩

/-- Direct list-lift of an `r`-set `Q ⊆ V` from a proper coloring `c` of `V \ Q` (`Section 6.2`):
assigns distinct colors from `Fin r` to `Q`, each avoiding the colors of its external neighbors in `V \ Q`. -/
def directListLift {N r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V Q : Finset (Fin N)) (c : Fin N → Fin r) : Option (Fin N → Fin r) :=
  let ql := Q.sort (· ≤ ·)
  if hlen : ql.length = r then
    let L : Fin r → Finset (Fin r) := fun i =>
      let q := ql[i.val]'(hlen.symm ▸ i.isLt)
      Finset.univ \ (nbrsIn G (V \ Q) q).image c
    match findDistinctReps L with
    | none => none
    | some f =>
      some fun v =>
        if v ∈ Q then
          let idx := ql.idxOf v
          if hi : idx < r then f ⟨idx, hi⟩ else c v
        else c v
  else none

/-- Exact specification of `directListLift`: whenever `Q ⊆ V`, `Q.card = r`, `IsProperOn G (V \ Q) r c`,
and the external-avoidance lists `L` on `Q` satisfy Hall's condition, `directListLift` returns `some c'`
agreeing with `c` on `V \ Q`, properly coloring `V`, and adding `+1` to every color class size! -/
theorem directListLift_spec {N r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q : Finset (Fin N)} {c : Fin N → Fin r}
    (hQV : Q ⊆ V) (hQc : Q.card = r) (hprop : IsProperOn G (V \ Q) r c)
    (hHall : ∀ S : Finset (Fin N), S ⊆ Q →
      S.card ≤ (S.biUnion (fun q => (Finset.univ : Finset (Fin r)) \ (nbrsIn G (V \ Q) q).image c)).card) :
    ∃ c' : Fin N → Fin r,
      directListLift G V Q c = some c' ∧
      (∀ v ∉ Q, c' v = c v) ∧
      IsProperOn G V r c' ∧
      (∀ i : Fin r, (colorClassOn V c' i).card = (colorClassOn (V \ Q) c i).card + 1) := by
  unfold directListLift
  set ql := Q.sort (· ≤ ·)
  have hlen : ql.length = r := by rw [Finset.length_sort, hQc]
  have hnd : ql.Nodup := Q.sort_nodup (· ≤ ·)
  rw [dite_eq_left hlen]
  set L : Fin r → Finset (Fin r) := fun i =>
    let q := ql[i.val]'(hlen.symm ▸ i.isLt)
    Finset.univ \ (nbrsIn G (V \ Q) q).image c
  have hHall_fin : SatisfiesHall L := by
    intro S
    let S' : Finset (Fin N) := S.image (fun i : Fin r => ql[i.val]'(hlen.symm ▸ i.isLt))
    have hS'Q : S' ⊆ Q := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hinj_get : Set.InjOn (fun i : Fin r => ql[i.val]'(hlen.symm ▸ i.isLt)) (S : Set (Fin r)) := by
      intro i _ j _ hget
      have hval := (List.Nodup.getElem_inj_iff hnd).mp hget
      exact Fin.ext hval
    have hcard_eq : S'.card = S.card := Finset.card_image_of_injOn hinj_get
    have hbi_eq : S'.biUnion (fun q => Finset.univ \ (nbrsIn G (V \ Q) q).image c) = S.biUnion L := by
      ext col
      simp only [Finset.mem_biUnion, S', Finset.mem_image]
      constructor
      · rintro ⟨q, ⟨i, hiS, rfl⟩, hcol⟩; exact ⟨i, hiS, hcol⟩
      · rintro ⟨i, hiS, hcol⟩; exact ⟨ql[i.val]'(hlen.symm ▸ i.isLt), ⟨i, hiS, rfl⟩, hcol⟩
    rw [← hcard_eq, ← hbi_eq]
    exact hHall S' hS'Q
  obtain ⟨f, hfind, hfinj, hfmem⟩ := (findDistinctReps_spec L).2 hHall_fin
  dsimp only
  rw [hfind]
  exact ⟨place Q c f, rfl, place_spec G hQV hQc hprop hfinj hfmem⟩

end HallDistinct

end KKMS

