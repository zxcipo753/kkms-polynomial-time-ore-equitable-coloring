module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Data.Set.Equitable

/-
Copyright (c) 2026 Formal Papers Authors. All rights reserved.
Released under the Apache License, Version 2.0 (see LICENSE in
google-deepmind/formal-papers).

Ported from `google-deepmind/formal-papers` (`main` branch, commit
`b2c4f738f3933a9eb0929fd7f27a98fd92eaa729`):
  `PaperLib/Combinatorics/SimpleGraph/EquitableColoring.lean` (lines 1–228)

Adaptations for `CLW` (`leanprover/lean4:v4.35.0`):
- Omitted `PaperLib.Probability.Independence.DependencyGraph` and the
  `graphPower 2` / `EnergyMinimization` sections (lines 230–714), retaining the
  core `SimpleGraph.Coloring.IsEquitable` and `SimpleGraph.EquitablyColorable`
  API and exact fiber bounds.
-/

/-!
# Equitable Graph Colorings and Exact Fiber Bounds

This module provides the core finite-graph theory of equitable proper vertex colorings on
`SimpleGraph V`:
- `SimpleGraph.Coloring.IsEquitable` and `SimpleGraph.EquitablyColorable`
- `Set.ncard` and `Finset.card` characterizations
- Exact fiber bounds `⌊|V| / |α|⌋ ≤ #{v | c v = i} ≤ ⌊|V| / |α|⌋ + 1` and exact equality when
  `|α| ∣ |V|`
- Subgraph monotonicity and graph isomorphism invariance
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Equitable Colorings, Equitable Colorability, and Exact Fiber Bounds -/

section EquitableColoringAPI

variable {V W α β : Type*}

/-- A proper vertex coloring `c : G.Coloring α` is *equitable* if the extended cardinalities of any
two color classes differ by at most `1`. Using `Set.encard` avoids totalized `0` cardinalities on
infinite vertex sets while reducing cleanly to `Set.ncard` and `Finset.card` when `V` is finite. -/
def Coloring.IsEquitable {G : SimpleGraph V} (c : G.Coloring α) : Prop :=
  ∀ i j : α, {v : V | c v = i}.encard ≤ {v : V | c v = j}.encard + 1

/-- Definitional unfolding of `SimpleGraph.Coloring.IsEquitable`. -/
theorem Coloring.isEquitable_def {G : SimpleGraph V} (c : G.Coloring α) :
    c.IsEquitable = ∀ i j : α, {v : V | c v = i}.encard ≤ {v : V | c v = j}.encard + 1 := rfl

@[simp, grind =]
theorem Coloring.isEquitable_iff {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsEquitable ↔ ∀ i j : α, {v : V | c v = i}.encard ≤ {v : V | c v = j}.encard + 1 := Iff.rfl

/-- Characterization of `SimpleGraph.Coloring.IsEquitable` via `c.colorClass`. -/
theorem Coloring.isEquitable_iff_colorClass {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsEquitable ↔ ∀ i j : α, (c.colorClass i).encard ≤ (c.colorClass j).encard + 1 := Iff.rfl

/-- On a finite vertex type, a proper coloring is equitable iff its color classes satisfy
`{v | c v = i}.ncard ≤ {v | c v = j}.ncard + 1` in `ℕ`. -/
theorem Coloring.isEquitable_iff_ncard [Finite V] {G : SimpleGraph V} {c : G.Coloring α} :
    c.IsEquitable ↔ ∀ i j : α, {v : V | c v = i}.ncard ≤ {v : V | c v = j}.ncard + 1 := by
  rw [Coloring.isEquitable_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq,
    ← ENat.natCast_one, ← ENat.natCast_add, Nat.cast_le]

/-- On a `Fintype` vertex type with decidable color equality, a proper coloring is equitable iff
the fiber `Finset` cardinalities `#{v : V | c v = i}` differ by at most `1`. -/
theorem Coloring.isEquitable_iff_card_filter [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    {c : G.Coloring α} :
    c.IsEquitable ↔ ∀ i j : α, #{v : V | c v = i} ≤ #{v : V | c v = j} + 1 := by
  have hcard : ∀ i : α, ({v : V | c v = i} : Set V).ncard = #{v : V | c v = i} := fun i ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  simp_rw [Coloring.isEquitable_iff_ncard, hcard]

/-- On a `Fintype` vertex type and color set with decidable equality, `c.IsEquitable` coincides
with `Set.EquitableOn` on `Set.univ` for `i ↦ #{v : V | c v = i}`. -/
theorem Coloring.isEquitable_iff_equitableOn_univ [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    {c : G.Coloring α} :
    c.IsEquitable ↔ Set.EquitableOn (Set.univ : Set α) (fun i : α ↦ #{v : V | c v = i}) := by
  rw [Coloring.isEquitable_iff_card_filter]
  exact ⟨fun h i j _ _ ↦ h i j, fun h i j ↦ h (Set.mem_univ i) (Set.mem_univ j)⟩

private lemma sum_card_filter_eq_card [Fintype V] [Fintype α] [DecidableEq α] (c : V → α) :
    (∑ i : α, #{v : V | c v = i}) = Fintype.card V := by
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]

/-- Lower fiber bound for an equitable coloring on finite vertex and color sets: every color class
has size at least `Fintype.card V / Fintype.card α` (note `i : α` guarantees `Fintype.card α` is
positive). -/
theorem Coloring.card_div_le_card_filter_of_isEquitable [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {c : G.Coloring α} (hc : c.IsEquitable) (i : α) :
    Fintype.card V / Fintype.card α ≤ #{v : V | c v = i} := by
  have heq : Set.EquitableOn ((Finset.univ : Finset α) : Set α) (fun j ↦ #{v : V | c v = j}) := by
    simpa using (Coloring.isEquitable_iff_equitableOn_univ (c := c)).mp hc
  simpa only [sum_card_filter_eq_card, Finset.card_univ] using
    Finset.EquitableOn.le heq (Finset.mem_univ i)

/-- Upper fiber bound for an equitable coloring on finite vertex and color sets: every color class
has size at most `Fintype.card V / Fintype.card α + 1`. -/
theorem Coloring.card_filter_le_of_isEquitable [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {c : G.Coloring α} (hc : c.IsEquitable) (i : α) :
    #{v : V | c v = i} ≤ Fintype.card V / Fintype.card α + 1 := by
  have heq : Set.EquitableOn ((Finset.univ : Finset α) : Set α) (fun j ↦ #{v : V | c v = j}) := by
    simpa using (Coloring.isEquitable_iff_equitableOn_univ (c := c)).mp hc
  simpa only [sum_card_filter_eq_card, Finset.card_univ] using
    Finset.EquitableOn.le_add_one heq (Finset.mem_univ i)

/-- Exact two-value fiber characterization for an equitable coloring on finite vertex and color
sets: every color class has size `⌊|V| / |α|⌋` or `⌊|V| / |α|⌋ + 1`. -/
theorem Coloring.card_filter_eq_or_eq_add_one_of_isEquitable [Fintype V] [Fintype α]
    [DecidableEq α] {G : SimpleGraph V} {c : G.Coloring α} (hc : c.IsEquitable)
    (i : α) :
    #{v : V | c v = i} = Fintype.card V / Fintype.card α ∨
      #{v : V | c v = i} = Fintype.card V / Fintype.card α + 1 :=
  Nat.le_and_le_add_one_iff.mp
    ⟨Coloring.card_div_le_card_filter_of_isEquitable hc i,
      Coloring.card_filter_le_of_isEquitable hc i⟩

/-- When `Fintype.card α` divides `Fintype.card V`, every color class of an equitable coloring has
exact size `Fintype.card V / Fintype.card α`. -/
theorem Coloring.card_filter_eq_div_of_isEquitable_of_dvd [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {c : G.Coloring α} (hc : c.IsEquitable)
    (hdvd : Fintype.card α ∣ Fintype.card V) (i : α) :
    #{v : V | c v = i} = Fintype.card V / Fintype.card α := by
  set q := Fintype.card V / Fintype.card α
  have hsum : ∑ j : α, #{v : V | c v = j} = ∑ _j : α, q := by
    rw [sum_card_filter_eq_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact (Nat.mul_div_cancel' hdvd).symm
  have hge : ∀ j ∈ (Finset.univ : Finset α), q ≤ #{v : V | c v = j} :=
    fun j _ ↦ Coloring.card_div_le_card_filter_of_isEquitable hc j
  exact ((Finset.sum_eq_sum_iff_of_le hge).mp hsum.symm i (Finset.mem_univ i)).symm

/-- Subgraph monotonicity of `SimpleGraph.Coloring.IsEquitable` along `G ≤ H`. -/
theorem Coloring.isEquitable_of_le {G H : SimpleGraph V} (hGH : G ≤ H) {c : H.Coloring α}
    (hc : c.IsEquitable) : Coloring.IsEquitable (c.comap (Hom.ofLE hGH)) := hc

/-- Equivalence of `SimpleGraph.Coloring.IsEquitable` under graph isomorphism and color bijection
(`SimpleGraph.coloringCongr`). -/
theorem Coloring.isEquitable_coloringCongr_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (g : α ≃ β) {c : G.Coloring α} :
    (coloringCongr f g c).IsEquitable ↔ c.IsEquitable := by
  have hfiber : ∀ b : β, {w : W | coloringCongr f g c w = b}.encard =
      {v : V | c v = g.symm b}.encard := fun b ↦ by
    rw [← f.toEquiv.injective.encard_image]
    congr 1; ext w
    constructor
    · intro hw
      refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
      change c (f.symm w) = g.symm b
      have hw' : g (c (f.symm w)) = b := hw
      exact g.injective (by simpa using hw')
    · rintro ⟨v, hv, rfl⟩
      change g (c (f.symm (f v))) = b
      rw [f.symm_apply_apply, hv, g.apply_symm_apply]
  simp only [Coloring.isEquitable_iff, hfiber]
  exact ⟨fun h i j ↦ by simpa using h (g i) (g j), fun h b₁ b₂ ↦ h (g.symm b₁) (g.symm b₂)⟩

/-- A simple graph `G` is *equitably `n`-colorable* if it admits an equitable proper coloring with
`Fin n`. -/
def EquitablyColorable (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ c : G.Coloring (Fin n), c.IsEquitable

/-- Definitional unfolding of `SimpleGraph.EquitablyColorable`. -/
theorem equitablyColorable_def (G : SimpleGraph V) (n : ℕ) :
    G.EquitablyColorable n = ∃ c : G.Coloring (Fin n), c.IsEquitable := rfl

@[simp, grind =]
theorem equitablyColorable_iff {G : SimpleGraph V} {n : ℕ} :
    G.EquitablyColorable n ↔ ∃ c : G.Coloring (Fin n), c.IsEquitable := Iff.rfl

/-- Every equitably `n`-colorable graph is `n`-colorable. -/
theorem EquitablyColorable.colorable {G : SimpleGraph V} {n : ℕ} (h : G.EquitablyColorable n) :
    G.Colorable n := let ⟨c, _⟩ := h; ⟨c⟩

/-- Subgraph monotonicity of equitable colorability: if `G ≤ H` and `H` is equitably `n`-colorable,
then `G` is equitably `n`-colorable. -/
theorem EquitablyColorable.mono {G H : SimpleGraph V} {n : ℕ} (hGH : G ≤ H)
    (hH : H.EquitablyColorable n) : G.EquitablyColorable n :=
  let ⟨c, hc⟩ := hH; ⟨c.comap (Hom.ofLE hGH), Coloring.isEquitable_of_le hGH hc⟩

/-- Graph isomorphism preserves equitable `n`-colorability. -/
theorem Iso.equitablyColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n : ℕ} :
    G.EquitablyColorable n ↔ H.EquitablyColorable n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨coloringCongr e (.refl _) c, (Coloring.isEquitable_coloringCongr_iff ..).mpr hc⟩,
   fun ⟨c, hc⟩ ↦
     ⟨coloringCongr e.symm (.refl _) c, (Coloring.isEquitable_coloringCongr_iff ..).mpr hc⟩⟩

theorem equitablyColorable_zero_iff {G : SimpleGraph V} :
    G.EquitablyColorable 0 ↔ IsEmpty V :=
  ⟨fun h ↦ h.colorable.isEmpty, fun _ ↦ ⟨Coloring.ofIsEmpty, fun i ↦ i.elim0⟩⟩

end EquitableColoringAPI

end SimpleGraph
