module

public import KKOre.Basic
public import KKOre.Lift
public import KKOre.AccessDom
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Balance After Deletion for `b = 2` and `3 ≤ b < r` (Section 6.1 & Section 8.4)

Proves:
- Exact imbalanced colorings of exceptional bicliques `K_{m, 2b - m}` (`m` odd):
  - `(1, 3, 2, ..., 2)` for any distinct pair of colors `i₁ ≠ i₂`
  - `(1, 2, ..., 2)` on `K_{m, 2b - m} - v` for any `v` and any distinguished color `i₁`
- Bipartite `b = 2` graphs with `θ(H) ≤ 4`:
  - Every connected component is either `K_{1,3}` (`IsExceptionalBicliqueAt 2`) or has
    `maxDegree ≤ 2` and is equitably `2`-colorable (via `|V| - 1 ≤ |E| ≤ 2|A|, 2|B|`).
  - Without `K_{1,3}`, balances at every order.
  - At odd order, balances even with `K_{1,3}` components!
- `3 ≤ b < r` graphs with `θ(H) ≤ 2b` and `CliqueFree (b + 1)` (using `hmin.hmin_r`):
  - Balances at every non-divisible order `¬ b ∣ |V|`, even with exceptional bicliques!
- Unified deletion theorems for `2 ≤ b < r`:
  - `balance_nondivisible`: any `b`-palette graph without hard components balances at `¬ b ∣ |V|`
  - `balance_delete_from_clean`: clean properly `b`-colored graph of order `bq + 1` balances
    after deleting ANY vertex `v`
  - `balance_delete_from_exceptional`: properly `b`-colored graph of order `bs + 1` balances
    after deleting ANY vertex `v` of an exceptional biclique component
  - `balance_with_short_piece_and_biclique`: setting aside a piece with a `(q_P - 1, q_P, ..., q_P)`
    coloring (`K_{b-1}` or odd-order path) AND an exceptional biclique beside a `1 mod b` remainder
    yields an equal `b`-coloring (used in Section 8.4)!
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate

namespace KKOre

section ExceptionalBicliqueColoring
open Classical

/-- Helper: color `K_{m, 2b - m}` (`m` odd, `1 ≤ m ≤ 2b - 1`, `b ≥ 2`) with sizes
`1` at `i₁`, `3` at `i₂`, and `2` at every other color `j ∉ {i₁, i₂}`! -/
theorem color_exceptional_biclique_imbalanced {b m : ℕ} (hb : 2 ≤ b)
    (hodd : Odd m) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * b - 1)
    {i₁ i₂ : Fin b} (hne : i₁ ≠ i₂) :
    ∃ c : (Fin m ⊕ Fin (2 * b - m)) → Fin b,
      IsProper (completeBipartiteGraph (Fin m) (Fin (2 * b - m))) c ∧
      (colorClass c i₁).card = 1 ∧
      (colorClass c i₂).card = 3 ∧
      ∀ j : Fin b, j ≠ i₁ → j ≠ i₂ → (colorClass c j).card = 2 := by
  -- First handle the case `3 ≤ m`, then obtain `m = 1` by swapping shores.
  suffices hge3 : ∀ {m₁ m₂ : ℕ}, Odd m₁ → 3 ≤ m₁ → 1 ≤ m₂ → m₁ + m₂ = 2 * b →
      ∃ c : (Fin m₁ ⊕ Fin m₂) → Fin b,
        IsProper (completeBipartiteGraph (Fin m₁) (Fin m₂)) c ∧
        (colorClass c i₁).card = 1 ∧
        (colorClass c i₂).card = 3 ∧
        ∀ j : Fin b, j ≠ i₁ → j ≠ i₂ → (colorClass c j).card = 2 by
    by_cases hm3 : 3 ≤ m
    · exact hge3 hodd hm3 (by omega) (by omega)
    · have hm_eq1 : m = 1 := by rcases hodd with ⟨k, rfl⟩; omega
      have hodd2 : Odd (2 * b - m) := by rcases hodd with ⟨k, rfl⟩; exact ⟨b - k - 1, by omega⟩
      obtain ⟨c', hc'_prop, hc'_1, hc'_2, hc'_oth⟩ := hge3 hodd2 (by omega) (by omega) (by omega)
      let swap : (Fin m ⊕ Fin (2 * b - m)) ≃ (Fin (2 * b - m) ⊕ Fin m) := Equiv.sumComm _ _
      refine ⟨fun x => c' (swap x), ?_, ?_, ?_, ?_⟩
      · intro u v huv
        apply hc'_prop (swap u) (swap v)
        cases u <;> cases v <;> simp [swap] at huv ⊢
      · have hbij : (colorClass (fun x => c' (swap x)) i₁).card = (colorClass c' i₁).card :=
          Finset.card_bij (fun x _ => swap x)
            (fun x hx => by simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
            (fun _ _ _ _ h => swap.injective h)
            (fun y hy => ⟨swap.symm y, by simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; simpa using hy, swap.apply_symm_apply y⟩)
        rw [hbij]; exact hc'_1
      · have hbij : (colorClass (fun x => c' (swap x)) i₂).card = (colorClass c' i₂).card :=
          Finset.card_bij (fun x _ => swap x)
            (fun x hx => by simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
            (fun _ _ _ _ h => swap.injective h)
            (fun y hy => ⟨swap.symm y, by simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; simpa using hy, swap.apply_symm_apply y⟩)
        rw [hbij]; exact hc'_2
      · intro j hj1 hj2
        have hbij : (colorClass (fun x => c' (swap x)) j).card = (colorClass c' j).card :=
          Finset.card_bij (fun x _ => swap x)
            (fun x hx => by simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
            (fun _ _ _ _ h => swap.injective h)
            (fun y hy => ⟨swap.symm y, by simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; simpa using hy, swap.apply_symm_apply y⟩)
        rw [hbij]; exact hc'_oth j hj1 hj2
  -- Proof for `3 ≤ m₁`, `Odd m₁`, `1 ≤ m₂`, `m₁ + m₂ = 2b`:
  intro m₁ m₂ hodd1 hm1_3 hm2_1 hsum
  rcases hodd1 with ⟨k, rfl⟩
  -- `m₁ = 2*k + 1 ≥ 3` so `k ≥ 1`. Let `p = k - 1`, `q = b - 2 - p` so `m₁ = 3 + 2p`, `m₂ = 1 + 2q`, `p + q = b - 2`.
  have hk1 : 1 ≤ k := by omega
  let p : ℕ := k - 1
  let q : ℕ := b - 2 - p
  have hm1_eq : 2 * k + 1 = 3 + 2 * p := by omega
  have hm2_eq : m₂ = 1 + 2 * q := by omega
  have hpq : p + q = b - 2 := by omega
  -- Enumerate the `b - 2` colors outside `{i₁, i₂}`!
  let others : Finset (Fin b) := (Finset.univ.erase i₁).erase i₂
  have hcard_oth : others.card = b - 2 := by
    have hi2_mem : i₂ ∈ (Finset.univ : Finset (Fin b)).erase i₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
    rw [Finset.card_erase_of_mem hi2_mem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  let eOth : Fin (b - 2) ≃ others := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_oth])).symm
  -- Color `.inl x`: `0, 1, 2 ↦ i₂`; `3 + t ↦ eOth ⟨t / 2, _⟩` (first `p` colors of `others`).
  -- Color `.inr y`: `0 ↦ i₁`; `1 + t ↦ eOth ⟨p + t / 2, _⟩` (last `q` colors of `others`).
  let c : (Fin (2 * k + 1) ⊕ Fin m₂) → Fin b := fun x =>
    match x with
    | .inl a =>
      if h : a.val < 3 then i₂
      else (eOth ⟨(a.val - 3) / 2, by omega⟩).1
    | .inr a =>
      if h : a.val = 0 then i₁
      else (eOth ⟨p + (a.val - 1) / 2, by omega⟩).1
  have hoth_ne1 : ∀ idx : Fin (b - 2), (eOth idx).1 ≠ i₁ := fun idx =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (eOth idx).2).2).1
  have hoth_ne2 : ∀ idx : Fin (b - 2), (eOth idx).1 ≠ i₂ := fun idx =>
    (Finset.mem_erase.mp (eOth idx).2).1
  -- Disjointness of colors used on `.inl` vs `.inr` gives properness!
  have hdisj_LR : ∀ (a : Fin (2 * k + 1)) (d : Fin m₂), c (.inl a) ≠ c (.inr d) := by
    intro a d
    simp only [c]
    split_ifs with ha hd hd
    · exact hne.symm
    · exact (hoth_ne2 _).symm
    · exact hoth_ne1 _
    · intro hEq
      have hidx := eOth.injective (Subtype.ext hEq)
      have hval := congrArg Fin.val hidx
      simp only at hval
      omega
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · rintro (a | a) (d | d) h
    · simp at h
    · exact hdisj_LR a d
    · exact (hdisj_LR d a).symm
    · simp at h
  · -- `|class i₁| = 1`: only `.inr ⟨0, _⟩`
    have hset : colorClass c i₁ = {.inr ⟨0, by omega⟩} := by
      ext x
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      cases x with
      | inl a =>
        simp only [c, reduceCtorEq, iff_false]
        split_ifs
        · exact hne.symm
        · exact hoth_ne1 _
      | inr a =>
        simp only [c, Sum.inr.injEq]
        split_ifs with h0
        · exact ⟨fun _ => Fin.ext h0, fun _ => rfl⟩
        · exact ⟨fun h => False.elim (hoth_ne1 _ h), fun h => False.elim (h0 (congrArg Fin.val h))⟩
    rw [hset, Finset.card_singleton]
  · -- `|class i₂| = 3`: `.inl 0, .inl 1, .inl 2`
    have hset : colorClass c i₂ = {.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, .inl ⟨2, by omega⟩} := by
      ext x
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases x with
      | inl a =>
        simp only [c, Sum.inl.injEq]
        split_ifs with ha
        · constructor
          · intro _; have : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
            rcases this with h0 | h1 | h2
            · left; exact Fin.ext h0
            · right; left; exact Fin.ext h1
            · right; right; exact Fin.ext h2
          · intro _; rfl
        · constructor
          · intro h; exact False.elim (hoth_ne2 _ h)
          · rintro (h | h | h) <;>
            · have hv := congrArg Fin.val h; simp only at hv; omega
      | inr a =>
        simp only [c, reduceCtorEq, or_self, iff_false]
        split_ifs
        · exact hne
        · exact hoth_ne2 _
    rw [hset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]; omega
  · -- For `j ∉ {i₁, i₂}`, `j = (eOth idx).1` for unique `idx : Fin (b - 2)`
    intro j hj1 hj2
    have hj_mem : j ∈ others := Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩⟩
    set idx := eOth.symm ⟨j, hj_mem⟩
    have hj_eq : (eOth idx).1 = j := congrArg Subtype.val (eOth.apply_symm_apply ⟨j, hj_mem⟩)
    by_cases hlt_p : idx.val < p
    · -- `j` gets `.inl (3 + 2*idx)` and `.inl (3 + 2*idx + 1)`
      let x₁ : Fin (2 * k + 1) ⊕ Fin m₂ := .inl ⟨3 + 2 * idx.val, by omega⟩
      let x₂ : Fin (2 * k + 1) ⊕ Fin m₂ := .inl ⟨3 + 2 * idx.val + 1, by omega⟩
      have hset : colorClass c j = {x₁, x₂} := by
        ext x
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        cases x with
        | inl a =>
          simp only [c, x₁, x₂, Sum.inl.injEq]
          split_ifs with ha
          · exact ⟨fun h => False.elim (hj2 h.symm), fun h => by
              rcases h with h | h <;> (have := congrArg Fin.val h; simp at this; omega)⟩
          · constructor
            · intro h
              have hidx : (⟨(a.val - 3) / 2, by omega⟩ : Fin (b - 2)) = idx :=
                eOth.injective (Subtype.ext (h.trans hj_eq.symm))
              have hval : (a.val - 3) / 2 = idx.val := congrArg Fin.val hidx
              have hcases : a.val = 3 + 2 * idx.val ∨ a.val = 3 + 2 * idx.val + 1 := by omega
              rcases hcases with h1 | h2
              · left; exact Fin.ext h1
              · right; exact Fin.ext h2
            · rintro (h | h) <;>
              · have hval := congrArg Fin.val h
                simp only at hval
                have hfin : (⟨(a.val - 3) / 2, by omega⟩ : Fin (b - 2)) = idx := Fin.ext (by simp only; omega)
                rw [hfin, hj_eq]
        | inr a =>
          simp only [c, x₁, x₂, reduceCtorEq, or_self, iff_false]
          split_ifs with ha
          · exact hj1.symm
          · intro h
            have hidx : (⟨p + (a.val - 1) / 2, by omega⟩ : Fin (b - 2)) = idx :=
              eOth.injective (Subtype.ext (h.trans hj_eq.symm))
            have hval : p + (a.val - 1) / 2 = idx.val := congrArg Fin.val hidx
            omega
      rw [hset, Finset.card_pair]
      intro hEq
      have hval := congrArg Fin.val (Sum.inl.inj hEq)
      simp only at hval
      omega
    · -- `j` gets `.inr (1 + 2*(idx - p))` and `.inr (1 + 2*(idx - p) + 1)`
      let t := idx.val - p
      let x₁ : Fin (2 * k + 1) ⊕ Fin m₂ := .inr ⟨1 + 2 * t, by omega⟩
      let x₂ : Fin (2 * k + 1) ⊕ Fin m₂ := .inr ⟨1 + 2 * t + 1, by omega⟩
      have hset : colorClass c j = {x₁, x₂} := by
        ext x
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        cases x with
        | inl a =>
          simp only [c, x₁, x₂, reduceCtorEq, or_self, iff_false]
          split_ifs with ha
          · exact hj2.symm
          · intro h
            have hidx : (⟨(a.val - 3) / 2, by omega⟩ : Fin (b - 2)) = idx :=
              eOth.injective (Subtype.ext (h.trans hj_eq.symm))
            have hval : (a.val - 3) / 2 = idx.val := congrArg Fin.val hidx
            omega
        | inr a =>
          simp only [c, x₁, x₂, Sum.inr.injEq]
          split_ifs with ha
          · exact ⟨fun h => False.elim (hj1 h.symm), fun h => by
              rcases h with h | h <;> (have := congrArg Fin.val h; simp at this; omega)⟩
          · constructor
            · intro h
              have hidx : (⟨p + (a.val - 1) / 2, by omega⟩ : Fin (b - 2)) = idx :=
                eOth.injective (Subtype.ext (h.trans hj_eq.symm))
              have hval : p + (a.val - 1) / 2 = idx.val := congrArg Fin.val hidx
              have hcases : a.val = 1 + 2 * t ∨ a.val = 1 + 2 * t + 1 := by omega
              rcases hcases with h1 | h2
              · left; exact Fin.ext h1
              · right; exact Fin.ext h2
            · rintro (h | h) <;>
              · have hval := congrArg Fin.val h
                simp only at hval
                have hfin : (⟨p + (a.val - 1) / 2, by omega⟩ : Fin (b - 2)) = idx := Fin.ext (by simp only; omega)
                rw [hfin, hj_eq]
      rw [hset, Finset.card_pair]
      intro hEq
      have hval := congrArg Fin.val (Sum.inr.inj hEq)
      simp only at hval
      omega

/-- Coloring `K_{m, 2b - m} - v₀` (`m` odd, `b ≥ 2`) with sizes `1` at `i₁` and `2` at every `j ≠ i₁`. -/
theorem color_exceptional_biclique_minus_one {b m : ℕ} (hb : 2 ≤ b)
    (hodd : Odd m) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * b - 1)
    (v₀ : Fin m ⊕ Fin (2 * b - m)) (i₁ : Fin b) :
    ∃ c : {x : Fin m ⊕ Fin (2 * b - m) // x ≠ v₀} → Fin b,
      IsProper ((completeBipartiteGraph (Fin m) (Fin (2 * b - m))).induce {x | x ≠ v₀}) c ∧
      (colorClass c i₁).card = 1 ∧
      ∀ j : Fin b, j ≠ i₁ → (colorClass c j).card = 2 := by
  -- Deleting `v₀` leaves one odd shore (size `2q + 1`) and one even shore (size `2p`) with `p + q = b - 1`.
  -- Color the two shores independently on `Fin (2*p)` and `Fin (2*q + 1)`!
  suffices hpart : ∀ (p q : ℕ), p + q = b - 1 →
      ∃ (cE : Fin (2 * p) → Fin b) (cO : Fin (2 * q + 1) → Fin b),
        (∀ x y, cE x ≠ cO y) ∧
        (Finset.univ.filter (fun x => cE x = i₁)).card + (Finset.univ.filter (fun y => cO y = i₁)).card = 1 ∧
        ∀ j : Fin b, j ≠ i₁ →
          (Finset.univ.filter (fun x => cE x = j)).card + (Finset.univ.filter (fun y => cO y = j)).card = 2 by
    cases v₀ with
    | inl a₀ =>
      -- Left shore loses `a₀`: size `m - 1 = 2*p`; right shore has size `2b - m = 2*q + 1`.
      rcases hodd with ⟨p, rfl⟩
      let q := b - 1 - p
      have hpq : p + q = b - 1 := by omega
      have hleft_card : Fintype.card {a : Fin (2 * p + 1) // a ≠ a₀} = 2 * p := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
      have hright_card : 2 * b - (2 * p + 1) = 2 * q + 1 := by omega
      let eL : {a : Fin (2 * p + 1) // a ≠ a₀} ≃ Fin (2 * p) := Fintype.equivFinOfCardEq hleft_card
      let eR : Fin (2 * b - (2 * p + 1)) ≃ Fin (2 * q + 1) := finCongr hright_card
      obtain ⟨cE, cO, hdisj, h1, h2⟩ := hpart p q hpq
      let eSub : {x : Fin (2 * p + 1) ⊕ Fin (2 * b - (2 * p + 1)) // x ≠ .inl a₀} ≃
          Fin (2 * p) ⊕ Fin (2 * q + 1) :=
        { toFun := fun ⟨x, hx⟩ => match x with
            | .inl a => .inl (eL ⟨a, fun h => hx (congrArg Sum.inl h)⟩)
            | .inr d => .inr (eR d)
          invFun := Sum.elim
            (fun u => ⟨.inl (eL.symm u).1, fun h => (eL.symm u).2 (Sum.inl.inj h)⟩)
            (fun v => ⟨.inr (eR.symm v), by simp⟩)
          left_inv := fun ⟨x, hx⟩ => by
            cases x with
            | inl a => simp
            | inr d => simp
          right_inv := by rintro (u | v) <;> simp }
      let c : {x // x ≠ Sum.inl a₀} → Fin b := fun x => Sum.elim cE cO (eSub x)
      have hfib : ∀ k : Fin b, (colorClass c k).card =
          (Finset.univ.filter (fun u => cE u = k)).card + (Finset.univ.filter (fun v => cO v = k)).card := by
        intro k
        have h1 : (colorClass c k).card = (Finset.univ.filter (fun z : Fin (2 * p) ⊕ Fin (2 * q + 1) => Sum.elim cE cO z = k)).card := by
          refine Finset.card_bij (fun x _ => eSub x) ?_ (fun _ _ _ _ h => eSub.injective h) ?_
          · intro x hx
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c] at hx ⊢
            exact hx
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            exact ⟨eSub.symm z, by simp [colorClass, c, hz], eSub.apply_symm_apply z⟩
        rw [h1]
        have eS : {z : Fin (2 * p) ⊕ Fin (2 * q + 1) // Sum.elim cE cO z = k} ≃
            {u : Fin (2 * p) // cE u = k} ⊕ {v : Fin (2 * q + 1) // cO v = k} :=
          { toFun := fun ⟨z, hz⟩ => match z with
              | .inl u => .inl ⟨u, hz⟩
              | .inr v => .inr ⟨v, hz⟩
            invFun := Sum.elim (fun ⟨u, hu⟩ => ⟨.inl u, hu⟩) (fun ⟨v, hv⟩ => ⟨.inr v, hv⟩)
            left_inv := by rintro ⟨u | v, hz⟩ <;> rfl
            right_inv := by rintro (⟨u, hu⟩ | ⟨v, hv⟩) <;> rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr eS, Fintype.card_sum,
          Fintype.card_subtype, Fintype.card_subtype]
      refine ⟨c, ?_, by rw [hfib]; exact h1, fun j hj => by rw [hfib]; exact h2 j hj⟩
      intro ⟨x, hx⟩ ⟨y, hy⟩ hadj
      cases x with
      | inl a =>
        cases y with
        | inl _ => simp at hadj
        | inr d => exact hdisj _ _
      | inr d =>
        cases y with
        | inl a => exact (hdisj _ _).symm
        | inr _ => simp at hadj
    | inr d₀ =>
      -- Right shore loses `d₀`: size `2b - m - 1 = 2*p`; left shore has size `m = 2*q + 1`.
      rcases hodd with ⟨q, rfl⟩
      let p := b - 1 - q
      have hpq : p + q = b - 1 := by omega
      have hright_card : Fintype.card {d : Fin (2 * b - (2 * q + 1)) // d ≠ d₀} = 2 * p := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
      let eR : {d : Fin (2 * b - (2 * q + 1)) // d ≠ d₀} ≃ Fin (2 * p) := Fintype.equivFinOfCardEq hright_card
      obtain ⟨cE, cO, hdisj, h1, h2⟩ := hpart p q hpq
      let eSub : {x : Fin (2 * q + 1) ⊕ Fin (2 * b - (2 * q + 1)) // x ≠ .inr d₀} ≃
          Fin (2 * p) ⊕ Fin (2 * q + 1) :=
        { toFun := fun ⟨x, hx⟩ => match x with
            | .inl a => .inr a
            | .inr d => .inl (eR ⟨d, fun h => hx (congrArg Sum.inr h)⟩)
          invFun := Sum.elim
            (fun u => ⟨.inr (eR.symm u).1, fun h => (eR.symm u).2 (Sum.inr.inj h)⟩)
            (fun v => ⟨.inl v, by simp⟩)
          left_inv := fun ⟨x, hx⟩ => by
            cases x with
            | inl a => simp
            | inr d => simp
          right_inv := by rintro (u | v) <;> simp }
      let c : {x // x ≠ Sum.inr d₀} → Fin b := fun x => Sum.elim cE cO (eSub x)
      have hfib : ∀ k : Fin b, (colorClass c k).card =
          (Finset.univ.filter (fun u => cE u = k)).card + (Finset.univ.filter (fun v => cO v = k)).card := by
        intro k
        have h1 : (colorClass c k).card = (Finset.univ.filter (fun z : Fin (2 * p) ⊕ Fin (2 * q + 1) => Sum.elim cE cO z = k)).card := by
          refine Finset.card_bij (fun x _ => eSub x) ?_ (fun _ _ _ _ h => eSub.injective h) ?_
          · intro x hx
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c] at hx ⊢
            exact hx
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            exact ⟨eSub.symm z, by simp [colorClass, c, hz], eSub.apply_symm_apply z⟩
        rw [h1]
        have eS : {z : Fin (2 * p) ⊕ Fin (2 * q + 1) // Sum.elim cE cO z = k} ≃
            {u : Fin (2 * p) // cE u = k} ⊕ {v : Fin (2 * q + 1) // cO v = k} :=
          { toFun := fun ⟨z, hz⟩ => match z with
              | .inl u => .inl ⟨u, hz⟩
              | .inr v => .inr ⟨v, hz⟩
            invFun := Sum.elim (fun ⟨u, hu⟩ => ⟨.inl u, hu⟩) (fun ⟨v, hv⟩ => ⟨.inr v, hv⟩)
            left_inv := by rintro ⟨u | v, hz⟩ <;> rfl
            right_inv := by rintro (⟨u, hu⟩ | ⟨v, hv⟩) <;> rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr eS, Fintype.card_sum,
          Fintype.card_subtype, Fintype.card_subtype]
      refine ⟨c, ?_, by rw [hfib]; exact h1, fun j hj => by rw [hfib]; exact h2 j hj⟩
      intro ⟨x, hx⟩ ⟨y, hy⟩ hadj
      cases x with
      | inl a =>
        cases y with
        | inl _ => simp at hadj
        | inr d => exact (hdisj _ _).symm
      | inr d =>
        cases y with
        | inl a => exact hdisj _ _
        | inr _ => simp at hadj
  -- Prove `hpart`
  intro p q hpq
  let others : Finset (Fin b) := Finset.univ.erase i₁
  have hcard_oth : others.card = b - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
  let eOth : Fin (b - 1) ≃ others := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_oth])).symm
  have hoth_ne1 : ∀ idx : Fin (b - 1), (eOth idx).1 ≠ i₁ := fun idx => (Finset.mem_erase.mp (eOth idx).2).1
  let cE : Fin (2 * p) → Fin b := fun u => (eOth ⟨u.val / 2, by omega⟩).1
  let cO : Fin (2 * q + 1) → Fin b := fun v =>
    if h : v.val = 0 then i₁ else (eOth ⟨p + (v.val - 1) / 2, by omega⟩).1
  refine ⟨cE, cO, ?_, ?_, ?_⟩
  · intro u v
    simp only [cE, cO]
    split_ifs with hv
    · exact hoth_ne1 _
    · intro hEq
      have hval := congrArg Fin.val (eOth.injective (Subtype.ext hEq))
      simp only at hval; omega
  · have hE0 : Finset.univ.filter (fun u : Fin (2 * p) => cE u = i₁) = ∅ := by
      ext u; simp [cE, hoth_ne1]
    have hO1 : Finset.univ.filter (fun v : Fin (2 * q + 1) => cO v = i₁) = {⟨0, by omega⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, cO]
      split_ifs with h0
      · exact ⟨fun _ => Fin.ext h0, fun _ => rfl⟩
      · exact ⟨fun h => False.elim (hoth_ne1 _ h), fun h => False.elim (h0 (congrArg Fin.val h))⟩
    rw [hE0, hO1, Finset.card_empty, Finset.card_singleton]
  · intro j hj1
    have hj_mem : j ∈ others := Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩
    set idx := eOth.symm ⟨j, hj_mem⟩
    have hj_eq : (eOth idx).1 = j := congrArg Subtype.val (eOth.apply_symm_apply ⟨j, hj_mem⟩)
    by_cases hlt_p : idx.val < p
    · have hE2 : Finset.univ.filter (fun u : Fin (2 * p) => cE u = j) =
          {⟨2 * idx.val, by omega⟩, ⟨2 * idx.val + 1, by omega⟩} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, cE]
        constructor
        · intro h
          have hval : u.val / 2 = idx.val := congrArg Fin.val (eOth.injective (Subtype.ext (h.trans hj_eq.symm)))
          have hcases : u.val = 2 * idx.val ∨ u.val = 2 * idx.val + 1 := by omega
          rcases hcases with h1 | h2
          · left; exact Fin.ext h1
          · right; exact Fin.ext h2
        · rintro (h | h) <;>
          · have hval := congrArg Fin.val h
            simp only at hval
            have hfin : (⟨u.val / 2, by omega⟩ : Fin (b - 1)) = idx := Fin.ext (by simp only; omega)
            rw [hfin, hj_eq]
      have hO0 : Finset.univ.filter (fun v : Fin (2 * q + 1) => cO v = j) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, cO]
        split_ifs with h0
        · exact hj1.symm
        · intro h
          have hval : p + (v.val - 1) / 2 = idx.val :=
            congrArg Fin.val (eOth.injective (Subtype.ext (h.trans hj_eq.symm)))
          omega
      rw [hE2, hO0, Finset.card_empty, Finset.card_pair]
      intro h; have hval := congrArg Fin.val h; simp only at hval; omega
    · have hE0 : Finset.univ.filter (fun u : Fin (2 * p) => cE u = j) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, cE]
        intro h
        have hval : u.val / 2 = idx.val := congrArg Fin.val (eOth.injective (Subtype.ext (h.trans hj_eq.symm)))
        omega
      let t := idx.val - p
      have hO2 : Finset.univ.filter (fun v : Fin (2 * q + 1) => cO v = j) =
          {⟨1 + 2 * t, by omega⟩, ⟨1 + 2 * t + 1, by omega⟩} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, cO]
        split_ifs with h0
        · exact ⟨fun h => False.elim (hj1 h.symm), fun h => by
            rcases h with h | h <;> (have := congrArg Fin.val h; simp at this; omega)⟩
        · constructor
          · intro h
            have hval : p + (v.val - 1) / 2 = idx.val :=
              congrArg Fin.val (eOth.injective (Subtype.ext (h.trans hj_eq.symm)))
            have hcases : v.val = 1 + 2 * t ∨ v.val = 1 + 2 * t + 1 := by omega
            rcases hcases with h1 | h2
            · left; exact Fin.ext h1
            · right; exact Fin.ext h2
          · rintro (h | h) <;>
            · have hval := congrArg Fin.val h
              simp only at hval
              have hfin : (⟨p + (v.val - 1) / 2, by omega⟩ : Fin (b - 1)) = idx := Fin.ext (by simp only; omega)
              rw [hfin, hj_eq]
      rw [hE0, hO2, Finset.card_empty, Finset.card_pair]
      intro h; have hval := congrArg Fin.val h; simp only at hval; omega

end ExceptionalBicliqueColoring

section BipartiteOre4
open Classical

/-- In any connected finite graph on `n ≥ 1` vertices, `∑ deg(v) ≥ 2 * (n - 1)` (i.e., `|E| ≥ n - 1`).
Proved by strong induction on `n`: remove a vertex at maximum graph distance from a root `v₀`,
which has degree `≥ 1` and leaves the remaining `n - 1` vertices connected! -/
lemma sum_degrees_ge_two_mul_pred_of_connected.{u} {V : Type u} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) :
    2 * (Fintype.card V - 1) ≤ ∑ v : V, H.degree v := by
  suffices ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → G.Connected → 2 * (n - 1) ≤ ∑ v : W, G.degree v from
    this (Fintype.card V) H rfl hconn
  intro n
  induction n with
  | zero => intro W _ G _ hcard hconn'; exfalso; obtain ⟨w⟩ := hconn'.nonempty; have := Fintype.card_pos_iff.mpr ⟨w⟩; omega
  | succ k ih =>
    intro W _ G _ hcard hconn'
    by_cases hk0 : k = 0
    · subst hk0; omega
    · obtain ⟨v₀⟩ := hconn'.nonempty
      -- Shortest walk length from `v₀` to `w`
      have hdist_ex : ∀ w : W, ∃ d : ℕ, ∃ p : G.Walk v₀ w, p.length = d := fun w => by
        obtain ⟨p⟩ := hconn' v₀ w; exact ⟨p.length, p, rfl⟩
      let dist : W → ℕ := fun w => Nat.find (hdist_ex w)
      have hdist_v0 : dist v₀ = 0 :=
        Nat.eq_zero_of_le_zero (Nat.find_min' (hdist_ex v₀) ⟨Walk.nil, rfl⟩)
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ dist ⟨v₀, Finset.mem_univ v₀⟩
      have hv_ne : v ≠ v₀ := by
        intro hEq; subst v
        have hall : ∀ w : W, w = v₀ := by
          intro w
          have hw0 : dist w = 0 := Nat.eq_zero_of_le_zero (by rw [← hdist_v0]; exact hv_max w (Finset.mem_univ w))
          rcases Nat.find_spec (hdist_ex w) with ⟨p, hp⟩
          have hp0 : p.length = 0 := hp.trans hw0
          exact (Walk.eq_of_length_eq_zero hp0).symm
        have hle1 : Fintype.card W ≤ 1 := by
          rw [Fintype.card_le_one_iff]; intro a b; rw [hall a, hall b]
        omega
      -- Every `w ≠ v` has a shortest walk from `v₀` avoiding `v`!
      let W' := {w : W | w ≠ v}
      let G' : SimpleGraph W' := G.induce W'
      have hcard' : Fintype.card W' = k := by
        have h1 : Fintype.card W' = (Finset.univ.erase v).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.mp hx).1⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        omega
      have hconn_sub : G'.Connected := by
        have : Nonempty W' := ⟨⟨v₀, hv_ne.symm⟩⟩
        refine ⟨fun a b => ?_⟩
        -- Show every `x : W'` is reachable from `⟨v₀, _⟩` in `G'`
        suffices hreach0 : ∀ x : W', G'.Reachable ⟨v₀, hv_ne.symm⟩ x from
          (hreach0 a).symm.trans (hreach0 b)
        intro x
        rcases Nat.find_spec (hdist_ex x.1) with ⟨p, hp⟩
        have hv_not_p : v ∉ p.support := by
          intro hv_in
          let hpre := p.takeUntil v hv_in
          have hpre_lt : hpre.length < p.length := by
            have hcat := p.take_spec hv_in
            have hlen_sum := congrArg Walk.length hcat
            rw [Walk.length_append] at hlen_sum
            have hsuf_pos : 0 < (p.dropUntil v hv_in).length := by
              by_contra h0
              have heq := Walk.eq_of_length_eq_zero (by omega : (p.dropUntil v hv_in).length = 0)
              exact x.2 heq.symm
            change (p.takeUntil v hv_in).length < p.length
            omega
          have hdv_le : dist v ≤ hpre.length := Nat.find_min' (hdist_ex v) ⟨hpre, rfl⟩
          have hdx_le : dist x.1 ≤ dist v := hv_max x.1 (Finset.mem_univ x.1)
          have hdx_eq : p.length = dist x.1 := hp
          omega
        exact ⟨Walk.induce W' p (fun z hz => fun hEq => hv_not_p (hEq ▸ hz))⟩
      have hih := ih G' hcard' hconn_sub
      -- `v` has degree `≥ 1` in `G` (since connected and `v ≠ v₀`).
      have hv_deg_pos : 1 ≤ G.degree v := by
        obtain ⟨p⟩ := hconn' v v₀
        cases p with
        | nil => exact False.elim (hv_ne rfl)
        | @cons _ w _ hvw _ =>
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩
      -- Sum of degrees in `G` = `∑_{w ≠ v} deg_{G'}(w) + 2 * deg_G(v)`!
      have hdeg_split : ∀ x : W', G'.degree x + (if G.Adj x.1 v then 1 else 0) = G.degree x.1 := by
        intro x
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hbij : (G'.neighborFinset x).card = ((G.neighborFinset x.1).erase v).card := by
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy
            exact Finset.mem_erase.mpr ⟨y.2, (G.mem_neighborFinset x.1 y.1).mpr ((G'.mem_neighborFinset x y).mp hy)⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro u hu
            rcases Finset.mem_erase.mp hu with ⟨huv, hmem⟩
            exact ⟨⟨u, huv⟩, (G'.mem_neighborFinset x ⟨u, huv⟩).mpr ((G.mem_neighborFinset x.1 u).mp hmem), rfl⟩
        rw [hbij]
        by_cases hadj : G.Adj x.1 v
        · simp only [hadj, ↓reduceIte]
          exact Finset.card_erase_add_one ((G.mem_neighborFinset x.1 v).mpr hadj)
        · simp only [hadj, ↓reduceIte, add_zero]
          rw [Finset.erase_eq_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using hadj)]
      have hsum_adj : ∑ x : W', (if G.Adj x.1 v then 1 else 0) = G.degree v := by
        rw [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact (G.mem_neighborFinset v x.1).mpr hx.symm
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro u hu
          have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
          exact ⟨⟨u, hvu.ne.symm⟩, by simp [hvu.symm], rfl⟩
      have hsum_W : ∑ w : W, G.degree w = G.degree v + ∑ x : W', G.degree x.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        congr 1
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩, rfl⟩)
          (fun _ _ => rfl)
      have hsum_split : ∑ x : W', G'.degree x + G.degree v = ∑ x : W', G.degree x.1 := by
        rw [← hsum_adj, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => hdeg_split x)
      omega

/-- Every connected bipartite graph with `maxDegree ≤ 2` is equitably `2`-colorable! -/
theorem equitable_two_of_connected_bipartite_maxDeg_le_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) (hbip : H.Colorable 2) (hdeg2 : ∀ v : V, H.degree v ≤ 2) :
    EquitablyColorableFin H 2 := by
  rcases hbip with ⟨col⟩
  let c : V → Fin 2 := fun v => col v
  let A : Finset V := colorClass c 0
  let B : Finset V := colorClass c 1
  have hpart : A ∪ B = Finset.univ := by
    ext v; simp only [A, B, colorClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h01 : (c v).val = 0 ∨ (c v).val = 1 := by omega
    rcases h01 with h0 | h1
    · left; exact Fin.ext h0
    · right; exact Fin.ext h1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hA hB
    simp only [A, B, colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    have : (0 : Fin 2) = 1 := hA.symm.trans hB
    exact absurd this (by decide)
  have hcard_sum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ]
  -- Handshaking across the bipartition: `∑_{a ∈ A} deg(a) = ∑_{b ∈ B} deg(b)`!
  have hbip_sum : ∑ a ∈ A, H.degree a = ∑ b ∈ B, H.degree b := by
    -- Both equal `|{(a, b) ∈ A × B | H.Adj a b}|`
    have hA_eq : ∑ a ∈ A, H.degree a = ((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      simp only [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun b _ => b) ?_ (fun _ _ _ _ h => h) ?_
      · intro b hb
        have hab : H.Adj a b := (H.mem_neighborFinset a b).mp hb
        have hne : c a ≠ c b := col.valid hab
        have hca : c a = 0 := (Finset.mem_filter.mp ha).2
        have hcb : c b = 1 := by
          have h01 : (c b).val = 0 ∨ (c b).val = 1 := by omega
          rcases h01 with h0 | h1
          · exact False.elim (hne (hca.trans (Fin.ext h0).symm))
          · exact Fin.ext h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩, hab⟩
      · intro b hb
        exact ⟨b, (H.mem_neighborFinset a b).mpr (Finset.mem_filter.mp hb).2, rfl⟩
    have hB_eq : ∑ b ∈ B, H.degree b = ((A ×ˢ B).filter (fun p => H.Adj p.1 p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      simp only [Finset.sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun a _ => a) ?_ (fun _ _ _ _ h => h) ?_
      · intro a ha
        have hba : H.Adj b a := (H.mem_neighborFinset b a).mp ha
        have hne : c b ≠ c a := col.valid hba
        have hcb : c b = 1 := (Finset.mem_filter.mp hb).2
        have hca : c a = 0 := by
          have h01 : (c a).val = 0 ∨ (c a).val = 1 := by omega
          rcases h01 with h0 | h1
          · exact Fin.ext h0
          · exact False.elim (hne (hcb.trans (Fin.ext h1).symm))
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca⟩, hba.symm⟩
      · intro a ha
        exact ⟨a, (H.mem_neighborFinset b a).mpr (Finset.mem_filter.mp ha).2.symm, rfl⟩
    rw [hA_eq, hB_eq]
  have htot := sum_degrees_ge_two_mul_pred_of_connected H hconn
  have hsum_all : ∑ v : V, H.degree v = (∑ a ∈ A, H.degree a) + (∑ b ∈ B, H.degree b) := by
    rw [← Finset.sum_union hdisj, hpart]
  have hleA : ∑ a ∈ A, H.degree a ≤ 2 * A.card := by
    calc ∑ a ∈ A, H.degree a ≤ ∑ _a ∈ A, 2 := Finset.sum_le_sum (fun a _ => hdeg2 a)
      _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hleB : ∑ b ∈ B, H.degree b ≤ 2 * B.card := by
    calc ∑ b ∈ B, H.degree b ≤ ∑ _b ∈ B, 2 := Finset.sum_le_sum (fun b _ => hdeg2 b)
      _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨c, fun u v huv => col.valid huv, fun i j => ?_⟩
  change (colorClass c i).card ≤ (colorClass c j).card + 1
  have hAB : A.card ≤ B.card + 1 := by omega
  have hBA : B.card ≤ A.card + 1 := by omega
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · omega
  · exact hAB
  · exact hBA
  · omega

/-- Connected bipartite graph with `θ(H) ≤ 4` is either `K_{1,3}` (`IsExceptionalBicliqueAt 2`)
or equitably `2`-colorable (with `maxDegree ≤ 2`). -/
theorem connected_bipartite_ore4_dichotomy {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) (hbip : H.Colorable 2) (hore : HasOreDegreeLe H 4) :
    IsExceptionalBicliqueAt 2 H ∨ EquitablyColorableFin H 2 := by
  by_cases hdeg2 : ∀ v : V, H.degree v ≤ 2
  · exact Or.inr (equitable_two_of_connected_bipartite_maxDeg_le_two H hconn hbip hdeg2)
  · left
    push Not at hdeg2
    rcases hdeg2 with ⟨u, hu_gt2⟩
    have hnbr_deg1 : ∀ w ∈ H.neighborFinset u, H.degree w = 1 := by
      intro w hw
      have huw : H.Adj u w := (H.mem_neighborFinset u w).mp hw
      have hsum := hore u w huw
      have hw_pos : 1 ≤ H.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset w u).mpr huw.symm⟩
      omega
    have hu_deg3 : H.degree u = 3 := by
      have hne : (H.neighborFinset u).Nonempty :=
        Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
      rcases hne with ⟨w, hw⟩
      have h1 := hnbr_deg1 w hw
      have h2 := hore u w ((H.mem_neighborFinset u w).mp hw)
      omega
    have hu_nbr_card : (H.neighborFinset u).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hu_deg3
    let eNbr : Fin 3 ≃ H.neighborFinset u :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hu_nbr_card])).symm
    let f : completeBipartiteGraph (Fin 1) (Fin 3) →g H :=
      { toFun := Sum.elim (fun _ => u) (fun j => (eNbr j).1)
        map_rel' := by
          rintro (a | b) (c | d) h
          · simp at h
          · exact (H.mem_neighborFinset u (eNbr d).1).mp (eNbr d).2
          · exact ((H.mem_neighborFinset u (eNbr b).1).mp (eNbr b).2).symm
          · simp at h }
    have hf_inj : Function.Injective f := by
      rintro (a | b) (c | d) h
      · exact congrArg Sum.inl (Subsingleton.elim a c)
      · exfalso
        have hadj : H.Adj u (eNbr d).1 := (H.mem_neighborFinset u _).mp (eNbr d).2
        exact hadj.ne (by simpa [f] using h)
      · exfalso
        have hadj : H.Adj u (eNbr b).1 := (H.mem_neighborFinset u _).mp (eNbr b).2
        exact hadj.ne (by simpa [f] using h.symm)
      · exact congrArg Sum.inr (eNbr.injective (Subtype.ext (by simpa [f] using h)))
    obtain ⟨C, hsupp, ⟨ψ⟩⟩ := saturated_subgraph_is_component (k := 4) hore
      (completeBipartiteGraph_connected (by omega) (by omega))
      (by rintro (i | j)
          · rw [degree_completeBipartiteGraph_inl]; omega
          · rw [degree_completeBipartiteGraph_inr]; omega)
      (by rintro (i | j) (a | b) h
          · simp at h
          · rw [degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr]
          · rw [degree_completeBipartiteGraph_inr, degree_completeBipartiteGraph_inl]
          · simp at h)
      f hf_inj
    have hall : ∀ v : V, v ∈ C.supp := by
      intro v
      obtain ⟨w, hw⟩ := C.exists_rep
      have hw' : H.connectedComponentMk w = C := hw
      rw [← hw', ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact hconn v w
    let θ : H ≃g H.induce C.supp :=
      { toFun := fun v => ⟨v, hall v⟩
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact ⟨1, ⟨0, rfl⟩, le_rfl, by omega, ⟨θ.trans ψ⟩⟩

/-- Any bipartite graph with `θ(H) ≤ 4` and NO `K_{1,3}` component is equitably `2`-colorable! -/
theorem equitable_two_of_bipartite_ore4_clean {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hbip : H.Colorable 2) (hore : HasOreDegreeLe H 4)
    (hclean : ∀ C : H.ConnectedComponent, ¬ IsExceptionalBicliqueAt 2 (H.induce C.supp)) :
    EquitablyColorableFin H 2 := by
  refine equitable_components H (by omega) (fun C => ?_)
  have hconnC : (H.induce C.supp).Connected := by
    obtain ⟨w, hw⟩ := C.exists_rep
    have hw' : H.connectedComponentMk w = C := hw
    have hw_mem : w ∈ C.supp := (ConnectedComponent.mem_supp_iff C w).mpr hw'
    have : Nonempty C.supp := ⟨⟨w, hw_mem⟩⟩
    refine ⟨fun x y => ?_⟩
    have hxy : H.Reachable x.1 y.1 := by
      have hx : H.connectedComponentMk x.1 = C := (ConnectedComponent.mem_supp_iff C x.1).mp x.2
      have hy : H.connectedComponentMk y.1 = C := (ConnectedComponent.mem_supp_iff C y.1).mp y.2
      exact ConnectedComponent.eq.mp (hx.trans hy.symm)
    rcases hxy with ⟨p⟩
    refine ⟨Walk.induce C.supp p (fun z hz => ?_)⟩
    have hzx : H.Reachable z x.1 := Walk.reachable (p.takeUntil z hz).reverse
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr hzx).trans ((ConnectedComponent.mem_supp_iff C x.1).mp x.2)
  have hbipC : (H.induce C.supp).Colorable 2 := hbip.of_hom (Embedding.induce C.supp).toHom
  have horeC : HasOreDegreeLe (H.induce C.supp) 4 := by
    intro u v huv
    have hdu : (H.induce C.supp).degree u ≤ H.degree u.1 := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      refine Fintype.card_le_of_injective
        (fun x : (H.induce C.supp).neighborSet u => (⟨x.1.1, x.2⟩ : H.neighborSet u.1)) ?_
      rintro ⟨⟨a, ha⟩, _⟩ ⟨⟨b, hb⟩, _⟩ h
      exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
    have hdv : (H.induce C.supp).degree v ≤ H.degree v.1 := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      refine Fintype.card_le_of_injective
        (fun x : (H.induce C.supp).neighborSet v => (⟨x.1.1, x.2⟩ : H.neighborSet v.1)) ?_
      rintro ⟨⟨a, ha⟩, _⟩ ⟨⟨b, hb⟩, _⟩ h
      exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
    have hsum := hore u.1 v.1 huv
    omega
  rcases connected_bipartite_ore4_dichotomy (H.induce C.supp) hconnC hbipC horeC with hex | heq
  · exact False.elim (hclean C hex)
  · exact heq

end BipartiteOre4

section UnifiedBalance
open Classical

/-- Combining an equitable `b`-coloring of a `b`-nondivisible part `P` with `k` exceptional biclique
components in `¬ P` yields an equitable `b`-coloring of `H`! -/
theorem balance_add_exceptional_bicliques.{u} {V : Type u} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {b : ℕ} (hb : 2 ≤ b)
    (hndvd : ¬ b ∣ Fintype.card V)
    (hclean_part : ∀ S : Set V,
      (∀ u v, H.Adj u v → (u ∈ S ↔ v ∈ S)) →
      (∀ C : (H.induce S).ConnectedComponent, ¬ IsExceptionalBicliqueAt b ((H.induce S).induce C.supp)) →
      EquitablyColorableFin (H.induce S) b) :
    EquitablyColorableFin H b := by
  suffices ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W ≤ n → ¬ b ∣ Fintype.card W →
      (∀ S : Set W, (∀ u v, G.Adj u v → (u ∈ S ↔ v ∈ S)) →
        (∀ C : (G.induce S).ConnectedComponent, ¬ IsExceptionalBicliqueAt b ((G.induce S).induce C.supp)) →
        EquitablyColorableFin (G.induce S) b) →
      EquitablyColorableFin G b from
    this (Fintype.card V) H le_rfl hndvd hclean_part
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ G _ hcard_le hndvd' hclean_p
    -- Helper: if `C` is an exceptional biclique component, `card C.supp = 2 * b`.
    have hcard_exc : ∀ C : G.ConnectedComponent, IsExceptionalBicliqueAt b (G.induce C.supp) →
        Fintype.card C.supp = 2 * b := by
      rintro C ⟨m, _, hm1, hm2, ⟨φ⟩⟩
      have hc := Fintype.card_congr φ.toEquiv
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
      omega
    -- Helper: component of `G.induce S` for a component-closed set `S` is isomorphic to a component of `G`.
    have hcomp_closed : ∀ (S : Set W), (∀ u v, G.Adj u v → (u ∈ S ↔ v ∈ S)) →
        ∀ C' : (G.induce S).ConnectedComponent,
        ∃ C : G.ConnectedComponent, C.supp ⊆ S ∧
          Nonempty ((G.induce S).induce C'.supp ≃g G.induce C.supp) := by
      intro S hS C'
      obtain ⟨w', hw'⟩ := C'.exists_rep
      have hw'' : (G.induce S).connectedComponentMk w' = C' := hw'
      let C : G.ConnectedComponent := G.connectedComponentMk w'.1
      have hC_sub : C.supp ⊆ S := by
        intro x hx
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx
        rcases hx with ⟨p⟩
        have hwalk : ∀ {a b : W}, G.Walk a b → b ∈ S → a ∈ S := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons x y z hxy q ihq => intro hz; exact (hS x y hxy).mpr (ihq hz)
        exact hwalk p w'.2
      have hmem : ∀ x : S, x ∈ C'.supp ↔ x.1 ∈ C.supp := by
        intro x
        rw [← hw'', ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
          ConnectedComponent.eq, ConnectedComponent.eq]
        constructor
        · rintro ⟨p⟩; exact ⟨p.map (Embedding.induce S).toHom⟩
        · rintro ⟨p⟩
          have hp_in : ∀ z ∈ p.support, z ∈ S := by
            intro z hz
            have hzw : G.Reachable z w'.1 := Walk.reachable (p.dropUntil z hz)
            exact hC_sub ((ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hzw))
          exact ⟨Walk.induce S p hp_in⟩
      refine ⟨C, hC_sub, ⟨{
        toFun := fun x => ⟨x.1.1, (hmem x.1).mp x.2⟩
        invFun := fun y => ⟨⟨y.1, hC_sub y.2⟩, (hmem ⟨y.1, hC_sub y.2⟩).mpr y.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }⟩⟩
    -- Check whether `G` has any exceptional biclique component
    by_cases hex1 : ∃ C₁ : G.ConnectedComponent, IsExceptionalBicliqueAt b (G.induce C₁.supp)
    · rcases hex1 with ⟨C₁, hC₁⟩
      -- Check if there is a SECOND distinct exceptional biclique component `C₂ ≠ C₁`!
      by_cases hex2 : ∃ C₂ : G.ConnectedComponent, C₂ ≠ C₁ ∧ IsExceptionalBicliqueAt b (G.induce C₂.supp)
      · rcases hex2 with ⟨C₂, hne12, hC₂⟩
        -- Pair `C₁` and `C₂` in opposite orientations so every color gets `4` vertices!
        let P : W → Prop := fun w => w ∈ C₁.supp ∨ w ∈ C₂.supp
        have hsep : ∀ u v, G.Adj u v → (P u ↔ P v) := by
          intro u v huv
          have hEq : G.connectedComponentMk u = G.connectedComponentMk v :=
            ConnectedComponent.eq.mpr huv.reachable
          simp only [P, ConnectedComponent.mem_supp_iff, hEq]
        -- Color `G.induce {w | P w}` equally (every class has size `4`)!
        have hP_eq : EquitablyColorableFin (G.induce {w | P w}) b := by
          let i₁ : Fin b := ⟨0, by omega⟩
          let i₂ : Fin b := ⟨1, by omega⟩
          have hi12 : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₁, i₂] at this
          rcases hC₁ with ⟨m₁, hodd₁, hm1₁, hm2₁, ⟨φ₁⟩⟩
          rcases hC₂ with ⟨m₂, hodd₂, hm1₂, hm2₂, ⟨φ₂⟩⟩
          obtain ⟨c₁, hc₁_p, hc₁_1, hc₁_2, hc₁_o⟩ := color_exceptional_biclique_imbalanced hb hodd₁ hm1₁ hm2₁ hi12
          obtain ⟨c₂, hc₂_p, hc₂_1, hc₂_2, hc₂_o⟩ := color_exceptional_biclique_imbalanced hb hodd₂ hm1₂ hm2₂ hi12.symm
          have hdisj12 : ∀ w : W, w ∈ C₁.supp → w ∈ C₂.supp → False := by
            intro w h1 h2
            rw [ConnectedComponent.mem_supp_iff] at h1 h2
            exact hne12 (h2.symm.trans h1)
          let cP : {w : W | P w} → Fin b := fun x =>
            if h1 : x.1 ∈ C₁.supp then c₁ (φ₁ ⟨x.1, h1⟩)
            else c₂ (φ₂ ⟨x.1, Or.resolve_left x.2 h1⟩)
          have hfib : ∀ k : Fin b, (colorClass cP k).card = (colorClass c₁ k).card + (colorClass c₂ k).card := by
            intro k
            let eF : {x : {w : W | P w} // cP x = k} ≃
                {a : Fin m₁ ⊕ Fin (2 * b - m₁) // c₁ a = k} ⊕ {d : Fin m₂ ⊕ Fin (2 * b - m₂) // c₂ d = k} :=
              { toFun := fun ⟨x, hx⟩ =>
                  if h1 : x.1 ∈ C₁.supp then
                    .inl ⟨φ₁ ⟨x.1, h1⟩, by
                      have hx' := hx
                      simp only [cP, h1, ↓reduceDIte] at hx'
                      exact hx'⟩
                  else
                    .inr ⟨φ₂ ⟨x.1, Or.resolve_left x.2 h1⟩, by
                      have hx' := hx
                      simp only [cP, h1, ↓reduceDIte] at hx'
                      exact hx'⟩
                invFun := Sum.elim
                  (fun ⟨a, ha⟩ => ⟨⟨(φ₁.symm a).1, Or.inl (φ₁.symm a).2⟩, by
                    have h1 : (φ₁.symm a).1 ∈ C₁.supp := (φ₁.symm a).2
                    simp only [cP, h1, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply]
                    exact ha⟩)
                  (fun ⟨d, hd⟩ => ⟨⟨(φ₂.symm d).1, Or.inr (φ₂.symm d).2⟩, by
                    have hnot1 : (φ₂.symm d).1 ∉ C₁.supp := fun h1 => hdisj12 _ h1 (φ₂.symm d).2
                    simp only [cP, hnot1, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply]
                    exact hd⟩)
                left_inv := fun ⟨x, hx⟩ => by
                  apply Subtype.ext; apply Subtype.ext
                  by_cases h1 : x.1 ∈ C₁.supp
                  · simp only [h1, ↓reduceDIte, Sum.elim_inl, RelIso.symm_apply_apply]
                  · simp only [h1, ↓reduceDIte, Sum.elim_inr, RelIso.symm_apply_apply]
                right_inv := by
                  rintro (⟨a, ha⟩ | ⟨d, hd⟩)
                  · have h1 : (φ₁.symm a).1 ∈ C₁.supp := (φ₁.symm a).2
                    simp only [Sum.elim_inl, h1, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply]
                  · have hnot1 : (φ₂.symm d).1 ∉ C₁.supp := fun h1 => hdisj12 _ h1 (φ₂.symm d).2
                    simp only [Sum.elim_inr, hnot1, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply] }
            unfold colorClass
            rw [← Fintype.card_subtype, Fintype.card_congr eF, Fintype.card_sum,
              Fintype.card_subtype, Fintype.card_subtype]
          refine ⟨cP, ?_, ?_⟩
          · intro x y hxy
            have hGxy : G.Adj x.1 y.1 := hxy
            by_cases hx1 : x.1 ∈ C₁.supp
            · have hy1 : y.1 ∈ C₁.supp := by
                rw [ConnectedComponent.mem_supp_iff] at hx1 ⊢
                exact (ConnectedComponent.eq.mpr hGxy.reachable).symm.trans hx1
              simp only [cP, hx1, hy1, ↓reduceDIte]
              exact hc₁_p _ _ (φ₁.map_adj_iff.mpr hGxy)
            · have hy1 : y.1 ∉ C₁.supp := fun hy1 => hx1 (by
                rw [ConnectedComponent.mem_supp_iff] at hy1 ⊢
                exact (ConnectedComponent.eq.mpr hGxy.reachable).trans hy1)
              simp only [cP, hx1, hy1, ↓reduceDIte]
              exact hc₂_p _ _ (φ₂.map_adj_iff.mpr hGxy)
          · intro i j
            change (colorClass cP i).card ≤ (colorClass cP j).card + 1
            have hall4 : ∀ k : Fin b, (colorClass cP k).card = 4 := by
              intro k
              rw [hfib k]
              by_cases hk1 : k = i₁
              · subst hk1; rw [hc₁_1, hc₂_2]
              · by_cases hk2 : k = i₂
                · subst hk2; rw [hc₁_2, hc₂_1]
                · rw [hc₁_o k hk1 hk2, hc₂_o k hk2 hk1]
            rw [hall4 i, hall4 j]; omega
        -- Now apply IH to `G' = G.induce {w | ¬ P w}`!
        let W' := {w : W | ¬ P w}
        let G' : SimpleGraph W' := G.induce W'
        have hcard_P : Fintype.card {w : W | P w} = 4 * b := by
          have hdisj12 : ∀ w : W, w ∈ C₁.supp → w ∈ C₂.supp → False := by
            intro w h1 h2; rw [ConnectedComponent.mem_supp_iff] at h1 h2; exact hne12 (h2.symm.trans h1)
          let eP : {w : W | P w} ≃ C₁.supp ⊕ C₂.supp :=
            { toFun := fun ⟨w, hw⟩ => if h1 : w ∈ C₁.supp then .inl ⟨w, h1⟩ else .inr ⟨w, Or.resolve_left hw h1⟩
              invFun := Sum.elim (fun x => ⟨x.1, Or.inl x.2⟩) (fun y => ⟨y.1, Or.inr y.2⟩)
              left_inv := fun ⟨w, hw⟩ => by by_cases h1 : w ∈ C₁.supp <;> simp [h1]
              right_inv := by
                rintro (⟨w, hw⟩ | ⟨w, hw⟩)
                · simp [hw]
                · have hnot1 : w ∉ C₁.supp := fun h1 => hdisj12 w h1 hw
                  simp [hnot1] }
          rw [Fintype.card_congr eP, Fintype.card_sum, hcard_exc C₁ hC₁, hcard_exc C₂ hC₂]; omega
        have hcard_split : Fintype.card {w : W | P w} + Fintype.card W' = Fintype.card W := by
          have h1 : Fintype.card W' = Fintype.card W - Fintype.card {w : W | P w} :=
            Fintype.card_subtype_compl P
          have h2 : Fintype.card {w : W | P w} ≤ Fintype.card W := Fintype.card_subtype_le P
          omega
        have hlt_n : Fintype.card W' < n := by omega
        have hndvd_W' : ¬ b ∣ Fintype.card W' := by
          intro ⟨q, hq⟩
          apply hndvd'
          refine ⟨q + 4, ?_⟩
          have hmul : b * (q + 4) = b * q + 4 * b := by ring
          omega
        have hclean_W' : ∀ S : Set W', (∀ u v, G'.Adj u v → (u ∈ S ↔ v ∈ S)) →
            (∀ C : (G'.induce S).ConnectedComponent, ¬ IsExceptionalBicliqueAt b ((G'.induce S).induce C.supp)) →
            EquitablyColorableFin (G'.induce S) b := by
          intro S hS_cl hS_noexc
          let T : Set W := {w | ∃ hw : ¬ P w, (⟨w, hw⟩ : W') ∈ S}
          have hT_cl : ∀ u v, G.Adj u v → (u ∈ T ↔ v ∈ T) := by
            intro u v huv
            constructor
            · rintro ⟨hu, huS⟩
              have hv : ¬ P v := mt (hsep u v huv).mpr hu
              exact ⟨hv, (hS_cl ⟨u, hu⟩ ⟨v, hv⟩ huv).mp huS⟩
            · rintro ⟨hv, hvS⟩
              have hu : ¬ P u := mt (hsep u v huv).mp hv
              exact ⟨hu, (hS_cl ⟨u, hu⟩ ⟨v, hv⟩ huv).mpr hvS⟩
          let eST : (G'.induce S) ≃g (G.induce T) :=
            { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
              invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl
              map_rel_iff' := fun {_ _} => Iff.rfl }
          have hT_noexc : ∀ C : (G.induce T).ConnectedComponent, ¬ IsExceptionalBicliqueAt b ((G.induce T).induce C.supp) := by
            intro C hC
            obtain ⟨D, ⟨θ⟩⟩ := KKOre.Lift.connectedComponent_iso_of_iso eST C
            rcases hC with ⟨m, hodd, hm1, hm2, ⟨φ⟩⟩
            exact hS_noexc D ⟨m, hodd, hm1, hm2, ⟨θ.trans φ⟩⟩
          have hres : EquitablyColorableFin (G.induce T) b := by convert hclean_p T hT_cl hT_noexc
          exact equitablyColorableFin_of_iso eST hres
        have hnP_eq : EquitablyColorableFin G' b := ih (Fintype.card W') hlt_n G' le_rfl hndvd_W' hclean_W'
        exact equitable_disjoint_union G P (by omega) hsep hP_eq hnP_eq
      · -- Exactly ONE exceptional biclique component `C₁`!
        push Not at hex2
        let S : Set W := {w | w ∉ C₁.supp}
        have hS_cl : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∈ S) := by
          intro u v huv
          have hEq : G.connectedComponentMk u = G.connectedComponentMk v :=
            ConnectedComponent.eq.mpr huv.reachable
          simp only [S, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff, hEq]
        have hS_noexc : ∀ C' : (G.induce S).ConnectedComponent,
            ¬ IsExceptionalBicliqueAt b ((G.induce S).induce C'.supp) := by
          intro C' hC'
          obtain ⟨C, hC_sub, ⟨θ⟩⟩ := hcomp_closed S hS_cl C'
          have hC_ne : C ≠ C₁ := by
            intro hEq; subst hEq
            obtain ⟨w, hw⟩ := C.exists_rep
            have hw' : G.connectedComponentMk w = C := hw
            have hmemC : w ∈ C.supp := (ConnectedComponent.mem_supp_iff C w).mpr hw'
            exact hC_sub hmemC hmemC
          rcases hC' with ⟨m, hodd, hm1, hm2, ⟨φ⟩⟩
          exact hex2 C hC_ne ⟨m, hodd, hm1, hm2, ⟨θ.symm.trans φ⟩⟩
        have hS_eq : EquitablyColorableFin (G.induce S) b := by convert hclean_p S hS_cl hS_noexc
        obtain ⟨cS, hcS_prop, hcS_eq⟩ := hS_eq
        have hcard_C1 : Fintype.card C₁.supp = 2 * b := hcard_exc C₁ hC₁
        have hcard_split : Fintype.card C₁.supp + Fintype.card S = Fintype.card W := by
          have h1 : Fintype.card S = Fintype.card W - Fintype.card C₁.supp :=
            Fintype.card_subtype_compl (fun w => w ∈ C₁.supp)
          have h2 : Fintype.card C₁.supp ≤ Fintype.card W := Fintype.card_subtype_le _
          omega
        have hndvd_S : ¬ b ∣ Fintype.card S := by
          intro ⟨q, hq⟩; apply hndvd'
          refine ⟨q + 2, ?_⟩
          have hmul : b * (q + 2) = b * q + 2 * b := by ring
          omega
        let fS : Fin b → ℕ := fun i => (colorClass cS i).card
        let q : ℕ := Fintype.card S / b
        have hfS_range : ∀ i : Fin b, fS i = q ∨ fS i = q + 1 := by
          intro i
          let col : (G.induce S).Coloring (Fin b) := Coloring.mk cS fun h => hcS_prop _ _ h
          have heq : col.IsEquitable := by
            rw [Coloring.isEquitable_iff_card_filter]
            intro a d
            change (Finset.univ.filter (fun v : S => cS v = a)).card ≤
              (Finset.univ.filter (fun v : S => cS v = d)).card + 1
            convert hcS_eq a d
          have hrange := Coloring.card_filter_eq_or_eq_add_one_of_isEquitable heq i
          rw [Fintype.card_fin] at hrange
          have hcol_eq : ∀ x : S, col x = cS x := fun _ => rfl
          simp only [hcol_eq] at hrange
          exact hrange
        have hsum_fS : ∑ i : Fin b, fS i = Fintype.card S := by
          rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := cS) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          rfl
        have hex_max : ∃ i_max : Fin b, fS i_max = q + 1 := by
          by_contra hno
          push Not at hno
          have hall_q : ∀ i : Fin b, fS i = q := fun i => (hfS_range i).resolve_right (hno i)
          apply hndvd_S
          refine ⟨q, ?_⟩
          rw [← hsum_fS]
          calc ∑ i : Fin b, fS i = ∑ _i : Fin b, q := Finset.sum_congr rfl (fun i _ => hall_q i)
            _ = b * q := by simp
        have hex_min : ∃ i_min : Fin b, fS i_min = q := by
          by_contra hno
          push Not at hno
          have hall_q1 : ∀ i : Fin b, fS i = q + 1 := fun i => (hfS_range i).resolve_left (hno i)
          apply hndvd_S
          refine ⟨q + 1, ?_⟩
          rw [← hsum_fS]
          calc ∑ i : Fin b, fS i = ∑ _i : Fin b, (q + 1) := Finset.sum_congr rfl (fun i _ => hall_q1 i)
            _ = b * (q + 1) := by simp
        rcases hex_max with ⟨i_max, hi_max⟩
        rcases hex_min with ⟨i_min, hi_min⟩
        have hne_mm : i_max ≠ i_min := by intro h; rw [h] at hi_max; omega
        rcases hC₁ with ⟨m, hodd, hm1, hm2, ⟨φ⟩⟩
        obtain ⟨c₁, hc₁_p, hc₁_1, hc₁_2, hc₁_o⟩ := color_exceptional_biclique_imbalanced hb hodd hm1 hm2 hne_mm
        let c : W → Fin b := fun w =>
          if hw : w ∈ C₁.supp then c₁ (φ ⟨w, hw⟩) else cS ⟨w, hw⟩
        have hfib : ∀ k : Fin b, (colorClass c k).card = (colorClass c₁ k).card + fS k := by
          intro k
          let eF : {w : W // c w = k} ≃
              {a : Fin m ⊕ Fin (2 * b - m) // c₁ a = k} ⊕ {x : S // cS x = k} :=
            { toFun := fun ⟨w, hw⟩ =>
                if h1 : w ∈ C₁.supp then .inl ⟨φ ⟨w, h1⟩, by
                  have hw' := hw; simp only [c, h1, ↓reduceDIte] at hw'; exact hw'⟩
                else .inr ⟨⟨w, h1⟩, by
                  have hw' := hw; simp only [c, h1, ↓reduceDIte] at hw'; exact hw'⟩
              invFun := Sum.elim
                (fun ⟨a, ha⟩ => ⟨(φ.symm a).1, by
                  have h1 : (φ.symm a).1 ∈ C₁.supp := (φ.symm a).2
                  simp only [c, h1, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply]
                  exact ha⟩)
                (fun ⟨x, hx⟩ => ⟨x.1, by
                  have hnot1 : x.1 ∉ C₁.supp := x.2
                  simp only [c, hnot1, ↓reduceDIte]
                  exact hx⟩)
              left_inv := fun ⟨w, hw⟩ => by
                apply Subtype.ext
                by_cases h1 : w ∈ C₁.supp
                · simp only [h1, ↓reduceDIte, Sum.elim_inl, RelIso.symm_apply_apply]
                · simp only [h1, ↓reduceDIte, Sum.elim_inr]
              right_inv := by
                rintro (⟨a, ha⟩ | ⟨x, hx⟩)
                · have h1 : (φ.symm a).1 ∈ C₁.supp := (φ.symm a).2
                  simp only [Sum.elim_inl, h1, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply]
                · have hnot1 : x.1 ∉ C₁.supp := x.2
                  simp only [Sum.elim_inr, hnot1, ↓reduceDIte] }
          unfold colorClass fS
          rw [← Fintype.card_subtype, Fintype.card_congr eF, Fintype.card_sum,
            Fintype.card_subtype, Fintype.card_subtype]
          rfl
        refine ⟨c, ?_, ?_⟩
        · intro u v huv
          by_cases hu : u ∈ C₁.supp
          · have hv : v ∈ C₁.supp := by
              rw [ConnectedComponent.mem_supp_iff] at hu ⊢
              exact (ConnectedComponent.eq.mpr huv.reachable).symm.trans hu
            simp only [c, hu, hv, ↓reduceDIte]
            exact hc₁_p _ _ (φ.map_adj_iff.mpr huv)
          · have hv : v ∉ C₁.supp := fun hv => hu (by
              rw [ConnectedComponent.mem_supp_iff] at hv ⊢
              exact (ConnectedComponent.eq.mpr huv.reachable).trans hv)
            simp only [c, hu, hv, ↓reduceDIte]
            exact hcS_prop ⟨u, hu⟩ ⟨v, hv⟩ huv
        · intro i j
          change (colorClass c i).card ≤ (colorClass c j).card + 1
          have hrange_c : ∀ k : Fin b, (colorClass c k).card = q + 2 ∨ (colorClass c k).card = q + 3 := by
            intro k
            rw [hfib k]
            by_cases hk1 : k = i_max
            · subst hk1; rw [hc₁_1, hi_max]; left; omega
            · by_cases hk2 : k = i_min
              · subst hk2; rw [hc₁_2, hi_min]; right; omega
              · rw [hc₁_o k hk1 hk2]
                rcases hfS_range k with hq | hq1
                · left; omega
                · right; omega
          rcases hrange_c i with hi | hi <;> rcases hrange_c j with hj | hj <;> omega
    · -- Zero exceptional biclique components! Apply `hclean_p Set.univ`!
      push Not at hex1
      let eU : G ≃g G.induce Set.univ :=
        { toFun := fun w => ⟨w, trivial⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      have hU_noexc : ∀ C : (G.induce Set.univ).ConnectedComponent,
          ¬ IsExceptionalBicliqueAt b ((G.induce Set.univ).induce C.supp) := by
        intro C hC
        obtain ⟨D, ⟨θ⟩⟩ := KKOre.Lift.connectedComponent_iso_of_iso eU C
        rcases hC with ⟨m, hodd, hm1, hm2, ⟨φ⟩⟩
        exact hex1 D ⟨m, hodd, hm1, hm2, ⟨θ.trans φ⟩⟩
      have hU_eq : EquitablyColorableFin (G.induce Set.univ) b := by
        convert hclean_p Set.univ (fun _ _ _ => Iff.rfl) hU_noexc
      exact equitablyColorableFin_of_iso eU hU_eq

/-- Unified Section 6.1 non-divisible balance theorem:
In a minimal counterexample `hmin`, for any `2 ≤ b < r` and any graph `H` with `θ(H) ≤ 2b`,
no hard component (`b = 2 → H.Colorable 2`; `3 ≤ b → H.CliqueFree (b + 1)`), and `¬ b ∣ |V|`,
`H` balances (`EquitablyColorableFin H b`)! -/
theorem balance_nondivisible {r s b : ℕ} {V0 V : Type} [Fintype V0] [Fintype V]
    {G0 : SimpleGraph V0} [DecidableRel G0.Adj] (hmin : IsMinCounterexample r s G0)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hb2 : 2 ≤ b) (hbr : b < r)
    (hore : HasOreDegreeLe H (2 * b))
    (hnoHard : (b = 2 → H.Colorable 2) ∧ (3 ≤ b → H.CliqueFree (b + 1)))
    (hndvd : ¬ b ∣ Fintype.card V) :
    EquitablyColorableFin H b := by
  refine balance_add_exceptional_bicliques H hb2 hndvd (fun S hS_cl hS_noexc => ?_)
  have horeS : HasOreDegreeLe (H.induce S) (2 * b) := by
    intro u v huv
    have hdu : (H.induce S).degree u ≤ H.degree u.1 := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      refine Fintype.card_le_of_injective
        (fun x : (H.induce S).neighborSet u => (⟨x.1.1, x.2⟩ : H.neighborSet u.1)) ?_
      rintro ⟨⟨a, ha⟩, _⟩ ⟨⟨b', hb'⟩, _⟩ h
      exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
    have hdv : (H.induce S).degree v ≤ H.degree v.1 := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      refine Fintype.card_le_of_injective
        (fun x : (H.induce S).neighborSet v => (⟨x.1.1, x.2⟩ : H.neighborSet v.1)) ?_
      rintro ⟨⟨a, ha⟩, _⟩ ⟨⟨b', hb'⟩, _⟩ h
      exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
    have hsum := hore u.1 v.1 huv
    omega
  by_cases hb_eq2 : b = 2
  · subst hb_eq2
    exact equitable_two_of_bipartite_ore4_clean (H.induce S)
      ((hnoHard.1 rfl).of_hom (Embedding.induce S).toHom) horeS hS_noexc
  · have hb3 : 3 ≤ b := by omega
    have hcf : H.CliqueFree (b + 1) := hnoHard.2 hb3
    have hadmS : IsAdmissible b (H.induce S) := by
      refine ⟨horeS, fun C hforb => ?_⟩
      rcases hforb with hK | hB
      · rcases hK with ⟨φ⟩
        -- `H.induce S` has a `(b + 1)`-clique, so `H` has a `(b + 1)`-clique, contradicting `hcf`!
        let t : Finset V := Finset.univ.image (fun i : Fin (b + 1) => (φ.symm i).1.1)
        have hinj : Function.Injective (fun i : Fin (b + 1) => (φ.symm i).1.1) := fun i j h =>
          φ.symm.injective (Subtype.ext (Subtype.ext h))
        apply hcf t
        refine ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
        intro a ha b' hb' hab
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hb' with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h => hab (by subst h; rfl)
        exact φ.symm.map_adj_iff.mpr hij
      · exact hS_noexc C hB
    have hIso : (H.induce S) ≃g ((H.induce S).map (Fintype.equivFin S)) :=
      SimpleGraph.Iso.map (Fintype.equivFin S) (H.induce S)
    have hres := hmin.hmin_r b (Fintype.card S) hb3 hbr
      ((H.induce S).map (Fintype.equivFin S)) (isAdmissible_of_iso hIso hadmS)
    exact equitablyColorableFin_of_iso hIso hres

/-- Any induced subgraph `H.induce S` of a clean properly `b`-colorable graph `H` (`2 ≤ b < r`,
`θ(H) ≤ 2b`, no exceptional biclique) balances into `b` equitable classes! -/
theorem balance_induce_clean {r s b : ℕ} {V0 V : Type} [Fintype V0] [Fintype V]
    {G0 : SimpleGraph V0} [DecidableRel G0.Adj] (hmin : IsMinCounterexample r s G0)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hb2 : 2 ≤ b) (hbr : b < r)
    (hore : HasOreDegreeLe H (2 * b))
    (hcol : H.Colorable b)
    (hclean : ∀ C : H.ConnectedComponent, ¬ IsExceptionalBicliqueAt b (H.induce C.supp))
    (S : Set V) :
    EquitablyColorableFin (H.induce S) b := by
  have hcfH : H.CliqueFree (b + 1) := by
    intro t ht
    rcases hcol with ⟨col⟩
    have hinj : Set.InjOn col (t : Set V) := fun a ha b' hb' hEq => by
      by_contra hne
      exact col.valid (ht.isClique ha hb' hne) hEq
    have hle := Finset.card_le_card_of_injOn col (fun _ _ => Finset.mem_univ _) hinj
    rw [ht.card_eq, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hadmH : IsAdmissible b H := by
    refine ⟨hore, fun C hforb => ?_⟩
    rcases hforb with hK | hB
    · rcases hK with ⟨φ⟩
      let t : Finset V := Finset.univ.image (fun i : Fin (b + 1) => (φ.symm i).1)
      have hinj : Function.Injective (fun i : Fin (b + 1) => (φ.symm i).1) := fun i j h =>
        φ.symm.injective (Subtype.ext h)
      apply hcfH t
      refine ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
      intro a ha b' hb' hab
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨j, _, rfl⟩
      exact φ.symm.map_adj_iff.mpr (fun h => hab (by subst h; rfl))
    · exact hclean C hB
  have hadmS : IsAdmissible b (H.induce S) := hadmH.induce S (by omega)
  by_cases hb_eq2 : b = 2
  · subst hb_eq2
    refine equitable_two_of_bipartite_ore4_clean (H.induce S)
      (hcol.of_hom (Embedding.induce S).toHom) hadmS.1 ?_
    intro C hB; exact hadmS.2 C (Or.inr hB)
  · have hb3 : 3 ≤ b := by omega
    have hIso : (H.induce S) ≃g ((H.induce S).map (Fintype.equivFin S)) :=
      SimpleGraph.Iso.map (Fintype.equivFin S) (H.induce S)
    have hres := hmin.hmin_r b (Fintype.card S) hb3 hbr
      ((H.induce S).map (Fintype.equivFin S)) (isAdmissible_of_iso hIso hadmS)
    exact equitablyColorableFin_of_iso hIso hres

/-- Clean graph of order `b * q + 1` (`2 ≤ b < r`, properly `b`-colorable, `θ ≤ 2b`, no exceptional
biclique): deleting ANY vertex `v` balances into `b` equal classes of size `q`! -/
theorem balance_delete_from_clean {r s b q : ℕ} {V0 V : Type} [Fintype V0] [Fintype V]
    {G0 : SimpleGraph V0} [DecidableRel G0.Adj] (hmin : IsMinCounterexample r s G0)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hb2 : 2 ≤ b) (hbr : b < r)
    (_hcard : Fintype.card V = b * q + 1)
    (hore : HasOreDegreeLe H (2 * b))
    (hcol : H.Colorable b)
    (hclean : ∀ C : H.ConnectedComponent, ¬ IsExceptionalBicliqueAt b (H.induce C.supp))
    (v : V) :
    EquitablyColorableFin (H.induce {u : V | u ≠ v}) b := by
  convert balance_induce_clean hmin H hb2 hbr hore hcol hclean {u : V | u ≠ v}

/-- Deleting any vertex `v` from an exceptional biclique component `Q` of a properly `b`-colored
graph `H` of order `b * q + 1` (`2 ≤ b < r`, `θ ≤ 2b`) balances `H - v`! -/
theorem balance_delete_from_exceptional {r s b q : ℕ} {V0 V : Type} [Fintype V0] [Fintype V]
    {G0 : SimpleGraph V0} [DecidableRel G0.Adj] (hmin : IsMinCounterexample r s G0)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hb2 : 2 ≤ b) (hbr : b < r)
    (hcard : Fintype.card V = b * q + 1)
    (hore : HasOreDegreeLe H (2 * b))
    (hcol : H.Colorable b)
    (Q : H.ConnectedComponent) (hQ : IsExceptionalBicliqueAt b (H.induce Q.supp))
    {v : V} (hv : v ∈ Q.supp) :
    EquitablyColorableFin (H.induce {u : V | u ≠ v}) b := by
  -- Split `V \ {v}` into `Q \ {v}` (order `2b - 1`) and `V \ Q` (order `b*(q - 2) + 1`, nondivisible by `b`)!
  let W := {u : V | u ≠ v}
  let H' : SimpleGraph W := H.induce W
  -- Remainder `R = {u : V | u ∉ Q.supp}` has order `b * q + 1 - 2 * b`, not divisible by `b`, and balances!
  let R : Set V := {u | u ∉ Q.supp}
  rcases hQ with ⟨m, hodd, hm1, hm2, ⟨φ⟩⟩
  have hcard_Q : Fintype.card Q.supp = 2 * b := by
    have hc := Fintype.card_congr φ.toEquiv
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc; omega
  have hcard_split : Fintype.card Q.supp + Fintype.card R = Fintype.card V := by
    have h1 : Fintype.card R = Fintype.card V - Fintype.card Q.supp :=
      Fintype.card_subtype_compl (fun u => u ∈ Q.supp)
    have h2 : Fintype.card Q.supp ≤ Fintype.card V := Fintype.card_subtype_le _
    omega
  have hcard_R : Fintype.card R = b * (q - 2) + 1 := by
    have hq2 : 2 ≤ q := by nlinarith
    have hmul : b * (q - 2) + 2 * b = b * q := by
      calc b * (q - 2) + 2 * b = b * ((q - 2) + 2) := by ring
        _ = b * q := by rw [Nat.sub_add_cancel hq2]
    omega
  have hndvd_R : ¬ b ∣ Fintype.card R := by
    intro ⟨t, ht⟩
    have hmod := congrArg (· % b) ht
    rw [hcard_R, Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt (by omega : 1 < b)] at hmod
    omega
  have horeR : HasOreDegreeLe (H.induce R) (2 * b) := by
    intro u v' huv
    have hdu : (H.induce R).degree u ≤ H.degree u.1 := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      refine Fintype.card_le_of_injective
        (fun x : (H.induce R).neighborSet u => (⟨x.1.1, x.2⟩ : H.neighborSet u.1)) ?_
      rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b', _⟩, _⟩ h
      exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
    have hdv : (H.induce R).degree v' ≤ H.degree v'.1 := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      refine Fintype.card_le_of_injective
        (fun x : (H.induce R).neighborSet v' => (⟨x.1.1, x.2⟩ : H.neighborSet v'.1)) ?_
      rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b', _⟩, _⟩ h
      exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
    have hsum := hore u.1 v'.1 huv; omega
  have hcfR : (H.induce R).CliqueFree (b + 1) := by
    intro t ht
    rcases hcol with ⟨col⟩
    have hinj : Set.InjOn (fun x : R => col x.1) (t : Set R) := fun a ha b' hb' hEq => by
      by_contra hne
      exact col.valid (ht.isClique ha hb' hne) hEq
    have hle := Finset.card_le_card_of_injOn (fun x : R => col x.1) (fun _ _ => Finset.mem_univ _) hinj
    rw [ht.card_eq, Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨cR, hcR_prop, hcR_eq⟩ := balance_nondivisible hmin (H.induce R) hb2 hbr horeR
    ⟨fun hb2' => (hb2' ▸ hcol).of_hom (Embedding.induce R).toHom, fun _ => hcfR⟩ hndvd_R
  -- `cR` has ONE unique class `i_max` of size `(q - 2) + 1` and all other classes of size `q - 2`!
  let fR : Fin b → ℕ := fun i => (colorClass cR i).card
  have hdiv_R : Fintype.card R / b = q - 2 := by
    rw [hcard_R, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt (by omega : 1 < b), add_zero]
  have hfR_range : ∀ i : Fin b, fR i = q - 2 ∨ fR i = (q - 2) + 1 := by
    intro i
    let col : (H.induce R).Coloring (Fin b) := Coloring.mk cR fun h => hcR_prop _ _ h
    have heq : col.IsEquitable := by
      rw [Coloring.isEquitable_iff_card_filter]
      intro a d
      change (Finset.univ.filter (fun v : R => cR v = a)).card ≤
        (Finset.univ.filter (fun v : R => cR v = d)).card + 1
      convert hcR_eq a d
    have hrange := Coloring.card_filter_eq_or_eq_add_one_of_isEquitable heq i
    rw [Fintype.card_fin, hdiv_R] at hrange
    have hcol_eq : ∀ x : R, col x = cR x := fun _ => rfl
    simp only [hcol_eq] at hrange
    exact hrange
  have hsum_fR : ∑ i : Fin b, fR i = b * (q - 2) + 1 := by
    rw [← hcard_R, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := cR) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    rfl
  -- Unique `i_max` with `fR i_max = (q - 2) + 1`!
  have hex_max : ∃ i_max : Fin b, fR i_max = (q - 2) + 1 := by
    by_contra hno; push Not at hno
    have hall : ∀ i : Fin b, fR i = q - 2 := fun i => (hfR_range i).resolve_right (hno i)
    have hsum' : ∑ i : Fin b, fR i = b * (q - 2) := by
      calc ∑ i : Fin b, fR i = ∑ _i : Fin b, (q - 2) := Finset.sum_congr rfl (fun i _ => hall i)
        _ = b * (q - 2) := by simp
    omega
  rcases hex_max with ⟨i_max, hi_max⟩
  have hother_R : ∀ j : Fin b, j ≠ i_max → fR j = q - 2 := by
    intro j hj
    rcases hfR_range j with h | h
    · exact h
    · exfalso
      have hge : ∀ k : Fin b, q - 2 ≤ fR k := fun k => by rcases hfR_range k with h' | h' <;> omega
      have hsum_ge : b * (q - 2) + 2 ≤ ∑ k : Fin b, fR k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_max)]
        have hj_in : j ∈ (Finset.univ : Finset (Fin b)).erase i_max := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_in]
        have hrest : (((Finset.univ : Finset (Fin b)).erase i_max).erase j).card * (q - 2) ≤
            ∑ k ∈ ((Finset.univ : Finset (Fin b)).erase i_max).erase j, fR k := by
          calc _ = ∑ _k ∈ ((Finset.univ : Finset (Fin b)).erase i_max).erase j, (q - 2) := by simp
            _ ≤ _ := Finset.sum_le_sum (fun k _ => hge k)
        have hcard_er : (((Finset.univ : Finset (Fin b)).erase i_max).erase j).card + 2 = b := by
          rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i_max),
            Finset.card_univ, Fintype.card_fin]; omega
        have hmul : (((Finset.univ : Finset (Fin b)).erase i_max).erase j).card * (q - 2) + 2 * (q - 2) = b * (q - 2) := by
          calc _ = ((((Finset.univ : Finset (Fin b)).erase i_max).erase j).card + 2) * (q - 2) := by ring
            _ = b * (q - 2) := by rw [hcard_er]
        omega
      omega
  -- Color `Q \ {v}` via `color_exceptional_biclique_minus_one` with singleton at `i_max` and `2` elsewhere!
  let v₀ : Fin m ⊕ Fin (2 * b - m) := φ ⟨v, hv⟩
  obtain ⟨cQ, hcQ_prop, hcQ_1, hcQ_2⟩ := color_exceptional_biclique_minus_one hb2 hodd hm1 hm2 v₀ i_max
  let c : W → Fin b := fun x =>
    if hxQ : x.1 ∈ Q.supp then
      cQ ⟨φ ⟨x.1, hxQ⟩, fun hEq => x.2 (congrArg Subtype.val (φ.injective hEq))⟩
    else cR ⟨x.1, hxQ⟩
  have hfib : ∀ k : Fin b, (colorClass c k).card = (colorClass cQ k).card + fR k := by
    intro k
    let eF : {x : W // c x = k} ≃
        {a : {z : Fin m ⊕ Fin (2 * b - m) // z ≠ v₀} // cQ a = k} ⊕ {y : R // cR y = k} :=
      { toFun := fun ⟨x, hx⟩ =>
          if hxQ : x.1 ∈ Q.supp then
            .inl ⟨⟨φ ⟨x.1, hxQ⟩, fun hEq => x.2 (congrArg Subtype.val (φ.injective hEq))⟩, by
              have hx' := hx; simp only [c, hxQ, ↓reduceDIte] at hx'; exact hx'⟩
          else .inr ⟨⟨x.1, hxQ⟩, by
            have hx' := hx; simp only [c, hxQ, ↓reduceDIte] at hx'; exact hx'⟩
        invFun := Sum.elim
          (fun ⟨a, ha⟩ => ⟨⟨(φ.symm a.1).1, fun hEq => a.2 (by
              have : φ.symm a.1 = ⟨v, hv⟩ := Subtype.ext hEq
              have := congrArg φ this
              simpa [v₀] using this)⟩, by
            have hmemQ : (φ.symm a.1).1 ∈ Q.supp := (φ.symm a.1).2
            simp only [c, hmemQ, ↓reduceDIte]
            convert ha using 2
            apply Subtype.ext
            simp⟩)
          (fun ⟨y, hy⟩ => ⟨⟨y.1, fun hEq => y.2 (hEq ▸ hv)⟩, by
            have hnotQ : y.1 ∉ Q.supp := y.2
            simp only [c, hnotQ, ↓reduceDIte]
            exact hy⟩)
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; apply Subtype.ext
          by_cases hxQ : x.1 ∈ Q.supp
          · simp only [hxQ, ↓reduceDIte, Sum.elim_inl, RelIso.symm_apply_apply]
          · simp only [hxQ, ↓reduceDIte, Sum.elim_inr]
        right_inv := by
          rintro (⟨⟨a, ha⟩, hca⟩ | ⟨⟨y, hy⟩, hcy⟩)
          · have hmemQ : (φ.symm a).1 ∈ Q.supp := (φ.symm a).2
            simp only [Sum.elim_inl, hmemQ, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply]
          · have hnotQ : y ∉ Q.supp := hy
            simp only [Sum.elim_inr, hnotQ, ↓reduceDIte] }
    unfold colorClass fR
    rw [← Fintype.card_subtype, Fintype.card_congr eF, Fintype.card_sum,
      Fintype.card_subtype, Fintype.card_subtype]
    rfl
  refine ⟨c, ?_, ?_⟩
  · intro x y hxy
    have hHxy : H.Adj x.1 y.1 := hxy
    by_cases hxQ : x.1 ∈ Q.supp
    · have hyQ : y.1 ∈ Q.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hxQ ⊢
        exact (ConnectedComponent.eq.mpr hHxy.reachable).symm.trans hxQ
      simp only [c, hxQ, hyQ, ↓reduceDIte]
      exact hcQ_prop _ _ (φ.map_adj_iff.mpr hHxy)
    · have hyQ : y.1 ∉ Q.supp := fun hyQ => hxQ (by
        rw [ConnectedComponent.mem_supp_iff] at hyQ ⊢
        exact (ConnectedComponent.eq.mpr hHxy.reachable).trans hyQ)
      simp only [c, hxQ, hyQ, ↓reduceDIte]
      exact hcR_prop ⟨x.1, hxQ⟩ ⟨y.1, hyQ⟩ hHxy
  · intro i j
    change (colorClass c i).card ≤ (colorClass c j).card + 1
    have hall_q : ∀ k : Fin b, (colorClass c k).card = q := by
      intro k
      rw [hfib k]
      have hq2 : 2 ≤ q := by nlinarith
      by_cases hk : k = i_max
      · subst hk; rw [hcQ_1, hi_max]; omega
      · rw [hcQ_2 k hk, hother_R k hk]; omega
    rw [hall_q i, hall_q j]; omega

/-- Section 8.4 helper: if `H` of order `b * q` decomposes into three component-closed disjoint parts
`Part` (admitting a proper `b`-coloring with one short class `t - 1` and all other classes `t`),
`Q` (an exceptional biclique at `b`), and `Rem` (admitting a balanced `b`-coloring with one long class
`u + 1` and all other classes `u`), then `H` admits an EQUAL `b`-coloring! -/
theorem balance_piece_biclique_remainder {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {b t u : ℕ} (hb : 2 ≤ b)
    (S_part S_bic S_rem : Set V)
    (hcover : ∀ v : V, v ∈ S_part ∨ v ∈ S_bic ∨ v ∈ S_rem)
    (hdisj12 : ∀ v, v ∈ S_part → v ∈ S_bic → False)
    (hdisj13 : ∀ v, v ∈ S_part → v ∈ S_rem → False)
    (hdisj23 : ∀ v, v ∈ S_bic → v ∈ S_rem → False)
    (hsep_part : ∀ x y, H.Adj x y → (x ∈ S_part ↔ y ∈ S_part))
    (hsep_bic : ∀ x y, H.Adj x y → (x ∈ S_bic ↔ y ∈ S_bic))
    (hpart_col : ∃ (cP : S_part → Fin b) (i_short : Fin b),
      IsProper (H.induce S_part) cP ∧ (colorClass cP i_short).card + 1 = t ∧
      ∀ j, j ≠ i_short → (colorClass cP j).card = t)
    (hbic : IsExceptionalBicliqueAt b (H.induce S_bic))
    (hrem_col : ∃ (cR : S_rem → Fin b) (i_long : Fin b),
      IsProper (H.induce S_rem) cR ∧ (colorClass cR i_long).card = u + 1 ∧
      ∀ j, j ≠ i_long → (colorClass cR j).card = u) :
    EquitablyColorableFin H b := by
  rcases hpart_col with ⟨cP, i_short0, hcP_prop, hcP_short, hcP_oth⟩
  rcases hrem_col with ⟨cR, i_long, hcR_prop, hcR_long, hcR_oth⟩
  -- Pick `i_short ≠ i_long` (possible since `b ≥ 2`) and swap `i_short0` to `i_short` in `cP`!
  have hex_ne : ∃ i_short : Fin b, i_short ≠ i_long := by
    by_cases h0 : (⟨0, by omega⟩ : Fin b) = i_long
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hex_ne with ⟨i_short, hne_sl⟩
  let σ : Equiv.Perm (Fin b) := Equiv.swap i_short0 i_short
  let cP' : S_part → Fin b := fun x => σ (cP x)
  have hcP'_card : ∀ k : Fin b, (colorClass cP' k).card = (colorClass cP (σ.symm k)).card := by
    intro k
    refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
    · intro x hx
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, cP'] at hx ⊢
      exact (Equiv.eq_symm_apply σ).mpr hx
    · intro x hx
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, cP'] at hx ⊢
      exact ⟨x, by rw [hx, Equiv.apply_symm_apply], rfl⟩
  -- Color `S_bic` with singleton `1` at `i_long`, triple `3` at `i_short`, and `2` elsewhere!
  rcases hbic with ⟨m, hodd, hm1, hm2, ⟨φ⟩⟩
  obtain ⟨cB, hcB_prop, hcB_1, hcB_3, hcB_2⟩ := color_exceptional_biclique_imbalanced hb hodd hm1 hm2 hne_sl.symm
  let c : V → Fin b := fun v =>
    if h1 : v ∈ S_part then cP' ⟨v, h1⟩
    else if h2 : v ∈ S_bic then cB (φ ⟨v, h2⟩)
    else cR ⟨v, (hcover v).resolve_left h1 |>.resolve_left h2⟩
  have hfib : ∀ k : Fin b, (colorClass c k).card =
      (colorClass cP' k).card + (colorClass cB k).card + (colorClass cR k).card := by
    intro k
    let eF : {v : V // c v = k} ≃
        ({x : S_part // cP' x = k} ⊕ {a : Fin m ⊕ Fin (2 * b - m) // cB a = k}) ⊕ {y : S_rem // cR y = k} :=
      { toFun := fun ⟨v, hv⟩ =>
          if h1 : v ∈ S_part then .inl (.inl ⟨⟨v, h1⟩, by simpa [c, h1] using hv⟩)
          else if h2 : v ∈ S_bic then .inl (.inr ⟨φ ⟨v, h2⟩, by simpa [c, h1, h2] using hv⟩)
          else .inr ⟨⟨v, (hcover v).resolve_left h1 |>.resolve_left h2⟩, by simpa [c, h1, h2] using hv⟩
        invFun := Sum.elim
          (Sum.elim
            (fun ⟨x, hx⟩ => ⟨x.1, by simp [c, x.2, hx]⟩)
            (fun ⟨a, ha⟩ => ⟨(φ.symm a).1, by
              have hnot1 : (φ.symm a).1 ∉ S_part := fun h1 => hdisj12 _ h1 (φ.symm a).2
              simp [c, hnot1, (φ.symm a).2, ha]⟩))
          (fun ⟨y, hy⟩ => ⟨y.1, by
            have hnot1 : y.1 ∉ S_part := fun h1 => hdisj13 _ h1 y.2
            have hnot2 : y.1 ∉ S_bic := fun h2 => hdisj23 _ h2 y.2
            simp [c, hnot1, hnot2, hy]⟩)
        left_inv := fun ⟨v, hv⟩ => by
          apply Subtype.ext
          by_cases h1 : v ∈ S_part
          · simp [h1]
          · by_cases h2 : v ∈ S_bic <;> simp [h1, h2]
        right_inv := by
          rintro ((⟨x, hx⟩ | ⟨a, ha⟩) | ⟨y, hy⟩)
          · simp [x.2]
          · have hnot1 : (φ.symm a).1 ∉ S_part := fun h1 => hdisj12 _ h1 (φ.symm a).2
            simp [hnot1, (φ.symm a).2]
          · have hnot1 : y.1 ∉ S_part := fun h1 => hdisj13 _ h1 y.2
            have hnot2 : y.1 ∉ S_bic := fun h2 => hdisj23 _ h2 y.2
            simp [hnot1, hnot2] }
    unfold colorClass
    rw [← Fintype.card_subtype, Fintype.card_congr eF, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  refine ⟨c, ?_, ?_⟩
  · intro x y hxy
    by_cases hx1 : x ∈ S_part
    · have hy1 : y ∈ S_part := (hsep_part x y hxy).mp hx1
      simp only [c, hx1, hy1, ↓reduceDIte]
      exact σ.injective.ne (hcP_prop ⟨x, hx1⟩ ⟨y, hy1⟩ hxy)
    · have hy1 : y ∉ S_part := mt (hsep_part x y hxy).mpr hx1
      by_cases hx2 : x ∈ S_bic
      · have hy2 : y ∈ S_bic := (hsep_bic x y hxy).mp hx2
        simp only [c, hx1, hy1, hx2, hy2, ↓reduceDIte]
        exact hcB_prop _ _ (φ.map_adj_iff.mpr hxy)
      · have hy2 : y ∉ S_bic := mt (hsep_bic x y hxy).mpr hx2
        simp only [c, hx1, hy1, hx2, hy2, ↓reduceDIte]
        exact hcR_prop _ _ hxy
  · intro i j
    change (colorClass c i).card ≤ (colorClass c j).card + 1
    have hall : ∀ k : Fin b, (colorClass c k).card = t + u + 2 := by
      intro k
      rw [hfib k, hcP'_card k]
      by_cases hk_l : k = i_long
      · subst k
        have hne' : σ.symm i_long ≠ i_short0 := by
          intro hEq
          have := congrArg σ hEq
          simp only [Equiv.apply_symm_apply, σ, Equiv.swap_apply_left] at this
          exact hne_sl this.symm
        rw [hcP_oth _ hne', hcB_1, hcR_long]; omega
      · by_cases hk_s : k = i_short
        · subst k
          have heq' : σ.symm i_short = i_short0 := by simp [σ]
          rw [heq', hcB_3, hcR_oth i_short hne_sl]; omega
        · have hne' : σ.symm k ≠ i_short0 := by
            intro hEq
            have := congrArg σ hEq
            simp only [Equiv.apply_symm_apply, σ, Equiv.swap_apply_left] at this
            exact hk_s this
          rw [hcP_oth _ hne', hcB_2 k hk_l hk_s, hcR_oth k hk_l]; omega
    rw [hall i, hall j]; omega

end UnifiedBalance

end KKOre
