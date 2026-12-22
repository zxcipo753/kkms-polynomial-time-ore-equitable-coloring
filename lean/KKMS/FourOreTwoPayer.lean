module

public import KKMS.FourOreCleanTwo

@[expose] public section

/-!
# Section 8.9: Two Payer Classes (`KKMS/FourOreTwoPayer.lean`)

Implements and proves completely (self-contained) Section 8.9 (`sec:twopay`) for BOTH:
- **`(r = 4, a = 2, b = 2)` under unrestricted `Θ ≤ 8, Δ ≤ 5, IsAdmissibleOn G V 4`** (`solveTwoAccFourOre`):
  - Shared 3-color triangle lift (`liftTriangle`), port splicing (`addEdge_bipartite_deg2`),
    reserve prohibition (`addEdge_prohib_deg`), and integer discharging (`discharging_two_payer`).
  - `triCount4`: handles BOTH the initial target count (`W = ∅, pX = 0`) and the reserve-pool count
    (`W ≠ ∅, pX ≥ 2`), including the large-center operation and clean-potential strict drop.
  - `solveTwoAccFourOre`: strong induction on `cleanPotA2`, closing `(r = 4, a = 2)` into either
    an equal 4-coloring or a near 4-coloring with `≥ 3` accessible classes (ruling out failure by
    `K_{3,5}` exclusion from `IsAdmissibleOn G V 4`).
- **`(r = 5, a = 3, b = 2)` under `Δ ≤ 5, IsAdmissibleOn G V 5`** (`solveThreeAccFive`):
  - `triCount5`: handles BOTH the initial target count (`W = ∅, pX = 0`) and the reserve-pool count
    (`W ≠ ∅, pX ≥ 2`, with reserve-port prohibitions).
  - `solveThreeAccFive`: direct-donor setup, separate trials on `X`, `Y`, and shifted `S`, reserve
    pool `W`, and final count ruling out failure by `K_{5,5}` exclusion from `IsAdmissibleOn G V 5`.
-/

namespace KKMS.FourOreTwoPayer

open SimpleGraph Finset RepairFour FixedBalance FourOreClean FourOreCleanTwo

variable {N : ℕ}

/-! ### Part 1: Shared Primitives (3-Color Triangle Lift, Edge Splicing, Discharging) -/

/-- Computable `O(N)` subset-of-size-`k` selector on `Finset (Fin N)`. -/
def takeFinset (S : Finset (Fin N)) (k : ℕ) : Finset (Fin N) :=
  (((List.finRange N).filter (fun x => decide (x ∈ S))).take k).toFinset

lemma takeFinset_subset (S : Finset (Fin N)) (k : ℕ) : takeFinset S k ⊆ S := fun x hx => by
  have hm := List.mem_of_mem_take (List.mem_toFinset.mp hx)
  have hb := (List.mem_filter.mp hm).2
  simpa using hb

lemma takeFinset_card {S : Finset (Fin N)} {k : ℕ} (hk : k ≤ S.card) :
    (takeFinset S k).card = k := by
  set ls := (List.finRange N).filter (fun x => decide (x ∈ S))
  have hnd : ls.Nodup := (List.nodup_finRange N).filter _
  have hto : ls.toFinset = S := by
    ext x; simp [ls]
  have hlen : ls.length = S.card := by
    rw [← hto, List.toFinset_card_of_nodup hnd]
  have hndT : (ls.take k).Nodup := hnd.sublist (List.take_sublist k ls)
  rw [takeFinset, List.toFinset_card_of_nodup hndT, List.length_take, hlen, Nat.min_eq_left hk]

/-- Computable 3-color Hall lift on `Option (Fin 3)`. -/
def lift_triangle_3colors_fin3_fn (fa fb fc : Option (Fin 3)) : Fin 3 × Fin 3 × Fin 3 :=
  let perms : List (Fin 3 × Fin 3 × Fin 3) :=
    [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
  (perms.find? (fun p => decide (fa ≠ some p.1 ∧ fb ≠ some p.2.1 ∧ fc ≠ some p.2.2))).getD (0, 1, 2)

lemma lift_triangle_3colors_fin3_fn_spec (fa fb fc : Option (Fin 3))
    (h : ¬ (∃ x : Fin 3, fa = some x ∧ fb = some x ∧ fc = some x)) :
    let p := lift_triangle_3colors_fin3_fn fa fb fc
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      fa ≠ some p.1 ∧ fb ≠ some p.2.1 ∧ fc ≠ some p.2.2 := by
  revert fa fb fc h; decide

/-- Exact 3-color Hall lift on `Option (Fin 3)`: if not all three forbidden colors equal the same
`x : Fin 3`, there is a permutation `(k0, k1, k2)` of `Fin 3` avoiding `(fa, fb, fc)`. -/
lemma lift_triangle_3colors_fin3 (fa fb fc : Option (Fin 3))
    (h : ¬ (∃ x : Fin 3, fa = some x ∧ fb = some x ∧ fc = some x)) :
    ∃ k0 k1 k2 : Fin 3, k0 ≠ k1 ∧ k0 ≠ k2 ∧ k1 ≠ k2 ∧
      fa ≠ some k0 ∧ fb ≠ some k1 ∧ fc ≠ some k2 :=
  let p := lift_triangle_3colors_fin3_fn fa fb fc
  ⟨p.1, p.2.1, p.2.2, lift_triangle_3colors_fin3_fn_spec fa fb fc h⟩

lemma fin3_cover {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin 3) :
    x = a ∨ x = b ∨ x = c := by
  have h : ({a, b, c} : Finset (Fin 3)) = univ := eq_univ_of_card _ (by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, Fintype.card_fin])
  have hx : x ∈ ({a, b, c} : Finset (Fin 3)) := by rw [h]; exact mem_univ x
  simpa using hx

lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  rw [← card_union_of_disjoint hd]
  congr 1; ext x; simp only [mem_union, mem_filter]; by_cases h : p x <;> simp [h]

lemma fin4_cover {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (x : Fin 4) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  have h : ({a, b, c, d} : Finset (Fin 4)) = univ := eq_univ_of_card _ (by
    rw [card_insert_of_notMem (by simp [hab, hac, had]),
        card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd, Fintype.card_fin])
  have hx : x ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [h]; exact mem_univ x
  simpa using hx

lemma fin5_cover {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (x : Fin 5) :
    x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  have h : ({a, b, c, d, e} : Finset (Fin 5)) = univ := eq_univ_of_card _ (by
    rw [card_insert_of_notMem (by simp [hab, hac, had, hae]),
        card_insert_of_notMem (by simp [hbc, hbd, hbe]),
        card_insert_of_notMem (by simp [hcd, hce]), card_pair hde, Fintype.card_fin])
  have hx : x ∈ ({a, b, c, d, e} : Finset (Fin 5)) := by rw [h]; exact mem_univ x
  simpa using hx

/-- Computable 3-color triangle lift extending `g` from `U` to `insert c (insert v (insert w U))`. -/
def liftTriangle_fn {r : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (U : Finset (Fin N)) (c v w : Fin N) (cols : Fin 3 → Fin r) (g : Fin N → Fin r) :
    Fin N → Fin r :=
  let forb (x : Fin N) : Option (Fin 3) :=
    (List.finRange 3).find? (fun k => decide (∃ u ∈ nbrsIn H U x, g u = cols k))
  let (k0, k1, k2) := lift_triangle_3colors_fin3_fn (forb c) (forb v) (forb w)
  Function.update (Function.update (Function.update g c (cols k0)) v (cols k1)) w (cols k2)

lemma liftTriangle_fn_spec {r : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {U : Finset (Fin N)} {c v w : Fin N} {cols : Fin 3 → Fin r} {g : Fin N → Fin r}
    (hcNot : c ∉ U) (hvNot : v ∉ U) (hwNot : w ∉ U)
    (hcv : c ≠ v) (hcw : c ≠ w) (hvw : v ≠ w)
    (hcolsInj : Function.Injective cols)
    (hprop : IsProperOn H U r g)
    (hcDeg : ((nbrsIn H U c).filter (fun u => ∃ k : Fin 3, g u = cols k)).card ≤ 1)
    (hvDeg : ((nbrsIn H U v).filter (fun u => ∃ k : Fin 3, g u = cols k)).card ≤ 1)
    (hwDeg : ((nbrsIn H U w).filter (fun u => ∃ k : Fin 3, g u = cols k)).card ≤ 1)
    (hNotAllSame : ¬ (∃ k : Fin 3,
      (∃ pc ∈ nbrsIn H U c, g pc = cols k) ∧
      (∃ pv ∈ nbrsIn H U v, g pv = cols k) ∧
      (∃ pw ∈ nbrsIn H U w, g pw = cols k))) :
    let g' := liftTriangle_fn H U c v w cols g
    IsProperOn H (insert c (insert v (insert w U))) r g' ∧
      (∀ u ∈ U, g' u = g u) ∧
      (∃ k0 k1 k2 : Fin 3, k0 ≠ k1 ∧ k0 ≠ k2 ∧ k1 ≠ k2 ∧
        g' c = cols k0 ∧ g' v = cols k1 ∧ g' w = cols k2) ∧
      (∀ j : Fin 3, (colorClassOn (insert c (insert v (insert w U))) g' (cols j)).card =
        (colorClassOn U g (cols j)).card + 1) ∧
      (∀ col : Fin r, (∀ j : Fin 3, col ≠ cols j) →
        colorClassOn (insert c (insert v (insert w U))) g' col = colorClassOn U g col) := by
  let forb (x : Fin N) : Option (Fin 3) :=
    (List.finRange 3).find? (fun k => decide (∃ u ∈ nbrsIn H U x, g u = cols k))
  have hforb_iff : ∀ (x : Fin N),
      ((nbrsIn H U x).filter (fun u => ∃ k : Fin 3, g u = cols k)).card ≤ 1 →
      ∀ k : Fin 3, forb x = some k ↔ ∃ u ∈ nbrsIn H U x, g u = cols k := fun x hd1 k => by
    constructor
    · intro h
      have hs := List.find?_some h
      simpa using hs
    · intro ⟨u, hu, hgu⟩
      cases hf : forb x with
      | none =>
          have hb := List.find?_eq_none.mp hf k (List.mem_finRange k)
          simp only [decide_eq_true_eq] at hb
          exact (hb ⟨u, hu, hgu⟩).elim
      | some k' =>
          congr 1
          have ⟨u0, hu0, hgu0⟩ : ∃ u0 ∈ nbrsIn H U x, g u0 = cols k' := by
            have hs := List.find?_some hf; simpa using hs
          have heq : u0 = u := card_le_one.mp hd1 u0 (mem_filter.mpr ⟨hu0, ⟨k', hgu0⟩⟩) u (mem_filter.mpr ⟨hu, ⟨k, hgu⟩⟩)
          exact hcolsInj (hgu0.symm.trans (heq ▸ hgu))
  have hnot3 : ¬ (∃ k : Fin 3, forb c = some k ∧ forb v = some k ∧ forb w = some k) := by
    rintro ⟨k, h1, h2, h3⟩
    exact hNotAllSame ⟨k, (hforb_iff c hcDeg k).mp h1, (hforb_iff v hvDeg k).mp h2, (hforb_iff w hwDeg k).mp h3⟩
  set p := lift_triangle_3colors_fin3_fn (forb c) (forb v) (forb w)
  have ⟨h01, h02, h12, hfc, hfv, hfw⟩ := lift_triangle_3colors_fin3_fn_spec (forb c) (forb v) (forb w) hnot3
  set k0 := p.1; set k1 := p.2.1; set k2 := p.2.2
  have hg'eq : liftTriangle_fn H U c v w cols g =
      Function.update (Function.update (Function.update g c (cols k0)) v (cols k1)) w (cols k2) := rfl
  dsimp only
  rw [hg'eq]
  set g' : Fin N → Fin r := Function.update (Function.update (Function.update g c (cols k0)) v (cols k1)) w (cols k2)
  have hg'c : g' c = cols k0 := by simp [g', hcw, hcv]
  have hg'v : g' v = cols k1 := by simp [g', hvw]
  have hg'w : g' w = cols k2 := by simp [g']
  have hg'U : ∀ u ∈ U, g' u = g u := fun u hu => by
    have h1 : u ≠ w := fun e => hwNot (e ▸ hu)
    have h2 : u ≠ v := fun e => hvNot (e ▸ hu)
    have h3 : u ≠ c := fun e => hcNot (e ▸ hu)
    simp [g', h1, h2, h3]
  have hAvoid : ∀ (x : Fin N) (kx : Fin 3),
      ((nbrsIn H U x).filter (fun u => ∃ k : Fin 3, g u = cols k)).card ≤ 1 →
      forb x ≠ some kx → ∀ u ∈ U, H.Adj x u → g u ≠ cols kx := fun x kx hd1 hne u hu hxu hgu =>
    hne ((hforb_iff x hd1 kx).mpr ⟨u, (mem_nbrsIn H).mpr ⟨hu, hxu⟩, hgu⟩)
  set U' := insert c (insert v (insert w U))
  have hprop' : IsProperOn H U' r g' := by
    intro x hx y hy hxy hceq
    rcases mem_insert.mp hx with hxc | hx1 <;> rcases mem_insert.mp hy with hyc | hy1
    · rw [hxc, hyc] at hxy; exact H.loopless.irrefl _ hxy
    · rw [hxc] at hxy hceq
      rcases mem_insert.mp hy1 with hyv | hy2
      · rw [hyv, hg'c, hg'v] at hceq; exact h01 (hcolsInj hceq)
      · rcases mem_insert.mp hy2 with hyw | hyU
        · rw [hyw, hg'c, hg'w] at hceq; exact h02 (hcolsInj hceq)
        · rw [hg'c, hg'U y hyU] at hceq; exact hAvoid c k0 hcDeg hfc y hyU hxy hceq.symm
    · rw [hyc] at hxy hceq
      rcases mem_insert.mp hx1 with hxv | hx2
      · rw [hxv, hg'v, hg'c] at hceq; exact h01 (hcolsInj hceq.symm)
      · rcases mem_insert.mp hx2 with hxw | hxU
        · rw [hxw, hg'w, hg'c] at hceq; exact h02 (hcolsInj hceq.symm)
        · rw [hg'U x hxU, hg'c] at hceq; exact hAvoid c k0 hcDeg hfc x hxU hxy.symm hceq
    · rcases mem_insert.mp hx1 with hxv | hx2 <;> rcases mem_insert.mp hy1 with hyv | hy2
      · rw [hxv, hyv] at hxy; exact H.loopless.irrefl _ hxy
      · rw [hxv] at hxy hceq
        rcases mem_insert.mp hy2 with hyw | hyU
        · rw [hyw, hg'v, hg'w] at hceq; exact h12 (hcolsInj hceq)
        · rw [hg'v, hg'U y hyU] at hceq; exact hAvoid v k1 hvDeg hfv y hyU hxy hceq.symm
      · rw [hyv] at hxy hceq
        rcases mem_insert.mp hx2 with hxw | hxU
        · rw [hxw, hg'w, hg'v] at hceq; exact h12 (hcolsInj hceq.symm)
        · rw [hg'U x hxU, hg'v] at hceq; exact hAvoid v k1 hvDeg hfv x hxU hxy.symm hceq
      · rcases mem_insert.mp hx2 with hxw | hxU <;> rcases mem_insert.mp hy2 with hyw | hyU
        · rw [hxw, hyw] at hxy; exact H.loopless.irrefl _ hxy
        · rw [hxw] at hxy hceq; rw [hg'w, hg'U y hyU] at hceq; exact hAvoid w k2 hwDeg hfw y hyU hxy hceq.symm
        · rw [hyw] at hxy hceq; rw [hg'U x hxU, hg'w] at hceq; exact hAvoid w k2 hwDeg hfw x hxU hxy.symm hceq
        · rw [hg'U x hxU, hg'U y hyU] at hceq; exact hprop x hxU y hyU hxy hceq
  have hcards : ∀ j : Fin 3, (colorClassOn U' g' (cols j)).card = (colorClassOn U g (cols j)).card + 1 := fun j => by
    have hsurj : j = k0 ∨ j = k1 ∨ j = k2 := fin3_cover h01 h02 h12 j
    rcases hsurj with hj | hj | hj
    · rw [hj]
      have hEq : colorClassOn U' g' (cols k0) = insert c (colorClassOn U g (cols k0)) := by
        ext x; simp only [colorClassOn, mem_filter, mem_insert, U']
        by_cases hxc : x = c; · subst x; simp [hg'c]
        · by_cases hxv : x = v; · subst x; simp [hxc, hg'v, show cols k1 ≠ cols k0 from fun e => h01 (hcolsInj e).symm, hvNot]
          · by_cases hxw : x = w; · subst x; simp [hxc, hxv, hg'w, show cols k2 ≠ cols k0 from fun e => h02 (hcolsInj e).symm, hwNot]
            · simp only [hxc, hxv, hxw, false_or]; exact ⟨fun ⟨hxU, h⟩ => ⟨hxU, (hg'U x hxU).symm.trans h⟩, fun ⟨hxU, h⟩ => ⟨hxU, (hg'U x hxU).trans h⟩⟩
      have hnc : c ∉ colorClassOn U g (cols k0) := fun h => hcNot (mem_filter.mp h).1
      rw [hEq, card_insert_of_notMem hnc]
    · rw [hj]
      have hEq : colorClassOn U' g' (cols k1) = insert v (colorClassOn U g (cols k1)) := by
        ext x; simp only [colorClassOn, mem_filter, mem_insert, U']
        by_cases hxv : x = v; · subst x; simp [hg'v]
        · by_cases hxc : x = c; · subst x; simp [hxv, hg'c, show cols k0 ≠ cols k1 from fun e => h01 (hcolsInj e), hcNot]
          · by_cases hxw : x = w; · subst x; simp [hxc, hxv, hg'w, show cols k2 ≠ cols k1 from fun e => h12 (hcolsInj e).symm, hwNot]
            · simp only [hxc, hxv, hxw, false_or]; exact ⟨fun ⟨hxU, h⟩ => ⟨hxU, (hg'U x hxU).symm.trans h⟩, fun ⟨hxU, h⟩ => ⟨hxU, (hg'U x hxU).trans h⟩⟩
      have hnv : v ∉ colorClassOn U g (cols k1) := fun h => hvNot (mem_filter.mp h).1
      rw [hEq, card_insert_of_notMem hnv]
    · rw [hj]
      have hEq : colorClassOn U' g' (cols k2) = insert w (colorClassOn U g (cols k2)) := by
        ext x; simp only [colorClassOn, mem_filter, mem_insert, U']
        by_cases hxw : x = w; · subst x; simp [hg'w]
        · by_cases hxc : x = c; · subst x; simp [hxw, hg'c, show cols k0 ≠ cols k2 from fun e => h02 (hcolsInj e), hcNot]
          · by_cases hxv : x = v; · subst x; simp [hxc, hxw, hg'v, show cols k1 ≠ cols k2 from fun e => h12 (hcolsInj e), hvNot]
            · simp only [hxc, hxv, hxw, false_or]; exact ⟨fun ⟨hxU, h⟩ => ⟨hxU, (hg'U x hxU).symm.trans h⟩, fun ⟨hxU, h⟩ => ⟨hxU, (hg'U x hxU).trans h⟩⟩
      have hnw : w ∉ colorClassOn U g (cols k2) := fun h => hwNot (mem_filter.mp h).1
      rw [hEq, card_insert_of_notMem hnw]
  have hother : ∀ col : Fin r, (∀ j : Fin 3, col ≠ cols j) → colorClassOn U' g' col = colorClassOn U g col := fun col hne => by
    ext x; simp only [colorClassOn, mem_filter, U', mem_insert]
    by_cases hxc : x = c; · subst x; simp [hg'c, (hne k0).symm, hcNot]
    · by_cases hxv : x = v; · subst x; simp [hxc, hg'v, (hne k1).symm, hvNot]
      · by_cases hxw : x = w; · subst x; simp [hxc, hxv, hg'w, (hne k2).symm, hwNot]
        · simp only [hxc, hxv, hxw, false_or]; exact ⟨fun ⟨hxU, h⟩ => ⟨hxU, (hg'U x hxU).symm.trans h⟩, fun ⟨hxU, h⟩ => ⟨hxU, (hg'U x hxU).trans h⟩⟩
  exact ⟨hprop', hg'U, ⟨k0, k1, k2, h01, h02, h12, hg'c, hg'v, hg'w⟩, hcards, hother⟩

/-- Lift a proper `r`-coloring `g` of `H` on `U` to `insert c (insert v (insert w U))` by assigning
3 distinct colors `cols 0, cols 1, cols 2 : Fin r` bijectively to `{c, v, w}` (leaving every vertex
of `U` and every color outside `{cols 0, cols 1, cols 2}` completely unchanged!). -/
lemma liftTriangle {r : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {U : Finset (Fin N)} {c v w : Fin N} {cols : Fin 3 → Fin r} {g : Fin N → Fin r}
    (hcNot : c ∉ U) (hvNot : v ∉ U) (hwNot : w ∉ U)
    (hcv : c ≠ v) (hcw : c ≠ w) (hvw : v ≠ w)
    (hcolsInj : Function.Injective cols)
    (hprop : IsProperOn H U r g)
    (hcDeg : ((nbrsIn H U c).filter (fun u => ∃ k : Fin 3, g u = cols k)).card ≤ 1)
    (hvDeg : ((nbrsIn H U v).filter (fun u => ∃ k : Fin 3, g u = cols k)).card ≤ 1)
    (hwDeg : ((nbrsIn H U w).filter (fun u => ∃ k : Fin 3, g u = cols k)).card ≤ 1)
    (hNotAllSame : ¬ (∃ k : Fin 3,
      (∃ pc ∈ nbrsIn H U c, g pc = cols k) ∧
      (∃ pv ∈ nbrsIn H U v, g pv = cols k) ∧
      (∃ pw ∈ nbrsIn H U w, g pw = cols k))) :
    ∃ g' : Fin N → Fin r,
      IsProperOn H (insert c (insert v (insert w U))) r g' ∧
      (∀ u ∈ U, g' u = g u) ∧
      (∃ k0 k1 k2 : Fin 3, k0 ≠ k1 ∧ k0 ≠ k2 ∧ k1 ≠ k2 ∧
        g' c = cols k0 ∧ g' v = cols k1 ∧ g' w = cols k2) ∧
      (∀ j : Fin 3, (colorClassOn (insert c (insert v (insert w U))) g' (cols j)).card =
        (colorClassOn U g (cols j)).card + 1) ∧
      (∀ col : Fin r, (∀ j : Fin 3, col ≠ cols j) →
        colorClassOn (insert c (insert v (insert w U))) g' col = colorClassOn U g col) :=
  ⟨_, liftTriangle_fn_spec H hcNot hvNot hwNot hcv hcw hvw hcolsInj hprop hcDeg hvDeg hwDeg hNotAllSame⟩

/-- Splicing the two payer ports `pv, pw ∈ D'` of an adjacent pair `v, w ∈ D` in a bipartite
graph `H[D]` of max degree `≤ 2` preserves bipartiteness (`pv ≠ pw` lie in opposite shores!),
preserves `deg_{D'} ≤ 2`, leaves all edges incident to vertices outside `D'` unchanged, and
never increases `deg_H(D', x)` compared to `deg_H(D, x)`! -/
lemma addEdge_bipartite_deg2 (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {D : Finset (Fin N)} {v w pv pw : Fin N}
    (hbip : IsBipartiteOn H D) (hdeg2 : ∀ x ∈ D, degIn H D x ≤ 2)
    (hvD : v ∈ D) (hwD : w ∈ D) (hvw : H.Adj v w)
    (hpv : pv ∈ nbrsIn H ((D.erase v).erase w) v)
    (hpw : pw ∈ nbrsIn H ((D.erase v).erase w) w) :
    let D' := (D.erase v).erase w
    let H' := addEdge H pv pw
    pv ≠ pw ∧
    (∀ u1 u2, H.Adj u1 u2 → H'.Adj u1 u2) ∧
    (∀ x, x ∉ D' → ∀ y, H'.Adj x y ↔ H.Adj x y) ∧
    IsBipartiteOn H' D' ∧
    (∀ x ∈ D', degIn H' D' x ≤ degIn H D x) ∧
    (∀ x ∈ D', degIn H' D' x ≤ 2) := by
  set D' := (D.erase v).erase w
  set H' := addEdge H pv pw
  have ⟨hpvD', hvpv⟩ := (mem_nbrsIn H).mp hpv
  have ⟨hpwD', hwpw⟩ := (mem_nbrsIn H).mp hpw
  have hpvD : pv ∈ D := mem_of_mem_erase (mem_of_mem_erase hpvD')
  have hpwD : pw ∈ D := mem_of_mem_erase (mem_of_mem_erase hpwD')
  obtain ⟨P0, hP0D, hP0i, hQ0i⟩ := hbip
  -- `pv` and `pw` lie in opposite shores of `(P0, D \ P0)`, hence `pv ≠ pw`!
  have hOpp : (pv ∈ P0 ∧ pw ∉ P0) ∨ (pv ∉ P0 ∧ pw ∈ P0) := by
    by_cases hvP : v ∈ P0
    · have hwNP : w ∉ P0 := fun hwP => hP0i v hvP w hwP hvw
      have hpvNP : pv ∉ P0 := fun h => hP0i v hvP pv h hvpv
      have hpwP : pw ∈ P0 := by by_contra h; exact hQ0i w (mem_sdiff.mpr ⟨hwD, hwNP⟩) pw (mem_sdiff.mpr ⟨hpwD, h⟩) hwpw
      exact Or.inr ⟨hpvNP, hpwP⟩
    · have hwP : w ∈ P0 := by by_contra h; exact hQ0i v (mem_sdiff.mpr ⟨hvD, hvP⟩) w (mem_sdiff.mpr ⟨hwD, h⟩) hvw
      have hpvP : pv ∈ P0 := by by_contra h; exact hQ0i v (mem_sdiff.mpr ⟨hvD, hvP⟩) pv (mem_sdiff.mpr ⟨hpvD, h⟩) hvpv
      have hpwNP : pw ∉ P0 := fun h => hP0i w hwP pw h hwpw
      exact Or.inl ⟨hpvP, hpwNP⟩
  have hpvpw : pv ≠ pw := fun e => by rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h2 (e ▸ h1); exact h1 (e ▸ h2)
  have hmono : ∀ u1 u2, H.Adj u1 u2 → H'.Adj u1 u2 := fun _ _ h => Or.inl h
  have hout : ∀ x, x ∉ D' → ∀ y, H'.Adj x y ↔ H.Adj x y := fun x hx y => by
    constructor
    · rintro (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact h
      · exact (hx hpvD').elim
      · exact (hx hpwD').elim
    · exact Or.inl
  have hbip' : IsBipartiteOn H' D' := by
    refine ⟨D' ∩ P0, inter_subset_left, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
    · rcases hab with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hP0i a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 h
      · rcases hOpp with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 (mem_inter.mp hb).2; exact h1 (mem_inter.mp ha).2
      · rcases hOpp with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 (mem_inter.mp ha).2; exact h1 (mem_inter.mp hb).2
    · have haD : a ∈ D := mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp ha).1)
      have hbD : b ∈ D := mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp hb).1)
      have haNP : a ∉ P0 := fun h => (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
      have hbNP : b ∉ P0 := fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)
      rcases hab with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hQ0i a (mem_sdiff.mpr ⟨haD, haNP⟩) b (mem_sdiff.mpr ⟨hbD, hbNP⟩) h
      · rcases hOpp with ⟨h1, _⟩ | ⟨_, h2⟩; exact haNP h1; exact hbNP h2
      · rcases hOpp with ⟨h1, _⟩ | ⟨_, h2⟩; exact hbNP h1; exact haNP h2
  have hdegLe : ∀ x ∈ D', degIn H' D' x ≤ degIn H D x := fun x hx => by
    have hD'subD : D' ⊆ D := Subset.trans (erase_subset _ _) (erase_subset _ _)
    by_cases hxpv : x = pv
    · subst x
      have hvN : v ∈ nbrsIn H D pv := (mem_nbrsIn H).mpr ⟨hvD, hvpv.symm⟩
      have hsub : nbrsIn H' D' pv ⊆ insert pw ((nbrsIn H D pv).erase v) := fun z hz => by
        obtain ⟨hzD', h1⟩ := (mem_nbrsIn H').mp hz
        rcases h1 with h | ⟨_, ⟨_, rfl⟩ | ⟨h2, _⟩⟩
        · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hzD')).1, (mem_nbrsIn H).mpr ⟨hD'subD hzD', h⟩⟩)
        · exact mem_insert_self _ _
        · exact (hpvpw h2).elim
      have := card_le_card hsub
      have h1 := card_insert_le pw ((nbrsIn H D pv).erase v)
      rw [card_erase_of_mem hvN] at h1
      have hpos : 1 ≤ (nbrsIn H D pv).card := card_pos.mpr ⟨v, hvN⟩
      unfold degIn; omega
    · by_cases hxpw : x = pw
      · subst x
        have hwN : w ∈ nbrsIn H D pw := (mem_nbrsIn H).mpr ⟨hwD, hwpw.symm⟩
        have hsub : nbrsIn H' D' pw ⊆ insert pv ((nbrsIn H D pw).erase w) := fun z hz => by
          obtain ⟨hzD', h1⟩ := (mem_nbrsIn H').mp hz
          rcases h1 with h | ⟨_, ⟨h2, _⟩ | ⟨_, rfl⟩⟩
          · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hzD').1, (mem_nbrsIn H).mpr ⟨hD'subD hzD', h⟩⟩)
          · exact (hpvpw h2.symm).elim
          · exact mem_insert_self _ _
        have := card_le_card hsub
        have h1 := card_insert_le pv ((nbrsIn H D pw).erase w)
        rw [card_erase_of_mem hwN] at h1
        have hpos : 1 ≤ (nbrsIn H D pw).card := card_pos.mpr ⟨w, hwN⟩
        unfold degIn; omega
      · have hsub : nbrsIn H' D' x ⊆ nbrsIn H D x := fun z hz => by
          obtain ⟨hzD', h1⟩ := (mem_nbrsIn H').mp hz
          rcases h1 with h | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact (mem_nbrsIn H).mpr ⟨hD'subD hzD', h⟩
          · exact (hxpv rfl).elim
          · exact (hxpw rfl).elim
        exact card_le_card hsub
  exact ⟨hpvpw, hmono, hout, hbip', hdegLe, fun x hx => (hdegLe x hx).trans (hdeg2 x (mem_of_mem_erase (mem_of_mem_erase hx)))⟩

/-- Integer discharging lemma (half-unit form, multiplied by 2) shared by BOTH first count
and reserve count at BOTH `r = 4` and `r = 5`:
if every `y ∈ D \ I` meets `C`, no `y ∈ D \ I` is solo at any `m ∈ Marks`, and every unmarked
`c ∈ C \ Marks` has `deg_{D \ I}(c) ≤ 4`, no solo when `= 4`, and at most 1 solo when `= 3`, then
`2 * (D \ I).card ≤ 4 * C.card + (Marks.filter (fun m => 5 ≤ degIn H (D \ I) m)).card`! -/
lemma discharging_two_payer (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {C D I Marks : Finset (Fin N)}
    (hMarksSub : Marks ⊆ C)
    (hHitC : ∀ y ∈ D \ I, 1 ≤ degIn H C y)
    (hMarkDeg5 : ∀ m ∈ Marks, degIn H (D \ I) m ≤ 5)
    (hNoMarkSolo : ∀ m ∈ Marks, ∀ y ∈ D \ I, ¬ (H.Adj y m ∧ degIn H C y = 1))
    (hUnmark : ∀ c ∈ C \ Marks,
      degIn H (D \ I) c ≤ 4 ∧
      (degIn H (D \ I) c = 4 → ∀ y ∈ D \ I, ¬ (H.Adj y c ∧ degIn H C y = 1)) ∧
      (degIn H (D \ I) c = 3 → ((D \ I).filter (fun y => H.Adj y c ∧ degIn H C y = 1)).card ≤ 1)) :
    2 * (D \ I).card ≤ 4 * C.card + (Marks.filter (fun m => 5 ≤ degIn H (D \ I) m)).card := by
  set P := D \ I
  set Sols := P.filter (fun y => degIn H C y = 1)
  have hPay : 2 * P.card ≤ crossEdges H C P + crossEdges H C Sols := by
    have h1 := FixedCounting.payments H P C hHitC
    exact h1
  have hEach : ∀ c ∈ C, degIn H P c + degIn H Sols c ≤ 4 + if c ∈ Marks ∧ 5 ≤ degIn H P c then 1 else 0 := fun c hc => by
    have hSolsEq : nbrsIn H Sols c = P.filter (fun y => H.Adj y c ∧ degIn H C y = 1) := by
      ext y; simp only [Sols, mem_nbrsIn, mem_filter]
      exact ⟨fun ⟨⟨hyP, hy1⟩, hcy⟩ => ⟨hyP, hcy.symm, hy1⟩, fun ⟨hyP, hyc, hy1⟩ => ⟨⟨hyP, hy1⟩, hyc.symm⟩⟩
    by_cases hcM : c ∈ Marks
    · have hS0 : degIn H Sols c = 0 := by
        unfold degIn; rw [hSolsEq, card_eq_zero]
        ext y; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hyP hyc hy1; exact hNoMarkSolo c hcM y hyP ⟨hyc, hy1⟩
      have hle5 := hMarkDeg5 c hcM
      by_cases h5 : 5 ≤ degIn H P c
      · rw [ite_eq_left (And.intro hcM h5)]; omega
      · rw [ite_eq_right (fun h => (h5 h.2).elim)]; omega
    · have hcU : c ∈ C \ Marks := mem_sdiff.mpr ⟨hc, hcM⟩
      obtain ⟨hle4, h4, h3⟩ := hUnmark c hcU
      have hSLeP : degIn H Sols c ≤ degIn H P c := degIn_mono H (filter_subset _ _) c
      have hneM : ¬ (c ∈ Marks ∧ 5 ≤ degIn H P c) := fun h => hcM h.1
      rw [ite_eq_right (fun h => (hneM h).elim)]
      by_cases h4eq : degIn H P c = 4
      · have hS0 : degIn H Sols c = 0 := by
          unfold degIn; rw [hSolsEq, card_eq_zero]
          ext y; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hyP hyc hy1; exact h4 h4eq y hyP ⟨hyc, hy1⟩
        omega
      · by_cases h3eq : degIn H P c = 3
        · have hS1 : degIn H Sols c ≤ 1 := by unfold degIn; rw [hSolsEq]; exact h3 h3eq
          omega
        · omega
  have hSum : crossEdges H C P + crossEdges H C Sols ≤
      4 * C.card + (Marks.filter (fun m => 5 ≤ degIn H P m)).card := by
    unfold crossEdges
    rw [← sum_add_distrib]
    calc ∑ c ∈ C, (degIn H P c + degIn H Sols c)
        ≤ ∑ c ∈ C, (4 + if c ∈ Marks ∧ 5 ≤ degIn H P c then 1 else 0) := sum_le_sum hEach
      _ = ∑ _c ∈ C, 4 + ∑ c ∈ C, (if c ∈ Marks ∧ 5 ≤ degIn H P c then 1 else 0) := sum_add_distrib
      _ = 4 * C.card + (C.filter (fun c => c ∈ Marks ∧ 5 ≤ degIn H P c)).card := by
          rw [sum_const, smul_eq_mul, Nat.mul_comm, sum_boole, Nat.cast_id]
      _ = 4 * C.card + (Marks.filter (fun m => 5 ≤ degIn H P m)).card := by
          congr 2; ext c; simp only [mem_filter]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hMarksSub h1, h1, h2⟩⟩
  omega

/-! ### Part 2: Four-Color Local Triangle-Reduction Count (`triCount4`) -/

/-- Outcome of `triCount4` on `(H, C_S, C_X, D, W, I, q, pS, pX)` with `|C_S| + pS = s`,
`|C_X| + pX = q`, `|D| = 2q + 1`, `|W| = pS + pX - 1`, and distinct colors `(iS, iX, i1, i2)`:
1. **Equal**: proper 4-coloring of `H` on `U_tot = C_S ∪ C_X ∪ D ∪ W` with class sizes `(s, q, q, q)`.
2. **Near/Progress**: proper 4-coloring of `H` on `U_tot` with class sizes `(s - 1, q, q + 1, q)`,
   `iS`-class equal to `C_S ∪ W_S` (`W_S ⊆ W`), a vertex in `iX` missing `iS`, a large center
   `cLarge ∈ C_X` moved into `i1 ∪ i2`, NO large payer leaving `D`, and every `x ∈ C_X` entering
   `i1 ∪ i2` having `4 ≤ degIn G V x`.
3. **Failure**: if `pX = 0` (`W = ∅`), at least 2 marks in `C_X` have `deg_D = 5` and no payer in
   `D` is solo at any mark; if `pX ≥ 2`, `2 * pX + 1 ≤ I.card`! -/
def TriCount4Result (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (V C_S C_X D W I : Finset (Fin N)) (s q pX : ℕ) (iS iX i1 i2 : Fin 4) : Prop :=
  let U := C_S ∪ C_X ∪ D ∪ W
  (∃ g : Fin N → Fin 4, IsProperOn H U 4 g ∧ C_S ⊆ colorClassOn U g iS ∧
    (colorClassOn U g iS).card = s ∧ (colorClassOn U g iX).card = q ∧
    (colorClassOn U g i1).card = q ∧ (colorClassOn U g i2).card = q) ∨
  (∃ g : Fin N → Fin 4, IsProperOn H U 4 g ∧
    (∃ W_S : Finset (Fin N), W_S ⊆ W ∧ colorClassOn U g iS = C_S ∪ W_S) ∧
    (colorClassOn U g iS).card + 1 = s ∧ (colorClassOn U g iX).card = q ∧
    (colorClassOn U g i1).card = q + 1 ∧ (colorClassOn U g i2).card = q ∧
    (∃ m0 ∈ colorClassOn U g iX, degIn G (colorClassOn U g iS) m0 = 0) ∧
    (∃ cL ∈ C_X, degIn G V cL = 5 ∧ cL ∈ colorClassOn U g i1 ∪ colorClassOn U g i2 ∧
      ∀ x ∈ C_X, x ∈ colorClassOn U g i1 ∪ colorClassOn U g i2 → x = cL ∨ degIn G V x = 4) ∧
    (∀ x ∈ D, degIn G V x = 5 → x ∈ colorClassOn U g i1 ∪ colorClassOn U g i2) ∧
    (∀ w ∈ W, w ∉ colorClassOn U g i1 ∪ colorClassOn U g i2)) ∨
  ((pX = 0 ∧ 2 ≤ ((C_X.filter (fun c => degIn G C_S c = 0)).filter (fun c => degIn G D c = 5)).card ∧
    ∀ m ∈ C_X.filter (fun c => degIn G C_S c = 0), ∀ y ∈ D, ¬ (G.Adj y m ∧ degIn G C_X y = 1)) ∨
   (2 ≤ pX ∧ 2 * pX + 1 ≤ I.card))

/-- Unified state invariant for `triCount4` (`pX = 0, pS = 1, W = ∅, I = ∅` OR `pX ≥ 2, pS ≥ 2, |W| = pS + pX - 1`). -/
def TriState4 (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (V C_S C_X D W I : Finset (Fin N)) (s q pS pX : ℕ) : Prop :=
  C_S ⊆ V ∧ C_X ⊆ V ∧ D ⊆ V ∧ W ⊆ V ∧ I ⊆ D ∧
  Disjoint C_S C_X ∧ Disjoint C_S D ∧ Disjoint C_S W ∧
  Disjoint C_X D ∧ Disjoint C_X W ∧ Disjoint D W ∧
  C_S.card + pS = s ∧ C_X.card + pX = q ∧ D.card = 2 * q + 1 ∧
  W.card + 1 = pS + pX ∧
  ((pX = 0 ∧ pS = 1 ∧ W = ∅ ∧ I = ∅ ∧ (C_X.filter (fun c => degIn G C_S c = 0)).Nonempty) ∨
   (2 ≤ pX ∧ 2 ≤ pS ∧ ∀ c ∈ C_X, degIn G D c ≤ 4)) ∧
  IsIndep G C_S ∧ IsIndep G C_X ∧ IsIndep G W ∧
  (∀ w ∈ W, degIn G V w = 5 ∧ (∀ u ∈ C_S, ¬ G.Adj w u) ∧ (∀ u ∈ C_X, ¬ G.Adj w u)) ∧
  (∀ u1 u2, G.Adj u1 u2 → H.Adj u1 u2) ∧
  (∀ x ∈ C_S ∪ C_X ∪ W ∪ I, ∀ y, H.Adj x y ↔ G.Adj x y) ∧
  IsBipartiteOn H D ∧
  (∀ y ∈ D, degIn H D y ≤ 2) ∧
  (∀ y ∈ I, degIn H D y = 0 ∧ degIn G C_S y = 0 ∧ degIn G C_X y = 0) ∧
  (∀ y ∈ D \ I, 1 ≤ degIn G C_S y ∧
    degIn H C_X y + degIn H D y + degIn G C_S y + degIn G W y ≤ degIn G V y)

/-- Specification of `coloring_of_four_parts_fn` on `U = A_S ∪ A_X ∪ A_1 ∪ A_2`. -/
lemma coloring_of_four_parts_gen_fn_spec (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {U A_S A_X A_1 A_2 : Finset (Fin N)} {iS iX i1 i2 : Fin 4}
    (hSX : iS ≠ iX) (hS1 : iS ≠ i1) (hS2 : iS ≠ i2) (hX1 : iX ≠ i1) (hX2 : iX ≠ i2) (h12 : i1 ≠ i2)
    (hU : A_S ∪ A_X ∪ A_1 ∪ A_2 = U)
    (hDSX : Disjoint A_S A_X) (hDS1 : Disjoint A_S A_1) (hDS2 : Disjoint A_S A_2)
    (hDX1 : Disjoint A_X A_1) (hDX2 : Disjoint A_X A_2) (hD12 : Disjoint A_1 A_2)
    (hIS : IsIndep H A_S) (hIX : IsIndep H A_X) (hI1 : IsIndep H A_1) (hI2 : IsIndep H A_2) :
    let g := coloring_of_four_parts_fn A_S A_X A_1 A_2 iS iX i1 i2
    IsProperOn H U 4 g ∧
      colorClassOn U g iS = A_S ∧ colorClassOn U g iX = A_X ∧
      colorClassOn U g i1 = A_1 ∧ colorClassOn U g i2 = A_2 := by
  let g := coloring_of_four_parts_fn A_S A_X A_1 A_2 iS iX i1 i2
  have hS : colorClassOn U g iS = A_S := by
    ext x; simp only [colorClassOn, mem_filter, g, coloring_of_four_parts_fn, ← hU, mem_union]
    by_cases h1 : x ∈ A_S; · simp [h1]
    · by_cases h2 : x ∈ A_X; · simp [h1, h2, hSX.symm]
      · by_cases h3 : x ∈ A_1; · simp [h1, h2, h3, hS1.symm]
        · simp [h1, h2, h3, hS2.symm]
  have hX : colorClassOn U g iX = A_X := by
    ext x; simp only [colorClassOn, mem_filter, g, coloring_of_four_parts_fn, ← hU, mem_union]
    by_cases h1 : x ∈ A_S; · simp [h1, hSX, Finset.disjoint_left.mp hDSX h1]
    · by_cases h2 : x ∈ A_X; · simp [h1, h2]
      · by_cases h3 : x ∈ A_1; · simp [h1, h2, h3, hX1.symm]
        · simp [h1, h2, h3, hX2.symm]
  have h1 : colorClassOn U g i1 = A_1 := by
    ext x; simp only [colorClassOn, mem_filter, g, coloring_of_four_parts_fn, ← hU, mem_union]
    by_cases h1 : x ∈ A_S; · simp [h1, hS1, Finset.disjoint_left.mp hDS1 h1]
    · by_cases h2 : x ∈ A_X; · simp [h1, h2, hX1, Finset.disjoint_left.mp hDX1 h2]
      · by_cases h3 : x ∈ A_1; · simp [h1, h2, h3]
        · simp [h1, h2, h3, h12.symm]
  have h2 : colorClassOn U g i2 = A_2 := by
    ext x; simp only [colorClassOn, mem_filter, g, coloring_of_four_parts_fn, ← hU, mem_union]
    by_cases h1 : x ∈ A_S; · simp [h1, hS2, Finset.disjoint_left.mp hDS2 h1]
    · by_cases h2 : x ∈ A_X; · simp [h1, h2, hX2, Finset.disjoint_left.mp hDX2 h2]
      · by_cases h3 : x ∈ A_1; · simp [h1, h2, h3, h12, Finset.disjoint_left.mp hD12 h3]
        · simp [h1, h2, h3]
  have hprop : IsProperOn H U 4 g := proper_of_indep_classes' H U g fun col => by
    have hcov : col = iS ∨ col = iX ∨ col = i1 ∨ col = i2 := fin4_cover hSX hS1 hS2 hX1 hX2 h12 col
    rcases hcov with rfl | rfl | rfl | rfl
    · rw [hS]; exact hIS
    · rw [hX]; exact hIX
    · rw [h1]; exact hI1
    · rw [h2]; exact hI2
  exact ⟨hprop, hS, hX, h1, h2⟩

/-- Helper: color `C_S ∪ C_X ∪ D ∪ W` from 4 disjoint independent sets `(A_S, A_X, A_1, A_2)`
covering `U = C_S ∪ C_X ∪ D ∪ W`. -/
lemma coloring_of_four_parts_gen (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {U A_S A_X A_1 A_2 : Finset (Fin N)} {iS iX i1 i2 : Fin 4}
    (hSX : iS ≠ iX) (hS1 : iS ≠ i1) (hS2 : iS ≠ i2) (hX1 : iX ≠ i1) (hX2 : iX ≠ i2) (h12 : i1 ≠ i2)
    (hU : A_S ∪ A_X ∪ A_1 ∪ A_2 = U)
    (hDSX : Disjoint A_S A_X) (hDS1 : Disjoint A_S A_1) (hDS2 : Disjoint A_S A_2)
    (hDX1 : Disjoint A_X A_1) (hDX2 : Disjoint A_X A_2) (hD12 : Disjoint A_1 A_2)
    (hIS : IsIndep H A_S) (hIX : IsIndep H A_X) (hI1 : IsIndep H A_1) (hI2 : IsIndep H A_2) :
    ∃ g : Fin N → Fin 4, IsProperOn H U 4 g ∧
      colorClassOn U g iS = A_S ∧ colorClassOn U g iX = A_X ∧
      colorClassOn U g i1 = A_1 ∧ colorClassOn U g i2 = A_2 :=
  ⟨_, coloring_of_four_parts_gen_fn_spec H hSX hS1 hS2 hX1 hX2 h12 hU hDSX hDS1 hDS2 hDX1 hDX2 hD12 hIS hIX hI1 hI2⟩

/-- Computable outcome tag of `triCount4_fn`. -/
inductive TriOut4 (N : ℕ) where
  | eqCol (g : Fin N → Fin 4)
  | nearCol (g : Fin N → Fin 4)
  | fail

/-- Specification predicate for a specific `TriOut4 N` output. -/
def TriCount4ResultOf (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (V C_S C_X D W I : Finset (Fin N)) (s q pX : ℕ) (iS iX i1 i2 : Fin 4) : TriOut4 N → Prop
  | TriOut4.eqCol g =>
      let U := C_S ∪ C_X ∪ D ∪ W
      IsProperOn H U 4 g ∧ C_S ⊆ colorClassOn U g iS ∧
        (colorClassOn U g iS).card = s ∧ (colorClassOn U g iX).card = q ∧
        (colorClassOn U g i1).card = q ∧ (colorClassOn U g i2).card = q
  | TriOut4.nearCol g =>
      let U := C_S ∪ C_X ∪ D ∪ W
      IsProperOn H U 4 g ∧
        (∃ W_S : Finset (Fin N), W_S ⊆ W ∧ colorClassOn U g iS = C_S ∪ W_S) ∧
        (colorClassOn U g iS).card + 1 = s ∧ (colorClassOn U g iX).card = q ∧
        (colorClassOn U g i1).card = q + 1 ∧ (colorClassOn U g i2).card = q ∧
        (∃ m0 ∈ colorClassOn U g iX, degIn G (colorClassOn U g iS) m0 = 0) ∧
        (∃ cL ∈ C_X, degIn G V cL = 5 ∧ cL ∈ colorClassOn U g i1 ∪ colorClassOn U g i2 ∧
          ∀ x ∈ C_X, x ∈ colorClassOn U g i1 ∪ colorClassOn U g i2 → x = cL ∨ degIn G V x = 4) ∧
        (∀ x ∈ D, degIn G V x = 5 → x ∈ colorClassOn U g i1 ∪ colorClassOn U g i2) ∧
        (∀ w ∈ W, w ∉ colorClassOn U g i1 ∪ colorClassOn U g i2)
  | TriOut4.fail =>
      (pX = 0 ∧ 2 ≤ ((C_X.filter (fun c => degIn G C_S c = 0)).filter (fun c => degIn G D c = 5)).card ∧
        ∀ m ∈ C_X.filter (fun c => degIn G C_S c = 0), ∀ y ∈ D, ¬ (G.Adj y m ∧ degIn G C_X y = 1)) ∨
       (2 ≤ pX ∧ 2 * pX + 1 ≤ I.card)

/-- Computable Section 8.9 local triangle-count engine at four colors (`triCount4_fn`). -/
def triCount4_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (pX : ℕ) (iS iX i1 i2 : Fin 4) :
    (q : ℕ) → (H : SimpleGraph (Fin N)) → [DecidableRel H.Adj] →
    Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) →
    TriOut4 N
  | 0, _, _, _, _, _, _, _ => TriOut4.fail
  | q + 1, H, _, C_S, C_X, D, W, I =>
      let P := D \ I
      let Marks := C_X.filter (fun c => degIn G C_S c = 0)
      -- Rule 1A: payer `y ∈ P` misses `C_X`
      match (List.finRange N).find? (fun y => decide (y ∈ P ∧ degIn G C_X y = 0)) with
      | some y =>
          let P1 := colorClassOn (D.erase y) (balanceTwo H (D.erase y) (q + 1)) 0
          let P2 := (D.erase y) \ P1
          if pX = 0 then
            let m := ((List.finRange N).find? (fun x => decide (x ∈ Marks))).getD y
            TriOut4.eqCol (coloring_of_four_parts_fn (insert m C_S) (insert y (C_X.erase m)) P1 P2 iS iX i1 i2)
          else
            let WX := takeFinset (W \ nbrsIn G W y) (pX - 1)
            let WS := W \ WX
            TriOut4.eqCol (coloring_of_four_parts_fn (C_S ∪ WS) (insert y (C_X ∪ WX)) P1 P2 iS iX i1 i2)
      | none =>
      -- Rule 1B: payer `y ∈ P` is solo at a mark `m ∈ Marks`
      match (List.finRange N).find? (fun m => decide (m ∈ Marks ∧ ∃ y ∈ P, G.Adj y m ∧ degIn G C_X y = 1)) with
      | some m =>
          let y := ((List.finRange N).find? (fun y => decide (y ∈ P ∧ G.Adj y m ∧ degIn G C_X y = 1))).getD m
          let P1 := colorClassOn (D.erase y) (balanceTwo H (D.erase y) (q + 1)) 0
          let P2 := (D.erase y) \ P1
          let WX := takeFinset (W \ nbrsIn G W y) pX
          let WS := W \ WX
          TriOut4.eqCol (coloring_of_four_parts_fn (insert m (C_S ∪ WS)) (insert y (C_X.erase m ∪ WX)) P1 P2 iS iX i1 i2)
      | none =>
      -- Rule 2: solo `v ∈ P` at unmarked large center `c ∈ C_X \ Marks` (`deg_V(c) = 5`)
      match (List.finRange N).find? (fun c => decide (c ∈ C_X \ Marks ∧ degIn G V c = 5 ∧ ∃ v ∈ P, G.Adj v c ∧ degIn G C_X v = 1)) with
      | some c =>
          let v := ((List.finRange N).find? (fun v => decide (v ∈ P ∧ G.Adj v c ∧ degIn G C_X v = 1))).getD c
          let P1 := colorClassOn (D.erase v) (balanceTwo H (D.erase v) (q + 1)) 0
          let P2 := (D.erase v) \ P1
          let WX_n := takeFinset (W \ nbrsIn G W v) pX
          let WS_n := W \ WX_n
          if ∀ x ∈ P1, ¬ H.Adj c x then
            TriOut4.nearCol (coloring_of_four_parts_fn (C_S ∪ WS_n) (insert v (C_X.erase c ∪ WX_n)) (insert c P1) P2 iS iX i1 i2)
          else if ∀ x ∈ P2, ¬ H.Adj c x then
            TriOut4.nearCol (coloring_of_four_parts_fn (C_S ∪ WS_n) (insert v (C_X.erase c ∪ WX_n)) (insert c P2) P1 iS iX i1 i2)
          else
            let (Qa, Qb) := if (nbrsIn H P1 c).card = 1 then (P1, P2) else (P2, P1)
            let y := ((List.finRange N).find? (fun z => decide (z ∈ nbrsIn H Qa c))).getD v
            if ∀ z ∈ Qb, ¬ H.Adj y z then
              TriOut4.nearCol (coloring_of_four_parts_fn (C_S ∪ WS_n) (insert v (C_X.erase c ∪ WX_n)) (insert y Qb) (insert c (Qa.erase y)) iS iX i1 i2)
            else if pX = 0 then
              let m := ((List.finRange N).find? (fun x => decide (x ∈ Marks))).getD c
              TriOut4.eqCol (coloring_of_four_parts_fn (insert m C_S) (insert y (insert v ((C_X.erase c).erase m))) (insert c (Qa.erase y)) Qb iS iX i1 i2)
            else
              let WX := takeFinset (W \ nbrsIn G W v) (pX - 1)
              let WS := W \ WX
              TriOut4.eqCol (coloring_of_four_parts_fn (C_S ∪ WS) (insert y (insert v (C_X.erase c ∪ WX))) (insert c (Qa.erase y)) Qb iS iX i1 i2)
      | none =>
      -- Rule 3: nonlarge unmarked center `c` (`deg_P(c) = 3`) with `≥ 2` solos
      match (List.finRange N).find? (fun c => decide (c ∈ C_X \ Marks ∧ degIn G V c ≤ 4 ∧ degIn G P c = 3 ∧
          2 ≤ (P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)).card)) with
      | some c =>
          let Solos := P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)
          if ∀ a ∈ Solos, ∀ b ∈ Solos, ¬ H.Adj a b then
            let v := ((List.finRange N).find? (fun v => decide (v ∈ Solos ∧ ∃ w ∈ Solos, v ≠ w ∧
              (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).isSome))).getD c
            let w := ((List.finRange N).find? (fun w => decide (w ∈ Solos ∧ v ≠ w ∧
              (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).isSome))).getD c
            let U_D := insert c ((D.erase v).erase w)
            let P1 := (orientTwoColor H U_D (q + 1)).getD ∅
            let P2 := U_D \ P1
            if pX = 0 then
              let m := ((List.finRange N).find? (fun x => decide (x ∈ Marks))).getD c
              TriOut4.eqCol (coloring_of_four_parts_fn (insert m C_S) (insert v (insert w ((C_X.erase c).erase m))) P1 P2 iS iX i1 i2)
            else
              let WX := takeFinset (W \ (nbrsIn G W v ∪ nbrsIn G W w)) (pX - 1)
              let WS := W \ WX
              TriOut4.eqCol (coloring_of_four_parts_fn (C_S ∪ WS) (insert v (insert w (C_X.erase c ∪ WX))) P1 P2 iS iX i1 i2)
          else
            let v := ((List.finRange N).find? (fun v => decide (v ∈ Solos ∧ ∃ w ∈ Solos, H.Adj v w))).getD c
            let w := ((List.finRange N).find? (fun w => decide (w ∈ Solos ∧ H.Adj v w))).getD c
            let C_X' := C_X.erase c
            let D' := (D.erase v).erase w
            let U' := C_S ∪ C_X' ∪ D' ∪ W
            let subRes :=
              match (List.finRange N).find? (fun x => decide (x ∈ nbrsIn H D' v)),
                    (List.finRange N).find? (fun x => decide (x ∈ nbrsIn H D' w)) with
              | some pv, some pw => triCount4_fn G V pX iS iX i1 i2 q (addEdge H pv pw) C_S C_X' D' W I
              | _, _ => triCount4_fn G V pX iS iX i1 i2 q H C_S C_X' D' W I
            match subRes with
            | TriOut4.eqCol g' => TriOut4.eqCol (liftTriangle_fn H U' c v w ![iX, i1, i2] g')
            | TriOut4.nearCol g' => TriOut4.nearCol (liftTriangle_fn H U' c v w ![iX, i1, i2] g')
            | TriOut4.fail => TriOut4.fail
      | none => TriOut4.fail

set_option maxHeartbeats 5000000 in
theorem triCount4_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s pS pX : ℕ} {iS iX i1 i2 : Fin 4}
    (_hs : 1 ≤ s) (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSX : iS ≠ iX) (hS1 : iS ≠ i1) (hS2 : iS ≠ i2) (hX1 : iX ≠ i1) (hX2 : iX ≠ i2) (h12 : i1 ≠ i2) :
    ∀ (q : ℕ) (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
      (C_S C_X D W I : Finset (Fin N)),
      TriState4 G H V C_S C_X D W I s q pS pX →
      TriCount4ResultOf G H V C_S C_X D W I s q pX iS iX i1 i2
        (triCount4_fn G V pX iS iX i1 i2 q H C_S C_X D W I) := by
  intro q
  induction q with
  | zero =>
    intro H _ C_S C_X D W I hSt
    obtain ⟨hCSv, hCXv, hDv, hWv, hID, hDSX, hDSD, hDSW, hDXD, hDXW, hDDW,
      hCSc, hCXc, hDc, hWc, hMode, hCSi, hCXi, hWi, hWspec, hMono, hOut, hBip, hD2, hIspec, hPspec⟩ := hSt
    rcases hMode with ⟨_, _, _, _, ⟨m, hm⟩⟩ | ⟨hpX2, _, _⟩
    · have := card_pos.mpr ⟨m, (mem_filter.mp hm).1⟩; omega
    · omega
  | succ q ih =>
    intro H _ C_S C_X D W I hSt
    classical
    obtain ⟨hCSv, hCXv, hDv, hWv, hID, hDSX, hDSD, hDSW, hDXD, hDXW, hDDW,
      hCSc, hCXc, hDc, hWc, hMode, hCSi, hCXi, hWi, hWspec, hMono, hOut, hBip, hD2, hIspec, hPspec⟩ := hSt
    set U := C_S ∪ C_X ∪ D ∪ W
    set P := D \ I
    set Marks := C_X.filter (fun c => degIn G C_S c = 0)
    have hH_CS : ∀ x ∈ C_S, ∀ y, H.Adj x y ↔ G.Adj x y := fun x hx =>
      hOut x (mem_union_left _ (mem_union_left _ (mem_union_left _ hx)))
    have hH_CX : ∀ x ∈ C_X, ∀ y, H.Adj x y ↔ G.Adj x y := fun x hx =>
      hOut x (mem_union_left _ (mem_union_left _ (mem_union_right _ hx)))
    have hH_W : ∀ x ∈ W, ∀ y, H.Adj x y ↔ G.Adj x y := fun x hx =>
      hOut x (mem_union_left _ (mem_union_right _ hx))
    have hWbound : ∀ y ∈ P, ∀ w ∈ W, G.Adj y w → degIn H C_X y + degIn H D y + degIn G W y ≤ 2 := fun y hy w hw hyw => by
      have ho := hOre y (hDv (mem_sdiff.mp hy).1) w (hWv hw) hyw
      have hw5 := (hWspec w hw).1
      have ⟨h1, h2⟩ := hPspec y hy; omega
    have hCSiH : IsIndep H C_S := fun a ha b hb h => hCSi a ha b hb ((hH_CS a ha b).mp h)
    have hCXiH : IsIndep H C_X := fun a ha b hb h => hCXi a ha b hb ((hH_CX a ha b).mp h)
    have hWiH : IsIndep H W := fun a ha b hb h => hWi a ha b hb ((hH_W a ha b).mp h)
    have hBalFn : ∀ D' : Finset (Fin N), D' ⊆ D → D'.card = 2 * (q + 1) →
        let P1 := colorClassOn D' (balanceTwo H D' (q + 1)) 0
        P1 ⊆ D' ∧ P1.card = q + 1 ∧ IsIndep H P1 ∧ IsIndep H (D' \ P1) := fun D' hsub hc => by
      have hbip' : IsBipartiteOn H D' := isBipartiteOn_subset H hsub hBip
      have hdeg' : ∀ x ∈ D', degIn H D' x ≤ 2 := fun x hx => (degIn_mono H hsub x).trans (hD2 x (hsub hx))
      have heq := balanceTwo_spec H hc hbip' hdeg'
      have h0c := equalOn_class_card (by decide) hc heq 0
      refine ⟨filter_subset _ _, h0c,
        fun a ha b hb hab => heq.1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm),
        fun a ha b hb hab => ?_⟩
      have hfa : balanceTwo H D' (q + 1) a = 1 :=
        (fin2_cases (balanceTwo H D' (q + 1) a)).resolve_left fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
      have hfb : balanceTwo H D' (q + 1) b = 1 :=
        (fin2_cases (balanceTwo H D' (q + 1) b)).resolve_left fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)
      exact heq.1 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab (hfa.trans hfb.symm)
    have hPickMark : ∀ (dflt : Fin N), Marks.Nonempty →
        ((List.finRange N).find? (fun x => decide (x ∈ Marks))).getD dflt ∈ Marks := fun dflt ⟨m0, hm0⟩ => by
      cases hmf : (List.finRange N).find? (fun x => decide (x ∈ Marks)) with
      | none =>
          have hb := List.find?_eq_none.mp hmf m0 (List.mem_finRange m0); simp [hm0] at hb
      | some m1 =>
          have hs := List.find?_some hmf; simpa using hs
    have hIndepUnion : ∀ {A B : Finset (Fin N)}, IsIndep H A → IsIndep H B →
        (∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) → IsIndep H (A ∪ B) := fun hA hB hAB x hx y hy hxy => by
      rcases mem_union.mp hx with hxA | hxB <;> rcases mem_union.mp hy with hyA | hyB
      · exact hA x hxA y hyA hxy
      · exact hAB x hxA y hyB hxy
      · exact hAB y hyA x hxB hxy.symm
      · exact hB x hxB y hyB hxy
    dsimp only [triCount4_fn]
    -- ==================== RULE 1A: PAYER `y ∈ P` MISSES `C_X`! ====================
    cases hRule1Af : (List.finRange N).find? (fun y => decide (y ∈ P ∧ degIn G C_X y = 0)) with
    | some y =>
      dsimp only
      have hySpec : y ∈ P ∧ degIn G C_X y = 0 := by have := List.find?_some hRule1Af; simpa using this
      obtain ⟨hyP, hyMiss⟩ := hySpec
      have hyD : y ∈ D := (mem_sdiff.mp hyP).1
      have hD'c : (D.erase y).card = 2 * (q + 1) := by rw [card_erase_of_mem hyD, hDc]; omega
      set P1 := colorClassOn (D.erase y) (balanceTwo H (D.erase y) (q + 1)) 0
      obtain ⟨hP1sub, hP1c, hP1i, hP2i⟩ := hBalFn (D.erase y) (erase_subset _ _) hD'c
      set P2 := (D.erase y) \ P1
      have hP2c : P2.card = q + 1 := by rw [card_sdiff_of_subset hP1sub, hD'c, hP1c]; omega
      rcases hMode with ⟨hpX0, hpS1, hW0, _, hMne⟩ | ⟨hpX2, hpS2, _⟩
      · rw [ite_eq_left hpX0]
        dsimp only [TriCount4ResultOf]
        set m := ((List.finRange N).find? (fun x => decide (x ∈ Marks))).getD y
        have hm : m ∈ Marks := hPickMark y hMne
        have hmCX : m ∈ C_X := (mem_filter.mp hm).1
        have hmMissS : degIn G C_S m = 0 := (mem_filter.mp hm).2
        set A_S := insert m C_S
        set A_X := insert y (C_X.erase m)
        have hASi : IsIndep H A_S := fun a ha b hb hab => by
          rcases mem_insert.mp ha with ham | ha' <;> rcases mem_insert.mp hb with hbm | hb'
          · rw [ham, hbm] at hab; exact H.loopless.irrefl _ hab
          · rw [ham] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', (hH_CX m hmCX b).mp hab⟩⟩; unfold degIn at hmMissS; omega
          · rw [hbm] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', (hH_CX m hmCX a).mp hab.symm⟩⟩; unfold degIn at hmMissS; omega
          · exact hCSiH a ha' b hb' hab
        have hAXi : IsIndep H A_X := fun a ha b hb hab => by
          rcases mem_insert.mp ha with hay | ha' <;> rcases mem_insert.mp hb with hby | hb'
          · rw [hay, hby] at hab; exact H.loopless.irrefl _ hab
          · rw [hay] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hb', ((hH_CX b (mem_of_mem_erase hb') y).mp hab.symm).symm⟩⟩; unfold degIn at hyMiss; omega
          · rw [hby] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ha', ((hH_CX a (mem_of_mem_erase ha') y).mp hab).symm⟩⟩; unfold degIn at hyMiss; omega
          · exact hCXiH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
        have hUeq : A_S ∪ A_X ∪ P1 ∪ P2 = U := by
          have hP12 : P1 ∪ P2 = D.erase y := union_sdiff_of_subset hP1sub
          rw [union_assoc (A_S ∪ A_X), hP12]
          ext x; simp only [A_S, A_X, U, hW0, union_empty, mem_union, mem_insert, mem_erase]
          by_cases hxm : x = m
          · subst x; simp [hmCX]
          · by_cases hxy : x = y
            · subst x; simp [hyD]
            · simp [hxm, hxy]
        have hDSX' : Disjoint A_S A_X := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with h1e | h1' <;> rcases mem_insert.mp h2 with h2e | h2'
          · rw [h1e] at h2e; exact Finset.disjoint_left.mp hDXD hmCX (h2e ▸ hyD)
          · exact (mem_erase.mp h2').1 h1e
          · exact Finset.disjoint_left.mp hDSD h1' (h2e ▸ hyD)
          · exact Finset.disjoint_left.mp hDSX h1' (mem_of_mem_erase h2')
        have hDS1' : Disjoint A_S P1 := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1'
          · exact Finset.disjoint_left.mp hDXD hmCX (mem_of_mem_erase (hP1sub h2))
          · exact Finset.disjoint_left.mp hDSD h1' (mem_of_mem_erase (hP1sub h2))
        have hDS2' : Disjoint A_S P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1'
          · exact Finset.disjoint_left.mp hDXD hmCX (mem_of_mem_erase (mem_sdiff.mp h2).1)
          · exact Finset.disjoint_left.mp hDSD h1' (mem_of_mem_erase (mem_sdiff.mp h2).1)
        have hDX1' : Disjoint A_X P1 := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1'
          · exact (mem_erase.mp (hP1sub h2)).1 rfl
          · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h1') (mem_of_mem_erase (hP1sub h2))
        have hDX2' : Disjoint A_X P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1'
          · exact (mem_erase.mp (mem_sdiff.mp h2).1).1 rfl
          · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h1') (mem_of_mem_erase (mem_sdiff.mp h2).1)
        have ⟨hgP, hgS, hgX, hg1, hg2⟩ := coloring_of_four_parts_gen_fn_spec H hSX hS1 hS2 hX1 hX2 h12
          hUeq hDSX' hDS1' hDS2' hDX1' hDX2' disjoint_sdiff_self_right hASi hAXi hP1i hP2i
        refine ⟨hgP, by rw [hgS]; exact subset_insert m C_S, ?_, ?_, by rw [hg1, hP1c], by rw [hg2, hP2c]⟩
        · rw [hgS, card_insert_of_notMem (Finset.disjoint_right.mp hDSX hmCX)]; omega
        · rw [hgX, card_insert_of_notMem (fun h => Finset.disjoint_left.mp hDXD (mem_of_mem_erase h) hyD),
            card_erase_of_mem hmCX]; have := card_pos.mpr ⟨m, hmCX⟩; omega
      · rw [ite_eq_right (by omega : pX ≠ 0)]
        dsimp only [TriCount4ResultOf]
        have hWyLe2 : degIn G W y ≤ 2 := by
          by_cases hpos : 0 < degIn G W y
          · obtain ⟨w0, hw0⟩ := card_pos.mp hpos
            have := hWbound y hyP w0 ((mem_nbrsIn G).mp hw0).1 ((mem_nbrsIn G).mp hw0).2; omega
          · omega
        have hAvail : pX - 1 ≤ (W \ nbrsIn G W y).card := by
          have hsub : nbrsIn G W y ⊆ W := filter_subset _ _
          rw [card_sdiff_of_subset hsub]; unfold degIn at hWyLe2; omega
        set WX := takeFinset (W \ nbrsIn G W y) (pX - 1)
        have hWXsub : WX ⊆ W \ nbrsIn G W y := takeFinset_subset _ _
        have hWXc : WX.card = pX - 1 := takeFinset_card hAvail
        have hWXW : WX ⊆ W := Subset.trans hWXsub sdiff_subset
        set WS := W \ WX
        have hWSc : WS.card = pS := by rw [card_sdiff_of_subset hWXW, hWXc]; omega
        set A_S := C_S ∪ WS
        set A_X := insert y (C_X ∪ WX)
        have hASi : IsIndep H A_S := hIndepUnion hCSiH (fun a ha b hb => hWiH a (sdiff_subset ha) b (sdiff_subset hb))
          fun a ha b hb h => (hWspec b (sdiff_subset hb)).2.1 a ha ((hH_CS a ha b).mp h).symm
        have hCXWi : IsIndep H (C_X ∪ WX) := hIndepUnion hCXiH (fun a ha b hb => hWiH a (hWXW ha) b (hWXW hb))
          fun a ha b hb h => (hWspec b (hWXW hb)).2.2 a ha ((hH_CX a ha b).mp h).symm
        have hAXi : IsIndep H A_X := fun a ha b hb hab => by
          rcases mem_insert.mp ha with hay | ha' <;> rcases mem_insert.mp hb with hby | hb'
          · rw [hay, hby] at hab; exact H.loopless.irrefl _ hab
          · rw [hay] at hab
            rcases mem_union.mp hb' with h1 | h2
            · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨h1, ((hH_CX b h1 y).mp hab.symm).symm⟩⟩; unfold degIn at hyMiss; omega
            · exact (mem_sdiff.mp (hWXsub h2)).2 ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W b (hWXW h2) y).mp hab.symm).symm⟩)
          · rw [hby] at hab
            rcases mem_union.mp ha' with h1 | h2
            · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨h1, ((hH_CX a h1 y).mp hab).symm⟩⟩; unfold degIn at hyMiss; omega
            · exact (mem_sdiff.mp (hWXsub h2)).2 ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W a (hWXW h2) y).mp hab).symm⟩)
          · exact hCXWi a ha' b hb' hab
        have hUeq : A_S ∪ A_X ∪ P1 ∪ P2 = U := by
          have hP12 : P1 ∪ P2 = D.erase y := union_sdiff_of_subset hP1sub
          have hW12 : WS ∪ WX = W := sdiff_union_of_subset hWXW
          rw [union_assoc (A_S ∪ A_X), hP12]
          ext x; simp only [A_S, A_X, U, mem_union, mem_insert, mem_erase, ← hW12]
          by_cases hxy : x = y
          · subst x; simp [hyD]
          · simp only [hxy, false_or, true_and, ne_eq, not_false_eq_true]; tauto
        have hDSX' : Disjoint A_S A_X := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact Finset.disjoint_left.mp hDSD h1a hyD
          · rcases mem_union.mp h2' with h2a | h2b
            · exact Finset.disjoint_left.mp hDSX h1a h2a
            · exact Finset.disjoint_left.mp hDSW h1a (hWXW h2b)
          · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hyD
          · rcases mem_union.mp h2' with h2a | h2b
            · exact Finset.disjoint_right.mp hDXW (sdiff_subset h1b) h2a
            · exact (mem_sdiff.mp h1b).2 h2b
        have hDS1' : Disjoint A_S P1 := Finset.disjoint_left.mpr fun x h1 h2 => by
          have hxD := mem_of_mem_erase (hP1sub h2)
          rcases mem_union.mp h1 with h1a | h1b
          · exact Finset.disjoint_left.mp hDSD h1a hxD
          · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hxD
        have hDS2' : Disjoint A_S P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
          have hxD := mem_of_mem_erase (mem_sdiff.mp h2).1
          rcases mem_union.mp h1 with h1a | h1b
          · exact Finset.disjoint_left.mp hDSD h1a hxD
          · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hxD
        have hDX1' : Disjoint A_X P1 := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1'
          · exact (mem_erase.mp (hP1sub h2)).1 rfl
          · have hxD := mem_of_mem_erase (hP1sub h2)
            rcases mem_union.mp h1' with h1a | h1b
            · exact Finset.disjoint_left.mp hDXD h1a hxD
            · exact Finset.disjoint_right.mp hDDW (hWXW h1b) hxD
        have hDX2' : Disjoint A_X P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1'
          · exact (mem_erase.mp (mem_sdiff.mp h2).1).1 rfl
          · have hxD := mem_of_mem_erase (mem_sdiff.mp h2).1
            rcases mem_union.mp h1' with h1a | h1b
            · exact Finset.disjoint_left.mp hDXD h1a hxD
            · exact Finset.disjoint_right.mp hDDW (hWXW h1b) hxD
        have ⟨hgP, hgS, hgX, hg1, hg2⟩ := coloring_of_four_parts_gen_fn_spec H hSX hS1 hS2 hX1 hX2 h12
          hUeq hDSX' hDS1' hDS2' hDX1' hDX2' disjoint_sdiff_self_right hASi hAXi hP1i hP2i
        refine ⟨hgP, by rw [hgS]; exact subset_union_left, ?_, ?_, by rw [hg1, hP1c], by rw [hg2, hP2c]⟩
        · rw [hgS, card_union_of_disjoint (Disjoint.mono_right sdiff_subset hDSW), hWSc]; omega
        · rw [hgX, card_insert_of_notMem (fun h => by rcases mem_union.mp h with h1 | h2; exact Finset.disjoint_left.mp hDXD h1 hyD; exact Finset.disjoint_left.mp hDDW hyD (hWXW h2)),
            card_union_of_disjoint (Disjoint.mono_right hWXW hDXW), hWXc]; omega
    | none =>
    dsimp only
    have hHitC : ∀ y ∈ P, 1 ≤ degIn G C_X y := fun y hy => by
      have hb := List.find?_eq_none.mp hRule1Af y (List.mem_finRange y)
      simp only [decide_eq_true_eq, not_and] at hb
      have := hb hy; omega
    -- ==================== RULE 1B: PAYER `y ∈ P` IS SOLO AT A MARK `m ∈ Marks`! ====================
    cases hRule1Bf : (List.finRange N).find? (fun m => decide (m ∈ Marks ∧ ∃ y ∈ P, G.Adj y m ∧ degIn G C_X y = 1)) with
    | some m =>
      dsimp only [TriCount4ResultOf]
      have hmSpec : m ∈ Marks ∧ ∃ y ∈ P, G.Adj y m ∧ degIn G C_X y = 1 := by
        have := List.find?_some hRule1Bf; simpa using this
      obtain ⟨hm, y0, hy0P, hy0m, hy01⟩ := hmSpec
      set y := ((List.finRange N).find? (fun y => decide (y ∈ P ∧ G.Adj y m ∧ degIn G C_X y = 1))).getD m
      have hySpec : y ∈ P ∧ G.Adj y m ∧ degIn G C_X y = 1 := by
        cases hyf : (List.finRange N).find? (fun y => decide (y ∈ P ∧ G.Adj y m ∧ degIn G C_X y = 1)) with
        | none => have hb := List.find?_eq_none.mp hyf y0 (List.mem_finRange y0); simp [hy0P, hy0m, hy01] at hb
        | some y1 =>
            have hyEq : y = y1 := by dsimp only [y]; rw [hyf]; rfl
            rw [hyEq]; have hs := List.find?_some hyf; simpa using hs
      obtain ⟨hyP, hym, hy1⟩ := hySpec
      have hmCX : m ∈ C_X := (mem_filter.mp hm).1
      have hmMissS : degIn G C_S m = 0 := (mem_filter.mp hm).2
      have hyD : y ∈ D := (mem_sdiff.mp hyP).1
      have hD'c : (D.erase y).card = 2 * (q + 1) := by rw [card_erase_of_mem hyD, hDc]; omega
      set P1 := colorClassOn (D.erase y) (balanceTwo H (D.erase y) (q + 1)) 0
      obtain ⟨hP1sub, hP1c, hP1i, hP2i⟩ := hBalFn (D.erase y) (erase_subset _ _) hD'c
      set P2 := (D.erase y) \ P1
      have hP2c : P2.card = q + 1 := by rw [card_sdiff_of_subset hP1sub, hD'c, hP1c]; omega
      have hyNoCXer : ∀ z ∈ C_X.erase m, ¬ H.Adj y z := fun z hz hyz => by
        have hGyz : G.Adj y z := ((hH_CX z (mem_of_mem_erase hz) y).mp hyz.symm).symm
        have hmN : m ∈ nbrsIn G C_X y := (mem_nbrsIn G).mpr ⟨hmCX, hym⟩
        have hzN : z ∈ nbrsIn G C_X y := (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, hGyz⟩
        exact (mem_erase.mp hz).1 (card_le_one.mp (by unfold degIn at hy1; omega) z hzN m hmN)
      have hWyLe1 : degIn G W y ≤ 1 := by
        by_cases hpos : 0 < degIn G W y
        · obtain ⟨w0, hw0⟩ := card_pos.mp hpos
          have h2 := hWbound y hyP w0 ((mem_nbrsIn G).mp hw0).1 ((mem_nbrsIn G).mp hw0).2
          have hCX1 : 1 ≤ degIn H C_X y := card_pos.mpr ⟨m, (mem_nbrsIn H).mpr ⟨hmCX, hMono _ _ hym⟩⟩
          omega
        · omega
      have hAvail : pX ≤ (W \ nbrsIn G W y).card := by
        rcases hMode with ⟨hpX0, _, _, _, _⟩ | ⟨_, hpS2, _⟩
        · omega
        · have hsub : nbrsIn G W y ⊆ W := filter_subset _ _
          rw [card_sdiff_of_subset hsub]; unfold degIn at hWyLe1; omega
      set WX := takeFinset (W \ nbrsIn G W y) pX
      have hWXsub : WX ⊆ W \ nbrsIn G W y := takeFinset_subset _ _
      have hWXc : WX.card = pX := takeFinset_card hAvail
      have hWXW : WX ⊆ W := Subset.trans hWXsub sdiff_subset
      set WS := W \ WX
      have hWSc : WS.card + 1 = pS := by rw [card_sdiff_of_subset hWXW, hWXc]; omega
      set A_S := insert m (C_S ∪ WS)
      set A_X := insert y (C_X.erase m ∪ WX)
      have hCSWi : IsIndep H (C_S ∪ WS) := hIndepUnion hCSiH (fun a ha b hb => hWiH a (sdiff_subset ha) b (sdiff_subset hb))
        fun a ha b hb h => (hWspec b (sdiff_subset hb)).2.1 a ha ((hH_CS a ha b).mp h).symm
      have hASi : IsIndep H A_S := fun a ha b hb hab => by
        rcases mem_insert.mp ha with ham | ha' <;> rcases mem_insert.mp hb with hbm | hb'
        · rw [ham, hbm] at hab; exact H.loopless.irrefl _ hab
        · rw [ham] at hab
          rcases mem_union.mp hb' with h1 | h2
          · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨h1, (hH_CX m hmCX b).mp hab⟩⟩; unfold degIn at hmMissS; omega
          · exact (hWspec b (sdiff_subset h2)).2.2 m hmCX ((hH_W b (sdiff_subset h2) m).mp hab.symm)
        · rw [hbm] at hab
          rcases mem_union.mp ha' with h1 | h2
          · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨h1, (hH_CX m hmCX a).mp hab.symm⟩⟩; unfold degIn at hmMissS; omega
          · exact (hWspec a (sdiff_subset h2)).2.2 m hmCX ((hH_W a (sdiff_subset h2) m).mp hab)
        · exact hCSWi a ha' b hb' hab
      have hCXWi : IsIndep H (C_X.erase m ∪ WX) := hIndepUnion (fun a ha b hb => hCXiH a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
        (fun a ha b hb => hWiH a (hWXW ha) b (hWXW hb))
        fun a ha b hb h => (hWspec b (hWXW hb)).2.2 a (mem_of_mem_erase ha) ((hH_CX a (mem_of_mem_erase ha) b).mp h).symm
      have hAXi : IsIndep H A_X := fun a ha b hb hab => by
        rcases mem_insert.mp ha with hay | ha' <;> rcases mem_insert.mp hb with hby | hb'
        · rw [hay, hby] at hab; exact H.loopless.irrefl _ hab
        · rw [hay] at hab
          rcases mem_union.mp hb' with h1 | h2
          · exact hyNoCXer b h1 hab
          · exact (mem_sdiff.mp (hWXsub h2)).2 ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W b (hWXW h2) y).mp hab.symm).symm⟩)
        · rw [hby] at hab
          rcases mem_union.mp ha' with h1 | h2
          · exact hyNoCXer a h1 hab.symm
          · exact (mem_sdiff.mp (hWXsub h2)).2 ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W a (hWXW h2) y).mp hab).symm⟩)
        · exact hCXWi a ha' b hb' hab
      have hUeq : A_S ∪ A_X ∪ P1 ∪ P2 = U := by
        have hP12 : P1 ∪ P2 = D.erase y := union_sdiff_of_subset hP1sub
        have hW12 : WS ∪ WX = W := sdiff_union_of_subset hWXW
        rw [union_assoc (A_S ∪ A_X), hP12]
        ext x; simp only [A_S, A_X, U, mem_union, mem_insert, mem_erase, ← hW12]
        by_cases hxm : x = m; · subst x; simp [hmCX]
        · by_cases hxy : x = y; · subst x; simp [hyD]
          · simp [hxm, hxy]; tauto
      have hDSX' : Disjoint A_S A_X := Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with h1e | h1' <;> rcases mem_insert.mp h2 with h2e | h2'
        · rw [h1e] at h2e; exact Finset.disjoint_left.mp hDXD hmCX (h2e ▸ hyD)
        · rcases mem_union.mp h2' with h2a | h2b
          · exact (mem_erase.mp h2a).1 h1e
          · exact Finset.disjoint_left.mp hDXW hmCX (h1e ▸ hWXW h2b)
        · rcases mem_union.mp h1' with h1a | h1b
          · exact Finset.disjoint_left.mp hDSD h1a (h2e ▸ hyD)
          · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) (h2e ▸ hyD)
        · rcases mem_union.mp h1' with h1a | h1b <;> rcases mem_union.mp h2' with h2a | h2b
          · exact Finset.disjoint_left.mp hDSX h1a (mem_of_mem_erase h2a)
          · exact Finset.disjoint_left.mp hDSW h1a (hWXW h2b)
          · exact Finset.disjoint_right.mp hDXW (sdiff_subset h1b) (mem_of_mem_erase h2a)
          · exact (mem_sdiff.mp h1b).2 h2b
      have hDS1' : Disjoint A_S P1 := Finset.disjoint_left.mpr fun x h1 h2 => by
        have hxD := mem_of_mem_erase (hP1sub h2)
        rcases mem_insert.mp h1 with rfl | h1'
        · exact Finset.disjoint_left.mp hDXD hmCX hxD
        · rcases mem_union.mp h1' with h1a | h1b
          · exact Finset.disjoint_left.mp hDSD h1a hxD
          · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hxD
      have hDS2' : Disjoint A_S P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
        have hxD := mem_of_mem_erase (mem_sdiff.mp h2).1
        rcases mem_insert.mp h1 with rfl | h1'
        · exact Finset.disjoint_left.mp hDXD hmCX hxD
        · rcases mem_union.mp h1' with h1a | h1b
          · exact Finset.disjoint_left.mp hDSD h1a hxD
          · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hxD
      have hDX1' : Disjoint A_X P1 := Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | h1'
        · exact (mem_erase.mp (hP1sub h2)).1 rfl
        · have hxD := mem_of_mem_erase (hP1sub h2)
          rcases mem_union.mp h1' with h1a | h1b
          · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h1a) hxD
          · exact Finset.disjoint_right.mp hDDW (hWXW h1b) hxD
      have hDX2' : Disjoint A_X P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | h1'
        · exact (mem_erase.mp (mem_sdiff.mp h2).1).1 rfl
        · have hxD := mem_of_mem_erase (mem_sdiff.mp h2).1
          rcases mem_union.mp h1' with h1a | h1b
          · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h1a) hxD
          · exact Finset.disjoint_right.mp hDDW (hWXW h1b) hxD
      have ⟨hgP, hgS, hgX, hg1, hg2⟩ := coloring_of_four_parts_gen_fn_spec H hSX hS1 hS2 hX1 hX2 h12
        hUeq hDSX' hDS1' hDS2' hDX1' hDX2' disjoint_sdiff_self_right hASi hAXi hP1i hP2i
      refine ⟨hgP, by rw [hgS]; exact Subset.trans subset_union_left (subset_insert m _), ?_, ?_, by rw [hg1, hP1c], by rw [hg2, hP2c]⟩
      · rw [hgS, card_insert_of_notMem (fun h => by rcases mem_union.mp h with h1 | h2; exact Finset.disjoint_right.mp hDSX hmCX h1; exact Finset.disjoint_left.mp hDXW hmCX (sdiff_subset h2)),
          card_union_of_disjoint (Disjoint.mono_right sdiff_subset hDSW)]
        have hWSc' : (W \ WX).card + 1 = pS := hWSc; omega
      · rw [hgX, card_insert_of_notMem (fun h => by rcases mem_union.mp h with h1 | h2; exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h1) hyD; exact Finset.disjoint_left.mp hDDW hyD (hWXW h2)),
          card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hWXW hDXW), card_erase_of_mem hmCX, hWXc]
        have := card_pos.mpr ⟨m, hmCX⟩; omega
    | none =>
    dsimp only
    have hMarkSolo : ∀ m ∈ Marks, ∀ y ∈ P, G.Adj y m → degIn G C_X y ≠ 1 := fun m hm y hy hym hy1 => by
      have hb := List.find?_eq_none.mp hRule1Bf m (List.mem_finRange m)
      simp only [decide_eq_true_eq, not_and] at hb
      exact hb hm ⟨y, hy, hym, hy1⟩
    -- ==================== RULE 2: SOLO AT AN UNMARKED LARGE CENTER `c ∈ C_X \ Marks` (`deg_V(c) = 5`)! ====================
    cases hRule2f : (List.finRange N).find? (fun c => decide (c ∈ C_X \ Marks ∧ degIn G V c = 5 ∧ ∃ v ∈ P, G.Adj v c ∧ degIn G C_X v = 1)) with
    | some c =>
      dsimp only
      have hcSpec : c ∈ C_X \ Marks ∧ degIn G V c = 5 ∧ ∃ v ∈ P, G.Adj v c ∧ degIn G C_X v = 1 := by
        have := List.find?_some hRule2f; simpa using this
      obtain ⟨hcU, hc5, v0, hv0P, hv0c, hv01⟩ := hcSpec
      set v := ((List.finRange N).find? (fun v => decide (v ∈ P ∧ G.Adj v c ∧ degIn G C_X v = 1))).getD c
      have hvSpec : v ∈ P ∧ G.Adj v c ∧ degIn G C_X v = 1 := by
        cases hvf : (List.finRange N).find? (fun v => decide (v ∈ P ∧ G.Adj v c ∧ degIn G C_X v = 1)) with
        | none => have hb := List.find?_eq_none.mp hvf v0 (List.mem_finRange v0); simp [hv0P, hv0c, hv01] at hb
        | some v1 =>
            have hvEq : v = v1 := by dsimp only [v]; rw [hvf]; rfl
            rw [hvEq]; have hs := List.find?_some hvf; simpa using hs
      obtain ⟨hvP, hvc, hv1⟩ := hvSpec
      have hcCX : c ∈ C_X := (mem_sdiff.mp hcU).1
      have hcHitS : 1 ≤ degIn G C_S c := by
        have h := (mem_sdiff.mp hcU).2; simp only [Marks, mem_filter, hcCX, true_and] at h; omega
      have hvD : v ∈ D := (mem_sdiff.mp hvP).1
      have hv3 : degIn G V v ≤ 3 := by have := hOre v (hDv hvD) c (hCXv hcCX) hvc; omega
      have hD'c : (D.erase v).card = 2 * (q + 1) := by rw [card_erase_of_mem hvD, hDc]; omega
      set P1 := colorClassOn (D.erase v) (balanceTwo H (D.erase v) (q + 1)) 0
      obtain ⟨hP1sub, hP1c, hP1i, hP2i⟩ := hBalFn (D.erase v) (erase_subset _ _) hD'c
      set P2 := (D.erase v) \ P1
      have hP2c : P2.card = q + 1 := by rw [card_sdiff_of_subset hP1sub, hD'c, hP1c]; omega
      have hvNoCXer : ∀ z ∈ C_X.erase c, ¬ H.Adj v z := fun z hz hvz => by
        have hGvz : G.Adj v z := ((hH_CX z (mem_of_mem_erase hz) v).mp hvz.symm).symm
        have hcN : c ∈ nbrsIn G C_X v := (mem_nbrsIn G).mpr ⟨hcCX, hvc⟩
        have hzN : z ∈ nbrsIn G C_X v := (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, hGvz⟩
        exact (mem_erase.mp hz).1 (card_le_one.mp (by unfold degIn at hv1; omega) z hzN c hcN)
      have hvWyLe1 : degIn G W v ≤ 1 := by
        by_cases hpos : 0 < degIn G W v
        · obtain ⟨w0, hw0⟩ := card_pos.mp hpos
          have h2 := hWbound v hvP w0 ((mem_nbrsIn G).mp hw0).1 ((mem_nbrsIn G).mp hw0).2
          have hCX1 : 1 ≤ degIn H C_X v := card_pos.mpr ⟨c, (mem_nbrsIn H).mpr ⟨hcCX, hMono _ _ hvc⟩⟩
          omega
        · omega
      set WX_n := takeFinset (W \ nbrsIn G W v) pX
      set WS_n := W \ WX_n
      have hNearFromParts : ∀ (Q1 Q2 : Finset (Fin N)),
          Q1 ∪ Q2 = insert c (D.erase v) → Disjoint Q1 Q2 →
          Q1.card = q + 2 → Q2.card = q + 1 → IsIndep H Q1 → IsIndep H Q2 →
          TriCount4ResultOf G H V C_S C_X D W I s (q + 1) pX iS iX i1 i2
            (TriOut4.nearCol (coloring_of_four_parts_fn (C_S ∪ WS_n) (insert v (C_X.erase c ∪ WX_n)) Q1 Q2 iS iX i1 i2)) := by
        intro Q1 Q2 hQ12 hDQ12 hQ1c hQ2c hQ1i hQ2i
        dsimp only [TriCount4ResultOf]
        have hAvail : pX ≤ (W \ nbrsIn G W v).card := by
          rcases hMode with ⟨hpX0, _, _, _, _⟩ | ⟨_, hpS2, _⟩
          · omega
          · have hsub : nbrsIn G W v ⊆ W := filter_subset _ _
            rw [card_sdiff_of_subset hsub]; unfold degIn at hvWyLe1; omega
        have hWXsub : WX_n ⊆ W \ nbrsIn G W v := takeFinset_subset _ _
        have hWXc : WX_n.card = pX := takeFinset_card hAvail
        have hWXW : WX_n ⊆ W := Subset.trans hWXsub sdiff_subset
        have hWSc : WS_n.card + 1 = pS := by rw [card_sdiff_of_subset hWXW, hWXc]; omega
        set A_S := C_S ∪ WS_n
        set A_X := insert v (C_X.erase c ∪ WX_n)
        have hASi : IsIndep H A_S := hIndepUnion hCSiH (fun a ha b hb => hWiH a (sdiff_subset ha) b (sdiff_subset hb))
          fun a ha b hb h => (hWspec b (sdiff_subset hb)).2.1 a ha ((hH_CS a ha b).mp h).symm
        have hCXWi : IsIndep H (C_X.erase c ∪ WX_n) := hIndepUnion
          (fun a ha b hb => hCXiH a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
          (fun a ha b hb => hWiH a (hWXW ha) b (hWXW hb))
          fun a ha b hb h => (hWspec b (hWXW hb)).2.2 a (mem_of_mem_erase ha) ((hH_CX a (mem_of_mem_erase ha) b).mp h).symm
        have hAXi : IsIndep H A_X := fun a ha b hb hab => by
          rcases mem_insert.mp ha with hav | ha' <;> rcases mem_insert.mp hb with hbv | hb'
          · rw [hav, hbv] at hab; exact H.loopless.irrefl _ hab
          · rw [hav] at hab
            rcases mem_union.mp hb' with h1 | h2
            · exact hvNoCXer b h1 hab
            · exact (mem_sdiff.mp (hWXsub h2)).2 ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W b (hWXW h2) v).mp hab.symm).symm⟩)
          · rw [hbv] at hab
            rcases mem_union.mp ha' with h1 | h2
            · exact hvNoCXer a h1 hab.symm
            · exact (mem_sdiff.mp (hWXsub h2)).2 ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W a (hWXW h2) v).mp hab).symm⟩)
          · exact hCXWi a ha' b hb' hab
        have hUeq : A_S ∪ A_X ∪ Q1 ∪ Q2 = U := by
          have hW12 : WS_n ∪ WX_n = W := sdiff_union_of_subset hWXW
          rw [union_assoc (A_S ∪ A_X), hQ12]
          ext x; simp only [A_S, A_X, U, mem_union, mem_insert, mem_erase, ← hW12]
          by_cases hxc : x = c; · subst x; simp [hcCX]
          · by_cases hxv : x = v; · subst x; simp [hvD]
            · simp [hxc, hxv]; tauto
        have hDSX' : Disjoint A_S A_X := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact Finset.disjoint_left.mp hDSD h1a hvD
          · rcases mem_union.mp h2' with h2a | h2b
            · exact Finset.disjoint_left.mp hDSX h1a (mem_of_mem_erase h2a)
            · exact Finset.disjoint_left.mp hDSW h1a (hWXW h2b)
          · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hvD
          · rcases mem_union.mp h2' with h2a | h2b
            · exact Finset.disjoint_right.mp hDXW (sdiff_subset h1b) (mem_of_mem_erase h2a)
            · exact (mem_sdiff.mp h1b).2 h2b
        have hQsub : ∀ Q : Finset (Fin N), Q ⊆ insert c (D.erase v) → Disjoint A_S Q ∧ Disjoint A_X Q := fun Q hQ =>
          ⟨Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases mem_insert.mp (hQ h2) with rfl | hxE
            · rcases mem_union.mp h1 with h1a | h1b
              · exact Finset.disjoint_left.mp hDSX h1a hcCX
              · exact Finset.disjoint_left.mp hDXW hcCX (sdiff_subset h1b)
            · rcases mem_union.mp h1 with h1a | h1b
              · exact Finset.disjoint_left.mp hDSD h1a (mem_of_mem_erase hxE)
              · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) (mem_of_mem_erase hxE),
           Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases mem_insert.mp (hQ h2) with rfl | hxE
            · rcases mem_insert.mp h1 with h1e | h1'
              · exact Finset.disjoint_left.mp hDXD hcCX (h1e ▸ hvD)
              · rcases mem_union.mp h1' with h1a | h1b
                · exact (mem_erase.mp h1a).1 rfl
                · exact Finset.disjoint_left.mp hDXW hcCX (hWXW h1b)
            · rcases mem_insert.mp h1 with h1e | h1'
              · exact (mem_erase.mp hxE).1 h1e
              · rcases mem_union.mp h1' with h1a | h1b
                · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h1a) (mem_of_mem_erase hxE)
                · exact Finset.disjoint_right.mp hDDW (hWXW h1b) (mem_of_mem_erase hxE)⟩
        obtain ⟨hDS1', hDX1'⟩ := hQsub Q1 (hQ12 ▸ subset_union_left)
        obtain ⟨hDS2', hDX2'⟩ := hQsub Q2 (hQ12 ▸ subset_union_right)
        have ⟨hgP, hgS, hgX, hg1, hg2⟩ := coloring_of_four_parts_gen_fn_spec H hSX hS1 hS2 hX1 hX2 h12
          hUeq hDSX' hDS1' hDS2' hDX1' hDX2' hDQ12 hASi hAXi hQ1i hQ2i
        have hWit : ∃ m0 ∈ A_X, degIn G A_S m0 = 0 := by
          rcases hMode with ⟨_, _, hW0, _, ⟨m0, hm0⟩⟩ | ⟨hpX2, _, _⟩
          · have hm0ne : m0 ≠ c := fun e => (mem_sdiff.mp hcU).2 (e ▸ hm0)
            refine ⟨m0, mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hm0ne, (mem_filter.mp hm0).1⟩)), ?_⟩
            have hWSe : WS_n = ∅ := by simp [WS_n, hW0]
            rw [show A_S = C_S by simp [A_S, hWSe]]
            exact (mem_filter.mp hm0).2
          · obtain ⟨w0, hw0⟩ := card_pos.mp (by omega : 0 < WX_n.card)
            refine ⟨w0, mem_insert_of_mem (mem_union_right _ hw0), ?_⟩
            unfold degIn; rw [card_eq_zero]; ext z; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
            intro hzS hw0z
            rcases mem_union.mp hzS with hzCS | hzWS
            · exact (hWspec w0 (hWXW hw0)).2.1 z hzCS hw0z
            · exact hWi w0 (hWXW hw0) z (sdiff_subset hzWS) hw0z
        refine ⟨hgP, ⟨WS_n, sdiff_subset, hgS⟩, ?_, ?_, by rw [hg1, hQ1c], by rw [hg2, hQ2c],
          by rw [hgX, hgS]; exact hWit, ?_, ?_, ?_⟩
        · rw [hgS, card_union_of_disjoint (Disjoint.mono_right sdiff_subset hDSW)]
          have hWSc' : (W \ WX_n).card + 1 = pS := hWSc; omega
        · rw [hgX, card_insert_of_notMem (fun h => by rcases mem_union.mp h with h1 | h2; exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h1) hvD; exact Finset.disjoint_left.mp hDDW hvD (hWXW h2)),
            card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hWXW hDXW), card_erase_of_mem hcCX, hWXc]
          have := card_pos.mpr ⟨c, hcCX⟩; omega
        · rw [hg1, hg2, hQ12]
          refine ⟨c, hcCX, hc5, mem_insert_self c _, fun x hxCX hx12 => ?_⟩
          rcases mem_insert.mp hx12 with rfl | hxE
          · exact Or.inl rfl
          · exact (Finset.disjoint_left.mp hDXD hxCX (mem_of_mem_erase hxE)).elim
        · intro x hxD hx5; rw [hg1, hg2, hQ12]
          exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => by rw [e] at hx5; omega, hxD⟩)
        · intro w hwW hw12; rw [hg1, hg2, hQ12] at hw12
          rcases mem_insert.mp hw12 with rfl | hwE
          · exact Finset.disjoint_left.mp hDXW hcCX hwW
          · exact Finset.disjoint_left.mp hDDW (mem_of_mem_erase hwE) hwW
      by_cases hcMiss1 : ∀ x ∈ P1, ¬ H.Adj c x
      · rw [ite_eq_left hcMiss1]
        exact hNearFromParts (insert c P1) P2
          (by rw [insert_union, union_sdiff_of_subset hP1sub])
          (Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases mem_insert.mp h1 with rfl | h1'
            · exact Finset.disjoint_left.mp hDXD hcCX (mem_of_mem_erase (mem_sdiff.mp h2).1)
            · exact (mem_sdiff.mp h2).2 h1')
          (by rw [card_insert_of_notMem (fun h => Finset.disjoint_left.mp hDXD hcCX (mem_of_mem_erase (hP1sub h))), hP1c])
          hP2c
          (fun a ha b hb hab => by
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact H.loopless.irrefl _ hab
            · exact hcMiss1 b hb' hab
            · exact hcMiss1 a ha' hab.symm
            · exact hP1i a ha' b hb' hab)
          hP2i
      · rw [ite_eq_right hcMiss1]
        by_cases hcMiss2 : ∀ x ∈ P2, ¬ H.Adj c x
        · rw [ite_eq_left hcMiss2]
          exact hNearFromParts (insert c P2) P1
            (by rw [insert_union, union_comm, union_sdiff_of_subset hP1sub])
            (Finset.disjoint_left.mpr fun x h1 h2 => by
              rcases mem_insert.mp h1 with rfl | h1'
              · exact Finset.disjoint_left.mp hDXD hcCX (mem_of_mem_erase (hP1sub h2))
              · exact (mem_sdiff.mp h1').2 h2)
            (by rw [card_insert_of_notMem (fun h => Finset.disjoint_left.mp hDXD hcCX (mem_of_mem_erase (mem_sdiff.mp h).1)), hP2c])
            hP1c
            (fun a ha b hb hab => by
              rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
              · exact H.loopless.irrefl _ hab
              · exact hcMiss2 b hb' hab
              · exact hcMiss2 a ha' hab.symm
              · exact hP2i a ha' b hb' hab)
            hP1i
        · rw [ite_eq_right hcMiss2]
          have hcDegDv3 : degIn H (D.erase v) c ≤ 3 := by
            have h1 : degIn G (D.erase v) c = degIn H (D.erase v) c := by
              unfold degIn; congr 1; ext z; simp only [mem_nbrsIn]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hH_CX c hcCX z).mpr h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hH_CX c hcCX z).mp h2⟩⟩
            rw [← h1]
            have hsub : nbrsIn G C_S c ∪ insert v (nbrsIn G (D.erase v) c) ⊆ nbrsIn G V c := by
              intro z hz; rcases mem_union.mp hz with h1' | h2'
              · exact (mem_nbrsIn G).mpr ⟨hCSv ((mem_nbrsIn G).mp h1').1, ((mem_nbrsIn G).mp h1').2⟩
              · rcases mem_insert.mp h2' with rfl | h2''
                · exact (mem_nbrsIn G).mpr ⟨hDv hvD, hvc.symm⟩
                · exact (mem_nbrsIn G).mpr ⟨hDv (mem_of_mem_erase ((mem_nbrsIn G).mp h2'').1), ((mem_nbrsIn G).mp h2'').2⟩
            have hdisj : Disjoint (nbrsIn G C_S c) (insert v (nbrsIn G (D.erase v) c)) :=
              Finset.disjoint_left.mpr fun z h1' h2' => by
                have hzS := ((mem_nbrsIn G).mp h1').1
                rcases mem_insert.mp h2' with rfl | h2''
                · exact Finset.disjoint_left.mp hDSD hzS hvD
                · exact Finset.disjoint_left.mp hDSD hzS (mem_of_mem_erase ((mem_nbrsIn G).mp h2'').1)
            have hvNotN : v ∉ nbrsIn G (D.erase v) c := fun h => (mem_erase.mp ((mem_nbrsIn G).mp h).1).1 rfl
            have hle := card_le_card hsub
            rw [card_union_of_disjoint hdisj, card_insert_of_notMem hvNotN] at hle
            unfold degIn at hc5 hcHitS ⊢; omega
          have hSplitC : (nbrsIn H P1 c).card + (nbrsIn H P2 c).card = degIn H (D.erase v) c := by
            have hU' : nbrsIn H P1 c ∪ nbrsIn H P2 c = nbrsIn H (D.erase v) c := by
              ext z; simp only [mem_union, mem_nbrsIn, P2, mem_sdiff]
              by_cases hz1 : z ∈ P1
              · simp [hz1, hP1sub hz1]
              · simp [hz1]
            have hD' : Disjoint (nbrsIn H P1 c) (nbrsIn H P2 c) :=
              Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp ((mem_nbrsIn H).mp h2).1).2 ((mem_nbrsIn H).mp h1).1
            unfold degIn; rw [← hU', card_union_of_disjoint hD']
          push Not at hcMiss1 hcMiss2
          have hP1pos : 1 ≤ (nbrsIn H P1 c).card := by obtain ⟨x, hx, hcx⟩ := hcMiss1; exact card_pos.mpr ⟨x, (mem_nbrsIn H).mpr ⟨hx, hcx⟩⟩
          have hP2pos : 1 ≤ (nbrsIn H P2 c).card := by obtain ⟨x, hx, hcx⟩ := hcMiss2; exact card_pos.mpr ⟨x, (mem_nbrsIn H).mpr ⟨hx, hcx⟩⟩
          set Qab := if (nbrsIn H P1 c).card = 1 then (P1, P2) else (P2, P1)
          set Qa := Qab.1; set Qb := Qab.2
          have ⟨hQab, hDQab, hQac, hQbc, hQai, hQbi, hUniq⟩ :
              Qa ∪ Qb = D.erase v ∧ Disjoint Qa Qb ∧
                Qa.card = q + 1 ∧ Qb.card = q + 1 ∧ IsIndep H Qa ∧ IsIndep H Qb ∧
                (nbrsIn H Qa c).card = 1 := by
            by_cases h1eq : (nbrsIn H P1 c).card = 1
            · simp only [Qa, Qb, Qab, ite_eq_left h1eq]
              exact ⟨union_sdiff_of_subset hP1sub, disjoint_sdiff_self_right, hP1c, hP2c, hP1i, hP2i, h1eq⟩
            · simp only [Qa, Qb, Qab, ite_eq_right h1eq]
              exact ⟨by rw [union_comm]; exact union_sdiff_of_subset hP1sub, disjoint_sdiff_self_right.symm, hP2c, hP1c, hP2i, hP1i, by omega⟩
          set y := ((List.finRange N).find? (fun z => decide (z ∈ nbrsIn H Qa c))).getD v
          have hyNbr : nbrsIn H Qa c = {y} := by
            obtain ⟨y0, hy0⟩ := card_eq_one.mp hUniq
            cases hyf : (List.finRange N).find? (fun z => decide (z ∈ nbrsIn H Qa c)) with
            | none => have hb := List.find?_eq_none.mp hyf y0 (List.mem_finRange y0); simp [hy0] at hb
            | some y1 =>
                have hyEq : y = y1 := by simp [y, hyf]
                have hy1m : y1 ∈ nbrsIn H Qa c := by have hs := List.find?_some hyf; simpa using hs
                rw [hy0] at hy1m ⊢; rw [hyEq, mem_singleton.mp hy1m]
          have ⟨hyQa, hcy⟩ := (mem_nbrsIn H).mp (hyNbr ▸ mem_singleton_self y)
          have hcyG : G.Adj c y := (hH_CX c hcCX y).mp hcy
          have hyDv : y ∈ D.erase v := hQab ▸ mem_union_left Qb hyQa
          have hyD : y ∈ D := mem_of_mem_erase hyDv
          have hyP : y ∈ P := mem_sdiff.mpr ⟨hyD, fun hyI => by
            have := (hIspec y hyI).2.2; have := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨hcCX, hcyG.symm⟩⟩; unfold degIn at *; omega⟩
          have hcyOnly : ∀ z ∈ Qa.erase y, ¬ H.Adj c z := fun z hz hcz => by
            have hm : z ∈ nbrsIn H Qa c := (mem_nbrsIn H).mpr ⟨mem_of_mem_erase hz, hcz⟩
            rw [hyNbr] at hm; exact (mem_erase.mp hz).1 (mem_singleton.mp hm)
          have hQa'i : IsIndep H (insert c (Qa.erase y)) := fun a ha b hb hab => by
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact H.loopless.irrefl _ hab
            · exact hcyOnly b hb' hab
            · exact hcyOnly a ha' hab.symm
            · exact hQai a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
          by_cases hyMissB : ∀ z ∈ Qb, ¬ H.Adj y z
          · rw [ite_eq_left hyMissB]
            exact hNearFromParts (insert y Qb) (insert c (Qa.erase y))
              (by ext x; simp only [mem_union, mem_insert, mem_erase, ← hQab]
                  by_cases hxc : x = c; · subst x; simp
                  · by_cases hxy : x = y; · subst x; simp [hyQa]
                    · simp [hxc, hxy]; tauto)
              (Finset.disjoint_left.mpr fun x h1 h2 => by
                rcases mem_insert.mp h1 with h1e | h1' <;> rcases mem_insert.mp h2 with h2e | h2'
                · rw [h2e] at h1e; exact Finset.disjoint_left.mp hDXD hcCX (h1e ▸ hyD)
                · exact (mem_erase.mp h2').1 h1e
                · exact Finset.disjoint_left.mp hDXD (h2e ▸ hcCX) (mem_of_mem_erase (hQab ▸ mem_union_right Qa h1'))
                · exact Finset.disjoint_right.mp hDQab h1' (mem_of_mem_erase h2'))
              (by rw [card_insert_of_notMem (Finset.disjoint_left.mp hDQab hyQa), hQbc])
              (by rw [card_insert_of_notMem (fun h => Finset.disjoint_left.mp hDXD hcCX (mem_of_mem_erase (hQab ▸ mem_union_left Qb (mem_of_mem_erase h)))),
                  card_erase_of_mem hyQa, hQac]; omega)
              (fun a ha b hb hab => by
                rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                · exact H.loopless.irrefl _ hab
                · exact hyMissB b hb' hab
                · exact hyMissB a ha' hab.symm
                · exact hQbi a ha' b hb' hab)
              hQa'i
          · rw [ite_eq_right hyMissB]
            push Not at hyMissB
            obtain ⟨b0, hb0Qb, hyb0⟩ := hyMissB
            have hy3 : degIn G V y ≤ 3 := by have := hOre c (hCXv hcCX) y (hDv hyD) hcyG; omega
            have hCS1 : 1 ≤ degIn G C_S y := (hPspec y hyP).1
            have hCX1 : 1 ≤ degIn H C_X y := card_pos.mpr ⟨c, (mem_nbrsIn H).mpr ⟨hcCX, hcy.symm⟩⟩
            have hb0Dv : b0 ∈ D.erase v := hQab ▸ mem_union_right Qa hb0Qb
            have hb0D : b0 ∈ D := mem_of_mem_erase hb0Dv
            have hD1 : 1 ≤ degIn H D y := card_pos.mpr ⟨b0, (mem_nbrsIn H).mpr ⟨hb0D, hyb0⟩⟩
            have hsumY := (hPspec y hyP).2
            have hyCXeq1 : degIn H C_X y = 1 := by omega
            have hyDeq1 : degIn H D y = 1 := by omega
            have hyW0 : degIn G W y = 0 := by omega
            have hyNoCXer : ∀ z ∈ C_X.erase c, ¬ H.Adj y z := fun z hz hyz => by
              have hcN : c ∈ nbrsIn H C_X y := (mem_nbrsIn H).mpr ⟨hcCX, hcy.symm⟩
              have hzN : z ∈ nbrsIn H C_X y := (mem_nbrsIn H).mpr ⟨mem_of_mem_erase hz, hyz⟩
              exact (mem_erase.mp hz).1 (card_le_one.mp (by unfold degIn at hyCXeq1; omega) z hzN c hcN)
            have hyNotAdjV : ¬ H.Adj y v := fun hyv => by
              have hbN : b0 ∈ nbrsIn H D y := (mem_nbrsIn H).mpr ⟨hb0D, hyb0⟩
              have hvN : v ∈ nbrsIn H D y := (mem_nbrsIn H).mpr ⟨hvD, hyv⟩
              exact (mem_erase.mp hb0Dv).1 (card_le_one.mp (by unfold degIn at hyDeq1; omega) b0 hbN v hvN)
            have hyNeV : y ≠ v := (mem_erase.mp hyDv).1
            have hQa'bEq : insert c (Qa.erase y) ∪ Qb = insert c ((D.erase v).erase y) := by
              ext x; simp only [mem_union, mem_insert, mem_erase, ← hQab]
              by_cases hxc : x = c
              · subst x; simp
              · by_cases hxy : x = y
                · subst x; simp [hxc, Finset.disjoint_left.mp hDQab hyQa]
                · simp [hxc, hxy]
            have hQa'bDisj : Disjoint (insert c (Qa.erase y)) Qb :=
              Finset.disjoint_left.mpr fun x h1 h2 => by
                rcases mem_insert.mp h1 with rfl | h1'
                · exact Finset.disjoint_left.mp hDXD hcCX (mem_of_mem_erase (hQab ▸ mem_union_right Qa h2))
                · exact Finset.disjoint_left.mp hDQab (mem_of_mem_erase h1') h2
            have hQa'card : (insert c (Qa.erase y)).card = q + 1 := by
              rw [card_insert_of_notMem (fun h => Finset.disjoint_left.mp hDXD hcCX (mem_of_mem_erase (hQab ▸ mem_union_left Qb (mem_of_mem_erase h)))),
                card_erase_of_mem hyQa, hQac]; omega
            rcases hMode with ⟨hpX0, hpS1, hW0, _, hMne⟩ | ⟨hpX2, hpS2, _⟩
            · rw [ite_eq_left hpX0]
              dsimp only [TriCount4ResultOf]
              set m := ((List.finRange N).find? (fun x => decide (x ∈ Marks))).getD c
              have hm : m ∈ Marks := hPickMark c hMne
              have hmCX : m ∈ C_X := (mem_filter.mp hm).1
              have hmMissS : degIn G C_S m = 0 := (mem_filter.mp hm).2
              have hmc : m ≠ c := fun e => (mem_sdiff.mp hcU).2 (e ▸ hm)
              set A_S := insert m C_S
              set A_X := insert y (insert v ((C_X.erase c).erase m))
              have hASi : IsIndep H A_S := fun a ha b hb hab => by
                rcases mem_insert.mp ha with ham | ha' <;> rcases mem_insert.mp hb with hbm | hb'
                · rw [ham, hbm] at hab; exact H.loopless.irrefl _ hab
                · rw [ham] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', (hH_CX m hmCX b).mp hab⟩⟩; unfold degIn at hmMissS; omega
                · rw [hbm] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', (hH_CX m hmCX a).mp hab.symm⟩⟩; unfold degIn at hmMissS; omega
                · exact hCSiH a ha' b hb' hab
              have hAXi : IsIndep H A_X := fun a ha b hb hab => by
                rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb1
                · exact H.loopless.irrefl _ hab
                · rcases mem_insert.mp hb1 with rfl | hb2
                  · exact hyNotAdjV hab
                  · exact hyNoCXer b (mem_of_mem_erase hb2) hab
                · rcases mem_insert.mp ha1 with rfl | ha2
                  · exact hyNotAdjV hab.symm
                  · exact hyNoCXer a (mem_of_mem_erase ha2) hab.symm
                · rcases mem_insert.mp ha1 with rfl | ha2 <;> rcases mem_insert.mp hb1 with rfl | hb2
                  · exact H.loopless.irrefl _ hab
                  · exact hvNoCXer b (mem_of_mem_erase hb2) hab
                  · exact hvNoCXer a (mem_of_mem_erase ha2) hab.symm
                  · exact hCXiH a (mem_of_mem_erase (mem_of_mem_erase ha2)) b (mem_of_mem_erase (mem_of_mem_erase hb2)) hab
              have hUeq : A_S ∪ A_X ∪ insert c (Qa.erase y) ∪ Qb = U := by
                rw [union_assoc (A_S ∪ A_X), hQa'bEq]
                ext x; simp only [A_S, A_X, U, hW0, union_empty, mem_union, mem_insert, mem_erase]
                by_cases hxm : x = m; · subst x; simp [hmCX]
                · by_cases hxc : x = c; · subst x; simp [hcCX]
                  · by_cases hxv : x = v; · subst x; simp [hvD]
                    · by_cases hxy : x = y; · subst x; simp [hyD]
                      · simp [hxm, hxc, hxv, hxy]
              have hDSX' : Disjoint A_S A_X := Finset.disjoint_left.mpr fun x h1 h2 => by
                rcases mem_insert.mp h1 with h1e | h1' <;> rcases mem_insert.mp h2 with h2e | h2'
                · rw [h1e] at h2e; exact Finset.disjoint_left.mp hDXD hmCX (h2e ▸ hyD)
                · rcases mem_insert.mp h2' with h2e2 | h2''
                  · rw [h1e] at h2e2; exact Finset.disjoint_left.mp hDXD hmCX (h2e2 ▸ hvD)
                  · exact (mem_erase.mp h2'').1 h1e
                · exact Finset.disjoint_left.mp hDSD h1' (h2e ▸ hyD)
                · rcases mem_insert.mp h2' with h2e2 | h2''
                  · exact Finset.disjoint_left.mp hDSD h1' (h2e2 ▸ hvD)
                  · exact Finset.disjoint_left.mp hDSX h1' (mem_of_mem_erase (mem_of_mem_erase h2''))
              have hQdisj : ∀ Q : Finset (Fin N), Q ⊆ insert c ((D.erase v).erase y) → Disjoint A_S Q ∧ Disjoint A_X Q := fun Q hQ =>
                ⟨Finset.disjoint_left.mpr fun x h1 h2 => by
                  rcases mem_insert.mp (hQ h2) with rfl | hxE
                  · rcases mem_insert.mp h1 with h1' | h1'
                    · exact hmc h1'.symm
                    · exact Finset.disjoint_left.mp hDSX h1' hcCX
                  · have hxD := mem_of_mem_erase (mem_of_mem_erase hxE)
                    rcases mem_insert.mp h1 with h1e | h1'
                    · exact Finset.disjoint_left.mp hDXD hmCX (h1e ▸ hxD)
                    · exact Finset.disjoint_left.mp hDSD h1' hxD,
                 Finset.disjoint_left.mpr fun x h1 h2 => by
                  rcases mem_insert.mp (hQ h2) with rfl | hxE
                  · rcases mem_insert.mp h1 with h1e | h1'
                    · exact Finset.disjoint_left.mp hDXD hcCX (h1e ▸ hyD)
                    · rcases mem_insert.mp h1' with h1e2 | h1''
                      · exact Finset.disjoint_left.mp hDXD hcCX (h1e2 ▸ hvD)
                      · exact (mem_erase.mp (mem_of_mem_erase h1'')).1 rfl
                  · rcases mem_insert.mp h1 with h1e | h1'
                    · exact (mem_erase.mp hxE).1 h1e
                    · rcases mem_insert.mp h1' with h1e2 | h1''
                      · exact (mem_erase.mp (mem_of_mem_erase hxE)).1 h1e2
                      · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase (mem_of_mem_erase h1'')) (mem_of_mem_erase (mem_of_mem_erase hxE))⟩
              obtain ⟨hDS1', hDX1'⟩ := hQdisj _ (hQa'bEq ▸ subset_union_left)
              obtain ⟨hDS2', hDX2'⟩ := hQdisj _ (hQa'bEq ▸ subset_union_right)
              have ⟨hgP, hgS, hgX, hg1, hg2⟩ := coloring_of_four_parts_gen_fn_spec H hSX hS1 hS2 hX1 hX2 h12
                hUeq hDSX' hDS1' hDS2' hDX1' hDX2' hQa'bDisj hASi hAXi hQa'i hQbi
              refine ⟨hgP, by rw [hgS]; exact subset_insert m C_S, ?_, ?_, by rw [hg1, hQa'card], by rw [hg2, hQbc]⟩
              · rw [hgS, card_insert_of_notMem (Finset.disjoint_right.mp hDSX hmCX)]; omega
              · rw [hgX, card_insert_of_notMem (fun h => by
                    rcases mem_insert.mp h with h1 | h2
                    · exact hyNeV h1
                    · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase (mem_of_mem_erase h2)) hyD),
                  card_insert_of_notMem (fun h => Finset.disjoint_left.mp hDXD (mem_of_mem_erase (mem_of_mem_erase h)) hvD),
                  card_erase_of_mem (mem_erase.mpr ⟨hmc, hmCX⟩), card_erase_of_mem hcCX]
                have hge2 : 2 ≤ C_X.card := one_lt_card.mpr ⟨m, hmCX, c, hcCX, hmc⟩
                omega
            · rw [ite_eq_right (by omega : pX ≠ 0)]
              dsimp only [TriCount4ResultOf]
              have hAvail : pX - 1 ≤ (W \ nbrsIn G W v).card := by
                have hsub : nbrsIn G W v ⊆ W := filter_subset _ _
                rw [card_sdiff_of_subset hsub]; unfold degIn at hvWyLe1; omega
              set WX := takeFinset (W \ nbrsIn G W v) (pX - 1)
              have hWXsub : WX ⊆ W \ nbrsIn G W v := takeFinset_subset _ _
              have hWXc : WX.card = pX - 1 := takeFinset_card hAvail
              have hWXW : WX ⊆ W := Subset.trans hWXsub sdiff_subset
              set WS := W \ WX
              have hWSc : WS.card = pS := by rw [card_sdiff_of_subset hWXW, hWXc]; omega
              set A_S := C_S ∪ WS
              set A_X := insert y (insert v (C_X.erase c ∪ WX))
              have hASi : IsIndep H A_S := hIndepUnion hCSiH (fun a ha b hb => hWiH a (sdiff_subset ha) b (sdiff_subset hb))
                fun a ha b hb h => (hWspec b (sdiff_subset hb)).2.1 a ha ((hH_CS a ha b).mp h).symm
              have hCXWi : IsIndep H (C_X.erase c ∪ WX) := hIndepUnion
                (fun a ha b hb => hCXiH a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
                (fun a ha b hb => hWiH a (hWXW ha) b (hWXW hb))
                fun a ha b hb h => (hWspec b (hWXW hb)).2.2 a (mem_of_mem_erase ha) ((hH_CX a (mem_of_mem_erase ha) b).mp h).symm
              have hAXi : IsIndep H A_X := fun a ha b hb hab => by
                rcases mem_insert.mp ha with hay | ha1 <;> rcases mem_insert.mp hb with hby | hb1
                · rw [hay, hby] at hab; exact H.loopless.irrefl _ hab
                · rw [hay] at hab
                  rcases mem_insert.mp hb1 with hbv | hb2
                  · rw [hbv] at hab; exact hyNotAdjV hab
                  · rcases mem_union.mp hb2 with h1 | h2
                    · exact hyNoCXer b h1 hab
                    · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W b (hWXW h2) y).mp hab.symm).symm⟩⟩
                      unfold degIn at hyW0; omega
                · rw [hby] at hab
                  rcases mem_insert.mp ha1 with hav | ha2
                  · rw [hav] at hab; exact hyNotAdjV hab.symm
                  · rcases mem_union.mp ha2 with h1 | h2
                    · exact hyNoCXer a h1 hab.symm
                    · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W a (hWXW h2) y).mp hab).symm⟩⟩
                      unfold degIn at hyW0; omega
                · rcases mem_insert.mp ha1 with hav | ha2 <;> rcases mem_insert.mp hb1 with hbv | hb2
                  · rw [hav, hbv] at hab; exact H.loopless.irrefl _ hab
                  · rw [hav] at hab
                    rcases mem_union.mp hb2 with h1 | h2
                    · exact hvNoCXer b h1 hab
                    · exact (mem_sdiff.mp (hWXsub h2)).2 ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W b (hWXW h2) v).mp hab.symm).symm⟩)
                  · rw [hbv] at hab
                    rcases mem_union.mp ha2 with h1 | h2
                    · exact hvNoCXer a h1 hab.symm
                    · exact (mem_sdiff.mp (hWXsub h2)).2 ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W a (hWXW h2) v).mp hab).symm⟩)
                  · exact hCXWi a ha2 b hb2 hab
              have hUeq : A_S ∪ A_X ∪ insert c (Qa.erase y) ∪ Qb = U := by
                have hW12 : WS ∪ WX = W := sdiff_union_of_subset hWXW
                rw [union_assoc (A_S ∪ A_X), hQa'bEq]
                ext x; simp only [A_S, A_X, U, mem_union, mem_insert, mem_erase, ← hW12]
                by_cases hxc : x = c; · subst x; simp [hcCX]
                · by_cases hxv : x = v; · subst x; simp [hvD]
                  · by_cases hxy : x = y; · subst x; simp [hyD]
                    · simp [hxc, hxv, hxy]; tauto
              have hDSX' : Disjoint A_S A_X := Finset.disjoint_left.mpr fun x h1 h2 => by
                rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_insert.mp h2 with rfl | h2'
                · exact Finset.disjoint_left.mp hDSD h1a hyD
                · rcases mem_insert.mp h2' with rfl | h2''
                  · exact Finset.disjoint_left.mp hDSD h1a hvD
                  · rcases mem_union.mp h2'' with h2c | h2w
                    · exact Finset.disjoint_left.mp hDSX h1a (mem_of_mem_erase h2c)
                    · exact Finset.disjoint_left.mp hDSW h1a (hWXW h2w)
                · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hyD
                · rcases mem_insert.mp h2' with rfl | h2''
                  · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hvD
                  · rcases mem_union.mp h2'' with h2c | h2w
                    · exact Finset.disjoint_right.mp hDXW (sdiff_subset h1b) (mem_of_mem_erase h2c)
                    · exact (mem_sdiff.mp h1b).2 h2w
              have hQdisj : ∀ Q : Finset (Fin N), Q ⊆ insert c ((D.erase v).erase y) → Disjoint A_S Q ∧ Disjoint A_X Q := fun Q hQ =>
                ⟨Finset.disjoint_left.mpr fun x h1 h2 => by
                  rcases mem_insert.mp (hQ h2) with rfl | hxE
                  · rcases mem_union.mp h1 with h1a | h1b
                    · exact Finset.disjoint_left.mp hDSX h1a hcCX
                    · exact Finset.disjoint_left.mp hDXW hcCX (sdiff_subset h1b)
                  · have hxD := mem_of_mem_erase (mem_of_mem_erase hxE)
                    rcases mem_union.mp h1 with h1a | h1b
                    · exact Finset.disjoint_left.mp hDSD h1a hxD
                    · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hxD,
                 Finset.disjoint_left.mpr fun x h1 h2 => by
                  rcases mem_insert.mp (hQ h2) with rfl | hxE
                  · rcases mem_insert.mp h1 with h1e | h1'
                    · exact Finset.disjoint_left.mp hDXD hcCX (h1e ▸ hyD)
                    · rcases mem_insert.mp h1' with h1e2 | h1''
                      · exact Finset.disjoint_left.mp hDXD hcCX (h1e2 ▸ hvD)
                      · rcases mem_union.mp h1'' with h1c | h1w
                        · exact (mem_erase.mp h1c).1 rfl
                        · exact Finset.disjoint_left.mp hDXW hcCX (hWXW h1w)
                  · rcases mem_insert.mp h1 with h1e | h1'
                    · exact (mem_erase.mp hxE).1 h1e
                    · rcases mem_insert.mp h1' with h1e2 | h1''
                      · exact (mem_erase.mp (mem_of_mem_erase hxE)).1 h1e2
                      · have hxD := mem_of_mem_erase (mem_of_mem_erase hxE)
                        rcases mem_union.mp h1'' with h1c | h1w
                        · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h1c) hxD
                        · exact Finset.disjoint_right.mp hDDW (hWXW h1w) hxD⟩
              obtain ⟨hDS1', hDX1'⟩ := hQdisj _ (hQa'bEq ▸ subset_union_left)
              obtain ⟨hDS2', hDX2'⟩ := hQdisj _ (hQa'bEq ▸ subset_union_right)
              have ⟨hgP, hgS, hgX, hg1, hg2⟩ := coloring_of_four_parts_gen_fn_spec H hSX hS1 hS2 hX1 hX2 h12
                hUeq hDSX' hDS1' hDS2' hDX1' hDX2' hQa'bDisj hASi hAXi hQa'i hQbi
              refine ⟨hgP, by rw [hgS]; exact subset_union_left, ?_, ?_, by rw [hg1, hQa'card], by rw [hg2, hQbc]⟩
              · rw [hgS, card_union_of_disjoint (Disjoint.mono_right sdiff_subset hDSW), hWSc]; omega
              · rw [hgX, card_insert_of_notMem (fun h => by
                    rcases mem_insert.mp h with h1 | h2
                    · exact hyNeV h1
                    · rcases mem_union.mp h2 with h2c | h2w
                      · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h2c) hyD
                      · exact Finset.disjoint_left.mp hDDW hyD (hWXW h2w)),
                  card_insert_of_notMem (fun h => by
                    rcases mem_union.mp h with h2c | h2w
                    · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h2c) hvD
                    · exact Finset.disjoint_left.mp hDDW hvD (hWXW h2w)),
                  card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hWXW hDXW),
                  card_erase_of_mem hcCX, hWXc]
                have := card_pos.mpr ⟨c, hcCX⟩; omega
    | none =>
    dsimp only
    have hLargeSolo : ∀ c ∈ C_X \ Marks, degIn G V c = 5 → ∀ v ∈ P, G.Adj v c → degIn G C_X v ≠ 1 := fun c hc hc5 v hv hvc hv1 => by
      have hb := List.find?_eq_none.mp hRule2f c (List.mem_finRange c)
      simp only [decide_eq_true_eq, not_and] at hb
      exact hb hc hc5 ⟨v, hv, hvc, hv1⟩
    -- ==================== RULE 3: NONLARGE UNMARKED CENTER `c` (`deg_P(c) = 3`) WITH `≥ 2` SOLOS! ====================
    cases hRule3f : (List.finRange N).find? (fun c => decide (c ∈ C_X \ Marks ∧ degIn G V c ≤ 4 ∧ degIn G P c = 3 ∧
        2 ≤ (P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)).card)) with
    | some c =>
      dsimp only
      have hcSpec : c ∈ C_X \ Marks ∧ degIn G V c ≤ 4 ∧ degIn G P c = 3 ∧
          2 ≤ (P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)).card := by
        have := List.find?_some hRule3f; simpa using this
      obtain ⟨hcU, hcLe4, hcDegP3, hSolGe2⟩ := hcSpec
      have hcCX : c ∈ C_X := (mem_sdiff.mp hcU).1
      have hcHitS : 1 ≤ degIn G C_S c := by
        have h := (mem_sdiff.mp hcU).2; simp only [Marks, mem_filter, hcCX, true_and] at h; omega
      have hcDegV4 : degIn G V c = 4 := by
        have hsub : nbrsIn G C_S c ∪ nbrsIn G P c ⊆ nbrsIn G V c :=
          union_subset (fun z hz => (mem_nbrsIn G).mpr ⟨hCSv ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
            (fun z hz => (mem_nbrsIn G).mpr ⟨hDv (mem_sdiff.mp ((mem_nbrsIn G).mp hz).1).1, ((mem_nbrsIn G).mp hz).2⟩)
        have hdisj : Disjoint (nbrsIn G C_S c) (nbrsIn G P c) :=
          Finset.disjoint_left.mpr fun z h1 h2 => Finset.disjoint_left.mp hDSD ((mem_nbrsIn G).mp h1).1 (mem_sdiff.mp ((mem_nbrsIn G).mp h2).1).1
        have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj] at hle
        unfold degIn at hcHitS hcDegP3 hcLe4 ⊢; omega
      have hcNbrDeq : nbrsIn H D c = nbrsIn G P c := by
        ext z; simp only [mem_nbrsIn, P, mem_sdiff]
        constructor
        · rintro ⟨hzD, hcz⟩
          have hGcz : G.Adj c z := (hH_CX c hcCX z).mp hcz
          refine ⟨⟨hzD, fun hzI => ?_⟩, hGcz⟩
          have := (hIspec z hzI).2.2; have := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨hcCX, hGcz.symm⟩⟩; unfold degIn at *; omega
        · rintro ⟨⟨hzD, _⟩, hGcz⟩; exact ⟨hzD, (hH_CX c hcCX z).mpr hGcz⟩
      have hcDegHD3 : degIn H D c = 3 := by unfold degIn; rw [hcNbrDeq]; exact hcDegP3
      set Solos := P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)
      have hSolSub : Solos ⊆ nbrsIn H D c := fun y hy => by
        obtain ⟨hyP, hyc, _⟩ := mem_filter.mp hy
        exact (mem_nbrsIn H).mpr ⟨(mem_sdiff.mp hyP).1, (hH_CX c hcCX y).mpr hyc.symm⟩
      have hSolCard : Solos.card = 2 ∨ Solos.card = 3 := by
        have hle := card_le_card hSolSub; unfold degIn at hcDegHD3; omega
      by_cases hSolInd : ∀ a ∈ Solos, ∀ b ∈ Solos, ¬ H.Adj a b
      · rw [ite_eq_left hSolInd]
        have hTwoCase : Solos.card = 2 → ∀ z ∈ nbrsIn H D c, z ∉ Solos → degIn H D z ≤ 1 := by
          intro _ z hz hzNot
          have ⟨hzD, hcz⟩ := (mem_nbrsIn H).mp hz
          have hGcz : G.Adj c z := (hH_CX c hcCX z).mp hcz
          have hzP : z ∈ P := (mem_nbrsIn G).mp (hcNbrDeq ▸ hz) |>.1
          have hz4 : degIn G V z ≤ 4 := by have := hOre c (hCXv hcCX) z (hDv hzD) hGcz; omega
          have hzCXge2 : 2 ≤ degIn H C_X z := by
            have h1 := hHitC z hzP
            have hne1 : degIn G C_X z ≠ 1 := fun h1' => hzNot (mem_filter.mpr ⟨hzP, hGcz.symm, h1'⟩)
            have hEq : nbrsIn H C_X z = nbrsIn G C_X z := by
              ext x; simp only [mem_nbrsIn]
              exact ⟨fun ⟨hx, ha⟩ => ⟨hx, ((hH_CX x hx z).mp ha.symm).symm⟩, fun ⟨hx, ha⟩ => ⟨hx, ((hH_CX x hx z).mpr ha.symm).symm⟩⟩
            unfold degIn; rw [hEq]; unfold degIn at h1 hne1; omega
          have ⟨hCS1, hSumZ⟩ := hPspec z hzP; omega
        obtain ⟨v0, hv0S, w0, hw0S, hv0w0, P10, hP10sub, hP10c, hP10i, hP20i⟩ :=
          lem_solos H hDc hBip hD2 (Finset.disjoint_left.mp hDXD hcCX) (by omega) hSolSub hSolInd hSolCard hTwoCase
        have hOri0Some : (orientTwoColor H (insert c ((D.erase v0).erase w0)) (q + 1)).isSome = true := by
          have hsp := orientTwoColor_spec H (insert c ((D.erase v0).erase w0)) (q + 1)
          cases ho : orientTwoColor H (insert c ((D.erase v0).erase w0)) (q + 1) with
          | some _ => rfl
          | none => rw [ho] at hsp; exact (hsp ⟨P10, hP10sub, hP10c, hP10i, hP20i⟩).elim
        set v := ((List.finRange N).find? (fun v => decide (v ∈ Solos ∧ ∃ w ∈ Solos, v ≠ w ∧
          (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).isSome))).getD c
        have hvSpec : v ∈ Solos ∧ ∃ w ∈ Solos, v ≠ w ∧
            (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).isSome = true := by
          cases hvf : (List.finRange N).find? (fun v => decide (v ∈ Solos ∧ ∃ w ∈ Solos, v ≠ w ∧
              (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).isSome)) with
          | none =>
              have hb := List.find?_eq_none.mp hvf v0 (List.mem_finRange v0)
              simp only [decide_eq_true_eq] at hb
              exact (hb ⟨hv0S, w0, hw0S, hv0w0, hOri0Some⟩).elim
          | some v1 =>
              have hvEq : v = v1 := by dsimp only [v]; rw [hvf]; rfl
              rw [hvEq]; have hs := List.find?_some hvf; simpa using hs
        obtain ⟨hvSol, w1, hw1S, hvw1, hOri1Some⟩ := hvSpec
        set w := ((List.finRange N).find? (fun w => decide (w ∈ Solos ∧ v ≠ w ∧
          (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).isSome))).getD c
        have hwSpec : w ∈ Solos ∧ v ≠ w ∧
            (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).isSome = true := by
          cases hwf : (List.finRange N).find? (fun w => decide (w ∈ Solos ∧ v ≠ w ∧
              (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).isSome)) with
          | none =>
              have hb := List.find?_eq_none.mp hwf w1 (List.mem_finRange w1)
              simp only [decide_eq_true_eq] at hb
              exact (hb ⟨hw1S, hvw1, hOri1Some⟩).elim
          | some w2 =>
              have hwEq : w = w2 := by dsimp only [w]; rw [hwf]; rfl
              rw [hwEq]; have hs := List.find?_some hwf; simpa using hs
        obtain ⟨hwSol, hvw, hOriSome⟩ := hwSpec
        set U_D := insert c ((D.erase v).erase w)
        set P1 := (orientTwoColor H U_D (q + 1)).getD ∅
        have ⟨hP1sub, hP1c, hP1i, hP2i⟩ : P1 ⊆ U_D ∧ P1.card = q + 1 ∧ IsIndep H P1 ∧ IsIndep H (U_D \ P1) := by
          have hsp := orientTwoColor_spec H U_D (q + 1)
          cases ho : orientTwoColor H U_D (q + 1) with
          | none => rw [ho] at hOriSome; cases hOriSome
          | some P1' =>
              have hP1eq : P1 = P1' := by simp [P1, ho]
              rw [ho] at hsp; rw [hP1eq]; exact hsp
        set P2 := U_D \ P1
        have ⟨hvP, hvc, hv1⟩ := mem_filter.mp hvSol
        have ⟨hwP, hwc, hw1⟩ := mem_filter.mp hwSol
        have hvD : v ∈ D := (mem_sdiff.mp hvP).1
        have hwD : w ∈ D := (mem_sdiff.mp hwP).1
        have hUDc : U_D.card = 2 * (q + 1) := by
          have hcNotEr : c ∉ (D.erase v).erase w := fun h => Finset.disjoint_left.mp hDXD hcCX (mem_of_mem_erase (mem_of_mem_erase h))
          rw [card_insert_of_notMem hcNotEr, card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hwD⟩), card_erase_of_mem hvD, hDc]; omega
        have hP2c : P2.card = q + 1 := by rw [card_sdiff_of_subset hP1sub, hUDc, hP1c]; omega
        have hvNoCXer : ∀ z ∈ C_X.erase c, ¬ H.Adj v z := fun z hz hvz => by
          have hGvz : G.Adj v z := ((hH_CX z (mem_of_mem_erase hz) v).mp hvz.symm).symm
          exact (mem_erase.mp hz).1 (card_le_one.mp (by unfold degIn at hv1; omega)
            z ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, hGvz⟩) c ((mem_nbrsIn G).mpr ⟨hcCX, hvc⟩))
        have hwNoCXer : ∀ z ∈ C_X.erase c, ¬ H.Adj w z := fun z hz hwz => by
          have hGwz : G.Adj w z := ((hH_CX z (mem_of_mem_erase hz) w).mp hwz.symm).symm
          exact (mem_erase.mp hz).1 (card_le_one.mp (by unfold degIn at hw1; omega)
            z ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, hGwz⟩) c ((mem_nbrsIn G).mpr ⟨hcCX, hwc⟩))
        have hnaVW : ¬ H.Adj v w := hSolInd v hvSol w hwSol
        have hvW1 : degIn G W v ≤ 1 := by
          by_cases hpos : 0 < degIn G W v
          · obtain ⟨w0, hw0⟩ := card_pos.mp hpos
            have h2 := hWbound v hvP w0 ((mem_nbrsIn G).mp hw0).1 ((mem_nbrsIn G).mp hw0).2
            have hCX1 : 1 ≤ degIn H C_X v := card_pos.mpr ⟨c, (mem_nbrsIn H).mpr ⟨hcCX, hMono _ _ hvc⟩⟩
            omega
          · omega
        have hwW1 : degIn G W w ≤ 1 := by
          by_cases hpos : 0 < degIn G W w
          · obtain ⟨w0, hw0⟩ := card_pos.mp hpos
            have h2 := hWbound w hwP w0 ((mem_nbrsIn G).mp hw0).1 ((mem_nbrsIn G).mp hw0).2
            have hCX1 : 1 ≤ degIn H C_X w := card_pos.mpr ⟨c, (mem_nbrsIn H).mpr ⟨hcCX, hMono _ _ hwc⟩⟩
            omega
          · omega
        rcases hMode with ⟨hpX0, hpS1, hW0, _, hMne⟩ | ⟨hpX2, hpS2, _⟩
        · rw [ite_eq_left hpX0]
          dsimp only [TriCount4ResultOf]
          set m := ((List.finRange N).find? (fun x => decide (x ∈ Marks))).getD c
          have hm : m ∈ Marks := hPickMark c hMne
          have hmCX : m ∈ C_X := (mem_filter.mp hm).1
          have hmMissS : degIn G C_S m = 0 := (mem_filter.mp hm).2
          have hmc : m ≠ c := fun e => (mem_sdiff.mp hcU).2 (e ▸ hm)
          set A_S := insert m C_S
          set A_X := insert v (insert w ((C_X.erase c).erase m))
          have hASi : IsIndep H A_S := fun a ha b hb hab => by
            rcases mem_insert.mp ha with ham | ha' <;> rcases mem_insert.mp hb with hbm | hb'
            · rw [ham, hbm] at hab; exact H.loopless.irrefl _ hab
            · rw [ham] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', (hH_CX m hmCX b).mp hab⟩⟩; unfold degIn at hmMissS; omega
            · rw [hbm] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', (hH_CX m hmCX a).mp hab.symm⟩⟩; unfold degIn at hmMissS; omega
            · exact hCSiH a ha' b hb' hab
          have hAXi : IsIndep H A_X := fun a ha b hb hab => by
            rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb1
            · exact H.loopless.irrefl _ hab
            · rcases mem_insert.mp hb1 with rfl | hb2
              · exact hnaVW hab
              · exact hvNoCXer b (mem_of_mem_erase hb2) hab
            · rcases mem_insert.mp ha1 with rfl | ha2
              · exact hnaVW hab.symm
              · exact hvNoCXer a (mem_of_mem_erase ha2) hab.symm
            · rcases mem_insert.mp ha1 with rfl | ha2 <;> rcases mem_insert.mp hb1 with rfl | hb2
              · exact H.loopless.irrefl _ hab
              · exact hwNoCXer b (mem_of_mem_erase hb2) hab
              · exact hwNoCXer a (mem_of_mem_erase ha2) hab.symm
              · exact hCXiH a (mem_of_mem_erase (mem_of_mem_erase ha2)) b (mem_of_mem_erase (mem_of_mem_erase hb2)) hab
          have hUeq : A_S ∪ A_X ∪ P1 ∪ P2 = U := by
            rw [union_assoc (A_S ∪ A_X), union_sdiff_of_subset hP1sub]
            ext x; simp only [A_S, A_X, U_D, U, hW0, union_empty, mem_union, mem_insert, mem_erase]
            by_cases hxm : x = m; · subst x; simp [hmCX]
            · by_cases hxc : x = c; · subst x; simp [hcCX]
              · by_cases hxv : x = v; · subst x; simp [hvD]
                · by_cases hxw : x = w; · subst x; simp [hwD]
                  · simp [hxm, hxc, hxv, hxw]
          have hDSX' : Disjoint A_S A_X := Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases mem_insert.mp h1 with h1e | h1' <;> rcases mem_insert.mp h2 with h2e | h2'
            · rw [h1e] at h2e; exact Finset.disjoint_left.mp hDXD hmCX (h2e ▸ hvD)
            · rcases mem_insert.mp h2' with h2e2 | h2''
              · rw [h1e] at h2e2; exact Finset.disjoint_left.mp hDXD hmCX (h2e2 ▸ hwD)
              · exact (mem_erase.mp h2'').1 h1e
            · exact Finset.disjoint_left.mp hDSD h1' (h2e ▸ hvD)
            · rcases mem_insert.mp h2' with h2e2 | h2''
              · exact Finset.disjoint_left.mp hDSD h1' (h2e2 ▸ hwD)
              · exact Finset.disjoint_left.mp hDSX h1' (mem_of_mem_erase (mem_of_mem_erase h2''))
          have hQdisj : ∀ Q : Finset (Fin N), Q ⊆ U_D → Disjoint A_S Q ∧ Disjoint A_X Q := fun Q hQ =>
            ⟨Finset.disjoint_left.mpr fun x h1 h2 => by
              rcases mem_insert.mp (hQ h2) with rfl | hxE
              · rcases mem_insert.mp h1 with h1' | h1'
                · exact hmc h1'.symm
                · exact Finset.disjoint_left.mp hDSX h1' hcCX
              · have hxD := mem_of_mem_erase (mem_of_mem_erase hxE)
                rcases mem_insert.mp h1 with h1e | h1'
                · exact Finset.disjoint_left.mp hDXD hmCX (h1e ▸ hxD)
                · exact Finset.disjoint_left.mp hDSD h1' hxD,
             Finset.disjoint_left.mpr fun x h1 h2 => by
              rcases mem_insert.mp (hQ h2) with rfl | hxE
              · rcases mem_insert.mp h1 with h1e | h1'
                · exact Finset.disjoint_left.mp hDXD hcCX (h1e ▸ hvD)
                · rcases mem_insert.mp h1' with h1e2 | h1''
                  · exact Finset.disjoint_left.mp hDXD hcCX (h1e2 ▸ hwD)
                  · exact (mem_erase.mp (mem_of_mem_erase h1'')).1 rfl
              · rcases mem_insert.mp h1 with h1e | h1'
                · exact (mem_erase.mp (mem_of_mem_erase hxE)).1 h1e
                · rcases mem_insert.mp h1' with h1e2 | h1''
                  · exact (mem_erase.mp hxE).1 h1e2
                  · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase (mem_of_mem_erase h1'')) (mem_of_mem_erase (mem_of_mem_erase hxE))⟩
          obtain ⟨hDS1', hDX1'⟩ := hQdisj P1 hP1sub
          obtain ⟨hDS2', hDX2'⟩ := hQdisj P2 sdiff_subset
          have ⟨hgP, hgS, hgX, hg1, hg2⟩ := coloring_of_four_parts_gen_fn_spec H hSX hS1 hS2 hX1 hX2 h12
            hUeq hDSX' hDS1' hDS2' hDX1' hDX2' disjoint_sdiff_self_right hASi hAXi hP1i hP2i
          refine ⟨hgP, by rw [hgS]; exact subset_insert m C_S, ?_, ?_, by rw [hg1, hP1c], by rw [hg2, hP2c]⟩
          · rw [hgS, card_insert_of_notMem (Finset.disjoint_right.mp hDSX hmCX)]; omega
          · rw [hgX, card_insert_of_notMem (fun h => by
                rcases mem_insert.mp h with h1 | h2
                · exact hvw h1
                · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase (mem_of_mem_erase h2)) hvD),
              card_insert_of_notMem (fun h => Finset.disjoint_left.mp hDXD (mem_of_mem_erase (mem_of_mem_erase h)) hwD),
              card_erase_of_mem (mem_erase.mpr ⟨hmc, hmCX⟩), card_erase_of_mem hcCX]
            have hge2 : 2 ≤ C_X.card := one_lt_card.mpr ⟨m, hmCX, c, hcCX, hmc⟩
            omega
        · rw [ite_eq_right (by omega : pX ≠ 0)]
          dsimp only [TriCount4ResultOf]
          have hAvail : pX - 1 ≤ (W \ (nbrsIn G W v ∪ nbrsIn G W w)).card := by
            have hsub : nbrsIn G W v ∪ nbrsIn G W w ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
            have hle := card_union_le (nbrsIn G W v) (nbrsIn G W w)
            rw [card_sdiff_of_subset hsub]; unfold degIn at hvW1 hwW1; omega
          set WX := takeFinset (W \ (nbrsIn G W v ∪ nbrsIn G W w)) (pX - 1)
          have hWXsub : WX ⊆ W \ (nbrsIn G W v ∪ nbrsIn G W w) := takeFinset_subset _ _
          have hWXc : WX.card = pX - 1 := takeFinset_card hAvail
          have hWXW : WX ⊆ W := Subset.trans hWXsub sdiff_subset
          set WS := W \ WX
          have hWSc : WS.card = pS := by rw [card_sdiff_of_subset hWXW, hWXc]; omega
          set A_S := C_S ∪ WS
          set A_X := insert v (insert w (C_X.erase c ∪ WX))
          have hASi : IsIndep H A_S := hIndepUnion hCSiH (fun a ha b hb => hWiH a (sdiff_subset ha) b (sdiff_subset hb))
            fun a ha b hb h => (hWspec b (sdiff_subset hb)).2.1 a ha ((hH_CS a ha b).mp h).symm
          have hCXWi : IsIndep H (C_X.erase c ∪ WX) := hIndepUnion
            (fun a ha b hb => hCXiH a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
            (fun a ha b hb => hWiH a (hWXW ha) b (hWXW hb))
            fun a ha b hb h => (hWspec b (hWXW hb)).2.2 a (mem_of_mem_erase ha) ((hH_CX a (mem_of_mem_erase ha) b).mp h).symm
          have hAXi : IsIndep H A_X := fun a ha b hb hab => by
            rcases mem_insert.mp ha with hav | ha1 <;> rcases mem_insert.mp hb with hbv | hb1
            · rw [hav, hbv] at hab; exact H.loopless.irrefl _ hab
            · rw [hav] at hab
              rcases mem_insert.mp hb1 with hbw | hb2
              · rw [hbw] at hab; exact hnaVW hab
              · rcases mem_union.mp hb2 with h1 | h2
                · exact hvNoCXer b h1 hab
                · exact (mem_sdiff.mp (hWXsub h2)).2 (mem_union_left _ ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W b (hWXW h2) v).mp hab.symm).symm⟩))
            · rw [hbv] at hab
              rcases mem_insert.mp ha1 with haw | ha2
              · rw [haw] at hab; exact hnaVW hab.symm
              · rcases mem_union.mp ha2 with h1 | h2
                · exact hvNoCXer a h1 hab.symm
                · exact (mem_sdiff.mp (hWXsub h2)).2 (mem_union_left _ ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W a (hWXW h2) v).mp hab).symm⟩))
            · rcases mem_insert.mp ha1 with haw | ha2 <;> rcases mem_insert.mp hb1 with hbw | hb2
              · rw [haw, hbw] at hab; exact H.loopless.irrefl _ hab
              · rw [haw] at hab
                rcases mem_union.mp hb2 with h1 | h2
                · exact hwNoCXer b h1 hab
                · exact (mem_sdiff.mp (hWXsub h2)).2 (mem_union_right _ ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W b (hWXW h2) w).mp hab.symm).symm⟩))
              · rw [hbw] at hab
                rcases mem_union.mp ha2 with h1 | h2
                · exact hwNoCXer a h1 hab.symm
                · exact (mem_sdiff.mp (hWXsub h2)).2 (mem_union_right _ ((mem_nbrsIn G).mpr ⟨hWXW h2, ((hH_W a (hWXW h2) w).mp hab).symm⟩))
              · exact hCXWi a ha2 b hb2 hab
          have hUeq : A_S ∪ A_X ∪ P1 ∪ P2 = U := by
            have hW12 : WS ∪ WX = W := sdiff_union_of_subset hWXW
            rw [union_assoc (A_S ∪ A_X), union_sdiff_of_subset hP1sub]
            ext x; simp only [A_S, A_X, U_D, U, mem_union, mem_insert, mem_erase, ← hW12]
            by_cases hxc : x = c; · subst x; simp [hcCX]
            · by_cases hxv : x = v; · subst x; simp [hvD]
              · by_cases hxw : x = w; · subst x; simp [hwD]
                · simp [hxc, hxv, hxw]; tauto
          have hDSX' : Disjoint A_S A_X := Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_insert.mp h2 with rfl | h2'
            · exact Finset.disjoint_left.mp hDSD h1a hvD
            · rcases mem_insert.mp h2' with rfl | h2''
              · exact Finset.disjoint_left.mp hDSD h1a hwD
              · rcases mem_union.mp h2'' with h2c | h2w
                · exact Finset.disjoint_left.mp hDSX h1a (mem_of_mem_erase h2c)
                · exact Finset.disjoint_left.mp hDSW h1a (hWXW h2w)
            · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hvD
            · rcases mem_insert.mp h2' with rfl | h2''
              · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hwD
              · rcases mem_union.mp h2'' with h2c | h2w
                · exact Finset.disjoint_right.mp hDXW (sdiff_subset h1b) (mem_of_mem_erase h2c)
                · exact (mem_sdiff.mp h1b).2 h2w
          have hQdisj : ∀ Q : Finset (Fin N), Q ⊆ U_D → Disjoint A_S Q ∧ Disjoint A_X Q := fun Q hQ =>
            ⟨Finset.disjoint_left.mpr fun x h1 h2 => by
              rcases mem_insert.mp (hQ h2) with rfl | hxE
              · rcases mem_union.mp h1 with h1a | h1b
                · exact Finset.disjoint_left.mp hDSX h1a hcCX
                · exact Finset.disjoint_left.mp hDXW hcCX (sdiff_subset h1b)
              · have hxD := mem_of_mem_erase (mem_of_mem_erase hxE)
                rcases mem_union.mp h1 with h1a | h1b
                · exact Finset.disjoint_left.mp hDSD h1a hxD
                · exact Finset.disjoint_right.mp hDDW (sdiff_subset h1b) hxD,
             Finset.disjoint_left.mpr fun x h1 h2 => by
              rcases mem_insert.mp (hQ h2) with rfl | hxE
              · rcases mem_insert.mp h1 with h1e | h1'
                · exact Finset.disjoint_left.mp hDXD hcCX (h1e ▸ hvD)
                · rcases mem_insert.mp h1' with h1e2 | h1''
                  · exact Finset.disjoint_left.mp hDXD hcCX (h1e2 ▸ hwD)
                  · rcases mem_union.mp h1'' with h1c | h1w
                    · exact (mem_erase.mp h1c).1 rfl
                    · exact Finset.disjoint_left.mp hDXW hcCX (hWXW h1w)
              · rcases mem_insert.mp h1 with h1e | h1'
                · exact (mem_erase.mp (mem_of_mem_erase hxE)).1 h1e
                · rcases mem_insert.mp h1' with h1e2 | h1''
                  · exact (mem_erase.mp hxE).1 h1e2
                  · have hxD := mem_of_mem_erase (mem_of_mem_erase hxE)
                    rcases mem_union.mp h1'' with h1c | h1w
                    · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h1c) hxD
                    · exact Finset.disjoint_right.mp hDDW (hWXW h1w) hxD⟩
          obtain ⟨hDS1', hDX1'⟩ := hQdisj P1 hP1sub
          obtain ⟨hDS2', hDX2'⟩ := hQdisj P2 sdiff_subset
          have ⟨hgP, hgS, hgX, hg1, hg2⟩ := coloring_of_four_parts_gen_fn_spec H hSX hS1 hS2 hX1 hX2 h12
            hUeq hDSX' hDS1' hDS2' hDX1' hDX2' disjoint_sdiff_self_right hASi hAXi hP1i hP2i
          refine ⟨hgP, by rw [hgS]; exact subset_union_left, ?_, ?_, by rw [hg1, hP1c], by rw [hg2, hP2c]⟩
          · rw [hgS, card_union_of_disjoint (Disjoint.mono_right sdiff_subset hDSW), hWSc]; omega
          · rw [hgX, card_insert_of_notMem (fun h => by
                rcases mem_insert.mp h with h1 | h2
                · exact hvw h1
                · rcases mem_union.mp h2 with h2c | h2w
                  · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h2c) hvD
                  · exact Finset.disjoint_left.mp hDDW hvD (hWXW h2w)),
              card_insert_of_notMem (fun h => by
                rcases mem_union.mp h with h2c | h2w
                · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h2c) hwD
                · exact Finset.disjoint_left.mp hDDW hwD (hWXW h2w)),
              card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hWXW hDXW),
              card_erase_of_mem hcCX, hWXc]
            have := card_pos.mpr ⟨c, hcCX⟩; omega
      · -- Subcase 3b: `¬ IsIndep H Solos` → adjacent solo pair `v, w` at `c` → TRIANGLE REDUCTION + RECURSE + `liftTriangle_fn`!
        rw [ite_eq_right hSolInd]
        push Not at hSolInd
        obtain ⟨v0, hv0S, w0, hw0S, hvw0⟩ := hSolInd
        set v := ((List.finRange N).find? (fun v => decide (v ∈ Solos ∧ ∃ w ∈ Solos, H.Adj v w))).getD c
        have hvSpec : v ∈ Solos ∧ ∃ w ∈ Solos, H.Adj v w := by
          cases hvf : (List.finRange N).find? (fun v => decide (v ∈ Solos ∧ ∃ w ∈ Solos, H.Adj v w)) with
          | none =>
              have hb := List.find?_eq_none.mp hvf v0 (List.mem_finRange v0)
              simp only [decide_eq_true_eq] at hb
              exact (hb ⟨hv0S, w0, hw0S, hvw0⟩).elim
          | some v1 =>
              have hvEq : v = v1 := by dsimp only [v]; rw [hvf]; rfl
              rw [hvEq]; have hs := List.find?_some hvf; simpa using hs
        obtain ⟨hvSol, w1, hw1S, hvw1⟩ := hvSpec
        set w := ((List.finRange N).find? (fun w => decide (w ∈ Solos ∧ H.Adj v w))).getD c
        have hwSpec : w ∈ Solos ∧ H.Adj v w := by
          cases hwf : (List.finRange N).find? (fun w => decide (w ∈ Solos ∧ H.Adj v w)) with
          | none =>
              have hb := List.find?_eq_none.mp hwf w1 (List.mem_finRange w1)
              simp only [decide_eq_true_eq] at hb
              exact (hb ⟨hw1S, hvw1⟩).elim
          | some w2 =>
              have hwEq : w = w2 := by dsimp only [w]; rw [hwf]; rfl
              rw [hwEq]; have hs := List.find?_some hwf; simpa using hs
        obtain ⟨hwSol, hvwH⟩ := hwSpec
        have hvw : v ≠ w := H.ne_of_adj hvwH
        have ⟨hvP, hvc, hv1⟩ := mem_filter.mp hvSol
        have ⟨hwP, hwc, hw1⟩ := mem_filter.mp hwSol
        have hvD : v ∈ D := (mem_sdiff.mp hvP).1
        have hwD : w ∈ D := (mem_sdiff.mp hwP).1
        have hvLe4 : degIn G V v ≤ 4 := by have := hOre v (hDv hvD) c (hCXv hcCX) hvc; omega
        have hwLe4 : degIn G V w ≤ 4 := by have := hOre w (hDv hwD) c (hCXv hcCX) hwc; omega
        have hvW0 : degIn G W v = 0 := by
          by_contra hpos
          obtain ⟨w0, hw0⟩ := card_pos.mp (by unfold degIn at hpos; omega : 0 < (nbrsIn G W v).card)
          have h2 := hWbound v hvP w0 ((mem_nbrsIn G).mp hw0).1 ((mem_nbrsIn G).mp hw0).2
          have hCX1 : 1 ≤ degIn H C_X v := card_pos.mpr ⟨c, (mem_nbrsIn H).mpr ⟨hcCX, hMono _ _ hvc⟩⟩
          have hD1 : 1 ≤ degIn H D v := card_pos.mpr ⟨w, (mem_nbrsIn H).mpr ⟨hwD, hvwH⟩⟩
          omega
        have hwW0 : degIn G W w = 0 := by
          by_contra hpos
          obtain ⟨w0, hw0⟩ := card_pos.mp (by unfold degIn at hpos; omega : 0 < (nbrsIn G W w).card)
          have h2 := hWbound w hwP w0 ((mem_nbrsIn G).mp hw0).1 ((mem_nbrsIn G).mp hw0).2
          have hCX1 : 1 ≤ degIn H C_X w := card_pos.mpr ⟨c, (mem_nbrsIn H).mpr ⟨hcCX, hMono _ _ hwc⟩⟩
          have hD1 : 1 ≤ degIn H D w := card_pos.mpr ⟨v, (mem_nbrsIn H).mpr ⟨hvD, hvwH.symm⟩⟩
          omega
        set C_X' := C_X.erase c
        set D' := (D.erase v).erase w
        have hD'sub : D' ⊆ D := Subset.trans (erase_subset _ _) (erase_subset _ _)
        have hD'c : D'.card = 2 * q + 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hwD⟩), card_erase_of_mem hvD, hDc]; omega
        have hCX'c : C_X'.card + pX = q := by
          rw [card_erase_of_mem hcCX]; have := card_pos.mpr ⟨c, hcCX⟩; omega
        have hID' : I ⊆ D' := fun x hx =>
          mem_erase.mpr ⟨fun e => (mem_sdiff.mp hwP).2 (e ▸ hx), mem_erase.mpr ⟨fun e => (mem_sdiff.mp hvP).2 (e ▸ hx), hID hx⟩⟩
        have hLiftFrom : ∀ (H' : SimpleGraph (Fin N)) [DecidableRel H'.Adj],
            (∀ u1 u2, H.Adj u1 u2 → H'.Adj u1 u2) →
            (∀ x, x ∉ D' → ∀ y, H'.Adj x y ↔ H.Adj x y) →
            IsBipartiteOn H' D' →
            (∀ x ∈ D', degIn H' D' x ≤ degIn H D x) →
            (∀ x ∈ D', degIn H' D' x ≤ 2) →
            (∀ pv ∈ nbrsIn H D' v, ∀ pw ∈ nbrsIn H D' w, H'.Adj pv pw) →
            let subRes := triCount4_fn G V pX iS iX i1 i2 q H' C_S C_X' D' W I
            TriCount4ResultOf G H V C_S C_X D W I s (q + 1) pX iS iX i1 i2
              (match subRes with
                | TriOut4.eqCol g' => TriOut4.eqCol (liftTriangle_fn H (C_S ∪ C_X' ∪ D' ∪ W) c v w ![iX, i1, i2] g')
                | TriOut4.nearCol g' => TriOut4.nearCol (liftTriangle_fn H (C_S ∪ C_X' ∪ D' ∪ W) c v w ![iX, i1, i2] g')
                | TriOut4.fail => TriOut4.fail) := by
          intro H' _ hH'mono hH'out hH'bip hH'degLe hH'deg2 hH'port
          have hI_noEdge : ∀ x ∈ I, ∀ y, H'.Adj x y ↔ H.Adj x y := fun x hx y => by
            by_cases hyD' : y ∈ D'
            · have hx0H : degIn H D x = 0 := (hIspec x hx).1
              have hx0H' : degIn H' D' x = 0 := by have := hH'degLe x (hID' hx); omega
              constructor
              · intro hxy; have := card_pos.mpr ⟨y, (mem_nbrsIn H').mpr ⟨hyD', hxy⟩⟩; unfold degIn at hx0H'; omega
              · intro hxy; have := card_pos.mpr ⟨y, (mem_nbrsIn H).mpr ⟨hD'sub hyD', hxy⟩⟩; unfold degIn at hx0H; omega
            · exact ⟨fun h => (hH'out y hyD' x).mp h.symm |>.symm, fun h => (hH'out y hyD' x).mpr h.symm |>.symm⟩
          have hOut' : ∀ x ∈ C_S ∪ C_X' ∪ W ∪ I, ∀ y, H'.Adj x y ↔ G.Adj x y := fun x hx y => by
            rcases mem_union.mp hx with hx1 | hxI
            · have hxNotD' : x ∉ D' := fun hxD' => by
                rcases mem_union.mp hx1 with hx2 | hxW
                · rcases mem_union.mp hx2 with hxS | hxX
                  · exact Finset.disjoint_left.mp hDSD hxS (hD'sub hxD')
                  · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hxX) (hD'sub hxD')
                · exact Finset.disjoint_right.mp hDDW hxW (hD'sub hxD')
              have hxOld : x ∈ C_S ∪ C_X ∪ W ∪ I := by
                rcases mem_union.mp hx1 with hx2 | hxW
                · rcases mem_union.mp hx2 with hxS | hxX
                  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hxS))
                  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_of_mem_erase hxX)))
                · exact mem_union_left _ (mem_union_right _ hxW)
              exact (hH'out x hxNotD' y).trans (hOut x hxOld y)
            · exact (hI_noEdge x hxI y).trans (hOut x (mem_union_right _ hxI) y)
          have hMarksEq : C_X'.filter (fun x => degIn G C_S x = 0) = Marks := by
            ext x; simp only [C_X', Marks, mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun e => (mem_sdiff.mp hcU).2 (e ▸ mem_filter.mpr ⟨h1, h2⟩), h1⟩, h2⟩⟩
          have hDegD'eq : ∀ c' ∈ C_X', degIn G D' c' = degIn G D c' := fun c' hc' => by
            unfold degIn; congr 1; ext z; simp only [D', mem_nbrsIn, mem_erase]
            constructor
            · rintro ⟨⟨_, _, hzD⟩, h⟩; exact ⟨hzD, h⟩
            · rintro ⟨hzD, h⟩
              have hzw : z ≠ w := fun e => (mem_erase.mp hc').1 (card_le_one.mp (by unfold degIn at hw1; omega)
                c' ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', e ▸ h.symm⟩) c ((mem_nbrsIn G).mpr ⟨hcCX, hwc⟩))
              have hzv : z ≠ v := fun e => (mem_erase.mp hc').1 (card_le_one.mp (by unfold degIn at hv1; omega)
                c' ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hc', e ▸ h.symm⟩) c ((mem_nbrsIn G).mpr ⟨hcCX, hvc⟩))
              exact ⟨⟨hzw, hzv, hzD⟩, h⟩
          have hSt' : TriState4 G H' V C_S C_X' D' W I s q pS pX := by
            refine ⟨hCSv, Subset.trans (erase_subset _ _) hCXv, Subset.trans hD'sub hDv, hWv, hID',
              Disjoint.mono_right (erase_subset _ _) hDSX, Disjoint.mono_right hD'sub hDSD, hDSW,
              Disjoint.mono (erase_subset _ _) hD'sub hDXD, Disjoint.mono_left (erase_subset _ _) hDXW,
              Disjoint.mono_left hD'sub hDDW, hCSc, hCX'c, hD'c, hWc, ?_,
              hCSi, fun a ha b hb => hCXi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb), hWi,
              fun w' hw' => ⟨(hWspec w' hw').1, (hWspec w' hw').2.1, fun u hu => (hWspec w' hw').2.2 u (mem_of_mem_erase hu)⟩,
              fun u1 u2 h => hH'mono u1 u2 (hMono u1 u2 h), hOut', hH'bip, hH'deg2,
              fun y hy => ⟨by have := hH'degLe y (hID' hy); have := (hIspec y hy).1; omega, (hIspec y hy).2.1,
                by have := (degIn_mono G (erase_subset c C_X) y).trans (hIspec y hy).2.2.le; change degIn G (C_X.erase c) y = 0; omega⟩,
              fun y hy => ?_⟩
            · rcases hMode with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h1, h2, h3, h4, hMarksEq.symm ▸ h5⟩
              · exact Or.inr ⟨h1, h2, fun c' hc' => (hDegD'eq c' hc').symm ▸ h3 c' (mem_of_mem_erase hc')⟩
            · have hyP : y ∈ P := mem_sdiff.mpr ⟨hD'sub (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩
              refine ⟨(hPspec y hyP).1, ?_⟩
              have hCXle : degIn H' C_X' y ≤ degIn H C_X y := by
                have hsub : nbrsIn H' C_X' y ⊆ nbrsIn H C_X y := fun z hz => by
                  obtain ⟨hzX, hyz⟩ := (mem_nbrsIn H').mp hz
                  have hzOut : z ∉ D' := fun h => Finset.disjoint_left.mp hDXD (mem_of_mem_erase hzX) (hD'sub h)
                  exact (mem_nbrsIn H).mpr ⟨mem_of_mem_erase hzX, ((hH'out z hzOut y).mp hyz.symm).symm⟩
                exact card_le_card hsub
              have hDle := hH'degLe y (mem_sdiff.mp hy).1
              have hOld := (hPspec y hyP).2
              omega
          set U' := C_S ∪ C_X' ∪ D' ∪ W
          have hUeq : U = insert c (insert v (insert w U')) := by
            ext x; simp only [U, U', C_X', D', mem_union, mem_insert, mem_erase]
            by_cases hxc : x = c; · subst x; simp [hcCX]
            · by_cases hxv : x = v; · subst x; simp [hvD]
              · by_cases hxw : x = w; · subst x; simp [hwD]
                · simp [hxc, hxv, hxw]
          have hcNotU' : c ∉ U' := fun h => by
            rcases mem_union.mp h with h1 | hW
            · rcases mem_union.mp h1 with h2 | hD'
              · rcases mem_union.mp h2 with hS | hX'
                · exact Finset.disjoint_left.mp hDSX hS hcCX
                · exact (mem_erase.mp hX').1 rfl
              · exact Finset.disjoint_left.mp hDXD hcCX (hD'sub hD')
            · exact Finset.disjoint_left.mp hDXW hcCX hW
          have hvNotU' : v ∉ U' := fun h => by
            rcases mem_union.mp h with h1 | hW
            · rcases mem_union.mp h1 with h2 | hD'
              · rcases mem_union.mp h2 with hS | hX'
                · exact Finset.disjoint_left.mp hDSD hS hvD
                · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX') hvD
              · exact (mem_erase.mp (mem_of_mem_erase hD')).1 rfl
            · exact Finset.disjoint_left.mp hDDW hvD hW
          have hwNotU' : w ∉ U' := fun h => by
            rcases mem_union.mp h with h1 | hW
            · rcases mem_union.mp h1 with h2 | hD'
              · rcases mem_union.mp h2 with hS | hX'
                · exact Finset.disjoint_left.mp hDSD hS hwD
                · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX') hwD
              · exact (mem_erase.mp hD').1 rfl
            · exact Finset.disjoint_left.mp hDDW hwD hW
          have hcv : c ≠ v := fun e => Finset.disjoint_left.mp hDXD hcCX (e ▸ hvD)
          have hcw : c ≠ w := fun e => Finset.disjoint_left.mp hDXD hcCX (e ▸ hwD)
          let cols3 : Fin 3 → Fin 4 := ![iX, i1, i2]
          have hcolsInj : Function.Injective cols3 := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp [cols3] at hab ⊢ <;>
              first | exact (hX1 hab).elim | exact (hX1 hab.symm).elim |
                      exact (hX2 hab).elim | exact (hX2 hab.symm).elim |
                      exact (h12 hab).elim | exact (h12 hab.symm).elim
          have hiSNeCols : ∀ j : Fin 3, iS ≠ cols3 j := fun j => by
            fin_cases j; exact hSX; exact hS1; exact hS2
          have hDegLoc : ∀ (g' : Fin N → Fin 4), IsProperOn H' U' 4 g' → C_S ⊆ colorClassOn U' g' iS →
              ((nbrsIn H U' c).filter (fun u => ∃ k : Fin 3, g' u = cols3 k)).card ≤ 1 ∧
              ((nbrsIn H U' v).filter (fun u => ∃ k : Fin 3, g' u = cols3 k)).card ≤ 1 ∧
              ((nbrsIn H U' w).filter (fun u => ∃ k : Fin 3, g' u = cols3 k)).card ≤ 1 ∧
              ¬ (∃ k : Fin 3, (∃ pc ∈ nbrsIn H U' c, g' pc = cols3 k) ∧
                (∃ pv ∈ nbrsIn H U' v, g' pv = cols3 k) ∧ (∃ pw ∈ nbrsIn H U' w, g' pw = cols3 k)) := by
            intro g' hg'P hCSinS
            have hSubC : (nbrsIn H U' c).filter (fun u => ∃ k : Fin 3, g' u = cols3 k) ⊆ nbrsIn H D' c := fun u hu => by
              obtain ⟨huN, k, hgu⟩ := mem_filter.mp hu
              obtain ⟨huU', hcu⟩ := (mem_nbrsIn H).mp huN
              rcases mem_union.mp huU' with h1 | huW
              · rcases mem_union.mp h1 with h2 | huD'
                · rcases mem_union.mp h2 with huS | huX'
                  · exfalso; exact hiSNeCols k ((mem_filter.mp (hCSinS huS)).2.symm.trans hgu)
                  · exfalso; exact hCXiH c hcCX u (mem_of_mem_erase huX') hcu
                · exact (mem_nbrsIn H).mpr ⟨huD', hcu⟩
              · exfalso; exact (hWspec u huW).2.2 c hcCX ((hH_CX c hcCX u).mp hcu).symm
            have hSubV : (nbrsIn H U' v).filter (fun u => ∃ k : Fin 3, g' u = cols3 k) ⊆ nbrsIn H D' v := fun u hu => by
              obtain ⟨huN, k, hgu⟩ := mem_filter.mp hu
              obtain ⟨huU', hvu⟩ := (mem_nbrsIn H).mp huN
              rcases mem_union.mp huU' with h1 | huW
              · rcases mem_union.mp h1 with h2 | huD'
                · rcases mem_union.mp h2 with huS | huX'
                  · exfalso; exact hiSNeCols k ((mem_filter.mp (hCSinS huS)).2.symm.trans hgu)
                  · exfalso
                    have hGvu : G.Adj v u := ((hH_CX u (mem_of_mem_erase huX') v).mp hvu.symm).symm
                    exact (mem_erase.mp huX').1 (card_le_one.mp (by unfold degIn at hv1; omega)
                      u ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase huX', hGvu⟩) c ((mem_nbrsIn G).mpr ⟨hcCX, hvc⟩))
                · exact (mem_nbrsIn H).mpr ⟨huD', hvu⟩
              · exfalso
                have hGvu : G.Adj v u := ((hH_W u huW v).mp hvu.symm).symm
                have := card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨huW, hGvu⟩⟩; unfold degIn at hvW0; omega
            have hSubW : (nbrsIn H U' w).filter (fun u => ∃ k : Fin 3, g' u = cols3 k) ⊆ nbrsIn H D' w := fun u hu => by
              obtain ⟨huN, k, hgu⟩ := mem_filter.mp hu
              obtain ⟨huU', hwu⟩ := (mem_nbrsIn H).mp huN
              rcases mem_union.mp huU' with h1 | huW
              · rcases mem_union.mp h1 with h2 | huD'
                · rcases mem_union.mp h2 with huS | huX'
                  · exfalso; exact hiSNeCols k ((mem_filter.mp (hCSinS huS)).2.symm.trans hgu)
                  · exfalso
                    have hGwu : G.Adj w u := ((hH_CX u (mem_of_mem_erase huX') w).mp hwu.symm).symm
                    exact (mem_erase.mp huX').1 (card_le_one.mp (by unfold degIn at hw1; omega)
                      u ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase huX', hGwu⟩) c ((mem_nbrsIn G).mpr ⟨hcCX, hwc⟩))
                · exact (mem_nbrsIn H).mpr ⟨huD', hwu⟩
              · exfalso
                have hGwu : G.Adj w u := ((hH_W u huW w).mp hwu.symm).symm
                have := card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨huW, hGwu⟩⟩; unfold degIn at hwW0; omega
            have hcD'1 : (nbrsIn H D' c).card ≤ 1 := by
              have hsub : insert v (insert w (nbrsIn H D' c)) ⊆ nbrsIn H D c :=
                insert_subset ((mem_nbrsIn H).mpr ⟨hvD, (hH_CX c hcCX v).mpr hvc.symm⟩)
                  (insert_subset ((mem_nbrsIn H).mpr ⟨hwD, (hH_CX c hcCX w).mpr hwc.symm⟩)
                    (fun z hz => (mem_nbrsIn H).mpr ⟨hD'sub ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩))
              have hvNot : v ∉ insert w (nbrsIn H D' c) := fun h => by
                rcases mem_insert.mp h with h1 | h2
                · exact hvw h1
                · exact (mem_erase.mp (mem_of_mem_erase ((mem_nbrsIn H).mp h2).1)).1 rfl
              have hwNot : w ∉ nbrsIn H D' c := fun h => (mem_erase.mp ((mem_nbrsIn H).mp h).1).1 rfl
              have hle := card_le_card hsub
              rw [card_insert_of_notMem hvNot, card_insert_of_notMem hwNot] at hle
              unfold degIn at hcDegHD3; omega
            have hvD'1 : (nbrsIn H D' v).card ≤ 1 := by
              have hsub : insert w (nbrsIn H D' v) ⊆ nbrsIn H D v :=
                insert_subset ((mem_nbrsIn H).mpr ⟨hwD, hvwH⟩)
                  (fun z hz => (mem_nbrsIn H).mpr ⟨hD'sub ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩)
              have hwNot : w ∉ nbrsIn H D' v := fun h => (mem_erase.mp ((mem_nbrsIn H).mp h).1).1 rfl
              have hle := card_le_card hsub; rw [card_insert_of_notMem hwNot] at hle
              have := hD2 v hvD; unfold degIn at this; omega
            have hwD'1 : (nbrsIn H D' w).card ≤ 1 := by
              have hsub : insert v (nbrsIn H D' w) ⊆ nbrsIn H D w :=
                insert_subset ((mem_nbrsIn H).mpr ⟨hvD, hvwH.symm⟩)
                  (fun z hz => (mem_nbrsIn H).mpr ⟨hD'sub ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩)
              have hvNot : v ∉ nbrsIn H D' w := fun h => (mem_erase.mp (mem_of_mem_erase ((mem_nbrsIn H).mp h).1)).1 rfl
              have hle := card_le_card hsub; rw [card_insert_of_notMem hvNot] at hle
              have := hD2 w hwD; unfold degIn at this; omega
            refine ⟨(card_le_card hSubC).trans hcD'1, (card_le_card hSubV).trans hvD'1, (card_le_card hSubW).trans hwD'1, ?_⟩
            rintro ⟨k, _, ⟨pv, hpv, hgpv⟩, ⟨pw, hpw, hgpw⟩⟩
            have hpvD' : pv ∈ nbrsIn H D' v := hSubV (mem_filter.mpr ⟨hpv, ⟨k, hgpv⟩⟩)
            have hpwD' : pw ∈ nbrsIn H D' w := hSubW (mem_filter.mpr ⟨hpw, ⟨k, hgpw⟩⟩)
            exact hg'P pv ((mem_nbrsIn H).mp hpv).1 pw ((mem_nbrsIn H).mp hpw).1 (hH'port pv hpvD' pw hpwD') (hgpv.trans hgpw.symm)
          have hSub := ih H' C_S C_X' D' W I hSt'
          cases hsr : triCount4_fn G V pX iS iX i1 i2 q H' C_S C_X' D' W I with
          | eqCol g' =>
              rw [hsr] at hSub
              obtain ⟨hg'P, hCSinS, hSc, hXc, h1c, h2c⟩ := hSub
              have ⟨hdC, hdV, hdW, hNot3⟩ := hDegLoc g' hg'P hCSinS
              have hg'PH : IsProperOn H U' 4 g' := fun a ha b hb hab => hg'P a ha b hb (hH'mono a b hab)
              have ⟨hgP, _, _, hcards, hother⟩ := liftTriangle_fn_spec H hcNotU' hvNotU' hwNotU' hcv hcw hvw hcolsInj hg'PH hdC hdV hdW hNot3
              rw [← hUeq] at hgP hcards hother
              dsimp only [TriCount4ResultOf]
              have hc0 : cols3 0 = iX := rfl
              have hc1 : cols3 1 = i1 := rfl
              have hc2 : cols3 2 = i2 := rfl
              refine ⟨hgP, by rw [hother iS hiSNeCols]; exact hCSinS,
                by rw [hother iS hiSNeCols]; exact hSc,
                by have h0 := hcards 0; rw [hc0] at h0; rw [h0]; exact congrArg (· + 1) hXc,
                by have h1 := hcards 1; rw [hc1] at h1; rw [h1]; exact congrArg (· + 1) h1c,
                by have h2 := hcards 2; rw [hc2] at h2; rw [h2]; exact congrArg (· + 1) h2c⟩
          | nearCol g' =>
              rw [hsr] at hSub
              obtain ⟨hg'P, ⟨W_S, hWSsub, hSeq⟩, hSc, hXc, h1c, h2c, ⟨m0, hm0X, hm0Miss⟩,
                ⟨cL, hcLCX', hcL5, hcL12, hOther4⟩, hNoLargeLeft, hNoW12⟩ := hSub
              have hCSinS : C_S ⊆ colorClassOn U' g' iS := by rw [hSeq]; exact subset_union_left
              have ⟨hdC, hdV, hdW, hNot3⟩ := hDegLoc g' hg'P hCSinS
              have hg'PH : IsProperOn H U' 4 g' := fun a ha b hb hab => hg'P a ha b hb (hH'mono a b hab)
              have ⟨hgP, hgEqU', ⟨k0, k1, k2, _, _, _, hgc, hgv, hgw⟩, hcards, hother⟩ :=
                liftTriangle_fn_spec H hcNotU' hvNotU' hwNotU' hcv hcw hvw hcolsInj hg'PH hdC hdV hdW hNot3
              rw [← hUeq] at hgP hcards hother
              set g := liftTriangle_fn H U' c v w cols3 g'
              have hSeq' : colorClassOn U g iS = C_S ∪ W_S := (hother iS hiSNeCols).trans hSeq
              have hSubX : colorClassOn U' g' iX ⊆ colorClassOn U g iX := fun u hu =>
                mem_filter.mpr ⟨hUeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mp hu).1)),
                  (hgEqU' u (mem_filter.mp hu).1).trans (mem_filter.mp hu).2⟩
              have hSub12 : colorClassOn U' g' i1 ∪ colorClassOn U' g' i2 ⊆ colorClassOn U g i1 ∪ colorClassOn U g i2 := fun u hu => by
                rcases mem_union.mp hu with h1 | h2
                · exact mem_union_left _ (mem_filter.mpr ⟨hUeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mp h1).1)),
                    (hgEqU' u (mem_filter.mp h1).1).trans (mem_filter.mp h1).2⟩)
                · exact mem_union_right _ (mem_filter.mpr ⟨hUeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mp h2).1)),
                    (hgEqU' u (mem_filter.mp h2).1).trans (mem_filter.mp h2).2⟩)
              dsimp only [TriCount4ResultOf]
              have hc0 : cols3 0 = iX := rfl
              have hc1 : cols3 1 = i1 := rfl
              have hc2 : cols3 2 = i2 := rfl
              refine ⟨hgP, ⟨W_S, hWSsub, hSeq'⟩,
                by rw [hother iS hiSNeCols]; exact hSc,
                by have h0 := hcards 0; rw [hc0] at h0; rw [h0]; exact congrArg (· + 1) hXc,
                by have h1 := hcards 1; rw [hc1] at h1; rw [h1]; exact congrArg (· + 1) h1c,
                by have h2 := hcards 2; rw [hc2] at h2; rw [h2]; exact congrArg (· + 1) h2c,
                ⟨m0, hSubX hm0X, by rw [hother iS hiSNeCols]; exact hm0Miss⟩,
                ⟨cL, mem_of_mem_erase hcLCX', hcL5, hSub12 hcL12, fun x hxCX hx12 => ?_⟩,
                fun x hxD hx5 => ?_, fun w' hw' hw'12 => ?_⟩
              · by_cases hxc : x = c
                · exact Or.inr (hxc ▸ hcDegV4)
                · have hxU' : x ∈ U' := mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hxc, hxCX⟩)))
                  have hx12' : x ∈ colorClassOn U' g' i1 ∪ colorClassOn U' g' i2 := by
                    rcases mem_union.mp hx12 with h1 | h2
                    · exact mem_union_left _ (mem_filter.mpr ⟨hxU', (hgEqU' x hxU').symm.trans (mem_filter.mp h1).2⟩)
                    · exact mem_union_right _ (mem_filter.mpr ⟨hxU', (hgEqU' x hxU').symm.trans (mem_filter.mp h2).2⟩)
                  exact hOther4 x (mem_erase.mpr ⟨hxc, hxCX⟩) hx12'
              · have hxv : x ≠ v := fun e => by rw [e] at hx5; omega
                have hxw : x ≠ w := fun e => by rw [e] at hx5; omega
                exact hSub12 (hNoLargeLeft x (mem_erase.mpr ⟨hxw, mem_erase.mpr ⟨hxv, hxD⟩⟩) hx5)
              · have hw'U' : w' ∈ U' := mem_union_right _ hw'
                refine hNoW12 w' hw' ?_
                rcases mem_union.mp hw'12 with h1 | h2
                · exact mem_union_left _ (mem_filter.mpr ⟨hw'U', (hgEqU' w' hw'U').symm.trans (mem_filter.mp h1).2⟩)
                · exact mem_union_right _ (mem_filter.mpr ⟨hw'U', (hgEqU' w' hw'U').symm.trans (mem_filter.mp h2).2⟩)
          | fail =>
              rw [hsr] at hSub
              dsimp only [TriCount4ResultOf]
              rcases hSub with ⟨hpX0, hFree2, hNoMark⟩ | ⟨hpX2, hIge⟩
              · left
                refine ⟨hpX0, ?_, fun m hm y hy ⟨hym, hy1⟩ => ?_⟩
                · have hEqF : (C_X'.filter (fun x => degIn G C_S x = 0)).filter (fun x => degIn G D' x = 5) =
                      Marks.filter (fun x => degIn G D x = 5) := by
                    ext x; simp only [mem_filter, hMarksEq]
                    constructor
                    · rintro ⟨hxM, h5⟩
                      have hxCX' : x ∈ C_X' := mem_erase.mpr ⟨fun e => (mem_sdiff.mp hcU).2 (e ▸ hxM), (mem_filter.mp hxM).1⟩
                      exact ⟨hxM, (hDegD'eq x hxCX').symm.trans h5⟩
                    · rintro ⟨hxM, h5⟩
                      have hxCX' : x ∈ C_X' := mem_erase.mpr ⟨fun e => (mem_sdiff.mp hcU).2 (e ▸ hxM), (mem_filter.mp hxM).1⟩
                      exact ⟨hxM, (hDegD'eq x hxCX').trans h5⟩
                  rw [← hEqF]; exact hFree2
                · have hmc : m ≠ c := fun e => (mem_sdiff.mp hcU).2 (e ▸ hm)
                  have hmCX : m ∈ C_X := (mem_filter.mp hm).1
                  have hyNeV : y ≠ v := fun e => hmc (card_le_one.mp (by unfold degIn at hv1; omega)
                    m ((mem_nbrsIn G).mpr ⟨hmCX, e ▸ hym⟩) c ((mem_nbrsIn G).mpr ⟨hcCX, hvc⟩))
                  have hyNeW : y ≠ w := fun e => hmc (card_le_one.mp (by unfold degIn at hw1; omega)
                    m ((mem_nbrsIn G).mpr ⟨hmCX, e ▸ hym⟩) c ((mem_nbrsIn G).mpr ⟨hcCX, hwc⟩))
                  have hyD' : y ∈ D' := mem_erase.mpr ⟨hyNeW, mem_erase.mpr ⟨hyNeV, hy⟩⟩
                  have hyNotC : ¬ G.Adj y c := fun hyc => hmc (card_le_one.mp (by unfold degIn at hy1; omega)
                    m ((mem_nbrsIn G).mpr ⟨hmCX, hym⟩) c ((mem_nbrsIn G).mpr ⟨hcCX, hyc⟩))
                  have hy1' : degIn G C_X' y = 1 := by
                    have hEq : nbrsIn G C_X' y = nbrsIn G C_X y := by
                      ext z; simp only [C_X', mem_nbrsIn, mem_erase]
                      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun e => hyNotC (e ▸ h2), h1⟩, h2⟩⟩
                    unfold degIn; rw [hEq]; exact hy1
                  exact hNoMark m (hMarksEq.symm ▸ hm) y hyD' ⟨hym, hy1'⟩
              · exact Or.inr ⟨hpX2, hIge⟩
        cases hpvf : (List.finRange N).find? (fun x => decide (x ∈ nbrsIn H D' v)) with
        | none =>
            dsimp only
            exact hLiftFrom H (fun _ _ h => h) (fun _ _ _ => Iff.rfl) (isBipartiteOn_subset H hD'sub hBip)
              (fun x hx => degIn_mono H hD'sub x) (fun x hx => (degIn_mono H hD'sub x).trans (hD2 x (hD'sub hx)))
              (fun pv hpv _ _ => by have hb := List.find?_eq_none.mp hpvf pv (List.mem_finRange pv); simp [hpv] at hb)
        | some pv =>
            cases hpwf : (List.finRange N).find? (fun x => decide (x ∈ nbrsIn H D' w)) with
            | none =>
                dsimp only
                exact hLiftFrom H (fun _ _ h => h) (fun _ _ _ => Iff.rfl) (isBipartiteOn_subset H hD'sub hBip)
                  (fun x hx => degIn_mono H hD'sub x) (fun x hx => (degIn_mono H hD'sub x).trans (hD2 x (hD'sub hx)))
                  (fun _ _ pw hpw => by have hb := List.find?_eq_none.mp hpwf pw (List.mem_finRange pw); simp [hpw] at hb)
            | some pw =>
                dsimp only
                have hpv : pv ∈ nbrsIn H D' v := by have hs := List.find?_some hpvf; simpa using hs
                have hpw : pw ∈ nbrsIn H D' w := by have hs := List.find?_some hpwf; simpa using hs
                have hvD'1 : degIn H D' v ≤ 1 := by
                  have hsub : insert w (nbrsIn H D' v) ⊆ nbrsIn H D v :=
                    insert_subset ((mem_nbrsIn H).mpr ⟨hwD, hvwH⟩)
                      (fun z hz => (mem_nbrsIn H).mpr ⟨hD'sub ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩)
                  have hwNot : w ∉ nbrsIn H D' v := fun h => (mem_erase.mp ((mem_nbrsIn H).mp h).1).1 rfl
                  have hle := card_le_card hsub; rw [card_insert_of_notMem hwNot] at hle
                  have := hD2 v hvD; unfold degIn at this ⊢; omega
                have hwD'1 : degIn H D' w ≤ 1 := by
                  have hsub : insert v (nbrsIn H D' w) ⊆ nbrsIn H D w :=
                    insert_subset ((mem_nbrsIn H).mpr ⟨hvD, hvwH.symm⟩)
                      (fun z hz => (mem_nbrsIn H).mpr ⟨hD'sub ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩)
                  have hvNot : v ∉ nbrsIn H D' w := fun h => (mem_erase.mp (mem_of_mem_erase ((mem_nbrsIn H).mp h).1)).1 rfl
                  have hle := card_le_card hsub; rw [card_insert_of_notMem hvNot] at hle
                  have := hD2 w hwD; unfold degIn at this ⊢; omega
                obtain ⟨hne, h1, h2, h3, h4, h5⟩ := addEdge_bipartite_deg2 H hBip hD2 hvD hwD hvwH hpv hpw
                exact hLiftFrom (addEdge H pv pw) h1 h2 h3 h4 h5 (fun pv' hpv' pw' hpw' => by
                  have he1 : pv' = pv := card_le_one.mp (by unfold degIn at hvD'1; omega) pv' hpv' pv hpv
                  have he2 : pw' = pw := card_le_one.mp (by unfold degIn at hwD'1; omega) pw' hpw' pw hpw
                  rw [he1, he2]; exact Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩)
    | none =>
    dsimp only [TriCount4ResultOf]
    have hRule3 : ∀ c ∈ C_X \ Marks, degIn G V c ≤ 4 → degIn G P c = 3 →
        ¬ 2 ≤ (P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)).card := fun c hc hc4 hc3 h2 => by
      have hb := List.find?_eq_none.mp hRule3f c (List.mem_finRange c)
      simp only [decide_eq_true_eq, not_and] at hb
      exact hb hc hc4 hc3 h2
    have hDis := discharging_two_payer G (C := C_X) (D := D) (I := I) (Marks := Marks)
      (filter_subset _ _) hHitC
      (fun m hm => (degIn_mono G (Subset.trans sdiff_subset hDv) m).trans (hDeg5 m (hCXv (mem_filter.mp hm).1)))
      (fun m hm y hy ⟨hym, hy1⟩ => hMarkSolo m hm y hy hym hy1)
      (fun c hcU => by
        have hcCX : c ∈ C_X := (mem_sdiff.mp hcU).1
        have hcHitS : 1 ≤ degIn G C_S c := by
          have h := (mem_sdiff.mp hcU).2; simp only [Marks, mem_filter, hcCX, true_and] at h; omega
        have hsub : nbrsIn G C_S c ∪ nbrsIn G P c ⊆ nbrsIn G V c :=
          union_subset (fun z hz => (mem_nbrsIn G).mpr ⟨hCSv ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
            (fun z hz => (mem_nbrsIn G).mpr ⟨hDv (mem_sdiff.mp ((mem_nbrsIn G).mp hz).1).1, ((mem_nbrsIn G).mp hz).2⟩)
        have hdisj : Disjoint (nbrsIn G C_S c) (nbrsIn G P c) :=
          Finset.disjoint_left.mpr fun z h1 h2 => Finset.disjoint_left.mp hDSD ((mem_nbrsIn G).mp h1).1 (mem_sdiff.mp ((mem_nbrsIn G).mp h2).1).1
        have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj] at hle
        have h5 := hDeg5 c (hCXv hcCX)
        unfold degIn at h5 hcHitS
        have hle' : (nbrsIn G C_S c).card + (nbrsIn G (D \ I) c).card ≤ (nbrsIn G V c).card := hle
        refine ⟨by unfold degIn; omega, fun h4 y hy ⟨hyc, hy1⟩ => ?_, fun h3 => ?_⟩
        · have hc5 : degIn G V c = 5 := by unfold degIn at h4 ⊢; omega
          exact hLargeSolo c hcU hc5 y hy hyc hy1
        · by_cases hc5 : degIn G V c = 5
          · have h0 : ((D \ I).filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)).card = 0 := by
              rw [card_eq_zero]; ext y; simp only [mem_filter, notMem_empty, iff_false, not_and]
              intro hy hyc hy1; exact hLargeSolo c hcU hc5 y hy hyc hy1
            omega
          · have hcLe4 : degIn G V c ≤ 4 := by unfold degIn at hc5 ⊢; omega
            have hlt := hRule3 c hcU hcLe4 h3
            change (P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)).card ≤ 1
            omega)
    rcases hMode with ⟨hpX0, _, _, hI0, _⟩ | ⟨hpX2, _, hAllLe4⟩
    · left
      have hPeq : D \ I = D := by rw [hI0, sdiff_empty]
      rw [hPeq] at hDis
      have hFeq : Marks.filter (fun m => 5 ≤ degIn G D m) = Marks.filter (fun m => degIn G D m = 5) := by
        ext m; simp only [mem_filter]
        constructor
        · rintro ⟨hm, hge5⟩
          have hle5 := (degIn_mono G hDv m).trans (hDeg5 m (hCXv (mem_filter.mp hm).1))
          exact ⟨hm, by omega⟩
        · rintro ⟨hm, h5⟩; exact ⟨hm, by omega⟩
      rw [hFeq] at hDis
      have hMarkRefl : (C_X.filter (fun c => degIn G C_S c = 0)).filter (fun c => degIn G D c = 5) =
          Marks.filter (fun m => degIn G D m = 5) := rfl
      refine ⟨hpX0, by rw [hMarkRefl]; omega, fun m hm y hy ⟨hym, hy1⟩ =>
        hMarkSolo m hm y (show y ∈ P from by change y ∈ D \ I; rw [hPeq]; exact hy) hym hy1⟩
    · right
      have hZero : (Marks.filter (fun m => 5 ≤ degIn G (D \ I) m)).card = 0 := by
        rw [card_eq_zero]; ext m; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hm h5
        have hle := (degIn_mono G (show D \ I ⊆ D from sdiff_subset) m).trans (hAllLe4 m (mem_filter.mp hm).1)
        omega
      rw [hZero, add_zero, card_sdiff_of_subset hID] at hDis
      have hILeD : I.card ≤ D.card := card_le_card hID
      exact ⟨hpX2, by omega⟩

/-- **Section 8.9 Local Count at Four Colors (`triCount4`)**:
Handles BOTH the first count (`W = ∅, pX = 0`) and the reserve count (`W ≠ ∅, pX ≥ 2`),
including Rules 1, 2 (large-center operation), 3 (`lem_solos` and triangle reduction + `liftTriangle`),
and integer discharging on failure! -/
theorem triCount4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s pS pX : ℕ} {iS iX i1 i2 : Fin 4}
    (_hs : 1 ≤ s) (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSX : iS ≠ iX) (hS1 : iS ≠ i1) (hS2 : iS ≠ i2) (hX1 : iX ≠ i1) (hX2 : iX ≠ i2) (h12 : i1 ≠ i2) :
    ∀ (q : ℕ) (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
      (C_S C_X D W I : Finset (Fin N)),
      TriState4 G H V C_S C_X D W I s q pS pX →
      TriCount4Result G H V C_S C_X D W I s q pX iS iX i1 i2 := by
  intro q H _ C_S C_X D W I hSt
  have h := triCount4_fn_spec G _hs hOre hDeg5 hSX hS1 hS2 hX1 hX2 h12 q H C_S C_X D W I hSt
  cases hfn : triCount4_fn G V pX iS iX i1 i2 q H C_S C_X D W I with
  | eqCol g => rw [hfn] at h; exact Or.inl ⟨g, h⟩
  | nearCol g => rw [hfn] at h; exact Or.inr (Or.inl ⟨g, h⟩)
  | fail => rw [hfn] at h; exact Or.inr (Or.inr h)

/-! ### Part 3: Full `(r = 4, a = 2)` Solver under Unrestricted `Θ ≤ 8, Δ ≤ 5, IsAdmissibleOn G V 4` -/

/-- Computable selector of the 3 colors distinct from `iS`. -/
def otherThreeFin4_fn (iS : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  match iS.val with
  | 0 => (1, 2, 3)
  | 1 => (0, 2, 3)
  | 2 => (0, 1, 3)
  | _ => (0, 1, 2)

lemma otherThreeFin4_fn_spec (iS : Fin 4) :
    let (iX, i1, i2) := otherThreeFin4_fn iS
    iS ≠ iX ∧ iS ≠ i1 ∧ iS ≠ i2 ∧ iX ≠ i1 ∧ iX ≠ i2 ∧ i1 ≠ i2 := by
  fin_cases iS <;> decide

lemma otherThreeFin4 (iS : Fin 4) :
    ∃ iX i1 i2 : Fin 4, iS ≠ iX ∧ iS ≠ i1 ∧ iS ≠ i2 ∧ iX ≠ i1 ∧ iX ≠ i2 ∧ i1 ≠ i2 :=
  let t := otherThreeFin4_fn iS
  ⟨t.1, t.2.1, t.2.2, otherThreeFin4_fn_spec iS⟩

/-- Computable converter from a Near/Progress outcome of `triCount4_fn` on `U = V` to either an
exit coloring (`Sum.inl g'`) or a smaller-potential `(A_S, A_X)` state (`Sum.inr (A_S, A_X)`). -/
def near4_exit_or_drop_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (iS iX i1 : Fin 4) (g : Fin N → Fin 4) :
    (Fin N → Fin 4) ⊕ (Finset (Fin N) × Finset (Fin N)) :=
  let A_S := colorClassOn V g iS
  let A_X := colorClassOn V g iX
  let A_1 := colorClassOn V g i1
  let D' := V \ (A_S ∪ A_X)
  match (List.finRange N).find? (fun u => decide (u ∈ D' ∧ (degIn G A_S u = 0 ∨ degIn G A_X u = 0))) with
  | some u =>
      if u ∈ A_1 then
        if degIn G A_S u = 0 then Sum.inl (Function.update g u iS)
        else
          let m0 := ((List.finRange N).find? (fun m => decide (m ∈ A_X ∧ degIn G A_S m = 0))).getD u
          Sum.inl (Function.update (Function.update g m0 iS) u iX)
      else Sum.inl g
  | none => Sum.inr (A_S, A_X)

/-- Specification of `near4_exit_or_drop_fn`. -/
private lemma near4_exit_or_drop_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X C_S C_X D W : Finset (Fin N)} {s : ℕ} {iS iX i1 i2 : Fin 4} {g : Fin N → Fin 4}
    (hSX : iS ≠ iX) (hS1 : iS ≠ i1) (hS2 : iS ≠ i2) (hX1 : iX ≠ i1) (hX2 : iX ≠ i2) (h12 : i1 ≠ i2)
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (_hSt : TwoAccState4 G V s S X)
    (hDeq : D = V \ (S ∪ X))
    (hDle2 : ∀ u ∈ D, degIn G D u ≤ 2)
    (hDnil : star3Comps G D = [])
    (hUeq : C_S ∪ C_X ∪ D ∪ W = V)
    (hDisjXD : Disjoint C_X D)
    (hgP : IsProperOn G V 4 g)
    (hASsub : ∃ W_S ⊆ W, colorClassOn V g iS = C_S ∪ W_S)
    (hSc : (colorClassOn V g iS).card + 1 = s)
    (hXc : (colorClassOn V g iX).card = s)
    (h1c : (colorClassOn V g i1).card = s + 1)
    (h2c : (colorClassOn V g i2).card = s)
    (hMark : ∃ m0 ∈ colorClassOn V g iX, degIn G (colorClassOn V g iS) m0 = 0)
    (hLargeIn : ∃ cL ∈ C_X, degIn G V cL = 5 ∧ cL ∈ colorClassOn V g i1 ∪ colorClassOn V g i2 ∧
      ∀ x ∈ C_X, x ∈ colorClassOn V g i1 ∪ colorClassOn V g i2 → x = cL ∨ degIn G V x = 4)
    (hNoLargeLeft : ∀ x ∈ D, degIn G V x = 5 → x ∈ colorClassOn V g i1 ∪ colorClassOn V g i2)
    (hNoW12 : ∀ w ∈ W, w ∉ colorClassOn V g i1 ∪ colorClassOn V g i2) :
    match near4_exit_or_drop_fn G V iS iX i1 g with
    | Sum.inl g' => IsEqualOn G V 4 g' ∨
        ∃ iL : Fin 4, FixedPhase.Near G V g' s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g' iS).card
    | Sum.inr (A_S, A_X) => TwoAccState4 G V s A_S A_X ∧ IsBipartiteOn G (V \ (A_S ∪ A_X)) ∧
        cleanPotA2 G V A_S A_X < cleanPotA2 G V S X := by
  classical
  set A_S := colorClassOn V g iS
  set A_X := colorClassOn V g iX
  set A_1 := colorClassOn V g i1
  set A_2 := colorClassOn V g i2
  set D' := V \ (A_S ∪ A_X)
  have hD'eq : D' = A_1 ∪ A_2 := by
    ext x; simp only [D', A_S, A_X, A_1, A_2, colorClassOn, mem_sdiff, mem_union, mem_filter]
    constructor
    · rintro ⟨hxV, hnot⟩
      have hcov : g x = iS ∨ g x = iX ∨ g x = i1 ∨ g x = i2 := fin4_cover hSX hS1 hS2 hX1 hX2 h12 (g x)
      rcases hcov with h | h | h | h
      · exact (hnot (Or.inl ⟨hxV, h⟩)).elim
      · exact (hnot (Or.inr ⟨hxV, h⟩)).elim
      · exact Or.inl ⟨hxV, h⟩
      · exact Or.inr ⟨hxV, h⟩
    · rintro (⟨hxV, h1⟩ | ⟨hxV, h2⟩)
      · exact ⟨hxV, by rintro (⟨_, h⟩ | ⟨_, h⟩); exact hS1 (h.symm.trans h1); exact hX1 (h.symm.trans h1)⟩
      · exact ⟨hxV, by rintro (⟨_, h⟩ | ⟨_, h⟩); exact hS2 (h.symm.trans h2); exact hX2 (h.symm.trans h2)⟩
  have hIndOf : ∀ col : Fin 4, IsIndep G (colorClassOn V g col) := fun col a ha b hb hab =>
    hgP a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hDisjOf : ∀ c1 c2 : Fin 4, c1 ≠ c2 → Disjoint (colorClassOn V g c1) (colorClassOn V g c2) :=
    fun c1 c2 hne => Finset.disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hNear : FixedPhase.Near G V g s iS i1 :=
    ⟨hgP, hS1, hSc, h1c, fun j hjS hj1 => by
      have hcov : j = iS ∨ j = iX ∨ j = i1 ∨ j = i2 := fin4_cover hSX hS1 hS2 hX1 hX2 h12 j
      rcases hcov with rfl | rfl | rfl | rfl
      · exact (hjS rfl).elim
      · exact hXc
      · exact (hj1 rfl).elim
      · exact h2c⟩
  obtain ⟨m0raw, hm0rawX, hm0rawS⟩ := hMark
  unfold near4_exit_or_drop_fn
  dsimp only
  cases huf : (List.finRange N).find? (fun u => decide (u ∈ D' ∧ (degIn G A_S u = 0 ∨ degIn G A_X u = 0))) with
  | some u =>
    dsimp only
    have huSpec : u ∈ D' ∧ (degIn G A_S u = 0 ∨ degIn G A_X u = 0) := by
      have hs := List.find?_some huf; simpa using hs
    obtain ⟨huD', huM⟩ := huSpec
    by_cases hu1 : u ∈ A_1
    · rw [ite_eq_left hu1]
      have huV : u ∈ V := (mem_filter.mp hu1).1
      by_cases huMissS : degIn G A_S u = 0
      · rw [ite_eq_left huMissS]
        dsimp only
        set g' : Fin N → Fin 4 := Function.update g u iS
        have hS' : colorClassOn V g' iS = insert u A_S := by
          ext x; simp only [colorClassOn, mem_filter, mem_insert, g', Function.update, A_S]
          by_cases hxu : x = u; · subst x; simp [huV]
          · simp [hxu]
        have hX' : colorClassOn V g' iX = A_X := by
          ext x; simp only [colorClassOn, mem_filter, g', Function.update, A_X]
          by_cases hxu : x = u
          · subst x; simp [hSX, show g u ≠ iX from fun e => hX1 ((mem_filter.mp hu1).2.symm.trans e).symm]
          · simp [hxu]
        have h1' : colorClassOn V g' i1 = A_1.erase u := by
          ext x; simp only [colorClassOn, mem_filter, mem_erase, g', Function.update, A_1]
          by_cases hxu : x = u; · subst x; simp [hS1]
          · simp [hxu]
        have h2' : colorClassOn V g' i2 = A_2 := by
          ext x; simp only [colorClassOn, mem_filter, g', Function.update, A_2]
          by_cases hxu : x = u
          · subst x; simp [hS2, show g u ≠ i2 from fun e => h12 ((mem_filter.mp hu1).2.symm.trans e)]
          · simp [hxu]
        have huNotS : u ∉ A_S := Finset.disjoint_right.mp (hDisjOf iS i1 hS1) hu1
        have hprop' : IsProperOn G V 4 g' := proper_of_indep_classes' G V g' fun col => by
          have hcov : col = iS ∨ col = iX ∨ col = i1 ∨ col = i2 := fin4_cover hSX hS1 hS2 hX1 hX2 h12 col
          rcases hcov with hcol | hcol | hcol | hcol
          · rw [hcol, hS']; intro a ha b hb hab
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact G.loopless.irrefl _ hab
            · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at huMissS; omega
            · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at huMissS; omega
            · exact hIndOf iS a ha' b hb' hab
          · rw [hcol, hX']; exact hIndOf iX
          · rw [hcol, h1']; exact fun a ha b hb => hIndOf i1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
          · rw [hcol, h2']; exact hIndOf i2
        have hcs : ∀ col : Fin 4, (colorClassOn V g' col).card = s := fun col => by
          have hcov : col = iS ∨ col = iX ∨ col = i1 ∨ col = i2 := fin4_cover hSX hS1 hS2 hX1 hX2 h12 col
          rcases hcov with hcol | hcol | hcol | hcol
          · rw [hcol, hS', card_insert_of_notMem huNotS]; omega
          · rw [hcol, hX']; exact hXc
          · rw [hcol, h1', card_erase_of_mem hu1]; omega
          · rw [hcol, h2']; exact h2c
        exact Or.inl ⟨hprop', fun a b => by rw [hcs a, hcs b]⟩
      · rw [ite_eq_right huMissS]
        dsimp only
        have huMissX : degIn G A_X u = 0 := huM.resolve_left huMissS
        set m0 := ((List.finRange N).find? (fun m => decide (m ∈ A_X ∧ degIn G A_S m = 0))).getD u
        have ⟨hm0X, hm0MissS⟩ : m0 ∈ A_X ∧ degIn G A_S m0 = 0 := by
          cases hmf : (List.finRange N).find? (fun m => decide (m ∈ A_X ∧ degIn G A_S m = 0)) with
          | none =>
              have hb := List.find?_eq_none.mp hmf m0raw (List.mem_finRange m0raw)
              simp [hm0rawX, hm0rawS] at hb
          | some m1 =>
              have hmEq : m0 = m1 := by dsimp only [m0]; rw [hmf]; rfl
              rw [hmEq]; have hs := List.find?_some hmf; simpa using hs
        have hm0V : m0 ∈ V := (mem_filter.mp hm0X).1
        have hum0 : u ≠ m0 := fun e => Finset.disjoint_left.mp (hDisjOf iX i1 hX1) (e ▸ hm0X) hu1
        set g' : Fin N → Fin 4 := Function.update (Function.update g m0 iS) u iX
        have hS' : colorClassOn V g' iS = insert m0 A_S := by
          ext x; simp only [colorClassOn, mem_filter, mem_insert, g', Function.update, A_S]
          by_cases hxu : x = u
          · subst x; simp [hSX.symm, hum0, show g u ≠ iS from fun e => hS1 ((mem_filter.mp hu1).2.symm.trans e).symm]
          · by_cases hxm : x = m0; · subst x; simp [hxu, hm0V]
            · simp [hxu, hxm]
        have hX' : colorClassOn V g' iX = insert u (A_X.erase m0) := by
          ext x; simp only [colorClassOn, mem_filter, mem_insert, mem_erase, g', Function.update, A_X]
          by_cases hxu : x = u; · subst x; simp [huV]
          · by_cases hxm : x = m0; · subst x; simp [hxu, hSX]
            · simp [hxu, hxm]
        have h1' : colorClassOn V g' i1 = A_1.erase u := by
          ext x; simp only [colorClassOn, mem_filter, mem_erase, g', Function.update, A_1]
          by_cases hxu : x = u; · subst x; simp [hX1]
          · by_cases hxm : x = m0
            · subst x; simp [hxu, hS1, show g m0 ≠ i1 from fun e => hX1 ((mem_filter.mp hm0X).2.symm.trans e)]
            · simp [hxu, hxm]
        have h2' : colorClassOn V g' i2 = A_2 := by
          ext x; simp only [colorClassOn, mem_filter, g', Function.update, A_2]
          by_cases hxu : x = u
          · subst x; simp [hX2, show g u ≠ i2 from fun e => h12 ((mem_filter.mp hu1).2.symm.trans e)]
          · by_cases hxm : x = m0
            · subst x; simp [hxu, hS2, show g m0 ≠ i2 from fun e => hX2 ((mem_filter.mp hm0X).2.symm.trans e)]
            · simp [hxu, hxm]
        have hm0NotS : m0 ∉ A_S := Finset.disjoint_right.mp (hDisjOf iS iX hSX) hm0X
        have huNotX : u ∉ A_X.erase m0 := fun h => Finset.disjoint_left.mp (hDisjOf iX i1 hX1) (mem_of_mem_erase h) hu1
        have hprop' : IsProperOn G V 4 g' := proper_of_indep_classes' G V g' fun col => by
          have hcov : col = iS ∨ col = iX ∨ col = i1 ∨ col = i2 := fin4_cover hSX hS1 hS2 hX1 hX2 h12 col
          rcases hcov with hcol | hcol | hcol | hcol
          · rw [hcol, hS']; intro a ha b hb hab
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact G.loopless.irrefl _ hab
            · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hm0MissS; omega
            · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hm0MissS; omega
            · exact hIndOf iS a ha' b hb' hab
          · rw [hcol, hX']; intro a ha b hb hab
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact G.loopless.irrefl _ hab
            · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hb', hab⟩⟩; unfold degIn at huMissX; omega
            · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ha', hab.symm⟩⟩; unfold degIn at huMissX; omega
            · exact hIndOf iX a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
          · rw [hcol, h1']; exact fun a ha b hb => hIndOf i1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
          · rw [hcol, h2']; exact hIndOf i2
        have hcs : ∀ col : Fin 4, (colorClassOn V g' col).card = s := fun col => by
          have hcov : col = iS ∨ col = iX ∨ col = i1 ∨ col = i2 := fin4_cover hSX hS1 hS2 hX1 hX2 h12 col
          rcases hcov with hcol | hcol | hcol | hcol
          · rw [hcol, hS', card_insert_of_notMem hm0NotS]; omega
          · rw [hcol, hX', card_insert_of_notMem huNotX, card_erase_of_mem hm0X]; omega
          · rw [hcol, h1', card_erase_of_mem hu1]; omega
          · rw [hcol, h2']; exact h2c
        exact Or.inl ⟨hprop', fun a b => by rw [hcs a, hcs b]⟩
    · rw [ite_eq_right hu1]
      dsimp only
      have hu2 : u ∈ A_2 := (mem_union.mp (hD'eq ▸ huD')).resolve_left hu1
      set Acc := accessibleClasses G V 4 g iS
      have hSpec := accessibleClasses_spec G V 4 g iS
      have hiSAcc : iS ∈ Acc := hSpec.1
      have hiXAcc : iX ∈ Acc := by
        by_contra hnot
        obtain ⟨w, hwS, hmw⟩ := hSpec.2.1 iX hnot iS hiSAcc m0raw hm0rawX
        have := card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hwS, hmw⟩⟩
        have h0 : degIn G (colorClassOn V g iS) m0raw = 0 := hm0rawS
        unfold degIn at h0; omega
      have hi2Acc : i2 ∈ Acc := by
        by_contra hnot
        rcases huM with huMissS | huMissX
        · obtain ⟨w, hwS, huw⟩ := hSpec.2.1 i2 hnot iS hiSAcc u hu2
          have := card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hwS, huw⟩⟩
          have h0 : degIn G (colorClassOn V g iS) u = 0 := huMissS
          unfold degIn at h0; omega
        · obtain ⟨w, hwX, huw⟩ := hSpec.2.1 i2 hnot iX hiXAcc u hu2
          have := card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hwX, huw⟩⟩
          have h0 : degIn G (colorClassOn V g iX) u = 0 := huMissX
          unfold degIn at h0; omega
      have hsub : ({iS, iX, i2} : Finset (Fin 4)) ⊆ Acc :=
        insert_subset hiSAcc (insert_subset hiXAcc (singleton_subset_iff.mpr hi2Acc))
      have h3 : ({iS, iX, i2} : Finset (Fin 4)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hSX, hS2]), card_pair hX2]
      exact Or.inr ⟨i1, hNear, h3 ▸ card_le_card hsub⟩
  | none =>
    dsimp only
    have hMiss : ∀ u ∈ D', degIn G A_S u ≠ 0 ∧ degIn G A_X u ≠ 0 := fun u hu => by
      have hb := List.find?_eq_none.mp huf u (List.mem_finRange u)
      simp only [decide_eq_true_eq, not_and, not_or] at hb
      exact hb hu
    have hSt' : TwoAccState4 G V s A_S A_X :=
      ⟨filter_subset _ _, filter_subset _ _, hDisjOf iS iX hSX, hSc, hXc, hIndOf iS, hIndOf iX,
        ⟨m0raw, hm0rawX, hm0rawS⟩, fun u hu => ⟨by have := (hMiss u hu).1; omega, by have := (hMiss u hu).2; omega⟩⟩
    have hBip' : IsBipartiteOn G D' := by
      refine ⟨A_1, hD'eq.symm ▸ subset_union_left, hIndOf i1, ?_⟩
      have hEq : D' \ A_1 = A_2 := by
        rw [hD'eq]; ext x; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn, fun h => ⟨Or.inr h, Finset.disjoint_right.mp (hDisjOf i1 i2 h12) h⟩⟩
      rw [hEq]; exact hIndOf i2
    obtain ⟨cL, hcLCX, hcL5, hcL12, hOther4⟩ := hLargeIn
    have hLargeSub : insert cL (largePayersA2 G V S X) ⊆ largePayersA2 G V A_S A_X := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxOld
      · exact mem_filter.mpr ⟨show x ∈ D' by rw [hD'eq]; exact hcL12, hcL5⟩
      · obtain ⟨hxD, hx5⟩ := mem_filter.mp hxOld
        exact mem_filter.mpr ⟨show x ∈ D' by rw [hD'eq]; exact hNoLargeLeft x (hDeq.symm ▸ hxD) hx5, hx5⟩
    have hcLNotOld : cL ∉ largePayersA2 G V S X := fun h =>
      Finset.disjoint_left.mp hDisjXD hcLCX (hDeq ▸ (mem_filter.mp h).1)
    have hLargeGt : (largePayersA2 G V S X).card + 1 ≤ (largePayersA2 G V A_S A_X).card := by
      have := card_le_card hLargeSub; rw [card_insert_of_notMem hcLNotOld] at this; exact this
    have hLargeLeV : (largePayersA2 G V A_S A_X).card ≤ V.card :=
      card_le_card (Subset.trans (filter_subset _ _) sdiff_subset)
    obtain ⟨W_S, _, hASeq⟩ := hASsub
    have hD'subCXD : D' ⊆ C_X ∪ D := fun x hx => by
      have hxU : x ∈ C_S ∪ C_X ∪ D ∪ W := hUeq.symm ▸ (mem_sdiff.mp hx).1
      rcases mem_union.mp hxU with hx3 | hxW
      · rcases mem_union.mp hx3 with hx2 | hxD
        · rcases mem_union.mp hx2 with hxCS | hxCX
          · exact ((mem_sdiff.mp hx).2 (mem_union_left _ (hASeq.symm ▸ mem_union_left _ hxCS))).elim
          · exact mem_union_left _ hxCX
        · exact mem_union_right _ hxD
      · exact (hNoW12 x hxW (hD'eq ▸ hx)).elim
    have hEveryStarHasCL : ∀ Q ∈ star3Comps G D', cL ∈ Q := fun Q hQ => by
      have hss' := star3Comps_spec G hOre hDeg5 hSt'
      obtain ⟨_, hQD', ⟨_, z, hzQ, hz3, _, _⟩, _⟩ := hss'.1 Q hQ
      have hzD'3 : degIn G D' z = 3 := by
        have h1 : degIn G Q z ≤ degIn G D' z := degIn_mono G hQD' z
        have h2 : degIn G D' z ≤ 3 := (twoAcc_degD_le3 G hOre hDeg5 hSt').1 z (hQD' hzQ)
        omega
      obtain ⟨hz5, _, _, hlSpec⟩ := (twoAcc_degD_le3 G hOre hDeg5 hSt').2 z (hQD' hzQ) hzD'3
      rcases mem_union.mp (hD'subCXD (hQD' hzQ)) with hzCX | hzD
      · rcases hOther4 z hzCX (hD'eq ▸ hQD' hzQ) with rfl | hz4
        · exact hzQ
        · omega
      · exfalso
        have hsub : nbrsIn G D' z ⊆ nbrsIn G D z := fun l hl => by
          obtain ⟨hlD', hzl⟩ := (mem_nbrsIn G).mp hl
          have hl3 := (hlSpec l hl).1
          rcases mem_union.mp (hD'subCXD hlD') with hlCX | hlD
          · rcases hOther4 l hlCX (hD'eq ▸ hlD') with rfl | hl4 <;> omega
          · exact (mem_nbrsIn G).mpr ⟨hlD, hzl⟩
        have hle := card_le_card hsub
        have hz2 := hDle2 z hzD
        unfold degIn at hzD'3 hz2; omega
    have hStarLe1 : (star3Comps G D').length ≤ 1 := by
      have hpw := (star3Comps_spec G hOre hDeg5 hSt').2.2.2.1
      cases hL : star3Comps G D' with
      | nil => simp
      | cons Q1 tl =>
        cases tl with
        | nil => simp
        | cons Q2 rest =>
          exfalso
          have h1 : Q1 ∈ star3Comps G D' := hL ▸ List.mem_cons_self
          have h2 : Q2 ∈ star3Comps G D' := hL ▸ List.mem_cons_of_mem Q1 List.mem_cons_self
          have hdisj : Disjoint Q1 Q2 := (List.pairwise_cons.mp (hL ▸ hpw)).1 Q2 List.mem_cons_self
          exact Finset.disjoint_left.mp hdisj (hEveryStarHasCL Q1 h1) (hEveryStarHasCL Q2 h2)
    refine ⟨hSt', hBip', ?_⟩
    unfold cleanPotA2
    change 2 * (V.card - (largePayersA2 G V A_S A_X).card) + (star3Comps G D').length <
      2 * (V.card - (largePayersA2 G V S X).card) + (star3Comps G (V \ (S ∪ X))).length
    rw [← hDeq, hDnil, List.length_nil]
    omega

/-- Computable loop for the Section 8.9 `(r = 4, a = 2)` solver. -/
def solveTwoAccFourOre_loop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (iS : Fin 4) :
    ℕ → Finset (Fin N) → Finset (Fin N) → Fin N → Fin 4
  | 0, _, _ => fun _ => iS
  | k + 1, S, X =>
      let (iX, i1, i2) := otherThreeFin4_fn iS
      let D := V \ (S ∪ X)
      if !(star3Comps G D).isEmpty then
        match cleanEpochFourA2_fn G V S X s iS with
        | Sum.inl g => g
        | Sum.inr X' => solveTwoAccFourOre_loop G V s iS k S X'
      else
        match triCount4_fn G V 0 iS iX i1 i2 s G S X D ∅ ∅ with
        | TriOut4.eqCol g => g
        | TriOut4.nearCol g =>
            match near4_exit_or_drop_fn G V iS iX i1 g with
            | Sum.inl g' => g'
            | Sum.inr (A_S, A_X) => solveTwoAccFourOre_loop G V s iS k A_S A_X
        | TriOut4.fail =>
            let FreeX := X.filter (fun c => degIn G D c = 5)
            match (List.finRange N).find? (fun f => decide (f ∈ FreeX)) with
            | none => fun _ => iS
            | some f =>
                let S2 := X.erase f
                let X2 := insert f S
                match triCount4_fn G V 0 iS iX i1 i2 s G S2 X2 D ∅ ∅ with
                | TriOut4.eqCol g => g
                | TriOut4.nearCol g =>
                    match near4_exit_or_drop_fn G V iS iX i1 g with
                    | Sum.inl g' => g'
                    | Sum.inr (A_S, A_X) => solveTwoAccFourOre_loop G V s iS k A_S A_X
                | TriOut4.fail =>
                    let FreeS := S.filter (fun c => degIn G D c = 5)
                    let W := FreeS ∪ FreeX
                    let C_S := S \ FreeS
                    let C_X := X \ FreeX
                    let pS := FreeS.card + 1
                    let pX := FreeX.card
                    match (List.finRange N).find? (fun u => decide (u ∈ D ∧ degIn G C_S u = 0 ∧ pS - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card)) with
                    | some u =>
                        let W_S := takeFinset (W.filter (fun w => ¬ G.Adj u w)) (pS - 1)
                        let W_X := W \ W_S
                        let P1 := colorClassOn (D.erase u) (balanceTwo G (D.erase u) s) 0
                        let P2 := (D.erase u) \ P1
                        coloring_of_four_parts_fn (insert u (C_S ∪ W_S)) (C_X ∪ W_X) P1 P2 iS iX i1 i2
                    | none =>
                    match (List.finRange N).find? (fun u => decide (u ∈ D ∧ degIn G C_X u = 0 ∧ pX - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card)) with
                    | some u =>
                        let W_X := takeFinset (W.filter (fun w => ¬ G.Adj u w)) (pX - 1)
                        let W_S := W \ W_X
                        let P1 := colorClassOn (D.erase u) (balanceTwo G (D.erase u) s) 0
                        let P2 := (D.erase u) \ P1
                        coloring_of_four_parts_fn (C_S ∪ W_S) (insert u (C_X ∪ W_X)) P1 P2 iS iX i1 i2
                    | none =>
                        let I := D.filter (fun u => degIn G C_S u = 0 ∨ degIn G C_X u = 0)
                        match triCount4_fn G V pX iS iX i1 i2 s G C_S C_X D W I with
                        | TriOut4.eqCol g => g
                        | TriOut4.nearCol g =>
                            match near4_exit_or_drop_fn G V iS iX i1 g with
                            | Sum.inl g' => g'
                            | Sum.inr (A_S, A_X) => solveTwoAccFourOre_loop G V s iS k A_S A_X
                        | TriOut4.fail => fun _ => iS

/-- Computable Section 8.9 `(r = 4, a = 2)` solver. -/
def solveTwoAccFourOre_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S0 X0 : Finset (Fin N)) (s : ℕ) (iS : Fin 4) : Fin N → Fin 4 :=
  solveTwoAccFourOre_loop G V s iS (cleanPotA2 G V S0 X0) S0 X0

set_option maxHeartbeats 2500000 in
theorem solveTwoAccFourOre_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 X0 : Finset (Fin N)} {s : ℕ} {iS : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hAdm : IsAdmissibleOn G V 4)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt0 : TwoAccState4 G V s S0 X0) (hbip0 : IsBipartiteOn G (V \ (S0 ∪ X0))) :
    let g := solveTwoAccFourOre_fn G V S0 X0 s iS
    IsEqualOn G V 4 g ∨
      ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card := by
  classical
  have hOre : HasOreOn G V 8 := hAdm.1
  have hother := otherThreeFin4_fn_spec iS
  rcases ht3 : otherThreeFin4_fn iS with ⟨iX, i1, i2⟩
  rw [ht3] at hother
  obtain ⟨hSX, hS1, hS2, hX1, hX2, h12⟩ := hother
  suffices hInd : ∀ k : ℕ, ∀ S X : Finset (Fin N),
      cleanPotA2 G V S X ≤ k → TwoAccState4 G V s S X → IsBipartiteOn G (V \ (S ∪ X)) →
      let g := solveTwoAccFourOre_loop G V s iS k S X
      IsEqualOn G V 4 g ∨
        ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card by
    exact hInd (cleanPotA2 G V S0 X0) S0 X0 le_rfl hSt0 hbip0
  intro k
  induction k with
  | zero =>
    intro S X hk hSt _
    exfalso
    have hLcard : (largePayersA2 G V S X).card = V.card := by
      unfold cleanPotA2 at hk
      have : (largePayersA2 G V S X).card ≤ V.card :=
        card_le_card (Subset.trans (filter_subset _ _) sdiff_subset)
      omega
    have hDcard : (V \ (S ∪ X)).card = V.card :=
      le_antisymm (card_le_card sdiff_subset) (hLcard ▸ card_le_card (filter_subset _ _))
    rw [card_sdiff_of_subset (union_subset hSt.1 hSt.2.1), card_union_of_disjoint hSt.2.2.1] at hDcard
    have hSc := hSt.2.2.2.1; have hXc := hSt.2.2.2.2.1; omega
  | succ k ih =>
    intro S X hk hSt hbip
    dsimp only [solveTwoAccFourOre_loop]
    simp only [ht3]
    set D := V \ (S ∪ X)
    by_cases hNil : star3Comps G D ≠ []
    · have hneB : (!(star3Comps G D).isEmpty) = true := by
        cases h : star3Comps G D with | nil => exact (hNil h).elim | cons _ _ => rfl
      simp only [hneB, ↓reduceIte]
      have hep := cleanEpochFourA2_fn_spec G (iS := iS) hs hcard hOre hDeg5 hSt hbip hNil
      cases hfn : cleanEpochFourA2_fn G V S X s iS with
      | inl g => rw [hfn] at hep; exact hep
      | inr X' => rw [hfn] at hep; exact ih S X' (by omega) hep.1 hep.2.1
    · push Not at hNil
      have hneB : (!(star3Comps G D).isEmpty) = false := by simp [hNil]
      simp only [hneB, Bool.false_eq_true, ↓reduceIte]
      have hDle2 : ∀ u ∈ D, degIn G D u ≤ 2 := (star3Comps_spec G hOre hDeg5 hSt).2.2.1.mp hNil
      have hDcard : D.card = 2 * s + 1 := by
        rw [card_sdiff_of_subset (union_subset hSt.1 hSt.2.1), card_union_of_disjoint hSt.2.2.1, hcard, hSt.2.2.2.2.1]
        have := hSt.2.2.2.1; omega
      have hSXD_U : S ∪ X ∪ D ∪ ∅ = V := by
        rw [union_empty]; ext x; simp only [D, mem_union, mem_sdiff]
        exact ⟨fun h => by rcases h with (hS | hX) | ⟨hxV, _⟩; exact hSt.1 hS; exact hSt.2.1 hX; exact hxV,
          fun hxV => by by_cases h : x ∈ S ∨ x ∈ X; exact Or.inl h; exact Or.inr ⟨hxV, h⟩⟩
      have hEqExit : ∀ {g : Fin N → Fin 4}, IsProperOn G V 4 g →
          (colorClassOn V g iS).card = s → (colorClassOn V g iX).card = s →
          (colorClassOn V g i1).card = s → (colorClassOn V g i2).card = s →
          IsEqualOn G V 4 g ∨
            ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card := by
        intro g hgP hSc hXc h1c h2c
        have hcs : ∀ col : Fin 4, (colorClassOn V g col).card = s := fun col => by
          have hcov : col = iS ∨ col = iX ∨ col = i1 ∨ col = i2 := fin4_cover hSX hS1 hS2 hX1 hX2 h12 col
          rcases hcov with rfl | rfl | rfl | rfl; exact hSc; exact hXc; exact h1c; exact h2c
        exact Or.inl ⟨hgP, fun a b => by rw [hcs a, hcs b]⟩
      have hSt1 : TriState4 G G V S X D ∅ ∅ s s 1 0 := by
        obtain ⟨m, hmX, hmS⟩ := hSt.2.2.2.2.2.2.2.1
        refine ⟨hSt.1, hSt.2.1, sdiff_subset, empty_subset _, empty_subset _,
          hSt.2.2.1, Finset.disjoint_right.mpr fun x hx => fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h),
          disjoint_empty_right _, Finset.disjoint_right.mpr fun x hx => fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h),
          disjoint_empty_right _, disjoint_empty_right _, hSt.2.2.2.1, by simp [hSt.2.2.2.2.1], hDcard, rfl,
          Or.inl ⟨rfl, rfl, rfl, rfl, ⟨m, mem_filter.mpr ⟨hmX, hmS⟩⟩⟩,
          hSt.2.2.2.2.2.1, hSt.2.2.2.2.2.2.1, fun _ h => (notMem_empty _ h).elim,
          fun _ h => (notMem_empty _ h).elim, fun _ _ h => h, fun _ _ _ => Iff.rfl, hbip, hDle2,
          fun _ h => (notMem_empty _ h).elim, fun y hy => ?_⟩
        have hyD := (mem_sdiff.mp hy).1
        have hsp : degIn G S y + degIn G X y + degIn G D y = degIn G V y := (degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 y).symm
        refine ⟨(hSt.2.2.2.2.2.2.2.2 y hyD).1, ?_⟩
        have h0 : degIn G ∅ y = 0 := by simp [degIn, nbrsIn]
        omega
      have hT1 : TriCount4ResultOf G G V S X D ∅ ∅ s s 0 iS iX i1 i2
          (triCount4_fn G V 0 iS iX i1 i2 s G S X D ∅ ∅) :=
        triCount4_fn_spec G hs hOre hDeg5 hSX hS1 hS2 hX1 hX2 h12 s G S X D ∅ ∅ hSt1
      cases ht1 : triCount4_fn G V 0 iS iX i1 i2 s G S X D ∅ ∅ with
      | eqCol g =>
          rw [ht1] at hT1; obtain ⟨hgP, _, hSc, hXc, h1c, h2c⟩ := hT1
          rw [hSXD_U] at hgP hSc hXc h1c h2c; exact hEqExit hgP hSc hXc h1c h2c
      | nearCol g =>
          rw [ht1] at hT1
          obtain ⟨hgP, hASsub, hSc, hXc, h1c, h2c, hMark, hLargeIn, hNoLargeLeft, hNoW12⟩ := hT1
          rw [hSXD_U] at hgP hASsub hSc hXc h1c h2c hMark hLargeIn hNoLargeLeft hNoW12
          have hnd := near4_exit_or_drop_fn_spec G hSX hS1 hS2 hX1 hX2 h12 hOre hDeg5 hSt rfl hDle2 hNil hSXD_U
            (Finset.disjoint_right.mpr fun x hx h => (mem_sdiff.mp hx).2 (mem_union_right _ h))
            hgP hASsub hSc hXc h1c h2c hMark hLargeIn hNoLargeLeft hNoW12
          dsimp only
          cases hnr : near4_exit_or_drop_fn G V iS iX i1 g with
          | inl g' => rw [hnr] at hnd; exact hnd
          | inr p => rw [hnr] at hnd; exact ih p.1 p.2 (by omega) hnd.1 hnd.2.1
      | fail =>
          rw [ht1] at hT1
          rcases hT1 with ⟨_, hFreeX2, hNoMarkSolo⟩ | ⟨h20, _⟩
          · set FreeX := X.filter (fun c => degIn G D c = 5)
            have hFreeXeq : (X.filter (fun c => degIn G S c = 0)).filter (fun c => degIn G D c = 5) = FreeX := by
              ext c; simp only [FreeX, mem_filter]
              refine ⟨fun ⟨⟨hcX, _⟩, h5⟩ => ⟨hcX, h5⟩, fun ⟨hcX, h5⟩ => ⟨⟨hcX, ?_⟩, h5⟩⟩
              have hsp : degIn G S c + degIn G X c + degIn G D c = degIn G V c := (degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 c).symm
              have hle := hDeg5 c (hSt.2.1 hcX); omega
            rw [hFreeXeq] at hFreeX2
            cases hff : (List.finRange N).find? (fun f => decide (f ∈ FreeX)) with
            | none =>
                exfalso
                obtain ⟨f0, hf0⟩ := card_pos.mp (by omega : 0 < FreeX.card)
                have hb := List.find?_eq_none.mp hff f0 (List.mem_finRange f0)
                simp [hf0] at hb
            | some f =>
                dsimp only
                have hfFree : f ∈ FreeX := by have hs := List.find?_some hff; simpa using hs
                have ⟨hfX, hfD5⟩ := mem_filter.mp hfFree
                have hfMissS : degIn G S f = 0 := by
                  have hsp : degIn G S f + degIn G X f + degIn G D f = degIn G V f := (degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 f).symm
                  have hle := hDeg5 f (hSt.2.1 hfX); omega
                have hfNotS : f ∉ S := Finset.disjoint_right.mp hSt.2.2.1 hfX
                set S2 := X.erase f
                set X2 := insert f S
                have hDisj2 : Disjoint S2 X2 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
                  rcases mem_insert.mp hx2 with rfl | hxS
                  · exact (mem_erase.mp hx1).1 rfl
                  · exact Finset.disjoint_left.mp hSt.2.2.1 hxS (mem_of_mem_erase hx1)
                have hSX2_U : S2 ∪ X2 ∪ D ∪ ∅ = V := by
                  rw [union_empty]; ext x; simp only [S2, X2, D, mem_union, mem_erase, mem_insert, mem_sdiff]
                  constructor
                  · rintro ((⟨_, hxX⟩ | (rfl | hxS)) | ⟨hxV, _⟩)
                    · exact hSt.2.1 hxX
                    · exact hSt.2.1 hfX
                    · exact hSt.1 hxS
                    · exact hxV
                  · intro hxV
                    by_cases hxf : x = f; · subst x; exact Or.inl (Or.inr (Or.inl rfl))
                    · by_cases hxS : x ∈ S; · exact Or.inl (Or.inr (Or.inr hxS))
                      · by_cases hxX : x ∈ X; · exact Or.inl (Or.inl ⟨hxf, hxX⟩)
                        · exact Or.inr ⟨hxV, by rintro (h | h); exact hxS h; exact hxX h⟩
                have hS2hit : ∀ y ∈ D, 1 ≤ degIn G S2 y := fun y hyD => by
                  have hyX := (hSt.2.2.2.2.2.2.2.2 y hyD).2
                  by_cases hyf : G.Adj y f
                  · have hne1 : degIn G X y ≠ 1 := fun h1 =>
                      hNoMarkSolo f (mem_filter.mpr ⟨hfX, hfMissS⟩) y hyD ⟨hyf, h1⟩
                    have hEq : nbrsIn G S2 y = (nbrsIn G X y).erase f := by ext z; simp [S2, mem_nbrsIn, mem_erase]; tauto
                    have hfN : f ∈ nbrsIn G X y := (mem_nbrsIn G).mpr ⟨hfX, hyf⟩
                    unfold degIn at hyX hne1 ⊢; rw [hEq, card_erase_of_mem hfN]; omega
                  · have hEq : nbrsIn G S2 y = nbrsIn G X y := by
                      ext z; simp only [S2, mem_nbrsIn, mem_erase]
                      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun e => hyf (e ▸ h2), h1⟩, h2⟩⟩
                    unfold degIn; rw [hEq]; exact hyX
                have hSt2 : TriState4 G G V S2 X2 D ∅ ∅ s s 1 0 := by
                  refine ⟨Subset.trans (erase_subset _ _) hSt.2.1, insert_subset (hSt.2.1 hfX) hSt.1, sdiff_subset,
                    empty_subset _, empty_subset _, hDisj2,
                    Finset.disjoint_right.mpr fun x hx h => (mem_sdiff.mp hx).2 (mem_union_right _ (mem_of_mem_erase h)),
                    disjoint_empty_right _,
                    Finset.disjoint_right.mpr fun x hx h => by
                      rcases mem_insert.mp h with rfl | hS
                      · exact (mem_sdiff.mp hx).2 (mem_union_right _ hfX)
                      · exact (mem_sdiff.mp hx).2 (mem_union_left _ hS),
                    disjoint_empty_right _, disjoint_empty_right _,
                    by rw [card_erase_of_mem hfX, hSt.2.2.2.2.1]; omega,
                    by rw [card_insert_of_notMem hfNotS, add_zero]; exact hSt.2.2.2.1, hDcard, rfl,
                    Or.inl ⟨rfl, rfl, rfl, rfl, ⟨f, mem_filter.mpr ⟨mem_insert_self f S, by
                      rw [degIn, card_eq_zero]; ext z; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
                      intro hz hfz; exact hSt.2.2.2.2.2.2.1 f hfX z (mem_of_mem_erase hz) hfz⟩⟩⟩,
                    fun a ha b hb => hSt.2.2.2.2.2.2.1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb),
                    fun a ha b hb hab => by
                      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                      · exact G.loopless.irrefl _ hab
                      · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hfMissS; omega
                      · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hfMissS; omega
                      · exact hSt.2.2.2.2.2.1 a ha' b hb' hab,
                    fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim,
                    fun _ _ h => h, fun _ _ _ => Iff.rfl, hbip, hDle2, fun _ h => (notMem_empty _ h).elim, fun y hy => ?_⟩
                  have hyD := (mem_sdiff.mp hy).1
                  have hUnion2 : S2 ∪ X2 = S ∪ X := by
                    ext z; simp only [S2, X2, mem_union, mem_erase, mem_insert]
                    by_cases hzf : z = f; · subst z; simp [hfX]
                    · simp only [hzf, false_or, true_and, ne_eq, not_false_eq_true]; tauto
                  have hsp : degIn G S2 y + degIn G X2 y + degIn G (V \ (S2 ∪ X2)) y = degIn G V y :=
                    (degIn_split_two G (Subset.trans (erase_subset _ _) hSt.2.1)
                      (insert_subset (hSt.2.1 hfX) hSt.1) hDisj2 y).symm
                  rw [hUnion2] at hsp
                  change degIn G S2 y + degIn G X2 y + degIn G D y = degIn G V y at hsp
                  have h0 : degIn G ∅ y = 0 := by simp [degIn, nbrsIn]
                  exact ⟨hS2hit y hyD, by omega⟩
                have hT2 : TriCount4ResultOf G G V S2 X2 D ∅ ∅ s s 0 iS iX i1 i2
                    (triCount4_fn G V 0 iS iX i1 i2 s G S2 X2 D ∅ ∅) :=
                  triCount4_fn_spec G hs hOre hDeg5 hSX hS1 hS2 hX1 hX2 h12 s G S2 X2 D ∅ ∅ hSt2
                cases ht2 : triCount4_fn G V 0 iS iX i1 i2 s G S2 X2 D ∅ ∅ with
                | eqCol g =>
                    rw [ht2] at hT2; obtain ⟨hgP, _, hSc, hXc, h1c, h2c⟩ := hT2
                    rw [hSX2_U] at hgP hSc hXc h1c h2c; exact hEqExit hgP hSc hXc h1c h2c
                | nearCol g =>
                    rw [ht2] at hT2
                    obtain ⟨hgP, hASsub, hSc, hXc, h1c, h2c, hMark, hLargeIn, hNoLargeLeft, hNoW12⟩ := hT2
                    rw [hSX2_U] at hgP hASsub hSc hXc h1c h2c hMark hLargeIn hNoLargeLeft hNoW12
                    have hnd := near4_exit_or_drop_fn_spec G hSX hS1 hS2 hX1 hX2 h12 hOre hDeg5 hSt rfl hDle2 hNil hSX2_U
                      (Finset.disjoint_right.mpr fun x hx h => by
                        rcases mem_insert.mp h with rfl | hS
                        · exact (mem_sdiff.mp hx).2 (mem_union_right _ hfX)
                        · exact (mem_sdiff.mp hx).2 (mem_union_left _ hS))
                      hgP hASsub hSc hXc h1c h2c hMark hLargeIn hNoLargeLeft hNoW12
                    dsimp only
                    cases hnr : near4_exit_or_drop_fn G V iS iX i1 g with
                    | inl g' => rw [hnr] at hnd; exact hnd
                    | inr p => rw [hnr] at hnd; exact ih p.1 p.2 (by omega) hnd.1 hnd.2.1
                | fail =>
                    rw [ht2] at hT2
                    rcases hT2 with ⟨_, hFreeS2, _⟩ | ⟨h20, _⟩
                    · set FreeS := S.filter (fun c => degIn G D c = 5)
                      have hFreeS1 : 1 ≤ FreeS.card := by
                        have hsub : ((X2.filter (fun c => degIn G S2 c = 0)).filter (fun c => degIn G D c = 5)).erase f ⊆ FreeS := by
                          intro c hc
                          have hcf : c ≠ f := (mem_erase.mp hc).1
                          have hc1 := (mem_filter.mp (mem_of_mem_erase hc)).1
                          have h5 := (mem_filter.mp (mem_of_mem_erase hc)).2
                          exact mem_filter.mpr ⟨(mem_insert.mp (mem_filter.mp hc1).1).resolve_left hcf, h5⟩
                        have hle := card_le_card hsub
                        have hcardE : (((X2.filter (fun c => degIn G S2 c = 0)).filter (fun c => degIn G D c = 5)).erase f).card ≥
                            ((X2.filter (fun c => degIn G S2 c = 0)).filter (fun c => degIn G D c = 5)).card - 1 := by
                          by_cases hm : f ∈ (X2.filter (fun c => degIn G S2 c = 0)).filter (fun c => degIn G D c = 5)
                          · rw [card_erase_of_mem hm]
                          · rw [erase_eq_of_notMem hm]; omega
                        omega
                      set W := FreeS ∪ FreeX
                      set C_S := S \ FreeS
                      set C_X := X \ FreeX
                      set pS := FreeS.card + 1
                      set pX := FreeX.card
                      have hDisjFree : Disjoint FreeS FreeX := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hSt.2.2.1
                      have hWcard : W.card + 1 = pS + pX := by rw [card_union_of_disjoint hDisjFree]; omega
                      have hWspec : ∀ w ∈ W, degIn G V w = 5 ∧ (∀ u ∈ S ∪ X, ¬ G.Adj w u) := fun w hw => by
                        have hwV : w ∈ V := by rcases mem_union.mp hw with h | h; exact hSt.1 (mem_filter.mp h).1; exact hSt.2.1 (mem_filter.mp h).1
                        have hwD5 : degIn G D w = 5 := by rcases mem_union.mp hw with h | h; exact (mem_filter.mp h).2; exact (mem_filter.mp h).2
                        have hsp : degIn G S w + degIn G X w + degIn G D w = degIn G V w := (degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 w).symm
                        have hle5 := hDeg5 w hwV
                        refine ⟨by omega, fun u hu hwu => ?_⟩
                        rcases mem_union.mp hu with huS | huX
                        · have := card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨huS, hwu⟩⟩; unfold degIn at hsp hwD5 hle5; omega
                        · have := card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨huX, hwu⟩⟩; unfold degIn at hsp hwD5 hle5; omega
                      have hWsub : W ⊆ V := union_subset (Subset.trans (filter_subset _ _) hSt.1) (Subset.trans (filter_subset _ _) hSt.2.1)
                      have hCSsub : C_S ⊆ V := Subset.trans sdiff_subset hSt.1
                      have hCXsub : C_X ⊆ V := Subset.trans sdiff_subset hSt.2.1
                      have hUres : C_S ∪ C_X ∪ D ∪ W = V := by
                        ext x; simp only [C_S, C_X, W, D, mem_union, mem_sdiff]
                        constructor
                        · rintro (((⟨hS, _⟩ | ⟨hX, _⟩) | ⟨hxV, _⟩) | (hFS | hFX))
                          · exact hSt.1 hS
                          · exact hSt.2.1 hX
                          · exact hxV
                          · exact hSt.1 (mem_filter.mp hFS).1
                          · exact hSt.2.1 (mem_filter.mp hFX).1
                        · intro hxV
                          by_cases hFS : x ∈ FreeS; · exact Or.inr (Or.inl hFS)
                          · by_cases hFX : x ∈ FreeX; · exact Or.inr (Or.inr hFX)
                            · by_cases hS : x ∈ S; · exact Or.inl (Or.inl (Or.inl ⟨hS, hFS⟩))
                              · by_cases hX : x ∈ X; · exact Or.inl (Or.inl (Or.inr ⟨hX, hFX⟩))
                                · exact Or.inl (Or.inr ⟨hxV, by rintro (h | h); exact hS h; exact hX h⟩)
                      have hCScard : C_S.card + pS = s := by
                        have hle : FreeS.card ≤ S.card := card_le_card (filter_subset _ _)
                        have hsd : C_S.card = S.card - FreeS.card := card_sdiff_of_subset (filter_subset _ _)
                        have := hSt.2.2.2.1; omega
                      have hCXcard : C_X.card + pX = s := by
                        have hle : FreeX.card ≤ X.card := card_le_card (filter_subset _ _)
                        have hsd : C_X.card = X.card - FreeX.card := card_sdiff_of_subset (filter_subset _ _)
                        have := hSt.2.2.2.2.1; omega
                      have hWi : IsIndep G W := fun a ha b hb hab =>
                        (hWspec a ha).2 b (by rcases mem_union.mp hb with h | h; exact mem_union_left _ (mem_filter.mp h).1; exact mem_union_right _ (mem_filter.mp h).1) hab
                      have hBalUfn : ∀ u ∈ D,
                          let P1 := colorClassOn (D.erase u) (balanceTwo G (D.erase u) s) 0
                          P1 ⊆ D.erase u ∧ P1.card = s ∧ IsIndep G P1 ∧ IsIndep G ((D.erase u) \ P1) := fun u huD => by
                        have hc : (D.erase u).card = 2 * s := by rw [card_erase_of_mem huD, hDcard]; omega
                        have heq := balanceTwo_spec G hc (isBipartiteOn_subset G (erase_subset _ _) hbip)
                          (fun x hx => (degIn_mono G (erase_subset _ _) x).trans (hDle2 x (mem_of_mem_erase hx)))
                        refine ⟨filter_subset _ _, equalOn_class_card (by decide) hc heq 0,
                          fun a ha b hb hab => heq.1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm),
                          fun a ha b hb hab => ?_⟩
                        have hfa : balanceTwo G (D.erase u) s a = 1 :=
                          (fin2_cases (balanceTwo G (D.erase u) s a)).resolve_left fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
                        have hfb : balanceTwo G (D.erase u) s b = 1 :=
                          (fin2_cases (balanceTwo G (D.erase u) s b)).resolve_left fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)
                        exact heq.1 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab (hfa.trans hfb.symm)
                      cases hpt1 : (List.finRange N).find? (fun u => decide (u ∈ D ∧ degIn G C_S u = 0 ∧ pS - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card)) with
                      | some u =>
                          dsimp only
                          have huSp : u ∈ D ∧ degIn G C_S u = 0 ∧ pS - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card := by
                            have hs := List.find?_some hpt1; simpa using hs
                          obtain ⟨huD, huMiss, hWok⟩ := huSp
                          set W_S := takeFinset (W.filter (fun w => ¬ G.Adj u w)) (pS - 1)
                          have hWSsub : W_S ⊆ W.filter (fun w => ¬ G.Adj u w) := takeFinset_subset _ _
                          have hWSc : W_S.card = pS - 1 := takeFinset_card hWok
                          have hWSW : W_S ⊆ W := Subset.trans hWSsub (filter_subset _ _)
                          set W_X := W \ W_S
                          have hWXc : W_X.card = pX := by rw [card_sdiff_of_subset hWSW, hWSc]; omega
                          set P1 := colorClassOn (D.erase u) (balanceTwo G (D.erase u) s) 0
                          obtain ⟨hP1sub, hP1c, hP1i, hP2i⟩ := hBalUfn u huD
                          set P2 := (D.erase u) \ P1
                          have hP2c : P2.card = s := by rw [card_sdiff_of_subset hP1sub, card_erase_of_mem huD, hDcard, hP1c]; omega
                          set A_S := insert u (C_S ∪ W_S)
                          set A_X := C_X ∪ W_X
                          have hASi : IsIndep G A_S := fun a ha b hb hab => by
                            rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb1
                            · exact G.loopless.irrefl _ hab
                            · rcases mem_union.mp hb1 with hbCS | hbWS
                              · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hbCS, hab⟩⟩; unfold degIn at huMiss; omega
                              · exact (mem_filter.mp (hWSsub hbWS)).2 hab
                            · rcases mem_union.mp ha1 with haCS | haWS
                              · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨haCS, hab.symm⟩⟩; unfold degIn at huMiss; omega
                              · exact (mem_filter.mp (hWSsub haWS)).2 hab.symm
                            · rcases mem_union.mp ha1 with haCS | haWS <;> rcases mem_union.mp hb1 with hbCS | hbWS
                              · exact hSt.2.2.2.2.2.1 a (mem_sdiff.mp haCS).1 b (mem_sdiff.mp hbCS).1 hab
                              · exact (hWspec b (hWSW hbWS)).2 a (mem_union_left _ (mem_sdiff.mp haCS).1) hab.symm
                              · exact (hWspec a (hWSW haWS)).2 b (mem_union_left _ (mem_sdiff.mp hbCS).1) hab
                              · exact hWi a (hWSW haWS) b (hWSW hbWS) hab
                          have hAXi : IsIndep G A_X := fun a ha b hb hab => by
                            rcases mem_union.mp ha with haCX | haWX <;> rcases mem_union.mp hb with hbCX | hbWX
                            · exact hSt.2.2.2.2.2.2.1 a (mem_sdiff.mp haCX).1 b (mem_sdiff.mp hbCX).1 hab
                            · exact (hWspec b (mem_sdiff.mp hbWX).1).2 a (mem_union_right _ (mem_sdiff.mp haCX).1) hab.symm
                            · exact (hWspec a (mem_sdiff.mp haWX).1).2 b (mem_union_right _ (mem_sdiff.mp hbCX).1) hab
                            · exact hWi a (mem_sdiff.mp haWX).1 b (mem_sdiff.mp hbWX).1 hab
                          have hDisjCSW : Disjoint C_S W := Finset.disjoint_left.mpr fun x h1 h2 => by
                            rcases mem_union.mp h2 with hFS | hFX; exact (mem_sdiff.mp h1).2 hFS
                            exact Finset.disjoint_left.mp hSt.2.2.1 (mem_sdiff.mp h1).1 (mem_filter.mp hFX).1
                          have hDisjCXW : Disjoint C_X W := Finset.disjoint_left.mpr fun x h1 h2 => by
                            rcases mem_union.mp h2 with hFS | hFX; exact Finset.disjoint_right.mp hSt.2.2.1 (mem_sdiff.mp h1).1 (mem_filter.mp hFS).1
                            exact (mem_sdiff.mp h1).2 hFX
                          have hDisjDW : Disjoint D W := Finset.disjoint_left.mpr fun x h1 h2 => by
                            rcases mem_union.mp h2 with hFS | hFX; exact (mem_sdiff.mp h1).2 (mem_union_left _ (mem_filter.mp hFS).1)
                            exact (mem_sdiff.mp h1).2 (mem_union_right _ (mem_filter.mp hFX).1)
                          have hCov : A_S ∪ A_X ∪ P1 ∪ P2 = V := by
                            rw [← hUres]; ext x; simp only [A_S, A_X, W_X, P2, mem_union, mem_insert, mem_sdiff]
                            constructor
                            · rintro (((hAS | hAX) | hP1) | ⟨h2, _⟩)
                              · rcases hAS with rfl | h1 | h2
                                · exact Or.inl (Or.inr huD)
                                · exact Or.inl (Or.inl (Or.inl h1))
                                · exact Or.inr (hWSW h2)
                              · rcases hAX with h1 | ⟨h2, _⟩
                                · exact Or.inl (Or.inl (Or.inr h1))
                                · exact Or.inr h2
                              · exact Or.inl (Or.inr (mem_of_mem_erase (hP1sub hP1)))
                              · exact Or.inl (Or.inr (mem_of_mem_erase h2))
                            · rintro (((h1 | h2) | hD) | hW)
                              · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h1))))
                              · exact Or.inl (Or.inl (Or.inr (Or.inl h2)))
                              · by_cases hxu : x = u
                                · subst x; exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
                                · by_cases h1 : x ∈ P1; exact Or.inl (Or.inr h1)
                                  exact Or.inr ⟨mem_erase.mpr ⟨hxu, hD⟩, h1⟩
                              · by_cases hws : x ∈ W_S; exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hws))))
                                exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hW, hws⟩)))
                          have ⟨hgP, hS', hX', h1', h2'⟩ := coloring_of_four_parts_gen_fn_spec G hSX hS1 hS2 hX1 hX2 h12 hCov
                            (Finset.disjoint_left.mpr fun x h1 h2 => by
                              rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_union.mp h2 with hCX | hWX
                              · exact (mem_sdiff.mp huD).2 (mem_union_right _ (mem_sdiff.mp hCX).1)
                              · exact Finset.disjoint_left.mp hDisjDW huD (mem_sdiff.mp hWX).1
                              · rcases mem_union.mp h1' with hCS | hWS
                                · exact Finset.disjoint_left.mp hSt.2.2.1 (mem_sdiff.mp hCS).1 (mem_sdiff.mp hCX).1
                                · exact Finset.disjoint_right.mp hDisjCXW (hWSW hWS) hCX
                              · rcases mem_union.mp h1' with hCS | hWS
                                · exact Finset.disjoint_left.mp hDisjCSW hCS (mem_sdiff.mp hWX).1
                                · exact (mem_sdiff.mp hWX).2 hWS)
                            (Finset.disjoint_left.mpr fun x h1 h2 => by
                              have hxE := hP1sub h2
                              rcases mem_insert.mp h1 with rfl | h1'
                              · exact (mem_erase.mp hxE).1 rfl
                              · rcases mem_union.mp h1' with hCS | hWS
                                · exact (mem_sdiff.mp (mem_of_mem_erase hxE)).2 (mem_union_left _ (mem_sdiff.mp hCS).1)
                                · exact Finset.disjoint_left.mp hDisjDW (mem_of_mem_erase hxE) (hWSW hWS))
                            (Finset.disjoint_left.mpr fun x h1 h2 => by
                              have hxE := (mem_sdiff.mp h2).1
                              rcases mem_insert.mp h1 with rfl | h1'
                              · exact (mem_erase.mp hxE).1 rfl
                              · rcases mem_union.mp h1' with hCS | hWS
                                · exact (mem_sdiff.mp (mem_of_mem_erase hxE)).2 (mem_union_left _ (mem_sdiff.mp hCS).1)
                                · exact Finset.disjoint_left.mp hDisjDW (mem_of_mem_erase hxE) (hWSW hWS))
                            (Finset.disjoint_left.mpr fun x h1 h2 => by
                              have hxD := mem_of_mem_erase (hP1sub h2)
                              rcases mem_union.mp h1 with hCX | hWX
                              · exact (mem_sdiff.mp hxD).2 (mem_union_right _ (mem_sdiff.mp hCX).1)
                              · exact Finset.disjoint_left.mp hDisjDW hxD (mem_sdiff.mp hWX).1)
                            (Finset.disjoint_left.mpr fun x h1 h2 => by
                              have hxD := mem_of_mem_erase (mem_sdiff.mp h2).1
                              rcases mem_union.mp h1 with hCX | hWX
                              · exact (mem_sdiff.mp hxD).2 (mem_union_right _ (mem_sdiff.mp hCX).1)
                              · exact Finset.disjoint_left.mp hDisjDW hxD (mem_sdiff.mp hWX).1)
                            disjoint_sdiff_self_right hASi hAXi hP1i hP2i
                          have huNot : u ∉ C_S ∪ W_S := fun h => by
                            rcases mem_union.mp h with h1 | h2
                            · exact (mem_sdiff.mp huD).2 (mem_union_left _ (mem_sdiff.mp h1).1)
                            · exact Finset.disjoint_left.mp hDisjDW huD (hWSW h2)
                          exact hEqExit hgP
                            (by rw [hS', card_insert_of_notMem huNot, card_union_of_disjoint (Disjoint.mono_right hWSW hDisjCSW), hWSc]; omega)
                            (by rw [hX', card_union_of_disjoint (Disjoint.mono_right sdiff_subset hDisjCXW), hWXc]; exact hCXcard)
                            (by rw [h1']; exact hP1c) (by rw [h2']; exact hP2c)
                      | none =>
                      dsimp only
                      have hPT1 : ∀ u ∈ D, degIn G C_S u = 0 → (W.filter (fun w => ¬ G.Adj u w)).card < pS - 1 := fun u hu h0 => by
                        have hb := List.find?_eq_none.mp hpt1 u (List.mem_finRange u)
                        simp only [decide_eq_true_eq, not_and] at hb
                        have := hb hu h0; omega
                      cases hpt2 : (List.finRange N).find? (fun u => decide (u ∈ D ∧ degIn G C_X u = 0 ∧ pX - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card)) with
                      | some u =>
                          dsimp only
                          have huSp : u ∈ D ∧ degIn G C_X u = 0 ∧ pX - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card := by
                            have hs := List.find?_some hpt2; simpa using hs
                          obtain ⟨huD, huMiss, hWok⟩ := huSp
                          set W_X := takeFinset (W.filter (fun w => ¬ G.Adj u w)) (pX - 1)
                          have hWXsub : W_X ⊆ W.filter (fun w => ¬ G.Adj u w) := takeFinset_subset _ _
                          have hWXc : W_X.card = pX - 1 := takeFinset_card hWok
                          have hWXW : W_X ⊆ W := Subset.trans hWXsub (filter_subset _ _)
                          set W_S := W \ W_X
                          have hWSc : W_S.card = pS := by rw [card_sdiff_of_subset hWXW, hWXc]; omega
                          set P1 := colorClassOn (D.erase u) (balanceTwo G (D.erase u) s) 0
                          obtain ⟨hP1sub, hP1c, hP1i, hP2i⟩ := hBalUfn u huD
                          set P2 := (D.erase u) \ P1
                          have hP2c : P2.card = s := by rw [card_sdiff_of_subset hP1sub, card_erase_of_mem huD, hDcard, hP1c]; omega
                          set A_S := C_S ∪ W_S
                          set A_X := insert u (C_X ∪ W_X)
                          have hASi : IsIndep G A_S := fun a ha b hb hab => by
                            rcases mem_union.mp ha with haCS | haWS <;> rcases mem_union.mp hb with hbCS | hbWS
                            · exact hSt.2.2.2.2.2.1 a (mem_sdiff.mp haCS).1 b (mem_sdiff.mp hbCS).1 hab
                            · exact (hWspec b (mem_sdiff.mp hbWS).1).2 a (mem_union_left _ (mem_sdiff.mp haCS).1) hab.symm
                            · exact (hWspec a (mem_sdiff.mp haWS).1).2 b (mem_union_left _ (mem_sdiff.mp hbCS).1) hab
                            · exact hWi a (mem_sdiff.mp haWS).1 b (mem_sdiff.mp hbWS).1 hab
                          have hAXi : IsIndep G A_X := fun a ha b hb hab => by
                            rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb1
                            · exact G.loopless.irrefl _ hab
                            · rcases mem_union.mp hb1 with hbCX | hbWX
                              · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hbCX, hab⟩⟩; unfold degIn at huMiss; omega
                              · exact (mem_filter.mp (hWXsub hbWX)).2 hab
                            · rcases mem_union.mp ha1 with haCX | haWX
                              · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨haCX, hab.symm⟩⟩; unfold degIn at huMiss; omega
                              · exact (mem_filter.mp (hWXsub haWX)).2 hab.symm
                            · rcases mem_union.mp ha1 with haCX | haWX <;> rcases mem_union.mp hb1 with hbCX | hbWX
                              · exact hSt.2.2.2.2.2.2.1 a (mem_sdiff.mp haCX).1 b (mem_sdiff.mp hbCX).1 hab
                              · exact (hWspec b (hWXW hbWX)).2 a (mem_union_right _ (mem_sdiff.mp haCX).1) hab.symm
                              · exact (hWspec a (hWXW haWX)).2 b (mem_union_right _ (mem_sdiff.mp hbCX).1) hab
                              · exact hWi a (hWXW haWX) b (hWXW hbWX) hab
                          have hDisjCSW : Disjoint C_S W := Finset.disjoint_left.mpr fun x h1 h2 => by
                            rcases mem_union.mp h2 with hFS | hFX; exact (mem_sdiff.mp h1).2 hFS
                            exact Finset.disjoint_left.mp hSt.2.2.1 (mem_sdiff.mp h1).1 (mem_filter.mp hFX).1
                          have hDisjCXW : Disjoint C_X W := Finset.disjoint_left.mpr fun x h1 h2 => by
                            rcases mem_union.mp h2 with hFS | hFX; exact Finset.disjoint_right.mp hSt.2.2.1 (mem_sdiff.mp h1).1 (mem_filter.mp hFS).1
                            exact (mem_sdiff.mp h1).2 hFX
                          have hDisjDW : Disjoint D W := Finset.disjoint_left.mpr fun x h1 h2 => by
                            rcases mem_union.mp h2 with hFS | hFX; exact (mem_sdiff.mp h1).2 (mem_union_left _ (mem_filter.mp hFS).1)
                            exact (mem_sdiff.mp h1).2 (mem_union_right _ (mem_filter.mp hFX).1)
                          have hCov : A_S ∪ A_X ∪ P1 ∪ P2 = V := by
                            rw [← hUres]; ext x; simp only [A_S, A_X, W_S, P2, mem_union, mem_insert, mem_sdiff]
                            constructor
                            · rintro (((hAS | hAX) | hP1) | ⟨h2, _⟩)
                              · rcases hAS with h1 | ⟨h2, _⟩
                                · exact Or.inl (Or.inl (Or.inl h1))
                                · exact Or.inr h2
                              · rcases hAX with rfl | h1 | h2
                                · exact Or.inl (Or.inr huD)
                                · exact Or.inl (Or.inl (Or.inr h1))
                                · exact Or.inr (hWXW h2)
                              · exact Or.inl (Or.inr (mem_of_mem_erase (hP1sub hP1)))
                              · exact Or.inl (Or.inr (mem_of_mem_erase h2))
                            · rintro (((h1 | h2) | hD) | hW)
                              · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
                              · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h2))))
                              · by_cases hxu : x = u
                                · subst x; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
                                · by_cases h1 : x ∈ P1; exact Or.inl (Or.inr h1)
                                  exact Or.inr ⟨mem_erase.mpr ⟨hxu, hD⟩, h1⟩
                              · by_cases hwx : x ∈ W_X; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hwx))))
                                exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hW, hwx⟩)))
                          have ⟨hgP, hS', hX', h1', h2'⟩ := coloring_of_four_parts_gen_fn_spec G hSX hS1 hS2 hX1 hX2 h12 hCov
                            (Finset.disjoint_left.mpr fun x h1 h2 => by
                              rcases mem_union.mp h1 with hCS | hWS <;> rcases mem_insert.mp h2 with rfl | h2'
                              · exact (mem_sdiff.mp huD).2 (mem_union_left _ (mem_sdiff.mp hCS).1)
                              · rcases mem_union.mp h2' with hCX | hWX
                                · exact Finset.disjoint_left.mp hSt.2.2.1 (mem_sdiff.mp hCS).1 (mem_sdiff.mp hCX).1
                                · exact Finset.disjoint_left.mp hDisjCSW hCS (hWXW hWX)
                              · exact Finset.disjoint_left.mp hDisjDW huD (mem_sdiff.mp hWS).1
                              · rcases mem_union.mp h2' with hCX | hWX
                                · exact Finset.disjoint_right.mp hDisjCXW (mem_sdiff.mp hWS).1 hCX
                                · exact (mem_sdiff.mp hWS).2 hWX)
                            (Finset.disjoint_left.mpr fun x h1 h2 => by
                              have hxD := mem_of_mem_erase (hP1sub h2)
                              rcases mem_union.mp h1 with hCS | hWS
                              · exact (mem_sdiff.mp hxD).2 (mem_union_left _ (mem_sdiff.mp hCS).1)
                              · exact Finset.disjoint_left.mp hDisjDW hxD (mem_sdiff.mp hWS).1)
                            (Finset.disjoint_left.mpr fun x h1 h2 => by
                              have hxD := mem_of_mem_erase (mem_sdiff.mp h2).1
                              rcases mem_union.mp h1 with hCS | hWS
                              · exact (mem_sdiff.mp hxD).2 (mem_union_left _ (mem_sdiff.mp hCS).1)
                              · exact Finset.disjoint_left.mp hDisjDW hxD (mem_sdiff.mp hWS).1)
                            (Finset.disjoint_left.mpr fun x h1 h2 => by
                              have hxE := hP1sub h2
                              rcases mem_insert.mp h1 with rfl | h1'
                              · exact (mem_erase.mp hxE).1 rfl
                              · rcases mem_union.mp h1' with hCX | hWX
                                · exact (mem_sdiff.mp (mem_of_mem_erase hxE)).2 (mem_union_right _ (mem_sdiff.mp hCX).1)
                                · exact Finset.disjoint_left.mp hDisjDW (mem_of_mem_erase hxE) (hWXW hWX))
                            (Finset.disjoint_left.mpr fun x h1 h2 => by
                              have hxE := (mem_sdiff.mp h2).1
                              rcases mem_insert.mp h1 with rfl | h1'
                              · exact (mem_erase.mp hxE).1 rfl
                              · rcases mem_union.mp h1' with hCX | hWX
                                · exact (mem_sdiff.mp (mem_of_mem_erase hxE)).2 (mem_union_right _ (mem_sdiff.mp hCX).1)
                                · exact Finset.disjoint_left.mp hDisjDW (mem_of_mem_erase hxE) (hWXW hWX))
                            disjoint_sdiff_self_right hASi hAXi hP1i hP2i
                          have huNot : u ∉ C_X ∪ W_X := fun h => by
                            rcases mem_union.mp h with h1 | h2
                            · exact (mem_sdiff.mp huD).2 (mem_union_right _ (mem_sdiff.mp h1).1)
                            · exact Finset.disjoint_left.mp hDisjDW huD (hWXW h2)
                          exact hEqExit hgP
                            (by rw [hS', card_union_of_disjoint (Disjoint.mono_right sdiff_subset hDisjCSW), hWSc]; exact hCScard)
                            (by rw [hX', card_insert_of_notMem huNot, card_union_of_disjoint (Disjoint.mono_right hWXW hDisjCXW), hWXc]; omega)
                            (by rw [h1']; exact hP1c) (by rw [h2']; exact hP2c)
                      | none =>
                      dsimp only
                      have hPT2 : ∀ u ∈ D, degIn G C_X u = 0 → (W.filter (fun w => ¬ G.Adj u w)).card < pX - 1 := fun u hu h0 => by
                        have hb := List.find?_eq_none.mp hpt2 u (List.mem_finRange u)
                        simp only [decide_eq_true_eq, not_and] at hb
                        have := hb hu h0; omega
                      set I := D.filter (fun u => degIn G C_S u = 0 ∨ degIn G C_X u = 0)
                      have hIfacts : ∀ u ∈ I, degIn G D u = 0 ∧ degIn G C_S u = 0 ∧ degIn G C_X u = 0 ∧
                          W.card = 3 ∧ ∀ w ∈ W, G.Adj u w := fun u hu => by
                        obtain ⟨huD, huM⟩ := mem_filter.mp hu
                        have hWsplit : degIn G W u + (W.filter (fun w => ¬ G.Adj u w)).card = W.card :=
                          card_filter_split W (fun w => G.Adj u w)
                        have hWge3 : 3 ≤ degIn G W u := by
                          rcases huM with h0 | h0
                          · have := hPT1 u huD h0; omega
                          · have := hPT2 u huD h0; omega
                        obtain ⟨w0, hw0⟩ := card_pos.mp (by unfold degIn at hWge3; omega : 0 < (nbrsIn G W u).card)
                        obtain ⟨hw0W, huw0⟩ := (mem_nbrsIn G).mp hw0
                        have hu3 : degIn G V u ≤ 3 := by
                          have ho := hOre u (mem_sdiff.mp huD).1 w0 (hWsub hw0W) huw0
                          have hw5 := (hWspec w0 hw0W).1; omega
                        have hDisjCW : Disjoint C_S C_X := Disjoint.mono sdiff_subset sdiff_subset hSt.2.2.1
                        have hPart : degIn G C_S u + degIn G C_X u + degIn G D u + degIn G W u = degIn G V u := by
                          have h1 : degIn G (C_S ∪ C_X ∪ D ∪ W) u = degIn G V u := by rw [hUres]
                          have hDisjCSW : Disjoint C_S W := Finset.disjoint_left.mpr fun x h1 h2 => by
                            rcases mem_union.mp h2 with hFS | hFX; exact (mem_sdiff.mp h1).2 hFS
                            exact Finset.disjoint_left.mp hSt.2.2.1 (mem_sdiff.mp h1).1 (mem_filter.mp hFX).1
                          have hDisjCXW : Disjoint C_X W := Finset.disjoint_left.mpr fun x h1 h2 => by
                            rcases mem_union.mp h2 with hFS | hFX; exact Finset.disjoint_right.mp hSt.2.2.1 (mem_sdiff.mp h1).1 (mem_filter.mp hFS).1
                            exact (mem_sdiff.mp h1).2 hFX
                          have hDisjDW : Disjoint D W := Finset.disjoint_left.mpr fun x h1 h2 => by
                            rcases mem_union.mp h2 with hFS | hFX; exact (mem_sdiff.mp h1).2 (mem_union_left _ (mem_filter.mp hFS).1)
                            exact (mem_sdiff.mp h1).2 (mem_union_right _ (mem_filter.mp hFX).1)
                          have hDisjD_CX : Disjoint (C_S ∪ C_X) D := Finset.disjoint_right.mpr fun x hx h => by
                            rcases mem_union.mp h with h1 | h2
                            · exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_sdiff.mp h1).1)
                            · exact (mem_sdiff.mp hx).2 (mem_union_right _ (mem_sdiff.mp h2).1)
                          rw [degIn_split_union G (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDisjCSW, hDisjCXW⟩, hDisjDW⟩),
                            degIn_split_union G hDisjD_CX, degIn_split_union G hDisjCW] at h1
                          exact h1
                        have huD0 : degIn G D u = 0 := by omega
                        have huCS0 : degIn G C_S u = 0 := by omega
                        have huCX0 : degIn G C_X u = 0 := by omega
                        have h1 := hPT1 u huD huCS0
                        have h2 := hPT2 u huD huCX0
                        have hWc3 : W.card = 3 := by omega
                        have hAllW : ∀ w ∈ W, G.Adj u w := fun w hw => by
                          by_contra hna
                          have hpos : 1 ≤ (W.filter (fun w' => ¬ G.Adj u w')).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hna⟩⟩
                          omega
                        exact ⟨huD0, huCS0, huCX0, hWc3, hAllW⟩
                      have hStRes : TriState4 G G V C_S C_X D W I s s pS pX := by
                        have hDisjCSW : Disjoint C_S W := Finset.disjoint_left.mpr fun x h1 h2 => by
                          rcases mem_union.mp h2 with hFS | hFX; exact (mem_sdiff.mp h1).2 hFS
                          exact Finset.disjoint_left.mp hSt.2.2.1 (mem_sdiff.mp h1).1 (mem_filter.mp hFX).1
                        have hDisjCXW : Disjoint C_X W := Finset.disjoint_left.mpr fun x h1 h2 => by
                          rcases mem_union.mp h2 with hFS | hFX; exact Finset.disjoint_right.mp hSt.2.2.1 (mem_sdiff.mp h1).1 (mem_filter.mp hFS).1
                          exact (mem_sdiff.mp h1).2 hFX
                        have hDisjDW : Disjoint D W := Finset.disjoint_left.mpr fun x h1 h2 => by
                          rcases mem_union.mp h2 with hFS | hFX; exact (mem_sdiff.mp h1).2 (mem_union_left _ (mem_filter.mp hFS).1)
                          exact (mem_sdiff.mp h1).2 (mem_union_right _ (mem_filter.mp hFX).1)
                        have hDisjCW : Disjoint C_S C_X := Disjoint.mono sdiff_subset sdiff_subset hSt.2.2.1
                        have hDisjSD : Disjoint C_S D := Finset.disjoint_right.mpr fun x hx h => (mem_sdiff.mp hx).2 (mem_union_left _ (mem_sdiff.mp h).1)
                        have hDisjXD : Disjoint C_X D := Finset.disjoint_right.mpr fun x hx h => (mem_sdiff.mp hx).2 (mem_union_right _ (mem_sdiff.mp h).1)
                        refine ⟨hCSsub, hCXsub, sdiff_subset, hWsub, filter_subset _ _,
                          hDisjCW, hDisjSD, hDisjCSW, hDisjXD, hDisjCXW, hDisjDW,
                          hCScard, hCXcard, hDcard, hWcard,
                          Or.inr ⟨hFreeX2, by omega, fun c hc => by
                            have hne5 : degIn G D c ≠ 5 := fun h5 => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, h5⟩)
                            have hle5 : degIn G D c ≤ 5 := (degIn_mono G (show D ⊆ V from sdiff_subset) c).trans (hDeg5 c (hCXsub hc))
                            omega⟩,
                          fun a ha b hb => hSt.2.2.2.2.2.1 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1,
                          fun a ha b hb => hSt.2.2.2.2.2.2.1 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1,
                          hWi, fun w hw => ⟨(hWspec w hw).1, fun u hu => (hWspec w hw).2 u (mem_union_left _ (mem_sdiff.mp hu).1),
                            fun u hu => (hWspec w hw).2 u (mem_union_right _ (mem_sdiff.mp hu).1)⟩,
                          fun _ _ h => h, fun _ _ _ => Iff.rfl, hbip, hDle2,
                          fun y hy => ⟨(hIfacts y hy).1, (hIfacts y hy).2.1, (hIfacts y hy).2.2.1⟩, fun y hy => ?_⟩
                        obtain ⟨hyD, hyNotI⟩ := mem_sdiff.mp hy
                        simp only [I, mem_filter, hyD, true_and, not_or] at hyNotI
                        have hPart : degIn G C_S y + degIn G C_X y + degIn G D y + degIn G W y = degIn G V y := by
                          have h1 : degIn G (C_S ∪ C_X ∪ D ∪ W) y = degIn G V y := by rw [hUres]
                          rw [degIn_split_union G (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDisjCSW, hDisjCXW⟩, hDisjDW⟩),
                            degIn_split_union G (Finset.disjoint_union_left.mpr ⟨hDisjSD, hDisjXD⟩), degIn_split_union G hDisjCW] at h1
                          exact h1
                        exact ⟨by omega, by omega⟩
                      have hTRes : TriCount4ResultOf G G V C_S C_X D W I s s pX iS iX i1 i2
                          (triCount4_fn G V pX iS iX i1 i2 s G C_S C_X D W I) :=
                        triCount4_fn_spec G hs hOre hDeg5 hSX hS1 hS2 hX1 hX2 h12 s G C_S C_X D W I hStRes
                      cases htr : triCount4_fn G V pX iS iX i1 i2 s G C_S C_X D W I with
                      | eqCol g =>
                          rw [htr] at hTRes; obtain ⟨hgP, _, hSc, hXc, h1c, h2c⟩ := hTRes
                          rw [hUres] at hgP hSc hXc h1c h2c; exact hEqExit hgP hSc hXc h1c h2c
                      | nearCol g =>
                          rw [htr] at hTRes
                          obtain ⟨hgP, hASsub, hSc, hXc, h1c, h2c, hMark, hLargeIn, hNoLargeLeft, hNoW12⟩ := hTRes
                          rw [hUres] at hgP hASsub hSc hXc h1c h2c hMark hLargeIn hNoLargeLeft hNoW12
                          have hnd := near4_exit_or_drop_fn_spec G hSX hS1 hS2 hX1 hX2 h12 hOre hDeg5 hSt rfl hDle2 hNil hUres
                            (Finset.disjoint_right.mpr fun x hx h => (mem_sdiff.mp hx).2 (mem_union_right _ (mem_sdiff.mp h).1))
                            hgP hASsub hSc hXc h1c h2c hMark hLargeIn hNoLargeLeft hNoW12
                          dsimp only
                          cases hnr : near4_exit_or_drop_fn G V iS iX i1 g with
                          | inl g' => rw [hnr] at hnd; exact hnd
                          | inr p => rw [hnr] at hnd; exact ih p.1 p.2 (by omega) hnd.1 hnd.2.1
                      | fail =>
                          rw [htr] at hTRes
                          exfalso
                          rcases hTRes with ⟨hp0, _⟩ | ⟨hp2, hIge⟩
                          · omega
                          · have hI5 : 5 ≤ I.card := by omega
                            obtain ⟨I5, hI5sub, hI5c⟩ := exists_subset_card_eq hI5
                            obtain ⟨u0, hu0I⟩ := card_pos.mp (by omega : 0 < I.card)
                            have hWc3 : W.card = 3 := (hIfacts u0 hu0I).2.2.2.1
                            have hDisjWI5 : Disjoint W I5 := Finset.disjoint_right.mpr fun x hx hW => by
                              have hxD := (mem_filter.mp (hI5sub hx)).1
                              rcases mem_union.mp hW with hFS | hFX
                              · exact (mem_sdiff.mp hxD).2 (mem_union_left _ (mem_filter.mp hFS).1)
                              · exact (mem_sdiff.mp hxD).2 (mem_union_right _ (mem_filter.mp hFX).1)
                            exact hAdm.2.2 W I5 hWsub (Subset.trans hI5sub (Subset.trans (filter_subset _ _) sdiff_subset))
                              hDisjWI5 ⟨1, by omega⟩ (by omega) (by omega) (by omega)
                              (fun w hw u hu => ((hIfacts u (hI5sub hu)).2.2.2.2 w hw).symm)
                    · omega
          · omega

/-- **Complete Section 8.9 `(r = 4, a = 2)` Solver under Unrestricted `Θ ≤ 8, Δ ≤ 5, IsAdmissibleOn G V 4`**:
By strong induction on `cleanPotA2`, runs `cleanEpochFourA2` when `star3Comps ≠ []`, and when clean
runs Trial 1 (`X`), Trial 2 (`insert f S`), Reserve Pool `W` + Pool Test + Reserve Count (`triCount4`),
ruling out failure via `K_{3,5}` exclusion (`hAdm.2.2`)! Returns either an equal 4-coloring or a
near 4-coloring with `≥ 3` accessible classes! -/
theorem solveTwoAccFourOre (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 X0 : Finset (Fin N)} {s : ℕ} {iS : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hAdm : IsAdmissibleOn G V 4)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt0 : TwoAccState4 G V s S0 X0) (hbip0 : IsBipartiteOn G (V \ (S0 ∪ X0))) :
    ∃ g : Fin N → Fin 4, IsEqualOn G V 4 g ∨
      ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card :=
  ⟨_, solveTwoAccFourOre_fn_spec G hs hcard hAdm hDeg5 hSt0 hbip0⟩

end KKMS.FourOreTwoPayer
