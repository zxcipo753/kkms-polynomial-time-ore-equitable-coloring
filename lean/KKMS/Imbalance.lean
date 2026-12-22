module

public import KKMS.Templates
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

/-!
# Section 9: Constructing Compensation from an Equal Coloring (`imbalance`, Theorem 9.1)

This module proves **Theorem 9.1** (`Theorem9_1_ImbalanceStmt`) AND provides a completely
self-contained, direct proof of **Kierstead–Kostochka (2009 Theorem 22 / 2010 Theorem 4)**:
on every `K_{r+1}`-free graph `G[V]` (`3 ≤ r`, `r ∣ V.card`, `HasOreOn G V (2 * r)`),
`IsRigidOn G V r ↔ (∀ v ∈ V, degIn G V v ≤ r) ∧ HasBasicDecomp G V r`.

## Contents
1. **Unique-contact digraph `D_f` & Local Moves (`lem:local`, Lemma 9.3)**:
   `tryLocalMoveA`, `tryLocalMoveB`; failure forces `Δ(G[V]) ≤ r`, `δ(G[V]) ≥ r - 1`,
   and that the in-neighborhood of every vertex in `D_f` is a clique.
2. **Self-Contained Port-Pair Non-Basic Existence (`exists_nonbasic_port_pair`)**:
   If `Δ(G[V]) ≤ r`, `K_{r+1}`-free, `Q = K_r` has unique port per vertex, and
   `¬ HasBasicDecomp G V r`, then some pair of distinct ports `(x, y)` makes `addEdge G x y`
   `K_{r+1}`-free and non-basic-decomposable on `V \ Q`.
3. **Clique Descent Without Losing the Coloring (`lem:keep`, Lemma 9.4)**:
   Two-color path / branching-vertex Kempe recoloring separating `f(x) ≠ f(y)` or yielding
   an immediate liftable near coloring.
4. **Regular `K_r`-Free Case (`lem:mutual`, `lem:threecycle`, `lem:overlap`, `lem:five`,
   `lem:bow`, `lem:square`)**:
   - `r = 3`: mutual 2-cycle resolution (`lem:mutual`) + cycle rotation / matching shift (`lem:threecycle`).
   - `r ≥ 4`: `(r - 1)`-clique overlap (`lem:overlap`), `r = 5` blowup `F_1` (`lem:five`),
     `r = 4` bow-tie → 6-vertex path square (`lem:bow`) + 4-vertex square descent (`lem:square`,
     including the exact 8-vertex `F_2` uniqueness argument).
5. **Main Algorithm `imbalanceSolve` & Theorem 9.1 (`theorem9_1_imbalance`)** + Corollary
   `isRigidOn_iff_hasBasicDecomp`.
-/

namespace KKMS

open SimpleGraph

namespace Imbalance

private lemma addEdge_comm {N : ℕ} (G : SimpleGraph (Fin N)) (x y : Fin N) :
    addEdge G x y = addEdge G y x := by
  ext u v
  change (G.Adj u v ∨ (x ≠ y ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)))) ↔
    (G.Adj u v ∨ (y ≠ x ∧ ((u = y ∧ v = x) ∨ (u = x ∧ v = y))))
  have hn : x ≠ y ↔ y ≠ x := ne_comm
  rw [hn, @or_comm (u = x ∧ v = y) (u = y ∧ v = x)]

variable {N : ℕ}

/-! ### 1. Unique-Contact Digraph `D_f` and Lemma 9.3 (`lem:local`) -/

/-- The unique-contact arc `x →_f v` inside `G[V]`: `x` and `v` are adjacent in `V`, and `v` is
the ONLY neighbor of `x` in `V` with color `f v`. -/
def PointsTo (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (f : Fin N → Fin r) (x v : Fin N) : Prop :=
  x ∈ V ∧ v ∈ V ∧ G.Adj x v ∧ ∀ w ∈ nbrsIn G V x, f w = f v → w = v

instance instDecidablePointsTo (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (f : Fin N → Fin r) (x v : Fin N) :
    Decidable (PointsTo G V f x v) :=
  inferInstanceAs (Decidable (x ∈ V ∧ v ∈ V ∧ G.Adj x v ∧ ∀ w ∈ nbrsIn G V x, f w = f v → w = v))

/-- In-neighborhood `N⁻_{D_f}(v)` of `v` in `V`. -/
def inNbrsDf (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (f : Fin N → Fin r) (v : Fin N) : Finset (Fin N) :=
  (nbrsIn G V v).filter (fun x => PointsTo G V f x v)

/-- Out-neighborhood `N⁺_{D_f}(x)` of `x` in `V`. -/
def outNbrsDf (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (f : Fin N → Fin r) (x : Fin N) : Finset (Fin N) :=
  (nbrsIn G V x).filter (fun v => PointsTo G V f x v)

/-- Move (a) of Lemma 9.3: find a vertex `x ∈ V` and color `col ≠ f x` missing in `nbrsIn G V x`,
and recolor `x` to `col`. -/
def tryLocalMoveA (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (f : Fin N → Fin r) : Option (Fin N → Fin r) :=
  (V.sort (· ≤ ·)).findSome? fun x =>
    ((List.finRange r).find? fun col =>
      decide (col ≠ f x ∧ ∀ y ∈ nbrsIn G V x, f y ≠ col)).map fun col =>
      Function.update f x col

def atCenter (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (f : Fin N → Fin r) (v : Fin N) : Option (Fin N → Fin r) :=
  let ins := (inNbrsDf G V f v).sort (· ≤ ·)
  ins.findSome? fun x =>
    ins.findSome? fun y =>
      if x < y ∧ ¬ G.Adj x y then
        let colOpt :=
          if decide (∀ w ∈ nbrsIn G V v, f w = f x → w = x ∨ w = y) then some (f x)
          else if decide (∀ w ∈ nbrsIn G V v, f w = f y → w = x ∨ w = y) then some (f y)
          else none
        colOpt.map fun col =>
          Function.update (Function.update (Function.update f x (f v)) y (f v)) v col
      else none


/-- Move (b) of Lemma 9.3: find `v ∈ V` and nonadjacent `x, y ∈ inNbrsDf G V f v` and a color
`col ∈ {f x, f y}` whose ONLY occurrences in `nbrsIn G V v` are among `{x, y}`;
recolor `x, y ↦ f v` and `v ↦ col`. -/
def tryLocalMoveB (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (f : Fin N → Fin r) : Option (Fin N → Fin r) :=
  (V.sort (· ≤ ·)).findSome? (atCenter G V f)

/-- Combined local move search (`lem:local`). -/
def tryLocalMoves (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (f : Fin N → Fin r) : Option (Fin N → Fin r) :=
  match tryLocalMoveA G V r f with
  | some c => some c
  | none => tryLocalMoveB G V r f

private lemma class_card_split {r : ℕ} {V T : Finset (Fin N)} (hT : T ⊆ V)
    (g : Fin N → Fin r) (j : Fin r) :
    (colorClassOn V g j).card =
      (colorClassOn (V \ T) g j).card + (colorClassOn T g j).card := by
  unfold colorClassOn
  conv_lhs => rw [← Finset.sdiff_union_of_subset hT]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter Finset.sdiff_disjoint

private lemma class_card_insert {r : ℕ} {V : Finset (Fin N)} {x : Fin N}
    (hx : x ∉ V) (f : Fin N → Fin r) (j : Fin r) :
    (colorClassOn (insert x V) f j).card =
      (colorClassOn V f j).card + (if f x = j then 1 else 0) := by
  unfold colorClassOn
  rw [Finset.card_filter, Finset.sum_insert hx, Finset.card_filter, Nat.add_comm]

private lemma class_card_update {r : ℕ} {V : Finset (Fin N)} {x : Fin N}
    (hx : x ∈ V) (f : Fin N → Fin r) (col j : Fin r) :
    (colorClassOn V (Function.update f x col) j).card + (if f x = j then 1 else 0) =
      (colorClassOn V f j).card + (if col = j then 1 else 0) := by
  have hsplit (g : Fin N → Fin r) : (colorClassOn V g j).card =
      (colorClassOn (V.erase x) g j).card + (if g x = j then 1 else 0) := by
    have h := class_card_insert (Finset.notMem_erase x V) g j
    rw [Finset.insert_erase hx] at h
    exact h
  have hout : colorClassOn (V.erase x) (Function.update f x col) j =
      colorClassOn (V.erase x) f j := by
    unfold colorClassOn
    apply Finset.filter_congr
    intro u hu
    rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
  rw [hsplit (Function.update f x col), hsplit f, hout, Function.update_self, Nat.add_right_comm]

private lemma near_of_balance {G : SimpleGraph (Fin N)} {V : Finset (Fin N)}
    {r s : ℕ} {g : Fin N → Fin r} {a b : Fin r}
    (hg : IsProperOn G V r g) (hab : a ≠ b)
    (h : ∀ j, (colorClassOn V g j).card + (if a = j then 1 else 0) =
      s + (if b = j then 1 else 0)) : IsNearOn G V r g := by
  refine ⟨hg, s, a, b, hab, ?_, ?_, ?_⟩
  · have ha := h a
    rw [ite_eq_left (show a = a from rfl), ite_eq_right hab.symm, Nat.add_zero] at ha
    exact ha
  · have hb := h b
    rw [ite_eq_right hab, Nat.add_zero, ite_eq_left (show b = b from rfl)] at hb
    exact hb
  · intro j hja hjb
    have hj := h j
    rw [ite_eq_right (Ne.symm hja), ite_eq_right (Ne.symm hjb), Nat.add_zero, Nat.add_zero] at hj
    exact hj

/-- Helper: changing `f x` (for `x ∈ V`) to `col ≠ f x` transforms an equal coloring into a near coloring! -/
lemma isNearOn_of_single_recolor (G : SimpleGraph (Fin N))
    {V : Finset (Fin N)} {r s : ℕ} {f : Fin N → Fin r} {x : Fin N} {col : Fin r}
    (hr : 1 ≤ r) (hcard : V.card = r * s) (heq : IsEqualOn G V r f)
    (hxV : x ∈ V) (hne : col ≠ f x)
    (hsafe : ∀ y ∈ V, G.Adj x y → f y ≠ col) :
    IsNearOn G V r (Function.update f x col) := by
  have hprop : IsProperOn G V r (Function.update f x col) := by
    intro u hu v hv huv
    by_cases hux : u = x
    · subst hux
      have hvx : v ≠ u := (G.ne_of_adj huv).symm
      rw [Function.update_self, Function.update_of_ne hvx]
      exact (hsafe v hv huv).symm
    · by_cases hvx : v = x
      · subst hvx
        rw [Function.update_of_ne hux, Function.update_self]
        exact hsafe u hu huv.symm
      · rw [Function.update_of_ne hux, Function.update_of_ne hvx]
        exact heq.1 u hu v hv huv
  refine near_of_balance (s := s) hprop hne.symm ?_
  intro j
  rw [class_card_update hxV f col j, equalOn_class_card hr hcard heq j]

/-- Soundness of Move (a). -/
lemma tryLocalMoveA_sound (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r s : ℕ} {f c' : Fin N → Fin r}
    (hr : 1 ≤ r) (hcard : V.card = r * s) (heq : IsEqualOn G V r f)
    (hres : tryLocalMoveA G V r f = some c') :
    IsNearOn G V r c' := by
  unfold tryLocalMoveA at hres
  obtain ⟨x, hx_s, hx_some⟩ := List.exists_of_findSome?_eq_some hres
  have hxV : x ∈ V := (Finset.mem_sort (· ≤ ·)).mp hx_s
  cases hfc : (List.finRange r).find? (fun col => decide (col ≠ f x ∧ ∀ y ∈ nbrsIn G V x, f y ≠ col)) with
  | none => rw [hfc] at hx_some; simp at hx_some
  | some col =>
    rw [hfc] at hx_some; simp only [Option.map_some, Option.some.injEq] at hx_some
    subst hx_some
    have hcond : col ≠ f x ∧ ∀ y ∈ nbrsIn G V x, f y ≠ col := by
      simpa only [decide_eq_true_eq] using List.find?_some hfc
    exact isNearOn_of_single_recolor G hr hcard heq hxV hcond.1
      (fun y hy hxy => hcond.2 y ((mem_nbrsIn G).mpr ⟨hy, hxy⟩))

/-- Soundness of Move (b) (`lem:local` (b)): `x, y` nonadjacent pointing to `v`, `col ∈ {f x, f y}`
exhausted on `N(v)` by `{x, y}` → `Function.update ...` is a near coloring! -/
lemma isNearOn_of_moveB (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r s : ℕ} {f : Fin N → Fin r}
    {v x y : Fin N} {col : Fin r}
    (hr : 1 ≤ r) (hcard : V.card = r * s) (heq : IsEqualOn G V r f)
    (hvV : v ∈ V) (hxpt : PointsTo G V f x v) (hypt : PointsTo G V f y v)
    (hxy_ne : x ≠ y) (hxy_na : ¬ G.Adj x y)
    (hcol_xy : col = f x ∨ col = f y)
    (hexh : ∀ w ∈ nbrsIn G V v, f w = col → w = x ∨ w = y) :
    IsNearOn G V r (Function.update (Function.update (Function.update f x (f v)) y (f v)) v col) := by
  set c' := Function.update (Function.update (Function.update f x (f v)) y (f v)) v col
  have hxV : x ∈ V := hxpt.1
  have hyV : y ∈ V := hypt.1
  have hxv_ne : x ≠ v := G.ne_of_adj hxpt.2.2.1
  have hyv_ne : y ≠ v := G.ne_of_adj hypt.2.2.1
  have hfxv : f x ≠ f v := heq.1 x hxV v hvV hxpt.2.2.1
  have hfyv : f y ≠ f v := heq.1 y hyV v hvV hypt.2.2.1
  have hcolv : col ≠ f v := by rcases hcol_xy with rfl | rfl <;> assumption
  have hc'_v : c' v = col := by unfold c'; rw [Function.update_self]
  have hc'_y : c' y = f v := by
    unfold c'; rw [Function.update_of_ne hyv_ne, Function.update_self]
  have hc'_x : c' x = f v := by
    unfold c'; rw [Function.update_of_ne hxv_ne, Function.update_of_ne hxy_ne, Function.update_self]
  have hc'_other : ∀ w, w ≠ v → w ≠ x → w ≠ y → c' w = f w := fun w hwv hwx hwy => by
    simp only [c', Function.update_of_ne hwv, Function.update_of_ne hwy, Function.update_of_ne hwx]
  have hprop : IsProperOn G V r c' := by
    intro a ha b hb hab
    have hcase : ∀ u ∈ V, ∀ w ∈ V, G.Adj u w → (u = v ∨ u = x ∨ u = y) → c' u ≠ c' w := by
      intro u hu w hw huw hspec
      rcases hspec with huv | hux | huy
      · subst u; rw [hc'_v]
        by_cases hwx : w = x
        · subst w; rw [hc'_x]; exact hcolv
        · by_cases hwy : w = y
          · subst w; rw [hc'_y]; exact hcolv
          · have hwv : w ≠ v := (G.ne_of_adj huw).symm
            rw [hc'_other w hwv hwx hwy]
            intro heqc
            rcases hexh w ((mem_nbrsIn G).mpr ⟨hw, huw⟩) heqc.symm with h | h
            · exact hwx h
            · exact hwy h
      · subst u; rw [hc'_x]
        by_cases hwv : w = v
        · subst w; rw [hc'_v]; exact hcolv.symm
        · by_cases hwy : w = y
          · subst w; exact absurd huw hxy_na
          · have hwx : w ≠ x := (G.ne_of_adj huw).symm
            rw [hc'_other w hwv hwx hwy]
            intro heqc; exact hwv (hxpt.2.2.2 w ((mem_nbrsIn G).mpr ⟨hw, huw⟩) heqc.symm)
      · subst u; rw [hc'_y]
        by_cases hwv : w = v
        · subst w; rw [hc'_v]; exact hcolv.symm
        · by_cases hwx : w = x
          · subst w; exact absurd huw.symm hxy_na
          · have hwy : w ≠ y := (G.ne_of_adj huw).symm
            rw [hc'_other w hwv hwx hwy]
            intro heqc; exact hwv (hypt.2.2.2 w ((mem_nbrsIn G).mpr ⟨hw, huw⟩) heqc.symm)
    by_cases ha3 : a = v ∨ a = x ∨ a = y
    · exact hcase a ha b hb hab ha3
    · by_cases hb3 : b = v ∨ b = x ∨ b = y
      · exact (hcase b hb a ha hab.symm hb3).symm
      · push Not at ha3 hb3
        rw [hc'_other a ha3.1 ha3.2.1 ha3.2.2, hc'_other b hb3.1 hb3.2.1 hb3.2.2]
        exact heq.1 a ha b hb hab
  -- The two colors at x and y are col and otherCol, counting multiplicities.
  let otherCol : Fin r := if col = f x then f y else f x
  have hoth_ne : otherCol ≠ f v := by unfold otherCol; split_ifs <;> assumption
  have hT_sub : ({v, x, y} : Finset (Fin N)) ⊆ V := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hcc : ∀ j : Fin r, (colorClassOn V c' j).card + (if otherCol = j then 1 else 0) =
      s + (if f v = j then 1 else 0) := by
    intro j
    let T : Finset (Fin N) := {v, x, y}
    have hT : T ⊆ V := hT_sub
    have hrest : colorClassOn (V \ T) c' j = colorClassOn (V \ T) f j := by
      unfold colorClassOn
      apply Finset.filter_congr
      intro u hu
      have hnot := (Finset.mem_sdiff.mp hu).2
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hnot
      push Not at hnot
      rw [hc'_other u hnot.1 hnot.2.1 hnot.2.2]
    have hcount (g : Fin N → Fin r) : (colorClassOn T g j).card =
        (if g v = j then 1 else 0) + ((if g x = j then 1 else 0) + (if g y = j then 1 else 0)) := by
      have hvnot : v ∉ ({x, y} : Finset (Fin N)) := by simp [hxv_ne.symm, hyv_ne.symm]
      have hxnot : x ∉ ({y} : Finset (Fin N)) := by simp [hxy_ne]
      unfold colorClassOn T
      rw [Finset.card_filter, Finset.sum_insert hvnot, Finset.sum_insert hxnot, Finset.sum_singleton]
    have hp : (if f x = j then 1 else 0) + (if f y = j then 1 else 0) =
        (if col = j then 1 else 0) + (if otherCol = j then 1 else 0) := by
      unfold otherCol
      by_cases h : col = f x
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h, hcol_xy.resolve_left h, Nat.add_comm]
    have heqj := equalOn_class_card hr hcard heq j
    rw [class_card_split hT f, hcount, hp] at heqj
    rw [class_card_split hT c', hrest, hcount, hc'_v, hc'_x, hc'_y, ← heqj]
    ac_rfl
  exact near_of_balance hprop hoth_ne hcc

lemma atCenter_sound (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r s : ℕ} {f c' : Fin N → Fin r}
    (hr : 1 ≤ r) (hcard : V.card = r * s) (heq : IsEqualOn G V r f)
    {v : Fin N} (hvV : v ∈ V) (hv_some : atCenter G V f v = some c') :
    IsNearOn G V r c' := by
  unfold atCenter at hv_some
  obtain ⟨x, hx_s, hx_some⟩ := List.exists_of_findSome?_eq_some hv_some
  obtain ⟨y, hy_s, hy_some⟩ := List.exists_of_findSome?_eq_some hx_some
  have hxpt : PointsTo G V f x v := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx_s)).2
  have hypt : PointsTo G V f y v := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hy_s)).2
  dsimp only at hy_some
  by_cases hcond : x < y ∧ ¬ G.Adj x y
  · simp only [eq_true hcond, ↓reduceIte] at hy_some
    by_cases h1 : ∀ w ∈ nbrsIn G V v, f w = f x → w = x ∨ w = y
    · simp only [decide_eq_true h1, ↓reduceIte, Option.map_some, Option.some.injEq] at hy_some
      subst hy_some
      exact isNearOn_of_moveB G hr hcard heq hvV hxpt hypt (ne_of_lt hcond.1) hcond.2 (Or.inl rfl) h1
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte] at hy_some
      by_cases h2 : ∀ w ∈ nbrsIn G V v, f w = f y → w = x ∨ w = y
      · simp only [decide_eq_true h2, ↓reduceIte, Option.map_some, Option.some.injEq] at hy_some
        subst hy_some
        exact isNearOn_of_moveB G hr hcard heq hvV hxpt hypt (ne_of_lt hcond.1) hcond.2 (Or.inr rfl) h2
      · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at hy_some; simp at hy_some
  · simp only [eq_false hcond, ↓reduceIte] at hy_some; cases hy_some

/-- Soundness of `tryLocalMoves` (`tryLocalMoveA` or `tryLocalMoveB`). -/
lemma tryLocalMoves_sound (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r s : ℕ} {f c' : Fin N → Fin r}
    (hr : 1 ≤ r) (hcard : V.card = r * s) (heq : IsEqualOn G V r f)
    (hres : tryLocalMoves G V r f = some c') :
    IsNearOn G V r c' := by
  unfold tryLocalMoves at hres
  cases ha : tryLocalMoveA G V r f with
  | some c =>
    rw [ha] at hres; simp only [Option.some.injEq] at hres; subst hres
    exact tryLocalMoveA_sound G hr hcard heq ha
  | none =>
    rw [ha] at hres
    unfold tryLocalMoveB at hres
    obtain ⟨v, hv_s, hv_some⟩ := List.exists_of_findSome?_eq_some hres
    exact atCenter_sound G hr hcard heq ((Finset.mem_sort _).mp hv_s) hv_some

theorem missing_none (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hA : tryLocalMoveA G V r f = none) :
    (∀ v ∈ V, ∀ col : Fin r, col ≠ f v → ∃ y ∈ nbrsIn G V v, f y = col) ∧
    (∀ v ∈ V, r - 1 ≤ degIn G V v) := by
  -- 1. Every `v ∈ V` sees every color `col ≠ f v`, hence `degIn G V v ≥ r - 1`!
  have hall_cols : ∀ v ∈ V, ∀ col : Fin r, col ≠ f v → ∃ y ∈ nbrsIn G V v, f y = col := by
    intro v hv col hcol
    by_contra hno; push Not at hno
    have hv_n := List.findSome?_eq_none_iff.mp hA v ((Finset.mem_sort (· ≤ ·)).mpr hv)
    cases hfc : (List.finRange r).find? (fun c => decide (c ≠ f v ∧ ∀ y ∈ nbrsIn G V v, f y ≠ c)) with
    | some _ => rw [hfc] at hv_n; simp at hv_n
    | none =>
      have hbad := List.find?_eq_none.mp hfc col (List.mem_finRange col)
      exact hbad (decide_eq_true ⟨hcol, hno⟩)
  have hmin_deg : ∀ v ∈ V, r - 1 ≤ degIn G V v := by
    intro v hv
    have hsub : (Finset.univ : Finset (Fin r)).erase (f v) ⊆ (nbrsIn G V v).image f := by
      intro col hcol
      have ⟨hne, _⟩ := Finset.mem_erase.mp hcol
      obtain ⟨y, hy, rfl⟩ := hall_cols v hv col hne
      exact Finset.mem_image_of_mem f hy
    have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  exact ⟨hall_cols, hmin_deg⟩

set_option maxHeartbeats 1400000 in
theorem center_none (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hr : 3 ≤ r) (hOre : HasOreOn G V (2 * r)) (hprop : IsProperOn G V r f)
    (hA : tryLocalMoveA G V r f = none) {v : Fin N} (hv : v ∈ V)
    (hB : atCenter G V f v = none) :
    degIn G V v ≤ r ∧ IsCliqueIn G (inNbrsDf G V f v) := by
  obtain ⟨hall_cols, hmin_deg⟩ := missing_none G hA
  -- From `hOre` and `hmin_deg`, every `v ∈ V` has `degIn G V v ≤ r + 1`!
  have hdeg_le_r1 : ∀ v ∈ V, degIn G V v ≤ r + 1 := by
    intro v hv
    have hpos : 0 < (nbrsIn G V v).card := by have := hmin_deg v hv; unfold degIn at this; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have ⟨hyV, hvy⟩ := (mem_nbrsIn G).mp hy
    have := hOre v hv y hyV hvy
    have := hmin_deg y hyV
    omega
  -- Helper: from `hB = none`, NO nonadjacent `x, y ∈ inNbrsDf G V f v` can exhaust `f x` or `f y` on `nbrsIn G V v`!
  have hnoB : ∀ x ∈ inNbrsDf G V f v, ∀ y ∈ inNbrsDf G V f v,
      x ≠ y → ¬ G.Adj x y →
      ¬ (∀ w ∈ nbrsIn G V v, f w = f x → w = x ∨ w = y) ∧
      ¬ (∀ w ∈ nbrsIn G V v, f w = f y → w = x ∨ w = y) := by
    intro x hx y hy hxy hna
    have hpair : ∀ a b : Fin N, a ∈ inNbrsDf G V f v → b ∈ inNbrsDf G V f v → a < b → ¬ G.Adj a b →
        ¬ (∀ w ∈ nbrsIn G V v, f w = f a → w = a ∨ w = b) ∧
        ¬ (∀ w ∈ nbrsIn G V v, f w = f b → w = a ∨ w = b) := by
      intro a b ha hb hab hnab
      have hv_n := hB
      unfold atCenter at hv_n
      have ha_n := List.findSome?_eq_none_iff.mp hv_n a ((Finset.mem_sort (· ≤ ·)).mpr ha)
      have hb_n := List.findSome?_eq_none_iff.mp ha_n b ((Finset.mem_sort (· ≤ ·)).mpr hb)
      dsimp only at hb_n
      simp only [eq_true (And.intro hab hnab), ↓reduceIte] at hb_n
      constructor
      · intro h1; simp only [decide_eq_true h1, ↓reduceIte, Option.map_some] at hb_n; cases hb_n
      · intro h2
        by_cases h1 : ∀ w ∈ nbrsIn G V v, f w = f a → w = a ∨ w = b
        · simp only [decide_eq_true h1, ↓reduceIte, Option.map_some] at hb_n; cases hb_n
        · simp only [decide_eq_false h1, Bool.false_eq_true, decide_eq_true h2, ↓reduceIte, Option.map_some] at hb_n
          cases hb_n
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hpair x y hx hy hlt hna
    · have ⟨h1, h2⟩ := hpair y x hy hx hgt (fun h => hna h.symm)
      exact ⟨fun h => h2 (fun w hw hc => (h w hw hc).symm), fun h => h1 (fun w hw hc => (h w hw hc).symm)⟩
  -- Helper: if `x ∈ nbrsIn G V v` has `degIn G V x = r - 1`, then `x ∈ inNbrsDf G V f v`!
  have hdeg_r1_points : ∀ v ∈ V, ∀ x ∈ nbrsIn G V v, degIn G V x = r - 1 → x ∈ inNbrsDf G V f v := by
    intro v hv x hx hdx
    have ⟨hxV, hvx⟩ := (mem_nbrsIn G).mp hx
    refine Finset.mem_filter.mpr ⟨hx, hxV, hv, hvx.symm, fun w hw hfw => ?_⟩
    -- All `r - 1` neighbors of `x` have distinct colors (since `x` sees all `r - 1` colors ≠ `f x`!)
    have hsurj : (Finset.univ : Finset (Fin r)).erase (f x) ⊆ (nbrsIn G V x).image f := fun col hcol => by
      obtain ⟨y, hy, rfl⟩ := hall_cols x hxV col (Finset.mem_erase.mp hcol).1
      exact Finset.mem_image_of_mem f hy
    have hcard_img : ((nbrsIn G V x).image f).card = (nbrsIn G V x).card := by
      have hge := Finset.card_le_card hsurj
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hge
      have hle := Finset.card_image_le (f := f) (s := nbrsIn G V x)
      unfold degIn at hdx; omega
    have hinj := Finset.card_image_iff.mp hcard_img
    exact hinj hw ((mem_nbrsIn G).mpr ⟨hv, hvx.symm⟩) hfw
  -- 2. Prove `Δ(G[V]) ≤ r`!
  have hmax_deg : degIn G V v ≤ r := by
    by_contra hgt
    have hdv : degIn G V v = r + 1 := by have := hdeg_le_r1 v hv; omega
    -- Every neighbor `x ∈ nbrsIn G V v` has `degIn G V x = r - 1`, hence `x ∈ inNbrsDf G V f v`!
    have hall_in : ∀ x ∈ nbrsIn G V v, x ∈ inNbrsDf G V f v ∧ degIn G V x = r - 1 := fun x hx => by
      have ⟨hxV, hvx⟩ := (mem_nbrsIn G).mp hx
      have hdx : degIn G V x = r - 1 := by have := hOre v hv x hxV hvx; have := hmin_deg x hxV; omega
      exact ⟨hdeg_r1_points v hv x hx hdx, hdx⟩
    -- Count occurrences of each color `col ≠ f v` in `nbrsIn G V v`:
    -- `∑_{col ≠ f v} |N_v ∩ f⁻¹(col)| = r + 1`, each `≥ 1` (`r - 1` colors, excess = `2`)!
    let fib (col : Fin r) : Finset (Fin N) := (nbrsIn G V v).filter (fun w => f w = col)
    have hfib_pos : ∀ col : Fin r, col ≠ f v → 1 ≤ (fib col).card := fun col hcol => by
      obtain ⟨y, hy, rfl⟩ := hall_cols v hv col hcol
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
    have hfib_sum : ∑ col ∈ (Finset.univ : Finset (Fin r)).erase (f v), (fib col).card = r + 1 := by
      have hpart : (nbrsIn G V v).card = ∑ col ∈ (Finset.univ : Finset (Fin r)).erase (f v), (fib col).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := (Finset.univ : Finset (Fin r)).erase (f v))]
        intro w hw
        exact Finset.mem_erase.mpr ⟨(hprop v hv w ((mem_nbrsIn G).mp hw).1 ((mem_nbrsIn G).mp hw).2).symm, Finset.mem_univ _⟩
      unfold degIn at hdv; omega
    -- Case 1: some color `c` occurs EXACTLY TWICE (`|fib c| = 2`): its two vertices are nonadjacent (same color!), giving Move (b)!
    by_cases hex2 : ∃ col : Fin r, col ≠ f v ∧ (fib col).card = 2
    · obtain ⟨col, _, hcol2⟩ := hex2
      obtain ⟨x, y, hxy, hfib_eq⟩ := Finset.card_eq_two.mp hcol2
      have hx_f := Finset.mem_filter.mp (hfib_eq.symm ▸ Finset.mem_insert_self x {y})
      have hy_f := Finset.mem_filter.mp (hfib_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hna : ¬ G.Adj x y := fun hadj =>
        hprop x ((mem_nbrsIn G).mp hx_f.1).1 y ((mem_nbrsIn G).mp hy_f.1).1 hadj (hx_f.2.trans hy_f.2.symm)
      refine (hnoB x (hall_in x hx_f.1).1 y (hall_in y hy_f.1).1 hxy hna).1 ?_
      intro w hw hfw
      have hm : w ∈ fib col := Finset.mem_filter.mpr ⟨hw, hfw.trans hx_f.2⟩
      rw [hfib_eq] at hm; simpa using hm
    · -- Case 2: NO color occurs twice → since excess = 2 over `r - 1 ≥ 2` colors, some color occurs `3` times and ALL others occur `1` time!
      push Not at hex2
      have hex1 : ∃ col : Fin r, col ≠ f v ∧ (fib col).card = 1 := by
        by_contra hno1; push Not at hno1
        have hge3 : ∀ col ∈ (Finset.univ : Finset (Fin r)).erase (f v), 3 ≤ (fib col).card := fun col hcol => by
          have hne := (Finset.mem_erase.mp hcol).1
          have h1 := hfib_pos col hne; have h2 := hex2 col hne; have h3 := hno1 col hne; omega
        have hsum_ge : 3 * (r - 1) ≤ ∑ col ∈ (Finset.univ : Finset (Fin r)).erase (f v), (fib col).card := by
          calc 3 * (r - 1) = ((Finset.univ : Finset (Fin r)).erase (f v)).card * 3 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; ring
            _ = ∑ _col ∈ (Finset.univ : Finset (Fin r)).erase (f v), 3 := by simp
            _ ≤ _ := Finset.sum_le_sum hge3
        omega
      obtain ⟨col, hcol_ne, hcol1⟩ := hex1
      obtain ⟨x, hxeq⟩ := Finset.card_eq_one.mp hcol1
      have hx_f := Finset.mem_filter.mp (hxeq.symm ▸ Finset.mem_singleton_self x)
      have ⟨hx_in, hdx⟩ := hall_in x hx_f.1
      -- `x` has degree `r - 1` in `V` INCLUDING `v`, so `x` sees AT MOST `r - 2` other neighbors of `v`, while `|(nbrsIn G V v).erase x| = r`!
      have hex_na : ∃ y ∈ (nbrsIn G V v).erase x, ¬ G.Adj x y := by
        by_contra hall_adj; push Not at hall_adj
        have hsub : insert v ((nbrsIn G V v).erase x) ⊆ nbrsIn G V x := fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact (mem_nbrsIn G).mpr ⟨hv, ((mem_nbrsIn G).mp hx_f.1).2.symm⟩
          · exact (mem_nbrsIn G).mpr ⟨((mem_nbrsIn G).mp (Finset.mem_of_mem_erase hw')).1, hall_adj w hw'⟩
        have hvnot : v ∉ (nbrsIn G V v).erase x := fun h => G.loopless.irrefl v ((mem_nbrsIn G).mp (Finset.mem_of_mem_erase h)).2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hvnot, Finset.card_erase_of_mem hx_f.1] at hle
        unfold degIn at hdv hdx; omega
      obtain ⟨y, hy_er, hna⟩ := hex_na
      have ⟨hyx, hyN⟩ := Finset.mem_erase.mp hy_er
      refine (hnoB x hx_in y (hall_in y hyN).1 hyx.symm hna).1 ?_
      intro w hw hfw
      have hm : w ∈ fib col := Finset.mem_filter.mpr ⟨hw, hfw.trans hx_f.2⟩
      rw [hxeq, Finset.mem_singleton] at hm; exact Or.inl hm
  -- 3. Prove `inNbrsDf G V f v` is a CLIQUE for every `v ∈ V`!
  refine ⟨hmax_deg, ?_⟩
  intro x hx y hy hxy
  by_contra hna
  -- At `v`, `degIn G V v ≤ r` and `v` sees all `r - 1` colors ≠ `f v` → EVERY color occurs ONCE except AT MOST ONE color occurring TWICE!
  let fib (col : Fin r) : Finset (Fin N) := (nbrsIn G V v).filter (fun w => f w = col)
  have hfib_pos : ∀ col : Fin r, col ≠ f v → 1 ≤ (fib col).card := fun col hcol => by
    obtain ⟨w, hw, rfl⟩ := hall_cols v hv col hcol
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
  have hfib_sum : ∑ col ∈ (Finset.univ : Finset (Fin r)).erase (f v), (fib col).card ≤ r := by
    have hpart : (nbrsIn G V v).card = ∑ col ∈ (Finset.univ : Finset (Fin r)).erase (f v), (fib col).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := (Finset.univ : Finset (Fin r)).erase (f v))]
      intro w hw
      exact Finset.mem_erase.mpr ⟨(hprop v hv w ((mem_nbrsIn G).mp hw).1 ((mem_nbrsIn G).mp hw).2).symm, Finset.mem_univ _⟩
    have := hmax_deg; unfold degIn at this; omega
  have hxN : x ∈ nbrsIn G V v := (Finset.mem_filter.mp hx).1
  have hyN : y ∈ nbrsIn G V v := (Finset.mem_filter.mp hy).1
  have hfxv : f x ≠ f v := (hprop v hv x ((mem_nbrsIn G).mp hxN).1 ((mem_nbrsIn G).mp hxN).2).symm
  have hfyv : f y ≠ f v := (hprop v hv y ((mem_nbrsIn G).mp hyN).1 ((mem_nbrsIn G).mp hyN).2).symm
  by_cases hsame : f x = f y
  · -- Both `x, y ∈ fib (f x)`, and `|(fib (f x))| ≤ 2` (since all other `r - 2` colors have `≥ 1`), so `fib (f x) = {x, y}`!
    have hle2 : (fib (f x)).card ≤ 2 := by
      have hsplit := Finset.add_sum_erase ((Finset.univ : Finset (Fin r)).erase (f v)) (fun c => (fib c).card)
        (Finset.mem_erase.mpr ⟨hfxv, Finset.mem_univ _⟩)
      have hrest : r - 2 ≤ ∑ col ∈ ((Finset.univ : Finset (Fin r)).erase (f v)).erase (f x), (fib col).card := by
        calc r - 2 = (((Finset.univ : Finset (Fin r)).erase (f v)).erase (f x)).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hfxv, Finset.mem_univ _⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
          _ = ∑ _col ∈ ((Finset.univ : Finset (Fin r)).erase (f v)).erase (f x), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun col hcol => hfib_pos col (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1)
      omega
    have hsub2 : ({x, y} : Finset (Fin N)) ⊆ fib (f x) := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hxN, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hyN, hsame.symm⟩
    have heq2 : fib (f x) = {x, y} := (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hxy]; exact hle2)).symm
    refine (hnoB x hx y hy hxy hna).1 ?_
    intro w hw hfw
    have hm : w ∈ fib (f x) := Finset.mem_filter.mpr ⟨hw, hfw⟩
    rw [heq2] at hm; simpa using hm
  · -- `f x ≠ f y`: at least one of `fib (f x), fib (f y)` has card `1` (since sum over all `r - 1` colors is `≤ r`)!
    have hsum_xy : (fib (f x)).card + (fib (f y)).card ≤ 3 := by
      let S := (Finset.univ : Finset (Fin r)).erase (f v)
      have hxS : f x ∈ S := Finset.mem_erase.mpr ⟨hfxv, Finset.mem_univ _⟩
      have hyS : f y ∈ S.erase (f x) := Finset.mem_erase.mpr ⟨Ne.symm hsame, Finset.mem_erase.mpr ⟨hfyv, Finset.mem_univ _⟩⟩
      have h1 := Finset.add_sum_erase S (fun c => (fib c).card) hxS
      have h2 := Finset.add_sum_erase (S.erase (f x)) (fun c => (fib c).card) hyS
      have hrest : r - 3 ≤ ∑ col ∈ (S.erase (f x)).erase (f y), (fib col).card := by
        calc r - 3 = ((S.erase (f x)).erase (f y)).card := by
              rw [Finset.card_erase_of_mem hyS, Finset.card_erase_of_mem hxS,
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
          _ = ∑ _col ∈ (S.erase (f x)).erase (f y), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun col hcol => hfib_pos col
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).2).1)
      change ∑ c ∈ S, (fib c).card ≤ r at hfib_sum
      omega
    have hx1 := hfib_pos (f x) hfxv
    have hy1 := hfib_pos (f y) hfyv
    by_cases hfx1 : (fib (f x)).card = 1
    · have hxm : x ∈ fib (f x) := Finset.mem_filter.mpr ⟨hxN, rfl⟩
      have heq1 : fib (f x) = {x} := (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr hxm) (by rw [hfx1, Finset.card_singleton])).symm
      refine (hnoB x hx y hy hxy hna).1 ?_
      intro w hw hfw
      have hm : w ∈ fib (f x) := Finset.mem_filter.mpr ⟨hw, hfw⟩
      rw [heq1, Finset.mem_singleton] at hm; exact Or.inl hm
    · have hfy1 : (fib (f y)).card = 1 := by omega
      have hym : y ∈ fib (f y) := Finset.mem_filter.mpr ⟨hyN, rfl⟩
      have heq1 : fib (f y) = {y} := (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr hym) (by rw [hfy1, Finset.card_singleton])).symm
      refine (hnoB x hx y hy hxy hna).2 ?_
      intro w hw hfw
      have hm : w ∈ fib (f y) := Finset.mem_filter.mpr ⟨hw, hfw⟩
      rw [heq1, Finset.mem_singleton] at hm; exact Or.inr hm

/-- **Lemma 9.3 (`lem:local`, Structural Consequence of Failure)**:
If `tryLocalMoves G V r f = none` on a proper coloring `f` under `HasOreOn G V (2 * r)` (`3 ≤ r`),
then:
1. Every vertex `v ∈ V` sees ALL `r - 1` colors other than `f v` (hence `δ(G[V]) ≥ r - 1`),
2. `Δ(G[V]) ≤ r`, and
3. For every `v ∈ V`, `inNbrsDf G V f v` is a CLIQUE! -/
theorem tryLocalMoves_none_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r}
    (hr : 3 ≤ r) (hOre : HasOreOn G V (2 * r)) (hprop : IsProperOn G V r f)
    (hnone : tryLocalMoves G V r f = none) :
    (∀ v ∈ V, ∀ col : Fin r, col ≠ f v → ∃ y ∈ nbrsIn G V v, f y = col) ∧
    (∀ v ∈ V, r - 1 ≤ degIn G V v) ∧
    (∀ v ∈ V, degIn G V v ≤ r) ∧
    (∀ v ∈ V, IsCliqueIn G (inNbrsDf G V f v)) := by
  have hA : tryLocalMoveA G V r f = none := by
    unfold tryLocalMoves at hnone
    cases ha : tryLocalMoveA G V r f with
    | none => rfl
    | some _ => rw [ha] at hnone; cases hnone
  have hB : tryLocalMoveB G V r f = none := by
    unfold tryLocalMoves at hnone; rw [hA] at hnone; exact hnone
  unfold tryLocalMoveB at hB
  have cen (v) (hv : v ∈ V) := center_none G hr hOre hprop hA hv
    (List.findSome?_eq_none_iff.mp hB v ((Finset.mem_sort _).mpr hv))
  exact ⟨(missing_none G hA).1, (missing_none G hA).2,
    fun v hv => (cen v hv).1, fun v hv => (cen v hv).2⟩

/-! ### 2. Self-Contained Zero-Axiom Proof of `exists_nonbasic_port_pair` (for `lem:keep`) -/

/-- Helper: adding a new edge `x - y` between vertices in DISTINCT parts (or already adjacent)
preserves `HasBasicDecomp` backwards (gives `HasBasicDecomp G H r`). -/
lemma hasBasicDecomp_of_addEdge_between_parts (G : SimpleGraph (Fin N))
    {H : Finset (Fin N)} {r : ℕ} {x y : Fin N}
    {ps : List (Finset (Fin N))} (hpw : ps.Pairwise Disjoint)
    (hcov : ps.foldr (· ∪ ·) ∅ = H) (hall : ∀ P ∈ ps, IsBasicPart (addEdge G x y) r P)
    (hsep : G.Adj x y ∨ ∀ P ∈ ps, ¬ (x ∈ P ∧ y ∈ P)) :
    HasBasicDecomp G H r := by
  refine ⟨ps, hpw, hcov, fun P hP => ?_⟩
  have hsame_adj : ∀ u ∈ P, ∀ v ∈ P, (addEdge G x y).Adj u v ↔ G.Adj u v := by
    intro u hu v hv
    constructor
    · rintro (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact h
      · rcases hsep with h | hno
        · exact h
        · exact absurd ⟨hu, hv⟩ (hno P hP)
      · rcases hsep with h | hno
        · exact h.symm
        · exact absurd ⟨hv, hu⟩ (hno P hP)
    · exact Or.inl
  rcases hall P hP with ⟨hPc, hcl⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
  · exact Or.inl ⟨hPc, fun u hu v hv huv => (hsame_adj u hu v hv).mp (hcl u hu v hv huv)⟩
  · refine Or.inr ⟨T, hTm, f, hfinj, hfimg, fun i j => ?_⟩
    rw [← hsame_adj (f i) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      (f j) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))]
    exact hfadj i j

/-- Helper: in any basic decomposition `ps` of `V \ Q`, replacing one nonempty part `B ∈ ps` by `B ∪ Q`
(when `B ∪ Q` is a basic part in `G`) gives a basic decomposition of `V`! -/
lemma hasBasicDecomp_replace_part (G : SimpleGraph (Fin N))
    {V Q B : Finset (Fin N)} {r : ℕ} (hQV : Q ⊆ V) (hBne : B.Nonempty)
    {ps : List (Finset (Fin N))} (hpw : ps.Pairwise Disjoint)
    (hcov : ps.foldr (· ∪ ·) ∅ = V \ Q) (hBmem : B ∈ ps)
    (hothers : ∀ P ∈ ps, P ≠ B → IsBasicPart G r P)
    (hBQ : IsBasicPart G r (B ∪ Q)) :
    HasBasicDecomp G V r := by
  have hrest : HasBasicDecomp G ((V \ Q) \ B) r := by
    suffices ∀ (ls : List (Finset (Fin N))), ls.Pairwise Disjoint → B ∈ ls →
        (∀ P ∈ ls, P ≠ B → IsBasicPart G r P) →
        HasBasicDecomp G (ls.foldr (· ∪ ·) ∅ \ B) r by
      rw [← hcov]; exact this ps hpw hBmem hothers
    intro ls; induction ls with
    | nil => intro _ h _; simp at h
    | cons P tl ih =>
      intro hpl hmem hoth
      have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
      have hdisjP : Disjoint P (tl.foldr (· ∪ ·) ∅) := by
        clear ih hoth hpt hpl hmem
        induction tl with
        | nil => simp
        | cons R tl' ihr =>
          exact Finset.disjoint_union_right.mpr
            ⟨hph R List.mem_cons_self, ihr (fun S hS => hph S (List.mem_cons_of_mem R hS))⟩
      rcases List.mem_cons.mp hmem with hBP | hBtl
      · subst B
        refine ⟨tl, hpt, ?_, fun R hR => hoth R (List.mem_cons_of_mem P hR) (fun heq => by
          obtain ⟨x, hx⟩ := hBne
          exact Finset.disjoint_left.mp (hph R hR) hx (heq.symm ▸ hx))⟩
        simp only [List.foldr_cons]; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun hx => ⟨Or.inr hx, Finset.disjoint_right.mp hdisjP hx⟩, fun ⟨h1, h2⟩ => h1.resolve_left h2⟩
      · obtain ⟨ls', hpw', hcov', hall'⟩ := ih hpt hBtl (fun R hR hne => hoth R (List.mem_cons_of_mem P hR) hne)
        have hPB : Disjoint P B := hph B hBtl
        have hPneB : P ≠ B := fun heq => by
          subst heq; obtain ⟨x, hx⟩ := hBne; exact Finset.disjoint_left.mp hPB hx hx
        refine ⟨P :: ls', List.pairwise_cons.mpr ⟨fun R hR =>
          Disjoint.mono_right (Finset.Subset.trans (part_subset_of_cov hcov' hR) Finset.sdiff_subset) hdisjP, hpw'⟩,
          ?_, fun R hR => by
            rcases List.mem_cons.mp hR with hRP | hR'
            · subst R; exact hoth P List.mem_cons_self hPneB
            · exact hall' R hR'⟩
        simp only [List.foldr_cons, hcov']; ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hxP | ⟨hxtl, hxNB⟩)
          · exact ⟨Or.inl hxP, Finset.disjoint_left.mp hPB hxP⟩
          · exact ⟨Or.inr hxtl, hxNB⟩
        · rintro ⟨hxP | hxtl, hxNB⟩
          · exact Or.inl hxP
          · exact Or.inr ⟨hxtl, hxNB⟩
  have hBV : B ⊆ V \ Q := part_subset_of_cov hcov hBmem
  have hBQ_sub : B ∪ Q ⊆ V := Finset.union_subset (Finset.Subset.trans hBV Finset.sdiff_subset) hQV
  have hdiff_eq : V \ (B ∪ Q) = (V \ Q) \ B := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  rw [← hdiff_eq] at hrest
  exact hasBasicDecomp_of_insert_part G hBQ_sub hBQ hrest

/-- Every nonclique template `T ∈ templatesFor r` has NO vertex of degree `r - 1` lying in an `r`-clique! -/
lemma template_no_lowdeg_in_Kr {r : ℕ} {T : BasicTemplate} (hT : T ∈ templatesFor r) :
    ∀ u : Fin T.h, T.deg u = T.r - 1 →
      ∀ S : Finset (Fin T.h), u ∈ S → S.card = T.r →
        ¬ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → T.adj i j = true) := by
  -- Even simpler: every vertex `u` of `T` with `T.deg u = T.r - 1` has a pair of nonadjacent neighbors in `T`!
  have hna : ∀ u : Fin T.h, T.deg u = T.r - 1 →
      ∃ a b : Fin T.h, a ≠ b ∧ T.adj u a = true ∧ T.adj u b = true ∧ T.adj a b = false := by
    unfold templatesFor at hT
    split at hT
    · simp only [List.mem_singleton] at hT; subst hT; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp at hT
  intro u hdu S huS hSc hcl
  obtain ⟨a, b, hab, hua, hub, hnab⟩ := hna u hdu
  -- Since `S \ {u} ⊆ N_T(u)` and both have card `T.r - 1`, `N_T(u) = S \ {u}`, so `a, b ∈ S`!
  have hsub : S.erase u ⊆ Finset.univ.filter (fun j : Fin T.h => T.adj u j = true) := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcl u huS j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm⟩
  have heq : S.erase u = Finset.univ.filter (fun j : Fin T.h => T.adj u j = true) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem huS, hSc]; unfold BasicTemplate.deg at hdu; omega)
  have haS : a ∈ S := Finset.mem_of_mem_erase (heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hua⟩)
  have hbS : b ∈ S := Finset.mem_of_mem_erase (heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hub⟩)
  have := hcl a haS b hbS hab; rw [hnab] at this; cases this

set_option maxHeartbeats 2000000 in
/-- When a degree-two vertex contacts a triangle, the opposite edge of the
triangle is shared with a second triangle. The contact is a tip of a diamond. -/
lemma r3_template_deg2_tri_is_diamond {T : BasicTemplate} (hT : T ∈ templatesFor 3) :
    ∀ u : Fin T.h, T.deg u = 2 →
    ∀ a : Fin T.h, T.adj u a = true →
    ∀ c : Fin T.h, T.adj a c = true →
    ∀ d : Fin T.h, T.adj a d = true → T.adj c d = true →
      ∃ b : Fin T.h, b ≠ a ∧ T.adj c b = true ∧ T.adj d b = true := by
  simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 12000000 in
/-- Delete the second of two disjoint triangles joined by an edge. Either a
saturated vertex loses two neighbors, or a new degree-two vertex contacts
the first triangle. Test edges before enumerating the remaining indices. -/
private lemma r3_triangle_cut {T : BasicTemplate} (hT : T ∈ templatesFor 3) :
    ∀ x a : Fin T.h, T.adj x a = true →
    ∀ d : Fin T.h, T.adj x d = true → T.adj a d = true →
    ∀ y : Fin T.h, T.adj x y = true →
    ∀ b : Fin T.h, T.adj y b = true →
    ∀ c : Fin T.h, T.adj y c = true → T.adj b c = true →
    ({x, a, d} : Finset (Fin T.h)) ∩ {y, b, c} = ∅ →
      ∃ j : Fin T.h, j ∉ ({y, b, c} : Finset (Fin T.h)) ∧ j ≠ x ∧ T.deg j = 3 ∧
        let count := (Finset.univ.filter (fun k : Fin T.h =>
          k ∉ ({y, b, c} : Finset (Fin T.h)) ∧ T.adj j k = true)).card
        count < 2 ∨ (count = 2 ∧ T.adj j a = true ∧ j ≠ a ∧ j ≠ d ∧ T.deg d = 3) := by
  simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 2400000 in
/-- Helper: in `F_3` or `F_4`, every vertex `w` of a `K_4` has `deg = 4`, its unique neighbor `x`
outside that `K_4` is adjacent to ANOTHER vertex of that `K_4`, AND the entire `K_4` has AT MOST `2`
neighbors outside itself in the template! -/
lemma r4_template_K4_outside_le2 {T : BasicTemplate} (hT : T ∈ templatesFor 4) :
    ∀ a b c d : Fin T.h, a < b → b < c → c < d →
      T.adj a b = true → T.adj a c = true → T.adj a d = true →
      T.adj b c = true → T.adj b d = true → T.adj c d = true →
      let K : Finset (Fin T.h) := {a, b, c, d}
      (∀ w ∈ K, T.deg w = 4) ∧
      (Finset.univ.filter (fun u : Fin T.h => u ∉ K ∧ ∃ w ∈ K, T.adj u w = true)).card ≤ 2 ∧
      (∀ u : Fin T.h, u ∉ K → ∀ w ∈ K, T.adj u w = true → ∃ w' ∈ K, w' ≠ w ∧ T.adj u w' = true) := by
  simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl <;> decide

/-- Helper: build an `IsInducedCopy G T (B ∪ Q)` from an explicit list `vs : List (Fin N)` of length `T.h`! -/
lemma isInducedCopy_of_vertexList (G : SimpleGraph (Fin N)) {T : BasicTemplate}
    {S : Finset (Fin N)} {vs : List (Fin N)} (hlen : vs.length = T.h) (hnd : vs.Nodup)
    (hset : vs.toFinset = S)
    (hadj : ∀ i j : Fin T.h, G.Adj (vs[i.val]'(by omega)) (vs[j.val]'(by omega)) ↔ T.adj i j = true) :
    IsInducedCopy G T S := by
  let f : Fin T.h → Fin N := fun i => vs[i.val]'(by omega)
  refine ⟨f, ?_, ?_, hadj⟩
  · intro i j hij
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have := congrArg Fin.val (hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij)
    exact Fin.ext (by simpa using this)
  · rw [← hset]; ext x; simp only [f, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨i, rfl⟩; exact List.getElem_mem (by omega)
    · intro hx; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx; exact ⟨⟨k, by omega⟩, rfl⟩

def gluedAdj {r : ℕ} (T_in : BasicTemplate) (ix iy : Fin T_in.h) (portOf : Fin r → Fin T_in.h) :
    (Fin T_in.h ⊕ Fin r) → (Fin T_in.h ⊕ Fin r) → Bool
  | Sum.inl a, Sum.inl b => T_in.adj a b && !(a == ix && b == iy) && !(a == iy && b == ix)
  | Sum.inl a, Sum.inr k => portOf k == a
  | Sum.inr k, Sum.inl a => portOf k == a
  | Sum.inr k1, Sum.inr k2 => k1 != k2

private lemma deleted_edge_iff {m : ℕ} (p : Bool) (a b i j : Fin m) :
    (p && !(a == i && b == j) && !(a == j && b == i)) = true ↔
      p = true ∧ ¬ (a = i ∧ b = j) ∧ ¬ (a = j ∧ b = i) := by
  have hnot : ∀ v : Bool, (!v) = true ↔ ¬ v = true := by decide
  simp only [Bool.and_eq_true, hnot, beq_iff_eq, and_assoc]

private lemma glue_template_by_decide {r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {T_in T_out : BasicTemplate} (hTout : T_out ∈ templatesFor r)
    {B Q : Finset (Fin N)} {x y : Fin N}
    (hdisj : Disjoint B Q) (hna : ¬ G.Adj x y)
    {f : Fin T_in.h → Fin N} (hfinj : Function.Injective f) (hfimg : Finset.univ.image f = B)
    (hfadj : ∀ i j : Fin T_in.h, (addEdge G x y).Adj (f i) (f j) ↔ T_in.adj i j = true)
    {ix iy : Fin T_in.h} (hfx : f ix = x) (hfy : f iy = y)
    {q : Fin r → Fin N} (hqinj : Function.Injective q) (hqimg : Finset.univ.image q = Q)
    (hQcl : IsCliqueIn G Q)
    (portOf : Fin r → Fin T_in.h)
    (hport : ∀ k : Fin r, nbrsIn G B (q k) = {f (portOf k)})
    (σ : Fin T_out.h → Fin T_in.h ⊕ Fin r)
    (hσinj : ∀ i j : Fin T_out.h, σ i = σ j → i = j)
    (hσsurj : ∀ a : Fin T_in.h ⊕ Fin r, ∃ i : Fin T_out.h, σ i = a)
    (hσadj : ∀ i j : Fin T_out.h, T_out.adj i j = gluedAdj T_in ix iy portOf (σ i) (σ j)) :
    IsBasicPart G r (B ∪ Q) := by
  refine Or.inr ⟨T_out, hTout, ?_⟩
  let φ : Fin T_in.h ⊕ Fin r → Fin N := Sum.elim f q
  have hφinj : Function.Injective φ := by
    intro a b hab
    cases a with
    | inl i => cases b with
      | inl j => exact congrArg Sum.inl (hfinj hab)
      | inr k =>
        exfalso
        change f i = q k at hab
        have hi : f i ∈ B := hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
        rw [hab] at hi
        exact Finset.disjoint_left.mp hdisj hi (hqimg ▸ Finset.mem_image_of_mem q (Finset.mem_univ k))
    | inr k => cases b with
      | inl j =>
        exfalso
        change q k = f j at hab
        have hj : f j ∈ B := hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
        rw [← hab] at hj
        exact Finset.disjoint_left.mp hdisj hj (hqimg ▸ Finset.mem_image_of_mem q (Finset.mem_univ k))
      | inr l => exact congrArg Sum.inr (hqinj hab)
  refine ⟨φ ∘ σ, fun i j h => hσinj i j (hφinj h), ?_, ?_⟩
  · ext z; simp only [Function.comp_apply, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
    rw [← hfimg, ← hqimg]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      cases σ i with
      | inl a => exact Or.inl ⟨a, rfl⟩
      | inr k => exact Or.inr ⟨k, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨k, rfl⟩)
      · obtain ⟨i, hi⟩ := hσsurj (Sum.inl a); exact ⟨i, by simp [φ, hi]⟩
      · obtain ⟨i, hi⟩ := hσsurj (Sum.inr k); exact ⟨i, by simp [φ, hi]⟩
  · intro i j
    rw [Function.comp_apply, Function.comp_apply, hσadj i j]
    have hG_on_B : ∀ a b : Fin T_in.h, G.Adj (f a) (f b) ↔
        (T_in.adj a b && !(a == ix && b == iy) && !(a == iy && b == ix)) = true := by
      intro a b
      rw [deleted_edge_iff]
      constructor
      · intro h
        refine ⟨(hfadj a b).mp (Or.inl h), ?_, ?_⟩
        · rintro ⟨ha, hb⟩; rw [ha, hb, hfx, hfy] at h; exact hna h
        · rintro ⟨ha, hb⟩; rw [ha, hb, hfx, hfy] at h; exact hna h.symm
      · rintro ⟨ht, h1, h2⟩
        rcases (hfadj a b).mpr ht with h | ⟨_, ⟨hax, hby⟩ | ⟨hay, hbx⟩⟩
        · exact h
        · exact False.elim (h1 ⟨hfinj (hax.trans hfx.symm), hfinj (hby.trans hfy.symm)⟩)
        · exact False.elim (h2 ⟨hfinj (hay.trans hfy.symm), hfinj (hbx.trans hfx.symm)⟩)
    have hq_adj_f : ∀ (k : Fin r) (a : Fin T_in.h), G.Adj (q k) (f a) ↔ (portOf k == a) = true := by
      intro k a; rw [beq_iff_eq]; constructor
      · intro h
        have hm : f a ∈ nbrsIn G B (q k) := (mem_nbrsIn G).mpr ⟨hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ a), h⟩
        rw [hport k, Finset.mem_singleton] at hm
        exact (hfinj hm).symm
      · intro h; subst h
        have hm : f (portOf k) ∈ nbrsIn G B (q k) := hport k ▸ Finset.mem_singleton_self _
        exact ((mem_nbrsIn G).mp hm).2
    cases σ i with
    | inl a => cases σ j with
      | inl b => exact hG_on_B a b
      | inr k => rw [G.adj_comm]; exact hq_adj_f k a
    | inr k => cases σ j with
      | inl a => exact hq_adj_f k a
      | inr l =>
        change G.Adj (q k) (q l) ↔ (k != l) = true
        rw [bne_iff_ne]
        constructor
        · intro h heq; subst heq; exact G.loopless.irrefl _ h
        · intro hne
          exact hQcl (q k) (hqimg ▸ Finset.mem_image_of_mem q (Finset.mem_univ k))
            (q l) (hqimg ▸ Finset.mem_image_of_mem q (Finset.mem_univ l)) (fun h => hne (hqinj h))

private abbrev tmplK4 : BasicTemplate :=
  { r := 4, h := 4, adj := fun i j => i != j }

set_option maxHeartbeats 3000000 in
/-- **Explicit Gluing Lemma for `|P| = 2`, `r = 4` (`K_4 → F_3`, `F_3 → F_4`)**:
If `Q` is a `K_4` disjoint from `B`, `x ≠ y ∈ B`, `¬ G.Adj x y`, every `q ∈ Q` has a unique neighbor
in `B` which is `x` (for 2 vertices `q0, q1`) or `y` (for 2 vertices `q2, q3`), and `B` is a `K_4` or `F_3`
in `addEdge G x y` with `deg_{B}(x) = deg_{B}(y) = 3`, then `B ∪ Q` is an induced `F_3` or `F_4` in `G`! -/
lemma glue_r4_two_ports (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {Q B : Finset (Fin N)} {x y : Fin N}
    (hdisj : Disjoint B Q) (hQc : Q.card = 4) (hQcl : IsCliqueIn G Q)
    (hxB : x ∈ B) (hyB : y ∈ B) (hxy : x ≠ y) (hna : ¬ G.Adj x y)
    (hq_nbrs : ∀ q ∈ Q, (nbrsIn G B q = {x} ∨ nbrsIn G B q = {y}))
    (hcnt_x : (Q.filter (fun q => G.Adj q x)).card = 2)
    (hcnt_y : (Q.filter (fun q => G.Adj q y)).card = 2)
    (hB_basic : IsBasicPart (addEdge G x y) 4 B)
    (hdx : degIn (addEdge G x y) B x = 3) (hdy : degIn (addEdge G x y) B y = 3) :
    IsBasicPart G 4 (B ∪ Q) := by
  -- Extract the 4 vertices of `Q` as `q0, q1` (adjacent to `x`) and `q2, q3` (adjacent to `y`)!
  obtain ⟨q0, q1, hq01, hQx⟩ := Finset.card_eq_two.mp hcnt_x
  obtain ⟨q2, q3, hq23, hQy⟩ := Finset.card_eq_two.mp hcnt_y
  have hq0m : q0 ∈ Q ∧ G.Adj q0 x :=
    Finset.mem_filter.mp (show q0 ∈ Q.filter (fun q => G.Adj q x) from by rw [hQx]; simp)
  have hq1m : q1 ∈ Q ∧ G.Adj q1 x :=
    Finset.mem_filter.mp (show q1 ∈ Q.filter (fun q => G.Adj q x) from by rw [hQx]; simp)
  have hq2m : q2 ∈ Q ∧ G.Adj q2 y :=
    Finset.mem_filter.mp (show q2 ∈ Q.filter (fun q => G.Adj q y) from by rw [hQy]; simp)
  have hq3m : q3 ∈ Q ∧ G.Adj q3 y :=
    Finset.mem_filter.mp (show q3 ∈ Q.filter (fun q => G.Adj q y) from by rw [hQy]; simp)
  have hq0_n : nbrsIn G B q0 = {x} := (hq_nbrs q0 hq0m.1).resolve_right (fun hy1 => by
    have : x ∈ nbrsIn G B q0 := (mem_nbrsIn G).mpr ⟨hxB, hq0m.2⟩
    rw [hy1, Finset.mem_singleton] at this; exact hxy this)
  have hq1_n : nbrsIn G B q1 = {x} := (hq_nbrs q1 hq1m.1).resolve_right (fun hy1 => by
    have : x ∈ nbrsIn G B q1 := (mem_nbrsIn G).mpr ⟨hxB, hq1m.2⟩
    rw [hy1, Finset.mem_singleton] at this; exact hxy this)
  have hq2_n : nbrsIn G B q2 = {y} := (hq_nbrs q2 hq2m.1).resolve_left (fun hx1 => by
    have : y ∈ nbrsIn G B q2 := (mem_nbrsIn G).mpr ⟨hyB, hq2m.2⟩
    rw [hx1, Finset.mem_singleton] at this; exact hxy this.symm)
  have hq02 : q0 ≠ q2 := fun h => by rw [h, hq2_n] at hq0_n; exact hxy (Finset.singleton_injective hq0_n.symm)
  have hq12 : q1 ≠ q2 := fun h => by rw [h, hq2_n] at hq1_n; exact hxy (Finset.singleton_injective hq1_n.symm)
  have hq3_n : nbrsIn G B q3 = {y} := (hq_nbrs q3 hq3m.1).resolve_left (fun hx1 => by
    have : y ∈ nbrsIn G B q3 := (mem_nbrsIn G).mpr ⟨hyB, hq3m.2⟩
    rw [hx1, Finset.mem_singleton] at this; exact hxy this.symm)
  have hq03 : q0 ≠ q3 := fun h => by rw [h, hq3_n] at hq0_n; exact hxy (Finset.singleton_injective hq0_n.symm)
  have hq13 : q1 ≠ q3 := fun h => by rw [h, hq3_n] at hq1_n; exact hxy (Finset.singleton_injective hq1_n.symm)
  let q : Fin 4 → Fin N := ![q0, q1, q2, q3]
  have hqinj : Function.Injective q := by
    intro i j h; fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h hq01 | exact absurd h.symm hq01
      | exact absurd h hq02 | exact absurd h.symm hq02
      | exact absurd h hq03 | exact absurd h.symm hq03
      | exact absurd h hq12 | exact absurd h.symm hq12
      | exact absurd h hq13 | exact absurd h.symm hq13
      | exact absurd h hq23 | exact absurd h.symm hq23
  have hqimg : Finset.univ.image q = Q := by
    have hsub : Finset.univ.image q ⊆ Q := by
      intro z hz; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      fin_cases k <;> first | exact hq0m.1 | exact hq1m.1 | exact hq2m.1 | exact hq3m.1
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin, hQc])
  rcases hB_basic with ⟨hB4, hBcl⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
  · -- `B` is `K_4` in `addEdge G x y` → `B ∪ Q` is `tmplF3`!
    -- List `B = {x, y, b1, b2}` and set `vs = [q0, q1, q2, q3, x, y, b1, b2]`!
    have hrem2 : ((B.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyB⟩), Finset.card_erase_of_mem hxB, hB4]
    obtain ⟨b1, b2, hb12, hb_eq⟩ := Finset.card_eq_two.mp hrem2
    have hb1m := Finset.mem_erase.mp (show b1 ∈ (B.erase x).erase y by rw [hb_eq]; simp)
    have hb1x := Finset.mem_erase.mp hb1m.2
    have hb2m := Finset.mem_erase.mp (show b2 ∈ (B.erase x).erase y by rw [hb_eq]; simp)
    have hb2x := Finset.mem_erase.mp hb2m.2
    let f : Fin 4 → Fin N := ![x, y, b1, b2]
    have hfinj : Function.Injective f := by
      intro i j h; fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h hxy | exact absurd h.symm hxy
        | exact absurd h hb1x.1 | exact absurd h.symm hb1x.1
        | exact absurd h hb2x.1 | exact absurd h.symm hb2x.1
        | exact absurd h hb1m.1 | exact absurd h.symm hb1m.1
        | exact absurd h hb2m.1 | exact absurd h.symm hb2m.1
        | exact absurd h hb12 | exact absurd h.symm hb12
    have hfimg : Finset.univ.image f = B := by
      have hsub : Finset.univ.image f ⊆ B := by
        intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        fin_cases i <;> first | exact hxB | exact hyB | exact hb1x.2 | exact hb2x.2
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin, hB4])
    have hfadj : ∀ i j : Fin 4, (addEdge G x y).Adj (f i) (f j) ↔ tmplK4.adj i j = true := fun i j => by
      change _ ↔ (i != j) = true
      rw [bne_iff_ne]
      constructor
      · intro h heq; subst heq; exact (addEdge G x y).loopless.irrefl _ h
      · intro hne; exact hBcl (f i) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
          (f j) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)) (fun h => hne (hfinj h))
    exact glue_template_by_decide G (r := 4) (T_in := tmplK4) (T_out := tmplF3)
      (ix := 0) (iy := 1) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj rfl rfl
      hqinj hqimg hQcl ![0, 0, 1, 1]
      (fun k => by fin_cases k <;> first | exact hq0_n | exact hq1_n | exact hq2_n | exact hq3_n)
      ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
      (by decide) (by decide) (by decide)
  · -- `B` is `F_2, F_3, F_4` in `addEdge G x y`: ONLY `F_3` has vertices of deg 3 (`6` and `7`)!
    simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hTm
    obtain ⟨ix, _, hfx⟩ := Finset.mem_image.mp (hfimg.symm ▸ hxB)
    obtain ⟨iy, _, hfy⟩ := Finset.mem_image.mp (hfimg.symm ▸ hyB)
    have hdeg_eq : ∀ i : Fin T.h, T.deg i = degIn (addEdge G x y) B (f i) := fun i => by
      have hbij : (Finset.univ.filter (fun j : Fin T.h => T.adj i j = true)).image f = nbrsIn (addEdge G x y) B (f i) := by
        ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
        exact ⟨fun ⟨j, hij, h⟩ => ⟨h ▸ hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j), h ▸ (hfadj i j).mpr hij⟩,
               fun ⟨hzB, hadj⟩ => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hzB); exact ⟨j, (hfadj i j).mp hadj, rfl⟩⟩
      unfold BasicTemplate.deg degIn; rw [← hbij, Finset.card_image_of_injective _ hfinj]
    have hdix : T.deg ix = 3 := by rw [hdeg_eq ix, hfx, hdx]
    have hdiy : T.deg iy = 3 := by rw [hdeg_eq iy, hfy, hdy]
    have hixy : ix ≠ iy := fun h => hxy (by rw [← hfx, ← hfy, h])
    rcases hTm with rfl | rfl | rfl
    · exact absurd hdix ((by decide : ∀ i : Fin 8, tmplF2.deg i ≠ 3) ix)
    · -- `B ≅ F_3` with `{ix, iy} = {6, 7}` → `B ∪ Q ≅ tmplF4`!
      have h67 : (ix = 6 ∧ iy = 7) ∨ (ix = 7 ∧ iy = 6) := by
        exact (by decide : ∀ i j : Fin 8, tmplF3.deg i = 3 → tmplF3.deg j = 3 → i ≠ j →
          (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6)) ix iy hdix hdiy hixy
      have hport : ∀ k : Fin 4, nbrsIn G B (q k) = {f ((![ix, ix, iy, iy] : Fin 4 → Fin 8) k)} := by
        intro k
        fin_cases k
        · exact hq0_n.trans (congrArg (fun u => ({u} : Finset (Fin N))) hfx.symm)
        · exact hq1_n.trans (congrArg (fun u => ({u} : Finset (Fin N))) hfx.symm)
        · exact hq2_n.trans (congrArg (fun u => ({u} : Finset (Fin N))) hfy.symm)
        · exact hq3_n.trans (congrArg (fun u => ({u} : Finset (Fin N))) hfy.symm)
      rcases h67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact glue_template_by_decide G (r := 4) (T_in := tmplF3) (T_out := tmplF4)
          (ix := 6) (iy := 7) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![6, 6, 7, 7] hport
          ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
            Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]
          (by decide) (by decide) (by decide)
      · exact glue_template_by_decide G (r := 4) (T_in := tmplF3) (T_out := tmplF4)
          (ix := 7) (iy := 6) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![7, 7, 6, 6] hport
          ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inl 6,
            Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]
          (by decide) (by decide) (by decide)
    · exact absurd hdix ((by decide : ∀ i : Fin 12, tmplF4.deg i ≠ 3) ix)

/-- Adjacency on `(T_in - ix iy) ∪_ports K_3` (where `q_k` (`k : Fin 3`) connects to `portOf k`). -/
abbrev gluedAdjR3 (T_in : BasicTemplate) (ix iy : Fin T_in.h) (portOf : Fin 3 → Fin T_in.h) :=
  gluedAdj T_in ix iy portOf

/-- Universal 1-line `decide`-checked gluing lemma for `r = 3`:
gluing `Q = {q0, q1, q2}` (`K_3`) onto `B - xy` (`B ≅ T_in` in `addEdge G x y`) produces `IsBasicPart G 3 (B ∪ Q)`! -/
lemma glue_template_r3_by_decide (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {T_in T_out : BasicTemplate} (hTout : T_out ∈ templatesFor 3)
    {B Q : Finset (Fin N)} {x y : Fin N}
    (hdisj : Disjoint B Q) (hna : ¬ G.Adj x y)
    {f : Fin T_in.h → Fin N} (hfinj : Function.Injective f) (hfimg : Finset.univ.image f = B)
    (hfadj : ∀ i j : Fin T_in.h, (addEdge G x y).Adj (f i) (f j) ↔ T_in.adj i j = true)
    {ix iy : Fin T_in.h} (hfx : f ix = x) (hfy : f iy = y)
    {q : Fin 3 → Fin N} (hqinj : Function.Injective q) (hqimg : Finset.univ.image q = Q)
    (hQcl : IsCliqueIn G Q)
    (portOf : Fin 3 → Fin T_in.h)
    (hport : ∀ k : Fin 3, nbrsIn G B (q k) = {f (portOf k)})
    (σ : Fin T_out.h → Fin T_in.h ⊕ Fin 3)
    (hσinj : ∀ i j : Fin T_out.h, σ i = σ j → i = j)
    (hσsurj : ∀ a : Fin T_in.h ⊕ Fin 3, ∃ i : Fin T_out.h, σ i = a)
    (hσadj : ∀ i j : Fin T_out.h, T_out.adj i j = gluedAdjR3 T_in ix iy portOf (σ i) (σ j)) :
    IsBasicPart G 3 (B ∪ Q) := by
  exact glue_template_by_decide G (T_in := T_in) (T_out := T_out) (ix := ix) (iy := iy)
    hTout hdisj hna hfinj hfimg hfadj hfx hfy hqinj hqimg hQcl portOf hport σ hσinj hσsurj hσadj

/-- Explicit `K_3` template helper (for unifying `K_3` with `glue_template_r3_by_decide`). -/
abbrev tmplK3 : BasicTemplate :=
  { r := 3, h := 3, adj := fun i j => i != j }

set_option maxHeartbeats 6000000 in
/-- **Gluing Lemma for `|P| = 2`, `r = 3` (`K_3 → F_5`, `F_5 → F_6`, `F_6 → F_7`, `F_8 → F_9`)**! -/
lemma glue_r3_two_ports (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {Q B : Finset (Fin N)} {x y : Fin N}
    (hdisj : Disjoint B Q) (hQc : Q.card = 3) (hQcl : IsCliqueIn G Q)
    (hxB : x ∈ B) (hyB : y ∈ B) (hxy : x ≠ y) (hna : ¬ G.Adj x y)
    (hq_nbrs : ∀ q ∈ Q, nbrsIn G B q = {x} ∨ nbrsIn G B q = {y})
    (hcnt_x : (Q.filter (fun q => G.Adj q x)).card = 2)
    (hcnt_y : (Q.filter (fun q => G.Adj q y)).card = 1)
    (hB_basic : IsBasicPart (addEdge G x y) 3 B)
    (hdx : degIn (addEdge G x y) B x = 2) :
    IsBasicPart G 3 (B ∪ Q) := by
  obtain ⟨q0, q1, hq01, hQx⟩ := Finset.card_eq_two.mp hcnt_x
  obtain ⟨q2, hQy⟩ := Finset.card_eq_one.mp hcnt_y
  have hq0m : q0 ∈ Q ∧ G.Adj q0 x :=
    Finset.mem_filter.mp (show q0 ∈ Q.filter (fun q => G.Adj q x) from by rw [hQx]; simp)
  have hq1m : q1 ∈ Q ∧ G.Adj q1 x :=
    Finset.mem_filter.mp (show q1 ∈ Q.filter (fun q => G.Adj q x) from by rw [hQx]; simp)
  have hq2m : q2 ∈ Q ∧ G.Adj q2 y :=
    Finset.mem_filter.mp (show q2 ∈ Q.filter (fun q => G.Adj q y) from by rw [hQy]; simp)
  have hq0_n : nbrsIn G B q0 = {x} := (hq_nbrs q0 hq0m.1).resolve_right (fun hy1 => by
    have : x ∈ nbrsIn G B q0 := (mem_nbrsIn G).mpr ⟨hxB, hq0m.2⟩
    rw [hy1, Finset.mem_singleton] at this; exact hxy this)
  have hq1_n : nbrsIn G B q1 = {x} := (hq_nbrs q1 hq1m.1).resolve_right (fun hy1 => by
    have : x ∈ nbrsIn G B q1 := (mem_nbrsIn G).mpr ⟨hxB, hq1m.2⟩
    rw [hy1, Finset.mem_singleton] at this; exact hxy this)
  have hq2_n : nbrsIn G B q2 = {y} := (hq_nbrs q2 hq2m.1).resolve_left (fun hx1 => by
    have : y ∈ nbrsIn G B q2 := (mem_nbrsIn G).mpr ⟨hyB, hq2m.2⟩
    rw [hx1, Finset.mem_singleton] at this; exact hxy this.symm)
  have hq02 : q0 ≠ q2 := fun h => by rw [h, hq2_n] at hq0_n; exact hxy (Finset.singleton_injective hq0_n.symm)
  have hq12 : q1 ≠ q2 := fun h => by rw [h, hq2_n] at hq1_n; exact hxy (Finset.singleton_injective hq1_n.symm)
  let q : Fin 3 → Fin N := ![q0, q1, q2]
  have hqinj : Function.Injective q := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd hab hq01 | exact absurd hab.symm hq01
      | exact absurd hab hq02 | exact absurd hab.symm hq02
      | exact absurd hab hq12 | exact absurd hab.symm hq12
  have hqimg : Finset.univ.image q = Q := by
    have hsub : Finset.univ.image q ⊆ Q := by
      intro z hz; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      fin_cases k <;> first | exact hq0m.1 | exact hq1m.1 | exact hq2m.1
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin, hQc])
  rcases hB_basic with ⟨hB3, hBcl⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
  · -- `B = K_3` → `F_5`!
    have hrem1 : ((B.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyB⟩), Finset.card_erase_of_mem hxB, hB3]
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hrem1
    have hbm := Finset.mem_erase.mp (show b ∈ (B.erase x).erase y by rw [hb_eq]; simp)
    have hbx := Finset.mem_erase.mp hbm.2
    let f : Fin 3 → Fin N := ![x, y, b]
    have hfinj : Function.Injective f := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij hxy | exact absurd hij.symm hxy
        | exact absurd hij hbx.1 | exact absurd hij.symm hbx.1
        | exact absurd hij hbm.1 | exact absurd hij.symm hbm.1
    have hfimg : Finset.univ.image f = B := by
      have hsub : Finset.univ.image f ⊆ B := by
        intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        fin_cases i <;> first | exact hxB | exact hyB | exact hbx.2
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin, hB3])
    have hfadj : ∀ i j : Fin 3, (addEdge G x y).Adj (f i) (f j) ↔ tmplK3.adj i j = true := fun i j => by
      change _ ↔ (i != j) = true
      rw [bne_iff_ne]
      constructor
      · intro h heq; subst heq; exact (addEdge G x y).loopless.irrefl _ h
      · intro hne; exact hBcl (f i) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
          (f j) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)) (fun h => hne (hfinj h))
    exact glue_template_r3_by_decide G (T_in := tmplK3) (T_out := tmplF5) (ix := 0) (iy := 1) (by simp [templatesFor])
      hdisj hna hfinj hfimg hfadj rfl rfl hqinj hqimg hQcl ![0, 0, 1]
      (fun k => by fin_cases k <;> first | exact hq0_n | exact hq1_n | exact hq2_n)
      ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 2, Sum.inl 1]
      (by decide) (by decide) (by decide)
  · -- `B` is `F_5, F_6, F_7, F_8, F_9, F_{10}` with `f ix = x`, `f iy = y`, `T.deg ix = 2`, `T.adj ix iy = true`!
    obtain ⟨ix, _, hfx⟩ := Finset.mem_image.mp (hfimg.symm ▸ hxB)
    obtain ⟨iy, _, hfy⟩ := Finset.mem_image.mp (hfimg.symm ▸ hyB)
    have hdeg_eq : T.deg ix = 2 := by
      have hbij : (Finset.univ.filter (fun j : Fin T.h => T.adj ix j = true)).image f = nbrsIn (addEdge G x y) B (f ix) := by
        ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
        exact ⟨fun ⟨j, hij, h⟩ => ⟨h ▸ hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j), h ▸ (hfadj ix j).mpr hij⟩,
               fun ⟨hzB, hadj⟩ => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hzB); exact ⟨j, (hfadj ix j).mp hadj, rfl⟩⟩
      unfold BasicTemplate.deg; rw [← Finset.card_image_of_injective _ hfinj, hbij, hfx]; exact hdx
    have hadj_xy : T.adj ix iy = true :=
      (hfadj ix iy).mp (by rw [hfx, hfy]; exact Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩)
    have hport : ∀ k : Fin 3, nbrsIn G B (q k) = {f ((![ix, ix, iy] : Fin 3 → Fin T.h) k)} := fun k => by
      fin_cases k
      · exact hq0_n.trans (congrArg (fun u => ({u} : Finset (Fin N))) hfx.symm)
      · exact hq1_n.trans (congrArg (fun u => ({u} : Finset (Fin N))) hfx.symm)
      · exact hq2_n.trans (congrArg (fun u => ({u} : Finset (Fin N))) hfy.symm)
    simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with rfl | rfl | rfl | rfl | rfl | rfl
    · -- `F_5`: `(ix, iy) ∈ {(4,5), (4,0), (5,4), (5,3)}` → `F_6`!
      have hcases : (ix = 4 ∧ iy = 5) ∨ (ix = 4 ∧ iy = 0) ∨ (ix = 5 ∧ iy = 4) ∨ (ix = 5 ∧ iy = 3) := by
        revert hdeg_eq hadj_xy; fin_cases ix <;> fin_cases iy <;> decide
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 4) (iy := 5) (T_out := tmplF6) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![4, 4, 5] hport ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 5]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 4) (iy := 0) (T_out := tmplF6) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![4, 4, 0] hport ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 4, Sum.inl 5]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 5) (iy := 4) (T_out := tmplF6) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![5, 5, 4] hport ![Sum.inl 3, Sum.inl 1, Sum.inl 2, Sum.inl 0, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 4]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 5) (iy := 3) (T_out := tmplF6) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![5, 5, 3] hport ![Sum.inl 3, Sum.inl 1, Sum.inl 2, Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 5, Sum.inl 4]
          (by decide) (by decide) (by decide)
    · -- `F_6`: `(ix, iy) ∈ {(8,3), (8,7)}` → `F_7`!
      have hcases : (ix = 8 ∧ iy = 3) ∨ (ix = 8 ∧ iy = 7) := by
        revert hdeg_eq hadj_xy; fin_cases ix <;> fin_cases iy <;> decide
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact glue_template_r3_by_decide G (T_in := tmplF6) (ix := 8) (iy := 3) (T_out := tmplF7) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![8, 8, 3] hport ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 8]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF6) (ix := 8) (iy := 7) (T_out := tmplF7) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![8, 8, 7] hport ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inl 8, Sum.inr 0, Sum.inr 1, Sum.inr 2]
          (by decide) (by decide) (by decide)
    · exfalso; revert hdeg_eq; fin_cases ix <;> decide
    · -- `F_8`: `(ix, iy) ∈ {(8,6), (8,7)}` → `F_9`!
      have hcases : (ix = 8 ∧ iy = 6) ∨ (ix = 8 ∧ iy = 7) := by
        revert hdeg_eq hadj_xy; fin_cases ix <;> fin_cases iy <;> decide
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact glue_template_r3_by_decide G (T_in := tmplF8) (ix := 8) (iy := 6) (T_out := tmplF9) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![8, 8, 6] hport ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 0, Sum.inr 1, Sum.inl 8]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF8) (ix := 8) (iy := 7) (T_out := tmplF9) (by simp [templatesFor]) hdisj hna hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![8, 8, 7] hport ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inl 8, Sum.inr 0, Sum.inr 1, Sum.inr 2]
          (by decide) (by decide) (by decide)
    · exfalso; revert hdeg_eq; fin_cases ix <;> decide
    · exfalso; revert hdeg_eq; fin_cases ix <;> decide

/-- Helper: in `r = 3`, if `H + xz` has `Δ ≤ 3` and a basic decomposition `ps`, and `B ⊆ V \ Q` has
`cutIn (addEdge G x z) B ((V \ Q) \ B) ≤ 1`, then EVERY independent set `I ⊆ B` in `addEdge G x z`
satisfies `3 * I.card ≤ B.card`! -/
lemma r3_indep_le_of_cut_le1 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {U B I : Finset (Fin N)} (hBU : B ⊆ U) (hIB : I ⊆ B)
    (hbd : HasBasicDecomp G U 3) (hcut : cutIn G B (U \ B) ≤ 1)
    (hInd : IsIndep G I) :
    3 * I.card ≤ B.card := by
  obtain ⟨ps, hpw, hcov, hall⟩ := hbd
  -- Since `cutIn G B (U \ B) ≤ 1` and every `r = 3` basic part has `cut ≥ 2`, NO part `P ∈ ps` is split by `B`!
  have hsum_le := sum_parts_cutIn_le G (H := B) hpw hcov
  have hnosplit : ∀ P ∈ ps, P ⊆ B ∨ Disjoint P B := by
    intro P hP
    by_cases h1 : (B ∩ P).Nonempty
    · by_cases h2 : (P \ B).Nonempty
      · exfalso
        have hPcut := basicPart_cut_ge G (by omega : 3 ≤ 3) (hall P hP) Finset.inter_subset_right h1
          (by obtain ⟨x, hx⟩ := h2; have ⟨hxP, hxNB⟩ := Finset.mem_sdiff.mp hx
              exact ⟨x, Finset.mem_sdiff.mpr ⟨hxP, fun hm => hxNB (Finset.mem_inter.mp hm).1⟩⟩)
        have hdiff : P \ (B ∩ P) = P \ B := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        rw [hdiff] at hPcut
        have hle : cutIn G (B ∩ P) (P \ B) ≤ (ps.map (fun Q => cutIn G (B ∩ Q) (Q \ B))).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨P, hP, rfl⟩)
        have hle' : cutIn G (B ∩ P) (P \ B) ≤ 1 := le_trans (le_trans hle hsum_le) hcut
        exact (by decide : ¬ (2 : ℕ) ≤ 1) (le_trans hPcut hle')
      · left; intro x hxP; by_contra hxNB; exact h2 ⟨x, Finset.mem_sdiff.mpr ⟨hxP, hxNB⟩⟩
    · right; exact Finset.disjoint_right.mpr (fun x hxB hxP => h1 ⟨x, Finset.mem_inter.mpr ⟨hxB, hxP⟩⟩)
  let psB := ps.filter (fun P => decide (P ⊆ B))
  have hpwB : psB.Pairwise Disjoint := hpw.filter _
  have hallB : ∀ P ∈ psB, IsBasicPart G 3 P := fun P hP => hall P (List.mem_of_mem_filter hP)
  have hcovB : psB.foldr (· ∪ ·) ∅ = B := by
    ext x; constructor
    · intro hx; obtain ⟨P, hP, hxP⟩ := mem_decomp_exists_part rfl hx; exact of_decide_eq_true (List.mem_filter.mp hP).2 hxP
    · intro hxB
      obtain ⟨P, hP, hxP⟩ := mem_decomp_exists_part hcov (hBU hxB)
      have hPB : P ⊆ B := (hnosplit P hP).resolve_right (fun hd => Finset.disjoint_left.mp hd hxP hxB)
      exact part_subset_of_cov rfl (List.mem_filter.mpr ⟨hP, decide_eq_true hPB⟩) hxP
  -- Induction over `psB` using `basicPart_alpha_and_div`!
  suffices ∀ (ls : List (Finset (Fin N))), ls.Pairwise Disjoint → (∀ P ∈ ls, IsBasicPart G 3 P) →
      ∀ J ⊆ ls.foldr (· ∪ ·) ∅, IsIndep G J → 3 * J.card ≤ (ls.foldr (· ∪ ·) ∅).card by
    have := this psB hpwB hallB I (hcovB.symm ▸ hIB) hInd; rwa [hcovB] at this
  intro ls; induction ls with
  | nil => intro _ _ J hJ _; rw [Finset.subset_empty.mp hJ]; simp
  | cons P tl ih =>
    intro hpl hbl J hJ hJi
    have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
    have hdisj : Disjoint P (tl.foldr (· ∪ ·) ∅) := by
      clear ih hbl hpt hpl hJ hJi
      induction tl with
      | nil => simp
      | cons R tl' ihr => exact Finset.disjoint_union_right.mpr ⟨hph R List.mem_cons_self, ihr (fun S hS => hph S (List.mem_cons_of_mem R hS))⟩
    have h1 := (basicPart_alpha_and_div G (by omega) (hbl P List.mem_cons_self)).2.2 (J ∩ P)
      Finset.inter_subset_right (fun u hu v hv => hJi u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
    have h2 := ih hpt (fun R hR => hbl R (List.mem_cons_of_mem P hR)) (J ∩ tl.foldr (· ∪ ·) ∅)
      Finset.inter_subset_right (fun u hu v hv => hJi u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
    simp only [List.foldr_cons] at hJ ⊢
    have hJeq : J = (J ∩ P) ∪ (J ∩ tl.foldr (· ∪ ·) ∅) := by
      ext u; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hu => by rcases Finset.mem_union.mp (hJ hu) with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩,
             fun h => by rcases h with ⟨hu, _⟩ | ⟨hu, _⟩ <;> exact hu⟩
    rw [hJeq, Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj),
        Finset.card_union_of_disjoint hdisj, Nat.mul_add]
    omega

set_option maxHeartbeats 14000000 in
/-- **Gluing Lemma for `|P| = 3`, `r = 3`, Subcase B1 (`z ∈ B_xy` → `F_8, F_9, F_{10}`)**:
All 10 rejected `(T, iz, ix, iy)` pairs are killed by an explicit independent set of size `T.h / 3 + 1`,
and all 10 surviving pairs glue directly to `F_8`, `F_9`, or `F_{10}`! -/
lemma glue_r3_three_ports_same_part (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q B : Finset (Fin N)} {x y z : Fin N}
    (hQV : Q ⊆ V) (hBV : B ⊆ V \ Q) (hDeg : ∀ v ∈ V, degIn G V v ≤ 3)
    (hQc : Q.card = 3) (hQcl : IsCliqueIn G Q)
    (hxB : x ∈ B) (hyB : y ∈ B) (hzB : z ∈ B)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnaxy : ¬ G.Adj x y) (hnaxz : ¬ G.Adj x z) (hnayz : ¬ G.Adj y z)
    {q : Fin 3 → Fin N} (hqinj : Function.Injective q) (hqimg : Finset.univ.image q = Q)
    (hq0 : nbrsIn G (V \ Q) (q 0) = {x}) (hq1 : nbrsIn G (V \ Q) (q 1) = {y}) (hq2 : nbrsIn G (V \ Q) (q 2) = {z})
    (hB_basic : IsBasicPart (addEdge G x y) 3 B)
    (hdz : degIn (addEdge G x y) B z = 2)
    (hbd_xz : HasBasicDecomp (addEdge G x z) (V \ Q) 3) :
    IsBasicPart G 3 (B ∪ Q) := by
  have hdisj : Disjoint B Q := Finset.disjoint_left.mpr (fun u hu => (Finset.mem_sdiff.mp (hBV hu)).2)
  have hqB : ∀ k : Fin 3, nbrsIn G B (q k) = {if k = 0 then x else if k = 1 then y else z} := by
    have restrict (a b : Fin N) (hb : b ∈ B) (ha : nbrsIn G (V \ Q) a = {b}) :
        nbrsIn G B a = {b} := by
      have hsub : nbrsIn G B a ⊆ nbrsIn G (V \ Q) a := fun u hu =>
        (mem_nbrsIn G).mpr ⟨hBV ((mem_nbrsIn G).mp hu).1, ((mem_nbrsIn G).mp hu).2⟩
      rw [ha] at hsub
      have hm : b ∈ nbrsIn G (V \ Q) a := ha.symm ▸ Finset.mem_singleton_self b
      exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr
        ((mem_nbrsIn G).mpr ⟨hb, ((mem_nbrsIn G).mp hm).2⟩))
    intro k
    fin_cases k
    · exact restrict (q 0) x hxB hq0
    · exact restrict (q 1) y hyB hq1
    · exact restrict (q 2) z hzB hq2
  -- First rule out `B = K_3` (since `x, z ∈ B` would imply `G.Adj x z`, contradicting `hnaxz`)!
  rcases hB_basic with ⟨_, hBcl⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
  · exfalso
    rcases hBcl x hxB z hzB hxz with h | ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩
    · exact hnaxz h
    · exact hyz h1.symm
    · exact hxy h2
  · obtain ⟨ix, _, hfx⟩ := Finset.mem_image.mp (hfimg.symm ▸ hxB)
    obtain ⟨iy, _, hfy⟩ := Finset.mem_image.mp (hfimg.symm ▸ hyB)
    obtain ⟨iz, _, hfz⟩ := Finset.mem_image.mp (hfimg.symm ▸ hzB)
    have hdeg_T : ∀ i : Fin T.h, T.deg i = degIn (addEdge G x y) B (f i) := fun i => by
      have hbij : (Finset.univ.filter (fun j : Fin T.h => T.adj i j = true)).image f = nbrsIn (addEdge G x y) B (f i) := by
        ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
        exact ⟨fun ⟨j, hij, h⟩ => ⟨h ▸ hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j), h ▸ (hfadj i j).mpr hij⟩,
               fun ⟨huB, hadj⟩ => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ huB); exact ⟨j, (hfadj i j).mp hadj, rfl⟩⟩
      unfold BasicTemplate.deg degIn; rw [← hbij, Finset.card_image_of_injective _ hfinj]
    have hdiz : T.deg iz = 2 := by rw [hdeg_T iz, hfz, hdz]
    have hadj_xy : T.adj ix iy = true := (hfadj ix iy).mp (by rw [hfx, hfy]; exact Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩)
    have hna_xz : T.adj ix iz = false := by
      cases h : T.adj ix iz
      · rfl
      · exfalso; rcases (hfadj ix iz).mpr h with h' | ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩
        · rw [hfx, hfz] at h'; exact hnaxz h'
        · exact hyz (hfz.symm.trans h1).symm
        · exact hxy (hfx.symm.trans h2)
    have hna_yz : T.adj iy iz = false := by
      cases h : T.adj iy iz
      · rfl
      · exfalso; rcases (hfadj iy iz).mpr h with h' | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · rw [hfy, hfz] at h'; exact hnayz h'
        · exact hxy (hfy.symm.trans h1).symm
        · exact hxz (hfz.symm.trans h2).symm
    -- Bound `cutIn (addEdge G x z) B ((V \ Q) \ B) ≤ T.cap - 1` (since `z` already lost 1 deg to `Q`, so `deg_H(z) ≤ 2`!):
    -- Wait: in `G[V]`, EVERY `u ∈ {x, y, z}` has `deg_G(u) ≤ 3` and `1` edge to `Q`, so `deg_{V \ Q}(u) ≤ 2`!
    -- Therefore in `H + xz = (addEdge G x z)[V \ Q]`:
    -- - `deg_{H+xz}(x) ≤ 3`, `deg_{H+xz}(z) ≤ 3`, `deg_{H+xz}(y) ≤ 2`!
    -- - `deg_{B in H+xz}(u) = deg_{B in H+xy}(u)` for `u ∉ {x, y, z}`,
    -- - `deg_{B in H+xz}(x) = T.deg ix`, `deg_{B in H+xz}(y) = T.deg iy - 1`, `deg_{B in H+xz}(z) = T.deg iz + 1 = 3`!
    -- So `∑ u ∈ B, (deg_{H+xz}(u) - deg_{B in H+xz}(u)) ≤ ∑_{i ≠ ix, iy, iz} (3 - T.deg i) ≤ 1` for `F_5, F_6, F_8`!!
    have hdeg_H_le : ∀ u ∈ V \ Q, degIn G (V \ Q) u ≤ 3 - (if u = x ∨ u = y ∨ u = z then 1 else 0) := by
      intro u hu
      have huV : u ∈ V := Finset.sdiff_subset hu
      have hdV := hDeg u huV
      have hsplit := degIn_sdiff G hQV u
      by_cases hxyz : u = x ∨ u = y ∨ u = z
      · simp only [eq_true hxyz, ↓reduceIte]
        have hpos : 1 ≤ degIn G Q u := by
          rcases hxyz with hu | hu | hu <;> subst u
          · exact Finset.card_pos.mpr ⟨q 0, (mem_nbrsIn G).mpr ⟨hqimg ▸ Finset.mem_image_of_mem q (Finset.mem_univ 0),
              ((mem_nbrsIn G).mp (hq0.symm ▸ Finset.mem_singleton_self x)).2.symm⟩⟩
          · exact Finset.card_pos.mpr ⟨q 1, (mem_nbrsIn G).mpr ⟨hqimg ▸ Finset.mem_image_of_mem q (Finset.mem_univ 1),
              ((mem_nbrsIn G).mp (hq1.symm ▸ Finset.mem_singleton_self y)).2.symm⟩⟩
          · exact Finset.card_pos.mpr ⟨q 2, (mem_nbrsIn G).mpr ⟨hqimg ▸ Finset.mem_image_of_mem q (Finset.mem_univ 2),
              ((mem_nbrsIn G).mp (hq2.symm ▸ Finset.mem_singleton_self z)).2.symm⟩⟩
        omega
      · simp only [eq_false hxyz, ↓reduceIte, Nat.sub_zero]; omega
    have hcut_xz_le : cutIn (addEdge G x z) B ((V \ Q) \ B) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin T.h)).filter (fun i => i ≠ ix ∧ i ≠ iy ∧ i ≠ iz), (3 - T.deg i) := by
      -- For every `u ∈ B`, `((V \ Q) \ B).filter (addEdge G x z).Adj u = ((V \ Q) \ B).filter G.Adj u` (since `x, z ∈ B`!)
      have hterm : ∀ i : Fin T.h,
          (((V \ Q) \ B).filter (fun v => (addEdge G x z).Adj (f i) v)).card ≤
            if i = ix ∨ i = iy ∨ i = iz then 0 else 3 - T.deg i := by
        intro i
        have hfiB : f i ∈ B := hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
        have hfilt_eq : ((V \ Q) \ B).filter (fun v => (addEdge G x z).Adj (f i) v) = nbrsIn G ((V \ Q) \ B) (f i) := by
          ext v; simp only [Finset.mem_filter, mem_nbrsIn, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hv1, hvNB⟩, h | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩
            · exact ⟨⟨hv1, hvNB⟩, h⟩
            · exact absurd hzB hvNB
            · exact absurd hxB hvNB
          · rintro ⟨hv, h⟩; exact ⟨hv, Or.inl h⟩
        rw [hfilt_eq]
        change degIn G ((V \ Q) \ B) (f i) ≤ _
        have hsplit := degIn_sdiff G hBV (f i)
        have hdeg_H := hdeg_H_le (f i) (hBV hfiB)
        have hdeg_B := degIn_addEdge_le G (x := x) (y := y) B (f i)
        rw [← hdeg_T i] at hdeg_B
        by_cases hi3 : i = ix ∨ i = iy ∨ i = iz
        · simp only [eq_true hi3, ↓reduceIte]
          have hfi3 : f i = x ∨ f i = y ∨ f i = z := by
            rcases hi3 with rfl | rfl | rfl
            · exact Or.inl hfx
            · exact Or.inr (Or.inl hfy)
            · exact Or.inr (Or.inr hfz)
          simp only [eq_true hfi3, ↓reduceIte] at hdeg_H
          have hports : ∀ u : Fin T.h, T.deg u = 2 →
              ∀ v w : Fin T.h, T.adj v w = true → T.adj v u = false →
              T.adj w u = false → T.deg v = 3 ∧ T.deg w = 3 := by
            simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hTm
            rcases hTm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          obtain ⟨hix3, hiy3⟩ := hports iz hdiz ix iy hadj_xy hna_xz hna_yz
          rcases hi3 with hi | hi | hi
          · rw [hi, hix3] at hdeg_B
            rw [hi] at hsplit hdeg_H ⊢
            split at hdeg_B <;> omega
          · rw [hi, hiy3] at hdeg_B
            rw [hi] at hsplit hdeg_H ⊢
            split at hdeg_B <;> omega
          · rw [hi, hdiz, hfz] at hdeg_B
            rw [ite_eq_right (show ¬ (z = x ∨ z = y) from
              fun h => h.elim hxz.symm hyz.symm), Nat.add_zero] at hdeg_B
            rw [hi, hfz] at hsplit hdeg_H ⊢
            omega
        · rw [ite_eq_right hi3]
          have hfi_not : ¬ (f i = x ∨ f i = y ∨ f i = z) := fun h => hi3 (by
            rcases h with h | h | h
            · exact Or.inl (hfinj (h.trans hfx.symm))
            · exact Or.inr (Or.inl (hfinj (h.trans hfy.symm)))
            · exact Or.inr (Or.inr (hfinj (h.trans hfz.symm))))
          rw [ite_eq_right hfi_not] at hdeg_H
          have hnotxy : ¬ (f i = x ∨ f i = y) :=
            fun h => hfi_not (h.imp_right Or.inl)
          rw [ite_eq_right hnotxy] at hdeg_B
          omega
      unfold cutIn
      rw [← hfimg, Finset.sum_image (fun a _ b _ h => hfinj h), hfimg]
      calc ∑ i : Fin T.h, (((V \ Q) \ B).filter (fun v => (addEdge G x z).Adj (f i) v)).card
          ≤ ∑ i : Fin T.h, (if i = ix ∨ i = iy ∨ i = iz then 0 else 3 - T.deg i) :=
            Finset.sum_le_sum (fun i _ => hterm i)
        _ = ∑ i ∈ (Finset.univ : Finset (Fin T.h)).filter (fun i => i ≠ ix ∧ i ≠ iy ∧ i ≠ iz), (3 - T.deg i) := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases h : i = ix ∨ i = iy ∨ i = iz
            · have hnot : ¬ (i ≠ ix ∧ i ≠ iy ∧ i ≠ iz) := by tauto
              rw [ite_eq_left h, ite_eq_right hnot]
            · have hok : i ≠ ix ∧ i ≠ iy ∧ i ≠ iz := by push Not at h; exact h
              rw [ite_eq_right h, ite_eq_left hok]
    -- Helper: kill any `(ix, iy, iz)` admitting an independent set `S ⊆ Fin T.h` of size `> T.h / 3` in `T - ix iy + ix iz`!
    have hkill_indep : (∑ i ∈ (Finset.univ : Finset (Fin T.h)).filter (fun i => i ≠ ix ∧ i ≠ iy ∧ i ≠ iz), (3 - T.deg i)) ≤ 1 →
        ∀ S : Finset (Fin T.h), T.h < 3 * S.card →
          (∀ a ∈ S, ∀ b ∈ S, (T.adj a b && !(a == ix && b == iy) && !(a == iy && b == ix)) = false ∧
            ¬ (a = ix ∧ b = iz) ∧ ¬ (a = iz ∧ b = ix)) → False := by
      intro hcut1 S hSbig hSind
      have hIsub : S.image f ⊆ B := fun u hu => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
        exact hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)
      have hIind : IsIndep (addEdge G x z) (S.image f) := by
        intro u hu v hv huv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        have ⟨h1, h2, h3⟩ := hSind a ha b hb
        rcases huv with hG | ⟨_, ⟨hax, hbz⟩ | ⟨haz, hbx⟩⟩
        · have ht := (hfadj a b).mp (Or.inl hG)
          have hnot_xy : ¬ (a = ix ∧ b = iy) := by rintro ⟨rfl, rfl⟩; rw [hfx, hfy] at hG; exact hnaxy hG
          have hnot_yx : ¬ (a = iy ∧ b = ix) := by rintro ⟨rfl, rfl⟩; rw [hfx, hfy] at hG; exact hnaxy hG.symm
          have hed := (deleted_edge_iff (T.adj a b) a b ix iy).mpr ⟨ht, hnot_xy, hnot_yx⟩
          rw [h1] at hed
          cases hed
        · exact h2 ⟨hfinj (hax.trans hfx.symm), hfinj (hbz.trans hfz.symm)⟩
        · exact h3 ⟨hfinj (haz.trans hfz.symm), hfinj (hbx.trans hfx.symm)⟩
      have hle := r3_indep_le_of_cut_le1 (addEdge G x z) hBV hIsub hbd_xz (le_trans hcut_xz_le hcut1) hIind
      rw [Finset.card_image_of_injective _ hfinj, ← hfimg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hle
      omega
    -- Port helper for `glue_template_r3_by_decide`:
    have hport_fn : ∀ k : Fin 3, nbrsIn G B (q k) = {f ((![ix, iy, iz] : Fin 3 → Fin T.h) k)} := fun k => by
      fin_cases k
      · exact (hqB 0).trans (congrArg (fun u => ({u} : Finset (Fin N))) hfx.symm)
      · exact (hqB 1).trans (congrArg (fun u => ({u} : Finset (Fin N))) hfy.symm)
      · exact (hqB 2).trans (congrArg (fun u => ({u} : Finset (Fin N))) hfz.symm)
    -- Also note: swapping `(ix, iy)` (when `iy < ix`) just swaps `q 0 ↔ q 1` (using `q' = ![q 1, q 0, q 2]`)!
    let qSwap : Fin 3 → Fin N := ![q 1, q 0, q 2]
    have hqSwap_inj : Function.Injective qSwap := fun a b h => by
      fin_cases a <;> fin_cases b <;> simp [qSwap] at h ⊢
      all_goals first | exact absurd (hqinj h) (by decide)
    have hqSwap_img : Finset.univ.image qSwap = Q := by
      apply Finset.eq_of_subset_of_card_le
      · rw [← hqimg]
        intro u hu
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
        fin_cases k
        · exact Finset.mem_image_of_mem q (Finset.mem_univ 1)
        · exact Finset.mem_image_of_mem q (Finset.mem_univ 0)
        · exact Finset.mem_image_of_mem q (Finset.mem_univ 2)
      · rw [Finset.card_image_of_injective _ hqSwap_inj, Finset.card_univ, Fintype.card_fin, hQc]
    have hport_swap : ∀ k : Fin 3, nbrsIn G B (qSwap k) = {f ((![iy, ix, iz] : Fin 3 → Fin T.h) k)} := fun k => by
      fin_cases k
      · exact hport_fn 1
      · exact hport_fn 0
      · exact hport_fn 2
    -- Dispatch across `T ∈ {F_5, F_6, F_7, F_8, F_9, F_{10}}`!
    simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with rfl | rfl | rfl | rfl | rfl | rfl
    · -- `T = F_5`!
      have hcut1 : (∑ i ∈ (Finset.univ : Finset (Fin 6)).filter (fun i => i ≠ ix ∧ i ≠ iy ∧ i ≠ iz), (3 - tmplF5.deg i)) ≤ 1 := by
        revert hdiz hadj_xy hna_xz hna_yz; fin_cases iz <;> fin_cases ix <;> fin_cases iy <;> decide
      have hcases :
          (iz = 4 ∧ ((ix = 1 ∧ iy = 2) ∨ (ix = 2 ∧ iy = 1))) ∨
          (iz = 5 ∧ ((ix = 1 ∧ iy = 2) ∨ (ix = 2 ∧ iy = 1))) ∨
          (iz = 4 ∧ ix = 1 ∧ iy = 3) ∨ (iz = 4 ∧ ix = 3 ∧ iy = 1) ∨
          (iz = 4 ∧ ix = 2 ∧ iy = 3) ∨ (iz = 4 ∧ ix = 3 ∧ iy = 2) ∨
          (iz = 5 ∧ ix = 0 ∧ iy = 1) ∨ (iz = 5 ∧ ix = 1 ∧ iy = 0) ∨
          (iz = 5 ∧ ix = 0 ∧ iy = 2) ∨ (iz = 5 ∧ ix = 2 ∧ iy = 0) := by
        revert hdiz hadj_xy hna_xz hna_yz; fin_cases iz <;> fin_cases ix <;> fin_cases iy <;> decide
      rcases hcases with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact False.elim (hkill_indep hcut1 {1, 2, 5} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {1, 2, 5} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {1, 2, 4} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {1, 2, 4} (by decide) (by decide))
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 1) (iy := 3) (T_out := tmplF8) (by simp [templatesFor]) hdisj hnaxy hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![1, 3, 4] hport_fn ![Sum.inl 1, Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 4, Sum.inl 3, Sum.inl 5]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 1) (iy := 3) (x := y) (y := x) (T_out := tmplF8) (by simp [templatesFor]) hdisj (fun h => hnaxy h.symm) hfinj hfimg
          (fun i j => by rw [addEdge_comm]; exact hfadj i j) hfy hfx hqSwap_inj hqSwap_img hQcl ![1, 3, 4] hport_swap
          ![Sum.inl 1, Sum.inl 0, Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 4, Sum.inl 3, Sum.inl 5]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 2) (iy := 3) (T_out := tmplF8) (by simp [templatesFor]) hdisj hnaxy hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![2, 3, 4] hport_fn ![Sum.inl 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 4, Sum.inl 3, Sum.inl 5]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 2) (iy := 3) (x := y) (y := x) (T_out := tmplF8) (by simp [templatesFor]) hdisj (fun h => hnaxy h.symm) hfinj hfimg
          (fun i j => by rw [addEdge_comm]; exact hfadj i j) hfy hfx hqSwap_inj hqSwap_img hQcl ![2, 3, 4] hport_swap
          ![Sum.inl 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 4, Sum.inl 3, Sum.inl 5]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 0) (iy := 1) (T_out := tmplF8) (by simp [templatesFor]) hdisj hnaxy hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![0, 1, 5] hport_fn ![Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 5, Sum.inl 4]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 0) (iy := 1) (x := y) (y := x) (T_out := tmplF8) (by simp [templatesFor]) hdisj (fun h => hnaxy h.symm) hfinj hfimg
          (fun i j => by rw [addEdge_comm]; exact hfadj i j) hfy hfx hqSwap_inj hqSwap_img hQcl ![0, 1, 5] hport_swap
          ![Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 5, Sum.inl 4]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 0) (iy := 2) (T_out := tmplF8) (by simp [templatesFor]) hdisj hnaxy hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![0, 2, 5] hport_fn ![Sum.inl 2, Sum.inl 1, Sum.inl 3, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 5, Sum.inl 4]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF5) (ix := 0) (iy := 2) (x := y) (y := x) (T_out := tmplF8) (by simp [templatesFor]) hdisj (fun h => hnaxy h.symm) hfinj hfimg
          (fun i j => by rw [addEdge_comm]; exact hfadj i j) hfy hfx hqSwap_inj hqSwap_img hQcl ![0, 2, 5] hport_swap
          ![Sum.inl 2, Sum.inl 1, Sum.inl 3, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 5, Sum.inl 4]
          (by decide) (by decide) (by decide)
    · -- `T = F_6` (`iz = 8`)!
      have hiz8 : iz = 8 := by revert hdiz; fin_cases iz <;> decide
      subst hiz8
      have hcut1 : (∑ i ∈ (Finset.univ : Finset (Fin 9)).filter (fun i => i ≠ ix ∧ i ≠ iy ∧ i ≠ 8), (3 - tmplF6.deg i)) ≤ 1 := by
        revert hadj_xy hna_xz hna_yz; fin_cases ix <;> fin_cases iy <;> decide
      have hcases :
          ((ix = 0 ∧ iy = 4) ∨ (ix = 4 ∧ iy = 0)) ∨
          ((ix = 1 ∧ iy = 2) ∨ (ix = 2 ∧ iy = 1)) ∨
          ((ix = 5 ∧ iy = 6) ∨ (ix = 6 ∧ iy = 5)) ∨
          (ix = 0 ∧ iy = 1) ∨ (ix = 1 ∧ iy = 0) ∨
          (ix = 0 ∧ iy = 2) ∨ (ix = 2 ∧ iy = 0) ∨
          (ix = 4 ∧ iy = 5) ∨ (ix = 5 ∧ iy = 4) ∨
          (ix = 4 ∧ iy = 6) ∨ (ix = 6 ∧ iy = 4) := by
        revert hadj_xy hna_xz hna_yz; fin_cases ix <;> fin_cases iy <;> decide
      rcases hcases with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hkill_indep hcut1 {0, 3, 4, 7} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {0, 3, 4, 7} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {1, 2, 4, 7} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {1, 2, 4, 7} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {0, 3, 5, 6} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {0, 3, 5, 6} (by decide) (by decide))
      · exact glue_template_r3_by_decide G (T_in := tmplF6) (ix := 0) (iy := 1) (T_out := tmplF9) (by simp [templatesFor]) hdisj hnaxy hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![0, 1, 8] hport_fn ![Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 8, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF6) (ix := 0) (iy := 1) (x := y) (y := x) (T_out := tmplF9) (by simp [templatesFor]) hdisj (fun h => hnaxy h.symm) hfinj hfimg
          (fun i j => by rw [addEdge_comm]; exact hfadj i j) hfy hfx hqSwap_inj hqSwap_img hQcl ![0, 1, 8] hport_swap
          ![Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 8, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF6) (ix := 0) (iy := 2) (T_out := tmplF9) (by simp [templatesFor]) hdisj hnaxy hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![0, 2, 8] hport_fn ![Sum.inl 2, Sum.inl 1, Sum.inl 3, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 8, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF6) (ix := 0) (iy := 2) (x := y) (y := x) (T_out := tmplF9) (by simp [templatesFor]) hdisj (fun h => hnaxy h.symm) hfinj hfimg
          (fun i j => by rw [addEdge_comm]; exact hfadj i j) hfy hfx hqSwap_inj hqSwap_img hQcl ![0, 2, 8] hport_swap
          ![Sum.inl 2, Sum.inl 1, Sum.inl 3, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 8, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF6) (ix := 4) (iy := 5) (T_out := tmplF9) (by simp [templatesFor]) hdisj hnaxy hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![4, 5, 8] hport_fn ![Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 4, Sum.inl 8, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF6) (ix := 4) (iy := 5) (x := y) (y := x) (T_out := tmplF9) (by simp [templatesFor]) hdisj (fun h => hnaxy h.symm) hfinj hfimg
          (fun i j => by rw [addEdge_comm]; exact hfadj i j) hfy hfx hqSwap_inj hqSwap_img hQcl ![4, 5, 8] hport_swap
          ![Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 4, Sum.inl 8, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF6) (ix := 4) (iy := 6) (T_out := tmplF9) (by simp [templatesFor]) hdisj hnaxy hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![4, 6, 8] hport_fn ![Sum.inl 6, Sum.inl 5, Sum.inl 7, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 4, Sum.inl 8, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF6) (ix := 4) (iy := 6) (x := y) (y := x) (T_out := tmplF9) (by simp [templatesFor]) hdisj (fun h => hnaxy h.symm) hfinj hfimg
          (fun i j => by rw [addEdge_comm]; exact hfadj i j) hfy hfx hqSwap_inj hqSwap_img hQcl ![4, 6, 8] hport_swap
          ![Sum.inl 6, Sum.inl 5, Sum.inl 7, Sum.inr 1, Sum.inr 0, Sum.inr 2, Sum.inl 4, Sum.inl 8, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
          (by decide) (by decide) (by decide)
    · exfalso; revert hdiz; fin_cases iz <;> decide
    · -- `T = F_8` (`iz = 8`)!
      have hiz8 : iz = 8 := by revert hdiz; fin_cases iz <;> decide
      subst hiz8
      have hcut1 : (∑ i ∈ (Finset.univ : Finset (Fin 9)).filter (fun i => i ≠ ix ∧ i ≠ iy ∧ i ≠ 8), (3 - tmplF8.deg i)) ≤ 1 := by
        revert hadj_xy hna_xz hna_yz; fin_cases ix <;> fin_cases iy <;> decide
      have hcases :
          ((ix = 0 ∧ iy = 1) ∨ (ix = 1 ∧ iy = 0)) ∨
          ((ix = 0 ∧ iy = 2) ∨ (ix = 2 ∧ iy = 0)) ∨
          ((ix = 0 ∧ iy = 3) ∨ (ix = 3 ∧ iy = 0)) ∨
          ((ix = 3 ∧ iy = 4) ∨ (ix = 4 ∧ iy = 3)) ∨
          ((ix = 3 ∧ iy = 5) ∨ (ix = 5 ∧ iy = 3)) ∨
          (ix = 1 ∧ iy = 2) ∨ (ix = 2 ∧ iy = 1) ∨
          (ix = 4 ∧ iy = 5) ∨ (ix = 5 ∧ iy = 4) := by
        revert hadj_xy hna_xz hna_yz; fin_cases ix <;> fin_cases iy <;> decide
      rcases hcases with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hkill_indep hcut1 {0, 1, 4, 7} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {0, 1, 4, 7} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {0, 2, 5, 6} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {0, 2, 5, 6} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {0, 3, 6, 7} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {0, 3, 6, 7} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {1, 3, 4, 7} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {1, 3, 4, 7} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {2, 3, 5, 6} (by decide) (by decide))
      · exact False.elim (hkill_indep hcut1 {2, 3, 5, 6} (by decide) (by decide))
      · exact glue_template_r3_by_decide G (T_in := tmplF8) (ix := 1) (iy := 2) (T_out := tmplF10) (by simp [templatesFor]) hdisj hnaxy hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![1, 2, 8] hport_fn ![Sum.inl 3, Sum.inl 5, Sum.inl 4, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 0, Sum.inl 2, Sum.inl 7, Sum.inl 8, Sum.inl 6, Sum.inl 1]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF8) (ix := 1) (iy := 2) (x := y) (y := x) (T_out := tmplF10) (by simp [templatesFor]) hdisj (fun h => hnaxy h.symm) hfinj hfimg
          (fun i j => by rw [addEdge_comm]; exact hfadj i j) hfy hfx hqSwap_inj hqSwap_img hQcl ![1, 2, 8] hport_swap
          ![Sum.inl 3, Sum.inl 5, Sum.inl 4, Sum.inr 1, Sum.inr 2, Sum.inr 0, Sum.inl 0, Sum.inl 2, Sum.inl 7, Sum.inl 8, Sum.inl 6, Sum.inl 1]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF8) (ix := 4) (iy := 5) (T_out := tmplF10) (by simp [templatesFor]) hdisj hnaxy hfinj hfimg hfadj hfx hfy
          hqinj hqimg hQcl ![4, 5, 8] hport_fn ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 3, Sum.inl 4, Sum.inl 6, Sum.inl 8, Sum.inl 7, Sum.inl 5]
          (by decide) (by decide) (by decide)
      · exact glue_template_r3_by_decide G (T_in := tmplF8) (ix := 4) (iy := 5) (x := y) (y := x) (T_out := tmplF10) (by simp [templatesFor]) hdisj (fun h => hnaxy h.symm) hfinj hfimg
          (fun i j => by rw [addEdge_comm]; exact hfadj i j) hfy hfx hqSwap_inj hqSwap_img hQcl ![4, 5, 8] hport_swap
          ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inl 3, Sum.inl 4, Sum.inl 6, Sum.inl 8, Sum.inl 7, Sum.inl 5]
          (by decide) (by decide) (by decide)
    · exfalso; revert hdiz; fin_cases iz <;> decide
    · exfalso; revert hdiz; fin_cases iz <;> decide

private def blockOf (i : Fin 10) : Fin 5 := ⟨i.val / 2, by omega⟩

private lemma saturated_nbrs (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {A B : Finset (Fin N)} (hAB : A ⊆ B) (v : Fin N) (hle : degIn G B v ≤ degIn G A v) :
    nbrsIn G B v = nbrsIn G A v := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ hle
  intro u hu
  exact (mem_nbrsIn G).mpr ⟨hAB ((mem_nbrsIn G).mp hu).1, ((mem_nbrsIn G).mp hu).2⟩

private lemma r4_clique_properties {T : BasicTemplate} (hTm : T ∈ templatesFor 4)
    (K : Finset (Fin T.h)) (hK4 : K.card = 4)
    (hKcl : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → T.adj i j = true) :
    (∀ w ∈ K, T.deg w = 4) ∧
    (Finset.univ.filter (fun u : Fin T.h => u ∉ K ∧ ∃ w ∈ K, T.adj u w = true)).card ≤ 2 ∧
    (∀ u : Fin T.h, u ∉ K → ∀ w ∈ K, T.adj u w = true → ∃ w' ∈ K, w' ≠ w ∧ T.adj u w' = true) := by
  have hlen : (K.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, hK4]
  have hsorted := sort_pairwise_lt K
  cases hs : K.sort (· ≤ ·) with
  | nil => rw [hs] at hlen; simp at hlen
  | cons a l1 => cases l1 with
    | nil => rw [hs] at hlen; simp at hlen
    | cons b l2 => cases l2 with
      | nil => rw [hs] at hlen; simp at hlen
      | cons c l3 => cases l3 with
        | nil => rw [hs] at hlen; simp at hlen
        | cons d l4 => cases l4 with
          | cons _ _ => rw [hs] at hlen; simp at hlen
          | nil =>
            rw [hs] at hsorted
            have haK : a ∈ K := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
            have hbK : b ∈ K := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
            have hcK : c ∈ K := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
            have hdK : d ∈ K := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsorted
            obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, _⟩ := hsorted
            have hKeq : K = {a, b, c, d} := by ext i; rw [← Finset.mem_sort (· ≤ ·), hs]; simp
            rw [hKeq]
            exact r4_template_K4_outside_le2 hTm a b c d hab hbc hcd
              (hKcl a haK b hbK (ne_of_lt hab)) (hKcl a haK c hcK (ne_of_lt hac)) (hKcl a haK d hdK (ne_of_lt had))
              (hKcl b hbK c hcK (ne_of_lt hbc)) (hKcl b hbK d hdK (ne_of_lt hbd)) (hKcl c hcK d hdK (ne_of_lt hcd))

set_option maxHeartbeats 16000000 in
/-- **Self-Contained Theorem `exists_nonbasic_port_pair` (Core of KK10 Prop 1 / Thm 4)**:
Under `3 ≤ r`, `Δ(G[V]) ≤ r`, `K_{r+1}`-free, `¬ HasBasicDecomp G V r`, if `Q ⊆ V` is an `r`-clique
in which every `q ∈ Q` has a unique port in `V \ Q`, then there exist distinct ports `x, y ∈ ports(Q)`
such that `(addEdge G x y)[V \ Q]` is `K_{r+1}`-free AND `¬ HasBasicDecomp (addEdge G x y) (V \ Q) r`! -/
theorem exists_nonbasic_port_pair (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hDeg : ∀ v ∈ V, degIn G V v ≤ r)
    (hKfree : ∀ K ⊆ V, K.card = r + 1 → ¬ IsCliqueIn G K)
    (hnotbd : ¬ HasBasicDecomp G V r)
    (hQV : Q ⊆ V) (hQc : Q.card = r) (hQcl : IsCliqueIn G Q)
    (hall1 : ∀ q ∈ Q, degIn G (V \ Q) q = 1) :
    let P := Q.biUnion (fun q => nbrsIn G (V \ Q) q)
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      (∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn (addEdge G x y) K) ∧
      ¬ HasBasicDecomp (addEdge G x y) (V \ Q) r := by
  set P := Q.biUnion (fun q => nbrsIn G (V \ Q) q)
  have hPV : P ⊆ V \ Q := by
    intro u hu; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu; exact ((mem_nbrsIn G).mp hq).1
  -- Total incidences from `Q` to `P` equals `r`, and every `w ∈ P` has `e(w) := degIn G Q w ≥ 1`!
  have he_pos : ∀ w ∈ P, 1 ≤ degIn G Q w := fun w hw => by
    obtain ⟨q, hqQ, hqw⟩ := Finset.mem_biUnion.mp hw
    exact Finset.card_pos.mpr ⟨q, (mem_nbrsIn G).mpr ⟨hqQ, ((mem_nbrsIn G).mp hqw).2.symm⟩⟩
  have he_sum : ∑ w ∈ P, degIn G Q w = r := by
    have h1 : ∑ w ∈ P, degIn G Q w = ((P ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      unfold degIn nbrsIn; rw [Finset.card_filter]
    have h2 : ∑ q ∈ Q, degIn G (V \ Q) q = ((P ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card := by
      have hswap : ((P ×ˢ Q).filter (fun p => G.Adj p.1 p.2)).card =
          ((Q ×ˢ (V \ Q)).filter (fun p => G.Adj p.1 p.2)).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; have ⟨h1, h2⟩ := Finset.mem_filter.mp hp; have ⟨hwP, hqQ⟩ := Finset.mem_product.mp h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqQ, hPV hwP⟩, h2.symm⟩
        · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro p hp; have ⟨h1, h2⟩ := Finset.mem_filter.mp hp; have ⟨hqQ, hwV⟩ := Finset.mem_product.mp h1
          have hwP : p.2 ∈ P := Finset.mem_biUnion.mpr ⟨p.1, hqQ, (mem_nbrsIn G).mpr ⟨hwV, h2⟩⟩
          exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwP, hqQ⟩, h2.symm⟩, rfl⟩
      rw [hswap, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun q _ => ?_); unfold degIn nbrsIn; rw [Finset.card_filter]
    have h3 : ∑ q ∈ Q, degIn G (V \ Q) q = r := by
      rw [Finset.sum_congr rfl (fun q hq => hall1 q hq), Finset.sum_const, smul_eq_mul, hQc, mul_one]
    omega
  have hdegH_port : ∀ w ∈ P, degIn G (V \ Q) w + degIn G Q w ≤ r := fun w hw => by
    have h1 := degIn_sdiff G hQV w; have h2 := hDeg w (Finset.sdiff_subset (hPV hw)); omega
  -- `|P| ≥ 2` (if `|P| ≤ 1`, then `P = {x}` means all `r` vertices of `Q` are adjacent to `x`, forming `K_{r+1}`!)
  have hPge2 : 2 ≤ P.card := by
    by_contra hlt
    have hpos : 1 ≤ P.card := by
      obtain ⟨q, hqQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hall1 q hqQ; unfold degIn at this; omega : 0 < (nbrsIn G (V \ Q) q).card)
      exact Finset.card_pos.mpr ⟨w, Finset.mem_biUnion.mpr ⟨q, hqQ, hw⟩⟩
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (by omega : P.card = 1)
    have hxP : x ∈ P := hx_eq.symm ▸ Finset.mem_singleton_self x
    have hdegQx : degIn G Q x = r := by rw [hx_eq, Finset.sum_singleton] at he_sum; exact he_sum
    have hsubQ : nbrsIn G Q x = Q := Finset.eq_of_subset_of_card_le (fun q hq => ((mem_nbrsIn G).mp hq).1) (by unfold degIn at hdegQx; omega)
    have hxNotQ : x ∉ Q := (Finset.mem_sdiff.mp (hPV hxP)).2
    refine hKfree (insert x Q) (Finset.insert_subset (Finset.sdiff_subset (hPV hxP)) hQV)
      (by rw [Finset.card_insert_of_notMem hxNotQ, hQc]) ?_
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | huQ <;> rcases Finset.mem_insert.mp hv with rfl | hvQ
    · exact absurd rfl huv
    · exact ((mem_nbrsIn G).mp (hsubQ.symm ▸ hvQ)).2
    · exact ((mem_nbrsIn G).mp (hsubQ.symm ▸ huQ)).2.symm
    · exact hQcl u huQ v hvQ huv
  -- Assume for contradiction that EVERY distinct `x, y ∈ P` either creates a `K_{r+1}` or gives `HasBasicDecomp (addEdge G x y) (V \ Q) r`!
  by_contra hcontra
  have hforced : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      (∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn (addEdge G x y) K) →
      HasBasicDecomp (addEdge G x y) (V \ Q) r := by
    intro x hx y hy hxy hk
    by_contra hnb
    exact hcontra ⟨x, hx, y, hy, hxy, hk, hnb⟩
  -- Step 1: Prove NO pair `x ≠ y ∈ P` can create a `K_{r+1}` in `addEdge G x y` on `V \ Q`!
  have hno_Kr1 : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn (addEdge G x y) K := by
    intro x hxP y hyP hxy K hKV hKc hKcl
    have hxK : x ∈ K := by
      by_contra hxNK
      refine hKfree K (Finset.Subset.trans hKV Finset.sdiff_subset) hKc (fun u hu v hv huv => ?_)
      rcases hKcl u hu v hv huv with h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
      · exact h
      · exact absurd hu hxNK
      · exact absurd hv hxNK
    have hyK : y ∈ K := by
      by_contra hyNK
      refine hKfree K (Finset.Subset.trans hKV Finset.sdiff_subset) hKc (fun u hu v hv huv => ?_)
      rcases hKcl u hu v hv huv with h | ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
      · exact h
      · exact absurd hv hyNK
      · exact absurd hu hyNK
    let C := (K.erase x).erase y
    have hCcard : C.card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyK⟩), Finset.card_erase_of_mem hxK, hKc]; omega
    have hCx : C ⊆ nbrsIn G (V \ Q) x := fun w hw => by
      have ⟨hwy, hwer⟩ := Finset.mem_erase.mp hw
      have ⟨hwx, hwK⟩ := Finset.mem_erase.mp hwer
      rcases hKcl x hxK w hwK hwx.symm with h | ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩
      · exact (mem_nbrsIn G).mpr ⟨hKV hwK, h⟩
      · exact absurd h1 hwy
      · exact absurd h2 hxy
    have hCy : C ⊆ nbrsIn G (V \ Q) y := fun w hw => by
      have ⟨hwy, hwer⟩ := Finset.mem_erase.mp hw
      have ⟨hwx, hwK⟩ := Finset.mem_erase.mp hwer
      rcases hKcl y hyK w hwK hwy.symm with h | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact (mem_nbrsIn G).mpr ⟨hKV hwK, h⟩
      · exact absurd h1 hxy.symm
      · exact absurd h2 hwx
    -- Since `degIn G (V \ Q) x ≤ r - 1` and `C.card = r - 1`, `nbrsIn G (V \ Q) x = C` and `e(x) = 1`; same for `y`!
    have hNx : nbrsIn G (V \ Q) x = C :=
      (Finset.eq_of_subset_of_card_le hCx (by
        change degIn G (V \ Q) x ≤ C.card
        have hd := hdegH_port x hxP
        have he := he_pos x hxP
        omega)).symm
    have hNy : nbrsIn G (V \ Q) y = C :=
      (Finset.eq_of_subset_of_card_le hCy (by
        change degIn G (V \ Q) y ≤ C.card
        have hd := hdegH_port y hyP
        have he := he_pos y hyP
        omega)).symm
    have hex1 : degIn G Q x = 1 := by
      have h1 := hdegH_port x hxP; have h2 := he_pos x hxP; have h3 : degIn G (V \ Q) x = r - 1 := by unfold degIn; rw [hNx, hCcard]
      omega
    have hey1 : degIn G Q y = 1 := by
      have h1 := hdegH_port y hyP; have h2 := he_pos y hyP; have h3 : degIn G (V \ Q) y = r - 1 := by unfold degIn; rw [hNy, hCcard]
      omega
    -- Since `∑_{w ∈ P} e(w) = r ≥ 3` and `e(x) + e(y) = 2`, there is a 3rd port `z ∈ P \ {x, y}`!
    have hex_z : ∃ z ∈ P, z ≠ x ∧ z ≠ y := by
      by_contra hall; push Not at hall
      have hPsub : P ⊆ {x, y} := fun w hw => by
        by_cases hwx : w = x; · simp [hwx]
        · simp [hall w hw hwx]
      have hPeq : P = {x, y} := Finset.Subset.antisymm hPsub (by intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'; exact hxP; rw [Finset.mem_singleton.mp hw']; exact hyP)
      rw [hPeq, Finset.sum_pair hxy] at he_sum; omega
    obtain ⟨z, hzP, hzx, hzy⟩ := hex_z
    -- `z ∉ C` because every `w ∈ C` already has `degIn G (V \ Q) w = r` (`r - 2` in `C` plus `x, y`), so `e(w) = 0`!
    have hzNotC : z ∉ C := by
      intro hzC
      have hsub_z : insert x (insert y (C.erase z)) ⊆ nbrsIn G (V \ Q) z := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact (mem_nbrsIn G).mpr ⟨hPV hxP, ((mem_nbrsIn G).mp (hNx.symm ▸ hzC)).2.symm⟩
        · rcases Finset.mem_insert.mp hu' with rfl | hu''
          · exact (mem_nbrsIn G).mpr ⟨hPV hyP, ((mem_nbrsIn G).mp (hNy.symm ▸ hzC)).2.symm⟩
          · have ⟨huz, huC⟩ := Finset.mem_erase.mp hu''
            have hzK := (Finset.mem_erase.mp (Finset.mem_erase.mp hzC).2).2
            have huK := (Finset.mem_erase.mp (Finset.mem_erase.mp huC).2).2
            rcases hKcl z hzK u huK huz.symm with h | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
            · exact (mem_nbrsIn G).mpr ⟨hKV huK, h⟩
            · exact absurd h1 hzx
            · exact absurd h2 hzy
      have hxNotC : x ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hyNotC : y ∉ C := fun h => (Finset.mem_erase.mp h).1 rfl
      have hcard_r : (insert x (insert y (C.erase z))).card = r := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxNotC]),
            Finset.card_insert_of_notMem (fun h => hyNotC (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hzC, hCcard]; omega
      have hle : (insert x (insert y (C.erase z))).card ≤ degIn G (V \ Q) z :=
        Finset.card_le_card hsub_z
      have hd := hdegH_port z hzP
      have he := he_pos z hzP
      omega
    -- Also `x` and `z` have NO common neighbors in `V \ Q` (every `w ∈ C` has `nbrsIn G (V \ Q) w = insert x (insert y (C.erase w))`!)
    have hno_xz_Kr1 : ∀ K' ⊆ V \ Q, K'.card = r + 1 → ¬ IsCliqueIn (addEdge G x z) K' := by
      intro K' hK'V hK'c hK'cl
      have hxK' : x ∈ K' := by
        by_contra hxN; refine hKfree K' (Finset.Subset.trans hK'V Finset.sdiff_subset) hK'c (fun u hu v hv huv => ?_)
        rcases hK'cl u hu v hv huv with h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩; exact h; exact absurd hu hxN; exact absurd hv hxN
      have hzK' : z ∈ K' := by
        by_contra hzN; refine hKfree K' (Finset.Subset.trans hK'V Finset.sdiff_subset) hK'c (fun u hu v hv huv => ?_)
        rcases hK'cl u hu v hv huv with h | ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩; exact h; exact absurd hv hzN; exact absurd hu hzN
      -- Pick any `w ∈ (K'.erase x).erase z` (nonempty since `r - 1 ≥ 2`): `w` is adjacent to BOTH `x` and `z` in `G[V \ Q]`!
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzx, hzK'⟩), Finset.card_erase_of_mem hxK', hK'c]; omega :
        0 < ((K'.erase x).erase z).card)
      have ⟨hwz, hwer⟩ := Finset.mem_erase.mp hw
      have ⟨hwx, hwK'⟩ := Finset.mem_erase.mp hwer
      have hwx_adj : G.Adj x w := by
        rcases hK'cl x hxK' w hwK' hwx.symm with h | ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩
        · exact h
        · exact absurd h1 hwz
        · exact absurd h2 hzx.symm
      have hwz_adj : G.Adj z w := by
        rcases hK'cl z hzK' w hwK' hwz.symm with h | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact h
        · exact absurd h1 hzx
        · exact absurd h2 hwx
      have hwC : w ∈ C := hNx ▸ (mem_nbrsIn G).mpr ⟨hK'V hwK', hwx_adj⟩
      -- Yet every `w ∈ C` already has `r` neighbors `insert x (insert y (C.erase w))` in `V \ Q` (none of which is `z`)!
      have hsub_w : insert x (insert y (C.erase w)) ⊆ nbrsIn G (V \ Q) w := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact (mem_nbrsIn G).mpr ⟨hPV hxP, hwx_adj.symm⟩
        · rcases Finset.mem_insert.mp hu' with rfl | hu''
          · exact (mem_nbrsIn G).mpr ⟨hPV hyP, ((mem_nbrsIn G).mp (hNy.symm ▸ hwC)).2.symm⟩
          · have ⟨huw, huC⟩ := Finset.mem_erase.mp hu''
            have hwK := (Finset.mem_erase.mp (Finset.mem_erase.mp hwC).2).2
            have huK := (Finset.mem_erase.mp (Finset.mem_erase.mp huC).2).2
            rcases hKcl w hwK u huK huw.symm with h | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
            · exact (mem_nbrsIn G).mpr ⟨hKV huK, h⟩
            · exact absurd h1 hwx
            · exact absurd h2 (Finset.mem_erase.mp hwC).1
      have hxNotC : x ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hyNotC : y ∉ C := fun h => (Finset.mem_erase.mp h).1 rfl
      have hcard_r : (insert x (insert y (C.erase w))).card = r := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxNotC]),
            Finset.card_insert_of_notMem (fun h => hyNotC (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hwC, hCcard]; omega
      have hNw : nbrsIn G (V \ Q) w = insert x (insert y (C.erase w)) :=
        (Finset.eq_of_subset_of_card_le hsub_w (by
          rw [hcard_r]
          exact le_trans (degIn_mono G (show V \ Q ⊆ V from Finset.sdiff_subset) w)
            (hDeg w (Finset.sdiff_subset (hK'V hwK'))))).symm
      have hzNw : z ∈ nbrsIn G (V \ Q) w := (mem_nbrsIn G).mpr ⟨hPV hzP, hwz_adj.symm⟩
      rw [hNw] at hzNw; simp only [Finset.mem_insert, Finset.mem_erase] at hzNw
      rcases hzNw with rfl | rfl | ⟨_, hzC⟩
      · exact hzx rfl
      · exact hzy rfl
      · exact hzNotC hzC
    -- Hence `addEdge G x z` MUST have a basic decomposition `ps_xz` on `V \ Q`!
    obtain ⟨ps, hpw, hcov, hall⟩ := hforced x hxP z hzP hzx.symm hno_xz_Kr1
    have hDeg_xz : ∀ u ∈ V \ Q, degIn (addEdge G x z) (V \ Q) u ≤ r := fun u hu => by
      have h1 := degIn_addEdge_le G (x := x) (y := z) (V \ Q) u
      by_cases huxz : u = x ∨ u = z
      · simp only [eq_true huxz, ↓reduceIte] at h1
        rcases huxz with hu' | hu' <;> subst u
        · have := hdegH_port x hxP; have := he_pos x hxP; omega
        · have := hdegH_port z hzP; have := he_pos z hzP; omega
      · simp only [eq_false huxz, ↓reduceIte, add_zero] at h1
        exact le_trans h1 (le_trans (degIn_mono G Finset.sdiff_subset u) (hDeg u (Finset.sdiff_subset hu)))
    -- Both `insert x C` and `insert y C` are `r`-cliques in `addEdge G x z` sharing `C` (`C.card = r - 1 ≥ 2`), so BOTH lie in ONE part `B ∈ ps`!
    have hcl_xC : IsCliqueIn (addEdge G x z) (insert x C) := fun u hu v hv huv => by
      rcases Finset.mem_insert.mp hu with rfl | huC <;> rcases Finset.mem_insert.mp hv with rfl | hvC
      · exact absurd rfl huv
      · exact Or.inl ((mem_nbrsIn G).mp (hNx.symm ▸ hvC)).2
      · exact Or.inl ((mem_nbrsIn G).mp (hNx.symm ▸ huC)).2.symm
      · have huK := (Finset.mem_erase.mp (Finset.mem_erase.mp huC).2).2
        have hvK := (Finset.mem_erase.mp (Finset.mem_erase.mp hvC).2).2
        rcases hKcl u huK v hvK huv with h | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
        · exact Or.inl h
        · exact absurd h1 (Finset.mem_erase.mp (Finset.mem_erase.mp huC).2).1
        · exact absurd h2 (Finset.mem_erase.mp huC).1
    have hcl_yC : IsCliqueIn (addEdge G x z) (insert y C) := fun u hu v hv huv => by
      rcases Finset.mem_insert.mp hu with rfl | huC <;> rcases Finset.mem_insert.mp hv with rfl | hvC
      · exact absurd rfl huv
      · exact Or.inl ((mem_nbrsIn G).mp (hNy.symm ▸ hvC)).2
      · exact Or.inl ((mem_nbrsIn G).mp (hNy.symm ▸ huC)).2.symm
      · exact hcl_xC u (Finset.mem_insert_of_mem huC) v (Finset.mem_insert_of_mem hvC) huv
    have hxNotC : x ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hyNotC : y ∉ C := fun h => (Finset.mem_erase.mp h).1 rfl
    have hCV : C ⊆ V \ Q := fun u hu => hKV (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
    obtain ⟨B1, hB1m, hxCB1⟩ := clique_in_single_part (addEdge G x z) hr hDeg_xz hpw hcov hall
      (Finset.insert_subset (hPV hxP) hCV) (by rw [Finset.card_insert_of_notMem hxNotC, hCcard]; omega) hcl_xC
    obtain ⟨B2, hB2m, hyCB2⟩ := clique_in_single_part (addEdge G x z) hr hDeg_xz hpw hcov hall
      (Finset.insert_subset (hPV hyP) hCV) (by rw [Finset.card_insert_of_notMem hyNotC, hCcard]; omega) hcl_yC
    obtain ⟨c0, hc0C⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hB12 : B1 = B2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw hB1m hB2m hne)
        (hxCB1 (Finset.mem_insert_of_mem hc0C)) (hyCB2 (Finset.mem_insert_of_mem hc0C))
    subst B2
    -- `B1` contains BOTH `x` and `insert y C`, so `B1.card ≥ r + 1`, hence `B1` is a nonclique template `T ∈ templatesFor r`!
    -- Yet `y ∈ insert y C ⊆ B1` has `deg_{B1}(y) = r - 1` (since `y ∉ {x, z}` and `deg_H(y) = r - 1`!) AND lies in an `r`-clique `insert y C ⊆ B1`,
    -- contradicting `template_no_lowdeg_in_Kr`!
    rcases hall B1 hB1m with ⟨hB1r, _⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
    · have hsub : insert x (insert y C) ⊆ B1 := Finset.insert_subset (hxCB1 (Finset.mem_insert_self x C)) hyCB2
      have hcard : (insert x (insert y C)).card = r + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxNotC]), Finset.card_insert_of_notMem hyNotC, hCcard]; omega
      have := Finset.card_le_card hsub; omega
    · obtain ⟨hTr, _⟩ := templatesFor_wf hTm
      obtain ⟨iy, _, hfy⟩ := Finset.mem_image.mp (hfimg.symm ▸ hyCB2 (Finset.mem_insert_self y C))
      have hdy_le : degIn (addEdge G x z) B1 y ≤ r - 1 := by
        have h1 := degIn_mono (addEdge G x z) (part_subset_of_cov hcov hB1m) y
        have h2 := degIn_addEdge_le G (x := x) (y := z) (V \ Q) y
        have hy_not : ¬ (y = x ∨ y = z) := by rintro (h | h); exact hxy h.symm; exact hzy h.symm
        simp only [eq_false hy_not, ↓reduceIte, add_zero] at h2
        have h3 : degIn G (V \ Q) y = r - 1 := by unfold degIn; rw [hNy, hCcard]
        omega
      have hdy_ge : r - 1 ≤ degIn (addEdge G x z) B1 y := basicPart_min_deg (addEdge G x z) (hall B1 hB1m) y (hyCB2 (Finset.mem_insert_self y C))
      have hdeg_iy : T.deg iy = T.r - 1 := by
        have hbij : (Finset.univ.filter (fun j : Fin T.h => T.adj iy j = true)).image f = nbrsIn (addEdge G x z) B1 (f iy) := by
          ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
          exact ⟨fun ⟨j, hij, h⟩ => ⟨h ▸ hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j), h ▸ (hfadj iy j).mpr hij⟩,
                 fun ⟨huB, hadj⟩ => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ huB); exact ⟨j, (hfadj iy j).mp hadj, rfl⟩⟩
        unfold BasicTemplate.deg; rw [← Finset.card_image_of_injective _ hfinj, hbij, hfy, hTr]
        unfold degIn at hdy_le hdy_ge; omega
      let S : Finset (Fin T.h) := Finset.univ.filter (fun j => f j ∈ insert y C)
      have hSimg : S.image f = insert y C := by
        ext u; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj, h⟩ => h ▸ hj, fun hu => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hyCB2 hu); exact ⟨j, hu, rfl⟩⟩
      exact template_no_lowdeg_in_Kr hTm iy hdeg_iy S
        (Finset.mem_filter.mpr ⟨Finset.mem_univ iy, by rw [hfy]; exact Finset.mem_insert_self y C⟩)
        (by rw [← Finset.card_image_of_injective S hfinj, hSimg, Finset.card_insert_of_notMem hyNotC, hCcard, hTr]; omega)
        (fun i hi j hj hij => (hfadj i j).mp (hcl_yC (f i) (Finset.mem_filter.mp hi).2 (f j) (Finset.mem_filter.mp hj).2 (fun h => hij (hfinj h))))
  -- Hence EVERY distinct pair `x, y ∈ P` satisfies `HasBasicDecomp (addEdge G x y) (V \ Q) r`!
  have hall_bd : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → HasBasicDecomp (addEdge G x y) (V \ Q) r := fun x hx y hy hxy =>
    hforced x hx y hy hxy (hno_Kr1 x hx y hy hxy)
  -- Helper: `¬ HasBasicDecomp G (V \ Q) r` (else adding `Q = K_r` gives `HasBasicDecomp G V r`!)
  have hnotbd_H : ¬ HasBasicDecomp G (V \ Q) r := fun hbdH =>
    hnotbd (hasBasicDecomp_of_insert_part G hQV (Or.inl ⟨hQc, hQcl⟩) hbdH)
  -- Therefore `P` is an INDEPENDENT SET in `G`, AND in EVERY basic decomp of `H + xy`, `x` and `y` lie in the SAME part!
  have hP_indep : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y := fun x hx y hy hxy => by
    obtain ⟨ps, hpw, hcov, hall⟩ := hall_bd x hx y hy (G.ne_of_adj hxy)
    exact hnotbd_H (hasBasicDecomp_of_addEdge_between_parts G hpw hcov hall (Or.inl hxy))
  have hsame_part : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      ∀ (ps : List (Finset (Fin N))), ps.Pairwise Disjoint → ps.foldr (· ∪ ·) ∅ = V \ Q →
        (∀ B ∈ ps, IsBasicPart (addEdge G x y) r B) →
        ∃ B ∈ ps, x ∈ B ∧ y ∈ B := by
    intro x hx y hy hxy ps hpw hcov hall
    by_contra hno
    exact hnotbd_H (hasBasicDecomp_of_addEdge_between_parts G hpw hcov hall
      (Or.inr (fun B hB hm => hno ⟨B, hB, hm⟩)))
  -- Helper: every `w ∈ V \ Q` has `degIn (addEdge G x y) (V \ Q) w ≤ r` for `x, y ∈ P`!
  have hDeg_add : ∀ x ∈ P, ∀ y ∈ P, ∀ w ∈ V \ Q, degIn (addEdge G x y) (V \ Q) w ≤ r := fun x hx y hy w hw => by
    have h1 := degIn_addEdge_le G (x := x) (y := y) (V \ Q) w
    by_cases hwxy : w = x ∨ w = y
    · simp only [eq_true hwxy, ↓reduceIte] at h1
      rcases hwxy with hw' | hw' <;> subst w
      · have := hdegH_port x hx; have := he_pos x hx; omega
      · have := hdegH_port y hy; have := he_pos y hy; omega
    · simp only [eq_false hwxy, ↓reduceIte, add_zero] at h1
      exact le_trans h1 (le_trans (degIn_mono G Finset.sdiff_subset w) (hDeg w (Finset.sdiff_subset hw)))
  -- Now split on `|P| = 2` vs `|P| ≥ 3`!
  by_cases hP2 : P.card = 2
  · -- **CASE A (`|P| = 2`)**: `P = {x, y}` with `e(x) + e(y) = r`!
    obtain ⟨x, y, hxy, hPeq⟩ := Finset.card_eq_two.mp hP2
    have hxP : x ∈ P := hPeq.symm ▸ Finset.mem_insert_self x {y}
    have hyP : y ∈ P := hPeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hna : ¬ G.Adj x y := hP_indep x hxP y hyP
    obtain ⟨ps, hpw, hcov, hall⟩ := hall_bd x hxP y hyP hxy
    obtain ⟨B, hBmem, hxB, hyB⟩ := hsame_part x hxP y hyP hxy ps hpw hcov hall
    -- Bound `e(x) ≤ 2` and `e(y) ≤ 2` from `minDeg(B) ≥ r - 1`!
    have hdx_ge : r - 1 ≤ degIn (addEdge G x y) B x := basicPart_min_deg (addEdge G x y) (hall B hBmem) x hxB
    have hdy_ge : r - 1 ≤ degIn (addEdge G x y) B y := basicPart_min_deg (addEdge G x y) (hall B hBmem) y hyB
    have hdx_le : degIn (addEdge G x y) B x ≤ degIn G (V \ Q) x + 1 := by
      have h1 := degIn_mono (addEdge G x y) (part_subset_of_cov hcov hBmem) x
      have h2 := degIn_addEdge_le G (x := x) (y := y) (V \ Q) x; simp at h2; omega
    have hdy_le : degIn (addEdge G x y) B y ≤ degIn G (V \ Q) y + 1 := by
      have h1 := degIn_mono (addEdge G x y) (part_subset_of_cov hcov hBmem) y
      have h2 := degIn_addEdge_le G (x := x) (y := y) (V \ Q) y; simp at h2; omega
    have hex_le2 : degIn G Q x ≤ 2 := by have := hdegH_port x hxP; omega
    have hey_le2 : degIn G Q y ≤ 2 := by have := hdegH_port y hyP; omega
    have hsum_xy : degIn G Q x + degIn G Q y = r := by rw [hPeq, Finset.sum_pair hxy] at he_sum; exact he_sum
    have hex1 : 1 ≤ degIn G Q x := he_pos x hxP
    have hey1 : 1 ≤ degIn G Q y := he_pos y hyP
    have hr_cases : r = 3 ∨ r = 4 := by omega
    have hq_nbrs : ∀ q ∈ Q, nbrsIn G B q = {x} ∨ nbrsIn G B q = {y} := by
      intro q hq
      have hq1 := hall1 q hq
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by unfold degIn at hq1; omega : 0 < (nbrsIn G (V \ Q) q).card)
      have hnw_eq : nbrsIn G (V \ Q) q = {w} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw) (by simp; unfold degIn at hq1; omega)).symm
      have hwP : w ∈ P := Finset.mem_biUnion.mpr ⟨q, hq, hw⟩
      rw [hPeq] at hwP; simp only [Finset.mem_insert, Finset.mem_singleton] at hwP
      have hsub : nbrsIn G B q ⊆ nbrsIn G (V \ Q) q := fun u hu =>
        (mem_nbrsIn G).mpr ⟨part_subset_of_cov hcov hBmem ((mem_nbrsIn G).mp hu).1, ((mem_nbrsIn G).mp hu).2⟩
      rw [hnw_eq] at hsub
      rcases hwP with rfl | rfl
      · left; exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hxB, ((mem_nbrsIn G).mp hw).2⟩))
      · right; exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hyB, ((mem_nbrsIn G).mp hw).2⟩))
    have hcnt_eq : ∀ w : Fin N, (Q.filter (fun q => G.Adj q w)).card = degIn G Q w := fun w => by
      unfold degIn nbrsIn; congr 1; ext q; simp [G.adj_comm]
    have hothers_G : ∀ R ∈ ps, R ≠ B → IsBasicPart G r R := by
      intro R hRm hRB
      have hRB_disj : Disjoint R B := pairwise_disjoint_of_ne hpw hRm hBmem hRB
      have hsame : ∀ u ∈ R, ∀ v ∈ R, (addEdge G x y).Adj u v ↔ G.Adj u v := fun u hu v hv => by
        constructor
        · rintro (h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩)
          · exact h
          · exact absurd hxB (Finset.disjoint_left.mp hRB_disj hu)
          · exact absurd hxB (Finset.disjoint_left.mp hRB_disj hv)
        · exact Or.inl
      rcases hall R hRm with ⟨hRc, hcl⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
      · exact Or.inl ⟨hRc, fun u hu v hv huv => (hsame u hu v hv).mp (hcl u hu v hv huv)⟩
      · exact Or.inr ⟨T, hTm, f, hfinj, hfimg, fun i j => by
          rw [← hsame (f i) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
            (f j) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))]
          exact hfadj i j⟩
    have hdisjBQ : Disjoint B Q := Finset.disjoint_left.mpr (fun u hu => (Finset.mem_sdiff.mp (part_subset_of_cov hcov hBmem hu)).2)
    rcases hr_cases with rfl | rfl
    · -- `r = 3`: WLOG `e(x) = 2, e(y) = 1` (if `e(y) = 2`, swap `x ↔ y`)!
      have hBQ : IsBasicPart G 3 (B ∪ Q) := by
        by_cases hx2 : degIn G Q x = 2
        · have hy1 : degIn G Q y = 1 := by omega
          have hdx2 : degIn (addEdge G x y) B x = 2 := by have := hdegH_port x hxP; omega
          exact glue_r3_two_ports G hdisjBQ hQc hQcl hxB hyB hxy hna hq_nbrs
            (by rw [hcnt_eq]; exact hx2) (by rw [hcnt_eq]; exact hy1) (hall B hBmem) hdx2
        · have hy2 : degIn G Q y = 2 := by omega
          have hx1 : degIn G Q x = 1 := by omega
          have hB_sw : IsBasicPart (addEdge G y x) 3 B := by
            have hcomm : addEdge G y x = addEdge G x y := addEdge_comm G y x
            rw [hcomm]; exact hall B hBmem
          have hdy2 : degIn (addEdge G y x) B y = 2 := by
            have hlo := basicPart_min_deg (addEdge G y x) hB_sw y hyB
            have hsub := degIn_mono (addEdge G y x) (part_subset_of_cov hcov hBmem) y
            have hhi := degIn_addEdge_le G (x := y) (y := x) (V \ Q) y
            simp at hhi
            have hd := hdegH_port y hyP
            omega
          exact glue_r3_two_ports G hdisjBQ hQc hQcl hyB hxB hxy.symm (fun h => hna h.symm)
            (fun q hq => (hq_nbrs q hq).symm) (by rw [hcnt_eq]; exact hy2) (by rw [hcnt_eq]; exact hx1)
            hB_sw hdy2
      exact hnotbd (hasBasicDecomp_replace_part G hQV ⟨x, hxB⟩ hpw hcov hBmem hothers_G hBQ)
    · -- `r = 4`: `e(x) = 2, e(y) = 2`!
      have hx2 : degIn G Q x = 2 := by omega
      have hy2 : degIn G Q y = 2 := by omega
      have hdx3 : degIn (addEdge G x y) B x = 3 := by have := hdegH_port x hxP; omega
      have hdy3 : degIn (addEdge G x y) B y = 3 := by have := hdegH_port y hyP; omega
      have hBQ := glue_r4_two_ports G hdisjBQ hQc hQcl hxB hyB hxy hna hq_nbrs
        (by rw [hcnt_eq]; exact hx2) (by rw [hcnt_eq]; exact hy2) (hall B hBmem) hdx3 hdy3
      exact hnotbd (hasBasicDecomp_replace_part G hQV ⟨x, hxB⟩ hpw hcov hBmem hothers_G hBQ)
  · -- **CASE B (`|P| ≥ 3`)**: EVERY `w ∈ P` MUST have `e(w) = 1` (hence `|P| = r`)!
    have hPge3 : 3 ≤ P.card := by omega
    have hall_e1 : ∀ w ∈ P, degIn G Q w = 1 := by
      intro w hw
      by_contra hne1
      have hw2 : 2 ≤ degIn G Q w := by have := he_pos w hw; omega
      -- Pick two distinct other ports `u, v ∈ P \ {w}`!
      have her2 : 2 ≤ (P.erase w).card := by rw [Finset.card_erase_of_mem hw]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.erase w).card)
      have ⟨huw, huP⟩ := Finset.mem_erase.mp hu
      have ⟨hvw, hvP⟩ := Finset.mem_erase.mp hv
      obtain ⟨ps, _, hcov, hall⟩ := hall_bd u huP v hvP huv
      obtain ⟨Bw, hBwm, hwBw⟩ := mem_decomp_exists_part hcov (hPV hw)
      have hge := basicPart_min_deg (addEdge G u v) (hall Bw hBwm) w hwBw
      have h1 := degIn_mono (addEdge G u v) (part_subset_of_cov hcov hBwm) w
      have h2 := degIn_addEdge_le G (x := u) (y := v) (V \ Q) w
      have hwnot : ¬ (w = u ∨ w = v) := by rintro (h | h); exact huw h.symm; exact hvw h.symm
      simp only [eq_false hwnot, ↓reduceIte, add_zero] at h2
      have h3 := hdegH_port w hw
      omega
    have hPcard_r : P.card = r := by
      rw [Finset.sum_congr rfl (fun w hw => hall_e1 w hw), Finset.sum_const, smul_eq_mul, mul_one] at he_sum
      exact he_sum
    -- Helper: if `w ∈ P` lies in a part `B_w` of `H + xy` (`w ∉ {x, y}`), then `deg_{B_w}(w) = r - 1`
    -- and ALL neighbors of `w` in `V \ Q` lie inside `B_w`; furthermore if `B_w` is disjoint from `{x, y}`,
    -- `B_w` MUST be a `K_r` (any nonclique template `T` would be an entire part of `H + xw` by KK10 Lemma 8!).
    have hport_deg_out : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ w ∈ P, w ≠ x → w ≠ y →
        ∀ (ps : List (Finset (Fin N))), ps.Pairwise Disjoint → ps.foldr (· ∪ ·) ∅ = V \ Q →
          (∀ B ∈ ps, IsBasicPart (addEdge G x y) r B) →
          ∀ Bw ∈ ps, w ∈ Bw →
            degIn (addEdge G x y) Bw w = r - 1 ∧ degIn G (V \ Q) w = r - 1 ∧
            (x ∉ Bw → y ∉ Bw → Bw.card = r ∧ IsCliqueIn G Bw) := by
      intro x hx y hy hxy w hw hwx hwy ps hpw hcov hall Bw hBwm hwBw
      have hge := basicPart_min_deg (addEdge G x y) (hall Bw hBwm) w hwBw
      have h1 := degIn_mono (addEdge G x y) (part_subset_of_cov hcov hBwm) w
      have h2 := degIn_addEdge_le G (x := x) (y := y) (V \ Q) w
      have hwnot : ¬ (w = x ∨ w = y) := by rintro (h | h); exact hwx h; exact hwy h
      simp only [eq_false hwnot, ↓reduceIte, add_zero] at h2
      have h3 := hdegH_port w hw; have h4 := hall_e1 w hw
      refine ⟨by omega, by omega, fun hxNB hyNB => ?_⟩
      -- Since `x, y ∉ Bw`, `addEdge G x y` agrees with `G` (and with `addEdge G x w`!) on `Bw`!
      have hsame_G : ∀ u ∈ Bw, ∀ v ∈ Bw, (addEdge G x y).Adj u v ↔ G.Adj u v := fun u hu v hv => by
        constructor
        · rintro (h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩); exact h; exact absurd hu hxNB; exact absurd hv hxNB
        · exact Or.inl
      have hsame_xw : ∀ u ∈ Bw, ∀ v ∈ Bw, (addEdge G x w).Adj u v ↔ G.Adj u v := fun u hu v hv => by
        constructor
        · rintro (h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩); exact h; exact absurd hu hxNB; exact absurd hv hxNB
        · exact Or.inl
      rcases hall Bw hBwm with ⟨hBc, hcl⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
      · exact ⟨hBc, fun u hu v hv huv => (hsame_G u hu v hv).mp (hcl u hu v hv huv)⟩
      · exfalso
        have hcopy_xw : IsInducedCopy (addEdge G x w) T Bw :=
          ⟨f, hfinj, hfimg, fun i j => by
            rw [hsame_xw (f i) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
              (f j) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)),
              ← hsame_G (f i) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
              (f j) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))]
            exact hfadj i j⟩
        obtain ⟨ps', hpw', hcov', hall'⟩ := hall_bd x hx w hw hwx.symm
        obtain ⟨B', hB'm, hxB', hwB'⟩ := hsame_part x hx w hw hwx.symm ps' hpw' hcov' hall'
        obtain ⟨P', hP'm, hBwP'⟩ := nonclique_is_whole_part (addEdge G x w) hr (hDeg_add x hx w hw)
          hpw' hcov' hall' hTm (part_subset_of_cov hcov hBwm) hcopy_xw
        have hB'P' : B' = P' := by
          by_contra hne
          exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw' hB'm hP'm hne) hwB' (hBwP' ▸ hwBw)
        exact hxNB (hBwP' ▸ hB'P' ▸ hxB')
    -- Now dispatch on `r ≥ 5`, `r = 4`, and `r = 3`!
    by_cases hr5 : 5 ≤ r
    · -- **`r ≥ 5`**: Pick `x, y, z ∈ P` distinct! In `H + xy`, `z` has `deg = r - 1` → `Bz` is `K_r` (since `F_1` is 5-regular!),
      -- disjoint from `{x, y}` (`P` is independent)! Then in `H + xz`, `Bz ∪ {x}` lies in a single nonclique part, impossible!
      obtain ⟨x, hxP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxP]; omega : 0 < (P.erase x).card)
      have ⟨hyx, hyP⟩ := Finset.mem_erase.mp hy
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hxP]; omega : 0 < ((P.erase x).erase y).card)
      have ⟨hzy, hzer⟩ := Finset.mem_erase.mp hz
      have ⟨hzx, hzP⟩ := Finset.mem_erase.mp hzer
      obtain ⟨ps, hpw, hcov, hall⟩ := hall_bd x hxP y hyP hyx.symm
      obtain ⟨Bz, hBzm, hzBz⟩ := mem_decomp_exists_part hcov (hPV hzP)
      have ⟨hdz_Bz, _, _⟩ := hport_deg_out x hxP y hyP hyx.symm z hzP hzx hzy ps hpw hcov hall Bz hBzm hzBz
      -- Since `r ≥ 5` and `F_1` is 5-regular (`deg = 5 ≠ 4`), `Bz` MUST be `K_r`!
      have hBz_Kr : Bz.card = r ∧ IsCliqueIn (addEdge G x y) Bz := by
        rcases hall Bz hBzm with hcl | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
        · exact hcl
        · exfalso
          obtain ⟨iz, _, hfz⟩ := Finset.mem_image.mp (hfimg.symm ▸ hzBz)
          have hdeg_iz : T.deg iz = r - 1 := by
            have hbij : (Finset.univ.filter (fun j : Fin T.h => T.adj iz j = true)).image f = nbrsIn (addEdge G x y) Bz (f iz) := by
              ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
              exact ⟨fun ⟨j, hij, h⟩ => ⟨h ▸ hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j), h ▸ (hfadj iz j).mpr hij⟩,
                     fun ⟨huB, hadj⟩ => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ huB); exact ⟨j, (hfadj iz j).mp hadj, rfl⟩⟩
            unfold BasicTemplate.deg; rw [← Finset.card_image_of_injective _ hfinj, hbij, hfz]; exact hdz_Bz
          unfold templatesFor at hTm
          split at hTm
          · simp only [List.mem_singleton] at hTm; subst hTm
            revert hdeg_iz; fin_cases iz <;> decide
          · omega
          · omega
          · simp at hTm
      -- `x ∉ Bz` (since `z ∈ Bz` and `Bz` is a clique in `addEdge G x y`, `x ∈ Bz` would give `G.Adj z x`, impossible!)
      have hxNotBz : x ∉ Bz := fun hxBz => by
        rcases hBz_Kr.2 z hzBz x hxBz hzx with h | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
        · exact hP_indep z hzP x hxP h
        · exact hzx h1
        · exact hzy h2
      have hBz_clG : IsCliqueIn (addEdge G x z) Bz := fun u hu v hv huv => by
        rcases hBz_Kr.2 u hu v hv huv with h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
        · exact Or.inl h
        · exact absurd hu hxNotBz
        · exact absurd hv hxNotBz
      obtain ⟨ps', hpw', hcov', hall'⟩ := hall_bd x hxP z hzP hzx.symm
      obtain ⟨B', hB'm, hxB', hzB'⟩ := hsame_part x hxP z hzP hzx.symm ps' hpw' hcov' hall'
      obtain ⟨P', hP'm, hBzP'⟩ := clique_in_single_part (addEdge G x z) hr (hDeg_add x hxP z hzP)
        hpw' hcov' hall' (part_subset_of_cov hcov hBzm) hBz_Kr.1 hBz_clG
      have hB'P' : B' = P' := by
        by_contra hne
        exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw' hB'm hP'm hne) hzB' (hBzP' hzBz)
      subst hB'P'
      -- `B'` contains BOTH `Bz` (a `K_r`) AND `x ∉ Bz`, so `B'.card ≥ r + 1` → nonclique template containing a `K_r`!
      rcases hall' B' hB'm with ⟨hB'r, _⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
      · have hcard : r + 1 ≤ B'.card := by
          have := Finset.card_le_card (Finset.insert_subset hxB' hBzP')
          rw [Finset.card_insert_of_notMem hxNotBz, hBz_Kr.1] at this; exact this
        omega
      · -- For `r ≥ 5`, ONLY `F_1` (`r = 5`) exists, and `F_1` is `K_5`-free!
        unfold templatesFor at hTm
        split at hTm
        · simp only [List.mem_singleton] at hTm; subst hTm
          -- Reuse `template_no_lowdeg_in_Kr`? No, `F_1` has NO `K_5`: pull `Bz` back to `Fin 10`, use `Fin 5` block pigeonhole!
          let S : Finset (Fin 10) := Finset.univ.filter (fun i => f i ∈ Bz)
          have hSimg : S.image f = Bz := by
            ext u; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hBzP' hu); exact ⟨i, hu, rfl⟩⟩
          have hS5 : S.card = 5 := by rw [← Finset.card_image_of_injective S hfinj, hSimg, hBz_Kr.1]
          have hScl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → tmplF1.adj i j = true := fun i hi j hj hij =>
            (hfadj i j).mp (hBz_clG (f i) (Finset.mem_filter.mp hi).2 (f j) (Finset.mem_filter.mp hj).2 (fun h => hij (hfinj h)))
          let blk := blockOf
          have hfib : ∀ k : Fin 5, (Finset.univ.filter (fun i : Fin 10 => blk i = k)).card ≤ 2 := by unfold blk; decide
          have hblk_ge3 : 3 ≤ (S.image blk).card := by
            by_contra hle2
            have hle4 : S.card ≤ 4 := by
              calc S.card = ∑ k ∈ S.image blk, (S.filter (fun i => blk i = k)).card := Finset.card_eq_sum_card_image blk S
                _ ≤ ∑ _k ∈ S.image blk, 2 := Finset.sum_le_sum (fun k _ => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (hfib k))
                _ = (S.image blk).card * 2 := by simp
                _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 (by omega)
            omega
          obtain ⟨k1, hk1⟩ := Finset.card_pos.mp (by omega : 0 < (S.image blk).card)
          obtain ⟨k2, hk2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk1]; omega : 0 < ((S.image blk).erase k1).card)
          obtain ⟨k3, hk3⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk2, Finset.card_erase_of_mem hk1]; omega : 0 < (((S.image blk).erase k1).erase k2).card)
          obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hk1
          obtain ⟨v, hvS, hveq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hk2)
          obtain ⟨w, hwS, hweq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk3))
          have huv : blk u ≠ blk v := fun h => (Finset.mem_erase.mp hk2).1 (hveq.symm.trans h.symm)
          have huw : blk u ≠ blk w := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk3)).1 (hweq.symm.trans h.symm)
          have hvw : blk v ≠ blk w := fun h => (Finset.mem_erase.mp hk3).1 (hweq.symm.trans (h.symm.trans hveq))
          have hno : ∀ a b c : Fin 10, blk a ≠ blk b → blk a ≠ blk c → blk b ≠ blk c →
              tmplF1.adj a b = true → tmplF1.adj a c = true → tmplF1.adj b c = true → False := by unfold blk; decide
          exact hno u v w huv huw hvw (hScl u huS v hvS (fun h => huv (h ▸ rfl)))
            (hScl u huS w hwS (fun h => huw (h ▸ rfl))) (hScl v hvS w hwS (fun h => hvw (h ▸ rfl)))
        · omega
        · omega
        · simp at hTm
    · -- `r = 3` or `r = 4`!
      have hr34 : r = 3 ∨ r = 4 := by omega
      rcases hr34 with rfl | rfl
      · -- **`r = 3`, `|P| = 3`** (`P = {x, y, z}`): Subcase B1 (`∃` pair with 3rd port in same part) vs Subcase B2 (all 3 ports separate)!
        obtain ⟨x, hxP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxP]; omega : 0 < (P.erase x).card)
        have ⟨hyx, hyP⟩ := Finset.mem_erase.mp hy
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hxP]; omega : 0 < ((P.erase x).erase y).card)
        have ⟨hzy, hzer⟩ := Finset.mem_erase.mp hz
        have ⟨hzx, hzP⟩ := Finset.mem_erase.mp hzer
        -- Extract unique `q0, q1, q2 ∈ Q` for ports `x, y, z`!
        have hex_q : ∀ w ∈ P, ∃ q ∈ Q, nbrsIn G (V \ Q) q = {w} := fun w hw => by
          obtain ⟨q, hqQ, hqw⟩ := Finset.mem_biUnion.mp hw
          have hq1 := hall1 q hqQ
          exact ⟨q, hqQ, (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hqw) (by simp; unfold degIn at hq1; omega)).symm⟩
        obtain ⟨q0, hq0Q, hq0n⟩ := hex_q x hxP
        obtain ⟨q1, hq1Q, hq1n⟩ := hex_q y hyP
        obtain ⟨q2, hq2Q, hq2n⟩ := hex_q z hzP
        -- Helper for Subcase B1: if `ps` is a basic decomp of `H + ab` with `a, b, c ∈ B ∈ ps` (`{a, b, c} = {x, y, z}`), DONE!
        have hSubB1 : ∀ (a b c : Fin N) (qa qb qc : Fin N),
            a ∈ P → b ∈ P → c ∈ P → a ≠ b → a ≠ c → b ≠ c →
            qa ∈ Q → qb ∈ Q → qc ∈ Q →
            nbrsIn G (V \ Q) qa = {a} → nbrsIn G (V \ Q) qb = {b} → nbrsIn G (V \ Q) qc = {c} →
            ∀ (ps : List (Finset (Fin N))), ps.Pairwise Disjoint → ps.foldr (· ∪ ·) ∅ = V \ Q →
              (∀ B ∈ ps, IsBasicPart (addEdge G a b) 3 B) →
              ∀ B ∈ ps, a ∈ B → b ∈ B → c ∈ B → False := by
          intro a b c qa qb qc haP hbP hcP hab hac hbc hqaQ hqbQ hqcQ hqan hqbn hqcn ps hpw hcov hall B hBm haB hbB hcB
          have hqab : qa ≠ qb := fun h => by rw [h, hqbn] at hqan; exact hab (Finset.singleton_injective hqan.symm)
          have hqac : qa ≠ qc := fun h => by rw [h, hqcn] at hqan; exact hac (Finset.singleton_injective hqan.symm)
          have hqbc : qb ≠ qc := fun h => by rw [h, hqcn] at hqbn; exact hbc (Finset.singleton_injective hqbn.symm)
          let q' : Fin 3 → Fin N := ![qa, qb, qc]
          have hq'inj : Function.Injective q' := fun i j h => by
            fin_cases i <;> fin_cases j <;> first
              | rfl
              | exact absurd h hqab | exact absurd h.symm hqab
              | exact absurd h hqac | exact absurd h.symm hqac
              | exact absurd h hqbc | exact absurd h.symm hqbc
          have hq'img : Finset.univ.image q' = Q := by
            have hsub : Finset.univ.image q' ⊆ Q := fun u hu => by
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
              fin_cases k
              · exact hqaQ
              · exact hqbQ
              · exact hqcQ
            exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hq'inj, Finset.card_univ, Fintype.card_fin, hQc])
          have ⟨hdc, _, _⟩ := hport_deg_out a haP b hbP hab c hcP hac.symm hbc.symm ps hpw hcov hall B hBm hcB
          have hBQ := glue_r3_three_ports_same_part G hQV (part_subset_of_cov hcov hBm) hDeg hQc hQcl
            haB hbB hcB hab hac hbc (hP_indep a haP b hbP) (hP_indep a haP c hcP) (hP_indep b hbP c hcP)
            hq'inj hq'img hqan hqbn hqcn (hall B hBm) hdc (hall_bd a haP c hcP hac)
          have hothers_G : ∀ R ∈ ps, R ≠ B → IsBasicPart G 3 R := fun R hRm hRB => by
            have hdisj := pairwise_disjoint_of_ne hpw hRm hBm hRB
            have hsame : ∀ u ∈ R, ∀ v ∈ R, (addEdge G a b).Adj u v ↔ G.Adj u v := fun u hu v hv => by
              constructor
              · rintro (h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩); exact h; exact absurd haB (Finset.disjoint_left.mp hdisj hu); exact absurd haB (Finset.disjoint_left.mp hdisj hv)
              · exact Or.inl
            rcases hall R hRm with ⟨hRc, hcl⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
            · exact Or.inl ⟨hRc, fun u hu v hv huv => (hsame u hu v hv).mp (hcl u hu v hv huv)⟩
            · exact Or.inr ⟨T, hTm, f, hfinj, hfimg, fun i j => by
                rw [← hsame (f i) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
                  (f j) (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))]; exact hfadj i j⟩
          exact hnotbd (hasBasicDecomp_replace_part G hQV ⟨a, haB⟩ hpw hcov hBm hothers_G hBQ)
        -- Obtain basic decompositions of `H + xy`, `H + xz`, `H + yz`!
        obtain ⟨ps_xy, hpw_xy, hcov_xy, hall_xy⟩ := hall_bd x hxP y hyP hyx.symm
        obtain ⟨Bxy, hBxy_m, hxBxy, hyBxy⟩ := hsame_part x hxP y hyP hyx.symm ps_xy hpw_xy hcov_xy hall_xy
        by_cases hz_in : z ∈ Bxy
        · exact hSubB1 x y z q0 q1 q2 hxP hyP hzP hyx.symm hzx.symm hzy.symm hq0Q hq1Q hq2Q hq0n hq1n hq2n
            ps_xy hpw_xy hcov_xy hall_xy Bxy hBxy_m hxBxy hyBxy hz_in
        obtain ⟨ps_xz, hpw_xz, hcov_xz, hall_xz⟩ := hall_bd x hxP z hzP hzx.symm
        obtain ⟨Bxz, hBxz_m, hxBxz, hzBxz⟩ := hsame_part x hxP z hzP hzx.symm ps_xz hpw_xz hcov_xz hall_xz
        by_cases hy_in : y ∈ Bxz
        · exact hSubB1 x z y q0 q2 q1 hxP hzP hyP hzx.symm hyx.symm hzy hq0Q hq2Q hq1Q hq0n hq2n hq1n
            ps_xz hpw_xz hcov_xz hall_xz Bxz hBxz_m hxBxz hzBxz hy_in
        obtain ⟨ps_yz, hpw_yz, hcov_yz, hall_yz⟩ := hall_bd y hyP z hzP hzy.symm
        obtain ⟨Byz, hByz_m, hyByz, hzByz⟩ := hsame_part y hyP z hzP hzy.symm ps_yz hpw_yz hcov_yz hall_yz
        by_cases hx_in : x ∈ Byz
        · exact hSubB1 y z x q1 q2 q0 hyP hzP hxP hzy.symm hyx hzx hq1Q hq2Q hq0Q hq1n hq2n hq0n
            ps_yz hpw_yz hcov_yz hall_yz Byz hByz_m hyByz hzByz hx_in
        -- **Subcase B2 (`z ∉ Bxy`, `y ∉ Bxz`, `x ∉ Byz`)**:
        -- `Bx` (in `ps_yz`), `By` (in `ps_xz`), `Bz` (in `ps_xy`) are THREE `K_3`s in `G[V \ Q]`,
        -- AND in `H + xy`, `Bx ⊆ Bxy` and `By ⊆ Bxy` (by `clique_in_single_part`!),
        -- AND `Bxy` is a nonclique template `T ∈ {F_6, F_7, F_8, F_9}`!
        obtain ⟨Bx, hBx_m, hxBx⟩ := mem_decomp_exists_part hcov_yz (hPV hxP)
        obtain ⟨By, hBy_m, hyBy⟩ := mem_decomp_exists_part hcov_xz (hPV hyP)
        have hBx_ne : Bx ≠ Byz := fun h => hx_in (h ▸ hxBx)
        have hBy_ne : By ≠ Bxz := fun h => hy_in (h ▸ hyBy)
        have hBx_disj : Disjoint Bx Byz := pairwise_disjoint_of_ne hpw_yz hBx_m hByz_m hBx_ne
        have hBy_disj : Disjoint By Bxz := pairwise_disjoint_of_ne hpw_xz hBy_m hBxz_m hBy_ne
        have ⟨_, hdx_H, hBx_K3⟩ := hport_deg_out y hyP z hzP hzy.symm x hxP hyx.symm hzx.symm ps_yz hpw_yz hcov_yz hall_yz Bx hBx_m hxBx
        have ⟨_, hdy_H, hBy_K3⟩ := hport_deg_out x hxP z hzP hzx.symm y hyP hyx hzy.symm ps_xz hpw_xz hcov_xz hall_xz By hBy_m hyBy
        have ⟨hBx3, hBxcl⟩ := hBx_K3 (fun hm => Finset.disjoint_left.mp hBx_disj hm hyByz)
          (fun hm => Finset.disjoint_left.mp hBx_disj hm hzByz)
        have ⟨hBy3, hBycl⟩ := hBy_K3 (fun hm => Finset.disjoint_left.mp hBy_disj hm hxBxz)
          (fun hm => Finset.disjoint_left.mp hBy_disj hm hzBxz)
        -- `Bx ⊆ Bxy` and `By ⊆ Bxy` (by `clique_in_single_part` on `H + xy`)!
        obtain ⟨Px, hPx_m, hBxPx⟩ := clique_in_single_part (addEdge G x y) hr (hDeg_add x hxP y hyP)
          hpw_xy hcov_xy hall_xy (part_subset_of_cov hcov_yz hBx_m) hBx3 (fun u hu v hv huv => Or.inl (hBxcl u hu v hv huv))
        obtain ⟨Py, hPy_m, hByPy⟩ := clique_in_single_part (addEdge G x y) hr (hDeg_add x hxP y hyP)
          hpw_xy hcov_xy hall_xy (part_subset_of_cov hcov_xz hBy_m) hBy3 (fun u hu v hv huv => Or.inl (hBycl u hu v hv huv))
        have hPx_eq : Px = Bxy := by
          by_contra hne; exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw_xy hPx_m hBxy_m hne) (hBxPx hxBx) hxBxy
        have hPy_eq : Py = Bxy := by
          by_contra hne; exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw_xy hPy_m hBxy_m hne) (hByPy hyBy) hyBxy
        subst Px; subst Py
        -- In the xz decomposition the triangle Bx lies in Bxz, disjoint from By.
        have hBxBy_disj : Disjoint Bx By := by
          obtain ⟨Px', hPx'm, hBxPx'⟩ := clique_in_single_part (addEdge G x z) hr (hDeg_add x hxP z hzP)
            hpw_xz hcov_xz hall_xz (part_subset_of_cov hcov_yz hBx_m) hBx3 (fun u hu v hv huv => Or.inl (hBxcl u hu v hv huv))
          have hPx'_eq : Px' = Bxz := by
            by_contra hne; exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw_xz hPx'm hBxz_m hne) (hBxPx' hxBx) hxBxz
          subst Px'
          exact Disjoint.mono_left hBxPx' hBy_disj.symm
        -- Hence `Bxy.card ≥ 6`, so `Bxy` is a nonclique template `T ∈ templatesFor 3` containing TWO disjoint triangles `Bx, By` with edge `x - y`!
        rcases hall_xy Bxy hBxy_m with ⟨hB3, _⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
        · have hle := Finset.card_le_card (Finset.union_subset hBxPx hByPy)
          rw [Finset.card_union_of_disjoint hBxBy_disj, hBx3, hBy3] at hle; omega
        · obtain ⟨ix, _, hfx⟩ := Finset.mem_image.mp (hfimg.symm ▸ hxBxy)
          obtain ⟨iy, _, hfy⟩ := Finset.mem_image.mp (hfimg.symm ▸ hyBxy)
          have hxy_T : T.adj ix iy = true := (hfadj ix iy).mp (by rw [hfx, hfy]; exact Or.inr ⟨hyx.symm, Or.inl ⟨rfl, rfl⟩⟩)
          -- Pull `Bx \ {x}` and `By \ {y}` back to `Fin T.h`: `{ix, a1, a2}` and `{iy, b1, b2}` are disjoint triangles in `T`!
          have hBx_er2 : (Bx.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxBx, hBx3]
          have hBy_er2 : (By.erase y).card = 2 := by rw [Finset.card_erase_of_mem hyBy, hBy3]
          obtain ⟨a1, a2, ha12, hBxeq⟩ := Finset.card_eq_two.mp hBx_er2
          obtain ⟨b1, b2, hb12, hByeq⟩ := Finset.card_eq_two.mp hBy_er2
          have ha1m := Finset.mem_erase.mp (hBxeq.symm ▸ Finset.mem_insert_self a1 {a2})
          have ha2m := Finset.mem_erase.mp (hBxeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2))
          have hb1m := Finset.mem_erase.mp (hByeq.symm ▸ Finset.mem_insert_self b1 {b2})
          have hb2m := Finset.mem_erase.mp (hByeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))
          obtain ⟨ia1, _, hfa1⟩ := Finset.mem_image.mp (hfimg.symm ▸ hBxPx ha1m.2)
          obtain ⟨ia2, _, hfa2⟩ := Finset.mem_image.mp (hfimg.symm ▸ hBxPx ha2m.2)
          obtain ⟨ib1, _, hfb1⟩ := Finset.mem_image.mp (hfimg.symm ▸ hByPy hb1m.2)
          obtain ⟨ib2, _, hfb2⟩ := Finset.mem_image.mp (hfimg.symm ▸ hByPy hb2m.2)
          have hBy_img : ({iy, ib1, ib2} : Finset (Fin T.h)).image f = By := by
            ext u; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨i, rfl | rfl | rfl, rfl⟩
              · rw [hfy]; exact hyBy
              · rw [hfb1]; exact hb1m.2
              · rw [hfb2]; exact hb2m.2
            · intro hu
              by_cases huy : u = y
              · exact ⟨iy, Or.inl rfl, hfy.trans huy.symm⟩
              · have : u ∈ By.erase y := Finset.mem_erase.mpr ⟨huy, hu⟩
                rw [hByeq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact ⟨ib1, Or.inr (Or.inl rfl), hfb1⟩
                · exact ⟨ib2, Or.inr (Or.inr rfl), hfb2⟩
          -- All 6 indices `ix, ia1, ia2, iy, ib1, ib2` are pairwise distinct, `{ix,ia1,ia2}` and `{iy,ib1,ib2}` are triangles, `T.adj ix iy = true`!
          -- And in `H + xz`, `By` is a part of `ps_xz` (`By ∈ ps_xz`), so EVERY `w ∈ Bxy \ By` must have `deg_{(H + xz) \ By}(w) ≥ 2`!
          -- Moreover, for every `j ∈ Fin T.h` with `j ∉ {iy, ib1, ib2}`, if `T.deg j = 3` and `j ≠ ix`:
          -- ALL 3 neighbors of `f j` in `G[V \ Q]` lie in `Bxy` (since `deg_{Bxy}(f j) = 3` and `deg_{V \ Q}(f j) ≤ 3`!),
          -- so `nbrsIn (addEdge G x z) ((V \ Q) \ By) (f j) = (Finset.univ.filter (fun k => k ∉ {iy, ib1, ib2} ∧ T.adj j k = true)).image f`!
          have hnbr_in_xz_sdiff : ∀ j : Fin T.h, j ∉ ({iy, ib1, ib2} : Finset (Fin T.h)) → j ≠ ix → T.deg j = 3 →
              nbrsIn (addEdge G x z) ((V \ Q) \ By) (f j) =
                (Finset.univ.filter (fun k : Fin T.h => k ∉ ({iy, ib1, ib2} : Finset (Fin T.h)) ∧ T.adj j k = true)).image f := by
            intro j hjN hjx hdj3
            have hfjB : f j ∈ Bxy := hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
            have hfj_ne_x : f j ≠ x := fun h => hjx (hfinj (h.trans hfx.symm))
            have hfj_ne_y : f j ≠ y := fun h => hjN (by have := hfinj (h.trans hfy.symm); simp [this])
            have hfj_ne_z : f j ≠ z := fun h => hz_in (h ▸ hfjB)
            have hbij_B : (Finset.univ.filter (fun k : Fin T.h => T.adj j k = true)).image f = nbrsIn G Bxy (f j) := by
              ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
              constructor
              · rintro ⟨k, hjk, rfl⟩
                refine ⟨hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ k), ?_⟩
                rcases (hfadj j k).mpr hjk with h | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
                · exact h
                · exact absurd h1 hfj_ne_x
                · exact absurd h2 hfj_ne_y
              · rintro ⟨huB, hadj⟩
                obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ huB)
                exact ⟨k, (hfadj j k).mp (Or.inl hadj), rfl⟩
            have hdeg_B_eq3 : degIn G Bxy (f j) = 3 := by
              unfold degIn; rw [← hbij_B, Finset.card_image_of_injective _ hfinj]; exact hdj3
            have hN_eq : nbrsIn G (V \ Q) (f j) = nbrsIn G Bxy (f j) :=
              saturated_nbrs G (part_subset_of_cov hcov_xy hBxy_m) (f j)
                (le_trans (degIn_mono G (Finset.sdiff_subset : V \ Q ⊆ V) (f j))
                  (le_trans (hDeg (f j) (Finset.sdiff_subset (part_subset_of_cov hcov_xy hBxy_m hfjB))) hdeg_B_eq3.ge))
            ext u
            rw [mem_nbrsIn, Finset.mem_sdiff, Finset.mem_image]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨huVQ, huNBy⟩, h | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩⟩
              · have hm : u ∈ nbrsIn G (V \ Q) (f j) := (mem_nbrsIn G).mpr ⟨huVQ, h⟩
                have huB : u ∈ nbrsIn G Bxy (f j) := hN_eq ▸ hm
                rw [← hbij_B] at huB
                obtain ⟨k, hjk, rfl⟩ := Finset.mem_image.mp huB
                have hkN : k ∉ ({iy, ib1, ib2} : Finset (Fin T.h)) := fun hm => huNBy (hBy_img ▸ Finset.mem_image_of_mem f hm)
                exact ⟨k, ⟨hkN, (Finset.mem_filter.mp hjk).2⟩, rfl⟩
              · exact absurd h1 hfj_ne_x
              · exact absurd h2 hfj_ne_z
            · rintro ⟨k, ⟨hkN, hjk⟩, rfl⟩
              have hfkBy : f k ∉ By := fun hm => by
                obtain ⟨k', hk', hfeq⟩ := Finset.mem_image.mp (hBy_img.symm ▸ hm)
                exact hkN (hfinj hfeq ▸ hk')
              have hfkB : f k ∈ Bxy := hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ k)
              have hadjG : G.Adj (f j) (f k) := by
                rcases (hfadj j k).mpr hjk with h | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
                · exact h
                · exact absurd h1 hfj_ne_x
                · exact absurd h2 hfj_ne_y
              exact ⟨⟨part_subset_of_cov hcov_xy hBxy_m hfkB, hfkBy⟩, Or.inl hadjG⟩
          -- Also every `w ∈ (V \ Q) \ By` lies in a part `Pw ∈ ps_xz` (`Pw ≠ By`), so `2 ≤ degIn (addEdge G x z) ((V \ Q) \ By) w`!
          have hmin2_sdiff : ∀ w ∈ (V \ Q) \ By, 2 ≤ degIn (addEdge G x z) ((V \ Q) \ By) w := fun w hw => by
            have ⟨hwVQ, hwNBy⟩ := Finset.mem_sdiff.mp hw
            obtain ⟨Pw, hPwm, hwPw⟩ := mem_decomp_exists_part hcov_xz hwVQ
            have hne : Pw ≠ By := fun h => hwNBy (h ▸ hwPw)
            have hdisj := pairwise_disjoint_of_ne hpw_xz hPwm hBy_m hne
            have hsub : Pw ⊆ (V \ Q) \ By := fun u hu => Finset.mem_sdiff.mpr ⟨part_subset_of_cov hcov_xz hPwm hu, Finset.disjoint_left.mp hdisj hu⟩
            exact le_trans (basicPart_min_deg (addEdge G x z) (hall_xz Pw hPwm) w hwPw) (degIn_mono (addEdge G x z) hsub w)
          -- Collect the exact properties of the 6 indices `(ix, ia1, ia2, iy, ib1, ib2)` in `T`:
          have hix_t1 : T.adj ix ia1 = true := (hfadj ix ia1).mp (Or.inl (by rw [hfx, hfa1]; exact hBxcl x hxBx a1 ha1m.2 ha1m.1.symm))
          have hix_t2 : T.adj ix ia2 = true := (hfadj ix ia2).mp (Or.inl (by rw [hfx, hfa2]; exact hBxcl x hxBx a2 ha2m.2 ha2m.1.symm))
          have ha_t : T.adj ia1 ia2 = true := (hfadj ia1 ia2).mp (Or.inl (by rw [hfa1, hfa2]; exact hBxcl a1 ha1m.2 a2 ha2m.2 ha12))
          have hiy_t1 : T.adj iy ib1 = true := (hfadj iy ib1).mp (Or.inl (by rw [hfy, hfb1]; exact hBycl y hyBy b1 hb1m.2 hb1m.1.symm))
          have hiy_t2 : T.adj iy ib2 = true := (hfadj iy ib2).mp (Or.inl (by rw [hfy, hfb2]; exact hBycl y hyBy b2 hb2m.2 hb2m.1.symm))
          have hb_t : T.adj ib1 ib2 = true := (hfadj ib1 ib2).mp (Or.inl (by rw [hfb1, hfb2]; exact hBycl b1 hb1m.2 b2 hb2m.2 hb12))
          have hdisj6 : ({ix, ia1, ia2} : Finset (Fin T.h)) ∩ {iy, ib1, ib2} = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
            have ⟨h1, h2⟩ := Finset.mem_inter.mp hi
            have hf1 : f i ∈ Bx := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              rcases h1 with rfl | rfl | rfl
              · rw [hfx]; exact hxBx
              · rw [hfa1]; exact ha1m.2
              · rw [hfa2]; exact ha2m.2
            have hf2 : f i ∈ By := hBy_img ▸ Finset.mem_image_of_mem f h2
            exact Finset.disjoint_left.mp hBxBy_disj hf1 hf2
          obtain ⟨j, hjN, hjx, hdj, hcut⟩ := r3_triangle_cut hTm ix ia1 hix_t1 ia2 hix_t2 ha_t
            iy hxy_T ib1 hiy_t1 ib2 hiy_t2 hb_t hdisj6
          have hjB : f j ∈ Bxy := hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
          have hjV : f j ∈ (V \ Q) \ By := Finset.mem_sdiff.mpr
            ⟨part_subset_of_cov hcov_xy hBxy_m hjB, fun hm => by
              obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hBy_img.symm ▸ hm)
              exact hjN (hfinj he ▸ hk)⟩
          have hd := hmin2_sdiff (f j) hjV
          unfold degIn at hd
          rw [hnbr_in_xz_sdiff j hjN hjx hdj, Finset.card_image_of_injective _ hfinj] at hd
          obtain ⟨hc, hja, hja1, hja2, hd2⟩ := Or.resolve_left hcut (Nat.not_lt_of_ge hd)
          obtain ⟨D, hDm, hjD⟩ := mem_decomp_exists_part hcov_xz (Finset.sdiff_subset hjV)
          have hDne : D ≠ By := fun h => (Finset.mem_sdiff.mp hjV).2 (h ▸ hjD)
          have hDsub : D ⊆ (V \ Q) \ By := fun u hu => Finset.mem_sdiff.mpr
            ⟨part_subset_of_cov hcov_xz hDm hu,
             Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw_xz hDm hBy_m hDne) hu⟩
          have hDj := basicPart_min_deg (addEdge G x z) (hall_xz D hDm) (f j) hjD
          have hNj := hnbr_in_xz_sdiff j hjN hjx hdj
          have hfull : nbrsIn (addEdge G x z) D (f j) = nbrsIn (addEdge G x z) ((V \ Q) \ By) (f j) := by
            apply Finset.eq_of_subset_of_card_le
            · intro u hu
              exact (mem_nbrsIn _).mpr ⟨hDsub ((mem_nbrsIn _).mp hu).1, ((mem_nbrsIn _).mp hu).2⟩
            · rw [hNj, Finset.card_image_of_injective _ hfinj, hc]
              exact hDj
          have hnotBy : ∀ k ∈ ({ix, ia1, ia2} : Finset (Fin T.h)), k ∉ ({iy, ib1, ib2} : Finset (Fin T.h)) :=
            fun k hk hk' => Finset.notMem_empty k (hdisj6 ▸ Finset.mem_inter.mpr ⟨hk, hk'⟩)
          have haN : a1 ∈ nbrsIn (addEdge G x z) D (f j) := by
            rw [hfull, hNj, ← hfa1]
            exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hnotBy ia1 (by simp), hja⟩)
          obtain ⟨haD, hjaD⟩ := (mem_nbrsIn _).mp haN
          obtain ⟨C, hCm, hBxC⟩ := clique_in_single_part (addEdge G x z) hr (hDeg_add x hxP z hzP)
            hpw_xz hcov_xz hall_xz (part_subset_of_cov hcov_yz hBx_m) hBx3
            (fun u hu v hv huv => Or.inl (hBxcl u hu v hv huv))
          have hCD : C = D := by
            by_contra hne
            exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw_xz hCm hDm hne) (hBxC ha1m.2) haD
          have hBxD : Bx ⊆ D := hCD ▸ hBxC
          have hjOut : f j ∉ Bx := by
            intro hm
            have hje : f j ∈ Bx.erase x := Finset.mem_erase.mpr
              ⟨fun he => hjx (hfinj (he.trans hfx.symm)), hm⟩
            rw [hBxeq, Finset.mem_insert, Finset.mem_singleton] at hje
            exact hje.elim (fun he => hja1 (hfinj (he.trans hfa1.symm)))
              (fun he => hja2 (hfinj (he.trans hfa2.symm)))
          rcases hall_xz D hDm with ⟨hDc, _⟩ | ⟨U, hUm, g, hginj, hgimg, hgadj⟩
          · have heq := Finset.eq_of_subset_of_card_le hBxD (by omega)
            exact hjOut (heq.symm ▸ hjD)
          · obtain ⟨u, _, hgu⟩ := Finset.mem_image.mp (hgimg.symm ▸ hjD)
            obtain ⟨a, _, hga⟩ := Finset.mem_image.mp (hgimg.symm ▸ haD)
            obtain ⟨c, _, hgc⟩ := Finset.mem_image.mp (hgimg.symm ▸ hBxD hxBx)
            obtain ⟨d, _, hgd⟩ := Finset.mem_image.mp (hgimg.symm ▸ hBxD ha2m.2)
            have hdu : U.deg u = 2 := by
              have he : (Finset.univ.filter (fun k => U.adj u k = true)).image g =
                  nbrsIn (addEdge G x z) D (g u) := by
                ext v
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
                constructor
                · rintro ⟨k, hk, rfl⟩
                  exact ⟨hgimg ▸ Finset.mem_image_of_mem g (Finset.mem_univ k), (hgadj u k).mpr hk⟩
                · rintro ⟨hv, hadj⟩
                  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hgimg.symm ▸ hv)
                  exact ⟨k, (hgadj u k).mp hadj, rfl⟩
              unfold BasicTemplate.deg
              rw [← Finset.card_image_of_injective _ hginj, he, hgu, hfull, hNj,
                Finset.card_image_of_injective _ hfinj, hc]
            obtain ⟨b, hba, hcb, hdb⟩ := r3_template_deg2_tri_is_diamond hUm u hdu a
              ((hgadj u a).mp (by rw [hgu, hga]; exact hjaD)) c
              ((hgadj a c).mp (by rw [hga, hgc]; exact Or.inl (hBxcl _ ha1m.2 _ hxBx ha1m.1))) d
              ((hgadj a d).mp (by rw [hga, hgd]; exact Or.inl (hBxcl _ ha1m.2 _ ha2m.2 ha12)))
              ((hgadj c d).mp (by rw [hgc, hgd]; exact Or.inl (hBxcl _ hxBx _ ha2m.2 ha2m.1.symm)))
            have hgb : g b ∈ D := hgimg ▸ Finset.mem_image_of_mem g (Finset.mem_univ b)
            have hb2 := (hgadj d b).mpr hdb
            rw [hgd] at hb2
            have hbB : g b ∈ Bxy := by
              have hu : g b ∈ nbrsIn (addEdge G x z) ((V \ Q) \ By) (f ia2) := by
                rw [hfa2]
                exact (mem_nbrsIn _).mpr ⟨hDsub hgb, hb2⟩
              rw [hnbr_in_xz_sdiff ia2 (hnotBy ia2 (by simp))
                (fun he => ha2m.1 (hfa2.symm.trans ((congrArg f he).trans hfx))) hd2] at hu
              obtain ⟨k, _, he⟩ := Finset.mem_image.mp hu
              exact he ▸ hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ k)
            have hbx := (hgadj c b).mpr hcb
            rw [hgc] at hbx
            have hxg : G.Adj x (g b) := by
              rcases hbx with h | ⟨_, ⟨_, he⟩ | ⟨he, _⟩⟩
              · exact h
              · exact (hz_in (he ▸ hbB)).elim
              · exact (hzx he.symm).elim
            have hN : Bx.erase x = nbrsIn G (V \ Q) x := by
              apply Finset.eq_of_subset_of_card_le
              · intro v hv
                have ⟨hne, hm⟩ := Finset.mem_erase.mp hv
                exact (mem_nbrsIn G).mpr ⟨part_subset_of_cov hcov_yz hBx_m hm, hBxcl _ hxBx _ hm hne.symm⟩
              · rw [hBx_er2]
                exact hdx_H.le
            have hbN : g b ∈ nbrsIn G (V \ Q) x :=
              (mem_nbrsIn G).mpr ⟨part_subset_of_cov hcov_xz hDm hgb, hxg⟩
            rw [← hN, hBxeq, Finset.mem_insert, Finset.mem_singleton] at hbN
            exact hbN.elim (fun he => hba (hginj (he.trans hga.symm)))
              (fun he => (addEdge G x z).loopless.irrefl a2 (he ▸ hb2))
      · -- **`r = 4`, `|P| = 4`** (`P = {x, y, z, w}`):
        obtain ⟨x, hxP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxP]; omega : 0 < (P.erase x).card)
        have ⟨hyx, hyP⟩ := Finset.mem_erase.mp hy
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hxP]; omega : 0 < ((P.erase x).erase y).card)
        have ⟨hzy, hzer⟩ := Finset.mem_erase.mp hz
        have ⟨hzx, hzP⟩ := Finset.mem_erase.mp hzer
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hxP]; omega : 0 < (((P.erase x).erase y).erase z).card)
        have ⟨hwz, hwer1⟩ := Finset.mem_erase.mp hw
        have ⟨hwy, hwer2⟩ := Finset.mem_erase.mp hwer1
        have ⟨hwx, hwP⟩ := Finset.mem_erase.mp hwer2
        obtain ⟨ps, hpw, hcov, hall⟩ := hall_bd x hxP y hyP hyx.symm
        obtain ⟨Bxy, hBxy_m, hxBxy, hyBxy⟩ := hsame_part x hxP y hyP hyx.symm ps hpw hcov hall
        -- At least one of `z, w` is NOT in `Bxy` (in `K_4`, `z` would be adjacent to `x`; in `F_3`, the only deg-3 vertices `6, 7` are adjacent, so `z` and `w` cannot both be in `Bxy`!)
        have hex_out : ∃ t ∈ ({z, w} : Finset (Fin N)), t ∉ Bxy := by
          by_contra hboth; push Not at hboth
          have hzBxy := hboth z (by simp); have hwBxy := hboth w (by simp)
          have ⟨hdz, _, _⟩ := hport_deg_out x hxP y hyP hyx.symm z hzP hzx hzy ps hpw hcov hall Bxy hBxy_m hzBxy
          have ⟨hdw, _, _⟩ := hport_deg_out x hxP y hyP hyx.symm w hwP hwx hwy ps hpw hcov hall Bxy hBxy_m hwBxy
          rcases hall Bxy hBxy_m with ⟨_, hcl⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
          · rcases hcl z hzBxy w hwBxy hwz.symm with h | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
            · exact hP_indep z hzP w hwP h
            · exact hzx h1
            · exact hzy h2
          · obtain ⟨iz, _, hfz⟩ := Finset.mem_image.mp (hfimg.symm ▸ hzBxy)
            obtain ⟨iw, _, hfw⟩ := Finset.mem_image.mp (hfimg.symm ▸ hwBxy)
            have hdeg_T : ∀ i : Fin T.h, T.deg i = degIn (addEdge G x y) Bxy (f i) := fun i => by
              have hbij : (Finset.univ.filter (fun j : Fin T.h => T.adj i j = true)).image f = nbrsIn (addEdge G x y) Bxy (f i) := by
                ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
                exact ⟨fun ⟨j, hij, h⟩ => ⟨h ▸ hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j), h ▸ (hfadj i j).mpr hij⟩,
                       fun ⟨huB, hadj⟩ => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ huB); exact ⟨j, (hfadj i j).mp hadj, rfl⟩⟩
              unfold BasicTemplate.deg degIn; rw [← hbij, Finset.card_image_of_injective _ hfinj]
            have hdzT : T.deg iz = 3 := by rw [hdeg_T iz, hfz, hdz]
            have hdwT : T.deg iw = 3 := by rw [hdeg_T iw, hfw, hdw]
            have hzwT : T.adj iz iw = false := by
              cases h : T.adj iz iw
              · rfl
              exfalso
              rcases (hfadj iz iw).mpr h with h' | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
              · rw [hfz, hfw] at h'; exact hP_indep z hzP w hwP h'
              · exact hzx (hfz.symm.trans h1)
              · exact hzy (hfz.symm.trans h2)
            have hnezw : iz ≠ iw := fun h => hwz.symm (by rw [← hfz, ← hfw, h])
            have hlow : ∀ i j : Fin T.h, T.deg i = 3 → T.deg j = 3 → i ≠ j → T.adj i j = true := by
              simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hTm
              rcases hTm with rfl | rfl | rfl <;> decide
            have hadj := hlow iz iw hdzT hdwT hnezw
            rw [hzwT] at hadj
            cases hadj
        obtain ⟨t, ht2, htNBxy⟩ := hex_out
        -- Let `u1, u2, u3` be the 3 ports in `P \ {t}`!
        have htP : t ∈ P := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht2; rcases ht2 with rfl | rfl <;> assumption
        have htx : t ≠ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht2; rcases ht2 with rfl | rfl <;> assumption
        have hty : t ≠ y := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht2; rcases ht2 with rfl | rfl <;> assumption
        obtain ⟨Bt, hBt_m, htBt⟩ := mem_decomp_exists_part hcov (hPV htP)
        have hBt_ne : Bt ≠ Bxy := fun h => htNBxy (h ▸ htBt)
        have hBt_disj : Disjoint Bt Bxy := pairwise_disjoint_of_ne hpw hBt_m hBxy_m hBt_ne
        have ⟨_, hdt_H, hBt_K4⟩ := hport_deg_out x hxP y hyP hyx.symm t htP htx hty ps hpw hcov hall Bt hBt_m htBt
        have ⟨hBt4, hBtcl⟩ := hBt_K4 (fun hm => Finset.disjoint_left.mp hBt_disj hm hxBxy)
          (fun hm => Finset.disjoint_left.mp hBt_disj hm hyBxy)
        -- Every `u ∈ P \ {t}` (`3` distinct ports!) must have a neighbor in `Bt \ {t}` in `G` (by `r4_template_K4_outside_le2` on `H + ut`),
        -- YET in `H + xt`, `Bt` lies in a template `T ∈ {F_3, F_4}` where EVERY `v ∈ Bt` has `deg = 4` (so ZERO edges outside `B'_xt`)
        -- and AT MOST `2` outside vertices see `Bt`! Contradiction (`3 ≤ 2`)!
        have hBt_sub : Bt ⊆ V \ Q := part_subset_of_cov hcov hBt_m
        have hnbr_in_Bt : ∀ u ∈ P.erase t, ∃ v ∈ Bt.erase t, G.Adj u v := by
          intro u hu
          have ⟨hut, huP⟩ := Finset.mem_erase.mp hu
          have huNBt : u ∉ Bt := fun huBt => hP_indep u huP t htP (hBtcl u huBt t htBt hut)
          obtain ⟨ps', hpw', hcov', hall'⟩ := hall_bd u huP t htP hut
          obtain ⟨B', hB'm, huB', htB'⟩ := hsame_part u huP t htP hut ps' hpw' hcov' hall'
          obtain ⟨P', hP'm, hBtP'⟩ := clique_in_single_part (addEdge G u t) hr (hDeg_add u huP t htP)
            hpw' hcov' hall' hBt_sub hBt4 (fun a ha b hb hab => Or.inl (hBtcl a ha b hb hab))
          have hB'P' : B' = P' := by
            by_contra hne; exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw' hB'm hP'm hne) htB' (hBtP' htBt)
          subst P'
          rcases hall' B' hB'm with ⟨hB'4, _⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
          · exfalso
            have hle := Finset.card_le_card (Finset.insert_subset huB' hBtP')
            rw [Finset.card_insert_of_notMem huNBt, hBt4] at hle; omega
          · -- Pull `Bt` back to a 4-clique `{a, b, c, d} ⊆ Fin T.h` and apply `r4_template_K4_outside_le2`!
            let K : Finset (Fin T.h) := Finset.univ.filter (fun i => f i ∈ Bt)
            have hKimg : K.image f = Bt := by
              ext v; simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hv => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hBtP' hv); exact ⟨i, hv, rfl⟩⟩
            have hK4 : K.card = 4 := by rw [← Finset.card_image_of_injective K hfinj, hKimg, hBt4]
            have hKcl : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → T.adj i j = true := fun i hi j hj hij =>
              (hfadj i j).mp (Or.inl (hBtcl (f i) (Finset.mem_filter.mp hi).2 (f j) (Finset.mem_filter.mp hj).2 (fun h => hij (hfinj h))))
            have hlem := r4_clique_properties hTm K hK4 hKcl
            obtain ⟨iu, _, hfu⟩ := Finset.mem_image.mp (hfimg.symm ▸ huB')
            obtain ⟨it, _, hft⟩ := Finset.mem_image.mp (hfimg.symm ▸ hBtP' htBt)
            have hiu_not : iu ∉ K := fun hm => huNBt (hfu ▸ (Finset.mem_filter.mp hm).2)
            have hit_in : it ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ it, hft.symm ▸ htBt⟩
            have hiut : T.adj iu it = true := (hfadj iu it).mp (by
              rw [hfu, hft]; exact Or.inr ⟨hut, Or.inl ⟨rfl, rfl⟩⟩)
            obtain ⟨iw, hiwK, hiw_ne, hiuw⟩ := hlem.2.2 iu hiu_not it hit_in hiut
            have hfw_Bt : f iw ∈ Bt := (Finset.mem_filter.mp hiwK).2
            have hfw_net : f iw ≠ t := fun h => hiw_ne (hfinj (h.trans hft.symm))
            refine ⟨f iw, Finset.mem_erase.mpr ⟨hfw_net, hfw_Bt⟩, ?_⟩
            rcases (hfadj iu iw).mpr hiuw with h | ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩
            · rwa [hfu] at h
            · exact absurd h1 hfw_net
            · exact absurd (hfu.symm.trans h2) hut
        -- Now apply `r4_template_K4_outside_le2` to `H + xt` to prove at most `2` vertices of `(V \ Q) \ Bt` have a neighbor in `Bt.erase t`!
        obtain ⟨ps', hpw', hcov', hall'⟩ := hall_bd x hxP t htP htx.symm
        obtain ⟨B', hB'm, hxB', htB'⟩ := hsame_part x hxP t htP htx.symm ps' hpw' hcov' hall'
        obtain ⟨P', hP'm, hBtP'⟩ := clique_in_single_part (addEdge G x t) hr (hDeg_add x hxP t htP)
          hpw' hcov' hall' hBt_sub hBt4 (fun a ha b hb hab => Or.inl (hBtcl a ha b hb hab))
        have hB'P' : B' = P' := by
          by_contra hne; exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw' hB'm hP'm hne) htB' (hBtP' htBt)
        subst P'
        have hxNBt : x ∉ Bt := fun hm => hP_indep x hxP t htP (hBtcl x hm t htBt htx.symm)
        rcases hall' B' hB'm with ⟨hB'4, _⟩ | ⟨T, hTm, f, hfinj, hfimg, hfadj⟩
        · have hle := Finset.card_le_card (Finset.insert_subset hxB' hBtP')
          rw [Finset.card_insert_of_notMem hxNBt, hBt4] at hle; omega
        · let K : Finset (Fin T.h) := Finset.univ.filter (fun i => f i ∈ Bt)
          have hKimg : K.image f = Bt := by
            ext v; simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hv => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hBtP' hv); exact ⟨i, hv, rfl⟩⟩
          have hK4 : K.card = 4 := by rw [← Finset.card_image_of_injective K hfinj, hKimg, hBt4]
          have hKcl : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → T.adj i j = true := fun i hi j hj hij =>
            (hfadj i j).mp (Or.inl (hBtcl (f i) (Finset.mem_filter.mp hi).2 (f j) (Finset.mem_filter.mp hj).2 (fun h => hij (hfinj h))))
          have hlem := r4_clique_properties hTm K hK4 hKcl
          have hsub2 : P.erase t ⊆ (Finset.univ.filter (fun u : Fin T.h =>
              u ∉ K ∧ ∃ w ∈ K, T.adj u w = true)).image f := by
            intro u hu
            have ⟨hut, huP⟩ := Finset.mem_erase.mp hu
            have huNBt : u ∉ Bt := fun huBt => hP_indep u huP t htP (hBtcl u huBt t htBt hut)
            obtain ⟨v, hv_er, huv⟩ := hnbr_in_Bt u hu
            have hvBt := Finset.mem_of_mem_erase hv_er
            obtain ⟨iv, hivK, hfv⟩ := Finset.mem_image.mp (hKimg.symm ▸ hvBt)
            have hd4_v : degIn (addEdge G x t) B' v = 4 := by
              have hbij : (Finset.univ.filter (fun j : Fin T.h => T.adj iv j = true)).image f =
                  nbrsIn (addEdge G x t) B' (f iv) := by
                ext m
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
                constructor
                · rintro ⟨j, hij, rfl⟩
                  exact ⟨hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j), (hfadj iv j).mpr hij⟩
                · rintro ⟨hmB, hadj⟩
                  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hmB)
                  exact ⟨j, (hfadj iv j).mp hadj, rfl⟩
              unfold degIn
              rw [← hfv, ← hbij, Finset.card_image_of_injective _ hfinj]
              exact hlem.1 iv hivK
            have hN := saturated_nbrs (addEdge G x t) (part_subset_of_cov hcov' hB'm) v
              (le_trans (hDeg_add x hxP t htP v (hBt_sub hvBt)) hd4_v.ge)
            have hum : u ∈ nbrsIn (addEdge G x t) (V \ Q) v :=
              (mem_nbrsIn _).mpr ⟨hPV huP, Or.inl huv.symm⟩
            rw [hN] at hum
            obtain ⟨iu, _, hfiu⟩ := Finset.mem_image.mp (hfimg.symm ▸ ((mem_nbrsIn _).mp hum).1)
            have hiu_not : iu ∉ K := fun hm => huNBt (hfiu ▸ (Finset.mem_filter.mp hm).2)
            have hadj : T.adj iu iv = true := (hfadj iu iv).mp (by
              rw [hfiu, hfv]; exact Or.inl huv)
            exact Finset.mem_image.mpr ⟨iu, Finset.mem_filter.mpr
              ⟨Finset.mem_univ iu, hiu_not, iv, hivK, hadj⟩, hfiu⟩
          have hcard3 : (P.erase t).card = 3 := by rw [Finset.card_erase_of_mem htP, hPcard_r]
          have hle := le_trans (Finset.card_le_card hsub2) (le_trans Finset.card_image_le hlem.2.1)
          omega

/-! ### 3. Lemma 9.4 (`lem:keep`): Clique Descent Without Losing the Coloring -/

/-- Direct Hall-list lift for an `r`-clique `Q ⊆ V` where every `q ∈ Q` has `degIn G (V \ Q) q ≤ 1`
and EITHER some `q ∈ Q` has `deg = 0` OR two vertices of `Q` see ports of DIFFERENT colors under `c'`! -/
lemma directListLift_of_clique_nonmono (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q : Finset (Fin N)} {r : ℕ} {c' : Fin N → Fin r}
    (hr : 2 ≤ r) (hQV : Q ⊆ V) (hQc : Q.card = r)
    (hdeg1 : ∀ q ∈ Q, degIn G (V \ Q) q ≤ 1)
    (hprop' : IsProperOn G (V \ Q) r c')
    (hnonmono : (∃ q ∈ Q, degIn G (V \ Q) q = 0) ∨
      (∃ q1 ∈ Q, ∃ q2 ∈ Q, ∃ x ∈ nbrsIn G (V \ Q) q1, ∃ y ∈ nbrsIn G (V \ Q) q2, c' x ≠ c' y)) :
    ∃ c : Fin N → Fin r, directListLift G V Q c' = some c ∧
      (∀ v ∉ Q, c v = c' v) ∧
      IsProperOn G V r c ∧
      ∀ i : Fin r, (colorClassOn V c i).card = (colorClassOn (V \ Q) c' i).card + 1 := by
  let listOf : Fin N → Finset (Fin r) := fun q =>
    (Finset.univ : Finset (Fin r)) \ (nbrsIn G (V \ Q) q).image c'
  refine directListLift_spec G hQV hQc hprop' (fun S hSQ => ?_)
  by_cases hS0 : S.card = 0
  · omega
  · by_cases hSr : S.card < r
    · obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hle : ((nbrsIn G (V \ Q) q).image c').card ≤ 1 := le_trans Finset.card_image_le (hdeg1 q (hSQ hqS))
      have hc : r - 1 ≤ (listOf q).card := by
        dsimp only [listOf]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      exact le_trans (by omega) (le_trans hc (Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hqS)))
    · have hSeq : S = Q := Finset.eq_of_subset_of_card_le hSQ (by omega)
      rw [hSeq]
      have huniv : Q.biUnion listOf = Finset.univ := by
        ext col; simp only [listOf, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
        rcases hnonmono with ⟨q0, hq0Q, hq0_0⟩ | ⟨q1, hq1Q, q2, hq2Q, x, hx1, y, hy2, hxy⟩
        · refine ⟨q0, hq0Q, ?_⟩
          have hemp : nbrsIn G (V \ Q) q0 = ∅ := Finset.card_eq_zero.mp hq0_0
          rw [hemp]; simp
        · have h1eq : nbrsIn G (V \ Q) q1 = {x} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx1) (by simp; exact hdeg1 q1 hq1Q)).symm
          have h2eq : nbrsIn G (V \ Q) q2 = {y} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hy2) (by simp; exact hdeg1 q2 hq2Q)).symm
          by_cases hc : col = c' x
          · exact ⟨q2, hq2Q, by rw [h2eq, Finset.image_singleton, Finset.mem_singleton]; exact hc ▸ hxy⟩
          · exact ⟨q1, hq1Q, by rw [h1eq, Finset.image_singleton, Finset.mem_singleton]; exact hc⟩
      rw [huniv]; simp [hQc]

/-- Test whether `addEdge G x y` is `K_{r+1}`-free on `H` when `G` is `K_{r+1}`-free on `H`
and `Δ(G[H]) ≤ r - 1` at `x, y`: a `K_{r+1}` occurs iff `N_H(x) ∩ N_H(y)` has size `r - 1` and is a clique! -/
def addEdgeIsKFreeBool (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H : Finset (Fin N)) (r : ℕ) (x y : Fin N) : Bool :=
  let C := nbrsIn G H x ∩ nbrsIn G H y
  decide (¬ (C.card = r - 1 ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v))

lemma addEdgeIsKFreeBool_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {H : Finset (Fin N)} {r : ℕ} {x y : Fin N}
    (hxH : x ∈ H) (hyH : y ∈ H) (hxy : x ≠ y)
    (hKfree : ∀ K ⊆ H, K.card = r + 1 → ¬ IsCliqueIn G K)
    (hdx : degIn G H x ≤ r - 1) (hdy : degIn G H y ≤ r - 1) :
    addEdgeIsKFreeBool G H r x y = true ↔
      ∀ K ⊆ H, K.card = r + 1 → ¬ IsCliqueIn (addEdge G x y) K := by
  unfold addEdgeIsKFreeBool
  rw [decide_eq_true_iff]
  set C := nbrsIn G H x ∩ nbrsIn G H y
  constructor
  · intro hno K hKH hKc hKcl
    have hxK : x ∈ K := by
      by_contra hxNK; refine hKfree K hKH hKc (fun u hu v hv huv => ?_)
      rcases hKcl u hu v hv huv with h | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩; exact h; exact absurd hu hxNK; exact absurd hv hxNK
    have hyK : y ∈ K := by
      by_contra hyNK; refine hKfree K hKH hKc (fun u hu v hv huv => ?_)
      rcases hKcl u hu v hv huv with h | ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩; exact h; exact absurd hv hyNK; exact absurd hu hyNK
    have hsub : (K.erase x).erase y ⊆ C := fun w hw => by
      have ⟨hwy, hwer⟩ := Finset.mem_erase.mp hw
      have ⟨hwx, hwK⟩ := Finset.mem_erase.mp hwer
      have hwx_a : G.Adj x w := by
        rcases hKcl x hxK w hwK hwx.symm with h | ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩; exact h; exact absurd h1 hwy; exact absurd h2 hxy
      have hwy_a : G.Adj y w := by
        rcases hKcl y hyK w hwK hwy.symm with h | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩; exact h; exact absurd h1 hxy.symm; exact absurd h2 hwx
      exact Finset.mem_inter.mpr ⟨(mem_nbrsIn G).mpr ⟨hKH hwK, hwx_a⟩, (mem_nbrsIn G).mpr ⟨hKH hwK, hwy_a⟩⟩
    have hcard_er : ((K.erase x).erase y).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyK⟩), Finset.card_erase_of_mem hxK, hKc]; omega
    have hCle : C.card ≤ r - 1 := le_trans (Finset.card_le_card Finset.inter_subset_left) hdx
    have heqC : (K.erase x).erase y = C := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine hno ⟨by rw [← heqC, hcard_er], fun u hu v hv huv => ?_⟩
    rw [← heqC] at hu hv
    have huK := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
    have hvK := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
    rcases hKcl u huK v hvK huv with h | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact h
    · exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    · exact absurd rfl (Finset.mem_erase.mp hu).1
  · intro hno ⟨hCc, hCcl⟩
    have hxNC : x ∉ C := fun h => G.loopless.irrefl x ((mem_nbrsIn G).mp (Finset.mem_inter.mp h).1).2
    have hyNC : y ∉ C := fun h => G.loopless.irrefl y ((mem_nbrsIn G).mp (Finset.mem_inter.mp h).2).2
    have hCH : C ⊆ H := fun w hw => ((mem_nbrsIn G).mp (Finset.mem_inter.mp hw).1).1
    have hrpos : 1 ≤ r := by
      by_contra h
      have hr0 : r = 0 := by omega
      refine hKfree {x} (Finset.singleton_subset_iff.mpr hxH)
        (by rw [Finset.card_singleton, hr0]) ?_
      intro u hu v hv huv
      exact absurd ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm) huv
    refine hno (insert x (insert y C)) (Finset.insert_subset hxH (Finset.insert_subset hyH hCH))
      (by rw [Finset.card_insert_of_notMem (by simp [hxy, hxNC]), Finset.card_insert_of_notMem hyNC, hCc]; omega) ?_
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl huv
    · rcases Finset.mem_insert.mp hv' with rfl | hvC
      · exact Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ((mem_nbrsIn G).mp (Finset.mem_inter.mp hvC).1).2
    · rcases Finset.mem_insert.mp hu' with rfl | huC
      · exact Or.inr ⟨hxy, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ((mem_nbrsIn G).mp (Finset.mem_inter.mp huC).1).2.symm
    · rcases Finset.mem_insert.mp hu' with rfl | huC <;> rcases Finset.mem_insert.mp hv' with rfl | hvC
      · exact absurd rfl huv
      · exact Or.inl ((mem_nbrsIn G).mp (Finset.mem_inter.mp hvC).2).2
      · exact Or.inl ((mem_nbrsIn G).mp (Finset.mem_inter.mp huC).2).2.symm
      · exact Or.inl (hCcl u huC v hvC huv)

/-- Deterministic search for a non-basic `K_{r+1}`-free port pair `(x, y)` (`lem:keep`).
Returns `(pair?, rigidityCalls, templateTrials)`. -/
def findNonBasicPortPair (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V Q : Finset (Fin N)) (r : ℕ) : Option (Fin N × Fin N) × ℕ × ℕ :=
  let P := (Q.biUnion (fun q => nbrsIn G (V \ Q) q)).sort (· ≤ ·)
  let rec outer (xs : List (Fin N)) (rc tr : ℕ) : Option (Fin N × Fin N) × ℕ × ℕ :=
    match xs with
    | [] => (none, rc, tr)
    | x :: rest =>
      let rec inner (ys : List (Fin N)) (rc1 tr1 : ℕ) : Option (Fin N × Fin N) × ℕ × ℕ :=
        match ys with
        | [] => (none, rc1, tr1)
        | y :: ys' =>
          if addEdgeIsKFreeBool G (V \ Q) r x y then
            let bd := isBasicDecomposable (addEdge G x y) (V \ Q) r
            if !bd.1 then (some (x, y), rc1 + 1, tr1 + bd.2.templateTrials)
            else inner ys' (rc1 + 1) (tr1 + bd.2.templateTrials)
          else inner ys' rc1 tr1
      let result := inner rest rc tr
      match result.1 with
      | some xy => (some xy, result.2.1, result.2.2)
      | none => outer rest result.2.1 result.2.2
  outer P 0 0

set_option maxHeartbeats 2400000 in
lemma findNonBasicPortPair_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hDeg : ∀ v ∈ V, degIn G V v ≤ r)
    (hKfree : ∀ K ⊆ V, K.card = r + 1 → ¬ IsCliqueIn G K)
    (hnotbd : ¬ HasBasicDecomp G V r)
    (hQV : Q ⊆ V) (hQc : Q.card = r) (hQcl : IsCliqueIn G Q)
    (hall1 : ∀ q ∈ Q, degIn G (V \ Q) q = 1) :
    let P := Q.biUnion (fun q => nbrsIn G (V \ Q) q)
    let res := findNonBasicPortPair G V Q r
    res.2.1 ≤ P.card * P.card ∧
    res.2.2 ≤ res.2.1 * (6 * (2 * 5 ^ 11 - 2) * V.card) ∧
    ∃ x y, res.1 = some (x, y) ∧ x ∈ P ∧ y ∈ P ∧ x ≠ y ∧
      (∀ u ∈ V \ Q, degIn (addEdge G x y) (V \ Q) u ≤ r) ∧
      (∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn (addEdge G x y) K) ∧
      ¬ HasBasicDecomp (addEdge G x y) (V \ Q) r := by
  dsimp only
  set P := Q.biUnion (fun q => nbrsIn G (V \ Q) q)
  have hPV : P ⊆ V \ Q := fun u hu => by obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu; exact ((mem_nbrsIn G).mp hq).1
  have hport_deg_le : ∀ w ∈ P, degIn G (V \ Q) w ≤ r - 1 := fun w hw => by
    obtain ⟨q, hqQ, hqw⟩ := Finset.mem_biUnion.mp hw
    have hq_pos : 1 ≤ degIn G Q w := Finset.card_pos.mpr ⟨q, (mem_nbrsIn G).mpr ⟨hqQ, ((mem_nbrsIn G).mp hqw).2.symm⟩⟩
    have hsplit := degIn_sdiff G hQV w; have hd := hDeg w (Finset.sdiff_subset (hPV hw)); omega
  have hKfreeH : ∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn G K := fun K hK => hKfree K (Finset.Subset.trans hK Finset.sdiff_subset)
  have hDeg_add : ∀ x ∈ P, ∀ y ∈ P, ∀ u ∈ V \ Q, degIn (addEdge G x y) (V \ Q) u ≤ r := fun x hx y hy u hu => by
    have h1 := degIn_addEdge_le G (x := x) (y := y) (V \ Q) u
    by_cases huxy : u = x ∨ u = y
    · simp only [eq_true huxy, ↓reduceIte] at h1
      rcases huxy with hu' | hu' <;> subst u
      · have := hport_deg_le x hx; omega
      · have := hport_deg_le y hy; omega
    · simp only [eq_false huxy, ↓reduceIte, add_zero] at h1
      exact le_trans h1 (le_trans (degIn_mono G Finset.sdiff_subset u) (hDeg u (Finset.sdiff_subset hu)))
  have hinner : ∀ (x : Fin N) (ys : List (Fin N)) (rc tr : ℕ),
      x ∈ P → (∀ y ∈ ys, y ∈ P ∧ x ≠ y) → tr ≤ rc * (6 * (2 * 5 ^ 11 - 2) * V.card) →
      let result :=  findNonBasicPortPair.outer.inner G V Q r x ys rc tr
      result.2.1 ≤ rc + ys.length ∧
      result.2.2 ≤ result.2.1 * (6 * (2 * 5 ^ 11 - 2) * V.card) ∧
      (∀ a b, result.1 = some (a, b) → a = x ∧ b ∈ ys ∧
        (∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn (addEdge G a b) K) ∧
        ¬ HasBasicDecomp (addEdge G a b) (V \ Q) r) ∧
      (result.1 = none → ∀ y ∈ ys, ¬ ((∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn (addEdge G x y) K) ∧
        ¬ HasBasicDecomp (addEdge G x y) (V \ Q) r)) := by
    intro x ys; induction ys with
    | nil =>
      intro rc tr _ _ htr
      simp only [findNonBasicPortPair.outer.inner, List.length_nil, Nat.add_zero]
      exact ⟨le_refl _, htr, (fun _ _ h => by cases h), fun _ _ h => by simp at h⟩
    | cons y ys' ih =>
      intro rc tr hxP hys htr
      have ⟨hyP, hxy⟩ := hys y List.mem_cons_self
      unfold findNonBasicPortPair.outer.inner
      cases hkf : addEdgeIsKFreeBool G (V \ Q) r x y with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih rc tr hxP (fun z hz => hys z (List.mem_cons_of_mem y hz)) htr
        refine ⟨by have := hrec.1; simp only [List.length_cons]; omega, hrec.2.1, fun a b hab => ?_, fun hnone z hz => ?_⟩
        · obtain ⟨rfl, hbm, h1, h2⟩ := hrec.2.2.1 a b hab
          exact ⟨rfl, List.mem_cons_of_mem y hbm, h1, h2⟩
        · rcases List.mem_cons.mp hz with hzy | hz'
          · subst z
            rintro ⟨hk, _⟩
            have ht := (addEdgeIsKFreeBool_iff G (hPV hxP) (hPV hyP) hxy hKfreeH (hport_deg_le x hxP) (hport_deg_le y hyP)).mpr hk
            rw [hkf] at ht; cases ht
          · exact hrec.2.2.2 hnone z hz'
      | true =>
        simp only [↓reduceIte]
        have hKfree_xy := (addEdgeIsKFreeBool_iff G (hPV hxP) (hPV hyP) hxy hKfreeH (hport_deg_le x hxP) (hport_deg_le y hyP)).mp hkf
        have hbd_spec := isBasicDecomposable_spec (addEdge G x y) hr hKfree_xy
        set bd := isBasicDecomposable (addEdge G x y) (V \ Q) r
        have hstep : bd.1 = true ↔
            (∀ v ∈ V \ Q, degIn (addEdge G x y) (V \ Q) v ≤ r) ∧
            HasBasicDecomp (addEdge G x y) (V \ Q) r := hbd_spec.1
        have htr_step : bd.2.templateTrials ≤ 6 * (2 * 5 ^ 11 - 2) * V.card :=
          le_trans hbd_spec.2.1 (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset))
        cases hbd1 : bd.1 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          have hnot : ¬ HasBasicDecomp (addEdge G x y) (V \ Q) r := fun hbd' => by
            have ht : bd.1 = true := hstep.mpr ⟨hDeg_add x hxP y hyP, hbd'⟩
            rw [hbd1] at ht
            cases ht
          refine ⟨by simp only [List.length_cons]; omega,
                  by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add htr htr_step,
                  fun a b hab => ?_, fun h => by cases h⟩
          obtain ⟨ha, hb⟩ := Prod.mk.inj (Option.some.inj hab)
          subst a; subst b
          exact ⟨rfl, List.mem_cons_self, hKfree_xy, hnot⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbd_xy : HasBasicDecomp (addEdge G x y) (V \ Q) r := (hstep.mp hbd1).2
          have hrec := ih (rc + 1) (tr + bd.2.templateTrials) hxP
            (fun z hz => hys z (List.mem_cons_of_mem y hz)) (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add htr htr_step)
          refine ⟨by have := hrec.1; simp only [List.length_cons]; omega, hrec.2.1, fun a b hab => ?_, fun hnone z hz => ?_⟩
          · obtain ⟨rfl, hbm, h1, h2⟩ := hrec.2.2.1 a b hab
            exact ⟨rfl, List.mem_cons_of_mem y hbm, h1, h2⟩
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact fun ⟨_, hn⟩ => hn hbd_xy
            · exact hrec.2.2.2 hnone z hz'
  have houter : ∀ (xs : List (Fin N)) (rc tr : ℕ),
      xs.Nodup → (∀ x ∈ xs, x ∈ P) → tr ≤ rc * (6 * (2 * 5 ^ 11 - 2) * V.card) →
      let result :=  findNonBasicPortPair.outer G V Q r xs rc tr
      result.2.1 ≤ rc + xs.length * xs.length ∧
      result.2.2 ≤ result.2.1 * (6 * (2 * 5 ^ 11 - 2) * V.card) ∧
      (∀ a b, result.1 = some (a, b) → a ∈ xs ∧ b ∈ xs ∧ a ≠ b ∧
        (∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn (addEdge G a b) K) ∧
        ¬ HasBasicDecomp (addEdge G a b) (V \ Q) r) ∧
      (result.1 = none → ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
        ¬ ((∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn (addEdge G x y) K) ∧
          ¬ HasBasicDecomp (addEdge G x y) (V \ Q) r)) := by
    intro xs; induction xs with
    | nil =>
      intro rc tr _ _ htr
      simp only [findNonBasicPortPair.outer, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact ⟨le_refl _, htr, (fun _ _ h => by cases h), fun _ _ h => by simp at h⟩
    | cons x rest ih =>
      intro rc tr hnd hxs htr
      have ⟨hxnot, hnd_r⟩ := List.nodup_cons.mp hnd
      have hxP : x ∈ P := hxs x List.mem_cons_self
      unfold findNonBasicPortPair.outer
      have h1 := hinner x rest rc tr hxP (fun y hy => ⟨hxs y (List.mem_cons_of_mem x hy), fun h => hxnot (h ▸ hy)⟩) htr
      set r1 := findNonBasicPortPair.outer.inner G V Q r x rest rc tr
      simp only [List.length_cons]
      have hbound := h1.1
      cases hr1 : r1.1 with
      | some xy =>
        obtain ⟨a, b⟩ := xy
        obtain ⟨ha, hbm, hk, hnb⟩ := h1.2.2.1 a b hr1
        subst a
        refine ⟨?_, h1.2.1, fun a' b' h => ?_, fun h => by cases h⟩
        · change r1.2.1 ≤ rc + (rest.length + 1) * (rest.length + 1)
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          omega
        obtain ⟨ha, hb⟩ := Prod.mk.inj (Option.some.inj h)
        subst a'; subst b'
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem x hbm, fun heq => hxnot (heq ▸ hbm), hk, hnb⟩
      | none =>
        have hrec := ih r1.2.1 r1.2.2 hnd_r (fun u hu => hxs u (List.mem_cons_of_mem x hu)) h1.2.1
        refine ⟨?_, hrec.2.1, fun a b hab => ?_, fun hnone u hu v hv huv => ?_⟩
        · apply le_trans hrec.1
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          omega
        · obtain ⟨ha, hb, hab', hk, hnb⟩ := hrec.2.2.1 a b hab
          exact ⟨List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb, hab', hk, hnb⟩
        · rcases List.mem_cons.mp hu with hux | hu'
          · subst u
            rcases List.mem_cons.mp hv with hvx | hv'
            · exact absurd hvx.symm huv
            · exact h1.2.2.2 hr1 v hv'
          · rcases List.mem_cons.mp hv with hvx | hv'
            · subst v
              rintro ⟨hk, hnb⟩
              rw [addEdge_comm G u x] at hk hnb
              exact h1.2.2.2 hr1 u hu' ⟨hk, hnb⟩
            · exact hrec.2.2.2 hnone u hu' v hv' huv
  unfold findNonBasicPortPair
  dsimp only
  have hfin := houter (P.sort (· ≤ ·)) 0 0 (P.sort_nodup (· ≤ ·)) (fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx) (by omega)
  have hlenP : (P.sort (· ≤ ·)).length = P.card := Finset.length_sort _
  refine ⟨by have := hfin.1; rw [Nat.zero_add, hlenP] at this; exact this, hfin.2.1, ?_⟩
  change ∃ x y, (findNonBasicPortPair.outer G V Q r (P.sort (· ≤ ·)) 0 0).1 = some (x, y) ∧
    x ∈ P ∧ y ∈ P ∧ x ≠ y ∧ (∀ u ∈ V \ Q, degIn (addEdge G x y) (V \ Q) u ≤ r) ∧
    (∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn (addEdge G x y) K) ∧
    ¬ HasBasicDecomp (addEdge G x y) (V \ Q) r
  cases hres : (findNonBasicPortPair.outer G V Q r (P.sort (· ≤ ·)) 0 0).1 with
  | some xy =>
    obtain ⟨x, y⟩ := xy
    obtain ⟨hx, hy, hxy, hk, hnb⟩ := hfin.2.2.1 x y hres
    have hxP := (Finset.mem_sort (· ≤ ·)).mp hx
    have hyP := (Finset.mem_sort (· ≤ ·)).mp hy
    exact ⟨x, y, rfl, hxP, hyP, hxy, hDeg_add x hxP y hyP, hk, hnb⟩
  | none =>
    exfalso
    obtain ⟨x, hxP, y, hyP, hxy, hk, hnb⟩ := exists_nonbasic_port_pair G hr hDeg hKfree hnotbd hQV hQc hQcl hall1
    exact hfin.2.2.2 hres x ((Finset.mem_sort (· ≤ ·)).mpr hxP) y ((Finset.mem_sort (· ≤ ·)).mpr hyP) hxy ⟨hk, hnb⟩

/-- Trace the `{a, b}`-alternating path in `H` starting from `x` (`deg_{H[a,b]}(x) ≤ 1`),
stopping either at an endpoint (`deg_{H[a,b]} ≤ 1`) or right BEFORE the first vertex `w` with
`deg_{H[a,b]}(w) ≥ 3`! Returns `(traversed_list, branching_vertex_opt)`. -/
def traceKempePath (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H : Finset (Fin N)) {r : ℕ} (f : Fin N → Fin r) (a b : Fin r)
    (fuel : ℕ) (cur : Fin N) (prev : Option (Fin N)) (acc : List (Fin N)) :
    List (Fin N) × Option (Fin N) :=
  let nextCol := if f cur = a then b else a
  let nbrs := (nbrsIn G H cur).filter (fun u => f u = nextCol)
  let nexts := match prev with
    | none => nbrs
    | some p => nbrs.erase p
  match fuel, nexts.sort (· ≤ ·) with
  | 0, _ => (acc ++ [cur], none)
  | _, [] => (acc ++ [cur], none)
  | fuel' + 1, w :: _ =>
    let wNextCol := if f w = a then b else a
    let wDeg := ((nbrsIn G H w).filter (fun u => f u = wNextCol)).card
    if 3 ≤ wDeg then (acc ++ [cur], some w)
    else if w ∈ acc ∨ w = cur then (acc ++ [cur], none)
    else traceKempePath G H f a b fuel' w (some cur) (acc ++ [cur])

/-- **Kempe-Path / Branching-Vertex Port Separation (`lem:keep`, lines 2416–2441)**:
Given an equal coloring `f` of `H = V \ Q` (`Δ(G[H]) ≤ r`, `degIn G H x ≤ r - 1`, `degIn G H y ≤ r - 1`)
with `f x = f y = a` and some third vertex `z ∈ H` with `f z = c ≠ a`, deterministically produces
EITHER:
- `Sum.inl f'` where `IsNearOn G H r f'` AND `∃ u v ∈ ({x, y, z} : Finset (Fin N)), f' u ≠ f' v` (so ports are non-monochromatic and lift directly!), OR
- `Sum.inr f'` where `IsEqualOn (addEdge G x y) H r f'` (separating `f' x ≠ f' y`!). -/
def kempeSeparatePorts (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H : Finset (Fin N)) (r : ℕ) (f : Fin N → Fin r) (x y z : Fin N) :
    (Fin N → Fin r) ⊕ (Fin N → Fin r) :=
  -- First try recoloring `x` or `y` directly to a missing color in `H`!
  match (List.finRange r).find? (fun col => decide (col ≠ f x ∧ ∀ u ∈ nbrsIn G H x, f u ≠ col)) with
  | some col => Sum.inl (Function.update f x col)
  | none =>
    match (List.finRange r).find? (fun col => decide (col ≠ f y ∧ ∀ u ∈ nbrsIn G H y, f u ≠ col)) with
    | some col => Sum.inl (Function.update f y col)
    | none =>
      let a := f x
      let c := f z
      let b := ((List.finRange r).find? (fun col => decide (col ≠ a ∧ col ≠ c))).getD a
      let traceResult := traceKempePath G H f a b H.card x none []
      let path := traceResult.1
      let branchOpt := traceResult.2
      let fSw : Fin N → Fin r := fun u =>
        if u ∈ path then (if f u = a then b else a) else f u
      match branchOpt with
      | none =>
        if path.length % 2 = 0 then Sum.inr fSw else Sum.inl fSw
      | some w =>
        let d := ((List.finRange r).find? (fun col =>
          decide (col ≠ a ∧ col ≠ b ∧ ∀ u ∈ nbrsIn G H w, f u ≠ col))).getD a
        Sum.inl (Function.update fSw w d)

set_option maxHeartbeats 2400000 in
/-- Soundness of `traceKempePath` (`lem:keep` lines 2423–2436):
Starting from `x` with `deg_{H[a,b]}(x) ≤ 1`, `traceKempePath` returns `(path, branchOpt)` with:
1. `path` is a nonempty nodup alternating `a, b, a, b, ...` path in `H` starting at `x`;
2. Every vertex of `path` has `f path[i] = if i % 2 = 0 then a else b`;
3. Every `{a, b}`-neighbor of `u ∈ path` in `H \ path` MUST equal `w` (when `branchOpt = some w`),
   and NONE exist when `branchOpt = none`;
4. When `branchOpt = some w`, `w ∈ H \ path`, `f w = if path.length % 2 = 0 then a else b`, and `deg_{H[a,b]}(w) ≥ 3`! -/
lemma traceKempePath_full_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {H : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r} {a b : Fin r} {x : Fin N}
    (hab : a ≠ b) (hprop : IsProperOn G H r f)
    (hxH : x ∈ H) (hfx : f x = a)
    (hdx1 : ((nbrsIn G H x).filter (fun u => f u = b)).card ≤ 1) :
    let traceResult := traceKempePath G H f a b H.card x none []
    let path := traceResult.1
    let branchOpt := traceResult.2
    path.Nodup ∧ ∃ hlen : 1 ≤ path.length,
    (∀ u ∈ path, u ∈ H) ∧
    (path[0]'(by omega) = x) ∧
    (∀ (i : ℕ) (hi : i + 1 < path.length), G.Adj (path[i]'(by omega)) (path[i + 1]'hi)) ∧
    (∀ (i : ℕ) (hi : i < path.length), f (path[i]'hi) = if i % 2 = 0 then a else b) ∧
    (match branchOpt with
     | none => ∀ u ∈ path, ∀ v ∈ nbrsIn G H u, (f v = a ∨ f v = b) → v ∈ path
     | some w =>
       w ∈ H ∧ w ∉ path ∧
       f w = (if path.length % 2 = 0 then a else b) ∧
       3 ≤ ((nbrsIn G H w).filter (fun u => f u = (if f w = a then b else a))).card ∧
       ∀ u ∈ path, ∀ v ∈ nbrsIn G H u, (f v = a ∨ f v = b) → v ∈ path ∨ v = w) := by
  -- Keep the dependent list indices inside the predicate when rewriting a trace step.
  let resultSpec (cur : Fin N) (acc : List (Fin N)) (res : List (Fin N) × Option (Fin N)) : Prop :=
      res.1.Nodup ∧ ∃ hlen : acc.length + 1 ≤ res.1.length,
      (∀ u ∈ res.1, u ∈ H) ∧
      (∀ (i : ℕ) (hi : i < acc.length), res.1[i]'(by omega) = acc[i]'hi) ∧
      (res.1[acc.length]'(by omega) = cur) ∧
      (∀ (i : ℕ) (hi : i + 1 < res.1.length), G.Adj (res.1[i]'(by omega)) (res.1[i + 1]'hi)) ∧
      (∀ (i : ℕ) (hi : i < res.1.length), f (res.1[i]'hi) = if i % 2 = 0 then a else b) ∧
      (match res.2 with
       | none => ∀ u ∈ res.1, ∀ v ∈ nbrsIn G H u, (f v = a ∨ f v = b) → v ∈ res.1
       | some w =>
         w ∈ H ∧ w ∉ res.1 ∧
         f w = (if res.1.length % 2 = 0 then a else b) ∧
         3 ≤ ((nbrsIn G H w).filter (fun u => f u = (if f w = a then b else a))).card ∧
         ∀ u ∈ res.1, ∀ v ∈ nbrsIn G H u, (f v = a ∨ f v = b) → v ∈ res.1 ∨ v = w)
  have hgen : ∀ (fuel : ℕ) (cur : Fin N) (prev : Option (Fin N)) (acc : List (Fin N)),
      acc.length + fuel ≥ H.card →
      acc.Nodup →
      cur ∈ H → cur ∉ acc →
      (∀ u ∈ acc, u ∈ H) →
      (∀ u ∈ acc, ((nbrsIn G H u).filter (fun z => f z = (if f u = a then b else a))).card ≤ 2) →
      (∀ (i : ℕ) (hi : i + 1 < acc.length), G.Adj (acc[i]'(by omega)) (acc[i + 1]'hi)) →
      (∀ (i : ℕ) (hi : i < acc.length), f (acc[i]'hi) = if i % 2 = 0 then a else b) →
      (f cur = if acc.length % 2 = 0 then a else b) →
      (match prev with
       | none => acc = [] ∧ ((nbrsIn G H cur).filter (fun u => f u = (if f cur = a then b else a))).card ≤ 1
       | some p => 1 ≤ acc.length ∧ (∀ _h : 1 ≤ acc.length, acc[acc.length - 1]'(by omega) = p) ∧ G.Adj p cur ∧
           ((nbrsIn G H cur).filter (fun u => f u = (if f cur = a then b else a))).card ≤ 2) →
      (∀ u ∈ acc, ∀ v ∈ nbrsIn G H u, (f v = a ∨ f v = b) → v ∈ acc ∨ v = cur) →
      resultSpec cur acc (traceKempePath G H f a b fuel cur prev acc) := by
    intro fuel; induction fuel with
    | zero =>
      intro cur prev acc hfuel hnd hcurH hcurNA haccH _ _ haccF hcurF hprev hclosed
      exfalso
      have hnd1 : (acc ++ [cur]).Nodup := by
        rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton cur, fun u hu v hv h => hcurNA (by rw [List.mem_singleton.mp hv] at h; exact h ▸ hu)⟩
      have hsub : (acc ++ [cur]).toFinset ⊆ H := fun u hu => by
        rcases List.mem_append.mp (List.mem_toFinset.mp hu) with h | h
        · exact haccH u h
        · rw [List.mem_singleton.mp h]; exact hcurH
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd1, List.length_append, List.length_singleton] at hle
      omega
    | succ fuel' ih =>
      intro cur prev acc hfuel hnd hcurH hcurNA haccH haccDeg2 haccAdj haccF hcurF hprev hclosed
      let nextCol := if f cur = a then b else a
      let nbrs := (nbrsIn G H cur).filter (fun u => f u = nextCol)
      let nexts := match prev with | none => nbrs | some p => nbrs.erase p
      -- Expose just one recursive step, with both discriminants specified.
      have hstep (xs : List (Fin N)) (hs : nexts.sort (· ≤ ·) = xs) :
          traceKempePath G H f a b (fuel' + 1) cur prev acc =
          match xs with
          | [] => (acc ++ [cur], none)
          | w :: _ =>
            if 3 ≤ ((nbrsIn G H w).filter (fun u => f u = (if f w = a then b else a))).card then
              (acc ++ [cur], some w)
            else if w ∈ acc ∨ w = cur then (acc ++ [cur], none)
            else traceKempePath G H f a b fuel' w (some cur) (acc ++ [cur]) := by
        rw [traceKempePath.eq_def]
        cases prev with
        | none =>
          change ((nbrsIn G H cur).filter (fun u => f u = (if f cur = a then b else a))).sort (· ≤ ·) = xs at hs
          cases xs <;> simp only [hs]
        | some p =>
          change (((nbrsIn G H cur).filter (fun u => f u = (if f cur = a then b else a))).erase p).sort (· ≤ ·) = xs at hs
          cases xs <;> simp only [hs]
      have hcur_deg2 : ((nbrsIn G H cur).filter (fun z => f z = (if f cur = a then b else a))).card ≤ 2 := by
        cases prev with
        | none => exact le_trans hprev.2 (by decide : 1 ≤ (2 : ℕ))
        | some _ => exact hprev.2.2.2
      have hacc1Deg2 : ∀ u ∈ acc ++ [cur], ((nbrsIn G H u).filter (fun z => f z = (if f u = a then b else a))).card ≤ 2 := fun u hu => by
        rcases List.mem_append.mp hu with h | h
        · exact haccDeg2 u h
        · rw [List.mem_singleton.mp h]; exact hcur_deg2
      have hcur_ab : f cur = a ∨ f cur = b := by rw [hcurF]; split_ifs <;> simp
      have hnext_opp : ∀ v ∈ nbrsIn G H cur, (f v = a ∨ f v = b) → v ∈ nbrs := fun v hv hvab => by
        refine Finset.mem_filter.mpr ⟨hv, ?_⟩
        have hne : f cur ≠ f v := hprop cur hcurH v ((mem_nbrsIn G).mp hv).1 ((mem_nbrsIn G).mp hv).2
        rcases hcur_ab with hc | hc <;> rcases hvab with h | h
        · exact absurd (hc.trans h.symm) hne
        · simp [nextCol, hc, h]
        · simp [nextCol, hc, hab.symm, h]
        · exact absurd (hc.trans h.symm) hne
      have hnexts_le1 : nexts.card ≤ 1 := by
        cases prev with
        | none => exact hprev.2
        | some p =>
          have hp_in_nbrs : p ∈ nbrs := by
            have hp_mem : p ∈ acc := by
              rw [← hprev.2.1 hprev.1]
              exact List.getElem_mem (by have := hprev.1; omega)
            have hpH : p ∈ H := haccH p hp_mem
            have hp_ab : f p = a ∨ f p = b := by
              have hp := hprev.1
              have := haccF (acc.length - 1) (by omega); rw [hprev.2.1 hp] at this; rw [this]; split_ifs <;> simp
            exact hnext_opp p ((mem_nbrsIn G).mpr ⟨hpH, hprev.2.2.1.symm⟩) hp_ab
          have h2 : nbrs.card ≤ 2 := hprev.2.2.2
          change (nbrs.erase p).card ≤ 1
          rw [Finset.card_erase_of_mem hp_in_nbrs]
          omega
      have hnd1 : (acc ++ [cur]).Nodup := by
        rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton cur, fun u hu v hv h => hcurNA (by rw [List.mem_singleton.mp hv] at h; exact h ▸ hu)⟩
      have hacc1H : ∀ u ∈ acc ++ [cur], u ∈ H := fun u hu => by
        rcases List.mem_append.mp hu with h | h; exact haccH u h; rw [List.mem_singleton.mp h]; exact hcurH
      have hacc1Adj : ∀ (i : ℕ) (hi : i + 1 < (acc ++ [cur]).length),
          G.Adj ((acc ++ [cur])[i]'(by omega)) ((acc ++ [cur])[i + 1]'hi) := fun i hi => by
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hia : i + 1 < acc.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hia]; exact haccAdj i hia
        · have hieq : i + 1 = acc.length := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [hieq, List.getElem_singleton]
          cases hpr : prev with
          | none => rw [hpr] at hprev; rw [hprev.1] at hieq; simp at hieq
          | some p =>
            rw [hpr] at hprev
            have heqi : i = acc.length - 1 := by omega
            subst heqi; rw [hprev.2.1 hprev.1]; exact hprev.2.2.1
      have hacc1F : ∀ (i : ℕ) (hi : i < (acc ++ [cur]).length),
          f ((acc ++ [cur])[i]'hi) = if i % 2 = 0 then a else b := fun i hi => by
        by_cases hia : i < acc.length
        · rw [List.getElem_append_left hia]; exact haccF i hia
        · have hieq : i = acc.length := by simp at hi; omega
          subst hieq; simp [hcurF]
      have hprev_in_acc : ∀ p, prev = some p → p ∈ acc := fun p hp => by
        subst prev
        rw [← hprev.2.1 hprev.1]
        exact List.getElem_mem (by have := hprev.1; omega)
      cases hs : nexts.sort (· ≤ ·) with
      | nil =>
        rw [hstep [] hs]
        have hemp : nexts = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
          have hm := (Finset.mem_sort (· ≤ ·)).mpr hu; rw [hs] at hm; simp at hm
        refine ⟨hnd1, by simp, hacc1H, fun i hi => List.getElem_append_left hi, by simp, hacc1Adj, hacc1F, fun u hu v hv hvab => ?_⟩
        rcases List.mem_append.mp hu with hua | huc
        · rcases hclosed u hua v hv hvab with h | rfl
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ List.mem_cons_self
        · rw [List.mem_singleton.mp huc] at hv
          have hv_n : v ∈ nbrs := hnext_opp v hv hvab
          cases hpr : prev with
          | none =>
            have : v ∈ nexts := by simp [nexts, hpr, hv_n]
            rw [hemp] at this; exact absurd this (Finset.notMem_empty v)
          | some p =>
            by_cases hvp : v = p
            · exact List.mem_append_left _ (hvp ▸ hprev_in_acc p hpr)
            · have : v ∈ nexts := by simp [nexts, hpr, hvp, hv_n]
              rw [hemp] at this; exact absurd this (Finset.notMem_empty v)
      | cons w ws =>
        rw [hstep (w :: ws) hs]
        dsimp only
        have hw_nexts : w ∈ nexts := (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
        have hnexts_eq : nexts = {w} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw_nexts) (by simp; exact hnexts_le1)).symm
        have hw_nbrs : w ∈ nbrs := by
          cases hpr : prev with
          | none => simpa [nexts, hpr] using hw_nexts
          | some p => simp only [nexts, hpr] at hw_nexts; exact Finset.mem_of_mem_erase hw_nexts
        have ⟨hw_nb, hfw_eq⟩ := Finset.mem_filter.mp hw_nbrs
        have ⟨hwH, hcurw⟩ := (mem_nbrsIn G).mp hw_nb
        have hfw_par : f w = if (acc ++ [cur]).length % 2 = 0 then a else b := by
          simp only [List.length_append, List.length_singleton]
          rw [hfw_eq]; simp only [nextCol, hcurF]
          by_cases hev : acc.length % 2 = 0
          · have hodd : (acc.length + 1) % 2 ≠ 0 := by omega
            simp [hev, hodd]
          · have hev1 : (acc.length + 1) % 2 = 0 := by omega
            simp [hev, hev1, hab.symm]
        have hclosed1 : ∀ u ∈ acc ++ [cur], ∀ v ∈ nbrsIn G H u, (f v = a ∨ f v = b) → v ∈ acc ++ [cur] ∨ v = w := by
          intro u hu v hv hvab
          rcases List.mem_append.mp hu with hua | huc
          · rcases hclosed u hua v hv hvab with h | rfl
            · exact Or.inl (List.mem_append_left _ h)
            · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
          · rw [List.mem_singleton.mp huc] at hv
            have hv_n : v ∈ nbrs := hnext_opp v hv hvab
            cases hpr : prev with
            | none =>
              have : v ∈ nexts := by simp [nexts, hpr, hv_n]
              rw [hnexts_eq, Finset.mem_singleton] at this; exact Or.inr this
            | some p =>
              by_cases hvp : v = p
              · exact Or.inl (List.mem_append_left _ (hvp ▸ hprev_in_acc p hpr))
              · have : v ∈ nexts := by simp [nexts, hpr, hvp, hv_n]
                rw [hnexts_eq, Finset.mem_singleton] at this; exact Or.inr this
        -- A repeated vertex closes the path. A branching vertex cannot already be on it.
        set wDeg := ((nbrsIn G H w).filter (fun u => f u = (if f w = a then b else a))).card
        by_cases hbr : 3 ≤ wDeg
        · rw [ite_eq_left hbr]
          have hwNot1 : w ∉ acc ++ [cur] := fun hm => by
            have := hacc1Deg2 w hm; unfold wDeg at hbr; omega
          exact ⟨hnd1, by simp, hacc1H, fun i hi => List.getElem_append_left hi, by simp, hacc1Adj, hacc1F, hwH, hwNot1, hfw_par, hbr, hclosed1⟩
        · rw [ite_eq_right hbr]
          by_cases hwin : w ∈ acc ∨ w = cur
          · rw [ite_eq_left hwin]
            have hw_in1 : w ∈ acc ++ [cur] := by
              rcases hwin with h | rfl
              · exact List.mem_append_left _ h
              · exact List.mem_append_right _ List.mem_cons_self
            refine ⟨hnd1, by simp, hacc1H, fun i hi => List.getElem_append_left hi, by simp, hacc1Adj, hacc1F, fun u hu v hv hvab => ?_⟩
            rcases hclosed1 u hu v hv hvab with h | rfl
            · exact h
            · exact hw_in1
          · rw [ite_eq_right hwin]
            push Not at hwin
            have hwNot1 : w ∉ acc ++ [cur] := fun hm => by
              rcases List.mem_append.mp hm with h | h
              · exact hwin.1 h
              · exact hwin.2 (List.mem_singleton.mp h)
            have hlow : wDeg ≤ 2 := by omega
            have hrec := ih w (some cur) (acc ++ [cur])
              (by rw [List.length_append, List.length_singleton]; omega) hnd1 hwH hwNot1
              hacc1H hacc1Deg2 hacc1Adj hacc1F hfw_par
              ⟨by simp, fun _ => by simp, hcurw, hlow⟩ hclosed1
            obtain ⟨hnd', hlen', hsub', hpref', _, hadj', hcol', hend'⟩ := hrec
            refine ⟨hnd', by simp only [List.length_append, List.length_singleton] at hlen'; omega,
                    hsub', fun i hi => ?_, ?_, hadj', hcol', hend'⟩
            · have h1 := hpref' i (by rw [List.length_append, List.length_singleton]; omega)
              rwa [List.getElem_append_left hi] at h1
            · have h1 := hpref' acc.length (by simp)
              simpa using h1
  have h0 := hgen H.card x none [] (by simp) List.nodup_nil hxH (by simp) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ hi => by simp at hi) (fun _ hi => by simp at hi)
    (by simp [hfx]) ⟨rfl, by simpa [hfx] using hdx1⟩ (fun _ h => by simp at h)
  obtain ⟨hnd, hlen, hsub, _, hfirst, hadj, hcol, hend⟩ := h0
  exact ⟨hnd, hlen, hsub, hfirst, hadj, hcol, hend⟩

-- Each extra vertex cancels the previous endpoint's contribution to the class counts.
private lemma alternating_balance {r : ℕ} {a b : Fin r} (hab : a ≠ b)
    (f g : Fin N → Fin r) (p : List (Fin N)) (hnd : p.Nodup)
    (hc : ∀ (i : ℕ) (hi : i < p.length), f (p[i]'hi) = if i % 2 = 0 then a else b)
    (hsw : ∀ u ∈ p, g u = if f u = a then b else a) (j : Fin r) :
    (colorClassOn p.toFinset g j).card + (if a = j then 1 else 0) =
      (colorClassOn p.toFinset f j).card +
        (if (if p.length % 2 = 0 then a else b) = j then 1 else 0) := by
  induction p using List.reverseRecOn with
  | nil => simp [colorClassOn]
  | append_singleton p u ih =>
    have ⟨hndp, _, hdisj⟩ := List.nodup_append.mp hnd
    have hnot : u ∉ p.toFinset := fun hu =>
      hdisj u (List.mem_toFinset.mp hu) u List.mem_cons_self rfl
    have hprev := ih hndp (fun i hi => by
      have h := hc i (by rw [List.length_append, List.length_singleton]; omega)
      rwa [List.getElem_append_left hi] at h)
      (fun v hv => hsw v (List.mem_append_left _ hv))
    have hfu : f u = if p.length % 2 = 0 then a else b := by
      simpa using hc p.length (by simp)
    have hgu : g u = if (p ++ [u]).length % 2 = 0 then a else b := by
      rw [hsw u (List.mem_append_right _ List.mem_cons_self), hfu,
        List.length_append, List.length_singleton]
      by_cases he : p.length % 2 = 0
      · have ho : (p.length + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left he, ite_eq_left (show a = a from rfl), ite_eq_right ho]
      · have he' : (p.length + 1) % 2 = 0 := by omega
        rw [ite_eq_right he, ite_eq_right hab.symm, ite_eq_left he']
    have hp : (p ++ [u]).toFinset = insert u p.toFinset := by
      ext v
      rw [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert,
        List.mem_toFinset, or_comm]
    rw [hp, class_card_insert hnot g, class_card_insert hnot f, hgu, hfu,
      Nat.add_right_comm, hprev]

private lemma color_unique_of_no_missing (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {H : Finset (Fin N)} {r : ℕ} {f : Fin N → Fin r} {x : Fin N}
    (hd : degIn G H x ≤ r - 1)
    (hnone : (List.finRange r).find? (fun col =>
      decide (col ≠ f x ∧ ∀ u ∈ nbrsIn G H x, f u ≠ col)) = none) (b : Fin r) :
    ((nbrsIn G H x).filter (fun u => f u = b)).card ≤ 1 := by
  have hsub : (Finset.univ : Finset (Fin r)).erase (f x) ⊆ (nbrsIn G H x).image f := by
    intro col hcol
    by_contra hnot
    have hno : ∀ u ∈ nbrsIn G H x, f u ≠ col := fun u hu h =>
      hnot (Finset.mem_image.mpr ⟨u, hu, h⟩)
    exact List.find?_eq_none.mp hnone col (List.mem_finRange col)
      (decide_eq_true ⟨(Finset.mem_erase.mp hcol).1, hno⟩)
  have hge := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hge
  have hc : ((nbrsIn G H x).image f).card = (nbrsIn G H x).card :=
    le_antisymm Finset.card_image_le (le_trans hd hge)
  have hinj := Finset.card_image_iff.mp hc
  refine Finset.card_le_one.mpr (fun u hu v hv => ?_)
  exact hinj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1
    ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

set_option maxHeartbeats 2400000 in
/-- **Proof of `kempeSeparatePorts` (Lemma 9.4 `lem:keep`, lines 2416–2441)**! -/
theorem kempeSeparatePorts_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {H : Finset (Fin N)} {r s : ℕ} {f : Fin N → Fin r} {x y z : Fin N}
    (hr : 3 ≤ r) (hcard : H.card = r * s) (heq : IsEqualOn G H r f)
    (hDeg : ∀ u ∈ H, degIn G H u ≤ r)
    (hxH : x ∈ H) (hyH : y ∈ H) (_hzH : z ∈ H)
    (hdx : degIn G H x ≤ r - 1) (hdy : degIn G H y ≤ r - 1)
    (hxy : x ≠ y) (hfx_eq : f x = f y) (hfz_ne : f z ≠ f x) :
    match kempeSeparatePorts G H r f x y z with
    | Sum.inl f' =>
      IsNearOn G H r f' ∧ (f' x ≠ f' y ∨ f' x ≠ f' z ∨ f' y ≠ f' z)
    | Sum.inr f' =>
      IsEqualOn (addEdge G x y) H r f' := by
  unfold kempeSeparatePorts
  cases hfx_opt : (List.finRange r).find? (fun col => decide (col ≠ f x ∧ ∀ u ∈ nbrsIn G H x, f u ≠ col)) with
  | some col =>
    dsimp only
    have hcond : col ≠ f x ∧ ∀ u ∈ nbrsIn G H x, f u ≠ col := by
      simpa only [decide_eq_true_eq] using List.find?_some hfx_opt
    have hnear := isNearOn_of_single_recolor G (by omega) hcard heq hxH hcond.1
      (fun u hu hxu => hcond.2 u ((mem_nbrsIn G).mpr ⟨hu, hxu⟩))
    refine ⟨hnear, Or.inl ?_⟩
    rw [Function.update_self, Function.update_of_ne hxy.symm, ← hfx_eq]; exact hcond.1
  | none =>
    cases hfy_opt : (List.finRange r).find? (fun col => decide (col ≠ f y ∧ ∀ u ∈ nbrsIn G H y, f u ≠ col)) with
    | some col =>
      dsimp only
      have hcond : col ≠ f y ∧ ∀ u ∈ nbrsIn G H y, f u ≠ col := by
        simpa only [decide_eq_true_eq] using List.find?_some hfy_opt
      have hnear := isNearOn_of_single_recolor G (by omega) hcard heq hyH hcond.1
        (fun u hu hyu => hcond.2 u ((mem_nbrsIn G).mpr ⟨hu, hyu⟩))
      refine ⟨hnear, Or.inl ?_⟩
      rw [Function.update_of_ne hxy, Function.update_self, hfx_eq]; exact hcond.1.symm
    | none =>
      dsimp only
      set a := f x
      set c := f z
      have hac : c ≠ a := hfz_ne
      -- Since `r ≥ 3`, there exists `b ∉ {a, c}`!
      have hb_some : ∃ b : Fin r, (List.finRange r).find? (fun col => decide (col ≠ a ∧ col ≠ c)) = some b := by
        cases hfb : (List.finRange r).find? (fun col => decide (col ≠ a ∧ col ≠ c)) with
        | some b => exact ⟨b, rfl⟩
        | none =>
          exfalso
          have hsub : (Finset.univ : Finset (Fin r)) ⊆ {a, c} := fun col _ => by
            by_contra hnot
            simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; push Not at hnot
            exact List.find?_eq_none.mp hfb col (List.mem_finRange col) (decide_eq_true hnot)
          have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
          rw [Finset.card_univ, Fintype.card_fin] at hle; omega
      obtain ⟨b, hb_find⟩ := hb_some
      have hb_cond : b ≠ a ∧ b ≠ c := by
        simpa only [decide_eq_true_eq] using List.find?_some hb_find
      have hba : b ≠ a := hb_cond.1
      have hbc : b ≠ c := hb_cond.2
      have hbeq : ((List.finRange r).find? (fun col => decide (col ≠ a ∧ col ≠ c))).getD a = b := by
        rewrite [hb_find]; rfl
      have hdx_b := color_unique_of_no_missing G (f := f) hdx hfx_opt b
      rw [hbeq]
      have htk := traceKempePath_full_spec G hba.symm heq.1 hxH rfl hdx_b
      dsimp only at htk
      set tr := traceKempePath G H f a b H.card x none []
      set path := tr.1
      set branchOpt := tr.2
      obtain ⟨hpnd, hp1, hpH, hp0, hpAdj, hpF, hbr_spec⟩ := htk
      set fSw : Fin N → Fin r := fun u => if u ∈ path then (if f u = a then b else a) else f u
      have hx_in_p : x ∈ path := by
        rw [← hp0]
        exact List.getElem_mem (l := path) (n := 0) hp1
      have hz_not_p : z ∉ path := fun hzP => by
        obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hzP
        have h1 := hpF i hi; rw [hzi] at h1
        split_ifs at h1
        · exact hac h1
        · exact hbc.symm h1
      have hflip (u : Fin N) (hu : u ∈ path) : fSw u = if f u = a then b else a := by
        unfold fSw
        rw [ite_eq_left hu]
      have hoff (u : Fin N) (hu : u ∉ path) : fSw u = f u := by
        unfold fSw
        rw [ite_eq_right hu]
      have hswX : fSw x = b := by
        rw [hflip x hx_in_p, ite_eq_left (show f x = a from rfl)]
      have hswZ : fSw z = c := hoff z hz_not_p
      have hfSw_cc (j : Fin r) : (colorClassOn H fSw j).card + (if a = j then 1 else 0) =
          s + (if (if path.length % 2 = 0 then a else b) = j then 1 else 0) := by
        have hpSub : path.toFinset ⊆ H := fun u hu => hpH u (List.mem_toFinset.mp hu)
        have hout : colorClassOn (H \ path.toFinset) fSw j = colorClassOn (H \ path.toFinset) f j := by
          unfold colorClassOn
          apply Finset.filter_congr
          intro u hu
          rw [hoff u (fun hm => (Finset.mem_sdiff.mp hu).2 (List.mem_toFinset.mpr hm))]
        have heqj := equalOn_class_card (by omega : 1 ≤ r) hcard heq j
        have hbal := alternating_balance hba.symm f fSw path hpnd hpF hflip j
        rw [class_card_split hpSub fSw, hout, Nat.add_assoc, hbal,
          ← Nat.add_assoc, ← class_card_split hpSub f, heqj]
      have hclosed : ∀ u ∈ path, ∀ v ∈ nbrsIn G H u, (f v = a ∨ f v = b) →
          (∀ w, branchOpt = some w → v ≠ w) → v ∈ path := by
        intro u hu v hv hvab hne
        cases hbo : branchOpt with
        | none =>
          rw [hbo] at hbr_spec
          exact hbr_spec u hu v hv hvab
        | some w =>
          rw [hbo] at hbr_spec
          exact (hbr_spec.2.2.2.2 u hu v hv hvab).resolve_right (hne w hbo)
      have hpathCols (u : Fin N) (hu : u ∈ path) : f u = a ∨ f u = b := by
        obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp hu
        rw [← h, hpF i hi]
        split_ifs <;> simp
      -- Only edges incident to the first branching vertex may need another recoloring.
      have hfSw_prop_avoid : ∀ (u v : Fin N), u ∈ H → v ∈ H → G.Adj u v →
          (∀ w, branchOpt = some w → u ≠ w ∧ v ≠ w) → fSw u ≠ fSw v := by
        intro u v hu hv huv hnow
        by_cases hup : u ∈ path <;> by_cases hvp : v ∈ path
        · rw [hflip u hup, hflip v hvp]
          have hne := heq.1 u hu v hv huv
          rcases hpathCols u hup with h1 | h1 <;> rcases hpathCols v hvp with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · rw [ite_eq_left h1, ite_eq_right (show f v ≠ a from fun h => hba (h2.symm.trans h))]
            exact hba
          · rw [ite_eq_right (show f u ≠ a from fun h => hba (h1.symm.trans h)), ite_eq_left h2]
            exact hba.symm
          · exact absurd (h1.trans h2.symm) hne
        · rw [hflip u hup, hoff v hvp]
          intro hbad
          have hvab : f v = a ∨ f v = b := by
            split_ifs at hbad
            · exact Or.inr hbad.symm
            · exact Or.inl hbad.symm
          exact hvp (hclosed u hup v ((mem_nbrsIn G).mpr ⟨hv, huv⟩) hvab
            (fun w hw => (hnow w hw).2))
        · rw [hoff u hup, hflip v hvp]
          intro hbad
          have huab : f u = a ∨ f u = b := by
            split_ifs at hbad
            · exact Or.inr hbad
            · exact Or.inl hbad
          exact hup (hclosed v hvp u ((mem_nbrsIn G).mpr ⟨hu, huv.symm⟩) huab
            (fun w hw => (hnow w hw).1))
        · rw [hoff u hup, hoff v hvp]
          exact heq.1 u hu v hv huv
      -- Now split on `branchOpt`!
      cases hbo : branchOpt with
      | none =>
        have hprop_Sw : IsProperOn G H r fSw := fun u hu v hv huv =>
          hfSw_prop_avoid u v hu hv huv (fun w h => by rw [hbo] at h; cases h)
        dsimp only
        by_cases hev : path.length % 2 = 0
        · rw [ite_eq_left hev]
          -- An internal occurrence of y would give it two distinct neighbors of color b.
          have hdy_b := color_unique_of_no_missing G (f := f) hdy hfy_opt b
          have hyNotP : y ∉ path := by
            intro hyP
            obtain ⟨i, hi, hyi⟩ := List.mem_iff_getElem.mp hyP
            have hieven : i % 2 = 0 := by
              have h1 := hpF i hi; rw [hyi, ← hfx_eq] at h1
              by_contra hodd; simp only [eq_false hodd, ↓reduceIte] at h1; exact hba h1.symm
            have hi_pos : 1 ≤ i := by
              by_contra h0; have hi0 : i = 0 := by omega
              subst hi0; exact hxy (hp0.symm.trans hyi)
            have hi_lt : i + 1 < path.length := by omega
            have hprev_lt : i - 1 < path.length := lt_of_le_of_lt (Nat.sub_le i 1) hi
            have hprev_idx : i - 1 + 1 = i := Nat.sub_add_cancel hi_pos
            have hprev_step : i - 1 + 1 < path.length := by rw [hprev_idx]; exact hi
            have h1 := hpAdj (i - 1) hprev_step
            have h2 := hpAdj i hi_lt
            have hpre_eq : path[i - 1 + 1]'hprev_step = y := by
              simpa only [hprev_idx] using hyi
            rw [hpre_eq] at h1; rw [hyi] at h2
            have hfp : f (path[i - 1]'hprev_lt) = b := by
              have := hpF (i - 1) hprev_lt; have hodd : (i - 1) % 2 ≠ 0 := by omega
              simp [hodd] at this; exact this
            have hfn : f (path[i + 1]'hi_lt) = b := by
              have := hpF (i + 1) hi_lt; have hodd : (i + 1) % 2 ≠ 0 := by omega
              simp [hodd] at this; exact this
            have hmem1 : path[i - 1]'hprev_lt ∈ (nbrsIn G H y).filter (fun u => f u = b) :=
              Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hpH _ (List.getElem_mem hprev_lt), h1.symm⟩, hfp⟩
            have hmem2 : path[i + 1]'hi_lt ∈ (nbrsIn G H y).filter (fun u => f u = b) :=
              Finset.mem_filter.mpr ⟨(mem_nbrsIn G).mpr ⟨hpH _ (List.getElem_mem hi_lt), h2⟩, hfn⟩
            have helem := Finset.card_le_one.mp hdy_b _ hmem1 _ hmem2
            have hidx : i - 1 = i + 1 := (List.Nodup.getElem_inj_iff hpnd).mp helem
            omega
          have hfSw_xy : fSw x ≠ fSw y := by
            rw [hswX, hoff y hyNotP, ← hfx_eq]
            exact hba
          have hc (j : Fin r) : (colorClassOn H fSw j).card = s := by
            have h := hfSw_cc j
            rw [ite_eq_left hev] at h
            exact Nat.add_right_cancel h
          refine ⟨fun u hu v hv huv => ?_, fun i j => (hc i).trans (hc j).symm⟩
          rcases huv with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hprop_Sw u hu v hv hG
          · exact hfSw_xy
          · exact hfSw_xy.symm
        · rw [ite_eq_right hev]
          refine ⟨near_of_balance (s := s) hprop_Sw hba.symm ?_, Or.inr (Or.inl ?_)⟩
          · intro j
            have h := hfSw_cc j
            rw [ite_eq_right hev] at h
            exact h
          · rw [hswX, hswZ]
            exact hbc
      | some w =>
        rw [hbo] at hbr_spec
        obtain ⟨hwH, hwNotP, hfw_par, hwDeg3, _⟩ := hbr_spec
        -- Since `degIn G H w ≤ r` and `≥ 3` neighbors of `w` share ONE color in `{a, b}`,
        -- at most `r - 3` OTHER neighbors of `w` exist, so at least ONE color `d ∉ {a, b}` is missing in `nbrsIn G H w`!
        have hd_some : ∃ d : Fin r, (List.finRange r).find? (fun col =>
            decide (col ≠ a ∧ col ≠ b ∧ ∀ u ∈ nbrsIn G H w, f u ≠ col)) = some d := by
          cases hfd : (List.finRange r).find? (fun col =>
              decide (col ≠ a ∧ col ≠ b ∧ ∀ u ∈ nbrsIn G H w, f u ≠ col)) with
          | some d => exact ⟨d, rfl⟩
          | none =>
            exfalso
            let opp := if f w = a then b else a
            let rest := (nbrsIn G H w).filter (fun u => f u ≠ opp)
            have hrest_le : rest.card ≤ r - 3 := by
              have hsplit : ((nbrsIn G H w).filter (fun u => f u = opp)).card + rest.card = (nbrsIn G H w).card :=
                Finset.card_filter_add_card_filter_not (s := nbrsIn G H w) (fun u => f u = opp)
              have hd := hDeg w hwH
              have hop : 3 ≤ ((nbrsIn G H w).filter (fun u => f u = opp)).card := hwDeg3
              unfold degIn at hd
              omega
            have hsub : ((Finset.univ : Finset (Fin r)).erase a).erase b ⊆ rest.image f := by
              intro col hcol
              have ⟨hcb, hcer⟩ := Finset.mem_erase.mp hcol
              have ⟨hca, _⟩ := Finset.mem_erase.mp hcer
              by_contra hnot
              have hno : ∀ u ∈ nbrsIn G H w, f u ≠ col := fun u hu heq => by
                have hu_rest : u ∈ rest := Finset.mem_filter.mpr ⟨hu, fun hopp => by
                  rw [hopp] at heq; unfold opp at heq; split_ifs at heq <;> [exact hcb heq.symm; exact hca heq.symm]⟩
                exact hnot (Finset.mem_image.mpr ⟨u, hu_rest, heq⟩)
              exact List.find?_eq_none.mp hfd col (List.mem_finRange col) (decide_eq_true ⟨hca, hcb, hno⟩)
            have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
            omega
        obtain ⟨d, hd_find⟩ := hd_some
        have hd_cond : d ≠ a ∧ d ≠ b ∧ ∀ u ∈ nbrsIn G H w, f u ≠ d := by
          simpa only [decide_eq_true_eq] using List.find?_some hd_find
        have ⟨hda, hdb, hd_miss⟩ := hd_cond
        have hdeq : ((List.finRange r).find? (fun col =>
            decide (col ≠ a ∧ col ≠ b ∧ ∀ u ∈ nbrsIn G H w, f u ≠ col))).getD a = d := by
          rewrite [hd_find]; rfl
        dsimp only
        rw [hdeq]
        let f' := Function.update fSw w d
        have hmiss (u : Fin N) (hu : u ∈ H) (hwu : G.Adj w u) : fSw u ≠ d := by
          by_cases hup : u ∈ path
          · rw [hflip u hup]
            split_ifs
            · exact hdb.symm
            · exact hda.symm
          · rw [hoff u hup]
            exact hd_miss u ((mem_nbrsIn G).mpr ⟨hu, hwu⟩)
        have hprop' : IsProperOn G H r f' := by
          intro u hu v hv huv
          unfold f'
          by_cases huw : u = w
          · subst u
            rw [Function.update_self, Function.update_of_ne (G.ne_of_adj huv).symm]
            exact (hmiss v hv huv).symm
          · by_cases hvw : v = w
            · subst v
              rw [Function.update_of_ne huw, Function.update_self]
              exact hmiss u hu huv.symm
            · rw [Function.update_of_ne huw, Function.update_of_ne hvw]
              apply hfSw_prop_avoid u v hu hv huv
              intro w' hw'
              have hw'eq : w = w' := Option.some.inj (hbo.symm.trans hw')
              subst w'
              exact ⟨huw, hvw⟩
        -- Updating w removes exactly the extra color contributed by the end of the path.
        have hfSw_w : fSw w = if path.length % 2 = 0 then a else b :=
          (hoff w hwNotP).trans hfw_par
        have hcc' (j : Fin r) : (colorClassOn H f' j).card + (if a = j then 1 else 0) =
            s + (if d = j then 1 else 0) := by
          have hupd := class_card_update hwH fSw d j
          rw [hfSw_w] at hupd
          apply Nat.add_right_cancel (m := if (if path.length % 2 = 0 then a else b) = j then 1 else 0)
          unfold f'
          rw [Nat.add_right_comm, hupd, Nat.add_right_comm, hfSw_cc j, Nat.add_right_comm]
        refine ⟨near_of_balance hprop' hda.symm hcc', Or.inr (Or.inl ?_)⟩
        have hxw : x ≠ w := fun h => hwNotP (h ▸ hx_in_p)
        rw [Function.update_of_ne hxw, hswX]
        by_cases hzw : z = w
        · rw [hzw, Function.update_self]
          exact hdb.symm
        · rw [Function.update_of_ne hzw, hswZ]
          exact hbc

end Imbalance

end KKMS
