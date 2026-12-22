module

public import KKMS.FourOreTwoPayer
public import KKMS.CompUtil

@[expose] public section

/-!
# Section 8.9 (Part 2): Three Accessible / Two Payer Classes at Five Colors (`KKMS/FiveTwoPayer.lean`)

Implements and proves completely (self-contained) Section 8.9 (`sec:twopay`) for
`(r = 5, a = 3, b = 2)` under `Δ(G[V]) ≤ 5` and `IsAdmissibleOn G V 5`:
- `TriCount5Result` & `TriState5`: unified state for both the initial target count (`W = ∅, pX = 0`)
  and the reserve-pool count (`W ≠ ∅, pS, pY, pX ≥ 2`, `|W| = pS + pY + pX - 1`, with reserve-port
  prohibitions encoded directly as `H`-edges `addEdge H pv pc` between `W` and `D' \ I`).
- `triCount5`: Rules 1A, 1B (direct or 2-step mark export), 3a (`lem_solos`), 3b (triangle deletion
  + port splicing / reserve-port prohibition + `liftTriangle`), and integer discharging failure.
- `solveThreeAccFive`: direct-donor setup (`X, Y → S`), separate trials on `X`, `Y`, and shifted
  `insert f S`, reserve pool `W` + pool test + reserve count, ruling out failure via `K_{5,5}`
  exclusion from `IsAdmissibleOn G V 5`!
-/

namespace KKMS.FiveTwoPayer

open SimpleGraph Finset RepairFour FixedBalance FourOreClean FourOreCleanTwo FourOreTwoPayer CompUtil

variable {N : ℕ}

def otherFourFin5_fn (iS : Fin 5) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  match iS with
  | 0 => (1, 2, 3, 4)
  | 1 => (0, 2, 3, 4)
  | 2 => (0, 1, 3, 4)
  | 3 => (0, 1, 2, 4)
  | 4 => (0, 1, 2, 3)

lemma otherFourFin5_fn_spec (iS : Fin 5) :
    let (iY, iX, i1, i2) := otherFourFin5_fn iS
    iS ≠ iY ∧ iS ≠ iX ∧ iS ≠ i1 ∧ iS ≠ i2 ∧
    iY ≠ iX ∧ iY ≠ i1 ∧ iY ≠ i2 ∧
    iX ≠ i1 ∧ iX ≠ i2 ∧ i1 ≠ i2 := by
  fin_cases iS <;> decide

lemma otherFourFin5 (iS : Fin 5) :
    ∃ iY iX i1 i2 : Fin 5,
      iS ≠ iY ∧ iS ≠ iX ∧ iS ≠ i1 ∧ iS ≠ i2 ∧
      iY ≠ iX ∧ iY ≠ i1 ∧ iY ≠ i2 ∧
      iX ≠ i1 ∧ iX ≠ i2 ∧ i1 ≠ i2 := by
  have h := otherFourFin5_fn_spec iS
  rcases ht : otherFourFin5_fn iS with ⟨iY, iX, i1, i2⟩
  rw [ht] at h
  exact ⟨iY, iX, i1, i2, h⟩

/-- Computable 5-part coloring helper. -/
def coloring_of_five_parts_gen_fn (A_S A_Y A_X A_1 : Finset (Fin N)) (iS iY iX i1 i2 : Fin 5) :
    Fin N → Fin 5 :=
  fun x =>
    if x ∈ A_S then iS else if x ∈ A_Y then iY else if x ∈ A_X then iX else if x ∈ A_1 then i1 else i2

/-- Spec for `coloring_of_five_parts_gen_fn`. -/
lemma coloring_of_five_parts_gen_fn_spec (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {U A_S A_Y A_X A_1 A_2 : Finset (Fin N)} {iS iY iX i1 i2 : Fin 5}
    (hSY : iS ≠ iY) (hSX : iS ≠ iX) (hS1 : iS ≠ i1) (hS2 : iS ≠ i2)
    (hYX : iY ≠ iX) (hY1 : iY ≠ i1) (hY2 : iY ≠ i2)
    (hX1 : iX ≠ i1) (hX2 : iX ≠ i2) (h12 : i1 ≠ i2)
    (hU : A_S ∪ A_Y ∪ A_X ∪ A_1 ∪ A_2 = U)
    (hDSY : Disjoint A_S A_Y) (hDSX : Disjoint A_S A_X) (hDS1 : Disjoint A_S A_1) (hDS2 : Disjoint A_S A_2)
    (hDYX : Disjoint A_Y A_X) (hDY1 : Disjoint A_Y A_1) (hDY2 : Disjoint A_Y A_2)
    (hDX1 : Disjoint A_X A_1) (hDX2 : Disjoint A_X A_2) (hD12 : Disjoint A_1 A_2)
    (hIS : IsIndep H A_S) (hIY : IsIndep H A_Y) (hIX : IsIndep H A_X) (hI1 : IsIndep H A_1) (hI2 : IsIndep H A_2) :
    let g := coloring_of_five_parts_gen_fn A_S A_Y A_X A_1 iS iY iX i1 i2
    IsProperOn H U 5 g ∧
      colorClassOn U g iS = A_S ∧ colorClassOn U g iY = A_Y ∧ colorClassOn U g iX = A_X ∧
      colorClassOn U g i1 = A_1 ∧ colorClassOn U g i2 = A_2 := by
  dsimp only
  set g := coloring_of_five_parts_gen_fn A_S A_Y A_X A_1 iS iY iX i1 i2
  have hS : colorClassOn U g iS = A_S := by
    ext x; simp only [colorClassOn, mem_filter, g, coloring_of_five_parts_gen_fn, ← hU, mem_union]
    by_cases h1 : x ∈ A_S; · simp [h1]
    · by_cases h2 : x ∈ A_Y; · simp [h1, h2, hSY.symm]
      · by_cases h3 : x ∈ A_X; · simp [h1, h2, h3, hSX.symm]
        · by_cases h4 : x ∈ A_1; · simp [h1, h2, h3, h4, hS1.symm]
          · simp [h1, h2, h3, h4, hS2.symm]
  have hY : colorClassOn U g iY = A_Y := by
    ext x; simp only [colorClassOn, mem_filter, g, coloring_of_five_parts_gen_fn, ← hU, mem_union]
    by_cases h1 : x ∈ A_S; · simp [h1, hSY, Finset.disjoint_left.mp hDSY h1]
    · by_cases h2 : x ∈ A_Y; · simp [h1, h2]
      · by_cases h3 : x ∈ A_X; · simp [h1, h2, h3, hYX.symm]
        · by_cases h4 : x ∈ A_1; · simp [h1, h2, h3, h4, hY1.symm]
          · simp [h1, h2, h3, h4, hY2.symm]
  have hX : colorClassOn U g iX = A_X := by
    ext x; simp only [colorClassOn, mem_filter, g, coloring_of_five_parts_gen_fn, ← hU, mem_union]
    by_cases h1 : x ∈ A_S; · simp [h1, hSX, Finset.disjoint_left.mp hDSX h1]
    · by_cases h2 : x ∈ A_Y; · simp [h1, h2, hYX, Finset.disjoint_left.mp hDYX h2]
      · by_cases h3 : x ∈ A_X; · simp [h1, h2, h3]
        · by_cases h4 : x ∈ A_1; · simp [h1, h2, h3, h4, hX1.symm]
          · simp [h1, h2, h3, h4, hX2.symm]
  have h1 : colorClassOn U g i1 = A_1 := by
    ext x; simp only [colorClassOn, mem_filter, g, coloring_of_five_parts_gen_fn, ← hU, mem_union]
    by_cases h1 : x ∈ A_S; · simp [h1, hS1, Finset.disjoint_left.mp hDS1 h1]
    · by_cases h2 : x ∈ A_Y; · simp [h1, h2, hY1, Finset.disjoint_left.mp hDY1 h2]
      · by_cases h3 : x ∈ A_X; · simp [h1, h2, h3, hX1, Finset.disjoint_left.mp hDX1 h3]
        · by_cases h4 : x ∈ A_1; · simp [h1, h2, h3, h4]
          · simp [h1, h2, h3, h4, h12.symm]
  have h2 : colorClassOn U g i2 = A_2 := by
    ext x; simp only [colorClassOn, mem_filter, g, coloring_of_five_parts_gen_fn, ← hU, mem_union]
    by_cases h1 : x ∈ A_S; · simp [h1, hS2, Finset.disjoint_left.mp hDS2 h1]
    · by_cases h2 : x ∈ A_Y; · simp [h1, h2, hY2, Finset.disjoint_left.mp hDY2 h2]
      · by_cases h3 : x ∈ A_X; · simp [h1, h2, h3, hX2, Finset.disjoint_left.mp hDX2 h3]
        · by_cases h4 : x ∈ A_1; · simp [h1, h2, h3, h4, h12, Finset.disjoint_left.mp hD12 h4]
          · simp [h1, h2, h3, h4]
  have hprop : IsProperOn H U 5 g := proper_of_indep_classes' H U g fun col => by
    have hcov : col = iS ∨ col = iY ∨ col = iX ∨ col = i1 ∨ col = i2 :=
      FourOreTwoPayer.fin5_cover hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 h12 col
    rcases hcov with rfl | rfl | rfl | rfl | rfl
    · rw [hS]; exact hIS
    · rw [hY]; exact hIY
    · rw [hX]; exact hIX
    · rw [h1]; exact hI1
    · rw [h2]; exact hI2
  exact ⟨hprop, hS, hY, hX, h1, h2⟩

/-- Helper: color `U = A_S ∪ A_Y ∪ A_X ∪ A_1 ∪ A_2` from 5 pairwise-disjoint `H`-independent sets. -/
lemma coloring_of_five_parts_gen (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {U A_S A_Y A_X A_1 A_2 : Finset (Fin N)} {iS iY iX i1 i2 : Fin 5}
    (hSY : iS ≠ iY) (hSX : iS ≠ iX) (hS1 : iS ≠ i1) (hS2 : iS ≠ i2)
    (hYX : iY ≠ iX) (hY1 : iY ≠ i1) (hY2 : iY ≠ i2)
    (hX1 : iX ≠ i1) (hX2 : iX ≠ i2) (h12 : i1 ≠ i2)
    (hU : A_S ∪ A_Y ∪ A_X ∪ A_1 ∪ A_2 = U)
    (hDSY : Disjoint A_S A_Y) (hDSX : Disjoint A_S A_X) (hDS1 : Disjoint A_S A_1) (hDS2 : Disjoint A_S A_2)
    (hDYX : Disjoint A_Y A_X) (hDY1 : Disjoint A_Y A_1) (hDY2 : Disjoint A_Y A_2)
    (hDX1 : Disjoint A_X A_1) (hDX2 : Disjoint A_X A_2) (hD12 : Disjoint A_1 A_2)
    (hIS : IsIndep H A_S) (hIY : IsIndep H A_Y) (hIX : IsIndep H A_X) (hI1 : IsIndep H A_1) (hI2 : IsIndep H A_2) :
    ∃ g : Fin N → Fin 5, IsProperOn H U 5 g ∧
      colorClassOn U g iS = A_S ∧ colorClassOn U g iY = A_Y ∧ colorClassOn U g iX = A_X ∧
      colorClassOn U g i1 = A_1 ∧ colorClassOn U g i2 = A_2 :=
  ⟨coloring_of_five_parts_gen_fn A_S A_Y A_X A_1 iS iY iX i1 i2,
    coloring_of_five_parts_gen_fn_spec H hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 h12
      hU hDSY hDSX hDS1 hDS2 hDYX hDY1 hDY2 hDX1 hDX2 hD12 hIS hIY hIX hI1 hI2⟩

/-- Outcome of `triCount5` on `(H, C_S, C_Y, C_X, D, W, I, q, pS, pY, pX)`:
1. **Equal**: proper 5-coloring of `H` on `U = C_S ∪ C_Y ∪ C_X ∪ D ∪ W` with `C_S ∪ C_Y` colored
   exclusively in `{iS, iY}` and class sizes `(s, s, q, q, q)`.
2. **Failure**: if `pX = 0` (`W = ∅`), `2 ≤ (C_X.filter (deg_D = 5)).card` and no payer in `D` is
   solo at any mark in `C_X`; if `2 ≤ pX`, `2 * pX + 1 ≤ I.card`! -/
def TriCount5Result (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (C_S C_Y C_X D W I : Finset (Fin N)) (s q pX : ℕ) (iS iY iX i1 i2 : Fin 5) : Prop :=
  let U := C_S ∪ C_Y ∪ C_X ∪ D ∪ W
  (∃ g : Fin N → Fin 5, IsProperOn H U 5 g ∧
    (∀ u ∈ C_S ∪ C_Y, g u = iS ∨ g u = iY) ∧
    (colorClassOn U g iS).card = s ∧
    (colorClassOn U g iY).card = s ∧
    (colorClassOn U g iX).card = q ∧
    (colorClassOn U g i1).card = q ∧
    (colorClassOn U g i2).card = q) ∨
  ((pX = 0 ∧ 2 ≤ (C_X.filter (fun c => degIn G D c = 5)).card ∧
    ∀ m ∈ C_X.filter (fun c => degIn G C_S c = 0 ∨ degIn G C_Y c = 0),
      ∀ y ∈ D, ¬ (G.Adj y m ∧ degIn G C_X y = 1)) ∨
   (2 ≤ pX ∧ 2 * pX + 1 ≤ I.card))

/-- Unified state invariant for `triCount5` (`pX = pY = 0, pS = 1, W = I = ∅` OR `pS, pY, pX ≥ 2, |W| = pS + pY + pX - 1`). -/
def TriState5 (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (V C_S C_Y C_X D W I : Finset (Fin N)) (s q pS pY pX : ℕ) : Prop :=
  C_S ⊆ V ∧ C_Y ⊆ V ∧ C_X ⊆ V ∧ D ⊆ V ∧ W ⊆ V ∧ I ⊆ D ∧
  Disjoint C_S C_Y ∧ Disjoint C_S C_X ∧ Disjoint C_S D ∧ Disjoint C_S W ∧
  Disjoint C_Y C_X ∧ Disjoint C_Y D ∧ Disjoint C_Y W ∧
  Disjoint C_X D ∧ Disjoint C_X W ∧ Disjoint D W ∧
  C_S.card + pS = s ∧ C_Y.card + pY = s ∧ C_X.card + pX = q ∧ D.card = 2 * q + 1 ∧
  W.card + 1 = pS + pY + pX ∧
  ((pX = 0 ∧ pY = 0 ∧ pS = 1 ∧ W = ∅ ∧ I = ∅ ∧
    (C_X.filter (fun c => degIn G C_S c = 0)).Nonempty ∧
    (C_Y.filter (fun c => degIn G C_S c = 0)).Nonempty) ∨
   (2 ≤ pX ∧ 2 ≤ pY ∧ 2 ≤ pS ∧ ∀ c ∈ C_X, degIn G D c ≤ 4)) ∧
  IsIndep H C_S ∧ IsIndep H C_Y ∧ IsIndep H C_X ∧ IsIndep H W ∧
  (∀ w ∈ W, ∀ u ∈ C_S ∪ C_Y ∪ C_X, ¬ H.Adj w u) ∧
  (∀ u1 u2, G.Adj u1 u2 → H.Adj u1 u2) ∧
  (∀ x ∈ C_S ∪ C_Y ∪ C_X ∪ I, ∀ y, H.Adj x y ↔ G.Adj x y) ∧
  IsBipartiteOn H D ∧
  (∀ y ∈ D, degIn H D y ≤ 2) ∧
  (∀ y ∈ I, degIn H D y = 0 ∧ degIn G C_S y = 0 ∧ degIn G C_Y y = 0 ∧ degIn G C_X y = 0) ∧
  (∀ y ∈ D \ I, 1 ≤ degIn G C_S y ∧ 1 ≤ degIn G C_Y y ∧
    degIn H C_X y + degIn H D y + degIn H W y ≤ 3)

/-- Outcome predicate for computable `triCount5_fn`. -/
def TriCount5ResultOf (G H : SimpleGraph (Fin N)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (C_S C_Y C_X D W I : Finset (Fin N)) (s q pX : ℕ) (iS iY iX i1 i2 : Fin 5) :
    Option (Fin N → Fin 5) → Prop
  | some g =>
      let U := C_S ∪ C_Y ∪ C_X ∪ D ∪ W
      IsProperOn H U 5 g ∧
        (∀ u ∈ C_S ∪ C_Y, g u = iS ∨ g u = iY) ∧
        (colorClassOn U g iS).card = s ∧
        (colorClassOn U g iY).card = s ∧
        (colorClassOn U g iX).card = q ∧
        (colorClassOn U g i1).card = q ∧
        (colorClassOn U g i2).card = q
  | none =>
      (pX = 0 ∧ 2 ≤ (C_X.filter (fun c => degIn G D c = 5)).card ∧
        ∀ m ∈ C_X.filter (fun c => degIn G C_S c = 0 ∨ degIn G C_Y c = 0),
          ∀ y ∈ D, ¬ (G.Adj y m ∧ degIn G C_X y = 1)) ∨
      (2 ≤ pX ∧ 2 * pX + 1 ≤ I.card)

/-- Computable mark-export and reserve-fill helper for `(A_S, A_Y)`. -/
def exportFill5_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C_S C_Y : Finset (Fin N)) (pS pY : ℕ) (m : Fin N) (W_rem : Finset (Fin N)) :
    Finset (Fin N) × Finset (Fin N) :=
  if degIn G C_S m = 0 then
    let W_S := takeFinset W_rem (pS - 1)
    (insert m (C_S ∪ W_S), C_Y ∪ (W_rem \ W_S))
  else if pY = 0 then
    match findFin (fun mY => mY ∈ C_Y ∧ degIn G C_S mY = 0) with
    | some ⟨mY, _⟩ => (insert mY C_S, insert m (C_Y.erase mY))
    | none => (C_S, C_Y)
  else
    let W_Y := takeFinset W_rem (pY - 1)
    (C_S ∪ (W_rem \ W_Y), insert m (C_Y ∪ W_Y))

/-- Computable direct reserve-fill helper for `(A_S, A_Y)`. -/
def directFill5_fn (C_S C_Y : Finset (Fin N)) (pS : ℕ) (W_rem : Finset (Fin N)) :
    Finset (Fin N) × Finset (Fin N) :=
  let W_S := takeFinset W_rem pS
  (C_S ∪ W_S, C_Y ∪ (W_rem \ W_S))

/-- Computable Section 8.9 local triangle-count engine at five colors (`triCount5_fn`). -/
def triCount5_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (pS pY pX : ℕ) (iS iY iX i1 i2 : Fin 5) :
    (q : ℕ) → (H : SimpleGraph (Fin N)) → [DecidableRel H.Adj] →
    Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) →
    Option (Fin N → Fin 5)
  | 0, _, _, _, _, _, _, _, _ => none
  | q + 1, H, _, C_S, C_Y, C_X, D, W, I =>
      let P := D \ I
      let Marks :=
        if pX = 0 then C_X.filter (fun c => degIn G C_S c = 0 ∨ degIn G C_Y c = 0)
        else C_X.filter (fun c => 4 ≤ degIn G D c)
      -- Rule 1A: payer `y ∈ P` misses `C_X`
      match findFin (fun y => y ∈ P ∧ degIn G C_X y = 0) with
      | some ⟨y, _⟩ =>
          let P1 := colorClassOn (D.erase y) (balanceTwo H (D.erase y) (q + 1)) 0
          if pX = 0 then
            match findFin (fun m => m ∈ C_X ∧ degIn G C_S m = 0) with
            | some ⟨m, _⟩ =>
                let p := exportFill5_fn G C_S C_Y pS pY m ∅
                some (coloring_of_five_parts_gen_fn p.1 p.2 (insert y (C_X.erase m)) P1 iS iY iX i1 i2)
            | none => none
          else
            let W_X := takeFinset (W.filter (fun w => ¬ H.Adj y w)) (pX - 1)
            let p := directFill5_fn C_S C_Y pS (W \ W_X)
            some (coloring_of_five_parts_gen_fn p.1 p.2 (insert y (C_X ∪ W_X)) P1 iS iY iX i1 i2)
      | none =>
      -- Rule 1B: solo `y ∈ P` at a mark `m ∈ Marks`
      match findFin2 (fun m y => m ∈ Marks ∧ y ∈ P ∧ G.Adj y m ∧ degIn G C_X y = 1) with
      | some ⟨(m, y), _⟩ =>
          let P1 := colorClassOn (D.erase y) (balanceTwo H (D.erase y) (q + 1)) 0
          let W_X := takeFinset (W.filter (fun w => ¬ H.Adj y w)) pX
          let p := exportFill5_fn G C_S C_Y pS pY m (W \ W_X)
          some (coloring_of_five_parts_gen_fn p.1 p.2 (insert y (C_X.erase m ∪ W_X)) P1 iS iY iX i1 i2)
      | none =>
      -- Rule 3: unmarked `c ∈ C_X \ Marks` with `deg_P(c) = 3` and `≥ 2` solos
      match findFin (fun c => c ∈ C_X \ Marks ∧ degIn G P c = 3 ∧
          2 ≤ (P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)).card) with
      | some ⟨c, _⟩ =>
          let Sc := P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)
          if ∀ a ∈ Sc, ∀ b ∈ Sc, ¬ H.Adj a b then
            match findFin2 (fun v w => v ∈ Sc ∧ w ∈ Sc ∧ v ≠ w ∧
                (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).isSome) with
            | some ⟨(v, w), _⟩ =>
                let P1 := (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).getD ∅
                if pX = 0 then
                  match findFin (fun m => m ∈ C_X ∧ degIn G C_S m = 0) with
                  | some ⟨m, _⟩ =>
                      let p := exportFill5_fn G C_S C_Y pS pY m ∅
                      some (coloring_of_five_parts_gen_fn p.1 p.2 (insert v (insert w ((C_X.erase c).erase m))) P1 iS iY iX i1 i2)
                  | none => none
                else
                  let W_X := takeFinset (W.filter (fun z => ¬ H.Adj v z ∧ ¬ H.Adj w z)) (pX - 1)
                  let p := directFill5_fn C_S C_Y pS (W \ W_X)
                  some (coloring_of_five_parts_gen_fn p.1 p.2 (insert v (insert w (C_X.erase c ∪ W_X))) P1 iS iY iX i1 i2)
            | none => none
          else
            match findFin2 (fun v w => v ∈ Sc ∧ w ∈ Sc ∧ H.Adj v w) with
            | some ⟨(v, w), _⟩ =>
                let C_X' := C_X.erase c
                let D' := (D.erase v).erase w
                let U' := C_S ∪ C_Y ∪ C_X' ∪ D' ∪ W
                let cols3 : Fin 3 → Fin 5 := fun j => match j with | 0 => iX | 1 => i1 | 2 => i2
                let subRes :=
                  match findFin (fun x => x ∈ nbrsIn H D' v), findFin (fun x => x ∈ nbrsIn H D' w) with
                  | some ⟨pv, _⟩, some ⟨pw, _⟩ =>
                      triCount5_fn G pS pY pX iS iY iX i1 i2 q (addEdge H pv pw) C_S C_Y C_X' D' W I
                  | _, _ =>
                    match findFin (fun x => x ∈ nbrsIn H D' c), findFin (fun x => x ∈ nbrsIn H W v) with
                    | some ⟨pc, _⟩, some ⟨pv, _⟩ =>
                        triCount5_fn G pS pY pX iS iY iX i1 i2 q (addEdge H pv pc) C_S C_Y C_X' D' W I
                    | _, _ =>
                      match findFin (fun x => x ∈ nbrsIn H D' c), findFin (fun x => x ∈ nbrsIn H W w) with
                      | some ⟨pc, _⟩, some ⟨pw, _⟩ =>
                          triCount5_fn G pS pY pX iS iY iX i1 i2 q (addEdge H pw pc) C_S C_Y C_X' D' W I
                      | _, _ =>
                          triCount5_fn G pS pY pX iS iY iX i1 i2 q H C_S C_Y C_X' D' W I
                match subRes with
                | some g' => some (liftTriangle_fn H U' c v w cols3 g')
                | none => none
            | none => none
      | none => none

set_option maxHeartbeats 3000000 in
/-- **Section 8.9 Local Count at Five Colors (`triCount5_fn_spec`)**:
Handles BOTH initial target count (`W = ∅, pX = 0`) and reserve count (`W ≠ ∅, pS, pY, pX ≥ 2`)
with reserve-port prohibitions `addEdge H pv pc`, `lem_solos`, `liftTriangle_fn`, and discharging! -/
theorem triCount5_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s pS pY pX : ℕ} {iS iY iX i1 i2 : Fin 5}
    (_hs : 1 ≤ s) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSY : iS ≠ iY) (hSX : iS ≠ iX) (hS1 : iS ≠ i1) (hS2 : iS ≠ i2)
    (hYX : iY ≠ iX) (hY1 : iY ≠ i1) (hY2 : iY ≠ i2)
    (hX1 : iX ≠ i1) (hX2 : iX ≠ i2) (h12 : i1 ≠ i2) :
    ∀ (q : ℕ) (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
      (C_S C_Y C_X D W I : Finset (Fin N)),
      TriState5 G H V C_S C_Y C_X D W I s q pS pY pX →
      TriCount5ResultOf G H C_S C_Y C_X D W I s q pX iS iY iX i1 i2
        (triCount5_fn G pS pY pX iS iY iX i1 i2 q H C_S C_Y C_X D W I) := by
  intro q
  induction q with
  | zero =>
    intro H _ C_S C_Y C_X D W I hSt
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCXc, _, _, hMode, _⟩ := hSt
    rcases hMode with ⟨hpX0, _, _, _, _, ⟨m, hm⟩, _⟩ | ⟨hpX2, _⟩
    · have := card_pos.mpr ⟨m, (mem_filter.mp hm).1⟩; omega
    · omega
  | succ q ih =>
    intro H _ C_S C_Y C_X D W I hSt
    obtain ⟨hCSv, hCYv, hCXv, hDv, hWv, hID,
      hDSY, hDSX, hDSD, hDSW, hDYX, hDYD, hDYW, hDXD, hDXW, hDDW,
      hCSc, hCYc, hCXc, hDc, hWc, hMode,
      hCSiH, hCYiH, hCXiH, hWiH, hWmiss, hMono, hOut, hBip, hD2, hIspec, hPspec⟩ := hSt
    set U := C_S ∪ C_Y ∪ C_X ∪ D ∪ W
    set P := D \ I
    have hH_CY : ∀ x ∈ C_Y, ∀ y, H.Adj x y ↔ G.Adj x y := fun x hx =>
      hOut x (mem_union_left _ (mem_union_left _ (mem_union_right _ hx)))
    have hH_CX : ∀ x ∈ C_X, ∀ y, H.Adj x y ↔ G.Adj x y := fun x hx =>
      hOut x (mem_union_left _ (mem_union_right _ hx))
    have hBal : ∀ D' : Finset (Fin N), D' ⊆ D → D'.card = 2 * (q + 1) →
        let P1 := colorClassOn D' (balanceTwo H D' (q + 1)) 0
        P1 ⊆ D' ∧ P1.card = q + 1 ∧ IsIndep H P1 ∧ IsIndep H (D' \ P1) := fun D' hsub hc => by
      have heq := balanceTwo_spec H hc (isBipartiteOn_subset H hsub hBip)
        (fun x hx => (degIn_mono H hsub x).trans (hD2 x (hsub hx)))
      refine ⟨filter_subset _ _,
        equalOn_class_card (by decide) hc heq 0,
        fun a ha b hb hab => heq.1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm),
        fun a ha b hb hab => ?_⟩
      have hfa : balanceTwo H D' (q + 1) a = 1 := by
        rcases fin2_cases (balanceTwo H D' (q + 1) a) with h | h
        · exact ((mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)).elim
        · exact h
      have hfb : balanceTwo H D' (q + 1) b = 1 := by
        rcases fin2_cases (balanceTwo H D' (q + 1) b) with h | h
        · exact ((mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)).elim
        · exact h
      exact heq.1 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab (hfa.trans hfb.symm)
    have hIndepUnion : ∀ {A B : Finset (Fin N)}, IsIndep H A → IsIndep H B →
        (∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) → IsIndep H (A ∪ B) := fun hA hB hAB x hx y hy hxy => by
      rcases mem_union.mp hx with h1 | h2 <;> rcases mem_union.mp hy with h3 | h4
      · exact hA x h1 y h3 hxy
      · exact hAB x h1 y h4 hxy
      · exact hAB y h3 x h2 hxy.symm
      · exact hB x h2 y h4 hxy
    -- Helper: assemble Equal 5-coloring from 5 parts covering `U` with `C_S ∪ C_Y ⊆ A_S ∪ A_Y`!
    have hFinish : ∀ {A_S A_Y A_X A_1 A_2 : Finset (Fin N)},
        A_S ∪ A_Y ∪ A_X ∪ A_1 ∪ A_2 = U →
        C_S ∪ C_Y ⊆ A_S ∪ A_Y →
        Disjoint A_S A_Y → Disjoint A_S A_X → Disjoint A_S A_1 → Disjoint A_S A_2 →
        Disjoint A_Y A_X → Disjoint A_Y A_1 → Disjoint A_Y A_2 →
        Disjoint A_X A_1 → Disjoint A_X A_2 → Disjoint A_1 A_2 →
        IsIndep H A_S → IsIndep H A_Y → IsIndep H A_X → IsIndep H A_1 → IsIndep H A_2 →
        A_S.card = s → A_Y.card = s → A_X.card = q + 1 → A_1.card = q + 1 → A_2.card = q + 1 →
        TriCount5ResultOf G H C_S C_Y C_X D W I s (q + 1) pX iS iY iX i1 i2
          (some (coloring_of_five_parts_gen_fn A_S A_Y A_X A_1 iS iY iX i1 i2)) := by
      intro A_S A_Y A_X A_1 A_2 hCov hSYsub dSY dSX dS1 dS2 dYX dY1 dY2 dX1 dX2 d12 iAS iAY iAX iA1 iA2 cS cY cX c1 c2
      have ⟨hgP, hS', hY', hX', h1', h2'⟩ := coloring_of_five_parts_gen_fn_spec H hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 h12
        hCov dSY dSX dS1 dS2 dYX dY1 dY2 dX1 dX2 d12 iAS iAY iAX iA1 iA2
      refine ⟨hgP, fun u hu => ?_, by rw [hS']; exact cS, by rw [hY']; exact cY,
        by rw [hX']; exact cX, by rw [h1']; exact c1, by rw [h2']; exact c2⟩
      rcases mem_union.mp (hSYsub hu) with huS | huY
      · have h1 : u ∈ colorClassOn U (coloring_of_five_parts_gen_fn A_S A_Y A_X A_1 iS iY iX i1 i2) iS := hS'.symm ▸ huS
        exact Or.inl (mem_filter.mp h1).2
      · have h1 : u ∈ colorClassOn U (coloring_of_five_parts_gen_fn A_S A_Y A_X A_1 iS iY iX i1 i2) iY := hY'.symm ▸ huY
        exact Or.inr (mem_filter.mp h1).2
    -- Helper: spec of `exportFill5_fn`!
    have hExportFill : ∀ (m : Fin N) (hmCX : m ∈ C_X) (hmMiss : degIn G C_S m = 0 ∨ degIn G C_Y m = 0)
        (W_rem : Finset (Fin N)) (hWremSub : W_rem ⊆ W) (hWremCard : W_rem.card + 1 = pS + pY),
        let p := exportFill5_fn G C_S C_Y pS pY m W_rem
        p.1 ∪ p.2 = insert m (C_S ∪ C_Y ∪ W_rem) ∧
        Disjoint p.1 p.2 ∧ IsIndep H p.1 ∧ IsIndep H p.2 ∧ p.1.card = s ∧ p.2.card = s := by
      intro m hmCX hmMiss W_rem hWremSub hWremCard
      dsimp only; unfold exportFill5_fn
      have hmNotS : m ∉ C_S := Finset.disjoint_right.mp hDSX hmCX
      have hmNotY : m ∉ C_Y := Finset.disjoint_right.mp hDYX hmCX
      have hmNotW : m ∉ W_rem := fun h => Finset.disjoint_left.mp hDXW hmCX (hWremSub h)
      by_cases hmMissS : degIn G C_S m = 0
      · rw [ite_eq_left hmMissS]
        have hpSge1 : 1 ≤ pS := by rcases hMode with ⟨_, _, h1, _⟩ | ⟨_, _, h2, _⟩ <;> omega
        set W_S := takeFinset W_rem (pS - 1)
        have hWSsub : W_S ⊆ W_rem := takeFinset_subset _ _
        have hWSc : W_S.card = pS - 1 := takeFinset_card (by omega : pS - 1 ≤ W_rem.card)
        set W_Y := W_rem \ W_S
        have hW_S_W : W_S ⊆ W := Subset.trans hWSsub hWremSub
        have hW_Y_W : W_Y ⊆ W := Subset.trans sdiff_subset hWremSub
        have hWYc : W_Y.card = pY := by rw [card_sdiff_of_subset hWSsub, hWSc]; omega
        set A_S := insert m (C_S ∪ W_S)
        set A_Y := C_Y ∪ W_Y
        have hASi : IsIndep H A_S := fun a ha b hb hab => by
          rcases mem_insert.mp ha with ham | ha1 <;> rcases mem_insert.mp hb with hbm | hb1
          · rw [ham, hbm] at hab; exact H.loopless.irrefl _ hab
          · rw [ham] at hab
            rcases mem_union.mp hb1 with hbS | hbW
            · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hbS, (hH_CX m hmCX b).mp hab⟩⟩; unfold degIn at hmMissS; omega
            · exact hWmiss b (hW_S_W hbW) m (mem_union_right _ hmCX) hab.symm
          · rw [hbm] at hab
            rcases mem_union.mp ha1 with haS | haW
            · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨haS, (hH_CX m hmCX a).mp hab.symm⟩⟩; unfold degIn at hmMissS; omega
            · exact hWmiss a (hW_S_W haW) m (mem_union_right _ hmCX) hab
          · exact hIndepUnion hCSiH (fun u hu v hv => hWiH u (hW_S_W hu) v (hW_S_W hv))
              (fun u hu v hv h => hWmiss v (hW_S_W hv) u (mem_union_left _ (mem_union_left _ hu)) h.symm) a ha1 b hb1 hab
        have hAYi : IsIndep H A_Y := hIndepUnion hCYiH (fun u hu v hv => hWiH u (hW_Y_W hu) v (hW_Y_W hv))
          (fun u hu v hv h => hWmiss v (hW_Y_W hv) u (mem_union_left _ (mem_union_right _ hu)) h.symm)
        refine ⟨?_, ?_, hASi, hAYi, ?_, ?_⟩
        · ext x; simp only [mem_union, mem_insert, mem_sdiff]
          constructor
          · rintro ((rfl | (h1 | h2)) | (h1 | ⟨h2, _⟩))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inl h1))
            · exact Or.inr (Or.inr (hWSsub h2))
            · exact Or.inr (Or.inl (Or.inr h1))
            · exact Or.inr (Or.inr h2)
          · rintro (rfl | ((h1 | h2) | h3))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl h1))
            · exact Or.inr (Or.inl h2)
            · by_cases h : x ∈ W_S; exact Or.inl (Or.inr (Or.inr h)); exact Or.inr (Or.inr ⟨h3, h⟩)
        · exact Finset.disjoint_left.mpr fun x h1 h2 => by
            simp only [mem_insert, mem_union] at h1 h2
            rcases h1 with rfl | (hS | hW) <;> rcases h2 with hY | hWY
            · exact hmNotY hY
            · exact hmNotW (mem_sdiff.mp hWY).1
            · exact Finset.disjoint_left.mp hDSY hS hY
            · exact Finset.disjoint_left.mp hDSW hS (hW_Y_W hWY)
            · exact Finset.disjoint_right.mp hDYW (hW_S_W hW) hY
            · exact (mem_sdiff.mp hWY).2 hW
        · have hmN : m ∉ C_S ∪ W_S := by simp only [mem_union]; rintro (h | h); exact hmNotS h; exact hmNotW (hWSsub h)
          rw [card_insert_of_notMem hmN, card_union_of_disjoint (Disjoint.mono_right hW_S_W hDSW), hWSc]; omega
        · rw [card_union_of_disjoint (Disjoint.mono_right hW_Y_W hDYW), hWYc]; exact hCYc
      · rw [ite_eq_right hmMissS]
        have hmMissY : degIn G C_Y m = 0 := hmMiss.resolve_left hmMissS
        rcases hMode with ⟨hpX0, hpY0, hpS1, hW0, _, _, ⟨mY0, hmY0⟩⟩ | ⟨_, hpY2, hpS2, _⟩
        · rw [ite_eq_left hpY0]
          cases hfmY : findFin (fun mY => mY ∈ C_Y ∧ degIn G C_S mY = 0) with
          | none =>
              exfalso; exact (findFin_eq_none_iff _).mp hfmY mY0 (mem_filter.mp hmY0)
          | some wY =>
              obtain ⟨mY, hmYCY, hmYMissS⟩ := wY
              dsimp only
              have hWrem0 : W_rem = ∅ := subset_empty.mp (hW0 ▸ hWremSub)
              set A_S := insert mY C_S
              set A_Y := insert m (C_Y.erase mY)
              have hmYNotS : mY ∉ C_S := Finset.disjoint_right.mp hDSY hmYCY
              have hmNotYer : m ∉ C_Y.erase mY := fun h => hmNotY (mem_of_mem_erase h)
              have hASi : IsIndep H A_S := fun a ha b hb hab => by
                rcases mem_insert.mp ha with haY | ha' <;> rcases mem_insert.mp hb with hbY | hb'
                · rw [haY, hbY] at hab; exact H.loopless.irrefl _ hab
                · rw [haY] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', (hH_CY mY hmYCY b).mp hab⟩⟩; unfold degIn at hmYMissS; omega
                · rw [hbY] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', (hH_CY mY hmYCY a).mp hab.symm⟩⟩; unfold degIn at hmYMissS; omega
                · exact hCSiH a ha' b hb' hab
              have hAYi : IsIndep H A_Y := fun a ha b hb hab => by
                rcases mem_insert.mp ha with ham | ha' <;> rcases mem_insert.mp hb with hbm | hb'
                · rw [ham, hbm] at hab; exact H.loopless.irrefl _ hab
                · rw [ham] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hb', (hH_CX m hmCX b).mp hab⟩⟩; unfold degIn at hmMissY; omega
                · rw [hbm] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ha', (hH_CX m hmCX a).mp hab.symm⟩⟩; unfold degIn at hmMissY; omega
                · exact hCYiH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
              refine ⟨?_, ?_, hASi, hAYi, ?_, ?_⟩
              · dsimp only [A_S, A_Y]; rw [hWrem0, union_empty]; ext x; simp only [mem_union, mem_insert, mem_erase]
                by_cases hxY : x = mY; · subst x; simp [hmYCY]
                · by_cases hxm : x = m; · subst x; simp
                  · simp [hxY, hxm]
              · exact Finset.disjoint_left.mpr fun x h1 h2 => by
                  rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hY
                  · exact hmNotY hmYCY
                  · exact (mem_erase.mp hY).1 rfl
                  · exact hmNotS hS
                  · exact Finset.disjoint_left.mp hDSY hS (mem_of_mem_erase hY)
              · rw [card_insert_of_notMem hmYNotS]; omega
              · rw [card_insert_of_notMem hmNotYer, card_erase_of_mem hmYCY]; omega
        · rw [ite_eq_right (by omega : pY ≠ 0)]
          set W_Y := takeFinset W_rem (pY - 1)
          have hWYsub : W_Y ⊆ W_rem := takeFinset_subset _ _
          have hWYc : W_Y.card = pY - 1 := takeFinset_card (by omega : pY - 1 ≤ W_rem.card)
          set W_S := W_rem \ W_Y
          have hW_Y_W : W_Y ⊆ W := Subset.trans hWYsub hWremSub
          have hW_S_W : W_S ⊆ W := Subset.trans sdiff_subset hWremSub
          have hWSc : W_S.card = pS := by rw [card_sdiff_of_subset hWYsub, hWYc]; omega
          set A_S := C_S ∪ W_S
          set A_Y := insert m (C_Y ∪ W_Y)
          have hASi : IsIndep H A_S := hIndepUnion hCSiH (fun u hu v hv => hWiH u (hW_S_W hu) v (hW_S_W hv))
            (fun u hu v hv h => hWmiss v (hW_S_W hv) u (mem_union_left _ (mem_union_left _ hu)) h.symm)
          have hAYi : IsIndep H A_Y := fun a ha b hb hab => by
            rcases mem_insert.mp ha with ham | ha1 <;> rcases mem_insert.mp hb with hbm | hb1
            · rw [ham, hbm] at hab; exact H.loopless.irrefl _ hab
            · rw [ham] at hab
              rcases mem_union.mp hb1 with hbY | hbW
              · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hbY, (hH_CX m hmCX b).mp hab⟩⟩; unfold degIn at hmMissY; omega
              · exact hWmiss b (hW_Y_W hbW) m (mem_union_right _ hmCX) hab.symm
            · rw [hbm] at hab
              rcases mem_union.mp ha1 with haY | haW
              · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨haY, (hH_CX m hmCX a).mp hab.symm⟩⟩; unfold degIn at hmMissY; omega
              · exact hWmiss a (hW_Y_W haW) m (mem_union_right _ hmCX) hab
            · exact hIndepUnion hCYiH (fun u hu v hv => hWiH u (hW_Y_W hu) v (hW_Y_W hv))
                (fun u hu v hv h => hWmiss v (hW_Y_W hv) u (mem_union_left _ (mem_union_right _ hu)) h.symm) a ha1 b hb1 hab
          refine ⟨?_, ?_, hASi, hAYi, ?_, ?_⟩
          · ext x; simp only [mem_union, mem_insert, mem_sdiff]
            constructor
            · rintro ((h1 | ⟨h2, _⟩) | (rfl | (h1 | h2)))
              · exact Or.inr (Or.inl (Or.inl h1))
              · exact Or.inr (Or.inr h2)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl (Or.inr h1))
              · exact Or.inr (Or.inr (hWYsub h2))
            · rintro (rfl | ((h1 | h2) | h3))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl (Or.inl h1)
              · exact Or.inr (Or.inr (Or.inl h2))
              · by_cases h : x ∈ W_Y; exact Or.inr (Or.inr (Or.inr h)); exact Or.inl (Or.inr ⟨h3, h⟩)
          · exact Finset.disjoint_left.mpr fun x h1 h2 => by
              simp only [mem_union, mem_insert] at h1 h2
              rcases h1 with hS | hWS <;> rcases h2 with rfl | (hY | hWY)
              · exact hmNotS hS
              · exact Finset.disjoint_left.mp hDSY hS hY
              · exact Finset.disjoint_left.mp hDSW hS (hW_Y_W hWY)
              · exact hmNotW (mem_sdiff.mp hWS).1
              · exact Finset.disjoint_right.mp hDYW (hW_S_W hWS) hY
              · exact (mem_sdiff.mp hWS).2 hWY
          · rw [card_union_of_disjoint (Disjoint.mono_right hW_S_W hDSW), hWSc]; exact hCSc
          · have hmN : m ∉ C_Y ∪ W_Y := by simp only [mem_union]; rintro (h | h); exact hmNotY h; exact hmNotW (hWYsub h)
            rw [card_insert_of_notMem hmN, card_union_of_disjoint (Disjoint.mono_right hW_Y_W hDYW), hWYc]; omega
    -- Helper: spec of `directFill5_fn`!
    have hDirectFill : ∀ (W_rem : Finset (Fin N)) (hWremSub : W_rem ⊆ W) (hWremCard : W_rem.card = pS + pY),
        let p := directFill5_fn C_S C_Y pS W_rem
        p.1 ∪ p.2 = C_S ∪ C_Y ∪ W_rem ∧
        Disjoint p.1 p.2 ∧ IsIndep H p.1 ∧ IsIndep H p.2 ∧ p.1.card = s ∧ p.2.card = s := by
      intro W_rem hWremSub hWremCard
      dsimp only; unfold directFill5_fn
      set W_S := takeFinset W_rem pS
      have hWSsub : W_S ⊆ W_rem := takeFinset_subset _ _
      have hWSc : W_S.card = pS := takeFinset_card (by omega : pS ≤ W_rem.card)
      set W_Y := W_rem \ W_S
      have hW_S_W : W_S ⊆ W := Subset.trans hWSsub hWremSub
      have hW_Y_W : W_Y ⊆ W := Subset.trans sdiff_subset hWremSub
      have hWYc : W_Y.card = pY := by rw [card_sdiff_of_subset hWSsub, hWSc]; omega
      refine ⟨?_, ?_,
        hIndepUnion hCSiH (fun u hu v hv => hWiH u (hW_S_W hu) v (hW_S_W hv))
          (fun u hu v hv h => hWmiss v (hW_S_W hv) u (mem_union_left _ (mem_union_left _ hu)) h.symm),
        hIndepUnion hCYiH (fun u hu v hv => hWiH u (hW_Y_W hu) v (hW_Y_W hv))
          (fun u hu v hv h => hWmiss v (hW_Y_W hv) u (mem_union_left _ (mem_union_right _ hu)) h.symm),
        by rw [card_union_of_disjoint (Disjoint.mono_right hW_S_W hDSW), hWSc]; exact hCSc,
        by rw [card_union_of_disjoint (Disjoint.mono_right hW_Y_W hDYW), hWYc]; exact hCYc⟩
      · ext x; simp only [mem_union, mem_sdiff]
        constructor
        · rintro ((h1 | h2) | (h1 | ⟨h2, _⟩))
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (hWSsub h2)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
        · rintro ((h1 | h2) | h3)
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h2)
          · by_cases h : x ∈ W_S; exact Or.inl (Or.inr h); exact Or.inr (Or.inr ⟨h3, h⟩)
      · exact Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_union.mp h1 with hS | hWS <;> rcases mem_union.mp h2 with hY | hWY
          · exact Finset.disjoint_left.mp hDSY hS hY
          · exact Finset.disjoint_left.mp hDSW hS (hW_Y_W hWY)
          · exact Finset.disjoint_right.mp hDYW (hW_S_W hWS) hY
          · exact (mem_sdiff.mp hWY).2 hWS
    -- Unfold one step of `triCount5_fn`!
    unfold triCount5_fn
    dsimp only
    -- ==================== RULE 1A: PAYER `y ∈ P` MISSES `C_X`! ====================
    cases hR1A : findFin (fun y => y ∈ P ∧ degIn G C_X y = 0) with
    | some wy =>
      obtain ⟨y, hyP, hyMiss⟩ := wy
      dsimp only
      have hyD : y ∈ D := (mem_sdiff.mp hyP).1
      have hD'c : (D.erase y).card = 2 * (q + 1) := by rw [card_erase_of_mem hyD, hDc]; omega
      set P1 := colorClassOn (D.erase y) (balanceTwo H (D.erase y) (q + 1)) 0
      have ⟨hP1sub, hP1c, hP1i, hP2i⟩ := hBal (D.erase y) (erase_subset _ _) hD'c
      set P2 := (D.erase y) \ P1
      have hP2c : P2.card = q + 1 := by rw [card_sdiff_of_subset hP1sub, hD'c, hP1c]; omega
      rcases hMode with ⟨hpX0, hpY0, hpS1, hW0, _, ⟨m0, hm0⟩, _⟩ | ⟨hpX2, hpY2, hpS2, _⟩
      · rw [ite_eq_left hpX0]
        cases hfm : findFin (fun m => m ∈ C_X ∧ degIn G C_S m = 0) with
        | none => exfalso; exact (findFin_eq_none_iff _).mp hfm m0 (mem_filter.mp hm0)
        | some wm =>
          obtain ⟨m, hmCX, hmMissS⟩ := wm
          dsimp only
          have ⟨hASYeq, hDSY', hASi, hAYi, hASc, hAYc⟩ :=
            hExportFill m hmCX (Or.inl hmMissS) ∅ (empty_subset _) (by simp [hpS1, hpY0])
          set A_S := (exportFill5_fn G C_S C_Y pS pY m ∅).1
          set A_Y := (exportFill5_fn G C_S C_Y pS pY m ∅).2
          set A_X := insert y (C_X.erase m)
          have hAXi : IsIndep H A_X := fun a ha b hb hab => by
            rcases mem_insert.mp ha with hay | ha' <;> rcases mem_insert.mp hb with hby | hb'
            · rw [hay, hby] at hab; exact H.loopless.irrefl _ hab
            · rw [hay] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hb', ((hH_CX b (mem_of_mem_erase hb') y).mp hab.symm).symm⟩⟩; unfold degIn at hyMiss; omega
            · rw [hby] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ha', ((hH_CX a (mem_of_mem_erase ha') y).mp hab).symm⟩⟩; unfold degIn at hyMiss; omega
            · exact hCXiH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
          have hCov : A_S ∪ A_Y ∪ A_X ∪ P1 ∪ P2 = U := by
            rw [hASYeq, union_empty]; ext x; simp only [A_X, P2, U, hW0, union_empty, mem_union, mem_insert, mem_erase, mem_sdiff]
            constructor
            · rintro ((((rfl | (hS | hY)) | (rfl | ⟨_, hX⟩)) | h1) | ⟨h2, _⟩)
              · exact Or.inl (Or.inr hmCX)
              · exact Or.inl (Or.inl (Or.inl hS))
              · exact Or.inl (Or.inl (Or.inr hY))
              · exact Or.inr hyD
              · exact Or.inl (Or.inr hX)
              · exact Or.inr (mem_of_mem_erase (hP1sub h1))
              · exact Or.inr h2.2
            · rintro (((hS | hY) | hX) | hD)
              · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hS))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hY))))
              · by_cases hxm : x = m
                · subst x; exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
                · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hxm, hX⟩)))
              · by_cases hxy : x = y
                · subst x; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
                · by_cases h1 : x ∈ P1
                  · exact Or.inl (Or.inr h1)
                  · exact Or.inr ⟨⟨hxy, hD⟩, h1⟩
          have hDisjSY_X : Disjoint (A_S ∪ A_Y) A_X := by
            rw [hASYeq, union_empty]
            exact Finset.disjoint_left.mpr fun x h1 h2 => by
              simp only [A_X, mem_insert, mem_union] at h1 h2
              rcases h1 with rfl | (hS | hY) <;> rcases h2 with rfl | hX
              · exact Finset.disjoint_left.mp hDXD hmCX hyD
              · exact (mem_erase.mp hX).1 rfl
              · exact Finset.disjoint_left.mp hDSD hS hyD
              · exact Finset.disjoint_left.mp hDSX hS (mem_of_mem_erase hX)
              · exact Finset.disjoint_left.mp hDYD hY hyD
              · exact Finset.disjoint_left.mp hDYX hY (mem_of_mem_erase hX)
          have hDisjSY_D : Disjoint (A_S ∪ A_Y) (D.erase y) := by
            rw [hASYeq, union_empty]
            exact Finset.disjoint_left.mpr fun x h1 h2 => by
              have hxD := mem_of_mem_erase h2
              simp only [mem_insert, mem_union] at h1
              rcases h1 with rfl | (hS | hY)
              · exact Finset.disjoint_left.mp hDXD hmCX hxD
              · exact Finset.disjoint_left.mp hDSD hS hxD
              · exact Finset.disjoint_left.mp hDYD hY hxD
          have hDisjX_D : Disjoint A_X (D.erase y) := Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hX
            · exact (mem_erase.mp h2).1 rfl
            · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX) (mem_of_mem_erase h2)
          have hyNotX : y ∉ C_X.erase m := fun h => Finset.disjoint_left.mp hDXD (mem_of_mem_erase h) hyD
          exact hFinish hCov (by rw [hASYeq, union_empty]; exact subset_insert _ _) hDSY'
            (Disjoint.mono_left subset_union_left hDisjSY_X)
            (Disjoint.mono subset_union_left hP1sub hDisjSY_D)
            (Disjoint.mono subset_union_left sdiff_subset hDisjSY_D)
            (Disjoint.mono_left subset_union_right hDisjSY_X)
            (Disjoint.mono subset_union_right hP1sub hDisjSY_D)
            (Disjoint.mono subset_union_right sdiff_subset hDisjSY_D)
            (Disjoint.mono_right hP1sub hDisjX_D) (Disjoint.mono_right sdiff_subset hDisjX_D)
            disjoint_sdiff_self_right hASi hAYi hAXi hP1i hP2i hASc hAYc
            (by rw [card_insert_of_notMem hyNotX, card_erase_of_mem hmCX]; omega) hP1c hP2c
      · rw [ite_eq_right (by omega : pX ≠ 0)]
        have hWyLe3 : degIn H W y ≤ 3 := by have := (hPspec y hyP).2.2; omega
        have hWok : pX - 1 ≤ (W.filter (fun w => ¬ H.Adj y w)).card := by
          have hsp := FourOreTwoPayer.card_filter_split (s := W) (p := fun w => H.Adj y w)
          unfold degIn nbrsIn at hWyLe3; omega
        set W_X := takeFinset (W.filter (fun w => ¬ H.Adj y w)) (pX - 1)
        have hWXsub : W_X ⊆ W.filter (fun w => ¬ H.Adj y w) := takeFinset_subset _ _
        have hWXc : W_X.card = pX - 1 := takeFinset_card hWok
        have hWXW : W_X ⊆ W := Subset.trans hWXsub (filter_subset _ _)
        set W_rem := W \ W_X
        have hWremC : W_rem.card = pS + pY := by rw [card_sdiff_of_subset hWXW, hWXc]; omega
        have ⟨hASYeq, hDSY', hASi, hAYi, hASc, hAYc⟩ := hDirectFill W_rem sdiff_subset hWremC
        set A_S := (directFill5_fn C_S C_Y pS W_rem).1
        set A_Y := (directFill5_fn C_S C_Y pS W_rem).2
        set A_X := insert y (C_X ∪ W_X)
        have hAXi : IsIndep H A_X := fun a ha b hb hab => by
          rcases mem_insert.mp ha with hay | ha1 <;> rcases mem_insert.mp hb with hby | hb1
          · rw [hay, hby] at hab; exact H.loopless.irrefl _ hab
          · rw [hay] at hab
            rcases mem_union.mp hb1 with hbX | hbW
            · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hbX, ((hH_CX b hbX y).mp hab.symm).symm⟩⟩; unfold degIn at hyMiss; omega
            · exact (mem_filter.mp (hWXsub hbW)).2 hab
          · rw [hby] at hab
            rcases mem_union.mp ha1 with haX | haW
            · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨haX, ((hH_CX a haX y).mp hab).symm⟩⟩; unfold degIn at hyMiss; omega
            · exact (mem_filter.mp (hWXsub haW)).2 hab.symm
          · exact hIndepUnion hCXiH (fun u hu v hv => hWiH u (hWXW hu) v (hWXW hv))
              (fun u hu v hv h => hWmiss v (hWXW hv) u (mem_union_right _ hu) h.symm) a ha1 b hb1 hab
        have hCov : A_S ∪ A_Y ∪ A_X ∪ P1 ∪ P2 = U := by
          rw [hASYeq]; ext x; simp only [A_X, W_rem, P2, U, mem_union, mem_insert, mem_sdiff]
          constructor
          · rintro (((((hS | hY) | ⟨hW, _⟩) | (rfl | (hX | hWX))) | h1) | ⟨h2, _⟩)
            · exact Or.inl (Or.inl (Or.inl (Or.inl hS)))
            · exact Or.inl (Or.inl (Or.inl (Or.inr hY)))
            · exact Or.inr hW
            · exact Or.inl (Or.inr hyD)
            · exact Or.inl (Or.inl (Or.inr hX))
            · exact Or.inr (hWXW hWX)
            · exact Or.inl (Or.inr (mem_of_mem_erase (hP1sub h1)))
            · exact Or.inl (Or.inr (mem_of_mem_erase h2))
          · rintro ((((hS | hY) | hX) | hD) | hW)
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hY))))
            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hX))))
            · by_cases hxy : x = y
              · subst x; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
              · by_cases h1 : x ∈ P1
                · exact Or.inl (Or.inr h1)
                · exact Or.inr ⟨mem_erase.mpr ⟨hxy, hD⟩, h1⟩
            · by_cases hwx : x ∈ W_X
              · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hwx))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hW, hwx⟩)))
        have hDisjSY_X : Disjoint (A_S ∪ A_Y) A_X := by
          rw [hASYeq]
          exact Finset.disjoint_left.mpr fun x h1 h2 => by
            simp only [A_X, mem_union, mem_insert] at h1 h2
            rcases h1 with (hS | hY) | hWr <;> rcases h2 with rfl | (hX | hWX)
            · exact Finset.disjoint_left.mp hDSD hS hyD
            · exact Finset.disjoint_left.mp hDSX hS hX
            · exact Finset.disjoint_left.mp hDSW hS (hWXW hWX)
            · exact Finset.disjoint_left.mp hDYD hY hyD
            · exact Finset.disjoint_left.mp hDYX hY hX
            · exact Finset.disjoint_left.mp hDYW hY (hWXW hWX)
            · exact Finset.disjoint_right.mp hDDW (mem_sdiff.mp hWr).1 hyD
            · exact Finset.disjoint_right.mp hDXW (mem_sdiff.mp hWr).1 hX
            · exact (mem_sdiff.mp hWr).2 hWX
        have hDisjSY_D : Disjoint (A_S ∪ A_Y) (D.erase y) := by
          rw [hASYeq]
          exact Finset.disjoint_left.mpr fun x h1 h2 => by
            have hxD := mem_of_mem_erase h2
            simp only [mem_union] at h1
            rcases h1 with (hS | hY) | hWr
            · exact Finset.disjoint_left.mp hDSD hS hxD
            · exact Finset.disjoint_left.mp hDYD hY hxD
            · exact Finset.disjoint_right.mp hDDW (mem_sdiff.mp hWr).1 hxD
        have hDisjX_D : Disjoint A_X (D.erase y) := Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [A_X, mem_insert, mem_union] at h1
          rcases h1 with rfl | (hX | hWX)
          · exact (mem_erase.mp h2).1 rfl
          · exact Finset.disjoint_left.mp hDXD hX (mem_of_mem_erase h2)
          · exact Finset.disjoint_right.mp hDDW (hWXW hWX) (mem_of_mem_erase h2)
        have hyNotX : y ∉ C_X ∪ W_X := by simp only [mem_union]; rintro (h | h); exact Finset.disjoint_left.mp hDXD h hyD; exact Finset.disjoint_right.mp hDDW (hWXW h) hyD
        exact hFinish hCov (by rw [hASYeq]; exact subset_union_left) hDSY'
          (Disjoint.mono_left subset_union_left hDisjSY_X)
          (Disjoint.mono subset_union_left hP1sub hDisjSY_D)
          (Disjoint.mono subset_union_left sdiff_subset hDisjSY_D)
          (Disjoint.mono_left subset_union_right hDisjSY_X)
          (Disjoint.mono subset_union_right hP1sub hDisjSY_D)
          (Disjoint.mono subset_union_right sdiff_subset hDisjSY_D)
          (Disjoint.mono_right hP1sub hDisjX_D) (Disjoint.mono_right sdiff_subset hDisjX_D)
          disjoint_sdiff_self_right hASi hAYi hAXi hP1i hP2i hASc hAYc
          (by rw [card_insert_of_notMem hyNotX, card_union_of_disjoint (Disjoint.mono_right hWXW hDXW), hWXc]; omega) hP1c hP2c
    | none =>
    dsimp only
    have hHitC : ∀ y ∈ P, 1 ≤ degIn G C_X y := fun y hy => by
      have hne : degIn G C_X y ≠ 0 := fun h0 => (findFin_eq_none_iff _).mp hR1A y ⟨hy, h0⟩
      omega
    -- Define `Marks` according to mode (`pX = 0` vs `2 ≤ pX`)!
    set Marks : Finset (Fin N) :=
      if pX = 0 then C_X.filter (fun c => degIn G C_S c = 0 ∨ degIn G C_Y c = 0)
      else C_X.filter (fun c => 4 ≤ degIn G D c)
    have hMarksSub : Marks ⊆ C_X := by unfold Marks; split_ifs <;> exact filter_subset _ _
    have hMarkMiss : ∀ m ∈ Marks, degIn G C_S m = 0 ∨ degIn G C_Y m = 0 := fun m hm => by
      unfold Marks at hm; split_ifs at hm with hp0
      · exact (mem_filter.mp hm).2
      · obtain ⟨hmCX, hm4⟩ := mem_filter.mp hm
        have hsub : nbrsIn G C_S m ∪ nbrsIn G C_Y m ∪ nbrsIn G D m ⊆ nbrsIn G V m :=
          union_subset (union_subset (fun z hz => (mem_nbrsIn G).mpr ⟨hCSv ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
            (fun z hz => (mem_nbrsIn G).mpr ⟨hCYv ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩))
            (fun z hz => (mem_nbrsIn G).mpr ⟨hDv ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
        have h1 := card_le_card hsub
        have hd1 : Disjoint (nbrsIn G C_S m) (nbrsIn G C_Y m) :=
          Finset.disjoint_left.mpr fun z a b => Finset.disjoint_left.mp hDSY ((mem_nbrsIn G).mp a).1 ((mem_nbrsIn G).mp b).1
        have hd2 : Disjoint (nbrsIn G C_S m ∪ nbrsIn G C_Y m) (nbrsIn G D m) :=
          Finset.disjoint_left.mpr fun z a b => by
            rcases mem_union.mp a with h | h
            · exact Finset.disjoint_left.mp hDSD ((mem_nbrsIn G).mp h).1 ((mem_nbrsIn G).mp b).1
            · exact Finset.disjoint_left.mp hDYD ((mem_nbrsIn G).mp h).1 ((mem_nbrsIn G).mp b).1
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at h1
        have h5 := hDeg5 m (hCXv hmCX); unfold degIn at h5 hm4 ⊢; omega
    have hUnmarkLe3 : ∀ c ∈ C_X \ Marks, degIn G D c ≤ 3 := fun c hc => by
      obtain ⟨hcCX, hcNM⟩ := mem_sdiff.mp hc
      unfold Marks at hcNM; split_ifs at hcNM with hp0
      · simp only [mem_filter, hcCX, true_and, not_or] at hcNM
        have hsub : nbrsIn G C_S c ∪ nbrsIn G C_Y c ∪ nbrsIn G D c ⊆ nbrsIn G V c :=
          union_subset (union_subset (fun z hz => (mem_nbrsIn G).mpr ⟨hCSv ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
            (fun z hz => (mem_nbrsIn G).mpr ⟨hCYv ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩))
            (fun z hz => (mem_nbrsIn G).mpr ⟨hDv ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
        have h1 := card_le_card hsub
        have hd1 : Disjoint (nbrsIn G C_S c) (nbrsIn G C_Y c) :=
          Finset.disjoint_left.mpr fun z a b => Finset.disjoint_left.mp hDSY ((mem_nbrsIn G).mp a).1 ((mem_nbrsIn G).mp b).1
        have hd2 : Disjoint (nbrsIn G C_S c ∪ nbrsIn G C_Y c) (nbrsIn G D c) :=
          Finset.disjoint_left.mpr fun z a b => by
            rcases mem_union.mp a with h | h
            · exact Finset.disjoint_left.mp hDSD ((mem_nbrsIn G).mp h).1 ((mem_nbrsIn G).mp b).1
            · exact Finset.disjoint_left.mp hDYD ((mem_nbrsIn G).mp h).1 ((mem_nbrsIn G).mp b).1
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at h1
        have h5 := hDeg5 c (hCXv hcCX); unfold degIn at h5 hcNM ⊢; omega
      · simp only [mem_filter, hcCX, true_and] at hcNM; omega
    -- ==================== RULE 1B: SOLO `y ∈ P` AT A MARK `m ∈ Marks`! ====================
    cases hR1B : findFin2 (fun m y => m ∈ Marks ∧ y ∈ P ∧ G.Adj y m ∧ degIn G C_X y = 1) with
    | some wmy =>
      obtain ⟨⟨m, y⟩, hmM, hyP, hym, hy1⟩ := wmy
      dsimp only
      have hmCX : m ∈ C_X := hMarksSub hmM
      have hyD : y ∈ D := (mem_sdiff.mp hyP).1
      have hD'c : (D.erase y).card = 2 * (q + 1) := by rw [card_erase_of_mem hyD, hDc]; omega
      set P1 := colorClassOn (D.erase y) (balanceTwo H (D.erase y) (q + 1)) 0
      have ⟨hP1sub, hP1c, hP1i, hP2i⟩ := hBal (D.erase y) (erase_subset _ _) hD'c
      set P2 := (D.erase y) \ P1
      have hP2c : P2.card = q + 1 := by rw [card_sdiff_of_subset hP1sub, hD'c, hP1c]; omega
      have hyNoOther : ∀ z ∈ C_X.erase m, ¬ H.Adj y z := fun z hz hyz => by
        have hgz := ((hH_CX z (mem_of_mem_erase hz) y).mp hyz.symm).symm
        exact (mem_erase.mp hz).1 (card_le_one.mp (le_of_eq hy1)
          z ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, hgz⟩) m ((mem_nbrsIn G).mpr ⟨hmCX, hym⟩))
      have hyHCX : 1 ≤ degIn H C_X y := card_pos.mpr ⟨m, (mem_nbrsIn H).mpr ⟨hmCX, (hH_CX m hmCX y).mpr hym.symm |>.symm⟩⟩
      have hWyLe2 : degIn H W y ≤ 2 := by have := (hPspec y hyP).2.2; omega
      have hWok : pX ≤ (W.filter (fun w => ¬ H.Adj y w)).card := by
        rcases hMode with ⟨hpX0, _⟩ | ⟨hpX2, hpY2, hpS2, _⟩
        · omega
        · have hsp := FourOreTwoPayer.card_filter_split (s := W) (p := fun w => H.Adj y w)
          unfold degIn nbrsIn at hWyLe2; omega
      set W_X := takeFinset (W.filter (fun w => ¬ H.Adj y w)) pX
      have hWXsub : W_X ⊆ W.filter (fun w => ¬ H.Adj y w) := takeFinset_subset _ _
      have hWXc : W_X.card = pX := takeFinset_card hWok
      have hWXW : W_X ⊆ W := Subset.trans hWXsub (filter_subset _ _)
      set W_rem := W \ W_X
      have hWremC : W_rem.card + 1 = pS + pY := by rw [card_sdiff_of_subset hWXW, hWXc]; omega
      have ⟨hASYeq, hDSY', hASi, hAYi, hASc, hAYc⟩ :=
        hExportFill m hmCX (hMarkMiss m hmM) W_rem sdiff_subset hWremC
      set A_S := (exportFill5_fn G C_S C_Y pS pY m W_rem).1
      set A_Y := (exportFill5_fn G C_S C_Y pS pY m W_rem).2
      set A_X := insert y (C_X.erase m ∪ W_X)
      have hAXi : IsIndep H A_X := fun a ha b hb hab => by
        rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb1
        · exact H.loopless.irrefl _ hab
        · rcases mem_union.mp hb1 with hbX | hbW
          · exact hyNoOther b hbX hab
          · exact (mem_filter.mp (hWXsub hbW)).2 hab
        · rcases mem_union.mp ha1 with haX | haW
          · exact hyNoOther a haX hab.symm
          · exact (mem_filter.mp (hWXsub haW)).2 hab.symm
        · exact hIndepUnion (fun u hu v hv => hCXiH u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
            (fun u hu v hv => hWiH u (hWXW hu) v (hWXW hv))
            (fun u hu v hv h => hWmiss v (hWXW hv) u (mem_union_right _ (mem_of_mem_erase hu)) h.symm) a ha1 b hb1 hab
      have hCov : A_S ∪ A_Y ∪ A_X ∪ P1 ∪ P2 = U := by
        rw [hASYeq]; ext x; simp only [A_X, W_rem, P2, U, mem_union, mem_insert, mem_erase, mem_sdiff]
        constructor
        · rintro ((((rfl | ((hS | hY) | ⟨hW, _⟩)) | (rfl | (⟨_, hX⟩ | hWX))) | h1) | ⟨h2, _⟩)
          · exact Or.inl (Or.inl (Or.inr hmCX))
          · exact Or.inl (Or.inl (Or.inl (Or.inl hS)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr hY)))
          · exact Or.inr hW
          · exact Or.inl (Or.inr hyD)
          · exact Or.inl (Or.inl (Or.inr hX))
          · exact Or.inr (hWXW hWX)
          · exact Or.inl (Or.inr (mem_of_mem_erase (hP1sub h1)))
          · exact Or.inl (Or.inr h2.2)
        · rintro ((((hS | hY) | hX) | hD) | hW)
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hS)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr hY)))))
          · by_cases hxm : x = m
            · subst x; exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨hxm, hX⟩))))
          · by_cases hxy : x = y
            · subst x; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
            · by_cases h1 : x ∈ P1
              · exact Or.inl (Or.inr h1)
              · exact Or.inr ⟨⟨hxy, hD⟩, h1⟩
          · by_cases hwx : x ∈ W_X
            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hwx))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨hW, hwx⟩))))
      have hDisjSY_X : Disjoint (A_S ∪ A_Y) A_X := by
        rw [hASYeq]
        exact Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [A_X, mem_insert, mem_union] at h1 h2
          rcases h1 with rfl | ((hS | hY) | hWr) <;> rcases h2 with rfl | (hX | hWX)
          · exact Finset.disjoint_left.mp hDXD hmCX hyD
          · exact (mem_erase.mp hX).1 rfl
          · exact Finset.disjoint_left.mp hDXW hmCX (hWXW hWX)
          · exact Finset.disjoint_left.mp hDSD hS hyD
          · exact Finset.disjoint_left.mp hDSX hS (mem_of_mem_erase hX)
          · exact Finset.disjoint_left.mp hDSW hS (hWXW hWX)
          · exact Finset.disjoint_left.mp hDYD hY hyD
          · exact Finset.disjoint_left.mp hDYX hY (mem_of_mem_erase hX)
          · exact Finset.disjoint_left.mp hDYW hY (hWXW hWX)
          · exact Finset.disjoint_right.mp hDDW (mem_sdiff.mp hWr).1 hyD
          · exact Finset.disjoint_right.mp hDXW (mem_sdiff.mp hWr).1 (mem_of_mem_erase hX)
          · exact (mem_sdiff.mp hWr).2 hWX
      have hDisjSY_D : Disjoint (A_S ∪ A_Y) (D.erase y) := by
        rw [hASYeq]
        exact Finset.disjoint_left.mpr fun x h1 h2 => by
          have hxD := mem_of_mem_erase h2
          simp only [mem_insert, mem_union] at h1
          rcases h1 with rfl | ((hS | hY) | hWr)
          · exact Finset.disjoint_left.mp hDXD hmCX hxD
          · exact Finset.disjoint_left.mp hDSD hS hxD
          · exact Finset.disjoint_left.mp hDYD hY hxD
          · exact Finset.disjoint_right.mp hDDW (mem_sdiff.mp hWr).1 hxD
      have hDisjX_D : Disjoint A_X (D.erase y) := Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [A_X, mem_insert, mem_union] at h1
        rcases h1 with rfl | (hX | hWX)
        · exact (mem_erase.mp h2).1 rfl
        · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX) (mem_of_mem_erase h2)
        · exact Finset.disjoint_right.mp hDDW (hWXW hWX) (mem_of_mem_erase h2)
      have hyNotX : y ∉ C_X.erase m ∪ W_X := by
        simp only [mem_union]
        rintro (h | h); exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h) hyD
        exact Finset.disjoint_right.mp hDDW (hWXW h) hyD
      exact hFinish hCov (by rw [hASYeq]; exact Subset.trans subset_union_left (subset_insert _ _)) hDSY'
        (Disjoint.mono_left subset_union_left hDisjSY_X)
        (Disjoint.mono subset_union_left hP1sub hDisjSY_D)
        (Disjoint.mono subset_union_left sdiff_subset hDisjSY_D)
        (Disjoint.mono_left subset_union_right hDisjSY_X)
        (Disjoint.mono subset_union_right hP1sub hDisjSY_D)
        (Disjoint.mono subset_union_right sdiff_subset hDisjSY_D)
        (Disjoint.mono_right hP1sub hDisjX_D) (Disjoint.mono_right sdiff_subset hDisjX_D)
        disjoint_sdiff_self_right hASi hAYi hAXi hP1i hP2i hASc hAYc
        (by rw [card_insert_of_notMem hyNotX, card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hWXW hDXW), card_erase_of_mem hmCX, hWXc]; have := card_pos.mpr ⟨m, hmCX⟩; omega)
        hP1c hP2c
    | none =>
    dsimp only
    have hMarkSolo : ∀ m ∈ Marks, ∀ y ∈ P, G.Adj y m → degIn G C_X y ≠ 1 := fun m hm y hy hym h1 =>
      (findFin2_eq_none_iff _).mp hR1B m y ⟨hm, hy, hym, h1⟩
    -- ==================== RULE 3: UNMARKED `c ∈ C_X \ Marks` WITH `deg_P(c) = 3` AND `≥ 2` SOLOS! ====================
    cases hR3 : findFin (fun c => c ∈ C_X \ Marks ∧ degIn G P c = 3 ∧
        2 ≤ (P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)).card) with
    | some wc =>
      obtain ⟨c, hcU, hcP3, hSol2⟩ := wc
      dsimp only
      have hcCX : c ∈ C_X := (mem_sdiff.mp hcU).1
      have hcDle3 : degIn G D c ≤ 3 := hUnmarkLe3 c hcU
      have hcD3 : degIn G D c = 3 := by have hle : degIn G P c ≤ degIn G D c := degIn_mono G sdiff_subset c; omega
      have hNbrDeqP : nbrsIn G D c = nbrsIn G P c :=
        (eq_of_subset_of_card_le (fun z hz => (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp ((mem_nbrsIn G).mp hz).1).1, ((mem_nbrsIn G).mp hz).2⟩)
          (by change degIn G D c ≤ degIn G P c; omega)).symm
      have hH_D_c : nbrsIn H D c = nbrsIn G D c := by
        ext z; simp only [mem_nbrsIn]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hH_CX c hcCX z).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hH_CX c hcCX z).mpr h2⟩⟩
      set Sc := P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)
      by_cases hIndepSol : ∀ a ∈ Sc, ∀ b ∈ Sc, ¬ H.Adj a b
      · rw [ite_eq_left hIndepSol]
        -- ==================== RULE 3A: SOLOS AT `c` ARE INDEPENDENT → `lem_solos`! ====================
        have hScSubNbr : Sc ⊆ nbrsIn H D c := fun v hv =>
          (mem_nbrsIn H).mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1, (hH_CX c hcCX v).mpr (mem_filter.mp hv).2.1.symm⟩
        have hScCard : Sc.card = 2 ∨ Sc.card = 3 := by
          have hle : Sc.card ≤ degIn H D c := card_le_card hScSubNbr
          have h3 : degIn H D c = 3 := by unfold degIn; rw [hH_D_c]; exact hcD3
          omega
        have hTwoCase : Sc.card = 2 → ∀ z ∈ nbrsIn H D c, z ∉ Sc → degIn H D z ≤ 1 := fun _ z hzN hzNS => by
          rw [hH_D_c, hNbrDeqP] at hzN
          obtain ⟨hzP, hcz⟩ := (mem_nbrsIn G).mp hzN
          have hzGe2 : 2 ≤ degIn G C_X z := by
            have h1 := hHitC z hzP
            have hne1 : degIn G C_X z ≠ 1 := fun h1' => hzNS (mem_filter.mpr ⟨hzP, hcz.symm, h1'⟩)
            omega
          have hHgeq : degIn H C_X z = degIn G C_X z := by
            have hEq : nbrsIn H C_X z = nbrsIn G C_X z := by
              ext u; simp only [mem_nbrsIn]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ((hH_CX u h1 z).mp h2.symm).symm⟩, fun ⟨h1, h2⟩ => ⟨h1, ((hH_CX u h1 z).mpr h2.symm).symm⟩⟩
            unfold degIn; rw [hEq]
          have := (hPspec z hzP).2.2; omega
        have hcNotD : c ∉ D := Finset.disjoint_left.mp hDXD hcCX
        have hScIndepH : IsIndep H Sc := hIndepSol
        obtain ⟨v0, hv0Sc, w0, hw0Sc, hv0w0, P10, hP10sub, hP10c, hP10i, hP20i⟩ :=
          lem_solos H hDc hBip hD2 hcNotD (by unfold degIn; rw [hH_D_c]; exact hcD3.le)
            hScSubNbr hScIndepH hScCard hTwoCase
        have hOri0 : (orientTwoColor H (insert c ((D.erase v0).erase w0)) (q + 1)).isSome = true := by
          have hsp := orientTwoColor_spec H (insert c ((D.erase v0).erase w0)) (q + 1)
          cases ho : orientTwoColor H (insert c ((D.erase v0).erase w0)) (q + 1) with
          | some _ => rfl
          | none => rw [ho] at hsp; exact (hsp ⟨P10, hP10sub, hP10c, hP10i, hP20i⟩).elim
        cases hfvw : findFin2 (fun v w => v ∈ Sc ∧ w ∈ Sc ∧ v ≠ w ∧
            (orientTwoColor H (insert c ((D.erase v).erase w)) (q + 1)).isSome) with
        | none =>
            exfalso; exact (findFin2_eq_none_iff _).mp hfvw v0 w0 ⟨hv0Sc, hw0Sc, hv0w0, hOri0⟩
        | some wvw =>
        obtain ⟨⟨v, w⟩, hvSc, hwSc, hvw, hOriSome⟩ := wvw
        dsimp only
        have hvP : v ∈ P := (mem_filter.mp hvSc).1
        have hwP : w ∈ P := (mem_filter.mp hwSc).1
        have hvD : v ∈ D := (mem_sdiff.mp hvP).1
        have hwD : w ∈ D := (mem_sdiff.mp hwP).1
        have hvc : G.Adj v c := (mem_filter.mp hvSc).2.1
        have hwc : G.Adj w c := (mem_filter.mp hwSc).2.1
        have hv1 : degIn G C_X v = 1 := (mem_filter.mp hvSc).2.2
        have hw1 : degIn G C_X w = 1 := (mem_filter.mp hwSc).2.2
        have hvwNA : ¬ H.Adj v w := hScIndepH v hvSc w hwSc
        set Dmod := insert c ((D.erase v).erase w)
        have hDmodCard : Dmod.card = 2 * (q + 1) := by
          have hcNotEr : c ∉ (D.erase v).erase w := fun h => hcNotD (mem_of_mem_erase (mem_of_mem_erase h))
          rw [card_insert_of_notMem hcNotEr, card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hwD⟩), card_erase_of_mem hvD, hDc]; omega
        set P1 := (orientTwoColor H Dmod (q + 1)).getD ∅
        have ⟨hP1sub, hP1c, hP1i, hP2i⟩ : P1 ⊆ Dmod ∧ P1.card = q + 1 ∧ IsIndep H P1 ∧ IsIndep H (Dmod \ P1) := by
          have hsp := orientTwoColor_spec H Dmod (q + 1)
          cases ho : orientTwoColor H Dmod (q + 1) with
          | none => rw [ho] at hOriSome; cases hOriSome
          | some P1' =>
              have hP1eq : P1 = P1' := by dsimp only [P1]; rw [ho]; rfl
              rw [ho] at hsp; rw [hP1eq]; exact hsp
        set P2 := Dmod \ P1
        have hP2c : P2.card = q + 1 := by rw [card_sdiff_of_subset hP1sub, hDmodCard, hP1c]; omega
        have hDisjP12 : Disjoint P1 P2 := disjoint_sdiff_self_right
        have hP12eq : P1 ∪ P2 = Dmod := union_sdiff_of_subset hP1sub
        have hNoOtherCX : ∀ (u : Fin N), G.Adj u c → degIn G C_X u = 1 → ∀ z ∈ C_X.erase c, ¬ H.Adj u z := fun u huc hu1 z hz huz => by
          have hgz := ((hH_CX z (mem_of_mem_erase hz) u).mp huz.symm).symm
          exact (mem_erase.mp hz).1 (card_le_one.mp (le_of_eq hu1)
            z ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, hgz⟩) c ((mem_nbrsIn G).mpr ⟨hcCX, huc⟩))
        rcases hMode with ⟨hpX0, hpY0, hpS1, hW0, _, ⟨m0, hm0⟩, _⟩ | ⟨hpX2, hpY2, hpS2, _⟩
        · rw [ite_eq_left hpX0]
          cases hfm : findFin (fun m => m ∈ C_X ∧ degIn G C_S m = 0) with
          | none => exfalso; exact (findFin_eq_none_iff _).mp hfm m0 (mem_filter.mp hm0)
          | some wm =>
          obtain ⟨m, hmCX, hmMissS⟩ := wm
          dsimp only
          have hmc : m ≠ c := fun e => (mem_sdiff.mp hcU).2 (by unfold Marks; simp [hpX0, e ▸ hmCX, e ▸ hmMissS])
          have ⟨hASYeq, hDSY', hASi, hAYi, hASc, hAYc⟩ :=
            hExportFill m hmCX (Or.inl hmMissS) ∅ (empty_subset _) (by simp [hpS1, hpY0])
          set A_S := (exportFill5_fn G C_S C_Y pS pY m ∅).1
          set A_Y := (exportFill5_fn G C_S C_Y pS pY m ∅).2
          set A_X := insert v (insert w ((C_X.erase c).erase m))
          have hAXi : IsIndep H A_X := fun a ha b hb hab => by
            rcases mem_insert.mp ha with hav | ha1 <;> rcases mem_insert.mp hb with hbv | hb1
            · rw [hav, hbv] at hab; exact H.loopless.irrefl _ hab
            · rw [hav] at hab
              rcases mem_insert.mp hb1 with hbw | hb2
              · rw [hbw] at hab; exact hvwNA hab
              · exact hNoOtherCX v hvc hv1 b (mem_of_mem_erase hb2) hab
            · rw [hbv] at hab
              rcases mem_insert.mp ha1 with haw | ha2
              · rw [haw] at hab; exact hvwNA hab.symm
              · exact hNoOtherCX v hvc hv1 a (mem_of_mem_erase ha2) hab.symm
            · rcases mem_insert.mp ha1 with haw | ha2 <;> rcases mem_insert.mp hb1 with hbw | hb2
              · rw [haw, hbw] at hab; exact H.loopless.irrefl _ hab
              · rw [haw] at hab; exact hNoOtherCX w hwc hw1 b (mem_of_mem_erase hb2) hab
              · rw [hbw] at hab; exact hNoOtherCX w hwc hw1 a (mem_of_mem_erase ha2) hab.symm
              · exact hCXiH a (mem_of_mem_erase (mem_of_mem_erase ha2)) b (mem_of_mem_erase (mem_of_mem_erase hb2)) hab
          have hCov : A_S ∪ A_Y ∪ A_X ∪ P1 ∪ P2 = U := by
            rw [union_assoc (A_S ∪ A_Y ∪ A_X) P1 P2, hP12eq, hASYeq, union_empty]
            ext x; simp only [A_X, Dmod, U, hW0, union_empty, mem_union, mem_insert, mem_erase]
            constructor
            · rintro (((rfl | (hS | hY)) | (rfl | rfl | ⟨_, _, hX⟩)) | (rfl | ⟨_, _, hD⟩))
              · exact Or.inl (Or.inr hmCX)
              · exact Or.inl (Or.inl (Or.inl hS))
              · exact Or.inl (Or.inl (Or.inr hY))
              · exact Or.inr hvD
              · exact Or.inr hwD
              · exact Or.inl (Or.inr hX)
              · exact Or.inl (Or.inr hcCX)
              · exact Or.inr hD
            · rintro (((hS | hY) | hX) | hD)
              · exact Or.inl (Or.inl (Or.inr (Or.inl hS)))
              · exact Or.inl (Or.inl (Or.inr (Or.inr hY)))
              · by_cases hxc : x = c; · subst x; exact Or.inr (Or.inl rfl)
                · by_cases hxm : x = m; · subst x; exact Or.inl (Or.inl (Or.inl rfl))
                  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hxm, hxc, hX⟩)))
              · by_cases hxv : x = v; · subst x; exact Or.inl (Or.inr (Or.inl rfl))
                · by_cases hxw : x = w; · subst x; exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inr (Or.inr ⟨hxw, hxv, hD⟩)
          have hDisjSY_X : Disjoint (A_S ∪ A_Y) A_X := by
            rw [hASYeq, union_empty]
            exact Finset.disjoint_left.mpr fun x h1 h2 => by
              simp only [A_X, mem_insert, mem_union] at h1 h2
              rcases h1 with rfl | (hS | hY) <;> rcases h2 with rfl | (rfl | hX)
              · exact Finset.disjoint_left.mp hDXD hmCX hvD
              · exact Finset.disjoint_left.mp hDXD hmCX hwD
              · exact (mem_erase.mp hX).1 rfl
              · exact Finset.disjoint_left.mp hDSD hS hvD
              · exact Finset.disjoint_left.mp hDSD hS hwD
              · exact Finset.disjoint_left.mp hDSX hS (mem_of_mem_erase (mem_of_mem_erase hX))
              · exact Finset.disjoint_left.mp hDYD hY hvD
              · exact Finset.disjoint_left.mp hDYD hY hwD
              · exact Finset.disjoint_left.mp hDYX hY (mem_of_mem_erase (mem_of_mem_erase hX))
          have hDisjSY_Dm : Disjoint (A_S ∪ A_Y) Dmod := by
            rw [hASYeq, union_empty]
            exact Finset.disjoint_left.mpr fun x h1 h2 => by
              simp only [Dmod, mem_insert, mem_union] at h1 h2
              rcases h1 with rfl | (hS | hY) <;> rcases h2 with rfl | hD
              · exact hmc rfl
              · exact Finset.disjoint_left.mp hDXD hmCX (mem_of_mem_erase (mem_of_mem_erase hD))
              · exact Finset.disjoint_left.mp hDSX hS hcCX
              · exact Finset.disjoint_left.mp hDSD hS (mem_of_mem_erase (mem_of_mem_erase hD))
              · exact Finset.disjoint_left.mp hDYX hY hcCX
              · exact Finset.disjoint_left.mp hDYD hY (mem_of_mem_erase (mem_of_mem_erase hD))
          have hDisjX_Dm : Disjoint A_X Dmod := Finset.disjoint_left.mpr fun x h1 h2 => by
            simp only [A_X, Dmod, mem_insert] at h1 h2
            rcases h1 with rfl | (rfl | hX) <;> rcases h2 with rfl | hD
            · exact Finset.disjoint_left.mp hDXD hcCX hvD
            · exact (mem_erase.mp (mem_of_mem_erase hD)).1 rfl
            · exact Finset.disjoint_left.mp hDXD hcCX hwD
            · exact (mem_erase.mp hD).1 rfl
            · exact (mem_erase.mp (mem_of_mem_erase hX)).1 rfl
            · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase (mem_of_mem_erase hX)) (mem_of_mem_erase (mem_of_mem_erase hD))
          have hwNot : w ∉ (C_X.erase c).erase m := fun h => Finset.disjoint_left.mp hDXD (mem_of_mem_erase (mem_of_mem_erase h)) hwD
          have hvNot : v ∉ insert w ((C_X.erase c).erase m) := by
            simp only [mem_insert]
            rintro (rfl | h); exact hvw rfl; exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase (mem_of_mem_erase h)) hvD
          exact hFinish hCov (by rw [hASYeq, union_empty]; exact subset_insert _ _) hDSY'
            (Disjoint.mono_left subset_union_left hDisjSY_X)
            (Disjoint.mono subset_union_left hP1sub hDisjSY_Dm)
            (Disjoint.mono subset_union_left sdiff_subset hDisjSY_Dm)
            (Disjoint.mono_left subset_union_right hDisjSY_X)
            (Disjoint.mono subset_union_right hP1sub hDisjSY_Dm)
            (Disjoint.mono subset_union_right sdiff_subset hDisjSY_Dm)
            (Disjoint.mono_right hP1sub hDisjX_Dm) (Disjoint.mono_right sdiff_subset hDisjX_Dm)
            hDisjP12 hASi hAYi hAXi hP1i hP2i hASc hAYc
            (by have hge2 : 2 ≤ C_X.card := one_lt_card.mpr ⟨m, hmCX, c, hcCX, hmc⟩
                rw [card_insert_of_notMem hvNot, card_insert_of_notMem hwNot, card_erase_of_mem (mem_erase.mpr ⟨hmc, hmCX⟩), card_erase_of_mem hcCX]; omega)
            hP1c hP2c
        · rw [ite_eq_right (by omega : pX ≠ 0)]
          have hvW2 : degIn H W v ≤ 2 := by
            have hvC : 1 ≤ degIn H C_X v := card_pos.mpr ⟨c, (mem_nbrsIn H).mpr ⟨hcCX, (hH_CX c hcCX v).mpr hvc.symm |>.symm⟩⟩
            have := (hPspec v hvP).2.2; omega
          have hwW2 : degIn H W w ≤ 2 := by
            have hwC : 1 ≤ degIn H C_X w := card_pos.mpr ⟨c, (mem_nbrsIn H).mpr ⟨hcCX, (hH_CX c hcCX w).mpr hwc.symm |>.symm⟩⟩
            have := (hPspec w hwP).2.2; omega
          have hWok : pX - 1 ≤ (W.filter (fun z => ¬ H.Adj v z ∧ ¬ H.Adj w z)).card := by
            have hsub : W \ (W.filter (fun z => ¬ H.Adj v z ∧ ¬ H.Adj w z)) ⊆ nbrsIn H W v ∪ nbrsIn H W w := fun z hz => by
              obtain ⟨hzW, hzN⟩ := mem_sdiff.mp hz
              simp only [mem_filter, hzW, true_and, not_and_or, not_not] at hzN
              rcases hzN with h1 | h2
              · exact mem_union_left _ ((mem_nbrsIn H).mpr ⟨hzW, h1⟩)
              · exact mem_union_right _ ((mem_nbrsIn H).mpr ⟨hzW, h2⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            rw [card_sdiff_of_subset (filter_subset _ _)] at h1
            have hle := card_le_card (filter_subset (fun z => ¬ H.Adj v z ∧ ¬ H.Adj w z) W)
            unfold degIn at hvW2 hwW2; omega
          set W_X := takeFinset (W.filter (fun z => ¬ H.Adj v z ∧ ¬ H.Adj w z)) (pX - 1)
          have hWXsub : W_X ⊆ W.filter (fun z => ¬ H.Adj v z ∧ ¬ H.Adj w z) := takeFinset_subset _ _
          have hWXc : W_X.card = pX - 1 := takeFinset_card hWok
          have hWXW : W_X ⊆ W := Subset.trans hWXsub (filter_subset _ _)
          set W_rem := W \ W_X
          have hWremC : W_rem.card = pS + pY := by rw [card_sdiff_of_subset hWXW, hWXc]; omega
          have ⟨hASYeq, hDSY', hASi, hAYi, hASc, hAYc⟩ := hDirectFill W_rem sdiff_subset hWremC
          set A_S := (directFill5_fn C_S C_Y pS W_rem).1
          set A_Y := (directFill5_fn C_S C_Y pS W_rem).2
          set A_X := insert v (insert w (C_X.erase c ∪ W_X))
          have hAXi : IsIndep H A_X := fun a ha b hb hab => by
            rcases mem_insert.mp ha with hav | ha1 <;> rcases mem_insert.mp hb with hbv | hb1
            · rw [hav, hbv] at hab; exact H.loopless.irrefl _ hab
            · rw [hav] at hab
              rcases mem_insert.mp hb1 with hbw | hb2
              · rw [hbw] at hab; exact hvwNA hab
              · rcases mem_union.mp hb2 with hbX | hbW
                · exact hNoOtherCX v hvc hv1 b hbX hab
                · exact (mem_filter.mp (hWXsub hbW)).2.1 hab
            · rw [hbv] at hab
              rcases mem_insert.mp ha1 with haw | ha2
              · rw [haw] at hab; exact hvwNA hab.symm
              · rcases mem_union.mp ha2 with haX | haW
                · exact hNoOtherCX v hvc hv1 a haX hab.symm
                · exact (mem_filter.mp (hWXsub haW)).2.1 hab.symm
            · rcases mem_insert.mp ha1 with haw | ha2 <;> rcases mem_insert.mp hb1 with hbw | hb2
              · rw [haw, hbw] at hab; exact H.loopless.irrefl _ hab
              · rw [haw] at hab
                rcases mem_union.mp hb2 with hbX | hbW
                · exact hNoOtherCX w hwc hw1 b hbX hab
                · exact (mem_filter.mp (hWXsub hbW)).2.2 hab
              · rw [hbw] at hab
                rcases mem_union.mp ha2 with haX | haW
                · exact hNoOtherCX w hwc hw1 a haX hab.symm
                · exact (mem_filter.mp (hWXsub haW)).2.2 hab.symm
              · exact hIndepUnion (fun u hu v' hv' => hCXiH u (mem_of_mem_erase hu) v' (mem_of_mem_erase hv'))
                  (fun u hu v' hv' => hWiH u (hWXW hu) v' (hWXW hv'))
                  (fun u hu v' hv' h => hWmiss v' (hWXW hv') u (mem_union_right _ (mem_of_mem_erase hu)) h.symm) a ha2 b hb2 hab
          have hCov : A_S ∪ A_Y ∪ A_X ∪ P1 ∪ P2 = U := by
            rw [union_assoc (A_S ∪ A_Y ∪ A_X) P1 P2, hP12eq, hASYeq]
            ext x; simp only [A_X, W_rem, Dmod, U, mem_union, mem_insert, mem_erase, mem_sdiff]
            constructor
            · rintro ((((hS | hY) | ⟨hW, _⟩) | (rfl | rfl | (⟨_, hX⟩ | hWX))) | (rfl | ⟨_, _, hD⟩))
              · exact Or.inl (Or.inl (Or.inl (Or.inl hS)))
              · exact Or.inl (Or.inl (Or.inl (Or.inr hY)))
              · exact Or.inr hW
              · exact Or.inl (Or.inr hvD)
              · exact Or.inl (Or.inr hwD)
              · exact Or.inl (Or.inl (Or.inr hX))
              · exact Or.inr (hWXW hWX)
              · exact Or.inl (Or.inl (Or.inr hcCX))
              · exact Or.inl (Or.inr hD)
            · rintro ((((hS | hY) | hX) | hD) | hW)
              · exact Or.inl (Or.inl (Or.inl (Or.inl hS)))
              · exact Or.inl (Or.inl (Or.inl (Or.inr hY)))
              · by_cases hxc : x = c; · subst x; exact Or.inr (Or.inl rfl)
                · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxc, hX⟩))))
              · by_cases hxv : x = v; · subst x; exact Or.inl (Or.inr (Or.inl rfl))
                · by_cases hxw : x = w; · subst x; exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inr (Or.inr ⟨hxw, hxv, hD⟩)
              · by_cases hwx : x ∈ W_X
                · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hwx))))
                · exact Or.inl (Or.inl (Or.inr ⟨hW, hwx⟩))
          have hDisjSY_X : Disjoint (A_S ∪ A_Y) A_X := by
            rw [hASYeq]
            exact Finset.disjoint_left.mpr fun x h1 h2 => by
              simp only [A_X, mem_union, mem_insert] at h1 h2
              rcases h1 with (hS | hY) | hWr <;> rcases h2 with rfl | (rfl | (hX | hWX))
              · exact Finset.disjoint_left.mp hDSD hS hvD
              · exact Finset.disjoint_left.mp hDSD hS hwD
              · exact Finset.disjoint_left.mp hDSX hS (mem_of_mem_erase hX)
              · exact Finset.disjoint_left.mp hDSW hS (hWXW hWX)
              · exact Finset.disjoint_left.mp hDYD hY hvD
              · exact Finset.disjoint_left.mp hDYD hY hwD
              · exact Finset.disjoint_left.mp hDYX hY (mem_of_mem_erase hX)
              · exact Finset.disjoint_left.mp hDYW hY (hWXW hWX)
              · exact Finset.disjoint_right.mp hDDW (mem_sdiff.mp hWr).1 hvD
              · exact Finset.disjoint_right.mp hDDW (mem_sdiff.mp hWr).1 hwD
              · exact Finset.disjoint_right.mp hDXW (mem_sdiff.mp hWr).1 (mem_of_mem_erase hX)
              · exact (mem_sdiff.mp hWr).2 hWX
          have hDisjSY_Dm : Disjoint (A_S ∪ A_Y) Dmod := by
            rw [hASYeq]
            exact Finset.disjoint_left.mpr fun x h1 h2 => by
              simp only [Dmod, mem_union, mem_insert] at h1 h2
              rcases h1 with (hS | hY) | hWr <;> rcases h2 with rfl | hD
              · exact Finset.disjoint_left.mp hDSX hS hcCX
              · exact Finset.disjoint_left.mp hDSD hS (mem_of_mem_erase (mem_of_mem_erase hD))
              · exact Finset.disjoint_left.mp hDYX hY hcCX
              · exact Finset.disjoint_left.mp hDYD hY (mem_of_mem_erase (mem_of_mem_erase hD))
              · exact Finset.disjoint_right.mp hDXW (mem_sdiff.mp hWr).1 hcCX
              · exact Finset.disjoint_right.mp hDDW (mem_sdiff.mp hWr).1 (mem_of_mem_erase (mem_of_mem_erase hD))
          have hDisjX_Dm : Disjoint A_X Dmod := Finset.disjoint_left.mpr fun x h1 h2 => by
            simp only [A_X, Dmod, mem_insert, mem_union] at h1 h2
            rcases h1 with rfl | (rfl | (hX | hWX)) <;> rcases h2 with rfl | hD
            · exact Finset.disjoint_left.mp hDXD hcCX hvD
            · exact (mem_erase.mp (mem_of_mem_erase hD)).1 rfl
            · exact Finset.disjoint_left.mp hDXD hcCX hwD
            · exact (mem_erase.mp hD).1 rfl
            · exact (mem_erase.mp hX).1 rfl
            · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX) (mem_of_mem_erase (mem_of_mem_erase hD))
            · exact Finset.disjoint_right.mp hDXW (hWXW hWX) hcCX
            · exact Finset.disjoint_right.mp hDDW (hWXW hWX) (mem_of_mem_erase (mem_of_mem_erase hD))
          have hwNot : w ∉ C_X.erase c ∪ W_X := by simp only [mem_union]; rintro (h | h); exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h) hwD; exact Finset.disjoint_right.mp hDDW (hWXW h) hwD
          have hvNot : v ∉ insert w (C_X.erase c ∪ W_X) := by simp only [mem_insert, mem_union]; rintro (rfl | (h | h)); exact hvw rfl; exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase h) hvD; exact Finset.disjoint_right.mp hDDW (hWXW h) hvD
          exact hFinish hCov (by rw [hASYeq]; exact subset_union_left) hDSY'
            (Disjoint.mono_left subset_union_left hDisjSY_X)
            (Disjoint.mono subset_union_left hP1sub hDisjSY_Dm)
            (Disjoint.mono subset_union_left sdiff_subset hDisjSY_Dm)
            (Disjoint.mono_left subset_union_right hDisjSY_X)
            (Disjoint.mono subset_union_right hP1sub hDisjSY_Dm)
            (Disjoint.mono subset_union_right sdiff_subset hDisjSY_Dm)
            (Disjoint.mono_right hP1sub hDisjX_Dm) (Disjoint.mono_right sdiff_subset hDisjX_Dm)
            hDisjP12 hASi hAYi hAXi hP1i hP2i hASc hAYc
            (by rw [card_insert_of_notMem hvNot, card_insert_of_notMem hwNot, card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hWXW hDXW), card_erase_of_mem hcCX, hWXc]; have := card_pos.mpr ⟨c, hcCX⟩; omega)
            hP1c hP2c
      · -- ==================== RULE 3B: ADJACENT SOLOS `v, w` AT `c` → TRIANGLE REDUCTION + LIFT! ====================
        rw [ite_eq_right hIndepSol]
        have hExAdj : ∃ v w : Fin N, v ∈ Sc ∧ w ∈ Sc ∧ H.Adj v w := by
          push Not at hIndepSol; obtain ⟨v, hv, w, hw, h⟩ := hIndepSol; exact ⟨v, w, hv, hw, h⟩
        cases hfvw : findFin2 (fun v w => v ∈ Sc ∧ w ∈ Sc ∧ H.Adj v w) with
        | none =>
            exfalso; obtain ⟨v0, w0, hv0, hw0, h0⟩ := hExAdj
            exact (findFin2_eq_none_iff _).mp hfvw v0 w0 ⟨hv0, hw0, h0⟩
        | some wvw =>
        obtain ⟨⟨v, w⟩, hvSc, hwSc, hvwH⟩ := wvw
        dsimp only
        have hvP : v ∈ P := (mem_filter.mp hvSc).1
        have hwP : w ∈ P := (mem_filter.mp hwSc).1
        have hvD : v ∈ D := (mem_sdiff.mp hvP).1
        have hwD : w ∈ D := (mem_sdiff.mp hwP).1
        have hvc : G.Adj v c := (mem_filter.mp hvSc).2.1
        have hwc : G.Adj w c := (mem_filter.mp hwSc).2.1
        have hv1 : degIn G C_X v = 1 := (mem_filter.mp hvSc).2.2
        have hw1 : degIn G C_X w = 1 := (mem_filter.mp hwSc).2.2
        have hvw : v ≠ w := fun e => H.loopless.irrefl v (e ▸ hvwH)
        have hcv : c ≠ v := fun e => G.loopless.irrefl v (e ▸ hvc)
        have hcw : c ≠ w := fun e => G.loopless.irrefl w (e ▸ hwc)
        set C_X' := C_X.erase c
        set D' := (D.erase v).erase w
        set U' := C_S ∪ C_Y ∪ C_X' ∪ D' ∪ W
        have hD'subD : D' ⊆ D := Subset.trans (erase_subset _ _) (erase_subset _ _)
        have hID' : I ⊆ D' := fun x hx => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hwP).2 (e ▸ hx),
          mem_erase.mpr ⟨fun e => (mem_sdiff.mp hvP).2 (e ▸ hx), hID hx⟩⟩
        have hvNotCX' : ∀ x ∈ C_X', ¬ H.Adj v x := fun x hx hvx =>
          (mem_erase.mp hx).1 (card_le_one.mp (by unfold degIn at hv1; omega)
            x ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hx, ((hH_CX x (mem_of_mem_erase hx) v).mp hvx.symm).symm⟩)
            c ((mem_nbrsIn G).mpr ⟨hcCX, hvc⟩))
        have hwNotCX' : ∀ x ∈ C_X', ¬ H.Adj w x := fun x hx hwx =>
          (mem_erase.mp hx).1 (card_le_one.mp (by unfold degIn at hw1; omega)
            x ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hx, ((hH_CX x (mem_of_mem_erase hx) w).mp hwx.symm).symm⟩)
            c ((mem_nbrsIn G).mpr ⟨hcCX, hwc⟩))
        -- Degree bounds on ports of `c`, `v`, `w` in `C_X' ∪ D' ∪ W`!
        have hcPortLe1 : (nbrsIn H D' c).card ≤ 1 := by
          have hsub : nbrsIn H D' c ⊆ ((nbrsIn H D c).erase v).erase w := fun z hz => by
            obtain ⟨hzD', hcz⟩ := (mem_nbrsIn H).mp hz
            exact mem_erase.mpr ⟨(mem_erase.mp hzD').1, mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hzD')).1, (mem_nbrsIn H).mpr ⟨hD'subD hzD', hcz⟩⟩⟩
          have hvN : v ∈ nbrsIn H D c := (mem_nbrsIn H).mpr ⟨hvD, (hH_CX c hcCX v).mpr hvc.symm⟩
          have hwN : w ∈ (nbrsIn H D c).erase v := mem_erase.mpr ⟨hvw.symm, (mem_nbrsIn H).mpr ⟨hwD, (hH_CX c hcCX w).mpr hwc.symm⟩⟩
          have := card_le_card hsub; rw [card_erase_of_mem hwN, card_erase_of_mem hvN, hH_D_c] at this
          unfold degIn at hcD3; omega
        have hvPortLe1 : degIn H D' v + degIn H W v ≤ 1 := by
          have hvC1 : 1 ≤ degIn H C_X v := card_pos.mpr ⟨c, (mem_nbrsIn H).mpr ⟨hcCX, (hH_CX c hcCX v).mpr hvc.symm |>.symm⟩⟩
          have hvDsub : insert w (nbrsIn H D' v) ⊆ nbrsIn H D v :=
            insert_subset ((mem_nbrsIn H).mpr ⟨hwD, hvwH⟩) (fun z hz => (mem_nbrsIn H).mpr ⟨hD'subD ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩)
          have hwNotD' : w ∉ nbrsIn H D' v := fun h => (mem_erase.mp ((mem_nbrsIn H).mp h).1).1 rfl
          have h1 := card_le_card hvDsub; rw [card_insert_of_notMem hwNotD'] at h1
          have := (hPspec v hvP).2.2; unfold degIn at hvC1 this ⊢; omega
        have hwPortLe1 : degIn H D' w + degIn H W w ≤ 1 := by
          have hwC1 : 1 ≤ degIn H C_X w := card_pos.mpr ⟨c, (mem_nbrsIn H).mpr ⟨hcCX, (hH_CX c hcCX w).mpr hwc.symm |>.symm⟩⟩
          have hwDsub : insert v (nbrsIn H D' w) ⊆ nbrsIn H D w :=
            insert_subset ((mem_nbrsIn H).mpr ⟨hvD, hvwH.symm⟩) (fun z hz => (mem_nbrsIn H).mpr ⟨hD'subD ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩)
          have hvNotD' : v ∉ nbrsIn H D' w := fun h => (mem_erase.mp (mem_of_mem_erase ((mem_nbrsIn H).mp h).1)).1 rfl
          have h1 := card_le_card hwDsub; rw [card_insert_of_notMem hvNotD'] at h1
          have := (hPspec w hwP).2.2; unfold degIn at hwC1 this ⊢; omega
        have hNoCX'_vw : ∀ x ∈ C_X', ¬ G.Adj x v ∧ ¬ G.Adj x w := fun x hx =>
          ⟨fun h => hvNotCX' x hx ((hH_CX x (mem_of_mem_erase hx) v).mpr h).symm,
           fun h => hwNotCX' x hx ((hH_CX x (mem_of_mem_erase hx) w).mpr h).symm⟩
        let cols3 : Fin 3 → Fin 5 := fun j => match j with | 0 => iX | 1 => i1 | 2 => i2
        have hcolsInj : Function.Injective cols3 := fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp [cols3] at hab ⊢ <;>
            first | exact (hX1 hab).elim | exact (hX2 hab).elim | exact (h12 hab).elim |
              exact (hX1 hab.symm).elim | exact (hX2 hab.symm).elim | exact (h12 hab.symm).elim
        have hiSNeCols : ∀ j : Fin 3, iS ≠ cols3 j := fun j => by fin_cases j; exact hSX; exact hS1; exact hS2
        have hiYNeCols : ∀ j : Fin 3, iY ≠ cols3 j := fun j => by fin_cases j; exact hYX; exact hY1; exact hY2
        have hUeq : insert c (insert v (insert w U')) = U := by
          ext x; simp only [U', U, C_X', D', mem_insert, mem_union, mem_erase]
          by_cases hxc : x = c; · subst x; simp [hcCX]
          · by_cases hxv : x = v; · subst x; simp [hvD]
            · by_cases hxw : x = w; · subst x; simp [hwD]
              · simp [hxc, hxv, hxw]
        have hcNotU' : c ∉ U' := by
          simp only [U', C_X', D', mem_union, mem_erase, not_or]
          exact ⟨⟨⟨⟨Finset.disjoint_right.mp hDSX hcCX, Finset.disjoint_right.mp hDYX hcCX⟩, fun h => h.1 rfl⟩,
            fun h => Finset.disjoint_left.mp hDXD hcCX h.2.2⟩,
            Finset.disjoint_left.mp hDXW hcCX⟩
        have hvNotU' : v ∉ U' := by
          simp only [U', C_X', D', mem_union, mem_erase, not_or]
          exact ⟨⟨⟨⟨Finset.disjoint_right.mp hDSD hvD, Finset.disjoint_right.mp hDYD hvD⟩,
            fun h => Finset.disjoint_left.mp hDXD h.2 hvD⟩, fun h => h.2.1 rfl⟩, Finset.disjoint_left.mp hDDW hvD⟩
        have hwNotU' : w ∉ U' := by
          simp only [U', C_X', D', mem_union, mem_erase, not_or]
          exact ⟨⟨⟨⟨Finset.disjoint_right.mp hDSD hwD, Finset.disjoint_right.mp hDYD hwD⟩,
            fun h => Finset.disjoint_left.mp hDXD h.2 hwD⟩, fun h => h.1 rfl⟩, Finset.disjoint_left.mp hDDW hwD⟩
        -- Unified lift helper for ANY valid reduced graph `H'`!
        have hLiftSub : ∀ (H' : SimpleGraph (Fin N)) [DecidableRel H'.Adj],
            (∀ a b, H.Adj a b → H'.Adj a b) →
            TriState5 G H' V C_S C_Y C_X' D' W I s q pS pY pX →
            (∀ g' : Fin N → Fin 5, IsProperOn H' U' 5 g' →
              ∀ pc ∈ nbrsIn H D' c, ∀ pv ∈ nbrsIn H D' v ∪ nbrsIn H W v, ∀ pw ∈ nbrsIn H D' w ∪ nbrsIn H W w,
                ¬ (g' pc = g' pv ∧ g' pc = g' pw)) →
            TriCount5ResultOf G H C_S C_Y C_X D W I s (q + 1) pX iS iY iX i1 i2
              (match triCount5_fn G pS pY pX iS iY iX i1 i2 q H' C_S C_Y C_X' D' W I with
               | some g' => some (liftTriangle_fn H U' c v w cols3 g')
               | none => none) := by
          intro H' _ hH'mono hH'st hH'forb
          have hsub := ih H' C_S C_Y C_X' D' W I hH'st
          cases hrec : triCount5_fn G pS pY pX iS iY iX i1 i2 q H' C_S C_Y C_X' D' W I with
          | some g' =>
            rw [hrec] at hsub
            obtain ⟨hg'P, hSYg', hSc, hYc, hXc, h1c, h2c⟩ := hsub
            have hNotSY : ∀ u ∈ U', (∃ k : Fin 3, g' u = cols3 k) → u ∉ C_S ∪ C_Y := fun u _ ⟨k, hk⟩ huSY => by
              rcases hSYg' u huSY with h | h
              · exact hiSNeCols k (h.symm.trans hk)
              · exact hiYNeCols k (h.symm.trans hk)
            have hdC : ((nbrsIn H U' c).filter (fun u => ∃ k : Fin 3, g' u = cols3 k)).card ≤ 1 := by
              have hsub' : (nbrsIn H U' c).filter (fun u => ∃ k : Fin 3, g' u = cols3 k) ⊆ nbrsIn H D' c := fun u hu => by
                obtain ⟨huN, hk⟩ := mem_filter.mp hu
                obtain ⟨huU', hcu⟩ := (mem_nbrsIn H).mp huN
                rcases mem_union.mp huU' with hu4 | huW
                · rcases mem_union.mp hu4 with hu3 | huD'
                  · rcases mem_union.mp hu3 with huSY | huCX'
                    · exact (hNotSY u huU' hk huSY).elim
                    · exact (hCXiH c hcCX u (mem_of_mem_erase huCX') hcu).elim
                  · exact (mem_nbrsIn H).mpr ⟨huD', hcu⟩
                · exact (hWmiss u huW c (mem_union_right _ hcCX) hcu.symm).elim
              exact (card_le_card hsub').trans hcPortLe1
            have hdV : ((nbrsIn H U' v).filter (fun u => ∃ k : Fin 3, g' u = cols3 k)).card ≤ 1 := by
              have hsub' : (nbrsIn H U' v).filter (fun u => ∃ k : Fin 3, g' u = cols3 k) ⊆ nbrsIn H D' v ∪ nbrsIn H W v := fun u hu => by
                obtain ⟨huN, hk⟩ := mem_filter.mp hu
                obtain ⟨huU', hvu⟩ := (mem_nbrsIn H).mp huN
                rcases mem_union.mp huU' with hu4 | huW
                · rcases mem_union.mp hu4 with hu3 | huD'
                  · rcases mem_union.mp hu3 with huSY | huCX'
                    · exact (hNotSY u huU' hk huSY).elim
                    · exact (hvNotCX' u huCX' hvu).elim
                  · exact mem_union_left _ ((mem_nbrsIn H).mpr ⟨huD', hvu⟩)
                · exact mem_union_right _ ((mem_nbrsIn H).mpr ⟨huW, hvu⟩)
              have := (card_le_card hsub').trans (card_union_le _ _); unfold degIn at hvPortLe1; omega
            have hdW : ((nbrsIn H U' w).filter (fun u => ∃ k : Fin 3, g' u = cols3 k)).card ≤ 1 := by
              have hsub' : (nbrsIn H U' w).filter (fun u => ∃ k : Fin 3, g' u = cols3 k) ⊆ nbrsIn H D' w ∪ nbrsIn H W w := fun u hu => by
                obtain ⟨huN, hk⟩ := mem_filter.mp hu
                obtain ⟨huU', hwu⟩ := (mem_nbrsIn H).mp huN
                rcases mem_union.mp huU' with hu4 | huW
                · rcases mem_union.mp hu4 with hu3 | huD'
                  · rcases mem_union.mp hu3 with huSY | huCX'
                    · exact (hNotSY u huU' hk huSY).elim
                    · exact (hwNotCX' u huCX' hwu).elim
                  · exact mem_union_left _ ((mem_nbrsIn H).mpr ⟨huD', hwu⟩)
                · exact mem_union_right _ ((mem_nbrsIn H).mpr ⟨huW, hwu⟩)
              have := (card_le_card hsub').trans (card_union_le _ _); unfold degIn at hwPortLe1; omega
            have hNot3 : ¬ (∃ k : Fin 3,
                (∃ pc ∈ nbrsIn H U' c, g' pc = cols3 k) ∧
                (∃ pv ∈ nbrsIn H U' v, g' pv = cols3 k) ∧
                (∃ pw ∈ nbrsIn H U' w, g' pw = cols3 k)) := by
              rintro ⟨k, ⟨pc, hpc, hgpc⟩, ⟨pv, hpv, hgpv⟩, ⟨pw, hpw, hgpw⟩⟩
              have hpcD' : pc ∈ nbrsIn H D' c := by
                obtain ⟨huU', hcu⟩ := (mem_nbrsIn H).mp hpc
                rcases mem_union.mp huU' with hu4 | huW
                · rcases mem_union.mp hu4 with hu3 | huD'
                  · rcases mem_union.mp hu3 with huSY | huCX'
                    · exact (hNotSY pc huU' ⟨k, hgpc⟩ huSY).elim
                    · exact (hCXiH c hcCX pc (mem_of_mem_erase huCX') hcu).elim
                  · exact (mem_nbrsIn H).mpr ⟨huD', hcu⟩
                · exact (hWmiss pc huW c (mem_union_right _ hcCX) hcu.symm).elim
              have hpvDW : pv ∈ nbrsIn H D' v ∪ nbrsIn H W v := by
                obtain ⟨huU', hvu⟩ := (mem_nbrsIn H).mp hpv
                rcases mem_union.mp huU' with hu4 | huW
                · rcases mem_union.mp hu4 with hu3 | huD'
                  · rcases mem_union.mp hu3 with huSY | huCX'
                    · exact (hNotSY pv huU' ⟨k, hgpv⟩ huSY).elim
                    · exact (hvNotCX' pv huCX' hvu).elim
                  · exact mem_union_left _ ((mem_nbrsIn H).mpr ⟨huD', hvu⟩)
                · exact mem_union_right _ ((mem_nbrsIn H).mpr ⟨huW, hvu⟩)
              have hpwDW : pw ∈ nbrsIn H D' w ∪ nbrsIn H W w := by
                obtain ⟨huU', hwu⟩ := (mem_nbrsIn H).mp hpw
                rcases mem_union.mp huU' with hu4 | huW
                · rcases mem_union.mp hu4 with hu3 | huD'
                  · rcases mem_union.mp hu3 with huSY | huCX'
                    · exact (hNotSY pw huU' ⟨k, hgpw⟩ huSY).elim
                    · exact (hwNotCX' pw huCX' hwu).elim
                  · exact mem_union_left _ ((mem_nbrsIn H).mpr ⟨huD', hwu⟩)
                · exact mem_union_right _ ((mem_nbrsIn H).mpr ⟨huW, hwu⟩)
              exact hH'forb g' hg'P pc hpcD' pv hpvDW pw hpwDW ⟨hgpc.trans hgpv.symm, hgpc.trans hgpw.symm⟩
            have hg'PH : IsProperOn H U' 5 g' := fun a ha b hb hab => hg'P a ha b hb (hH'mono a b hab)
            have ⟨hgP, hgEqU', _, hcards, hother⟩ :=
              liftTriangle_fn_spec H hcNotU' hvNotU' hwNotU' hcv hcw hvw hcolsInj hg'PH hdC hdV hdW hNot3
            rw [hUeq] at hgP hcards hother
            have hc0 : cols3 0 = iX := rfl
            have hc1 : cols3 1 = i1 := rfl
            have hc2 : cols3 2 = i2 := rfl
            refine ⟨hgP, fun u hu => ?_,
              by rw [hother iS hiSNeCols]; exact hSc,
              by rw [hother iY hiYNeCols]; exact hYc,
              by have h0 := hcards 0; rw [hc0] at h0; rw [h0, hXc],
              by have h1 := hcards 1; rw [hc1] at h1; rw [h1, h1c],
              by have h2 := hcards 2; rw [hc2] at h2; rw [h2, h2c]⟩
            have huU' : u ∈ U' := mem_union_left _ (mem_union_left _ (mem_union_left _ hu))
            rw [hgEqU' u huU']; exact hSYg' u hu
          | none =>
            rw [hrec] at hsub
            rcases hsub with ⟨hpX0, hFree2, hNoMark⟩ | ⟨hpX2, hIge⟩
            · left
              have hDegD'eq : ∀ x ∈ C_X', degIn G D' x = degIn G D x := fun x hx => by
                have hEq : nbrsIn G D' x = nbrsIn G D x := by
                  ext z; simp only [D', mem_nbrsIn, mem_erase]
                  constructor
                  · rintro ⟨⟨_, _, h1⟩, h2⟩; exact ⟨h1, h2⟩
                  · rintro ⟨h1, h2⟩
                    have hzw : z ≠ w := fun e => (hNoCX'_vw x hx).2 (e ▸ h2)
                    have hzv : z ≠ v := fun e => (hNoCX'_vw x hx).1 (e ▸ h2)
                    exact ⟨⟨hzw, hzv, h1⟩, h2⟩
                unfold degIn; rw [hEq]
              have hsubF : C_X'.filter (fun x => degIn G D' x = 5) ⊆ C_X.filter (fun x => degIn G D x = 5) := fun x hx => by
                obtain ⟨hxCX', h5⟩ := mem_filter.mp hx
                exact mem_filter.mpr ⟨mem_of_mem_erase hxCX', (hDegD'eq x hxCX').symm.trans h5⟩
              refine ⟨hpX0, hFree2.trans (card_le_card hsubF), fun m hm y hy ⟨hym, hy1⟩ => ?_⟩
              have hmM : m ∈ Marks := by unfold Marks; rw [ite_eq_left hpX0]; exact hm
              have hmc : m ≠ c := fun e => (mem_sdiff.mp hcU).2 (e ▸ hmM)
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
              exact hNoMark m (mem_filter.mpr ⟨mem_erase.mpr ⟨hmc, hmCX⟩, (mem_filter.mp hm).2⟩) y hyD' ⟨hym, hy1'⟩
            · exact Or.inr ⟨hpX2, hIge⟩
        -- Common invariant parts for ANY `H'` preserving `H`-edges on `C_S ∪ C_Y ∪ C_X' ∪ I`, `W`-indep, `W`-miss, `D'`-bip/deg2, and `P'`-deg3!
        have hMode' : (pX = 0 ∧ pY = 0 ∧ pS = 1 ∧ W = ∅ ∧ I = ∅ ∧
            (C_X'.filter (fun x => degIn G C_S x = 0)).Nonempty ∧ (C_Y.filter (fun x => degIn G C_S x = 0)).Nonempty) ∨
            (2 ≤ pX ∧ 2 ≤ pY ∧ 2 ≤ pS ∧ ∀ x ∈ C_X', degIn G D' x ≤ 4) := by
          rcases hMode with ⟨hp0, hpY0, hpS1, hW0, hI0, ⟨m0, hm0⟩, hYne⟩ | ⟨hp2, hpY2, hpS2, hAll4⟩
          · left; refine ⟨hp0, hpY0, hpS1, hW0, hI0, ⟨m0, mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => (mem_sdiff.mp hcU).2 (by
              unfold Marks; simp [hp0, e ▸ (mem_filter.mp hm0).1, e ▸ (mem_filter.mp hm0).2]), (mem_filter.mp hm0).1⟩, (mem_filter.mp hm0).2⟩⟩, hYne⟩
          · right; exact ⟨hp2, hpY2, hpS2, fun x hx => (degIn_mono G hD'subD x).trans (hAll4 x (mem_of_mem_erase hx))⟩
        have hCX'c : C_X'.card + pX = q := by rw [card_erase_of_mem hcCX]; have := card_pos.mpr ⟨c, hcCX⟩; omega
        have hD'c : D'.card = 2 * q + 1 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hwD⟩), card_erase_of_mem hvD, hDc]; omega
        have hMakeSt : ∀ (H' : SimpleGraph (Fin N)) [DecidableRel H'.Adj],
            (∀ a b, H.Adj a b → H'.Adj a b) →
            (∀ x ∈ C_S ∪ C_Y ∪ C_X' ∪ I, ∀ y, H'.Adj x y ↔ H.Adj x y) →
            IsIndep H' W →
            (∀ w' ∈ W, ∀ u ∈ C_S ∪ C_Y ∪ C_X', ¬ H'.Adj w' u) →
            IsBipartiteOn H' D' →
            (∀ y ∈ D', degIn H' D' y ≤ 2) →
            (∀ y ∈ D' \ I, degIn H' C_X' y + degIn H' D' y + degIn H' W y ≤ 3) →
            TriState5 G H' V C_S C_Y C_X' D' W I s q pS pY pX := fun H' _ hm hout' hwi' hwm' hbip' hd2' hp3' =>
          ⟨hCSv, hCYv, Subset.trans (erase_subset _ _) hCXv, Subset.trans hD'subD hDv, hWv, hID',
            hDSY, Disjoint.mono_right (erase_subset _ _) hDSX, Disjoint.mono_right hD'subD hDSD, hDSW,
            Disjoint.mono_right (erase_subset _ _) hDYX, Disjoint.mono_right hD'subD hDYD, hDYW,
            Disjoint.mono (erase_subset _ _) hD'subD hDXD, Disjoint.mono_left (erase_subset _ _) hDXW, Disjoint.mono_left hD'subD hDDW,
            hCSc, hCYc, hCX'c, hD'c, hWc, hMode',
            fun a ha b hb h => hCSiH a ha b hb ((hout' a (mem_union_left _ (mem_union_left _ (mem_union_left _ ha))) b).mp h),
            fun a ha b hb h => hCYiH a ha b hb ((hout' a (mem_union_left _ (mem_union_left _ (mem_union_right _ ha))) b).mp h),
            fun a ha b hb h => hCXiH a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ((hout' a (mem_union_left _ (mem_union_right _ ha)) b).mp h),
            hwi', hwm', fun a b h => hm a b (hMono a b h),
            fun x hx y => (hout' x hx y).trans (hOut x (by
              rcases mem_union.mp hx with h3 | hI
              · rcases mem_union.mp h3 with h2 | hX
                · exact mem_union_left _ (mem_union_left _ h2)
                · exact mem_union_left _ (mem_union_right _ (mem_of_mem_erase hX))
              · exact mem_union_right _ hI) y),
            hbip', hd2', fun y hy => ⟨by
              have h0 := (hIspec y hy).1
              have hEq : nbrsIn H' D' y ⊆ nbrsIn H D y := fun z hz =>
                (mem_nbrsIn H).mpr ⟨hD'subD ((mem_nbrsIn H').mp hz).1, (hout' y (mem_union_right _ hy) z).mp ((mem_nbrsIn H').mp hz).2⟩
              have := card_le_card hEq; unfold degIn at h0 ⊢; omega,
              (hIspec y hy).2.1, (hIspec y hy).2.2.1,
              by have := (degIn_mono G (erase_subset c C_X) y).trans (le_of_eq (hIspec y hy).2.2.2); change degIn G (C_X.erase c) y = 0; omega⟩,
            fun y hy => ⟨(hPspec y (mem_sdiff.mpr ⟨hD'subD (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩)).1,
              (hPspec y (mem_sdiff.mpr ⟨hD'subD (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩)).2.1, hp3' y hy⟩⟩
        -- Helper for Cases B, C, D when Case A does NOT apply!
        have hNotCaseA : ¬ ((nbrsIn H D' v).Nonempty ∧ (nbrsIn H D' w).Nonempty) →
            TriCount5ResultOf G H C_S C_Y C_X D W I s (q + 1) pX iS iY iX i1 i2
              (match
                (match findFin (fun x => x ∈ nbrsIn H D' c), findFin (fun x => x ∈ nbrsIn H W v) with
                | some ⟨pc, _⟩, some ⟨pv, _⟩ =>
                    triCount5_fn G pS pY pX iS iY iX i1 i2 q (addEdge H pv pc) C_S C_Y C_X' D' W I
                | _, _ =>
                  match findFin (fun x => x ∈ nbrsIn H D' c), findFin (fun x => x ∈ nbrsIn H W w) with
                  | some ⟨pc, _⟩, some ⟨pw, _⟩ =>
                      triCount5_fn G pS pY pX iS iY iX i1 i2 q (addEdge H pw pc) C_S C_Y C_X' D' W I
                  | _, _ =>
                      triCount5_fn G pS pY pX iS iY iX i1 i2 q H C_S C_Y C_X' D' W I) with
               | some g' => some (liftTriangle_fn H U' c v w cols3 g')
               | none => none) := by
          intro hNoA
          have hNotCaseAB : ¬ ((nbrsIn H D' c).Nonempty ∧ (nbrsIn H W v).Nonempty) →
              TriCount5ResultOf G H C_S C_Y C_X D W I s (q + 1) pX iS iY iX i1 i2
                (match
                  (match findFin (fun x => x ∈ nbrsIn H D' c), findFin (fun x => x ∈ nbrsIn H W w) with
                  | some ⟨pc, _⟩, some ⟨pw, _⟩ =>
                      triCount5_fn G pS pY pX iS iY iX i1 i2 q (addEdge H pw pc) C_S C_Y C_X' D' W I
                  | _, _ =>
                      triCount5_fn G pS pY pX iS iY iX i1 i2 q H C_S C_Y C_X' D' W I) with
                 | some g' => some (liftTriangle_fn H U' c v w cols3 g')
                 | none => none) := by
            intro hNoB
            have hCaseD : ¬ ((nbrsIn H D' c).Nonempty ∧ (nbrsIn H W w).Nonempty) →
                TriCount5ResultOf G H C_S C_Y C_X D W I s (q + 1) pX iS iY iX i1 i2
                  (match triCount5_fn G pS pY pX iS iY iX i1 i2 q H C_S C_Y C_X' D' W I with
                   | some g' => some (liftTriangle_fn H U' c v w cols3 g')
                   | none => none) := fun hNoC =>
              hLiftSub H (fun _ _ h => h)
                (hMakeSt H (fun _ _ h => h) (fun _ _ _ => Iff.rfl) hWiH
                  (fun w' hw' u hu => hWmiss w' hw' u (by
                    rcases mem_union.mp hu with h2 | hX; exact mem_union_left _ h2
                    exact mem_union_right _ (mem_of_mem_erase hX)))
                  (isBipartiteOn_subset H hD'subD hBip) (fun y hy => (degIn_mono H hD'subD y).trans (hD2 y (hD'subD hy)))
                  (fun y hy => by
                    have h3 := (hPspec y (mem_sdiff.mpr ⟨hD'subD (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩)).2.2
                    have h1 : degIn H C_X' y ≤ degIn H C_X y := degIn_mono H (erase_subset c C_X) y
                    have h2 : degIn H D' y ≤ degIn H D y := degIn_mono H hD'subD y
                    omega))
                (fun _ _ pc hpc pv hpv pw hpw _ => by
                  rcases mem_union.mp hpv with hpvD | hpvW
                  · rcases mem_union.mp hpw with hpwD | hpwW
                    · exact hNoA ⟨⟨pv, hpvD⟩, ⟨pw, hpwD⟩⟩
                    · exact hNoC ⟨⟨pc, hpc⟩, ⟨pw, hpwW⟩⟩
                  · exact hNoB ⟨⟨pc, hpc⟩, ⟨pv, hpvW⟩⟩)
            cases hfc : findFin (fun x => x ∈ nbrsIn H D' c) with
            | none =>
                dsimp only
                exact hCaseD (fun ⟨⟨pc, hpc⟩, _⟩ => (findFin_eq_none_iff _).mp hfc pc hpc)
            | some wpc =>
                cases hfww : findFin (fun x => x ∈ nbrsIn H W w) with
                | none =>
                    dsimp only
                    exact hCaseD (fun ⟨_, ⟨pw, hpw⟩⟩ => (findFin_eq_none_iff _).mp hfww pw hpw)
                | some wpw =>
                    obtain ⟨pc, hpc⟩ := wpc; obtain ⟨pw, hpw⟩ := wpw
                    obtain ⟨hpcD', hcpc⟩ := (mem_nbrsIn H).mp hpc
                    obtain ⟨hpwW, hwpw⟩ := (mem_nbrsIn H).mp hpw
                    have hpwpc : pw ≠ pc := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpcD')) hpwW
                    have hpcNotI : pc ∉ I := fun h => by
                      have h0 := (hIspec pc h).2.2.2
                      have := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨hcCX, (hH_CX c hcCX pc).mp hcpc |>.symm⟩⟩
                      unfold degIn at h0; omega
                    have hmono' : ∀ a b, H.Adj a b → (addEdge H pw pc).Adj a b := fun _ _ h => Or.inl h
                    have hout' : ∀ x, x ≠ pw → x ≠ pc → ∀ y, (addEdge H pw pc).Adj x y ↔ H.Adj x y := fun x h1 h2 y => by
                      constructor
                      · rintro (h | ⟨_, ⟨h1', _⟩ | ⟨h2', _⟩⟩)
                        · exact h
                        · exact (h1 h1').elim
                        · exact (h2 h2').elim
                      · exact Or.inl
                    have hD'eqH : ∀ a ∈ D', ∀ b ∈ D', (addEdge H pw pc).Adj a b ↔ H.Adj a b := fun a ha b hb => by
                      have hapw : a ≠ pw := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ ha)) hpwW
                      have hbpw : b ≠ pw := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hb)) hpwW
                      constructor
                      · rintro (h | ⟨_, ⟨h1', _⟩ | ⟨_, h2'⟩⟩)
                        · exact h
                        · exact (hapw h1').elim
                        · exact (hbpw h2').elim
                      · exact Or.inl
                    refine hLiftSub (addEdge H pw pc) hmono' (hMakeSt (addEdge H pw pc) hmono' ?_ ?_ ?_ ?_ ?_ ?_) ?_
                    · intro x hx y
                      have hxpw : x ≠ pw := fun e => by
                        simp only [mem_union] at hx
                        rcases hx with ((hS | hY) | hX) | hI
                        · exact Finset.disjoint_left.mp hDSW hS (e ▸ hpwW)
                        · exact Finset.disjoint_left.mp hDYW hY (e ▸ hpwW)
                        · exact Finset.disjoint_left.mp hDXW (mem_of_mem_erase hX) (e ▸ hpwW)
                        · exact Finset.disjoint_left.mp hDDW (hID hI) (e ▸ hpwW)
                      have hxpc : x ≠ pc := fun e => by
                        simp only [mem_union] at hx
                        rcases hx with ((hS | hY) | hX) | hI
                        · exact Finset.disjoint_left.mp hDSD hS (hD'subD (e ▸ hpcD'))
                        · exact Finset.disjoint_left.mp hDYD hY (hD'subD (e ▸ hpcD'))
                        · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX) (hD'subD (e ▸ hpcD'))
                        · exact hpcNotI (e ▸ hI)
                      exact hout' x hxpw hxpc y
                    · intro a ha b hb h
                      have hapc : a ≠ pc := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpcD')) ha
                      have hbpc : b ≠ pc := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpcD')) hb
                      rcases h with h | ⟨_, ⟨_, h2'⟩ | ⟨h1', _⟩⟩
                      · exact hWiH a ha b hb h
                      · exact (hbpc h2').elim
                      · exact (hapc h1').elim
                    · intro w' hw' u hu h
                      have hupw : u ≠ pw := fun e => by
                        simp only [mem_union] at hu
                        rcases hu with (hS | hY) | hX
                        · exact Finset.disjoint_left.mp hDSW hS (e ▸ hpwW)
                        · exact Finset.disjoint_left.mp hDYW hY (e ▸ hpwW)
                        · exact Finset.disjoint_left.mp hDXW (mem_of_mem_erase hX) (e ▸ hpwW)
                      have hupc : u ≠ pc := fun e => by
                        simp only [mem_union] at hu
                        rcases hu with (hS | hY) | hX
                        · exact Finset.disjoint_left.mp hDSD hS (hD'subD (e ▸ hpcD'))
                        · exact Finset.disjoint_left.mp hDYD hY (hD'subD (e ▸ hpcD'))
                        · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX) (hD'subD (e ▸ hpcD'))
                      exact hWmiss w' hw' u (by
                        rcases mem_union.mp hu with h2 | hX; exact mem_union_left _ h2
                        exact mem_union_right _ (mem_of_mem_erase hX)) ((hout' u hupw hupc w').mp h.symm).symm
                    · obtain ⟨A, hAD', hAi, hBi⟩ := isBipartiteOn_subset H hD'subD hBip
                      exact ⟨A, hAD', fun a ha b hb h => hAi a ha b hb ((hD'eqH a (hAD' ha) b (hAD' hb)).mp h),
                        fun a ha b hb h => hBi a ha b hb ((hD'eqH a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1).mp h)⟩
                    · intro y hy
                      have hEq : nbrsIn (addEdge H pw pc) D' y = nbrsIn H D' y := by
                        ext z; simp only [mem_nbrsIn]; exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hD'eqH y hy z hz).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, (hD'eqH y hy z hz).mpr h⟩⟩
                      unfold degIn; rw [hEq]; exact (degIn_mono H hD'subD y).trans (hD2 y (hD'subD hy))
                    · intro y hy
                      have hyD' := (mem_sdiff.mp hy).1
                      have hyP : y ∈ P := mem_sdiff.mpr ⟨hD'subD hyD', (mem_sdiff.mp hy).2⟩
                      have hDle : degIn (addEdge H pw pc) D' y ≤ degIn H D y := by
                        have hEq : nbrsIn (addEdge H pw pc) D' y = nbrsIn H D' y := by
                          ext z; simp only [mem_nbrsIn]; exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hD'eqH y hyD' z hz).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, (hD'eqH y hyD' z hz).mpr h⟩⟩
                        unfold degIn; rw [hEq]; exact degIn_mono H hD'subD y
                      have hCXeq : nbrsIn (addEdge H pw pc) C_X' y = nbrsIn H C_X' y := by
                        ext z; simp only [mem_nbrsIn]
                        constructor
                        · rintro ⟨hzX, h⟩
                          have hzpw : z ≠ pw := fun e => Finset.disjoint_left.mp hDXW (mem_of_mem_erase hzX) (e ▸ hpwW)
                          have hzpc : z ≠ pc := fun e => Finset.disjoint_left.mp hDXD (mem_of_mem_erase hzX) (hD'subD (e ▸ hpcD'))
                          exact ⟨hzX, ((hout' z hzpw hzpc y).mp h.symm).symm⟩
                        · rintro ⟨hzX, h⟩; exact ⟨hzX, hmono' _ _ h⟩
                      have h3 := (hPspec y hyP).2.2
                      by_cases hypc : y = pc
                      · subst y
                        have hCXdec : degIn (addEdge H pw pc) C_X' pc + 1 ≤ degIn H C_X pc := by
                          have hsub : insert c (nbrsIn H C_X' pc) ⊆ nbrsIn H C_X pc :=
                            insert_subset ((mem_nbrsIn H).mpr ⟨hcCX, hcpc.symm⟩) (fun z hz => (mem_nbrsIn H).mpr ⟨mem_of_mem_erase ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩)
                          have hcN : c ∉ nbrsIn H C_X' pc := fun h => (mem_erase.mp ((mem_nbrsIn H).mp h).1).1 rfl
                          have h1 := card_le_card hsub; rw [card_insert_of_notMem hcN] at h1
                          unfold degIn; rw [hCXeq]; exact h1
                        have hWinc : degIn (addEdge H pw pc) W pc ≤ degIn H W pc + 1 := by
                          have hsub : nbrsIn (addEdge H pw pc) W pc ⊆ insert pw (nbrsIn H W pc) := fun z hz => by
                            obtain ⟨hzW, h⟩ := (mem_nbrsIn _).mp hz
                            rcases h with h | ⟨_, ⟨h1, _⟩ | ⟨_, rfl⟩⟩
                            · exact mem_insert_of_mem ((mem_nbrsIn H).mpr ⟨hzW, h⟩)
                            · exact (hpwpc h1.symm).elim
                            · exact mem_insert_self _ _
                          exact (card_le_card hsub).trans (card_insert_le _ _)
                        omega
                      · have hypw : y ≠ pw := fun e => Finset.disjoint_left.mp hDDW (hD'subD hyD') (e ▸ hpwW)
                        have hWeq : nbrsIn (addEdge H pw pc) W y = nbrsIn H W y := by
                          ext z; simp only [mem_nbrsIn]; exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hout' y hypw hypc z).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, hmono' _ _ h⟩⟩
                        have hCXle : degIn (addEdge H pw pc) C_X' y ≤ degIn H C_X y := by
                          unfold degIn; rw [hCXeq]; exact degIn_mono H (erase_subset _ _) y
                        have hWeq' : degIn (addEdge H pw pc) W y = degIn H W y := by unfold degIn; rw [hWeq]
                        omega
                    · intro g' hg'P pc' hpc' _ _ pw' hpw' ⟨_, h2⟩
                      have hpc'eq : pc' = pc := card_le_one.mp hcPortLe1 pc' hpc' pc hpc
                      have hpw'eq : pw' = pw := by
                        rcases mem_union.mp hpw' with hD | hW
                        · have := card_pos.mpr ⟨pw', hD⟩; have := card_pos.mpr ⟨pw, hpw⟩; unfold degIn at hwPortLe1; omega
                        · exact card_le_one.mp (by unfold degIn at hwPortLe1; omega) pw' hW pw hpw
                      have hpwU' : pw ∈ U' := mem_union_right _ hpwW
                      have hpcU' : pc ∈ U' := mem_union_left _ (mem_union_right _ hpcD')
                      exact hg'P pw hpwU' pc hpcU' (Or.inr ⟨hpwpc, Or.inl ⟨rfl, rfl⟩⟩) (hpc'eq ▸ hpw'eq ▸ h2.symm)
          cases hfc : findFin (fun x => x ∈ nbrsIn H D' c) with
          | none =>
              dsimp only
              have h := hNotCaseAB (fun ⟨⟨pc, hpc⟩, _⟩ => (findFin_eq_none_iff _).mp hfc pc hpc)
              simpa only [hfc] using h
          | some wpc =>
              cases hfwv : findFin (fun x => x ∈ nbrsIn H W v) with
              | none =>
                  dsimp only
                  have h := hNotCaseAB (fun ⟨_, ⟨pv, hpv⟩⟩ => (findFin_eq_none_iff _).mp hfwv pv hpv)
                  simpa only [hfc] using h
              | some wpv =>
                  obtain ⟨pc, hpc⟩ := wpc; obtain ⟨pv, hpv⟩ := wpv
                  obtain ⟨hpcD', hcpc⟩ := (mem_nbrsIn H).mp hpc
                  obtain ⟨hpvW, hvpv⟩ := (mem_nbrsIn H).mp hpv
                  have hpvpc : pv ≠ pc := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpcD')) hpvW
                  have hpcNotI : pc ∉ I := fun h => by
                    have h0 := (hIspec pc h).2.2.2
                    have := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨hcCX, (hH_CX c hcCX pc).mp hcpc |>.symm⟩⟩
                    unfold degIn at h0; omega
                  have hmono' : ∀ a b, H.Adj a b → (addEdge H pv pc).Adj a b := fun _ _ h => Or.inl h
                  have hout' : ∀ x, x ≠ pv → x ≠ pc → ∀ y, (addEdge H pv pc).Adj x y ↔ H.Adj x y := fun x h1 h2 y => by
                    constructor
                    · rintro (h | ⟨_, ⟨h1', _⟩ | ⟨h2', _⟩⟩)
                      · exact h
                      · exact (h1 h1').elim
                      · exact (h2 h2').elim
                    · exact Or.inl
                  have hD'eqH : ∀ a ∈ D', ∀ b ∈ D', (addEdge H pv pc).Adj a b ↔ H.Adj a b := fun a ha b hb => by
                    have hapv : a ≠ pv := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ ha)) hpvW
                    have hbpv : b ≠ pv := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hb)) hpvW
                    constructor
                    · rintro (h | ⟨_, ⟨h1', _⟩ | ⟨_, h2'⟩⟩)
                      · exact h
                      · exact (hapv h1').elim
                      · exact (hbpv h2').elim
                    · exact Or.inl
                  refine hLiftSub (addEdge H pv pc) hmono' (hMakeSt (addEdge H pv pc) hmono' ?_ ?_ ?_ ?_ ?_ ?_) ?_
                  · intro x hx y
                    have hxpv : x ≠ pv := fun e => by
                      simp only [mem_union] at hx
                      rcases hx with ((hS | hY) | hX) | hI
                      · exact Finset.disjoint_left.mp hDSW hS (e ▸ hpvW)
                      · exact Finset.disjoint_left.mp hDYW hY (e ▸ hpvW)
                      · exact Finset.disjoint_left.mp hDXW (mem_of_mem_erase hX) (e ▸ hpvW)
                      · exact Finset.disjoint_left.mp hDDW (hID hI) (e ▸ hpvW)
                    have hxpc : x ≠ pc := fun e => by
                      simp only [mem_union] at hx
                      rcases hx with ((hS | hY) | hX) | hI
                      · exact Finset.disjoint_left.mp hDSD hS (hD'subD (e ▸ hpcD'))
                      · exact Finset.disjoint_left.mp hDYD hY (hD'subD (e ▸ hpcD'))
                      · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX) (hD'subD (e ▸ hpcD'))
                      · exact hpcNotI (e ▸ hI)
                    exact hout' x hxpv hxpc y
                  · intro a ha b hb h
                    have hapc : a ≠ pc := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpcD')) ha
                    have hbpc : b ≠ pc := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpcD')) hb
                    rcases h with h | ⟨_, ⟨_, h2'⟩ | ⟨h1', _⟩⟩
                    · exact hWiH a ha b hb h
                    · exact (hbpc h2').elim
                    · exact (hapc h1').elim
                  · intro w' hw' u hu h
                    have hupv : u ≠ pv := fun e => by
                      simp only [mem_union] at hu
                      rcases hu with (hS | hY) | hX
                      · exact Finset.disjoint_left.mp hDSW hS (e ▸ hpvW)
                      · exact Finset.disjoint_left.mp hDYW hY (e ▸ hpvW)
                      · exact Finset.disjoint_left.mp hDXW (mem_of_mem_erase hX) (e ▸ hpvW)
                    have hupc : u ≠ pc := fun e => by
                      simp only [mem_union] at hu
                      rcases hu with (hS | hY) | hX
                      · exact Finset.disjoint_left.mp hDSD hS (hD'subD (e ▸ hpcD'))
                      · exact Finset.disjoint_left.mp hDYD hY (hD'subD (e ▸ hpcD'))
                      · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX) (hD'subD (e ▸ hpcD'))
                    exact hWmiss w' hw' u (by
                      rcases mem_union.mp hu with h2 | hX; exact mem_union_left _ h2
                      exact mem_union_right _ (mem_of_mem_erase hX)) ((hout' u hupv hupc w').mp h.symm).symm
                  · obtain ⟨A, hAD', hAi, hBi⟩ := isBipartiteOn_subset H hD'subD hBip
                    exact ⟨A, hAD', fun a ha b hb h => hAi a ha b hb ((hD'eqH a (hAD' ha) b (hAD' hb)).mp h),
                      fun a ha b hb h => hBi a ha b hb ((hD'eqH a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1).mp h)⟩
                  · intro y hy
                    have hEq : nbrsIn (addEdge H pv pc) D' y = nbrsIn H D' y := by
                      ext z; simp only [mem_nbrsIn]; exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hD'eqH y hy z hz).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, (hD'eqH y hy z hz).mpr h⟩⟩
                    unfold degIn; rw [hEq]; exact (degIn_mono H hD'subD y).trans (hD2 y (hD'subD hy))
                  · intro y hy
                    have hyD' := (mem_sdiff.mp hy).1
                    have hyP : y ∈ P := mem_sdiff.mpr ⟨hD'subD hyD', (mem_sdiff.mp hy).2⟩
                    have hDle : degIn (addEdge H pv pc) D' y ≤ degIn H D y := by
                      have hEq : nbrsIn (addEdge H pv pc) D' y = nbrsIn H D' y := by
                        ext z; simp only [mem_nbrsIn]; exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hD'eqH y hyD' z hz).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, (hD'eqH y hyD' z hz).mpr h⟩⟩
                      unfold degIn; rw [hEq]; exact degIn_mono H hD'subD y
                    have hCXeq : nbrsIn (addEdge H pv pc) C_X' y = nbrsIn H C_X' y := by
                      ext z; simp only [mem_nbrsIn]
                      constructor
                      · rintro ⟨hzX, h⟩
                        have hzpv : z ≠ pv := fun e => Finset.disjoint_left.mp hDXW (mem_of_mem_erase hzX) (e ▸ hpvW)
                        have hzpc : z ≠ pc := fun e => Finset.disjoint_left.mp hDXD (mem_of_mem_erase hzX) (hD'subD (e ▸ hpcD'))
                        exact ⟨hzX, ((hout' z hzpv hzpc y).mp h.symm).symm⟩
                      · rintro ⟨hzX, h⟩; exact ⟨hzX, hmono' _ _ h⟩
                    have h3 := (hPspec y hyP).2.2
                    by_cases hypc : y = pc
                    · subst y
                      have hCXdec : degIn (addEdge H pv pc) C_X' pc + 1 ≤ degIn H C_X pc := by
                        have hsub : insert c (nbrsIn H C_X' pc) ⊆ nbrsIn H C_X pc :=
                          insert_subset ((mem_nbrsIn H).mpr ⟨hcCX, hcpc.symm⟩) (fun z hz => (mem_nbrsIn H).mpr ⟨mem_of_mem_erase ((mem_nbrsIn H).mp hz).1, ((mem_nbrsIn H).mp hz).2⟩)
                        have hcN : c ∉ nbrsIn H C_X' pc := fun h => (mem_erase.mp ((mem_nbrsIn H).mp h).1).1 rfl
                        have h1 := card_le_card hsub; rw [card_insert_of_notMem hcN] at h1
                        unfold degIn; rw [hCXeq]; exact h1
                      have hWinc : degIn (addEdge H pv pc) W pc ≤ degIn H W pc + 1 := by
                        have hsub : nbrsIn (addEdge H pv pc) W pc ⊆ insert pv (nbrsIn H W pc) := fun z hz => by
                          obtain ⟨hzW, h⟩ := (mem_nbrsIn _).mp hz
                          rcases h with h | ⟨_, ⟨h1, _⟩ | ⟨_, rfl⟩⟩
                          · exact mem_insert_of_mem ((mem_nbrsIn H).mpr ⟨hzW, h⟩)
                          · exact (hpvpc h1.symm).elim
                          · exact mem_insert_self _ _
                        exact (card_le_card hsub).trans (card_insert_le _ _)
                      omega
                    · have hypv : y ≠ pv := fun e => Finset.disjoint_left.mp hDDW (hD'subD hyD') (e ▸ hpvW)
                      have hWeq : nbrsIn (addEdge H pv pc) W y = nbrsIn H W y := by
                        ext z; simp only [mem_nbrsIn]; exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hout' y hypv hypc z).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, hmono' _ _ h⟩⟩
                      have hCXle : degIn (addEdge H pv pc) C_X' y ≤ degIn H C_X y := by
                        unfold degIn; rw [hCXeq]; exact degIn_mono H (erase_subset _ _) y
                      have hWeq' : degIn (addEdge H pv pc) W y = degIn H W y := by unfold degIn; rw [hWeq]
                      omega
                  · intro g' hg'P pc' hpc' pv' hpv' _ _ ⟨h1, _⟩
                    have hpc'eq : pc' = pc := card_le_one.mp hcPortLe1 pc' hpc' pc hpc
                    have hpv'eq : pv' = pv := by
                      rcases mem_union.mp hpv' with hD | hW
                      · have := card_pos.mpr ⟨pv', hD⟩; have := card_pos.mpr ⟨pv, hpv⟩; unfold degIn at hvPortLe1; omega
                      · exact card_le_one.mp (by unfold degIn at hvPortLe1; omega) pv' hW pv hpv
                    have hpvU' : pv ∈ U' := mem_union_right _ hpvW
                    have hpcU' : pc ∈ U' := mem_union_left _ (mem_union_right _ hpcD')
                    exact hg'P pv hpvU' pc hpcU' (Or.inr ⟨hpvpc, Or.inl ⟨rfl, rfl⟩⟩) (hpc'eq ▸ hpv'eq ▸ h1.symm)
        -- Dispatch outer match on `(findFin (nbrsIn H D' v), findFin (nbrsIn H D' w))`!
        cases hfv : findFin (fun x => x ∈ nbrsIn H D' v) with
        | none =>
            dsimp only
            exact hNotCaseA (fun ⟨⟨pv, hpv⟩, _⟩ => (findFin_eq_none_iff _).mp hfv pv hpv)
        | some wpv =>
            cases hfw : findFin (fun x => x ∈ nbrsIn H D' w) with
            | none =>
                dsimp only
                exact hNotCaseA (fun ⟨_, ⟨pw, hpw⟩⟩ => (findFin_eq_none_iff _).mp hfw pw hpw)
            | some wpw =>
                obtain ⟨pv, hpv⟩ := wpv; obtain ⟨pw, hpw⟩ := wpw
                obtain ⟨hpvD', hvpv⟩ := (mem_nbrsIn H).mp hpv
                obtain ⟨hpwD', hwpw⟩ := (mem_nbrsIn H).mp hpw
                have ⟨hpvpw, hmono', _, hbip', hdegLe', hd2'⟩ :=
                  addEdge_bipartite_deg2 H hBip hD2 hvD hwD hvwH hpv hpw
                have hout' : ∀ x, x ≠ pv → x ≠ pw → ∀ y, (addEdge H pv pw).Adj x y ↔ H.Adj x y := fun x h1 h2 y => by
                  constructor
                  · rintro (h | ⟨_, ⟨h1', _⟩ | ⟨h2', _⟩⟩)
                    · exact h
                    · exact (h1 h1').elim
                    · exact (h2 h2').elim
                  · exact Or.inl
                refine hLiftSub (addEdge H pv pw) hmono' (hMakeSt (addEdge H pv pw) hmono' ?_ ?_ ?_ hbip' hd2' ?_) ?_
                · intro x hx y
                  have hxpv : x ≠ pv := fun e => by
                    simp only [mem_union] at hx
                    rcases hx with ((hS | hY) | hX) | hI
                    · exact Finset.disjoint_left.mp hDSD hS (hD'subD (e ▸ hpvD'))
                    · exact Finset.disjoint_left.mp hDYD hY (hD'subD (e ▸ hpvD'))
                    · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX) (hD'subD (e ▸ hpvD'))
                    · have := card_pos.mpr ⟨v, (mem_nbrsIn H).mpr ⟨hvD, e ▸ hvpv.symm⟩⟩; have h0 := (hIspec x hI).1; unfold degIn at h0; omega
                  have hxpw : x ≠ pw := fun e => by
                    simp only [mem_union] at hx
                    rcases hx with ((hS | hY) | hX) | hI
                    · exact Finset.disjoint_left.mp hDSD hS (hD'subD (e ▸ hpwD'))
                    · exact Finset.disjoint_left.mp hDYD hY (hD'subD (e ▸ hpwD'))
                    · exact Finset.disjoint_left.mp hDXD (mem_of_mem_erase hX) (hD'subD (e ▸ hpwD'))
                    · have := card_pos.mpr ⟨w, (mem_nbrsIn H).mpr ⟨hwD, e ▸ hwpw.symm⟩⟩; have h0 := (hIspec x hI).1; unfold degIn at h0; omega
                  exact hout' x hxpv hxpw y
                · intro a ha b hb h
                  have hapv : a ≠ pv := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpvD')) ha
                  have hapw : a ≠ pw := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpwD')) ha
                  exact hWiH a ha b hb ((hout' a hapv hapw b).mp h)
                · intro w' hw' u hu h
                  have hw'pv : w' ≠ pv := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpvD')) hw'
                  have hw'pw : w' ≠ pw := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpwD')) hw'
                  exact hWmiss w' hw' u (by
                    rcases mem_union.mp hu with h2 | hX
                    · exact mem_union_left _ h2
                    · exact mem_union_right _ (mem_of_mem_erase hX)) ((hout' w' hw'pv hw'pw u).mp h)
                · intro y hy
                  have hyP : y ∈ P := mem_sdiff.mpr ⟨hD'subD (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩
                  have hCXle : degIn (addEdge H pv pw) C_X' y ≤ degIn H C_X y := by
                    have hsub : nbrsIn (addEdge H pv pw) C_X' y ⊆ nbrsIn H C_X y := fun z hz => by
                      obtain ⟨hzX, hyz⟩ := (mem_nbrsIn _).mp hz
                      have hzpv : z ≠ pv := fun e => Finset.disjoint_left.mp hDXD (mem_of_mem_erase hzX) (hD'subD (e ▸ hpvD'))
                      have hzpw : z ≠ pw := fun e => Finset.disjoint_left.mp hDXD (mem_of_mem_erase hzX) (hD'subD (e ▸ hpwD'))
                      exact (mem_nbrsIn H).mpr ⟨mem_of_mem_erase hzX, ((hout' z hzpv hzpw y).mp hyz.symm).symm⟩
                    exact card_le_card hsub
                  have hWle : degIn (addEdge H pv pw) W y ≤ degIn H W y := by
                    have hsub : nbrsIn (addEdge H pv pw) W y ⊆ nbrsIn H W y := fun z hz => by
                      obtain ⟨hzW, hyz⟩ := (mem_nbrsIn _).mp hz
                      have hzpv : z ≠ pv := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpvD')) hzW
                      have hzpw : z ≠ pw := fun e => Finset.disjoint_left.mp hDDW (hD'subD (e ▸ hpwD')) hzW
                      exact (mem_nbrsIn H).mpr ⟨hzW, ((hout' z hzpv hzpw y).mp hyz.symm).symm⟩
                    exact card_le_card hsub
                  have hDle : degIn (addEdge H pv pw) D' y ≤ degIn H D y := hdegLe' y (mem_sdiff.mp hy).1
                  have h3 := (hPspec y hyP).2.2; omega
                · intro g' hg'P _ _ pv' hpv' pw' hpw' ⟨h1, h2⟩
                  have hpv'eq : pv' = pv := by
                    rcases mem_union.mp hpv' with hD | hW
                    · exact card_le_one.mp (by unfold degIn at hvPortLe1; omega) pv' hD pv hpv
                    · have := card_pos.mpr ⟨pv', hW⟩; have := card_pos.mpr ⟨pv, hpv⟩; unfold degIn at hvPortLe1; omega
                  have hpw'eq : pw' = pw := by
                    rcases mem_union.mp hpw' with hD | hW
                    · exact card_le_one.mp (by unfold degIn at hwPortLe1; omega) pw' hD pw hpw
                    · have := card_pos.mpr ⟨pw', hW⟩; have := card_pos.mpr ⟨pw, hpw⟩; unfold degIn at hwPortLe1; omega
                  have hpvU' : pv ∈ U' := mem_union_left _ (mem_union_right _ hpvD')
                  have hpwU' : pw ∈ U' := mem_union_left _ (mem_union_right _ hpwD')
                  exact hg'P pv hpvU' pw hpwU' (Or.inr ⟨hpvpw, Or.inl ⟨rfl, rfl⟩⟩) (hpv'eq ▸ hpw'eq ▸ h1.symm.trans h2)
    | none =>
    have hRule3 : ∀ c ∈ C_X \ Marks, degIn G P c = 3 →
        (P.filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)).card < 2 := fun c hcU hc3 => by
      by_contra hge
      exact (findFin_eq_none_iff _).mp hR3 c ⟨hcU, hc3, by omega⟩
    -- ==================== NO RULE APPLIES: INTEGER DISCHARGING FAILURE! ====================
    have hDis := discharging_two_payer G hMarksSub hHitC
      (fun m hm => (degIn_mono G (Subset.trans sdiff_subset hDv) m).trans (hDeg5 m (hCXv (hMarksSub hm))))
      (fun m hm y hy ⟨hym, hy1⟩ => hMarkSolo m hm y hy hym hy1)
      (fun c hcU => by
        have h3 : degIn G (D \ I) c ≤ 3 := (degIn_mono G (show D \ I ⊆ D from sdiff_subset) c).trans (hUnmarkLe3 c hcU)
        exact ⟨by omega, fun h4 => by omega, fun h3eq => by
          have hle : ((D \ I).filter (fun y => G.Adj y c ∧ degIn G C_X y = 1)).card < 2 := hRule3 c hcU h3eq
          omega⟩)
    rcases hMode with ⟨hpX0, _, _, _, hI0, _, _⟩ | ⟨hpX2, _, _, hAllLe4⟩
    · left
      have hPeq : D \ I = D := by rw [hI0, sdiff_empty]
      rw [hPeq] at hDis
      have hSubF : Marks.filter (fun m => 5 ≤ degIn G D m) ⊆ C_X.filter (fun m => degIn G D m = 5) := fun m hm => by
        obtain ⟨hmM, h5⟩ := mem_filter.mp hm
        have hle5 := (degIn_mono G hDv m).trans (hDeg5 m (hCXv (hMarksSub hmM)))
        exact mem_filter.mpr ⟨hMarksSub hmM, by omega⟩
      have hle := card_le_card hSubF
      refine ⟨hpX0, by omega, fun m hm y hy ⟨hym, hy1⟩ => ?_⟩
      have hmM : m ∈ Marks := by unfold Marks; rw [ite_eq_left hpX0]; exact hm
      have hyP : y ∈ P := by change y ∈ D \ I; rw [hPeq]; exact hy
      exact hMarkSolo m hmM y hyP hym hy1
    · right
      have hZero : (Marks.filter (fun m => 5 ≤ degIn G (D \ I) m)).card = 0 := by
        rw [card_eq_zero]; ext m; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hm h5
        have hle := (degIn_mono G (show D \ I ⊆ D from sdiff_subset) m).trans (hAllLe4 m (hMarksSub hm)); omega
      rw [hZero, add_zero, card_sdiff_of_subset hID] at hDis
      have hILeD : I.card ≤ D.card := card_le_card hID
      exact ⟨hpX2, by omega⟩

/-- Existential wrapper preserving the `triCount5` theorem signature. -/
theorem triCount5 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s pS pY pX : ℕ} {iS iY iX i1 i2 : Fin 5}
    (_hs : 1 ≤ s) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSY : iS ≠ iY) (hSX : iS ≠ iX) (hS1 : iS ≠ i1) (hS2 : iS ≠ i2)
    (hYX : iY ≠ iX) (hY1 : iY ≠ i1) (hY2 : iY ≠ i2)
    (hX1 : iX ≠ i1) (hX2 : iX ≠ i2) (h12 : i1 ≠ i2) :
    ∀ (q : ℕ) (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
      (C_S C_Y C_X D W I : Finset (Fin N)),
      TriState5 G H V C_S C_Y C_X D W I s q pS pY pX →
      TriCount5Result G H C_S C_Y C_X D W I s q pX iS iY iX i1 i2 := by
  intro q H _ C_S C_Y C_X D W I hSt
  have h := triCount5_fn_spec G _hs hDeg5 hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 h12 q H C_S C_Y C_X D W I hSt
  cases hr : triCount5_fn G pS pY pX iS iY iX i1 i2 q H C_S C_Y C_X D W I with
  | some g => rw [hr] at h; exact Or.inl ⟨g, h⟩
  | none => rw [hr] at h; exact Or.inr h

/-! ### Part 2: Complete Section 8.9 `(r = 5, a = 3)` Solver under `Δ ≤ 5, IsAdmissibleOn G V 5` -/

/-- Computable reserve-pool fill win (`poolWin5_fn`). -/
def poolWin5_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D W C1 C2 C3 : Finset (Fin N)) (s p1 p2 : ℕ) (iS iY iX i1 i2 : Fin 5) (u : Fin N) :
    Fin N → Fin 5 :=
  let W1 := takeFinset (W.filter (fun w => ¬ G.Adj u w)) (p1 - 1)
  let W2 := takeFinset (W \ W1) p2
  let P1 := colorClassOn (D.erase u) (balanceTwo G (D.erase u) s) 0
  coloring_of_five_parts_gen_fn (insert u (C1 ∪ W1)) (C2 ∪ W2) (C3 ∪ ((W \ W1) \ W2)) P1 iS iY iX i1 i2

/-- Computable direct-donor `(S, Y, X)` solver (`Trials 1–3` + reserve pool + reserve count). -/
def solveDirectThreeAccFive_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D S Y X : Finset (Fin N)) (s : ℕ) (iS iY iX iL i2 : Fin 5) : Fin N → Fin 5 :=
  match triCount5_fn G 1 0 0 iS iY iX iL i2 s G S Y X D ∅ ∅ with
  | some g => g
  | none =>
    match triCount5_fn G 1 0 0 iS iY iX iL i2 s G S X Y D ∅ ∅ with
    | some g => g
    | none =>
      let FreeX := X.filter (fun c => degIn G D c = 5)
      let FreeY := Y.filter (fun c => degIn G D c = 5)
      match findFin (fun f => f ∈ FreeX) with
      | none => fun _ => iS
      | some ⟨f, _⟩ =>
        match triCount5_fn G 1 0 0 iS iY iX iL i2 s G (X.erase f) Y (insert f S) D ∅ ∅ with
        | some g => g
        | none =>
          let FreeS := S.filter (fun c => degIn G D c = 5)
          let W := FreeS ∪ FreeY ∪ FreeX
          let C_S := S \ FreeS
          let C_Y := Y \ FreeY
          let C_X := X \ FreeX
          let pS := FreeS.card + 1
          let pY := FreeY.card
          let pX := FreeX.card
          match findFin (fun u => u ∈ D ∧ degIn G C_S u = 0 ∧ pS - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card) with
          | some ⟨u, _⟩ => poolWin5_fn G D W C_S C_Y C_X s pS pY iS iY iX iL i2 u
          | none =>
            match findFin (fun u => u ∈ D ∧ degIn G C_Y u = 0 ∧ pY - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card) with
            | some ⟨u, _⟩ => poolWin5_fn G D W C_Y C_S C_X s pY pS iS iY iX iL i2 u
            | none =>
              match findFin (fun u => u ∈ D ∧ degIn G C_X u = 0 ∧ pX - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card) with
              | some ⟨u, _⟩ => poolWin5_fn G D W C_X C_S C_Y s pX pS iS iY iX iL i2 u
              | none =>
                let I := D.filter (fun u => degIn G C_S u = 0 ∨ degIn G C_Y u = 0 ∨ degIn G C_X u = 0)
                (triCount5_fn G pS pY pX iS iY iX iL i2 s G C_S C_Y C_X D W I).getD (fun _ => iS)

/-- Computable orientation helper from one direct donor `z ∈ A` to `S0`. -/
def orientThreeAccFive_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D S0 A B : Finset (Fin N)) (s : ℕ) (iS iY iX iL i2 : Fin 5) (z : Fin N) : Fin N → Fin 5 :=
  match findFin (fun mB => mB ∈ B ∧ degIn G S0 mB = 0) with
  | some _ => solveDirectThreeAccFive_fn G D S0 B A s iS iY iX iL i2
  | none =>
    let S1 := A.erase z
    let A1 := insert z S0
    match findFin (fun u => u ∈ D ∧ degIn G S1 u = 0) with
    | some ⟨u, _⟩ =>
        let P1 := colorClassOn (D.erase u) (balanceTwo G (D.erase u) s) 0
        coloring_of_five_parts_gen_fn (insert u S1) B A1 P1 iS iY iX iL i2
    | none => solveDirectThreeAccFive_fn G D S1 B A1 s iS iY iX iL i2

/-- Computable Section 8.9 `(r = 5, a = 3)` solver under `Δ ≤ 5, IsAdmissibleOn G V 5`. -/
def solveThreeAccFive_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (g0 : Fin N → Fin 5) (s : ℕ) (iS iL : Fin 5) : Fin N → Fin 5 :=
  match FixedPhase.shift G V g0 iS iL with
  | some g => g
  | none =>
    let Acc := accessibleClasses G V 5 g0 iS
    match findFin (fun x : Fin 5 => x ∈ Acc.erase iS) with
    | none => g0
    | some ⟨iX, _⟩ =>
      match findFin (fun y : Fin 5 => y ∈ (Acc.erase iS).erase iX) with
      | none => g0
      | some ⟨iY, _⟩ =>
        match findFin (fun k : Fin 5 => k ∈ (univ \ Acc).erase iL) with
        | none => g0
        | some ⟨i2, _⟩ =>
          let S0 := colorClassOn V g0 iS
          let X0 := colorClassOn V g0 iX
          let Y0 := colorClassOn V g0 iY
          let D := V \ (S0 ∪ X0 ∪ Y0)
          match findFin (fun z => z ∈ X0 ∧ degIn G S0 z = 0) with
          | some ⟨z, _⟩ => orientThreeAccFive_fn G D S0 X0 Y0 s iS iY iX iL i2 z
          | none =>
            match findFin (fun z => z ∈ Y0 ∧ degIn G S0 z = 0) with
            | some ⟨z, _⟩ => orientThreeAccFive_fn G D S0 Y0 X0 s iS iY iX iL i2 z
            | none => g0

set_option maxHeartbeats 2500000 in
private theorem solveDirectThreeAccFive_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 X0 Y0 S Y X : Finset (Fin N)} {s : ℕ} {iS iY iX iL i2 : Fin 5}
    (hs : 1 ≤ s) (hAdm : IsAdmissibleOn G V 5) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSY : iS ≠ iY) (hSX : iS ≠ iX) (hS1 : iS ≠ iL) (hS2 : iS ≠ i2)
    (hYX : iY ≠ iX) (hY1 : iY ≠ iL) (hY2 : iY ≠ i2)
    (hX1 : iX ≠ iL) (hX2 : iX ≠ i2) (hL2 : iL ≠ i2)
    (hS0v : S0 ⊆ V) (hX0v : X0 ⊆ V) (hY0v : Y0 ⊆ V)
    (hBip0 : IsBipartiteOn G (V \ (S0 ∪ X0 ∪ Y0)))
    (hDcard : (V \ (S0 ∪ X0 ∪ Y0)).card = 2 * s + 1)
    (hSv : S ⊆ V) (hYv : Y ⊆ V) (hXv : X ⊆ V)
    (hDSY : Disjoint S Y) (hDSX : Disjoint S X) (hDYX : Disjoint Y X)
    (hUnionEq : S ∪ Y ∪ X = S0 ∪ X0 ∪ Y0)
    (hSc : S.card + 1 = s) (hYc : Y.card = s) (hXc : X.card = s)
    (hSi : IsIndep G S) (hYi : IsIndep G Y) (hXi : IsIndep G X)
    (hDirX : ∃ mX ∈ X, degIn G S mX = 0) (hDirY : ∃ mY ∈ Y, degIn G S mY = 0)
    (hDhit : ∀ u ∈ V \ (S0 ∪ X0 ∪ Y0), 1 ≤ degIn G S u ∧ 1 ≤ degIn G Y u ∧ 1 ≤ degIn G X u) :
    IsEqualOn G V 5 (solveDirectThreeAccFive_fn G (V \ (S0 ∪ X0 ∪ Y0)) S Y X s iS iY iX iL i2) := by
  set D := V \ (S0 ∪ X0 ∪ Y0)
  unfold solveDirectThreeAccFive_fn
  have hDdisjS : Disjoint S D := Finset.disjoint_right.mpr fun u hu hS => (mem_sdiff.mp hu).2 (hUnionEq ▸ mem_union_left _ (mem_union_left _ hS))
  have hDdisjY : Disjoint Y D := Finset.disjoint_right.mpr fun u hu hY => (mem_sdiff.mp hu).2 (hUnionEq ▸ mem_union_left _ (mem_union_right _ hY))
  have hDdisjX : Disjoint X D := Finset.disjoint_right.mpr fun u hu hX => (mem_sdiff.mp hu).2 (hUnionEq ▸ mem_union_right _ hX)
  have hDle2 : ∀ u ∈ D, degIn G D u ≤ 2 := fun u hu => by
    have h1 : degIn G (S ∪ Y ∪ X ∪ D) u = degIn G V u := by
      have hU : S ∪ Y ∪ X ∪ D = V := by
        rw [hUnionEq]; ext x; simp only [D, mem_union, mem_sdiff]
        exact ⟨fun h => by rcases h with ((h1 | h2) | h3) | ⟨hx, _⟩; exact hS0v h1; exact hX0v h2; exact hY0v h3; exact hx,
          fun hx => by by_cases hm : (x ∈ S0 ∨ x ∈ X0) ∨ x ∈ Y0; exact Or.inl hm; exact Or.inr ⟨hx, hm⟩⟩
      rw [hU]
    rw [degIn_split_union G (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDdisjS, hDdisjY⟩, hDdisjX⟩),
      degIn_split_union G (Finset.disjoint_union_left.mpr ⟨hDSX, hDYX⟩), degIn_split_union G hDSY] at h1
    have h5 := hDeg5 u (mem_sdiff.mp hu).1; have hh := hDhit u hu; omega
  have hUeq_SYXD : S ∪ Y ∪ X ∪ D ∪ ∅ = V := by
    rw [union_empty, hUnionEq]; ext x; simp only [D, mem_union, mem_sdiff]
    exact ⟨fun h => by rcases h with ((h1 | h2) | h3) | ⟨hx, _⟩; exact hS0v h1; exact hX0v h2; exact hY0v h3; exact hx,
      fun hx => by by_cases hm : (x ∈ S0 ∨ x ∈ X0) ∨ x ∈ Y0; exact Or.inl hm; exact Or.inr ⟨hx, hm⟩⟩
  have hEq5 : ∀ {g : Fin N → Fin 5}, IsProperOn G V 5 g →
      (colorClassOn V g iS).card = s → (colorClassOn V g iY).card = s → (colorClassOn V g iX).card = s →
      (colorClassOn V g iL).card = s → (colorClassOn V g i2).card = s →
      IsEqualOn G V 5 g := by
    intro g hgP cS cY cX c1 c2
    have hcs : ∀ col : Fin 5, (colorClassOn V g col).card = s := fun col => by
      have hcov : col = iS ∨ col = iY ∨ col = iX ∨ col = iL ∨ col = i2 :=
        FourOreTwoPayer.fin5_cover hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 hL2 col
      rcases hcov with rfl | rfl | rfl | rfl | rfl; exact cS; exact cY; exact cX; exact c1; exact c2
    exact ⟨hgP, fun a b => by rw [hcs a, hcs b]⟩
  -- Helper to run a single initial `triCount5_fn` on `(S', Y', X')` with `S' ∪ Y' ∪ X' = S ∪ Y ∪ X`!
  have hRunTrial : ∀ (S' Y' X' : Finset (Fin N)),
      S' ⊆ V → Y' ⊆ V → X' ⊆ V →
      Disjoint S' Y' → Disjoint S' X' → Disjoint Y' X' →
      S' ∪ Y' ∪ X' = S ∪ Y ∪ X →
      S'.card + 1 = s → Y'.card = s → X'.card = s →
      IsIndep G S' → IsIndep G Y' → IsIndep G X' →
      (∃ mX ∈ X', degIn G S' mX = 0) → (∃ mY ∈ Y', degIn G S' mY = 0) →
      (∀ u ∈ D, 1 ≤ degIn G S' u ∧ 1 ≤ degIn G Y' u) →
      match triCount5_fn G 1 0 0 iS iY iX iL i2 s G S' Y' X' D ∅ ∅ with
      | some g => IsEqualOn G V 5 g
      | none =>
          2 ≤ (X'.filter (fun c => degIn G D c = 5)).card ∧
          ∀ m ∈ X'.filter (fun c => degIn G S' c = 0 ∨ degIn G Y' c = 0),
            ∀ y ∈ D, ¬ (G.Adj y m ∧ degIn G X' y = 1) := by
    intro S' Y' X' hSv' hYv' hXv' dSY' dSX' dYX' hU' cS' cY' cX' iS' iY' iX' ⟨mX', hmX', hmXS'⟩ ⟨mY', hmY', hmYS'⟩ hHit'
    have hDSD' : Disjoint S' D := Finset.disjoint_right.mpr fun u hu h1 => (mem_sdiff.mp hu).2 (hUnionEq ▸ hU' ▸ mem_union_left _ (mem_union_left _ h1))
    have hDYD' : Disjoint Y' D := Finset.disjoint_right.mpr fun u hu h1 => (mem_sdiff.mp hu).2 (hUnionEq ▸ hU' ▸ mem_union_left _ (mem_union_right _ h1))
    have hDXD' : Disjoint X' D := Finset.disjoint_right.mpr fun u hu h1 => (mem_sdiff.mp hu).2 (hUnionEq ▸ hU' ▸ mem_union_right _ h1)
    have hUtot : S' ∪ Y' ∪ X' ∪ D ∪ ∅ = V := by rw [hU']; exact hUeq_SYXD
    have hSt : TriState5 G G V S' Y' X' D ∅ ∅ s s 1 0 0 := by
      refine ⟨hSv', hYv', hXv', sdiff_subset, empty_subset _, empty_subset _,
        dSY', dSX', hDSD', disjoint_empty_right _, dYX', hDYD', disjoint_empty_right _,
        hDXD', disjoint_empty_right _, disjoint_empty_right _,
        cS', by simp [cY'], by simp [cX'], hDcard, rfl,
        Or.inl ⟨rfl, rfl, rfl, rfl, rfl, ⟨mX', mem_filter.mpr ⟨hmX', hmXS'⟩⟩, ⟨mY', mem_filter.mpr ⟨hmY', hmYS'⟩⟩⟩,
        iS', iY', iX', fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim,
        fun _ _ h => h, fun _ _ _ => Iff.rfl, hBip0, hDle2, fun _ h => (notMem_empty _ h).elim, fun y hy => ?_⟩
      have hyD := (mem_sdiff.mp hy).1
      have hPart : degIn G S' y + degIn G Y' y + degIn G X' y + degIn G D y = degIn G V y := by
        have h1 : degIn G (S' ∪ Y' ∪ X' ∪ D) y = degIn G V y := by rw [← union_empty (S' ∪ Y' ∪ X' ∪ D), hUtot]
        rw [degIn_split_union G (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDSD', hDYD'⟩, hDXD'⟩),
          degIn_split_union G (Finset.disjoint_union_left.mpr ⟨dSX', dYX'⟩), degIn_split_union G dSY'] at h1
        exact h1
      have h0 : degIn G ∅ y = 0 := by simp [degIn, nbrsIn]
      have h5 := hDeg5 y (mem_sdiff.mp hyD).1
      have hS1 := (hHit' y hyD).1
      have hY1 := (hHit' y hyD).2
      exact ⟨hS1, hY1, by omega⟩
    have htr := triCount5_fn_spec G hs hDeg5 hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 hL2 s G S' Y' X' D ∅ ∅ hSt
    cases hres : triCount5_fn G 1 0 0 iS iY iX iL i2 s G S' Y' X' D ∅ ∅ with
    | some g =>
        rw [hres] at htr; obtain ⟨hgP, _, cS, cY, cX, c1, c2⟩ := htr
        rw [hUtot] at hgP cS cY cX c1 c2; exact hEq5 hgP cS cY cX c1 c2
    | none =>
        rw [hres] at htr
        rcases htr with ⟨_, hF2, hNM⟩ | ⟨h20, _⟩
        · exact ⟨hF2, hNM⟩
        · omega
  -- **Trial 1** on `(S, Y, X)`!
  have hT1 := hRunTrial S Y X hSv hYv hXv hDSY hDSX hDYX rfl hSc hYc hXc hSi hYi hXi hDirX hDirY
    (fun u hu => ⟨(hDhit u hu).1, (hDhit u hu).2.1⟩)
  cases ht1 : triCount5_fn G 1 0 0 iS iY iX iL i2 s G S Y X D ∅ ∅ with
  | some g => rw [ht1] at hT1; exact hT1
  | none =>
  dsimp only
  rw [ht1] at hT1; obtain ⟨hFreeX2, hNoSoloX⟩ := hT1
  -- **Trial 2** on `(S, X, Y)`!
  have hT2 := hRunTrial S X Y hSv hXv hYv hDSX hDSY hDYX.symm
    (by ext x; simp only [mem_union]; exact ⟨by rintro ((h|h)|h); exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h), by rintro ((h|h)|h); exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)⟩) hSc hXc hYc hSi hXi hYi hDirY hDirX
    (fun u hu => ⟨(hDhit u hu).1, (hDhit u hu).2.2⟩)
  cases ht2 : triCount5_fn G 1 0 0 iS iY iX iL i2 s G S X Y D ∅ ∅ with
  | some g => rw [ht2] at hT2; exact hT2
  | none =>
  dsimp only
  rw [ht2] at hT2; obtain ⟨hFreeY2, _⟩ := hT2
  -- **Trial 3**: move one free `f ∈ FreeX` to `S`, test `(X.erase f, Y, insert f S)`!
  set FreeX := X.filter (fun c => degIn G D c = 5)
  set FreeY := Y.filter (fun c => degIn G D c = 5)
  cases hff : findFin (fun f => f ∈ FreeX) with
  | none =>
      exfalso; obtain ⟨f0, hf0⟩ := card_pos.mp (by omega : 0 < FreeX.card)
      exact (findFin_eq_none_iff _).mp hff f0 hf0
  | some wf =>
  obtain ⟨f, hfFree⟩ := wf
  dsimp only
  have ⟨hfX, hfD5⟩ := mem_filter.mp hfFree
  obtain ⟨fY, hfYFree⟩ := card_pos.mp (by omega : 0 < FreeY.card)
  have ⟨hfYY, hfYD5⟩ := mem_filter.mp hfYFree
  have hFreeMissAll : ∀ c ∈ V, degIn G D c = 5 → ∀ z ∈ S ∪ Y ∪ X, ¬ G.Adj c z := fun c hcV hcD5 z hz hcz => by
    have h1 : degIn G (S ∪ Y ∪ X ∪ D) c = degIn G V c := by rw [← union_empty (S ∪ Y ∪ X ∪ D), hUeq_SYXD]
    rw [degIn_split_union G (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDdisjS, hDdisjY⟩, hDdisjX⟩)] at h1
    have hpos := card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hz, hcz⟩⟩
    have h5 := hDeg5 c hcV; unfold degIn at hcD5 h1 h5; omega
  have hfMissS : degIn G S f = 0 := by
    rw [degIn, card_eq_zero]; ext z; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
    intro hz; exact hFreeMissAll f (hXv hfX) hfD5 z (mem_union_left _ (mem_union_left _ hz))
  have hfYMissX : degIn G (X.erase f) fY = 0 := by
    rw [degIn, card_eq_zero]; ext z; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
    intro hz; exact hFreeMissAll fY (hYv hfYY) hfYD5 z (mem_union_right _ (mem_of_mem_erase hz))
  have hfNotS : f ∉ S := Finset.disjoint_right.mp hDSX hfX
  set S3 := X.erase f
  set X3 := insert f S
  have hS3hit : ∀ u ∈ D, 1 ≤ degIn G S3 u := fun u huD => by
    have huX := (hDhit u huD).2.2
    by_cases huf : G.Adj u f
    · have hne1 : degIn G X u ≠ 1 := fun h1 =>
        hNoSoloX f (mem_filter.mpr ⟨hfX, Or.inl hfMissS⟩) u huD ⟨huf, h1⟩
      have hEq : nbrsIn G S3 u = (nbrsIn G X u).erase f := by ext z; simp [S3, mem_nbrsIn, mem_erase]; tauto
      have hfN : f ∈ nbrsIn G X u := (mem_nbrsIn G).mpr ⟨hfX, huf⟩
      unfold degIn at huX hne1 ⊢; rw [hEq, card_erase_of_mem hfN]; omega
    · have hEq : nbrsIn G S3 u = nbrsIn G X u := by
        ext z; simp only [S3, mem_nbrsIn, mem_erase]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun e => huf (e ▸ h2), h1⟩, h2⟩⟩
      unfold degIn; rw [hEq]; exact huX
  have hT3 := hRunTrial S3 Y X3 (Subset.trans (erase_subset _ _) hXv) hYv (insert_subset (hXv hfX) hSv)
    (Disjoint.mono_left (erase_subset _ _) hDYX.symm)
    (Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases mem_insert.mp h2 with rfl | hS; exact (mem_erase.mp h1).1 rfl; exact Finset.disjoint_left.mp hDSX hS (mem_of_mem_erase h1))
    (Finset.disjoint_right.mpr fun x h1 h2 => by
      rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_right.mp hDYX hfX h2; exact Finset.disjoint_left.mp hDSY hS h2)
    (by ext x; simp only [S3, X3, mem_union, mem_erase, mem_insert]
        by_cases hxf : x = f
        · subst x; simp [hfX]
        · simp only [hxf, false_or, ne_eq, not_false_eq_true, true_and]; tauto)
    (by rw [card_erase_of_mem hfX, hXc]; omega) hYc (by rw [card_insert_of_notMem hfNotS]; exact hSc)
    (fun a ha b hb => hXi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)) hYi
    (fun a ha b hb hab => by
      rcases mem_insert.mp ha with haf | ha' <;> rcases mem_insert.mp hb with hbf | hb'
      · rw [haf, hbf] at hab; exact G.loopless.irrefl _ hab
      · rw [haf] at hab; exact hFreeMissAll f (hXv hfX) hfD5 b (mem_union_left _ (mem_union_left _ hb')) hab
      · rw [hbf] at hab; exact hFreeMissAll f (hXv hfX) hfD5 a (mem_union_left _ (mem_union_left _ ha')) hab.symm
      · exact hSi a ha' b hb' hab)
    ⟨f, mem_insert_self f S, by
      rw [degIn, card_eq_zero]; ext z; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
      intro hz; exact hXi f hfX z (mem_of_mem_erase hz)⟩
    ⟨fY, hfYY, hfYMissX⟩ (fun u hu => ⟨hS3hit u hu, (hDhit u hu).2.1⟩)
  cases ht3 : triCount5_fn G 1 0 0 iS iY iX iL i2 s G S3 Y X3 D ∅ ∅ with
  | some g => rw [ht3] at hT3; exact hT3
  | none =>
  dsimp only
  rw [ht3] at hT3; obtain ⟨hFreeS2, _⟩ := hT3
  -- ==================== RESERVE POOL `W = FreeS ∪ FreeY ∪ FreeX` + POOL TEST + RESERVE COUNT! ====================
  set FreeS := S.filter (fun c => degIn G D c = 5)
  have hFreeS1 : 1 ≤ FreeS.card := by
    have hsub : (X3.filter (fun c => degIn G D c = 5)).erase f ⊆ FreeS := fun c hc => by
      have hcf := (mem_erase.mp hc).1
      have hcX3 := (mem_filter.mp (mem_of_mem_erase hc)).1
      have h5 := (mem_filter.mp (mem_of_mem_erase hc)).2
      exact mem_filter.mpr ⟨(mem_insert.mp hcX3).resolve_left hcf, h5⟩
    have hle := card_le_card hsub
    have hce : ((X3.filter (fun c => degIn G D c = 5)).erase f).card ≥ (X3.filter (fun c => degIn G D c = 5)).card - 1 := by
      by_cases hm : f ∈ X3.filter (fun c => degIn G D c = 5); · rw [card_erase_of_mem hm]
      · rw [erase_eq_of_notMem hm]; omega
    omega
  set W := FreeS ∪ FreeY ∪ FreeX
  set C_S := S \ FreeS
  set C_Y := Y \ FreeY
  set C_X := X \ FreeX
  set pS := FreeS.card + 1
  set pY := FreeY.card
  set pX := FreeX.card
  have hDFSY : Disjoint FreeS FreeY := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hDSY
  have hDFSX : Disjoint FreeS FreeX := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hDSX
  have hDFYX : Disjoint FreeY FreeX := Disjoint.mono (filter_subset _ _) (filter_subset _ _) hDYX
  have hWcard : W.card + 1 = pS + pY + pX := by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDFSX, hDFYX⟩), card_union_of_disjoint hDFSY]; omega
  have hWsub : W ⊆ V := union_subset (union_subset (Subset.trans (filter_subset _ _) hSv) (Subset.trans (filter_subset _ _) hYv))
    (Subset.trans (filter_subset _ _) hXv)
  have hWmissAll : ∀ w ∈ W, ∀ z ∈ S ∪ Y ∪ X, ¬ G.Adj w z := fun w hw => by
    have hwD5 : degIn G D w = 5 := by
      simp only [W, mem_union] at hw
      rcases hw with (h | h) | h <;> exact (mem_filter.mp h).2
    exact hFreeMissAll w (hWsub hw) hwD5
  have hWi : IsIndep G W := fun a ha b hb =>
    hWmissAll a ha b (by simp only [W, mem_union] at hb; rcases hb with (h | h) | h; exact mem_union_left _ (mem_union_left _ (mem_filter.mp h).1); exact mem_union_left _ (mem_union_right _ (mem_filter.mp h).1); exact mem_union_right _ (mem_filter.mp h).1)
  have hUres : C_S ∪ C_Y ∪ C_X ∪ D ∪ W = V := by
    rw [← hUeq_SYXD, union_empty]; ext x; simp only [C_S, C_Y, C_X, W, mem_union, mem_sdiff]
    constructor
    · rintro ((((⟨hS, _⟩ | ⟨hY, _⟩) | ⟨hX, _⟩) | hD) | ((hFS | hFY) | hFX))
      · exact Or.inl (Or.inl (Or.inl hS))
      · exact Or.inl (Or.inl (Or.inr hY))
      · exact Or.inl (Or.inr hX)
      · exact Or.inr hD
      · exact Or.inl (Or.inl (Or.inl (mem_filter.mp hFS).1))
      · exact Or.inl (Or.inl (Or.inr (mem_filter.mp hFY).1))
      · exact Or.inl (Or.inr (mem_filter.mp hFX).1)
    · rintro (((hS | hY) | hX) | hD)
      · by_cases h : x ∈ FreeS; exact Or.inr (Or.inl (Or.inl h)); exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hS, h⟩)))
      · by_cases h : x ∈ FreeY; exact Or.inr (Or.inl (Or.inr h)); exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hY, h⟩)))
      · by_cases h : x ∈ FreeX; exact Or.inr (Or.inr h); exact Or.inl (Or.inl (Or.inr ⟨hX, h⟩))
      · exact Or.inl (Or.inr hD)
  have hCSc : C_S.card + pS = s := by
    have hsd : C_S.card = S.card - FreeS.card := card_sdiff_of_subset (filter_subset _ _)
    have hle : FreeS.card ≤ S.card := card_le_card (filter_subset _ _); omega
  have hCYc : C_Y.card + pY = s := by
    have hsd : C_Y.card = Y.card - FreeY.card := card_sdiff_of_subset (filter_subset _ _)
    have hle : FreeY.card ≤ Y.card := card_le_card (filter_subset _ _); omega
  have hCXc : C_X.card + pX = s := by
    have hsd : C_X.card = X.card - FreeX.card := card_sdiff_of_subset (filter_subset _ _)
    have hle : FreeX.card ≤ X.card := card_le_card (filter_subset _ _); omega
  have hDSY' : Disjoint C_S C_Y := Disjoint.mono sdiff_subset sdiff_subset hDSY
  have hDSX' : Disjoint C_S C_X := Disjoint.mono sdiff_subset sdiff_subset hDSX
  have hDYX' : Disjoint C_Y C_X := Disjoint.mono sdiff_subset sdiff_subset hDYX
  have hDSD' : Disjoint C_S D := Disjoint.mono_left sdiff_subset hDdisjS
  have hDYD' : Disjoint C_Y D := Disjoint.mono_left sdiff_subset hDdisjY
  have hDXD' : Disjoint C_X D := Disjoint.mono_left sdiff_subset hDdisjX
  have hDSW' : Disjoint C_S W := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [W, mem_union] at h2
    rcases h2 with (h | h) | h
    · exact (mem_sdiff.mp h1).2 h
    · exact Finset.disjoint_left.mp hDSY (mem_sdiff.mp h1).1 (mem_filter.mp h).1
    · exact Finset.disjoint_left.mp hDSX (mem_sdiff.mp h1).1 (mem_filter.mp h).1
  have hDYW' : Disjoint C_Y W := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [W, mem_union] at h2
    rcases h2 with (h | h) | h
    · exact Finset.disjoint_right.mp hDSY (mem_sdiff.mp h1).1 (mem_filter.mp h).1
    · exact (mem_sdiff.mp h1).2 h
    · exact Finset.disjoint_left.mp hDYX (mem_sdiff.mp h1).1 (mem_filter.mp h).1
  have hDXW' : Disjoint C_X W := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [W, mem_union] at h2
    rcases h2 with (h | h) | h
    · exact Finset.disjoint_right.mp hDSX (mem_sdiff.mp h1).1 (mem_filter.mp h).1
    · exact Finset.disjoint_right.mp hDYX (mem_sdiff.mp h1).1 (mem_filter.mp h).1
    · exact (mem_sdiff.mp h1).2 h
  have hDDW' : Disjoint D W := Finset.disjoint_right.mpr fun x h2 h1 => by
    simp only [W, mem_union] at h2
    rcases h2 with (h | h) | h
    · exact Finset.disjoint_left.mp hDdisjS (mem_filter.mp h).1 h1
    · exact Finset.disjoint_left.mp hDdisjY (mem_filter.mp h).1 h1
    · exact Finset.disjoint_left.mp hDdisjX (mem_filter.mp h).1 h1
  -- Helper for Pool Test: spec of `poolWin5_fn`!
  have hPoolWin : ∀ (C1 C2 C3 : Finset (Fin N)) (p1 p2 p3 : ℕ) (u : Fin N),
      u ∈ D → degIn G C1 u = 0 → p1 - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card →
      C1 ∪ C2 ∪ C3 = C_S ∪ C_Y ∪ C_X →
      Disjoint C1 C2 → Disjoint C1 C3 → Disjoint C2 C3 →
      IsIndep G C1 → IsIndep G C2 → IsIndep G C3 →
      C1.card + p1 = s → C2.card + p2 = s → C3.card + p3 = s →
      1 ≤ p1 → W.card + 1 = p1 + p2 + p3 →
      IsEqualOn G V 5 (poolWin5_fn G D W C1 C2 C3 s p1 p2 iS iY iX iL i2 u) := by
    intro C1 C2 C3 p1 p2 p3 u huD huM hWok hCeq d12 d13 d23 i1 i2' i3 c1 c2 c3 hp1 hWc'
    unfold poolWin5_fn
    set W1 := takeFinset (W.filter (fun w => ¬ G.Adj u w)) (p1 - 1)
    have hW1sub : W1 ⊆ W.filter (fun w => ¬ G.Adj u w) := takeFinset_subset _ _
    have hW1c : W1.card = p1 - 1 := takeFinset_card hWok
    have hW1W : W1 ⊆ W := Subset.trans hW1sub (filter_subset _ _)
    have hWremC : (W \ W1).card = p2 + p3 := by rw [card_sdiff_of_subset hW1W, hW1c]; omega
    set W2 := takeFinset (W \ W1) p2
    have hW2sub : W2 ⊆ W \ W1 := takeFinset_subset _ _
    have hW2c : W2.card = p2 := takeFinset_card (by omega : p2 ≤ (W \ W1).card)
    set W3 := (W \ W1) \ W2
    have hW2W : W2 ⊆ W := Subset.trans hW2sub sdiff_subset
    have hW3W : W3 ⊆ W := Subset.trans sdiff_subset sdiff_subset
    have hW3c : W3.card = p3 := by rw [card_sdiff_of_subset hW2sub, hWremC, hW2c]; omega
    have hD'c : (D.erase u).card = 2 * s := by rw [card_erase_of_mem huD, hDcard]; omega
    have heqB := balanceTwo_spec G hD'c (isBipartiteOn_subset G (erase_subset _ _) hBip0)
      (fun x hx => (degIn_mono G (erase_subset _ _) x).trans (hDle2 x (mem_of_mem_erase hx)))
    set P1 := colorClassOn (D.erase u) (balanceTwo G (D.erase u) s) 0
    set P2 := (D.erase u) \ P1
    have hP1c : P1.card = s := equalOn_class_card (by decide) hD'c heqB 0
    have hP1sub : P1 ⊆ D.erase u := filter_subset _ _
    have hP2c : P2.card = s := by rw [card_sdiff_of_subset hP1sub, hD'c, hP1c]; omega
    have hP1i : IsIndep G P1 := fun a ha b hb hab => heqB.1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hP2i : IsIndep G P2 := fun a ha b hb hab => by
      have hfa : balanceTwo G (D.erase u) s a = 1 := by
        rcases fin2_cases (balanceTwo G (D.erase u) s a) with h | h; exact ((mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)).elim; exact h
      have hfb : balanceTwo G (D.erase u) s b = 1 := by
        rcases fin2_cases (balanceTwo G (D.erase u) s b) with h | h; exact ((mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)).elim; exact h
      exact heqB.1 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab (hfa.trans hfb.symm)
    have hCsubSYX : C1 ∪ C2 ∪ C3 ⊆ S ∪ Y ∪ X := fun x hx => by
      rw [hCeq] at hx
      simp only [mem_union] at hx
      rcases hx with (h | h) | h
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mp h).1)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1)
      · exact mem_union_right _ (mem_sdiff.mp h).1
    have hCdisjD : Disjoint (C1 ∪ C2 ∪ C3) D := by
      rw [hCeq]; exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDSD', hDYD'⟩, hDXD'⟩
    have hCdisjW : Disjoint (C1 ∪ C2 ∪ C3) W := by
      rw [hCeq]; exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDSW', hDYW'⟩, hDXW'⟩
    set A1 := insert u (C1 ∪ W1)
    set A2 := C2 ∪ W2
    set A3 := C3 ∪ W3
    have hA1i : IsIndep G A1 := fun a ha b hb hab => by
      rcases mem_insert.mp ha with hau | ha1 <;> rcases mem_insert.mp hb with hbu | hb1
      · rw [hau, hbu] at hab; exact G.loopless.irrefl _ hab
      · rw [hau] at hab
        rcases mem_union.mp hb1 with hC | hW
        · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hC, hab⟩⟩; unfold degIn at huM; omega
        · exact (mem_filter.mp (hW1sub hW)).2 hab
      · rw [hbu] at hab
        rcases mem_union.mp ha1 with hC | hW
        · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨hC, hab.symm⟩⟩; unfold degIn at huM; omega
        · exact (mem_filter.mp (hW1sub hW)).2 hab.symm
      · rcases mem_union.mp ha1 with haC | haW <;> rcases mem_union.mp hb1 with hbC | hbW
        · exact i1 a haC b hbC hab
        · exact hWmissAll b (hW1W hbW) a (hCsubSYX (mem_union_left _ (mem_union_left _ haC))) hab.symm
        · exact hWmissAll a (hW1W haW) b (hCsubSYX (mem_union_left _ (mem_union_left _ hbC))) hab
        · exact hWi a (hW1W haW) b (hW1W hbW) hab
    have hA2i : IsIndep G A2 := fun a ha b hb hab => by
      rcases mem_union.mp ha with haC | haW <;> rcases mem_union.mp hb with hbC | hbW
      · exact i2' a haC b hbC hab
      · exact hWmissAll b (hW2W hbW) a (hCsubSYX (mem_union_left _ (mem_union_right _ haC))) hab.symm
      · exact hWmissAll a (hW2W haW) b (hCsubSYX (mem_union_left _ (mem_union_right _ hbC))) hab
      · exact hWi a (hW2W haW) b (hW2W hbW) hab
    have hA3i : IsIndep G A3 := fun a ha b hb hab => by
      rcases mem_union.mp ha with haC | haW <;> rcases mem_union.mp hb with hbC | hbW
      · exact i3 a haC b hbC hab
      · exact hWmissAll b (hW3W hbW) a (hCsubSYX (mem_union_right _ haC)) hab.symm
      · exact hWmissAll a (hW3W haW) b (hCsubSYX (mem_union_right _ hbC)) hab
      · exact hWi a (hW3W haW) b (hW3W hbW) hab
    have hCov : A1 ∪ A2 ∪ A3 ∪ P1 ∪ P2 = V := by
      rw [← hUres, ← hCeq]; ext x; simp only [A1, A2, A3, W3, P2, mem_union, mem_insert, mem_sdiff]
      constructor
      · rintro (((((rfl | (h1 | hW)) | (h2 | hW)) | (h3 | ⟨⟨hW, _⟩, _⟩)) | h1) | ⟨h2, _⟩)
        · exact Or.inl (Or.inr huD)
        · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
        · exact Or.inr (hW1W hW)
        · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
        · exact Or.inr (hW2W hW)
        · exact Or.inl (Or.inl (Or.inr h3))
        · exact Or.inr hW
        · exact Or.inl (Or.inr (mem_of_mem_erase ((filter_subset _ _) h1)))
        · exact Or.inl (Or.inr (mem_of_mem_erase h2))
      · rintro ((((h1 | h2) | h3) | hD) | hW)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h1)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h2))))
        · exact Or.inl (Or.inl (Or.inr (Or.inl h3)))
        · by_cases hxu : x = u
          · subst x; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
          · by_cases h1 : x ∈ P1
            · exact Or.inl (Or.inr h1)
            · exact Or.inr ⟨mem_erase.mpr ⟨hxu, hD⟩, h1⟩
        · by_cases hw1 : x ∈ W1
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hw1)))))
          · by_cases hw2 : x ∈ W2
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hw2))))
            · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨⟨hW, hw1⟩, hw2⟩)))
    have ⟨hgP, h1', h2', h3', h4', h5'⟩ := coloring_of_five_parts_gen_fn_spec G hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 hL2 hCov
      (Finset.disjoint_left.mpr fun x ha hb => by
        simp only [A1, A2, mem_insert, mem_union] at ha hb
        rcases ha with rfl | (hC | hW) <;> rcases hb with hC2 | hW2
        · exact Finset.disjoint_left.mp hCdisjD (mem_union_left _ (mem_union_right _ hC2)) huD
        · exact Finset.disjoint_left.mp hDDW' huD (hW2W hW2)
        · exact Finset.disjoint_left.mp d12 hC hC2
        · exact Finset.disjoint_left.mp hCdisjW (mem_union_left _ (mem_union_left _ hC)) (hW2W hW2)
        · exact Finset.disjoint_left.mp hCdisjW (mem_union_left _ (mem_union_right _ hC2)) (hW1W hW)
        · exact (mem_sdiff.mp (hW2sub hW2)).2 hW)
      (Finset.disjoint_left.mpr fun x ha hb => by
        simp only [A1, A3, mem_insert, mem_union] at ha hb
        rcases ha with rfl | (hC | hW) <;> rcases hb with hC3 | hW3
        · exact Finset.disjoint_left.mp hCdisjD (mem_union_right _ hC3) huD
        · exact Finset.disjoint_left.mp hDDW' huD (hW3W hW3)
        · exact Finset.disjoint_left.mp d13 hC hC3
        · exact Finset.disjoint_left.mp hCdisjW (mem_union_left _ (mem_union_left _ hC)) (hW3W hW3)
        · exact Finset.disjoint_left.mp hCdisjW (mem_union_right _ hC3) (hW1W hW)
        · exact (mem_sdiff.mp (mem_sdiff.mp hW3).1).2 hW)
      (Finset.disjoint_left.mpr fun x ha hb => by
        have hxE := (filter_subset _ _) hb
        simp only [A1, mem_insert, mem_union] at ha
        rcases ha with rfl | (hC | hW)
        · exact (mem_erase.mp hxE).1 rfl
        · exact Finset.disjoint_left.mp hCdisjD (mem_union_left _ (mem_union_left _ hC)) (mem_of_mem_erase hxE)
        · exact Finset.disjoint_right.mp hDDW' (hW1W hW) (mem_of_mem_erase hxE))
      (Finset.disjoint_left.mpr fun x ha hb => by
        have hxE := (mem_sdiff.mp hb).1
        simp only [A1, mem_insert, mem_union] at ha
        rcases ha with rfl | (hC | hW)
        · exact (mem_erase.mp hxE).1 rfl
        · exact Finset.disjoint_left.mp hCdisjD (mem_union_left _ (mem_union_left _ hC)) (mem_of_mem_erase hxE)
        · exact Finset.disjoint_right.mp hDDW' (hW1W hW) (mem_of_mem_erase hxE))
      (Finset.disjoint_left.mpr fun x ha hb => by
        rcases mem_union.mp ha with hC2 | hW2 <;> rcases mem_union.mp hb with hC3 | hW3
        · exact Finset.disjoint_left.mp d23 hC2 hC3
        · exact Finset.disjoint_left.mp hCdisjW (mem_union_left _ (mem_union_right _ hC2)) (hW3W hW3)
        · exact Finset.disjoint_left.mp hCdisjW (mem_union_right _ hC3) (hW2W hW2)
        · exact (mem_sdiff.mp hW3).2 hW2)
      (Finset.disjoint_left.mpr fun x ha hb => by
        have hxD := mem_of_mem_erase ((filter_subset _ _) hb)
        rcases mem_union.mp ha with hC2 | hW2
        · exact Finset.disjoint_left.mp hCdisjD (mem_union_left _ (mem_union_right _ hC2)) hxD
        · exact Finset.disjoint_right.mp hDDW' (hW2W hW2) hxD)
      (Finset.disjoint_left.mpr fun x ha hb => by
        have hxD := mem_of_mem_erase (mem_sdiff.mp hb).1
        rcases mem_union.mp ha with hC2 | hW2
        · exact Finset.disjoint_left.mp hCdisjD (mem_union_left _ (mem_union_right _ hC2)) hxD
        · exact Finset.disjoint_right.mp hDDW' (hW2W hW2) hxD)
      (Finset.disjoint_left.mpr fun x ha hb => by
        have hxD := mem_of_mem_erase ((filter_subset _ _) hb)
        rcases mem_union.mp ha with hC3 | hW3
        · exact Finset.disjoint_left.mp hCdisjD (mem_union_right _ hC3) hxD
        · exact Finset.disjoint_right.mp hDDW' (hW3W hW3) hxD)
      (Finset.disjoint_left.mpr fun x ha hb => by
        have hxD := mem_of_mem_erase (mem_sdiff.mp hb).1
        rcases mem_union.mp ha with hC3 | hW3
        · exact Finset.disjoint_left.mp hCdisjD (mem_union_right _ hC3) hxD
        · exact Finset.disjoint_right.mp hDDW' (hW3W hW3) hxD)
      disjoint_sdiff_self_right hA1i hA2i hA3i hP1i hP2i
    have huNot : u ∉ C1 ∪ W1 := by
      simp only [mem_union]
      rintro (h | h); exact Finset.disjoint_left.mp hCdisjD (mem_union_left _ (mem_union_left _ h)) huD
      exact Finset.disjoint_right.mp hDDW' (hW1W h) huD
    exact hEq5 hgP
      (by rw [h1', card_insert_of_notMem huNot, card_union_of_disjoint (Disjoint.mono (Subset.trans subset_union_left subset_union_left) hW1W hCdisjW), hW1c]; omega)
      (by rw [h2', card_union_of_disjoint (Disjoint.mono (Subset.trans subset_union_right subset_union_left) hW2W hCdisjW), hW2c]; exact c2)
      (by rw [h3', card_union_of_disjoint (Disjoint.mono subset_union_right hW3W hCdisjW), hW3c]; exact c3)
      (by rw [h4']; exact hP1c) (by rw [h5']; exact hP2c)
  -- **Pool Tests on `C_S`, `C_Y`, `C_X`**!
  cases hptS : findFin (fun u => u ∈ D ∧ degIn G C_S u = 0 ∧ pS - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card) with
  | some wu =>
    obtain ⟨u, huD, huM, hWok⟩ := wu
    dsimp only
    exact hPoolWin C_S C_Y C_X pS pY pX u huD huM hWok rfl hDSY' hDSX' hDYX'
      (fun a ha b hb => hSi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
      (fun a ha b hb => hYi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
      (fun a ha b hb => hXi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
      hCSc hCYc hCXc (by omega) hWcard
  | none =>
  dsimp only
  cases hptY : findFin (fun u => u ∈ D ∧ degIn G C_Y u = 0 ∧ pY - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card) with
  | some wu =>
    obtain ⟨u, huD, huM, hWok⟩ := wu
    dsimp only
    exact hPoolWin C_Y C_S C_X pY pS pX u huD huM hWok (by ext x; simp only [mem_union]; exact ⟨by rintro ((h|h)|h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h, by rintro ((h|h)|h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h⟩) hDSY'.symm hDYX' hDSX'
      (fun a ha b hb => hYi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
      (fun a ha b hb => hSi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
      (fun a ha b hb => hXi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
      hCYc hCSc hCXc (by omega) (by omega)
  | none =>
  dsimp only
  cases hptX : findFin (fun u => u ∈ D ∧ degIn G C_X u = 0 ∧ pX - 1 ≤ (W.filter (fun w => ¬ G.Adj u w)).card) with
  | some wu =>
    obtain ⟨u, huD, huM, hWok⟩ := wu
    dsimp only
    exact hPoolWin C_X C_S C_Y pX pS pY u huD huM hWok (by ext x; simp only [mem_union]; exact ⟨by rintro ((h|h)|h); exact Or.inr h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h), by rintro ((h|h)|h); exact Or.inl (Or.inr h); exact Or.inr h; exact Or.inl (Or.inl h)⟩) hDSX'.symm hDYX'.symm hDSY'
      (fun a ha b hb => hXi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
      (fun a ha b hb => hSi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
      (fun a ha b hb => hYi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
      hCXc hCSc hCYc (by omega) (by omega)
  | none =>
  dsimp only
  have hPT_S : ∀ u ∈ D, degIn G C_S u = 0 → (W.filter (fun w => ¬ G.Adj u w)).card < pS - 1 := fun u hu h0 => by
    by_contra hge; exact (findFin_eq_none_iff _).mp hptS u ⟨hu, h0, by omega⟩
  have hPT_Y : ∀ u ∈ D, degIn G C_Y u = 0 → (W.filter (fun w => ¬ G.Adj u w)).card < pY - 1 := fun u hu h0 => by
    by_contra hge; exact (findFin_eq_none_iff _).mp hptY u ⟨hu, h0, by omega⟩
  have hPT_X : ∀ u ∈ D, degIn G C_X u = 0 → (W.filter (fun w => ¬ G.Adj u w)).card < pX - 1 := fun u hu h0 => by
    by_contra hge; exact (findFin_eq_none_iff _).mp hptX u ⟨hu, h0, by omega⟩
  set I := D.filter (fun u => degIn G C_S u = 0 ∨ degIn G C_Y u = 0 ∨ degIn G C_X u = 0)
  have hIfacts : ∀ u ∈ I, degIn G D u = 0 ∧ degIn G C_S u = 0 ∧ degIn G C_Y u = 0 ∧ degIn G C_X u = 0 ∧
      W.card = 5 ∧ ∀ w ∈ W, G.Adj u w := fun u hu => by
    obtain ⟨huD, huM⟩ := mem_filter.mp hu
    have hWsp := FourOreTwoPayer.card_filter_split (s := W) (p := fun w => G.Adj u w)
    have hWge5 : 5 ≤ degIn G W u := by
      rcases huM with h0 | h0 | h0
      · have := hPT_S u huD h0; unfold degIn nbrsIn; omega
      · have := hPT_Y u huD h0; unfold degIn nbrsIn; omega
      · have := hPT_X u huD h0; unfold degIn nbrsIn; omega
    have hPart : degIn G C_S u + degIn G C_Y u + degIn G C_X u + degIn G D u + degIn G W u = degIn G V u := by
      have h1 : degIn G (C_S ∪ C_Y ∪ C_X ∪ D ∪ W) u = degIn G V u := by rw [hUres]
      rw [degIn_split_union G (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDSW', hDYW'⟩, hDXW'⟩, hDDW'⟩),
        degIn_split_union G (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDSD', hDYD'⟩, hDXD'⟩),
        degIn_split_union G (Finset.disjoint_union_left.mpr ⟨hDSX', hDYX'⟩), degIn_split_union G hDSY'] at h1
      exact h1
    have h5 := hDeg5 u (mem_sdiff.mp huD).1
    have huD0 : degIn G D u = 0 := by omega
    have huS0 : degIn G C_S u = 0 := by omega
    have huY0 : degIn G C_Y u = 0 := by omega
    have huX0 : degIn G C_X u = 0 := by omega
    have h1 := hPT_S u huD huS0; have h2 := hPT_Y u huD huY0; have h3 := hPT_X u huD huX0
    have hWeq5 : (W.filter (fun w => G.Adj u w)).card = 5 := by change degIn G W u = 5; omega
    have hWc5 : W.card = 5 := by omega
    have hAllW : ∀ w ∈ W, G.Adj u w := fun w hw => by
      by_contra hna
      have hpos : 1 ≤ (W.filter (fun w' => ¬ G.Adj u w')).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hna⟩⟩
      omega
    exact ⟨huD0, huS0, huY0, huX0, hWc5, hAllW⟩
  -- **Reserve Count**: call `triCount5_fn` on `(C_S, C_Y, C_X, D, W, I, pS, pY, pX)`!
  have hStRes : TriState5 G G V C_S C_Y C_X D W I s s pS pY pX := by
    refine ⟨Subset.trans sdiff_subset hSv, Subset.trans sdiff_subset hYv, Subset.trans sdiff_subset hXv,
      sdiff_subset, hWsub, filter_subset _ _,
      hDSY', hDSX', hDSD', hDSW', hDYX', hDYD', hDYW', hDXD', hDXW', hDDW',
      hCSc, hCYc, hCXc, hDcard, hWcard,
      Or.inr ⟨hFreeX2, hFreeY2, by omega, fun c hc => by
        have hne5 : degIn G D c ≠ 5 := fun h5 => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, h5⟩)
        have hle5 : degIn G D c ≤ 5 := (degIn_mono G (show D ⊆ V from sdiff_subset) c).trans (hDeg5 c (hXv (mem_sdiff.mp hc).1))
        omega⟩,
      fun a ha b hb => hSi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1,
      fun a ha b hb => hYi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1,
      fun a ha b hb => hXi a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1,
      hWi, fun w hw u hu => by
        simp only [mem_union] at hu
        rcases hu with (h1 | h2) | h3
        · exact hWmissAll w hw u (mem_union_left _ (mem_union_left _ (mem_sdiff.mp h1).1))
        · exact hWmissAll w hw u (mem_union_left _ (mem_union_right _ (mem_sdiff.mp h2).1))
        · exact hWmissAll w hw u (mem_union_right _ (mem_sdiff.mp h3).1),
      fun _ _ h => h, fun _ _ _ => Iff.rfl, hBip0, hDle2,
      fun y hy => ⟨(hIfacts y hy).1, (hIfacts y hy).2.1, (hIfacts y hy).2.2.1, (hIfacts y hy).2.2.2.1⟩, fun y hy => ?_⟩
    obtain ⟨hyD, hyNotI⟩ := mem_sdiff.mp hy
    simp only [I, mem_filter, hyD, true_and, not_or] at hyNotI
    have hPart : degIn G C_S y + degIn G C_Y y + degIn G C_X y + degIn G D y + degIn G W y = degIn G V y := by
      have h1 : degIn G (C_S ∪ C_Y ∪ C_X ∪ D ∪ W) y = degIn G V y := by rw [hUres]
      rw [degIn_split_union G (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDSW', hDYW'⟩, hDXW'⟩, hDDW'⟩),
        degIn_split_union G (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hDSD', hDYD'⟩, hDXD'⟩),
        degIn_split_union G (Finset.disjoint_union_left.mpr ⟨hDSX', hDYX'⟩), degIn_split_union G hDSY'] at h1
      exact h1
    have h5 := hDeg5 y (mem_sdiff.mp hyD).1
    exact ⟨by omega, by omega, by omega⟩
  have hTRes := triCount5_fn_spec G hs hDeg5 hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 hL2 s G C_S C_Y C_X D W I hStRes
  cases htr : triCount5_fn G pS pY pX iS iY iX iL i2 s G C_S C_Y C_X D W I with
  | some g =>
    rw [htr] at hTRes; obtain ⟨hgP, _, cS, cY, cX, c1, c2⟩ := hTRes
    rw [hUres] at hgP cS cY cX c1 c2; exact hEq5 hgP cS cY cX c1 c2
  | none =>
    rw [htr] at hTRes
    exfalso
    rcases hTRes with ⟨hp0, _⟩ | ⟨hp2, hIge⟩
    · omega
    · have hI5 : 5 ≤ I.card := by omega
      obtain ⟨I5, hI5sub, hI5c⟩ := exists_subset_card_eq hI5
      obtain ⟨u0, hu0I⟩ := card_pos.mp (by omega : 0 < I.card)
      have hWc5 : W.card = 5 := (hIfacts u0 hu0I).2.2.2.2.1
      have hDisjWI5 : Disjoint W I5 := Disjoint.mono_right (Subset.trans hI5sub (filter_subset _ _)) hDDW'.symm
      exact hAdm.2.2 W I5 hWsub (Subset.trans hI5sub (Subset.trans (filter_subset _ _) sdiff_subset))
        hDisjWI5 ⟨2, by omega⟩ (by omega) (by omega) (by omega)
        (fun w hw u hu => ((hIfacts u (hI5sub hu)).2.2.2.2.2 w hw).symm)

set_option maxHeartbeats 3000000 in
/-- **Complete Section 8.9 `(r = 5, a = 3)` Solver Spec (`solveThreeAccFive_fn_spec`)**. -/
theorem solveThreeAccFive_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {g0 : Fin N → Fin 5} {s : ℕ} {iS iL : Fin 5}
    (hs : 1 ≤ s) (_hcard : V.card = 5 * s) (hAdm : IsAdmissibleOn G V 5)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hNear : FixedPhase.Near G V g0 s iS iL)
    (hAcc3 : (accessibleClasses G V 5 g0 iS).card = 3) :
    IsEqualOn G V 5 (solveThreeAccFive_fn G V g0 s iS iL) := by
  unfold solveThreeAccFive_fn
  cases hsh : FixedPhase.shift G V g0 iS iL with
  | some g => exact (FixedPhase.shift_spec G hNear).2 g hsh
  | none =>
  dsimp only
  have hLacc : iL ∉ accessibleClasses G V 5 g0 iS := (FixedPhase.shift_spec G hNear).1.mp hsh
  set Acc := accessibleClasses G V 5 g0 iS
  have hSpec := accessibleClasses_spec G V 5 g0 iS
  have hiSAcc : iS ∈ Acc := hSpec.1
  have hAccEr2 : (Acc.erase iS).card = 2 := by rw [card_erase_of_mem hiSAcc, hAcc3]
  cases hfX : findFin (fun x : Fin 5 => x ∈ Acc.erase iS) with
  | none =>
      exfalso; obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < (Acc.erase iS).card)
      exact (findFin_eq_none_iff _).mp hfX x0 hx0
  | some wX =>
  obtain ⟨iX, hiXEr⟩ := wX
  dsimp only
  cases hfY : findFin (fun y : Fin 5 => y ∈ (Acc.erase iS).erase iX) with
  | none =>
      exfalso; obtain ⟨y0, hy0⟩ := card_pos.mp (by rw [card_erase_of_mem hiXEr, hAccEr2]; omega : 0 < ((Acc.erase iS).erase iX).card)
      exact (findFin_eq_none_iff _).mp hfY y0 hy0
  | some wY =>
  obtain ⟨iY, hiYEr⟩ := wY
  dsimp only
  have hiXY : iX ≠ iY := (mem_erase.mp hiYEr).1.symm
  have hYX : iY ≠ iX := hiXY.symm
  have hiYErS : iY ∈ Acc.erase iS := mem_of_mem_erase hiYEr
  have hAccErEq : Acc.erase iS = {iX, iY} :=
    (eq_of_subset_of_card_le (insert_subset hiXEr (singleton_subset_iff.mpr hiYErS))
      (by rw [card_pair hiXY]; omega)).symm
  have hiXAcc : iX ∈ Acc := mem_of_mem_erase hiXEr
  have hiYAcc : iY ∈ Acc := mem_of_mem_erase hiYErS
  have hSX : iS ≠ iX := (mem_erase.mp hiXEr).1.symm
  have hSY : iS ≠ iY := (mem_erase.mp hiYErS).1.symm
  have hAccEq : Acc = {iS, iX, iY} := by
    rw [← insert_erase hiSAcc, hAccErEq]
  have hNonAcc2 : (univ \ Acc).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hAcc3]
  have hiLNon : iL ∈ univ \ Acc := mem_sdiff.mpr ⟨mem_univ _, hLacc⟩
  have hRest1 : ((univ \ Acc).erase iL).card = 1 := by rw [card_erase_of_mem hiLNon, hNonAcc2]
  cases hf2 : findFin (fun k : Fin 5 => k ∈ (univ \ Acc).erase iL) with
  | none =>
      exfalso; obtain ⟨k0, hk0⟩ := card_pos.mp (by omega : 0 < ((univ \ Acc).erase iL).card)
      exact (findFin_eq_none_iff _).mp hf2 k0 hk0
  | some w2 =>
  obtain ⟨i2, hi2Er⟩ := w2
  dsimp only
  have hi2Non : i2 ∈ univ \ Acc := mem_of_mem_erase hi2Er
  have hL2 : iL ≠ i2 := (mem_erase.mp hi2Er).1.symm
  have hS1 : iS ≠ iL := hNear.ne
  have hS2 : iS ≠ i2 := fun e => (mem_sdiff.mp hi2Non).2 (e ▸ hiSAcc)
  have hX1 : iX ≠ iL := fun e => hLacc (e ▸ hiXAcc)
  have hX2 : iX ≠ i2 := fun e => (mem_sdiff.mp hi2Non).2 (e ▸ hiXAcc)
  have hY1 : iY ≠ iL := fun e => hLacc (e ▸ hiYAcc)
  have hY2 : iY ≠ i2 := fun e => (mem_sdiff.mp hi2Non).2 (e ▸ hiYAcc)
  set S0 := colorClassOn V g0 iS
  set X0 := colorClassOn V g0 iX
  set Y0 := colorClassOn V g0 iY
  set D := V \ (S0 ∪ X0 ∪ Y0)
  have hInd0 : ∀ col : Fin 5, IsIndep G (colorClassOn V g0 col) := fun col a ha b hb hab =>
    hNear.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hDisj0 : ∀ c1 c2 : Fin 5, c1 ≠ c2 → Disjoint (colorClassOn V g0 c1) (colorClassOn V g0 c2) :=
    fun c1 c2 hne => Finset.disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hDeq0 : D = colorClassOn V g0 iL ∪ colorClassOn V g0 i2 := by
    ext x; simp only [D, S0, X0, Y0, colorClassOn, mem_sdiff, mem_union, mem_filter]
    constructor
    · rintro ⟨hxV, hnot⟩
      have hcov : g0 x = iS ∨ g0 x = iY ∨ g0 x = iX ∨ g0 x = iL ∨ g0 x = i2 :=
        FourOreTwoPayer.fin5_cover hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 hL2 (g0 x)
      rcases hcov with h | h | h | h | h
      · exact (hnot (Or.inl (Or.inl ⟨hxV, h⟩))).elim
      · exact (hnot (Or.inr ⟨hxV, h⟩)).elim
      · exact (hnot (Or.inl (Or.inr ⟨hxV, h⟩))).elim
      · exact Or.inl ⟨hxV, h⟩
      · exact Or.inr ⟨hxV, h⟩
    · rintro (⟨hxV, h1⟩ | ⟨hxV, h2⟩)
      · exact ⟨hxV, by rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩); exact hS1 (h.symm.trans h1); exact hX1 (h.symm.trans h1); exact hY1 (h.symm.trans h1)⟩
      · exact ⟨hxV, by rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩); exact hS2 (h.symm.trans h2); exact hX2 (h.symm.trans h2); exact hY2 (h.symm.trans h2)⟩
  have hBip0 : IsBipartiteOn G D := by
    refine ⟨colorClassOn V g0 iL, hDeq0.symm ▸ subset_union_left, hInd0 iL, ?_⟩
    have hEq : D \ colorClassOn V g0 iL = colorClassOn V g0 i2 := by
      rw [hDeq0]; ext x; simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn, fun h => ⟨Or.inr h, Finset.disjoint_right.mp (hDisj0 iL i2 hL2) h⟩⟩
    rw [hEq]; exact hInd0 i2
  have hDhit0 : ∀ u ∈ D, 1 ≤ degIn G S0 u ∧ 1 ≤ degIn G X0 u ∧ 1 ≤ degIn G Y0 u := fun u hu => by
    have huPay : u ∈ FixedPhase.payers G V g0 iS := by
      rcases mem_union.mp (hDeq0 ▸ hu) with h1 | h2
      · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, by rw [(mem_filter.mp h1).2]; exact hLacc⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h2).1, by rw [(mem_filter.mp h2).2]; exact (mem_sdiff.mp hi2Non).2⟩
    obtain ⟨wS, hwS, huwS⟩ := FixedPhase.contacts G huPay hiSAcc
    obtain ⟨wX, hwX, huwX⟩ := FixedPhase.contacts G huPay hiXAcc
    obtain ⟨wY, hwY, huwY⟩ := FixedPhase.contacts G huPay hiYAcc
    exact ⟨card_pos.mpr ⟨wS, (mem_nbrsIn G).mpr ⟨hwS, huwS⟩⟩,
           card_pos.mpr ⟨wX, (mem_nbrsIn G).mpr ⟨hwX, huwX⟩⟩,
           card_pos.mpr ⟨wY, (mem_nbrsIn G).mpr ⟨hwY, huwY⟩⟩⟩
  have hDcard : D.card = 2 * s + 1 := by
    have h1 := hNear.short; have h2 := hNear.long
    have h3 := hNear.full iX hSX.symm hX1; have h4 := hNear.full iY hSY.symm hY1
    have h5 := hNear.full i2 hS2.symm hL2.symm
    rw [hDeq0, card_union_of_disjoint (hDisj0 iL i2 hL2)]; omega
  -- Helper: spec of `solveDirectThreeAccFive_fn`!
  have hSolveDirect : ∀ (S Y X : Finset (Fin N)),
      S ⊆ V → Y ⊆ V → X ⊆ V →
      Disjoint S Y → Disjoint S X → Disjoint Y X →
      S ∪ Y ∪ X = S0 ∪ X0 ∪ Y0 →
      S.card + 1 = s → Y.card = s → X.card = s →
      IsIndep G S → IsIndep G Y → IsIndep G X →
      (∃ mX ∈ X, degIn G S mX = 0) → (∃ mY ∈ Y, degIn G S mY = 0) →
      (∀ u ∈ D, 1 ≤ degIn G S u ∧ 1 ≤ degIn G Y u ∧ 1 ≤ degIn G X u) →
      IsEqualOn G V 5 (solveDirectThreeAccFive_fn G D S Y X s iS iY iX iL i2) :=
    fun S Y X hSv hYv hXv hDSY hDSX hDYX hUnionEq hSc hYc hXc hSi hYi hXi hDirX hDirY hDhit =>
      solveDirectThreeAccFive_fn_spec G hs hAdm hDeg5 hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 hL2
        (filter_subset _ _) (filter_subset _ _) (filter_subset _ _) hBip0 hDcard
        hSv hYv hXv hDSY hDSX hDYX hUnionEq hSc hYc hXc hSi hYi hXi hDirX hDirY hDhit
  -- ==================== DIRECT-DONOR SETUP (`X, Y → S`) ====================
  -- At least one of `X0, Y0` points directly to `S0` (otherwise `Acc = {iS}`, contradicting `Acc.card = 3`)!
  have hOneDir : (∃ m ∈ X0, degIn G S0 m = 0) ∨ (∃ m ∈ Y0, degIn G S0 m = 0) := by
    by_contra hNone; push Not at hNone
    obtain ⟨p, _, hmp, hp1, hp0, hplast⟩ := hSpec.2.2 iX hiXAcc
    have hp2 : 2 ≤ p.length := by
      by_contra hlt; have h1 : p.length = 1 := by omega
      have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
      rw [hp0, hplast] at this; exact hSX this.symm
    -- Look at the last step `p[p.length - 2] → p[p.length - 1] = iS`!
    have hstep := hmp.2 (p.length - 2) (by omega)
    have hlast : p[p.length - 2 + 1]'(by omega) = iS := by convert hplast using 2; omega
    set prev := p[p.length - 2]'(by omega)
    obtain ⟨u, hprevNeS, huPrev, huNoS⟩ := hstep
    rw [hlast] at hprevNeS huNoS
    have huDeg0 : degIn G S0 u = 0 := by
      rw [degIn, card_eq_zero]; ext w; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
      exact fun hw => huNoS w hw
    have hprevAcc : prev ∈ Acc := by
      by_contra hnot
      obtain ⟨w, hwS, huw⟩ := hSpec.2.1 prev hnot iS hiSAcc u huPrev
      exact huNoS w hwS huw
    rw [hAccEq] at hprevAcc
    rcases mem_insert.mp hprevAcc with h0 | h12
    · exact hprevNeS h0
    · rcases mem_insert.mp h12 with hX | hY
      · exact hNone.1 u (by change u ∈ colorClassOn V g0 iX; rw [← hX]; exact huPrev) huDeg0
      · exact hNone.2 u (by change u ∈ colorClassOn V g0 iY; rw [← mem_singleton.mp hY]; exact huPrev) huDeg0
  -- Helper: spec of `orientThreeAccFive_fn`!
  have hOrient : ∀ (iA iB : Fin 5) (A B : Finset (Fin N)) (z : Fin N),
      A = colorClassOn V g0 iA → B = colorClassOn V g0 iB →
      iA ∈ ({iX, iY} : Finset (Fin 5)) → iB ∈ ({iX, iY} : Finset (Fin 5)) → iA ≠ iB →
      z ∈ A → degIn G S0 z = 0 →
      IsEqualOn G V 5 (orientThreeAccFive_fn G D S0 A B s iS iY iX iL i2 z) := by
    intro iA iB A B z hAeq hBeq hiA hiB hiAB hzA hzS0
    unfold orientThreeAccFive_fn
    have hiAAcc : iA ∈ Acc := by rcases mem_insert.mp hiA with rfl | h; exact hiXAcc; exact (mem_singleton.mp h) ▸ hiYAcc
    have hiBAcc : iB ∈ Acc := by rcases mem_insert.mp hiB with rfl | h; exact hiXAcc; exact (mem_singleton.mp h) ▸ hiYAcc
    have hSA : iS ≠ iA := by rcases mem_insert.mp hiA with rfl | h; exact hSX; exact (mem_singleton.mp h) ▸ hSY
    have hSB : iS ≠ iB := by rcases mem_insert.mp hiB with rfl | h; exact hSX; exact (mem_singleton.mp h) ▸ hSY
    have hAL : iA ≠ iL := by rcases mem_insert.mp hiA with rfl | h; exact hX1; exact (mem_singleton.mp h) ▸ hY1
    have hBL : iB ≠ iL := by rcases mem_insert.mp hiB with rfl | h; exact hX1; exact (mem_singleton.mp h) ▸ hY1
    have hUnionAB : S0 ∪ B ∪ A = S0 ∪ X0 ∪ Y0 := by
      rcases mem_insert.mp hiA with rfl | hA1 <;> rcases mem_insert.mp hiB with rfl | hB1
      · exact (hiAB rfl).elim
      · rw [hAeq, hBeq, mem_singleton.mp hB1]; ext x; simp only [S0, X0, Y0, mem_union]; tauto
      · rw [hAeq, hBeq, mem_singleton.mp hA1]
      · exact (hiAB ((mem_singleton.mp hA1).trans (mem_singleton.mp hB1).symm)).elim
    have hDhitAB : ∀ u ∈ D, 1 ≤ degIn G S0 u ∧ 1 ≤ degIn G B u ∧ 1 ≤ degIn G A u := fun u hu => by
      have hh := hDhit0 u hu
      rcases mem_insert.mp hiA with rfl | hA1 <;> rcases mem_insert.mp hiB with rfl | hB1
      · exact (hiAB rfl).elim
      · rw [hAeq, hBeq, mem_singleton.mp hB1]; exact ⟨hh.1, hh.2.2, hh.2.1⟩
      · rw [hAeq, hBeq, mem_singleton.mp hA1]; exact ⟨hh.1, hh.2.1, hh.2.2⟩
      · exact (hiAB ((mem_singleton.mp hA1).trans (mem_singleton.mp hB1).symm)).elim
    have hAc : A.card = s := hAeq ▸ hNear.full iA hSA.symm hAL
    have hBc : B.card = s := hBeq ▸ hNear.full iB hSB.symm hBL
    cases hfb : findFin (fun mB => mB ∈ B ∧ degIn G S0 mB = 0) with
    | some wmB =>
      obtain ⟨mB, hmBB, hmBS0⟩ := wmB
      dsimp only
      exact hSolveDirect S0 B A (filter_subset _ _) (hBeq ▸ filter_subset _ _) (hAeq ▸ filter_subset _ _)
        (hBeq ▸ hDisj0 iS iB hSB) (hAeq ▸ hDisj0 iS iA hSA) (hBeq ▸ hAeq ▸ hDisj0 iB iA hiAB.symm)
        hUnionAB hNear.short hBc hAc (hInd0 iS) (hBeq ▸ hInd0 iB) (hAeq ▸ hInd0 iA)
        ⟨z, hzA, hzS0⟩ ⟨mB, hmBB, hmBS0⟩ hDhitAB
    | none =>
      dsimp only
      have hBdir : ¬ ∃ mB ∈ B, degIn G S0 mB = 0 := fun ⟨mB, hmB, hm0⟩ =>
        (findFin_eq_none_iff _).mp hfb mB ⟨hmB, hm0⟩
      -- `B` does NOT point directly to `S0`, so `B` must point to `A`!
      have hBtoA : ∃ mB ∈ B, degIn G A mB = 0 := by
        obtain ⟨p, _, hmp, hp1, hp0, hplast⟩ := hSpec.2.2 iB hiBAcc
        have hp2 : 2 ≤ p.length := by
          by_contra hlt; have h1 : p.length = 1 := by omega
          have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
          rw [hp0, hplast] at this; exact hSB this.symm
        have hstep := hmp.2 0 (by omega)
        set nxt := p[1]'(by omega)
        have h0eq : p[0]'(by omega) = iB := hp0
        rw [h0eq] at hstep
        obtain ⟨u, hstepNe, huB, huNoNxt⟩ := hstep
        have hnxtAcc : nxt ∈ Acc := by
          have hreach : ∀ k (hk : k < p.length), p[k] ∈ Acc := by
            intro k
            suffices ∀ d, ∀ hk : p.length - 1 - d < p.length, p[p.length - 1 - d] ∈ Acc by
              intro hk
              have hEq : p.length - 1 - (p.length - 1 - k) = k := by omega
              convert this (p.length - 1 - k) (by omega) using 2; exact hEq.symm
            intro d; induction d with
            | zero => intro hk; have : p[p.length - 1 - 0] = p[p.length - 1]'(by omega) := by congr 1
                      rw [this, hplast]; exact hiSAcc
            | succ d ihd =>
              intro hk
              by_cases hlt : d + 1 ≤ p.length - 1
              · have hnextAcc : p[p.length - 1 - (d + 1) + 1]'(by omega) ∈ Acc := by
                  have hEq : p.length - 1 - (d + 1) + 1 = p.length - 1 - d := by omega
                  convert ihd (by omega) using 2
                have hst := hmp.2 (p.length - 1 - (d + 1)) (by omega)
                obtain ⟨v0, _, hv0, hv0no⟩ := hst
                by_contra hnot
                obtain ⟨w, hw, hvw⟩ := hSpec.2.1 _ hnot _ hnextAcc v0 hv0
                exact hv0no w hw hvw
              · have : p.length - 1 - (d + 1) = p.length - 1 - d := by omega
                convert ihd (by omega) using 2
          exact hreach 1 (by omega)
        rw [hAccEq] at hnxtAcc
        have hnxtEqA : nxt = iA := by
          rcases mem_insert.mp hnxtAcc with hS | h12
          · exfalso; apply hBdir; refine ⟨u, hBeq.symm ▸ huB, ?_⟩
            rw [degIn, card_eq_zero]; ext w; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
            exact fun hw => huNoNxt w (by rw [hS]; exact hw)
          · rcases mem_insert.mp h12 with hX | hY
            · rcases mem_insert.mp hiA with rfl | hA1
              · exact hX
              · exfalso; have hiBeqX : iB = iX := by
                  rcases mem_insert.mp hiB with rfl | hB1; rfl
                  exact (hiAB ((mem_singleton.mp hA1).trans (mem_singleton.mp hB1).symm)).elim
                exact hstepNe (hiBeqX.trans hX.symm)
            · rcases mem_insert.mp hiA with rfl | hA1
              · exfalso; have hiBeqY : iB = iY := by
                  rcases mem_insert.mp hiB with rfl | hB1; exact (hiAB rfl).elim
                  exact mem_singleton.mp hB1
                exact hstepNe (hiBeqY.trans (mem_singleton.mp hY).symm)
              · exact (mem_singleton.mp hY).trans (mem_singleton.mp hA1).symm
        refine ⟨u, hBeq.symm ▸ huB, ?_⟩
        rw [degIn, card_eq_zero]; ext w; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
        exact fun hw => huNoNxt w (by rw [hnxtEqA, ← hAeq]; exact hw)
      -- Move `z ∈ A` into `S0`: `S1 = A.erase z`, `A1 = insert z S0`, `B1 = B`!
      set S1 := A.erase z
      set A1 := insert z S0
      have hzNotS0 : z ∉ S0 := Finset.disjoint_right.mp (hAeq ▸ hDisj0 iS iA hSA) hzA
      have hA1i : IsIndep G A1 := fun a ha b hb hab => by
        rcases mem_insert.mp ha with haz | ha' <;> rcases mem_insert.mp hb with hbz | hb'
        · rw [haz, hbz] at hab; exact G.loopless.irrefl _ hab
        · rw [haz] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hzS0; omega
        · rw [hbz] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hzS0; omega
        · exact hInd0 iS a ha' b hb' hab
      have hS1i : IsIndep G S1 := fun a ha b hb => (hAeq ▸ hInd0 iA) a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
      have hUnion1 : S1 ∪ B ∪ A1 = S0 ∪ X0 ∪ Y0 := by
        rw [← hUnionAB]; ext x; simp only [S1, A1, mem_union, mem_erase, mem_insert]
        by_cases hxz : x = z; · subst x; simp [hzA]
        · simp [hxz]; tauto
      cases hfu : findFin (fun u => u ∈ D ∧ degIn G S1 u = 0) with
      | some wu =>
        obtain ⟨u, huD, huMiss⟩ := wu
        dsimp only
        have hDle2 : ∀ x ∈ D, degIn G D x ≤ 2 := fun x hx => by
          have h1 : degIn G (S0 ∪ B ∪ A ∪ D) x = degIn G V x := by
            have hU : S0 ∪ B ∪ A ∪ D = V := by
              rw [hUnionAB]; ext v; simp only [D, mem_union, mem_sdiff]
              exact ⟨fun h => by rcases h with ((h1 | h2) | h3) | ⟨hv, _⟩; exact (mem_filter.mp h1).1; exact (mem_filter.mp h2).1; exact (mem_filter.mp h3).1; exact hv,
                fun hv => by by_cases hm : (v ∈ S0 ∨ v ∈ X0) ∨ v ∈ Y0; exact Or.inl hm; exact Or.inr ⟨hv, hm⟩⟩
            rw [hU]
          have hDSB : Disjoint S0 B := hBeq ▸ hDisj0 iS iB hSB
          have hDSA : Disjoint S0 A := hAeq ▸ hDisj0 iS iA hSA
          have hDBA : Disjoint B A := hBeq ▸ hAeq ▸ hDisj0 iB iA hiAB.symm
          have hDisjD : Disjoint (S0 ∪ B ∪ A) D := by rw [hUnionAB]; exact disjoint_sdiff_self_right
          rw [degIn_split_union G hDisjD, degIn_split_union G (Finset.disjoint_union_left.mpr ⟨hDSA, hDBA⟩), degIn_split_union G hDSB] at h1
          have h5 := hDeg5 x (mem_sdiff.mp hx).1; have hh := hDhitAB x hx; omega
        have hD'c : (D.erase u).card = 2 * s := by rw [card_erase_of_mem huD, hDcard]; omega
        have heqB := balanceTwo_spec G hD'c (isBipartiteOn_subset G (erase_subset _ _) hBip0)
          (fun x hx => (degIn_mono G (erase_subset _ _) x).trans (hDle2 x (mem_of_mem_erase hx)))
        set P1 := colorClassOn (D.erase u) (balanceTwo G (D.erase u) s) 0
        set P2 := (D.erase u) \ P1
        have hP1c : P1.card = s := equalOn_class_card (by decide) hD'c heqB 0
        have hP1sub : P1 ⊆ D.erase u := filter_subset _ _
        have hP2c : P2.card = s := by rw [card_sdiff_of_subset hP1sub, hD'c, hP1c]; omega
        have hP1i : IsIndep G P1 := fun a ha b hb hab => heqB.1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
        have hP2i : IsIndep G P2 := fun a ha b hb hab => by
          have hfa : balanceTwo G (D.erase u) s a = 1 := by
            rcases fin2_cases (balanceTwo G (D.erase u) s a) with h | h; exact ((mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)).elim; exact h
          have hfb : balanceTwo G (D.erase u) s b = 1 := by
            rcases fin2_cases (balanceTwo G (D.erase u) s b) with h | h; exact ((mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)).elim; exact h
          exact heqB.1 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab (hfa.trans hfb.symm)
        set S1' := insert u S1
        have hS1'i : IsIndep G S1' := fun a ha b hb hab => by
          rcases mem_insert.mp ha with hau | ha' <;> rcases mem_insert.mp hb with hbu | hb'
          · rw [hau, hbu] at hab; exact G.loopless.irrefl _ hab
          · rw [hau] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at huMiss; omega
          · rw [hbu] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at huMiss; omega
          · exact hS1i a ha' b hb' hab
        have hDisjAll : Disjoint (S1 ∪ B ∪ A1) D := by rw [hUnion1]; exact disjoint_sdiff_self_right
        have hCov : S1' ∪ B ∪ A1 ∪ P1 ∪ P2 = V := by
          have hUV : S1 ∪ B ∪ A1 ∪ D = V := by
            rw [hUnion1]; ext v; simp only [D, mem_union, mem_sdiff]
            exact ⟨fun h => by rcases h with ((h1 | h2) | h3) | ⟨hv, _⟩; exact (mem_filter.mp h1).1; exact (mem_filter.mp h2).1; exact (mem_filter.mp h3).1; exact hv,
              fun hv => by by_cases hm : (v ∈ S0 ∨ v ∈ X0) ∨ v ∈ Y0; exact Or.inl hm; exact Or.inr ⟨hv, hm⟩⟩
          rw [← hUV]; ext x; simp only [S1', P2, mem_union, mem_insert, mem_sdiff]
          constructor
          · rintro (((((rfl | h1) | h2) | h3) | h4) | ⟨h5, _⟩)
            · exact Or.inr huD
            · exact Or.inl (Or.inl (Or.inl h1))
            · exact Or.inl (Or.inl (Or.inr h2))
            · exact Or.inl (Or.inr h3)
            · exact Or.inr (mem_of_mem_erase ((filter_subset _ _) h4))
            · exact Or.inr (mem_of_mem_erase h5)
          · rintro (((h1 | h2) | h3) | hD)
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
            · exact Or.inl (Or.inl (Or.inr h3))
            · by_cases hxu : x = u
              · subst x; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
              · by_cases h1 : x ∈ P1
                · exact Or.inl (Or.inr h1)
                · exact Or.inr ⟨mem_erase.mpr ⟨hxu, hD⟩, h1⟩
        have hDisjS1B : Disjoint S1 B := Disjoint.mono_left (erase_subset _ _) (hAeq ▸ hBeq ▸ hDisj0 iA iB hiAB)
        have hDisjS1A1 : Disjoint S1 A1 := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h2 with rfl | hS; exact (mem_erase.mp h1).1 rfl
          exact Finset.disjoint_left.mp (hAeq ▸ hDisj0 iS iA hSA) hS (mem_of_mem_erase h1)
        have hDisjBA1 : Disjoint B A1 := Finset.disjoint_right.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_left.mp (hAeq ▸ hBeq ▸ hDisj0 iA iB hiAB) hzA h2
          exact Finset.disjoint_left.mp (hBeq ▸ hDisj0 iS iB hSB) hS h2
        have ⟨hgP, h1', h2', h3', h4', h5'⟩ := coloring_of_five_parts_gen_fn_spec G hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 hL2 hCov
          (Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hS1; exact Finset.disjoint_left.mp hDisjAll (mem_union_left _ (mem_union_right _ h2)) huD
            exact Finset.disjoint_left.mp hDisjS1B hS1 h2)
          (Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hS1; exact Finset.disjoint_left.mp hDisjAll (mem_union_right _ h2) huD
            exact Finset.disjoint_left.mp hDisjS1A1 hS1 h2)
          (Finset.disjoint_left.mpr fun x h1 h2 => by
            have hxE := (filter_subset _ _) h2
            rcases mem_insert.mp h1 with rfl | hS1; exact (mem_erase.mp hxE).1 rfl
            exact Finset.disjoint_left.mp hDisjAll (mem_union_left _ (mem_union_left _ hS1)) (mem_of_mem_erase hxE))
          (Finset.disjoint_left.mpr fun x h1 h2 => by
            have hxE := (mem_sdiff.mp h2).1
            rcases mem_insert.mp h1 with rfl | hS1; exact (mem_erase.mp hxE).1 rfl
            exact Finset.disjoint_left.mp hDisjAll (mem_union_left _ (mem_union_left _ hS1)) (mem_of_mem_erase hxE))
          hDisjBA1
          (Finset.disjoint_left.mpr fun x h1 h2 => Finset.disjoint_left.mp hDisjAll (mem_union_left _ (mem_union_right _ h1)) (mem_of_mem_erase ((filter_subset _ _) h2)))
          (Finset.disjoint_left.mpr fun x h1 h2 => Finset.disjoint_left.mp hDisjAll (mem_union_left _ (mem_union_right _ h1)) (mem_of_mem_erase (mem_sdiff.mp h2).1))
          (Finset.disjoint_left.mpr fun x h1 h2 => Finset.disjoint_left.mp hDisjAll (mem_union_right _ h1) (mem_of_mem_erase ((filter_subset _ _) h2)))
          (Finset.disjoint_left.mpr fun x h1 h2 => Finset.disjoint_left.mp hDisjAll (mem_union_right _ h1) (mem_of_mem_erase (mem_sdiff.mp h2).1))
          disjoint_sdiff_self_right hS1'i (hBeq ▸ hInd0 iB) hA1i hP1i hP2i
        have huNotS1 : u ∉ S1 := fun h => Finset.disjoint_left.mp hDisjAll (mem_union_left _ (mem_union_left _ h)) huD
        have hcs : ∀ col : Fin 5, (colorClassOn V (coloring_of_five_parts_gen_fn S1' B A1 P1 iS iY iX iL i2) col).card = s := fun col => by
          have hcov : col = iS ∨ col = iY ∨ col = iX ∨ col = iL ∨ col = i2 :=
            FourOreTwoPayer.fin5_cover hSY hSX hS1 hS2 hYX hY1 hY2 hX1 hX2 hL2 col
          rcases hcov with rfl | rfl | rfl | rfl | rfl
          · rw [h1', card_insert_of_notMem huNotS1, card_erase_of_mem hzA, hAc]; omega
          · rw [h2']; exact hBc
          · rw [h3', card_insert_of_notMem hzNotS0]; exact hNear.short
          · rw [h4']; exact hP1c
          · rw [h5']; exact hP2c
        exact ⟨hgP, fun a b => by rw [hcs a, hcs b]⟩
      | none =>
        have hMissS1 : ∀ u ∈ D, degIn G S1 u ≠ 0 := fun u hu h0 =>
          (findFin_eq_none_iff _).mp hfu u ⟨hu, h0⟩
        obtain ⟨mB, hmBB, hmBA0⟩ := hBtoA
        have hAsubV : A ⊆ V := hAeq ▸ filter_subset _ _
        exact hSolveDirect S1 B A1
          (Subset.trans (erase_subset _ _) hAsubV)
          (hBeq ▸ filter_subset _ _)
          (insert_subset (hAsubV hzA) (filter_subset _ _))
          (Disjoint.mono_left (erase_subset _ _) (hAeq ▸ hBeq ▸ hDisj0 iA iB hiAB))
          (Finset.disjoint_left.mpr fun x h1 h2 => by
            rcases mem_insert.mp h2 with rfl | hS; exact (mem_erase.mp h1).1 rfl
            exact Finset.disjoint_left.mp (hAeq ▸ hDisj0 iS iA hSA) hS (mem_of_mem_erase h1))
          (Finset.disjoint_right.mpr fun x h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_left.mp (hAeq ▸ hBeq ▸ hDisj0 iA iB hiAB) hzA h2
            exact Finset.disjoint_left.mp (hBeq ▸ hDisj0 iS iB hSB) hS h2)
          hUnion1 (by rw [card_erase_of_mem hzA, hAc]; omega) hBc
          (by rw [card_insert_of_notMem hzNotS0]; exact hNear.short)
          hS1i (hBeq ▸ hInd0 iB) hA1i
          ⟨z, mem_insert_self z S0, by
            rw [degIn, card_eq_zero]; ext w; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
            intro hw; exact (hAeq ▸ hInd0 iA) z hzA w (mem_of_mem_erase hw)⟩
          ⟨mB, hmBB, by have := (degIn_mono G (erase_subset z A) mB).trans (le_of_eq hmBA0); change degIn G (A.erase z) mB = 0; omega⟩
          (fun u hu => ⟨by have := hMissS1 u hu; omega, (hDhitAB u hu).2.1,
            (hDhitAB u hu).1.trans (degIn_mono G (subset_insert z S0) u)⟩)
  cases hfzX : findFin (fun z => z ∈ X0 ∧ degIn G S0 z = 0) with
  | some wz =>
      obtain ⟨z, hzX, hzS0⟩ := wz
      dsimp only
      exact hOrient iX iY X0 Y0 z rfl rfl (mem_insert_self iX {iY}) (mem_insert_of_mem (mem_singleton_self iY)) hiXY hzX hzS0
  | none =>
      dsimp only
      cases hfzY : findFin (fun z => z ∈ Y0 ∧ degIn G S0 z = 0) with
      | some wz =>
          obtain ⟨z, hzY, hzS0⟩ := wz
          dsimp only
          exact hOrient iY iX Y0 X0 z rfl rfl (mem_insert_of_mem (mem_singleton_self iY)) (mem_insert_self iX {iY}) hiXY.symm hzY hzS0
      | none =>
          exfalso
          rcases hOneDir with ⟨m, hmX, hmS⟩ | ⟨m, hmY, hmS⟩
          · exact (findFin_eq_none_iff _).mp hfzX m ⟨hmX, hmS⟩
          · exact (findFin_eq_none_iff _).mp hfzY m ⟨hmY, hmS⟩

/-- Existential wrapper preserving the `solveThreeAccFive` theorem signature. -/
theorem solveThreeAccFive (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {g0 : Fin N → Fin 5} {s : ℕ} {iS iL : Fin 5}
    (hs : 1 ≤ s) (_hcard : V.card = 5 * s) (hAdm : IsAdmissibleOn G V 5)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hNear : FixedPhase.Near G V g0 s iS iL)
    (hAcc3 : (accessibleClasses G V 5 g0 iS).card = 3) :
    ∃ g : Fin N → Fin 5, IsEqualOn G V 5 g :=
  ⟨solveThreeAccFive_fn G V g0 s iS iL, solveThreeAccFive_fn_spec G hs _hcard hAdm hDeg5 hNear hAcc3⟩

end KKMS.FiveTwoPayer
