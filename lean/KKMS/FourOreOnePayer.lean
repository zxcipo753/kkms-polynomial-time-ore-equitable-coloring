module

public import KKMS.FourOreTwoPayer
public import KKMS.EqualityReduce
public import KKMS.HoleMove
public import KKMS.BicliqueTransfer
public import KKMS.CompUtil

@[expose] public section

/-!
# Section 8.11 (`sec:onefour`) & Full Unrestricted Four-Color Solver (`KKMS/FourOreOnePayer.lean`)

Implements and proves completely (self-contained) Section 8.11 (`sec:onefour`) and the FULL
unrestricted `r = 4` (`Θ(G) ≤ 8`, NO `Δ ≤ 4` assumption!) equitable coloring construction:
- **Part 1 (`elimDeg5Center4`, `preprocessThreeAcc4`)**: 3-case immovable deg-5 center elimination
  and single-edge large-payer switch loop (`≤ N` iterations) establishing `CleanThreeAcc4`.
- **Part 2 (`listOrDeficient4`, `preparePos4`)**: balanced paths in `H ∪ B` via `lem_largepath`,
  Hall's `findDistinctReps` over real targets + private dummies, Hall success → Equal 4-coloring,
  Hall failure → `×4` integer deficient family `(F, C, w, Pos)` and path-switch preparation.
- **Part 3 (`solveThreeAccFourOre`)**: three applications (`X, H, X`) and final `K_{3,5}`
  contradiction against `IsAdmissibleOn G V 4`.
- **Part 4 (`repairNearFourOre`, `solveResidualFourOre`, `solveOrdinaryFourOre`,
  `solveOrdinaryFourOreEquitable`, `solveFourOre`)**: complete unrestricted `r = 4` (`Θ ≤ 8`)
  equitable coloring + rigid exception certificate for ALL graphs!
-/

namespace KKMS.FourOreOnePayer

open SimpleGraph Finset RepairFour FixedBalance FourOreClean FourOreCleanTwo FourOreTwoPayer

variable {N : ℕ}

/-! ### Part 1: Direct-Witness Setup, Immovable Deg-5 Center Elimination & Clean Preprocessing -/

/-- Computable 4-coloring builder from 4 pairwise-disjoint independent sets of size `s` covering `V`. -/
def equalFourPartsFn (A0 A1 A2 A3 : Finset (Fin N)) : Fin N → Fin 4 :=
  coloring_of_four_parts_fn A0 A1 A2 A3 0 1 2 3

private lemma equalFourPartsFn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V A0 A1 A2 A3 : Finset (Fin N)} {s : ℕ}
    (hCov : A0 ∪ A1 ∪ A2 ∪ A3 = V)
    (d01 : Disjoint A0 A1) (d02 : Disjoint A0 A2) (d03 : Disjoint A0 A3)
    (d12 : Disjoint A1 A2) (d13 : Disjoint A1 A3) (d23 : Disjoint A2 A3)
    (i0 : IsIndep G A0) (i1 : IsIndep G A1) (i2 : IsIndep G A2) (i3 : IsIndep G A3)
    (c0 : A0.card = s) (c1 : A1.card = s) (c2 : A2.card = s) (c3 : A3.card = s) :
    IsEqualOn G V 4 (equalFourPartsFn A0 A1 A2 A3) := by
  have hsp := coloring_of_four_parts_gen_fn_spec G
    (iS := (0 : Fin 4)) (iX := 1) (i1 := 2) (i2 := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hCov d01 d02 d03 d12 d13 d23 i0 i1 i2 i3
  have hcs : ∀ col : Fin 4, (colorClassOn V (equalFourPartsFn A0 A1 A2 A3) col).card = s := fun col => by
    fin_cases col
    · change (colorClassOn V (coloring_of_four_parts_fn A0 A1 A2 A3 0 1 2 3) 0).card = s
      rw [hsp.2.1]; exact c0
    · change (colorClassOn V (coloring_of_four_parts_fn A0 A1 A2 A3 0 1 2 3) 1).card = s
      rw [hsp.2.2.1]; exact c1
    · change (colorClassOn V (coloring_of_four_parts_fn A0 A1 A2 A3 0 1 2 3) 2).card = s
      rw [hsp.2.2.2.1]; exact c2
    · change (colorClassOn V (coloring_of_four_parts_fn A0 A1 A2 A3 0 1 2 3) 3).card = s
      rw [hsp.2.2.2.2]; exact c3
  exact ⟨hsp.1, fun a b => by rw [hcs a, hcs b]⟩

/-- Helper: build an Equal 4-coloring of `V` from 4 pairwise-disjoint independent sets of size `s` covering `V`. -/
private lemma equalFour_of_parts (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V A0 A1 A2 A3 : Finset (Fin N)} {s : ℕ}
    (hCov : A0 ∪ A1 ∪ A2 ∪ A3 = V)
    (d01 : Disjoint A0 A1) (d02 : Disjoint A0 A2) (d03 : Disjoint A0 A3)
    (d12 : Disjoint A1 A2) (d13 : Disjoint A1 A3) (d23 : Disjoint A2 A3)
    (i0 : IsIndep G A0) (i1 : IsIndep G A1) (i2 : IsIndep G A2) (i3 : IsIndep G A3)
    (c0 : A0.card = s) (c1 : A1.card = s) (c2 : A2.card = s) (c3 : A3.card = s) :
    ∃ g : Fin N → Fin 4, IsEqualOn G V 4 g :=
  ⟨equalFourPartsFn A0 A1 A2 A3, equalFourPartsFn_spec G hCov d01 d02 d03 d12 d13 d23 i0 i1 i2 i3 c0 c1 c2 c3⟩

/-- Basic 3-accessible-class partition state `(S, X, H, B)` with direct witnesses `X → S` and `H → S`. -/
def ThreeAccBase4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (S X H B : Finset (Fin N)) : Prop :=
  S ∪ X ∪ H ∪ B = V ∧
  Disjoint S X ∧ Disjoint S H ∧ Disjoint S B ∧ Disjoint X H ∧ Disjoint X B ∧ Disjoint H B ∧
  S.card + 1 = s ∧ X.card = s ∧ H.card = s ∧ B.card = s + 1 ∧
  IsIndep G S ∧ IsIndep G X ∧ IsIndep G H ∧ IsIndep G B ∧
  (∃ mX ∈ X, degIn G S mX = 0) ∧ (∃ mH ∈ H, degIn G S mH = 0)

lemma threeAccBase4_swap (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} {s : ℕ}
    (h : ThreeAccBase4 G V s S X H B) : ThreeAccBase4 G V s S H X B := by
  obtain ⟨hU, dSX, dSH, dSB, dXH, dXB, dHB, cS, cX, cH, cB, iS, iX, iH, iB, mX, mH⟩ := h
  refine ⟨by rw [← hU]; ext x; simp only [mem_union]; tauto,
    dSH, dSX, dSB, dXH.symm, dHB, dXB, cS, cH, cX, cB, iS, iH, iX, iB, mH, mX⟩

lemma threeAccBase4_degSplit (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} {s : ℕ}
    (h : ThreeAccBase4 G V s S X H B) (u : Fin N) :
    degIn G V u = degIn G S u + degIn G X u + degIn G H u + degIn G B u := by
  obtain ⟨hU, dSX, dSH, dSB, dXH, dXB, dHB, _⟩ := h
  have h1 : degIn G (S ∪ X ∪ H ∪ B) u = degIn G V u := by rw [hU]
  rw [degIn_split_union G (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨dSB, dXB⟩, dHB⟩),
    degIn_split_union G (Finset.disjoint_union_left.mpr ⟨dSH, dXH⟩), degIn_split_union G dSX] at h1
  omega

private lemma findSome?_eq_none_forall4 {α β : Type*} {f : α → Option β} {l : List α}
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

/-- Computable direct-export check for 3-accessible state `(S, X, H, B)`. -/
def tryDirectExports4_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S X H B : Finset (Fin N)) (s : ℕ) : Option (Fin N → Fin 4) :=
  match CompUtil.findFin (fun y => y ∈ B ∧ degIn G S y = 0) with
  | some ⟨y, _⟩ => some (equalFourPartsFn (insert y S) X H (B.erase y))
  | none =>
  match CompUtil.findFin (fun y => y ∈ B ∧ degIn G X y = 0) with
  | some ⟨y, _⟩ =>
      match CompUtil.findFin (fun m => m ∈ X ∧ degIn G S m = 0) with
      | some ⟨mX, _⟩ => some (equalFourPartsFn (insert mX S) (insert y (X.erase mX)) H (B.erase y))
      | none => none
  | none =>
  match CompUtil.findFin (fun y => y ∈ B ∧ degIn G H y = 0) with
  | some ⟨y, _⟩ =>
      match CompUtil.findFin (fun m => m ∈ H ∧ degIn G S m = 0) with
      | some ⟨mH, _⟩ => some (equalFourPartsFn (insert mH S) X (insert y (H.erase mH)) (B.erase y))
      | none => none
  | none =>
  match (List.finRange N).findSome? (fun m =>
      if m ∈ X ∧ (degIn G S m = 0 ∨ degIn G H m = 0) then
        match orientTwoColor G (X.erase m ∪ B) s with
        | some P => some (m, P)
        | none => none
      else none) with
  | some (m, P) =>
      let Q := (X.erase m ∪ B) \ P
      if degIn G S m = 0 then
        some (equalFourPartsFn (insert m S) H P Q)
      else
        match CompUtil.findFin (fun u => u ∈ H ∧ degIn G S u = 0) with
        | some ⟨mH, _⟩ => some (equalFourPartsFn (insert mH S) (insert m (H.erase mH)) P Q)
        | none => none
  | none => none

/-- Immediate computable exit if any `y ∈ B` misses `S`, `X`, or `H`, OR if any movable `m ∈ MovX`
allows balancing `(X.erase m) ∪ B`! -/
private lemma tryDirectExports4_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} {s : ℕ}
    (hBase : ThreeAccBase4 G V s S X H B) :
    match tryDirectExports4_fn G S X H B s with
    | some g => IsEqualOn G V 4 g
    | none =>
      (∀ y ∈ B, 1 ≤ degIn G S y ∧ 1 ≤ degIn G X y ∧ 1 ≤ degIn G H y) ∧
      (∀ m ∈ X, (degIn G S m = 0 ∨ degIn G H m = 0) →
        ¬ ∃ P : Finset (Fin N), P ⊆ X.erase m ∪ B ∧ P.card = s ∧
          IsIndep G P ∧ IsIndep G ((X.erase m ∪ B) \ P)) := by
  obtain ⟨hU, dSX, dSH, dSB, dXH, dXB, dHB, cS, cX, cH, cB, iS, iX, iH, iB, ⟨mX0, hmXX0, hmXS0⟩, ⟨mH0, hmHH0, hmHS0⟩⟩ := hBase
  unfold tryDirectExports4_fn
  cases hfS : CompUtil.findFin (fun y => y ∈ B ∧ degIn G S y = 0) with
  | some wy =>
    rcases wy with ⟨y, hyB, hyS⟩
    dsimp only
    have hyNS : y ∉ S := Finset.disjoint_right.mp dSB hyB
    refine equalFourPartsFn_spec G (A0 := insert y S) (A1 := X) (A2 := H) (A3 := B.erase y) ?_
      (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_right.mp dXB hyB h2; exact Finset.disjoint_left.mp dSX hS h2)
      (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_right.mp dHB hyB h2; exact Finset.disjoint_left.mp dSH hS h2)
      (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact (mem_erase.mp h2).1 rfl; exact Finset.disjoint_left.mp dSB hS (mem_of_mem_erase h2))
      dXH (Disjoint.mono_right (erase_subset _ _) dXB) (Disjoint.mono_right (erase_subset _ _) dHB)
      (fun a ha b hb hab => by
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact G.loopless.irrefl _ hab
        · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hyS; omega
        · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hyS; omega
        · exact iS a ha' b hb' hab)
      iX iH (fun a ha b hb => iB a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      (by rw [card_insert_of_notMem hyNS]; omega) cX cH (by rw [card_erase_of_mem hyB, cB]; omega)
    · rw [← hU]; ext z; simp only [mem_union, mem_insert, mem_erase]
      by_cases hzy : z = y; · subst z; simp [hyB]
      · simp [hzy]
  | none =>
    dsimp only
    have hMS : ∀ y ∈ B, degIn G S y ≠ 0 := fun y hyB hy0 =>
      (CompUtil.findFin_eq_none_iff _).mp hfS y ⟨hyB, hy0⟩
    cases hfX : CompUtil.findFin (fun y => y ∈ B ∧ degIn G X y = 0) with
    | some wy =>
      rcases wy with ⟨y, hyB, hyX⟩
      dsimp only
      cases hfMX : CompUtil.findFin (fun m => m ∈ X ∧ degIn G S m = 0) with
      | none => exact ((CompUtil.findFin_eq_none_iff _).mp hfMX mX0 ⟨hmXX0, hmXS0⟩).elim
      | some wm =>
        rcases wm with ⟨mX, hmXX, hmXS⟩
        dsimp only
        have hmXNS : mX ∉ S := Finset.disjoint_right.mp dSX hmXX
        have hyNX : y ∉ X.erase mX := fun h => Finset.disjoint_left.mp dXB (mem_of_mem_erase h) hyB
        refine equalFourPartsFn_spec G (A0 := insert mX S) (A1 := insert y (X.erase mX)) (A2 := H) (A3 := B.erase y) ?_
          (Finset.disjoint_left.mpr fun z h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hX
            · exact Finset.disjoint_left.mp dXB hmXX hyB
            · exact (mem_erase.mp hX).1 rfl
            · exact Finset.disjoint_left.mp dSB hS hyB
            · exact Finset.disjoint_left.mp dSX hS (mem_of_mem_erase hX))
          (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_left.mp dXH hmXX h2; exact Finset.disjoint_left.mp dSH hS h2)
          (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_left.mp dXB hmXX (mem_of_mem_erase h2); exact Finset.disjoint_left.mp dSB hS (mem_of_mem_erase h2))
          (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hX; exact Finset.disjoint_right.mp dHB hyB h2; exact Finset.disjoint_left.mp dXH (mem_of_mem_erase hX) h2)
          (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hX; exact (mem_erase.mp h2).1 rfl; exact Finset.disjoint_left.mp dXB (mem_of_mem_erase hX) (mem_of_mem_erase h2))
          (Disjoint.mono_right (erase_subset _ _) dHB)
          (fun a ha b hb hab => by
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact G.loopless.irrefl _ hab
            · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hmXS; omega
            · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hmXS; omega
            · exact iS a ha' b hb' hab)
          (fun a ha b hb hab => by
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact G.loopless.irrefl _ hab
            · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hb', hab⟩⟩; unfold degIn at hyX; omega
            · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ha', hab.symm⟩⟩; unfold degIn at hyX; omega
            · exact iX a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
          iH (fun a ha b hb => iB a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
          (by rw [card_insert_of_notMem hmXNS]; omega)
          (by rw [card_insert_of_notMem hyNX, card_erase_of_mem hmXX, cX]; omega) cH (by rw [card_erase_of_mem hyB, cB]; omega)
        · rw [← hU]; ext z; simp only [mem_union, mem_insert, mem_erase]
          by_cases hzy : z = y; · subst z; simp [hyB]
          · by_cases hzm : z = mX; · subst z; simp [hmXX]
            · simp [hzy, hzm]
    | none =>
      dsimp only
      have hMX : ∀ y ∈ B, degIn G X y ≠ 0 := fun y hyB hy0 =>
        (CompUtil.findFin_eq_none_iff _).mp hfX y ⟨hyB, hy0⟩
      cases hfH : CompUtil.findFin (fun y => y ∈ B ∧ degIn G H y = 0) with
      | some wy =>
        rcases wy with ⟨y, hyB, hyH⟩
        dsimp only
        cases hfMH : CompUtil.findFin (fun m => m ∈ H ∧ degIn G S m = 0) with
        | none => exact ((CompUtil.findFin_eq_none_iff _).mp hfMH mH0 ⟨hmHH0, hmHS0⟩).elim
        | some wm =>
          rcases wm with ⟨mH, hmHH, hmHS⟩
          dsimp only
          have hmHNS : mH ∉ S := Finset.disjoint_right.mp dSH hmHH
          have hyNH : y ∉ H.erase mH := fun h => Finset.disjoint_left.mp dHB (mem_of_mem_erase h) hyB
          refine equalFourPartsFn_spec G (A0 := insert mH S) (A1 := X) (A2 := insert y (H.erase mH)) (A3 := B.erase y) ?_
            (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_right.mp dXH hmHH h2; exact Finset.disjoint_left.mp dSX hS h2)
            (Finset.disjoint_left.mpr fun z h1 h2 => by
              rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hH
              · exact Finset.disjoint_left.mp dHB hmHH hyB
              · exact (mem_erase.mp hH).1 rfl
              · exact Finset.disjoint_left.mp dSB hS hyB
              · exact Finset.disjoint_left.mp dSH hS (mem_of_mem_erase hH))
            (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_left.mp dHB hmHH (mem_of_mem_erase h2); exact Finset.disjoint_left.mp dSB hS (mem_of_mem_erase h2))
            (Finset.disjoint_right.mpr fun z h2 h1 => by rcases mem_insert.mp h2 with rfl | hH; exact Finset.disjoint_left.mp dXB h1 hyB; exact Finset.disjoint_left.mp dXH h1 (mem_of_mem_erase hH))
            (Disjoint.mono_right (erase_subset _ _) dXB)
            (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hH; exact (mem_erase.mp h2).1 rfl; exact Finset.disjoint_left.mp dHB (mem_of_mem_erase hH) (mem_of_mem_erase h2))
            (fun a ha b hb hab => by
              rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
              · exact G.loopless.irrefl _ hab
              · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hmHS; omega
              · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hmHS; omega
              · exact iS a ha' b hb' hab)
            iX (fun a ha b hb hab => by
              rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
              · exact G.loopless.irrefl _ hab
              · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hb', hab⟩⟩; unfold degIn at hyH; omega
              · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ha', hab.symm⟩⟩; unfold degIn at hyH; omega
              · exact iH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
            (fun a ha b hb => iB a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
            (by rw [card_insert_of_notMem hmHNS]; omega) cX
            (by rw [card_insert_of_notMem hyNH, card_erase_of_mem hmHH, cH]; omega) (by rw [card_erase_of_mem hyB, cB]; omega)
          · rw [← hU]; ext z; simp only [mem_union, mem_insert, mem_erase]
            by_cases hzy : z = y; · subst z; simp [hyB]
            · by_cases hzm : z = mH; · subst z; simp [hmHH]
              · simp [hzy, hzm]
      | none =>
        dsimp only
        have hMH : ∀ y ∈ B, degIn G H y ≠ 0 := fun y hyB hy0 =>
          (CompUtil.findFin_eq_none_iff _).mp hfH y ⟨hyB, hy0⟩
        cases hBal : (List.finRange N).findSome? (fun m =>
            if m ∈ X ∧ (degIn G S m = 0 ∨ degIn G H m = 0) then
              match orientTwoColor G (X.erase m ∪ B) s with
              | some P => some (m, P)
              | none => none
            else none) with
        | none =>
          dsimp only
          refine ⟨fun y hy => ⟨by have := hMS y hy; omega, by have := hMX y hy; omega, by have := hMH y hy; omega⟩,
            fun m hmX hmM hex => ?_⟩
          have hfm := findSome?_eq_none_forall4 hBal m (List.mem_finRange m)
          simp only [hmX, hmM, and_self, ↓reduceIte] at hfm
          have hspec := orientTwoColor_spec G (X.erase m ∪ B) s
          cases ho : orientTwoColor G (X.erase m ∪ B) s with
          | some P => rw [ho] at hfm; cases hfm
          | none => rw [ho] at hspec; exact hspec hex
        | some mp =>
          rcases mp with ⟨m, P⟩
          dsimp only
          obtain ⟨m', _, hm'⟩ := List.exists_of_findSome?_eq_some hBal
          by_cases hmc : m' ∈ X ∧ (degIn G S m' = 0 ∨ degIn G H m' = 0)
          · rw [ite_eq_left hmc] at hm'
            have hspec := orientTwoColor_spec G (X.erase m' ∪ B) s
            cases ho : orientTwoColor G (X.erase m' ∪ B) s with
            | none => rw [ho] at hm'; cases hm'
            | some P' =>
              rw [ho] at hm' hspec
              injection hm' with hmp
              rcases Prod.mk.inj hmp with ⟨hmEq, hPEq⟩
              rw [← hmEq, ← hPEq]
              obtain ⟨hmX, hmMiss⟩ := hmc
              obtain ⟨hPsub, hPc, hPi, hQi⟩ := hspec
              set Q := (X.erase m' ∪ B) \ P'
              have hU2c : (X.erase m' ∪ B).card = 2 * s := by
                rw [card_union_of_disjoint (Disjoint.mono_left (erase_subset _ _) dXB), card_erase_of_mem hmX, cX, cB]; omega
              have hQc : Q.card = s := by rw [card_sdiff_of_subset hPsub, hU2c, hPc]; omega
              by_cases hmS : degIn G S m' = 0
              · simp only [hmS, ↓reduceIte]
                have hmNS : m' ∉ S := Finset.disjoint_right.mp dSX hmX
                refine equalFourPartsFn_spec G (A0 := insert m' S) (A1 := H) (A2 := P') (A3 := Q) ?_
                  (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_left.mp dXH hmX h2; exact Finset.disjoint_left.mp dSH hS h2)
                  (Finset.disjoint_left.mpr fun z h1 h2 => by
                    rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_union.mp (hPsub h2) with hX | hB
                    · exact (mem_erase.mp hX).1 rfl
                    · exact Finset.disjoint_left.mp dXB hmX hB
                    · exact Finset.disjoint_left.mp dSX hS (mem_of_mem_erase hX)
                    · exact Finset.disjoint_left.mp dSB hS hB)
                  (Finset.disjoint_left.mpr fun z h1 h2 => by
                    rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_union.mp (mem_sdiff.mp h2).1 with hX | hB
                    · exact (mem_erase.mp hX).1 rfl
                    · exact Finset.disjoint_left.mp dXB hmX hB
                    · exact Finset.disjoint_left.mp dSX hS (mem_of_mem_erase hX)
                    · exact Finset.disjoint_left.mp dSB hS hB)
                  (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_union.mp (hPsub h2) with hX | hB; exact Finset.disjoint_right.mp dXH h1 (mem_of_mem_erase hX); exact Finset.disjoint_left.mp dHB h1 hB)
                  (Finset.disjoint_left.mpr fun z h1 h2 => by rcases mem_union.mp (mem_sdiff.mp h2).1 with hX | hB; exact Finset.disjoint_right.mp dXH h1 (mem_of_mem_erase hX); exact Finset.disjoint_left.mp dHB h1 hB)
                  disjoint_sdiff_self_right
                  (fun a ha b hb hab => by
                    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                    · exact G.loopless.irrefl _ hab
                    · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hmS; omega
                    · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hmS; omega
                    · exact iS a ha' b hb' hab)
                  iH hPi hQi (by rw [card_insert_of_notMem hmNS]; omega) cH hPc hQc
                · rw [← hU]; ext z; simp only [Q, mem_union, mem_insert, mem_erase, mem_sdiff]
                  constructor
                  · rintro (((hA | hH) | hP) | ⟨hX | hB, _⟩)
                    · rcases hA with rfl | hS
                      · exact Or.inl (Or.inl (Or.inr hmX))
                      · exact Or.inl (Or.inl (Or.inl hS))
                    · exact Or.inl (Or.inr hH)
                    · rcases mem_union.mp (hPsub hP) with hX | hB
                      · exact Or.inl (Or.inl (Or.inr (mem_of_mem_erase hX)))
                      · exact Or.inr hB
                    · exact Or.inl (Or.inl (Or.inr hX.2))
                    · exact Or.inr hB
                  · rintro (((hS | hX) | hH) | hB)
                    · exact Or.inl (Or.inl (Or.inl (Or.inr hS)))
                    · by_cases hzm : z = m'; · subst z; exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
                      · by_cases hP : z ∈ P'; exact Or.inl (Or.inr hP); exact Or.inr ⟨Or.inl ⟨hzm, hX⟩, hP⟩
                    · exact Or.inl (Or.inl (Or.inr hH))
                    · by_cases hP : z ∈ P'; exact Or.inl (Or.inr hP); exact Or.inr ⟨Or.inr hB, hP⟩
              · simp only [hmS, ↓reduceIte]
                have hmH0 : degIn G H m' = 0 := hmMiss.resolve_left hmS
                cases hfMH2 : CompUtil.findFin (fun u => u ∈ H ∧ degIn G S u = 0) with
                | none => exact ((CompUtil.findFin_eq_none_iff _).mp hfMH2 mH0 ⟨hmHH0, hmHS0⟩).elim
                | some wm =>
                  rcases wm with ⟨mH, hmHH, hmHS⟩
                  dsimp only
                  have hmHNS : mH ∉ S := Finset.disjoint_right.mp dSH hmHH
                  have hmNH : m' ∉ H.erase mH := fun h => Finset.disjoint_left.mp dXH hmX (mem_of_mem_erase h)
                  refine equalFourPartsFn_spec G (A0 := insert mH S) (A1 := insert m' (H.erase mH)) (A2 := P') (A3 := Q) ?_
                    (Finset.disjoint_left.mpr fun z h1 h2 => by
                      rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hH
                      · exact Finset.disjoint_right.mp dXH hmHH hmX
                      · exact (mem_erase.mp hH).1 rfl
                      · exact Finset.disjoint_left.mp dSX hS hmX
                      · exact Finset.disjoint_left.mp dSH hS (mem_of_mem_erase hH))
                    (Finset.disjoint_left.mpr fun z h1 h2 => by
                      rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_union.mp (hPsub h2) with hX | hB
                      · exact Finset.disjoint_right.mp dXH hmHH (mem_of_mem_erase hX)
                      · exact Finset.disjoint_left.mp dHB hmHH hB
                      · exact Finset.disjoint_left.mp dSX hS (mem_of_mem_erase hX)
                      · exact Finset.disjoint_left.mp dSB hS hB)
                    (Finset.disjoint_left.mpr fun z h1 h2 => by
                      rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_union.mp (mem_sdiff.mp h2).1 with hX | hB
                      · exact Finset.disjoint_right.mp dXH hmHH (mem_of_mem_erase hX)
                      · exact Finset.disjoint_left.mp dHB hmHH hB
                      · exact Finset.disjoint_left.mp dSX hS (mem_of_mem_erase hX)
                      · exact Finset.disjoint_left.mp dSB hS hB)
                    (Finset.disjoint_left.mpr fun z h1 h2 => by
                      rcases mem_insert.mp h1 with rfl | hH <;> rcases mem_union.mp (hPsub h2) with hX | hB
                      · exact (mem_erase.mp hX).1 rfl
                      · exact Finset.disjoint_left.mp dXB hmX hB
                      · exact Finset.disjoint_right.mp dXH (mem_of_mem_erase hH) (mem_of_mem_erase hX)
                      · exact Finset.disjoint_left.mp dHB (mem_of_mem_erase hH) hB)
                    (Finset.disjoint_left.mpr fun z h1 h2 => by
                      rcases mem_insert.mp h1 with rfl | hH <;> rcases mem_union.mp (mem_sdiff.mp h2).1 with hX | hB
                      · exact (mem_erase.mp hX).1 rfl
                      · exact Finset.disjoint_left.mp dXB hmX hB
                      · exact Finset.disjoint_right.mp dXH (mem_of_mem_erase hH) (mem_of_mem_erase hX)
                      · exact Finset.disjoint_left.mp dHB (mem_of_mem_erase hH) hB)
                    disjoint_sdiff_self_right
                    (fun a ha b hb hab => by
                      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                      · exact G.loopless.irrefl _ hab
                      · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hmHS; omega
                      · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hmHS; omega
                      · exact iS a ha' b hb' hab)
                    (fun a ha b hb hab => by
                      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                      · exact G.loopless.irrefl _ hab
                      · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hb', hab⟩⟩; unfold degIn at hmH0; omega
                      · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ha', hab.symm⟩⟩; unfold degIn at hmH0; omega
                      · exact iH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
                    hPi hQi (by rw [card_insert_of_notMem hmHNS]; omega)
                    (by rw [card_insert_of_notMem hmNH, card_erase_of_mem hmHH, cH]; omega) hPc hQc
                  · rw [← hU]; ext z; simp only [Q, mem_union, mem_insert, mem_erase, mem_sdiff]
                    constructor
                    · rintro (((hA | hH') | hP) | ⟨hX | hB, _⟩)
                      · rcases hA with rfl | hS
                        · exact Or.inl (Or.inr hmHH)
                        · exact Or.inl (Or.inl (Or.inl hS))
                      · rcases hH' with rfl | ⟨_, hH⟩
                        · exact Or.inl (Or.inl (Or.inr hmX))
                        · exact Or.inl (Or.inr hH)
                      · rcases mem_union.mp (hPsub hP) with hX | hB
                        · exact Or.inl (Or.inl (Or.inr (mem_of_mem_erase hX)))
                        · exact Or.inr hB
                      · exact Or.inl (Or.inl (Or.inr hX.2))
                      · exact Or.inr hB
                    · rintro (((hS | hX) | hH) | hB)
                      · exact Or.inl (Or.inl (Or.inl (Or.inr hS)))
                      · by_cases hzm : z = m'; · subst z; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
                        · by_cases hP : z ∈ P'; exact Or.inl (Or.inr hP); exact Or.inr ⟨Or.inl ⟨hzm, hX⟩, hP⟩
                      · by_cases hzm : z = mH; · subst z; exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
                        · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hzm, hH⟩)))
                      · by_cases hP : z ∈ P'; exact Or.inl (Or.inr hP); exact Or.inr ⟨Or.inr hB, hP⟩
          · rw [ite_eq_right hmc] at hm'; cases hm'

/-- Computable 3-case immovable degree-5 center elimination. -/
def elimDeg5Center4_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S X H B : Finset (Fin N)) (c : Fin N) : Fin N → Fin 4 :=
  match CompUtil.findFin (fun w => w ∈ H ∧ G.Adj c w) with
  | none => fun _ => 0
  | some ⟨w, _⟩ =>
    if degIn G S w = 0 then
      match CompUtil.findFin (fun y => y ∈ nbrsIn G B c) with
      | some ⟨y, _⟩ => equalFourPartsFn (insert w S) (insert y (X.erase c)) (insert c (H.erase w)) (B.erase y)
      | none => fun _ => 0
    else
      match CompUtil.findFin (fun m => m ∈ X ∧ degIn G S m = 0) with
      | none => fun _ => 0
      | some ⟨mX, _⟩ =>
        if degIn G X w = 1 then
          match CompUtil.findFin (fun y => y ∈ nbrsIn G B c ∧ ¬ G.Adj w y) with
          | some ⟨y, _⟩ =>
              equalFourPartsFn (insert mX S) (insert w (insert y ((X.erase c).erase mX)))
                (insert c (H.erase w)) (B.erase y)
          | none => fun _ => 0
        else
          match CompUtil.findFin (fun y => y ∈ nbrsIn G B c) with
          | none => fun _ => 0
          | some ⟨y1, _⟩ =>
            match CompUtil.findFin (fun y => y ∈ (nbrsIn G B c).erase y1) with
            | none => fun _ => 0
            | some ⟨y2, _⟩ =>
                equalFourPartsFn (insert mX S) (insert y1 (insert y2 ((X.erase c).erase mX)))
                  (insert c (H.erase w)) (insert w ((B.erase y1).erase y2))

/-- **Three-case immovable degree-5 center elimination (`_refs/main.tex` lines 3198–3211)**:
If an immovable `c ∈ X` (`deg_S c ≥ 1, deg_H c ≥ 1`) has `3 ≤ deg_B c`, `elimDeg5Center4_fn`
produces an **Equal 4-coloring**! -/
private lemma elimDeg5Center4_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} {s : ℕ} {c : Fin N}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hBase : ThreeAccBase4 G V s S X H B)
    (hBhit : ∀ y ∈ B, 1 ≤ degIn G S y ∧ 1 ≤ degIn G X y ∧ 1 ≤ degIn G H y)
    (hcX : c ∈ X) (hcS : 1 ≤ degIn G S c) (hcH : 1 ≤ degIn G H c) (hcB : 3 ≤ degIn G B c) :
    IsEqualOn G V 4 (elimDeg5Center4_fn G S X H B c) := by
  have ⟨hU, dSX, dSH, dSB, dXH, dXB, dHB, cS, cX, cH, cB, iS, iX, iH, iB, ⟨mX0, hmXX0, hmXS0⟩, _⟩ := hBase
  have hSV : S ⊆ V := hU ▸ Subset.trans subset_union_left (Subset.trans subset_union_left subset_union_left)
  have hXV : X ⊆ V := hU ▸ Subset.trans subset_union_right (Subset.trans subset_union_left subset_union_left)
  have hHV : H ⊆ V := hU ▸ Subset.trans subset_union_right subset_union_left
  have hBV : B ⊆ V := hU ▸ subset_union_right
  have hcSp := threeAccBase4_degSplit G hBase c
  have hc5le := hDeg5 c (hXV hcX)
  have hcX0 : degIn G X c = 0 := by
    rw [degIn, card_eq_zero]; ext z; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
    exact fun hz => iX c hcX z hz
  have hcV5 : degIn G V c = 5 := by omega
  have hcH1 : degIn G H c = 1 := by omega
  have hcB3 : degIn G B c = 3 := by omega
  obtain ⟨w0, hw0Eq⟩ := card_eq_one.mp hcH1
  have ⟨hw0H, hcw0⟩ := (mem_nbrsIn G).mp (hw0Eq ▸ mem_singleton_self w0)
  unfold elimDeg5Center4_fn
  cases hfW : CompUtil.findFin (fun w => w ∈ H ∧ G.Adj c w) with
  | none => exact ((CompUtil.findFin_eq_none_iff _).mp hfW w0 ⟨hw0H, hcw0⟩).elim
  | some ww =>
    rcases ww with ⟨w, hwH, hcw⟩
    dsimp only
    have hwEq : nbrsIn G H c = {w} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hwH, hcw⟩))
        (by rw [card_singleton]; unfold degIn at hcH1; omega)).symm
    have hwDeg3 : degIn G V w ≤ 3 := by have := hOre c (hXV hcX) w (hHV hwH) hcw; omega
    have hcNoOtherH : ∀ z ∈ H.erase w, ¬ G.Adj c z := fun z hz hcz =>
      (mem_erase.mp hz).1 (mem_singleton.mp (hwEq ▸ (mem_nbrsIn G).mpr ⟨(mem_erase.mp hz).2, hcz⟩))
    have hPayerSolo : ∀ y ∈ nbrsIn G B c, degIn G V y = 3 ∧ degIn G X y = 1 ∧ ∀ z ∈ X.erase c, ¬ G.Adj y z := fun y hy => by
      obtain ⟨hyB, hcy⟩ := (mem_nbrsIn G).mp hy
      have hy3 : degIn G V y ≤ 3 := by have := hOre c (hXV hcX) y (hBV hyB) hcy; omega
      have hySp := threeAccBase4_degSplit G hBase y
      have hh := hBhit y hyB
      have hyX1 : degIn G X y = 1 := by omega
      refine ⟨by omega, hyX1, fun z hz hyz => ?_⟩
      exact (mem_erase.mp hz).1 (card_le_one.mp (by unfold degIn at hyX1; omega)
        z ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, hyz⟩) c ((mem_nbrsIn G).mpr ⟨hcX, hcy.symm⟩))
    -- **Case 1**: `w` misses `S`
    by_cases hwS0 : degIn G S w = 0
    · simp only [hwS0, ↓reduceIte]
      cases hfY : CompUtil.findFin (fun y => y ∈ nbrsIn G B c) with
      | none =>
        obtain ⟨y0, hy0⟩ := card_pos.mp (by unfold degIn at hcB3; omega : 0 < (nbrsIn G B c).card)
        exact ((CompUtil.findFin_eq_none_iff _).mp hfY y0 hy0).elim
      | some wy =>
        rcases wy with ⟨y, hyN⟩
        dsimp only
        obtain ⟨hyB, hcy⟩ := (mem_nbrsIn G).mp hyN
        have hySolo := (hPayerSolo y hyN).2.2
        have hwNS : w ∉ S := Finset.disjoint_right.mp dSH hwH
        have hcNH : c ∉ H.erase w := fun h => Finset.disjoint_left.mp dXH hcX (mem_of_mem_erase h)
        have hyNX : y ∉ X.erase c := fun h => Finset.disjoint_left.mp dXB (mem_of_mem_erase h) hyB
        refine equalFourPartsFn_spec G (s := s) (A0 := insert w S) (A1 := insert y (X.erase c)) (A2 := insert c (H.erase w)) (A3 := B.erase y) ?_
          (Finset.disjoint_left.mpr fun z h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hX
            · exact Finset.disjoint_left.mp dHB hwH hyB
            · exact Finset.disjoint_right.mp dXH hwH (mem_of_mem_erase hX)
            · exact Finset.disjoint_left.mp dSB hS hyB
            · exact Finset.disjoint_left.mp dSX hS (mem_of_mem_erase hX))
          (Finset.disjoint_left.mpr fun z h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hH
            · exact Finset.disjoint_right.mp dXH hwH hcX
            · exact (mem_erase.mp hH).1 rfl
            · exact Finset.disjoint_left.mp dSX hS hcX
            · exact Finset.disjoint_left.mp dSH hS (mem_of_mem_erase hH))
          (Finset.disjoint_left.mpr fun z h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hS
            · exact Finset.disjoint_left.mp dHB hwH (mem_of_mem_erase h2)
            · exact Finset.disjoint_left.mp dSB hS (mem_of_mem_erase h2))
          (Finset.disjoint_left.mpr fun z h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hX <;> rcases mem_insert.mp h2 with rfl | hH
            · exact Finset.disjoint_right.mp dXB hyB hcX
            · exact Finset.disjoint_right.mp dHB hyB (mem_of_mem_erase hH)
            · exact (mem_erase.mp hX).1 rfl
            · exact Finset.disjoint_left.mp dXH (mem_of_mem_erase hX) (mem_of_mem_erase hH))
          (Finset.disjoint_left.mpr fun z h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hX
            · exact (mem_erase.mp h2).1 rfl
            · exact Finset.disjoint_left.mp dXB (mem_of_mem_erase hX) (mem_of_mem_erase h2))
          (Finset.disjoint_left.mpr fun z h1 h2 => by
            rcases mem_insert.mp h1 with rfl | hH
            · exact Finset.disjoint_left.mp dXB hcX (mem_of_mem_erase h2)
            · exact Finset.disjoint_left.mp dHB (mem_of_mem_erase hH) (mem_of_mem_erase h2))
          (fun a ha b hb hab => by
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact G.loopless.irrefl _ hab
            · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hwS0; omega
            · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hwS0; omega
            · exact iS a ha' b hb' hab)
          (fun a ha b hb hab => by
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact G.loopless.irrefl _ hab
            · exact hySolo b hb' hab
            · exact hySolo a ha' hab.symm
            · exact iX a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
          (fun a ha b hb hab => by
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact G.loopless.irrefl _ hab
            · exact hcNoOtherH b hb' hab
            · exact hcNoOtherH a ha' hab.symm
            · exact iH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
          (fun a ha b hb => iB a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
          (by rw [card_insert_of_notMem hwNS]; omega)
          (by rw [card_insert_of_notMem hyNX, card_erase_of_mem hcX, cX]; omega)
          (by rw [card_insert_of_notMem hcNH, card_erase_of_mem hwH, cH]; omega)
          (by rw [card_erase_of_mem hyB, cB]; omega)
        · rw [← hU]; ext z; simp only [mem_union, mem_insert, mem_erase]
          by_cases hzw : z = w; · subst z; simp [hwH]
          · by_cases hzc : z = c; · subst z; simp [hcX]
            · by_cases hzy : z = y; · subst z; simp [hyB]
              · simp [hzw, hzc, hzy]
    · simp only [hwS0, ↓reduceIte]
      cases hfMX : CompUtil.findFin (fun m => m ∈ X ∧ degIn G S m = 0) with
      | none => exact ((CompUtil.findFin_eq_none_iff _).mp hfMX mX0 ⟨hmXX0, hmXS0⟩).elim
      | some wm =>
        rcases wm with ⟨mX, hmXX, hmXS⟩
        dsimp only
        have hmXneC : mX ≠ c := fun e => by rw [e] at hmXS; omega
        have hwSp := threeAccBase4_degSplit G hBase w
        have hwX1ge : 1 ≤ degIn G X w := card_pos.mpr ⟨c, (mem_nbrsIn G).mpr ⟨hcX, hcw.symm⟩⟩
        -- **Case 2**: `degIn G X w = 1`
        by_cases hwX1 : degIn G X w = 1
        · simp only [hwX1, ↓reduceIte]
          have hwB1 : degIn G B w ≤ 1 := by omega
          cases hfY2 : CompUtil.findFin (fun y => y ∈ nbrsIn G B c ∧ ¬ G.Adj w y) with
          | none =>
            exfalso
            have hAll : ∀ y ∈ nbrsIn G B c, G.Adj w y := fun y hy => by
              by_contra hna; exact (CompUtil.findFin_eq_none_iff _).mp hfY2 y ⟨hy, hna⟩
            have hsub : nbrsIn G B c ⊆ nbrsIn G B w := fun z hz => (mem_nbrsIn G).mpr ⟨((mem_nbrsIn G).mp hz).1, hAll z hz⟩
            have := card_le_card hsub; unfold degIn at hcB3 hwB1; omega
          | some wy =>
            rcases wy with ⟨y, hyN, hwyNA⟩
            dsimp only
            obtain ⟨hyB, hcy⟩ := (mem_nbrsIn G).mp hyN
            have hySolo := (hPayerSolo y hyN).2.2
            have hwNoOtherX : ∀ z ∈ X.erase c, ¬ G.Adj w z := fun z hz hwz =>
              (mem_erase.mp hz).1 (card_le_one.mp (by unfold degIn at hwX1; omega)
                z ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, hwz⟩) c ((mem_nbrsIn G).mpr ⟨hcX, hcw.symm⟩))
            have hmXNS : mX ∉ S := Finset.disjoint_right.mp dSX hmXX
            have hcNH : c ∉ H.erase w := fun h => Finset.disjoint_left.mp dXH hcX (mem_of_mem_erase h)
            have hyw : y ≠ w := fun e => Finset.disjoint_left.mp dHB hwH (e ▸ hyB)
            have hyNX : y ∉ (X.erase c).erase mX := fun h => Finset.disjoint_left.mp dXB (mem_of_mem_erase (mem_of_mem_erase h)) hyB
            have hwNX : w ∉ insert y ((X.erase c).erase mX) := by
              simp only [mem_insert]
              rintro (rfl | h); exact hyw rfl; exact Finset.disjoint_right.mp dXH hwH (mem_of_mem_erase (mem_of_mem_erase h))
            refine equalFourPartsFn_spec G (s := s) (A0 := insert mX S) (A1 := insert w (insert y ((X.erase c).erase mX)))
              (A2 := insert c (H.erase w)) (A3 := B.erase y) ?_
              (Finset.disjoint_left.mpr fun z h1 h2 => by
                simp only [mem_insert] at h1 h2
                rcases h1 with rfl | hS <;> rcases h2 with rfl | (rfl | hX)
                · exact Finset.disjoint_left.mp dXH hmXX hwH
                · exact Finset.disjoint_left.mp dXB hmXX hyB
                · exact (mem_erase.mp hX).1 rfl
                · exact Finset.disjoint_left.mp dSH hS hwH
                · exact Finset.disjoint_left.mp dSB hS hyB
                · exact Finset.disjoint_left.mp dSX hS (mem_of_mem_erase (mem_of_mem_erase hX)))
              (Finset.disjoint_left.mpr fun z h1 h2 => by
                rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hH
                · exact hmXneC rfl
                · exact Finset.disjoint_left.mp dXH hmXX (mem_of_mem_erase hH)
                · exact Finset.disjoint_left.mp dSX hS hcX
                · exact Finset.disjoint_left.mp dSH hS (mem_of_mem_erase hH))
              (Finset.disjoint_left.mpr fun z h1 h2 => by
                rcases mem_insert.mp h1 with rfl | hS
                · exact Finset.disjoint_left.mp dXB hmXX (mem_of_mem_erase h2)
                · exact Finset.disjoint_left.mp dSB hS (mem_of_mem_erase h2))
              (Finset.disjoint_left.mpr fun z h1 h2 => by
                simp only [mem_insert] at h1 h2
                rcases h1 with rfl | (rfl | hX) <;> rcases h2 with rfl | hH
                · exact Finset.disjoint_right.mp dXH hwH hcX
                · exact (mem_erase.mp hH).1 rfl
                · exact Finset.disjoint_right.mp dXB hyB hcX
                · exact Finset.disjoint_right.mp dHB hyB (mem_of_mem_erase hH)
                · exact (mem_erase.mp (mem_of_mem_erase hX)).1 rfl
                · exact Finset.disjoint_left.mp dXH (mem_of_mem_erase (mem_of_mem_erase hX)) (mem_of_mem_erase hH))
              (Finset.disjoint_left.mpr fun z h1 h2 => by
                simp only [mem_insert] at h1
                rcases h1 with rfl | (rfl | hX)
                · exact Finset.disjoint_left.mp dHB hwH (mem_of_mem_erase h2)
                · exact (mem_erase.mp h2).1 rfl
                · exact Finset.disjoint_left.mp dXB (mem_of_mem_erase (mem_of_mem_erase hX)) (mem_of_mem_erase h2))
              (Finset.disjoint_left.mpr fun z h1 h2 => by
                rcases mem_insert.mp h1 with rfl | hH
                · exact Finset.disjoint_left.mp dXB hcX (mem_of_mem_erase h2)
                · exact Finset.disjoint_left.mp dHB (mem_of_mem_erase hH) (mem_of_mem_erase h2))
              (fun a ha b hb hab => by
                rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                · exact G.loopless.irrefl _ hab
                · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hmXS; omega
                · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hmXS; omega
                · exact iS a ha' b hb' hab)
              (fun a ha b hb hab => by
                rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb1
                · exact G.loopless.irrefl _ hab
                · rcases mem_insert.mp hb1 with rfl | hb2; exact hwyNA hab; exact hwNoOtherX b (mem_of_mem_erase hb2) hab
                · rcases mem_insert.mp ha1 with rfl | ha2; exact hwyNA hab.symm; exact hwNoOtherX a (mem_of_mem_erase ha2) hab.symm
                · rcases mem_insert.mp ha1 with rfl | ha2 <;> rcases mem_insert.mp hb1 with rfl | hb2
                  · exact G.loopless.irrefl _ hab
                  · exact hySolo b (mem_of_mem_erase hb2) hab
                  · exact hySolo a (mem_of_mem_erase ha2) hab.symm
                  · exact iX a (mem_of_mem_erase (mem_of_mem_erase ha2)) b (mem_of_mem_erase (mem_of_mem_erase hb2)) hab)
              (fun a ha b hb hab => by
                rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                · exact G.loopless.irrefl _ hab
                · exact hcNoOtherH b hb' hab
                · exact hcNoOtherH a ha' hab.symm
                · exact iH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
              (fun a ha b hb => iB a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
              (by rw [card_insert_of_notMem hmXNS]; omega)
              (by have hXge2 : 2 ≤ X.card := one_lt_card.mpr ⟨mX, hmXX, c, hcX, hmXneC⟩
                  rw [card_insert_of_notMem hwNX, card_insert_of_notMem hyNX, card_erase_of_mem (mem_erase.mpr ⟨hmXneC, hmXX⟩), card_erase_of_mem hcX]; omega)
              (by rw [card_insert_of_notMem hcNH, card_erase_of_mem hwH, cH]; omega)
              (by rw [card_erase_of_mem hyB, cB]; omega)
            · rw [← hU]; ext z; simp only [mem_union, mem_insert, mem_erase]
              by_cases hzm : z = mX; · subst z; simp [hmXX]
              · by_cases hzw : z = w; · subst z; simp [hwH]
                · by_cases hzc : z = c; · subst z; simp [hcX]
                  · by_cases hzy : z = y; · subst z; simp [hyB]
                    · simp [hzm, hzw, hzc, hzy]
        · -- **Case 3**: `degIn G X w ≥ 2` → `degIn G B w = 0`!
          simp only [hwX1, ↓reduceIte]
          have hwB0 : degIn G B w = 0 := by omega
          cases hfY1 : CompUtil.findFin (fun y => y ∈ nbrsIn G B c) with
          | none =>
            obtain ⟨y0, hy0⟩ := card_pos.mp (by unfold degIn at hcB3; omega : 0 < (nbrsIn G B c).card)
            exact ((CompUtil.findFin_eq_none_iff _).mp hfY1 y0 hy0).elim
          | some wy1 =>
            rcases wy1 with ⟨y1, hy1N⟩
            dsimp only
            cases hfY2 : CompUtil.findFin (fun y => y ∈ (nbrsIn G B c).erase y1) with
            | none =>
              obtain ⟨y0, hy0⟩ := card_pos.mp (by rw [card_erase_of_mem hy1N]; unfold degIn at hcB3; omega : 0 < ((nbrsIn G B c).erase y1).card)
              exact ((CompUtil.findFin_eq_none_iff _).mp hfY2 y0 hy0).elim
            | some wy2 =>
              rcases wy2 with ⟨y2, hy2N⟩
              dsimp only
              have hy12 : y1 ≠ y2 := (mem_erase.mp hy2N).1.symm
              have hy2N' := mem_of_mem_erase hy2N
              have hy1B := ((mem_nbrsIn G).mp hy1N).1
              have hy2B := ((mem_nbrsIn G).mp hy2N').1
              have hy1Solo := (hPayerSolo y1 hy1N).2.2
              have hy2Solo := (hPayerSolo y2 hy2N').2.2
              have hmXNS : mX ∉ S := Finset.disjoint_right.mp dSX hmXX
              have hcNH : c ∉ H.erase w := fun h => Finset.disjoint_left.mp dXH hcX (mem_of_mem_erase h)
              have hwNB : w ∉ (B.erase y1).erase y2 := fun h => Finset.disjoint_left.mp dHB hwH (mem_of_mem_erase (mem_of_mem_erase h))
              have hy2NX : y2 ∉ (X.erase c).erase mX := fun h => Finset.disjoint_left.mp dXB (mem_of_mem_erase (mem_of_mem_erase h)) hy2B
              have hy1NX : y1 ∉ insert y2 ((X.erase c).erase mX) := by
                simp only [mem_insert]
                rintro (rfl | h); exact hy12 rfl; exact Finset.disjoint_left.mp dXB (mem_of_mem_erase (mem_of_mem_erase h)) hy1B
              refine equalFourPartsFn_spec G (s := s) (A0 := insert mX S) (A1 := insert y1 (insert y2 ((X.erase c).erase mX)))
                (A2 := insert c (H.erase w)) (A3 := insert w ((B.erase y1).erase y2)) ?_
                (Finset.disjoint_left.mpr fun z h1 h2 => by
                  simp only [mem_insert] at h1 h2
                  rcases h1 with rfl | hS <;> rcases h2 with rfl | (rfl | hX)
                  · exact Finset.disjoint_left.mp dXB hmXX hy1B
                  · exact Finset.disjoint_left.mp dXB hmXX hy2B
                  · exact (mem_erase.mp hX).1 rfl
                  · exact Finset.disjoint_left.mp dSB hS hy1B
                  · exact Finset.disjoint_left.mp dSB hS hy2B
                  · exact Finset.disjoint_left.mp dSX hS (mem_of_mem_erase (mem_of_mem_erase hX)))
                (Finset.disjoint_left.mpr fun z h1 h2 => by
                  rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hH
                  · exact hmXneC rfl
                  · exact Finset.disjoint_left.mp dXH hmXX (mem_of_mem_erase hH)
                  · exact Finset.disjoint_left.mp dSX hS hcX
                  · exact Finset.disjoint_left.mp dSH hS (mem_of_mem_erase hH))
                (Finset.disjoint_left.mpr fun z h1 h2 => by
                  rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hB
                  · exact Finset.disjoint_left.mp dXH hmXX hwH
                  · exact Finset.disjoint_left.mp dXB hmXX (mem_of_mem_erase (mem_of_mem_erase hB))
                  · exact Finset.disjoint_left.mp dSH hS hwH
                  · exact Finset.disjoint_left.mp dSB hS (mem_of_mem_erase (mem_of_mem_erase hB)))
                (Finset.disjoint_left.mpr fun z h1 h2 => by
                  simp only [mem_insert] at h1 h2
                  rcases h1 with rfl | (rfl | hX) <;> rcases h2 with rfl | hH
                  · exact Finset.disjoint_right.mp dXB hy1B hcX
                  · exact Finset.disjoint_right.mp dHB hy1B (mem_of_mem_erase hH)
                  · exact Finset.disjoint_right.mp dXB hy2B hcX
                  · exact Finset.disjoint_right.mp dHB hy2B (mem_of_mem_erase hH)
                  · exact (mem_erase.mp (mem_of_mem_erase hX)).1 rfl
                  · exact Finset.disjoint_left.mp dXH (mem_of_mem_erase (mem_of_mem_erase hX)) (mem_of_mem_erase hH))
                (Finset.disjoint_left.mpr fun z h1 h2 => by
                  simp only [mem_insert] at h1 h2
                  rcases h1 with rfl | (rfl | hX) <;> rcases h2 with rfl | hB
                  · exact Finset.disjoint_right.mp dHB hy1B hwH
                  · exact (mem_erase.mp (mem_of_mem_erase hB)).1 rfl
                  · exact Finset.disjoint_right.mp dHB hy2B hwH
                  · exact (mem_erase.mp hB).1 rfl
                  · exact Finset.disjoint_left.mp dXH (mem_of_mem_erase (mem_of_mem_erase hX)) hwH
                  · exact Finset.disjoint_left.mp dXB (mem_of_mem_erase (mem_of_mem_erase hX)) (mem_of_mem_erase (mem_of_mem_erase hB)))
                (Finset.disjoint_left.mpr fun z h1 h2 => by
                  rcases mem_insert.mp h1 with rfl | hH <;> rcases mem_insert.mp h2 with rfl | hB
                  · exact Finset.disjoint_left.mp dXH hcX hwH
                  · exact Finset.disjoint_left.mp dXB hcX (mem_of_mem_erase (mem_of_mem_erase hB))
                  · exact (mem_erase.mp hH).1 rfl
                  · exact Finset.disjoint_left.mp dHB (mem_of_mem_erase hH) (mem_of_mem_erase (mem_of_mem_erase hB)))
                (fun a ha b hb hab => by
                  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                  · exact G.loopless.irrefl _ hab
                  · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hmXS; omega
                  · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hmXS; omega
                  · exact iS a ha' b hb' hab)
                (fun a ha b hb hab => by
                  rcases mem_insert.mp ha with hay1 | ha1 <;> rcases mem_insert.mp hb with hby1 | hb1
                  · rw [hay1, hby1] at hab; exact G.loopless.irrefl _ hab
                  · rw [hay1] at hab
                    rcases mem_insert.mp hb1 with hby2 | hb2
                    · rw [hby2] at hab; exact iB y1 hy1B y2 hy2B hab
                    · exact hy1Solo b (mem_of_mem_erase hb2) hab
                  · rw [hby1] at hab
                    rcases mem_insert.mp ha1 with hay2 | ha2
                    · rw [hay2] at hab; exact iB y2 hy2B y1 hy1B hab
                    · exact hy1Solo a (mem_of_mem_erase ha2) hab.symm
                  · rcases mem_insert.mp ha1 with hay2 | ha2 <;> rcases mem_insert.mp hb1 with hby2 | hb2
                    · rw [hay2, hby2] at hab; exact G.loopless.irrefl _ hab
                    · rw [hay2] at hab; exact hy2Solo b (mem_of_mem_erase hb2) hab
                    · rw [hby2] at hab; exact hy2Solo a (mem_of_mem_erase ha2) hab.symm
                    · exact iX a (mem_of_mem_erase (mem_of_mem_erase ha2)) b (mem_of_mem_erase (mem_of_mem_erase hb2)) hab)
                (fun a ha b hb hab => by
                  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                  · exact G.loopless.irrefl _ hab
                  · exact hcNoOtherH b hb' hab
                  · exact hcNoOtherH a ha' hab.symm
                  · exact iH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
                (fun a ha b hb hab => by
                  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                  · exact G.loopless.irrefl _ hab
                  · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase (mem_of_mem_erase hb'), hab⟩⟩; unfold degIn at hwB0; omega
                  · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase (mem_of_mem_erase ha'), hab.symm⟩⟩; unfold degIn at hwB0; omega
                  · exact iB a (mem_of_mem_erase (mem_of_mem_erase ha')) b (mem_of_mem_erase (mem_of_mem_erase hb')) hab)
                (by rw [card_insert_of_notMem hmXNS]; omega)
                (by have hXge2 : 2 ≤ X.card := one_lt_card.mpr ⟨mX, hmXX, c, hcX, hmXneC⟩
                    rw [card_insert_of_notMem hy1NX, card_insert_of_notMem hy2NX, card_erase_of_mem (mem_erase.mpr ⟨hmXneC, hmXX⟩), card_erase_of_mem hcX]; omega)
                (by rw [card_insert_of_notMem hcNH, card_erase_of_mem hwH, cH]; omega)
                (by have hBge2 : 2 ≤ B.card := one_lt_card.mpr ⟨y1, hy1B, y2, hy2B, hy12⟩
                    rw [card_insert_of_notMem hwNB, card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2B⟩), card_erase_of_mem hy1B]; omega)
              · rw [← hU]; ext z; simp only [mem_union, mem_insert, mem_erase]
                by_cases hzm : z = mX; · subst z; simp [hmXX]
                · by_cases hzw : z = w; · subst z; simp [hwH]
                  · by_cases hzc : z = c; · subst z; simp [hcX]
                    · by_cases hz1 : z = y1; · subst z; simp [hy1B]
                      · by_cases hz2 : z = y2; · subst z; simp [hy2B]
                        · simp [hzm, hzw, hzc, hz1, hz2]

/-- Clean preprocessed 3-accessible state at four colors (`Θ ≤ 8, Δ ≤ 5`):
both `(X, B)` and `(H, B)` satisfy `lem_largepath` directly! -/
def CleanThreeAcc4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (S X H B : Finset (Fin N)) : Prop :=
  ThreeAccBase4 G V s S X H B ∧
  (∀ y ∈ B, 1 ≤ degIn G S y ∧ 1 ≤ degIn G X y ∧ degIn G X y ≤ 2 ∧ 1 ≤ degIn G H y ∧ degIn G H y ≤ 2) ∧
  (∀ y ∈ B, degIn G V y = 5 → degIn G X y = 2 ∧ degIn G H y = 2 ∧ degIn G S y = 1) ∧
  (∀ x ∈ X, 1 ≤ degIn G S x → 1 ≤ degIn G H x → degIn G B x ≤ 2) ∧
  (∀ h ∈ H, 1 ≤ degIn G S h → 1 ≤ degIn G X h → degIn G B h ≤ 2) ∧
  (∀ m ∈ X, (degIn G S m = 0 ∨ degIn G H m = 0) →
    ¬ ∃ P : Finset (Fin N), P ⊆ X.erase m ∪ B ∧ P.card = s ∧ IsIndep G P ∧ IsIndep G ((X.erase m ∪ B) \ P)) ∧
  (∀ m ∈ H, (degIn G S m = 0 ∨ degIn G X m = 0) →
    ¬ ∃ P : Finset (Fin N), P ⊆ H.erase m ∪ B ∧ P.card = s ∧ IsIndep G P ∧ IsIndep G ((H.erase m ∪ B) \ P))

lemma cleanThreeAcc4_swap (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} {s : ℕ}
    (h : CleanThreeAcc4 G V s S X H B) : CleanThreeAcc4 G V s S H X B := by
  obtain ⟨hB, hBy, hBL, hXi, hHi, hNBX, hNBH⟩ := h
  exact ⟨threeAccBase4_swap G hB,
    fun y hy => ⟨(hBy y hy).1, (hBy y hy).2.2.2.1, (hBy y hy).2.2.2.2, (hBy y hy).2.1, (hBy y hy).2.2.1⟩,
    fun y hy h5 => ⟨(hBL y hy h5).2.1, (hBL y hy h5).1, (hBL y hy h5).2.2⟩,
    hHi, hXi, hNBH, hNBX⟩

/-- Computable preprocessing loop eliminating deg-5 centers and switching deg-1 large payers. -/
def preprocessThreeAcc4_loop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) (s : ℕ) :
    ℕ → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) →
    Sum (Fin N → Fin 4) (Finset (Fin N) × Finset (Fin N) × Finset (Fin N))
  | k, X, H, B =>
    match tryDirectExports4_fn G S X H B s with
    | some g => Sum.inl g
    | none =>
    match tryDirectExports4_fn G S H X B s with
    | some g => Sum.inl g
    | none =>
    match CompUtil.findFin (fun c => c ∈ X ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G H c ∧ 3 ≤ degIn G B c) with
    | some ⟨c, _⟩ => Sum.inl (elimDeg5Center4_fn G S X H B c)
    | none =>
    match CompUtil.findFin (fun c => c ∈ H ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G X c ∧ 3 ≤ degIn G B c) with
    | some ⟨c, _⟩ => Sum.inl (elimDeg5Center4_fn G S H X B c)
    | none =>
    match k with
    | 0 => Sum.inr (X, H, B)
    | k' + 1 =>
      match CompUtil.findFin (fun y => y ∈ B ∧ degIn G V y = 5 ∧ degIn G X y = 1) with
      | some ⟨y, _⟩ =>
          match CompUtil.findFin (fun x => x ∈ nbrsIn G X y) with
          | some ⟨x, _⟩ => preprocessThreeAcc4_loop G V S s k' (insert y (X.erase x)) H (insert x (B.erase y))
          | none => Sum.inr (X, H, B)
      | none =>
      match CompUtil.findFin (fun y => y ∈ B ∧ degIn G V y = 5 ∧ degIn G H y = 1) with
      | some ⟨y, _⟩ =>
          match CompUtil.findFin (fun x => x ∈ nbrsIn G H y) with
          | some ⟨x, _⟩ => preprocessThreeAcc4_loop G V S s k' (insert y (H.erase x)) X (insert x (B.erase y))
          | none => Sum.inr (X, H, B)
      | none => Sum.inr (X, H, B)

def preprocessThreeAcc4_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X0 H0 B0 : Finset (Fin N)) (s : ℕ) :
    Sum (Fin N → Fin 4) (Finset (Fin N) × Finset (Fin N) × Finset (Fin N)) :=
  preprocessThreeAcc4_loop G V S s (B0.filter (fun y => degIn G V y = 5)).card X0 H0 B0

/-- **Preprocessing loop (`_refs/main.tex` lines 3197–3224)**:
Eliminates immovable deg-5 centers and switches any large payer with `deg_X = 1` or `deg_H = 1`
(strictly decreasing `(B.filter (deg_V = 5)).card` at each switch!), returning either an **Equal
4-coloring** or a `CleanThreeAcc4` state! -/
private lemma preprocessThreeAcc4_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X0 H0 B0 : Finset (Fin N)} {s : ℕ}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hBase0 : ThreeAccBase4 G V s S X0 H0 B0) :
    match preprocessThreeAcc4_fn G V S X0 H0 B0 s with
    | Sum.inl g => IsEqualOn G V 4 g
    | Sum.inr (X, H, B) => CleanThreeAcc4 G V s S X H B := by
  suffices hInd : ∀ k : ℕ, ∀ X H B : Finset (Fin N),
      (B.filter (fun y => degIn G V y = 5)).card ≤ k →
      ThreeAccBase4 G V s S X H B →
      match preprocessThreeAcc4_loop G V S s k X H B with
      | Sum.inl g => IsEqualOn G V 4 g
      | Sum.inr (X', H', B') => CleanThreeAcc4 G V s S X' H' B' by
    exact hInd (B0.filter (fun y => degIn G V y = 5)).card X0 H0 B0 le_rfl hBase0
  intro k
  induction k with
  | zero =>
    intro X H B hk hBase
    have hNo5 : ∀ y ∈ B, degIn G V y ≤ 4 := fun y hy => by
      have h0 : B.filter (fun u => degIn G V u = 5) = ∅ := card_eq_zero.mp (by omega)
      have hne5 : degIn G V y ≠ 5 := fun h5 => notMem_empty y (h0 ▸ mem_filter.mpr ⟨hy, h5⟩)
      have hle5 := hDeg5 y (hBase.1 ▸ mem_union_right _ hy); omega
    unfold preprocessThreeAcc4_loop
    have ht1 := tryDirectExports4_fn_spec G hBase
    cases he1 : tryDirectExports4_fn G S X H B s with
    | some g => rw [he1] at ht1; exact ht1
    | none =>
      rw [he1] at ht1; obtain ⟨hBhit, hNBX⟩ := ht1
      dsimp only
      have ht2 := tryDirectExports4_fn_spec G (threeAccBase4_swap G hBase)
      cases he2 : tryDirectExports4_fn G S H X B s with
      | some g => rw [he2] at ht2; exact ht2
      | none =>
        rw [he2] at ht2; obtain ⟨_, hNBH⟩ := ht2
        dsimp only
        cases hfX : CompUtil.findFin (fun c => c ∈ X ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G H c ∧ 3 ≤ degIn G B c) with
        | some wc =>
          rcases wc with ⟨c, hcX, h1, h2, h3⟩
          exact elimDeg5Center4_fn_spec G hOre hDeg5 hBase hBhit hcX h1 h2 h3
        | none =>
          dsimp only
          cases hfH : CompUtil.findFin (fun c => c ∈ H ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G X c ∧ 3 ≤ degIn G B c) with
          | some wc =>
            rcases wc with ⟨c, hcH, h1, h2, h3⟩
            exact elimDeg5Center4_fn_spec G hOre hDeg5 (threeAccBase4_swap G hBase)
              (fun y hy => ⟨(hBhit y hy).1, (hBhit y hy).2.2, (hBhit y hy).2.1⟩) hcH h1 h2 h3
          | none =>
            dsimp only
            refine ⟨hBase, fun y hy => ?_, fun y hy h5 => by have := hNo5 y hy; omega,
              fun x hx h1 h2 => by
                by_contra hlt; exact (CompUtil.findFin_eq_none_iff _).mp hfX x ⟨hx, h1, h2, by omega⟩,
              fun h hh h1 h2 => by
                by_contra hlt; exact (CompUtil.findFin_eq_none_iff _).mp hfH h ⟨hh, h1, h2, by omega⟩,
              hNBX, hNBH⟩
            have hsp := threeAccBase4_degSplit G hBase y
            have h4 := hNo5 y hy; have hh := hBhit y hy
            exact ⟨hh.1, hh.2.1, by omega, hh.2.2, by omega⟩
  | succ k ih =>
    intro X H B hk hBase
    unfold preprocessThreeAcc4_loop
    have ht1 := tryDirectExports4_fn_spec G hBase
    cases he1 : tryDirectExports4_fn G S X H B s with
    | some g => rw [he1] at ht1; exact ht1
    | none =>
      rw [he1] at ht1; obtain ⟨hBhit, hNBX⟩ := ht1
      dsimp only
      have ht2 := tryDirectExports4_fn_spec G (threeAccBase4_swap G hBase)
      cases he2 : tryDirectExports4_fn G S H X B s with
      | some g => rw [he2] at ht2; exact ht2
      | none =>
        rw [he2] at ht2; obtain ⟨_, hNBH⟩ := ht2
        dsimp only
        cases hfX : CompUtil.findFin (fun c => c ∈ X ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G H c ∧ 3 ≤ degIn G B c) with
        | some wc =>
          rcases wc with ⟨c, hcX, h1, h2, h3⟩
          exact elimDeg5Center4_fn_spec G hOre hDeg5 hBase hBhit hcX h1 h2 h3
        | none =>
          dsimp only
          cases hfH : CompUtil.findFin (fun c => c ∈ H ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G X c ∧ 3 ≤ degIn G B c) with
          | some wc =>
            rcases wc with ⟨c, hcH, h1, h2, h3⟩
            exact elimDeg5Center4_fn_spec G hOre hDeg5 (threeAccBase4_swap G hBase)
              (fun y hy => ⟨(hBhit y hy).1, (hBhit y hy).2.2, (hBhit y hy).2.1⟩) hcH h1 h2 h3
          | none =>
            dsimp only
            have hSwitchStep : ∀ (X1 H1 : Finset (Fin N)) (y x : Fin N),
                ThreeAccBase4 G V s S X1 H1 B →
                (∀ m ∈ X1, (degIn G S m = 0 ∨ degIn G H1 m = 0) →
                  ¬ ∃ P : Finset (Fin N), P ⊆ X1.erase m ∪ B ∧ P.card = s ∧ IsIndep G P ∧ IsIndep G ((X1.erase m ∪ B) \ P)) →
                y ∈ B → degIn G V y = 5 → degIn G X1 y = 1 → x ∈ nbrsIn G X1 y →
                ThreeAccBase4 G V s S (insert y (X1.erase x)) H1 (insert x (B.erase y)) ∧
                  ((insert x (B.erase y)).filter (fun u => degIn G V u = 5)).card ≤ k := by
              intro X1 H1 y x hB1 hNB1 hyB hy5 hyX1 hxN
              have ⟨hU1, dSX1, dSH1, dSB1, dXH1, dXB1, dHB1, cS1, cX1, cH1, cB1, iS1, iX1, iH1, iB1, ⟨mX1, hmX1, hmX1S⟩, mH1⟩ := hB1
              have ⟨hxX1, hyx⟩ := (mem_nbrsIn G).mp hxN
              have hxEq : nbrsIn G X1 y = {x} :=
                (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxN)
                  (by rw [card_singleton]; unfold degIn at hyX1; omega)).symm
              have hyNoOther : ∀ z ∈ X1.erase x, ¬ G.Adj y z := fun z hz hyz =>
                (mem_erase.mp hz).1 (mem_singleton.mp (hxEq ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, hyz⟩))
              have hX1V : X1 ⊆ V := hU1 ▸ Subset.trans subset_union_right (Subset.trans subset_union_left subset_union_left)
              have hBV : B ⊆ V := hU1 ▸ subset_union_right
              have hxDeg3 : degIn G V x ≤ 3 := by have := hOre y (hBV hyB) x (hX1V hxX1) hyx; omega
              by_cases hxMov : degIn G S x = 0 ∨ degIn G H1 x = 0
              · exfalso
                have hyNX : y ∉ X1.erase x := fun h => Finset.disjoint_left.mp dXB1 (mem_of_mem_erase h) hyB
                apply hNB1 x hxX1 hxMov
                refine ⟨insert y (X1.erase x), insert_subset (mem_union_right _ hyB) subset_union_left,
                  by rw [card_insert_of_notMem hyNX, card_erase_of_mem hxX1, cX1]; omega,
                  fun a ha b hb hab => by
                    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                    · exact G.loopless.irrefl _ hab
                    · exact hyNoOther b hb' hab
                    · exact hyNoOther a ha' hab.symm
                    · exact iX1 a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab, ?_⟩
                have hEq : (X1.erase x ∪ B) \ insert y (X1.erase x) = B.erase y := by
                  ext z; simp only [mem_sdiff, mem_union, mem_insert, mem_erase]
                  by_cases hzy : z = y; · subst z; simp
                  · by_cases hzX : z ∈ X1.erase x
                    · simp [hzy, mem_erase.mp hzX, Finset.disjoint_left.mp dXB1 (mem_of_mem_erase hzX)]
                    · simp only [mem_erase, not_and] at hzX
                      simp only [hzy, false_or, ne_eq, not_false_eq_true, true_and]
                      exact ⟨fun h => h.1.resolve_left fun h1 => hzX h1.1 h1.2,
                        fun hB => ⟨Or.inr hB, fun hne => hzX hne.1 hne.2⟩⟩
                rw [hEq]; exact fun a ha b hb => iB1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
              · push Not at hxMov
                have hxSp := threeAccBase4_degSplit G hB1 x
                have hxB1 : degIn G B x = 1 := by
                  have hge1 : 1 ≤ degIn G B x := card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hyB, hyx.symm⟩⟩
                  omega
                have hxNoOtherB : ∀ z ∈ B.erase y, ¬ G.Adj x z := fun z hz hxz =>
                  (mem_erase.mp hz).1 (card_le_one.mp (by unfold degIn at hxB1; omega)
                    z ((mem_nbrsIn G).mpr ⟨mem_of_mem_erase hz, hxz⟩) y ((mem_nbrsIn G).mpr ⟨hyB, hyx.symm⟩))
                set X' := insert y (X1.erase x)
                set B' := insert x (B.erase y)
                have hmxNeX : mX1 ≠ x := fun e => by rw [e] at hmX1S; omega
                have hyNX : y ∉ X1.erase x := fun h => Finset.disjoint_left.mp dXB1 (mem_of_mem_erase h) hyB
                have hxNB : x ∉ B.erase y := fun h => Finset.disjoint_left.mp dXB1 hxX1 (mem_of_mem_erase h)
                refine ⟨⟨?_,
                  Finset.disjoint_right.mpr fun z h1 hS => by rcases mem_insert.mp h1 with rfl | hX; exact Finset.disjoint_left.mp dSB1 hS hyB; exact Finset.disjoint_left.mp dSX1 hS (mem_of_mem_erase hX),
                  dSH1,
                  Finset.disjoint_right.mpr fun z h1 hS => by rcases mem_insert.mp h1 with rfl | hB; exact Finset.disjoint_left.mp dSX1 hS hxX1; exact Finset.disjoint_left.mp dSB1 hS (mem_of_mem_erase hB),
                  Finset.disjoint_left.mpr fun z h1 hH => by rcases mem_insert.mp h1 with rfl | hX; exact Finset.disjoint_right.mp dHB1 hyB hH; exact Finset.disjoint_left.mp dXH1 (mem_of_mem_erase hX) hH,
                  Finset.disjoint_left.mpr fun z h1 h2 => by
                    rcases mem_insert.mp h1 with rfl | hX <;> rcases mem_insert.mp h2 with rfl | hB
                    · exact Finset.disjoint_right.mp dXB1 hyB hxX1
                    · exact (mem_erase.mp hB).1 rfl
                    · exact (mem_erase.mp hX).1 rfl
                    · exact Finset.disjoint_left.mp dXB1 (mem_of_mem_erase hX) (mem_of_mem_erase hB),
                  Finset.disjoint_right.mpr fun z h1 hH => by rcases mem_insert.mp h1 with rfl | hB; exact Finset.disjoint_right.mp dXH1 hH hxX1; exact Finset.disjoint_left.mp dHB1 hH (mem_of_mem_erase hB),
                  cS1, by rw [card_insert_of_notMem hyNX, card_erase_of_mem hxX1, cX1]; omega, cH1,
                  by rw [card_insert_of_notMem hxNB, card_erase_of_mem hyB, cB1]; omega,
                  iS1, fun a ha b hb hab => by
                    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                    · exact G.loopless.irrefl _ hab
                    · exact hyNoOther b hb' hab
                    · exact hyNoOther a ha' hab.symm
                    · exact iX1 a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab,
                  iH1, fun a ha b hb hab => by
                    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                    · exact G.loopless.irrefl _ hab
                    · exact hxNoOtherB b hb' hab
                    · exact hxNoOtherB a ha' hab.symm
                    · exact iB1 a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab,
                  ⟨mX1, mem_insert_of_mem (mem_erase.mpr ⟨hmxNeX, hmX1⟩), hmX1S⟩, mH1⟩, ?_⟩
                · rw [← hU1]; ext z; simp only [X', B', mem_union, mem_insert, mem_erase]
                  by_cases hzx : z = x; · subst z; simp [hxX1]
                  · by_cases hzy : z = y; · subst z; simp [hyB]
                    · simp [hzx, hzy]
                · have hEq : B'.filter (fun u => degIn G V u = 5) = (B.filter (fun u => degIn G V u = 5)).erase y := by
                    ext z; simp only [B', mem_filter, mem_insert, mem_erase]
                    by_cases hzx : z = x; · subst z; simp [show degIn G V x ≠ 5 by omega]
                    · by_cases hzy : z = y; · subst z; simp [hzx]
                      · simp [hzx, hzy]
                  rw [hEq, card_erase_of_mem (mem_filter.mpr ⟨hyB, hy5⟩)]; omega
            cases hfL1X : CompUtil.findFin (fun y => y ∈ B ∧ degIn G V y = 5 ∧ degIn G X y = 1) with
            | some wy =>
              rcases wy with ⟨y, hyB, hy5, hyX1⟩
              dsimp only
              cases hfx : CompUtil.findFin (fun x => x ∈ nbrsIn G X y) with
              | none =>
                obtain ⟨x0, hx0⟩ := card_pos.mp (by unfold degIn at hyX1; omega : 0 < (nbrsIn G X y).card)
                exact ((CompUtil.findFin_eq_none_iff _).mp hfx x0 hx0).elim
              | some wx =>
                rcases wx with ⟨x, hxN⟩
                have ⟨hB', hDec⟩ := hSwitchStep X H y x hBase hNBX hyB hy5 hyX1 hxN
                exact ih (insert y (X.erase x)) H (insert x (B.erase y)) hDec hB'
            | none =>
              dsimp only
              cases hfL1H : CompUtil.findFin (fun y => y ∈ B ∧ degIn G V y = 5 ∧ degIn G H y = 1) with
              | some wy =>
                rcases wy with ⟨y, hyB, hy5, hyH1⟩
                dsimp only
                cases hfx : CompUtil.findFin (fun x => x ∈ nbrsIn G H y) with
                | none =>
                  obtain ⟨x0, hx0⟩ := card_pos.mp (by unfold degIn at hyH1; omega : 0 < (nbrsIn G H y).card)
                  exact ((CompUtil.findFin_eq_none_iff _).mp hfx x0 hx0).elim
                | some wx =>
                  rcases wx with ⟨x, hxN⟩
                  have ⟨hB', hDec⟩ := hSwitchStep H X y x (threeAccBase4_swap G hBase) hNBH hyB hy5 hyH1 hxN
                  exact ih (insert y (H.erase x)) X (insert x (B.erase y)) hDec hB'
              | none =>
                dsimp only
                refine ⟨hBase, fun y hy => ?_, fun y hy h5 => ?_,
                  fun x hx h1 h2 => by
                    by_contra hlt; exact (CompUtil.findFin_eq_none_iff _).mp hfX x ⟨hx, h1, h2, by omega⟩,
                  fun h hh h1 h2 => by
                    by_contra hlt; exact (CompUtil.findFin_eq_none_iff _).mp hfH h ⟨hh, h1, h2, by omega⟩,
                  hNBX, hNBH⟩
                · have hsp := threeAccBase4_degSplit G hBase y
                  have h5le := hDeg5 y (hBase.1 ▸ mem_union_right _ hy)
                  have hh := hBhit y hy
                  by_cases hy5 : degIn G V y = 5
                  · have hneX : degIn G X y ≠ 1 := fun h1 => (CompUtil.findFin_eq_none_iff _).mp hfL1X y ⟨hy, hy5, h1⟩
                    have hneH : degIn G H y ≠ 1 := fun h1 => (CompUtil.findFin_eq_none_iff _).mp hfL1H y ⟨hy, hy5, h1⟩
                    exact ⟨hh.1, hh.2.1, by omega, hh.2.2, by omega⟩
                  · exact ⟨hh.1, hh.2.1, by omega, hh.2.2, by omega⟩
                · have hsp := threeAccBase4_degSplit G hBase y
                  have hh := hBhit y hy
                  have hneX : degIn G X y ≠ 1 := fun h1 => (CompUtil.findFin_eq_none_iff _).mp hfL1X y ⟨hy, h5, h1⟩
                  have hneH : degIn G H y ≠ 1 := fun h1 => (CompUtil.findFin_eq_none_iff _).mp hfL1H y ⟨hy, h5, h1⟩
                  exact ⟨by omega, by omega, by omega⟩

/-! ### Part 2: Balanced Paths in `H ∪ B`, Hall Matching & Deficient Family (`_refs/main.tex` lines 3226–3272) -/

/-- A balanced path component `C_y` in `H ∪ B` from a degree-4 double payer `y ∈ B` (`deg_H y = 1`)
to its unique opposite end `z_y ∈ H`: disjoint from `MovH`, avoiding all large vertices and their
neighbors, and switching `C_y` preserves `ThreeAccBase4` and all neighborhoods of large vertices! -/
private structure BalPath4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X H B : Finset (Fin N)) (y z : Fin N) (C : Finset (Fin N)) : Prop where
  sub : C ⊆ H ∪ B
  closed : ∀ a ∈ C, ∀ b ∈ H ∪ B, G.Adj a b → b ∈ C
  conn : ∀ a ∈ C, ∀ b ∈ C, ReachIn G C a b
  yMem : y ∈ C ∩ B
  zMem : z ∈ C ∩ H
  bal : (C ∩ B).card = (C ∩ H).card
  disjMov : ∀ h ∈ C ∩ H, 1 ≤ degIn G S h ∧ 1 ≤ degIn G X h
  yUnique : ∀ u ∈ C ∩ B, u ≠ y → degIn G C u = 2 ∧ degIn G V u = 4 ∧ degIn G X u = 1
  zUnique : degIn G C z = 1 ∧ degIn G V z ≤ 4 ∧ ∀ h ∈ C ∩ H, h ≠ z → degIn G C h = 2 ∧ degIn G V h = 4
  noLarge : ∀ u ∈ C, degIn G V u ≤ 4

/-- Extract the balanced path component `C_y` in `H ∪ B` for any nonlarge `y ∈ B` with `deg_X y = 2`! -/
private lemma balPath_of_deg4_double (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} {s : ℕ} {y : Fin N}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hCl : CleanThreeAcc4 G V s S X H B)
    (hyB : y ∈ B) (hyX2 : degIn G X y = 2) (hyNot5 : degIn G V y ≠ 5) :
    ∃ z C, BalPath4 G V S X H B y z C ∧ degIn G V y = 4 ∧ degIn G H y = 1 := by
  classical
  have ⟨hBase, hBy, _, _, hHi, _, hNBH⟩ := hCl
  have ⟨hU, dSX, dSH, dSB, dXH, dXB, dHB, cS, cX, cH, cB, iS, iX, iH, iB, _, ⟨mH, hmHH, hmHS⟩⟩ := hBase
  have hySp := threeAccBase4_degSplit G hBase y
  have hy5le := hDeg5 y (hU ▸ mem_union_right _ hyB)
  have hy4 : degIn G V y = 4 := by have := hBy y hyB; omega
  have hyH1 : degIn G H y = 1 := by have := hBy y hyB; omega
  set MovH := H.filter (fun h => degIn G S h = 0 ∨ degIn G X h = 0)
  have hMovNe : MovH.Nonempty := ⟨mH, mem_filter.mpr ⟨hmHH, Or.inl hmHS⟩⟩
  have hImmov2 : ∀ h ∈ H \ MovH, degIn G B h ≤ 2 := fun h hh => by
    obtain ⟨hhH, hhNM⟩ := mem_sdiff.mp hh
    simp only [MovH, mem_filter, hhH, true_and, not_or] at hhNM
    exact hHi h hhH (by omega) (by omega)
  have hNoBal : ∀ m ∈ MovH, ¬ ∃ P : Finset (Fin N), P ⊆ H.erase m ∪ B ∧ P.card = H.card ∧
      IsIndep G P ∧ IsIndep G ((H.erase m ∪ B) \ P) := fun m hm => by
    obtain ⟨hmH, hmM⟩ := mem_filter.mp hm; rw [cH]; exact hNBH m hmH hmM
  -- Pick the connected component `C` of `H ∪ B` containing `y`!
  obtain ⟨hprops, _, hcov⟩ := componentsOf_spec G (H ∪ B)
  obtain ⟨C, hCm, hyC⟩ := (mem_componentsOf_foldr _ y).mp (hcov.symm ▸ mem_union_right _ hyB)
  obtain ⟨hCsub, _, hCcl, hCconn⟩ := hprops C hCm
  obtain ⟨hDisjM, hBal, hYuniq, z, hzCH, hz1, hZuniq⟩ :=
    lem_largepath G dHB iH iB (by omega) (fun u hu => ⟨(hBy u hu).2.2.2.1, (hBy u hu).2.2.2.2⟩)
      (filter_subset _ _) hMovNe hImmov2 hNoBal hCsub hCcl hCconn hyC hyB hyH1
  have hDisjMov : ∀ h ∈ C ∩ H, 1 ≤ degIn G S h ∧ 1 ≤ degIn G X h := fun h hh => by
    have hNM : h ∉ MovH := Finset.disjoint_left.mp hDisjM (mem_inter.mp hh).1
    simp only [MovH, mem_filter, (mem_inter.mp hh).2, true_and, not_or] at hNM
    omega
  -- Prove EVERY `u ∈ C` has `deg_V u ≤ 4`, every interior vertex has `deg_V = 4`, and every `u ∈ (C ∩ B).erase y` has `deg_X u = 1`!
  have hCV : C ⊆ V := fun u hu => hU ▸ by
    rcases mem_union.mp (hCsub hu) with h1 | h2
    · exact mem_union_left _ (mem_union_right _ h1)
    · exact mem_union_right _ h2
  have hIntH4 : ∀ h ∈ C ∩ H, h ≠ z → degIn G V h = 4 := fun h hh hne => by
    have h2 := hZuniq h hh hne
    have h1 := hDisjMov h hh
    have hBge2 : 2 ≤ degIn G B h := by
      have hsub : nbrsIn G C h ⊆ nbrsIn G B h := fun u hu => by
        obtain ⟨huC, hhu⟩ := (mem_nbrsIn G).mp hu
        rcases mem_union.mp (hCsub huC) with huH | huB
        · exact (iH h (mem_inter.mp hh).2 u huH hhu).elim
        · exact (mem_nbrsIn G).mpr ⟨huB, hhu⟩
      have := card_le_card hsub; unfold degIn at h2 ⊢; omega
    have hsp := threeAccBase4_degSplit G hBase h
    -- Wait: can `h` have `deg_V h = 5`? If `deg_V h = 5`, by Ore every `B`-neighbor `u` of `h` has `deg_V u ≤ 3`, so `deg_H u = 1`!
    -- Since `deg_C h = 2`, `h` has 2 distinct `B`-neighbors in `C`, BOTH with `deg_C = 1`, contradicting `y` is UNIQUE deg-1 in `C ∩ B`!
    have h5le := hDeg5 h (hCV (mem_inter.mp hh).1)
    by_contra hne4
    have hh5 : degIn G V h = 5 := by omega
    obtain ⟨u1, hu1⟩ := card_pos.mp (by unfold degIn at h2; omega : 0 < (nbrsIn G C h).card)
    obtain ⟨u2, hu2⟩ := card_pos.mp (by rw [card_erase_of_mem hu1]; unfold degIn at h2; omega : 0 < ((nbrsIn G C h).erase u1).card)
    have hu12 : u1 ≠ u2 := (mem_erase.mp hu2).1.symm
    have hIsB : ∀ u ∈ nbrsIn G C h, u ∈ C ∩ B ∧ degIn G C u = 1 := fun u hu => by
      obtain ⟨huC, hhu⟩ := (mem_nbrsIn G).mp hu
      have huB : u ∈ B := (mem_union.mp (hCsub huC)).resolve_left (fun huH => iH h (mem_inter.mp hh).2 u huH hhu)
      have hu3 : degIn G V u ≤ 3 := by have := hOre h (hCV (mem_inter.mp hh).1) u (hCV huC) hhu; omega
      have huSp := threeAccBase4_degSplit G hBase u
      have huH1 : degIn G H u = 1 := by have := hBy u huB; omega
      have hsub : nbrsIn G C u ⊆ nbrsIn G H u := fun v hv => by
        obtain ⟨hvC, huv⟩ := (mem_nbrsIn G).mp hv
        exact (mem_nbrsIn G).mpr ⟨(mem_union.mp (hCsub hvC)).resolve_right (fun hvB => iB u huB v hvB huv), huv⟩
      have hle := card_le_card hsub
      have hge1 : 1 ≤ degIn G C u := card_pos.mpr ⟨h, (mem_nbrsIn G).mpr ⟨(mem_inter.mp hh).1, hhu.symm⟩⟩
      unfold degIn at huH1 hle hge1; exact ⟨mem_inter.mpr ⟨huC, huB⟩, by unfold degIn; omega⟩
    have h1' := hIsB u1 hu1; have h2' := hIsB u2 (mem_of_mem_erase hu2)
    have h1y : u1 = y := by by_contra hne; have := hYuniq u1 h1'.1 hne; omega
    have h2y : u2 = y := by by_contra hne; have := hYuniq u2 h2'.1 hne; omega
    exact hu12 (h1y.trans h2y.symm)
  have hIntB4 : ∀ u ∈ C ∩ B, u ≠ y → degIn G V u = 4 ∧ degIn G X u = 1 := fun u hu hne => by
    have h2 := hYuniq u hu hne
    have hHge2 : 2 ≤ degIn G H u := by
      have hsub : nbrsIn G C u ⊆ nbrsIn G H u := fun v hv => by
        obtain ⟨hvC, huv⟩ := (mem_nbrsIn G).mp hv
        exact (mem_nbrsIn G).mpr ⟨(mem_union.mp (hCsub hvC)).resolve_right (fun hvB => iB u (mem_inter.mp hu).2 v hvB huv), huv⟩
      have := card_le_card hsub; unfold degIn at h2 ⊢; omega
    -- `u` has 2 neighbors in `C ∩ H`, so at least ONE is `h ≠ z` (hence `deg_V h = 4`), so by Ore `deg_V u ≤ 4`!
    obtain ⟨h1, hh1⟩ := card_pos.mp (by unfold degIn at h2; omega : 0 < (nbrsIn G C u).card)
    obtain ⟨h2, hh2⟩ := card_pos.mp (by rw [card_erase_of_mem hh1]; unfold degIn at h2; omega : 0 < ((nbrsIn G C u).erase h1).card)
    have hh12 : h1 ≠ h2 := (mem_erase.mp hh2).1.symm
    have hMemH : ∀ h ∈ nbrsIn G C u, h ∈ C ∩ H := fun h hh =>
      mem_inter.mpr ⟨((mem_nbrsIn G).mp hh).1, (mem_union.mp (hCsub ((mem_nbrsIn G).mp hh).1)).resolve_right (fun hb => iB u (mem_inter.mp hu).2 h hb ((mem_nbrsIn G).mp hh).2)⟩
    have hu4le : degIn G V u ≤ 4 := by
      by_cases h1z : h1 = z
      · have h2ne : h2 ≠ z := fun e => hh12 (h1z.trans e.symm)
        have h4 := hIntH4 h2 (hMemH h2 (mem_of_mem_erase hh2)) h2ne
        have := hOre u (hCV (mem_inter.mp hu).1) h2 (hCV ((mem_nbrsIn G).mp (mem_of_mem_erase hh2)).1) ((mem_nbrsIn G).mp (mem_of_mem_erase hh2)).2
        omega
      · have h4 := hIntH4 h1 (hMemH h1 hh1) h1z
        have := hOre u (hCV (mem_inter.mp hu).1) h1 (hCV ((mem_nbrsIn G).mp hh1).1) ((mem_nbrsIn G).mp hh1).2
        omega
    have huSp := threeAccBase4_degSplit G hBase u
    have hh := hBy u (mem_inter.mp hu).2
    exact ⟨by omega, by omega⟩
  have hz4le : degIn G V z ≤ 4 := by
    obtain ⟨u, hu⟩ := card_pos.mp (by unfold degIn at hz1; omega : 0 < (nbrsIn G C z).card)
    obtain ⟨huC, hzu⟩ := (mem_nbrsIn G).mp hu
    have huB : u ∈ B := (mem_union.mp (hCsub huC)).resolve_left (fun huH => iH z (mem_inter.mp hzCH).2 u huH hzu)
    have hu4 : degIn G V u = 4 := by
      by_cases huy : u = y; exact huy ▸ hy4; exact (hIntB4 u (mem_inter.mpr ⟨huC, huB⟩) huy).1
    have := hOre z (hCV (mem_inter.mp hzCH).1) u (hCV huC) hzu; omega
  refine ⟨z, C, ⟨hCsub, hCcl, hCconn, mem_inter.mpr ⟨hyC, hyB⟩, hzCH, hBal, hDisjMov,
    fun u hu hne => ⟨hYuniq u hu hne, (hIntB4 u hu hne).1, (hIntB4 u hu hne).2⟩,
    ⟨hz1, hz4le, fun h hh hne => ⟨hZuniq h hh hne, hIntH4 h hh hne⟩⟩, fun u hu => ?_⟩, hy4, hyH1⟩
  rcases mem_union.mp (hCsub hu) with huH | huB
  · by_cases huz : u = z; exact huz ▸ hz4le; exact le_of_eq (hIntH4 u (mem_inter.mpr ⟨hu, huH⟩) huz)
  · by_cases huy : u = y; exact huy ▸ le_of_eq hy4; exact le_of_eq (hIntB4 u (mem_inter.mpr ⟨hu, huB⟩) huy).1

/-- Computable canonical balanced path component `C_y` in `H ∪ B` containing `y`. -/
def cOf_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H B : Finset (Fin N)) (y : Fin N) : Finset (Fin N) :=
  ((componentsOf G (H ∪ B)).find? (fun C => decide (y ∈ C))).getD ∅

/-- Computable unique opposite endpoint `z_y ∈ C_y ∩ H` (`deg_{C_y} z_y = 1`). -/
def zOf_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (H B : Finset (Fin N)) (y : Fin N) : Fin N :=
  let C := cOf_fn G H B y
  ((List.finRange N).find? (fun u => decide (u ∈ C ∩ H ∧ degIn G C u = 1))).getD y

/-- `cOf_fn` and `zOf_fn` compute the unique canonical balanced path `(z_y, C_y)`! -/
private lemma balPath_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} {s : ℕ} {y : Fin N}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hCl : CleanThreeAcc4 G V s S X H B)
    (hyB : y ∈ B) (hyX2 : degIn G X y = 2) (hyNot5 : degIn G V y ≠ 5) :
    BalPath4 G V S X H B y (zOf_fn G H B y) (cOf_fn G H B y) ∧
    degIn G V y = 4 ∧ degIn G H y = 1 := by
  obtain ⟨z0, C0, hbp, hy4, hyH1⟩ := balPath_of_deg4_double G hOre hDeg5 hCl hyB hyX2 hyNot5
  obtain ⟨hprops, _, hcov⟩ := componentsOf_spec G (H ∪ B)
  obtain ⟨C1, hC1m, hyC1⟩ := (mem_componentsOf_foldr _ y).mp (hcov.symm ▸ mem_union_right _ hyB)
  have hCeq : cOf_fn G H B y = C0 := by
    unfold cOf_fn
    cases hfC : (componentsOf G (H ∪ B)).find? (fun C => decide (y ∈ C)) with
    | none =>
      exfalso
      have hb := List.find?_eq_none.mp hfC C1 hC1m
      simp [hyC1] at hb
    | some C =>
      have hCm : C ∈ componentsOf G (H ∪ B) := List.mem_of_find?_eq_some hfC
      have hyC : y ∈ C := by have := List.find?_some hfC; simpa using this
      obtain ⟨hCsub, _, hCcl, hCconn⟩ := hprops C hCm
      ext u
      constructor
      · intro huC
        have hstay : ∀ {a b}, ReachIn G C a b → a ∈ C0 → b ∈ C0 := by
          intro a b hr; induction hr with
          | refl => exact id
          | step _ hb hab ih => intro ha; exact hbp.closed _ (ih ha) _ (hCsub hb) hab
        exact hstay (hCconn y hyC u huC) (mem_inter.mp hbp.yMem).1
      · intro huC0
        have hstay : ∀ {a b}, ReachIn G C0 a b → a ∈ C → b ∈ C := by
          intro a b hr; induction hr with
          | refl => exact id
          | step _ hb hab ih => intro ha; exact hCcl _ (ih ha) _ (hbp.sub hb) hab
        exact hstay (hbp.conn y (mem_inter.mp hbp.yMem).1 u huC0) hyC
  have hZeq : zOf_fn G H B y = z0 := by
    unfold zOf_fn
    dsimp only
    rw [hCeq]
    cases hfZ : (List.finRange N).find? (fun u => decide (u ∈ C0 ∩ H ∧ degIn G C0 u = 1)) with
    | none =>
      exfalso
      have hb := List.find?_eq_none.mp hfZ z0 (List.mem_finRange z0)
      simp [hbp.zMem, hbp.zUnique.1] at hb
    | some z =>
      have hz : z ∈ C0 ∩ H ∧ degIn G C0 z = 1 := by have := List.find?_some hfZ; simpa using this
      by_contra hne
      have := (hbp.zUnique.2.2 z hz.1 hne).1
      omega
  rw [hCeq, hZeq]
  exact ⟨hbp, hy4, hyH1⟩

/-- Computable Hall matching loop that ALSO returns the exact Hall-violating subset `vis` on failure! -/
def hallLoopOrObst {m r : ℕ} (L : Fin m → Finset (Fin r)) :
    List (Fin m) → (Fin m → Option (Fin r)) → Sum (Fin m → Option (Fin r)) (Finset (Fin m))
  | [], M => Sum.inl M
  | u :: us, M =>
    if (M u).isSome then
      hallLoopOrObst L us M
    else
      match kuhnAugment L M m ∅ u with
      | Sum.inl path => hallLoopOrObst L us (applyAugPath M path)
      | Sum.inr vis => Sum.inr vis

/-- Computable Hall SDR-or-obstruction finder (`Sum.inl rep` OR `Sum.inr Sidx` with `|⋃ L| < |Sidx|`). -/
def findDistinctRepsOrObst {m r : ℕ} (L : Fin m → Finset (Fin r)) :
    Sum (Fin m → Fin r) (Finset (Fin m)) :=
  match hallLoopOrObst L (List.finRange m) (fun _ => none) with
  | Sum.inr vis => Sum.inr vis
  | Sum.inl M =>
    if h : ∀ i : Fin m, (M i).isSome then
      Sum.inl (fun i => (M i).get (h i))
    else
      Sum.inr ∅

private lemma hallLoopOrObst_spec {m r : ℕ} (L : Fin m → Finset (Fin r)) :
    ∀ (us : List (Fin m)) (M : Fin m → Option (Fin r)),
      IsPartialMatch L M →
      match hallLoopOrObst L us M with
      | Sum.inl M' =>
        IsPartialMatch L M' ∧
        (∀ x, (M x).isSome → (M' x).isSome) ∧
        (∀ u ∈ us, (M' u).isSome)
      | Sum.inr vis => (vis.biUnion L).card < vis.card := by
  intro us
  induction us with
  | nil =>
    intro M hM; dsimp only [hallLoopOrObst]
    exact ⟨hM, fun _ h => h, fun _ h => by simp at h⟩
  | cons u us ih =>
    intro M hM; dsimp only [hallLoopOrObst]
    by_cases hMu : (M u).isSome
    · simp only [eq_true hMu, ↓reduceIte]
      have hrec := ih M hM
      cases hl : hallLoopOrObst L us M with
      | inr vis => rw [hl] at hrec; exact hrec
      | inl M' =>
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
        cases hl : hallLoopOrObst L us (applyAugPath M path) with
        | inr vis => rw [hl] at hrec; exact hrec
        | inl M' =>
          rw [hl] at hrec
          refine ⟨hrec.1, fun x hx => hrec.2.1 x ((hdom' x).mpr (Or.inr hx)), fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hrec.2.1 x ((hdom' x).mpr (Or.inl rfl))
          · exact hrec.2.2 x hx'
      | inr vis =>
        dsimp only
        rw [ha] at haug
        obtain ⟨_, huV, hcl⟩ := haug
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
        omega

private lemma findDistinctRepsOrObst_spec {m r : ℕ} (L : Fin m → Finset (Fin r)) :
    match findDistinctRepsOrObst L with
    | Sum.inl f => Function.Injective f ∧ ∀ i, f i ∈ L i
    | Sum.inr vis => (vis.biUnion L).card < vis.card := by
  have hM0 : IsPartialMatch L (fun _ => none) := ⟨fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
  have hloop := hallLoopOrObst_spec L (List.finRange m) (fun _ => none) hM0
  unfold findDistinctRepsOrObst
  cases hl : hallLoopOrObst L (List.finRange m) (fun _ => none) with
  | inr vis => rw [hl] at hloop; exact hloop
  | inl M =>
    rw [hl] at hloop
    obtain ⟨hM, _, hall⟩ := hloop
    have hdom : ∀ i : Fin m, (M i).isSome := fun i => hall i (List.mem_finRange i)
    simp only [hdom, implies_true, ↓reduceDIte]
    set f : Fin m → Fin r := fun i => (M i).get (hdom i)
    have hf_some : ∀ i, M i = some (f i) := fun i => by simp [f]
    exact ⟨fun i j hij => hM.2 i j (f j) (hij ▸ hf_some i) (hf_some j),
      fun i => hM.1 i (f i) (hf_some i)⟩

/-- Computable derived sets & weight function for a deficient family `F ⊆ B`. -/
def defFL (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V F : Finset (Fin N)) : Finset (Fin N) :=
  F.filter (fun y => degIn G V y = 5)

def defF4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V F : Finset (Fin N)) : Finset (Fin N) :=
  F.filter (fun y => degIn G V y = 4)

def defC (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V X H B F : Finset (Fin N)) : Finset (Fin N) :=
  (defFL G V F).biUnion (fun y => nbrsIn G X y) ∪
  (defF4 G V F).biUnion (fun y => nbrsIn G X y ∪ nbrsIn G X (zOf_fn G H B y))

def defWt (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V H B F : Finset (Fin N)) (x : Fin N) : ℕ :=
  2 * ((defFL G V F).filter (fun y => G.Adj x y)).card +
  ((defF4 G V F).filter (fun y => G.Adj x y)).card +
  ((defF4 G V F).filter (fun y => G.Adj x (zOf_fn G H B y))).card

/-- Switching ANY union `U_sw` of pairwise-disjoint balanced path components in `H ∪ B` (preserving `S` and `X`!)
produces a valid `ThreeAccBase4 G V s S X H' B'` where every vertex of `V \ U_sw` keeps its class,
every `y ∈ U_sw ∩ B` moves to `H'`, every `h ∈ U_sw ∩ H` moves to `B'`, and ALL large vertices &
their neighborhoods are untouched! -/
private lemma switchBalPaths (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B U_sw : Finset (Fin N)} {s : ℕ}
    (hBase : ThreeAccBase4 G V s S X H B)
    (_hSub : U_sw ⊆ H ∪ B)
    (hCl : ∀ a ∈ U_sw, ∀ b ∈ H ∪ B, G.Adj a b → b ∈ U_sw)
    (hBal : (U_sw ∩ B).card = (U_sw ∩ H).card)
    (hDisjMovH : ∀ h ∈ U_sw ∩ H, 1 ≤ degIn G S h) :
    let H' := (H \ U_sw) ∪ (U_sw ∩ B)
    let B' := (B \ U_sw) ∪ (U_sw ∩ H)
    ThreeAccBase4 G V s S X H' B' := by
  obtain ⟨hU, dSX, dSH, dSB, dXH, dXB, dHB, cS, cX, cH, cB, iS, iX, iH, iB, mX, ⟨mH, hmHH, hmHS⟩⟩ := hBase
  set H' := (H \ U_sw) ∪ (U_sw ∩ B)
  set B' := (B \ U_sw) ∪ (U_sw ∩ H)
  have hH'U : H' ∪ B' = H ∪ B := by
    ext x; simp only [H', B', mem_union, mem_sdiff, mem_inter]
    by_cases hxU : x ∈ U_sw
    · simp only [hxU, not_true_eq_false, and_false, false_or, true_and]; tauto
    · simp [hxU]
  have hDisjHB' : Disjoint H' B' := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
    · exact Finset.disjoint_left.mp dHB (mem_sdiff.mp h1a).1 (mem_sdiff.mp h2a).1
    · exact (mem_sdiff.mp h1a).2 (mem_inter.mp h2b).1
    · exact (mem_sdiff.mp h2a).2 (mem_inter.mp h1b).1
    · exact Finset.disjoint_left.mp dHB (mem_inter.mp h2b).2 (mem_inter.mp h1b).2
  have hH'i : IsIndep G H' := fun a ha b hb hab => by
    rcases mem_union.mp ha with ha1 | ha2 <;> rcases mem_union.mp hb with hb1 | hb2
    · exact iH a (mem_sdiff.mp ha1).1 b (mem_sdiff.mp hb1).1 hab
    · exact (mem_sdiff.mp ha1).2 (hCl b (mem_inter.mp hb2).1 a (mem_union_left _ (mem_sdiff.mp ha1).1) hab.symm)
    · exact (mem_sdiff.mp hb1).2 (hCl a (mem_inter.mp ha2).1 b (mem_union_left _ (mem_sdiff.mp hb1).1) hab)
    · exact iB a (mem_inter.mp ha2).2 b (mem_inter.mp hb2).2 hab
  have hB'i : IsIndep G B' := fun a ha b hb hab => by
    rcases mem_union.mp ha with ha1 | ha2 <;> rcases mem_union.mp hb with hb1 | hb2
    · exact iB a (mem_sdiff.mp ha1).1 b (mem_sdiff.mp hb1).1 hab
    · exact (mem_sdiff.mp ha1).2 (hCl b (mem_inter.mp hb2).1 a (mem_union_right _ (mem_sdiff.mp ha1).1) hab.symm)
    · exact (mem_sdiff.mp hb1).2 (hCl a (mem_inter.mp ha2).1 b (mem_union_right _ (mem_sdiff.mp hb1).1) hab)
    · exact iH a (mem_inter.mp ha2).2 b (mem_inter.mp hb2).2 hab
  have hDisjH1 : Disjoint (H \ U_sw) (U_sw ∩ B) := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
  have hDisjB1 : Disjoint (B \ U_sw) (U_sw ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
  have hH'c : H'.card = s := by
    rw [card_union_of_disjoint hDisjH1, hBal]
    have hEq : (H \ U_sw) ∪ (U_sw ∩ H) = H := by ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have hD : Disjoint (H \ U_sw) (U_sw ∩ H) := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
    rw [← card_union_of_disjoint hD, hEq]; exact cH
  have hB'c : B'.card = s + 1 := by
    rw [card_union_of_disjoint hDisjB1, ← hBal]
    have hEq : (B \ U_sw) ∪ (U_sw ∩ B) = B := by ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have hD : Disjoint (B \ U_sw) (U_sw ∩ B) := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
    rw [← card_union_of_disjoint hD, hEq]; exact cB
  have hmHNotU : mH ∉ U_sw := fun hm => by have := hDisjMovH mH (mem_inter.mpr ⟨hm, hmHH⟩); omega
  refine ⟨by rw [union_assoc (S ∪ X) H' B', hH'U, ← union_assoc, hU],
    dSX,
    Finset.disjoint_right.mpr fun x hx hS => by rcases mem_union.mp hx with h1 | h2; exact Finset.disjoint_left.mp dSH hS (mem_sdiff.mp h1).1; exact Finset.disjoint_left.mp dSB hS (mem_inter.mp h2).2,
    Finset.disjoint_right.mpr fun x hx hS => by rcases mem_union.mp hx with h1 | h2; exact Finset.disjoint_left.mp dSB hS (mem_sdiff.mp h1).1; exact Finset.disjoint_left.mp dSH hS (mem_inter.mp h2).2,
    Finset.disjoint_right.mpr fun x hx hX => by rcases mem_union.mp hx with h1 | h2; exact Finset.disjoint_left.mp dXH hX (mem_sdiff.mp h1).1; exact Finset.disjoint_left.mp dXB hX (mem_inter.mp h2).2,
    Finset.disjoint_right.mpr fun x hx hX => by rcases mem_union.mp hx with h1 | h2; exact Finset.disjoint_left.mp dXB hX (mem_sdiff.mp h1).1; exact Finset.disjoint_left.mp dXH hX (mem_inter.mp h2).2,
    hDisjHB', cS, cX, hH'c, hB'c, iS, iX, hH'i, hB'i, mX,
    ⟨mH, mem_union_left _ (mem_sdiff.mpr ⟨hmHH, hmHNotU⟩), hmHS⟩⟩

/-- Deficient family witness on target `X` (for `CleanThreeAcc4 G V s S X H B`). -/
private structure Deficient4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X H B : Finset (Fin N)) where
  F : Finset (Fin N)
  C : Finset (Fin N)
  FL : Finset (Fin N)
  F4 : Finset (Fin N)
  zOf : Fin N → Fin N
  cOf : Fin N → Finset (Fin N)
  Fsub : F ⊆ B
  Csub : C ⊆ X
  FLdef : FL = F.filter (fun y => degIn G V y = 5)
  F4def : F4 = F.filter (fun y => degIn G V y = 4)
  Fpart : FL ∪ F4 = F
  ySpecL : ∀ y ∈ FL, degIn G X y = 2 ∧ nbrsIn G X y ⊆ C
  ySpec4 : ∀ y ∈ F4, BalPath4 G V S X H B y (zOf y) (cOf y) ∧
    degIn G X y = 2 ∧ degIn G X (zOf y) = 2 ∧ nbrsIn G X y ⊆ C ∧ nbrsIn G X (zOf y) ⊆ C
  disjC : ∀ y1 ∈ F4, ∀ y2 ∈ F4, y1 ≠ y2 → Disjoint (cOf y1) (cOf y2)
  zInj : ∀ y1 ∈ F4, ∀ y2 ∈ F4, y1 ≠ y2 → zOf y1 ≠ zOf y2
  zMissL : ∀ y ∈ F4, ∀ u ∈ V, degIn G V u = 5 → ¬ G.Adj (zOf y) u
  wt : Fin N → ℕ
  wtDef : ∀ x, wt x = 2 * (FL.filter (fun y => G.Adj x y)).card +
    (F4.filter (fun y => G.Adj x y)).card + (F4.filter (fun y => G.Adj x (zOf y))).card
  sumGe : 4 * C.card + 4 ≤ ∑ x ∈ C, wt x
  wtLe6 : ∀ x ∈ C, wt x ≤ 6
  posSpec : ∀ x ∈ C, 5 ≤ wt x →
    degIn G V x = 3 ∧ degIn G S x = 0 ∧
    (wt x = 6 → (FL.filter (fun y => G.Adj x y)).card = 3 ∧ degIn G H x = 0) ∧
    (wt x = 5 → (FL.filter (fun y => G.Adj x y)).card = 2 ∧
      (degIn G H x = 0 ∨ ∃ y ∈ F4, G.Adj x (zOf y) ∧ nbrsIn G H x = {zOf y} ∧
        ∀ u ∈ cOf y ∩ B, ¬ G.Adj x u))
  lowBound : ∀ x ∈ C, (∃ y ∈ FL, G.Adj x y) → 1 ≤ degIn G S x → 1 ≤ degIn G H x →
    wt x ≤ 3 ∧ degIn G B x = 1

/-- Computable Hall List-or-Deficient step for target `X`. -/
def listOrDeficient4_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X H B : Finset (Fin N)) (s : ℕ) : Sum (Fin N → Fin 4) (Finset (Fin N)) :=
  let DblX := B.filter (fun y => degIn G X y = 2)
  let dblList := DblX.sort (· ≤ ·)
  let m := dblList.length
  let yAt (i : Fin m) : Fin N := dblList[i.val]
  let zOf := zOf_fn G H B
  let cOf := cOf_fn G H B
  let L : Fin m → Finset (Fin (N + m)) := fun i =>
    if degIn G V (yAt i) = 5 then
      (nbrsIn G X (yAt i)).image (Fin.castAdd m)
    else if degIn G X (zOf (yAt i)) = 1 then
      {Fin.natAdd N i}
    else
      (nbrsIn G X (yAt i) ∪ nbrsIn G X (zOf (yAt i))).image (Fin.castAdd m)
  match findDistinctRepsOrObst L with
  | Sum.inl rep =>
      let SwIdx := (univ : Finset (Fin m)).filter (fun i =>
        degIn G V (yAt i) ≠ 5 ∧ rep i ∉ (nbrsIn G X (yAt i)).image (Fin.castAdd m))
      let U_sw := SwIdx.biUnion (fun i => cOf (yAt i))
      let H' := (H \ U_sw) ∪ (U_sw ∩ B)
      let B' := (B \ U_sw) ∪ (U_sw ∩ H)
      match tryDirectExports4_fn G S X H' B' s with
      | some g => Sum.inl g
      | none =>
        match CompUtil.findFin (fun c => c ∈ X ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G H' c ∧ 3 ≤ degIn G B' c) with
        | some ⟨c, _⟩ => Sum.inl (elimDeg5Center4_fn G S X H' B' c)
        | none => Sum.inr ∅
  | Sum.inr Sidx =>
      let Sreal := Sidx.filter (fun i => ¬ (degIn G V (yAt i) ≠ 5 ∧ degIn G X (zOf (yAt i)) = 1))
      Sum.inr (Sreal.image yAt)

set_option maxHeartbeats 1200000 in
/-- **Hall List Lemma for target `X` (`_refs/main.tex` lines 3226–3272)**:
Given `CleanThreeAcc4 G V s S X H B`, `listOrDeficient4_fn` either produces an **Equal 4-coloring**
OR returns `F ⊆ B` generating a full `Deficient4` witness with canonical computable `zOf_fn/cOf_fn`! -/
private lemma listOrDeficient4_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} {s : ℕ}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hCl : CleanThreeAcc4 G V s S X H B) :
    match listOrDeficient4_fn G V S X H B s with
    | Sum.inl g => IsEqualOn G V 4 g
    | Sum.inr F => ∃ df : Deficient4 G V S X H B,
        df.F = F ∧ df.FL = defFL G V F ∧ df.F4 = defF4 G V F ∧
        df.C = defC G V X H B F ∧ df.zOf = zOf_fn G H B ∧
        df.cOf = cOf_fn G H B ∧ df.wt = defWt G V H B F := by
  classical
  have ⟨hBase, hBy, hBL, hXi, hHi, hNBX, hNBH⟩ := hCl
  have ⟨hU, dSX, dSH, dSB, dXH, dXB, dHB, cS, cX, cH, cB, iS, iX, iH, iB, mX, mH⟩ := hBase
  unfold listOrDeficient4_fn
  set DblX := B.filter (fun y => degIn G X y = 2)
  let zOf : Fin N → Fin N := zOf_fn G H B
  let cOf : Fin N → Finset (Fin N) := cOf_fn G H B
  have hPathSpec : ∀ y ∈ DblX, degIn G V y ≠ 5 →
      BalPath4 G V S X H B y (zOf y) (cOf y) ∧ degIn G V y = 4 ∧ degIn G H y = 1 := fun y hy hne5 =>
    balPath_fn_spec G hOre hDeg5 hCl (mem_filter.mp hy).1 (mem_filter.mp hy).2 hne5
  have hDisjPaths : ∀ y1 ∈ DblX, degIn G V y1 ≠ 5 → ∀ y2 ∈ DblX, degIn G V y2 ≠ 5 → y1 ≠ y2 →
      Disjoint (cOf y1) (cOf y2) := fun y1 hy1 hn1 y2 hy2 hn2 h12 => by
    have hp1 := (hPathSpec y1 hy1 hn1).1
    have hp2 := (hPathSpec y2 hy2 hn2).1
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    have hstay : ∀ {a b}, ReachIn G (cOf y2) a b → a ∈ cOf y1 → b ∈ cOf y1 := by
      intro a b hr; induction hr with
      | refl => exact id
      | step _ hb hab ih => intro ha; exact hp1.closed _ (ih ha) _ (hp2.sub hb) hab
    have hy2In1 : y2 ∈ cOf y1 := hstay (hp2.conn u hu2 y2 (mem_inter.mp hp2.yMem).1) hu1
    have hy2X1 := (hp1.yUnique y2 (mem_inter.mpr ⟨hy2In1, (mem_filter.mp hy2).1⟩) h12.symm).2.2
    have hy2X2 := (mem_filter.mp hy2).2; omega
  let dblList := DblX.sort (· ≤ ·)
  let m := dblList.length
  have hmCard : m = DblX.card := Finset.length_sort _
  have hDblNd : dblList.Nodup := DblX.sort_nodup _
  let yAt (i : Fin m) : Fin N := dblList[i.val]
  have hyAtMem : ∀ i : Fin m, yAt i ∈ DblX := fun i => (Finset.mem_sort _).mp (List.getElem_mem i.isLt)
  have hyAtInj : Function.Injective yAt := List.nodup_iff_injective_getElem.mp hDblNd
  let isDummy (i : Fin m) : Prop := degIn G V (yAt i) ≠ 5 ∧ degIn G X (zOf (yAt i)) = 1
  let L : Fin m → Finset (Fin (N + m)) := fun i =>
    if degIn G V (yAt i) = 5 then
      (nbrsIn G X (yAt i)).image (Fin.castAdd m)
    else if degIn G X (zOf (yAt i)) = 1 then
      {Fin.natAdd N i}
    else
      (nbrsIn G X (yAt i) ∪ nbrsIn G X (zOf (yAt i))).image (Fin.castAdd m)
  dsimp only
  have hHallSpec := findDistinctRepsOrObst_spec L
  cases hHall : findDistinctRepsOrObst L with
  | inl rep =>
    rw [hHall] at hHallSpec
    obtain ⟨hRepInj, hRepMem⟩ := hHallSpec
    dsimp only
    let SwIdx := (univ : Finset (Fin m)).filter (fun i => degIn G V (yAt i) ≠ 5 ∧ rep i ∉ (nbrsIn G X (yAt i)).image (Fin.castAdd m))
    let U_sw := SwIdx.biUnion (fun i => cOf (yAt i))
    have hPW : Set.PairwiseDisjoint (↑SwIdx : Set (Fin m)) (fun i => cOf (yAt i)) := fun i hi j hj hij =>
      hDisjPaths (yAt i) (hyAtMem i) (mem_filter.mp hi).2.1 (yAt j) (hyAtMem j) (mem_filter.mp hj).2.1 (fun e => hij (hyAtInj e))
    have hUsub : U_sw ⊆ H ∪ B := biUnion_subset.mpr fun i hi => (hPathSpec (yAt i) (hyAtMem i) (mem_filter.mp hi).2.1).1.sub
    have hUcl : ∀ a ∈ U_sw, ∀ b ∈ H ∪ B, G.Adj a b → b ∈ U_sw := fun a ha b hb hab => by
      obtain ⟨i, hi, hai⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨i, hi, (hPathSpec (yAt i) (hyAtMem i) (mem_filter.mp hi).2.1).1.closed a hai b hb hab⟩
    have hUbal : (U_sw ∩ B).card = (U_sw ∩ H).card := by
      have hB_eq : U_sw ∩ B = SwIdx.biUnion (fun i => cOf (yAt i) ∩ B) := by
        ext x; simp only [U_sw, mem_inter, mem_biUnion]
        exact ⟨fun ⟨⟨i, hi, hxi⟩, hxB⟩ => ⟨i, hi, hxi, hxB⟩, fun ⟨i, hi, hxi, hxB⟩ => ⟨⟨i, hi, hxi⟩, hxB⟩⟩
      have hH_eq : U_sw ∩ H = SwIdx.biUnion (fun i => cOf (yAt i) ∩ H) := by
        ext x; simp only [U_sw, mem_inter, mem_biUnion]
        exact ⟨fun ⟨⟨i, hi, hxi⟩, hxH⟩ => ⟨i, hi, hxi, hxH⟩, fun ⟨i, hi, hxi, hxH⟩ => ⟨⟨i, hi, hxi⟩, hxH⟩⟩
      rw [hB_eq, hH_eq, card_biUnion (fun i hi j hj hij => Disjoint.mono inter_subset_left inter_subset_left (hPW hi hj hij)),
        card_biUnion (fun i hi j hj hij => Disjoint.mono inter_subset_left inter_subset_left (hPW hi hj hij))]
      exact sum_congr rfl fun i hi => (hPathSpec (yAt i) (hyAtMem i) (mem_filter.mp hi).2.1).1.bal
    have hUmov : ∀ h ∈ U_sw ∩ H, 1 ≤ degIn G S h := fun h hh => by
      obtain ⟨hhU, hhH⟩ := mem_inter.mp hh
      obtain ⟨i, hi, hhi⟩ := mem_biUnion.mp hhU
      exact ((hPathSpec (yAt i) (hyAtMem i) (mem_filter.mp hi).2.1).1.disjMov h (mem_inter.mpr ⟨hhi, hhH⟩)).1
    set H' := (H \ U_sw) ∪ (U_sw ∩ B)
    set B' := (B \ U_sw) ∪ (U_sw ∩ H)
    have hBase' : ThreeAccBase4 G V s S X H' B' := switchBalPaths G hBase hUsub hUcl hUbal hUmov
    have htEx := tryDirectExports4_fn_spec G hBase'
    cases htr : tryDirectExports4_fn G S X H' B' s with
    | some g => rw [htr] at htEx; exact htEx
    | none =>
      rw [htr] at htEx; obtain ⟨hB'hit, hNBX'⟩ := htEx
      dsimp only
      cases hfC5 : CompUtil.findFin (fun c => c ∈ X ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G H' c ∧ 3 ≤ degIn G B' c) with
      | some wc =>
        rcases wc with ⟨c, hcX, h1, h2, h3⟩
        exact elimDeg5Center4_fn_spec G hOre hDeg5 hBase' hB'hit hcX h1 h2 h3
      | none =>
        exfalso
        have hC5X : ∀ c ∈ X, 1 ≤ degIn G S c → 1 ≤ degIn G H' c → ¬ 3 ≤ degIn G B' c := fun c hcX h1 h2 h3 =>
          (CompUtil.findFin_eq_none_iff _).mp hfC5 c ⟨hcX, h1, h2, h3⟩
        have hB'degX : ∀ u ∈ B', 1 ≤ degIn G X u ∧ degIn G X u ≤ 2 := fun u hu => by
          refine ⟨(hB'hit u hu).2.1, ?_⟩
          rcases mem_union.mp hu with h1 | h2
          · exact (hBy u (mem_sdiff.mp h1).1).2.2.1
          · obtain ⟨huU, _⟩ := mem_inter.mp h2
            obtain ⟨i, hi, hui⟩ := mem_biUnion.mp huU
            have hp := (hPathSpec (yAt i) (hyAtMem i) (mem_filter.mp hi).2.1).1
            have huSp := threeAccBase4_degSplit G hBase' u
            have hu4 : degIn G V u ≤ 4 := hp.noLarge u hui
            have hh := hB'hit u hu; omega
        have hDblMap : ∀ u ∈ B', degIn G X u = 2 → ∃ i : Fin m, ∃ x ∈ nbrsIn G X u, rep i = Fin.castAdd m x ∧
            (u = yAt i ∨ (i ∈ SwIdx ∧ u = zOf (yAt i))) := fun u hu huX2 => by
          rcases mem_union.mp hu with h1 | h2
          · obtain ⟨huB, huNU⟩ := mem_sdiff.mp h1
            have huDbl : u ∈ DblX := mem_filter.mpr ⟨huB, huX2⟩
            obtain ⟨k, hk, huk⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr huDbl)
            let i : Fin m := ⟨k, hk⟩
            have hyi : yAt i = u := huk
            have hri := hRepMem i
            by_cases hu5 : degIn G V u = 5
            · simp only [L, hyi, hu5, ↓reduceIte] at hri
              obtain ⟨x, hxN, hrx⟩ := mem_image.mp hri
              exact ⟨i, x, hxN, hrx.symm, Or.inl hyi.symm⟩
            · have hiNotSw : i ∉ SwIdx := fun hi => huNU (mem_biUnion.mpr ⟨i, hi, hyi ▸ (mem_inter.mp (hPathSpec u huDbl hu5).1.yMem).1⟩)
              simp only [SwIdx, mem_filter, mem_univ, true_and, hyi, not_and] at hiNotSw
              obtain ⟨x, hxN, hrx⟩ := mem_image.mp (Classical.not_not.mp (hiNotSw hu5))
              exact ⟨i, x, hxN, hrx.symm, Or.inl hyi.symm⟩
          · obtain ⟨huU, huH⟩ := mem_inter.mp h2
            obtain ⟨i, hi, hui⟩ := mem_biUnion.mp huU
            have hp := (hPathSpec (yAt i) (hyAtMem i) (mem_filter.mp hi).2.1).1
            have huEqZ : u = zOf (yAt i) := by
              by_contra hne
              have h2 := (hp.zUnique.2.2 u (mem_inter.mpr ⟨hui, huH⟩) hne).1
              have h4 := (hp.zUnique.2.2 u (mem_inter.mpr ⟨hui, huH⟩) hne).2
              have hBge2 : 2 ≤ degIn G B u := by
                have hsub : nbrsIn G (cOf (yAt i)) u ⊆ nbrsIn G B u := fun v hv => by
                  obtain ⟨hvC, huv⟩ := (mem_nbrsIn G).mp hv
                  exact (mem_nbrsIn G).mpr ⟨(mem_union.mp (hp.sub hvC)).resolve_left (fun hvH => iH u huH v hvH huv), huv⟩
                have := card_le_card hsub; unfold degIn at h2 ⊢; omega
              have huSp := threeAccBase4_degSplit G hBase u
              have hS1 := (hp.disjMov u (mem_inter.mpr ⟨hui, huH⟩)).1; omega
            have hri := hRepMem i
            have hne5 : degIn G V (yAt i) ≠ 5 := (mem_filter.mp hi).2.1
            have hnotY : rep i ∉ (nbrsIn G X (yAt i)).image (Fin.castAdd m) := (mem_filter.mp hi).2.2
            have hzNe1 : degIn G X (zOf (yAt i)) ≠ 1 := by rw [← huEqZ]; omega
            simp only [L, hne5, hzNe1, ↓reduceIte] at hri
            obtain ⟨x, hxN, hrx⟩ := mem_image.mp hri
            rcases mem_union.mp hxN with hxY | hxZ
            · exact (hnotY (mem_image.mpr ⟨x, hxY, hrx⟩)).elim
            · exact ⟨i, x, huEqZ ▸ hxZ, hrx.symm, Or.inr ⟨hi, huEqZ⟩⟩
        obtain ⟨hKprops, hKpw, hKcov⟩ := componentsOf_spec G (X ∪ B')
        have hExSurplus : ∃ K ∈ componentsOf G (X ∪ B'), (K ∩ X).card < (K ∩ B').card := by
          by_contra hAll; push Not at hAll
          have hsumX : ∑ K ∈ (componentsOf G (X ∪ B')).toFinset, (K ∩ X).card = X.card := by
            have hDisj : Set.PairwiseDisjoint (↑(componentsOf G (X ∪ B')).toFinset : Set (Finset (Fin N))) (fun K => K ∩ X) := by
              intro K1 h1 K2 h2 hne
              obtain ⟨i, hi, hK1⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
              obtain ⟨j, hj, hK2⟩ := List.getElem_of_mem (List.mem_toFinset.mp h2)
              have hij : i ≠ j := fun e => hne (by subst e; exact hK1.symm.trans hK2)
              have hd : Disjoint K1 K2 := by
                rcases lt_or_gt_of_ne hij with hlt | hgt
                · exact hK1 ▸ hK2 ▸ List.pairwise_iff_getElem.mp hKpw i j hi hj hlt
                · exact (hK1 ▸ hK2 ▸ List.pairwise_iff_getElem.mp hKpw j i hj hi hgt).symm
              exact Disjoint.mono inter_subset_left inter_subset_left hd
            rw [← card_biUnion hDisj]
            congr 1; ext x; simp only [mem_biUnion, List.mem_toFinset, mem_inter]
            constructor
            · rintro ⟨_, _, _, hxX⟩; exact hxX
            · intro hxX; obtain ⟨K, hKm, hxK⟩ := (mem_componentsOf_foldr _ x).mp (hKcov.symm ▸ mem_union_left _ hxX)
              exact ⟨K, hKm, hxK, hxX⟩
          have hsumB : ∑ K ∈ (componentsOf G (X ∪ B')).toFinset, (K ∩ B').card = B'.card := by
            have hDisj : Set.PairwiseDisjoint (↑(componentsOf G (X ∪ B')).toFinset : Set (Finset (Fin N))) (fun K => K ∩ B') := by
              intro K1 h1 K2 h2 hne
              obtain ⟨i, hi, hK1⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
              obtain ⟨j, hj, hK2⟩ := List.getElem_of_mem (List.mem_toFinset.mp h2)
              have hij : i ≠ j := fun e => hne (by subst e; exact hK1.symm.trans hK2)
              have hd : Disjoint K1 K2 := by
                rcases lt_or_gt_of_ne hij with hlt | hgt
                · exact hK1 ▸ hK2 ▸ List.pairwise_iff_getElem.mp hKpw i j hi hj hlt
                · exact (hK1 ▸ hK2 ▸ List.pairwise_iff_getElem.mp hKpw j i hj hi hgt).symm
              exact Disjoint.mono inter_subset_left inter_subset_left hd
            rw [← card_biUnion hDisj]
            congr 1; ext x; simp only [mem_biUnion, List.mem_toFinset, mem_inter]
            constructor
            · rintro ⟨_, _, _, hxB⟩; exact hxB
            · intro hxB; obtain ⟨K, hKm, hxK⟩ := (mem_componentsOf_foldr _ x).mp (hKcov.symm ▸ mem_union_right _ hxB)
              exact ⟨K, hKm, hxK, hxB⟩
          have hle : B'.card ≤ X.card := by
            rw [← hsumB, ← hsumX]; exact sum_le_sum fun K hK => hAll K (List.mem_toFinset.mp hK)
          obtain ⟨_, _, _, _, _, dXB', _, _, cX', _, cB', _, _, _, _, _, _⟩ := hBase'
          omega
        obtain ⟨K, hKm, hKsurp⟩ := hExSurplus
        obtain ⟨hKsub, _, hKcl, hKconn⟩ := hKprops K hKm
        obtain ⟨_, _, _, _, _, dXB', _, _, cX', _, cB', _, iX', _, iB', ⟨mx', hmx', hmx'S⟩, _⟩ := hBase'
        by_cases hDeg1 : ∃ u0 ∈ K ∩ B', degIn G X u0 = 1
        · obtain ⟨u0, hu0, hu01⟩ := hDeg1
          set MovX := X.filter (fun x => degIn G S x = 0 ∨ degIn G H' x = 0)
          have hMovXNe : MovX.Nonempty := ⟨mx', mem_filter.mpr ⟨hmx', Or.inl hmx'S⟩⟩
          have hlp := lem_largepath G dXB' iX' iB' (by omega) hB'degX (filter_subset _ _) hMovXNe
            (fun x hx => by
              obtain ⟨hxX, hxNM⟩ := mem_sdiff.mp hx
              change x ∉ X.filter (fun x => degIn G S x = 0 ∨ degIn G H' x = 0) at hxNM
              simp only [mem_filter, hxX, true_and, not_or] at hxNM
              have := hC5X x hxX (by omega) (by omega); omega)
            (fun m hm => by
              obtain ⟨hmX, hmM⟩ := mem_filter.mp hm; rw [cX']; exact hNBX' m hmX hmM)
            hKsub hKcl hKconn (mem_inter.mp hu0).1 (mem_inter.mp hu0).2 hu01
          have hBalK := hlp.2.1; omega
        · push Not at hDeg1
          have hAll2 : ∀ u ∈ K ∩ B', degIn G X u = 2 := fun u hu => by
            have h12 := hB'degX u (mem_inter.mp hu).2; have hne1 := hDeg1 u hu; omega
          let f : Fin N → Fin N := fun u =>
            if hu : u ∈ K ∩ B' then (hDblMap u (mem_inter.mp hu).2 (hAll2 u hu)).choose_spec.choose else u
          have hMaps : ∀ u ∈ K ∩ B', f u ∈ K ∩ X := fun u hu => by
            simp only [f, dite_eq_left hu]
            have hxN := (hDblMap u (mem_inter.mp hu).2 (hAll2 u hu)).choose_spec.choose_spec.1
            obtain ⟨hxX, hux⟩ := (mem_nbrsIn G).mp hxN
            exact mem_inter.mpr ⟨hKcl u (mem_inter.mp hu).1 _ (mem_union_left _ hxX) hux, hxX⟩
          have hInj : Set.InjOn f (↑(K ∩ B') : Set (Fin N)) := by
            intro u1 hu1 u2 hu2 heq
            have hu1' : u1 ∈ K ∩ B' := Finset.mem_coe.mp hu1
            have hu2' : u2 ∈ K ∩ B' := Finset.mem_coe.mp hu2
            dsimp only [f] at heq
            rw [dite_eq_left hu1', dite_eq_left hu2'] at heq
            set i1 := (hDblMap u1 (mem_inter.mp hu1').2 (hAll2 u1 hu1')).choose
            set i2 := (hDblMap u2 (mem_inter.mp hu2').2 (hAll2 u2 hu2')).choose
            have hs1 := (hDblMap u1 (mem_inter.mp hu1').2 (hAll2 u1 hu1')).choose_spec.choose_spec
            have hs2 := (hDblMap u2 (mem_inter.mp hu2').2 (hAll2 u2 hu2')).choose_spec.choose_spec
            have hiEq : i1 = i2 := hRepInj (hs1.2.1.trans ((congrArg (Fin.castAdd m) heq).trans hs2.2.1.symm))
            rcases hs1.2.2 with h1eq | ⟨hSw1, h1eq⟩ <;> rcases hs2.2.2 with h2eq | ⟨hSw2, h2eq⟩
            · exact h1eq.trans ((congrArg yAt hiEq).trans h2eq.symm)
            · exfalso
              have hu1B' := (mem_inter.mp hu1).2
              have hSw1' : i1 ∈ SwIdx := by rw [hiEq]; exact hSw2
              have hyInU : yAt i1 ∈ U_sw := mem_biUnion.mpr ⟨i1, hSw1', (mem_inter.mp (hPathSpec (yAt i1) (hyAtMem i1) (mem_filter.mp hSw1').2.1).1.yMem).1⟩
              rw [h1eq] at hu1B'
              rcases mem_union.mp hu1B' with h1 | h2
              · exact (mem_sdiff.mp h1).2 hyInU
              · exact Finset.disjoint_left.mp dHB (mem_inter.mp h2).2 (mem_filter.mp (hyAtMem i1)).1
            · exfalso
              have hu2B' := (mem_inter.mp hu2).2
              have hSw2' : i2 ∈ SwIdx := by rw [← hiEq]; exact hSw1
              have hyInU : yAt i2 ∈ U_sw := mem_biUnion.mpr ⟨i2, hSw2', (mem_inter.mp (hPathSpec (yAt i2) (hyAtMem i2) (mem_filter.mp hSw2').2.1).1.yMem).1⟩
              rw [h2eq] at hu2B'
              rcases mem_union.mp hu2B' with h1 | h2
              · exact (mem_sdiff.mp h1).2 hyInU
              · exact Finset.disjoint_left.mp dHB (mem_inter.mp h2).2 (mem_filter.mp (hyAtMem i2)).1
            · exact h1eq.trans ((congrArg (fun j => zOf (yAt j)) hiEq).trans h2eq.symm)
          have := card_le_card_of_injOn f hMaps hInj; omega
  | inr Sidx =>
    rw [hHall] at hHallSpec
    have hSlt : (Sidx.biUnion L).card < Sidx.card := hHallSpec
    dsimp only
    set Sreal := Sidx.filter (fun i => ¬ isDummy i)
    set Sdum := Sidx.filter isDummy
    have hRealLt : (Sreal.biUnion L).card < Sreal.card := by
      have hDisjRD : Disjoint (Sreal.biUnion L) (Sdum.image (Fin.natAdd N)) := Finset.disjoint_left.mpr fun a h1 h2 => by
        obtain ⟨i, hi, hai⟩ := mem_biUnion.mp h1
        obtain ⟨j, _, rfl⟩ := mem_image.mp h2
        have hnd : ¬ isDummy i := (mem_filter.mp hi).2
        simp only [L] at hai
        by_cases h5 : degIn G V (yAt i) = 5
        · simp only [h5, ↓reduceIte] at hai; obtain ⟨x, _, hx⟩ := mem_image.mp hai
          have := congrArg Fin.val hx; simp at this; omega
        · have hz1 : degIn G X (zOf (yAt i)) ≠ 1 := fun e => hnd ⟨h5, e⟩
          simp only [h5, hz1, ↓reduceIte] at hai; obtain ⟨x, _, hx⟩ := mem_image.mp hai
          have := congrArg Fin.val hx; simp at this; omega
      have hSubU : Sreal.biUnion L ∪ Sdum.image (Fin.natAdd N) ⊆ Sidx.biUnion L := by
        refine union_subset (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)) ?_
        intro a ha; obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        obtain ⟨hiS, ⟨h5, hz1⟩⟩ := mem_filter.mp hi
        exact mem_biUnion.mpr ⟨i, hiS, by simp [L, h5, hz1]⟩
      have hle := card_le_card hSubU
      rw [card_union_of_disjoint hDisjRD, card_image_of_injective _ (Fin.natAdd_injective m N)] at hle
      have hSp : Sdum.card + Sreal.card = Sidx.card := FourOreTwoPayer.card_filter_split (s := Sidx) (p := isDummy)
      omega
    set F := Sreal.image yAt
    set FL := defFL G V F
    set F4 := defF4 G V F
    have hFsubDbl : F ⊆ DblX := fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hyAtMem i
    have hFsubB : F ⊆ B := Subset.trans hFsubDbl (filter_subset _ _)
    have hFcard : F.card = Sreal.card := card_image_of_injective _ hyAtInj
    have hFpart : FL ∪ F4 = F := by
      ext y; simp only [FL, F4, defFL, defF4, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hyF
        by_cases h5 : degIn G V y = 5
        · exact Or.inl ⟨hyF, h5⟩
        · exact Or.inr ⟨hyF, (hPathSpec y (hFsubDbl hyF) h5).2.1⟩
    set C := defC G V X H B F
    have hCsubX : C ⊆ X := union_subset (biUnion_subset.mpr fun _ _ z hz => ((mem_nbrsIn G).mp hz).1)
      (biUnion_subset.mpr fun _ _ z hz => by rcases mem_union.mp hz with h | h <;> exact ((mem_nbrsIn G).mp h).1)
    have hImageC : C.image (Fin.castAdd m) = Sreal.biUnion L := by
      ext a; simp only [C, defC, defFL, defF4, mem_image, mem_union, mem_biUnion]
      constructor
      · rintro ⟨x, (⟨y, hyL, hxy⟩ | ⟨y, hy4, hxy⟩), rfl⟩
        · obtain ⟨hyF, hy5⟩ := mem_filter.mp hyL
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hyF
          exact ⟨i, hi, by simp only [L, hy5, ↓reduceIte]; exact mem_image.mpr ⟨x, hxy, rfl⟩⟩
        · obtain ⟨hyF, hy4d⟩ := mem_filter.mp hy4
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hyF
          have hnd : ¬ isDummy i := (mem_filter.mp hi).2
          have hne5 : degIn G V (yAt i) ≠ 5 := by omega
          have hz1 : degIn G X (zOf (yAt i)) ≠ 1 := fun e => hnd ⟨hne5, e⟩
          exact ⟨i, hi, by simp only [L, hne5, hz1, ↓reduceIte]; exact mem_image.mpr ⟨x, mem_union.mpr hxy, rfl⟩⟩
      · rintro ⟨i, hi, haL⟩
        have hnd : ¬ isDummy i := (mem_filter.mp hi).2
        by_cases h5 : degIn G V (yAt i) = 5
        · simp only [L, h5, ↓reduceIte] at haL
          obtain ⟨x, hxN, rfl⟩ := mem_image.mp haL
          exact ⟨x, Or.inl ⟨yAt i, mem_filter.mpr ⟨mem_image.mpr ⟨i, hi, rfl⟩, h5⟩, hxN⟩, rfl⟩
        · have hz1 : degIn G X (zOf (yAt i)) ≠ 1 := fun e => hnd ⟨h5, e⟩
          simp only [L, h5, hz1, ↓reduceIte] at haL
          obtain ⟨x, hxN, rfl⟩ := mem_image.mp haL
          exact ⟨x, Or.inr ⟨yAt i, mem_filter.mpr ⟨mem_image.mpr ⟨i, hi, rfl⟩, (hPathSpec (yAt i) (hyAtMem i) h5).2.1⟩, mem_union.mp hxN⟩, rfl⟩
    have hCltF : C.card < F.card := by
      have h1 : C.card = (C.image (Fin.castAdd m)).card := (card_image_of_injective C (Fin.castAdd_injective N m)).symm
      rw [h1, hImageC, hFcard]; exact hRealLt
    have hzDeg2 : ∀ y ∈ F4, degIn G X (zOf y) = 2 := fun y hy => by
      obtain ⟨hyF, hy4d⟩ := mem_filter.mp hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hyF
      have hne5 : degIn G V (yAt i) ≠ 5 := by omega
      have hnd : ¬ isDummy i := (mem_filter.mp hi).2
      have hne1 : degIn G X (zOf (yAt i)) ≠ 1 := fun e => hnd ⟨hne5, e⟩
      have hp := (hPathSpec (yAt i) (hyAtMem i) hne5).1
      have hzSp := threeAccBase4_degSplit G hBase (zOf (yAt i))
      have hz1B : 1 ≤ degIn G B (zOf (yAt i)) := by
        obtain ⟨u, hu⟩ := card_pos.mp (by have := hp.zUnique.1; unfold degIn at this; omega : 0 < (nbrsIn G (cOf (yAt i)) (zOf (yAt i))).card)
        obtain ⟨huC, hzu⟩ := (mem_nbrsIn G).mp hu
        have huB : u ∈ B := (mem_union.mp (hp.sub huC)).resolve_left (fun huH => iH _ (mem_inter.mp hp.zMem).2 u huH hzu)
        exact card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨huB, hzu⟩⟩
      have hS1 := (hp.disjMov _ hp.zMem).1; have hX1 := (hp.disjMov _ hp.zMem).2; have h4 := hp.zUnique.2.1; omega
    have hDisjC4 : ∀ y1 ∈ F4, ∀ y2 ∈ F4, y1 ≠ y2 → Disjoint (cOf y1) (cOf y2) := fun y1 h1 y2 h2 hne =>
      hDisjPaths y1 (hFsubDbl (mem_filter.mp h1).1) (by have := (mem_filter.mp h1).2; omega)
        y2 (hFsubDbl (mem_filter.mp h2).1) (by have := (mem_filter.mp h2).2; omega) hne
    have hzInj4 : ∀ y1 ∈ F4, ∀ y2 ∈ F4, y1 ≠ y2 → zOf y1 ≠ zOf y2 := fun y1 h1 y2 h2 hne e =>
      Finset.disjoint_left.mp (hDisjC4 y1 h1 y2 h2 hne)
        (mem_inter.mp (hPathSpec y1 (hFsubDbl (mem_filter.mp h1).1) (by have := (mem_filter.mp h1).2; omega)).1.zMem).1
        (e ▸ (mem_inter.mp (hPathSpec y2 (hFsubDbl (mem_filter.mp h2).1) (by have := (mem_filter.mp h2).2; omega)).1.zMem).1)
    have hzMissL : ∀ y ∈ F4, ∀ u ∈ V, degIn G V u = 5 → ¬ G.Adj (zOf y) u := fun y hy u huV hu5 hzu => by
      have hp := (hPathSpec y (hFsubDbl (mem_filter.mp hy).1) (by have := (mem_filter.mp hy).2; omega)).1
      have hzSp := threeAccBase4_degSplit G hBase (zOf y)
      have hS1 := (hp.disjMov _ hp.zMem).1
      have hX2 := hzDeg2 y hy
      have hB1 : 1 ≤ degIn G B (zOf y) := by
        obtain ⟨v, hv⟩ := card_pos.mp (by have := hp.zUnique.1; unfold degIn at this; omega : 0 < (nbrsIn G (cOf y) (zOf y)).card)
        obtain ⟨hvC, hzv⟩ := (mem_nbrsIn G).mp hv
        exact card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨(mem_union.mp (hp.sub hvC)).resolve_left (fun hH => iH _ (mem_inter.mp hp.zMem).2 v hH hzv), hzv⟩⟩
      have hzV : zOf y ∈ V := hU ▸ mem_union_left _ (mem_union_right _ (mem_inter.mp hp.zMem).2)
      have ho := hOre (zOf y) hzV u huV hzu; omega
    let wt : Fin N → ℕ := defWt G V H B F
    have hSumEq : ∑ x ∈ C, wt x = 4 * F.card := by
      have h1 : ∑ x ∈ C, (FL.filter (fun y => G.Adj x y)).card = ∑ y ∈ FL, (C.filter (fun x => G.Adj x y)).card := by
        simp only [card_filter]; rw [sum_comm]
      have h2 : ∑ x ∈ C, (F4.filter (fun y => G.Adj x y)).card = ∑ y ∈ F4, (C.filter (fun x => G.Adj x y)).card := by
        simp only [card_filter]; rw [sum_comm]
      have h3 : ∑ x ∈ C, (F4.filter (fun y => G.Adj x (zOf y))).card = ∑ y ∈ F4, (C.filter (fun x => G.Adj x (zOf y))).card := by
        simp only [card_filter]; rw [sum_comm]
      have hL2 : ∀ y ∈ FL, (C.filter (fun x => G.Adj x y)).card = 2 := fun y hy => by
        have hEq : C.filter (fun x => G.Adj x y) = nbrsIn G X y := by
          ext x; simp only [mem_filter, mem_nbrsIn]
          exact ⟨fun ⟨hxC, hxy⟩ => ⟨hCsubX hxC, hxy.symm⟩,
            fun ⟨hxX, hyx⟩ => ⟨mem_union_left _ (mem_biUnion.mpr ⟨y, hy, (mem_nbrsIn G).mpr ⟨hxX, hyx⟩⟩), hyx.symm⟩⟩
        rw [hEq]; exact (mem_filter.mp (hFsubDbl (mem_filter.mp hy).1)).2
      have h42a : ∀ y ∈ F4, (C.filter (fun x => G.Adj x y)).card = 2 := fun y hy => by
        have hEq : C.filter (fun x => G.Adj x y) = nbrsIn G X y := by
          ext x; simp only [mem_filter, mem_nbrsIn]
          exact ⟨fun ⟨hxC, hxy⟩ => ⟨hCsubX hxC, hxy.symm⟩,
            fun ⟨hxX, hyx⟩ => ⟨mem_union_right _ (mem_biUnion.mpr ⟨y, hy, mem_union_left _ ((mem_nbrsIn G).mpr ⟨hxX, hyx⟩)⟩), hyx.symm⟩⟩
        rw [hEq]; exact (mem_filter.mp (hFsubDbl (mem_filter.mp hy).1)).2
      have h42b : ∀ y ∈ F4, (C.filter (fun x => G.Adj x (zOf y))).card = 2 := fun y hy => by
        have hEq : C.filter (fun x => G.Adj x (zOf y)) = nbrsIn G X (zOf y) := by
          ext x; simp only [mem_filter, mem_nbrsIn]
          exact ⟨fun ⟨hxC, hxz⟩ => ⟨hCsubX hxC, hxz.symm⟩,
            fun ⟨hxX, hzx⟩ => ⟨mem_union_right _ (mem_biUnion.mpr ⟨y, hy, mem_union_right _ ((mem_nbrsIn G).mpr ⟨hxX, hzx⟩)⟩), hzx.symm⟩⟩
        rw [hEq]; exact hzDeg2 y hy
      have hDisjLF : Disjoint FL F4 := Finset.disjoint_left.mpr fun y h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hFsum : FL.card + F4.card = F.card := by rw [← card_union_of_disjoint hDisjLF, hFpart]
      calc ∑ x ∈ C, wt x
          = ∑ x ∈ C, (2 * (FL.filter (fun y => G.Adj x y)).card + (F4.filter (fun y => G.Adj x y)).card) +
              ∑ x ∈ C, (F4.filter (fun y => G.Adj x (zOf y))).card := sum_add_distrib
        _ = 2 * (∑ x ∈ C, (FL.filter (fun y => G.Adj x y)).card) +
              (∑ x ∈ C, (F4.filter (fun y => G.Adj x y)).card) +
              (∑ x ∈ C, (F4.filter (fun y => G.Adj x (zOf y))).card) := by rw [sum_add_distrib, ← mul_sum]
        _ = 2 * (∑ y ∈ FL, 2) + (∑ y ∈ F4, 2) + (∑ y ∈ F4, 2) := by
            rw [h1, h2, h3, sum_congr rfl hL2, sum_congr rfl h42a, sum_congr rfl h42b]
        _ = 4 * F.card := by simp [sum_const, smul_eq_mul]; omega
    have hContribBound : ∀ x ∈ C,
        (FL.filter (fun y => G.Adj x y)).card + (F4.filter (fun y => G.Adj x y)).card ≤ degIn G B x ∧
        (F4.filter (fun y => G.Adj x (zOf y))).card ≤ degIn G H x := fun x _ => by
      constructor
      · have hDisj : Disjoint (FL.filter (fun y => G.Adj x y)) (F4.filter (fun y => G.Adj x y)) :=
          Finset.disjoint_left.mpr fun y h1 h2 => by
            have := (mem_filter.mp (mem_filter.mp h1).1).2; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
        have hsub : FL.filter (fun y => G.Adj x y) ∪ F4.filter (fun y => G.Adj x y) ⊆ nbrsIn G B x :=
          union_subset (fun y hy => (mem_nbrsIn G).mpr ⟨hFsubB (mem_filter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩)
            (fun y hy => (mem_nbrsIn G).mpr ⟨hFsubB (mem_filter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩)
        have := card_le_card hsub; rw [card_union_of_disjoint hDisj] at this; exact this
      · refine card_le_card_of_injOn zOf (fun y hy => ?_) (fun y1 h1 y2 h2 e => by
          by_contra hne; exact hzInj4 y1 (mem_filter.mp h1).1 y2 (mem_filter.mp h2).1 hne e)
        obtain ⟨hy4, hxz⟩ := mem_filter.mp hy
        have hp := (hPathSpec y (hFsubDbl (mem_filter.mp hy4).1) (by have := (mem_filter.mp hy4).2; omega)).1
        exact (mem_nbrsIn G).mpr ⟨(mem_inter.mp hp.zMem).2, hxz⟩
    have hWtBound : ∀ x ∈ C, wt x ≤ 6 ∧
        (5 ≤ wt x → degIn G V x = 3 ∧ degIn G S x = 0 ∧
          (wt x = 6 → (FL.filter (fun y => G.Adj x y)).card = 3 ∧ degIn G H x = 0) ∧
          (wt x = 5 → (FL.filter (fun y => G.Adj x y)).card = 2 ∧
            (degIn G H x = 0 ∨ ∃ y ∈ F4, G.Adj x (zOf y) ∧ nbrsIn G H x = {zOf y} ∧
              ∀ u ∈ cOf y ∩ B, ¬ G.Adj x u))) ∧
        ((∃ y ∈ FL, G.Adj x y) → 1 ≤ degIn G S x → 1 ≤ degIn G H x → wt x ≤ 3 ∧ degIn G B x = 1) := by
      intro x hxC
      have hxX : x ∈ X := hCsubX hxC
      have hxV : x ∈ V := hU ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ hxX))
      have ⟨hB_le, hH_le⟩ := hContribBound x hxC
      have hxSp := threeAccBase4_degSplit G hBase x
      have hwt_x : wt x = 2 * (FL.filter (fun y => G.Adj x y)).card +
          (F4.filter (fun y => G.Adj x y)).card +
          (F4.filter (fun y => G.Adj x (zOf y))).card := rfl
      by_cases hexL : ∃ y ∈ FL, G.Adj x y
      · obtain ⟨yL, hyLF, hxyL⟩ := hexL
        have hyLV : yL ∈ V := hU ▸ mem_union_right _ (hFsubB (mem_filter.mp hyLF).1)
        have hx3 : degIn G V x ≤ 3 := by have := hOre x hxV yL hyLV hxyL; have := (mem_filter.mp hyLF).2; omega
        refine ⟨by omega, fun h5 => ?_, fun _ hS1 hH1 => ⟨by omega, by
          have : 1 ≤ degIn G B x := card_pos.mpr ⟨yL, (mem_nbrsIn G).mpr ⟨hFsubB (mem_filter.mp hyLF).1, hxyL⟩⟩; omega⟩⟩
        have hxV3 : degIn G V x = 3 := by omega
        have hxS0 : degIn G S x = 0 := by omega
        refine ⟨hxV3, hxS0, fun h6 => ⟨by omega, by omega⟩, fun h5eq => ?_⟩
        refine ⟨by omega, ?_⟩
        by_cases hxH0 : degIn G H x = 0
        · exact Or.inl hxH0
        · right
          have hF4z1 : (F4.filter (fun y => G.Adj x (zOf y))).card = 1 := by omega
          have hxH1 : degIn G H x = 1 := by omega
          obtain ⟨y, hyM⟩ := card_pos.mp (by omega : 0 < (F4.filter (fun y => G.Adj x (zOf y))).card)
          obtain ⟨hy4, hxz⟩ := mem_filter.mp hyM
          have hp := (hPathSpec y (hFsubDbl (mem_filter.mp hy4).1) (by have := (mem_filter.mp hy4).2; omega)).1
          have hHz : nbrsIn G H x = {zOf y} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨(mem_inter.mp hp.zMem).2, hxz⟩))
              (by rw [card_singleton]; unfold degIn at hxH1; omega)).symm
          have hB2 : degIn G B x = 2 := by omega
          have hFL2 : (FL.filter (fun y => G.Adj x y)).card = 2 := by omega
          have hNbrBeq : nbrsIn G B x = FL.filter (fun y => G.Adj x y) :=
            (eq_of_subset_of_card_le (fun u hu => (mem_nbrsIn G).mpr ⟨hFsubB (mem_filter.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩)
              (by change degIn G B x ≤ (FL.filter (fun y => G.Adj x y)).card; omega)).symm
          refine ⟨y, hy4, hxz, hHz, fun u hu hxu => ?_⟩
          have huFL : u ∈ FL.filter (fun y => G.Adj x y) := hNbrBeq ▸ (mem_nbrsIn G).mpr ⟨(mem_inter.mp hu).2, hxu⟩
          have hu5 := (mem_filter.mp (mem_filter.mp huFL).1).2
          have hu4 := hp.noLarge u (mem_inter.mp hu).1; omega
      · have hFL0 : (FL.filter (fun y => G.Adj x y)).card = 0 := by
          rw [card_eq_zero]; ext y; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hy hxy; exact hexL ⟨y, hy, hxy⟩
        have hWtLe4 : wt x ≤ 4 := by
          by_cases hex4 : (F4.filter (fun y => G.Adj x y)).Nonempty ∨ (F4.filter (fun y => G.Adj x (zOf y))).Nonempty
          · have hx4 : degIn G V x ≤ 4 := by
              rcases hex4 with ⟨y, hy⟩ | ⟨y, hy⟩
              · obtain ⟨hy4, hxy⟩ := mem_filter.mp hy
                have := hOre x hxV y (hU ▸ mem_union_right _ (hFsubB (mem_filter.mp hy4).1)) hxy
                have := (mem_filter.mp hy4).2; omega
              · obtain ⟨hy4, hxz⟩ := mem_filter.mp hy
                have hp := (hPathSpec y (hFsubDbl (mem_filter.mp hy4).1) (by have := (mem_filter.mp hy4).2; omega)).1
                have hzV : zOf y ∈ V := hU ▸ mem_union_left _ (mem_union_right _ (mem_inter.mp hp.zMem).2)
                have hz4 : degIn G V (zOf y) = 4 := by
                  have hzSp := threeAccBase4_degSplit G hBase (zOf y)
                  have hS1 := (hp.disjMov _ hp.zMem).1; have hX2 := hzDeg2 y hy4
                  have hB1 : 1 ≤ degIn G B (zOf y) := by
                    obtain ⟨v, hv⟩ := card_pos.mp (by have := hp.zUnique.1; unfold degIn at this; omega : 0 < (nbrsIn G (cOf y) (zOf y)).card)
                    obtain ⟨hvC, hzv⟩ := (mem_nbrsIn G).mp hv
                    exact card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨(mem_union.mp (hp.sub hvC)).resolve_left (fun hH => iH _ (mem_inter.mp hp.zMem).2 v hH hzv), hzv⟩⟩
                  have hle4 := hp.zUnique.2.1; omega
                have := hOre x hxV (zOf y) hzV hxz; omega
            omega
          · push Not at hex4
            have h1 : (F4.filter (fun y => G.Adj x y)).card = 0 := card_eq_zero.mpr hex4.1
            have h2 : (F4.filter (fun y => G.Adj x (zOf y))).card = 0 := card_eq_zero.mpr hex4.2
            omega
        exact ⟨by omega, fun h5 => by omega, fun h => (hexL h).elim⟩
    exact ⟨⟨F, C, FL, F4, zOf, cOf, hFsubB, hCsubX, rfl, rfl, hFpart,
      fun y hy => ⟨(mem_filter.mp (hFsubDbl (mem_filter.mp hy).1)).2, fun x hx => mem_union_left _ (mem_biUnion.mpr ⟨y, hy, hx⟩)⟩,
      fun y hy => ⟨(hPathSpec y (hFsubDbl (mem_filter.mp hy).1) (by have := (mem_filter.mp hy).2; omega)).1,
        (mem_filter.mp (hFsubDbl (mem_filter.mp hy).1)).2, hzDeg2 y hy,
        fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨y, hy, mem_union_left _ hx⟩),
        fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨y, hy, mem_union_right _ hx⟩)⟩,
      hDisjC4, hzInj4, hzMissL, wt, fun _ => rfl, by omega,
      fun x hx => (hWtBound x hx).1, fun x hx h5 => (hWtBound x hx).2.1 h5, fun x hx => (hWtBound x hx).2.2⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Part 3: Preparation & Three Applications (`X, H, X`) → `K_{3,5}` Contradiction (`solveThreeAccFourOre`) -/

/-- Computable single-path switch preparing a positive vertex `x` (`5 ≤ wt x`) to miss `H'`. -/
def preparePos4_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V H B F : Finset (Fin N)) (x : Fin N) : Finset (Fin N) × Finset (Fin N) :=
  if degIn G H x = 0 then (H, B)
  else
    match CompUtil.findFin (fun y => y ∈ defF4 G V F ∧ G.Adj x (zOf_fn G H B y)) with
    | some ⟨y, _⟩ =>
        let C := cOf_fn G H B y
        ((H \ C) ∪ (C ∩ B), (B \ C) ∪ (C ∩ H))
    | none => (H, B)

/-- Prepare a positive vertex `x ∈ C` (`5 ≤ df.wt x`) to miss `H'` by switching at most ONE
balanced path `df.cOf y` in `H ∪ B` (preserving `S, X`, EVERY large vertex in `B`, and EVERY
neighborhood of EVERY large vertex in `V`!). -/
private lemma preparePos4_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B F : Finset (Fin N)} {s : ℕ}
    (hOre : HasOreOn G V 8) (_hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hCl : CleanThreeAcc4 G V s S X H B)
    (df : Deficient4 G V S X H B)
    (_hF : df.F = F) (hF4 : df.F4 = defF4 G V F)
    (hZ : df.zOf = zOf_fn G H B) (hC : df.cOf = cOf_fn G H B)
    {x : Fin N} (hxC : x ∈ df.C) (hxPos : 5 ≤ df.wt x) :
    let H' := (preparePos4_fn G V H B F x).1
    let B' := (preparePos4_fn G V H B F x).2
    ThreeAccBase4 G V s S X H' B' ∧
    degIn G H' x = 0 ∧
    (∀ u ∈ B, degIn G V u = 5 → u ∈ B') ∧
    (∀ u ∈ B', degIn G V u = 5 → u ∈ B) ∧
    (∀ u ∈ V, degIn G V u = 5 → nbrsIn G H' u = nbrsIn G H u) ∧
    (∀ a ∈ V, (∃ y ∈ B, degIn G V y = 5 ∧ G.Adj a y) → (a ∈ H ↔ a ∈ H')) := by
  have ⟨_, _, h6, h5⟩ := df.posSpec x hxC hxPos
  have hle6 := df.wtLe6 x hxC
  unfold preparePos4_fn
  by_cases hxH0 : degIn G H x = 0
  · dsimp only
    rw [ite_eq_left hxH0]
    exact ⟨hCl.1, hxH0, fun _ hu _ => hu, fun _ hu _ => hu, fun _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩
  · dsimp only
    rw [ite_eq_right hxH0]
    have h5eq : df.wt x = 5 := by by_contra hne; exact hxH0 (h6 (by omega)).2
    rcases (h5 h5eq).2 with h0 | ⟨y0, hy04, hxz0, hHz0, hNoB0⟩
    · exact (hxH0 h0).elim
    · cases hfY : CompUtil.findFin (fun y => y ∈ defF4 G V F ∧ G.Adj x (zOf_fn G H B y)) with
      | none =>
        exact ((CompUtil.findFin_eq_none_iff _).mp hfY y0 ⟨hF4 ▸ hy04, hZ ▸ hxz0⟩).elim
      | some wy =>
        rcases wy with ⟨y, hy4', hxz'⟩
        dsimp only
        have hy4 : y ∈ df.F4 := hF4.symm ▸ hy4'
        have hxz : G.Adj x (df.zOf y) := hZ.symm ▸ hxz'
        have hpy := (df.ySpec4 y hy4).1
        have hzEq : df.zOf y = df.zOf y0 :=
          mem_singleton.mp (hHz0 ▸ (mem_nbrsIn G).mpr ⟨(mem_inter.mp hpy.zMem).2, hxz⟩)
        have hyEq : y = y0 := by
          by_contra hne; exact df.zInj y hy4 y0 hy04 hne hzEq
        subst y0
        have hCeq : cOf_fn G H B y = df.cOf y := congrFun hC.symm y
        rw [hCeq]
        set C := df.cOf y
        set H' := (H \ C) ∪ (C ∩ B)
        set B' := (B \ C) ∪ (C ∩ H)
        have hBase' := switchBalPaths G hCl.1 hpy.sub hpy.closed hpy.bal (fun h hh => (hpy.disjMov h hh).1)
        have hxH'0 : degIn G H' x = 0 := by
          rw [degIn, card_eq_zero]; ext u; simp only [H', mem_nbrsIn, mem_union, mem_sdiff, mem_inter, notMem_empty, iff_false, not_and]
          rintro (⟨huH, huNC⟩ | ⟨huC, huB⟩) hxu
          · have huEqZ : u = df.zOf y := mem_singleton.mp (hHz0 ▸ (mem_nbrsIn G).mpr ⟨huH, hxu⟩)
            exact huNC (huEqZ ▸ (mem_inter.mp hpy.zMem).1)
          · exact hNoB0 u (mem_inter.mpr ⟨huC, huB⟩) hxu
        have hNoLargeInC : ∀ u ∈ C, degIn G V u ≠ 5 := fun u hu => by have := hpy.noLarge u hu; omega
        have hNoLargeNbrInCH : ∀ u ∈ C ∩ H, ∀ v ∈ V, degIn G V v = 5 → ¬ G.Adj u v := fun u hu v hvV hv5 huv => by
          by_cases huz : u = df.zOf y
          · exact df.zMissL y hy04 v hvV hv5 (huz ▸ huv)
          · have h4 := (hpy.zUnique.2.2 u hu huz).2
            have huV : u ∈ V := hCl.1.1 ▸ mem_union_left _ (mem_union_right _ (mem_inter.mp hu).2)
            have := hOre u huV v hvV huv; omega
        have hNoLargeNbrInCB : ∀ u ∈ C ∩ B, ∀ v ∈ V, degIn G V v = 5 → ¬ G.Adj u v := fun u hu v hvV hv5 huv => by
          have hu4 : degIn G V u = 4 := by
            by_cases huy : u = y
            · have hy4'' : y ∈ df.F.filter (fun y => degIn G V y = 4) := df.F4def ▸ hy04
              exact huy ▸ (mem_filter.mp hy4'').2
            · exact (hpy.yUnique u hu huy).2.1
          have huV : u ∈ V := hCl.1.1 ▸ mem_union_right _ (mem_inter.mp hu).2
          have := hOre u huV v hvV huv; omega
        refine ⟨hBase', hxH'0,
          fun u hu hu5 => mem_union_left _ (mem_sdiff.mpr ⟨hu, fun hC => hNoLargeInC u hC hu5⟩),
          fun u hu hu5 => by rcases mem_union.mp hu with h1 | h2; exact (mem_sdiff.mp h1).1; exact (hNoLargeInC u (mem_inter.mp h2).1 hu5).elim,
          fun u huV hu5 => by
            ext v; simp only [H', mem_nbrsIn, mem_union, mem_sdiff, mem_inter]
            constructor
            · rintro ⟨⟨hvH, _⟩ | ⟨hvC, hvB⟩, huv⟩
              · exact ⟨hvH, huv⟩
              · exact (hNoLargeNbrInCB v (mem_inter.mpr ⟨hvC, hvB⟩) u huV hu5 huv.symm).elim
            · rintro ⟨hvH, huv⟩
              exact ⟨Or.inl ⟨hvH, fun hvC => hNoLargeNbrInCH v (mem_inter.mpr ⟨hvC, hvH⟩) u huV hu5 huv.symm⟩, huv⟩,
          fun a _ ⟨yL, hyLB, hyL5, hayL⟩ => by
            have hyLV : yL ∈ V := hCl.1.1 ▸ mem_union_right _ hyLB
            simp only [H', mem_union, mem_sdiff, mem_inter]
            constructor
            · intro haH; exact Or.inl ⟨haH, fun haC => hNoLargeNbrInCH a (mem_inter.mpr ⟨haC, haH⟩) yL hyLV hyL5 hayL⟩
            · rintro (⟨haH, _⟩ | ⟨haC, haB⟩); exact haH
              exact (hNoLargeNbrInCB a (mem_inter.mpr ⟨haC, haB⟩) yL hyLV hyL5 hayL).elim⟩

/-- Computable pair-finish assembly helper for `solveThreeAccFourOre_fn`. -/
def finishPair4_fn (S X H B : Finset (Fin N)) (y0 x1 x2 w : Fin N) : Fin N → Fin 4 :=
  equalFourPartsFn (insert x1 S) (insert w (insert y0 ((X.erase x1).erase x2)))
    (insert x2 (H.erase w)) (B.erase y0)

private lemma finishPair4_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} {s : ℕ} {y0 x1 x2 w : Fin N}
    (hB : ThreeAccBase4 G V s S X H B)
    (hy0 : y0 ∈ B) (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (h12 : x1 ≠ x2)
    (hNbr : nbrsIn G X y0 = {x1, x2})
    (hx1S : degIn G S x1 = 0) (hx2H : degIn G H x2 = 0)
    (hwH : w ∈ H) (hwX : degIn G X w = 0) (hwy0 : ¬ G.Adj w y0) :
    IsEqualOn G V 4 (finishPair4_fn S X H B y0 x1 x2 w) := by
  obtain ⟨hU, dSX, dSH, dSB, dXH, dXB, dHB, cS, cX, cH, cB, iS, iX, iH, iB, _, _⟩ := hB
  have hx1NS : x1 ∉ S := Finset.disjoint_right.mp dSX hx1
  have hx2NH : x2 ∉ H.erase w := fun h => Finset.disjoint_left.mp dXH hx2 (mem_of_mem_erase h)
  have hy0NX : y0 ∉ (X.erase x1).erase x2 := fun h => Finset.disjoint_left.mp dXB (mem_of_mem_erase (mem_of_mem_erase h)) hy0
  have hwNX : w ∉ insert y0 ((X.erase x1).erase x2) := fun h => by
    rcases mem_insert.mp h with h1 | h2
    · exact Finset.disjoint_left.mp dHB hwH (h1 ▸ hy0)
    · exact Finset.disjoint_right.mp dXH hwH (mem_of_mem_erase (mem_of_mem_erase h2))
  have hy0NoRest : ∀ z ∈ (X.erase x1).erase x2, ¬ G.Adj y0 z := fun z hz hyz => by
    have hzIn : z ∈ ({x1, x2} : Finset (Fin N)) := hNbr ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase (mem_of_mem_erase hz), hyz⟩
    rcases mem_insert.mp hzIn with rfl | h2
    · exact (mem_erase.mp (mem_of_mem_erase hz)).1 rfl
    · exact (mem_erase.mp hz).1 (mem_singleton.mp h2)
  refine equalFourPartsFn_spec G (s := s) (A0 := insert x1 S) (A1 := insert w (insert y0 ((X.erase x1).erase x2)))
    (A2 := insert x2 (H.erase w)) (A3 := B.erase y0) ?_
    (Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | h2'
      · exact Finset.disjoint_left.mp dXH hx1 hwH
      · rcases mem_insert.mp h2' with rfl | hX
        · exact Finset.disjoint_left.mp dXB hx1 hy0
        · exact (mem_erase.mp (mem_of_mem_erase hX)).1 rfl
      · exact Finset.disjoint_left.mp dSH hS hwH
      · rcases mem_insert.mp h2' with rfl | hX
        · exact Finset.disjoint_left.mp dSB hS hy0
        · exact Finset.disjoint_left.mp dSX hS (mem_of_mem_erase (mem_of_mem_erase hX)))
    (Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases mem_insert.mp h1 with rfl | hS <;> rcases mem_insert.mp h2 with rfl | hH
      · exact h12 rfl
      · exact Finset.disjoint_left.mp dXH hx1 (mem_of_mem_erase hH)
      · exact Finset.disjoint_left.mp dSX hS hx2
      · exact Finset.disjoint_left.mp dSH hS (mem_of_mem_erase hH))
    (Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases mem_insert.mp h1 with rfl | hS
      · exact Finset.disjoint_left.mp dXB hx1 (mem_of_mem_erase h2)
      · exact Finset.disjoint_left.mp dSB hS (mem_of_mem_erase h2))
    (Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | hH
      · exact Finset.disjoint_right.mp dXH hwH hx2
      · exact (mem_erase.mp hH).1 rfl
      · rcases mem_insert.mp h1' with rfl | hX
        · exact Finset.disjoint_right.mp dXB hy0 hx2
        · exact (mem_erase.mp hX).1 rfl
      · rcases mem_insert.mp h1' with rfl | hX
        · exact Finset.disjoint_right.mp dHB hy0 (mem_of_mem_erase hH)
        · exact Finset.disjoint_left.mp dXH (mem_of_mem_erase (mem_of_mem_erase hX)) (mem_of_mem_erase hH))
    (Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases mem_insert.mp h1 with rfl | h1'
      · exact Finset.disjoint_left.mp dHB hwH (mem_of_mem_erase h2)
      · rcases mem_insert.mp h1' with rfl | hX
        · exact (mem_erase.mp h2).1 rfl
        · exact Finset.disjoint_left.mp dXB (mem_of_mem_erase (mem_of_mem_erase hX)) (mem_of_mem_erase h2))
    (Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases mem_insert.mp h1 with rfl | hH
      · exact Finset.disjoint_left.mp dXB hx2 (mem_of_mem_erase h2)
      · exact Finset.disjoint_left.mp dHB (mem_of_mem_erase hH) (mem_of_mem_erase h2))
    (fun a ha b hb hab => by
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact G.loopless.irrefl _ hab
      · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hx1S; omega
      · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hx1S; omega
      · exact iS a ha' b hb' hab)
    (fun a ha b hb hab => by
      rcases mem_insert.mp ha with rfl | ha1 <;> rcases mem_insert.mp hb with rfl | hb1
      · exact G.loopless.irrefl _ hab
      · rcases mem_insert.mp hb1 with rfl | hb2; exact hwy0 hab
        have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase (mem_of_mem_erase hb2), hab⟩⟩; unfold degIn at hwX; omega
      · rcases mem_insert.mp ha1 with rfl | ha2; exact hwy0 hab.symm
        have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase (mem_of_mem_erase ha2), hab.symm⟩⟩; unfold degIn at hwX; omega
      · rcases mem_insert.mp ha1 with rfl | ha2 <;> rcases mem_insert.mp hb1 with rfl | hb2
        · exact G.loopless.irrefl _ hab
        · exact hy0NoRest b hb2 hab
        · exact hy0NoRest a ha2 hab.symm
        · exact iX a (mem_of_mem_erase (mem_of_mem_erase ha2)) b (mem_of_mem_erase (mem_of_mem_erase hb2)) hab)
    (fun a ha b hb hab => by
      rcases mem_insert.mp ha with hax2 | ha' <;> rcases mem_insert.mp hb with hbx2 | hb'
      · rw [hax2, hbx2] at hab; exact G.loopless.irrefl _ hab
      · rw [hax2] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hb', hab⟩⟩; unfold degIn at hx2H; omega
      · rw [hbx2] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase ha', hab.symm⟩⟩; unfold degIn at hx2H; omega
      · exact iH a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
    (fun a ha b hb => iB a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    (by rw [card_insert_of_notMem hx1NS]; exact cS)
    (by have hXge2 : 2 ≤ X.card := one_lt_card.mpr ⟨x1, hx1, x2, hx2, h12⟩
        rw [card_insert_of_notMem hwNX, card_insert_of_notMem hy0NX, card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hx2⟩), card_erase_of_mem hx1]; omega)
    (by rw [card_insert_of_notMem hx2NH, card_erase_of_mem hwH, cH]; omega)
    (by rw [card_erase_of_mem hy0, cB]; omega)
  · rw [← hU]; ext z; simp only [mem_union, mem_insert, mem_erase]
    by_cases hz1 : z = x1; · subst z; simp [hx1]
    · by_cases hz2 : z = x2; · subst z; simp [hx2]
      · by_cases hzw : z = w; · subst z; simp [hwH]
        · by_cases hzy : z = y0; · subst z; simp [hy0]
          · simp [hz1, hz2, hzw, hzy]

def buildSplit4_fn (S0 I : Finset (Fin N)) (x1 x2 w1 w2 v y2 : Fin N)
    (R1 R2 R3 : Finset (Fin N)) : Fin N → Fin 4 :=
  equalFourPartsFn (insert x1 (insert x2 (S0.erase v))) (insert v (insert y2 R1))
    (insert w1 (insert w2 R2)) ((I.erase y2) ∪ R3)

def cleanOrExit4_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S X H B : Finset (Fin N)) (s : ℕ) : Option (Fin N → Fin 4) :=
  match tryDirectExports4_fn G S X H B s with
  | some g => some g
  | none =>
  match tryDirectExports4_fn G S H X B s with
  | some g => some g
  | none =>
  match CompUtil.findFin (fun c => c ∈ X ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G H c ∧ 3 ≤ degIn G B c) with
  | some ⟨c, _⟩ => some (elimDeg5Center4_fn G S X H B c)
  | none =>
  match CompUtil.findFin (fun c => c ∈ H ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G X c ∧ 3 ≤ degIn G B c) with
  | some ⟨c, _⟩ => some (elimDeg5Center4_fn G S H X B c)
  | none => none

private lemma cleanOrExit4_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} {s : ℕ}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hBase : ThreeAccBase4 G V s S X H B)
    (hL : ∀ y ∈ B, degIn G V y = 5 → degIn G X y = 2 ∧ degIn G H y = 2 ∧ degIn G S y = 1) :
    match cleanOrExit4_fn G S X H B s with
    | some g => IsEqualOn G V 4 g
    | none => CleanThreeAcc4 G V s S X H B := by
  unfold cleanOrExit4_fn
  have ht1 := tryDirectExports4_fn_spec G hBase
  cases he1 : tryDirectExports4_fn G S X H B s with
  | some g => rw [he1] at ht1; exact ht1
  | none =>
    rw [he1] at ht1; obtain ⟨hBhit, hNBX⟩ := ht1
    dsimp only
    have ht2 := tryDirectExports4_fn_spec G (threeAccBase4_swap G hBase)
    cases he2 : tryDirectExports4_fn G S H X B s with
    | some g => rw [he2] at ht2; exact ht2
    | none =>
      rw [he2] at ht2; obtain ⟨_, hNBH⟩ := ht2
      dsimp only
      cases hfX : CompUtil.findFin (fun c => c ∈ X ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G H c ∧ 3 ≤ degIn G B c) with
      | some wc =>
        rcases wc with ⟨c, hcX, h1, h2, h3⟩
        exact elimDeg5Center4_fn_spec G hOre hDeg5 hBase hBhit hcX h1 h2 h3
      | none =>
        dsimp only
        cases hfH : CompUtil.findFin (fun c => c ∈ H ∧ 1 ≤ degIn G S c ∧ 1 ≤ degIn G X c ∧ 3 ≤ degIn G B c) with
        | some wc =>
          rcases wc with ⟨c, hcH, h1, h2, h3⟩
          exact elimDeg5Center4_fn_spec G hOre hDeg5 (threeAccBase4_swap G hBase)
            (fun y hy => ⟨(hBhit y hy).1, (hBhit y hy).2.2, (hBhit y hy).2.1⟩) hcH h1 h2 h3
        | none =>
          dsimp only
          refine ⟨hBase, fun y hy => ?_, hL,
            fun x hx h1 h2 => by
              by_contra hlt; exact (CompUtil.findFin_eq_none_iff _).mp hfX x ⟨hx, h1, h2, by omega⟩,
            fun h hh h1 h2 => by
              by_contra hlt; exact (CompUtil.findFin_eq_none_iff _).mp hfH h ⟨hh, h1, h2, by omega⟩,
            hNBX, hNBH⟩
          by_cases hy5 : degIn G V y = 5
          · have ⟨hX2, hH2, hS1⟩ := hL y hy hy5; omega
          · have hsp := threeAccBase4_degSplit G hBase y
            have h5le := hDeg5 y (hBase.1 ▸ mem_union_right _ hy)
            have hh := hBhit y hy; omega

private lemma posProps4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H B : Finset (Fin N)} (df : Deficient4 G V S X H B) :
    let Pos := df.C.filter (fun x => 5 ≤ df.wt x)
    2 ≤ Pos.card ∧
    (Pos.card = 2 → (∀ x ∈ Pos, df.wt x = 6) ∧ (∀ x ∈ df.C \ Pos, df.wt x = 4)) := by
  set Pos := df.C.filter (fun x => 5 ≤ df.wt x)
  have hsplit : ∑ x ∈ df.C, df.wt x = (∑ x ∈ Pos, df.wt x) + (∑ x ∈ df.C \ Pos, df.wt x) :=
    (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
  have hPosLe6 : ∑ x ∈ Pos, df.wt x ≤ 6 * Pos.card := by
    calc ∑ x ∈ Pos, df.wt x ≤ ∑ _x ∈ Pos, 6 := sum_le_sum fun x hx => df.wtLe6 x (mem_filter.mp hx).1
      _ = 6 * Pos.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hRestLe4 : ∑ x ∈ df.C \ Pos, df.wt x ≤ 4 * (df.C \ Pos).card := by
    calc ∑ x ∈ df.C \ Pos, df.wt x ≤ ∑ _x ∈ df.C \ Pos, 4 := sum_le_sum fun x hx => by
          have := (mem_sdiff.mp hx).2; simp only [Pos, mem_filter, (mem_sdiff.mp hx).1, true_and] at this; omega
      _ = 4 * (df.C \ Pos).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hCardSp : Pos.card + (df.C \ Pos).card = df.C.card := by
    have hle : Pos.card ≤ df.C.card := card_le_card (filter_subset _ _)
    have hsd : (df.C \ Pos).card = df.C.card - Pos.card := card_sdiff_of_subset (filter_subset _ _)
    omega
  have hSumGe := df.sumGe
  refine ⟨by omega, fun h2 => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have hle := df.wtLe6 x (mem_filter.mp hx).1
    by_contra hne6
    have h5 : df.wt x ≤ 5 := by omega
    have hlt : ∑ u ∈ Pos, df.wt u ≤ 6 * Pos.card - 1 := by
      rw [← add_sum_erase Pos _ hx]
      have hr : ∑ u ∈ Pos.erase x, df.wt u ≤ 6 * (Pos.erase x).card := by
        calc _ ≤ ∑ _u ∈ Pos.erase x, 6 := sum_le_sum fun u hu => df.wtLe6 u (mem_filter.mp (mem_of_mem_erase hu)).1
          _ = 6 * (Pos.erase x).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      rw [card_erase_of_mem hx] at hr; omega
    omega
  · have hlt4 : df.wt x ≤ 4 := by
      have := (mem_sdiff.mp hx).2; simp only [Pos, mem_filter, (mem_sdiff.mp hx).1, true_and] at this; omega
    by_contra hne4
    have h3 : df.wt x ≤ 3 := by omega
    have hpos : 1 ≤ (df.C \ Pos).card := card_pos.mpr ⟨x, hx⟩
    have hlt : ∑ u ∈ df.C \ Pos, df.wt u ≤ 4 * (df.C \ Pos).card - 1 := by
      rw [← add_sum_erase (df.C \ Pos) _ hx]
      have hr : ∑ u ∈ (df.C \ Pos).erase x, df.wt u ≤ 4 * ((df.C \ Pos).erase x).card := by
        calc _ ≤ ∑ _u ∈ (df.C \ Pos).erase x, 4 := sum_le_sum fun u hu => by
              have hm := (mem_sdiff.mp (mem_of_mem_erase hu)).2
              simp only [Pos, mem_filter, (mem_sdiff.mp (mem_of_mem_erase hu)).1, true_and] at hm; omega
          _ = 4 * ((df.C \ Pos).erase x).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      rw [card_erase_of_mem hx] at hr; omega
    omega

/-- Computable Applications 2 & 3 (`H2` then `X1`) after preparing `(H2, B2, y0, xA, xB)`. -/
def solveThreeAccAfterPrep_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S0 X1 H2 B2 : Finset (Fin N)) (s : ℕ) (y0 xA xB : Fin N) : Fin N → Fin 4 :=
  match cleanOrExit4_fn G S0 X1 H2 B2 s with
  | some g => g
  | none =>
  match listOrDeficient4_fn G V S0 H2 X1 B2 s with
  | Sum.inl g => g
  | Sum.inr F2 =>
    let C2 := defC G V H2 X1 B2 F2
    let FL2 := defFL G V F2
    let wt2 := defWt G V X1 B2 F2
    let Pos2 := C2.filter (fun w => 5 ≤ wt2 w)
    match CompUtil.findFin (fun w => w ∈ Pos2 ∧ ¬ G.Adj w y0) with
    | some ⟨w, _⟩ =>
        let p := preparePos4_fn G V X1 B2 F2 w
        finishPair4_fn S0 p.1 H2 p.2 y0 xA xB w
    | none =>
      match CompUtil.findFin2 (fun w1 w2 => w1 ∈ Pos2 ∧ w2 ∈ Pos2 ∧ w1 ≠ w2) with
      | none => fun _ => 0
      | some ⟨(w1, w2), _⟩ =>
        let T1 := FL2.filter (fun y => G.Adj w1 y)
        let T2 := FL2.filter (fun y => G.Adj w2 y)
        match listOrDeficient4_fn G V S0 X1 H2 B2 s with
        | Sum.inl g => g
        | Sum.inr F3 =>
          let C3 := defC G V X1 H2 B2 F3
          let wt3 := defWt G V H2 B2 F3
          let Pos3 := C3.filter (fun x => 5 ≤ wt3 x)
          match CompUtil.findFin2 (fun x y => x ∈ Pos3 ∧ y ∈ T1 ∪ T2 ∧ ¬ G.Adj x y) with
          | some ⟨(x, y), _⟩ =>
              match CompUtil.findFin2 (fun h1 h2 =>
                  h1 ∈ H2 ∧ h2 ∈ H2 ∧ h1 ≠ h2 ∧ nbrsIn G H2 y = {h1, h2} ∧
                  degIn G S0 h1 = 0 ∧ degIn G X1 h2 = 0) with
              | none => fun _ => 0
              | some ⟨(h1, h2), _⟩ =>
                  let p := preparePos4_fn G V H2 B2 F3 x
                  finishPair4_fn S0 p.1 X1 p.2 y h1 h2 x
          | none =>
            match CompUtil.findFin2 (fun x1 x2 => x1 ∈ Pos3 ∧ x2 ∈ Pos3 ∧ x1 ≠ x2) with
            | none => fun _ => 0
            | some ⟨(x1, x2), _⟩ =>
              match CompUtil.findFin3 (fun y1 y2 v =>
                  y1 ∈ T1 ∧ y2 ∈ T1 ∧ v ∈ S0 ∧ G.Adj y1 v ∧ ¬ G.Adj y2 v) with
              | none => fun _ => 0
              | some ⟨(_y1, y2, v), _⟩ =>
                  let RX := X1 \ {x1, x2}
                  let RH := H2 \ {w1, w2}
                  let RB := B2 \ T1
                  if degIn G RX v = 0 then buildSplit4_fn S0 T1 x1 x2 w1 w2 v y2 RX RH RB
                  else if degIn G RH v = 0 then buildSplit4_fn S0 T1 x1 x2 w1 w2 v y2 RH RX RB
                  else buildSplit4_fn S0 T1 x1 x2 w1 w2 v y2 RB RX RH

set_option maxHeartbeats 2500000 in
private lemma solveThreeAccAfterPrep_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 X1 H2 B2 : Finset (Fin N)} {s : ℕ} {y0 xA xB : Fin N}
    (hs : 1 ≤ s) (hAdm : IsAdmissibleOn G V 4) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hBase2 : ThreeAccBase4 G V s S0 X1 H2 B2)
    (hL2 : ∀ y ∈ B2, degIn G V y = 5 → degIn G X1 y = 2 ∧ degIn G H2 y = 2 ∧ degIn G S0 y = 1)
    (hxAX1 : xA ∈ X1) (hxBX1 : xB ∈ X1) (hxAB : xA ≠ xB)
    (hy0B2 : y0 ∈ B2) (hy05 : degIn G V y0 = 5)
    (hy0Nbr2 : nbrsIn G X1 y0 = {xA, xB})
    (hxAS0 : degIn G S0 xA = 0) (hxBH20 : degIn G H2 xB = 0) :
    IsEqualOn G V 4 (solveThreeAccAfterPrep_fn G V S0 X1 H2 B2 s y0 xA xB) := by
  have hOre : HasOreOn G V 8 := hAdm.1
  unfold solveThreeAccAfterPrep_fn
  have hClSpec := cleanOrExit4_fn_spec G hOre hDeg5 hBase2 hL2
  cases hce : cleanOrExit4_fn G S0 X1 H2 B2 s with
  | some g => rw [hce] at hClSpec; exact hClSpec
  | none =>
    rw [hce] at hClSpec
    have hCl2 : CleanThreeAcc4 G V s S0 X1 H2 B2 := hClSpec
    dsimp only
    have hL2Spec := listOrDeficient4_fn_spec G hOre hDeg5 (cleanThreeAcc4_swap G hCl2)
    cases hld2 : listOrDeficient4_fn G V S0 H2 X1 B2 s with
    | inl g => rw [hld2] at hL2Spec; exact hL2Spec
    | inr F2 =>
      rw [hld2] at hL2Spec
      obtain ⟨df2, hF2, hFL2, hF42, hC2, hZ2, hCo2, hWt2⟩ := hL2Spec
      dsimp only
      set Pos2 := (defC G V H2 X1 B2 F2).filter (fun w => 5 ≤ defWt G V X1 B2 F2 w)
      have hPos2EqDf : Pos2 = df2.C.filter (fun w => 5 ≤ df2.wt w) := by rw [hC2, hWt2]
      have ⟨hPos2Ge2', hPos2Eq2'⟩ := posProps4 G df2
      have hPos2Ge2 : 2 ≤ Pos2.card := hPos2EqDf ▸ hPos2Ge2'
      cases hfMissY0 : CompUtil.findFin (fun w => w ∈ Pos2 ∧ ¬ G.Adj w y0) with
      | some ww =>
        rcases ww with ⟨w, hwP, hwy0⟩
        dsimp only
        have hwP' : w ∈ df2.C.filter (fun u => 5 ≤ df2.wt u) := hPos2EqDf ▸ hwP
        obtain ⟨hwC, hwPos⟩ := mem_filter.mp hwP'
        have hPrep := preparePos4_fn_spec G hOre hDeg5 (cleanThreeAcc4_swap G hCl2) df2 hF2 hF42 hZ2 hCo2 hwC hwPos
        obtain ⟨hBase3s, hwX20, hKeepL3, _, hNbrX3, hKeepX3⟩ := hPrep
        set X2 := (preparePos4_fn G V X1 B2 F2 w).1
        set B3 := (preparePos4_fn G V X1 B2 F2 w).2
        have hBase3 := threeAccBase4_swap G hBase3s
        have hxAV : xA ∈ V := hBase2.1 ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ hxAX1))
        have hxBV : xB ∈ V := hBase2.1 ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ hxBX1))
        have hy0V : y0 ∈ V := hBase2.1 ▸ mem_union_right _ hy0B2
        have hxAadj : G.Adj xA y0 := ((mem_nbrsIn G).mp (hy0Nbr2 ▸ mem_insert_self xA {xB})).2.symm
        have hxBadj : G.Adj xB y0 := ((mem_nbrsIn G).mp (hy0Nbr2 ▸ mem_insert_of_mem (mem_singleton_self xB))).2.symm
        have hxAX2 : xA ∈ X2 := (hKeepX3 xA hxAV ⟨y0, hy0B2, hy05, hxAadj⟩).mp hxAX1
        have hxBX2 : xB ∈ X2 := (hKeepX3 xB hxBV ⟨y0, hy0B2, hy05, hxBadj⟩).mp hxBX1
        have hy0Nbr3 : nbrsIn G X2 y0 = {xA, xB} := (hNbrX3 y0 hy0V hy05).trans hy0Nbr2
        exact finishPair4_fn_spec G hBase3 (hKeepL3 y0 hy0B2 hy05) hxAX2 hxBX2 hxAB hy0Nbr3 hxAS0 hxBH20 (df2.Csub hwC) hwX20 hwy0
      | none =>
        dsimp only
        have hMissY0 : ∀ w ∈ Pos2, G.Adj w y0 := fun w hw => by
          by_contra hna; exact (CompUtil.findFin_eq_none_iff _).mp hfMissY0 w ⟨hw, hna⟩
        have hPos2Sub : Pos2 ⊆ nbrsIn G H2 y0 := fun w hw =>
          (mem_nbrsIn G).mpr ⟨df2.Csub (mem_filter.mp (hPos2EqDf ▸ hw)).1, (hMissY0 w hw).symm⟩
        have hy0H2 : degIn G H2 y0 = 2 := (hCl2.2.2.1 y0 hy0B2 hy05).2.1
        have hPos2Card2 : Pos2.card = 2 := le_antisymm ((card_le_card hPos2Sub).trans (by unfold degIn at hy0H2; omega)) hPos2Ge2
        cases hfW12 : CompUtil.findFin2 (fun w1 w2 => w1 ∈ Pos2 ∧ w2 ∈ Pos2 ∧ w1 ≠ w2) with
        | none =>
          exfalso
          obtain ⟨a, b, hab, hEq⟩ := card_eq_two.mp hPos2Card2
          exact (CompUtil.findFin2_eq_none_iff _).mp hfW12 a b
            ⟨hEq.symm ▸ mem_insert_self a {b}, hEq.symm ▸ mem_insert_of_mem (mem_singleton_self b), hab⟩
        | some ww12 =>
          rcases ww12 with ⟨⟨w1, w2⟩, hw1P0, hw2P0, hw12⟩
          dsimp only
          have hw1P : w1 ∈ df2.C.filter (fun u => 5 ≤ df2.wt u) := hPos2EqDf ▸ hw1P0
          have hw2P : w2 ∈ df2.C.filter (fun u => 5 ≤ df2.wt u) := hPos2EqDf ▸ hw2P0
          have ⟨hAll6, hRest4⟩ := hPos2Eq2' (hPos2EqDf ▸ hPos2Card2)
          have hw1_6 : df2.wt w1 = 6 := hAll6 w1 hw1P
          have hw2_6 : df2.wt w2 = 6 := hAll6 w2 hw2P
          set T1 := (defFL G V F2).filter (fun y => G.Adj w1 y)
          set T2 := (defFL G V F2).filter (fun y => G.Adj w2 y)
          have hT1eq : T1 = df2.FL.filter (fun y => G.Adj w1 y) := by rw [hFL2]
          have hT2eq : T2 = df2.FL.filter (fun y => G.Adj w2 y) := by rw [hFL2]
          have hT1c3 : T1.card = 3 := hT1eq.symm ▸ ((df2.posSpec w1 (mem_filter.mp hw1P).1 (by omega)).2.2.1 hw1_6).1
          have hT2c3 : T2.card = 3 := hT2eq.symm ▸ ((df2.posSpec w2 (mem_filter.mp hw2P).1 (by omega)).2.2.1 hw2_6).1
          have hTAssign : ∀ y ∈ T1 ∪ T2, ∃ h1 h2, h1 ∈ H2 ∧ h2 ∈ H2 ∧ h1 ≠ h2 ∧
              nbrsIn G H2 y = {h1, h2} ∧ degIn G S0 h1 = 0 ∧ degIn G X1 h2 = 0 := fun y hy => by
            have hAux : ∀ w ∈ df2.C.filter (fun u => 5 ≤ df2.wt u), y ∈ df2.FL → G.Adj w y →
                ∃ h1 h2, h1 ∈ H2 ∧ h2 ∈ H2 ∧ h1 ≠ h2 ∧ nbrsIn G H2 y = {h1, h2} ∧ degIn G S0 h1 = 0 ∧ degIn G X1 h2 = 0 := by
              intro w hwP hyFL hwy
              have hwC := (mem_filter.mp hwP).1
              have hw6 : df2.wt w = 6 := hAll6 w hwP
              have hwS0 := (df2.posSpec w hwC (by omega)).2.1
              have hwX0 := ((df2.posSpec w hwC (by omega)).2.2.1 hw6).2
              have ⟨hy2, hySub⟩ := df2.ySpecL y hyFL
              have hwIn : w ∈ nbrsIn G H2 y := (mem_nbrsIn G).mpr ⟨df2.Csub hwC, hwy.symm⟩
              have hEr1 : ((nbrsIn G H2 y).erase w).card = 1 := by rw [card_erase_of_mem hwIn]; unfold degIn at hy2; omega
              obtain ⟨h', hh'Eq⟩ := card_eq_one.mp hEr1
              have hh'Er : h' ∈ (nbrsIn G H2 y).erase w := hh'Eq ▸ mem_singleton_self h'
              have hh'ne : h' ≠ w := (mem_erase.mp hh'Er).1
              have ⟨hh'H, hyh'⟩ := (mem_nbrsIn G).mp (mem_of_mem_erase hh'Er)
              have hNbrEq : nbrsIn G H2 y = {w, h'} := by rw [← insert_erase hwIn, hh'Eq]
              have hh'C : h' ∈ df2.C := hySub (mem_of_mem_erase hh'Er)
              have hh'Miss : degIn G S0 h' = 0 ∨ degIn G X1 h' = 0 := by
                by_contra hBoth; push Not at hBoth
                have hwt3 := (df2.lowBound h' hh'C ⟨y, hyFL, hyh'.symm⟩ (by omega) (by omega)).1
                by_cases hInP : h' ∈ df2.C.filter (fun u => 5 ≤ df2.wt u)
                · have := (mem_filter.mp hInP).2; omega
                · have := hRest4 h' (mem_sdiff.mpr ⟨hh'C, hInP⟩); omega
              rcases hh'Miss with hS | hX
              · exact ⟨h', w, hh'H, df2.Csub hwC, hh'ne, by rw [hNbrEq, pair_comm], hS, hwX0⟩
              · exact ⟨w, h', df2.Csub hwC, hh'H, hh'ne.symm, hNbrEq, hwS0, hX⟩
            rcases mem_union.mp hy with h1 | h2
            · exact hAux w1 hw1P (hFL2.symm ▸ (mem_filter.mp h1).1) (mem_filter.mp h1).2
            · exact hAux w2 hw2P (hFL2.symm ▸ (mem_filter.mp h2).1) (mem_filter.mp h2).2
          have hL3Spec := listOrDeficient4_fn_spec G hOre hDeg5 hCl2
          cases hld3 : listOrDeficient4_fn G V S0 X1 H2 B2 s with
          | inl g => rw [hld3] at hL3Spec; exact hL3Spec
          | inr F3 =>
            rw [hld3] at hL3Spec
            obtain ⟨df3, hF3, hFL3, hF43, hC3, hZ3, hCo3, hWt3⟩ := hL3Spec
            dsimp only
            set Pos3 := (defC G V X1 H2 B2 F3).filter (fun x => 5 ≤ defWt G V H2 B2 F3 x)
            have hPos3EqDf : Pos3 = df3.C.filter (fun x => 5 ≤ df3.wt x) := by rw [hC3, hWt3]
            have ⟨hPos3Ge2', _⟩ := posProps4 G df3
            have hPos3Ge2 : 2 ≤ Pos3.card := hPos3EqDf ▸ hPos3Ge2'
            cases hfMissT : CompUtil.findFin2 (fun x y => x ∈ Pos3 ∧ y ∈ T1 ∪ T2 ∧ ¬ G.Adj x y) with
            | some wxy =>
              rcases wxy with ⟨⟨x, y⟩, hxP0, hyT, hxy⟩
              dsimp only
              have hxP : x ∈ df3.C.filter (fun u => 5 ≤ df3.wt u) := hPos3EqDf ▸ hxP0
              obtain ⟨hxC, hxPos⟩ := mem_filter.mp hxP
              cases hfH12 : CompUtil.findFin2 (fun h1 h2 =>
                  h1 ∈ H2 ∧ h2 ∈ H2 ∧ h1 ≠ h2 ∧ nbrsIn G H2 y = {h1, h2} ∧
                  degIn G S0 h1 = 0 ∧ degIn G X1 h2 = 0) with
              | none =>
                exfalso
                obtain ⟨h1, h2, h1H, h2H, h12, hNbr, h1S, h2X⟩ := hTAssign y hyT
                exact (CompUtil.findFin2_eq_none_iff _).mp hfH12 h1 h2 ⟨h1H, h2H, h12, hNbr, h1S, h2X⟩
              | some wh12 =>
                rcases wh12 with ⟨⟨h1, h2⟩, hh1H2, hh2H2, h12, hyNbr, hh1S0, hh2X10⟩
                dsimp only
                have hyFL : y ∈ df2.FL := by rcases mem_union.mp hyT with h | h <;> exact hFL2.symm ▸ (mem_filter.mp h).1
                have hyFL' : y ∈ df2.F.filter (fun u => degIn G V u = 5) := df2.FLdef ▸ hyFL
                have hyB2 : y ∈ B2 := df2.Fsub (mem_filter.mp hyFL').1
                have hy5 : degIn G V y = 5 := (mem_filter.mp hyFL').2
                have hPrep3 := preparePos4_fn_spec G hOre hDeg5 hCl2 df3 hF3 hF43 hZ3 hCo3 hxC hxPos
                obtain ⟨hBase3, hxH30, hKeepL3, _, hNbrH3, hKeepH3⟩ := hPrep3
                set H3 := (preparePos4_fn G V H2 B2 F3 x).1
                set B3 := (preparePos4_fn G V H2 B2 F3 x).2
                have hh1V : h1 ∈ V := hBase2.1 ▸ mem_union_left _ (mem_union_right _ hh1H2)
                have hh2V : h2 ∈ V := hBase2.1 ▸ mem_union_left _ (mem_union_right _ hh2H2)
                have hyV : y ∈ V := hBase2.1 ▸ mem_union_right _ hyB2
                have hh1adj : G.Adj h1 y := ((mem_nbrsIn G).mp (hyNbr ▸ mem_insert_self h1 {h2})).2.symm
                have hh2adj : G.Adj h2 y := ((mem_nbrsIn G).mp (hyNbr ▸ mem_insert_of_mem (mem_singleton_self h2))).2.symm
                have hh1H3 : h1 ∈ H3 := (hKeepH3 h1 hh1V ⟨y, hyB2, hy5, hh1adj⟩).mp hh1H2
                have hh2H3 : h2 ∈ H3 := (hKeepH3 h2 hh2V ⟨y, hyB2, hy5, hh2adj⟩).mp hh2H2
                have hyNbr3 : nbrsIn G H3 y = {h1, h2} := (hNbrH3 y hyV hy5).trans hyNbr
                exact finishPair4_fn_spec G (threeAccBase4_swap G hBase3)
                  (hKeepL3 y hyB2 hy5) hh1H3 hh2H3 h12 hyNbr3 hh1S0 hh2X10 (df3.Csub hxC) hxH30 hxy
            | none =>
              dsimp only
              have hMissT : ∀ x ∈ Pos3, ∀ y ∈ T1 ∪ T2, G.Adj x y := fun x hx y hy => by
                by_contra hna; exact (CompUtil.findFin2_eq_none_iff _).mp hfMissT x y ⟨hx, hy, hna⟩
              cases hfX12 : CompUtil.findFin2 (fun x1 x2 => x1 ∈ Pos3 ∧ x2 ∈ Pos3 ∧ x1 ≠ x2) with
              | none =>
                exfalso
                obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < Pos3.card)
                obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (Pos3.erase a).card)
                exact (CompUtil.findFin2_eq_none_iff _).mp hfX12 a b ⟨ha, mem_of_mem_erase hb, (mem_erase.mp hb).1.symm⟩
              | some wx12 =>
                rcases wx12 with ⟨⟨x1, x2⟩, hx1P0, hx2P0, hx12⟩
                dsimp only
                have hx1P : x1 ∈ df3.C.filter (fun u => 5 ≤ df3.wt u) := hPos3EqDf ▸ hx1P0
                have hx2P : x2 ∈ df3.C.filter (fun u => 5 ≤ df3.wt u) := hPos3EqDf ▸ hx2P0
                have hx1Deg3 : degIn G V x1 = 3 := (df3.posSpec x1 (mem_filter.mp hx1P).1 (mem_filter.mp hx1P).2).1
                have hx2Deg3 : degIn G V x2 = 3 := (df3.posSpec x2 (mem_filter.mp hx2P).1 (mem_filter.mp hx2P).2).1
                have hTsubB : T1 ∪ T2 ⊆ B2 := union_subset
                  (fun y hy => df2.Fsub (mem_filter.mp (df2.FLdef ▸ hFL2.symm ▸ (mem_filter.mp hy).1)).1)
                  (fun y hy => df2.Fsub (mem_filter.mp (df2.FLdef ▸ hFL2.symm ▸ (mem_filter.mp hy).1)).1)
                have hTsubV : T1 ∪ T2 ⊆ V := Subset.trans hTsubB (hBase2.1 ▸ subset_union_right)
                have hTsubNbr : T1 ∪ T2 ⊆ nbrsIn G V x1 := fun y hy => (mem_nbrsIn G).mpr ⟨hTsubV hy, hMissT x1 hx1P0 y hy⟩
                have hT12eq : T1 = T2 := by
                  have hle : (T1 ∪ T2).card ≤ 3 := (card_le_card hTsubNbr).trans (by unfold degIn at hx1Deg3; omega)
                  have h1 : T1 = T1 ∪ T2 := eq_of_subset_of_card_le subset_union_left (by omega)
                  have h2 : T2 = T1 ∪ T2 := eq_of_subset_of_card_le subset_union_right (by omega)
                  exact h1.trans h2.symm
                set I := T1
                have hIc3 : I.card = 3 := hT1c3
                have hIsubB : I ⊆ B2 := Subset.trans subset_union_left hTsubB
                have hW_allAdj : ∀ y ∈ I, G.Adj y x1 ∧ G.Adj y x2 ∧ G.Adj y w1 ∧ G.Adj y w2 := fun y hy =>
                  ⟨(hMissT x1 hx1P0 y (mem_union_left _ hy)).symm, (hMissT x2 hx2P0 y (mem_union_left _ hy)).symm,
                   (mem_filter.mp hy).2.symm, (mem_filter.mp (hT12eq ▸ hy)).2.symm⟩
                have hWdeg3 : ∀ u ∈ ({x1, x2, w1, w2} : Finset (Fin N)), nbrsIn G V u = I := fun u hu => by
                  have hIsub : I ⊆ nbrsIn G V u := fun y hy => (mem_nbrsIn G).mpr ⟨hTsubV (mem_union_left _ hy), by
                    rcases mem_insert.mp hu with rfl | h1
                    · exact (hW_allAdj y hy).1.symm
                    · rcases mem_insert.mp h1 with rfl | h2
                      · exact (hW_allAdj y hy).2.1.symm
                      · rcases mem_insert.mp h2 with rfl | h3
                        · exact (hW_allAdj y hy).2.2.1.symm
                        · rw [mem_singleton.mp h3]; exact (hW_allAdj y hy).2.2.2.symm⟩
                  have h3 : degIn G V u = 3 := by
                    rcases mem_insert.mp hu with h1' | h1
                    · rw [h1']; exact hx1Deg3
                    · rcases mem_insert.mp h1 with h2' | h2
                      · rw [h2']; exact hx2Deg3
                      · rcases mem_insert.mp h2 with h3' | h3
                        · rw [h3']; exact (df2.posSpec w1 (mem_filter.mp hw1P).1 (by omega)).1
                        · rw [mem_singleton.mp h3]; exact (df2.posSpec w2 (mem_filter.mp hw2P).1 (by omega)).1
                  exact (eq_of_subset_of_card_le hIsub (by rw [hIc3]; unfold degIn at h3; omega)).symm
                have hInbrs : ∀ y ∈ I, degIn G V y = 5 ∧ degIn G S0 y = 1 ∧ nbrsIn G X1 y = {x1, x2} ∧ nbrsIn G H2 y = {w1, w2} := fun y hy => by
                  have hyFL' : y ∈ df2.F.filter (fun u => degIn G V u = 5) := df2.FLdef ▸ hFL2.symm ▸ (mem_filter.mp hy).1
                  have hy5 : degIn G V y = 5 := (mem_filter.mp hyFL').2
                  have ⟨hyX2, hyH2, hyS1⟩ := hCl2.2.2.1 y (hIsubB hy) hy5
                  have hXsub : ({x1, x2} : Finset (Fin N)) ⊆ nbrsIn G X1 y :=
                    insert_subset ((mem_nbrsIn G).mpr ⟨df3.Csub (mem_filter.mp hx1P).1, (hW_allAdj y hy).1⟩)
                      (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨df3.Csub (mem_filter.mp hx2P).1, (hW_allAdj y hy).2.1⟩))
                  have hHsub : ({w1, w2} : Finset (Fin N)) ⊆ nbrsIn G H2 y :=
                    insert_subset ((mem_nbrsIn G).mpr ⟨df2.Csub (mem_filter.mp hw1P).1, (hW_allAdj y hy).2.2.1⟩)
                      (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨df2.Csub (mem_filter.mp hw2P).1, (hW_allAdj y hy).2.2.2⟩))
                  exact ⟨hy5, hyS1,
                    (eq_of_subset_of_card_le hXsub (by rw [card_pair hx12]; unfold degIn at hyX2; omega)).symm,
                    (eq_of_subset_of_card_le hHsub (by rw [card_pair hw12]; unfold degIn at hyH2; omega)).symm⟩
                obtain ⟨hU2, dSX2, dSH2, dSB2, dXH2, dXB2, dHB2, cS2, cX2, cH2, cB2, iS2, iX2, iH2, iB2, _, _⟩ := hBase2
                have hx1X : x1 ∈ X1 := df3.Csub (mem_filter.mp hx1P).1
                have hx2X : x2 ∈ X1 := df3.Csub (mem_filter.mp hx2P).1
                have hw1H : w1 ∈ H2 := df2.Csub (mem_filter.mp hw1P).1
                have hw2H : w2 ∈ H2 := df2.Csub (mem_filter.mp hw2P).1
                cases hfSplit : CompUtil.findFin3 (fun y1 y2 v =>
                    y1 ∈ I ∧ y2 ∈ I ∧ v ∈ S0 ∧ G.Adj y1 v ∧ ¬ G.Adj y2 v) with
                | some wsp =>
                  rcases wsp with ⟨⟨y1, y2, v⟩, hy1I, hy2I, hvS, hy1v, hy2vNA⟩
                  dsimp only
                  have hvV : v ∈ V := hU2 ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ hvS))
                  have hv3 : degIn G V v ≤ 3 := by
                    have := hOre v hvV y1 (hTsubV (mem_union_left _ hy1I)) hy1v.symm
                    have := (hInbrs y1 hy1I).1; omega
                  set RX := X1 \ {x1, x2}
                  set RH := H2 \ {w1, w2}
                  set RB := B2 \ I
                  have hRXc : RX.card = s - 2 := by
                    rw [card_sdiff_of_subset (insert_subset hx1X (singleton_subset_iff.mpr hx2X)), card_pair hx12, cX2]
                  have hRHc : RH.card = s - 2 := by
                    rw [card_sdiff_of_subset (insert_subset hw1H (singleton_subset_iff.mpr hw2H)), card_pair hw12, cH2]
                  have hRBc : RB.card = s - 2 := by
                    rw [card_sdiff_of_subset hIsubB, hIc3, cB2]; omega
                  have hs2 : 2 ≤ s := by
                    have hle : ({x1, x2} : Finset (Fin N)).card ≤ X1.card := card_le_card (insert_subset hx1X (singleton_subset_iff.mpr hx2X))
                    rw [card_pair hx12, cX2] at hle; omega
                  have hvMissOne : degIn G RX v = 0 ∨ degIn G RH v = 0 ∨ degIn G RB v = 0 := by
                    by_contra hAll; push Not at hAll
                    have hsub : insert y1 (nbrsIn G RX v ∪ nbrsIn G RH v ∪ nbrsIn G RB v) ⊆ nbrsIn G V v :=
                      insert_subset ((mem_nbrsIn G).mpr ⟨hTsubV (mem_union_left _ hy1I), hy1v.symm⟩)
                        (union_subset (union_subset (fun z hz => (mem_nbrsIn G).mpr ⟨hU2 ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mp ((mem_nbrsIn G).mp hz).1).1)), ((mem_nbrsIn G).mp hz).2⟩)
                          (fun z hz => (mem_nbrsIn G).mpr ⟨hU2 ▸ mem_union_left _ (mem_union_right _ (mem_sdiff.mp ((mem_nbrsIn G).mp hz).1).1), ((mem_nbrsIn G).mp hz).2⟩))
                          (fun z hz => (mem_nbrsIn G).mpr ⟨hU2 ▸ mem_union_right _ (mem_sdiff.mp ((mem_nbrsIn G).mp hz).1).1, ((mem_nbrsIn G).mp hz).2⟩))
                    have hd1 : Disjoint (nbrsIn G RX v) (nbrsIn G RH v) := Finset.disjoint_left.mpr fun z a b =>
                      Finset.disjoint_left.mp dXH2 (mem_sdiff.mp ((mem_nbrsIn G).mp a).1).1 (mem_sdiff.mp ((mem_nbrsIn G).mp b).1).1
                    have hd2 : Disjoint (nbrsIn G RX v ∪ nbrsIn G RH v) (nbrsIn G RB v) := Finset.disjoint_left.mpr fun z a b => by
                      rcases mem_union.mp a with h | h
                      · exact Finset.disjoint_left.mp dXB2 (mem_sdiff.mp ((mem_nbrsIn G).mp h).1).1 (mem_sdiff.mp ((mem_nbrsIn G).mp b).1).1
                      · exact Finset.disjoint_left.mp dHB2 (mem_sdiff.mp ((mem_nbrsIn G).mp h).1).1 (mem_sdiff.mp ((mem_nbrsIn G).mp b).1).1
                    have hy1Not : y1 ∉ nbrsIn G RX v ∪ nbrsIn G RH v ∪ nbrsIn G RB v := by
                      simp only [mem_union]
                      rintro ((h | h) | h)
                      · exact Finset.disjoint_right.mp dXB2 (hIsubB hy1I) (mem_sdiff.mp ((mem_nbrsIn G).mp h).1).1
                      · exact Finset.disjoint_right.mp dHB2 (hIsubB hy1I) (mem_sdiff.mp ((mem_nbrsIn G).mp h).1).1
                      · exact (mem_sdiff.mp ((mem_nbrsIn G).mp h).1).2 hy1I
                    have hle := card_le_card hsub
                    rw [card_insert_of_notMem hy1Not, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hle
                    unfold degIn at hv3 hAll; omega
                  have hBuild : ∀ (R1 R2 R3 : Finset (Fin N)),
                      R1 ∪ R2 ∪ R3 = RX ∪ RH ∪ RB →
                      Disjoint R1 R2 → Disjoint R1 R3 → Disjoint R2 R3 →
                      IsIndep G R1 → IsIndep G R2 → IsIndep G R3 →
                      R1.card = s - 2 → R2.card = s - 2 → R3.card = s - 2 →
                      degIn G R1 v = 0 →
                      IsEqualOn G V 4 (buildSplit4_fn S0 I x1 x2 w1 w2 v y2 R1 R2 R3) := by
                    intro R1 R2 R3 hReq d12 d13 d23 i1 i2 i3 c1 c2 c3 hvR1
                    have hRsub : R1 ∪ R2 ∪ R3 ⊆ X1 ∪ H2 ∪ B2 := fun z hz => by
                      rw [hReq] at hz; simp only [mem_union] at hz
                      rcases hz with (h | h) | h
                      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mp h).1)
                      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1)
                      · exact mem_union_right _ (mem_sdiff.mp h).1
                    have hRdisjS : Disjoint (R1 ∪ R2 ∪ R3) S0 := Finset.disjoint_left.mpr fun z h1 h2 => by
                      have h1' := hRsub h1; simp only [mem_union] at h1'
                      rcases h1' with (h | h) | h
                      · exact Finset.disjoint_right.mp dSX2 h h2
                      · exact Finset.disjoint_right.mp dSH2 h h2
                      · exact Finset.disjoint_right.mp dSB2 h h2
                    have hRdisjW : Disjoint (R1 ∪ R2 ∪ R3) ({x1, x2, w1, w2} : Finset (Fin N)) := Finset.disjoint_left.mpr fun z h1 h2 => by
                      rw [hReq] at h1; simp only [mem_union] at h1
                      rcases h1 with (hX | hH) | hB <;> rcases mem_insert.mp h2 with rfl | h2'
                      · exact (mem_sdiff.mp hX).2 (mem_insert_self _ _)
                      · rcases mem_insert.mp h2' with rfl | h2''
                        · exact (mem_sdiff.mp hX).2 (mem_insert_of_mem (mem_singleton_self _))
                        · rcases mem_insert.mp h2'' with rfl | h3
                          · exact Finset.disjoint_left.mp dXH2 (mem_sdiff.mp hX).1 hw1H
                          · exact Finset.disjoint_left.mp dXH2 (mem_sdiff.mp hX).1 ((mem_singleton.mp h3) ▸ hw2H)
                      · exact Finset.disjoint_left.mp dXH2 hx1X (mem_sdiff.mp hH).1
                      · rcases mem_insert.mp h2' with rfl | h2''
                        · exact Finset.disjoint_left.mp dXH2 hx2X (mem_sdiff.mp hH).1
                        · rcases mem_insert.mp h2'' with rfl | h3
                          · exact (mem_sdiff.mp hH).2 (mem_insert_self _ _)
                          · exact (mem_sdiff.mp hH).2 (mem_insert_of_mem h3)
                      · exact Finset.disjoint_left.mp dXB2 hx1X (mem_sdiff.mp hB).1
                      · rcases mem_insert.mp h2' with rfl | h2''
                        · exact Finset.disjoint_left.mp dXB2 hx2X (mem_sdiff.mp hB).1
                        · rcases mem_insert.mp h2'' with rfl | h3
                          · exact Finset.disjoint_left.mp dHB2 hw1H (mem_sdiff.mp hB).1
                          · exact Finset.disjoint_left.mp dHB2 ((mem_singleton.mp h3) ▸ hw2H) (mem_sdiff.mp hB).1
                    have hRdisjI : Disjoint (R1 ∪ R2 ∪ R3) I := Finset.disjoint_left.mpr fun z h1 h2 => by
                      rw [hReq] at h1; simp only [mem_union] at h1
                      rcases h1 with (hX | hH) | hB
                      · exact Finset.disjoint_left.mp dXB2 (mem_sdiff.mp hX).1 (hIsubB h2)
                      · exact Finset.disjoint_left.mp dHB2 (mem_sdiff.mp hH).1 (hIsubB h2)
                      · exact (mem_sdiff.mp hB).2 h2
                    have hRmissI : ∀ z ∈ R1 ∪ R2 ∪ R3, ∀ y ∈ I, ¬ G.Adj z y := fun z hz y hy hzy => by
                      have ⟨_, _, hXeq, hHeq⟩ := hInbrs y hy
                      rw [hReq] at hz; simp only [mem_union] at hz
                      rcases hz with (hX | hH) | hB
                      · exact (mem_sdiff.mp hX).2 (hXeq ▸ (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hX).1, hzy.symm⟩)
                      · exact (mem_sdiff.mp hH).2 (hHeq ▸ (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hH).1, hzy.symm⟩)
                      · exact iB2 z (mem_sdiff.mp hB).1 y (hIsubB hy) hzy
                    have hWmissR : ∀ u ∈ ({x1, x2, w1, w2} : Finset (Fin N)), ∀ z ∈ R1 ∪ R2 ∪ R3, ¬ G.Adj u z := fun u hu z hz huz => by
                      have hzV : z ∈ V := hU2 ▸ by have hz' := hRsub hz; simp only [mem_union] at hz'; rcases hz' with (h | h) | h; exact mem_union_left _ (mem_union_left _ (mem_union_right _ h)); exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h
                      exact Finset.disjoint_left.mp hRdisjI hz (hWdeg3 u hu ▸ (mem_nbrsIn G).mpr ⟨hzV, huz⟩)
                    have hWmissS : ∀ u ∈ ({x1, x2, w1, w2} : Finset (Fin N)), ∀ z ∈ S0, ¬ G.Adj u z := fun u hu z hz huz => by
                      have hzV : z ∈ V := hU2 ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ hz))
                      exact Finset.disjoint_left.mp dSB2 hz (hIsubB (hWdeg3 u hu ▸ (mem_nbrsIn G).mpr ⟨hzV, huz⟩))
                    set A0 := insert x1 (insert x2 (S0.erase v))
                    set A1 := insert v (insert y2 R1)
                    set A2 := insert w1 (insert w2 R2)
                    set A3 := (I.erase y2) ∪ R3
                    have hCov : A0 ∪ A1 ∪ A2 ∪ A3 = V := by
                      have hVpart : S0 ∪ ({x1, x2, w1, w2} : Finset (Fin N)) ∪ I ∪ (RX ∪ RH ∪ RB) = V := by
                        rw [← hU2]; ext z; simp only [RX, RH, RB, mem_union, mem_insert, mem_singleton, mem_sdiff]
                        constructor
                        · rintro (((hS | (rfl | rfl | rfl | rfl)) | hI) | ((⟨hX, _⟩ | ⟨hH, _⟩) | ⟨hB, _⟩))
                          · exact Or.inl (Or.inl (Or.inl hS))
                          · exact Or.inl (Or.inl (Or.inr hx1X))
                          · exact Or.inl (Or.inl (Or.inr hx2X))
                          · exact Or.inl (Or.inr hw1H)
                          · exact Or.inl (Or.inr hw2H)
                          · exact Or.inr (hIsubB hI)
                          · exact Or.inl (Or.inl (Or.inr hX))
                          · exact Or.inl (Or.inr hH)
                          · exact Or.inr hB
                        · rintro (((hS | hX) | hH) | hB)
                          · exact Or.inl (Or.inl (Or.inl hS))
                          · by_cases h1 : z = x1; exact Or.inl (Or.inl (Or.inr (Or.inl h1)))
                            by_cases h2 : z = x2; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h2))))
                            exact Or.inr (Or.inl (Or.inl ⟨hX, by simp [h1, h2]⟩))
                          · by_cases h1 : z = w1; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
                            by_cases h2 : z = w2; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h2)))))
                            exact Or.inr (Or.inl (Or.inr ⟨hH, by simp [h1, h2]⟩))
                          · by_cases hI : z ∈ I; exact Or.inl (Or.inr hI)
                            exact Or.inr (Or.inr ⟨hB, hI⟩)
                      rw [← hVpart, ← hReq]; ext z; simp only [A0, A1, A2, A3, mem_union, mem_insert, mem_singleton, mem_erase]
                      by_cases hzv : z = v
                      · subst z; simp [hvS]
                      · by_cases hzy : z = y2
                        · subst z; simp [hy2I]
                        · constructor
                          · rintro ((((h | h | ⟨_, h⟩) | (h | h | h)) | (h | h | h)) | (⟨_, h⟩ | h))
                            · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
                            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))
                            · exact Or.inl (Or.inl (Or.inl h))
                            · exact (hzv h).elim
                            · exact (hzy h).elim
                            · exact Or.inr (Or.inl (Or.inl h))
                            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h)))))
                            · exact Or.inr (Or.inl (Or.inr h))
                            · exact Or.inl (Or.inr h)
                            · exact Or.inr (Or.inr h)
                          · rintro (((h | (h | h | h | h)) | h) | ((h | h) | h))
                            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨hzv, h⟩))))
                            · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
                            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h))))
                            · exact Or.inl (Or.inr (Or.inl h))
                            · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
                            · exact Or.inr (Or.inl ⟨hzy, h⟩)
                            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h))))
                            · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
                            · exact Or.inr (Or.inr h)
                    have hDisjSI : Disjoint S0 I := Disjoint.mono_right hIsubB dSB2
                    have hx12NotS : x1 ∉ insert x2 (S0.erase v) ∧ x2 ∉ S0.erase v :=
                      ⟨by simp only [mem_insert]; rintro (rfl | h); exact hx12 rfl; exact Finset.disjoint_right.mp dSX2 hx1X (mem_of_mem_erase h),
                       fun h => Finset.disjoint_right.mp dSX2 hx2X (mem_of_mem_erase h)⟩
                    have hvy2NotR1 : v ∉ insert y2 R1 ∧ y2 ∉ R1 :=
                      ⟨by simp only [mem_insert]; rintro (rfl | h); exact Finset.disjoint_left.mp hDisjSI hvS hy2I; exact Finset.disjoint_left.mp hRdisjS (mem_union_left _ (mem_union_left _ h)) hvS,
                       fun h => Finset.disjoint_left.mp hRdisjI (mem_union_left _ (mem_union_left _ h)) hy2I⟩
                    have hw12NotR2 : w1 ∉ insert w2 R2 ∧ w2 ∉ R2 :=
                      ⟨by simp only [mem_insert]; rintro (rfl | h); exact hw12 rfl; exact Finset.disjoint_left.mp hRdisjW (mem_union_left _ (mem_union_right _ h)) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))),
                       fun h => Finset.disjoint_left.mp hRdisjW (mem_union_left _ (mem_union_right _ h)) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))⟩
                    refine equalFourPartsFn_spec G (s := s) hCov
                      (Finset.disjoint_left.mpr fun z h1 h2 => by
                        simp only [mem_insert] at h1 h2
                        rcases h1 with rfl | (rfl | hS) <;> rcases h2 with rfl | (rfl | hR)
                        · exact Finset.disjoint_right.mp dSX2 hx1X hvS
                        · exact Finset.disjoint_left.mp dXB2 hx1X (hIsubB hy2I)
                        · exact Finset.disjoint_left.mp hRdisjW (mem_union_left _ (mem_union_left _ hR)) (mem_insert_self _ _)
                        · exact Finset.disjoint_right.mp dSX2 hx2X hvS
                        · exact Finset.disjoint_left.mp dXB2 hx2X (hIsubB hy2I)
                        · exact Finset.disjoint_left.mp hRdisjW (mem_union_left _ (mem_union_left _ hR)) (mem_insert_of_mem (mem_insert_self _ _))
                        · exact (mem_erase.mp hS).1 rfl
                        · exact Finset.disjoint_left.mp hDisjSI (mem_of_mem_erase hS) hy2I
                        · exact Finset.disjoint_left.mp hRdisjS (mem_union_left _ (mem_union_left _ hR)) (mem_of_mem_erase hS))
                      (Finset.disjoint_left.mpr fun z h1 h2 => by
                        simp only [mem_insert] at h1 h2
                        rcases h1 with rfl | (rfl | hS) <;> rcases h2 with rfl | (rfl | hR)
                        · exact Finset.disjoint_left.mp dXH2 hx1X hw1H
                        · exact Finset.disjoint_left.mp dXH2 hx1X hw2H
                        · exact Finset.disjoint_left.mp hRdisjW (mem_union_left _ (mem_union_right _ hR)) (mem_insert_self _ _)
                        · exact Finset.disjoint_left.mp dXH2 hx2X hw1H
                        · exact Finset.disjoint_left.mp dXH2 hx2X hw2H
                        · exact Finset.disjoint_left.mp hRdisjW (mem_union_left _ (mem_union_right _ hR)) (mem_insert_of_mem (mem_insert_self _ _))
                        · exact Finset.disjoint_left.mp dSH2 (mem_of_mem_erase hS) hw1H
                        · exact Finset.disjoint_left.mp dSH2 (mem_of_mem_erase hS) hw2H
                        · exact Finset.disjoint_left.mp hRdisjS (mem_union_left _ (mem_union_right _ hR)) (mem_of_mem_erase hS))
                      (Finset.disjoint_left.mpr fun z h1 h2 => by
                        simp only [mem_insert, mem_union] at h1 h2
                        rcases h1 with rfl | (rfl | hS) <;> rcases h2 with hI | hR
                        · exact Finset.disjoint_left.mp dXB2 hx1X (hIsubB (mem_of_mem_erase hI))
                        · exact Finset.disjoint_left.mp hRdisjW (mem_union_right _ hR) (mem_insert_self _ _)
                        · exact Finset.disjoint_left.mp dXB2 hx2X (hIsubB (mem_of_mem_erase hI))
                        · exact Finset.disjoint_left.mp hRdisjW (mem_union_right _ hR) (mem_insert_of_mem (mem_insert_self _ _))
                        · exact Finset.disjoint_left.mp hDisjSI (mem_of_mem_erase hS) (mem_of_mem_erase hI)
                        · exact Finset.disjoint_left.mp hRdisjS (mem_union_right _ hR) (mem_of_mem_erase hS))
                      (Finset.disjoint_left.mpr fun z h1 h2 => by
                        simp only [mem_insert] at h1 h2
                        rcases h1 with rfl | (rfl | hR1) <;> rcases h2 with rfl | (rfl | hR2)
                        · exact Finset.disjoint_left.mp dSH2 hvS hw1H
                        · exact Finset.disjoint_left.mp dSH2 hvS hw2H
                        · exact Finset.disjoint_left.mp hRdisjS (mem_union_left _ (mem_union_right _ hR2)) hvS
                        · exact Finset.disjoint_right.mp dHB2 (hIsubB hy2I) hw1H
                        · exact Finset.disjoint_right.mp dHB2 (hIsubB hy2I) hw2H
                        · exact Finset.disjoint_left.mp hRdisjI (mem_union_left _ (mem_union_right _ hR2)) hy2I
                        · exact Finset.disjoint_left.mp hRdisjW (mem_union_left _ (mem_union_left _ hR1)) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                        · exact Finset.disjoint_left.mp hRdisjW (mem_union_left _ (mem_union_left _ hR1)) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                        · exact Finset.disjoint_left.mp d12 hR1 hR2)
                      (Finset.disjoint_left.mpr fun z h1 h2 => by
                        simp only [mem_insert, mem_union] at h1 h2
                        rcases h1 with rfl | (rfl | hR1) <;> rcases h2 with hI | hR3
                        · exact Finset.disjoint_left.mp hDisjSI hvS (mem_of_mem_erase hI)
                        · exact Finset.disjoint_left.mp hRdisjS (mem_union_right _ hR3) hvS
                        · exact (mem_erase.mp hI).1 rfl
                        · exact Finset.disjoint_left.mp hRdisjI (mem_union_right _ hR3) hy2I
                        · exact Finset.disjoint_left.mp hRdisjI (mem_union_left _ (mem_union_left _ hR1)) (mem_of_mem_erase hI)
                        · exact Finset.disjoint_left.mp d13 hR1 hR3)
                      (Finset.disjoint_left.mpr fun z h1 h2 => by
                        simp only [mem_insert, mem_union] at h1 h2
                        rcases h1 with rfl | (rfl | hR2) <;> rcases h2 with hI | hR3
                        · exact Finset.disjoint_left.mp dHB2 hw1H (hIsubB (mem_of_mem_erase hI))
                        · exact Finset.disjoint_left.mp hRdisjW (mem_union_right _ hR3) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
                        · exact Finset.disjoint_left.mp dHB2 hw2H (hIsubB (mem_of_mem_erase hI))
                        · exact Finset.disjoint_left.mp hRdisjW (mem_union_right _ hR3) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
                        · exact Finset.disjoint_left.mp hRdisjI (mem_union_left _ (mem_union_right _ hR2)) (mem_of_mem_erase hI)
                        · exact Finset.disjoint_left.mp d23 hR2 hR3)
                      (fun a ha b hb hab => by
                        rcases mem_insert.mp ha with hax1 | ha1 <;> rcases mem_insert.mp hb with hbx1 | hb1
                        · rw [hax1, hbx1] at hab; exact G.loopless.irrefl _ hab
                        · rw [hax1] at hab
                          rcases mem_insert.mp hb1 with hbx2 | hS
                          · rw [hbx2] at hab; exact iX2 x1 hx1X x2 hx2X hab
                          · exact hWmissS x1 (mem_insert_self _ _) b (mem_of_mem_erase hS) hab
                        · rw [hbx1] at hab
                          rcases mem_insert.mp ha1 with hax2 | hS
                          · rw [hax2] at hab; exact iX2 x2 hx2X x1 hx1X hab
                          · exact hWmissS x1 (mem_insert_self _ _) a (mem_of_mem_erase hS) hab.symm
                        · rcases mem_insert.mp ha1 with hax2 | hSa <;> rcases mem_insert.mp hb1 with hbx2 | hSb
                          · rw [hax2, hbx2] at hab; exact G.loopless.irrefl _ hab
                          · rw [hax2] at hab; exact hWmissS x2 (mem_insert_of_mem (mem_insert_self _ _)) b (mem_of_mem_erase hSb) hab
                          · rw [hbx2] at hab; exact hWmissS x2 (mem_insert_of_mem (mem_insert_self _ _)) a (mem_of_mem_erase hSa) hab.symm
                          · exact iS2 a (mem_of_mem_erase hSa) b (mem_of_mem_erase hSb) hab)
                      (fun a ha b hb hab => by
                        rcases mem_insert.mp ha with hav | ha1 <;> rcases mem_insert.mp hb with hbv | hb1
                        · rw [hav, hbv] at hab; exact G.loopless.irrefl _ hab
                        · rw [hav] at hab
                          rcases mem_insert.mp hb1 with hby2 | hR
                          · rw [hby2] at hab; exact hy2vNA hab.symm
                          · have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hR, hab⟩⟩; unfold degIn at hvR1; omega
                        · rw [hbv] at hab
                          rcases mem_insert.mp ha1 with hay2 | hR
                          · rw [hay2] at hab; exact hy2vNA hab
                          · have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨hR, hab.symm⟩⟩; unfold degIn at hvR1; omega
                        · rcases mem_insert.mp ha1 with hay2 | hRa <;> rcases mem_insert.mp hb1 with hby2 | hRb
                          · rw [hay2, hby2] at hab; exact G.loopless.irrefl _ hab
                          · rw [hay2] at hab; exact hRmissI b (mem_union_left _ (mem_union_left _ hRb)) y2 hy2I hab.symm
                          · rw [hby2] at hab; exact hRmissI a (mem_union_left _ (mem_union_left _ hRa)) y2 hy2I hab
                          · exact i1 a hRa b hRb hab)
                      (fun a ha b hb hab => by
                        rcases mem_insert.mp ha with haw1 | ha1 <;> rcases mem_insert.mp hb with hbw1 | hb1
                        · rw [haw1, hbw1] at hab; exact G.loopless.irrefl _ hab
                        · rw [haw1] at hab
                          rcases mem_insert.mp hb1 with hbw2 | hR
                          · rw [hbw2] at hab; exact iH2 w1 hw1H w2 hw2H hab
                          · exact hWmissR w1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) b (mem_union_left _ (mem_union_right _ hR)) hab
                        · rw [hbw1] at hab
                          rcases mem_insert.mp ha1 with haw2 | hR
                          · rw [haw2] at hab; exact iH2 w2 hw2H w1 hw1H hab
                          · exact hWmissR w1 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) a (mem_union_left _ (mem_union_right _ hR)) hab.symm
                        · rcases mem_insert.mp ha1 with haw2 | hRa <;> rcases mem_insert.mp hb1 with hbw2 | hRb
                          · rw [haw2, hbw2] at hab; exact G.loopless.irrefl _ hab
                          · rw [haw2] at hab; exact hWmissR w2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) b (mem_union_left _ (mem_union_right _ hRb)) hab
                          · rw [hbw2] at hab; exact hWmissR w2 (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) a (mem_union_left _ (mem_union_right _ hRa)) hab.symm
                          · exact i2 a hRa b hRb hab)
                      (fun a ha b hb hab => by
                        rcases mem_union.mp ha with hIa | hRa <;> rcases mem_union.mp hb with hIb | hRb
                        · exact iB2 a (hIsubB (mem_of_mem_erase hIa)) b (hIsubB (mem_of_mem_erase hIb)) hab
                        · exact hRmissI b (mem_union_right _ hRb) a (mem_of_mem_erase hIa) hab.symm
                        · exact hRmissI a (mem_union_right _ hRa) b (mem_of_mem_erase hIb) hab
                        · exact i3 a hRa b hRb hab)
                      (by rw [card_insert_of_notMem hx12NotS.1, card_insert_of_notMem hx12NotS.2, card_erase_of_mem hvS]; omega)
                      (by rw [card_insert_of_notMem hvy2NotR1.1, card_insert_of_notMem hvy2NotR1.2, c1]; omega)
                      (by rw [card_insert_of_notMem hw12NotR2.1, card_insert_of_notMem hw12NotR2.2, c2]; omega)
                      (by rw [card_union_of_disjoint (Disjoint.mono (erase_subset _ _) subset_union_right hRdisjI.symm), card_erase_of_mem hy2I, hIc3, c3]; omega)
                  have dRXH : Disjoint RX RH := Disjoint.mono sdiff_subset sdiff_subset dXH2
                  have dRXB : Disjoint RX RB := Disjoint.mono sdiff_subset sdiff_subset dXB2
                  have dRHB : Disjoint RH RB := Disjoint.mono sdiff_subset sdiff_subset dHB2
                  have iRX : IsIndep G RX := fun a ha b hb => iX2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
                  have iRH : IsIndep G RH := fun a ha b hb => iH2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
                  have iRB : IsIndep G RB := fun a ha b hb => iB2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
                  by_cases h1 : degIn G RX v = 0
                  · simp only [h1, ↓reduceIte]
                    exact hBuild RX RH RB rfl dRXH dRXB dRHB iRX iRH iRB hRXc hRHc hRBc h1
                  · simp only [h1, ↓reduceIte]
                    by_cases h2 : degIn G RH v = 0
                    · simp only [h2, ↓reduceIte]
                      exact hBuild RH RX RB (by ext z; simp only [mem_union]; tauto) dRXH.symm dRHB dRXB iRH iRX iRB hRHc hRXc hRBc h2
                    · simp only [h2, ↓reduceIte]
                      have h3 : degIn G RB v = 0 := by rcases hvMissOne with h | h | h; exact (h1 h).elim; exact (h2 h).elim; exact h
                      exact hBuild RB RX RH (by ext z; simp only [mem_union]; tauto) dRXB.symm dRHB.symm dRXH iRB iRX iRH hRBc hRXc hRHc h3
                | none =>
                  exfalso
                  have hSplitS : ∀ y1 ∈ I, ∀ y2 ∈ I, ∀ v ∈ S0, G.Adj y1 v → G.Adj y2 v := fun y1 h1 y2 h2 v hv ha => by
                    by_contra hna; exact (CompUtil.findFin3_eq_none_iff _).mp hfSplit y1 y2 v ⟨h1, h2, hv, ha, hna⟩
                  obtain ⟨y1, hy1I⟩ := card_pos.mp (by omega : 0 < I.card)
                  have hy1S1 := (hInbrs y1 hy1I).2.1
                  obtain ⟨v, hvN⟩ := card_pos.mp (by unfold degIn at hy1S1; omega : 0 < (nbrsIn G S0 y1).card)
                  obtain ⟨hvS, hy1v⟩ := (mem_nbrsIn G).mp hvN
                  set W5 : Finset (Fin N) := insert v {x1, x2, w1, w2}
                  have hW5sub : W5 ⊆ V := insert_subset (hU2 ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ hvS)))
                    (insert_subset (hU2 ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ hx1X)))
                      (insert_subset (hU2 ▸ mem_union_left _ (mem_union_left _ (mem_union_right _ hx2X)))
                        (insert_subset (hU2 ▸ mem_union_left _ (mem_union_right _ hw1H))
                          (singleton_subset_iff.mpr (hU2 ▸ mem_union_left _ (mem_union_right _ hw2H))))))
                  have hW5card : W5.card = 5 := by
                    have hvNot : v ∉ ({x1, x2, w1, w2} : Finset (Fin N)) := by
                      simp only [mem_insert]
                      rintro (rfl | rfl | rfl | h)
                      · exact Finset.disjoint_left.mp dSX2 hvS hx1X
                      · exact Finset.disjoint_left.mp dSX2 hvS hx2X
                      · exact Finset.disjoint_left.mp dSH2 hvS hw1H
                      · exact Finset.disjoint_left.mp dSH2 hvS ((mem_singleton.mp h) ▸ hw2H)
                    have hx1Not : x1 ∉ ({x2, w1, w2} : Finset (Fin N)) := by
                      simp only [mem_insert]
                      rintro (rfl | rfl | h); exact hx12 rfl; exact Finset.disjoint_left.mp dXH2 hx1X hw1H
                      exact Finset.disjoint_left.mp dXH2 hx1X ((mem_singleton.mp h) ▸ hw2H)
                    have hx2Not : x2 ∉ ({w1, w2} : Finset (Fin N)) := by
                      simp only [mem_insert]
                      rintro (rfl | h); exact Finset.disjoint_left.mp dXH2 hx2X hw1H
                      exact Finset.disjoint_left.mp dXH2 hx2X ((mem_singleton.mp h) ▸ hw2H)
                    rw [card_insert_of_notMem hvNot, card_insert_of_notMem hx1Not, card_insert_of_notMem hx2Not, card_pair hw12]
                  have hDisjIW : Disjoint I W5 := Finset.disjoint_left.mpr fun z hI hW => by
                    have hzB := hIsubB hI
                    rcases mem_insert.mp hW with rfl | h1; exact Finset.disjoint_left.mp dSB2 hvS hzB
                    rcases mem_insert.mp h1 with rfl | h2; exact Finset.disjoint_left.mp dXB2 hx1X hzB
                    rcases mem_insert.mp h2 with rfl | h3; exact Finset.disjoint_left.mp dXB2 hx2X hzB
                    rcases mem_insert.mp h3 with rfl | h4; exact Finset.disjoint_left.mp dHB2 hw1H hzB
                    exact Finset.disjoint_left.mp dHB2 ((mem_singleton.mp h4) ▸ hw2H) hzB
                  exact hAdm.2.2 I W5 (Subset.trans hIsubB (hU2 ▸ subset_union_right)) hW5sub hDisjIW
                    ⟨1, by omega⟩ (by omega) (by omega) (by omega) fun y hy u hu => by
                      rcases mem_insert.mp hu with huv | h1
                      · rw [huv]; exact hSplitS y1 hy1I y hy v hvS hy1v
                      · rcases mem_insert.mp h1 with rfl | h2; exact (hW_allAdj y hy).1
                        rcases mem_insert.mp h2 with rfl | h3; exact (hW_allAdj y hy).2.1
                        rcases mem_insert.mp h3 with rfl | h4; exact (hW_allAdj y hy).2.2.1
                        rw [mem_singleton.mp h4]; exact (hW_allAdj y hy).2.2.2

/-- **Computable Section 8.11 (`sec:onefour`, `r = 4, a = 3`) Solver**:
100% computable (ZERO `noncomputable`, ZERO `.choose`) equal 4-coloring construction from
a `ThreeAccBase4` partition under `Θ ≤ 8, Δ ≤ 5, IsAdmissibleOn G V 4`! -/
def solveThreeAccFourOre_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S0 X0 H0 B0 : Finset (Fin N)) (s : ℕ) : Fin N → Fin 4 :=
  match preprocessThreeAcc4_fn G V S0 X0 H0 B0 s with
  | Sum.inl g => g
  | Sum.inr (X1, H1, B1) =>
  match listOrDeficient4_fn G V S0 X1 H1 B1 s with
  | Sum.inl g => g
  | Sum.inr F1 =>
    let C1 := defC G V X1 H1 B1 F1
    let FL1 := defFL G V F1
    let wt1 := defWt G V H1 B1 F1
    match CompUtil.findFin3 (fun x0 y0 x0' =>
        x0 ∈ C1 ∧ 5 ≤ wt1 x0 ∧ y0 ∈ FL1 ∧ G.Adj x0 y0 ∧
        x0' ∈ X1 ∧ x0' ≠ x0 ∧ nbrsIn G X1 y0 = {x0, x0'} ∧
        (degIn G S0 x0' = 0 ∨ degIn G H1 x0' = 0)) with
    | none => fun _ => 0
    | some ⟨(x0, y0, x0'), _⟩ =>
      if degIn G S0 x0' = 0 then
        let p := preparePos4_fn G V H1 B1 F1 x0
        solveThreeAccAfterPrep_fn G V S0 X1 p.1 p.2 s y0 x0' x0
      else
        solveThreeAccAfterPrep_fn G V S0 X1 H1 B1 s y0 x0 x0'

set_option maxHeartbeats 1500000 in
theorem solveThreeAccFourOre_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 X0 H0 B0 : Finset (Fin N)} {s : ℕ}
    (hs : 1 ≤ s) (hAdm : IsAdmissibleOn G V 4) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hBase0 : ThreeAccBase4 G V s S0 X0 H0 B0) :
    IsEqualOn G V 4 (solveThreeAccFourOre_fn G V S0 X0 H0 B0 s) := by
  classical
  have hOre : HasOreOn G V 8 := hAdm.1
  unfold solveThreeAccFourOre_fn
  have hPreSpec := preprocessThreeAcc4_fn_spec G hOre hDeg5 hBase0
  cases hpre : preprocessThreeAcc4_fn G V S0 X0 H0 B0 s with
  | inl g => rw [hpre] at hPreSpec; exact hPreSpec
  | inr st1 =>
    rcases st1 with ⟨X1, H1, B1⟩
    rw [hpre] at hPreSpec
    have hCl1 : CleanThreeAcc4 G V s S0 X1 H1 B1 := hPreSpec
    dsimp only
    have hL1Spec := listOrDeficient4_fn_spec G hOre hDeg5 hCl1
    cases hld1 : listOrDeficient4_fn G V S0 X1 H1 B1 s with
    | inl g => rw [hld1] at hL1Spec; exact hL1Spec
    | inr F1 =>
      rw [hld1] at hL1Spec
      obtain ⟨df1, hF1, hFL1, hF41, hC1, hZ1, hCo1, hWt1⟩ := hL1Spec
      dsimp only
      have hExGood1 : ∃ x0 ∈ df1.C, 5 ≤ df1.wt x0 ∧ ∃ y0 ∈ df1.FL, G.Adj x0 y0 ∧
          ∃ x0' ∈ X1, x0' ≠ x0 ∧ nbrsIn G X1 y0 = {x0, x0'} ∧ (degIn G S0 x0' = 0 ∨ degIn G H1 x0' = 0) := by
        by_contra hNone; push Not at hNone
        set Pos1 := df1.C.filter (fun x => 5 ≤ df1.wt x)
        set Pairs := Pos1.biUnion (fun x => (df1.FL.filter (fun y => G.Adj x y)).image (fun y => (x, y)))
        have hOtherEx : ∀ p ∈ Pairs, ∃ x' ∈ df1.C, x' ≠ p.1 ∧ nbrsIn G X1 p.2 = {p.1, x'} ∧
            df1.wt x' ≤ 3 ∧ degIn G B1 x' = 1 ∧ G.Adj p.2 x' := fun p hp => by
          obtain ⟨x, hxP, hmem⟩ := mem_biUnion.mp hp
          obtain ⟨y, hyF, rfl⟩ := mem_image.mp hmem
          obtain ⟨hxC, hx5⟩ := mem_filter.mp hxP
          obtain ⟨hyFL, hxy⟩ := mem_filter.mp hyF
          have ⟨hy2, hySubC⟩ := df1.ySpecL y hyFL
          have hxIn : x ∈ nbrsIn G X1 y := (mem_nbrsIn G).mpr ⟨df1.Csub hxC, hxy.symm⟩
          have hEr1 : ((nbrsIn G X1 y).erase x).card = 1 := by rw [card_erase_of_mem hxIn]; unfold degIn at hy2; omega
          obtain ⟨x', hx'Eq⟩ := card_eq_one.mp hEr1
          have hx'Er : x' ∈ (nbrsIn G X1 y).erase x := hx'Eq ▸ mem_singleton_self x'
          have hx'ne : x' ≠ x := (mem_erase.mp hx'Er).1
          have ⟨hx'X, hyx'⟩ := (mem_nbrsIn G).mp (mem_of_mem_erase hx'Er)
          have hNbrEq : nbrsIn G X1 y = {x, x'} := by rw [← insert_erase hxIn, hx'Eq]
          have hx'C : x' ∈ df1.C := hySubC (mem_of_mem_erase hx'Er)
          have ⟨hS, hH⟩ := hNone x hxC hx5 y hyFL hxy x' hx'X hx'ne hNbrEq
          have ⟨hwt3, hB1⟩ := df1.lowBound x' hx'C ⟨y, hyFL, hyx'.symm⟩ (by omega) (by omega)
          exact ⟨x', hx'C, hx'ne, hNbrEq, hwt3, hB1, hyx'⟩
        let phi (p : Fin N × Fin N) : Fin N := if hp : p ∈ Pairs then (hOtherEx p hp).choose else p.1
        have hMaps : ∀ p ∈ Pairs, phi p ∈ df1.C.filter (fun z => df1.wt z ≤ 3) := fun p hp => by
          simp only [phi, dite_eq_left hp]
          have hs := (hOtherEx p hp).choose_spec
          exact mem_filter.mpr ⟨hs.1, hs.2.2.2.1⟩
        have hInj : Set.InjOn phi (↑Pairs : Set (Fin N × Fin N)) := by
          intro p1 h1 p2 h2 heq
          have h1' : p1 ∈ Pairs := Finset.mem_coe.mp h1
          have h2' : p2 ∈ Pairs := Finset.mem_coe.mp h2
          dsimp only [phi] at heq
          rw [dite_eq_left h1', dite_eq_left h2'] at heq
          have hs1 := (hOtherEx p1 h1').choose_spec
          have hs2 := (hOtherEx p2 h2').choose_spec
          have hy1B : p1.2 ∈ B1 := by
            obtain ⟨_, _, hm⟩ := mem_biUnion.mp h1'; obtain ⟨y, hy, he⟩ := mem_image.mp hm
            exact he ▸ df1.Fsub (mem_filter.mp (df1.FLdef ▸ (mem_filter.mp hy).1)).1
          have hy2B : p2.2 ∈ B1 := by
            obtain ⟨_, _, hm⟩ := mem_biUnion.mp h2'; obtain ⟨y, hy, he⟩ := mem_image.mp hm
            exact he ▸ df1.Fsub (mem_filter.mp (df1.FLdef ▸ (mem_filter.mp hy).1)).1
          have h1B : degIn G B1 (hOtherEx p1 h1').choose = 1 := hs1.2.2.2.2.1
          have hyEq : p1.2 = p2.2 := card_le_one.mp (by unfold degIn at h1B; exact h1B.le)
            p1.2 ((mem_nbrsIn G).mpr ⟨hy1B, hs1.2.2.2.2.2.symm⟩)
            p2.2 ((mem_nbrsIn G).mpr ⟨hy2B, (heq ▸ hs2.2.2.2.2.2).symm⟩)
          have hx1In : p1.1 ∈ ({p2.1, (hOtherEx p2 h2').choose} : Finset (Fin N)) := by
            rw [← hs2.2.2.1, ← hyEq, hs1.2.2.1]; exact mem_insert_self _ _
          have hxEq : p1.1 = p2.1 := (mem_insert.mp hx1In).resolve_right (fun e => hs1.2.1 (heq.trans (mem_singleton.mp e).symm))
          exact Prod.ext hxEq hyEq
        set DefC := df1.C.filter (fun z => df1.wt z ≤ 3)
        have hDefGe : Pairs.card ≤ DefC.card := card_le_card_of_injOn phi hMaps hInj
        have hPairsCard : Pairs.card = ∑ x ∈ Pos1, (df1.FL.filter (fun y => G.Adj x y)).card := by
          rw [card_biUnion (fun x1 _ x2 _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
            obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2; exact hne (Prod.mk.inj h).1.symm)]
          exact sum_congr rfl fun x _ => card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        have hPosExcess : ∑ x ∈ Pos1, df1.wt x ≤ 4 * Pos1.card + Pairs.card := by
          rw [hPairsCard]
          calc ∑ x ∈ Pos1, df1.wt x
              ≤ ∑ x ∈ Pos1, (4 + (df1.FL.filter (fun y => G.Adj x y)).card) := sum_le_sum fun x hx => by
                obtain ⟨hxC, hx5⟩ := mem_filter.mp hx
                have hle6 := df1.wtLe6 x hxC
                have ⟨_, _, h6, h5⟩ := df1.posSpec x hxC hx5
                by_cases h6e : df1.wt x = 6; · have := (h6 h6e).1; omega
                · have := (h5 (by omega)).1; omega
            _ = 4 * Pos1.card + ∑ x ∈ Pos1, (df1.FL.filter (fun y => G.Adj x y)).card := by
                rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm]
        have hDisjPD : Disjoint Pos1 DefC := Finset.disjoint_left.mpr fun z h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        set Mid := (df1.C \ Pos1) \ DefC
        have hCsp : ∑ x ∈ df1.C, df1.wt x = (∑ x ∈ Pos1, df1.wt x) + (∑ x ∈ DefC, df1.wt x) + (∑ x ∈ Mid, df1.wt x) := by
          have h1 : (∑ x ∈ Pos1, df1.wt x) + (∑ x ∈ df1.C \ Pos1, df1.wt x) = ∑ x ∈ df1.C, df1.wt x := by
            rw [add_comm]; exact sum_sdiff (filter_subset _ _)
          have hDefSub : DefC ⊆ df1.C \ Pos1 := fun z hz => mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun hp => Finset.disjoint_left.mp hDisjPD hp hz⟩
          have h2 : (∑ x ∈ DefC, df1.wt x) + (∑ x ∈ Mid, df1.wt x) = ∑ x ∈ df1.C \ Pos1, df1.wt x := by
            rw [add_comm]; exact sum_sdiff hDefSub
          omega
        have hDefSum : ∑ x ∈ DefC, df1.wt x ≤ 3 * DefC.card := by
          calc _ ≤ ∑ _x ∈ DefC, 3 := sum_le_sum fun x hx => (mem_filter.mp hx).2
            _ = 3 * DefC.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        have hMidSum : ∑ x ∈ Mid, df1.wt x ≤ 4 * Mid.card := by
          calc _ ≤ ∑ _x ∈ Mid, 4 := sum_le_sum fun x hx => by
                have := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
                simp only [Pos1, mem_filter, (mem_sdiff.mp (mem_sdiff.mp hx).1).1, true_and] at this; omega
            _ = 4 * Mid.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        have hCardSum : Pos1.card + DefC.card + Mid.card = df1.C.card := by
          have hDefSub : DefC ⊆ df1.C \ Pos1 := fun z hz => mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun hp => Finset.disjoint_left.mp hDisjPD hp hz⟩
          have h1 : (df1.C \ Pos1).card = df1.C.card - Pos1.card := card_sdiff_of_subset (filter_subset _ _)
          have h2 : Mid.card = (df1.C \ Pos1).card - DefC.card := card_sdiff_of_subset hDefSub
          have hle1 : Pos1.card ≤ df1.C.card := card_le_card (filter_subset _ _)
          have hle2 : DefC.card ≤ (df1.C \ Pos1).card := card_le_card hDefSub
          omega
        have hSumGe := df1.sumGe; omega
      cases hfGood : CompUtil.findFin3 (fun x0 y0 x0' =>
          x0 ∈ defC G V X1 H1 B1 F1 ∧ 5 ≤ defWt G V H1 B1 F1 x0 ∧
          y0 ∈ defFL G V F1 ∧ G.Adj x0 y0 ∧
          x0' ∈ X1 ∧ x0' ≠ x0 ∧ nbrsIn G X1 y0 = {x0, x0'} ∧
          (degIn G S0 x0' = 0 ∨ degIn G H1 x0' = 0)) with
      | none =>
        exfalso
        obtain ⟨x0, hx0C, hx0Pos, y0, hy0FL, hx0y0, x0', hx0'X1, hx0'ne, hy0Nbr, hx0'Miss⟩ := hExGood1
        exact (CompUtil.findFin3_eq_none_iff _).mp hfGood x0 y0 x0'
          ⟨hC1 ▸ hx0C, hWt1 ▸ hx0Pos, hFL1 ▸ hy0FL, hx0y0, hx0'X1, hx0'ne, hy0Nbr, hx0'Miss⟩
      | some wg =>
        rcases wg with ⟨⟨x0, y0, x0'⟩, hx0C', hx0Pos', hy0FL', hx0y0, hx0'X1, hx0'ne, hy0Nbr, hx0'Miss⟩
        dsimp only
        have hx0C : x0 ∈ df1.C := hC1.symm ▸ hx0C'
        have hx0Pos : 5 ≤ df1.wt x0 := hWt1.symm ▸ hx0Pos'
        have hy0FL : y0 ∈ df1.FL := hFL1.symm ▸ hy0FL'
        have hy0FL'' : y0 ∈ df1.F.filter (fun y => degIn G V y = 5) := df1.FLdef ▸ hy0FL
        have hy0B1 : y0 ∈ B1 := df1.Fsub (mem_filter.mp hy0FL'').1
        have hy05 : degIn G V y0 = 5 := (mem_filter.mp hy0FL'').2
        have hx0S0 : degIn G S0 x0 = 0 := (df1.posSpec x0 hx0C hx0Pos).2.1
        by_cases hx0'S0 : degIn G S0 x0' = 0
        · simp only [hx0'S0, ↓reduceIte]
          have hPrep := preparePos4_fn_spec G hOre hDeg5 hCl1 df1 hF1 hF41 hZ1 hCo1 hx0C hx0Pos
          obtain ⟨hB2, hx0H20, hKeepL, hBackL, hNbrH2, _⟩ := hPrep
          set H2 := (preparePos4_fn G V H1 B1 F1 x0).1
          set B2 := (preparePos4_fn G V H1 B1 F1 x0).2
          exact solveThreeAccAfterPrep_fn_spec G hs hAdm hDeg5 hB2 (fun y hyB2 hy5 => by
            have hyB1 := hBackL y hyB2 hy5
            have ⟨hX2, hH12, hS1⟩ := hCl1.2.2.1 y hyB1 hy5
            have hyV : y ∈ V := hB2.1 ▸ mem_union_right _ hyB2
            exact ⟨hX2, by unfold degIn; rw [hNbrH2 y hyV hy5]; exact hH12, hS1⟩)
            hx0'X1 (df1.Csub hx0C) hx0'ne (hKeepL y0 hy0B1 hy05) hy05
            (by rw [hy0Nbr, pair_comm]) hx0'S0 hx0H20
        · simp only [hx0'S0, ↓reduceIte]
          have hx0'H10 : degIn G H1 x0' = 0 := hx0'Miss.resolve_left hx0'S0
          exact solveThreeAccAfterPrep_fn_spec G hs hAdm hDeg5 hCl1.1 hCl1.2.2.1
            (df1.Csub hx0C) hx0'X1 hx0'ne.symm hy0B1 hy05 hy0Nbr hx0S0 hx0'H10

/-- **Complete Section 8.11 (`sec:onefour`, `r = 4, a = 3`) Solver under Unrestricted `Θ ≤ 8, Δ ≤ 5, IsAdmissibleOn G V 4`**:
Given a `ThreeAccBase4` partition `(S, X, H, B)`, runs preprocessing and the three list/deficient
applications (`X, H, X`), finishing with an **Equal 4-coloring** (ruling out failure by `K_{3,5}`
exclusion from `hAdm.2.2`)! -/
theorem solveThreeAccFourOre (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 X0 H0 B0 : Finset (Fin N)} {s : ℕ}
    (hs : 1 ≤ s) (hAdm : IsAdmissibleOn G V 4) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hBase0 : ThreeAccBase4 G V s S0 X0 H0 B0) :
    ∃ g : Fin N → Fin 4, IsEqualOn G V 4 g :=
  ⟨solveThreeAccFourOre_fn G V S0 X0 H0 B0 s, solveThreeAccFourOre_fn_spec G hs hAdm hDeg5 hBase0⟩

/-! ### Part 4: Full Unrestricted `r = 4` (`Θ ≤ 8`) Solver (`repairNearFourOre_fn` → `solveFourOre_fn`) -/

/-- Computable orientation helper for the `a = 3` dispatch in `repairNearFourOre_loop`. -/
def orientThreeAcc4_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S0 A B B0 : Finset (Fin N)) (s : ℕ) : Fin N → Fin 4 :=
  if (CompUtil.findFin (fun mB => mB ∈ B ∧ degIn G S0 mB = 0)).isSome then
    solveThreeAccFourOre_fn G V S0 A B B0 s
  else
    match CompUtil.findFin (fun z => z ∈ A ∧ degIn G S0 z = 0) with
    | some ⟨z, _⟩ => solveThreeAccFourOre_fn G V (A.erase z) (insert z S0) B B0 s
    | none => fun _ => 0

/-- Computable near-coloring repair loop at four colors (`Θ ≤ 8, Δ ≤ 5, K_4`-free). -/
def repairNearFourOre_loop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) :
    ℕ → (Fin N → Fin 4) → Fin 4 → Fin 4 → Fin N → Fin 4
  | 0, g, iS, iL =>
      (FixedPhase.shift G V g iS iL).getD g
  | k + 1, g, iS, iL =>
      match FixedPhase.shift G V g iS iL with
      | some g' => g'
      | none =>
        let Acc := accessibleClasses G V 4 g iS
        if Acc.card = 1 then
          let g' := solveOneAccFourOre_fn G V (colorClassOn V g iS) iS
          match (List.finRange 4).find? (fun c => decide ((colorClassOn V g' c).card = s + 1)) with
          | some iL' => repairNearFourOre_loop G V s k g' iS iL'
          | none => g'
        else if Acc.card = 2 then
          match (List.finRange 4).find? (fun c => decide (c ∈ Acc.erase iS)) with
          | none => g
          | some iX =>
              let g' := solveTwoAccFourOre_fn G V (colorClassOn V g iS) (colorClassOn V g iX) s iS
              match (List.finRange 4).find? (fun c => decide ((colorClassOn V g' c).card = s + 1)) with
              | some iL' => repairNearFourOre_loop G V s k g' iS iL'
              | none => g'
        else
          let rem := (List.finRange 4).filter (fun c => decide (c ∈ Acc.erase iS))
          match rem with
          | iX :: iH :: _ =>
              let S0 := colorClassOn V g iS
              let X0 := colorClassOn V g iX
              let H0 := colorClassOn V g iH
              let B0 := colorClassOn V g iL
              if (CompUtil.findFin (fun z => z ∈ X0 ∧ degIn G S0 z = 0)).isSome then
                orientThreeAcc4_fn G V S0 X0 H0 B0 s
              else
                orientThreeAcc4_fn G V S0 H0 X0 B0 s
          | _ => g

/-- Computable repair of ANY near 4-coloring into an Equal 4-coloring. -/
def repairNearFourOre_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (g0 : Fin N → Fin 4) (iS0 iL0 : Fin 4) : Fin N → Fin 4 :=
  repairNearFourOre_loop G V s 4 g0 iS0 iL0

set_option maxHeartbeats 1500000 in
theorem repairNearFourOre_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} {g0 : Fin N → Fin 4} {iS0 iL0 : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hAdm : IsAdmissibleOn G V 4)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hNear0 : FixedPhase.Near G V g0 s iS0 iL0) :
    IsEqualOn G V 4 (repairNearFourOre_fn G V s g0 iS0 iL0) := by
  classical
  suffices hStep : ∀ k : ℕ, ∀ (g : Fin N → Fin 4) (iS iL : Fin 4),
      4 - (accessibleClasses G V 4 g iS).card ≤ k →
      FixedPhase.Near G V g s iS iL →
      IsEqualOn G V 4 (repairNearFourOre_loop G V s k g iS iL) by
    exact hStep 4 g0 iS0 iL0 (by omega) hNear0
  intro k
  induction k with
  | zero =>
    intro g iS iL hk hNear
    have hAcc4 : (accessibleClasses G V 4 g iS).card = 4 := by
      have hle : (accessibleClasses G V 4 g iS).card ≤ 4 := by
        have := card_le_univ (accessibleClasses G V 4 g iS); simpa using this
      omega
    have hAll : accessibleClasses G V 4 g iS = univ := eq_univ_of_card _ (by simpa using hAcc4)
    unfold repairNearFourOre_loop
    cases hsh : FixedPhase.shift G V g iS iL with
    | none => exact ((FixedPhase.shift_spec G hNear).1.mp hsh (hAll ▸ mem_univ iL)).elim
    | some g' => exact (FixedPhase.shift_spec G hNear).2 g' hsh
  | succ k ih =>
    intro g iS iL hk hNear
    unfold repairNearFourOre_loop
    cases hsh : FixedPhase.shift G V g iS iL with
    | some g' => exact (FixedPhase.shift_spec G hNear).2 g' hsh
    | none =>
      dsimp only
      have hLacc : iL ∉ accessibleClasses G V 4 g iS := (FixedPhase.shift_spec G hNear).1.mp hsh
      set Acc := accessibleClasses G V 4 g iS
      have hSpec := accessibleClasses_spec G V 4 g iS
      have hiSAcc : iS ∈ Acc := hSpec.1
      have hAccGe1 : 1 ≤ Acc.card := card_pos.mpr ⟨iS, hiSAcc⟩
      have hAccLe3 : Acc.card ≤ 3 := by
        have hsub : Acc ⊆ univ.erase iL := fun j hj => mem_erase.mpr ⟨fun e => hLacc (e ▸ hj), mem_univ j⟩
        have := card_le_card hsub; rw [card_erase_of_mem (mem_univ iL), card_univ, Fintype.card_fin] at this; exact this
      have hIndOf : ∀ col : Fin 4, IsIndep G (colorClassOn V g col) := fun col a ha b hb hab =>
        hNear.proper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hDisjOf : ∀ c1 c2 : Fin 4, c1 ≠ c2 → Disjoint (colorClassOn V g c1) (colorClassOn V g c2) :=
        fun c1 c2 hne => Finset.disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      -- Helper to unpack `IsEqualOn ∨ ∃ iL', Near ∧ bound` after checking `find? (card = s + 1)`:
      have hDispatch : ∀ (g' : Fin N → Fin 4),
          (IsEqualOn G V 4 g' ∨
            ∃ iL' : Fin 4, FixedPhase.Near G V g' s iS iL' ∧ Acc.card < (accessibleClasses G V 4 g' iS).card) →
          IsEqualOn G V 4 (match (List.finRange 4).find? (fun c => decide ((colorClassOn V g' c).card = s + 1)) with
            | some iL' => repairNearFourOre_loop G V s k g' iS iL'
            | none => g') := by
        intro g' hRes
        cases hfL : (List.finRange 4).find? (fun c => decide ((colorClassOn V g' c).card = s + 1)) with
        | none =>
          dsimp only
          rcases hRes with heq | ⟨iL0, hN0, _⟩
          · exact heq
          · exfalso
            have hb := List.find?_eq_none.mp hfL iL0 (List.mem_finRange iL0)
            simp [hN0.long] at hb
        | some iL' =>
          dsimp only
          have hiL'c : (colorClassOn V g' iL').card = s + 1 := by
            have := List.find?_some hfL; simpa using this
          rcases hRes with heq | ⟨iL0, hN0, hgt⟩
          · exfalso
            have := equalOn_class_card (by decide : 1 ≤ 4) hcard heq iL'; omega
          · have hiEq : iL' = iL0 := by
              by_contra hne
              by_cases hS : iL' = iS
              · have := hN0.short; rw [← hS] at this; omega
              · have := hN0.full iL' hS hne; omega
            exact ih g' iS iL' (by omega) (hiEq ▸ hN0)
      by_cases ha1 : Acc.card = 1
      · simp only [ha1, ↓reduceIte]
        have hAccEq : Acc = {iS} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hiSAcc) (by rw [card_singleton]; omega)).symm
        set S := colorClassOn V g iS
        have hSt : CleanState G V s S := ⟨filter_subset _ _, hNear.short, hIndOf iS, fun u hu => by
          obtain ⟨huV, huNS⟩ := mem_sdiff.mp hu
          have hguNeS : g u ≠ iS := fun e => huNS (mem_filter.mpr ⟨huV, e⟩)
          have hguNotAcc : g u ∉ Acc := by rw [hAccEq, mem_singleton]; exact hguNeS
          obtain ⟨w, hwS, huw⟩ := hSpec.2.1 (g u) hguNotAcc iS hiSAcc u (mem_filter.mpr ⟨huV, rfl⟩)
          exact card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hwS, huw⟩⟩⟩
        have h1 := solveOneAccFourOre_fn_spec G (iS := iS) hs hcard hAdm.1 hDeg5 hK4 hSt
        exact hDispatch _ (by rcases h1 with h | ⟨iL', hN', ha2'⟩; exact Or.inl h; exact Or.inr ⟨iL', hN', by omega⟩)
      · simp only [ha1, ↓reduceIte]
        by_cases ha2 : Acc.card = 2
        · simp only [ha2, ↓reduceIte]
          have hEr1 : (Acc.erase iS).card = 1 := by rw [card_erase_of_mem hiSAcc, ha2]
          cases hfX : (List.finRange 4).find? (fun c => decide (c ∈ Acc.erase iS)) with
          | none =>
            exfalso
            obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (Acc.erase iS).card)
            have hb := List.find?_eq_none.mp hfX c0 (List.mem_finRange c0)
            simp [hc0] at hb
          | some iX =>
            dsimp only
            have hiXEr : iX ∈ Acc.erase iS := by have := List.find?_some hfX; simpa using this
            have hiXAcc : iX ∈ Acc := mem_of_mem_erase hiXEr
            have hSX : iS ≠ iX := (mem_erase.mp hiXEr).1.symm
            have hiXEq : Acc.erase iS = {iX} :=
              (eq_of_subset_of_card_le (singleton_subset_iff.mpr hiXEr) (by rw [card_singleton]; omega)).symm
            have hAccEq : Acc = {iS, iX} := by rw [← insert_erase hiSAcc, hiXEq]
            have hXL : iX ≠ iL := fun e => hLacc (e ▸ hiXAcc)
            set S := colorClassOn V g iS
            set X := colorClassOn V g iX
            have hMarkX : ∃ m ∈ X, degIn G S m = 0 := by
              obtain ⟨p, _, hmp, hp1, hp0, hplast⟩ := hSpec.2.2 iX hiXAcc
              have hp2 : 2 ≤ p.length := by
                by_contra hlt; have h1 : p.length = 1 := by omega
                have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
                rw [hp0, hplast] at this; exact hSX this.symm
              have hstep := hmp.2 (p.length - 2) (by omega)
              have hlast : p[p.length - 2 + 1]'(by omega) = iS := by convert hplast using 2; omega
              set prev := p[p.length - 2]'(by omega)
              obtain ⟨u, hprevNeS, huP, huNoS⟩ := hstep
              rw [hlast] at hprevNeS huNoS
              have hprevAcc : prev ∈ Acc := by
                by_contra hn; obtain ⟨w, hwS, huw⟩ := hSpec.2.1 prev hn iS hiSAcc u huP; exact huNoS w hwS huw
              rw [hAccEq] at hprevAcc
              have hprevX : prev = iX := mem_singleton.mp ((mem_insert.mp hprevAcc).resolve_left hprevNeS)
              refine ⟨u, by change u ∈ colorClassOn V g iX; rw [← hprevX]; exact huP, ?_⟩
              rw [degIn, card_eq_zero]; ext w; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
              exact fun hw => huNoS w hw
            have hSt2 : TwoAccState4 G V s S X :=
              ⟨filter_subset _ _, filter_subset _ _, hDisjOf iS iX hSX, hNear.short, hNear.full iX hSX.symm hXL,
                hIndOf iS, hIndOf iX, hMarkX, fun u hu => by
                  obtain ⟨huV, huNA⟩ := mem_sdiff.mp hu
                  have hguNotAcc : g u ∉ Acc := fun h => by
                    rw [hAccEq] at h
                    rcases mem_insert.mp h with h1 | h2
                    · exact huNA (mem_union_left _ (mem_filter.mpr ⟨huV, h1⟩))
                    · exact huNA (mem_union_right _ (mem_filter.mpr ⟨huV, mem_singleton.mp h2⟩))
                  obtain ⟨wS, hwS, huS⟩ := hSpec.2.1 (g u) hguNotAcc iS hiSAcc u (mem_filter.mpr ⟨huV, rfl⟩)
                  obtain ⟨wX, hwX, huX⟩ := hSpec.2.1 (g u) hguNotAcc iX hiXAcc u (mem_filter.mpr ⟨huV, rfl⟩)
                  exact ⟨card_pos.mpr ⟨wS, (mem_nbrsIn G).mpr ⟨hwS, huS⟩⟩, card_pos.mpr ⟨wX, (mem_nbrsIn G).mpr ⟨hwX, huX⟩⟩⟩⟩
            have hBip2 : IsBipartiteOn G (V \ (S ∪ X)) := by
              refine ⟨colorClassOn V g iL, fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun hm => by
                rcases mem_union.mp hm with h1 | h2
                · exact hNear.ne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp hx).2)
                · exact hXL ((mem_filter.mp h2).2.symm.trans (mem_filter.mp hx).2)⟩, hIndOf iL, ?_⟩
              obtain ⟨i2, hi2Eq⟩ := card_eq_one.mp (show ((univ \ Acc).erase iL).card = 1 by
                rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hLacc⟩), card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ha2])
              have hi2Non : i2 ∈ univ \ Acc := mem_of_mem_erase (hi2Eq.symm ▸ mem_singleton_self i2)
              have hL2 : iL ≠ i2 := (mem_erase.mp (hi2Eq.symm ▸ mem_singleton_self i2)).1.symm
              have hS2 : iS ≠ i2 := fun e => (mem_sdiff.mp hi2Non).2 (e ▸ hiSAcc)
              have hX2 : iX ≠ i2 := fun e => (mem_sdiff.mp hi2Non).2 (e ▸ hiXAcc)
              have hEq2 : (V \ (S ∪ X)) \ colorClassOn V g iL = colorClassOn V g i2 := by
                ext x; simp only [S, X, colorClassOn, mem_sdiff, mem_union, mem_filter]
                constructor
                · rintro ⟨⟨hxV, h1⟩, h2⟩
                  have hcov : g x = iS ∨ g x = iX ∨ g x = iL ∨ g x = i2 :=
                    FourOreTwoPayer.fin4_cover hSX hNear.ne hS2 hXL hX2 hL2 (g x)
                  rcases hcov with h | h | h | h
                  · exact (h1 (Or.inl ⟨hxV, h⟩)).elim
                  · exact (h1 (Or.inr ⟨hxV, h⟩)).elim
                  · exact (h2 ⟨hxV, h⟩).elim
                  · exact ⟨hxV, h⟩
                · rintro ⟨hxV, h2⟩
                  refine ⟨⟨hxV, ?_⟩, fun ⟨_, h⟩ => hL2 (h.symm.trans h2)⟩
                  rintro (⟨_, h⟩ | ⟨_, h⟩); exact hS2 (h.symm.trans h2); exact hX2 (h.symm.trans h2)
              rw [hEq2]; exact hIndOf i2
            have h2 := solveTwoAccFourOre_fn_spec G (iS := iS) hs hcard hAdm hDeg5 hSt2 hBip2
            exact hDispatch _ (by rcases h2 with h | ⟨iL', hN', ha3'⟩; exact Or.inl h; exact Or.inr ⟨iL', hN', by omega⟩)
        · simp only [ha2, ↓reduceIte]
          have ha3 : Acc.card = 3 := by omega
          have hEr2 : (Acc.erase iS).card = 2 := by rw [card_erase_of_mem hiSAcc, ha3]
          set rem := (List.finRange 4).filter (fun c => decide (c ∈ Acc.erase iS))
          have hRemNd : rem.Nodup := (List.nodup_finRange 4).filter _
          have hRemToFin : rem.toFinset = Acc.erase iS := by ext c; simp [rem]
          have hRemLen : rem.length = 2 := by
            rw [← List.toFinset_card_of_nodup hRemNd, hRemToFin]; exact hEr2
          cases hrem : rem with
          | nil => rw [hrem] at hRemLen; simp at hRemLen
          | cons iX tl =>
            cases htl : tl with
            | nil => rw [hrem, htl] at hRemLen; simp at hRemLen
            | cons iH tl2 =>
              have htl2 : tl2 = [] := by
                rw [hrem, htl] at hRemLen; simp only [List.length_cons] at hRemLen
                exact List.eq_nil_of_length_eq_zero (by omega)
              subst htl2
              dsimp only
              have hXH : iX ≠ iH := by
                rw [hrem, htl] at hRemNd
                exact fun e => (List.nodup_cons.mp hRemNd).1 (e ▸ List.mem_cons_self)
              have hErEq : Acc.erase iS = {iX, iH} := by
                rw [← hRemToFin, hrem, htl]; simp
              have hiXAcc : iX ∈ Acc := mem_of_mem_erase (hErEq.symm ▸ mem_insert_self iX {iH})
              have hiHAcc : iH ∈ Acc := mem_of_mem_erase (hErEq.symm ▸ mem_insert_of_mem (mem_singleton_self iH))
              have hSX : iS ≠ iX := (mem_erase.mp (hErEq.symm ▸ mem_insert_self iX {iH})).1.symm
              have hSH : iS ≠ iH := (mem_erase.mp (hErEq.symm ▸ mem_insert_of_mem (mem_singleton_self iH))).1.symm
              have hXL : iX ≠ iL := fun e => hLacc (e ▸ hiXAcc)
              have hHL : iH ≠ iL := fun e => hLacc (e ▸ hiHAcc)
              have hAccEq : Acc = {iS, iX, iH} := by rw [← insert_erase hiSAcc, hErEq]
              set S0 := colorClassOn V g iS
              set X0 := colorClassOn V g iX
              set H0 := colorClassOn V g iH
              set B0 := colorClassOn V g iL
              have hU0 : S0 ∪ X0 ∪ H0 ∪ B0 = V := by
                ext x; simp only [S0, X0, H0, B0, colorClassOn, mem_union, mem_filter]
                constructor
                · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
                · intro hxV
                  have hcov : g x = iS ∨ g x = iX ∨ g x = iH ∨ g x = iL :=
                    FourOreTwoPayer.fin4_cover hSX hSH hNear.ne hXH hXL hHL (g x)
                  rcases hcov with h | h | h | h
                  · exact Or.inl (Or.inl (Or.inl ⟨hxV, h⟩))
                  · exact Or.inl (Or.inl (Or.inr ⟨hxV, h⟩))
                  · exact Or.inl (Or.inr ⟨hxV, h⟩)
                  · exact Or.inr ⟨hxV, h⟩
              have hOneDir : (∃ z ∈ X0, degIn G S0 z = 0) ∨ (∃ z ∈ H0, degIn G S0 z = 0) := by
                by_contra hNone; push Not at hNone
                obtain ⟨p, _, hmp, hp1, hp0, hplast⟩ := hSpec.2.2 iX hiXAcc
                have hp2 : 2 ≤ p.length := by
                  by_contra hlt; have h1 : p.length = 1 := by omega
                  have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
                  rw [hp0, hplast] at this; exact hSX this.symm
                have hstep := hmp.2 (p.length - 2) (by omega)
                have hlast : p[p.length - 2 + 1]'(by omega) = iS := by convert hplast using 2; omega
                set prev := p[p.length - 2]'(by omega)
                obtain ⟨u, hprevNeS, huP, huNoS⟩ := hstep
                rw [hlast] at hprevNeS huNoS
                have h0 : degIn G S0 u = 0 := by rw [degIn, card_eq_zero]; ext w; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]; exact fun hw => huNoS w hw
                have hprevAcc : prev ∈ Acc := by
                  by_contra hn; obtain ⟨w, hwS, huw⟩ := hSpec.2.1 prev hn iS hiSAcc u huP; exact huNoS w hwS huw
                rw [hAccEq] at hprevAcc
                rcases mem_insert.mp hprevAcc with hS | hXH'
                · exact hprevNeS hS
                · rcases mem_insert.mp hXH' with hX | hH
                  · exact hNone.1 u (by change u ∈ colorClassOn V g iX; rw [← hX]; exact huP) h0
                  · exact hNone.2 u (by change u ∈ colorClassOn V g iH; rw [← mem_singleton.mp hH]; exact huP) h0
              have hOrient3 : ∀ (iA iB : Fin 4) (A B : Finset (Fin N)),
                  A = colorClassOn V g iA → B = colorClassOn V g iB →
                  iA ∈ ({iX, iH} : Finset (Fin 4)) → iB ∈ ({iX, iH} : Finset (Fin 4)) → iA ≠ iB →
                  (∃ z ∈ A, degIn G S0 z = 0) → IsEqualOn G V 4 (orientThreeAcc4_fn G V S0 A B B0 s) := by
                intro iA iB A B hAeq hBeq hiA hiB hiAB ⟨z0, hz0A, hz0S0⟩
                have hSA : iS ≠ iA := by rcases mem_insert.mp hiA with rfl | h; exact hSX; exact (mem_singleton.mp h) ▸ hSH
                have hSB : iS ≠ iB := by rcases mem_insert.mp hiB with rfl | h; exact hSX; exact (mem_singleton.mp h) ▸ hSH
                have hAL : iA ≠ iL := by rcases mem_insert.mp hiA with rfl | h; exact hXL; exact (mem_singleton.mp h) ▸ hHL
                have hBL : iB ≠ iL := by rcases mem_insert.mp hiB with rfl | h; exact hXL; exact (mem_singleton.mp h) ▸ hHL
                have hiBAcc : iB ∈ Acc := by rcases mem_insert.mp hiB with rfl | h; exact hiXAcc; exact (mem_singleton.mp h) ▸ hiHAcc
                have hUAB : S0 ∪ A ∪ B ∪ B0 = V := by
                  rw [← hU0]; rcases mem_insert.mp hiA with rfl | h1 <;> rcases mem_insert.mp hiB with rfl | h2
                  · exact (hiAB rfl).elim
                  · rw [hAeq, hBeq, mem_singleton.mp h2]
                  · rw [hAeq, hBeq, mem_singleton.mp h1]; ext x; simp only [mem_union]
                    exact ⟨by rintro (((h|h)|h)|h); exact Or.inl (Or.inl (Or.inl h)); exact Or.inl (Or.inr h); exact Or.inl (Or.inl (Or.inr h)); exact Or.inr h,
                      by rintro (((h|h)|h)|h); exact Or.inl (Or.inl (Or.inl h)); exact Or.inl (Or.inr h); exact Or.inl (Or.inl (Or.inr h)); exact Or.inr h⟩
                  · exact (hiAB ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
                unfold orientThreeAcc4_fn
                cases hfB : CompUtil.findFin (fun mB => mB ∈ B ∧ degIn G S0 mB = 0) with
                | some wmB =>
                  simp only [Option.isSome_some, ↓reduceIte]
                  exact solveThreeAccFourOre_fn_spec G hs hAdm hDeg5
                    ⟨hUAB, hAeq ▸ hDisjOf iS iA hSA, hBeq ▸ hDisjOf iS iB hSB, hDisjOf iS iL hNear.ne,
                      hAeq ▸ hBeq ▸ hDisjOf iA iB hiAB, hAeq ▸ hDisjOf iA iL hAL, hBeq ▸ hDisjOf iB iL hBL,
                      hNear.short, hAeq ▸ hNear.full iA hSA.symm hAL, hBeq ▸ hNear.full iB hSB.symm hBL, hNear.long,
                      hIndOf iS, hAeq ▸ hIndOf iA, hBeq ▸ hIndOf iB, hIndOf iL, ⟨z0, hz0A, hz0S0⟩, ⟨wmB.1, wmB.2⟩⟩
                | none =>
                  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                  have hBdir : ¬ ∃ mB ∈ B, degIn G S0 mB = 0 := fun ⟨mB, hmB, h0⟩ =>
                    (CompUtil.findFin_eq_none_iff _).mp hfB mB ⟨hmB, h0⟩
                  cases hfZ : CompUtil.findFin (fun z => z ∈ A ∧ degIn G S0 z = 0) with
                  | none => exact ((CompUtil.findFin_eq_none_iff _).mp hfZ z0 ⟨hz0A, hz0S0⟩).elim
                  | some wz =>
                    rcases wz with ⟨z, hzA, hzS0⟩
                    dsimp only
                    have hBtoA : ∃ mB ∈ B, degIn G A mB = 0 := by
                      obtain ⟨p, _, hmp, hp1, hp0, hplast⟩ := hSpec.2.2 iB hiBAcc
                      have hp2 : 2 ≤ p.length := by
                        by_contra hlt; have h1 : p.length = 1 := by omega
                        have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
                        rw [hp0, hplast] at this; exact hSB this.symm
                      have hstep := hmp.2 0 (by omega)
                      rw [hp0] at hstep
                      obtain ⟨u, hstepNe, huB, huNoNxt⟩ := hstep
                      have hnxtAcc : p[1]'(by omega) ∈ Acc := by
                        suffices ∀ d, ∀ hk' : p.length - 1 - d < p.length, p[p.length - 1 - d] ∈ Acc by
                          have hEq : p.length - 1 - (p.length - 2) = 1 := by omega
                          convert this (p.length - 2) (by omega) using 2; exact hEq.symm
                        intro d; induction d with
                        | zero => intro _; have : p[p.length - 1 - 0] = p[p.length - 1]'(by omega) := by congr 1
                                  rw [this, hplast]; exact hiSAcc
                        | succ d ihd =>
                          intro hk'
                          by_cases hlt : d + 1 ≤ p.length - 1
                          · have hnextAcc : p[p.length - 1 - (d + 1) + 1]'(by omega) ∈ Acc := by
                              have hEq : p.length - 1 - (d + 1) + 1 = p.length - 1 - d := by omega
                              convert ihd (by omega) using 2
                            have hst := hmp.2 (p.length - 1 - (d + 1)) (by omega)
                            obtain ⟨v0, _, hv0, hv0no⟩ := hst
                            by_contra hnot; obtain ⟨w, hw, hvw⟩ := hSpec.2.1 _ hnot _ hnextAcc v0 hv0; exact hv0no w hw hvw
                          · have hEq : p.length - 1 - (d + 1) = p.length - 1 - d := by omega
                            convert ihd (by omega) using 2
                      rw [hAccEq] at hnxtAcc
                      have hnxtEqA : p[1]'(by omega) = iA := by
                        rcases mem_insert.mp hnxtAcc with hS | h12
                        · exfalso; apply hBdir; refine ⟨u, hBeq.symm ▸ huB, ?_⟩
                          rw [degIn, card_eq_zero]; ext w; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
                          exact fun hw => huNoNxt w (by change w ∈ colorClassOn V g (p[1]'(by omega)); rw [hS]; exact hw)
                        · rcases mem_insert.mp h12 with hX | hH
                          · rcases mem_insert.mp hiA with rfl | hA1; exact hX
                            · exfalso; have hiBeqX : iB = iX := by rcases mem_insert.mp hiB with rfl | hB1; rfl; exact (hiAB ((mem_singleton.mp hA1).trans (mem_singleton.mp hB1).symm)).elim
                              exact hstepNe (hiBeqX.trans hX.symm)
                          · rcases mem_insert.mp hiA with rfl | hA1
                            · exfalso; have hiBeqH : iB = iH := by rcases mem_insert.mp hiB with rfl | hB1; exact (hiAB rfl).elim; exact mem_singleton.mp hB1
                              exact hstepNe (hiBeqH.trans (mem_singleton.mp hH).symm)
                            · exact (mem_singleton.mp hH).trans (mem_singleton.mp hA1).symm
                      refine ⟨u, hBeq.symm ▸ huB, ?_⟩
                      rw [degIn, card_eq_zero]; ext w; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]
                      exact fun hw => huNoNxt w (by change w ∈ colorClassOn V g (p[1]'(by omega)); rw [hnxtEqA, ← hAeq]; exact hw)
                    obtain ⟨mB, hmBB, hmBA0⟩ := hBtoA
                    have hzNotS0 : z ∉ S0 := Finset.disjoint_right.mp (hAeq ▸ hDisjOf iS iA hSA) hzA
                    exact solveThreeAccFourOre_fn_spec G hs hAdm hDeg5
                      ⟨by have hUeq : (A.erase z) ∪ (insert z S0) ∪ B ∪ B0 = S0 ∪ A ∪ B ∪ B0 := by
                            ext x; simp only [mem_union, mem_insert, mem_erase]
                            by_cases hxz : x = z
                            · subst x; simp [hzA]
                            · simp only [hxz, false_or, ne_eq, not_false_eq_true, true_and]
                              exact ⟨by rintro (((h | h) | h) | h); exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inl (Or.inl h)); exact Or.inl (Or.inr h); exact Or.inr h,
                                by rintro (((h | h) | h) | h); exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inl (Or.inl h)); exact Or.inl (Or.inr h); exact Or.inr h⟩
                          exact hUeq.trans hUAB,
                        Finset.disjoint_left.mpr fun x h1 h2 => by rcases mem_insert.mp h2 with rfl | hS; exact (mem_erase.mp h1).1 rfl; exact Finset.disjoint_left.mp (hAeq ▸ hDisjOf iS iA hSA) hS (mem_of_mem_erase h1),
                        Disjoint.mono_left (erase_subset _ _) (hAeq ▸ hBeq ▸ hDisjOf iA iB hiAB),
                        Disjoint.mono_left (erase_subset _ _) (hAeq ▸ hDisjOf iA iL hAL),
                        Finset.disjoint_left.mpr fun x h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_left.mp (hAeq ▸ hBeq ▸ hDisjOf iA iB hiAB) hzA h2; exact Finset.disjoint_left.mp (hBeq ▸ hDisjOf iS iB hSB) hS h2,
                        Finset.disjoint_left.mpr fun x h1 h2 => by rcases mem_insert.mp h1 with rfl | hS; exact Finset.disjoint_left.mp (hAeq ▸ hDisjOf iA iL hAL) hzA h2; exact Finset.disjoint_left.mp (hDisjOf iS iL hNear.ne) hS h2,
                        hBeq ▸ hDisjOf iB iL hBL,
                        by have hAc : A.card = s := hAeq ▸ hNear.full iA hSA.symm hAL; rw [card_erase_of_mem hzA, hAc]; omega,
                        by rw [card_insert_of_notMem hzNotS0]; exact hNear.short,
                        hBeq ▸ hNear.full iB hSB.symm hBL, hNear.long,
                        fun a ha b hb => (hAeq ▸ hIndOf iA) a (mem_of_mem_erase ha) b (mem_of_mem_erase hb),
                        fun a ha b hb hab => by
                          rcases mem_insert.mp ha with haz | ha' <;> rcases mem_insert.mp hb with hbz | hb'
                          · rw [haz, hbz] at hab; exact G.loopless.irrefl _ hab
                          · rw [haz] at hab; have := card_pos.mpr ⟨b, (mem_nbrsIn G).mpr ⟨hb', hab⟩⟩; unfold degIn at hzS0; omega
                          · rw [hbz] at hab; have := card_pos.mpr ⟨a, (mem_nbrsIn G).mpr ⟨ha', hab.symm⟩⟩; unfold degIn at hzS0; omega
                          · exact hIndOf iS a ha' b hb' hab,
                        hBeq ▸ hIndOf iB, hIndOf iL,
                        ⟨z, mem_insert_self z S0, by rw [degIn, card_eq_zero]; ext w; simp only [mem_nbrsIn, notMem_empty, iff_false, not_and]; intro hw; exact (hAeq ▸ hIndOf iA) z hzA w (mem_of_mem_erase hw)⟩,
                        ⟨mB, hmBB, by have := (degIn_mono G (erase_subset z A) mB).trans (le_of_eq hmBA0); change degIn G (A.erase z) mB = 0; omega⟩⟩
              cases hfX0 : CompUtil.findFin (fun z => z ∈ X0 ∧ degIn G S0 z = 0) with
              | some wz =>
                simp only [Option.isSome_some, ↓reduceIte]
                exact hOrient3 iX iH X0 H0 rfl rfl (mem_insert_self iX {iH}) (mem_insert_of_mem (mem_singleton_self iH)) hXH ⟨wz.1, wz.2⟩
              | none =>
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                have hHdir : ∃ z ∈ H0, degIn G S0 z = 0 := hOneDir.resolve_left fun ⟨z, hz, h0⟩ =>
                  (CompUtil.findFin_eq_none_iff _).mp hfX0 z ⟨hz, h0⟩
                exact hOrient3 iH iX H0 X0 rfl rfl (mem_insert_of_mem (mem_singleton_self iH)) (mem_insert_self iX {iH}) hXH.symm hHdir

/-- Repair ANY near 4-coloring `g0` of an irreducible admissible graph `G[V]` (`Θ ≤ 8, Δ ≤ 5, K_4`-free)
into an **Equal 4-coloring** of `V`! -/
theorem repairNearFourOre (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} {g0 : Fin N → Fin 4} {iS0 iL0 : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hAdm : IsAdmissibleOn G V 4)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5) (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hNear0 : FixedPhase.Near G V g0 s iS0 iL0) :
    ∃ g : Fin N → Fin 4, IsEqualOn G V 4 g :=
  ⟨repairNearFourOre_fn G V s g0 iS0 iL0, repairNearFourOre_fn_spec G hs hcard hAdm hDeg5 hK4 hNear0⟩

/-- Computable edge-by-edge residual `r = 4` (`Θ ≤ 8, Δ ≤ 5, K_4`-free) loop. -/
def solveResidualFourOre_loop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) :
    List (Fin N × Fin N) → List (Fin N × Fin N) → (Fin N → Fin 4) → Fin N → Fin 4
  | [], _, c0 => c0
  | (u, v) :: tl, built, c0 =>
      let built' := (u, v) :: built
      let H' := graphOfEdgeList built'
      let c1 := holeRepairEdge H' V 4 u v c0
      let c1' :=
        match (List.finRange 4).find? (fun col => decide ((colorClassOn V c1 col).card = s - 1)),
              (List.finRange 4).find? (fun col => decide ((colorClassOn V c1 col).card = s + 1)) with
        | some iS, some iL => repairNearFourOre_fn H' V s c1 iS iL
        | _, _ => c1
      solveResidualFourOre_loop G V s tl built' c1'

/-- Computable residual unrestricted `r = 4` (`Θ ≤ 8, Δ ≤ 5, K_4`-free) solver. -/
def solveResidualFourOre_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) : Fin N → Fin 4 :=
  solveResidualFourOre_loop G V s (edgesInList G V) [] (initEqualColor V 4 (by decide))

theorem solveResidualFourOre_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s)
    (hAdm : IsAdmissibleOn G V 4) (hDeg5 : ∀ v ∈ V, degIn G V v ≤ 5)
    (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q) :
    IsEqualOn G V 4 (solveResidualFourOre_fn G V s) := by
  set es := edgesInList G V
  have hSubAdm : ∀ (built : List (Fin N × Fin N)), (∀ e ∈ built, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      let H := graphOfEdgeList built
      (∀ u v, H.Adj u v → G.Adj u v) ∧ IsAdmissibleOn H V 4 ∧ (∀ v ∈ V, degIn H V v ≤ 5) ∧
      (∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn H Q) := fun built hb => by
    have hle : ∀ u v, (graphOfEdgeList built).Adj u v → G.Adj u v := fun u v ⟨_, hm⟩ => by
      rcases hm with h | h; exact (hb (u, v) h).2.2; exact (hb (v, u) h).2.2.symm
    have hdegLe : ∀ v, degIn (graphOfEdgeList built) V v ≤ degIn G V v := fun v =>
      card_le_card fun z hz => (mem_nbrsIn G).mpr ⟨((mem_nbrsIn _).mp hz).1, hle v z ((mem_nbrsIn _).mp hz).2⟩
    refine ⟨hle, ⟨fun u hu v hv huv => by have := hAdm.1 u hu v hv (hle u v huv); have := hdegLe u; have := hdegLe v; omega,
      fun Q hQ hc hcl => hAdm.2.1 Q hQ hc fun a ha b hb hab => hle a b (hcl a ha b hb hab),
      fun A B hA hB hd ho h1 hlt hsum hall => hAdm.2.2 A B hA hB hd ho h1 hlt hsum fun a ha b hb => hle a b (hall a ha b hb)⟩,
      fun v hv => (hdegLe v).trans (hDeg5 v hv),
      fun Q hQ hc hcl => hK4 Q hQ hc fun a ha b hb hab => hle a b (hcl a ha b hb hab)⟩
  have hLoop : ∀ (rem built : List (Fin N × Fin N)) (c0 : Fin N → Fin 4),
      (∀ e ∈ built, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      (∀ e ∈ rem, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      (∀ e ∈ rem, e ∉ built ∧ (e.2, e.1) ∉ built) →
      rem.Nodup → (∀ e ∈ rem, e.1 < e.2) →
      IsEqualOn (graphOfEdgeList built) V 4 c0 →
      IsEqualOn (graphOfEdgeList (rem.reverse ++ built)) V 4 (solveResidualFourOre_loop G V s rem built c0) := by
    intro rem
    induction rem with
    | nil => intro built c0 _ _ _ _ _ hc; simpa [solveResidualFourOre_loop] using hc
    | cons e tl ih =>
      obtain ⟨u, v⟩ := e
      intro built c0 hbuilt hrest hfresh hnd hlt hc0
      set built' := (u, v) :: built
      have huv_m : u ∈ V ∧ v ∈ V ∧ G.Adj u v := hrest (u, v) List.mem_cons_self
      have hbuilt' : ∀ e' ∈ built', e'.1 ∈ V ∧ e'.2 ∈ V ∧ G.Adj e'.1 e'.2 := fun e' he' => by
        rcases List.mem_cons.mp he' with rfl | hm; exact huv_m; exact hbuilt e' hm
      set H' := graphOfEdgeList built'
      have ⟨_, hAdm', hDeg5', hK4'⟩ := hSubAdm built' hbuilt'
      have hne_uv : u ≠ v := G.ne_of_adj huv_m.2.2
      have huv_H' : H'.Adj u v := ⟨hne_uv, Or.inl List.mem_cons_self⟩
      have hdelEq : delEdge H' u v = graphOfEdgeList built := by
        ext a b; simp only [delEdge, H', built', graphOfEdgeList, List.mem_cons, Prod.mk.injEq]
        have hf := hfresh (u, v) List.mem_cons_self
        constructor
        · rintro ⟨⟨hab, (⟨rfl, rfl⟩ | h1) | (⟨rfl, rfl⟩ | h2)⟩, hnot⟩
          · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
          · exact ⟨hab, Or.inl h1⟩
          · exact (hnot (Or.inr ⟨rfl, rfl⟩)).elim
          · exact ⟨hab, Or.inr h2⟩
        · rintro ⟨hab, h1 | h2⟩
          · exact ⟨⟨hab, Or.inl (Or.inr h1)⟩, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact hf.1 h1; exact hf.2 h1⟩
          · exact ⟨⟨hab, Or.inr (Or.inr h2)⟩, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact hf.2 h2; exact hf.1 h2⟩
      set c1 := holeRepairEdge H' V 4 u v c0
      set c1' :=
        match (List.finRange 4).find? (fun col => decide ((colorClassOn V c1 col).card = s - 1)),
              (List.finRange 4).find? (fun col => decide ((colorClassOn V c1 col).card = s + 1)) with
        | some iS, some iL => repairNearFourOre_fn H' V s c1 iS iL
        | _, _ => c1
      have hc1 : IsEqualOn H' V 4 c1' := by
        rcases holeRepairEdge_spec H' (by decide : 3 ≤ 4) hcard hAdm'.1 hAdm'.2.1
            huv_m.1 huv_m.2.1 huv_H' (hdelEq.symm ▸ hc0) with hEq | hNear
        · dsimp only [c1']
          cases hfL : (List.finRange 4).find? (fun col => decide ((colorClassOn V c1 col).card = s + 1)) with
          | none =>
            cases (List.finRange 4).find? (fun col => decide ((colorClassOn V c1 col).card = s - 1)) <;> exact hEq
          | some iL =>
            exfalso
            have hiLc : (colorClassOn V c1 iL).card = s + 1 := by have := List.find?_some hfL; simpa using this
            have heqc : (colorClassOn V c1 iL).card = s := equalOn_class_card (by decide : 1 ≤ 4) hcard hEq iL
            omega
        · obtain ⟨iS0, iL0, hcl⟩ := nearOn_base_card (by decide : 2 ≤ 4) hcard hNear
          have hN0 : FixedPhase.Near H' V c1 s iS0 iL0 := ⟨hNear.1, hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2⟩
          dsimp only [c1']
          cases hfS : (List.finRange 4).find? (fun col => decide ((colorClassOn V c1 col).card = s - 1)) with
          | none =>
            exfalso
            have hb := List.find?_eq_none.mp hfS iS0 (List.mem_finRange iS0)
            have := hN0.short; simp [show (colorClassOn V c1 iS0).card = s - 1 by omega] at hb
          | some iS =>
            cases hfL : (List.finRange 4).find? (fun col => decide ((colorClassOn V c1 col).card = s + 1)) with
            | none =>
              exfalso
              have hb := List.find?_eq_none.mp hfL iL0 (List.mem_finRange iL0)
              simp [hN0.long] at hb
            | some iL =>
              have hiSc : (colorClassOn V c1 iS).card = s - 1 := by have := List.find?_some hfS; simpa using this
              have hiLc : (colorClassOn V c1 iL).card = s + 1 := by have := List.find?_some hfL; simpa using this
              have hSeq : iS = iS0 := by
                by_contra hne
                by_cases hL : iS = iL0
                · rw [hL] at hiSc; have := hN0.long; omega
                · have := hN0.full iS hne hL; omega
              have hLeq : iL = iL0 := by
                by_contra hne
                by_cases hS : iL = iS0
                · rw [hS] at hiLc; have := hN0.short; omega
                · have := hN0.full iL hS hne; omega
              subst hSeq; subst hLeq
              exact repairNearFourOre_fn_spec H' hs hcard hAdm' hDeg5' hK4' hN0
      have htl_fresh : ∀ e' ∈ tl, e' ∉ built' ∧ (e'.2, e'.1) ∉ built' := fun e' he' => by
        have ⟨hf1, hf2⟩ := hfresh e' (List.mem_cons_of_mem _ he')
        have hne1 : e' ≠ (u, v) := fun h => (List.nodup_cons.mp hnd).1 (h ▸ he')
        have hne2 : (e'.2, e'.1) ≠ (u, v) := fun h => by
          have hlt' := hlt e' (List.mem_cons_of_mem _ he')
          have h1 : e'.2 = u := congrArg Prod.fst h; have h2 : e'.1 = v := congrArg Prod.snd h
          have hlt0 : u < v := hlt (u, v) List.mem_cons_self
          rw [h1, h2] at hlt'; omega
        exact ⟨fun hm => by rcases List.mem_cons.mp hm with h | h <;> contradiction,
               fun hm => by rcases List.mem_cons.mp hm with h | h <;> contradiction⟩
      have hrec := ih built' c1' hbuilt' (fun e' he' => hrest e' (List.mem_cons_of_mem _ he'))
        htl_fresh (List.nodup_cons.mp hnd).2 (fun e' he' => hlt e' (List.mem_cons_of_mem _ he')) hc1
      have hlist_eq : ((u, v) :: tl).reverse ++ built = tl.reverse ++ built' := by simp [built', List.reverse_cons, List.append_assoc]
      rw [hlist_eq]; exact hrec
  have hrest : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2 := fun e he => by
    simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort] at he
    obtain ⟨u, hu, v, hv, h⟩ := he; split_ifs at h with hlt; cases h; exact ⟨hu, hv, hlt.2⟩
  have hlt : ∀ e ∈ es, e.1 < e.2 := fun e he => by
    simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort] at he
    obtain ⟨u, _, v, _, h⟩ := he; split_ifs at h with hlt'; cases h; exact hlt'.1
  have hnd : es.Nodup := by
    have hnd_vs := V.sort_nodup (· ≤ ·)
    unfold es edgesInList; rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, hnd_vs.imp_of_mem fun {u1 u2} _ _ hne p hp1 hp2 => by
      obtain ⟨v1, _, hv1⟩ := List.mem_filterMap.mp hp1; obtain ⟨v2, _, hv2⟩ := List.mem_filterMap.mp hp2
      split_ifs at hv1 with h1; split_ifs at hv2 with h2; cases hv1; cases hv2; exact hne rfl⟩
    have hinj : ∀ (l : List (Fin N)), l.Nodup →
        (l.filterMap (fun v => if u < v ∧ G.Adj u v then some (u, v) else none)).Nodup := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ihl =>
        intro hnd_l; have ⟨ha_not, hnd_tl⟩ := List.nodup_cons.mp hnd_l
        simp only [List.filterMap_cons]; split_ifs with hok
        · refine List.nodup_cons.mpr ⟨fun hm => ?_, ihl hnd_tl⟩
          obtain ⟨b, hb, hbeq⟩ := List.mem_filterMap.mp hm; split_ifs at hbeq with hok'; cases hbeq; exact ha_not hb
        · exact ihl hnd_tl
    exact hinj _ hnd_vs
  have hc := hLoop es [] (initEqualColor V 4 (by decide)) (fun _ h => by simp at h) hrest
    (fun _ _ => by simp) hnd hlt (initEqualColor_spec V (by decide) hcard)
  refine ⟨fun u hu v hv huv => ?_, hc.2⟩
  have hne : u ≠ v := G.ne_of_adj huv
  have hmem : (u, v) ∈ es.reverse ∨ (v, u) ∈ es.reverse := by
    rcases lt_or_gt_of_ne hne with h1 | h2
    · left; rw [List.mem_reverse]; simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
      exact ⟨u, hu, v, hv, by simp [h1, huv]⟩
    · right; rw [List.mem_reverse]; simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
      exact ⟨v, hv, u, hu, by simp [h2, huv.symm]⟩
  exact hc.1 u hu v hv ⟨hne, by simpa using hmem⟩

/-- **Residual Unrestricted `r = 4` (`Θ ≤ 8, Δ ≤ 5, K_4`-free) Equal 4-Coloring** via one-by-one
edge insertion (`holeRepairEdge_spec` + `repairNearFourOre_fn`)! -/
theorem solveResidualFourOre_exists (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s)
    (hAdm : IsAdmissibleOn G V 4) (hDeg5 : ∀ v ∈ V, degIn G V v ≤ 5)
    (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q) :
    ∃ g : Fin N → Fin 4, IsEqualOn G V 4 g :=
  ⟨solveResidualFourOre_fn G V s, solveResidualFourOre_fn_spec G hs hcard hAdm hDeg5 hK4⟩

/-- **Computable Unrestricted Ordinary `r = 4` (`Θ ≤ 8`, `4 ∣ |V|`) Solver** via `section6Solve 4`! -/
def solveOrdinaryFourOre_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) : Fin N → Fin 4 :=
  (section6Solve 4 (by decide) (fun G' _ V' s' => solveResidualFourOre_fn G' V' s') (s + 1) G V s).1

theorem solveOrdinaryFourOre_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} (hs : 1 ≤ s) (hcard : V.card = 4 * s)
    (hAdm : IsAdmissibleOn G V 4) :
    IsEqualOn G V 4 (solveOrdinaryFourOre_fn G V s) := by
  have hCap8 : ∀ v ∈ V, degIn G V v ≤ 8 := fun v hv => by
    by_cases h0 : degIn G V v = 0; · omega
    · obtain ⟨w, hw⟩ := card_pos.mp (by unfold degIn at h0; omega : 0 < (nbrsIn G V v).card)
      obtain ⟨hwV, hvw⟩ := (mem_nbrsIn G).mp hw
      have ho := hAdm.1 v hv w hwV hvw; omega
  exact (section6Solve_spec 4 (by decide) 8 (by decide)
    (fun G' _ V' s' => solveResidualFourOre_fn G' V' s')
    (fun G' _ V' s' hs3 hVc hAdm' hdeg5 _ hnoK4 =>
      solveResidualFourOre_fn_spec G' (by omega) hVc hAdm' hdeg5 hnoK4)
    (s + 1) G V s (by omega) hs hcard hAdm hCap8).1

/-- **Complete Unrestricted Ordinary `r = 4` (`Θ ≤ 8`, `4 ∣ |V|`) Construction** via `section6Solve 4` (`dCap = 8`)! -/
theorem solveOrdinaryFourOre_exists (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} (hs : 1 ≤ s) (hcard : V.card = 4 * s)
    (hAdm : IsAdmissibleOn G V 4) :
    ∃ g : Fin N → Fin 4, IsEqualOn G V 4 g :=
  ⟨solveOrdinaryFourOre_fn G V s, solveOrdinaryFourOre_fn_spec G hs hcard hAdm⟩

/-- **Computable Unrestricted Equitable Ordinary `r = 4` (`Θ ≤ 8`, arbitrary order `C.card`) Solver**! -/
def solveOrdinaryFourOreEquitable_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : Finset (Fin N)) : Fin N → Fin 4 :=
  if C.card = 0 then fun _ => 0
  else
    let pad := (4 - C.card % 4) % 4
    let cp := solveOrdinaryFourOre_fn (BicliqueTransfer.paddedGraph G pad)
      (BicliqueTransfer.paddedSet C pad) ((C.card + pad) / 4)
    fun v => cp (Fin.castAdd pad v)

theorem solveOrdinaryFourOreEquitable_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C : Finset (Fin N)} (hAdm : IsAdmissibleOn G C 4) :
    BicliqueTransfer.IsEquitableOn G C 4 (solveOrdinaryFourOreEquitable_fn G C) := by
  unfold solveOrdinaryFourOreEquitable_fn
  by_cases h0 : C.card = 0
  · simp only [h0, ↓reduceIte]
    have hCe : C = ∅ := Finset.card_eq_zero.mp h0; subst hCe
    exact ⟨fun _ h => by simp at h, fun _ _ => by simp [colorClassOn]⟩
  · simp only [h0, ↓reduceIte]
    set pad := (4 - C.card % 4) % 4
    have hpad_lt : pad < 4 := Nat.mod_lt _ (by decide)
    have hdiv4 : (C.card + pad) % 4 = 0 := by unfold pad; omega
    have hs1 : 1 ≤ (C.card + pad) / 4 := by omega
    have hps := BicliqueTransfer.paddedSet_spec G (C := C) (r := 4) hpad_lt
    have hcard_eq : (BicliqueTransfer.paddedSet C pad).card = 4 * ((C.card + pad) / 4) := by rw [hps.1]; omega
    have hcp := solveOrdinaryFourOre_fn_spec (BicliqueTransfer.paddedGraph G pad) hs1 hcard_eq (hps.2.2.2.2.2.1 hAdm)
    exact hps.2.2.2.2.2.2 _ hcp

/-- **Unrestricted Equitable Ordinary `r = 4` (`Θ ≤ 8`, arbitrary order `C.card`)** via `< 4`-vertex padding! -/
theorem solveOrdinaryFourOreEquitable_exists (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C : Finset (Fin N)} (hAdm : IsAdmissibleOn G C 4) :
    ∃ g : Fin N → Fin 4, BicliqueTransfer.IsEquitableOn G C 4 g :=
  ⟨solveOrdinaryFourOreEquitable_fn G C, solveOrdinaryFourOreEquitable_fn_spec G hAdm⟩

/-- **Computable Full Unrestricted `r = 4` (`Θ ≤ 8`) Solver** (100% computable, ZERO `.choose`!). -/
def solveFourOre_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) : Option (Fin N → Fin 4) :=
  (BicliqueTransfer.solveByComponents G V 4 (by decide) (solveOrdinaryFourOreEquitable_fn G)).1

/-- **FULL UNRESTRICTED FOUR-COLOR THEOREM (`Θ(G[V]) ≤ 8`, NO `Δ ≤ 4` RESTRICTION!)**:
For EVERY graph `G[V]` with `HasOreOn G V 8`, `solveFourOre_fn` produces either an equitable
4-coloring of `V`, OR `none` with a `K_5` clique component / odd-shore `K_{m, 8-m}` rigid certificate! -/
theorem solveFourOre_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} (hOre : HasOreOn G V 8) :
    match solveFourOre_fn G V with
    | some c => IsEquitableOn G V 4 c
    | none =>
      (∃ C ⊆ V, BicliqueTransfer.IsCliqueExceptionOn G 4 C) ∨
      (∃ B ⊆ V, BicliqueTransfer.IsOddShoreBicliqueOn G 4 B ∧ IsRigidOn G (V \ B) 4) := by
  have hOrd : ∀ C ∈ componentsOf G V, BicliqueTransfer.classifyComp G 4 C = BicliqueTransfer.CompKind.ordinary →
      BicliqueTransfer.IsEquitableOn G C 4 (solveOrdinaryFourOreEquitable_fn G C) := fun C hCm hkind => by
    obtain ⟨hCV, hCne, hCcl, hCconn⟩ := (componentsOf_spec G V).1 C hCm
    exact solveOrdinaryFourOreEquitable_fn_spec G
      ((BicliqueTransfer.classifyComp_spec G (by decide) hOre hCV hCne hCcl hCconn).2.2.2.2 hkind)
  have hcert := BicliqueTransfer.solveByComponents_certificate G (by decide : 3 ≤ 4) hOre
    (solveOrdinaryFourOreEquitable_fn G) hOrd
  unfold solveFourOre_fn
  cases hres : (BicliqueTransfer.solveByComponents G V 4 (by decide) (solveOrdinaryFourOreEquitable_fn G)).1 with
  | none => exact hcert.1 hres
  | some c => exact hcert.2.1 c hres

theorem solveFourOre_full (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} (hOre : HasOreOn G V 8) :
    (∃ c : Fin N → Fin 4, IsEquitableOn G V 4 c) ∨
    (∃ C ⊆ V, BicliqueTransfer.IsCliqueExceptionOn G 4 C) ∨
    (∃ B ⊆ V, BicliqueTransfer.IsOddShoreBicliqueOn G 4 B ∧ IsRigidOn G (V \ B) 4) := by
  have h := solveFourOre_fn_spec G hOre
  cases hres : solveFourOre_fn G V with
  | some c => rw [hres] at h; exact Or.inl ⟨c, h⟩
  | none => rw [hres] at h; exact Or.inr h

end KKMS.FourOreOnePayer
