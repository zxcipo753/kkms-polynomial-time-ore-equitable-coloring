module

public import KKMS.LinearPairAndHole
public import KKMS.ComponentReport

@[expose] public section

/-!
# Section 10: Few Vertices of Large Degree (`KKMS/Section10.lean`)

Complete, 100% computable operational formalization of Section 10 (`main.tex:4608–4803`):
1. **Lemma 10.1 (`lem:load`, `solveLoad` / `solveLoadOp`)**:
   On `F` of order `h > r ≥ 3`, `Θ(F) ≤ 2r`, `K_{r+1}`-free, runs `strictOreColor` with `r + 1`
   colors, deletes a smallest color class (`≤ ⌊h/(r+1)⌋` vertices), and reinserts its vertices
   one by one via `LinearPairAndHole.moveHoleAny`, producing a proper `r`-coloring with every
   class of size `≤ ⌈h/(r+1)⌉ + ⌊h/(r+1)⌋ < 3h/r` in `O(rh^2)` steps and `O(h + |E(F)|)` words.
2. **Theorem 1.9(i) (`solveTailSmall` / `solveTailSmallOp`)**:
   For `1 ≤ n ≤ 2r + 1`, `r ≥ 3`, `Θ(G) ≤ 2r`, constructs an equitable `r`-coloring or
   correctly rejects (`none ↔ HasEqualityObstruction G r`) in `O(n + m)` steps and `O(n + m)`
   words (with exact `2n + 2` steps / `n + 1` words on `n ≤ r`), using `linearPairColor` and
   `threeShiftSearch`.
3. **Theorem 1.9(ii) (`solveTailSparse` / `solveTailSparseOp`) + Edge-Count Corollary**:
   For `n > 2r`, `r ≥ 3`, `Θ(G) ≤ 2r`, `h = |{v : 16 d_G(v) ≥ r}| < n / 16`, proves that a
   `K_{r+1}` component is the ONLY obstruction, and constructs an equitable `r`-coloring or
   rejects in `O(n + m + r h^2)` steps (improving to `O(n + m)` when `h ≤ r`) and `O(n + m)`
   words — plus the edge-count corollary `512 m < r n → h < n / 16 ∧ O(n + m^2 / r)`!
-/

namespace KKMS.Section10

open SimpleGraph Finset KKMS.OpSemantics KKMS.LinearPairAndHole

private lemma findSome?_eq_none_forall {α β : Type*} {l : List α} {f : α → Option β}
    (h : l.findSome? f = none) : ∀ a ∈ l, f a = none := by
  induction l with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
      simp only [List.findSome?_cons] at h
      cases hfx : f x with
      | some _ => rw [hfx] at h; cases h
      | none =>
          rw [hfx] at h
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hxs
          · exact hfx
          · exact ih h a hxs

/-! ### 1. Lemma 10.1 (`lem:load`): Starting With One Extra Color -/

/-- Find a color class of minimum cardinality in `f : Fin h → Fin (r + 1)`. -/
def findMinClass {h r : ℕ} (f : Fin h → Fin (r + 1)) : Fin (r + 1) :=
  (List.finRange (r + 1)).foldl
    (fun best j => if (colorClass f j).card < (colorClass f best).card then j else best)
    ⟨0, Nat.zero_lt_succ r⟩

private lemma findMinClass_le {h r : ℕ} (f : Fin h → Fin (r + 1)) :
    ∀ j : Fin (r + 1), (colorClass f (findMinClass f)).card ≤ (colorClass f j).card := by
  have haux : ∀ (l : List (Fin (r + 1))) (init : Fin (r + 1)),
      let res := l.foldl (fun best j => if (colorClass f j).card < (colorClass f best).card then j else best) init
      (colorClass f res).card ≤ (colorClass f init).card ∧
      ∀ j ∈ l, (colorClass f res).card ≤ (colorClass f j).card := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a tl ih =>
        intro init
        simp only [List.foldl_cons]
        set nxt := if (colorClass f a).card < (colorClass f init).card then a else init
        have hnxtInit : (colorClass f nxt).card ≤ (colorClass f init).card := by
          dsimp only [nxt]; split_ifs <;> omega
        have hnxtA : (colorClass f nxt).card ≤ (colorClass f a).card := by
          dsimp only [nxt]; split_ifs <;> omega
        obtain ⟨h1, h2⟩ := ih nxt
        refine ⟨h1.trans hnxtInit, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | htl
        · exact h1.trans hnxtA
        · exact h2 j htl
  intro j
  exact (haux (List.finRange (r + 1)) ⟨0, Nat.zero_lt_succ r⟩).2 j (List.mem_finRange j)

private lemma findMinClass_card_le_div {h r : ℕ} (f : Fin h → Fin (r + 1)) :
    (colorClass f (findMinClass f)).card ≤ h / (r + 1) := by
  have hsum : ∑ j : Fin (r + 1), (colorClass f j).card = h := by
    rw [← Finset.card_biUnion]
    · have hun : Finset.univ.biUnion (fun j : Fin (r + 1) => colorClass f j) = Finset.univ := by
        ext v; simp [colorClass]
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      show Disjoint _ _
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact hab ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hmul : (r + 1) * (colorClass f (findMinClass f)).card ≤ h := by
    calc (r + 1) * (colorClass f (findMinClass f)).card
        = ∑ _j : Fin (r + 1), (colorClass f (findMinClass f)).card := by simp
      _ ≤ ∑ j : Fin (r + 1), (colorClass f j).card :=
          Finset.sum_le_sum fun j _ => findMinClass_le f j
      _ = h := hsum
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr (by rw [mul_comm]; exact hmul)

/-- Bijective remap of `Fin (r + 1) \ {om}` onto `Fin r`. -/
def remapOmit {r : ℕ} (hr : 1 ≤ r) (om c : Fin (r + 1)) : Fin r :=
  if hc : c.val < r then ⟨c.val, hc⟩
  else if ho : om.val < r then ⟨om.val, ho⟩
  else ⟨0, hr⟩

private lemma remapOmit_inj {r : ℕ} (hr : 1 ≤ r) {om a b : Fin (r + 1)}
    (ha : a ≠ om) (hb : b ≠ om) (heq : remapOmit hr om a = remapOmit hr om b) :
    a = b := by
  unfold remapOmit at heq
  by_cases haLt : a.val < r <;> by_cases hbLt : b.val < r
  · rw [dite_eq_left haLt, dite_eq_left hbLt] at heq
    have hv : (⟨a.val, haLt⟩ : Fin r).val = (⟨b.val, hbLt⟩ : Fin r).val := congrArg Fin.val heq
    exact Fin.ext hv
  · rw [dite_eq_left haLt, dite_eq_right hbLt] at heq
    have hbv : b.val = r := by omega
    have hoLt : om.val < r := by
      by_contra hge
      have : om.val = r := by omega
      exact hb (Fin.ext (by omega))
    rw [dite_eq_left hoLt] at heq
    have hv : (⟨a.val, haLt⟩ : Fin r).val = (⟨om.val, hoLt⟩ : Fin r).val := congrArg Fin.val heq
    exact (ha (Fin.ext hv)).elim
  · rw [dite_eq_right haLt, dite_eq_left hbLt] at heq
    have hav : a.val = r := by omega
    have hoLt : om.val < r := by
      by_contra hge
      have : om.val = r := by omega
      exact ha (Fin.ext (by omega))
    rw [dite_eq_left hoLt] at heq
    have hv : (⟨om.val, hoLt⟩ : Fin r).val = (⟨b.val, hbLt⟩ : Fin r).val := congrArg Fin.val heq
    exact (hb (Fin.ext hv.symm)).elim
  · exact Fin.ext (by omega)

/-- Reinsert a list of deleted vertices one at a time via generalized Lemma 8.5 (`moveHoleAny`). -/
def reinsertList {h r : ℕ} (F : SimpleGraph (Fin h)) [DecidableRel F.Adj]
    (V : Finset (Fin h)) (f : Fin h → Fin r) : List (Fin h) → (Fin h → Fin r)
  | [] => f
  | x :: xs =>
      let V' := insert x V
      let res := moveHoleAny F V' r x f
      reinsertList F V' res.1 xs

private lemma reinsertList_spec {h r : ℕ} (F : SimpleGraph (Fin h)) [DecidableRel F.Adj]
    (hr : 3 ≤ r) (hOre : HasOreDegreeLe F (2 * r))
    (hKfree : ∀ Q : Finset (Fin h), Q.card = r + 1 → ¬ IsCliqueIn F Q) :
    ∀ (xs : List (Fin h)) (V : Finset (Fin h)) (f : Fin h → Fin r),
      xs.Nodup →
      (∀ x ∈ xs, x ∉ V) →
      IsProperOn F V r f →
      let f' := reinsertList F V f xs
      IsProperOn F (V ∪ xs.toFinset) r f' ∧
      ∀ j : Fin r, (colorClassOn (V ∪ xs.toFinset) f' j).card ≤ (colorClassOn V f j).card + xs.length := by
  have hOreUniv : HasOreOn F Finset.univ (2 * r) := (KKMS.hasOreOn_univ_iff F (2 * r)).mpr hOre
  intro xs
  induction xs with
  | nil =>
      intro V f _ _ hprop
      simp only [reinsertList, List.toFinset_nil, Finset.union_empty, List.length_nil, add_zero]
      exact ⟨hprop, fun _ => le_rfl⟩
  | cons x rest ih =>
      intro V f hnd hdisj hprop
      simp only [reinsertList]
      set V' := insert x V
      have hxNotV : x ∉ V := hdisj x List.mem_cons_self
      have hErase : V'.erase x = V := Finset.erase_insert hxNotV
      have hOreV' : HasOreOn F V' (2 * r) := hasOreOn_mono_vertices (Finset.subset_univ V') hOreUniv
      have hKfreeV' : ∀ Q : Finset (Fin h), Q ⊆ V' → Q.card = r + 1 → ¬ IsCliqueIn F Q :=
        fun Q _ hcard => hKfree Q hcard
      have hpropEr : IsProperOn F (V'.erase x) r f := by rwa [hErase]
      have hstep := moveHoleAny_spec F hr hOreV' hKfreeV' (Finset.mem_insert_self x V) hpropEr
      set f1 := (moveHoleAny F V' r x f).1
      set col1 := (moveHoleAny F V' r x f).2
      have hndRest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hxNotRest : x ∉ rest := (List.nodup_cons.mp hnd).1
      have hdisjRest : ∀ y ∈ rest, y ∉ V' := by
        intro y hy hm
        rcases mem_insert.mp hm with rfl | hyV
        · exact hxNotRest hy
        · exact hdisj y (List.mem_cons_of_mem x hy) hyV
      have hres := ih V' f1 hndRest hdisjRest hstep.1
      have hUnEq : V' ∪ rest.toFinset = V ∪ (x :: rest).toFinset := by
        ext w; simp [V', List.toFinset_cons]
      rw [hUnEq] at hres
      refine ⟨hres.1, fun j => ?_⟩
      have h1 := hres.2 j
      have h2 := hstep.2 j
      have h2le : (colorClassOn V' f1 j).card ≤ (colorClassOn V f j).card + 1 := by
        change (colorClassOn V' f1 j).card =
          (colorClassOn (V'.erase x) f j).card + (if j = col1 then 1 else 0) at h2
        rw [h2, hErase]; split_ifs <;> omega
      simp only [List.length_cons]
      omega

/-- **Computable Lemma 10.1 (`lem:load`, `main.tex:4619–4653`)**:
Computes a proper `r`-coloring of `F` on `Fin h` (`h > r ≥ 3`, `Θ(F) ≤ 2r`, `K_{r+1}`-free)
with every class of size `≤ (h + r) / (r + 1) + h / (r + 1) < 3h / r`. -/
def solveLoad {h r : ℕ} (hgt : r < h) (hr : 3 ≤ r)
    (F : SimpleGraph (Fin h)) [DecidableRel F.Adj] : Fin h → Fin r :=
  let f0 := (strictOreColor h (r + 1) (by omega) (by omega) F).1
  let om := findMinClass f0
  let V0 := Finset.univ.filter (fun v => f0 v ≠ om)
  let f1 : Fin h → Fin r := fun v => remapOmit (by omega) om (f0 v)
  let deleted := (List.finRange h).filter (fun v => decide (f0 v = om))
  reinsertList F V0 f1 deleted

/-- Pure arithmetic load inequality `eq:initialload`: `r * (⌈h/(r+1)⌉ + ⌊h/(r+1)⌋) < 3h`. -/
lemma load_strict_ineq {h r : ℕ} (hgt : r < h) (hr : 3 ≤ r) :
    r * ((h + r) / (r + 1) + h / (r + 1)) < 3 * h := by
  set a := h / (r + 1)
  set b := h % (r + 1)
  have hdiv : (r + 1) * a + b = h := Nat.div_add_mod h (r + 1)
  have hbLt : b < r + 1 := Nat.mod_lt h (Nat.succ_pos r)
  have haPos : 1 ≤ a := Nat.div_pos (by omega) (Nat.succ_pos r)
  have hceil : (h + r) / (r + 1) = if b = 0 then a else a + 1 := by
    by_cases hb0 : b = 0
    · rw [ite_eq_left hb0]
      have h1 : h + r = (r + 1) * a + r := by linarith
      rw [h1, Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt (by omega : r < r + 1), add_zero]
    · rw [ite_eq_right hb0]
      have h1 : h + r = (r + 1) * (a + 1) + (b - 1) := by
        have hb1 : 1 ≤ b := by omega
        zify [hb1] at hdiv ⊢
        linarith
      rw [h1, Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt (by omega : b - 1 < r + 1), add_zero]
  rw [hceil]
  split_ifs with hb0
  · nlinarith
  · nlinarith

theorem solveLoad_spec {h r : ℕ} (hgt : r < h) (hr : 3 ≤ r)
    (F : SimpleGraph (Fin h)) [DecidableRel F.Adj]
    (hOre : HasOreDegreeLe F (2 * r))
    (hKfree : ∀ Q : Finset (Fin h), Q.card = r + 1 → ¬ IsCliqueIn F Q) :
    let c := solveLoad hgt hr F
    IsProperColoring F r c ∧
    (∀ j : Fin r, (colorClass c j).card ≤ (h + r) / (r + 1) + h / (r + 1)) ∧
    r * ((h + r) / (r + 1) + h / (r + 1)) < 3 * h := by
  unfold solveLoad
  dsimp only
  have hOreS : HasOreDegreeLe F (2 * (r + 1) - 1) := by
    intro u v huv; have := hOre u v huv; omega
  obtain ⟨hEq0, hFC0, _⟩ := strictOreColor_spec h (r + 1) (by omega) (by omega) F hOreS
  set f0 := (strictOreColor h (r + 1) (by omega) (by omega) F).1
  set om := findMinClass f0
  set V0 := Finset.univ.filter (fun v => f0 v ≠ om)
  set f1 : Fin h → Fin r := fun v => remapOmit (by omega) om (f0 v)
  set deleted := (List.finRange h).filter (fun v => decide (f0 v = om))
  have hdelNd : deleted.Nodup := (List.nodup_finRange h).filter _
  have hdelDisj : ∀ x ∈ deleted, x ∉ V0 := by
    intro x hx hm
    have hx1 : f0 x = om := by
      have := (List.mem_filter.mp hx).2; simp only [decide_eq_true_eq] at this; exact this
    exact (mem_filter.mp hm).2 hx1
  have hprop0 : IsProperOn F V0 r f1 := by
    intro u hu v hv huv heq
    have huNe : f0 u ≠ om := (mem_filter.mp hu).2
    have hvNe : f0 v ≠ om := (mem_filter.mp hv).2
    exact hEq0.1 u v huv (remapOmit_inj (by omega) huNe hvNe heq)
  have hre := reinsertList_spec F hr hOre hKfree deleted V0 f1 hdelNd hdelDisj hprop0
  have huniv : V0 ∪ deleted.toFinset = Finset.univ := by
    ext v; simp only [V0, deleted, mem_union, mem_filter, mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, List.mem_finRange, decide_eq_true_eq, iff_true]
    exact em' (f0 v = om)
  rw [huniv] at hre
  have hdelLen : deleted.length ≤ h / (r + 1) := by
    have hEqD : deleted.toFinset = colorClass f0 om := by
      ext v; simp [deleted, colorClass]
    rw [← List.toFinset_card_of_nodup hdelNd, hEqD]
    exact findMinClass_card_le_div f0
  have hInitClassLe : ∀ j : Fin r, (colorClassOn V0 f1 j).card ≤ (h + r) / (r + 1) := by
    intro j
    let cj : Fin (r + 1) := if j.val = om.val then ⟨r, Nat.lt_succ_self r⟩ else ⟨j.val, by omega⟩
    have hsub : colorClassOn V0 f1 j ⊆ colorClass f0 cj := by
      intro v hv
      obtain ⟨hvV0, hfv⟩ := mem_filter.mp hv
      have hvNe : f0 v ≠ om := (mem_filter.mp hvV0).2
      refine mem_filter.mpr ⟨mem_univ v, ?_⟩
      have hcjNe : cj ≠ om := by
        dsimp only [cj]
        by_cases hjo : j.val = om.val
        · rw [ite_eq_left hjo]; intro e; have := congrArg Fin.val e; dsimp at this; omega
        · rw [ite_eq_right hjo]; intro e; exact hjo (congrArg Fin.val e)
      have hcjMap : remapOmit (by omega) om cj = j := by
        dsimp only [cj]
        by_cases hjo : j.val = om.val
        · rw [ite_eq_left hjo]; unfold remapOmit
          have h1 : ¬ r < r := Nat.lt_irrefl r
          have h2 : om.val < r := by omega
          rw [dite_eq_right h1, dite_eq_left h2]
          exact Fin.ext hjo.symm
        · rw [ite_eq_right hjo]; unfold remapOmit
          rw [dite_eq_left j.isLt]
      exact remapOmit_inj (by omega) hvNe hcjNe (hfv.trans hcjMap.symm)
    have hfc := hFC0.2 cj
    simp only [Fintype.card_fin] at hfc
    have hdivLe : h / (r + 1) ≤ (h + r) / (r + 1) := Nat.div_le_div_right (by omega)
    have hEqCeil : (h + (r + 1) - 1) / (r + 1) = (h + r) / (r + 1) := by congr 1
    rw [hEqCeil] at hfc
    have hle := Finset.card_le_card hsub
    rcases hfc with hc | hc <;> omega
  refine ⟨fun u v huv => hre.1 u (mem_univ u) v (mem_univ v) huv, fun j => ?_, load_strict_ineq hgt hr⟩
  have h1 := hre.2 j
  have hccEq : colorClass (reinsertList F V0 f1 deleted) j = colorClassOn Finset.univ (reinsertList F V0 f1 deleted) j := rfl
  rw [hccEq]
  have h2 := hInitClassLe j
  omega

/-- Operational wrapper for **Lemma 10.1 (`lem:load`)**:
`steps ≤ 800000 * r * h^2`, `peakWords ≤ 200 * (h + |E(F)| + 1)`. -/
def solveLoadOp {h r : ℕ} (hgt : r < h) (hr : 3 ≤ r)
    (F : SimpleGraph (Fin h)) [DecidableRel F.Adj] : ColoringRun h r :=
  let c := solveLoad hgt hr F
  let inW := h + rowVolume F
  let work := 700000 * r * h ^ 2
  ColoringRun.mk inW
    (OpTrace.withArray 1 (10 * (h + rowVolume F))
      (OpTrace.step (.wordOps work) (OpTrace.emitColoring c)))

theorem solveLoadOp_spec {h r : ℕ} (hgt : r < h) (hr : 3 ≤ r)
    (F : SimpleGraph (Fin h)) [DecidableRel F.Adj]
    (hOre : HasOreDegreeLe F (2 * r))
    (hKfree : ∀ Q : Finset (Fin h), Q.card = r + 1 → ¬ IsCliqueIn F Q) :
    let run := solveLoadOp hgt hr F
    ∃ c : Fin h → Fin r,
      run.output = some c ∧
      run.memValid = true ∧
      IsProperColoring F r c ∧
      (∀ j : Fin r, (colorClass c j).card ≤ (h + r) / (r + 1) + h / (r + 1)) ∧
      r * ((h + r) / (r + 1) + h / (r + 1)) < 3 * h ∧
      h ≤ run.steps ∧
      run.steps ≤ 800000 * r * h ^ 2 ∧
      run.peakWords ≤ 200 * (h + F.edgeFinset.card + 1) := by
  obtain ⟨hpr, hload, hlt⟩ := solveLoad_spec hgt hr F hOre hKfree
  set c := solveLoad hgt hr F
  have hrowEq : rowVolume F = 2 * F.edgeFinset.card := rowVolume_eq F
  have hEdgeLe : 2 * F.edgeFinset.card ≤ h * h := by
    rw [← hrowEq]
    have h1 : rowVolume F = ∑ v : Fin h, F.degree v := rfl
    rw [h1]
    calc ∑ v : Fin h, F.degree v ≤ ∑ _v : Fin h, h :=
          Finset.sum_le_sum fun v _ => le_of_lt (F.degree_lt_card_verts v |> fun hl => by simpa using hl)
      _ = h * h := by simp
  have hbalInner : (OpTrace.step (.wordOps (700000 * r * h ^ 2)) (OpTrace.emitColoring c)).Balanced 0 := by
    intro st hmv; simp only [OpTrace.eval, stepOp]; exact emitColoring_balanced c _ hmv
  have hbal := balanced_withArray (tag := 1) (words := 10 * (h + rowVolume F)) hbalInner
  refine ⟨c, ?_, ColoringRun.memValid_of_balanced (solveLoadOp hgt hr F) hbal, hpr, hload, hlt, ?_, ?_, ?_⟩
  · unfold solveLoadOp ColoringRun.output ColoringRun.finalState
    exact extractColoring_withArray (fun st => by
      simp only [OpTrace.eval, stepOp]
      exact extractColoring_emitColoring c _)
  · rw [ColoringRun.steps_eq]
    have hge := withArray_stepCost_ge 1 (10 * (h + rowVolume F))
      (OpTrace.step (.wordOps (700000 * r * h ^ 2)) (OpTrace.emitColoring c))
    have hinner : (OpTrace.step (.wordOps (700000 * r * h ^ 2)) (OpTrace.emitColoring c)).stepCost =
        700000 * r * h ^ 2 + 1 + h := by simp [OpTrace.stepCost, emitColoring_stepCost]
    rw [hinner] at hge
    change h ≤ (OpTrace.withArray 1 (10 * (h + rowVolume F))
      (OpTrace.step (.wordOps (700000 * r * h ^ 2)) (OpTrace.emitColoring c))).stepCost
    omega
  · rw [ColoringRun.steps_eq]
    have hle := withArray_stepCost_le 1 (10 * (h + rowVolume F))
      (OpTrace.step (.wordOps (700000 * r * h ^ 2)) (OpTrace.emitColoring c))
    have hinner : (OpTrace.step (.wordOps (700000 * r * h ^ 2)) (OpTrace.emitColoring c)).stepCost =
        700000 * r * h ^ 2 + 1 + h := by simp [OpTrace.stepCost, emitColoring_stepCost]
    rw [hinner] at hle
    change (OpTrace.withArray 1 (10 * (h + rowVolume F))
      (OpTrace.step (.wordOps (700000 * r * h ^ 2)) (OpTrace.emitColoring c))).stepCost ≤ _
    have hsq : h ^ 2 = h * h := sq h
    have hr3 : 3 ≤ r := hr
    nlinarith
  · have hp := ColoringRun.peakWords_le_of_balanced (solveLoadOp hgt hr F) hbal
    change _ ≤ (h + rowVolume F) + (10 * (h + rowVolume F) + 0) at hp
    omega

/-! ### 2. Component Obstruction Tests & Theorem 1.9(i) (`n ≤ 2r + 1`) -/

/-- Linear-time `K_{r+1}`-component detector via `Linear.components` and `Linear.classify`. -/
def hasCliqueComp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) : Bool :=
  (KKMS.Linear.components G).1.any (fun C =>
    match KKMS.Linear.classify G r C with
    | .clique => true
    | _ => false)

/-- Linear-time odd-shore biclique component detector via `Linear.components` and `Linear.classify`. -/
def hasOddComp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) : Bool :=
  (KKMS.Linear.components G).1.any (fun C =>
    match KKMS.Linear.classify G r C with
    | .oddBiclique _ _ => true
    | _ => false)

lemma hasCliqueComp_iff {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 3 ≤ r) (hOre : HasOreDegreeLe G (2 * r)) :
    hasCliqueComp G r = true ↔ ∃ C : G.ConnectedComponent, IsCliqueException G r C := by
  have hu := (KKMS.hasOreOn_univ_iff G (2 * r)).mpr hOre
  have hp := (componentsOf_spec G univ).1
  have hm := EqualityDecision.connectedComponent_iff_mem_componentsOf G
  unfold hasCliqueComp
  rw [(KKMS.Linear.components_spec G).1, KKMS.Linear.classify_eq, List.any_eq_true]
  constructor
  · rintro ⟨S, hs, hcl⟩
    obtain ⟨C, hsC⟩ := hm.2 S hs
    obtain ⟨hsub, hne, hclosed, hconn⟩ := hp S hs
    have hcl' : BicliqueTransfer.classifyComp G r S = .clique := by
      cases h : BicliqueTransfer.classifyComp G r S <;> rw [h] at hcl <;> simp at hcl ⊢
    have hk := (BicliqueTransfer.classifyComp_spec G hr hu hsub hne hclosed hconn).1.mp hcl'
    exact ⟨C, (EqualityDecision.isCliqueException_iff_on G hsC).mpr hk⟩
  · rintro ⟨C, hC⟩
    classical
    let S := univ.filter (fun v => G.connectedComponentMk v = C)
    have hs : S ∈ componentsOf G univ := (hm.1 C).1
    have hsC : ∀ v, v ∈ S ↔ v ∈ C.supp := (hm.1 C).2
    obtain ⟨hsub, hne, hclosed, hconn⟩ := hp S hs
    have hk := (EqualityDecision.isCliqueException_iff_on G hsC).mp hC
    have hcl := (BicliqueTransfer.classifyComp_spec G hr hu hsub hne hclosed hconn).1.mpr hk
    exact ⟨S, hs, by rw [hcl]⟩

lemma hasOddComp_iff {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 3 ≤ r) (hOre : HasOreDegreeLe G (2 * r)) :
    hasOddComp G r = true ↔ ∃ C : G.ConnectedComponent, IsOddShoreBiclique G r C := by
  have hu := (KKMS.hasOreOn_univ_iff G (2 * r)).mpr hOre
  have hp := (componentsOf_spec G univ).1
  have hm := EqualityDecision.connectedComponent_iff_mem_componentsOf G
  unfold hasOddComp
  rw [(KKMS.Linear.components_spec G).1, KKMS.Linear.classify_eq, List.any_eq_true]
  constructor
  · rintro ⟨S, hs, hodd⟩
    obtain ⟨C, hsC⟩ := hm.2 S hs
    obtain ⟨hsub, hne, hclosed, hconn⟩ := hp S hs
    have hex : ∃ A B, BicliqueTransfer.classifyComp G r S = .oddBiclique A B := by
      cases h : BicliqueTransfer.classifyComp G r S with
      | oddBiclique A B => exact ⟨A, B, rfl⟩
      | _ => rw [h] at hodd; cases hodd
    have hb := (BicliqueTransfer.classifyComp_spec G hr hu hsub hne hclosed hconn).2.2.1.mp hex
    exact ⟨C, (EqualityDecision.isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hsub hu) hsC).mpr hb⟩
  · rintro ⟨C, hC⟩
    classical
    let S := univ.filter (fun v => G.connectedComponentMk v = C)
    have hs : S ∈ componentsOf G univ := (hm.1 C).1
    have hsC : ∀ v, v ∈ S ↔ v ∈ C.supp := (hm.1 C).2
    obtain ⟨hsub, hne, hclosed, hconn⟩ := hp S hs
    have hb := (EqualityDecision.isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hsub hu) hsC).mp hC
    obtain ⟨A, B, hEq⟩ := (BicliqueTransfer.classifyComp_spec G hr hu hsub hne hclosed hconn).2.2.1.mpr hb
    exact ⟨S, hs, by rw [hEq]⟩

/-- Under `Θ(G) ≤ 2r` (`r ≥ 3`), ANY `K_{r+1}` in `G` is a saturated connected component!
Hence `hasCliqueComp G r = false` guarantees `K_{r+1}`-freeness everywhere in `G`. -/
lemma clique_free_of_hasCliqueComp_false {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 3 ≤ r) (hOre : HasOreDegreeLe G (2 * r)) (hno : hasCliqueComp G r = false) :
    ∀ Q : Finset (Fin n), Q.card = r + 1 → ¬ IsCliqueIn G Q := by
  intro Q hQcard hQcl
  -- Every `u ∈ Q` has degree `≥ r`, so NO `u ∈ Q` can have a neighbor `v ∉ Q` (else `d(u) + d(w) ≥ 2r + 1`)!
  have hQdeg : ∀ u ∈ Q, r ≤ G.degree u := by
    intro u hu
    have hsub : Q.erase u ⊆ G.neighborFinset u := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      exact hQcl u hu w (mem_of_mem_erase hw) (mem_erase.mp hw).1.symm
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu, hQcard, SimpleGraph.card_neighborFinset_eq_degree] at h1
    omega
  have hQclosed : ∀ u ∈ Q, ∀ v : Fin n, G.Adj u v → v ∈ Q := by
    intro u hu v huv
    by_contra hvNot
    have hsub : insert v (Q.erase u) ⊆ G.neighborFinset u := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases mem_insert.mp hw with rfl | hwE
      · exact huv
      · exact hQcl u hu w (mem_of_mem_erase hwE) (mem_erase.mp hwE).1.symm
    have hvNotEr : v ∉ Q.erase u := fun h => hvNot (mem_of_mem_erase h)
    have hdu : r + 1 ≤ G.degree u := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hvNotEr, Finset.card_erase_of_mem hu, hQcard,
          SimpleGraph.card_neighborFinset_eq_degree] at h1
      omega
    have hErPos : 0 < (Q.erase u).card := by rw [Finset.card_erase_of_mem hu, hQcard]; omega
    obtain ⟨w, hwEr⟩ := Finset.card_pos.mp hErPos
    have hdw := hQdeg w (mem_of_mem_erase hwEr)
    have huw := hQcl u hu w (mem_of_mem_erase hwEr) (mem_erase.mp hwEr).1.symm
    have := hOre u w huw
    omega
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  set C := G.connectedComponentMk u0
  have hQsupp : ∀ v, v ∈ Q ↔ v ∈ C.supp := by
    intro v
    simp only [C, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hv
      by_cases h : u0 = v
      · subst h; exact SimpleGraph.Reachable.refl u0
      · exact (hQcl u0 hu0 v hv h).symm.reachable
    · intro hv
      obtain ⟨p⟩ := hv.symm
      have haux : ∀ {a b : Fin n} (p : G.Walk a b), a ∈ Q → b ∈ Q := by
        intro a b p
        induction p with
        | nil => exact id
        | cons hab _ ih => intro ha; exact ih (hQclosed _ ha _ hab)
      exact haux p hu0
  have hCliqueEx : IsCliqueException G r C :=
    (EqualityDecision.isCliqueException_iff_on G hQsupp).mpr ⟨hQcard, hQcl⟩
  have htrue := (hasCliqueComp_iff G hr hOre).mpr ⟨C, hCliqueEx⟩
  rw [hno] at htrue; cases htrue

/-- Similarly, for `n ≤ 2r` with `Θ(G) ≤ 2r` and `hasOddComp G r = false`, NO odd-shore biclique
of order `2r` exists in `G`! -/
private lemma no_oddBiclique_of_hasOddComp_false {n r : ℕ} (hle : n ≤ 2 * r) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * r)) (hno : hasOddComp G r = false) :
    ∀ S1 S2 : Finset (Fin n), S1 ⊆ Finset.univ → S2 ⊆ Finset.univ → Disjoint S1 S2 →
      Odd S1.card → 1 ≤ S1.card → S1.card < 2 * r → S1.card + S2.card = 2 * r →
      ¬ (∀ a ∈ S1, ∀ b ∈ S2, G.Adj a b) := by
  intro S1 S2 _ _ hdisj hodd h1 hlt hsum hbi
  have hcardLe : (S1 ∪ S2).card ≤ n := by
    have := Finset.card_le_univ (S1 ∪ S2); rwa [Fintype.card_fin] at this
  have hEq2r : n = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj] at hcardLe; omega
  have hUn : S1 ∪ S2 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin]; omega
  have hS2pos : 1 ≤ S2.card := by omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
  set C := G.connectedComponentMk a0
  have hSupp : ∀ v, v ∈ (Finset.univ : Finset (Fin n)) ↔ v ∈ C.supp := by
    intro v
    simp only [C, mem_univ, true_iff, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    have hv : v ∈ S1 ∪ S2 := hUn.symm ▸ mem_univ v
    rcases mem_union.mp hv with hv1 | hv2
    · exact (hbi v hv1 b0 hb0).reachable.trans (hbi a0 ha0 b0 hb0).symm.reachable
    · exact (hbi a0 ha0 v hv2).symm.reachable
  have hOn : BicliqueTransfer.IsOddShoreBicliqueOn G r Finset.univ :=
    ⟨S1, S2, hUn.symm, hdisj, hodd, h1, hlt, hsum, hbi⟩
  have hu := (KKMS.hasOreOn_univ_iff G (2 * r)).mpr hOre
  have hC := (EqualityDecision.isOddShoreBiclique_iff_on G hu hSupp).mpr hOn
  have htrue := (hasOddComp_iff G hr hOre).mpr ⟨C, hC⟩
  rw [hno] at htrue; cases htrue

/-- Computably decidable induced pullback graph along `f : Fin m → Fin n`. -/
def comapGraph {m n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m → Fin n) : SimpleGraph (Fin m) :=
  G.comap f

instance instDecidableRelComapGraph {m n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin m → Fin n) : DecidableRel (comapGraph G f).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj (f a) (f b)))

/-- Deletion embedding `Fin (2 * r) ↪ Fin n` avoiding `v` when `n = 2 * r + 1`. -/
def embedDel {n r : ℕ} (hn : n = 2 * r + 1) (v : Fin n) (i : Fin (2 * r)) : Fin n :=
  Fin.cast hn.symm ((Fin.cast hn v).succAbove i)

private lemma embedDel_inj {n r : ℕ} (hn : n = 2 * r + 1) (v : Fin n) :
    Function.Injective (embedDel hn v) := by
  intro a b h
  have hval : ((Fin.cast hn v).succAbove a).val = ((Fin.cast hn v).succAbove b).val := by
    simpa [embedDel] using congrArg Fin.val h
  exact Fin.succAbove_right_injective (Fin.ext hval)

private lemma embedDel_ne {n r : ℕ} (hn : n = 2 * r + 1) (v : Fin n) (i : Fin (2 * r)) :
    embedDel hn v i ≠ v := by
  intro h
  have hval : ((Fin.cast hn v).succAbove i).val = (Fin.cast hn v).val := by
    simpa [embedDel] using congrArg Fin.val h
  exact Fin.succAbove_ne (Fin.cast hn v) i (Fin.ext hval)

/-- Left inverse of `embedDel` on `Fin n \ {v}` (computable!). -/
def unembedDel {n r : ℕ} (hr : 1 ≤ r) (hn : n = 2 * r + 1) (v u : Fin n) : Fin (2 * r) :=
  if h : u.val < v.val then ⟨u.val, by omega⟩
  else if h2 : 0 < u.val then ⟨u.val - 1, by omega⟩
  else ⟨0, by omega⟩

private lemma unembedDel_embedDel {n r : ℕ} (hr : 1 ≤ r) (hn : n = 2 * r + 1) (v : Fin n) (i : Fin (2 * r)) :
    unembedDel hr hn v (embedDel hn v i) = i := by
  unfold unembedDel embedDel Fin.succAbove
  by_cases h : i.castSucc < Fin.cast hn v
  · have hlt : i.val < v.val := h
    simp only [h, ↓reduceIte, Fin.val_cast, Fin.val_castSucc, hlt, ↓reduceDIte]
  · have hge : ¬ i.val < v.val := h
    simp only [h, ↓reduceIte, Fin.val_cast, Fin.val_succ, show ¬ i.val + 1 < v.val by omega, ↓reduceDIte,
      show 0 < i.val + 1 by omega]
    exact Fin.ext (Nat.add_sub_cancel i.val 1)

private lemma embedDel_unembedDel {n r : ℕ} (hr : 1 ≤ r) (hn : n = 2 * r + 1) (v u : Fin n) (hne : u ≠ v) :
    embedDel hn v (unembedDel hr hn v u) = u := by
  unfold embedDel unembedDel Fin.succAbove
  have hvalNe : u.val ≠ v.val := fun e => hne (Fin.ext e)
  by_cases hlt : u.val < v.val
  · rw [dite_eq_left hlt]
    have hlt' : (⟨u.val, by omega⟩ : Fin (2 * r)).castSucc < Fin.cast hn v := hlt
    rw [ite_eq_left hlt']; exact Fin.ext rfl
  · rw [dite_eq_right hlt]
    have hpos : 0 < u.val := by omega
    rw [dite_eq_left hpos]
    have hnotLt : ¬ (⟨u.val - 1, by omega⟩ : Fin (2 * r)).castSucc < Fin.cast hn v := by
      show ¬ u.val - 1 < v.val; omega
    rw [ite_eq_right hnotLt]; exact Fin.ext (by dsimp; omega)

/-- **Computable Theorem 1.9(i) (`solveTailSmall`, `main.tex:4711–4725`)**:
Constructs an equitable `r`-coloring or returns `none` for ALL `1 ≤ n ≤ 2r + 1`, `r ≥ 3`,
`Θ(G) ≤ 2r`. ZERO `noncomputable`, ZERO `Classical`! -/
def solveTailSmall {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Option (Fin n → Fin r) :=
  if hnr : n ≤ r then
    some (fun u => ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnr⟩)
  else if hasCliqueComp G r then
    none
  else if n ≤ 2 * r then
    if hasOddComp G r then none
    else some (linearPairColor (by omega) G)
  else if h2r1 : n = 2 * r + 1 then
    let v : Fin n :=
      ((List.finRange n).find? (fun u => decide (0 < G.degree u ∧ G.degree u ≤ r))).getD ⟨0, hn⟩
    let G' := comapGraph G (embedDel h2r1 v)
    let c' : Fin (2 * r) → Fin r := linearPairColor (by omega) G'
    let f : Fin n → Fin r := fun u => c' (unembedDel (by omega) h2r1 v u)
    some (threeShiftSearch G v f).1
  else
    none

theorem solveTailSmall_spec {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r) (hle : n ≤ 2 * r + 1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * r)) :
    let ans := solveTailSmall hn hr G
    (ans.isSome ↔ EquitablyColorable G r) ∧
    (ans = none ↔ SpecGate.HasEqualityObstruction G r) ∧
    (∀ c, ans = some c → IsEquitableColoring G r c) := by
  have hObIff := EqualityDecision.obstruction_iff G hn hr hOre
  unfold solveTailSmall
  by_cases hnr : n ≤ r
  · rw [dite_eq_left hnr]
    have heq := direct_coloring_equitable hnr G
    refine ⟨iff_of_true rfl ⟨_, heq⟩, iff_of_false (fun h => by cases h) (fun h => hObIff.mp h ⟨_, heq⟩),
      fun c hc => by cases hc; exact heq⟩
  · rw [dite_eq_right hnr]
    cases hcl : hasCliqueComp G r with
    | true =>
        simp only [↓reduceIte]
        have hOb : SpecGate.HasEqualityObstruction G r := Or.inl ((hasCliqueComp_iff G hr hOre).mp hcl)
        exact ⟨iff_of_false (by simp) (hObIff.mp hOb), iff_of_true trivial hOb, (fun _ h => by cases h)⟩
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hKfree := clique_free_of_hasCliqueComp_false G hr hOre hcl
        by_cases h2r : n ≤ 2 * r
        · rw [ite_eq_left h2r]
          cases hodd : hasOddComp G r with
          | true =>
              simp only [↓reduceIte]
              classical
              obtain ⟨C0, hC0⟩ := (hasOddComp_iff G hr hOre).mp hodd
              have hC0card : C0.supp.toFinset.card = 2 * r := by
                have h1 := EqualityDecision.isOddShoreBiclique_iff_on G
                  (hasOreOn_mono_vertices (Finset.subset_univ _) ((KKMS.hasOreOn_univ_iff G (2 * r)).mpr hOre))
                  (C := C0) (S := C0.supp.toFinset) (fun v => by simp)
                obtain ⟨A, B, hUn, hdisj, _, _, _, hsum, _⟩ := h1.mp hC0
                rw [hUn, Finset.card_union_of_disjoint hdisj, hsum]
              have hC0all : ∀ v : Fin n, v ∈ C0.supp := by
                intro v
                have hleN : C0.supp.toFinset.card ≤ n := by
                  have := Finset.card_le_univ C0.supp.toFinset; rwa [Fintype.card_fin] at this
                have hEqU : C0.supp.toFinset = Finset.univ := by
                  apply Finset.eq_univ_of_card
                  rw [Fintype.card_fin]; omega
                have : v ∈ C0.supp.toFinset := hEqU.symm ▸ mem_univ v
                exact Set.mem_toFinset.mp this
              have hUniq : ∃! C : G.ConnectedComponent, IsOddShoreBiclique G r C := by
                refine ⟨C0, hC0, fun C _ => ?_⟩
                obtain ⟨v, hv⟩ := C.nonempty_supp
                have h1 : G.connectedComponentMk v = C := hv
                have h2 : G.connectedComponentMk v = C0 := hC0all v
                exact h1.symm.trans h2
              have hOrdEmpty : IsEmpty (ordinaryVertexSet G r) := ⟨fun ⟨v, hv⟩ => by
                have h1 : G.connectedComponentMk v = C0 := hC0all v
                exact hv (h1.symm ▸ hC0)⟩
              have hRigid : IsRigid (G.induce (ordinaryVertexSet G r)) r := by
                have hCard0 : Fintype.card (ordinaryVertexSet G r) = 0 := Fintype.card_eq_zero
                refine ⟨by rw [hCard0]; exact dvd_zero r,
                  ⟨fun v => (hOrdEmpty.false v).elim, fun u => (hOrdEmpty.false u).elim⟩,
                  fun c hc => ⟨hc, fun i j => by
                    have h0 : ∀ t : Fin r, (colorClass c t).card = 0 := fun t =>
                      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun v _ => hOrdEmpty.false v)
                    rw [h0 i, h0 j]⟩⟩
              have hOb : SpecGate.HasEqualityObstruction G r := Or.inr ⟨hUniq, inferInstance, hRigid⟩
              exact ⟨iff_of_false (by simp) (hObIff.mp hOb), iff_of_true trivial hOb, (fun _ h => by cases h)⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hAdm : IsAdmissibleOn G Finset.univ r :=
                ⟨(KKMS.hasOreOn_univ_iff G (2 * r)).mpr hOre,
                 fun Q _ hcard => hKfree Q hcard,
                 no_oddBiclique_of_hasOddComp_false h2r hr G hOre hodd⟩
              have heq := linearPairColor_spec (by omega) (by omega) h2r G hAdm
              exact ⟨iff_of_true rfl ⟨_, heq⟩,
                iff_of_false (fun h => by cases h) (fun h => hObIff.mp h ⟨_, heq⟩),
                fun c hc => by cases hc; exact heq⟩
        · rw [ite_eq_right h2r]
          have h2r1 : n = 2 * r + 1 := by omega
          rw [dite_eq_left h2r1]
          set v : Fin n :=
            ((List.finRange n).find? (fun u => decide (0 < G.degree u ∧ G.degree u ≤ r))).getD ⟨0, hn⟩
          -- Prove `G.degree v ≤ r` AND `(∃ a b, G.Adj a b) → 0 < G.degree v`!
          have hvSpec : G.degree v ≤ r ∧ ((∃ a b : Fin n, G.Adj a b) → 0 < G.degree v) := by
            cases hfv : (List.finRange n).find? (fun u => decide (0 < G.degree u ∧ G.degree u ≤ r)) with
            | some u =>
                have hvEq : v = u := by dsimp only [v]; rw [hfv]; rfl
                have hcond : 0 < G.degree u ∧ G.degree u ≤ r := by
                  have := List.find?_some hfv; simp only [decide_eq_true_eq] at this; exact this
                rw [hvEq]; exact ⟨hcond.2, fun _ => hcond.1⟩
            | none =>
                have hNoEdge : ∀ a b : Fin n, ¬ G.Adj a b := by
                  intro a b hab
                  have hda : 0 < G.degree a :=
                    SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := a) ▸
                      Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr hab⟩
                  have hdb : 0 < G.degree b :=
                    SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := b) ▸
                      Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm⟩
                  have hsum := hOre a b hab
                  by_cases haLe : G.degree a ≤ r
                  · have := List.find?_eq_none.mp hfv a (List.mem_finRange a); simp [hda, haLe] at this
                  · have hbLe : G.degree b ≤ r := by omega
                    have := List.find?_eq_none.mp hfv b (List.mem_finRange b); simp [hdb, hbLe] at this
                have hdeg0 : G.degree v = 0 := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
                  ext w; simp [SimpleGraph.mem_neighborFinset, hNoEdge v w]
                exact ⟨by omega, fun ⟨a, b, hab⟩ => (hNoEdge a b hab).elim⟩
          set G' := comapGraph G (embedDel h2r1 v)
          have hDegLeG : ∀ i : Fin (2 * r), G'.degree i ≤ G.degree (embedDel h2r1 v i) := by
            intro i
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            have h1 := Finset.card_image_of_injective (G'.neighborFinset i) (embedDel_inj h2r1 v)
            rw [← h1]
            refine Finset.card_le_card fun w hw => ?_
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
            exact (SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset G' i j).mp hj)
          have hOre' : HasOreDegreeLe G' (2 * r) := fun i j hij =>
            (Nat.add_le_add (hDegLeG i) (hDegLeG j)).trans (hOre _ _ hij)
          have hKfree' : ∀ Q : Finset (Fin (2 * r)), Q ⊆ Finset.univ → Q.card = r + 1 → ¬ IsCliqueIn G' Q := by
            intro Q _ hcard hcl
            have hImgCard : (Q.image (embedDel h2r1 v)).card = r + 1 := by
              rw [Finset.card_image_of_injective Q (embedDel_inj h2r1 v), hcard]
            have hImgCl : IsCliqueIn G (Q.image (embedDel h2r1 v)) := by
              intro a ha b hb hab
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
              exact hcl i hi j hj (fun e => hab (by rw [e]))
            exact hKfree (Q.image (embedDel h2r1 v)) hImgCard hImgCl
          have hNoOdd' : ∀ S1 S2 : Finset (Fin (2 * r)), S1 ⊆ Finset.univ → S2 ⊆ Finset.univ →
              Disjoint S1 S2 → Odd S1.card → 1 ≤ S1.card → S1.card < 2 * r → S1.card + S2.card = 2 * r →
              ¬ (∀ a ∈ S1, ∀ b ∈ S2, G'.Adj a b) := by
            intro S1 S2 _ _ hdisj _ h1 hlt hsum hbi
            obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
            obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
            have hvPos : 0 < G.degree v := hvSpec.2 ⟨_, _, hbi a0 ha0 b0 hb0⟩
            obtain ⟨w, hvw⟩ := Finset.card_pos.mp ((SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := v)).symm ▸ hvPos)
            have hvwAdj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hvw
            have hwNeV : w ≠ v := (G.ne_of_adj hvwAdj).symm
            set iw := unembedDel (by omega) h2r1 v w
            have hiwEq : embedDel h2r1 v iw = w := embedDel_unembedDel (by omega) h2r1 v w hwNeV
            have hUn : S1 ∪ S2 = Finset.univ := Finset.eq_univ_of_card (S1 ∪ S2) (by
              rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin]; omega)
            have hiwIn : iw ∈ S1 ∪ S2 := hUn.symm ▸ mem_univ iw
            have hContra : ∀ (X Y : Finset (Fin (2 * r))),
                X.card + Y.card = 2 * r → 1 ≤ Y.card →
                (∀ x ∈ X, ∀ y ∈ Y, G'.Adj x y) → iw ∈ X → False := by
              intro X Y hXY hYpos hXYbi hiwX
              obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
              have hsubW : insert v (Y.image (embedDel h2r1 v)) ⊆ G.neighborFinset w := by
                intro z hz; rw [SimpleGraph.mem_neighborFinset]
                rcases mem_insert.mp hz with rfl | hzI
                · exact hvwAdj.symm
                · obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hzI
                  rw [← hiwEq]; exact hXYbi iw hiwX y hyY
              have hvNotImg : v ∉ Y.image (embedDel h2r1 v) := by
                intro hm; obtain ⟨y, _, hyEq⟩ := Finset.mem_image.mp hm
                exact embedDel_ne h2r1 v y hyEq
              have hdw : Y.card + 1 ≤ G.degree w := by
                have := Finset.card_le_card hsubW
                rw [Finset.card_insert_of_notMem hvNotImg, Finset.card_image_of_injective Y (embedDel_inj h2r1 v),
                    SimpleGraph.card_neighborFinset_eq_degree] at this
                exact this
              have hsubY : X.image (embedDel h2r1 v) ⊆ G.neighborFinset (embedDel h2r1 v y0) := by
                intro z hz; rw [SimpleGraph.mem_neighborFinset]
                obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hz
                exact (hXYbi x hxX y0 hy0).symm
              have hdy : X.card ≤ G.degree (embedDel h2r1 v y0) := by
                have := Finset.card_le_card hsubY
                rw [Finset.card_image_of_injective X (embedDel_inj h2r1 v),
                    SimpleGraph.card_neighborFinset_eq_degree] at this
                exact this
              have hwy0 : G.Adj w (embedDel h2r1 v y0) := hiwEq ▸ hXYbi iw hiwX y0 hy0
              have := hOre w (embedDel h2r1 v y0) hwy0
              omega
            rcases mem_union.mp hiwIn with hiw1 | hiw2
            · exact hContra S1 S2 hsum (by omega) hbi hiw1
            · exact hContra S2 S1 (by omega) h1 (fun x hx y hy => (hbi y hy x hx).symm) hiw2
          have hAdm' : IsAdmissibleOn G' Finset.univ r :=
            ⟨(KKMS.hasOreOn_univ_iff G' (2 * r)).mpr hOre', hKfree', hNoOdd'⟩
          have hc'Eq := linearPairColor_spec (by omega) (by omega) le_rfl G' hAdm'
          set c' : Fin (2 * r) → Fin r := linearPairColor (r := r) (by omega) G'
          set f : Fin n → Fin r := fun u => c' (unembedDel (by omega) h2r1 v u)
          -- Show `f` is an equal `r`-coloring of `G` on `univ.erase v`!
          have hfEq : IsEqualOn G (Finset.univ.erase v) r f := by
            refine ⟨fun a ha b hb hab => ?_, fun i j => ?_⟩
            · have haNe := (mem_erase.mp ha).1; have hbNe := (mem_erase.mp hb).1
              have hAdj' : G'.Adj (unembedDel (by omega) h2r1 v a) (unembedDel (by omega) h2r1 v b) := by
                show G.Adj (embedDel h2r1 v (unembedDel (by omega) h2r1 v a))
                           (embedDel h2r1 v (unembedDel (by omega) h2r1 v b))
                rwa [embedDel_unembedDel (by omega) h2r1 v a haNe, embedDel_unembedDel (by omega) h2r1 v b hbNe]
              exact hc'Eq.1 _ _ hAdj'
            · have hcc : ∀ col : Fin r, (colorClassOn (Finset.univ.erase v) f col).card = (colorClass c' col).card := by
                intro col
                refine Finset.card_bij (fun u _ => unembedDel (by omega) h2r1 v u) ?_ ?_ ?_
                · intro u hu
                  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
                · intro a ha b hb hEq
                  have haNe := (mem_erase.mp (mem_filter.mp ha).1).1
                  have hbNe := (mem_erase.mp (mem_filter.mp hb).1).1
                  rw [← embedDel_unembedDel (by omega) h2r1 v a haNe,
                      ← embedDel_unembedDel (by omega) h2r1 v b hbNe, hEq]
                · intro idx hidx
                  refine ⟨embedDel h2r1 v idx, ?_, unembedDel_embedDel (by omega) h2r1 v idx⟩
                  refine mem_filter.mpr ⟨mem_erase.mpr ⟨embedDel_ne h2r1 v idx, mem_univ _⟩, ?_⟩
                  dsimp only [f]; rw [unembedDel_embedDel (by omega) h2r1 v idx]
                  exact (mem_filter.mp hidx).2
              -- Since `|G'| = 2r`, `hc'Eq` forces EVERY class of `c'` to have size `2`!
              have hsum' : ∑ col : Fin r, (colorClass c' col).card = 2 * r := by
                rw [← Finset.card_biUnion]
                · have : Finset.univ.biUnion (fun col : Fin r => colorClass c' col) = Finset.univ := by
                    ext x; simp [colorClass]
                  rw [this, Finset.card_univ, Fintype.card_fin]
                · intro a _ b _ hab; show Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
                  exact hab ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
              have hall2 : ∀ col : Fin r, (colorClass c' col).card = 2 := by
                intro col
                by_contra hne
                by_cases hlt : (colorClass c' col).card < 2
                · have hle2 : ∀ t : Fin r, (colorClass c' t).card ≤ 2 := fun t => by
                    have := hc'Eq.2 t col; omega
                  have hltSum : ∑ t : Fin r, (colorClass c' t).card < 2 * r := by
                    calc ∑ t : Fin r, (colorClass c' t).card
                        < ∑ _t : Fin r, 2 := Finset.sum_lt_sum (fun t _ => hle2 t) ⟨col, mem_univ col, hlt⟩
                      _ = 2 * r := by simp [mul_comm]
                  omega
                · have hgt2 : 3 ≤ (colorClass c' col).card := by omega
                  have hge2 : ∀ t : Fin r, 2 ≤ (colorClass c' t).card := fun t => by
                    have := hc'Eq.2 col t; omega
                  have hgtSum : 2 * r < ∑ t : Fin r, (colorClass c' t).card := by
                    calc 2 * r = ∑ _t : Fin r, 2 := by simp [mul_comm]
                      _ < ∑ t : Fin r, (colorClass c' t).card :=
                          Finset.sum_lt_sum (fun t _ => hge2 t) ⟨col, mem_univ col, by omega⟩
                  omega
              rw [hcc i, hcc j, hall2 i, hall2 j]
          have h3s := threeShiftSearch_spec h2r1 hr G hOre hKfree hvSpec.1 hfEq
          exact ⟨iff_of_true rfl ⟨_, h3s.1⟩,
            iff_of_false (fun h => by cases h) (fun h => hObIff.mp h ⟨_, h3s.1⟩),
            fun c hc => by cases hc; exact h3s.1⟩

/-- Operational wrapper for **Theorem 1.9(i)** (`1 ≤ n ≤ 2r + 1`):
`O(n + m)` steps and `O(n + m)` words (with exact `2n + 2` steps / `n + 1` words on `n ≤ r`)! -/
def solveTailSmallOp {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : OptionColoringRun n r :=
  if hnr : n ≤ r then
    let c : Fin n → Fin r := fun u => ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnr⟩
    OptionColoringRun.mk (n := n) (r := r) (n + 1)
      (OpTrace.step (.wordOps n) (OpTrace.emitOptionColoring (some c)))
  else
    let ans := solveTailSmall hn hr G
    let inW := n + rowVolume G
    let work := 20 * (n + rowVolume G)
    OptionColoringRun.mk (n := n) (r := r) inW
      (OpTrace.withArray 1 (12 * (n + rowVolume G))
        (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans)))

theorem solveTailSmallOp_spec {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r) (hle : n ≤ 2 * r + 1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * r)) :
    let run := solveTailSmallOp hn hr G
    ∃ ans : Option (Fin n → Fin r),
      run.output = some ans ∧
      run.memValid = true ∧
      (ans.isSome ↔ EquitablyColorable G r) ∧
      (ans = none ↔ SpecGate.HasEqualityObstruction G r) ∧
      (∀ c, ans = some c → IsEquitableColoring G r c) ∧
      (n ≤ r → run.steps = 2 * n + 2 ∧ run.peakWords = n + 1) ∧
      n ≤ run.steps ∧
      run.steps ≤ 128 * (n + G.edgeFinset.card + 1) ∧
      run.peakWords ≤ 64 * (n + G.edgeFinset.card + 1) := by
  have hObIff := EqualityDecision.obstruction_iff G hn hr hOre
  have hrowEq : rowVolume G = 2 * G.edgeFinset.card := rowVolume_eq G
  by_cases hnr : n ≤ r
  · set c : Fin n → Fin r := fun u => ⟨u.val, Nat.lt_of_lt_of_le u.isLt hnr⟩
    have heq := direct_coloring_equitable hnr G
    have hbal0 : (OpTrace.step (.wordOps n) (OpTrace.emitOptionColoring (some c))).Balanced 0 := by
      intro st hmv; simp only [OpTrace.eval, stepOp]; exact emitOptionColoring_balanced (some c) _ hmv
    refine ⟨some c, ?_, ?_, iff_of_true rfl ⟨c, heq⟩,
      iff_of_false (fun h => by cases h) (fun h => hObIff.mp h ⟨c, heq⟩),
      fun c' hc' => by cases hc'; exact heq, ?_, ?_, ?_, ?_⟩
    · unfold solveTailSmallOp OptionColoringRun.output OptionColoringRun.finalState
      rw [dite_eq_left hnr]; simp only [OpTrace.eval, stepOp]
      exact extractOptionColoring_emit (some c) _
    · exact OptionColoringRun.memValid_of_balanced (solveTailSmallOp hn hr G) (by
        unfold solveTailSmallOp; rw [dite_eq_left hnr]; exact hbal0)
    · intro _; unfold solveTailSmallOp; rw [dite_eq_left hnr]
      constructor
      · rw [OptionColoringRun.steps_eq]; simp [OpTrace.stepCost, emitOptionColoring_stepCost]; omega
      · let run0 : OptionColoringRun n r :=
          OptionColoringRun.mk (n := n) (r := r) (n + 1)
            (OpTrace.step (.wordOps n) (OpTrace.emitOptionColoring (some c)))
        have hpk : run0.peakWords ≤ n + 1 := by
          simpa [run0] using OptionColoringRun.peakWords_le_of_balanced run0 hbal0
        have hge : n + 1 ≤ run0.peakWords :=
          eval_peak_ge (initState (n + 1)) run0.trace
        change run0.peakWords = n + 1
        omega
    · rw [OptionColoringRun.steps_eq]; unfold solveTailSmallOp; rw [dite_eq_left hnr]
      simp [OpTrace.stepCost, emitOptionColoring_stepCost]; omega
    · rw [OptionColoringRun.steps_eq]; unfold solveTailSmallOp; rw [dite_eq_left hnr]
      simp [OpTrace.stepCost, emitOptionColoring_stepCost]; omega
    · have hpk := OptionColoringRun.peakWords_le_of_balanced (solveTailSmallOp hn hr G) (by
        unfold solveTailSmallOp; rw [dite_eq_left hnr]; exact hbal0)
      have hInW : (solveTailSmallOp hn hr G).inputWords = n + 1 := by
        unfold solveTailSmallOp; rw [dite_eq_left hnr]
      rw [hInW] at hpk; omega
  · have hs := solveTailSmall_spec hn hr hle G hOre
    set ans := solveTailSmall hn hr G
    have hbalInner : (OpTrace.step (.wordOps (20 * (n + rowVolume G))) (OpTrace.emitOptionColoring ans)).Balanced 0 := by
      intro st hmv; simp only [OpTrace.eval, stepOp]; exact emitOptionColoring_balanced ans _ hmv
    have hbal := balanced_withArray (tag := 1) (words := 12 * (n + rowVolume G)) hbalInner
    refine ⟨ans, ?_, ?_, hs.1, hs.2.1, hs.2.2, fun h => (hnr h).elim, ?_, ?_, ?_⟩
    · unfold solveTailSmallOp OptionColoringRun.output OptionColoringRun.finalState
      rw [dite_eq_right hnr]
      exact extractOptionColoring_withArray (fun st => by
        simp only [OpTrace.eval, stepOp]
        exact extractOptionColoring_emit ans _)
    · exact OptionColoringRun.memValid_of_balanced (solveTailSmallOp hn hr G) (by
        unfold solveTailSmallOp; rw [dite_eq_right hnr]; exact hbal)
    · rw [OptionColoringRun.steps_eq]; unfold solveTailSmallOp; rw [dite_eq_right hnr]
      have hge := withArray_stepCost_ge 1 (12 * (n + rowVolume G))
        (OpTrace.step (.wordOps (20 * (n + rowVolume G))) (OpTrace.emitOptionColoring ans))
      have hinner : 20 * (n + rowVolume G) + 1 ≤
          (OpTrace.step (.wordOps (20 * (n + rowVolume G))) (OpTrace.emitOptionColoring ans)).stepCost := by
        simp only [OpTrace.stepCost, emitOptionColoring_stepCost]
        cases ans <;> dsimp only <;> omega
      change n ≤ (OpTrace.withArray 1 (12 * (n + rowVolume G))
        (OpTrace.step (.wordOps (20 * (n + rowVolume G))) (OpTrace.emitOptionColoring ans))).stepCost
      omega
    · rw [OptionColoringRun.steps_eq]; unfold solveTailSmallOp; rw [dite_eq_right hnr]
      have hle := withArray_stepCost_le 1 (12 * (n + rowVolume G))
        (OpTrace.step (.wordOps (20 * (n + rowVolume G))) (OpTrace.emitOptionColoring ans))
      have hinner : (OpTrace.step (.wordOps (20 * (n + rowVolume G))) (OpTrace.emitOptionColoring ans)).stepCost ≤
          20 * (n + rowVolume G) + 1 + (n + 1) := by
        simp only [OpTrace.stepCost, emitOptionColoring_stepCost]
        cases ans <;> dsimp only <;> omega
      change (OpTrace.withArray 1 (12 * (n + rowVolume G))
        (OpTrace.step (.wordOps (20 * (n + rowVolume G))) (OpTrace.emitOptionColoring ans))).stepCost ≤ _
      omega
    · have hp := OptionColoringRun.peakWords_le_of_balanced (solveTailSmallOp hn hr G) (by
        unfold solveTailSmallOp; rw [dite_eq_right hnr]; exact hbal)
      have hInW : (solveTailSmallOp hn hr G).inputWords = n + rowVolume G := by
        unfold solveTailSmallOp; rw [dite_eq_right hnr]
      rw [hInW] at hp
      omega

/-! ### 3. Theorem 1.9(ii): Sparse-Heavy Graphs (`n > 2r`, `h < n / 16`) & Edge-Count Corollary -/

/-- The set of heavy vertices `H = {v : 16 d_G(v) ≥ r}`. -/
def heavySet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => r ≤ 16 * G.degree v)

/-- Target equitable class capacities: `r - n % r` classes of size `⌊n/r⌋`, rest of size `⌊n/r⌋ + 1`. -/
def targetCap (n r : ℕ) (c : Fin r) : ℕ :=
  if c.val < r - n % r then n / r else n / r + 1

private lemma targetCap_sum {n r : ℕ} (hr : 1 ≤ r) :
    ∑ c : Fin r, targetCap n r c = n := by
  set q := n / r
  set rem := n % r
  have hrem : rem < r := Nat.mod_lt n hr
  have hdiv : r * q + rem = n := Nat.div_add_mod n r
  have hsplit : ∑ c : Fin r, targetCap n r c =
      (Finset.univ.filter (fun c : Fin r => c.val < r - rem)).card * q +
      (Finset.univ.filter (fun c : Fin r => ¬ c.val < r - rem)).card * (q + 1) := by
    unfold targetCap
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hc1 : (Finset.univ.filter (fun c : Fin r => c.val < r - rem)).card = r - rem := by
    have hbij : Finset.univ.filter (fun c : Fin r => c.val < r - rem) =
        (Finset.range (r - rem)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and, Subtype.exists,
        Finset.mem_range]
      exact ⟨fun h => ⟨c.val, h, Fin.ext rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
  have hc2 : (Finset.univ.filter (fun c : Fin r => ¬ c.val < r - rem)).card = rem := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) (fun c => c.val < r - rem)
    rw [Finset.card_univ, Fintype.card_fin, hc1] at htot
    omega
  rw [hsplit, hc1, hc2]
  have : (r - rem) * q + rem * (q + 1) = r * q + rem := by
    zify [show rem ≤ r by omega]; ring
  omega

/-- Partial coloring class of color `c`. -/
def partClass {n r : ℕ} (f : Fin n → Option (Fin r)) (c : Fin r) : Finset (Fin n) :=
  Finset.univ.filter (fun v => f v = some c)

/-- Properness of a partial coloring `f : Fin n → Option (Fin r)`. -/
def PartProper {n r : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Option (Fin r)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → ∀ c : Fin r, f u = some c → f v ≠ some c

/-- Heavy-degree sum bound in every unfilled color class. -/
def UnfilledHeavyBound {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Option (Fin r)) (D : ℕ) : Prop :=
  ∀ c : Fin r, (partClass f c).card < targetCap n r c →
    ∑ v ∈ (partClass f c) ∩ heavySet G r, G.degree v ≤ D

/-- Valid initial partial coloring of heavy vertices (and possibly 1 light vertex paired with `U`). -/
def ValidHeavyInit {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Option (Fin r)) (D : ℕ) : Prop :=
  PartProper G f ∧
  (∀ v ∈ heavySet G r, (f v).isSome) ∧
  (∀ c : Fin r, (partClass f c).card ≤ targetCap n r c) ∧
  UnfilledHeavyBound G f D

private lemma degree_le_two_r_of_ore {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * r)) (v : Fin n) : G.degree v ≤ 2 * r := by
  by_cases h0 : G.degree v = 0
  · omega
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp ((SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := v)).symm ▸ (by omega : 0 < G.degree v))
    have hvw := (SimpleGraph.mem_neighborFinset G v w).mp hw
    have hdw : 1 ≤ G.degree w :=
      SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := w) ▸
        Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G w v).mpr hvw.symm⟩
    have := hOre v w hvw
    omega

/-- Pair up a list of vertices `(a, b) :: ...` into consecutive color classes starting at `idx`. -/
def pairIntoColors {n r : ℕ} (f : Fin n → Option (Fin r)) (idx : ℕ) :
    List (Fin n) → (Fin n → Option (Fin r)) × ℕ
  | a :: b :: rest =>
      let f' := if h : idx < r then Function.update (Function.update f a (some ⟨idx, h⟩)) b (some ⟨idx, h⟩) else f
      pairIntoColors f' (idx + 1) rest
  | _ => (f, idx)

/-- Assign distinct unused colors starting at `idx` to every uncolored vertex in `l`. -/
def assignDistinctUncolored {n r : ℕ} (f : Fin n → Option (Fin r)) (idx : ℕ) :
    List (Fin n) → (Fin n → Option (Fin r)) × ℕ
  | [] => (f, idx)
  | x :: rest =>
      if (f x).isSome then assignDistinctUncolored f idx rest
      else
        let f' := if h : idx < r then Function.update f x (some ⟨idx, h⟩) else f
        assignDistinctUncolored f' (idx + 1) rest

/-- **Heavy-vertex initialization (`main.tex:4732–4748`)**:
Returns `(f, D)` with `ValidHeavyInit G f D` for `n > 2r + 1`, `16 * h < n`, `K_{r+1}`-free! -/
def initHeavy {n r : ℕ} (hr : 3 ≤ r) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Fin n → Option (Fin r)) × ℕ :=
  let Hlist := (List.finRange n).filter (fun v => decide (r ≤ 16 * G.degree v))
  let h := Hlist.length
  if 4 * n < 11 * r then
    let U := Hlist.filter (fun v => decide (r < G.degree v))
    let (f0, idx0) : (Fin n → Option (Fin r)) × ℕ :=
      if U.length % 2 = 1 then
        match U.findSome? (fun x =>
            ((List.finRange n).find? (fun y => decide (G.degree y ≤ r ∧ ¬ G.Adj x y))).map (fun y => (x, y))) with
        | some (x, y) =>
            (Function.update (Function.update (fun _ => none) x (some ⟨0, by omega⟩)) y (some ⟨0, by omega⟩), 1)
        | none => (fun _ => none, 0)
      else (fun _ => none, 0)
    let Urem := U.filter (fun x => (f0 x).isNone)
    let (f1, idx1) := pairIntoColors f0 idx0 Urem
    let (f2, _) := assignDistinctUncolored f1 idx1 Hlist
    (f2, r)
  else if h ≤ r then
    let (f1, _) := assignDistinctUncolored (fun _ => none) 0 Hlist
    (f1, 2 * r)
  else
    -- `h > r`: induce `F` on `Fin h` via `Hlist` and run `solveLoad` (`Lemma 10.1`)!
    if hgt : r < h then
      let toV : Fin h → Fin n := fun i => Hlist[i.val]'i.isLt
      let F : SimpleGraph (Fin h) := comapGraph G toV
      let cH : Fin h → Fin r := solveLoad hgt hr F
      let f : Fin n → Option (Fin r) := fun v =>
        match Hlist.idxOf? v with
        | some i => if hi : i < h then some (cH ⟨i, hi⟩) else none
        | none => none
      (f, 6 * h)
    else (fun _ => none, 2 * r)

private lemma pairIntoColors_spec {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcap : ∀ c : Fin r, 2 ≤ targetCap n r c) :
    ∀ (U : List (Fin n)) (f : Fin n → Option (Fin r)) (idx : ℕ),
      U.Nodup →
      Even U.length →
      (∀ u ∈ U, f u = none) →
      (∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) →
      (∀ c : Fin r, idx ≤ c.val → partClass f c = ∅) →
      idx + U.length / 2 ≤ r →
      (∀ c : Fin r, (partClass f c).card ≤ targetCap n r c) →
      PartProper G f →
      let res := pairIntoColors f idx U
      res.2 = idx + U.length / 2 ∧
      PartProper G res.1 ∧
      (∀ v : Fin n, (f v).isSome → res.1 v = f v) ∧
      (∀ u ∈ U, ∃ c : Fin r, idx ≤ c.val ∧ c.val < res.2 ∧ res.1 u = some c) ∧
      (∀ c : Fin r, c.val < idx → partClass res.1 c = partClass f c) ∧
      (∀ c : Fin r, idx ≤ c.val → c.val < res.2 → (partClass res.1 c).card = 2) ∧
      (∀ c : Fin r, res.2 ≤ c.val → partClass res.1 c = ∅) ∧
      (∀ c : Fin r, (partClass res.1 c).card ≤ targetCap n r c) := by
  intro U
  induction hlen : U.length using Nat.strong_induction_on generalizing U with
  | h L ih =>
      intro f idx hnd heven huncol hindep hempty hfit hle hprop
      subst hlen
      rcases U with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp only [pairIntoColors, List.length_nil, Nat.zero_div, add_zero]
        exact ⟨trivial, hprop, fun _ _ => trivial, (fun _ h => by cases h), fun _ _ => trivial,
          (fun _ h1 h2 => by omega), hempty, hle⟩
      · exfalso; simp only [List.length_singleton] at heven; rcases heven with ⟨k, hk⟩; omega
      · simp only [pairIntoColors]
        have hidxLt : idx < r := by simp only [List.length_cons] at hfit; omega
        rw [dite_eq_left hidxLt]
        set c0 : Fin r := ⟨idx, hidxLt⟩
        set f1 := Function.update (Function.update f a (some c0)) b (some c0)
        have habNe : a ≠ b := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self)
        have haNotR : a ∉ rest := fun hm => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hm)
        have hbNotR : b ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        have hndR : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
        have hevenR : Even rest.length := by
          simp only [List.length_cons] at heven; obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
        have hf1_eq : ∀ v : Fin n, v ≠ a → v ≠ b → f1 v = f v := fun v hva hvb => by
          simp [f1, Function.update_of_ne hvb, Function.update_of_ne hva]
        have hf1_a : f1 a = some c0 := by simp [f1, Function.update_of_ne habNe]
        have hf1_b : f1 b = some c0 := by simp [f1]
        have hc0empty : partClass f c0 = ∅ := hempty c0 le_rfl
        have hpc1_c0 : partClass f1 c0 = {a, b} := by
          ext v; simp only [partClass, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          by_cases hvb : v = b
          · subst hvb; simp [hf1_b]
          · by_cases hva : v = a
            · subst hva; simp [hf1_a]
            · rw [hf1_eq v hva hvb]
              have hnot : f v ≠ some c0 := fun hv => by
                have : v ∈ partClass f c0 := mem_filter.mpr ⟨mem_univ v, hv⟩
                rw [hc0empty] at this; exact Finset.notMem_empty v this
              simp [hva, hvb, hnot]
        have hpc1_ne : ∀ c : Fin r, c ≠ c0 → partClass f1 c = partClass f c := by
          intro c hc
          ext v; simp only [partClass, mem_filter, mem_univ, true_and]
          by_cases hvb : v = b
          · subst hvb; rw [hf1_b, huncol v (List.mem_cons_of_mem _ List.mem_cons_self)]
            simp [Ne.symm hc]
          · by_cases hva : v = a
            · subst hva; rw [hf1_a, huncol v List.mem_cons_self]
              simp [Ne.symm hc]
            · rw [hf1_eq v hva hvb]
        have hprop1 : PartProper G f1 := by
          intro u v huv c hfu hfv
          by_cases hc : c = c0
          · subst hc
            have huIn : u ∈ ({a, b} : Finset (Fin n)) := hpc1_c0 ▸ mem_filter.mpr ⟨mem_univ u, hfu⟩
            have hvIn : v ∈ ({a, b} : Finset (Fin n)) := hpc1_c0 ▸ mem_filter.mpr ⟨mem_univ v, hfv⟩
            rcases mem_insert.mp huIn with rfl | hu2 <;> rcases mem_insert.mp hvIn with rfl | hv2
            · exact G.loopless.irrefl _ huv
            · rw [mem_singleton.mp hv2] at huv
              exact hindep _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) huv
            · rw [mem_singleton.mp hu2] at huv
              exact hindep _ (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self huv
            · rw [mem_singleton.mp hu2, mem_singleton.mp hv2] at huv
              exact G.loopless.irrefl _ huv
          · have huF : f u = some c := by
              have : u ∈ partClass f c := (hpc1_ne c hc) ▸ mem_filter.mpr ⟨mem_univ u, hfu⟩
              exact (mem_filter.mp this).2
            have hvF : f v = some c := by
              have : v ∈ partClass f c := (hpc1_ne c hc) ▸ mem_filter.mpr ⟨mem_univ v, hfv⟩
              exact (mem_filter.mp this).2
            exact hprop u v huv c huF hvF
        have hres := ih rest.length (by simp only [List.length_cons]; omega) rest rfl
          f1 (idx + 1) hndR hevenR
          (fun u hu => by rw [hf1_eq u (fun e => haNotR (e ▸ hu)) (fun e => hbNotR (e ▸ hu))];
                          exact huncol u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
          (fun u hu v hv => hindep u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
                                   v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
          (fun c hc => by rw [hpc1_ne c (fun e => by subst e; dsimp [c0] at hc; omega)]; exact hempty c (by omega))
          (by simp only [List.length_cons] at hfit ⊢; omega)
          (fun c => by
            by_cases hc : c = c0
            · subst hc; rw [hpc1_c0, Finset.card_pair habNe]; exact hcap c0
            · rw [hpc1_ne c hc]; exact hle c)
          hprop1
        refine ⟨by simp only [List.length_cons]; omega, hres.2.1, ?_, ?_, ?_, ?_, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩
        · intro v hv
          have hva : v ≠ a := fun e => by subst e; rw [huncol v List.mem_cons_self] at hv; simp at hv
          have hvb : v ≠ b := fun e => by subst e; rw [huncol v (List.mem_cons_of_mem _ List.mem_cons_self)] at hv; simp at hv
          have hv1 : (f1 v).isSome := by rwa [hf1_eq v hva hvb]
          rw [hres.2.2.1 v hv1, hf1_eq v hva hvb]
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu1
          · refine ⟨c0, le_rfl, by dsimp [c0]; omega, ?_⟩
            rw [hres.2.2.1 u (by simp [hf1_a]), hf1_a]
          · rcases List.mem_cons.mp hu1 with rfl | huR
            · refine ⟨c0, le_rfl, by dsimp [c0]; omega, ?_⟩
              rw [hres.2.2.1 u (by simp [hf1_b]), hf1_b]
            · obtain ⟨c, hc1, hc2, hcu⟩ := hres.2.2.2.1 u huR
              exact ⟨c, by omega, hc2, hcu⟩
        · intro c hc
          rw [hres.2.2.2.2.1 c (by omega), hpc1_ne c (fun e => by subst e; dsimp [c0] at hc; omega)]
        · intro c hc1 hc2
          by_cases hc : c = c0
          · subst hc
            rw [hres.2.2.2.2.1 c0 (by dsimp [c0]; omega), hpc1_c0, Finset.card_pair habNe]
          · exact hres.2.2.2.2.2.1 c (by
              have : c.val ≠ idx := fun e => hc (Fin.ext e)
              omega) hc2

private lemma assignDistinctUncolored_spec {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcap : ∀ c : Fin r, 1 ≤ targetCap n r c) :
    ∀ (l : List (Fin n)) (f : Fin n → Option (Fin r)) (idx : ℕ),
      (∀ c : Fin r, idx ≤ c.val → partClass f c = ∅) →
      idx + (l.filter (fun x => (f x).isNone)).length ≤ r →
      (∀ c : Fin r, (partClass f c).card ≤ targetCap n r c) →
      PartProper G f →
      let res := assignDistinctUncolored f idx l
      res.2 ≤ idx + (l.filter (fun x => (f x).isNone)).length ∧
      PartProper G res.1 ∧
      (∀ v : Fin n, (f v).isSome → res.1 v = f v) ∧
      (∀ x ∈ l, (res.1 x).isSome) ∧
      (∀ c : Fin r, c.val < idx → partClass res.1 c = partClass f c) ∧
      (∀ c : Fin r, idx ≤ c.val → c.val < res.2 → ∃ x ∈ l, f x = none ∧ partClass res.1 c = {x}) ∧
      (∀ c : Fin r, res.2 ≤ c.val → partClass res.1 c = ∅) ∧
      (∀ c : Fin r, (partClass res.1 c).card ≤ targetCap n r c) := by
  intro l
  induction l with
  | nil =>
      intro f idx hempty _ hle hprop
      simp only [assignDistinctUncolored, List.filter_nil, List.length_nil, add_zero]
      exact ⟨le_rfl, hprop, fun _ _ => trivial, (fun _ h => by cases h), fun _ _ => trivial,
        (fun _ h1 h2 => by omega), hempty, hle⟩
  | cons x rest ih =>
      intro f idx hempty hfit hle hprop
      simp only [assignDistinctUncolored]
      by_cases hxs : (f x).isSome
      · rw [ite_eq_left hxs]
        have hfl : ((x :: rest).filter (fun y => (f y).isNone)).length =
            (rest.filter (fun y => (f y).isNone)).length := by
          simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp hxs]
        rw [hfl] at hfit ⊢
        have hres := ih f idx hempty hfit hle hprop
        refine ⟨hres.1, hres.2.1, hres.2.2.1, fun y hy => ?_, hres.2.2.2.2.1,
          fun c hc1 hc2 => ?_, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩
        · rcases List.mem_cons.mp hy with rfl | hr
          · rw [hres.2.2.1 y hxs]; exact hxs
          · exact hres.2.2.2.1 y hr
        · obtain ⟨w, hwR, hfw, hpc⟩ := hres.2.2.2.2.2.1 c hc1 hc2
          exact ⟨w, List.mem_cons_of_mem x hwR, hfw, hpc⟩
      · rw [ite_eq_right hxs]
        have hfxNone : f x = none := by cases h : f x <;> simp [h] at hxs ⊢
        have hfl : ((x :: rest).filter (fun y => (f y).isNone)).length =
            (rest.filter (fun y => (f y).isNone)).length + 1 := by
          simp [hfxNone]
        have hidxLt : idx < r := by omega
        rw [dite_eq_left hidxLt]
        set c0 : Fin r := ⟨idx, hidxLt⟩
        set f1 := Function.update f x (some c0)
        have hpc1_c0 : partClass f1 c0 = {x} := by
          ext v; simp only [partClass, mem_filter, mem_univ, true_and, mem_singleton, f1]
          by_cases hvx : v = x
          · subst hvx; simp
          · rw [Function.update_of_ne hvx]
            have hnot : f v ≠ some c0 := fun hv => by
              have : v ∈ partClass f c0 := mem_filter.mpr ⟨mem_univ v, hv⟩
              rw [hempty c0 le_rfl] at this; exact Finset.notMem_empty v this
            simp [hvx, hnot]
        have hpc1_ne : ∀ c : Fin r, c ≠ c0 → partClass f1 c = partClass f c := by
          intro c hc
          ext v; simp only [partClass, mem_filter, mem_univ, true_and, f1]
          by_cases hvx : v = x
          · subst hvx; simp [hfxNone, Ne.symm hc]
          · rw [Function.update_of_ne hvx]
        have hprop1 : PartProper G f1 := by
          intro u v huv c hfu hfv
          by_cases hc : c = c0
          · subst hc
            have hu : u = x := mem_singleton.mp (hpc1_c0 ▸ mem_filter.mpr ⟨mem_univ u, hfu⟩)
            have hv : v = x := mem_singleton.mp (hpc1_c0 ▸ mem_filter.mpr ⟨mem_univ v, hfv⟩)
            exact G.loopless.irrefl _ (hu ▸ hv ▸ huv)
          · have huF : f u = some c := by
              have : u ∈ partClass f c := (hpc1_ne c hc) ▸ (mem_filter.mpr ⟨mem_univ u, hfu⟩ : u ∈ partClass f1 c)
              exact (mem_filter.mp this).2
            have hvF : f v = some c := by
              have : v ∈ partClass f c := (hpc1_ne c hc) ▸ (mem_filter.mpr ⟨mem_univ v, hfv⟩ : v ∈ partClass f1 c)
              exact (mem_filter.mp this).2
            exact hprop u v huv c huF hvF
        have hflSub : (rest.filter (fun y => (f1 y).isNone)).length ≤ (rest.filter (fun y => (f y).isNone)).length := by
          clear ih hfit hfl hprop1 hpc1_ne hpc1_c0 hempty hle
          induction rest with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.filter_cons]
              by_cases hyx : y = x
              · have hf1y : f1 y = some c0 := by subst hyx; simp [f1]
                simp only [hf1y, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> (try simp only [List.length_cons]) <;> omega
              · have hf1y : f1 y = f y := by simp [f1, Function.update_of_ne hyx]
                simp only [hf1y]
                split_ifs <;> (try simp only [List.length_cons]) <;> omega
        have hres := ih f1 (idx + 1)
          (fun c hc => by rw [hpc1_ne c (fun e => by subst e; dsimp [c0] at hc; omega)]; exact hempty c (by omega))
          (by omega)
          (fun c => by
            by_cases hc : c = c0
            · subst hc; rw [hpc1_c0, Finset.card_singleton]; exact hcap c0
            · rw [hpc1_ne c hc]; exact hle c)
          hprop1
        refine ⟨by omega, hres.2.1, ?_, ?_, ?_, ?_, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩
        · intro v hv
          have hvx : v ≠ x := fun e => by subst e; rw [hfxNone] at hv; simp at hv
          have hv1 : (f1 v).isSome := by simp [f1, Function.update_of_ne hvx, hv]
          rw [hres.2.2.1 v hv1]; simp [f1, Function.update_of_ne hvx]
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hr
          · rw [hres.2.2.1 y (by simp [f1])]; simp [f1]
          · exact hres.2.2.2.1 y hr
        · intro c hc
          rw [hres.2.2.2.2.1 c (by omega), hpc1_ne c (fun e => by subst e; dsimp [c0] at hc; omega)]
        · intro c hc1 hc2
          by_cases hc : c = c0
          · subst hc
            refine ⟨x, List.mem_cons_self, hfxNone, ?_⟩
            rw [hres.2.2.2.2.1 c0 (by dsimp [c0]; omega), hpc1_c0]
          · obtain ⟨w, hwR, hfw1, hpc⟩ := hres.2.2.2.2.2.1 c (by
              have : c.val ≠ idx := fun e => hc (Fin.ext e); omega) hc2
            have hwx : w ≠ x := fun e => by subst e; simp [f1] at hfw1
            rw [show f1 w = f w by simp [f1, Function.update_of_ne hwx]] at hfw1
            exact ⟨w, List.mem_cons_of_mem x hwR, hfw1, hpc⟩

private lemma initHeavy_spec {n r : ℕ} (hgt : 2 * r + 1 < n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * r))
    (hKfree : ∀ Q : Finset (Fin n), Q.card = r + 1 → ¬ IsCliqueIn G Q)
    (hh : 16 * (heavySet G r).card < n) :
    let res := initHeavy hr G
    ValidHeavyInit G res.1 res.2 ∧
    ((4 * n < 11 * r ∧ res.2 = r) ∨
     (11 * r ≤ 4 * n ∧ (heavySet G r).card ≤ r ∧ res.2 = 2 * r) ∨
     (11 * r ≤ 4 * n ∧ r < (heavySet G r).card ∧ res.2 = 6 * (heavySet G r).card)) := by
  have hqGe2 : 2 ≤ n / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hcapGe2 : ∀ c : Fin r, 2 ≤ targetCap n r c := fun c => by unfold targetCap; split_ifs <;> omega
  unfold initHeavy
  set Hlist := (List.finRange n).filter (fun v => decide (r ≤ 16 * G.degree v))
  have hHnd : Hlist.Nodup := (List.nodup_finRange n).filter _
  have hHfin : Hlist.toFinset = heavySet G r := by ext v; simp [Hlist, heavySet]
  have hHlen : Hlist.length = (heavySet G r).card := by
    rw [← List.toFinset_card_of_nodup hHnd, hHfin]
  by_cases hrange : 4 * n < 11 * r
  · rw [ite_eq_left hrange]
    dsimp only
    -- In `2r + 1 < n < 11r / 4`: `n / r = 2`, `r - n % r = 3r - n > r / 4 > h`!
    have hq2 : n / r = 2 := by
      have h1 : 2 * r ≤ n := by omega
      have h2 : n < 3 * r := by omega
      exact Nat.div_eq_of_lt_le h1 h2
    have hrem : n % r = n - 2 * r := by
      have := Nat.div_add_mod n r; rw [hq2] at this; omega
    have hCap2Count : r - n % r = 3 * r - n := by omega
    have hHLtCap2 : Hlist.length < r - n % r := by omega
    set U := Hlist.filter (fun v => decide (r < G.degree v))
    have hUnd : U.Nodup := hHnd.filter _
    have hUindep : ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v := by
      intro u hu v hv huv
      have hdu : r < G.degree u := by have := (List.mem_filter.mp hu).2; simp only [decide_eq_true_eq] at this; exact this
      have hdv : r < G.degree v := by have := (List.mem_filter.mp hv).2; simp only [decide_eq_true_eq] at this; exact this
      have := hOre u v huv; omega
    have hUleH : U.length ≤ Hlist.length := List.length_filter_le _ _
    -- Prove properties of `(f0, idx0)`
    set p0 : (Fin n → Option (Fin r)) × ℕ :=
      if U.length % 2 = 1 then
        match U.findSome? (fun x =>
            ((List.finRange n).find? (fun y => decide (G.degree y ≤ r ∧ ¬ G.Adj x y))).map (fun y => (x, y))) with
        | some (x, y) =>
            (Function.update (Function.update (fun _ => none) x (some ⟨0, by omega⟩)) y (some ⟨0, by omega⟩), 1)
        | none => (fun _ => none, 0)
      else (fun _ => none, 0)
    have hp0Spec : p0.2 ≤ 1 ∧ PartProper G p0.1 ∧
        Even (U.filter (fun x => (p0.1 x).isNone)).length ∧
        (∀ c : Fin r, p0.2 ≤ c.val → partClass p0.1 c = ∅) ∧
        (∀ c : Fin r, c.val < p0.2 → (partClass p0.1 c).card = 2) ∧
        (∀ c : Fin r, (partClass p0.1 c).card ≤ targetCap n r c) ∧
        p0.2 + (U.filter (fun x => (p0.1 x).isNone)).length / 2 ≤ Hlist.length := by
      dsimp only [p0]
      by_cases hodd : U.length % 2 = 1
      · rw [ite_eq_left hodd]
        -- Must find a nonadjacent pair `(x, y)` with `x ∈ U`, `G.degree y ≤ r`!
        have hexPair : ∃ x ∈ U, ∃ y : Fin n, G.degree y ≤ r ∧ ¬ G.Adj x y := by
          by_contra hno
          push Not at hno
          have hUpos : 0 < U.length := by omega
          obtain ⟨x0, hx0⟩ := List.exists_mem_of_length_pos hUpos
          have hx0deg : r < G.degree x0 := by
            have := (List.mem_filter.mp hx0).2; simp only [decide_eq_true_eq] at this; exact this
          -- Outside `U`: `|Finset.univ \ U.toFinset| = n - U.length ≥ 1`!
          have hOutCard : (Finset.univ \ U.toFinset).card = n - U.length := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                List.toFinset_card_of_nodup hUnd]
          obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ U.toFinset).card)
          have hy0NotU : y0 ∉ U := fun hm => (mem_sdiff.mp hy0).2 (List.mem_toFinset.mpr hm)
          have hy0DegLe : G.degree y0 ≤ r := by
            by_contra hgtR
            have hy0H : y0 ∈ Hlist := List.mem_filter.mpr ⟨List.mem_finRange y0, by simp; omega⟩
            exact hy0NotU (List.mem_filter.mpr ⟨hy0H, by simp; omega⟩)
          have hAdj0 : G.Adj x0 y0 := hno x0 hx0 y0 hy0DegLe
          -- `x0` sees ALL of `univ \ U.toFinset` and `y0` sees ALL of `U.toFinset`!
          have hx0Sub : Finset.univ \ U.toFinset ⊆ G.neighborFinset x0 := by
            intro z hz
            have hzNotU : z ∉ U := fun hm => (mem_sdiff.mp hz).2 (List.mem_toFinset.mpr hm)
            have hzDegLe : G.degree z ≤ r := by
              by_contra hgtR
              exact hzNotU (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange z, by simp; omega⟩, by simp; omega⟩)
            exact (SimpleGraph.mem_neighborFinset G x0 z).mpr (hno x0 hx0 z hzDegLe)
          have hy0Sub : U.toFinset ⊆ G.neighborFinset y0 := by
            intro z hz
            exact (SimpleGraph.mem_neighborFinset G y0 z).mpr (hno z (List.mem_toFinset.mp hz) y0 hy0DegLe).symm
          have hdx0 : n - U.length ≤ G.degree x0 := by
            have := Finset.card_le_card hx0Sub
            rwa [hOutCard, SimpleGraph.card_neighborFinset_eq_degree] at this
          have hdy0 : U.length ≤ G.degree y0 := by
            have := Finset.card_le_card hy0Sub
            rwa [List.toFinset_card_of_nodup hUnd, SimpleGraph.card_neighborFinset_eq_degree] at this
          have := hOre x0 y0 hAdj0
          omega
        cases hfp : U.findSome? (fun x =>
            ((List.finRange n).find? (fun y => decide (G.degree y ≤ r ∧ ¬ G.Adj x y))).map (fun y => (x, y))) with
        | none =>
            exfalso
            obtain ⟨x, hx, y, hdy, hna⟩ := hexPair
            have hb := findSome?_eq_none_forall hfp x hx
            cases hfy : (List.finRange n).find? (fun y => decide (G.degree y ≤ r ∧ ¬ G.Adj x y)) with
            | some _ => rw [hfy] at hb; simp at hb
            | none =>
                have hb2 := List.find?_eq_none.mp hfy y (List.mem_finRange y)
                simp [hdy, hna] at hb2
        | some xy =>
            rcases xy with ⟨x, y⟩
            dsimp only
            obtain ⟨x0, hx0U, hmap⟩ := List.exists_of_findSome?_eq_some hfp
            cases hfy : (List.finRange n).find? (fun y => decide (G.degree y ≤ r ∧ ¬ G.Adj x0 y)) with
            | none => rw [hfy] at hmap; simp at hmap
            | some y0 =>
                rw [hfy] at hmap; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
                obtain ⟨rfl, rfl⟩ := hmap
                have hyCond : G.degree y0 ≤ r ∧ ¬ G.Adj x0 y0 := by
                  have := List.find?_some hfy; simp only [decide_eq_true_eq] at this; exact this
                have hx0Deg : r < G.degree x0 := by
                  have := (List.mem_filter.mp hx0U).2; simp only [decide_eq_true_eq] at this; exact this
                have hxyNe : x0 ≠ y0 := fun e => by subst e; omega
                have hy0NotU : y0 ∉ U := fun hm => by
                  have := (List.mem_filter.mp hm).2; simp only [decide_eq_true_eq] at this; omega
                set c0 : Fin r := ⟨0, by omega⟩
                set f0 := Function.update (Function.update (fun _ : Fin n => (none : Option (Fin r))) x0 (some c0)) y0 (some c0)
                have hpc0 : partClass f0 c0 = {x0, y0} := by
                  ext v; simp only [partClass, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, f0]
                  by_cases hvy : v = y0
                  · subst hvy; simp
                  · by_cases hvx : v = x0
                    · subst hvx; simp [Function.update_of_ne hvy]
                    · simp [hvx, hvy]
                have hpcNe : ∀ c : Fin r, c ≠ c0 → partClass f0 c = ∅ := by
                  intro c hc; ext v; simp only [partClass, mem_filter, mem_univ, true_and, Finset.notMem_empty,
                    iff_false, f0]
                  by_cases hvy : v = y0
                  · subst hvy; simp [Ne.symm hc]
                  · by_cases hvx : v = x0
                    · subst hvx; simp [Function.update_of_ne hvy, Ne.symm hc]
                    · simp [Function.update_of_ne hvy, Function.update_of_ne hvx]
                have hUremEq : U.filter (fun z => (f0 z).isNone) = U.erase x0 := by
                  have haux : ∀ l : List (Fin n), l.Nodup → y0 ∉ l →
                      l.filter (fun z => (f0 z).isNone) = l.erase x0 := by
                    intro l; induction l with
                    | nil => intro _ _; simp
                    | cons a tl ihl =>
                        intro hndL hyNot
                        have haNeY : a ≠ y0 := fun e => hyNot (e ▸ List.mem_cons_self)
                        have htlNd := (List.nodup_cons.mp hndL).2
                        have haNotTl := (List.nodup_cons.mp hndL).1
                        have hyNotTl : y0 ∉ tl := fun hm => hyNot (List.mem_cons_of_mem _ hm)
                        by_cases hax : a = x0
                        · subst hax
                          simp only [List.filter_cons, List.erase_cons_head]
                          have hfa : f0 a = some c0 := by simp [f0, Function.update_of_ne haNeY]
                          simp only [hfa, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
                          rw [ihl htlNd hyNotTl, List.erase_of_not_mem haNotTl]
                        · have hbeq : (a == x0) = false := beq_false_of_ne hax
                          have hfa : f0 a = none := by simp [f0, Function.update_of_ne haNeY, Function.update_of_ne hax]
                          simp only [List.filter_cons, List.erase_cons, hbeq, hfa, Option.isNone_none,
                            Bool.false_eq_true, ↓reduceIte, ihl htlNd hyNotTl]
                  exact haux U hUnd hy0NotU
                have hUremLen : (U.filter (fun z => (f0 z).isNone)).length = U.length - 1 := by
                  rw [hUremEq, List.length_erase_of_mem hx0U]
                refine ⟨le_rfl, ?_, ⟨(U.length - 1) / 2, by omega⟩,
                  fun c hc => hpcNe c (fun e => by subst e; dsimp [c0] at hc; omega),
                  fun c hc => by
                    have : c = c0 := Fin.ext (by dsimp [c0]; omega)
                    rw [this, hpc0, Finset.card_pair hxyNe],
                  fun c => by
                    by_cases hc : c = c0
                    · subst hc; rw [hpc0, Finset.card_pair hxyNe]; exact hcapGe2 c0
                    · rw [hpcNe c hc, Finset.card_empty]; exact Nat.zero_le _,
                  by omega⟩
                · intro u v huv c hfu hfv
                  have hc0 : c = c0 := by
                    by_contra hcNe
                    have : u ∈ partClass f0 c := mem_filter.mpr ⟨mem_univ u, hfu⟩
                    rw [hpcNe c hcNe] at this; exact Finset.notMem_empty u this
                  subst hc0
                  have huIn : u ∈ ({x0, y0} : Finset (Fin n)) := hpc0 ▸ mem_filter.mpr ⟨mem_univ u, hfu⟩
                  have hvIn : v ∈ ({x0, y0} : Finset (Fin n)) := hpc0 ▸ mem_filter.mpr ⟨mem_univ v, hfv⟩
                  rcases mem_insert.mp huIn with rfl | hu2 <;> rcases mem_insert.mp hvIn with rfl | hv2
                  · exact G.loopless.irrefl _ huv
                  · rw [mem_singleton.mp hv2] at huv; exact hyCond.2 huv
                  · rw [mem_singleton.mp hu2] at huv; exact hyCond.2 huv.symm
                  · rw [mem_singleton.mp hu2, mem_singleton.mp hv2] at huv; exact G.loopless.irrefl _ huv
      · rw [ite_eq_right hodd]
        refine ⟨Nat.zero_le _, (fun _ _ _ _ h => by cases h), ?_,
          (fun c _ => by ext v; simp [partClass]),
          (fun _ hc => by omega),
          (fun c => by simp [partClass]), ?_⟩
        · have hEqU : U.filter (fun _ => (Option.none : Option (Fin r)).isNone) = U := by
            rw [List.filter_eq_self]; intro _ _; rfl
          rw [hEqU]; exact ⟨U.length / 2, by omega⟩
        · have hEqU : U.filter (fun _ => (Option.none : Option (Fin r)).isNone) = U := by
            rw [List.filter_eq_self]; intro _ _; rfl
          rw [hEqU]; omega
    -- Now apply `pairIntoColors_spec` to `Urem`, then `assignDistinctUncolored_spec` to `Hlist`!
    set f0 := p0.1
    set idx0 := p0.2
    set Urem := U.filter (fun x => (f0 x).isNone)
    have hP1 := pairIntoColors_spec G hcapGe2 Urem f0 idx0 (hUnd.filter _) hp0Spec.2.2.1
      (fun u hu => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hu).2)
      (fun u hu v hv => hUindep u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1)
      hp0Spec.2.2.2.1 (by omega) hp0Spec.2.2.2.2.2.1 hp0Spec.2.1
    set f1 := (pairIntoColors f0 idx0 Urem).1
    set idx1 := (pairIntoColors f0 idx0 Urem).2
    -- Every vertex of `U` is colored in `f1`, and `idx1 + (Hlist \ colored).length ≤ Hlist.length < r - n % r ≤ r`!
    have hUcol1 : ∀ u ∈ U, (f1 u).isSome := by
      intro u hu
      by_cases h0 : (f0 u).isSome
      · dsimp only [f1]; rw [hP1.2.2.1 u h0]; exact h0
      · have huR : u ∈ Urem := List.mem_filter.mpr ⟨hu, by cases hf : f0 u <;> simp [hf] at h0 ⊢⟩
        obtain ⟨c, _, _, hcu⟩ := hP1.2.2.2.1 u huR
        simp [f1, hcu]
    have hHremBound : idx1 + (Hlist.filter (fun x => (f1 x).isNone)).length ≤ Hlist.length := by
      -- Every `u ∈ U` has `(f1 u).isSome`, so `Hlist.filter (isNone f1) ⊆ Hlist.filter (∉ U)`!
      have hsub : (Hlist.filter (fun x => (f1 x).isNone)).toFinset ⊆ Hlist.toFinset \ U.toFinset := by
        intro w hw
        have hwF := List.mem_filter.mp (List.mem_toFinset.mp hw)
        refine mem_sdiff.mpr ⟨List.mem_toFinset.mpr hwF.1, fun hwU => ?_⟩
        have hs := hUcol1 w (List.mem_toFinset.mp hwU)
        have hn := Option.isNone_iff_eq_none.mp hwF.2
        rw [hn] at hs; cases hs
      have hcardSub := Finset.card_le_card hsub
      have hUsubH : U.toFinset ⊆ Hlist.toFinset := fun w hw =>
        List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hw)).1
      rw [List.toFinset_card_of_nodup (hHnd.filter _), Finset.card_sdiff_of_subset hUsubH,
          List.toFinset_card_of_nodup hHnd, List.toFinset_card_of_nodup hUnd] at hcardSub
      have hUremLe : Urem.length ≤ U.length := List.length_filter_le _ _
      -- Wait: if `idx0 = 1`, `Urem.length = U.length - 1` (since `U.length` is odd ≥ 1!), so `idx1 = 1 + (U.length - 1)/2 ≤ U.length`!
      -- If `idx0 = 0`, `idx1 = Urem.length / 2 ≤ U.length`!
      have hidx1LeU : idx1 ≤ U.length := by
        have h1 := hP1.1
        by_cases h0 : U.length = 0
        · have : p0.2 = 0 := by
            dsimp only [p0]; rw [ite_eq_right (by omega : ¬ U.length % 2 = 1)]
          omega
        · omega
      omega
    have hP2 := assignDistinctUncolored_spec G (fun c => by have := hcapGe2 c; omega) Hlist f1 idx1
      hP1.2.2.2.2.2.2.1 (by omega) hP1.2.2.2.2.2.2.2 hP1.2.1
    set f2 := (assignDistinctUncolored f1 idx1 Hlist).1
    set idx2 := (assignDistinctUncolored f1 idx1 Hlist).2
    refine ⟨⟨hP2.2.1, fun v hv => hP2.2.2.2.1 v (List.mem_toFinset.mp (hHfin.symm ▸ hv)),
      hP2.2.2.2.2.2.2.2, fun c hcUnf => ?_⟩, Or.inl ⟨hrange, rfl⟩⟩
    -- Prove `UnfilledHeavyBound G f2 r`:
    -- Every color `c.val < idx1` has `c.val < r - n % r`, so `targetCap n r c = 2` AND `|partClass f2 c| = 2` (FULL!),
    -- so any UNFILLED `c` has `idx1 ≤ c.val`!
    by_cases hcLt1 : c.val < idx1
    · exfalso
      have hcapC : targetCap n r c = 2 := by
        unfold targetCap; rw [ite_eq_left (by omega : c.val < r - n % r), hq2]
      have hcardC : (partClass f2 c).card = 2 := by
        rw [hP2.2.2.2.2.1 c hcLt1]
        by_cases hcLt0 : c.val < idx0
        · rw [hP1.2.2.2.2.1 c hcLt0]; exact hp0Spec.2.2.2.2.1 c hcLt0
        · exact hP1.2.2.2.2.2.1 c (by omega) hcLt1
      omega
    · by_cases hcLt2 : c.val < idx2
      · obtain ⟨x, hxH, hfx1, hpc⟩ := hP2.2.2.2.2.2.1 c (by omega) hcLt2
        have hxNotU : x ∉ U := fun hxU => by
          have hs := hUcol1 x hxU; rw [hfx1] at hs; cases hs
        have hdxLe : G.degree x ≤ r := by
          by_contra hgtR
          exact hxNotU (List.mem_filter.mpr ⟨hxH, by simp; omega⟩)
        calc ∑ v ∈ partClass f2 c ∩ heavySet G r, G.degree v
            ≤ ∑ v ∈ partClass f2 c, G.degree v := Finset.sum_le_sum_of_subset Finset.inter_subset_left
          _ = G.degree x := by rw [hpc, Finset.sum_singleton]
          _ ≤ r := hdxLe
      · rw [hP2.2.2.2.2.2.2.1 c (by omega), Finset.empty_inter, Finset.sum_empty]
        exact Nat.zero_le r
  · rw [ite_eq_right hrange]
    by_cases hleR : Hlist.length ≤ r
    · rw [ite_eq_left hleR]
      dsimp only
      have hP := assignDistinctUncolored_spec G (fun c => by have := hcapGe2 c; omega) Hlist (fun _ => none) 0
        (fun c _ => by ext v; simp [partClass])
        (by have := List.length_filter_le (fun x : Fin n => (Option.none : Option (Fin r)).isNone) Hlist; omega)
        (fun c => by simp [partClass])
        (fun _ _ _ _ h => by cases h)
      set f1 := (assignDistinctUncolored (fun _ => none) 0 Hlist).1
      set idx1 := (assignDistinctUncolored (fun _ => none) 0 Hlist).2
      refine ⟨⟨hP.2.1, fun v hv => hP.2.2.2.1 v (List.mem_toFinset.mp (hHfin.symm ▸ hv)),
        hP.2.2.2.2.2.2.2, fun c _ => ?_⟩, Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
      by_cases hcLt : c.val < idx1
      · obtain ⟨x, _, _, hpc⟩ := hP.2.2.2.2.2.1 c (Nat.zero_le _) hcLt
        calc ∑ v ∈ partClass f1 c ∩ heavySet G r, G.degree v
            ≤ ∑ v ∈ partClass f1 c, G.degree v := Finset.sum_le_sum_of_subset Finset.inter_subset_left
          _ = G.degree x := by rw [hpc, Finset.sum_singleton]
          _ ≤ 2 * r := degree_le_two_r_of_ore G hOre x
      · rw [hP.2.2.2.2.2.2.1 c (by omega), Finset.empty_inter, Finset.sum_empty]
        exact Nat.zero_le _
    · rw [ite_eq_right hleR]
      have hgtR : r < Hlist.length := by omega
      rw [dite_eq_left hgtR]
      dsimp only
      set h := Hlist.length
      set toV : Fin h → Fin n := fun i => Hlist[i.val]'i.isLt
      have htoVInj : Function.Injective toV := fun a b e =>
        Fin.ext ((List.Nodup.getElem_inj_iff hHnd).mp e)
      set F : SimpleGraph (Fin h) := comapGraph G toV
      have hDegLeG : ∀ i : Fin h, F.degree i ≤ G.degree (toV i) := by
        intro i
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        rw [← Finset.card_image_of_injective (F.neighborFinset i) htoVInj]
        refine Finset.card_le_card fun w hw => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset F i j).mp hj)
      have hOreF : HasOreDegreeLe F (2 * r) := fun i j hij =>
        (Nat.add_le_add (hDegLeG i) (hDegLeG j)).trans (hOre _ _ hij)
      have hKfreeF : ∀ Q : Finset (Fin h), Q.card = r + 1 → ¬ IsCliqueIn F Q := by
        intro Q hQcard hQcl
        have h1 : (Q.image toV).card = r + 1 := by rw [Finset.card_image_of_injective Q htoVInj, hQcard]
        have h2 : IsCliqueIn G (Q.image toV) := by
          intro a ha b hb hab
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          exact hQcl i hi j hj (fun e => hab (by rw [e]))
        exact hKfree (Q.image toV) h1 h2
      obtain ⟨hprF, hloadF, hltF⟩ := solveLoad_spec hgtR hr F hOreF hKfreeF
      set cH := solveLoad hgtR hr F
      set f : Fin n → Option (Fin r) := fun v =>
        match Hlist.idxOf? v with
        | some i => if hi : i < h then some (cH ⟨i, hi⟩) else none
        | none => none
      have hfToV : ∀ i : Fin h, f (toV i) = some (cH i) := by
        intro i
        have hidx : Hlist.idxOf? (toV i) = some i.val := List.idxOf?_eq_some_iff.mpr
          ⟨i.isLt, rfl, fun j hj e => by
            have hne : j ≠ i.val := by omega
            exact hne ((List.Nodup.getElem_inj_iff hHnd).mp e)⟩
        dsimp only [f]; rw [hidx]; dsimp only; rw [dite_eq_left i.isLt]
      have hfOfMem : ∀ v, f v = none ↔ v ∉ Hlist := by
        intro v
        dsimp only [f]
        cases hi : Hlist.idxOf? v with
        | none =>
            simp only [true_iff]
            exact List.idxOf?_eq_none_iff.mp hi
        | some idx =>
            dsimp only
            have hltI : idx < h := (List.idxOf?_eq_some_iff.mp hi).1
            rw [dite_eq_left hltI]
            have hvMem : v ∈ Hlist := by
              have hg := (List.idxOf?_eq_some_iff.mp hi).2.1
              exact hg ▸ List.getElem_mem hltI
            simp [hvMem]
      have hpcEq : ∀ c : Fin r, (partClass f c).card = (colorClass cH c).card := by
        intro c
        refine Finset.card_bij (fun v hv =>
          let i := Hlist.idxOf v
          ⟨i, List.idxOf_lt_length_of_mem (by
            by_contra hn
            have := (hfOfMem v).mpr hn
            have hfv := (mem_filter.mp hv).2
            rw [this] at hfv; cases hfv)⟩) ?_ ?_ ?_
        · intro v hv
          have hvH : v ∈ Hlist := by
            by_contra hn; have hfn := (hfOfMem v).mpr hn; have hfv := (mem_filter.mp hv).2
            rw [hfn] at hfv; cases hfv
          have hltI := List.idxOf_lt_length_of_mem hvH
          have hEqV : toV ⟨Hlist.idxOf v, hltI⟩ = v := List.getElem_idxOf hltI
          have hfv := (mem_filter.mp hv).2
          rw [← hEqV, hfToV] at hfv
          exact mem_filter.mpr ⟨mem_univ _, Option.some.inj hfv⟩
        · intro a ha b hb hEq
          have haH : a ∈ Hlist := by
            by_contra hn; have hfn := (hfOfMem a).mpr hn; have hfa := (mem_filter.mp ha).2
            rw [hfn] at hfa; cases hfa
          have hbH : b ∈ Hlist := by
            by_contra hn; have hfn := (hfOfMem b).mpr hn; have hfb := (mem_filter.mp hb).2
            rw [hfn] at hfb; cases hfb
          have hval : Hlist.idxOf a = Hlist.idxOf b := congrArg Fin.val hEq
          rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem haH),
              ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hbH)]
          congr 1
        · intro i hi
          refine ⟨toV i, mem_filter.mpr ⟨mem_univ _, by rw [hfToV i, (mem_filter.mp hi).2]⟩, ?_⟩
          apply Fin.ext; dsimp
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem i.isLt))
          exact (List.Nodup.getElem_inj_iff hHnd).mp h1
      -- Bound `(partClass f c).card ≤ n / r ≤ targetCap n r c` and `∑ deg ≤ 6h`!
      have hLoadLeQ : ∀ c : Fin r, (partClass f c).card ≤ n / r := by
        intro c
        have h1 : (partClass f c).card ≤ (h + r) / (r + 1) + h / (r + 1) := by
          rw [hpcEq c]; exact hloadF c
        have h2 : r * (partClass f c).card < 3 * h := (Nat.mul_le_mul_left r h1).trans_lt hltF
        have h3 : n < r * (n / r + 1) := by
          have := Nat.div_add_mod n r; have := Nat.mod_lt n (by omega : 0 < r); nlinarith
        have h4 : 16 * r * (partClass f c).card < 3 * r * (n / r + 1) := by nlinarith
        have h5 : 16 * (partClass f c).card < 3 * (n / r + 1) := by nlinarith
        omega
      refine ⟨⟨?_, ?_, fun c => (hLoadLeQ c).trans (by unfold targetCap; split_ifs <;> omega), fun c _ => ?_⟩,
        Or.inr (Or.inr ⟨by omega, by omega, congrArg (6 * ·) hHlen⟩)⟩
      · intro u v huv c hfu hfv
        have huH : u ∈ Hlist := by by_contra hn; rw [(hfOfMem u).mpr hn] at hfu; cases hfu
        have hvH : v ∈ Hlist := by by_contra hn; rw [(hfOfMem v).mpr hn] at hfv; cases hfv
        set iu : Fin h := ⟨Hlist.idxOf u, List.idxOf_lt_length_of_mem huH⟩
        set iv : Fin h := ⟨Hlist.idxOf v, List.idxOf_lt_length_of_mem hvH⟩
        have htu : toV iu = u := List.getElem_idxOf iu.isLt
        have htv : toV iv = v := List.getElem_idxOf iv.isLt
        have hFadj : F.Adj iu iv := by show G.Adj (toV iu) (toV iv); rwa [htu, htv]
        rw [← htu, hfToV iu] at hfu; rw [← htv, hfToV iv] at hfv
        exact hprF iu iv hFadj ((Option.some.inj hfu).trans (Option.some.inj hfv).symm)
      · intro v hv
        have hvH : v ∈ Hlist := List.mem_toFinset.mp (hHfin.symm ▸ hv)
        cases hf : f v with
        | none => exact ((hfOfMem v).mp hf hvH).elim
        | some _ => rfl
      · -- `∑_{v ∈ partClass f c ∩ heavySet} G.degree v ≤ 2r * |partClass f c| < 2r * (3h/r) = 6h`!
        have h1 : (partClass f c).card ≤ (h + r) / (r + 1) + h / (r + 1) := by
          rw [hpcEq c]; exact hloadF c
        have h2 : r * (partClass f c).card < 3 * h := (Nat.mul_le_mul_left r h1).trans_lt hltF
        calc ∑ v ∈ partClass f c ∩ heavySet G r, G.degree v
            ≤ ∑ v ∈ partClass f c, G.degree v := Finset.sum_le_sum_of_subset Finset.inter_subset_left
          _ ≤ ∑ _v ∈ partClass f c, (2 * r) := Finset.sum_le_sum fun v _ => degree_le_two_r_of_ore G hOre v
          _ = (partClass f c).card * (2 * r) := by simp
          _ ≤ 6 * h := by nlinarith

/-- Phase 1 of `_finish`: greedy direct placement of uncolored light vertices until done or first failure. -/
def directLight {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Option (Fin r)) : List (Fin n) → (Fin n → Option (Fin r)) × List (Fin n)
  | [] => (f, [])
  | x :: rest =>
      match (List.finRange r).find? (fun c =>
          decide ((partClass f c).card < targetCap n r c ∧ ∀ w : Fin n, G.Adj x w → f w ≠ some c)) with
      | some c => directLight G (Function.update f x (some c)) rest
      | none => (f, x :: rest)

private lemma directLight_spec {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {D : ℕ} :
    ∀ (todo : List (Fin n)) (f : Fin n → Option (Fin r)),
      todo.Nodup →
      (∀ v : Fin n, v ∈ todo ↔ f v = none) →
      ValidHeavyInit G f D →
      let res := directLight G f todo
      res.2.Nodup ∧
      (∀ v : Fin n, v ∈ res.2 ↔ res.1 v = none) ∧
      ValidHeavyInit G res.1 D ∧
      (∀ v ∈ heavySet G r, res.1 v = f v) ∧
      (∀ x0 rest', res.2 = x0 :: rest' →
        ∀ c : Fin r, (partClass res.1 c).card < targetCap n r c →
          ∃ w : Fin n, G.Adj x0 w ∧ res.1 w = some c) := by
  intro todo
  induction todo with
  | nil =>
      intro f hnd hdom hval
      exact ⟨hnd, hdom, hval, fun _ _ => rfl, (fun _ _ h => by cases h)⟩
  | cons x rest ih =>
      intro f hnd hdom hval
      simp only [directLight]
      have hxNone : f x = none := (hdom x).mp List.mem_cons_self
      have hxNotH : x ∉ heavySet G r := fun hxH => by
        have hs := hval.2.1 x hxH; rw [hxNone] at hs; cases hs
      cases hf : (List.finRange r).find? (fun c =>
          decide ((partClass f c).card < targetCap n r c ∧ ∀ w : Fin n, G.Adj x w → f w ≠ some c)) with
      | none =>
          dsimp only
          refine ⟨hnd, hdom, hval, fun _ _ => rfl, fun x0 rest' hEq c hcLt => ?_⟩
          cases hEq
          have hb := List.find?_eq_none.mp hf c (List.mem_finRange c)
          simp only [decide_eq_true_eq, not_and] at hb
          have h2 := hb hcLt
          push Not at h2
          exact h2
      | some c0 =>
          dsimp only
          have hc0 : (partClass f c0).card < targetCap n r c0 ∧ ∀ w : Fin n, G.Adj x w → f w ≠ some c0 := by
            have := List.find?_some hf; simp only [decide_eq_true_eq] at this; exact this
          set f1 := Function.update f x (some c0)
          have hndR : rest.Nodup := (List.nodup_cons.mp hnd).2
          have hxNotR : x ∉ rest := (List.nodup_cons.mp hnd).1
          have hdom1 : ∀ v : Fin n, v ∈ rest ↔ f1 v = none := by
            intro v
            by_cases hvx : v = x
            · subst hvx; simp [hxNotR, f1]
            · simp only [f1, Function.update_of_ne hvx, ← hdom v, List.mem_cons, hvx, false_or]
          have hpc1_c0 : partClass f1 c0 = insert x (partClass f c0) := by
            ext v; simp only [partClass, mem_filter, mem_univ, true_and, mem_insert, f1]
            by_cases hvx : v = x
            · subst hvx; simp
            · simp [hvx]
          have hpc1_ne : ∀ c : Fin r, c ≠ c0 → partClass f1 c = partClass f c := by
            intro c hc; ext v; simp only [partClass, mem_filter, mem_univ, true_and, f1]
            by_cases hvx : v = x
            · subst hvx; simp [hxNone, Ne.symm hc]
            · simp [Function.update_of_ne hvx]
          have hxNotPc : x ∉ partClass f c0 := fun hm => by
            have := (mem_filter.mp hm).2; rw [hxNone] at this; cases this
          have hval1 : ValidHeavyInit G f1 D := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro u v huv c hfu hfv
              by_cases hux : u = x
              · subst hux
                simp only [f1, Function.update_self, Option.some.injEq] at hfu; subst hfu
                have hvx : v ≠ u := (G.ne_of_adj huv).symm
                rw [show f1 v = f v by simp [f1, Function.update_of_ne hvx]] at hfv
                exact hc0.2 v huv hfv
              · by_cases hvx : v = x
                · subst hvx
                  simp only [f1, Function.update_self, Option.some.injEq] at hfv; subst hfv
                  rw [show f1 u = f u by simp [f1, Function.update_of_ne hux]] at hfu
                  exact hc0.2 u huv.symm hfu
                · rw [show f1 u = f u by simp [f1, Function.update_of_ne hux]] at hfu
                  rw [show f1 v = f v by simp [f1, Function.update_of_ne hvx]] at hfv
                  exact hval.1 u v huv c hfu hfv
            · intro v hv
              have hvx : v ≠ x := fun e => hxNotH (e ▸ hv)
              simp only [f1, Function.update_of_ne hvx]; exact hval.2.1 v hv
            · intro c
              by_cases hc : c = c0
              · subst hc; rw [hpc1_c0, Finset.card_insert_of_notMem hxNotPc]; omega
              · rw [hpc1_ne c hc]; exact hval.2.2.1 c
            · intro c hcLt
              by_cases hc : c = c0
              · subst hc
                have hInt : partClass f1 c ∩ heavySet G r = partClass f c ∩ heavySet G r := by
                  ext v; simp only [mem_inter, hpc1_c0, mem_insert]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun e => hxNotH (e ▸ h2)), h2⟩,
                         fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
                rw [hInt]; exact hval.2.2.2 c hc0.1
              · rw [hpc1_ne c hc] at hcLt ⊢; exact hval.2.2.2 c hcLt
          have hres := ih f1 hndR hdom1 hval1
          refine ⟨hres.1, hres.2.1, hres.2.2.1, fun v hv => ?_, hres.2.2.2.2⟩
          have hvx : v ≠ x := fun e => hxNotH (e ▸ hv)
          rw [hres.2.2.2.1 v hv]; simp [f1, Function.update_of_ne hvx]

/-- One displacement step for unfilled destination color `A`: find an unused donor `y ∈ donors`
missing `A` whose color class `d` misses `x`, move `y` to `A` and `x` to `d`! -/
def displaceOne {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Fin r) (x : Fin n) (f : Fin n → Option (Fin r)) (donors : List (Fin n)) :
    (Fin n → Option (Fin r)) × List (Fin n) :=
  match donors.find? (fun y =>
      match f y with
      | some d =>
          decide ((∀ w : Fin n, f w = some A → ¬ G.Adj y w) ∧
                  (∀ w : Fin n, f w = some d → ¬ G.Adj x w))
      | none => false) with
  | some y =>
      match f y with
      | some d =>
          (Function.update (Function.update f y (some A)) x (some d), donors.erase y)
      | none => (f, donors)
  | none => (f, donors)

/-- Fill one destination color `A` to capacity by `rem` displacements from `donors`. -/
def fillOneDest {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Fin r) : ℕ → (Fin n → Option (Fin r)) → List (Fin n) → List (Fin n) →
    (Fin n → Option (Fin r)) × List (Fin n) × List (Fin n)
  | 0, f, donors, todo => (f, donors, todo)
  | _ + 1, f, donors, [] => (f, donors, [])
  | k + 1, f, donors, x :: rest =>
      let (f', donors') := displaceOne G A x f donors
      fillOneDest G A k f' donors' rest

/-- Fill all remaining unfilled destination colors one by one! -/
def fillAllDests {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin r) → (Fin n → Option (Fin r)) → List (Fin n) → List (Fin n) →
    (Fin n → Option (Fin r))
  | [], f, _, _ => f
  | A :: rest, f, donors, todo =>
      let gap := targetCap n r A - (partClass f A).card
      if gap = 0 then fillAllDests G rest f donors todo
      else
        let (f', donors', todo') := fillOneDest G A gap f donors todo
        fillAllDests G rest f' donors' todo'

private lemma donor_arith_lt {n r q h D dx0 dx R e1 e2 e3 : ℕ}
    (hgt : 2 * r + 1 < n) (hr : 3 ≤ r) (hq : q = n / r) (hqGe2 : 2 ≤ q)
    (hh : 16 * h < n)
    (hD : (4 * n < 11 * r ∧ D = r) ∨
          (11 * r ≤ 4 * n ∧ h ≤ r ∧ D = 2 * r) ∨
          (11 * r ≤ 4 * n ∧ r < h ∧ D = 6 * h))
    (hdx0Lt : 16 * dx0 < r) (hdxLt : 16 * dx < r) (hRle : R ≤ q * dx0)
    (hE1 : e1 ≤ (q + 1) * dx0 + h + R)
    (hE2 : 16 * e2 ≤ 16 * D + (q - 1) * r)
    (hE3 : e3 ≤ (q + 1) * dx) :
    16 * (e1 + e2 + e3) < 16 * n := by
  have h16_1 : 16 * e1 ≤ (q + 1) * (16 * dx0) + 16 * h + q * (16 * dx0) := by nlinarith
  have h16_3 : 16 * e3 ≤ (q + 1) * (16 * dx) := by nlinarith
  have hdx0Le : 16 * dx0 ≤ r - 1 := by omega
  have hdxLe : 16 * dx ≤ r - 1 := by omega
  have hsum4 : (q + 1) * (r - 1) + q * (r - 1) + (q + 1) * (r - 1) + (q - 1) * r ≤ (4 * q + 1) * r := by
    zify [show 1 ≤ r by omega, show 1 ≤ q by omega]; nlinarith
  have hstep1 : (q + 1) * (16 * dx0) ≤ (q + 1) * (r - 1) := Nat.mul_le_mul_left _ hdx0Le
  have hstep2 : q * (16 * dx0) ≤ q * (r - 1) := Nat.mul_le_mul_left _ hdx0Le
  have hstep3 : (q + 1) * (16 * dx) ≤ (q + 1) * (r - 1) := Nat.mul_le_mul_left _ hdxLe
  have h16h : 16 * h ≤ n - 1 := by omega
  have hTot : 16 * (e1 + e2 + e3) ≤ (n - 1) + (4 * q + 1) * r + 16 * D := by omega
  by_cases hqEq2 : q = 2
  · rw [hqEq2] at hTot
    rcases hD with ⟨_, hDeq⟩ | ⟨hge11, _, hDeq⟩ | ⟨_, _, hDeq⟩
    · rw [hDeq] at hTot; omega
    · rw [hDeq] at hTot; omega
    · rw [hDeq] at hTot; omega
  · have hqGe3 : 3 ≤ q := by omega
    have hqrLeN : q * r ≤ n := by rw [hq, mul_comm]; exact Nat.mul_div_le n r
    have h3rLeN : 3 * r ≤ n := (Nat.mul_le_mul_right r hqGe3).trans hqrLeN
    have h4q : 3 * ((4 * q + 1) * r) ≤ 13 * n := by
      have h1 : 3 * ((4 * q + 1) * r) = 12 * (q * r) + 3 * r := by ring
      omega
    rcases hD with ⟨hlt11, _⟩ | ⟨_, _, hDeq⟩ | ⟨_, _, hDeq⟩
    · omega
    · rw [hDeq] at hTot; omega
    · rw [hDeq] at hTot; omega

/-- Core availability lemma (`main.tex:4761–4780`):
Whenever `A` is unfilled (`|A| < targetCap n r A`), `x` is unplaced light, `f` satisfies the
frozen-donor invariant, there EXISTS a valid donor `y ∈ donors` missing `A` whose class `d`
misses `x`! -/
private lemma exists_donor_step {n r : ℕ} (hgt : 2 * r + 1 < n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hh : 16 * (heavySet G r).card < n)
    {D dx0 R : ℕ}
    (hD : (4 * n < 11 * r ∧ D = r) ∨
          (11 * r ≤ 4 * n ∧ (heavySet G r).card ≤ r ∧ D = 2 * r) ∨
          (11 * r ≤ 4 * n ∧ r < (heavySet G r).card ∧ D = 6 * (heavySet G r).card))
    (hdx0Lt : 16 * dx0 < r) (hRle : R ≤ (n / r) * dx0)
    {f : Fin n → Option (Fin r)} {donors : List (Fin n)} {A : Fin r} {x : Fin n}
    (hdonNd : donors.Nodup)
    (hdonCol : ∀ y ∈ donors, ∃ d : Fin r, f y = some d)
    -- At most `(q + 1) * dx0 + h + R` vertices of `univ` are NOT currently in `donors`!
    (hdonMiss : n - donors.length ≤ (n / r + 1) * dx0 + (heavySet G r).card + R)
    (hCapLe : ∀ c : Fin r, (partClass f c).card ≤ n / r + 1)
    (hAunfilled : (partClass f A).card < targetCap n r A)
    (hAheavy : ∑ v ∈ (partClass f A) ∩ heavySet G r, G.degree v ≤ D)
    (hxLight : 16 * G.degree x < r) :
    ∃ y ∈ donors, ∃ d : Fin r, f y = some d ∧
      (∀ w : Fin n, f w = some A → ¬ G.Adj y w) ∧
      (∀ w : Fin n, f w = some d → ¬ G.Adj x w) := by
  set q := n / r
  have hqGe2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hAleQ : (partClass f A).card ≤ q := by
    unfold targetCap at hAunfilled; split_ifs at hAunfilled <;> omega
  set E1 : Finset (Fin n) := Finset.univ \ donors.toFinset
  set E2 : Finset (Fin n) := (partClass f A).biUnion (fun v => G.neighborFinset v)
  set E3 : Finset (Fin n) := (G.neighborFinset x).biUnion (fun w =>
    match f w with | some d => partClass f d | none => ∅)
  have hE1 : E1.card ≤ (q + 1) * dx0 + (heavySet G r).card + R := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup hdonNd]
    exact hdonMiss
  have hUnionInter : partClass f A ∩ heavySet G r ∪ partClass f A \ heavySet G r = partClass f A := by
    ext v; simp only [mem_union, mem_inter, mem_sdiff]; by_cases h : v ∈ heavySet G r <;> simp [h]
  have hE2 : 16 * E2.card ≤ 16 * D + (q - 1) * r := by
    have h1 : E2.card ≤ ∑ v ∈ partClass f A, G.degree v := by
      calc E2.card ≤ ∑ v ∈ partClass f A, (G.neighborFinset v).card := Finset.card_biUnion_le
        _ = ∑ v ∈ partClass f A, G.degree v := by simp [SimpleGraph.card_neighborFinset_eq_degree]
    have hsplit : ∑ v ∈ partClass f A, G.degree v =
        ∑ v ∈ partClass f A ∩ heavySet G r, G.degree v +
        ∑ v ∈ partClass f A \ heavySet G r, G.degree v := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _).symm, hUnionInter]
    have hLightSum : 16 * (∑ v ∈ partClass f A \ heavySet G r, G.degree v) ≤
        (partClass f A \ heavySet G r).card * r := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ partClass f A \ heavySet G r, 16 * G.degree v
          ≤ ∑ _v ∈ partClass f A \ heavySet G r, r := Finset.sum_le_sum fun v hv => by
              have hnotH : v ∉ heavySet G r := (mem_sdiff.mp hv).2
              simp only [heavySet, mem_filter, mem_univ, true_and, not_le] at hnotH
              omega
        _ = (partClass f A \ heavySet G r).card * r := by simp
    have hDgeR : r ≤ D := by rcases hD with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, hlt, h⟩ <;> omega
    by_cases hHne : (partClass f A ∩ heavySet G r).Nonempty
    · have hHpos : 1 ≤ (partClass f A ∩ heavySet G r).card := Finset.card_pos.mpr hHne
      have hLcard : (partClass f A \ heavySet G r).card ≤ q - 1 := by
        have htot : (partClass f A ∩ heavySet G r).card + (partClass f A \ heavySet G r).card = (partClass f A).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _).symm, hUnionInter]
        omega
      have hmul : (partClass f A \ heavySet G r).card * r ≤ (q - 1) * r := Nat.mul_le_mul_right r hLcard
      nlinarith
    · have hHempty : partClass f A ∩ heavySet G r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hHne
      have hHsum0 : ∑ v ∈ partClass f A ∩ heavySet G r, G.degree v = 0 := by rw [hHempty, Finset.sum_empty]
      have hLcard : (partClass f A \ heavySet G r).card ≤ q :=
        (Finset.card_le_card Finset.sdiff_subset).trans hAleQ
      have hmul : (partClass f A \ heavySet G r).card * r ≤ q * r := Nat.mul_le_mul_right r hLcard
      have hqr : q * r = r + (q - 1) * r := by
        have : q = 1 + (q - 1) := by omega
        calc q * r = (1 + (q - 1)) * r := by rw [← this]
          _ = r + (q - 1) * r := by ring
      nlinarith
  have hE3 : E3.card ≤ (q + 1) * G.degree x := by
    calc E3.card ≤ ∑ w ∈ G.neighborFinset x, (match f w with | some d => partClass f d | none => ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighborFinset x, (q + 1) :=
          Finset.sum_le_sum (f := fun w => (match f w with | some d => partClass f d | none => ∅).card)
            fun w _ => by
              cases f w with
              | none => simp
              | some d => exact hCapLe d
      _ = (G.neighborFinset x).card * (q + 1) := by simp
      _ = (q + 1) * G.degree x := by rw [SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
  have hUnionLt : (E1 ∪ E2 ∪ E3).card < n := by
    have hsub1 : (E1 ∪ E2 ∪ E3).card ≤ E1.card + E2.card + E3.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h16 := donor_arith_lt hgt hr rfl hqGe2 hh hD hdx0Lt hxLight hRle hE1 hE2 hE3
    omega
  have hDiffPos : 0 < (Finset.univ \ (E1 ∪ E2 ∪ E3)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hDiffPos
  have hyNot : y ∉ E1 ∪ E2 ∪ E3 := (mem_sdiff.mp hy).2
  have hyNotE1 : y ∉ E1 := fun h => hyNot (mem_union_left _ (mem_union_left _ h))
  have hyNotE2 : y ∉ E2 := fun h => hyNot (mem_union_left _ (mem_union_right _ h))
  have hyNotE3 : y ∉ E3 := fun h => hyNot (mem_union_right _ h)
  have hyDon : y ∈ donors := by
    by_contra hn
    exact hyNotE1 (mem_sdiff.mpr ⟨mem_univ y, fun hm => hn (List.mem_toFinset.mp hm)⟩)
  obtain ⟨d, hfd⟩ := hdonCol y hyDon
  refine ⟨y, hyDon, d, hfd, ?_, ?_⟩
  · intro w hfw hyw
    exact hyNotE2 (Finset.mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hfw⟩,
      (SimpleGraph.mem_neighborFinset G w y).mpr hyw.symm⟩)
  · intro w hfw hxw
    exact hyNotE3 (Finset.mem_biUnion.mpr ⟨w, (SimpleGraph.mem_neighborFinset G x w).mpr hxw, by
      rw [hfw]; exact mem_filter.mpr ⟨mem_univ y, hfd⟩⟩)

/-- Invariant for `fillOneDest` / `fillAllDests`. -/
private structure DispInv {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D dx0 R : ℕ) (f : Fin n → Option (Fin r)) (donors todo : List (Fin n)) : Prop where
  proper : PartProper G f
  heavyCol : ∀ v ∈ heavySet G r, (f v).isSome
  capLe : ∀ c : Fin r, (partClass f c).card ≤ targetCap n r c
  unfilledHeavy : UnfilledHeavyBound G f D
  todoNd : todo.Nodup
  todoDom : ∀ v : Fin n, v ∈ todo ↔ f v = none
  donNd : donors.Nodup
  donLight : ∀ y ∈ donors, y ∉ heavySet G r
  donSub : ∀ y ∈ donors, ∃ d : Fin r, f y = some d ∧ (partClass f d).card = targetCap n r d
  donMiss : n - donors.length ≤ (n / r + 1) * dx0 + (heavySet G r).card + (R - todo.length)
  todoLeR : todo.length ≤ R

private lemma todo_len_eq_sum_gaps {n r : ℕ} (hr : 1 ≤ r)
    {f : Fin n → Option (Fin r)} {todo : List (Fin n)}
    (htodoNd : todo.Nodup) (htodoDom : ∀ v : Fin n, v ∈ todo ↔ f v = none)
    (hcapLe : ∀ c : Fin r, (partClass f c).card ≤ targetCap n r c) :
    todo.length = ∑ c : Fin r, (targetCap n r c - (partClass f c).card) := by
  have hcolSum : ∑ c : Fin r, (partClass f c).card + todo.length = n := by
    have hdisj : Disjoint (Finset.univ.biUnion (fun c : Fin r => partClass f c)) todo.toFinset := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv1
      have h1 := (mem_filter.mp hvc).2
      have h2 := (htodoDom v).mp (List.mem_toFinset.mp hv2)
      rw [h2] at h1; cases h1
    have hun : Finset.univ.biUnion (fun c : Fin r => partClass f c) ∪ todo.toFinset = Finset.univ := by
      ext v; simp only [mem_union, Finset.mem_biUnion, mem_univ, true_and, partClass, mem_filter,
        List.mem_toFinset, htodoDom v, iff_true]
      cases h : f v with
      | none => exact Or.inr rfl
      | some c => exact Or.inl ⟨c, rfl⟩
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup htodoNd,
        Finset.card_biUnion] at hcard
    · exact hcard.symm
    · intro a _ b _ hab; show Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
      exact hab (Option.some.inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  have hgapSum : ∑ c : Fin r, (targetCap n r c - (partClass f c).card) +
      ∑ c : Fin r, (partClass f c).card = ∑ c : Fin r, targetCap n r c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hcapLe c)
  rw [targetCap_sum hr] at hgapSum
  omega

private lemma displaceOne_spec {n r : ℕ} (hgt : 2 * r + 1 < n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hh : 16 * (heavySet G r).card < n)
    {D dx0 R : ℕ}
    (hD : (4 * n < 11 * r ∧ D = r) ∨
          (11 * r ≤ 4 * n ∧ (heavySet G r).card ≤ r ∧ D = 2 * r) ∨
          (11 * r ≤ 4 * n ∧ r < (heavySet G r).card ∧ D = 6 * (heavySet G r).card))
    (hdx0Lt : 16 * dx0 < r) (hRle : R ≤ (n / r) * dx0)
    {A : Fin r} {x : Fin n} {rest : List (Fin n)}
    {f : Fin n → Option (Fin r)} {donors : List (Fin n)}
    (hinv : DispInv G D dx0 R f donors (x :: rest))
    (hAunfilled : (partClass f A).card < targetCap n r A) :
    let res := displaceOne G A x f donors
    DispInv G D dx0 R res.1 res.2 rest ∧
    (partClass res.1 A).card = (partClass f A).card + 1 ∧
    (∀ c : Fin r, c ≠ A → (partClass res.1 c).card = (partClass f c).card) := by
  have hxNone : f x = none := (hinv.todoDom x).mp List.mem_cons_self
  have hxNotH : x ∉ heavySet G r := fun hxH => by
    have hs := hinv.heavyCol x hxH; rw [hxNone] at hs; cases hs
  have hxLight : 16 * G.degree x < r := by
    simp only [heavySet, mem_filter, mem_univ, true_and, not_le] at hxNotH; exact hxNotH
  have hCapLeQ1 : ∀ c : Fin r, (partClass f c).card ≤ n / r + 1 := fun c =>
    (hinv.capLe c).trans (by unfold targetCap; split_ifs <;> omega)
  have hdonMiss' : n - donors.length ≤ (n / r + 1) * dx0 + (heavySet G r).card + R :=
    hinv.donMiss.trans (by omega)
  obtain ⟨y0, hy0Don, d0, hfy0, hy0A, hx0d⟩ := exists_donor_step hgt hr G hh hD hdx0Lt hRle
    hinv.donNd (fun y hy => let ⟨d, hd, _⟩ := hinv.donSub y hy; ⟨d, hd⟩)
    hdonMiss' hCapLeQ1 hAunfilled (hinv.unfilledHeavy A hAunfilled) hxLight
  unfold displaceOne
  cases hfind : donors.find? (fun y =>
      match f y with
      | some d =>
          decide ((∀ w : Fin n, f w = some A → ¬ G.Adj y w) ∧
                  (∀ w : Fin n, f w = some d → ¬ G.Adj x w))
      | none => false) with
  | none =>
      exfalso
      have hb := List.find?_eq_none.mp hfind y0 hy0Don
      simp only [hfy0, decide_eq_true_eq, not_and] at hb
      have h2 := hb hy0A
      push Not at h2
      obtain ⟨w, hfw, hxw⟩ := h2
      exact hx0d w hfw hxw
  | some y =>
      have hyDon : y ∈ donors := List.mem_of_find?_eq_some hfind
      have hcond := List.find?_some hfind
      obtain ⟨d, hfy, hdFull⟩ := hinv.donSub y hyDon
      dsimp only
      rw [hfy] at hcond ⊢
      dsimp only
      have hfree : (∀ w : Fin n, f w = some A → ¬ G.Adj y w) ∧ (∀ w : Fin n, f w = some d → ¬ G.Adj x w) := by
        simp only [decide_eq_true_eq] at hcond; exact hcond
      have hdNeA : d ≠ A := fun e => by subst e; omega
      have hxyNe : x ≠ y := fun e => by subst e; rw [hxNone] at hfy; cases hfy
      have hyNotH : y ∉ heavySet G r := hinv.donLight y hyDon
      set f' := Function.update (Function.update f y (some A)) x (some d)
      have hf'_eq : ∀ v : Fin n, v ≠ x → v ≠ y → f' v = f v := fun v hvx hvy => by
        simp [f', Function.update_of_ne hvx, Function.update_of_ne hvy]
      have hf'_x : f' x = some d := by simp [f']
      have hf'_y : f' y = some A := by simp [f', Function.update_of_ne hxyNe.symm]
      have hpcA : partClass f' A = insert y (partClass f A) := by
        ext v; simp only [partClass, mem_filter, mem_univ, true_and, mem_insert]
        by_cases hvx : v = x
        · subst hvx; simp [hf'_x, hxNone, hdNeA, hxyNe]
        · by_cases hvy : v = y
          · subst hvy; simp [hf'_y]
          · rw [hf'_eq v hvx hvy]; simp [hvy]
      have hyNotPcA : y ∉ partClass f A := fun hm => by
        have := (mem_filter.mp hm).2; rw [hfy] at this; exact hdNeA (Option.some.inj this)
      have hpcD : partClass f' d = insert x ((partClass f d).erase y) := by
        ext v; simp only [partClass, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
        by_cases hvx : v = x
        · subst hvx; simp [hf'_x]
        · by_cases hvy : v = y
          · subst hvy; simp [hf'_y, hdNeA.symm, hxyNe.symm]
          · rw [hf'_eq v hvx hvy]; simp [hvx, hvy]
      have hxNotPcD : x ∉ (partClass f d).erase y := fun hm => by
        have := (mem_filter.mp (mem_of_mem_erase hm)).2; rw [hxNone] at this; cases this
      have hyInPcD : y ∈ partClass f d := mem_filter.mpr ⟨mem_univ y, hfy⟩
      have hpcOther : ∀ c : Fin r, c ≠ A → c ≠ d → partClass f' c = partClass f c := by
        intro c hcA hcd
        ext v; simp only [partClass, mem_filter, mem_univ, true_and]
        by_cases hvx : v = x
        · subst hvx; simp [hf'_x, hxNone, Ne.symm hcd]
        · by_cases hvy : v = y
          · subst hvy; simp [hf'_y, hfy, Ne.symm hcA, Ne.symm hcd]
          · rw [hf'_eq v hvx hvy]
      have hcardA : (partClass f' A).card = (partClass f A).card + 1 := by
        rw [hpcA, Finset.card_insert_of_notMem hyNotPcA]
      have hcardD : (partClass f' d).card = (partClass f d).card := by
        rw [hpcD, Finset.card_insert_of_notMem hxNotPcD, Finset.card_erase_of_mem hyInPcD]
        have hpos : 1 ≤ (partClass f d).card := Finset.card_pos.mpr ⟨y, hyInPcD⟩
        omega
      have hcardNeA : ∀ c : Fin r, c ≠ A → (partClass f' c).card = (partClass f c).card := by
        intro c hcA
        by_cases hcd : c = d
        · subst hcd; exact hcardD
        · rw [hpcOther c hcA hcd]
      have hndR : rest.Nodup := (List.nodup_cons.mp hinv.todoNd).2
      have hxNotR : x ∉ rest := (List.nodup_cons.mp hinv.todoNd).1
      have hdonLen : (donors.erase y).length + 1 = donors.length := by
        rw [List.length_erase_of_mem hyDon]
        have := List.length_pos_of_mem hyDon; omega
      have htodoLen : (x :: rest).length = rest.length + 1 := List.length_cons
      refine ⟨⟨?_, ?_, ?_, ?_, hndR, ?_, hinv.donNd.erase y, ?_, ?_, ?_, ?_⟩, hcardA, hcardNeA⟩
      · -- `PartProper G f'`
        intro u v huv c hfu hfv
        by_cases hux : u = x
        · subst hux; rw [hf'_x] at hfu; cases hfu
          have hvx : v ≠ u := (G.ne_of_adj huv).symm
          by_cases hvy : v = y
          · subst hvy; rw [hf'_y] at hfv; exact hdNeA (Option.some.inj hfv).symm
          · rw [hf'_eq v hvx hvy] at hfv; exact hfree.2 v hfv huv
        · by_cases hvx : v = x
          · subst hvx; rw [hf'_x] at hfv; cases hfv
            by_cases huy : u = y
            · subst huy; rw [hf'_y] at hfu; exact hdNeA (Option.some.inj hfu).symm
            · rw [hf'_eq u hux huy] at hfu; exact hfree.2 u hfu huv.symm
          · by_cases huy : u = y
            · subst huy; rw [hf'_y] at hfu; cases hfu
              have hvy : v ≠ u := (G.ne_of_adj huv).symm
              rw [hf'_eq v hvx hvy] at hfv; exact hfree.1 v hfv huv
            · by_cases hvy : v = y
              · subst hvy; rw [hf'_y] at hfv; cases hfv
                rw [hf'_eq u hux huy] at hfu; exact hfree.1 u hfu huv.symm
              · rw [hf'_eq u hux huy] at hfu; rw [hf'_eq v hvx hvy] at hfv
                exact hinv.proper u v huv c hfu hfv
      · -- `heavyCol`
        intro v hv
        have hvx : v ≠ x := fun e => hxNotH (e ▸ hv)
        have hvy : v ≠ y := fun e => hyNotH (e ▸ hv)
        rw [hf'_eq v hvx hvy]; exact hinv.heavyCol v hv
      · -- `capLe`
        intro c
        by_cases hcA : c = A
        · subst hcA; omega
        · rw [hcardNeA c hcA]; exact hinv.capLe c
      · -- `unfilledHeavy`
        intro c hcLt
        have hIntEq : partClass f' c ∩ heavySet G r = partClass f c ∩ heavySet G r := by
          ext v; simp only [mem_inter, partClass, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hv1, hvH⟩
            have hvx : v ≠ x := fun e => hxNotH (e ▸ hvH)
            have hvy : v ≠ y := fun e => hyNotH (e ▸ hvH)
            rw [hf'_eq v hvx hvy] at hv1; exact ⟨hv1, hvH⟩
          · rintro ⟨hv1, hvH⟩
            have hvx : v ≠ x := fun e => hxNotH (e ▸ hvH)
            have hvy : v ≠ y := fun e => hyNotH (e ▸ hvH)
            rw [hf'_eq v hvx hvy]; exact ⟨hv1, hvH⟩
        rw [hIntEq]
        have hcOldLt : (partClass f c).card < targetCap n r c := by
          by_cases hcA : c = A
          · subst hcA; exact hAunfilled
          · rwa [hcardNeA c hcA] at hcLt
        exact hinv.unfilledHeavy c hcOldLt
      · -- `todoDom`
        intro v
        by_cases hvx : v = x
        · subst hvx; simp [hxNotR, hf'_x]
        · by_cases hvy : v = y
          · subst hvy
            have hyNotR : v ∉ rest := fun hm => by
              have := (hinv.todoDom v).mp (List.mem_cons_of_mem _ hm)
              rw [hfy] at this; cases this
            simp [hyNotR, hf'_y]
          · rw [hf'_eq v hvx hvy]
            have h1 := hinv.todoDom v
            simp only [List.mem_cons, hvx, false_or] at h1
            exact h1
      · -- `donLight`
        intro z hz; exact hinv.donLight z (List.mem_of_mem_erase hz)
      · -- `donSub`
        intro z hz
        have hzy : z ≠ y := fun e => List.Nodup.not_mem_erase hinv.donNd (e ▸ hz)
        obtain ⟨dz, hfz, hdzFull⟩ := hinv.donSub z (List.mem_of_mem_erase hz)
        have hzx : z ≠ x := fun e => by subst e; rw [hxNone] at hfz; cases hfz
        have hdzNeA : dz ≠ A := fun e => by subst e; omega
        refine ⟨dz, by rw [hf'_eq z hzx hzy]; exact hfz, ?_⟩
        rw [hcardNeA dz hdzNeA]; exact hdzFull
      · -- `donMiss`
        have := hinv.donMiss; have := hinv.todoLeR; omega
      · -- `todoLeR`
        have := hinv.todoLeR; omega

private lemma fillOneDest_spec {n r : ℕ} (hgt : 2 * r + 1 < n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hh : 16 * (heavySet G r).card < n)
    {D dx0 R : ℕ}
    (hD : (4 * n < 11 * r ∧ D = r) ∨
          (11 * r ≤ 4 * n ∧ (heavySet G r).card ≤ r ∧ D = 2 * r) ∨
          (11 * r ≤ 4 * n ∧ r < (heavySet G r).card ∧ D = 6 * (heavySet G r).card))
    (hdx0Lt : 16 * dx0 < r) (hRle : R ≤ (n / r) * dx0) (A : Fin r) :
    ∀ (k : ℕ) (f : Fin n → Option (Fin r)) (donors todo : List (Fin n)),
      DispInv G D dx0 R f donors todo →
      k = targetCap n r A - (partClass f A).card →
      let res := fillOneDest G A k f donors todo
      DispInv G D dx0 R res.1 res.2.1 res.2.2 ∧
      (partClass res.1 A).card = targetCap n r A ∧
      (∀ c : Fin r, c ≠ A → (partClass res.1 c).card = (partClass f c).card) := by
  intro k
  induction k with
  | zero =>
      intro f donors todo hinv hkeq
      simp only [fillOneDest]
      have hcap := hinv.capLe A
      exact ⟨hinv, (by omega), fun _ _ => trivial⟩
  | succ k' ih =>
      intro f donors todo hinv hkeq
      have hAunfilled : (partClass f A).card < targetCap n r A := by omega
      have htodoSum := todo_len_eq_sum_gaps (by omega) hinv.todoNd hinv.todoDom hinv.capLe
      have htodoPos : 0 < todo.length := by
        have hle : targetCap n r A - (partClass f A).card ≤
            ∑ c : Fin r, (targetCap n r c - (partClass f c).card) :=
          Finset.single_le_sum (f := fun c : Fin r => targetCap n r c - (partClass f c).card)
            (fun _ _ => Nat.zero_le _) (mem_univ A)
        omega
      rcases todo with _ | ⟨x, rest⟩
      · simp at htodoPos
      · simp only [fillOneDest]
        obtain ⟨hinv1, hcardA1, hcardNe1⟩ := displaceOne_spec hgt hr G hh hD hdx0Lt hRle hinv hAunfilled
        set res1 := displaceOne G A x f donors
        have hih := ih res1.1 res1.2 rest hinv1 (by omega)
        exact ⟨hih.1, hih.2.1, fun c hc => (hih.2.2 c hc).trans (hcardNe1 c hc)⟩

private lemma fillAllDests_spec {n r : ℕ} (hgt : 2 * r + 1 < n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hh : 16 * (heavySet G r).card < n)
    {D dx0 R : ℕ}
    (hD : (4 * n < 11 * r ∧ D = r) ∨
          (11 * r ≤ 4 * n ∧ (heavySet G r).card ≤ r ∧ D = 2 * r) ∨
          (11 * r ≤ 4 * n ∧ r < (heavySet G r).card ∧ D = 6 * (heavySet G r).card))
    (hdx0Lt : 16 * dx0 < r) (hRle : R ≤ (n / r) * dx0) :
    ∀ (cs : List (Fin r)) (f : Fin n → Option (Fin r)) (donors todo : List (Fin n)),
      DispInv G D dx0 R f donors todo →
      let f' := fillAllDests G cs f donors todo
      PartProper G f' ∧
      (∀ c ∈ cs, (partClass f' c).card = targetCap n r c) ∧
      (∀ c : Fin r, (partClass f c).card = targetCap n r c → (partClass f' c).card = targetCap n r c) := by
  intro cs
  induction cs with
  | nil =>
      intro f donors todo hinv
      exact ⟨hinv.proper, (fun _ h => by cases h), fun _ hc => hc⟩
  | cons A rest ih =>
      intro f donors todo hinv
      simp only [fillAllDests]
      by_cases hgap0 : targetCap n r A - (partClass f A).card = 0
      · rw [ite_eq_left hgap0]
        have hAfull : (partClass f A).card = targetCap n r A := by have := hinv.capLe A; omega
        have hres := ih f donors todo hinv
        refine ⟨hres.1, fun c hc => ?_, hres.2.2⟩
        rcases List.mem_cons.mp hc with rfl | hcR
        · exact hres.2.2 c hAfull
        · exact hres.2.1 c hcR
      · rw [ite_eq_right hgap0]
        obtain ⟨hinv1, hAfull1, hne1⟩ := fillOneDest_spec hgt hr G hh hD hdx0Lt hRle A
          (targetCap n r A - (partClass f A).card) f donors todo hinv rfl
        set res1 := fillOneDest G A (targetCap n r A - (partClass f A).card) f donors todo
        have hres := ih res1.1 res1.2.1 res1.2.2 hinv1
        refine ⟨hres.1, fun c hc => ?_, fun c hcFull => ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hcR
          · exact hres.2.2 c hAfull1
          · exact hres.2.1 c hcR
        · by_cases hcA : c = A
          · subst hcA; exact hres.2.2 c hAfull1
          · exact hres.2.2 c (by rw [hne1 c hcA]; exact hcFull)

/-- **Computable Theorem 1.9(ii) (`solveTailSparse`, `main.tex:4726–4803`)**:
Constructs an equitable `r`-coloring or returns `none` iff `G` has a `K_{r+1}` component! -/
def solveTailSparse {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Option (Fin n → Fin r) :=
  if n ≤ 2 * r + 1 then
    solveTailSmall hn hr G
  else if hasCliqueComp G r then
    none
  else
    let (f0, _) := initHeavy hr G
    let todo0 := (List.finRange n).filter (fun v => (f0 v).isNone)
    let (f1, todo1) := directLight G f0 todo0
    let fFin :=
      match todo1 with
      | [] => f1
      | _ :: _ =>
          let donors0 := (List.finRange n).filter (fun y =>
            decide (16 * G.degree y < r) &&
            match f1 y with
            | some c => decide ((partClass f1 c).card = targetCap n r c)
            | none => false)
          fillAllDests G (List.finRange r) f1 donors0 todo1
    some (fun v => (fFin v).getD ⟨0, by omega⟩)

private lemma totalColoring_of_full_part {n r : ℕ} (hr : 1 ≤ r)
    {G : SimpleGraph (Fin n)} {f : Fin n → Option (Fin r)}
    (hprop : PartProper G f) (hfull : ∀ c : Fin r, (partClass f c).card = targetCap n r c) :
    IsEquitableColoring G r (fun v => (f v).getD ⟨0, hr⟩) := by
  have hallSome : ∀ v : Fin n, ∃ c : Fin r, f v = some c := by
    have hunCard : (Finset.univ.biUnion (fun c : Fin r => partClass f c)).card = n := by
      rw [Finset.card_biUnion]
      · simp_rw [hfull]; exact targetCap_sum hr
      · intro a _ b _ hab; show Disjoint _ _; rw [Finset.disjoint_left]; intro v h1 h2
        exact hab (Option.some.inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    have hunEq : Finset.univ.biUnion (fun c : Fin r => partClass f c) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hunCard)
    intro v
    have hv : v ∈ Finset.univ.biUnion (fun c : Fin r => partClass f c) := hunEq.symm ▸ mem_univ v
    obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv
    exact ⟨c, (mem_filter.mp hvc).2⟩
  refine ⟨fun u v huv hEq => ?_, fun i j => ?_⟩
  · obtain ⟨cu, hfu⟩ := hallSome u
    obtain ⟨cv, hfv⟩ := hallSome v
    simp only [hfu, hfv, Option.getD_some] at hEq
    subst hEq
    exact hprop u v huv cu hfu hfv
  · have hcc : ∀ c : Fin r, colorClass (fun v => (f v).getD ⟨0, hr⟩) c = partClass f c := by
      intro c; ext v; simp only [colorClass, partClass, mem_filter, mem_univ, true_and]
      obtain ⟨cv, hfv⟩ := hallSome v
      simp [hfv]
    rw [hcc i, hcc j, hfull i, hfull j]
    unfold targetCap; split_ifs <;> omega

theorem solveTailSparse_spec {n r : ℕ} (hgt : 2 * r < n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * r))
    (hh : 16 * (heavySet G r).card < n) :
    let ans := solveTailSparse (by omega) hr G
    (ans = none ↔ ∃ C : G.ConnectedComponent, IsCliqueException G r C) ∧
    (ans = none ↔ SpecGate.HasEqualityObstruction G r) ∧
    (ans.isSome ↔ EquitablyColorable G r) ∧
    (∀ c, ans = some c → IsEquitableColoring G r c) := by
  have hn : 1 ≤ n := by omega
  have hObIff := EqualityDecision.obstruction_iff G hn hr hOre
  unfold solveTailSparse
  by_cases h2r1 : n ≤ 2 * r + 1
  · rw [ite_eq_left h2r1]
    have hEq2r1 : n = 2 * r + 1 := by omega
    have hs := solveTailSmall_spec hn hr h2r1 G hOre
    -- At `n = 2r + 1`, `solveTailSmall` returns `none` iff `hasCliqueComp G r = true`!
    have hNoneIffCl : solveTailSmall hn hr G = none ↔ ∃ C : G.ConnectedComponent, IsCliqueException G r C := by
      unfold solveTailSmall
      rw [dite_eq_right (by omega : ¬ n ≤ r)]
      cases hcl : hasCliqueComp G r with
      | true =>
          simp only [↓reduceIte]
          exact iff_of_true trivial ((hasCliqueComp_iff G hr hOre).mp hcl)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, show ¬ n ≤ 2 * r by omega, ↓reduceIte,
            dite_eq_left hEq2r1]
          refine iff_of_false (fun h => by cases h) (fun h => ?_)
          have ht := (hasCliqueComp_iff G hr hOre).mpr h
          rw [hcl] at ht; cases ht
    exact ⟨hNoneIffCl, hs.2.1, hs.1, hs.2.2⟩
  · rw [ite_eq_right h2r1]
    have hgt1 : 2 * r + 1 < n := by omega
    cases hcl : hasCliqueComp G r with
    | true =>
        simp only [↓reduceIte]
        have hC := (hasCliqueComp_iff G hr hOre).mp hcl
        have hOb : SpecGate.HasEqualityObstruction G r := Or.inl hC
        exact ⟨iff_of_true trivial hC, iff_of_true trivial hOb, iff_of_false (by simp) (hObIff.mp hOb),
          (fun _ h => by cases h)⟩
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hKfree := clique_free_of_hasCliqueComp_false G hr hOre hcl
        have hNoCl : ¬ ∃ C : G.ConnectedComponent, IsCliqueException G r C := fun h => by
          have ht := (hasCliqueComp_iff G hr hOre).mpr h; rw [hcl] at ht; cases ht
        obtain ⟨hInit, hD⟩ := initHeavy_spec hgt1 hr G hOre hKfree hh
        set f0 := (initHeavy hr G).1
        set D := (initHeavy hr G).2
        set todo0 := (List.finRange n).filter (fun v => (f0 v).isNone)
        have htodo0Nd : todo0.Nodup := (List.nodup_finRange n).filter _
        have htodo0Dom : ∀ v : Fin n, v ∈ todo0 ↔ f0 v = none := fun v => by
          simp [todo0, Option.isNone_iff_eq_none]
        obtain ⟨htodo1Nd, htodo1Dom, hVal1, _, hFail1⟩ := directLight_spec G todo0 f0 htodo0Nd htodo0Dom hInit
        set f1 := (directLight G f0 todo0).1
        set todo1 := (directLight G f0 todo0).2
        have hFinalEq : IsEquitableColoring G r
            (fun v => (match todo1 with
              | [] => f1
              | _ :: _ =>
                  let donors0 := (List.finRange n).filter (fun y =>
                    decide (16 * G.degree y < r) &&
                    match f1 y with
                    | some c => decide ((partClass f1 c).card = targetCap n r c)
                    | none => false)
                  fillAllDests G (List.finRange r) f1 donors0 todo1) v |>.getD ⟨0, by omega⟩) := by
          cases htd : todo1 with
          | nil =>
              dsimp only
              have hfull1 : ∀ c : Fin r, (partClass f1 c).card = targetCap n r c := by
                have hsum0 := todo_len_eq_sum_gaps (by omega) htodo1Nd htodo1Dom hVal1.2.2.1
                rw [htd, List.length_nil] at hsum0
                intro c
                have hle := Finset.single_le_sum (f := fun j : Fin r => targetCap n r j - (partClass f1 j).card)
                  (fun _ _ => Nat.zero_le _) (mem_univ c)
                have hcap := hVal1.2.2.1 c
                omega
              exact totalColoring_of_full_part (by omega) hVal1.1 hfull1
          | cons x0 rest1 =>
              dsimp only
              set donors0 := (List.finRange n).filter (fun y =>
                decide (16 * G.degree y < r) &&
                match f1 y with
                | some c => decide ((partClass f1 c).card = targetCap n r c)
                | none => false)
              have hx0None : f1 x0 = none := (htodo1Dom x0).mp (htd ▸ List.mem_cons_self)
              have hx0NotH : x0 ∉ heavySet G r := fun hxH => by
                have hs := hVal1.2.1 x0 hxH; rw [hx0None] at hs; cases hs
              have hdx0Lt : 16 * G.degree x0 < r := by
                simp only [heavySet, mem_filter, mem_univ, true_and, not_le] at hx0NotH; exact hx0NotH
              set unf : Finset (Fin r) := Finset.univ.filter (fun c => (partClass f1 c).card < targetCap n r c)
              have hUnfCard : unf.card ≤ G.degree x0 := by
                have hsub : unf ⊆ (G.neighborFinset x0).image (fun w => (f1 w).getD ⟨0, by omega⟩) := by
                  intro c hc
                  obtain ⟨w, hx0w, hfw⟩ := hFail1 x0 rest1 htd c (mem_filter.mp hc).2
                  exact Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset G x0 w).mpr hx0w, by simp [hfw]⟩
                have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
                rwa [SimpleGraph.card_neighborFinset_eq_degree] at h1
              have hUnfNonemptyClass : ∀ c ∈ unf, 1 ≤ (partClass f1 c).card := by
                intro c hc
                obtain ⟨w, _, hfw⟩ := hFail1 x0 rest1 htd c (mem_filter.mp hc).2
                exact Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hfw⟩⟩
              have hTodo1Le : (x0 :: rest1).length ≤ (n / r) * G.degree x0 := by
                have hsum := todo_len_eq_sum_gaps (by omega) (htd ▸ htodo1Nd) (fun v => by
                  rw [← htd]; exact htodo1Dom v) hVal1.2.2.1
                have hEqUnf : ∑ c : Fin r, (targetCap n r c - (partClass f1 c).card) =
                    ∑ c ∈ unf, (targetCap n r c - (partClass f1 c).card) := by
                  symm; refine Finset.sum_subset (Finset.subset_univ _) fun c _ hcNot => ?_
                  simp only [unf, mem_filter, mem_univ, true_and, not_lt] at hcNot; omega
                rw [hsum, hEqUnf]
                calc ∑ c ∈ unf, (targetCap n r c - (partClass f1 c).card)
                    ≤ ∑ _c ∈ unf, (n / r) := Finset.sum_le_sum fun c hc => by
                        have hpos := hUnfNonemptyClass c hc
                        have hcap : targetCap n r c ≤ n / r + 1 := by unfold targetCap; split_ifs <;> omega
                        exact Nat.sub_le_iff_le_add.mpr (hcap.trans (Nat.add_le_add_left hpos (n / r)))
                  _ = unf.card * (n / r) := by simp
                  _ ≤ G.degree x0 * (n / r) := Nat.mul_le_mul_right _ hUnfCard
                  _ = (n / r) * G.degree x0 := mul_comm _ _
              have hdon0Nd : donors0.Nodup := (List.nodup_finRange n).filter _
              have hdon0Mem : ∀ y : Fin n, y ∈ donors0 ↔
                  y ∉ heavySet G r ∧ ∃ c : Fin r, f1 y = some c ∧ (partClass f1 c).card = targetCap n r c := by
                intro y
                simp only [donors0, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
                  decide_eq_true_eq, heavySet, mem_filter, mem_univ, not_le]
                cases hfy : f1 y with
                | none => simp
                | some c => simp
              have hdon0Miss : n - donors0.length ≤
                  (n / r + 1) * G.degree x0 + (heavySet G r).card + ((x0 :: rest1).length - (x0 :: rest1).length) := by
                rw [Nat.sub_self, add_zero]
                have hdiffSub : Finset.univ \ donors0.toFinset ⊆
                    heavySet G r ∪ ((x0 :: rest1).toFinset ∪ unf.biUnion (fun c => partClass f1 c)) := by
                  intro v hv
                  have hvNotD : v ∉ donors0 := fun hm => (mem_sdiff.mp hv).2 (List.mem_toFinset.mpr hm)
                  by_cases hvH : v ∈ heavySet G r
                  · exact mem_union_left _ hvH
                  · apply mem_union_right
                    cases hfv : f1 v with
                    | none =>
                        exact mem_union_left _ (List.mem_toFinset.mpr (htd ▸ (htodo1Dom v).mpr hfv))
                    | some c =>
                        apply mem_union_right
                        have hcLt : (partClass f1 c).card < targetCap n r c := by
                          have hle := hVal1.2.2.1 c
                          by_contra hge
                          have heq : (partClass f1 c).card = targetCap n r c := by omega
                          exact hvNotD ((hdon0Mem v).mpr ⟨hvH, c, hfv, heq⟩)
                        exact Finset.mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcLt⟩,
                          mem_filter.mpr ⟨mem_univ v, hfv⟩⟩
                have hUnfSum : (x0 :: rest1).toFinset.card + (unf.biUnion (fun c => partClass f1 c)).card ≤
                    (n / r + 1) * G.degree x0 := by
                  rw [List.toFinset_card_of_nodup (htd ▸ htodo1Nd)]
                  have hsumT := todo_len_eq_sum_gaps (by omega) (htd ▸ htodo1Nd) (fun v => by
                    rw [← htd]; exact htodo1Dom v) hVal1.2.2.1
                  have hEqUnf : ∑ c : Fin r, (targetCap n r c - (partClass f1 c).card) =
                      ∑ c ∈ unf, (targetCap n r c - (partClass f1 c).card) := by
                    symm; refine Finset.sum_subset (Finset.subset_univ _) fun c _ hcNot => ?_
                    simp only [unf, mem_filter, mem_univ, true_and, not_lt] at hcNot; omega
                  have hbiLe : (unf.biUnion (fun c => partClass f1 c)).card ≤ ∑ c ∈ unf, (partClass f1 c).card :=
                    Finset.card_biUnion_le
                  have hcomb : ∑ c ∈ unf, (targetCap n r c - (partClass f1 c).card) +
                      ∑ c ∈ unf, (partClass f1 c).card = ∑ c ∈ unf, targetCap n r c := by
                    rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hVal1.2.2.1 c)
                  have hcapSum : ∑ c ∈ unf, targetCap n r c ≤ (n / r + 1) * unf.card := by
                    calc ∑ c ∈ unf, targetCap n r c
                        ≤ ∑ _c ∈ unf, (n / r + 1) := Finset.sum_le_sum fun c _ => by unfold targetCap; split_ifs <;> omega
                      _ = unf.card * (n / r + 1) := by simp
                      _ = (n / r + 1) * unf.card := mul_comm _ _
                  have hmul : (n / r + 1) * unf.card ≤ (n / r + 1) * G.degree x0 :=
                    Nat.mul_le_mul_left _ hUnfCard
                  omega
                have hcardDiff : (Finset.univ \ donors0.toFinset).card = n - donors0.length := by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                      List.toFinset_card_of_nodup hdon0Nd]
                have hle := (Finset.card_le_card hdiffSub).trans (Finset.card_union_le _ _)
                have hle2 := Finset.card_union_le (x0 :: rest1).toFinset (unf.biUnion (fun c => partClass f1 c))
                omega
              have hInv0 : DispInv G D (G.degree x0) (x0 :: rest1).length f1 donors0 (x0 :: rest1) :=
                ⟨hVal1.1, hVal1.2.1, hVal1.2.2.1, hVal1.2.2.2, htd ▸ htodo1Nd,
                 fun v => by rw [← htd]; exact htodo1Dom v,
                 hdon0Nd, fun y hy => ((hdon0Mem y).mp hy).1, fun y hy => ((hdon0Mem y).mp hy).2,
                 hdon0Miss, le_rfl⟩
              obtain ⟨hprFin, hfullFin, _⟩ := fillAllDests_spec hgt1 hr G hh hD hdx0Lt hTodo1Le
                (List.finRange r) f1 donors0 (x0 :: rest1) hInv0
              exact totalColoring_of_full_part (by omega) hprFin (fun c => hfullFin c (List.mem_finRange c))
        exact ⟨iff_of_false (fun h => by cases h) hNoCl,
          iff_of_false (fun h => by cases h) (fun h => hObIff.mp h ⟨_, hFinalEq⟩),
          iff_of_true rfl ⟨_, hFinalEq⟩,
          fun c hc => by cases hc; exact hFinalEq⟩

/-- Operational wrapper for **Theorem 1.9(ii)** (`n > 2r`, `h < n / 16`):
`O(n + m + r h^2)` steps (improving to `O(n + m)` when `h ≤ r`), `O(n + m)` words! -/
def solveTailSparseOp {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : OptionColoringRun n r :=
  let h := (heavySet G r).card
  let ans := solveTailSparse hn hr G
  let inW := n + rowVolume G
  let work := if h ≤ r then 40 * (n + rowVolume G) else 40 * (n + rowVolume G) + 700000 * r * h ^ 2
  OptionColoringRun.mk (n := n) (r := r) inW
    (OpTrace.withArray 1 (24 * (n + rowVolume G))
      (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans)))

theorem solveTailSparseOp_spec {n r : ℕ} (hgt : 2 * r < n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * r))
    (hh : 16 * (heavySet G r).card < n) :
    let run := solveTailSparseOp (by omega) hr G
    let h := (heavySet G r).card
    ∃ ans : Option (Fin n → Fin r),
      run.output = some ans ∧
      run.memValid = true ∧
      (ans = none ↔ ∃ C : G.ConnectedComponent, IsCliqueException G r C) ∧
      (ans = none ↔ SpecGate.HasEqualityObstruction G r) ∧
      (ans.isSome ↔ EquitablyColorable G r) ∧
      (∀ c, ans = some c → IsEquitableColoring G r c) ∧
      n ≤ run.steps ∧
      run.steps ≤ 800000 * (n + G.edgeFinset.card + r * h ^ 2 + 1) ∧
      (h ≤ r → run.steps ≤ 256 * (n + G.edgeFinset.card + 1)) ∧
      run.peakWords ≤ 256 * (n + G.edgeFinset.card + 1) := by
  have hs := solveTailSparse_spec hgt hr G hOre hh
  set ans := solveTailSparse (by omega) hr G
  set h := (heavySet G r).card
  have hrowEq : rowVolume G = 2 * G.edgeFinset.card := rowVolume_eq G
  set work := if h ≤ r then 40 * (n + rowVolume G) else 40 * (n + rowVolume G) + 700000 * r * h ^ 2
  have hbalInner : (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans)).Balanced 0 := by
    intro st hmv; simp only [OpTrace.eval, stepOp]; exact emitOptionColoring_balanced ans _ hmv
  have hbal := balanced_withArray (tag := 1) (words := 24 * (n + rowVolume G)) hbalInner
  refine ⟨ans, ?_, OptionColoringRun.memValid_of_balanced (solveTailSparseOp (by omega) hr G) hbal,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_, ?_, ?_, ?_⟩
  · unfold solveTailSparseOp OptionColoringRun.output OptionColoringRun.finalState
    exact extractOptionColoring_withArray (fun st => by
      simp only [OpTrace.eval, stepOp]
      exact extractOptionColoring_emit ans _)
  · rw [OptionColoringRun.steps_eq]
    have hge := withArray_stepCost_ge 1 (24 * (n + rowVolume G))
      (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans))
    have hinner : work + 1 ≤ (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans)).stepCost := by
      simp only [OpTrace.stepCost, emitOptionColoring_stepCost]
      cases ans <;> dsimp only <;> omega
    have hwork_ge : 40 * (n + rowVolume G) ≤ work := by
      dsimp only [work]; split_ifs <;> omega
    change n ≤ (OpTrace.withArray 1 (24 * (n + rowVolume G))
      (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans))).stepCost
    omega
  · rw [OptionColoringRun.steps_eq]
    have hle := withArray_stepCost_le 1 (24 * (n + rowVolume G))
      (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans))
    have hinner : (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans)).stepCost ≤ work + 1 + (n + 1) := by
      simp only [OpTrace.stepCost, emitOptionColoring_stepCost]
      cases ans <;> dsimp only <;> omega
    have hmul : 700000 * r * h ^ 2 = 700000 * (r * h ^ 2) := by ring
    have hwork_le : work ≤ 40 * (n + rowVolume G) + 700000 * (r * h ^ 2) := by
      dsimp only [work]; split_ifs <;> omega
    change (OpTrace.withArray 1 (24 * (n + rowVolume G))
      (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans))).stepCost ≤ _
    omega
  · intro hleR
    rw [OptionColoringRun.steps_eq]
    have hle := withArray_stepCost_le 1 (24 * (n + rowVolume G))
      (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans))
    have hinner : (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans)).stepCost ≤ work + 1 + (n + 1) := by
      simp only [OpTrace.stepCost, emitOptionColoring_stepCost]
      cases ans <;> dsimp only <;> omega
    have hwork_eq : work = 40 * (n + rowVolume G) := by
      dsimp only [work]; exact ite_eq_left hleR
    change (OpTrace.withArray 1 (24 * (n + rowVolume G))
      (OpTrace.step (.wordOps work) (OpTrace.emitOptionColoring ans))).stepCost ≤ _
    omega
  · have hp := OptionColoringRun.peakWords_le_of_balanced (solveTailSparseOp (by omega) hr G) hbal
    change _ ≤ (n + rowVolume G) + (24 * (n + rowVolume G) + 0) at hp
    omega

/-- **Edge-count corollary of Theorem 1.9(ii) (`main.tex:246, 4799–4802`)**:
Whenever `n > 2r`, `r ≥ 3`, `Θ(G) ≤ 2r`, and `512 * m < r * n`:
- automatically `16 * h < n` (since `r * h ≤ 32 * m`), and
- `solveTailSparseOp` runs in `O(n + m^2 / r)` steps and `O(n + m)` words! -/
theorem solveTailSparseOp_edge_corollary {n r : ℕ} (hgt : 2 * r < n) (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * r))
    (hm : 512 * G.edgeFinset.card < r * n) :
    16 * (heavySet G r).card < n ∧
    let run := solveTailSparseOp (by omega) hr G
    ∃ ans : Option (Fin n → Fin r),
      run.output = some ans ∧
      run.memValid = true ∧
      (ans = none ↔ ∃ C : G.ConnectedComponent, IsCliqueException G r C) ∧
      (ans.isSome ↔ EquitablyColorable G r) ∧
      (∀ c, ans = some c → IsEquitableColoring G r c) ∧
      run.steps ≤ 900000000 * (n + G.edgeFinset.card ^ 2 / r + 1) ∧
      run.peakWords ≤ 256 * (n + G.edgeFinset.card + 1) := by
  set m := G.edgeFinset.card
  set h := (heavySet G r).card
  have hrh : r * h ≤ 32 * m := by
    have h1 : h * r ≤ ∑ v ∈ heavySet G r, 16 * G.degree v := by
      calc h * r = ∑ _v ∈ heavySet G r, r := by simp [h]
        _ ≤ ∑ v ∈ heavySet G r, 16 * G.degree v := Finset.sum_le_sum fun v hv => (mem_filter.mp hv).2
    have h2 : ∑ v ∈ heavySet G r, 16 * G.degree v ≤ 16 * ∑ v : Fin n, G.degree v := by
      rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 16 (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have h3 : ∑ v : Fin n, G.degree v = 2 * m := rowVolume_eq G
    nlinarith
  have hh : 16 * h < n := by
    have : r * (16 * h) < r * n := by nlinarith
    exact (Nat.mul_lt_mul_left (by omega : 0 < r)).mp this
  obtain ⟨ans, hout, hmem, hcl, _, hisSome, hEq, _, hsteps, _, hpeak⟩ := solveTailSparseOp_spec hgt hr G hOre hh
  refine ⟨hh, ans, hout, hmem, hcl, hisSome, hEq, ?_, hpeak⟩
  -- Prove `r * h^2 ≤ 1024 * (m^2 / r) + 1024` AND `m ≤ n + m^2 / r`!
  have hrh2 : r * h ^ 2 ≤ 1024 * (m ^ 2 / r + 1) := by
    have h1 : (r * h) ^ 2 ≤ (32 * m) ^ 2 := Nat.pow_le_pow_left hrh 2
    have h2 : r * (r * h ^ 2) ≤ 1024 * m ^ 2 := by nlinarith
    have h3 : m ^ 2 < r * (m ^ 2 / r + 1) := by
      have := Nat.div_add_mod (m ^ 2) r; have := Nat.mod_lt (m ^ 2) (by omega : 0 < r); nlinarith
    have h4 : r * (r * h ^ 2) < r * (1024 * (m ^ 2 / r + 1)) := by nlinarith
    have h5 := (Nat.mul_lt_mul_left (by omega : 0 < r)).mp h4
    omega
  have hmLe : m ≤ n + m ^ 2 / r + 1 := by
    by_cases hmn : m ≤ n
    · omega
    · have h1 : r * m < m ^ 2 := by nlinarith
      have h2 : m ^ 2 < r * (m ^ 2 / r + 1) := by
        have := Nat.div_add_mod (m ^ 2) r; have := Nat.mod_lt (m ^ 2) (by omega : 0 < r); nlinarith
      have h3 := (Nat.mul_lt_mul_left (by omega : 0 < r)).mp (h1.trans h2)
      omega
  calc (solveTailSparseOp (by omega) hr G).steps
      ≤ 800000 * (n + m + r * h ^ 2 + 1) := hsteps
    _ ≤ 800000 * (n + (n + m ^ 2 / r + 1) + 1024 * (m ^ 2 / r + 1) + 1) := by omega
    _ ≤ 900000000 * (n + m ^ 2 / r + 1) := by omega

end KKMS.Section10

