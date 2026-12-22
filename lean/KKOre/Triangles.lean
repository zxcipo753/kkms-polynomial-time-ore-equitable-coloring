module

public import KKOre.TrianglesCore
public import KKOre.Capacity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 9.3 (Replay at an Ordinary Stop) and Unified `b ≥ 2` Run Driver

Formalizes:
1. **Section 9.3 (`replay`)**: At `b = 2`, when an `ActiveRun` ends at an ordinary stop
   (with recorded triangle substitutions `SubInv`), replaying the prescribed deletions from
   `ExhaustiveReduction` proves that every `x ∈ N_in G (colorClass c₀ X) ar.p_last \ red.F`
   satisfies `degIn G ar.hs.Dcur x ≤ 3` (zero final cost!).
2. **Unified `b ≥ 2` Run Driver (`run_comparison_cost_ineq`)**: Drives active runs from every
   requested `(v, H)` pair (`ReqOk v H`) to either an ordinary stop (any `b ≥ 2`) or a triangle
   stop (`b = 2`), handles `t = 0` doubling (2 distinct continuations or multiplicity-2 immediate
   stop), verifies endpoint capacity via `Capacity.lean`, and emits eq. (12) (`cost`):
   `∑_{x ∈ red.F, k_x ≥ 2} P_val useMod b (k_of x) (ρ x) (degIn G B₀ x) ≤ 0`.
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate
open KKOre.LocalCount
open KKOre.Poly

namespace KKOre

private lemma fin2_cases_other (k m : Fin 2) : m = k ∨ m = (if k = 0 then (1 : Fin 2) else 0) := by
  fin_cases k <;> fin_cases m <;> decide

private lemma fin2_ne_eq_other {k m : Fin 2} (h : m ≠ k) : m = (if k = 0 then (1 : Fin 2) else 0) :=
  (fin2_cases_other k m).resolve_left h

/-! ## Part 1: Section 9.3 — Replaying Prescribed Deletions at an Ordinary Stop (`b = 2`) -/

section ReplaySection
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r} {v : V}
variable {he : HelperExitData G c₀ iS X H v}

/-- Substitution invariant maintained on `ar.prev` during `b = 2` run execution:
each earlier hard piece `rp ∈ ar.prev` either has `rp.Q \ {rp.p_ins}` disjoint from every
prescribed pair `st.clique`, OR came from `triangle_substitution_props` at a prescribed step `k`. -/
def ActiveRun.SubInv (ar : ActiveRun G c₀ iS X H v he)
    (red : ReductionData G s c₀ iS X) : Prop :=
  ∀ rp ∈ ar.prev,
    (∀ st ∈ red.steps, Disjoint (rp.Q.erase rp.p_ins) st.clique) ∨
    ∃ (k : ℕ) (hk : k < red.steps.length) (u_keep : V),
      let st := red.steps[k]'hk
      st.clique = {rp.u_next, u_keep} ∧ rp.u_next ≠ u_keep ∧
      G.Adj rp.p_ins u_keep ∧ st.portEdge = none ∧
      N_in G (Bset G c₀ iS) rp.u_next = {u_keep} ∧
      N_in G (colorClass c₀ X) rp.p_ins = {st.center} ∧
      N_in G (colorClass c₀ X) u_keep = {st.center} ∧
      rp.Q = {rp.p_ins, rp.u_next, u_keep}

/-- Replay lifting predicate at palette `L` (size 3 = `b + 1` at `b = 2`):
any proper coloring of `zone C D E` (for ANY `E ⊆ C`) lifts to a proper `G`-coloring of
`zone C₀ D₀ E` agreeing on `zone C D E`, mapping restored vertices into `L`, and adding `s - q`
to each color in `L`. -/
private def ReplayLifts (G H : SimpleGraph V) (C₀ D₀ C D : Finset V) (s q : ℕ)
    (L : Finset (Fin r)) : Prop :=
  ∀ E ⊆ C, ∀ f : V → Fin r, ProperOn H (zone C D E) f →
    ∃ a : V → Fin r, ProperOn G (zone C₀ D₀ E) a ∧
      (∀ p ∈ zone C D E, a p = f p) ∧
      (∀ p ∈ zone C₀ D₀ E, p ∉ zone C D E → a p ∈ L) ∧
      (∀ i ∈ L, tally (zone C₀ D₀ E) a i + q = tally (zone C D E) f i + s)

/-- Helper: exporting a movable center `m ∈ C` in `c_end` and putting a solo `u ∈ D`
(missing `C.erase m`) into `X`, with `D \ {u}` balanced and lifted via `ReplayLifts`,
contradicts `hmin.hfail`! -/
private lemma replay_export_solo_false
    (hmin : IsMinCounterexample r s G)
    {c_end : V → Fin r} {iL_end : Fin r}
    (hc_near : IsNearColoring G r s c_end iS iL_end)
    (hb_end : inaccCount G c_end iS = 2)
    (hX_term_end : IsTerminal G c_end iS X)
    {q : ℕ} {C D : Finset V} {H' : SimpleGraph V} [DecidableRel H'.Adj]
    (hC_sub : C ⊆ colorClass c_end X) (hD_sub : D ⊆ Bset G c_end iS)
    (hcardC : C.card = q) (hcardD : D.card = 2 * q + 1)
    (hH_X : ∀ x ∈ colorClass c_end X, ∀ y, H'.Adj x y ↔ G.Adj x y)
    (hcol2 : ∃ f2 : V → Fin 2, ProperOn H' D f2)
    (hore : OreOn H' D 2) (hclean : CleanOn H' D 2)
    (hlift : ReplayLifts G H' (colorClass c_end X) (Bset G c_end iS) C D s q (palette G c_end iS X))
    {m u : V} (hmC : m ∈ C) (hm_mov : IsMovable G c_end iS m)
    (huD : u ∈ D) (hu_miss : Misses G (C.erase m) u) :
    False := by
  have hXacc := hX_term_end.1
  have hXS := hX_term_end.2.1
  have hXL : X ≠ iL_end := fun h =>
    (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hc_near hmin.hfail)).2 (h ▸ hXacc)
  have hbr : 2 < r := by
    have := accCount_pos G c_end iS; have := accCount_add_inaccCount G c_end iS; omega
  -- 1. Balance `H'[D.erase u]` into 2 equal classes of size `q` via `balance_delete_from_clean`!
  have hcardD_coe : Fintype.card ↥(D : Set V) = 2 * q + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact hcardD
  have hcol_ind : (H'.induce (D : Set V)).Colorable 2 := by
    rcases hcol2 with ⟨f2, hf2⟩
    exact ⟨Coloring.mk (fun z => f2 z.1) (fun {a b'} hab => hf2 a.1 a.2 b'.1 b'.2 hab)⟩
  have hbal_del := balance_delete_from_clean hmin (H'.induce (D : Set V)) (by omega : 2 ≤ 2) hbr
    hcardD_coe hore.induced hcol_ind hclean ⟨u, huD⟩
  rcases hbal_del with ⟨f_del, hf_prop, hf_eq⟩
  -- Each color of `f_del` has exact cardinality `q` (since `|{z ∈ D | z ≠ u}| = 2 * q`)!
  have hcard_del : Fintype.card {z : ↥(D : Set V) | z ≠ ⟨u, huD⟩} = 2 * q := by
    have hbij : Fintype.card {z : ↥(D : Set V) | z ≠ ⟨u, huD⟩} = (D.erase u).card := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun z _ => z.1.1)
        (fun z _ => Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), z.1.2⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
        (fun w hw => ⟨⟨⟨w, (Finset.mem_erase.mp hw).2⟩, fun h => (Finset.mem_erase.mp hw).1 (congrArg Subtype.val h)⟩,
          Finset.mem_univ _, rfl⟩)
    rw [hbij]; have := Finset.card_erase_add_one huD; omega
  have hf_card_q : ∀ j : Fin 2, (colorClass f_del j).card = q := by
    have hsum : (colorClass f_del 0).card + (colorClass f_del 1).card = 2 * q := by
      have hs1 := Finset.card_eq_sum_card_fiberwise (f := f_del) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [Finset.card_univ, hcard_del, hfin, Finset.sum_pair (by decide)] at hs1
      change 2 * q = (colorClass f_del 0).card + (colorClass f_del 1).card at hs1
      exact hs1.symm
    have h01 : (colorClass f_del 0).card ≤ (colorClass f_del 1).card + 1 := by unfold colorClass; convert hf_eq 0 1
    have h10 : (colorClass f_del 1).card ≤ (colorClass f_del 0).card + 1 := by unfold colorClass; convert hf_eq 1 0
    intro j; fin_cases j
    · change (colorClass f_del 0).card = q; omega
    · change (colorClass f_del 1).card = q; omega
  -- 2. Build local coloring `f_loc` on `zone C D {m}` using `palette G c_end iS X`!
  let eB : Fin 2 ≃ inaccClasses G c_end iS :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hb_end)).symm
  have hX_not_inacc : X ∉ inaccClasses G c_end iS := fun h => (Finset.mem_sdiff.mp h).2 hXacc
  let f_loc : V → Fin r := fun z =>
    if hz : z ∈ D then
      if hzu : z = u then X
      else (eB (f_del ⟨⟨z, hz⟩, fun h => hzu (congrArg Subtype.val h)⟩)).1
    else X
  have hdisj_CD : Disjoint C D := by
    rw [Finset.disjoint_left]; intro z hzC hzD
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hD_sub hzD)).2).2
      ((Finset.mem_filter.mp (hC_sub hzC)).2.symm ▸ hXacc)
  have hf_loc_prop : ProperOn H' (zone C D {m}) f_loc := by
    intro a ha b' hb' hab hEq
    have hzone_iff : ∀ z, z ∈ zone C D {m} ↔ z ∈ C.erase m ∨ z ∈ D := fun z => by
      simp only [zone, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase, and_comm]
    by_cases haD : a ∈ D
    · by_cases hbD : b' ∈ D
      · by_cases hau : a = u
        · by_cases hbu : b' = u
          · exact hab.ne (hau.trans hbu.symm)
          · subst a; dsimp only [f_loc] at hEq; simp only [haD, hbD, hbu, ↓reduceDIte] at hEq
            exact hX_not_inacc (hEq ▸ (eB _).2)
        · by_cases hbu : b' = u
          · subst b'; dsimp only [f_loc] at hEq; simp only [haD, hbD, hau, ↓reduceDIte] at hEq
            exact hX_not_inacc (hEq.symm ▸ (eB _).2)
          · dsimp only [f_loc] at hEq; simp only [haD, hbD, hau, hbu, ↓reduceDIte] at hEq
            exact hf_prop ⟨⟨a, haD⟩, fun h => hau (congrArg Subtype.val h)⟩
              ⟨⟨b', hbD⟩, fun h => hbu (congrArg Subtype.val h)⟩ hab (eB.injective (Subtype.ext hEq))
      · have hbC : b' ∈ C.erase m := ((hzone_iff b').mp hb').resolve_right hbD
        by_cases hau : a = u
        · subst hau; exact hu_miss b' hbC ((hH_X b' (hC_sub (Finset.mem_erase.mp hbC).2) a).mp hab.symm).symm
        · dsimp only [f_loc] at hEq; simp only [haD, hbD, hau, ↓reduceDIte] at hEq
          exact hX_not_inacc (hEq.symm ▸ (eB _).2)
    · have haC : a ∈ C.erase m := ((hzone_iff a).mp ha).resolve_right haD
      by_cases hbD : b' ∈ D
      · by_cases hbu : b' = u
        · subst hbu; exact hu_miss a haC ((hH_X a (hC_sub (Finset.mem_erase.mp haC).2) b').mp hab).symm
        · dsimp only [f_loc] at hEq; simp only [haD, hbD, hbu, ↓reduceDIte] at hEq
          exact hX_not_inacc (hEq ▸ (eB _).2)
      · have hbC : b' ∈ C.erase m := ((hzone_iff b').mp hb').resolve_right hbD
        have hG : G.Adj a b' := (hH_X a (hC_sub (Finset.mem_erase.mp haC).2) b').mp hab
        exact hc_near.2.1 a b' hG
          ((Finset.mem_filter.mp (hC_sub (Finset.mem_erase.mp haC).2)).2.trans
            (Finset.mem_filter.mp (hC_sub (Finset.mem_erase.mp hbC).2)).2.symm)
  -- Tallies of `f_loc` on `zone C D {m}` are all `q` for every `i ∈ palette G c_end iS X`!
  have htally_loc : ∀ i ∈ palette G c_end iS X, tally (zone C D {m}) f_loc i = q := by
    intro i hi
    rcases Finset.mem_insert.mp hi with hiX | hiB
    · subst i
      have hfilt : (zone C D {m}).filter (fun z => f_loc z = X) = insert u (C.erase m) := by
        ext z; simp only [zone, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
        by_cases hzD : z ∈ D
        · by_cases hzu : z = u
          · subst hzu; simp [f_loc, hzD]
          · simp only [f_loc, hzD, hzu, ↓reduceDIte, or_true, true_and, false_or]
            refine ⟨fun h => False.elim (hX_not_inacc (h ▸ (eB _).2)),
              fun h => False.elim (Finset.disjoint_left.mp hdisj_CD h.2 hzD)⟩
        · simp only [f_loc, hzD, ↓reduceDIte, or_false, and_true]
          exact ⟨fun h => Or.inr ⟨h.2, h.1⟩, fun h => by
            rcases h with rfl | ⟨h1, h2⟩
            · exact False.elim (hzD huD)
            · exact ⟨h2, h1⟩⟩
      unfold tally; rw [hfilt, Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hdisj_CD (Finset.mem_erase.mp h).2 huD)]
      have := Finset.card_erase_add_one hmC; omega
    · obtain ⟨j, hj⟩ := eB.surjective ⟨i, hiB⟩
      have hbij : tally (zone C D {m}) f_loc i = (colorClass f_del j).card := by
        unfold tally
        refine Finset.card_bij (fun z hz => ⟨⟨z, ?_⟩, ?_⟩) ?_
          (fun _ _ _ _ h => congrArg (fun p => p.1.1) h) ?_
        · have hzF := (Finset.mem_filter.mp hz).2
          by_cases hzD : z ∈ D
          · exact hzD
          · exfalso; simp only [f_loc, hzD, ↓reduceDIte] at hzF
            exact hX_not_inacc (hzF ▸ hiB)
        · intro hEq
          have hzF := (Finset.mem_filter.mp hz).2
          have hzu : z = u := congrArg Subtype.val hEq
          subst hzu; simp only [f_loc, huD, ↓reduceDIte] at hzF
          exact hX_not_inacc (hzF ▸ hiB)
        · intro z hz
          have hzF := (Finset.mem_filter.mp hz).2
          have hzD : z ∈ D := by
            by_cases h : z ∈ D; exact h; exfalso; simp only [f_loc, h, ↓reduceDIte] at hzF; exact hX_not_inacc (hzF ▸ hiB)
          have hzu : z ≠ u := fun h => by subst h; simp only [f_loc, huD, ↓reduceDIte] at hzF; exact hX_not_inacc (hzF ▸ hiB)
          dsimp only [f_loc] at hzF; simp only [hzD, hzu, ↓reduceDIte] at hzF
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, eB.injective (Subtype.ext ?_)⟩
          exact hzF.trans (congrArg Subtype.val hj).symm
        · intro w hw
          have hfw := (Finset.mem_filter.mp hw).2
          have hwD : w.1.1 ∈ D := w.1.2
          have hwu : w.1.1 ≠ u := fun h => w.2 (Subtype.ext h)
          refine ⟨w.1.1, Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr hwD), ?_⟩, Subtype.ext (Subtype.ext rfl)⟩
          dsimp only [f_loc]; simp only [hwD, hwu, ↓reduceDIte]
          have heq : (⟨⟨w.1.1, hwD⟩, fun h => hwu (congrArg Subtype.val h)⟩ : {z : ↥(D : Set V) | z ≠ ⟨u, huD⟩}) = w :=
            Subtype.ext (Subtype.ext rfl)
          rw [heq, hfw]; exact congrArg Subtype.val hj
      rw [hbij, hf_card_q j]
  -- 3. Lift `f_loc` via `hlift` to `a_loc` on `zone (colorClass c_end X) (Bset G c_end iS) {m}`!
  obtain ⟨a_loc, ha_prop, ha_eq, ha_mem, ha_tally⟩ :=
    hlift {m} (Finset.singleton_subset_iff.mpr hmC) f_loc hf_loc_prop
  -- 4. Export `m` in `c_end` via `export_movable`, then patch `a_loc` onto `base`!
  obtain ⟨base, hbase_near, hbase_X, hbase_B, _⟩ :=
    export_movable hc_near hmin.hfail hX_term_end (Finset.mem_filter.mp (hC_sub hmC)).2 hm_mov
  let Z₀ := zone (colorClass c_end X) (Bset G c_end iS) {m}
  have hZ₀_iff : ∀ z, z ∈ Z₀ ↔ base z ∈ palette G c_end iS X := by
    intro z
    have hiffB : base z ∈ inaccClasses G c_end iS ↔ c_end z ∈ inaccClasses G c_end iS := by
      constructor
      · intro h
        have hmem : z ∈ colorClass c_end (base z) := by
          rw [← hbase_B (base z) h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        exact (Finset.mem_filter.mp hmem).2.symm ▸ h
      · intro h
        have hmem : z ∈ colorClass base (c_end z) := by
          rw [hbase_B (c_end z) h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        exact (Finset.mem_filter.mp hmem).2.symm ▸ h
    simp only [Z₀, zone, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Bset, Finset.mem_filter,
      Finset.mem_univ, true_and, palette, Finset.mem_insert, hiffB]
    have hXiff : base z = X ↔ z ∈ (colorClass c_end X).erase m := by
      rw [← hbase_X]; simp [colorClass]
    rw [hXiff, Finset.mem_erase, and_comm]
  have ha_in_pal : ∀ z ∈ Z₀, a_loc z ∈ palette G c_end iS X := by
    intro z hz
    by_cases hz1 : z ∈ zone C D {m}
    · rw [ha_eq z hz1]
      dsimp only [f_loc]
      split_ifs with h1 h2
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert.mpr (Or.inr (eB _).2)
      · exact Finset.mem_insert_self _ _
    · exact ha_mem z hz hz1
  let c_eq : V → Fin r := fun z => if z ∈ Z₀ then a_loc z else base z
  have hceq_prop : IsProper G c_eq := by
    intro a b' hab hEq
    by_cases haZ : a ∈ Z₀
    · by_cases hbZ : b' ∈ Z₀
      · simp only [c_eq, haZ, hbZ, ↓reduceIte] at hEq
        exact ha_prop a haZ b' hbZ hab hEq
      · simp only [c_eq, haZ, hbZ, ↓reduceIte] at hEq
        exact hbZ ((hZ₀_iff b').mpr (hEq ▸ ha_in_pal a haZ))
    · by_cases hbZ : b' ∈ Z₀
      · simp only [c_eq, haZ, hbZ, ↓reduceIte] at hEq
        exact haZ ((hZ₀_iff a).mpr (hEq.symm ▸ ha_in_pal b' hbZ))
      · simp only [c_eq, haZ, hbZ, ↓reduceIte] at hEq
        exact hbase_near.2.1 a b' hab hEq
  have hceq_card : ∀ i : Fin r, (colorClass c_eq i).card = s := by
    intro i
    by_cases hiP : i ∈ palette G c_end iS X
    · have hcol_eq : colorClass c_eq i = Z₀.filter (fun z => a_loc z = i) := by
        ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hzZ : z ∈ Z₀
        · simp [c_eq, hzZ]
        · simp only [c_eq, hzZ, ↓reduceIte, false_and, iff_false]
          intro h; exact hzZ ((hZ₀_iff z).mpr (h ▸ hiP))
      rw [hcol_eq]
      have h1 := ha_tally i hiP; rw [htally_loc i hiP] at h1
      change (Z₀.filter (fun z => a_loc z = i)).card + q = q + s at h1; omega
    · have hcol_eq : colorClass c_eq i = colorClass base i := by
        ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hzZ : z ∈ Z₀
        · simp only [c_eq, hzZ, ↓reduceIte]
          exact ⟨fun h => False.elim (hiP (h ▸ ha_in_pal z hzZ)), fun h => False.elim (hiP (h ▸ (hZ₀_iff z).mp hzZ))⟩
        · simp [c_eq, hzZ]
      rw [hcol_eq]
      have hiX : i ≠ X := fun h => hiP (h ▸ Finset.mem_insert_self _ _)
      have hiL : i ≠ iL_end := fun h => hiP (Finset.mem_insert.mpr (Or.inr (h ▸ surplus_mem_inaccClasses hc_near hmin.hfail)))
      exact hbase_near.2.2.2.2 i hiX hiL
  exact hmin.hfail (IsEqualColoring.equitablyColorableFin (s := s) (c := c_eq) ⟨hceq_prop, hceq_card⟩)

/-- Helper: immovability of `x` in `c_end` plus `G.degree x ≤ r` gives `degIn G (Bset G c_end iS) x ≤ 3` at `b = 2`. -/
private lemma degIn_B_le_three_of_immov_end
    {c_end : V → Fin r} {iL_end : Fin r}
    (_hc_near : IsNearColoring G r s c_end iS iL_end)
    (hb_end : inaccCount G c_end iS = 2)
    (hXacc : X ∈ accClasses G c_end iS)
    {x : V} (hxX : x ∈ colorClass c_end X) (hx_nl : ¬ IsLarge G r x)
    (hx_immov : ¬ IsMovable G c_end iS x) :
    degIn G (Bset G c_end iS) x ≤ 3 := by
  have hdx_le : G.degree x ≤ r := by unfold IsLarge at hx_nl; omega
  have hdisj_A : Set.PairwiseDisjoint (((accClasses G c_end iS).erase X) : Set (Fin r))
      (fun Y => N_in G (colorClass c_end Y) x) := by
    intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro q h1 h2
    exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
  let NA := ((accClasses G c_end iS).erase X).biUnion (fun Y => N_in G (colorClass c_end Y) x)
  have hdisj_AB : Disjoint NA (N_in G (Bset G c_end iS) x) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
      ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ (Finset.mem_erase.mp hY).2)
  have hsubN : NA ∪ N_in G (Bset G c_end iS) x ⊆ G.neighborFinset x := by
    intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp hqY).1
    · exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp h2).1
  have hcle := Finset.card_le_card hsubN
  rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_A,
    SimpleGraph.card_neighborFinset_eq_degree] at hcle
  have hNA_lb : accCount G c_end iS - 1 ≤ ∑ Y ∈ (accClasses G c_end iS).erase X, (N_in G (colorClass c_end Y) x).card := by
    have her : ((accClasses G c_end iS).erase X).card = accCount G c_end iS - 1 := by
      rw [Finset.card_erase_of_mem hXacc]; rfl
    calc accCount G c_end iS - 1 = ∑ _Y ∈ (accClasses G c_end iS).erase X, 1 := by simp [her]
      _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
          by_contra h0; push Not at h0
          exact hx_immov ⟨(Finset.mem_filter.mp hxX).2.symm ▸ hXacc, Y, (Finset.mem_erase.mp hY).2,
            by rw [(Finset.mem_filter.mp hxX).2]; exact (Finset.mem_erase.mp hY).1,
            fun q hq hadj => by have := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩; omega⟩)
  have hr := accCount_add_inaccCount G c_end iS
  have ha1 := accCount_pos G c_end iS
  unfold degIn; omega

/-- Helper: every `z ∈ Bset G c_end iS` satisfies `(degIn G B z : ℤ) + (degIn G X z : ℤ) ≤ 3 + epsInt G r z` at `b = 2`. -/
private lemma degIn_B_add_X_le_three_add_eps
    {c_end : V → Fin r} {iL_end : Fin r}
    (_hc_near : IsNearColoring G r s c_end iS iL_end)
    (hb_end : inaccCount G c_end iS = 2)
    (hXacc : X ∈ accClasses G c_end iS)
    {z : V} (hzB : z ∈ Bset G c_end iS) :
    (degIn G (Bset G c_end iS) z : ℤ) + (degIn G (colorClass c_end X) z : ℤ) ≤ 3 + epsInt G r z := by
  have hdisj_A : Set.PairwiseDisjoint (((accClasses G c_end iS).erase X) : Set (Fin r))
      (fun Y => N_in G (colorClass c_end Y) z) := by
    intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro q h1 h2
    exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
  let NA := ((accClasses G c_end iS).erase X).biUnion (fun Y => N_in G (colorClass c_end Y) z)
  have hdisj_AX : Disjoint NA (N_in G (colorClass c_end X) z) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
    exact (Finset.mem_erase.mp hY).1
      ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
  have hdisj_AXB : Disjoint (NA ∪ N_in G (colorClass c_end X) z) (N_in G (Bset G c_end iS) z) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have hqAcc : c_end q ∈ accClasses G c_end iS := by
      rcases Finset.mem_union.mp h1 with hA | hX'
      · rcases Finset.mem_biUnion.mp hA with ⟨Y, hY, hqY⟩
        exact (Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm ▸ (Finset.mem_erase.mp hY).2
      · exact (Finset.mem_filter.mp (mem_N_in.mp hX').2).2.symm ▸ hXacc
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2 hqAcc
  have hsubN : (NA ∪ N_in G (colorClass c_end X) z) ∪ N_in G (Bset G c_end iS) z ⊆ G.neighborFinset z := by
    intro q hq; rcases Finset.mem_union.mp hq with h1 | hB
    · rcases Finset.mem_union.mp h1 with hA | hX'
      · rcases Finset.mem_biUnion.mp hA with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hqY).1
      · exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hX').1
    · exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hB).1
  have hcle := Finset.card_le_card hsubN
  rw [Finset.card_union_of_disjoint hdisj_AXB, Finset.card_union_of_disjoint hdisj_AX,
    Finset.card_biUnion hdisj_A, SimpleGraph.card_neighborFinset_eq_degree] at hcle
  have hNA_lb : accCount G c_end iS - 1 ≤ ∑ Y ∈ (accClasses G c_end iS).erase X, (N_in G (colorClass c_end Y) z).card := by
    have her : ((accClasses G c_end iS).erase X).card = accCount G c_end iS - 1 := by
      rw [Finset.card_erase_of_mem hXacc]; rfl
    calc accCount G c_end iS - 1 = ∑ _Y ∈ (accClasses G c_end iS).erase X, 1 := by simp [her]
      _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
          rcases Bset_meets_acc hzB (Finset.mem_erase.mp hY).2 with ⟨q, hqY, hzq⟩
          exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hzq, hqY⟩⟩)
  have hr := accCount_add_inaccCount G c_end iS
  have ha1 := accCount_pos G c_end iS
  unfold degIn epsInt; omega

/-- Helper: any two prescribed steps in a `Trace` have disjoint cliques and distinct centers. -/
private lemma trace_steps_disjoint
    {b : ℕ} {M C₀ D₀ C D R : Finset V} {l : List (CliqueStep V)} {H_g : SimpleGraph V}
    (tr : Trace G r b M C₀ D₀ l C D H_g R) :
    ∀ {j₁ j₂ : ℕ} (h₁ : j₁ < l.length) (h₂ : j₂ < l.length), j₁ ≠ j₂ →
      Disjoint (l[j₁]'h₁).clique (l[j₂]'h₂).clique ∧ (l[j₁]'h₁).center ≠ (l[j₂]'h₂).center := by
  induction tr with
  | start => intro j₁ _ h₁; simp at h₁
  | @snoc cs cent pay logs deleted P Q _ _ i edgeData prev step ih =>
    intro j₁ j₂ h₁ h₂ hne
    have hlen : (cs ++ [CliqueStep.mk i deleted edgeData]).length = cs.length + 1 := by simp
    have hprev_inv := trace_invariants prev
    by_cases h1c : j₁ < cs.length
    · by_cases h2c : j₂ < cs.length
      · simpa [List.getElem_append_left h1c, List.getElem_append_left h2c] using ih h1c h2c hne
      · have hj2 : j₂ = cs.length := by omega
        subst hj2
        simp only [List.getElem_append_left h1c, List.getElem_append_right (le_refl _),
          Nat.sub_self, List.getElem_cons_zero]
        have hst := hprev_inv.2.2.1 (cs[j₁]'h1c) (List.getElem_mem h1c)
        exact ⟨Disjoint.mono_right step.cut.sub hst.2.2.2.2.2.2,
          fun hEq => hst.2.1 (hEq ▸ step.cut.center)⟩
    · have hj1 : j₁ = cs.length := by omega
      subst hj1
      have h2c : j₂ < cs.length := by omega
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
        List.getElem_append_left h2c]
      have hst := hprev_inv.2.2.1 (cs[j₂]'h2c) (List.getElem_mem h2c)
      exact ⟨(Disjoint.mono_right step.cut.sub hst.2.2.2.2.2.2).symm,
        fun hEq => hst.2.1 (hEq.symm ▸ step.cut.center)⟩

/-- Helper: prefix state of a `Trace` at index `j ≤ l.length`. -/
private lemma trace_take_exists
    {b : ℕ} {M C₀ D₀ C D R : Finset V} {l : List (CliqueStep V)} {H_g : SimpleGraph V}
    (tr : Trace G r b M C₀ D₀ l C D H_g R) :
    ∀ {j : ℕ}, j ≤ l.length →
      ∃ (Cj Dj : Finset V) (Hj : SimpleGraph V) (_ : DecidableRel Hj.Adj) (Rj : Finset V),
        Trace G r b M C₀ D₀ (l.take j) Cj Dj Hj Rj := by
  induction tr with
  | start =>
    intro j hj; have : j = 0 := by simpa using hj
    subst this; exact ⟨C₀, D₀, G, inferInstance, ∅, Trace.start⟩
  | @snoc cs cent pay logs deleted P Q _ _ i edgeData prev step ih =>
    intro j hj
    have hlen : (cs ++ [CliqueStep.mk i deleted edgeData]).length = cs.length + 1 := by simp
    by_cases hjc : j ≤ cs.length
    · rw [List.take_append_of_le_length hjc]; exact ih hjc
    · have hj_eq : j = (cs ++ [CliqueStep.mk i deleted edgeData]).length := by omega
      rw [hj_eq, List.take_length]
      exact ⟨cent.erase i, pay \ deleted, Q, inferInstance, record P pay deleted logs i b,
        Trace.snoc prev step⟩

/-- Helper: `Trace` is deterministic in `(C, D, H, R)` for a given step list `l`. -/
private lemma trace_unique
    {b : ℕ} {M C₀ D₀ C₁ D₁ R₁ C₂ D₂ R₂ : Finset V} {l : List (CliqueStep V)}
    {H₁ H₂ : SimpleGraph V}
    (tr₁ : Trace G r b M C₀ D₀ l C₁ D₁ H₁ R₁)
    (tr₂ : Trace G r b M C₀ D₀ l C₂ D₂ H₂ R₂) :
    C₁ = C₂ ∧ D₁ = D₂ ∧ H₁ = H₂ := by
  have haux : ∀ {l₁ l₂ : List (CliqueStep V)} {C₁ D₁ R₁ C₂ D₂ R₂ : Finset V} {H₁ H₂ : SimpleGraph V},
      Trace G r b M C₀ D₀ l₁ C₁ D₁ H₁ R₁ → Trace G r b M C₀ D₀ l₂ C₂ D₂ H₂ R₂ →
      l₁ = l₂ → C₁ = C₂ ∧ D₁ = D₂ ∧ H₁ = H₂ := by
    intro l₁ l₂ C₁ D₁ R₁ C₂ D₂ R₂ H₁ H₂ t1
    induction t1 generalizing l₂ C₂ D₂ H₂ R₂ with
    | start =>
      intro t2 heq
      cases t2 with
      | start => exact ⟨rfl, rfl, rfl⟩
      | snoc _ _ => exact False.elim (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) heq.symm)
    | @snoc cs cent pay logs deleted P Q _ _ i edgeData prev step ih =>
      intro t2 heq
      cases t2 with
      | start => exact False.elim (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) heq)
      | @snoc cs' cent' pay' logs' deleted' P' Q' _ _ i' edgeData' prev' step' =>
        have hlen_eq : cs.length = cs'.length := by
          have := congrArg List.length heq; simp at this; omega
        have hcs : cs = cs' ∧ [CliqueStep.mk i deleted edgeData] = [CliqueStep.mk i' deleted' edgeData'] :=
          List.append_inj heq hlen_eq
        rcases hcs with ⟨rfl, hst⟩
        have hst' : i = i' ∧ deleted = deleted' ∧ edgeData = edgeData' := by
          have := List.cons.inj hst; simpa [CliqueStep.mk.injEq] using this.1
        rcases hst' with ⟨rfl, rfl, rfl⟩
        rcases ih prev' rfl with ⟨rfl, rfl, hPP'⟩
        refine ⟨rfl, rfl, ?_⟩
        have hQ : ∀ {P₀ Q₀ : SimpleGraph V} [DecidableRel P₀.Adj] [DecidableRel Q₀.Adj],
            Step G r b M cent pay P₀ Q₀ i deleted edgeData →
            Q₀ = Option.elim edgeData P₀ (fun ps => joinPort P₀ ps.p₁ ps.p₂) := by
          intro P₀ Q₀ _ _ st
          rcases st.update with ⟨_, _, hupd⟩
          cases hupd <;> rfl
        exact (hQ step).trans ((congrArg (fun X => Option.elim edgeData X (fun ps => joinPort X ps.p₁ ps.p₂)) hPP').trans (hQ step').symm)
  exact haux tr₁ tr₂ rfl

/-- Helper extracted from `replay_ordinary_stop` to keep heartbeats low:
constructs the next replay graph `H'_n` (either `joinPort H' p₁ p₂` if both vertices of `Tj`
have ports in `D' \ Tj`, or `H'` if some `t₀ ∈ Tj` misses `D' \ Tj`). -/
private lemma replay_step_graph
    {c_end : V → Fin r} {D_end : Finset V}
    (hX_term_end : IsTerminal G c_end iS X)
    (hX_eq : colorClass c_end X = colorClass c₀ X)
    (hB_end : Bset G c_end iS = D_end)
    {M Cj Dj D' Tj : Finset V} {Hj Hn H' : SimpleGraph V}
    [DecidableRel Hj.Adj] [DecidableRel Hn.Adj]
    {st : CliqueStep V}
    (hstep_j : Step G r 2 M Cj Dj Hj Hn st.center st.clique st.portEdge)
    (hD'_sub : D' ⊆ D_end)
    (hTj_card : Tj.card = 2)
    (hTj_sub : Tj ⊆ D')
    (hTj_clique : ∀ a ∈ Tj, ∀ b' ∈ Tj, a ≠ b' → H'.Adj a b')
    (hTj_eq_of_pe : st.portEdge ≠ none → Tj = st.clique)
    (hH'_X : ∀ x ∈ colorClass c₀ X, ∀ y, H'.Adj x y ↔ G.Adj x y)
    (hEdge_sub : ∀ a ∈ Dj ∩ D', ∀ b' ∈ Dj ∩ D', Hj.Adj a b' → H'.Adj a b')
    {f2 : V → Fin 2} (hf2_prop : ProperOn H' D' f2)
    (hsign_j : ∀ a ∈ D', ∀ b' ∈ D', H'.Adj a b' → epsInt G r a + epsInt G r b' ≤ 0)
    (hore_j : OreOn H' D' 2)
    (hclean_j : CleanOn H' D' 2)
    (hone_port : OnePort (Boundary H' (D' \ Tj)) (insert st.center Tj))
    (hport_bounds : PortBounds H' D' Tj 2 (epsInt G r)) :
    ∃ H'_n : SimpleGraph V,
      H' ≤ H'_n ∧
      (∀ x ∈ colorClass c₀ X, ∀ y, H'_n.Adj x y ↔ G.Adj x y) ∧
      (∀ a ∈ (Dj \ st.clique) ∩ (D' \ Tj), ∀ b' ∈ (Dj \ st.clique) ∩ (D' \ Tj),
        Hn.Adj a b' → H'_n.Adj a b') ∧
      ProperOn H'_n (D' \ Tj) f2 ∧
      (∀ z ∈ D' \ Tj, degIn H'_n (D' \ Tj) z ≤ degIn H' D' z) ∧
      (∀ a ∈ D' \ Tj, ∀ b' ∈ D' \ Tj, H'_n.Adj a b' → epsInt G r a + epsInt G r b' ≤ 0) ∧
      CleanOn H'_n (D' \ Tj) 2 ∧
      (∀ (g : V → Fin r) (L : Finset (Fin r)), ProperOn H'_n (D' \ Tj) g →
        NoCommon (Boundary H' (D' \ Tj)) (insert st.center Tj) L g) := by
  by_cases hfull : ∀ t ∈ Tj, ∃ p ∈ D' \ Tj, H'.Adj t p
  · rcases Finset.card_eq_two.mp hTj_card with ⟨t₁, t₂, ht12, hTj_pair⟩
    have ht₁ : t₁ ∈ Tj := by rw [hTj_pair]; simp
    have ht₂ : t₂ ∈ Tj := by rw [hTj_pair]; simp
    obtain ⟨p₁, hp₁, he₁⟩ := hfull t₁ ht₁
    obtain ⟨p₂, hp₂, he₂⟩ := hfull t₂ ht₂
    have hf12 : f2 t₁ ≠ f2 t₂ := hf2_prop t₁ (hTj_sub ht₁) t₂ (hTj_sub ht₂) (hTj_clique t₁ ht₁ t₂ ht₂ ht12)
    have hfp1 : f2 p₁ ≠ f2 t₁ := (hf2_prop t₁ (hTj_sub ht₁) p₁ (Finset.mem_sdiff.mp hp₁).1 he₁).symm
    have hfp2 : f2 p₂ ≠ f2 t₂ := (hf2_prop t₂ (hTj_sub ht₂) p₂ (Finset.mem_sdiff.mp hp₂).1 he₂).symm
    have hfp12 : f2 p₁ ≠ f2 p₂ := fun hEq => by
      have h1 := fin2_ne_eq_other hfp1; have h2 := fin2_ne_eq_other hfp2
      have h3 : f2 p₁ = f2 t₂ := by
        rcases fin2_cases_other (f2 t₁) (f2 t₂) with h | h
        · exact False.elim (hf12 h.symm)
        · exact h1.trans h.symm
      have h4 : f2 p₂ = f2 t₁ := by
        rcases fin2_cases_other (f2 t₂) (f2 t₁) with h | h
        · exact False.elim (hf12 h)
        · exact h2.trans h.symm
      exact hf12 ((h4.symm.trans hEq.symm).trans h3)
    have hpp : PortPair H' D' Tj f2 t₁ p₁ t₂ p₂ := ⟨ht₁, hp₁, ht₂, hp₂, ht12, hfp12, he₁, he₂⟩
    have hclean_n : CleanOn (joinPort H' p₁ p₂) (D' \ Tj) 2 := by
      by_contra hn
      obtain ⟨_, o⟩ := hpp.bad hport_bounds (by omega) hclean_j hn
      have := o.ge; omega
    refine ⟨joinPort H' p₁ p₂, fun _ _ h => Or.inl h, ?_, ?_,
      hpp.proper hf2_prop, fun z _ => hpp.nonincrease hTj_sub z, hpp.sign hport_bounds,
      hclean_n, fun g L hg => noCommon_distinct hone_port (Finset.mem_insert.mpr (Or.inr ht₁))
        (Finset.mem_insert.mpr (Or.inr ht₂)) ⟨he₁, hp₁⟩ ⟨he₂, hp₂⟩
        (hg p₁ hp₁ p₂ hp₂ (Or.inr ⟨hpp.ne, Or.inl ⟨rfl, rfl⟩⟩))⟩
    · intro x hx y
      have hx_notD : x ∉ D' := fun hxD => by
        have hxB : x ∈ Bset G c_end iS := hB_end.symm ▸ hD'_sub hxD
        have hxX : x ∈ colorClass c_end X := hX_eq.symm ▸ hx
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).2).2
          ((Finset.mem_filter.mp hxX).2.symm ▸ hX_term_end.1)
      have hxp1 : x ≠ p₁ := fun h => hx_notD (h ▸ (Finset.mem_sdiff.mp hp₁).1)
      have hxp2 : x ≠ p₂ := fun h => hx_notD (h ▸ (Finset.mem_sdiff.mp hp₂).1)
      constructor
      · intro h; exact (hH'_X x hx y).mp (join_old h (Or.inl hxp1) (Or.inl hxp2))
      · intro h; exact Or.inl ((hH'_X x hx y).mpr h)
    · intro a ha b' hb' hab
      generalize hpe : st.portEdge = pe at hstep_j hTj_eq_of_pe
      rcases hstep_j.update with ⟨_, _, hupd⟩
      cases hupd with
      | missing _ _ _ =>
        exact Or.inl (hEdge_sub a (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).1,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1⟩)
          b' (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').1).1,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').2).1⟩) hab)
      | @edge ft₁ fp₁ ft₂ fp₂ pair =>
        have hTj_cl : Tj = st.clique := hTj_eq_of_pe (by simp)
        rcases hab with hHj | ⟨hne_ab, ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩⟩
        · exact Or.inl (hEdge_sub a (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).1,
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1⟩)
            b' (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').1).1,
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').2).1⟩) hHj)
        · subst a; subst b'
          have hft1_T : ft₁ ∈ Tj := hTj_cl ▸ pair.ht
          have hft2_T : ft₂ ∈ Tj := hTj_cl ▸ pair.ht'
          have he1' : H'.Adj ft₁ fp₁ := hEdge_sub ft₁ (Finset.mem_inter.mpr ⟨hstep_j.cut.sub pair.ht, hTj_sub hft1_T⟩)
            fp₁ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp pair.hp).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1⟩) pair.e
          have he2' : H'.Adj ft₂ fp₂ := hEdge_sub ft₂ (Finset.mem_inter.mpr ⟨hstep_j.cut.sub pair.ht', hTj_sub hft2_T⟩)
            fp₂ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp pair.hp').1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').2).1⟩) pair.e'
          rw [hTj_pair] at hft1_T hft2_T
          rcases Finset.mem_insert.mp hft1_T with h1 | h1
          · have h2 : ft₂ = t₂ := (Finset.mem_insert.mp hft2_T).resolve_left (fun h => pair.tt (h1.trans h.symm)) |> Finset.mem_singleton.mp
            have hp1_eq : fp₁ = p₁ := hone_port t₁ (Finset.mem_insert.mpr (Or.inr ht₁)) fp₁ p₁
              ⟨h1 ▸ he1', (Finset.mem_inter.mp ha).2⟩ ⟨he₁, hp₁⟩
            have hp2_eq : fp₂ = p₂ := hone_port t₂ (Finset.mem_insert.mpr (Or.inr ht₂)) fp₂ p₂
              ⟨h2 ▸ he2', (Finset.mem_inter.mp hb').2⟩ ⟨he₂, hp₂⟩
            exact Or.inr ⟨hne_ab, Or.inl ⟨hp1_eq, hp2_eq⟩⟩
          · have h1' : ft₁ = t₂ := Finset.mem_singleton.mp h1
            have h2 : ft₂ = t₁ := (Finset.mem_insert.mp hft2_T).resolve_right (fun h => pair.tt (h1'.trans (Finset.mem_singleton.mp h).symm))
            have hp1_eq : fp₁ = p₂ := hone_port t₂ (Finset.mem_insert.mpr (Or.inr ht₂)) fp₁ p₂
              ⟨h1' ▸ he1', (Finset.mem_inter.mp ha).2⟩ ⟨he₂, hp₂⟩
            have hp2_eq : fp₂ = p₁ := hone_port t₁ (Finset.mem_insert.mpr (Or.inr ht₁)) fp₂ p₁
              ⟨h2 ▸ he2', (Finset.mem_inter.mp hb').2⟩ ⟨he₁, hp₁⟩
            exact Or.inr ⟨hne_ab, Or.inr ⟨hp1_eq, hp2_eq⟩⟩
        · subst a; subst b'
          have hft1_T : ft₁ ∈ Tj := hTj_cl ▸ pair.ht
          have hft2_T : ft₂ ∈ Tj := hTj_cl ▸ pair.ht'
          have he1' : H'.Adj ft₁ fp₁ := hEdge_sub ft₁ (Finset.mem_inter.mpr ⟨hstep_j.cut.sub pair.ht, hTj_sub hft1_T⟩)
            fp₁ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp pair.hp).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').2).1⟩) pair.e
          have he2' : H'.Adj ft₂ fp₂ := hEdge_sub ft₂ (Finset.mem_inter.mpr ⟨hstep_j.cut.sub pair.ht', hTj_sub hft2_T⟩)
            fp₂ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp pair.hp').1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1⟩) pair.e'
          rw [hTj_pair] at hft1_T hft2_T
          rcases Finset.mem_insert.mp hft1_T with h1 | h1
          · have h2 : ft₂ = t₂ := (Finset.mem_insert.mp hft2_T).resolve_left (fun h => pair.tt (h1.trans h.symm)) |> Finset.mem_singleton.mp
            have hp1_eq : fp₁ = p₁ := hone_port t₁ (Finset.mem_insert.mpr (Or.inr ht₁)) fp₁ p₁
              ⟨h1 ▸ he1', (Finset.mem_inter.mp hb').2⟩ ⟨he₁, hp₁⟩
            have hp2_eq : fp₂ = p₂ := hone_port t₂ (Finset.mem_insert.mpr (Or.inr ht₂)) fp₂ p₂
              ⟨h2 ▸ he2', (Finset.mem_inter.mp ha).2⟩ ⟨he₂, hp₂⟩
            exact Or.inr ⟨hne_ab, Or.inr ⟨hp2_eq, hp1_eq⟩⟩
          · have h1' : ft₁ = t₂ := Finset.mem_singleton.mp h1
            have h2 : ft₂ = t₁ := (Finset.mem_insert.mp hft2_T).resolve_right (fun h => pair.tt (h1'.trans (Finset.mem_singleton.mp h).symm))
            have hp1_eq : fp₁ = p₂ := hone_port t₂ (Finset.mem_insert.mpr (Or.inr ht₂)) fp₁ p₂
              ⟨h1' ▸ he1', (Finset.mem_inter.mp hb').2⟩ ⟨he₂, hp₂⟩
            have hp2_eq : fp₂ = p₁ := hone_port t₁ (Finset.mem_insert.mpr (Or.inr ht₁)) fp₂ p₁
              ⟨h2 ▸ he2', (Finset.mem_inter.mp ha).2⟩ ⟨he₁, hp₁⟩
            exact Or.inr ⟨hne_ab, Or.inl ⟨hp2_eq, hp1_eq⟩⟩
  · push Not at hfull
    rcases hfull with ⟨t₀, ht₀, hmiss_t₀⟩
    have hclean_n : CleanOn H' (D' \ Tj) 2 := by
      intro C' hC'
      obtain ⟨A, B, hblk⟩ := of_unclean (by intro h; exact h C' hC')
      exact Block.impossible ⟨hblk.left.trans Finset.sdiff_subset, hblk.right.trans Finset.sdiff_subset,
        hblk.odd, hblk.pos, hblk.pos', hblk.size, hblk.cross⟩ hore_j hclean_j
    refine ⟨H', le_refl _, hH'_X, ?_,
      hf2_prop.mono Finset.sdiff_subset,
      fun z _ => Finset.card_le_card (fun q hq => mem_N_in.mpr ⟨(mem_N_in.mp hq).1, Finset.sdiff_subset (mem_N_in.mp hq).2⟩),
      fun a ha b' hb' hab => hsign_j a (Finset.mem_sdiff.mp ha).1 b' (Finset.mem_sdiff.mp hb').1 hab,
      hclean_n, fun g L _ => noCommon_missing (Finset.mem_insert.mpr (Or.inr ht₀)) (fun p hp => hmiss_t₀ p hp.2 hp.1)⟩
    intro a ha b' hb' hab
    generalize hpe : st.portEdge = pe at hstep_j hTj_eq_of_pe
    rcases hstep_j.update with ⟨_, _, hupd⟩
    cases hupd with
    | missing _ _ _ =>
      exact hEdge_sub a (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).1,
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1⟩)
        b' (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').1).1,
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').2).1⟩) hab
    | @edge ft₁ fp₁ ft₂ fp₂ pair =>
      have hTj_cl : Tj = st.clique := hTj_eq_of_pe (by simp)
      rcases hab with hHj | ⟨_, ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩⟩
      · exact hEdge_sub a (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).1,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1⟩)
          b' (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').1).1,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').2).1⟩) hHj
      · subst a; subst b'; exfalso
        have hft1_T : ft₁ ∈ Tj := hTj_cl ▸ pair.ht
        have hft2_T : ft₂ ∈ Tj := hTj_cl ▸ pair.ht'
        have hTj_eq : Tj = {ft₁, ft₂} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hft1_T, Finset.singleton_subset_iff.mpr hft2_T⟩)
            (by rw [Finset.card_pair pair.tt]; omega)).symm
        rw [hTj_eq] at ht₀
        rcases Finset.mem_insert.mp ht₀ with ht0_eq | h2
        · rw [ht0_eq] at hmiss_t₀
          exact hmiss_t₀ fp₁ (Finset.mem_inter.mp ha).2
            (hEdge_sub ft₁ (Finset.mem_inter.mpr ⟨hstep_j.cut.sub pair.ht, hTj_sub hft1_T⟩)
              fp₁ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp pair.hp).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1⟩) pair.e)
        · rw [Finset.mem_singleton.mp h2] at hmiss_t₀
          exact hmiss_t₀ fp₂ (Finset.mem_inter.mp hb').2
            (hEdge_sub ft₂ (Finset.mem_inter.mpr ⟨hstep_j.cut.sub pair.ht', hTj_sub hft2_T⟩)
              fp₂ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp pair.hp').1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').2).1⟩) pair.e')
      · subst a; subst b'; exfalso
        have hft1_T : ft₁ ∈ Tj := hTj_cl ▸ pair.ht
        have hft2_T : ft₂ ∈ Tj := hTj_cl ▸ pair.ht'
        have hTj_eq : Tj = {ft₁, ft₂} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hft1_T, Finset.singleton_subset_iff.mpr hft2_T⟩)
            (by rw [Finset.card_pair pair.tt]; omega)).symm
        rw [hTj_eq] at ht₀
        rcases Finset.mem_insert.mp ht₀ with ht0_eq | h2
        · rw [ht0_eq] at hmiss_t₀
          exact hmiss_t₀ fp₁ (Finset.mem_inter.mp hb').2
            (hEdge_sub ft₁ (Finset.mem_inter.mpr ⟨hstep_j.cut.sub pair.ht, hTj_sub hft1_T⟩)
              fp₁ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp pair.hp).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb').2).1⟩) pair.e)
        · rw [Finset.mem_singleton.mp h2] at hmiss_t₀
          exact hmiss_t₀ fp₂ (Finset.mem_inter.mp ha).2
            (hEdge_sub ft₂ (Finset.mem_inter.mpr ⟨hstep_j.cut.sub pair.ht', hTj_sub hft2_T⟩)
              fp₂ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp pair.hp').1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1⟩) pair.e')

/-- Helper extracted from `replay_ordinary_stop`: extends `ReplayLifts` across one step `(st.center, Tj)`. -/
private lemma replay_step_lift
    {c_end : V → Fin r} (hnear : IsNearColoring G r s c₀ iS iL)
    (hb_end : inaccCount G c_end iS = 2) (hX_term_end : IsTerminal G c_end iS X)
    {Cj D' Tj : Finset V} {H' H'_n : SimpleGraph V} {j : ℕ} {cx : V}
    (hj_lt_s : j < s) (hCj_sub : Cj ⊆ colorClass c₀ X) (hc_Cj : cx ∈ Cj) (hc_X0 : cx ∈ colorClass c₀ X)
    (hdisj_CD : Disjoint Cj D') (hTj_card : Tj.card = 2) (hTj_sub : Tj ⊆ D')
    (hTj_solo : ∀ t ∈ Tj, N_in G Cj t = {cx})
    (hH'_X : ∀ x ∈ colorClass c₀ X, ∀ y, H'.Adj x y ↔ G.Adj x y)
    (hH'_le_n : H' ≤ H'_n)
    (hone_port : OnePort (Boundary H' (D' \ Tj)) (insert cx Tj))
    (hnoCom_n : ∀ (g : V → Fin r) (L : Finset (Fin r)), ProperOn H'_n (D' \ Tj) g →
      NoCommon (Boundary H' (D' \ Tj)) (insert cx Tj) L g)
    (hlift_j : ReplayLifts G H' (colorClass c_end X) (Bset G c_end iS) Cj D' s (s - j) (palette G c_end iS X)) :
    ReplayLifts G H'_n (colorClass c_end X) (Bset G c_end iS)
      (Cj.erase cx) (D' \ Tj) s (s - (j + 1)) (palette G c_end iS X) := by
  have hc_not_Tj : cx ∉ Tj := fun h => Finset.disjoint_left.mp hdisj_CD hc_Cj (hTj_sub h)
  intro E hE_sub f_loc hf_loc
  have hc_not_E : cx ∉ E := fun h => (Finset.mem_erase.mp (hE_sub h)).1 rfl
  have hE_sub_Cj : E ⊆ Cj := hE_sub.trans (Finset.erase_subset _ _)
  let K := insert cx Tj
  let U := zone (Cj.erase cx) (D' \ Tj) E
  have hpart : zone Cj D' E = K ∪ U ∧ Disjoint K U := by
    constructor
    · ext z; simp only [K, U, zone, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hzc : z = cx
      · subst z; exact iff_of_true (Or.inl ⟨hc_Cj, hc_not_E⟩) (Or.inl (Or.inl rfl))
      · by_cases hzT : z ∈ Tj
        · exact iff_of_true (Or.inr (hTj_sub hzT)) (Or.inl (Or.inr hzT))
        · simp [hzc, hzT]
    · rw [Finset.disjoint_left]; intro z hzK hzU
      rcases Finset.mem_insert.mp hzK with rfl | hzT
      · rcases Finset.mem_union.mp hzU with hz1 | hz2
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz1).1).1 rfl
        · exact Finset.disjoint_left.mp hdisj_CD hc_Cj (Finset.mem_sdiff.mp hz2).1
      · rcases Finset.mem_union.mp hzU with hz1 | hz2
        · exact Finset.disjoint_left.mp hdisj_CD (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz1).1).2 (hTj_sub hzT)
        · exact (Finset.mem_sdiff.mp hz2).2 hzT
  have hK_card : K.card = 3 := by rw [Finset.card_insert_of_notMem hc_not_Tj, hTj_card]
  have hL_card : (palette G c_end iS X).card = 3 := by
    have hX_notI : X ∉ inaccClasses G c_end iS := fun h => (Finset.mem_sdiff.mp h).2 hX_term_end.1
    rw [palette, Finset.card_insert_of_notMem hX_notI]
    change inaccCount G c_end iS + 1 = 3; omega
  have hmiss_K : ∀ t ∈ K, Misses H' (Cj.erase cx) t := by
    intro t ht q hq hadj
    have hqX0 : q ∈ colorClass c₀ X := hCj_sub (Finset.mem_erase.mp hq).2
    have hG : G.Adj t q := ((hH'_X q hqX0 t).mp hadj.symm).symm
    rcases Finset.mem_insert.mp ht with ht_eq | htT
    · rw [ht_eq] at hG
      exact hnear.2.1 cx q hG
        ((Finset.mem_filter.mp hc_X0).2.trans (Finset.mem_filter.mp hqX0).2.symm)
    · have hm : q ∈ N_in G Cj t := mem_N_in.mpr ⟨hG, (Finset.mem_erase.mp hq).2⟩
      rw [hTj_solo t htT] at hm; exact (Finset.mem_erase.mp hq).1 (Finset.mem_singleton.mp hm)
  have hR_eq : ∀ t ∈ K, ∀ p, (H'.Adj t p ∧ p ∈ U) ↔ Boundary H' (D' \ Tj) t p := by
    intro t ht p; constructor
    · rintro ⟨hadj, hpU⟩
      rcases Finset.mem_union.mp hpU with hpC | hpD
      · exact False.elim (hmiss_K t ht p (Finset.mem_sdiff.mp hpC).1 hadj)
      · exact ⟨hadj, hpD⟩
    · rintro ⟨hadj, hpD⟩; exact ⟨hadj, Finset.mem_union.mpr (Or.inr hpD)⟩
  have hone_U : OnePort (fun t p => H'.Adj t p ∧ p ∈ U) K := fun t ht p₁ p₂ h1 h2 =>
    hone_port t ht p₁ p₂ ((hR_eq t ht p₁).mp h1) ((hR_eq t ht p₂).mp h2)
  have hnoC_U : NoCommon (fun t p => H'.Adj t p ∧ p ∈ U) K (palette G c_end iS X) f_loc := by
    have hfD : ProperOn H'_n (D' \ Tj) f_loc := hf_loc.mono (fun z hz => Finset.mem_union.mpr (Or.inr hz))
    intro i hi
    rcases hnoCom_n f_loc (palette G c_end iS X) hfD i hi with ⟨t, ht, hforb⟩
    exact ⟨t, ht, fun p hp => hforb p ((hR_eq t ht p).mp hp)⟩
  obtain ⟨a_k, ha_rb, ha_fit⟩ := lift_clique_step (by omega : 1 ≤ 2) hK_card hL_card hone_U hnoC_U
  have hf_U_H' : ProperOn H' U f_loc := fun a ha b' hb' hab => hf_loc a ha b' hb' (hH'_le_n hab)
  have hpatch_prop : ProperOn H' (zone Cj D' E) (patch K a_k f_loc) := by
    rw [hpart.1]; exact ha_rb.proper hf_U_H' ha_fit
  obtain ⟨a_top, ha_top_prop, ha_top_eq, ha_top_mem, ha_top_tally⟩ := hlift_j E hE_sub_Cj (patch K a_k f_loc) hpatch_prop
  refine ⟨a_top, ha_top_prop, ?_, ?_, ?_⟩
  · intro p hpU
    have hpZ : p ∈ zone Cj D' E := hpart.1.symm ▸ Finset.mem_union.mpr (Or.inr hpU)
    have hp_notK : p ∉ K := Finset.disjoint_right.mp hpart.2 hpU
    exact (ha_top_eq p hpZ).trans (patch_out hp_notK)
  · intro p hpZ0 hp_notU
    by_cases hpZj : p ∈ zone Cj D' E
    · have hpK : p ∈ K := (Finset.mem_union.mp (hpart.1 ▸ hpZj)).resolve_right hp_notU
      rw [ha_top_eq p hpZj, patch_in hpK]; exact ha_rb.mem p hpK
    · exact ha_top_mem p hpZ0 hpZj
  · intro i hi
    have h1 := ha_top_tally i hi
    have h2 : tally (zone Cj D' E) (patch K a_k f_loc) i = tally (zone (Cj.erase cx) (D' \ Tj) E) f_loc i + 1 := by
      rw [hpart.1]; exact ha_rb.tally_patch hpart.2 f_loc i hi
    rw [h2] at h1; omega

/-- **Section 9.3 Replay Theorem (`replay_ordinary_stop`)**:
At `b = 2`, for an ordinary stop `ar` satisfying `ar.SubInv red` whose root `v` sees `≥ 2`
vertices of `X` and meets `red.C_fin` (true whenever `0 < λ(v)`), EVERY neighbor
`x ∈ N_in G (colorClass c₀ X) ar.p_last` outside `red.F` satisfies `degIn G ar.hs.Dcur x ≤ 3`! -/
theorem ActiveRun.replay_ordinary_stop_avoid (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP₀ : P c₀ iL)
    (hb_eq : inaccCount G c₀ iS = 2) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hvB : v ∈ Bset G c₀ iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c₀ iS) f)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c₀ iS X ≤ Phi G f c' iS X)
    (hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    (hloss_pos : 0 < ∑ x ∈ N_in G (colorClass c₀ X) v,
      (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)))
    (hP_end : ∀ c_end iL_end, IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar.hs.Hcur → Bset G c_end iS = ar.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X)
    (hvf_info : ∀ v_f, v_f_opt = some v_f →
      v_f ∈ Bset G c₀ iS ∧ 2 ≤ (N_in G (colorClass c₀ X) v_f).card ∧ v_f ∉ ar.hs.InH)
    (red : ReductionData G s c₀ iS X)
    (hsub : ar.SubInv red) :
    ∀ x ∈ N_in G (colorClass c₀ X) ar.p_last, x ∉ red.F → degIn G ar.hs.Dcur x ≤ 3 := by
  have hmax := (hfam.valid c₀ iL hP₀).1
  have hnear := hmax.1
  have hb2 : 2 ≤ inaccCount G c₀ iS := by omega
  obtain ⟨c_end, iL_end, hc_near, _, hacc_eq, hc_other, hc_H, hB_end⟩ :=
    ar.extend_ordinary_stop hmin hmax hb2 hno
  obtain ⟨hP_end_c, hX_term_end⟩ := hP_end c_end iL_end hc_near hc_other hc_H hB_end
  have hXacc : X ∈ accClasses G c₀ iS := hacc_eq ▸ hX_term_end.1
  have hXH : X ≠ H := he.hH_ne_X.symm
  have hX_eq : colorClass c_end X = colorClass c₀ X := hc_other X (Finset.mem_erase.mpr ⟨hXH, hXacc⟩)
  have hb_end : inaccCount G c_end iS = 2 := by unfold inaccCount inaccClasses; rw [hacc_eq]; exact hb_eq
  have hclean0_Dcur : CleanOn G ar.hs.Dcur 2 := by
    have h1 := (ar.ordinary_stop_props_avoid hmin hfam hP₀ hb2 ha2 hclean hvB hf hmin_phi hno hloss_pos hP_end hvf_info).2
    rw [hb_eq] at h1; exact h1
  -- Show `v` survives `red.steps` (`v ∈ red.D_fin`, `∀ st ∈ red.steps, v ∉ st.clique`)!
  have hv_surv : v ∈ red.D_fin ∧ ∀ st ∈ red.steps, v ∉ st.clique := by
    have hex_pos : ∃ x ∈ N_in G (colorClass c₀ X) v,
        0 < f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1) := by
      by_contra hall; push Not at hall
      have hle : ∑ x ∈ N_in G (colorClass c₀ X) v,
          (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)) ≤ 0 :=
        Finset.sum_nonpos hall
      linarith
    rcases hex_pos with ⟨x, hxN, hx_pos⟩
    have hxX : x ∈ colorClass c₀ X := (mem_N_in.mp hxN).2
    have hdeg_ge4 : 4 ≤ degIn G (Bset G c₀ iS) x := by
      by_contra hlt; push Not at hlt
      have h1 : f x (degIn G (Bset G c₀ iS) x) = 0 := hf.2.2 x _ (by omega)
      have h2 : f x (degIn G (Bset G c₀ iS) x - 1) = 0 := hf.2.2 x _ (by omega)
      linarith
    exact root_survives_reduction red hvB ⟨x, red.hF_sub (red.hge_b2_mem_F x hxX (by omega)), (mem_N_in.mp hxN).1⟩
  -- Define substitution predicate `IsSub k` and replacement pair `T_rep k` for each `k < red.steps.length`!
  let IsSub : ∀ (k : ℕ), k < red.steps.length → Prop := fun k hk =>
    ∃ rp ∈ ar.prev, ∃ u_keep : V,
      let st := red.steps[k]'hk
      st.clique = {rp.u_next, u_keep} ∧ rp.u_next ≠ u_keep ∧
      G.Adj rp.p_ins u_keep ∧ st.portEdge = none ∧
      N_in G (Bset G c₀ iS) rp.u_next = {u_keep} ∧
      N_in G (colorClass c₀ X) rp.p_ins = {st.center} ∧
      N_in G (colorClass c₀ X) u_keep = {st.center} ∧
      rp.Q = {rp.p_ins, rp.u_next, u_keep}
  let T_rep : ∀ (k : ℕ), k < red.steps.length → Finset V := fun k hk =>
    if h : IsSub k hk then {h.choose.p_ins, h.choose_spec.2.choose}
    else (red.steps[k]'hk).clique
  -- Key properties of `T_rep k hk`!
  have hT_props : ∀ (k : ℕ) (hk : k < red.steps.length),
      let st := red.steps[k]'hk
      (T_rep k hk).card = 2 ∧
      T_rep k hk ⊆ ar.hs.Dcur ∧
      (∀ w ∈ T_rep k hk, N_in G (colorClass c₀ X) w = {st.center} ∨ (¬ IsSub k hk ∧ w ∈ st.clique)) ∧
      (∀ w ∈ T_rep k hk, w ∈ Bset G c₀ iS → w ∈ st.clique) ∧
      (IsSub k hk → st.portEdge = none ∧ ∀ a ∈ T_rep k hk, ∀ b' ∈ T_rep k hk, a ≠ b' → G.Adj a b') := by
    intro k hk st
    have hst_inv := (trace_invariants red.hsteps_props).2.2.1 st (List.getElem_mem hk)
    by_cases hS : IsSub k hk
    · set rp := hS.choose
      have hrp : rp ∈ ar.prev := hS.choose_spec.1
      set u_keep := hS.choose_spec.2.choose
      rcases hS.choose_spec.2.choose_spec with ⟨hcl_eq, hne_uk, hpu_adj, hpe_none, _, hp_soloX, hu_soloX, hQ_eq⟩
      have hT_eq : T_rep k hk = {rp.p_ins, u_keep} := by dsimp only [T_rep, rp, u_keep]; simp only [hS, ↓reduceDIte]
      have hp_ne_uk : rp.p_ins ≠ u_keep := hpu_adj.ne
      have hp_D : rp.p_ins ∈ ar.hs.Dcur :=
        Finset.mem_union.mpr (Or.inr ((ar.hOut_eq rp.p_ins).mpr (Or.inr ⟨rp, hrp, rfl⟩)))
      have huk_D : u_keep ∈ ar.hs.Dcur := by
        have h1 : u_keep ∈ rp.Q.erase rp.u_next :=
          Finset.mem_erase.mpr ⟨hne_uk.symm, by rw [hQ_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))))⟩
        exact (Finset.mem_erase.mp ((ar.hprev_props rp hrp).2.2.2.2.2.2.2.1 h1)).2
      refine ⟨by rw [hT_eq, Finset.card_pair hp_ne_uk], ?_, ?_, ?_, fun _ => ⟨hpe_none, ?_⟩⟩
      · rw [hT_eq]; exact Finset.insert_subset_iff.mpr ⟨hp_D, Finset.singleton_subset_iff.mpr huk_D⟩
      · intro w hw; rw [hT_eq] at hw
        rcases Finset.mem_insert.mp hw with rfl | h2
        · exact Or.inl hp_soloX
        · rw [Finset.mem_singleton.mp h2]; exact Or.inl hu_soloX
      · intro w hw hwB; rw [hT_eq] at hw
        rcases Finset.mem_insert.mp hw with rfl | h2
        · exfalso; exact Finset.disjoint_left.mp (HelperState.disj_H0_B0 (G := G) he.hH_acc)
            (ar.hs.hOut_sub ((ar.hOut_eq rp.p_ins).mpr (Or.inr ⟨rp, hrp, rfl⟩))) hwB
        · rw [Finset.mem_singleton.mp h2, hcl_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
      · intro a ha b' hb' hab; rw [hT_eq] at ha hb'
        rcases Finset.mem_insert.mp ha with rfl | ha2 <;> rcases Finset.mem_insert.mp hb' with rfl | hb2
        · exact False.elim (hab rfl)
        · rw [Finset.mem_singleton.mp hb2]; exact hpu_adj
        · rw [Finset.mem_singleton.mp ha2]; exact hpu_adj.symm
        · exact False.elim (hab ((Finset.mem_singleton.mp ha2).trans (Finset.mem_singleton.mp hb2).symm))
    · have hT_eq : T_rep k hk = st.clique := by dsimp only [T_rep, st]; simp only [hS, ↓reduceDIte]
      have hcl_card : st.clique.card = 2 := by rw [hst_inv.2.2.2.2.1, hb_eq]
      have hcl_sub_D : st.clique ⊆ ar.hs.Dcur := by
        intro w hw
        have hwB : w ∈ Bset G c₀ iS := hst_inv.2.2.2.2.2.1 hw
        refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hwB, fun hwIn => ?_⟩))
        have hw_nv : w ≠ v := fun h => hv_surv.2 st (List.getElem_mem hk) (h ▸ hw)
        rcases ar.hdep_chain.2.2 w hwIn hw_nv with ⟨rp, hrp, rfl⟩
        have hmem_Qer : rp.u_next ∈ rp.Q.erase rp.p_ins :=
          Finset.mem_erase.mpr ⟨(ar.hprev_props rp hrp).2.2.2.1.ne.symm, (ar.hprev_props rp hrp).2.2.1⟩
        rcases hsub rp hrp with hdisj | ⟨k', hk', u_keep', hcl', hne', hpu', hpe', hNB', hpX', huX', hQ'⟩
        · exact Finset.disjoint_left.mp (hdisj st (List.getElem_mem hk)) hmem_Qer hw
        · have hkk' : k = k' := by
            by_contra hne
            exact Finset.disjoint_left.mp (trace_steps_disjoint red.hsteps_props hk hk' hne).1 hw
              (by rw [hcl']; simp)
          subst k'
          exact hS ⟨rp, hrp, u_keep', hcl', hne', hpu', hpe', hNB', hpX', huX', hQ'⟩
      refine ⟨by rw [hT_eq]; exact hcl_card, by rw [hT_eq]; exact hcl_sub_D,
        fun w hw => Or.inr ⟨hS, hT_eq ▸ hw⟩, fun w hw _ => hT_eq ▸ hw, fun h => False.elim (hS h)⟩
  -- Pairwise disjointness of `T_rep k₁` and `T_rep k₂` for `k₁ ≠ k₂`!
  have hT_disj : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < red.steps.length) (hk₂ : k₂ < red.steps.length),
      k₁ ≠ k₂ → Disjoint (T_rep k₁ hk₁) (T_rep k₂ hk₂) := by
    intro k₁ k₂ hk₁ hk₂ hne
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    by_cases hwB : w ∈ Bset G c₀ iS
    · exact Finset.disjoint_left.mp (trace_steps_disjoint red.hsteps_props hk₁ hk₂ hne).1
        ((hT_props k₁ hk₁).2.2.2.1 w hw₁ hwB) ((hT_props k₂ hk₂).2.2.2.1 w hw₂ hwB)
    · -- `w ∉ B₀`: then BOTH `k₁` and `k₂` must be substituted with `w = rp₁.p_ins = rp₂.p_ins`!
      have hS₁ : IsSub k₁ hk₁ := by
        by_contra hn
        have h1 : w ∈ (red.steps[k₁]'hk₁).clique := by dsimp only [T_rep] at hw₁; simp only [hn, ↓reduceDIte] at hw₁; exact hw₁
        exact hwB ((trace_invariants red.hsteps_props).2.2.1 _ (List.getElem_mem hk₁) |>.2.2.2.2.2.1 h1)
      have hS₂ : IsSub k₂ hk₂ := by
        by_contra hn
        have h2 : w ∈ (red.steps[k₂]'hk₂).clique := by dsimp only [T_rep] at hw₂; simp only [hn, ↓reduceDIte] at hw₂; exact hw₂
        exact hwB ((trace_invariants red.hsteps_props).2.2.1 _ (List.getElem_mem hk₂) |>.2.2.2.2.2.1 h2)
      set rp₁ := hS₁.choose; set u₁ := hS₁.choose_spec.2.choose
      set rp₂ := hS₂.choose; set u₂ := hS₂.choose_spec.2.choose
      have hcl₁ := hS₁.choose_spec.2.choose_spec.1
      have hcl₂ := hS₂.choose_spec.2.choose_spec.1
      have hT₁ : T_rep k₁ hk₁ = {rp₁.p_ins, u₁} := by dsimp only [T_rep, rp₁, u₁]; simp only [hS₁, ↓reduceDIte]
      have hT₂ : T_rep k₂ hk₂ = {rp₂.p_ins, u₂} := by dsimp only [T_rep, rp₂, u₂]; simp only [hS₂, ↓reduceDIte]
      rw [hT₁] at hw₁; rw [hT₂] at hw₂
      have hu₁B : u₁ ∈ Bset G c₀ iS :=
        (trace_invariants red.hsteps_props).2.2.1 _ (List.getElem_mem hk₁) |>.2.2.2.2.2.1
          (by rw [hcl₁]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
      have hu₂B : u₂ ∈ Bset G c₀ iS :=
        (trace_invariants red.hsteps_props).2.2.1 _ (List.getElem_mem hk₂) |>.2.2.2.2.2.1
          (by rw [hcl₂]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
      have hw1 : w = rp₁.p_ins := (Finset.mem_insert.mp hw₁).resolve_right (fun h => hwB ((Finset.mem_singleton.mp h) ▸ hu₁B))
      have hw2 : w = rp₂.p_ins := (Finset.mem_insert.mp hw₂).resolve_right (fun h => hwB ((Finset.mem_singleton.mp h) ▸ hu₂B))
      have hrp_eq : rp₁ = rp₂ := by
        have hdisj_or := List.pairwise_iff_getElem.mp ar.hprev_nodup
        obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp hS₁.choose_spec.1
        obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp hS₂.choose_spec.1
        have hmem1 : w ∈ (ar.prev[i₁]'hi₁).Q := hget₁.symm ▸ (hw1 ▸ (ar.hprev_props rp₁ hS₁.choose_spec.1).2.1)
        have hmem2 : w ∈ (ar.prev[i₂]'hi₂).Q := hget₂.symm ▸ (hw2 ▸ (ar.hprev_props rp₂ hS₂.choose_spec.1).2.1)
        have hi_eq : i₁ = i₂ := by
          by_contra hne_i
          rcases lt_or_gt_of_ne hne_i with hlt | hgt
          · exact Finset.disjoint_left.mp (hdisj_or i₁ i₂ hi₁ hi₂ hlt) hmem1 hmem2
          · exact Finset.disjoint_left.mp (hdisj_or i₂ i₁ hi₂ hi₁ hgt) hmem2 hmem1
        subst hi_eq; exact hget₁.symm.trans hget₂
      have hu_in_cl1 : rp₁.u_next ∈ (red.steps[k₁]'hk₁).clique := by rw [hcl₁]; exact Finset.mem_insert_self _ _
      have hu_in_cl2 : rp₁.u_next ∈ (red.steps[k₂]'hk₂).clique := by rw [hcl₂, hrp_eq]; exact Finset.mem_insert_self _ _
      exact Finset.disjoint_left.mp (trace_steps_disjoint red.hsteps_props hk₁ hk₂ hne).1 hu_in_cl1 hu_in_cl2
  -- Main replay induction over `j ≤ red.steps.length`!
  have hreplay : ∀ (j : ℕ) (hj : j ≤ red.steps.length),
      ∀ (Cj Dj : Finset V) (Hj : SimpleGraph V) (Rj : Finset V),
        Trace G r (inaccCount G c₀ iS) (marks G c₀ iS X) (colorClass c₀ X) (Bset G c₀ iS)
          (red.steps.take j) Cj Dj Hj Rj →
        ∃ (D' : Finset V) (H' : SimpleGraph V),
          D' ⊆ ar.hs.Dcur ∧
          (∀ (m : ℕ) (hm : m < red.steps.length), (m < j → Disjoint (T_rep m hm) D') ∧ (j ≤ m → T_rep m hm ⊆ D')) ∧
          (∀ w ∈ ar.hs.Dcur, (∀ (m : ℕ) (hm : m < j), w ∉ T_rep m (lt_of_lt_of_le hm hj)) → w ∈ D') ∧
          D'.card = 2 * (s - j) + 1 ∧
          Cj.card = s - j ∧
          j ≤ s ∧
          G ≤ H' ∧
          (∀ x ∈ colorClass c₀ X, ∀ y, H'.Adj x y ↔ G.Adj x y) ∧
          (∀ a ∈ Dj ∩ D', ∀ b' ∈ Dj ∩ D', Hj.Adj a b' → H'.Adj a b') ∧
          (∃ f2 : V → Fin 2, ProperOn H' D' f2) ∧
          (∀ z ∈ D', (degIn H' D' z : ℤ) + (degIn G Cj z : ℤ) ≤ 3 + epsInt G r z) ∧
          (∀ z ∈ D', 1 ≤ degIn G Cj z) ∧
          (∀ a ∈ D', ∀ b' ∈ D', H'.Adj a b' → epsInt G r a + epsInt G r b' ≤ 0) ∧
          CleanOn H' D' 2 ∧
          ReplayLifts G H' (colorClass c_end X) (Bset G c_end iS) Cj D' s (s - j) (palette G c_end iS X) ∧
          (∀ (m : ℕ) (hm : m < j),
            ¬ IsMovable G c_end iS (red.steps[m]'(lt_of_lt_of_le hm hj)).center ∧
            degIn G ar.hs.Dcur (red.steps[m]'(lt_of_lt_of_le hm hj)).center ≤ 3) := by
    intro j
    induction j with
    | zero =>
      intro _ Cj Dj Hj Rj htr0
      simp only [List.take_zero] at htr0
      rcases trace_unique htr0 Trace.start with ⟨hC0, hD0, hH0⟩
      subst Cj; subst Dj; subst Hj
      have hcardX : (colorClass c₀ X).card = s := by
        have hXS : X ≠ iS := hX_term_end.2.1
        have hXL : X ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hmin.hfail)).2 (h ▸ hXacc)
        exact hnear.2.2.2.2 X hXS hXL
      have hcardD : ar.hs.Dcur.card = 2 * s + 1 := by
        rw [ar.hs.card_Dcur]; have := (card_Aset_and_Bset hnear hmin.hfail).2; rw [hb_eq] at this; exact this
      have hcol2_0 : ∃ f2 : V → Fin 2, ProperOn G ar.hs.Dcur f2 := by
        let eB : inaccClasses G c_end iS ≃ Fin 2 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hb_end)
        refine ⟨fun z => if hz : c_end z ∈ inaccClasses G c_end iS then eB ⟨c_end z, hz⟩ else 0, fun a ha b' hb' hab hEq => ?_⟩
        have haI : c_end a ∈ inaccClasses G c_end iS := (Finset.mem_filter.mp (show a ∈ Bset G c_end iS by rw [hB_end]; exact ha)).2
        have hbI : c_end b' ∈ inaccClasses G c_end iS := (Finset.mem_filter.mp (show b' ∈ Bset G c_end iS by rw [hB_end]; exact hb')).2
        simp only [haI, hbI, ↓reduceDIte] at hEq
        exact hc_near.2.1 a b' hab (congrArg Subtype.val (eB.injective hEq))
      have hclean0 : CleanOn G ar.hs.Dcur 2 := hclean0_Dcur
      refine ⟨ar.hs.Dcur, G, Finset.Subset.refl _,
        fun m hm => ⟨fun h => False.elim (Nat.not_lt_zero _ h), fun _ => (hT_props m hm).2.1⟩,
        fun w hw _ => hw, hcardD, hcardX, Nat.zero_le s, le_refl _, fun _ _ _ => Iff.rfl,
        fun _ _ _ _ h => h, hcol2_0,
        fun z hz => by
          have h1 := degIn_B_add_X_le_three_add_eps hc_near hb_end hX_term_end.1 (hB_end.symm ▸ hz)
          rw [hB_end, hX_eq] at h1; convert h1,
        fun z hz => by
          rcases Bset_meets_acc (hB_end.symm ▸ hz) hX_term_end.1 with ⟨q, hqX, hzq⟩
          exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hzq, hX_eq ▸ hqX⟩⟩,
        fun a _ b' _ hab => epsInt_add_le_zero hmin.hadm.1 hab,
        hclean0,
        fun E _ f hf_prop => ⟨f, by rwa [hX_eq, hB_end], fun _ _ => rfl, fun _ hp hp' => False.elim (hp' (by rwa [hX_eq, hB_end] at hp)),
          fun i _ => by rw [hX_eq, hB_end, Nat.sub_zero]⟩,
        fun _ hm => False.elim (Nat.not_lt_zero _ hm)⟩
    | succ j ih =>
      intro hj_succ Cnext Dnext Hnext Rnext htr_next
      have hj_lt : j < red.steps.length := Nat.lt_of_succ_le hj_succ
      have hj_le : j ≤ red.steps.length := Nat.le_of_lt hj_lt
      rcases trace_step_at red.hsteps_props hj_lt with ⟨Cj, Dj, Hj, Hn, _, _, Rj, htr_j, hstep_j⟩
      -- Match `(Cnext, Dnext, Hnext)` with the `snoc` of `htr_j` and `hstep_j`!
      have htake_eq : red.steps.take (j + 1) = red.steps.take j ++ [red.steps[j]'hj_lt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt]; rfl
      rw [htake_eq] at htr_next
      have htr_snoc := Trace.snoc htr_j hstep_j
      rcases trace_unique htr_next htr_snoc with ⟨hCnext_eq, hDnext_eq, hHnext_eq⟩
      subst Cnext; subst Dnext; subst Hnext
      rcases ih hj_le Cj Dj Hj Rj htr_j with
        ⟨D', H', hD'_sub, hT_loc, hD'_mem, hcardD', hcardCj, hj_le_s, hG_le_H', hH'_X,
         hEdge_sub, hcol2, hdeg_bd, hcontact_j, hsign_j, hclean_j, hlift_j, hprev_deg⟩
      let st := red.steps[j]'hj_lt
      let Tj := T_rep j hj_lt
      have hst_inv := (trace_invariants red.hsteps_props).2.2.1 st (List.getElem_mem hj_lt)
      have hc_Cj : st.center ∈ Cj := hstep_j.cut.center
      have hc_reg : IsRegular G r st.center := hstep_j.cut.regular
      have hc_nl : ¬ IsLarge G r st.center := by unfold IsRegular at hc_reg; unfold IsLarge; omega
      have hTj_card : Tj.card = 2 := (hT_props j hj_lt).1
      have hTj_sub : Tj ⊆ D' := (hT_loc j hj_lt).2 (le_refl j)
      have hj_lt_s : j < s := by
        have hpos : 0 < Cj.card := Finset.card_pos.mpr ⟨st.center, hc_Cj⟩
        omega
      -- Every `t ∈ Tj` has `N_in G Cj t = {st.center}`!
      have hTj_solo : ∀ t ∈ Tj, N_in G Cj t = {st.center} := by
        intro t ht
        rcases (hT_props j hj_lt).2.2.1 t ht with hX0 | ⟨_, ht_cl⟩
        · ext q; simp only [mem_N_in, Finset.mem_singleton]
          refine ⟨fun ⟨hadj, hqC⟩ => Finset.mem_singleton.mp (hX0 ▸ mem_N_in.mpr ⟨hadj, (trace_invariants htr_j).1 hqC⟩),
            fun hEq => hEq ▸ ⟨(mem_N_in.mp (by rw [hX0]; exact Finset.mem_singleton_self _)).1, hc_Cj⟩⟩
        · exact hstep_j.cut.solo t ht_cl
      -- The two distinct vertices `t₁ ≠ t₂` of `Tj` are ADJACENT in `H'`!
      have hTj_clique : ∀ a ∈ Tj, ∀ b' ∈ Tj, a ≠ b' → H'.Adj a b' := by
        intro a ha b' hb' hab
        by_cases hS : IsSub j hj_lt
        · exact hG_le_H' (((hT_props j hj_lt).2.2.2.2 hS).2 a ha b' hb' hab)
        · have ha_cl : a ∈ st.clique := by dsimp only [Tj, T_rep] at ha; simp only [hS, ↓reduceDIte] at ha; exact ha
          have hb_cl : b' ∈ st.clique := by dsimp only [Tj, T_rep] at hb'; simp only [hS, ↓reduceDIte] at hb'; exact hb'
          exact hEdge_sub a (Finset.mem_inter.mpr ⟨hstep_j.cut.sub ha_cl, hTj_sub ha⟩)
            b' (Finset.mem_inter.mpr ⟨hstep_j.cut.sub hb_cl, hTj_sub hb'⟩)
            (hstep_j.cut.clique a ha_cl b' hb_cl hab)
      -- Every `z ∈ D'` satisfies `(degIn H' D' z : ℤ) ≤ 2 + epsInt G r z` (hence `OreOn H' D' 2`)!
      have hdeg_D'_bd : ∀ z ∈ D', (degIn H' D' z : ℤ) ≤ 2 + epsInt G r z := fun z hz => by
        have h1 := hdeg_bd z hz; have h2 := hcontact_j z hz; omega
      have hore_j : OreOn H' D' 2 := ore_of_bound hdeg_D'_bd hsign_j
      -- Step 1: `st.center` is IMMOVABLE in `c_end` (otherwise export `st.center` + insert `t₁ ∈ Tj`!),
      -- hence `degIn G ar.hs.Dcur st.center ≤ 3`!
      have hc_immov_end : ¬ IsMovable G c_end iS st.center := by
        intro hc_mov
        obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < Tj.card)
        have ht₁_miss : Misses G (Cj.erase st.center) t₁ := fun q hq hadj => by
          have hm : q ∈ N_in G Cj t₁ := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hq).2⟩
          rw [hTj_solo t₁ ht₁] at hm; exact (Finset.mem_erase.mp hq).1 (Finset.mem_singleton.mp hm)
        exact replay_export_solo_false hmin hc_near hb_end hX_term_end
          (fun z hz => hX_eq.symm ▸ (trace_invariants htr_j).1 hz)
          (fun z hz => hB_end.symm ▸ hD'_sub hz) hcardCj hcardD'
          (fun x hx y => hH'_X x (hX_eq ▸ hx) y) hcol2 hore_j hclean_j hlift_j
          hc_Cj hc_mov (hTj_sub ht₁) ht₁_miss
      have hc_deg_le3 : degIn G ar.hs.Dcur st.center ≤ 3 := by
        have h1 := degIn_B_le_three_of_immov_end hc_near hb_end hX_term_end.1
          (hX_eq.symm ▸ hst_inv.1) hc_nl hc_immov_end
        rwa [hB_end] at h1
      -- Step 2: Check `OnePort` on `insert st.center Tj` into `D' \ Tj`, and build `H'_next`!
      have hTj_eps_le0 : ∀ t ∈ Tj, epsInt G r t ≤ 0 := fun t ht => by
        have hadj : G.Adj t st.center := solo_edge (hTj_solo t ht)
        have h1 := epsInt_add_le_zero hmin.hadm.1 hadj
        have h2 : epsInt G r st.center = 0 := epsInt_eq_zero_iff.mpr hc_reg
        omega
      have hTj_deg_le1 : ∀ t ∈ Tj, degIn H' (D' \ Tj) t ≤ 1 := by
        intro t ht
        obtain ⟨t', ht'⟩ := Finset.card_pos.mp (show 0 < (Tj.erase t).card by
          have := Finset.card_erase_add_one ht; omega)
        have ht'_ne : t' ≠ t := (Finset.mem_erase.mp ht').1
        have ht'_Tj : t' ∈ Tj := (Finset.mem_erase.mp ht').2
        have hdeg_T : 1 ≤ degIn H' Tj t :=
          Finset.card_pos.mpr ⟨t', mem_N_in.mpr ⟨hTj_clique t ht t' ht'_Tj ht'_ne.symm, ht'_Tj⟩⟩
        have hsplit := split_deg (H := H') hTj_sub t
        have hbd := hdeg_D'_bd t (hTj_sub ht)
        have heps := hTj_eps_le0 t ht
        omega
      have hc_deg_sdiff : degIn H' (D' \ Tj) st.center ≤ 1 := by
        have hG_eq : degIn H' (D' \ Tj) st.center = degIn G (D' \ Tj) st.center := by
          unfold degIn; congr 1; ext q; simp only [mem_N_in, hH'_X st.center hst_inv.1 q]
        rw [hG_eq]
        have hTj_in_N : Tj ⊆ N_in G ar.hs.Dcur st.center := fun t ht =>
          mem_N_in.mpr ⟨(solo_edge (hTj_solo t ht)).symm, hD'_sub (hTj_sub ht)⟩
        have hsdiff_sub : N_in G (D' \ Tj) st.center ⊆ N_in G ar.hs.Dcur st.center \ Tj := fun q hq =>
          Finset.mem_sdiff.mpr ⟨mem_N_in.mpr ⟨(mem_N_in.mp hq).1, hD'_sub (Finset.mem_sdiff.mp (mem_N_in.mp hq).2).1⟩,
            (Finset.mem_sdiff.mp (mem_N_in.mp hq).2).2⟩
        have hle := Finset.card_le_card hsdiff_sub
        have hsc := Finset.card_sdiff_add_card_eq_card hTj_in_N
        unfold degIn at hc_deg_le3 ⊢; omega
      have hone_port : OnePort (Boundary H' (D' \ Tj)) (insert st.center Tj) := by
        intro t ht p₁ p₂ hp₁ hp₂
        rcases Finset.mem_insert.mp ht with rfl | htT
        · exact Finset.card_le_one.mp hc_deg_sdiff p₁ (mem_N_in.mpr ⟨hp₁.1, hp₁.2⟩) p₂ (mem_N_in.mpr ⟨hp₂.1, hp₂.2⟩)
        · exact Finset.card_le_one.mp (hTj_deg_le1 t htT) p₁ (mem_N_in.mpr ⟨hp₁.1, hp₁.2⟩) p₂ (mem_N_in.mpr ⟨hp₂.1, hp₂.2⟩)
      have hport_bounds : PortBounds H' D' Tj 2 (epsInt G r) := by
        refine ⟨hTj_sub, hdeg_D'_bd, hsign_j, fun t ht p hp htp => ?_⟩
        -- `t ∈ Tj` has a port `p ∈ D' \ Tj` AND its partner `t' ∈ Tj`, so `degIn H' D' t ≥ 2`, forcing `epsInt G r t = 0`!
        obtain ⟨t', ht'⟩ := Finset.card_pos.mp (show 0 < (Tj.erase t).card by
          have := Finset.card_erase_add_one ht; omega)
        have hdeg_T : 1 ≤ degIn H' Tj t :=
          Finset.card_pos.mpr ⟨t', mem_N_in.mpr ⟨hTj_clique t ht t' (Finset.mem_erase.mp ht').2 (Finset.mem_erase.mp ht').1.symm,
            (Finset.mem_erase.mp ht').2⟩⟩
        have hdeg_s : 1 ≤ degIn H' (D' \ Tj) t := Finset.card_pos.mpr ⟨p, mem_N_in.mpr ⟨htp, hp⟩⟩
        have hsplit := split_deg (H := H') hTj_sub t
        have hbd := hdeg_D'_bd t (hTj_sub ht)
        have heps := hTj_eps_le0 t ht
        have heps0 : epsInt G r t = 0 := by omega
        have hsg := hsign_j t (hTj_sub ht) p (Finset.mem_sdiff.mp hp).1 htp
        omega
      -- Choose `H'_next`: if BOTH vertices of `Tj` have ports in `D' \ Tj`, join them; else keep `H'`!
      rcases hcol2 with ⟨f2, hf2_prop⟩
      have hTj_eq_of_pe : st.portEdge ≠ none → Tj = st.clique := fun hne => by
        have hnotSub : ¬ IsSub j hj_lt := fun hS => hne ((hT_props j hj_lt).2.2.2.2 hS).1
        dsimp only [Tj, T_rep]; simp only [hnotSub, ↓reduceDIte]; rfl
      have hstep_j' : Step G r 2 (marks G c₀ iS X) Cj Dj Hj Hn st.center st.clique st.portEdge := by
        rw [← hb_eq]; exact hstep_j
      rcases replay_step_graph hX_term_end hX_eq hB_end hstep_j'
          hD'_sub hTj_card hTj_sub hTj_clique hTj_eq_of_pe hH'_X hEdge_sub hf2_prop
          hsign_j hore_j hclean_j hone_port hport_bounds with
        ⟨H'_n, hH'_le_n, hHn_X, hEdge_n, hf2_n, hnoninc_n, hsign_n, hclean_n, hnoCom_n⟩
      -- Step 3: Extend `ReplayLifts` from `j` to `j + 1` via `lift_clique_step`!
      have hcardD'_n : (D' \ Tj).card = 2 * (s - (j + 1)) + 1 := by
        have := Finset.card_sdiff_add_card_eq_card hTj_sub; omega
      have hcardC_n : (Cj.erase st.center).card = s - (j + 1) := by
        have := Finset.card_erase_add_one hc_Cj; omega
      have hdisj_CD : Disjoint Cj D' := by
        rw [Finset.disjoint_left]; intro z hzC hzD
        have hzB : z ∈ Bset G c_end iS := hB_end.symm ▸ hD'_sub hzD
        have hzX : z ∈ colorClass c_end X := hX_eq.symm ▸ (trace_invariants htr_j).1 hzC
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzB).2).2
          ((Finset.mem_filter.mp hzX).2.symm ▸ hX_term_end.1)
      have hlift_n : ReplayLifts G H'_n (colorClass c_end X) (Bset G c_end iS)
          (Cj.erase st.center) (D' \ Tj) s (s - (j + 1)) (palette G c_end iS X) :=
        replay_step_lift hnear hb_end hX_term_end hj_lt_s (trace_invariants htr_j).1 hc_Cj hst_inv.1
          hdisj_CD hTj_card hTj_sub hTj_solo hH'_X hH'_le_n hone_port hnoCom_n hlift_j
      -- Step 4: Prove `∀ z ∈ D' \ Tj, 1 ≤ degIn G (Cj.erase st.center) z` (no lost last contact)!
      have hdeg_bd_n : ∀ z ∈ D' \ Tj, (degIn H'_n (D' \ Tj) z : ℤ) + (degIn G (Cj.erase st.center) z : ℤ) ≤ 3 + epsInt G r z := by
        intro z hz
        have h1 := hnoninc_n z hz
        have h2 : degIn G (Cj.erase st.center) z ≤ degIn G Cj z :=
          Finset.card_le_card (fun q hq => mem_N_in.mpr ⟨(mem_N_in.mp hq).1, (Finset.mem_erase.mp (mem_N_in.mp hq).2).2⟩)
        have h3 := hdeg_bd z (Finset.mem_sdiff.mp hz).1
        omega
      have hcontact_n : ∀ z ∈ D' \ Tj, 1 ≤ degIn G (Cj.erase st.center) z := by
        intro z hz
        by_contra h0; push Not at h0
        have hz_miss : Misses G (Cj.erase st.center) z := fun q hq hadj => by
          have := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩
          unfold degIn at h0; omega
        -- `c_end` has a movable vertex `m_end ∈ colorClass c_end X = colorClass c₀ X`;
        -- since EVERY earlier deleted center `m < j + 1` is IMMOVABLE in `c_end`, `m_end ∈ Cj.erase st.center`!
        obtain ⟨m_end, hm_Xend, hm_mov_end⟩ := exists_movable_of_acc_ne hX_term_end.1 hX_term_end.2.1
        have hm_X0 : m_end ∈ colorClass c₀ X := hX_eq ▸ hm_Xend
        have hm_not_prev : ∀ st' ∈ red.steps.take (j + 1), m_end ≠ st'.center := by
          intro st' hst' hEq
          obtain ⟨k, hk_len, hget⟩ := List.mem_iff_getElem.mp hst'
          have hk_lt : k < j + 1 := by rw [List.length_take] at hk_len; omega
          have hst'_eq : st' = red.steps[k]'(lt_of_lt_of_le hk_lt hj_succ) := by rw [← hget, List.getElem_take]
          rw [hst'_eq] at hEq
          by_cases hkj : k < j
          · exact (hprev_deg k hkj).1 (hEq ▸ hm_mov_end)
          · have hkeq : k = j := by omega
            subst hkeq; exact hc_immov_end (hEq ▸ hm_mov_end)
        have hmem_tr : ∀ {l' : List (CliqueStep V)} {C' D'' R'' : Finset V} {H'' : SimpleGraph V},
            Trace G r (inaccCount G c₀ iS) (marks G c₀ iS X) (colorClass c₀ X) (Bset G c₀ iS) l' C' D'' H'' R'' →
            ∀ w ∈ colorClass c₀ X, (∀ st' ∈ l', w ≠ st'.center) → w ∈ C' := by
          intro l' C' D'' R'' H'' tr'
          induction tr' with
          | start => intro w hw _; exact hw
          | @snoc _ _ _ _ _ _ _ _ _ i' _ _ _ ih' =>
            intro w hw hne
            exact Finset.mem_erase.mpr ⟨hne _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))),
              ih' w hw (fun st' hst' => hne st' (List.mem_append.mpr (Or.inl hst')))⟩
        have hm_Cn : m_end ∈ Cj.erase st.center := hmem_tr htr_next m_end hm_X0 (htake_eq ▸ hm_not_prev)
        have hore_n : OreOn H'_n (D' \ Tj) 2 := ore_of_bound (fun w hw => by
          have h1 := hnoninc_n w hw; have h2 := hdeg_D'_bd w (Finset.mem_sdiff.mp hw).1; omega) hsign_n
        exact replay_export_solo_false hmin hc_near hb_end hX_term_end
          (fun w hw => hX_eq.symm ▸ (trace_invariants htr_next).1 hw)
          (fun w hw => hB_end.symm ▸ hD'_sub (Finset.mem_sdiff.mp hw).1) hcardC_n hcardD'_n
          (fun x hx y => hHn_X x (hX_eq ▸ hx) y) ⟨f2, hf2_n⟩ hore_n hclean_n hlift_n
          hm_Cn hm_mov_end hz (fun q hq => hz_miss q (Finset.mem_erase.mp hq).2)
      -- Assemble all fields for `j + 1`!
      refine ⟨D' \ Tj, H'_n, Finset.sdiff_subset.trans hD'_sub, ?_, ?_,
        hcardD'_n, hcardC_n, hj_lt_s, hG_le_H'.trans hH'_le_n, hHn_X, hEdge_n,
        ⟨f2, hf2_n⟩, hdeg_bd_n, hcontact_n, hsign_n, hclean_n, hlift_n, ?_⟩
      · intro m hm; constructor
        · intro hlt
          by_cases hmj : m < j
          · exact Disjoint.mono_right Finset.sdiff_subset ((hT_loc m hm).1 hmj)
          · have hmeq : m = j := by omega
            subst hmeq; exact Finset.disjoint_sdiff
        · intro hge
          exact Finset.subset_sdiff.mpr ⟨(hT_loc m hm).2 (by omega), hT_disj hm hj_lt (by omega)⟩
      · intro w hw hnot
        exact Finset.mem_sdiff.mpr ⟨hD'_mem w hw (fun m hm => hnot m (Nat.lt_succ_of_lt hm)),
          hnot j (Nat.lt_succ_self j)⟩
      · intro m hm
        by_cases hmj : m < j
        · exact hprev_deg m hmj
        · have hmeq : m = j := by omega
          subst hmeq; exact ⟨hc_immov_end, hc_deg_le3⟩
  -- Run `hreplay` at `j = red.steps.length`!
  have htr_fin : Trace G r (inaccCount G c₀ iS) (marks G c₀ iS X) (colorClass c₀ X) (Bset G c₀ iS)
      (red.steps.take red.steps.length) red.C_fin red.D_fin red.H_fin red.recorded := by
    rw [List.take_length]; exact red.hsteps_props
  rcases hreplay red.steps.length (le_refl _) red.C_fin red.D_fin red.H_fin red.recorded htr_fin with
    ⟨D'_fin, H'_fin, hD'_sub, _, hD'_mem, hcardD'_fin, hcardC_fin, _, _, hH'_X, _,
     hcol2_fin, hdeg_bd_fin, hcontact_fin, hsign_fin, hclean_fin, hlift_fin, hdel_deg_le3⟩
  -- Now prove `degIn G ar.hs.Dcur x ≤ 3` for EVERY `x ∈ N_in G (colorClass c₀ X) ar.p_last` with `x ∉ red.F`!
  intro x hxN hx_notF
  have hxX : x ∈ colorClass c₀ X := (mem_N_in.mp hxN).2
  by_cases hxC : x ∈ red.C_fin
  · -- Case 2: `x ∈ red.C_fin \ red.F`!
    have hx_sdiff : x ∈ red.C_fin \ red.F := Finset.mem_sdiff.mpr ⟨hxC, hx_notF⟩
    rcases red.hC_sdiff_F x hx_sdiff with ⟨_, hx_nl, hx_degB0⟩
    rw [hb_eq] at hx_degB0
    -- Subcase 2a: `x` hits some intermediate `rp.p_ins` (`rp ∈ ar.prev`) → `ordinary_stop_site_bounds`!
    by_cases hhit_prev : ∃ rp ∈ ar.prev, G.Adj rp.p_ins x
    · rcases hhit_prev with ⟨rp, hrp, hadj⟩
      have h1 := (ar.ordinary_stop_site_bounds hmin hmax hb2 hclean hno hc_near hacc_eq hc_other hB_end hX_term_end ha2 hvB).1
        rp hrp x hxX hadj
      rw [hb_eq] at h1; exact h1
    · push Not at hhit_prev
      -- Subcase 2b: `x` hits some departed payer `u ∈ ar.hs.InH` → `degIn G ar.hs.Dcur x ≤ degIn G B₀ x ≤ 3`!
      by_cases hhit_In : ∃ u ∈ ar.hs.InH, G.Adj u x
      · rcases hhit_In with ⟨u, huIn, hux⟩
        have hsub : N_in G ar.hs.Dcur x ⊆ insert ar.p_last ((N_in G (Bset G c₀ iS) x).erase u) := by
          intro q hq
          rcases Finset.mem_union.mp (mem_N_in.mp hq).2 with hqB | hqOut
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
              ⟨fun hEq => (Finset.mem_sdiff.mp hqB).2 (hEq ▸ huIn),
               mem_N_in.mpr ⟨(mem_N_in.mp hq).1, (Finset.mem_sdiff.mp hqB).1⟩⟩))
          · rcases (ar.hOut_eq q).mp hqOut with rfl | ⟨rp, hrp, rfl⟩
            · exact Finset.mem_insert_self _ _
            · exact False.elim (hhit_prev rp hrp (mem_N_in.mp hq).1.symm)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have her := Finset.card_erase_add_one (mem_N_in.mpr ⟨hux.symm, ar.hs.hIn_sub huIn⟩ : u ∈ N_in G (Bset G c₀ iS) x)
        unfold degIn at hx_degB0 ⊢; omega
      · push Not at hhit_In
        -- Subcase 2c: `x` misses all `ar.hs.InH`, so its residual solo `w_res ∈ red.D_fin` lies in `D'_fin`!
        have hx_pos_s : 0 < degIn G (singles G red.C_fin red.D_fin) x := by
          by_contra h0; push Not at h0
          exact hx_notF (red.hEmpty_sub_F (Finset.mem_filter.mpr ⟨hxC, by omega⟩))
        obtain ⟨w_res, hw_N⟩ := Finset.card_pos.mp hx_pos_s
        rcases (single_at hxC).mp hw_N with ⟨hw_Dfin, hw_solo⟩
        have hw_B0 : w_res ∈ Bset G c₀ iS := (trace_invariants red.hsteps_props).2.1 hw_Dfin
        have hw_notIn : w_res ∉ ar.hs.InH := fun hIn => hhit_In w_res hIn (solo_edge hw_solo)
        have hw_D0 : w_res ∈ ar.hs.Dcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hw_B0, hw_notIn⟩))
        have hw_D'fin : w_res ∈ D'_fin := by
          refine hD'_mem w_res hw_D0 (fun m hm hmemT => ?_)
          have hm_cl : w_res ∈ (red.steps[m]'hm).clique := (hT_props m hm).2.2.2.1 w_res hmemT hw_B0
          exact Finset.disjoint_left.mp
            ((trace_invariants red.hsteps_props).2.2.1 _ (List.getElem_mem hm)).2.2.2.2.2.2 hm_cl hw_Dfin
        have hx_immov_end : ¬ IsMovable G c_end iS x := fun hx_mov => by
          have hore_fin : OreOn H'_fin D'_fin 2 := ore_of_bound (fun w hw => by
            have := hdeg_bd_fin w hw; have := hcontact_fin w hw; omega) hsign_fin
          have hw_miss : Misses G (red.C_fin.erase x) w_res := fun q hq hadj => by
            have hm : q ∈ N_in G red.C_fin w_res := mem_N_in.mpr ⟨hadj, (Finset.mem_erase.mp hq).2⟩
            rw [hw_solo] at hm; exact (Finset.mem_erase.mp hq).1 (Finset.mem_singleton.mp hm)
          exact replay_export_solo_false hmin hc_near hb_end hX_term_end
            (fun w hw => hX_eq.symm ▸ (trace_invariants red.hsteps_props).1 hw)
            (fun w hw => hB_end.symm ▸ hD'_sub hw) hcardC_fin hcardD'_fin
            (fun a ha b' => hH'_X a (hX_eq ▸ ha) b') hcol2_fin hore_fin hclean_fin hlift_fin
            hxC hx_mov hw_D'fin hw_miss
        have h1 := degIn_B_le_three_of_immov_end hc_near hb_end hX_term_end.1
          (hX_eq.symm ▸ hxX) hx_nl hx_immov_end
        rwa [hB_end] at h1
  · -- Case 1: `x ∉ red.C_fin`, so `x = (red.steps[m]).center` for some `m < red.steps.length`!
    have hex_m : ∃ (m : ℕ) (hm : m < red.steps.length), (red.steps[m]'hm).center = x := by
      have hmem_tr : ∀ {l' : List (CliqueStep V)} {C' D'' R'' : Finset V} {H'' : SimpleGraph V},
          Trace G r (inaccCount G c₀ iS) (marks G c₀ iS X) (colorClass c₀ X) (Bset G c₀ iS) l' C' D'' H'' R'' →
          x ∈ colorClass c₀ X → x ∉ C' → ∃ st ∈ l', st.center = x := by
        intro l' C' D'' R'' H'' tr'
        induction tr' with
        | start => intro hx1 hx2; exact False.elim (hx2 hx1)
        | @snoc _ _ _ _ _ _ _ _ _ i' _ _ _ ih' =>
          intro hx1 hx2
          by_cases hxi : x = i'
          · exact ⟨_, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), hxi.symm⟩
          · rcases ih' hx1 (fun h => hx2 (Finset.mem_erase.mpr ⟨hxi, h⟩)) with ⟨st', hst', hEq⟩
            exact ⟨st', List.mem_append.mpr (Or.inl hst'), hEq⟩
      rcases hmem_tr red.hsteps_props hxX hxC with ⟨st', hst', hEq⟩
      obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hst'
      exact ⟨m, hm, (congrArg CliqueStep.center hget).trans hEq⟩
    rcases hex_m with ⟨m, hm, hEq⟩
    rw [← hEq]; exact (hdel_deg_le3 m hm).2

/-- **Section 9.3 Replay Theorem (`replay_ordinary_stop`)**. -/
theorem ActiveRun.replay_ordinary_stop (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (hfam : CleanFamily G r s iS X P) (hP₀ : P c₀ iL)
    (hb_eq : inaccCount G c₀ iS = 2) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hvB : v ∈ Bset G c₀ iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c₀ iS) f)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c₀ iS X ≤ Phi G f c' iS X)
    (hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    (hloss_pos : 0 < ∑ x ∈ N_in G (colorClass c₀ X) v,
      (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)))
    (hP_end : ∀ c_end iL_end, IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar.hs.Hcur → Bset G c_end iS = ar.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X)
    (red : ExhaustiveReduction G s c₀ iS X)
    (hsub : ar.SubInv red.toReductionData) :
    ∀ x ∈ N_in G (colorClass c₀ X) ar.p_last, x ∉ red.F → degIn G ar.hs.Dcur x ≤ 3 :=
  ar.replay_ordinary_stop_avoid hmin hfam.toAvoid hP₀ hb_eq ha2 hclean hvB hf hmin_phi hno
    hloss_pos hP_end (fun _ h => by simp at h) red.toReductionData hsub

end ReplaySection

/-! ## Part 2: Unified `b ≥ 2` Run Driver & Eq. (12) (`run_comparison_cost_ineq`) -/

section UnifiedRunDriver
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r}

private lemma costFn_eq_zero_of_b_ge_three (useMod : Bool) {b k D : ℕ} (hb3 : 3 ≤ b) (hD : D ≤ b + 2) :
    costFn useMod b k D = 0 := by
  have hbne : b ≠ 2 := by omega
  have h1 : (useMod && (b == 2) && (k == 3)) = false := by
    have : (b == 2) = false := beq_false_of_ne hbne
    simp [this]
  unfold costFn; rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte, stdCost]
  split_ifs
  · rfl
  · have hthr : threshold b = b + 2 := by unfold threshold; simp [hbne]
    have hsub : D - threshold b = 0 := by omega
    simp [hsub]

omit [Fintype V] in
private lemma isCostFn_of_costFn (useMod : Bool) {b : ℕ} (hb2 : 2 ≤ b) (k_of : V → ℕ) :
    IsCostFn b (fun x D => costFn useMod b (k_of x) D) :=
  ⟨fun _ D => costFn_nonneg useMod hb2 D,
   fun _ _ _ h => costFn_mono useMod hb2 h,
   fun _ _ hD => costFn_eq_zero_of_le_b_add_one useMod hb2 hD⟩

omit [Fintype V] in
private lemma convex_of_costFn (useMod : Bool) {b : ℕ} (hb2 : 2 ≤ b) (k_of : V → ℕ) :
    ∀ x d, 1 ≤ d →
      costFn useMod b (k_of x) d - costFn useMod b (k_of x) (d - 1) ≤
      costFn useMod b (k_of x) (d + 1) - costFn useMod b (k_of x) d := by
  intro x d hd
  have hne : d ≠ 0 := by omega
  have h1 := lamFn_le_muFn useMod (k := k_of x) hb2 d
  unfold lamFn muFn at h1; simp only [hne, ↓reduceIte] at h1; exact h1

private lemma sum_loss_eq_filter {b : ℕ} (useMod : Bool) (hb2 : 2 ≤ b)
    (k_of : V → ℕ) (red : ReductionData G s c₀ iS X) (hb_eq : inaccCount G c₀ iS = b)
    {v : V} (hvB : v ∈ Bset G c₀ iS) :
    ∑ x ∈ N_in G (colorClass c₀ X) v,
      (costFn useMod b (k_of x) (degIn G (Bset G c₀ iS) x) -
       costFn useMod b (k_of x) (degIn G (Bset G c₀ iS) x - 1)) =
    ∑ x ∈ (N_in G (colorClass c₀ X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
      lamFn useMod b (k_of x) (degIn G (Bset G c₀ iS) x) := by
  have hterm : ∀ x ∈ N_in G (colorClass c₀ X) v,
      costFn useMod b (k_of x) (degIn G (Bset G c₀ iS) x) -
      costFn useMod b (k_of x) (degIn G (Bset G c₀ iS) x - 1) =
      lamFn useMod b (k_of x) (degIn G (Bset G c₀ iS) x) := fun x hx => by
    have hd_pos : 0 < degIn G (Bset G c₀ iS) x :=
      Finset.card_pos.mpr ⟨v, mem_N_in.mpr ⟨(mem_N_in.mp hx).1.symm, hvB⟩⟩
    have hne : degIn G (Bset G c₀ iS) x ≠ 0 := by omega
    unfold lamFn; simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun x hxN hnot => ?_)
  have hnot' : ¬ (x ∈ red.F ∧ 2 ≤ k_of x) := fun h => hnot (Finset.mem_filter.mpr ⟨hxN, h⟩)
  by_cases hxF : x ∈ red.F
  · have hk1 : k_of x ≤ 1 := by by_contra h2; exact hnot' ⟨hxF, by omega⟩
    exact lamFn_eq_zero_of_le_one useMod hk1 _
  · have hdeg_le : degIn G (Bset G c₀ iS) x ≤ b + 1 := by
      by_contra hgt; push Not at hgt
      exact hxF (red.hge_b2_mem_F x (mem_N_in.mp hxN).2 (by omega))
    have hthr : b + 1 ≤ threshold b := by unfold threshold; split_ifs <;> omega
    exact lamFn_eq_zero_of_le_threshold useMod hb2 (hdeg_le.trans hthr)

private lemma sum_gain_eq_filter {b : ℕ} (useMod : Bool)
    (k_of : V → ℕ) (red : ReductionData G s c₀ iS X) (z : V) :
    ∑ x ∈ (N_in G (colorClass c₀ X) z).filter (· ∈ red.F),
      (costFn useMod b (k_of x) (degIn G (Bset G c₀ iS) x + 1) -
       costFn useMod b (k_of x) (degIn G (Bset G c₀ iS) x)) =
    ∑ x ∈ (N_in G (colorClass c₀ X) z).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
      muFn useMod b (k_of x) (degIn G (Bset G c₀ iS) x) := by
  have hsub : (N_in G (colorClass c₀ X) z).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x) ⊆
      (N_in G (colorClass c₀ X) z).filter (· ∈ red.F) :=
    fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  symm
  refine Finset.sum_subset hsub (fun x hx hnot => ?_)
  have hxF : x ∈ red.F := (Finset.mem_filter.mp hx).2
  have hk1 : k_of x ≤ 1 := by
    by_contra h2; push Not at h2
    exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hxF, h2⟩)
  exact muFn_eq_zero_of_le_one useMod hk1 _

/-- Completed exchange run outcome (either an ordinary stop for any `b ≥ 2`, or a `b = 2` triangle stop). -/
structure StopOutcome {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r s : ℕ} (c₀ : V → Fin r) (iS X H : Fin r) (v : V)
    (he : HelperExitData G c₀ iS X H v)
    (useMod : Bool) (k_of : V → ℕ) (v_f_opt : Option V) (red : ReductionData G s c₀ iS X) where
  ar : ActiveRun G c₀ iS X H v he
  hloss :
    ∑ x ∈ (N_in G (colorClass c₀ X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
      lamFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) ≤
    ∑ x ∈ (N_in G (colorClass c₀ X) ar.p_last).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
      muFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x)
  hp_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) ar.p_last
  hkind :
    (2 ≤ (N_in G (colorClass c₀ X) ar.p_last).card ∨
      ∃ v_f, v_f_opt = some v_f ∧ G.Adj ar.p_last v_f ∧
        ∃ x₀ ∈ colorClass c₀ X, N_in G (colorClass c₀ X) ar.p_last = {x₀} ∧ IsLarge G r x₀) ∨
    (inaccCount G c₀ iS = 2 ∧ IsRegular G r ar.p_last ∧ (N_in G (colorClass c₀ X) ar.p_last).card = 1 ∧
      ∃ e₁ e₂ : V, e₁ ∈ N_in G (Bset G c₀ iS) ar.p_last ∧ e₂ ∈ N_in G (Bset G c₀ iS) ar.p_last ∧
        G.Adj e₁ e₂ ∧ (N_in G (colorClass c₀ X) e₁).card = 1 ∧ (N_in G (colorClass c₀ X) e₂).card = 1)

/-- Helper: ordinary stop produces a `StopOutcome` (for BOTH `b ≥ 3` via `threshold b = b + 2`
and `b = 2` via `replay_ordinary_stop_avoid`)! -/
private noncomputable def stopOutcome_of_ordinary
    {v : V} {he : HelperExitData G c₀ iS X H v} (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP₀ : P c₀ iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hvB : v ∈ Bset G c₀ iS) (useMod : Bool) (k_of : V → ℕ)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G (fun x D => costFn useMod (inaccCount G c₀ iS) (k_of x) D) c₀ iS X ≤
      Phi G (fun x D => costFn useMod (inaccCount G c₀ iS) (k_of x) D) c' iS X)
    (hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    (red : ReductionData G s c₀ iS X)
    (hloss_pos : 0 < ∑ x ∈ (N_in G (colorClass c₀ X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
      lamFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x))
    (hP_end : ∀ c_end iL_end, IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar.hs.Hcur → Bset G c_end iS = ar.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X)
    (hvf_info : ∀ v_f, v_f_opt = some v_f →
      v_f ∈ Bset G c₀ iS ∧ 2 ≤ (N_in G (colorClass c₀ X) v_f).card ∧ v_f ∉ ar.hs.InH)
    (hsub : inaccCount G c₀ iS = 2 → ar.SubInv red) :
    StopOutcome G c₀ iS X H v he useMod k_of v_f_opt red := by
  let b := inaccCount G c₀ iS
  let f : V → ℕ → ℚ := fun x D => costFn useMod b (k_of x) D
  have hf := isCostFn_of_costFn useMod hb2 k_of
  have hconv := convex_of_costFn useMod hb2 k_of
  have hloss_f_pos : 0 < ∑ x ∈ N_in G (colorClass c₀ X) v,
      (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)) := by
    rw [sum_loss_eq_filter useMod hb2 k_of red rfl hvB]; exact hloss_pos
  have hmax := (hfam.valid c₀ iL hP₀).1
  have hp_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) ar.p_last := by
    obtain ⟨c_end, iL_end, hc_near, _, hacc_eq, hc_other, hc_H, hB_end⟩ :=
      ar.extend_ordinary_stop hmin hmax hb2 hno
    intro Y hY
    have hpB : ar.p_last ∈ Bset G c_end iS := hB_end.symm ▸ Finset.mem_union.mpr (Or.inr ar.hp_last_Out)
    rcases Bset_meets_acc hpB (hacc_eq.symm ▸ (Finset.mem_erase.mp hY).2) with ⟨q, hqY, hpq⟩
    exact ⟨q, hc_other Y hY ▸ hqY, hpq⟩
  have h2X := (ar.ordinary_stop_props_avoid hmin hfam hP₀ hb2 ha2 hclean hvB hf hmin_phi hno hloss_f_pos hP_end hvf_info).1
  have hS_zero : ∀ x ∈ N_in G (colorClass c₀ X) ar.p_last,
      x ∉ (N_in G (colorClass c₀ X) ar.p_last).filter (· ∈ red.F) → f x (degIn G ar.hs.Dcur x) = 0 := by
    obtain ⟨c_end, iL_end, hc_near, _, hacc_eq, hc_other, hc_H, hB_end⟩ :=
      ar.extend_ordinary_stop hmin hmax hb2 hno
    obtain ⟨_, hX_term_end⟩ := hP_end c_end iL_end hc_near hc_other hc_H hB_end
    intro x hxN hx_notS
    have hx_notF : x ∉ red.F := fun hF => hx_notS (Finset.mem_filter.mpr ⟨hxN, hF⟩)
    by_cases hb_eq : b = 2
    · have hle3 := ar.replay_ordinary_stop_avoid hmin hfam hP₀ hb_eq ha2 hclean hvB hf hmin_phi hno
        hloss_f_pos hP_end hvf_info red (hsub hb_eq) x hxN hx_notF
      exact hf.2.2 x _ (by omega)
    · have hb3 : 3 ≤ b := by omega
      have hxX : x ∈ colorClass c₀ X := (mem_N_in.mp hxN).2
      have hdeg0 : degIn G (Bset G c₀ iS) x ≤ b + 1 := by
        by_contra hgt; push Not at hgt; exact hx_notF (red.hge_b2_mem_F x hxX (by omega))
      by_cases hhit_prev : ∃ rp ∈ ar.prev, G.Adj rp.p_ins x
      · rcases hhit_prev with ⟨rp, hrp, hadj⟩
        have h1 := (ar.ordinary_stop_site_bounds hmin hmax hb2 hclean hno hc_near hacc_eq hc_other hB_end hX_term_end ha2 hvB).1
          rp hrp x hxX hadj
        exact hf.2.2 x _ h1
      · push Not at hhit_prev
        have hbd := ((ar.ordinary_stop_site_bounds hmin hmax hb2 hclean hno hc_near hacc_eq hc_other hB_end hX_term_end ha2 hvB).2
          x hxX hhit_prev).2 (mem_N_in.mp hxN).1
        have hle_b2 : degIn G ar.hs.Dcur x ≤ b + 2 := by
          by_cases hvx : G.Adj v x
          · have := hbd.1 hvx; omega
          · have := hbd.2 hvx; omega
        exact costFn_eq_zero_of_b_ge_three useMod hb3 hle_b2
  have hineq := ar.ordinary_stop_cost_ineq_subset_avoid hmin hfam hP₀ hb2 ha2 hclean hvB hf hconv hmin_phi hno hP_end
    ((N_in G (colorClass c₀ X) ar.p_last).filter (· ∈ red.F)) (Finset.filter_subset _ _) hS_zero
  rw [sum_loss_eq_filter useMod hb2 k_of red rfl hvB, sum_gain_eq_filter useMod k_of red ar.p_last] at hineq
  exact ⟨ar, hineq, hp_immov, Or.inl h2X⟩

/-- Helper: drive ANY active run `ar` (satisfying `SubInv` when `b = 2`) to a `StopOutcome`
preserving `ar.prev <+: out.ar.prev`, by strong induction on `(colorClass c₀ H \ ar.hs.OutH).card`! -/
private lemma ActiveRun.run_to_stop
    {v : V} {he : HelperExitData G c₀ iS X H v}
    (hmin : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP₀ : P c₀ iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hX_term : IsTerminal G c₀ iS X)
    (hvB : v ∈ Bset G c₀ iS) (hv_X2 : 2 ≤ (N_in G (colorClass c₀ X) v).card)
    (useMod : Bool) (k_of : V → ℕ)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G (fun x D => costFn useMod (inaccCount G c₀ iS) (k_of x) D) c₀ iS X ≤
      Phi G (fun x D => costFn useMod (inaccCount G c₀ iS) (k_of x) D) c' iS X)
    (red : ReductionData G s c₀ iS X)
    (hloss_pos : 0 < ∑ x ∈ (N_in G (colorClass c₀ X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
      lamFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x))
    (hP_end_all : ∀ (ar' : ActiveRun G c₀ iS X H v he) (c_end : V → Fin r) (iL_end : Fin r),
      IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar'.hs.Hcur → Bset G c_end iS = ar'.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X)
    (hSurv_all : ∀ (ar' : ActiveRun G c₀ iS X H v he), inaccCount G c₀ iS = 2 → ar'.hs.SurvivesXSwap)
    (hP_tri_all : ∀ (ar' : ActiveRun G c₀ iS X H v he) (u_sw c : V) (c_tri : V → Fin r) (iL_tri : Fin r),
      inaccCount G c₀ iS = 2 →
      u_sw ∈ Bset G c₀ iS → IsRegular G r u_sw → c ∈ colorClass c₀ X → ¬ IsMovable G c₀ iS c →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u_sw).card = 1) →
      IsNearColoring G r s c_tri iS iL_tri →
      (∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X, colorClass c_tri Y = colorClass c₀ Y) →
      colorClass c_tri H = ar'.hs.Hcur →
      colorClass c_tri X = insert u_sw ((colorClass c₀ X).erase c) →
      Bset G c_tri iS = insert c (ar'.hs.Dcur.erase u_sw) →
      IsClean G c_tri iS →
      P c_tri iL_tri ∧ IsTerminal G c_tri iS X)
    (hvf_info_all : ∀ (ar' : ActiveRun G c₀ iS X H v he) (v_f : V), v_f_opt = some v_f →
      v_f ∈ Bset G c₀ iS ∧ 2 ≤ (N_in G (colorClass c₀ X) v_f).card ∧ v_f ∉ ar'.hs.InH) :
    ∀ (n : ℕ) (ar : ActiveRun G c₀ iS X H v he),
      (colorClass c₀ H \ ar.hs.OutH).card ≤ n →
      (inaccCount G c₀ iS = 2 → ar.SubInv red) →
      ∃ out : StopOutcome G c₀ iS X H v he useMod k_of v_f_opt red, ar.prev <+: out.ar.prev := by
  intro n
  induction n with
  | zero =>
    intro ar hcard hsub
    have hemp : colorClass c₀ H \ ar.hs.OutH = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
        ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp) := by
      intro C hC
      have hmax := (hfam.valid c₀ iL hP₀).1
      rcases ar.fresh_continuations hmin hmax.1 hb2 hvB hv_X2 C hC with ⟨ht_le, hcnt, hcont⟩
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((N_in G (compFinset G ar.hs.Dcur C) ar.p_last).filter (fun u => ¬ G.Adj u v)).card by omega)
      rcases hcont u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2 with ⟨_, _, _, _, _, p_next, hp_un, _⟩
      rw [hemp] at hp_un; exact Finset.notMem_empty p_next hp_un
    exact ⟨stopOutcome_of_ordinary ar hmin hfam hP₀ hb2 ha2 hclean hvB useMod k_of hmin_phi hno red hloss_pos
      (hP_end_all ar) (hvf_info_all ar) hsub, List.prefix_refl _⟩
  | succ n ih =>
    intro ar hcard hsub
    by_cases hhard : ∃ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
        IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp)
    · rcases hhard with ⟨C, hC⟩
      have hmax := (hfam.valid c₀ iL hP₀).1
      rcases ar.fresh_continuations hmin hmax.1 hb2 hvB hv_X2 C hC with ⟨ht_le, hcnt, hcont⟩
      let Q := compFinset G ar.hs.Dcur C
      -- Helper to advance `ar` by `(u_next, p_next)` and recurse!
      have hadv : ∀ (u_next : V), u_next ∈ N_in G Q ar.p_last → ¬ G.Adj u_next v →
          (inaccCount G c₀ iS = 2 →
            (∀ st ∈ red.steps, Disjoint (Q.erase ar.p_last) st.clique) ∨
            ∃ (k : ℕ) (hk : k < red.steps.length) (u_keep : V),
              let st := red.steps[k]'hk
              st.clique = {u_next, u_keep} ∧ u_next ≠ u_keep ∧
              G.Adj ar.p_last u_keep ∧ st.portEdge = none ∧
              N_in G (Bset G c₀ iS) u_next = {u_keep} ∧
              N_in G (colorClass c₀ X) ar.p_last = {st.center} ∧
              N_in G (colorClass c₀ X) u_keep = {st.center} ∧
              Q = {ar.p_last, u_next, u_keep}) →
          ∃ out : StopOutcome G c₀ iS X H v he useMod k_of v_f_opt red, ar.prev <+: out.ar.prev := by
        intro u_next huN hu_nv hsub_new
        rcases hcont u_next huN hu_nv with ⟨_, _, _, _, _, p_next, hp_un, hu_soloH⟩
        let ar' := ar.advance hmin hmax hb2 hvB hv_X2 C hC huN hu_nv hp_un hu_soloH
        have hOut' : ar'.hs.OutH = insert p_next ar.hs.OutH := rfl
        have hsdiff' : colorClass c₀ H \ ar'.hs.OutH = (colorClass c₀ H \ ar.hs.OutH).erase p_next := by
          rw [hOut']; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        have hcard' : (colorClass c₀ H \ ar'.hs.OutH).card ≤ n := by
          rw [hsdiff']; have := Finset.card_erase_add_one hp_un; omega
        have hsub' : inaccCount G c₀ iS = 2 → ar'.SubInv red := fun hb_eq rp hrp => by
          have hrp' : rp ∈ ar.prev ∨ rp = ⟨ar.u_last, ar.p_last, Q, u_next, p_next⟩ := by
            simpa [ar', ActiveRun.advance] using hrp
          rcases hrp' with hrp_old | rfl
          · exact hsub hb_eq rp hrp_old
          · exact hsub_new hb_eq
        rcases ih ar' hcard' hsub' with ⟨out, hpref⟩
        exact ⟨out, (List.prefix_append ar.prev _).trans hpref⟩
      by_cases hb_eq : inaccCount G c₀ iS = 2
      · by_cases hhit_cl : ∃ st ∈ red.steps, ¬ Disjoint (Q.erase ar.p_last) st.clique
        · -- `b = 2` and `Q \ {ar.p_last}` meets a prescribed pair! Take the earliest one!
          have hloss_f_pos : 0 < ∑ x ∈ N_in G (colorClass c₀ X) v,
              (costFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) -
               costFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x - 1)) := by
            rw [sum_loss_eq_filter useMod hb2 k_of red rfl hvB]; exact hloss_pos
          have hex_pos : ∃ x ∈ N_in G (colorClass c₀ X) v,
              0 < costFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) -
                  costFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x - 1) := by
            by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
          rcases hex_pos with ⟨x₀, hx₀N, hx₀_pos⟩
          have hx₀_deg4 : 4 ≤ degIn G (Bset G c₀ iS) x₀ := by
            by_contra hlt; push Not at hlt
            have h1 := costFn_eq_zero_of_le_b_add_one useMod hb2 (k := k_of x₀) (show degIn G (Bset G c₀ iS) x₀ ≤ inaccCount G c₀ iS + 1 by omega)
            have h2 := costFn_eq_zero_of_le_b_add_one useMod hb2 (k := k_of x₀) (show degIn G (Bset G c₀ iS) x₀ - 1 ≤ inaccCount G c₀ iS + 1 by omega)
            linarith
          have hv_surv := (root_survives_reduction red hvB
            ⟨x₀, red.hF_sub (red.hge_b2_mem_F x₀ (mem_N_in.mp hx₀N).2 (by omega)), (mem_N_in.mp hx₀N).1⟩).2
          have hmeet : ∃ st ∈ red.steps, ∃ w ∈ (compFinset G ar.hs.Dcur C).erase ar.p_last, w ∈ st.clique := by
            rcases hhit_cl with ⟨st, hst, hnd⟩
            rcases Finset.not_disjoint_iff.mp hnd with ⟨w, hw1, hw2⟩
            exact ⟨st, hst, w, hw1, hw2⟩
          rcases earliest_prescribed_pair_on_cycle ar hmin hmax.1 hb_eq red hv_surv C hC hmeet with
            ⟨k, hk, u, u', huu'_ne, hcl_eq, huu'_adj, huP, hu'P, _, _, _, _, _, hmin_k⟩
          by_cases hpc : G.Adj ar.p_last (red.steps[k]'hk).center
          · -- Case A: triangle substitution!
            rcases ar.triangle_substitution_props hmin hmax hb_eq hclean hX_term (hSurv_all ar hb_eq)
                hvB red C hC hk huu'_ne hcl_eq huu'_adj huP hu'P hmin_k hpc with
              ⟨hQ_eq, hpu, hpu', hpe_none, _, u_pick, u_keep, hpair_eq, hpk_ne, hpk_nv, hNB_pk, hpk_N, hp_soloX, hkeep_soloX⟩
            change Q = {ar.p_last, u, u'} at hQ_eq
            refine hadv u_pick hpk_N hpk_nv (fun _ => Or.inr ⟨k, hk, u_keep, hcl_eq.trans hpair_eq.symm,
              hpk_ne, ?_, hpe_none, hNB_pk, hp_soloX, hkeep_soloX, ?_⟩)
            · have h2 : u_keep ∈ ({u, u'} : Finset V) := by rw [← hpair_eq]; simp
              rcases Finset.mem_insert.mp h2 with rfl | h2'
              · exact hpu
              · rw [Finset.mem_singleton.mp h2']; exact hpu'
            · rw [hQ_eq, ← hpair_eq]
          · -- Case B: triangle stop!
            have hf := isCostFn_of_costFn useMod hb2 k_of
            have hconv := convex_of_costFn useMod hb2 k_of
            rcases ar.triangle_extra_interchange hmin hfam hP₀ hb_eq ha2 hclean hX_term (hSurv_all ar hb_eq)
                hvB hf hconv hmin_phi hloss_f_pos (fun u_sw c c_tri iL_tri => hP_tri_all ar u_sw c c_tri iL_tri hb_eq)
                red C hC hk huu'_ne hcl_eq huu'_adj huP hu'P hpc with
              ⟨_, hpu, hpu', huB, hu'B, _, hu_soloX, hu'_soloX, hp_cardX, hineq⟩
            rw [sum_loss_eq_filter useMod hb2 k_of red rfl hvB, sum_gain_eq_filter useMod k_of red ar.p_last] at hineq
            have hp_in_Q := (ar.fresh_hardComp hmin hmax.1 hb2 C hC).1
            have hp_reg := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_in_Q).1
            have hp_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) ar.p_last := fun Y hY => by
              have h1 := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_in_Q).2.2.2.1 Y hY
              obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (N_in G (colorClass c₀ Y) ar.p_last).card)
              exact ⟨q, (mem_N_in.mp hq).2, (mem_N_in.mp hq).1⟩
            exact ⟨⟨ar, hineq, hp_immov, Or.inr ⟨hb_eq, hp_reg, hp_cardX, u, u',
              mem_N_in.mpr ⟨hpu, huB⟩, mem_N_in.mpr ⟨hpu', hu'B⟩, huu'_adj,
              by rw [hu_soloX, Finset.card_singleton], by rw [hu'_soloX, Finset.card_singleton]⟩⟩, List.prefix_refl _⟩
        · push Not at hhit_cl
          have hcnt' : inaccCount G c₀ iS - degIn G (Bset G c₀ iS) v ≤ ((N_in G Q ar.p_last).filter (fun u => ¬ G.Adj u v)).card := hcnt
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((N_in G Q ar.p_last).filter (fun u => ¬ G.Adj u v)).card by omega)
          exact hadv u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2 (fun _ => Or.inl hhit_cl)
      · have hcnt' : inaccCount G c₀ iS - degIn G (Bset G c₀ iS) v ≤ ((N_in G Q ar.p_last).filter (fun u => ¬ G.Adj u v)).card := hcnt
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((N_in G Q ar.p_last).filter (fun u => ¬ G.Adj u v)).card by omega)
        exact hadv u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2 (fun h => False.elim (hb_eq h))
    · push Not at hhard
      exact ⟨stopOutcome_of_ordinary ar hmin hfam hP₀ hb2 ha2 hclean hvB useMod k_of hmin_phi hhard red hloss_pos
        (hP_end_all ar) (hvf_info_all ar) hsub, List.prefix_refl _⟩

/-- Output of running a single `(v, H)` request: either 1 run (`mult = 1` if `t ≥ 1`, or `mult = 2`
if `t = 0` immediate stop at `prev = []`), OR 2 distinct runs (`mult = 1` each) when `t = 0` continues! -/
private inductive HelperRunsData {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r s : ℕ} (c₀ : V → Fin r) (iS X H : Fin r) (v : V)
    (he : HelperExitData G c₀ iS X H v)
    (useMod : Bool) (k_of : V → ℕ) (v_f_opt : Option V) (red : ReductionData G s c₀ iS X)
  | single (out : StopOutcome G c₀ iS X H v he useMod k_of v_f_opt red) (mult : ℕ)
      (hmult_eq : (degIn G (Bset G c₀ iS) v = 0 → mult = 2 ∧ out.ar.prev = []) ∧
        (1 ≤ degIn G (Bset G c₀ iS) v → mult = 1))
  | pair (out₁ out₂ : StopOutcome G c₀ iS X H v he useMod k_of v_f_opt red)
      (hiso : degIn G (Bset G c₀ iS) v = 0)
      (hprev_ne : out₁.ar.prev ≠ out₂.ar.prev)

/-- Build the `HelperRunsData` for a single requested `(v, H)` pair (`t = 0` doubling included!). -/
private lemma build_helper_runs
    {v : V} {he : HelperExitData G c₀ iS X H v}
    (hmin : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP₀ : P c₀ iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hX_term : IsTerminal G c₀ iS X)
    (hvB : v ∈ Bset G c₀ iS) (hv_X2 : 2 ≤ (N_in G (colorClass c₀ X) v).card)
    {p₀ : V} (hv_soloH : N_in G (colorClass c₀ H) v = {p₀})
    (useMod : Bool) (k_of : V → ℕ)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G (fun x D => costFn useMod (inaccCount G c₀ iS) (k_of x) D) c₀ iS X ≤
      Phi G (fun x D => costFn useMod (inaccCount G c₀ iS) (k_of x) D) c' iS X)
    (red : ReductionData G s c₀ iS X)
    (hloss_pos : 0 < ∑ x ∈ (N_in G (colorClass c₀ X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
      lamFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x))
    (hP_end_all : ∀ (ar' : ActiveRun G c₀ iS X H v he) (c_end : V → Fin r) (iL_end : Fin r),
      IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar'.hs.Hcur → Bset G c_end iS = ar'.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X)
    (hSurv_all : ∀ (ar' : ActiveRun G c₀ iS X H v he), inaccCount G c₀ iS = 2 → ar'.hs.SurvivesXSwap)
    (hP_tri_all : ∀ (ar' : ActiveRun G c₀ iS X H v he) (u_sw c : V) (c_tri : V → Fin r) (iL_tri : Fin r),
      inaccCount G c₀ iS = 2 →
      u_sw ∈ Bset G c₀ iS → IsRegular G r u_sw → c ∈ colorClass c₀ X → ¬ IsMovable G c₀ iS c →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u_sw).card = 1) →
      IsNearColoring G r s c_tri iS iL_tri →
      (∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X, colorClass c_tri Y = colorClass c₀ Y) →
      colorClass c_tri H = ar'.hs.Hcur →
      colorClass c_tri X = insert u_sw ((colorClass c₀ X).erase c) →
      Bset G c_tri iS = insert c (ar'.hs.Dcur.erase u_sw) →
      IsClean G c_tri iS →
      P c_tri iL_tri ∧ IsTerminal G c_tri iS X)
    (hvf_info_all : ∀ (ar' : ActiveRun G c₀ iS X H v he) (v_f : V), v_f_opt = some v_f →
      v_f ∈ Bset G c₀ iS ∧ 2 ≤ (N_in G (colorClass c₀ X) v_f).card ∧ v_f ∉ ar'.hs.InH) :
    Nonempty (HelperRunsData G c₀ iS X H v he useMod k_of v_f_opt red) := by
  have hmax := (hfam.valid c₀ iL hP₀).1
  let ar₀ := ActiveRun.init hmin hmax hb2 hclean he hvB hv_X2 hv_soloH (he := he)
  have hprev0 : ar₀.prev = [] := rfl
  have hsub0 : inaccCount G c₀ iS = 2 → ar₀.SubInv red := fun _ rp hrp => by simp [ar₀, ActiveRun.init] at hrp
  have hrun := ActiveRun.run_to_stop (he := he) hmin hfam hP₀ hb2 ha2 hclean hX_term hvB hv_X2
    useMod k_of hmin_phi red hloss_pos hP_end_all hSurv_all hP_tri_all hvf_info_all
  by_cases hiso : degIn G (Bset G c₀ iS) v = 0
  · -- Isolated root `v` (`t = 0`): emit either 1 immediate stop (`mult = 2`) or 2 distinct runs!
    by_cases hhard : ∃ C : (G.induce (ar₀.hs.Dcur : Set V)).ConnectedComponent,
        IsHardComp (inaccCount G c₀ iS) ((G.induce (ar₀.hs.Dcur : Set V)).induce C.supp)
    · rcases hhard with ⟨C, hC⟩
      rcases ar₀.fresh_continuations hmin hmax.1 hb2 hvB hv_X2 C hC with ⟨_, hcnt, hcont⟩
      let Q := compFinset G ar₀.hs.Dcur C
      change inaccCount G c₀ iS - degIn G (Bset G c₀ iS) v ≤ ((N_in G Q ar₀.p_last).filter (fun u => ¬ G.Adj u v)).card at hcnt
      -- Helper: given TWO distinct valid continuations `u₁ ≠ u₂` satisfying `SubInv`, build `HelperRunsData.pair`!
      have hpair_of : ∀ (u₁ u₂ : V), u₁ ≠ u₂ →
          u₁ ∈ N_in G Q ar₀.p_last → ¬ G.Adj u₁ v →
          u₂ ∈ N_in G Q ar₀.p_last → ¬ G.Adj u₂ v →
          (inaccCount G c₀ iS = 2 →
            (∀ st ∈ red.steps, Disjoint (Q.erase ar₀.p_last) st.clique) ∨
            ∃ (k : ℕ) (hk : k < red.steps.length) (u_keep : V),
              let st := red.steps[k]'hk
              st.clique = {u₁, u_keep} ∧ u₁ ≠ u_keep ∧
              G.Adj ar₀.p_last u_keep ∧ st.portEdge = none ∧
              N_in G (Bset G c₀ iS) u₁ = {u_keep} ∧
              N_in G (colorClass c₀ X) ar₀.p_last = {st.center} ∧
              N_in G (colorClass c₀ X) u_keep = {st.center} ∧
              Q = {ar₀.p_last, u₁, u_keep}) →
          (inaccCount G c₀ iS = 2 →
            (∀ st ∈ red.steps, Disjoint (Q.erase ar₀.p_last) st.clique) ∨
            ∃ (k : ℕ) (hk : k < red.steps.length) (u_keep : V),
              let st := red.steps[k]'hk
              st.clique = {u₂, u_keep} ∧ u₂ ≠ u_keep ∧
              G.Adj ar₀.p_last u_keep ∧ st.portEdge = none ∧
              N_in G (Bset G c₀ iS) u₂ = {u_keep} ∧
              N_in G (colorClass c₀ X) ar₀.p_last = {st.center} ∧
              N_in G (colorClass c₀ X) u_keep = {st.center} ∧
              Q = {ar₀.p_last, u₂, u_keep}) →
          Nonempty (HelperRunsData G c₀ iS X H v he useMod k_of v_f_opt red) := by
        intro u₁ u₂ hu12 hu1N hu1v hu2N hu2v hsub1 hsub2
        rcases hcont u₁ hu1N hu1v with ⟨_, _, _, _, _, p₁, hp1_un, hu1_H⟩
        rcases hcont u₂ hu2N hu2v with ⟨_, _, _, _, _, p₂, hp2_un, hu2_H⟩
        let ar₁ := ar₀.advance hmin hmax hb2 hvB hv_X2 C hC hu1N hu1v hp1_un hu1_H
        let ar₂ := ar₀.advance hmin hmax hb2 hvB hv_X2 C hC hu2N hu2v hp2_un hu2_H
        have hsub1' : inaccCount G c₀ iS = 2 → ar₁.SubInv red := fun hb rp hrp => by
          have h1 : ar₁.prev = [⟨ar₀.u_last, ar₀.p_last, Q, u₁, p₁⟩] := rfl
          rw [h1, List.mem_singleton] at hrp
          subst rp; exact hsub1 hb
        have hsub2' : inaccCount G c₀ iS = 2 → ar₂.SubInv red := fun hb rp hrp => by
          have h2 : ar₂.prev = [⟨ar₀.u_last, ar₀.p_last, Q, u₂, p₂⟩] := rfl
          rw [h2, List.mem_singleton] at hrp
          subst rp; exact hsub2 hb
        rcases hrun _ ar₁ (le_refl _) hsub1' with ⟨out₁, hpref₁⟩
        rcases hrun _ ar₂ (le_refl _) hsub2' with ⟨out₂, hpref₂⟩
        have hprev_ne : out₁.ar.prev ≠ out₂.ar.prev := fun hEq => by
          rcases hpref₁ with ⟨t₁, ht₁⟩
          rcases hpref₂ with ⟨t₂, ht₂⟩
          have h1 : ar₁.prev = [⟨ar₀.u_last, ar₀.p_last, Q, u₁, p₁⟩] := rfl
          have h2 : ar₂.prev = [⟨ar₀.u_last, ar₀.p_last, Q, u₂, p₂⟩] := rfl
          rw [h1] at ht₁; rw [h2, ← hEq, ← ht₁] at ht₂
          simp only [List.singleton_append, List.cons.injEq, RunPiece.mk.injEq] at ht₂
          exact hu12 ht₂.1.2.2.2.1.symm
        exact ⟨HelperRunsData.pair out₁ out₂ hiso hprev_ne⟩
      by_cases hb_eq : inaccCount G c₀ iS = 2
      · by_cases hhit_cl : ∃ st ∈ red.steps, ¬ Disjoint (Q.erase ar₀.p_last) st.clique
        · have hloss_f_pos : 0 < ∑ x ∈ N_in G (colorClass c₀ X) v,
              (costFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) -
               costFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x - 1)) := by
            rw [sum_loss_eq_filter useMod hb2 k_of red rfl hvB]; exact hloss_pos
          have hex_pos : ∃ x ∈ N_in G (colorClass c₀ X) v,
              0 < costFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) -
                  costFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x - 1) := by
            by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
          rcases hex_pos with ⟨x₀, hx₀N, hx₀_pos⟩
          have hx₀_deg4 : 4 ≤ degIn G (Bset G c₀ iS) x₀ := by
            by_contra hlt; push Not at hlt
            have h1 := costFn_eq_zero_of_le_b_add_one useMod hb2 (k := k_of x₀) (show degIn G (Bset G c₀ iS) x₀ ≤ inaccCount G c₀ iS + 1 by omega)
            have h2 := costFn_eq_zero_of_le_b_add_one useMod hb2 (k := k_of x₀) (show degIn G (Bset G c₀ iS) x₀ - 1 ≤ inaccCount G c₀ iS + 1 by omega)
            linarith
          have hv_surv := (root_survives_reduction red hvB
            ⟨x₀, red.hF_sub (red.hge_b2_mem_F x₀ (mem_N_in.mp hx₀N).2 (by omega)), (mem_N_in.mp hx₀N).1⟩).2
          have hmeet : ∃ st ∈ red.steps, ∃ w ∈ (compFinset G ar₀.hs.Dcur C).erase ar₀.p_last, w ∈ st.clique := by
            rcases hhit_cl with ⟨st, hst, hnd⟩
            rcases Finset.not_disjoint_iff.mp hnd with ⟨w, hw1, hw2⟩
            exact ⟨st, hst, w, hw1, hw2⟩
          rcases earliest_prescribed_pair_on_cycle ar₀ hmin hmax.1 hb_eq red hv_surv C hC hmeet with
            ⟨k, hk, u, u', huu'_ne, hcl_eq, huu'_adj, huP, hu'P, _, _, _, _, _, hmin_k⟩
          by_cases hpc : G.Adj ar₀.p_last (red.steps[k]'hk).center
          · -- Case A at step 0 with `t = 0`: BOTH `u` AND `u'` miss `v` and have `N_in G B₀ w = {other}`!
            rcases ar₀.triangle_substitution_props hmin hmax hb_eq hclean hX_term (hSurv_all ar₀ hb_eq)
                hvB red C hC hk huu'_ne hcl_eq huu'_adj huP hu'P hmin_k hpc with
              ⟨hQ_eq, hpu, hpu', hpe_none, _, u_pick, u_keep, hpair_eq, _, _, _, _, hp_soloX, _⟩
            change Q = {ar₀.p_last, u, u'} at hQ_eq
            have hv_miss_B : ∀ w ∈ Bset G c₀ iS, ¬ G.Adj w v := fun w hw hadj => by
              have hpos : 0 < (N_in G (Bset G c₀ iS) v).card := Finset.card_pos.mpr ⟨w, mem_N_in.mpr ⟨hadj.symm, hw⟩⟩
              unfold degIn at hiso; omega
            have hP_comp := (ar₀.fresh_hardComp hmin hmax.1 hb2 C hC).2.2.2
            have huB : u ∈ Bset G c₀ iS := (Finset.mem_erase.mp (hP_comp.2.1 huP)).2
            have hu'B : u' ∈ Bset G c₀ iS := (Finset.mem_erase.mp (hP_comp.2.1 hu'P)).2
            have hQer_eq : Q.erase ar₀.p_last = {u, u'} := by
              rw [hQ_eq, Finset.erase_insert (by simp [(Finset.mem_erase.mp huP).1.symm, (Finset.mem_erase.mp hu'P).1.symm])]
            have hNB_u : N_in G (Bset G c₀ iS) u = {u'} := by
              ext w; simp only [mem_N_in, Finset.mem_singleton]
              refine ⟨fun ⟨hadj, hwB⟩ => ?_, fun hEq => hEq ▸ ⟨huu'_adj, hu'B⟩⟩
              have hw_nv : w ≠ v := fun h => hv_miss_B u huB (h ▸ hadj)
              have hwP := hP_comp.2.2.2 u huP w (Finset.mem_erase.mpr ⟨hw_nv, hwB⟩) hadj
              rw [hQer_eq] at hwP
              exact (Finset.mem_insert.mp hwP).resolve_left (fun h => hadj.ne h.symm) |> Finset.mem_singleton.mp
            have hNB_u' : N_in G (Bset G c₀ iS) u' = {u} := by
              ext w; simp only [mem_N_in, Finset.mem_singleton]
              refine ⟨fun ⟨hadj, hwB⟩ => ?_, fun hEq => hEq ▸ ⟨huu'_adj.symm, huB⟩⟩
              have hw_nv : w ≠ v := fun h => hv_miss_B u' hu'B (h ▸ hadj)
              have hwP := hP_comp.2.2.2 u' hu'P w (Finset.mem_erase.mpr ⟨hw_nv, hwB⟩) hadj
              rw [hQer_eq] at hwP
              exact (Finset.mem_insert.mp hwP).resolve_right (fun h => hadj.ne (Finset.mem_singleton.mp h).symm)
            -- Both `u` and `u'` are solo at `st.center` in `colorClass c₀ X`!
            have hst_inv := (trace_invariants red.hsteps_props).2.2.1 _ (List.getElem_mem hk)
            rcases trace_step_at red.hsteps_props hk with ⟨_, _, _, _, _, _, _, _, hstep_k⟩
            have hX_er : X ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨he.hH_ne_X.symm, hX_term.1⟩
            have hsoloX : ∀ z ∈ Q, G.Adj z (red.steps[k]'hk).center → N_in G (colorClass c₀ X) z = {(red.steps[k]'hk).center} := fun z hz hadj => by
              have h1 := (ar₀.hs.hardComp_props hmin.hadm.1 hb2 C hC hz).2.2.2.1 X hX_er
              rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
              have hm := mem_N_in.mpr ⟨hadj, hst_inv.1⟩
              rw [hy] at hm ⊢; rw [Finset.mem_singleton.mp hm]
            have hu_soloX := hsoloX u (Finset.mem_erase.mp huP).2
              (mem_N_in.mp (by rw [hstep_k.cut.solo u (by rw [hcl_eq]; simp)]; exact Finset.mem_singleton_self _)).1
            have hu'_soloX := hsoloX u' (Finset.mem_erase.mp hu'P).2
              (mem_N_in.mp (by rw [hstep_k.cut.solo u' (by rw [hcl_eq]; simp)]; exact Finset.mem_singleton_self _)).1
            exact hpair_of u u' huu'_ne
              (mem_N_in.mpr ⟨hpu, (Finset.mem_erase.mp huP).2⟩) (hv_miss_B u huB)
              (mem_N_in.mpr ⟨hpu', (Finset.mem_erase.mp hu'P).2⟩) (hv_miss_B u' hu'B)
              (fun _ => Or.inr ⟨k, hk, u', hcl_eq, huu'_ne, hpu', hpe_none, hNB_u, hp_soloX, hu'_soloX, hQ_eq⟩)
              (fun _ => Or.inr ⟨k, hk, u, hcl_eq.trans (Finset.pair_comm u u'), huu'_ne.symm, hpu, hpe_none, hNB_u', hp_soloX, hu_soloX,
                by rw [hQ_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩)
          · -- Case B at step 0 with `t = 0`: immediate triangle stop with `mult = 2`!
            have hf := isCostFn_of_costFn useMod hb2 k_of
            have hconv := convex_of_costFn useMod hb2 k_of
            rcases ar₀.triangle_extra_interchange hmin hfam hP₀ hb_eq ha2 hclean hX_term (hSurv_all ar₀ hb_eq)
                hvB hf hconv hmin_phi hloss_f_pos (fun u_sw c c_tri iL_tri => hP_tri_all ar₀ u_sw c c_tri iL_tri hb_eq)
                red C hC hk huu'_ne hcl_eq huu'_adj huP hu'P hpc with
              ⟨_, hpu, hpu', huB, hu'B, _, hu_soloX, hu'_soloX, hp_cardX, hineq⟩
            rw [sum_loss_eq_filter useMod hb2 k_of red rfl hvB, sum_gain_eq_filter useMod k_of red ar₀.p_last] at hineq
            have hp_in_Q := (ar₀.fresh_hardComp hmin hmax.1 hb2 C hC).1
            have hp_reg := (ar₀.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_in_Q).1
            have hp_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) ar₀.p_last := fun Y hY => by
              have h1 := (ar₀.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_in_Q).2.2.2.1 Y hY
              obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (N_in G (colorClass c₀ Y) ar₀.p_last).card)
              exact ⟨q, (mem_N_in.mp hq).2, (mem_N_in.mp hq).1⟩
            let out : StopOutcome G c₀ iS X H v he useMod k_of v_f_opt red :=
              ⟨ar₀, hineq, hp_immov, Or.inr ⟨hb_eq, hp_reg, hp_cardX, u, u',
                mem_N_in.mpr ⟨hpu, huB⟩, mem_N_in.mpr ⟨hpu', hu'B⟩, huu'_adj,
                by rw [hu_soloX, Finset.card_singleton], by rw [hu'_soloX, Finset.card_singleton]⟩⟩
            exact ⟨HelperRunsData.single out 2 ⟨fun _ => ⟨rfl, hprev0⟩, fun h => by omega⟩⟩
        · push Not at hhit_cl
          have hcard2 : 2 ≤ ((N_in G Q ar₀.p_last).filter (fun u => ¬ G.Adj u v)).card := by omega
          rcases Finset.one_lt_card.mp (by omega : 1 < ((N_in G Q ar₀.p_last).filter (fun u => ¬ G.Adj u v)).card) with
            ⟨u₁, hu₁, u₂, hu₂, hu12⟩
          exact hpair_of u₁ u₂ hu12 (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₁).2
            (Finset.mem_filter.mp hu₂).1 (Finset.mem_filter.mp hu₂).2 (fun _ => Or.inl hhit_cl) (fun _ => Or.inl hhit_cl)
      · have hcard2 : 2 ≤ ((N_in G Q ar₀.p_last).filter (fun u => ¬ G.Adj u v)).card := by omega
        rcases Finset.one_lt_card.mp (by omega : 1 < ((N_in G Q ar₀.p_last).filter (fun u => ¬ G.Adj u v)).card) with
          ⟨u₁, hu₁, u₂, hu₂, hu12⟩
        exact hpair_of u₁ u₂ hu12 (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₁).2
          (Finset.mem_filter.mp hu₂).1 (Finset.mem_filter.mp hu₂).2
          (fun h => False.elim (hb_eq h)) (fun h => False.elim (hb_eq h))
    · push Not at hhard
      let out := stopOutcome_of_ordinary ar₀ hmin hfam hP₀ hb2 ha2 hclean hvB useMod k_of hmin_phi hhard red hloss_pos
        (hP_end_all ar₀) (hvf_info_all ar₀) hsub0
      exact ⟨HelperRunsData.single out 2 ⟨fun _ => ⟨rfl, hprev0⟩, fun h => by omega⟩⟩
  · -- Non-isolated root `v` (`1 ≤ t`): 1 run of `mult = 1`!
    rcases hrun _ ar₀ (le_refl _) hsub0 with ⟨out, _⟩
    exact ⟨HelperRunsData.single out 1 ⟨fun h => False.elim (hiso h), fun _ => rfl⟩⟩

/-- **Unified `b ≥ 2` Global Comparison Inequality (Avoid-generalized, eq. (12) `cost`)**:
Generalizes `run_comparison_cost_ineq` to `CleanFamilyAvoid` and `ReductionData`! -/
theorem run_comparison_cost_ineq_avoid
    (hmin : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP₀ : P c₀ iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (ha2 : 2 ≤ accCount G c₀ iS)
    (hclean : IsClean G c₀ iS) (hX_term : IsTerminal G c₀ iS X)
    (useMod : Bool) (k_of ρ : V → ℕ) (skip : V → Finset V)
    (hmin_phi : ∀ c' iL', P c' iL' →
      Phi G (fun x D => costFn useMod (inaccCount G c₀ iS) (k_of x) D) c₀ iS X ≤
      Phi G (fun x D => costFn useMod (inaccCount G c₀ iS) (k_of x) D) c' iS X)
    (red : ReductionData G s c₀ iS X)
    (ℋ : Finset (Fin r)) (hℋ_sub : ℋ ⊆ (accClasses G c₀ iS).erase X)
    (H_circ : Fin r → Finset V)
    (ReqOk : V → Fin r → Prop)
    (hreq_valid : ∀ v H, ReqOk v H →
      v ∈ Bset G c₀ iS ∧ H ∈ ℋ ∧ 2 ≤ (N_in G (colorClass c₀ X) v).card ∧
      (0 < ∑ x ∈ (N_in G (colorClass c₀ X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
        lamFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x)) ∧
      (∃ p₀ ∈ colorClass c₀ H, N_in G (colorClass c₀ H) v = {p₀}) ∧
      Nonempty (HelperExitData G c₀ iS X H v))
    (hH_circ_immov : ∀ H ∈ ℋ, ∀ z ∈ colorClass c₀ H,
      (∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) z) → z ∈ H_circ H)
    (hP_end_all : ∀ (v : V) (H : Fin r) (_ : ReqOk v H) (he : HelperExitData G c₀ iS X H v)
      (ar' : ActiveRun G c₀ iS X H v he) (c_end : V → Fin r) (iL_end : Fin r),
      IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar'.hs.Hcur → Bset G c_end iS = ar'.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X)
    (hSurv_all : ∀ (v : V) (H : Fin r) (_ : ReqOk v H) (he : HelperExitData G c₀ iS X H v)
      (ar' : ActiveRun G c₀ iS X H v he), inaccCount G c₀ iS = 2 → ar'.hs.SurvivesXSwap)
    (hP_tri_all : ∀ (v : V) (H : Fin r) (_ : ReqOk v H) (he : HelperExitData G c₀ iS X H v)
      (ar' : ActiveRun G c₀ iS X H v he) (u_sw c : V) (c_tri : V → Fin r) (iL_tri : Fin r),
      inaccCount G c₀ iS = 2 →
      u_sw ∈ Bset G c₀ iS → IsRegular G r u_sw → c ∈ colorClass c₀ X → ¬ IsMovable G c₀ iS c →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u_sw).card = 1) →
      IsNearColoring G r s c_tri iS iL_tri →
      (∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X, colorClass c_tri Y = colorClass c₀ Y) →
      colorClass c_tri H = ar'.hs.Hcur →
      colorClass c_tri X = insert u_sw ((colorClass c₀ X).erase c) →
      Bset G c_tri iS = insert c (ar'.hs.Dcur.erase u_sw) →
      IsClean G c_tri iS →
      P c_tri iL_tri ∧ IsTerminal G c_tri iS X)
    (hroot_helpers : ∀ x ∈ red.F, 2 ≤ k_of x →
      0 < lamFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) →
      ∀ v ∈ N_in G (Bset G c₀ iS) x \ skip x,
        (degIn G (Bset G c₀ iS) v = 0 → ρ x ≤ 2 * (ℋ.filter (fun H => ReqOk v H)).card) ∧
        (1 ≤ degIn G (Bset G c₀ iS) v → ρ x ≤ (ℋ.filter (fun H => ReqOk v H)).card))
    (hhelper_bd : ∀ x ∈ red.F, 2 ≤ k_of x →
      0 < muFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) →
      ((∑ H ∈ ℋ, (N_in G (H_circ H) x).card : ℕ) : ℚ) ≤
        2 * (inaccCount G c₀ iS : ℚ) + (k_of x : ℚ) - (degIn G (Bset G c₀ iS) x : ℚ))
    (hvf_root : ∀ v_f, v_f_opt = some v_f →
      v_f ∈ Bset G c₀ iS ∧ 2 ≤ (N_in G (colorClass c₀ X) v_f).card ∧ ∀ H, ¬ ReqOk v_f H) :
    ∑ x ∈ red.F.filter (fun x => 2 ≤ k_of x),
      P_val useMod (inaccCount G c₀ iS) (k_of x) (ρ x) (degIn G (Bset G c₀ iS) x) ≤
      ∑ x ∈ red.F.filter (fun x => 2 ≤ k_of x),
        (ρ x : ℚ) * ((skip x).card : ℚ) *
          lamFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) := by
  let b := inaccCount G c₀ iS
  have hmax := (hfam.valid c₀ iL hP₀).1
  have hvf_info_of : ∀ (v : V) (H : Fin r) (hok : ReqOk v H) (he : HelperExitData G c₀ iS X H v)
      (ar' : ActiveRun G c₀ iS X H v he) (v_f : V), v_f_opt = some v_f →
      v_f ∈ Bset G c₀ iS ∧ 2 ≤ (N_in G (colorClass c₀ X) v_f).card ∧ v_f ∉ ar'.hs.InH := by
    intro v H hok he ar' v_f hvf_eq
    rcases hvf_root v_f hvf_eq with ⟨hvf_B, hvf_X2, hvf_notReq⟩
    refine ⟨hvf_B, hvf_X2, fun hIn => ?_⟩
    rcases ar'.hs.hIn_solo_or_v v_f hIn with rfl | hsolo
    · exact hvf_notReq H hok
    · have hX_er : X ∈ (accClasses G c₀ iS).erase H :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hℋ_sub (hreq_valid v H hok).2.1)).1.symm, hX_term.1⟩
      have h1 := hsolo X hX_er; omega
  let getHE : ∀ (v : V) (H : Fin r), ReqOk v H → HelperExitData G c₀ iS X H v :=
    fun v H hok => (hreq_valid v H hok).2.2.2.2.2.some
  let getData : ∀ (v : V) (H : Fin r) (hok : ReqOk v H),
      HelperRunsData G c₀ iS X H v (getHE v H hok) useMod k_of v_f_opt red := fun v H hok =>
    let hv := hreq_valid v H hok
    (build_helper_runs hmin hfam hP₀ hb2 ha2 hclean hX_term hv.1 hv.2.2.1 hv.2.2.2.2.1.choose_spec.2
      useMod k_of hmin_phi red hv.2.2.2.1
      (hP_end_all v H hok (getHE v H hok)) (hSurv_all v H hok (getHE v H hok))
      (hP_tri_all v H hok (getHE v H hok)) (hvf_info_of v H hok (getHE v H hok))).some
  let isAct : (V × Fin r) × Fin 2 → Prop := fun p =>
    ∃ hok : ReqOk p.1.1 p.1.2,
      match getData p.1.1 p.1.2 hok with
      | .single _ _ _ => p.2 = 0
      | .pair _ _ _ _ => True
  let runs : Finset ((V × Fin r) × Fin 2) := Finset.univ.filter isAct
  let getOut : ∀ (p : (V × Fin r) × Fin 2) (hp : p ∈ runs),
      StopOutcome G c₀ iS X p.1.2 p.1.1 (getHE p.1.1 p.1.2 ((Finset.mem_filter.mp hp).2.choose)) useMod k_of v_f_opt red :=
    fun p hp =>
      let hok := (Finset.mem_filter.mp hp).2.choose
      match getData p.1.1 p.1.2 hok with
      | .single out _ _ => out
      | .pair out₁ out₂ _ _ => if p.2 = 0 then out₁ else out₂
  let getMult : ∀ (p : (V × Fin r) × Fin 2) (hp : p ∈ runs), ℕ :=
    fun p hp =>
      let hok := (Finset.mem_filter.mp hp).2.choose
      match getData p.1.1 p.1.2 hok with
      | .single _ m _ => m
      | .pair _ _ _ _ => 1
  let run : (V × Fin r) × Fin 2 → RunSummary V r := fun p =>
    if hp : p ∈ runs then
      ⟨p.1.1, p.1.2, (getOut p hp).ar.p_last, getMult p hp⟩
    else ⟨p.1.1, p.1.2, p.1.1, 0⟩
  -- Key helper: `run p` properties for `p ∈ runs`!
  have hrun_eq : ∀ p (hp : p ∈ runs),
      (run p).root = p.1.1 ∧ (run p).helper = p.1.2 ∧
      (run p).last_z = (getOut p hp).ar.p_last ∧ (run p).mult = getMult p hp := fun p hp => by
    simp only [run, hp, ↓reduceDIte, and_self]
  -- Key injectivity: for fixed `H`, `p ↦ ((getOut p hp).ar.u_last, (getOut p hp).ar.p_last)` is injective on runs at `H`!
  have hrun_inj : ∀ p₁ (hp₁ : p₁ ∈ runs) p₂ (hp₂ : p₂ ∈ runs),
      p₁.1.2 = p₂.1.2 →
      (getOut p₁ hp₁).ar.u_last = (getOut p₂ hp₂).ar.u_last →
      (getOut p₁ hp₁).ar.p_last = (getOut p₂ hp₂).ar.p_last →
      p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hH_eq hu_eq hp_eq
    rcases p₁ with ⟨⟨v₁, H₁⟩, j₁⟩; rcases p₂ with ⟨⟨v₂, H₂⟩, j₂⟩
    dsimp only at hH_eq hu_eq hp_eq; subst H₂
    have hok₁ := (Finset.mem_filter.mp hp₁).2.choose
    have hok₂ := (Finset.mem_filter.mp hp₂).2.choose
    have hv1_X2 := (hreq_valid v₁ H₁ hok₁).2.2.1
    have hv2_X2 := (hreq_valid v₂ H₁ hok₂).2.2.1
    have hrec := history_recovery (getOut ⟨⟨v₁, H₁⟩, j₁⟩ hp₁).ar (getOut ⟨⟨v₂, H₁⟩, j₂⟩ hp₂).ar
      hv1_X2 hv2_X2 hu_eq hp_eq
    have hv_eq : v₁ = v₂ := hrec.2.1
    subst v₂
    have hprev_eq : (getOut ⟨⟨v₁, H₁⟩, j₁⟩ hp₁).ar.prev = (getOut ⟨⟨v₁, H₁⟩, j₂⟩ hp₂).ar.prev := hrec.1
    -- Now `j₁ = j₂` by matching on `getData v₁ H₁ hok₁`!
    have hj_eq : j₁ = j₂ := by
      have h1 := (Finset.mem_filter.mp hp₁).2.choose_spec
      have h2 := (Finset.mem_filter.mp hp₂).2.choose_spec
      dsimp only [getOut] at hprev_eq
      cases hgd : getData v₁ H₁ hok₁ with
      | single out m _ =>
        simp only [hgd] at h1 h2
        exact h1.trans h2.symm
      | pair out₁ out₂ _ hne =>
        simp only [hgd] at hprev_eq
        by_contra hjne
        rcases fin2_cases_other 0 j₁ with rfl | rfl <;> rcases fin2_cases_other 0 j₂ with rfl | rfl
        · exact hjne rfl
        · simp at hprev_eq; exact hne hprev_eq
        · simp at hprev_eq; exact hne hprev_eq.symm
        · exact hjne rfl
    subst hj_eq; rfl
  -- Apply `Capacity.comparison_cost_ineq_skip`!
  refine comparison_cost_ineq_skip useMod red.F red.hF_X ℋ H_circ runs run ?_ k_of (fun x => degIn G (Bset G c₀ iS) x) ρ skip
    (fun _ _ => rfl) ?_ ?_ ?_ hhelper_bd
    (fun _ _ => lamFn_nonneg useMod hb2 _) (fun _ _ => muFn_nonneg useMod hb2 _)
  · -- `hrun_H`
    intro p hp
    have hok := (Finset.mem_filter.mp hp).2.choose
    have hH : p.1.2 ∈ ℋ := (hreq_valid p.1.1 p.1.2 hok).2.1
    have hzH0 : (getOut p hp).ar.p_last ∈ colorClass c₀ p.1.2 := (getOut p hp).ar.hs.hOut_sub (getOut p hp).ar.hp_last_Out
    rcases hrun_eq p hp with ⟨_, hrH, hrz, _⟩
    rw [hrH, hrz]
    exact ⟨hH, hH_circ_immov p.1.2 hH _ hzH0 (getOut p hp).hp_immov⟩
  · -- `hloss`
    intro p hp
    rcases hrun_eq p hp with ⟨hrr, _, hrz, _⟩
    rw [hrr, hrz]; exact (getOut p hp).hloss
  · -- `hroot_lb`
    intro x hxF hkx hlam_pos v hvN
    have hsum_H :
        ∑ p ∈ runs.filter (fun p => (run p).root = v), (run p).mult =
        ∑ H ∈ ℋ.filter (fun H => ReqOk v H),
          ∑ j ∈ (Finset.univ : Finset (Fin 2)).filter (fun j => ((v, H), j) ∈ runs), (run ((v, H), j)).mult := by
      have hbiU : runs.filter (fun p => (run p).root = v) =
          (ℋ.filter (fun H => ReqOk v H)).biUnion
            (fun H => ((Finset.univ : Finset (Fin 2)).filter (fun j => ((v, H), j) ∈ runs)).map
              ⟨fun j => ((v, H), j), fun _ _ h => by simpa using h⟩) := by
        ext ⟨⟨w, H⟩, j⟩
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp, hrv⟩
          have hok := (Finset.mem_filter.mp hp).2.choose
          have hwv : w = v := (hrun_eq _ hp).1.symm.trans hrv
          subst hwv
          exact ⟨H, ⟨(hreq_valid w H hok).2.1, hok⟩, j, hp, rfl⟩
        · rintro ⟨H', ⟨_, _⟩, j', hp', hEq⟩
          have h1 : w = v ∧ H' = H ∧ j' = j := by
            have := congrArg (fun q : (V × Fin r) × Fin 2 => (q.1.1, q.1.2, q.2)) hEq
            simp only [Prod.mk.injEq] at this
            exact ⟨this.1.symm, this.2.1, this.2.2⟩
          rcases h1 with ⟨rfl, rfl, rfl⟩
          exact ⟨hp', (hrun_eq _ hp').1⟩
      rw [hbiU, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun H _ => ?_)
        rw [Finset.sum_map]; rfl
      · intro H₁ _ H₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩
        have hEqH : H₂ = H₁ := congrArg (fun q : (V × Fin r) × Fin 2 => q.1.2) hEq
        exact hne hEqH.symm
    rw [hsum_H]
    by_cases hiso : degIn G (Bset G c₀ iS) v = 0
    · refine ((hroot_helpers x hxF hkx hlam_pos v hvN).1 hiso).trans ?_
      calc 2 * (ℋ.filter (fun H => ReqOk v H)).card
          = ∑ _H ∈ ℋ.filter (fun H => ReqOk v H), 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun H hH => by
            have hok : ReqOk v H := (Finset.mem_filter.mp hH).2
            cases hgd : getData v H hok with
            | single out m hm =>
              have h0_in : ((v, H), (0 : Fin 2)) ∈ runs :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hok, by simp [hgd]⟩⟩
              have hm2 : m = 2 := (hm.1 hiso).1
              have hle : (run ((v, H), 0)).mult ≤
                  ∑ j ∈ (Finset.univ : Finset (Fin 2)).filter (fun j => ((v, H), j) ∈ runs), (run ((v, H), j)).mult :=
                Finset.single_le_sum (f := fun j => (run ((v, H), j)).mult) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_in⟩)
              have hrm : (run ((v, H), 0)).mult = m := by
                rw [(hrun_eq _ h0_in).2.2.2]; dsimp only [getMult]; simp [hgd]
              omega
            | pair out₁ out₂ _ _ =>
              have h0_in : ((v, H), (0 : Fin 2)) ∈ runs :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hok, by simp [hgd]⟩⟩
              have h1_in : ((v, H), (1 : Fin 2)) ∈ runs :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hok, by simp [hgd]⟩⟩
              have hfilt : (Finset.univ : Finset (Fin 2)).filter (fun j => ((v, H), j) ∈ runs) = {0, 1} := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
                rcases fin2_cases_other 0 j with rfl | rfl <;> simp [h0_in, h1_in]
              rw [hfilt, Finset.sum_pair (by decide), (hrun_eq _ h0_in).2.2.2, (hrun_eq _ h1_in).2.2.2]
              dsimp only [getMult]; simp [hgd])
    · have hge1 : 1 ≤ degIn G (Bset G c₀ iS) v := by omega
      refine ((hroot_helpers x hxF hkx hlam_pos v hvN).2 hge1).trans ?_
      calc (ℋ.filter (fun H => ReqOk v H)).card
          = ∑ _H ∈ ℋ.filter (fun H => ReqOk v H), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun H hH => by
            have hok : ReqOk v H := (Finset.mem_filter.mp hH).2
            cases hgd : getData v H hok with
            | single out m hm =>
              have h0_in : ((v, H), (0 : Fin 2)) ∈ runs :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hok, by simp [hgd]⟩⟩
              have hm1 : m = 1 := hm.2 hge1
              have hle : (run ((v, H), 0)).mult ≤
                  ∑ j ∈ (Finset.univ : Finset (Fin 2)).filter (fun j => ((v, H), j) ∈ runs), (run ((v, H), j)).mult :=
                Finset.single_le_sum (f := fun j => (run ((v, H), j)).mult) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_in⟩)
              have hrm : (run ((v, H), 0)).mult = m := by
                rw [(hrun_eq _ h0_in).2.2.2]; dsimp only [getMult]; simp [hgd]
              omega
            | pair _ _ hiso' _ => exact False.elim (hiso hiso'))
  · -- `hcap_ub`: Lemma 10.1 (`cap`)!
    intro H hH z _
    let Fib := runs.filter (fun p => (run p).helper = H ∧ (run p).last_z = z)
    by_cases hemp : Fib.Nonempty
    · -- First check if ANY `p₀ ∈ Fib` has `(run p₀).mult = 2`!
      by_cases hex2 : ∃ p₀ ∈ Fib, (run p₀).mult = 2
      · rcases hex2 with ⟨p₀, hp₀F, hm2⟩
        have hp₀_in : p₀ ∈ runs := (Finset.mem_filter.mp hp₀F).1
        have hp₀_H : p₀.1.2 = H := (hrun_eq p₀ hp₀_in).2.1.symm.trans (Finset.mem_filter.mp hp₀F).2.1
        have hp₀_z : (getOut p₀ hp₀_in).ar.p_last = z := (hrun_eq p₀ hp₀_in).2.2.1.symm.trans (Finset.mem_filter.mp hp₀F).2.2
        have hok₀ := (Finset.mem_filter.mp hp₀_in).2.choose
        -- `p₀` came from `HelperRunsData.single` with `degIn G B₀ v₀ = 0` and `ar.prev = []`!
        have hp₀_iso : degIn G (Bset G c₀ iS) p₀.1.1 = 0 ∧ (getOut p₀ hp₀_in).ar.prev = [] := by
          have hm_eq := (hrun_eq p₀ hp₀_in).2.2.2.symm.trans hm2
          dsimp only [getMult, getOut] at hm_eq ⊢
          cases hgd : getData p₀.1.1 p₀.1.2 hok₀ with
          | single out m hm =>
            simp only [hgd] at hm_eq
            by_cases hi0 : degIn G (Bset G c₀ iS) p₀.1.1 = 0
            · exact ⟨hi0, (hm.1 hi0).2⟩
            · have := hm.2 (by omega); omega
          | pair _ _ _ _ => simp only [hgd] at hm_eq; omega
        have hv₀_soloH : N_in G (colorClass c₀ H) p₀.1.1 = {z} := by
          have h1 := (hreq_valid p₀.1.1 p₀.1.2 hok₀).2.2.2.2.1
          rcases h1 with ⟨q, _, hq⟩
          have hlast_eq : (getOut p₀ hp₀_in).ar.u_last = p₀.1.1 := (getOut p₀ hp₀_in).ar.hdep_chain.1 hp₀_iso.2
          have hz_mem : z ∈ N_in G (colorClass c₀ p₀.1.2) p₀.1.1 :=
            mem_N_in.mpr ⟨hlast_eq ▸ hp₀_z ▸ (getOut p₀ hp₀_in).ar.hlast_adj,
              hp₀_z ▸ (getOut p₀ hp₀_in).ar.hs.hOut_sub (getOut p₀ hp₀_in).ar.hp_last_Out⟩
          rw [hq] at hz_mem; rw [← hp₀_H, hq, Finset.mem_singleton.mp hz_mem]
        have hX_er : X ∈ (accClasses G c₀ iS).erase H :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hℋ_sub hH)).1.symm, hX_term.1⟩
        -- By `multiplicity_isolated_root_unique` + `hrun_inj`, `Fib = {p₀}`!
        have hFib_eq : Fib = {p₀} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hp₀F, fun p hpF => ?_⟩
          have hp_in : p ∈ runs := (Finset.mem_filter.mp hpF).1
          have hp_H : p.1.2 = H := (hrun_eq p hp_in).2.1.symm.trans (Finset.mem_filter.mp hpF).2.1
          have hp_z : (getOut p hp_in).ar.p_last = z := (hrun_eq p hp_in).2.2.1.symm.trans (Finset.mem_filter.mp hpF).2.2
          have hok := (Finset.mem_filter.mp hp_in).2.choose
          have hu_eq_v₀ : (getOut p hp_in).ar.u_last = p₀.1.1 := by
            have h1 := multiplicity_isolated_root_unique hmin hmax hb2
              (hreq_valid _ _ hok₀).1 hp₀_iso.1 (hreq_valid _ _ hok₀).2.2.1 (hp_H ▸ hv₀_soloH)
              (getOut p hp_in).ar (hreq_valid _ _ hok).2.2.1 (hp_H ▸ hX_er) hp_z
            exact h1
          have hu0_eq_v₀ : (getOut p₀ hp₀_in).ar.u_last = p₀.1.1 := (getOut p₀ hp₀_in).ar.hdep_chain.1 hp₀_iso.2
          exact hrun_inj p hp_in p₀ hp₀_in (hp_H.trans hp₀_H.symm) (hu_eq_v₀.trans hu0_eq_v₀.symm) (hp_z.trans hp₀_z.symm)
        change ∑ p ∈ Fib, (run p).mult ≤ inaccCount G c₀ iS
        rw [hFib_eq, Finset.sum_singleton, hm2]; exact hb2
      · -- Every `p ∈ Fib` has `(run p).mult = 1`!
        push Not at hex2
        have hall_m1 : ∀ p ∈ Fib, (run p).mult = 1 := fun p hpF => by
          have hp_in : p ∈ runs := (Finset.mem_filter.mp hpF).1
          have hok := (Finset.mem_filter.mp hp_in).2.choose
          have hne2 := hex2 p hpF
          rw [(hrun_eq p hp_in).2.2.2]; dsimp only [getMult]
          cases hgd : getData p.1.1 p.1.2 hok with
          | single out m hm =>
            by_cases hi0 : degIn G (Bset G c₀ iS) p.1.1 = 0
            · have hm2 := (hm.1 hi0).1
              have : (run p).mult = m := by rw [(hrun_eq p hp_in).2.2.2]; dsimp only [getMult]; simp [hgd]
              omega
            · exact hm.2 (by omega)
          | pair _ _ _ _ => rfl
        have hsum_eq : ∑ p ∈ Fib, (run p).mult = Fib.card := by
          calc ∑ p ∈ Fib, (run p).mult = ∑ _p ∈ Fib, 1 := Finset.sum_congr rfl hall_m1
            _ = Fib.card := by simp
        rw [hsum_eq]
        -- Map `Fib` injectively via `p ↦ (getOut p hp).ar.u_last` into `S_ends : Finset V`!
        let fEnd : (V × Fin r) × Fin 2 → V := fun p => if hp : p ∈ runs then (getOut p hp).ar.u_last else p.1.1
        let S_ends : Finset V := Fib.image fEnd
        have hcard_S : Fib.card = S_ends.card := by
          symm; refine Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ hEq => ?_)
          have hp₁_in := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
          have hp₂_in := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1
          have hp₁_H := (hrun_eq p₁ hp₁_in).2.1.symm.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.1
          have hp₂_H := (hrun_eq p₂ hp₂_in).2.1.symm.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2.1
          have hp₁_z := (hrun_eq p₁ hp₁_in).2.2.1.symm.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.2
          have hp₂_z := (hrun_eq p₂ hp₂_in).2.2.1.symm.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2.2
          simp only [fEnd, hp₁_in, hp₂_in, ↓reduceDIte] at hEq
          exact hrun_inj p₁ hp₁_in p₂ hp₂_in (hp₁_H.trans hp₂_H.symm) hEq (hp₁_z.trans hp₂_z.symm)
        rw [hcard_S]
        rcases hemp with ⟨p₀, hp₀F⟩
        have hp₀_in := (Finset.mem_filter.mp hp₀F).1
        have hp₀_H : p₀.1.2 = H := (hrun_eq p₀ hp₀_in).2.1.symm.trans (Finset.mem_filter.mp hp₀F).2.1
        have hp₀_z : (getOut p₀ hp₀_in).ar.p_last = z := (hrun_eq p₀ hp₀_in).2.2.1.symm.trans (Finset.mem_filter.mp hp₀F).2.2
        have hHacc : H ∈ accClasses G c₀ iS := (Finset.mem_erase.mp (hℋ_sub hH)).2
        have hX_er : X ∈ (accClasses G c₀ iS).erase H :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hℋ_sub hH)).1.symm, hX_term.1⟩
        have hzH0 : z ∈ colorClass c₀ H := hp₀_H ▸ hp₀_z ▸ (getOut p₀ hp₀_in).ar.hs.hOut_sub (getOut p₀ hp₀_in).ar.hp_last_Out
        have hz_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) z :=
          hp₀_H ▸ hp₀_z ▸ (getOut p₀ hp₀_in).hp_immov
        rcases (getOut p₀ hp₀_in).hkind with hord | ⟨hb_eq, hz_reg, hz_soloX, e₁, e₂, he₁N, he₂N, he12, he₁X, he₂X⟩
        · -- Ordinary stop endpoint: `ordinary_endpoint_cap_avoid`!
          have hz_X2_or : 2 ≤ (N_in G (colorClass c₀ X) z).card ∨
              ∃ v_f ∈ Bset G c₀ iS, G.Adj z v_f ∧ v_f ∉ S_ends ∧ ¬ IsLarge G r z := by
            rcases hord with h2 | ⟨v_f, hvf_eq, hadj, x₀, _, hsolo_x₀, hx₀_lg⟩
            · exact Or.inl (hp₀_z ▸ h2)
            · refine Or.inr ⟨v_f, (hvf_root v_f hvf_eq).1, hp₀_z ▸ hadj, fun hmem => ?_, ?_⟩
              · rcases Finset.mem_image.mp hmem with ⟨p, hpF, hfe⟩
                have hp_in := (Finset.mem_filter.mp hpF).1
                have hok := (Finset.mem_filter.mp hp_in).2.choose
                have hvf_u : (getOut p hp_in).ar.u_last = v_f := by
                  simp only [fEnd, hp_in, ↓reduceDIte] at hfe; exact hfe
                exact (hvf_info_of p.1.1 p.1.2 hok (getHE p.1.1 p.1.2 hok) (getOut p hp_in).ar v_f hvf_eq).2.2
                  (hvf_u ▸ (getOut p hp_in).ar.hu_last_In)
              · have hzx₀ : G.Adj z x₀ := (mem_N_in.mp (by rw [← hp₀_z, hsolo_x₀]; exact Finset.mem_singleton_self x₀)).1
                have hore := hmin.hadm.1 z x₀ hzx₀
                unfold IsLarge at hx₀_lg ⊢; omega
          refine ordinary_endpoint_cap_avoid hmin hmax hb2 hclean hzH0 hHacc hX_er hz_immov S_ends hz_X2_or ?_
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨p, hpF, rfl⟩
          have hp_in := (Finset.mem_filter.mp hpF).1
          have hp_H : p.1.2 = H := (hrun_eq p hp_in).2.1.symm.trans (Finset.mem_filter.mp hpF).2.1
          have hp_z : (getOut p hp_in).ar.p_last = z := (hrun_eq p hp_in).2.2.1.symm.trans (Finset.mem_filter.mp hpF).2.2
          have hok := (Finset.mem_filter.mp hp_in).2.choose
          have hfe : fEnd p = (getOut p hp_in).ar.u_last := by simp only [fEnd, hp_in, ↓reduceDIte]
          rw [hfe]
          cases hp_H
          exact ⟨p.1.1, getHE p.1.1 p.1.2 hok, (getOut p hp_in).ar,
            (hreq_valid _ _ hok).2.2.1, rfl, hp_z⟩
        · -- Triangle stop endpoint (`b = 2`): `triangle_endpoint_unique_avoid`!
          have hf := isCostFn_of_costFn useMod hb2 k_of
          rcases triangle_endpoint_unique_avoid hmin hfam hP₀ hb_eq ha2 hclean hf hmin_phi
              (hp₀_z ▸ hz_reg) hHacc hX_er hz_immov (hp₀_z ▸ hz_soloX) (hp₀_z ▸ he₁N) (hp₀_z ▸ he₂N)
              he12 he₁X he₂X with ⟨hcard_sdiff, hno_end⟩
          have hS_sub : S_ends ⊆ N_in G (Bset G c₀ iS) z \ {e₁, e₂} := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨p, hpF, rfl⟩
            have hp_in := (Finset.mem_filter.mp hpF).1
            have hp_H : p.1.2 = H := (hrun_eq p hp_in).2.1.symm.trans (Finset.mem_filter.mp hpF).2.1
            have hp_z : (getOut p hp_in).ar.p_last = z := (hrun_eq p hp_in).2.2.1.symm.trans (Finset.mem_filter.mp hpF).2.2
            have hok := (Finset.mem_filter.mp hp_in).2.choose
            have hfe : fEnd p = (getOut p hp_in).ar.u_last := by simp only [fEnd, hp_in, ↓reduceDIte]
            rw [hfe]
            refine Finset.mem_sdiff.mpr ⟨mem_N_in.mpr ⟨hp_z ▸ (getOut p hp_in).ar.hlast_adj.symm,
              (getOut p hp_in).ar.hs.hIn_sub (getOut p hp_in).ar.hu_last_In⟩, fun hmem => ?_⟩
            have hor : (getOut p hp_in).ar.u_last = e₁ ∨ (getOut p hp_in).ar.u_last = e₂ := by
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Finset.mem_singleton.mp h2)
            have hloss_p : 0 < ∑ x ∈ N_in G (colorClass c₀ X) p.1.1,
                (costFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) -
                 costFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x - 1)) := by
              rw [sum_loss_eq_filter useMod hb2 k_of red rfl (hreq_valid _ _ hok).1]
              exact (hreq_valid _ _ hok).2.2.2.1
            cases hp_H
            exact hno_end _ hor p.1.1 (getHE p.1.1 p.1.2 hok) (getOut p hp_in).ar
              (hreq_valid _ _ hok).1 (hreq_valid _ _ hok).2.2.1 hloss_p
              (hP_end_all p.1.1 p.1.2 hok (getHE p.1.1 p.1.2 hok) (getOut p hp_in).ar)
              (hvf_info_of p.1.1 p.1.2 hok (getHE p.1.1 p.1.2 hok) (getOut p hp_in).ar) rfl hp_z
          have hle := (Finset.card_le_card hS_sub).trans hcard_sdiff
          omega
    · have hemp' : Fib = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      change ∑ p ∈ Fib, (run p).mult ≤ inaccCount G c₀ iS
      rw [hemp', Finset.sum_empty]; exact Nat.zero_le _

/-- **Unified `b ≥ 2` Global Comparison Inequality (eq. (12) `cost`)**:
Given a clean minimizer `(c₀, iL)` of `P` with cost function `costFn useMod b (k_of x)` and a
request rule `ReqOk v H` supplying valid `HelperExitData`, family preservation, helper-count
lower bounds `ρ x`, and helper-degree upper bounds eq. (4), concludes eq. (12):
`∑_{x ∈ red.F, k_x ≥ 2} P_val useMod b (k_of x) (ρ x) (degIn G B₀ x) ≤ 0`! -/
theorem run_comparison_cost_ineq
    (hmin : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (hfam : CleanFamily G r s iS X P) (hP₀ : P c₀ iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (ha2 : 2 ≤ accCount G c₀ iS)
    (hclean : IsClean G c₀ iS) (hX_term : IsTerminal G c₀ iS X)
    (useMod : Bool) (k_of ρ : V → ℕ)
    (hmin_phi : ∀ c' iL', P c' iL' →
      Phi G (fun x D => costFn useMod (inaccCount G c₀ iS) (k_of x) D) c₀ iS X ≤
      Phi G (fun x D => costFn useMod (inaccCount G c₀ iS) (k_of x) D) c' iS X)
    (red : ExhaustiveReduction G s c₀ iS X)
    (ℋ : Finset (Fin r)) (hℋ_sub : ℋ ⊆ (accClasses G c₀ iS).erase X)
    (H_circ : Fin r → Finset V)
    (ReqOk : V → Fin r → Prop)
    (hreq_valid : ∀ v H, ReqOk v H →
      v ∈ Bset G c₀ iS ∧ H ∈ ℋ ∧ 2 ≤ (N_in G (colorClass c₀ X) v).card ∧
      (0 < ∑ x ∈ (N_in G (colorClass c₀ X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
        lamFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x)) ∧
      (∃ p₀ ∈ colorClass c₀ H, N_in G (colorClass c₀ H) v = {p₀}) ∧
      Nonempty (HelperExitData G c₀ iS X H v))
    (hH_circ_immov : ∀ H ∈ ℋ, ∀ z ∈ colorClass c₀ H,
      (∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) z) → z ∈ H_circ H)
    (hP_end_all : ∀ (v : V) (H : Fin r) (_ : ReqOk v H) (he : HelperExitData G c₀ iS X H v)
      (ar' : ActiveRun G c₀ iS X H v he) (c_end : V → Fin r) (iL_end : Fin r),
      IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar'.hs.Hcur → Bset G c_end iS = ar'.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X)
    (hSurv_all : ∀ (v : V) (H : Fin r) (_ : ReqOk v H) (he : HelperExitData G c₀ iS X H v)
      (ar' : ActiveRun G c₀ iS X H v he), inaccCount G c₀ iS = 2 → ar'.hs.SurvivesXSwap)
    (hP_tri_all : ∀ (v : V) (H : Fin r) (_ : ReqOk v H) (he : HelperExitData G c₀ iS X H v)
      (ar' : ActiveRun G c₀ iS X H v he) (u_sw c : V) (c_tri : V → Fin r) (iL_tri : Fin r),
      inaccCount G c₀ iS = 2 →
      u_sw ∈ Bset G c₀ iS → c ∈ colorClass c₀ X → ¬ IsMovable G c₀ iS c →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u_sw).card = 1) →
      IsNearColoring G r s c_tri iS iL_tri →
      (∀ Y ∈ ((accClasses G c₀ iS).erase H).erase X, colorClass c_tri Y = colorClass c₀ Y) →
      colorClass c_tri H = ar'.hs.Hcur →
      colorClass c_tri X = insert u_sw ((colorClass c₀ X).erase c) →
      Bset G c_tri iS = insert c (ar'.hs.Dcur.erase u_sw) →
      IsClean G c_tri iS →
      P c_tri iL_tri ∧ IsTerminal G c_tri iS X)
    (hroot_helpers : ∀ x ∈ red.F, 2 ≤ k_of x →
      0 < lamFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) →
      ∀ v ∈ N_in G (Bset G c₀ iS) x,
        (degIn G (Bset G c₀ iS) v = 0 → ρ x ≤ 2 * (ℋ.filter (fun H => ReqOk v H)).card) ∧
        (1 ≤ degIn G (Bset G c₀ iS) v → ρ x ≤ (ℋ.filter (fun H => ReqOk v H)).card))
    (hhelper_bd : ∀ x ∈ red.F, 2 ≤ k_of x →
      0 < muFn useMod (inaccCount G c₀ iS) (k_of x) (degIn G (Bset G c₀ iS) x) →
      ((∑ H ∈ ℋ, (N_in G (H_circ H) x).card : ℕ) : ℚ) ≤
        2 * (inaccCount G c₀ iS : ℚ) + (k_of x : ℚ) - (degIn G (Bset G c₀ iS) x : ℚ)) :
    ∑ x ∈ red.F.filter (fun x => 2 ≤ k_of x),
      P_val useMod (inaccCount G c₀ iS) (k_of x) (ρ x) (degIn G (Bset G c₀ iS) x) ≤ 0 := by
  have h := run_comparison_cost_ineq_avoid hmin hfam.toAvoid hP₀ hb2 ha2 hclean hX_term useMod k_of ρ (fun _ => ∅)
    hmin_phi red.toReductionData ℋ hℋ_sub H_circ ReqOk hreq_valid hH_circ_immov hP_end_all
    hSurv_all (fun v H hok he ar' u_sw c c_tri iL_tri hb hu _ => hP_tri_all v H hok he ar' u_sw c c_tri iL_tri hb hu)
    (fun x hx hk hl v hv => hroot_helpers x hx hk hl v (Finset.mem_sdiff.mp hv).1) hhelper_bd (fun _ h => by simp at h)
  simpa using h

end UnifiedRunDriver

end KKOre
