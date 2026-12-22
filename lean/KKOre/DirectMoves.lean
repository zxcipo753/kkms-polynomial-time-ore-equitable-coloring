module

public import KKOre.Triangles
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 11: Direct Moves and the Size of the Bottom Group (`witness`, `failed`, `bottom`)

Formalizes Section 11 of `main.tex` (lines 1919–2133):
- `DirectWitnesses`, `no_solo_of_terminal_witness`
- **Lemma 11.1 (`lemma_witness_min`, `lemma_witness`)**: Fixed-exit direct witnesses of degree
  `2b + a - g` missing `P` and all other group witnesses (and free at the clean minimizer).
- **Section 11.1 (`failed_path_test`, eq. (14))**: Failure of the path test at an only-exit helper `H`
  forces `t = 0`, `G.degree v = a + |𝒦|`, `X ∈ 𝒦`, and `N_in G U v = DirectWitnesses G c₀ U H`
  (2 vertices of degree `2b + a - |𝒦|`) for every failed class `U ∈ 𝒦`.
- **Proposition 11.2 (`bottom_parent_children_ge`, eq. (15))**: Every bottom parent in every
  maximum-access near coloring has at least `a - 2` children (`d ≥ a - 2`), whence in every
  open coloring every full accessible class is terminal!
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate
open KKOre.Poly

namespace KKOre

/-! ## Part 1: Direct Witnesses & Lemma 11.1 (`witness`) -/

section WitnessSection
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ}

/-- Direct witnesses in `U` for the move `U → P`. -/
noncomputable abbrev DirectWitnesses (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (c : V → Fin r) (U P : Fin r) : Finset V :=
  (colorClass c U).filter (fun w => Misses G (colorClass c P) w)

/-- At a clean maximum-access coloring, NO original payer `z ∈ B₀` is solo at a movable vertex
of a terminal class `U` (`N_in G (colorClass c U) z ≠ {w}`). -/
lemma no_solo_of_terminal_movable (hmin : IsMinCounterexample r s G)
    {c : V → Fin r} {iS iL U : Fin r}
    (hmax : HasMaxAccess G r s c iS iL) (hb2 : 2 ≤ inaccCount G c iS)
    (hclean : IsClean G c iS) (hU_term : IsTerminal G c iS U)
    {w : V} (hwU : w ∈ colorClass c U) (hw_mov : IsMovable G c iS w) :
    ∀ z ∈ Bset G c iS, N_in G (colorClass c U) z ≠ {w} := by
  intro z hzB hsolo
  have hnear := hmax.1
  let b := inaccCount G c iS
  have hbr : b < r := by have := accCount_pos G c iS; have := accCount_add_inaccCount G c iS; omega
  have hcardB : Fintype.card ↥(Bset G c iS : Set V) = b * s + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact (card_Aset_and_Bset hnear hmin.hfail).2
  let st₀ := TermState.ofBase hnear hU_term.1
  have hD0 : st₀.D = Bset G c iS := TermState.D_ofBase hnear hU_term.1
  have horeB : HasOreDegreeLe (G.induce (Bset G c iS : Set V)) (2 * b) := by
    have h1 := st₀.ore_D hmin.hadm.1 hU_term.1
    let eB : G.induce (st₀.D : Set V) ≃g G.induce (Bset G c iS : Set V) :=
      { toFun := fun q => ⟨q.1, hD0 ▸ q.2⟩, invFun := fun q => ⟨q.1, hD0.symm ▸ q.2⟩
        left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext rfl, map_rel_iff' := Iff.rfl }
    intro x₁ x₂ h12
    have h3 := h1 (eB.symm x₁) (eB.symm x₂) (eB.symm.map_adj_iff.mpr h12)
    rw [eB.symm.degree_eq x₁, eB.symm.degree_eq x₂] at h3; exact h3
  have hcolB : (G.induce (Bset G c iS : Set V)).Colorable b := by
    let eB : inaccClasses G c iS ≃ Fin b := Fintype.equivFinOfCardEq (Fintype.card_coe _)
    refine ⟨Coloring.mk (fun q : ↥(Bset G c iS : Set V) => eB ⟨c q.1, (Finset.mem_filter.mp q.2).2⟩) ?_⟩
    intro x₁ x₂ h12 hEq; exact hnear.2.1 x₁.1 x₂.1 h12 (congrArg Subtype.val (eB.injective hEq))
  have hbal := balance_delete_from_clean hmin (G.induce (Bset G c iS : Set V)) hb2 hbr hcardB horeB hcolB hclean ⟨z, hzB⟩
  let eDel : G.induce (st₀.D.erase z : Set V) ≃g
      ((G.induce (Bset G c iS : Set V)).induce {q : ↥(Bset G c iS : Set V) | q ≠ ⟨z, hzB⟩}) :=
    { toFun := fun q => ⟨⟨q.1, hD0 ▸ (Finset.mem_erase.mp q.2).2⟩, fun h => (Finset.mem_erase.mp q.2).1 (congrArg Subtype.val h)⟩
      invFun := fun q => ⟨q.1.1, Finset.mem_erase.mpr ⟨fun h => q.2 (Subtype.ext h), hD0.symm ▸ q.1.2⟩⟩
      left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext (Subtype.ext rfl), map_rel_iff' := Iff.rfl }
  have hz_del : st₀.IsDeletable z := ⟨by rwa [hD0], equitablyColorableFin_of_iso_cast' eDel hbal⟩
  have ha2 : 2 ≤ accCount G c iS := accCount_ge_two hmin hmax
  rcases hw_mov with ⟨_, Y, hYacc, hYU, hmiss⟩
  have hcw : c w = U := (Finset.mem_filter.mp hwU).2
  rw [hcw] at hYU
  exact st₀.solo_immovable hnear hmin.hfail (Or.inr ⟨ha2, hU_term⟩) hz_del
    ⟨by rwa [hD0], hwU, hsolo⟩ ⟨hU_term.2.1, hwU, Y, Finset.mem_erase.mpr ⟨hYU, hYacc⟩, hmiss⟩

/-- The fixed-exit comparison family of Lemma 11.1 (`witness`):
keeps outside classes `acc₀ \ 𝒢` fixed, preserves all required outside contacts
`(acc₀ \ 𝒢).erase P_ex` for group members, preserves exact witness sets `DirectWitnesses G c U P_ex`
for all `U ∈ 𝒢`, and optionally keeps a specified payer `y_opt ∈ B` fixed in `B`. -/
def WitnessFamily (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    {r : ℕ} (c₀ : V → Fin r) (iS : Fin r) (𝒢 : Finset (Fin r)) (P_ex : Fin r)
    (y_opt : Option V) (c : V → Fin r) (iL : Fin r) : Prop :=
  HasMaxAccess G r s c iS iL ∧
  accClasses G c iS = accClasses G c₀ iS ∧
  (∀ Z ∈ accClasses G c₀ iS \ 𝒢, colorClass c Z = colorClass c₀ Z) ∧
  (∀ U ∈ 𝒢, ∀ x ∈ colorClass c U, ∀ Z ∈ (accClasses G c₀ iS \ 𝒢).erase P_ex,
    Meets G (colorClass c₀ Z) x) ∧
  (∀ U ∈ 𝒢, DirectWitnesses G c U P_ex = DirectWitnesses G c₀ U P_ex) ∧
  (∀ y : V, y_opt = some y → y ∈ Bset G c iS)

/-- Helper: transfer `ReachesIn` along identical color classes across colorings. -/
private lemma reachesIn_transfer {c c' : V → Fin r} {S₁ S₂ : Finset (Fin r)} {u t : Fin r}
    (h : ReachesIn G c S₁ u t) (hsub : S₁ ⊆ S₂)
    (hcol : ∀ A ∈ S₁, colorClass c' A = colorClass c A) :
    ReachesIn G c' S₂ u t := by
  rcases h with ⟨hu, hrt⟩
  refine ⟨hsub hu, ?_⟩
  induction hrt with
  | refl => exact .refl
  | @tail A B _ hst ih =>
    rcases hst with ⟨hA, hB, ⟨w, hne, hcw, hmw⟩⟩
    refine Relation.ReflTransGen.tail ih ⟨hsub hA, hsub hB, w, hne, ?_, fun q hq => hmw q (hcol B hB ▸ hq)⟩
    have hw : w ∈ colorClass c' A := by rw [hcol A hA]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
    exact (Finset.mem_filter.mp hw).2

/-- Helper: any `c'` agreeing with `c` on `acc₀ \ 𝒢` and preserving `DirectWitnesses` on `𝒢`
preserves `accClasses` when `c` has max access and outside classes reach `iS` among themselves. -/
private lemma accClasses_eq_of_outside_unchanged {c c' : V → Fin r} {iS iL iL' : Fin r}
    (hmax : HasMaxAccess G r s c iS iL) (hnear' : IsNearColoring G r s c' iS iL')
    (hacc_sub : ∀ Z ∈ accClasses G c iS, ReachesIn G c' (accClasses G c iS) Z iS) :
    accClasses G c' iS = accClasses G c iS := by
  have hsub : accClasses G c iS ⊆ accClasses G c' iS := fun Z hZ =>
    (mem_accClasses_iff G c' iS Z).mpr (reachesIn_mono (Finset.subset_univ _) (hacc_sub Z hZ))
  exact (Finset.eq_of_subset_of_card_le hsub (hmax.2 c' iS iL' hnear')).symm

/-- **Lemma 11.1 (`witness`) — Clean Minimizer Form (`lemma_witness_min`)**:
Returns a clean minimizer `(c_min, iL_min)` in `WitnessFamily` where target `X ∈ 𝒢` contains
at least two vertices of degree `2b + a - g` in `DirectWitnesses G c_min X P_ex` (= `DirectWitnesses G c₀ X P_ex`)
that miss `P_ex` AND miss EVERY `U ∈ 𝒢.erase X` (as full classes in `c_min`!).
Supports an optional `y_opt = some y` whose 2 neighbors in `DirectWitnesses G c₀ X P_ex` keep `y ∈ B`
(used directly in Lemma 12.2 `shift`!). -/
theorem lemma_witness_min (hmin : IsMinCounterexample r s G)
    {c₀ : V → Fin r} {iS iL : Fin r} (hmax₀ : HasMaxAccess G r s c₀ iS iL)
    {𝒢 : Finset (Fin r)} (h𝒢_sub : 𝒢 ⊆ (accClasses G c₀ iS).erase iS)
    {P_ex : Fin r} (hP_out : P_ex ∈ accClasses G c₀ iS \ 𝒢)
    (hout_reach : ∀ Z ∈ accClasses G c₀ iS \ 𝒢, ReachesIn G c₀ (accClasses G c₀ iS \ 𝒢) Z iS)
    (hout_contacts : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c₀ U, ∀ Z ∈ (accClasses G c₀ iS \ 𝒢).erase P_ex,
      Meets G (colorClass c₀ Z) x)
    {X : Fin r} (hX_mem : X ∈ 𝒢)
    (y_opt : Option V)
    (hy_ok : ∀ y : V, y_opt = some y →
      y ∈ Bset G c₀ iS ∧ 2 ≤ (N_in G (DirectWitnesses G c₀ X P_ex) y).card ∧
      G.degree y = 2 * accCount G c₀ iS - 1)
    (h𝒢_term_fam : ∀ c' iL', WitnessFamily G s c₀ iS 𝒢 P_ex y_opt c' iL' →
      ∀ U ∈ 𝒢, IsTerminal G c' iS U) :
    ∃ c_min iL_min,
      WitnessFamily G s c₀ iS 𝒢 P_ex y_opt c_min iL_min ∧
      IsClean G c_min iS ∧
      2 ≤ ((DirectWitnesses G c_min X P_ex).filter (fun w =>
        G.degree w = 2 * inaccCount G c₀ iS + accCount G c₀ iS - 𝒢.card ∧
        ∀ U ∈ 𝒢.erase X, Misses G (colorClass c_min U) w)).card := by
  let acc₀ := accClasses G c₀ iS
  let a := accCount G c₀ iS
  let b := inaccCount G c₀ iS
  let g := 𝒢.card
  let ℋ := 𝒢.erase X
  let Out := acc₀ \ 𝒢
  let ReqOut := Out.erase P_ex
  have hb2 : 2 ≤ b := inaccCount_ge_two hmin hmax₀.1
  have ha2 : 2 ≤ a := accCount_ge_two hmin hmax₀
  have hP_acc : P_ex ∈ acc₀ := (Finset.mem_sdiff.mp hP_out).1
  have hP_not𝒢 : P_ex ∉ 𝒢 := (Finset.mem_sdiff.mp hP_out).2
  have hX_acc : X ∈ acc₀ := (Finset.mem_erase.mp (h𝒢_sub hX_mem)).2
  have hXS : X ≠ iS := (Finset.mem_erase.mp (h𝒢_sub hX_mem)).1
  have h𝒢_acc : 𝒢 ⊆ acc₀ := fun U hU => (Finset.mem_erase.mp (h𝒢_sub hU)).2
  have hcard_Out : Out.card = a - g := by
    have := Finset.card_sdiff_add_card_eq_card h𝒢_acc; change Out.card + g = a at this; omega
  have hcard_ReqOut : ReqOut.card = a - g - 1 := by
    have := Finset.card_erase_add_one hP_out; change ReqOut.card + 1 = Out.card at this; omega
  have hg_pos : 1 ≤ g := Finset.card_pos.mpr ⟨X, hX_mem⟩
  have hg_lt_a : g < a := by
    have h1 := Finset.card_le_card h𝒢_sub
    have h2 := Finset.card_erase_add_one (mem_accClasses_self G c₀ iS)
    change g ≤ ((accClasses G c₀ iS).erase iS).card at h1
    change ((accClasses G c₀ iS).erase iS).card + 1 = a at h2
    omega
  have hcard_ℋ : ℋ.card = g - 1 := by
    have := Finset.card_erase_add_one hX_mem; change ℋ.card + 1 = g at this; omega
  let P_fam := WitnessFamily G s c₀ iS 𝒢 P_ex y_opt
  -- Step 1: Verify `CleanFamily G r s iS X P_fam`!
  have hP₀ : P_fam c₀ iL :=
    ⟨hmax₀, rfl, fun _ _ => rfl, hout_contacts, fun _ _ => rfl, fun y hy => (hy_ok y hy).1⟩
  have hfam : CleanFamily G r s iS X P_fam := by
    refine ⟨⟨c₀, iL, hP₀⟩, fun c iL' hc => ⟨hc.1, Or.inr ⟨by unfold accCount; rw [hc.2.1]; exact ha2,
      h𝒢_term_fam c iL' hc X hX_mem⟩⟩, ?_⟩
    intro c iL' c' iL'' hc hnear' hexch
    rcases hc with ⟨hmax_c, hacc_c, hout_c, hcont_c, hwit_c, hy_c⟩
    have hX_term_c := h𝒢_term_fam c iL' ⟨hmax_c, hacc_c, hout_c, hcont_c, hwit_c, hy_c⟩ X hX_mem
    have hacc_c' : accClasses G c' iS = acc₀ := by
      have hreach : ∀ Z ∈ acc₀, ReachesIn G c' acc₀ Z iS := by
        intro Z hZ
        by_cases hZX : Z = X
        · subst Z
          -- `X` is terminal in `c`, wait: does `X` still reach `iS` in `c'`?
          -- Take any original movable witness `m ∈ colorClass c X` (`exists_movable_of_acc_ne`);
          -- `hexch.2.1` keeps `m ∈ colorClass c' X`, and its target `Y ∈ acc₀.erase X` is unchanged in `c'`!
          obtain ⟨m, hmX, hm_mov⟩ := exists_movable_of_acc_ne (show X ∈ accClasses G c iS by rw [hacc_c]; exact hX_acc) hXS
          rcases hm_mov with ⟨_, Y, hYacc, hYX, hmiss⟩
          have hY_er : Y ∈ (accClasses G c iS).erase X :=
            Finset.mem_erase.mpr ⟨by rw [(Finset.mem_filter.mp hmX).2] at hYX; exact hYX, hYacc⟩
          have hY_acc0 : Y ∈ acc₀ := by dsimp only [acc₀]; rw [← hacc_c]; exact hYacc
          have hstep : ReachesIn G c' acc₀ X Y := reachesIn_step hX_acc hY_acc0
            ⟨m, (Finset.mem_erase.mp hY_er).1.symm, (Finset.mem_filter.mp (hexch.2.1 m hmX ⟨(Finset.mem_filter.mp hmX).2.symm ▸ hX_term_c.1, Y, hYacc, hYX, hmiss⟩)).2,
              fun q hq => hmiss q (hexch.1 Y hY_er ▸ hq)⟩
          have hY_reach : ReachesIn G c' acc₀ Y iS :=
            reachesIn_transfer (hX_term_c.2.2 Y hYacc (Finset.mem_erase.mp hY_er).1)
              (fun A hA => by dsimp only [acc₀]; rw [← hacc_c]; exact (Finset.mem_erase.mp hA).2) hexch.1
          exact reachesIn_trans hstep hY_reach
        · exact reachesIn_transfer (hX_term_c.2.2 Z (by rw [hacc_c]; exact hZ) hZX)
            (fun A hA => by dsimp only [acc₀]; rw [← hacc_c]; exact (Finset.mem_erase.mp hA).2) hexch.1
      have h1 := accClasses_eq_of_outside_unchanged hmax_c hnear' (by rw [hacc_c]; exact hreach)
      exact h1.trans hacc_c
    have hmax_c' : HasMaxAccess G r s c' iS iL'' :=
      ⟨hnear', fun c'' iS'' iL''' hn'' => by
        have h1 := hmax_c.2 c'' iS'' iL''' hn''
        unfold accCount at h1 ⊢; rw [hacc_c']; rw [hacc_c] at h1; exact h1⟩
    have hout_c' : ∀ Z ∈ Out, colorClass c' Z = colorClass c₀ Z := fun Z hZ => by
      have hZX : Z ≠ X := fun h => (Finset.mem_sdiff.mp hZ).2 (h ▸ hX_mem)
      exact (hexch.1 Z (Finset.mem_erase.mpr ⟨hZX, hacc_c.symm ▸ (Finset.mem_sdiff.mp hZ).1⟩)).trans (hout_c Z hZ)
    have hP_eq_c' : colorClass c' P_ex = colorClass c₀ P_ex := hout_c' P_ex hP_out
    have hP_eq_c : colorClass c P_ex = colorClass c₀ P_ex := hout_c P_ex hP_out
    have hcont_c' : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c' U, ∀ Z ∈ ReqOut, Meets G (colorClass c₀ Z) x := by
      intro U hU x hxU Z hZ
      by_cases hUX : U = X
      · subst U
        by_cases hx_old : x ∈ colorClass c X
        · exact hcont_c X hX_mem x hx_old Z hZ
        · have hxB : x ∈ Bset G c iS := (hexch.2.2 x (Finset.mem_sdiff.mpr ⟨hxU, hx_old⟩)).1
          rcases Bset_meets_acc hxB (show Z ∈ accClasses G c iS by rw [hacc_c]; exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).1) with ⟨q, hqZ, hxq⟩
          exact ⟨q, hout_c Z (Finset.mem_erase.mp hZ).2 ▸ hqZ, hxq⟩
      · have hx_old : x ∈ colorClass c U := by
          rw [hexch.1 U (Finset.mem_erase.mpr ⟨hUX, hacc_c.symm ▸ h𝒢_acc hU⟩)] at hxU; exact hxU
        exact hcont_c U hU x hx_old Z hZ
    have hwit_c' : ∀ U ∈ 𝒢, DirectWitnesses G c' U P_ex = DirectWitnesses G c₀ U P_ex := by
      intro U hU
      by_cases hUX : U = X
      · subst U; rw [← hwit_c X hX_mem]
        ext w; simp only [DirectWitnesses, Finset.mem_filter, hP_eq_c', hP_eq_c]
        constructor
        · rintro ⟨hwX', hmiss⟩
          by_cases hwX : w ∈ colorClass c X
          · exact ⟨hwX, hmiss⟩
          · exfalso
            have hwB : w ∈ Bset G c iS := (hexch.2.2 w (Finset.mem_sdiff.mpr ⟨hwX', hwX⟩)).1
            rcases Bset_meets_acc hwB (show P_ex ∈ accClasses G c iS by rw [hacc_c]; exact hP_acc) with ⟨q, hqP, hwq⟩
            exact hmiss q (hP_eq_c ▸ hqP) hwq
        · rintro ⟨hwX, hmiss⟩
          have hw_mov : IsMovable G c iS w :=
            ⟨(Finset.mem_filter.mp hwX).2.symm ▸ (hacc_c.symm ▸ hX_acc), P_ex, hacc_c.symm ▸ hP_acc,
              by rw [(Finset.mem_filter.mp hwX).2]; exact fun h => hP_not𝒢 (h ▸ hX_mem),
              fun q hq => hmiss q (hP_eq_c ▸ hq)⟩
          exact ⟨hexch.2.1 w hwX hw_mov, hmiss⟩
      · have hU_eq : colorClass c' U = colorClass c U := hexch.1 U (Finset.mem_erase.mpr ⟨hUX, hacc_c.symm ▸ h𝒢_acc hU⟩)
        rw [← hwit_c U hU]; unfold DirectWitnesses; rw [hU_eq, hP_eq_c', hP_eq_c]
    have hy_c' : ∀ y : V, y_opt = some y → y ∈ Bset G c' iS := by
      intro y hy
      have hyB : y ∈ Bset G c iS := hy_c y hy
      have hy_not_in_c' : ∀ Z ∈ acc₀, y ∉ colorClass c' Z := by
        intro Z hZ hyZ
        by_cases hZX : Z = X
        · subst Z
          have hy_notX : y ∉ colorClass c X := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyB).2).2 ((Finset.mem_filter.mp h).2.symm ▸ (hacc_c.symm ▸ hX_acc))
          have hmiss_mov := (hexch.2.2 y (Finset.mem_sdiff.mpr ⟨hyZ, hy_notX⟩)).2.2
          obtain ⟨w, hwN⟩ := Finset.card_pos.mp (by have := (hy_ok y hy).2.1; omega : 0 < (N_in G (DirectWitnesses G c₀ X P_ex) y).card)
          have hw_w := hwit_c X hX_mem ▸ (mem_N_in.mp hwN).2
          have hwX : w ∈ colorClass c X := (Finset.mem_filter.mp hw_w).1
          have hw_mov : IsMovable G c iS w :=
            ⟨(Finset.mem_filter.mp hwX).2.symm ▸ (hacc_c.symm ▸ hX_acc), P_ex, hacc_c.symm ▸ hP_acc,
              by rw [(Finset.mem_filter.mp hwX).2]; exact fun h => hP_not𝒢 (h ▸ hX_mem),
              (Finset.mem_filter.mp hw_w).2⟩
          exact hmiss_mov w hwX hw_mov (mem_N_in.mp hwN).1
        · have hyZ0 : y ∈ colorClass c Z := by
            rw [hexch.1 Z (Finset.mem_erase.mpr ⟨hZX, hacc_c.symm ▸ hZ⟩)] at hyZ; exact hyZ
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyB).2).2 ((Finset.mem_filter.mp hyZ0).2.symm ▸ (hacc_c.symm ▸ hZ))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hc_in => hy_not_in_c' (c' y) (hacc_c' ▸ hc_in) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩⟩
    exact ⟨hmax_c', hacc_c', hout_c', hcont_c', hwit_c', hy_c'⟩
  -- Step 2: Select a clean minimizer `(c_min, iL_min)` with `k_of x = kValNat G a b (g - 1) x`!
  let k_of : V → ℕ := fun x => kValNat G a b ℋ.card x
  let f : V → ℕ → ℚ := fun x D => costFn false b (k_of x) D
  have hf_all : ∀ c iL', P_fam c iL' → IsCostFn (inaccCount G c iS) f := fun c iL' hc => by
    have hbc : inaccCount G c iS = b := by unfold inaccCount inaccClasses; rw [hc.2.1]; rfl
    rw [hbc]
    exact ⟨fun _ _ => costFn_nonneg false hb2 _, fun _ _ _ h => costFn_mono false hb2 h,
      fun _ _ h => costFn_eq_zero_of_le_b_add_one false hb2 h⟩
  have hb2_all : ∀ c iL', P_fam c iL' → 2 ≤ inaccCount G c iS := fun c iL' hc => by
    have hbc : inaccCount G c iS = b := by unfold inaccCount inaccClasses; rw [hc.2.1]; rfl
    rw [hbc]; exact hb2
  obtain ⟨c_min, iL_min, hP_min, hmin_phi, hmax_lg, _, hclean_min, hno_lg_min⟩ :=
    exists_clean_minimizer hmin P_fam hfam hb2_all f hf_all
  have hacc_min : accClasses G c_min iS = acc₀ := hP_min.2.1
  have ha_min : accCount G c_min iS = a := by unfold accCount; rw [hacc_min]; rfl
  have hb_min : inaccCount G c_min iS = b := by unfold inaccCount inaccClasses; rw [hacc_min]; rfl
  have hX_term_min : IsTerminal G c_min iS X := h𝒢_term_fam c_min iL_min hP_min X hX_mem
  obtain ⟨_, ⟨red⟩⟩ := exists_exhaustive_reduction hmin hfam (hb_min.symm ▸ hb2) f (hf_all c_min iL_min hP_min)
    hP_min hmin_phi hmax_lg hclean_min hno_lg_min
  -- Step 3: Run `run_comparison_cost_ineq` on `(c_min, iL_min)` with `ℋ = 𝒢.erase X`, `ρ = k_of`!
  let ReqOk : V → Fin r → Prop := fun v H =>
    v ∈ Bset G c_min iS ∧ H ∈ ℋ ∧ 2 ≤ (N_in G (colorClass c_min X) v).card ∧
    (0 < ∑ x ∈ (N_in G (colorClass c_min X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
      lamFn false b (k_of x) (degIn G (Bset G c_min iS) x)) ∧
    (N_in G (colorClass c_min H) v).card = 1
  have hcost : ∑ x ∈ red.F.filter (fun x => 2 ≤ k_of x),
      P_val false b (k_of x) (k_of x) (degIn G (Bset G c_min iS) x) ≤ 0 := by
    have hrun := run_comparison_cost_ineq hmin hfam hP_min (hb_min.symm ▸ hb2) (ha_min.symm ▸ ha2)
      hclean_min hX_term_min false k_of k_of (by rw [hb_min]; exact hmin_phi) red
      ℋ (fun H hH => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hH).1, hacc_min.symm ▸ h𝒢_acc (Finset.mem_erase.mp hH).2⟩)
      (fun H => colorClass c_min H) ReqOk ?_ (fun _ _ _ hz _ => hz) ?_ ?_ ?_ ?_ ?_
    · rw [hb_min] at hrun; exact hrun
    · -- `hreq_valid`
      intro v H hok
      rcases hok with ⟨hvB, hHℋ, hvX2, hpos, hcard1⟩
      have hH_mem : H ∈ 𝒢 := (Finset.mem_erase.mp hHℋ).2
      have hHX : H ≠ X := (Finset.mem_erase.mp hHℋ).1
      have hH_term : IsTerminal G c_min iS H := h𝒢_term_fam c_min iL_min hP_min H hH_mem
      rcases Finset.card_eq_one.mp hcard1 with ⟨p₀, hp₀⟩
      have hp₀H : p₀ ∈ colorClass c_min H := (mem_N_in.mp (by rw [hp₀]; exact Finset.mem_singleton_self p₀)).2
      exact ⟨hvB, hHℋ, hvX2, by rw [hb_min]; exact hpos, ⟨p₀, hp₀H, hp₀⟩,
        ⟨HelperExitData.terminal ⟨hH_term.1, hHX, hH_term.2.1, hH_term, hX_term_min⟩⟩⟩
    · -- `hP_end_all`: verify `P_fam c_end iL_end ∧ IsTerminal G c_end iS X`!
      intro v H hok he ar' c_end iL_end hc_near hc_oth hc_H hB_end
      have hH_mem : H ∈ 𝒢 := (Finset.mem_erase.mp hok.2.1).2
      have hHX : H ≠ X := (Finset.mem_erase.mp hok.2.1).1
      have hacc_end : accClasses G c_end iS = acc₀ := by
        have hsub : accClasses G c_min iS ⊆ accClasses G c_end iS := fun Y hY =>
          (mem_accClasses_iff G c_end iS Y).mpr
            (reachesIn_mono (Finset.subset_univ _) (ar'.hs.acc_reach_iS hc_oth hc_H Y hY))
        exact ((Finset.eq_of_subset_of_card_le hsub (hP_min.1.2 c_end iS iL_end hc_near)).symm).trans hacc_min
      have hmax_end : HasMaxAccess G r s c_end iS iL_end :=
        ⟨hc_near, fun c'' iS'' iL''' hn'' => by
          have h1 := hP_min.1.2 c'' iS'' iL''' hn''
          unfold accCount at h1 ⊢; rw [hacc_end, ← hacc_min]; exact h1⟩
      have hout_end : ∀ Z ∈ Out, colorClass c_end Z = colorClass c₀ Z := fun Z hZ => by
        have hZH : Z ≠ H := fun h => (Finset.mem_sdiff.mp hZ).2 (h ▸ hH_mem)
        exact (hc_oth Z (Finset.mem_erase.mpr ⟨hZH, hacc_min.symm ▸ (Finset.mem_sdiff.mp hZ).1⟩)).trans (hP_min.2.2.1 Z hZ)
      have hP_eq_end : colorClass c_end P_ex = colorClass c₀ P_ex := hout_end P_ex hP_out
      have hP_eq_min : colorClass c_min P_ex = colorClass c₀ P_ex := hP_min.2.2.1 P_ex hP_out
      have hcont_end : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c_end U, ∀ Z ∈ ReqOut, Meets G (colorClass c₀ Z) x := by
        intro U hU x hxU Z hZ
        by_cases hUH : U = H
        · subst U; rw [hc_H] at hxU
          rcases Finset.mem_union.mp hxU with hxH0 | hxIn
          · exact hP_min.2.2.2.1 H hH_mem x (Finset.mem_sdiff.mp hxH0).1 Z hZ
          · rcases Bset_meets_acc (ar'.hs.hIn_sub hxIn) (hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).1) with ⟨q, hqZ, hxq⟩
            exact ⟨q, hP_min.2.2.1 Z (Finset.mem_erase.mp hZ).2 ▸ hqZ, hxq⟩
        · rw [hc_oth U (Finset.mem_erase.mpr ⟨hUH, hacc_min.symm ▸ h𝒢_acc hU⟩)] at hxU
          exact hP_min.2.2.2.1 U hU x hxU Z hZ
      have hwit_end : ∀ U ∈ 𝒢, DirectWitnesses G c_end U P_ex = DirectWitnesses G c₀ U P_ex := by
        intro U hU; rw [← hP_min.2.2.2.2.1 U hU]
        by_cases hUH : U = H
        · subst U; ext w; simp only [DirectWitnesses, Finset.mem_filter, hc_H, hP_eq_end, hP_eq_min]
          constructor
          · rintro ⟨hwH', hmiss⟩
            rcases Finset.mem_union.mp hwH' with h1 | hIn
            · exact ⟨(Finset.mem_sdiff.mp h1).1, hmiss⟩
            · exfalso
              rcases Bset_meets_acc (ar'.hs.hIn_sub hIn) (hacc_min.symm ▸ hP_acc) with ⟨q, hqP, hwq⟩
              exact hmiss q (hP_eq_min ▸ hqP) hwq
          · rintro ⟨hwH0, hmiss⟩
            refine ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hwH0, fun hwOut => ?_⟩)), hmiss⟩
            -- `w ∈ OutH ⊆ Dcur`, so `ar'.hs.hD_meets_other` says `w` meets `P_ex`, contradicting `hmiss`!
            have hP_erH : P_ex ∈ (accClasses G c_min iS).erase H :=
              Finset.mem_erase.mpr ⟨fun h => hP_not𝒢 (h ▸ hH_mem), hacc_min.symm ▸ hP_acc⟩
            rcases ar'.hs.hD_meets_other w (Finset.mem_union.mpr (Or.inr hwOut)) P_ex hP_erH with ⟨q, hqP, hwq⟩
            exact hmiss q (hP_eq_min ▸ hqP) hwq
        · unfold DirectWitnesses; rw [hc_oth U (Finset.mem_erase.mpr ⟨hUH, hacc_min.symm ▸ h𝒢_acc hU⟩), hP_eq_end, hP_eq_min]
      have hy_end : ∀ y : V, y_opt = some y → y ∈ Bset G c_end iS := by
        intro y hy
        have hyB : y ∈ Bset G c_min iS := hP_min.2.2.2.2.2 y hy
        -- Show `y ∉ ar'.hs.InH` (so `y ∈ B₀ \ InH ⊆ ar'.hs.Dcur = Bset G c_end iS`)!
        -- First `y ≠ v`: `G.degree y = 2a - 1`, whereas any root `v` with `0 < λ(v)` sees some `x ∈ X` of `k_x ≥ 2`,
        -- i.e. `G.degree x ≥ 2b + (a - g) + 1`, wait: `hy_ok` is only used when `g = a - 1` (`k_x = d(x) - 2b`),
        -- so `G.degree x ≥ 2b + 2`, hence by Ore `G.degree v ≤ 2r - (2b + 2) = 2a - 2 < 2a - 1 = G.degree y`!
        -- Wait: for general `g ≤ a - 1`, `G.degree x = 2b + a - 1 - g + k_x ≥ 2b + a - g + 1 ≥ 2b + 2` STILL holds!
        have hyv : y ≠ v := by
          intro hEq; subst hEq
          have hpos_v := hok.2.2.2.1
          have hex : ∃ x ∈ (N_in G (colorClass c_min X) y).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x), True := by
            by_contra h0; push Not at h0
            have hemp : (N_in G (colorClass c_min X) y).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => h0 x hx)
            rw [hemp, Finset.sum_empty] at hpos_v; linarith
          rcases hex with ⟨x, hxF, _⟩
          have hkx : 2 ≤ k_of x := (Finset.mem_filter.mp hxF).2.2
          have hkx_int : 2 ≤ kValInt G a b ℋ.card x := kValNat_ge_two_iff.mp hkx
          have hdx_ge : 2 * b + 2 ≤ G.degree x := by unfold kValInt at hkx_int; omega
          have hor := hmin.hadm.1 y x (mem_N_in.mp (Finset.mem_filter.mp hxF).1).1
          have hr := accCount_add_inaccCount G c₀ iS
          have hdy := (hy_ok y hy).2.2; omega
        have hy_notIn : y ∉ ar'.hs.InH := fun hyIn => by
          -- Every `z ∈ InH \ {v}` is solo in `X` (`ar'.hs.hIn_solo_or_v`), contradicting `2 ≤ (N_in G X y).card`!
          rcases ar'.hs.hIn_solo_or_v y hyIn with hEq | hsolo
          · exact hyv hEq
          · have hX_erH : X ∈ (accClasses G c_min iS).erase H := Finset.mem_erase.mpr ⟨hHX.symm, hacc_min.symm ▸ hX_acc⟩
            have h1 := hsolo X hX_erH
            have hsub : N_in G (DirectWitnesses G c₀ X P_ex) y ⊆ N_in G (colorClass c_min X) y :=
              fun w hw => mem_N_in.mpr ⟨(mem_N_in.mp hw).1, (Finset.mem_filter.mp (hP_min.2.2.2.2.1 X hX_mem ▸ (mem_N_in.mp hw).2)).1⟩
            have h2 := (hy_ok y hy).2.1.trans (Finset.card_le_card hsub)
            omega
        rw [hB_end]; exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hyB, hy_notIn⟩))
      have hP_end_c : P_fam c_end iL_end := ⟨hmax_end, hacc_end, hout_end, hcont_end, hwit_end, hy_end⟩
      exact ⟨hP_end_c, h𝒢_term_fam c_end iL_end hP_end_c X hX_mem⟩
    · -- `hSurv_all`
      intro v H hok he ar' _
      refine survivesXSwap_of_terminal_or_outside ar'.hs hmin hP_min.1 (hb_min.symm ▸ hb2) (ha_min.symm ▸ ha2) hclean_min ?_
      intro U hU
      have hU_acc : U ∈ acc₀ := hacc_min ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2
      by_cases hU𝒢 : U ∈ 𝒢
      · exact Or.inl (h𝒢_term_fam c_min iL_min hP_min U hU𝒢)
      · right; left
        have hsub : Out ⊆ ((accClasses G c_min iS).erase H).erase X := fun Z hZ =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (h ▸ hX_mem),
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (h ▸ (Finset.mem_erase.mp hok.2.1).2),
              hacc_min.symm ▸ (Finset.mem_sdiff.mp hZ).1⟩⟩
        have htr : ReachesIn G c_min Out U iS :=
          reachesIn_transfer (hout_reach U (Finset.mem_sdiff.mpr ⟨hU_acc, hU𝒢⟩)) (Finset.Subset.refl _) hP_min.2.2.1
        exact reachesIn_mono hsub htr
    · -- `hP_tri_all`
      intro v H hok he ar' u_sw c c_tri iL_tri _ huB hcX hc_immov hu_solo hc_near hc_oth hc_H hc_X hB_tri _
      have hH_mem : H ∈ 𝒢 := (Finset.mem_erase.mp hok.2.1).2
      have hHX : H ≠ X := (Finset.mem_erase.mp hok.2.1).1
      have hacc_tri : accClasses G c_tri iS = acc₀ := by
        have hsurv : ar'.hs.SurvivesXSwap := by
          refine survivesXSwap_of_terminal_or_outside ar'.hs hmin hP_min.1 (hb_min.symm ▸ hb2) (ha_min.symm ▸ ha2) hclean_min ?_
          intro U hU
          have hU_acc : U ∈ acc₀ := hacc_min ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2
          by_cases hU𝒢 : U ∈ 𝒢
          · exact Or.inl (h𝒢_term_fam c_min iL_min hP_min U hU𝒢)
          · right; left
            have hsub : Out ⊆ ((accClasses G c_min iS).erase H).erase X := fun Z hZ =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (h ▸ hX_mem),
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hZ).2 (h ▸ hH_mem),
                  hacc_min.symm ▸ (Finset.mem_sdiff.mp hZ).1⟩⟩
            exact reachesIn_mono hsub
              (reachesIn_transfer (hout_reach U (Finset.mem_sdiff.mpr ⟨hU_acc, hU𝒢⟩)) (Finset.Subset.refl _) hP_min.2.2.1)
        have hsub : accClasses G c_min iS ⊆ accClasses G c_tri iS := fun Y hY =>
          (mem_accClasses_iff G c_tri iS Y).mpr
            (reachesIn_mono (Finset.subset_univ _) (hsurv c u_sw hcX hc_immov huB hu_solo c_tri hc_oth hc_H hc_X Y hY))
        exact ((Finset.eq_of_subset_of_card_le hsub (hP_min.1.2 c_tri iS iL_tri hc_near)).symm).trans hacc_min
      have hmax_tri : HasMaxAccess G r s c_tri iS iL_tri :=
        ⟨hc_near, fun c'' iS'' iL''' hn'' => by
          have h1 := hP_min.1.2 c'' iS'' iL''' hn''
          unfold accCount at h1 ⊢; rw [hacc_tri, ← hacc_min]; exact h1⟩
      have hout_tri : ∀ Z ∈ Out, colorClass c_tri Z = colorClass c₀ Z := fun Z hZ => by
        have hZH : Z ≠ H := fun h => (Finset.mem_sdiff.mp hZ).2 (h ▸ hH_mem)
        have hZX : Z ≠ X := fun h => (Finset.mem_sdiff.mp hZ).2 (h ▸ hX_mem)
        exact (hc_oth Z (Finset.mem_erase.mpr ⟨hZX, Finset.mem_erase.mpr ⟨hZH, hacc_min.symm ▸ (Finset.mem_sdiff.mp hZ).1⟩⟩)).trans (hP_min.2.2.1 Z hZ)
      have hP_eq_tri : colorClass c_tri P_ex = colorClass c₀ P_ex := hout_tri P_ex hP_out
      have hP_eq_min : colorClass c_min P_ex = colorClass c₀ P_ex := hP_min.2.2.1 P_ex hP_out
      have hcont_tri : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c_tri U, ∀ Z ∈ ReqOut, Meets G (colorClass c₀ Z) x := by
        intro U hU x hxU Z hZ
        by_cases hUH : U = H
        · subst U; rw [hc_H] at hxU
          rcases Finset.mem_union.mp hxU with h1 | hIn
          · exact hP_min.2.2.2.1 H hH_mem x (Finset.mem_sdiff.mp h1).1 Z hZ
          · rcases Bset_meets_acc (ar'.hs.hIn_sub hIn) (hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).1) with ⟨q, hqZ, hxq⟩
            exact ⟨q, hP_min.2.2.1 Z (Finset.mem_erase.mp hZ).2 ▸ hqZ, hxq⟩
        · by_cases hUX : U = X
          · subst U; rw [hc_X] at hxU
            rcases Finset.mem_insert.mp hxU with rfl | hx_er
            · rcases Bset_meets_acc huB (hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).1) with ⟨q, hqZ, hxq⟩
              exact ⟨q, hP_min.2.2.1 Z (Finset.mem_erase.mp hZ).2 ▸ hqZ, hxq⟩
            · exact hP_min.2.2.2.1 X hX_mem x (Finset.mem_erase.mp hx_er).2 Z hZ
          · rw [hc_oth U (Finset.mem_erase.mpr ⟨hUX, Finset.mem_erase.mpr ⟨hUH, hacc_min.symm ▸ h𝒢_acc hU⟩⟩)] at hxU
            exact hP_min.2.2.2.1 U hU x hxU Z hZ
      have hwit_tri : ∀ U ∈ 𝒢, DirectWitnesses G c_tri U P_ex = DirectWitnesses G c₀ U P_ex := by
        intro U hU; rw [← hP_min.2.2.2.2.1 U hU]
        by_cases hUH : U = H
        · subst U; ext w; simp only [DirectWitnesses, Finset.mem_filter, hc_H, hP_eq_tri, hP_eq_min]
          constructor
          · rintro ⟨hwH', hmiss⟩
            rcases Finset.mem_union.mp hwH' with h1 | hIn
            · exact ⟨(Finset.mem_sdiff.mp h1).1, hmiss⟩
            · exfalso
              rcases Bset_meets_acc (ar'.hs.hIn_sub hIn) (hacc_min.symm ▸ hP_acc) with ⟨q, hqP, hwq⟩
              exact hmiss q (hP_eq_min ▸ hqP) hwq
          · rintro ⟨hwH0, hmiss⟩
            refine ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hwH0, fun hwOut => ?_⟩)), hmiss⟩
            have hP_erH : P_ex ∈ (accClasses G c_min iS).erase H :=
              Finset.mem_erase.mpr ⟨fun h => hP_not𝒢 (h ▸ hH_mem), hacc_min.symm ▸ hP_acc⟩
            rcases ar'.hs.hD_meets_other w (Finset.mem_union.mpr (Or.inr hwOut)) P_ex hP_erH with ⟨q, hqP, hwq⟩
            exact hmiss q (hP_eq_min ▸ hqP) hwq
        · by_cases hUX : U = X
          · subst U; ext w; simp only [DirectWitnesses, Finset.mem_filter, hc_X, hP_eq_tri, hP_eq_min, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨_, hwX⟩, hmiss⟩
              · exfalso
                rcases Bset_meets_acc huB (hacc_min.symm ▸ hP_acc) with ⟨q, hqP, hwq⟩
                exact hmiss q (hP_eq_min ▸ hqP) hwq
              · exact ⟨hwX, hmiss⟩
            · rintro ⟨hwX, hmiss⟩
              have hwc : w ≠ c := fun hEq => hc_immov
                ⟨(Finset.mem_filter.mp hcX).2.symm ▸ (hacc_min.symm ▸ hX_acc), P_ex, hacc_min.symm ▸ hP_acc,
                  by rw [(Finset.mem_filter.mp hcX).2]; exact fun h => hP_not𝒢 (h ▸ hX_mem),
                  fun q hq => hmiss q (hP_eq_min ▸ hq) |> fun h => hEq ▸ h⟩
              exact ⟨Or.inr ⟨hwc, hwX⟩, hmiss⟩
          · unfold DirectWitnesses
            rw [hc_oth U (Finset.mem_erase.mpr ⟨hUX, Finset.mem_erase.mpr ⟨hUH, hacc_min.symm ▸ h𝒢_acc hU⟩⟩), hP_eq_tri, hP_eq_min]
      have hy_tri : ∀ y : V, y_opt = some y → y ∈ Bset G c_tri iS := by
        intro y hy
        have hyB : y ∈ Bset G c_min iS := hP_min.2.2.2.2.2 y hy
        -- `y ≠ u_sw` (since `u_sw` is solo in `X`, whereas `y` has `≥ 2` neighbors in `X`) AND `y ∉ ar'.hs.InH`!
        have hX_erH : X ∈ (accClasses G c_min iS).erase H := Finset.mem_erase.mpr ⟨hHX.symm, hacc_min.symm ▸ hX_acc⟩
        have hy_X2 : 2 ≤ (N_in G (colorClass c_min X) y).card := by
          have hsub : N_in G (DirectWitnesses G c₀ X P_ex) y ⊆ N_in G (colorClass c_min X) y :=
            fun w hw => mem_N_in.mpr ⟨(mem_N_in.mp hw).1, (Finset.mem_filter.mp (hP_min.2.2.2.2.1 X hX_mem ▸ (mem_N_in.mp hw).2)).1⟩
          exact (hy_ok y hy).2.1.trans (Finset.card_le_card hsub)
        have hy_ne_sw : y ≠ u_sw := fun hEq => by have := hu_solo X hX_erH; rw [← hEq] at this; omega
        have hyv : y ≠ v := by
          intro hEq; subst hEq
          have hpos_v := hok.2.2.2.1
          have hex : ∃ x ∈ (N_in G (colorClass c_min X) y).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x), True := by
            by_contra h0; push Not at h0
            have hemp : (N_in G (colorClass c_min X) y).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => h0 x hx)
            rw [hemp, Finset.sum_empty] at hpos_v; linarith
          rcases hex with ⟨x, hxF, _⟩
          have hkx_int : 2 ≤ kValInt G a b ℋ.card x := kValNat_ge_two_iff.mp (Finset.mem_filter.mp hxF).2.2
          have hdx_ge : 2 * b + 2 ≤ G.degree x := by unfold kValInt at hkx_int; omega
          have hor := hmin.hadm.1 y x (mem_N_in.mp (Finset.mem_filter.mp hxF).1).1
          have hr := accCount_add_inaccCount G c₀ iS; have hdy := (hy_ok y hy).2.2; omega
        have hy_notIn : y ∉ ar'.hs.InH := fun hyIn => by
          rcases ar'.hs.hIn_solo_or_v y hyIn with hEq | hsolo
          · exact hyv hEq
          · have := hsolo X hX_erH; omega
        rw [hB_tri]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hy_ne_sw,
          Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hyB, hy_notIn⟩))⟩))
      have hP_tri_c : P_fam c_tri iL_tri := ⟨hmax_tri, hacc_tri, hout_tri, hcont_tri, hwit_tri, hy_tri⟩
      exact ⟨hP_tri_c, h𝒢_term_fam c_tri iL_tri hP_tri_c X hX_mem⟩
    · -- `hroot_helpers`: eq. (5) (`request_count_ge_kVal`) gives `k_x - 1 + t ≤ solo helpers`!
      intro x hxF hkx hlam_pos v hvN
      have hvB : v ∈ Bset G c_min iS := (mem_N_in.mp hvN).2
      have hpos_v : 0 < ∑ y ∈ (N_in G (colorClass c_min X) v).filter (fun y => y ∈ red.F ∧ 2 ≤ k_of y),
          lamFn false b (k_of y) (degIn G (Bset G c_min iS) y) := by
        have hx_in : x ∈ (N_in G (colorClass c_min X) v).filter (fun y => y ∈ red.F ∧ 2 ≤ k_of y) :=
          Finset.mem_filter.mpr ⟨mem_N_in.mpr ⟨(mem_N_in.mp hvN).1.symm, red.hF_X hxF⟩, hxF, hkx⟩
        have hle := Finset.single_le_sum (f := fun y => lamFn false b (k_of y) (degIn G (Bset G c_min iS) y))
          (fun _ _ => lamFn_nonneg false hb2 _) hx_in
        rw [hb_min] at hlam_pos; linarith
      have hrl_pos : 0 < rootLoss false G (accCount G c_min iS) (inaccCount G c_min iS) ℋ.card
          (colorClass c_min X) (Bset G c_min iS) v := by
        unfold rootLoss vertexLam
        have hx_in : x ∈ N_in G (colorClass c_min X) v := mem_N_in.mpr ⟨(mem_N_in.mp hvN).1.symm, red.hF_X hxF⟩
        have hle := Finset.single_le_sum (f := fun y => lamFn false (inaccCount G c_min iS)
            (kValNat G (accCount G c_min iS) (inaccCount G c_min iS) ℋ.card y) (degIn G (Bset G c_min iS) y))
          (fun _ _ => lamFn_nonneg false (hb_min.symm ▸ hb2) _) hx_in
        rw [ha_min, hb_min] at hle ⊢; dsimp only [k_of] at hlam_pos; rw [hb_min] at hlam_pos; linarith
      have hv_X2 : 2 ≤ (N_in G (colorClass c_min X) v).card :=
        root_doubles_in_X hmin hP_min.1 (Or.inr ⟨ha_min.symm ▸ ha2, hX_term_min⟩)
          (hb_min.symm ▸ hb2) hclean_min hno_lg_min false hvB hrl_pos
      have hℋ_sub : ℋ ⊆ (accClasses G c_min iS).erase X := fun H hH =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hH).1, hacc_min.symm ▸ h𝒢_acc (Finset.mem_erase.mp hH).2⟩
      have hreq := request_count_ge_kVal hmin.hadm.1 (hacc_min.symm ▸ hX_acc) hℋ_sub hvB hv_X2 (mem_N_in.mp hvN).1.symm
      rw [ha_min, hb_min] at hreq
      have hfilt_card : ∀ (inst : DecidablePred (fun H => ReqOk v H)),
          (@Finset.filter _ (fun H => ReqOk v H) inst ℋ).card =
          (ℋ.filter (fun H => (N_in G (colorClass c_min H) v).card = 1)).card := fun inst => by
        congr 1; ext H; simp only [Finset.mem_filter, ReqOk]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.2.2.2.2⟩, fun ⟨h1, h2⟩ => ⟨h1, hvB, h1, hv_X2, hpos_v, h2⟩⟩
      rw [hfilt_card]
      have hkx_int : (k_of x : ℤ) = kValInt G a b ℋ.card x :=
        kValNat_eq_of_nonneg (by have := kValNat_ge_two_iff.mp hkx; omega)
      constructor
      · intro hiso; rw [hiso] at hreq; omega
      · intro hge1; omega
    · -- `hhelper_bd` (eq. (4)): `x` meets all `a - g - 1` classes in `ReqOut`, disjoint from `ℋ` and `B`!
      intro x hxF hkx _
      have hxX : x ∈ colorClass c_min X := red.hF_X hxF
      have hdisj_all : Set.PairwiseDisjoint (((ReqOut ∪ ℋ : Finset (Fin r)) : Set (Fin r))) (fun Y => N_in G (colorClass c_min Y) x) := by
        intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
      have hdisj_RB : Disjoint ((ReqOut ∪ ℋ).biUnion (fun Y => N_in G (colorClass c_min Y) x)) (N_in G (Bset G c_min iS) x) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
        have hYacc : Y ∈ accClasses G c_min iS := by
          rw [hacc_min]; rcases Finset.mem_union.mp hY with hR | hH
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hR).2).1
          · exact h𝒢_acc (Finset.mem_erase.mp hH).2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
          ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ hYacc)
      have hsubN : (ReqOut ∪ ℋ).biUnion (fun Y => N_in G (colorClass c_min Y) x) ∪
          N_in G (Bset G c_min iS) x ⊆ G.neighborFinset x := by
        intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp hqY).1
        · exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp h2).1
      have hcle := Finset.card_le_card hsubN
      have hdisj_Rℋ : Disjoint ReqOut ℋ := Finset.disjoint_left.mpr (fun Y hR hH =>
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp hR).2).2 (Finset.mem_erase.mp hH).2)
      rw [Finset.card_union_of_disjoint hdisj_RB, Finset.card_biUnion hdisj_all,
        Finset.sum_union hdisj_Rℋ, SimpleGraph.card_neighborFinset_eq_degree] at hcle
      have hR_lb : a - g - 1 ≤ ∑ Y ∈ ReqOut, (N_in G (colorClass c_min Y) x).card := by
        calc a - g - 1 = ∑ _Y ∈ ReqOut, 1 := by simp [hcard_ReqOut]
          _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
              rcases hP_min.2.2.2.1 X hX_mem x hxX Y hY with ⟨q, hqY, hxq⟩
              exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hxq, (hP_min.2.2.1 Y (Finset.mem_erase.mp hY).2).symm ▸ hqY⟩⟩)
      have hkx_int : (k_of x : ℤ) = kValInt G a b ℋ.card x :=
        kValNat_eq_of_nonneg (by have := kValNat_ge_two_iff.mp hkx; omega)
      have hnat : ((∑ H ∈ ℋ, (N_in G (colorClass c_min H) x).card : ℕ) : ℤ) ≤
          2 * (b : ℤ) + (k_of x : ℤ) - (degIn G (Bset G c_min iS) x : ℤ) := by
        unfold kValInt at hkx_int; unfold degIn; omega
      have hq : (((∑ H ∈ ℋ, (N_in G (colorClass c_min H) x).card : ℕ) : ℤ) : ℚ) ≤
          ((2 * (b : ℤ) + (k_of x : ℤ) - (degIn G (Bset G c_min iS) x : ℤ) : ℤ) : ℚ) := by exact_mod_cast hnat
      rw [hb_min]
      simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hq
  -- Step 4: By `surplus_full_runs`, inactive sites (`k_of x ≤ 1`) contribute `≥ 2` units to surplus!
  have hsurp := red.hsurplus_int; rw [hb_min] at hsurp
  have hinact := (surplus_full_runs hb2 red.F k_of (fun x => degIn G (Bset G c_min iS) x) hsurp hcost).1
  -- Show EVERY `x ∈ red.F` with `k_of x ≤ 1` satisfies `degIn G B x ≤ 2b + 1`, and equality forces:
  -- `G.degree x = 2b + a - g`, `x ∈ DirectWitnesses G c_min X P_ex`, and `∀ U ∈ ℋ, Misses G (colorClass c_min U) x`!
  have hsite : ∀ x ∈ red.F, k_of x ≤ 1 →
      degIn G (Bset G c_min iS) x ≤ 2 * b + 1 ∧
      (degIn G (Bset G c_min iS) x = 2 * b + 1 →
        x ∈ DirectWitnesses G c_min X P_ex ∧
        G.degree x = 2 * b + a - g ∧
        ∀ U ∈ 𝒢.erase X, Misses G (colorClass c_min U) x) := by
    intro x hxF hkx
    have hxX : x ∈ colorClass c_min X := red.hF_X hxF
    have hkx_int : kValInt G a b ℋ.card x ≤ 1 := by
      by_contra h2; push Not at h2; have := kValNat_ge_two_iff.mpr h2; change 2 ≤ k_of x at this; omega
    have hdx_le : G.degree x ≤ 2 * b + a - g := by unfold kValInt at hkx_int; omega
    -- Disjoint neighbors of `x` across `ReqOut`, `P_ex`, `ℋ`, and `Bset G c_min iS`!
    let S_all := insert P_ex (ReqOut ∪ ℋ)
    have hdisj_S : Set.PairwiseDisjoint (S_all : Set (Fin r)) (fun Y => N_in G (colorClass c_min Y) x) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    have hdisj_SB : Disjoint (S_all.biUnion (fun Y => N_in G (colorClass c_min Y) x)) (N_in G (Bset G c_min iS) x) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
      have hYacc : Y ∈ accClasses G c_min iS := by
        rw [hacc_min]; rcases Finset.mem_insert.mp hY with rfl | hY'
        · exact hP_acc
        · rcases Finset.mem_union.mp hY' with hR | hH
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hR).2).1
          · exact h𝒢_acc (Finset.mem_erase.mp hH).2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
        ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ hYacc)
    have hsubN : S_all.biUnion (fun Y => N_in G (colorClass c_min Y) x) ∪
        N_in G (Bset G c_min iS) x ⊆ G.neighborFinset x := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp hqY).1
      · exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp h2).1
    have hcle := Finset.card_le_card hsubN
    have hP_not_RU : P_ex ∉ ReqOut ∪ ℋ := fun h => by
      rcases Finset.mem_union.mp h with hR | hH
      · exact (Finset.mem_erase.mp hR).1 rfl
      · exact hP_not𝒢 (Finset.mem_erase.mp hH).2
    have hdisj_Rℋ : Disjoint ReqOut ℋ := Finset.disjoint_left.mpr (fun Y hR hH =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp hR).2).2 (Finset.mem_erase.mp hH).2)
    rw [Finset.card_union_of_disjoint hdisj_SB, Finset.card_biUnion hdisj_S,
      Finset.sum_insert hP_not_RU, Finset.sum_union hdisj_Rℋ,
      SimpleGraph.card_neighborFinset_eq_degree] at hcle
    have hR_lb : a - g - 1 ≤ ∑ Y ∈ ReqOut, (N_in G (colorClass c_min Y) x).card := by
      calc a - g - 1 = ∑ _Y ∈ ReqOut, 1 := by simp [hcard_ReqOut]
        _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
            rcases hP_min.2.2.2.1 X hX_mem x hxX Y hY with ⟨q, hqY, hxq⟩
            exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hxq, (hP_min.2.2.1 Y (Finset.mem_erase.mp hY).2).symm ▸ hqY⟩⟩)
    unfold degIn; dsimp only [a, b, g] at hdx_le hR_lb hg_lt_a ⊢; refine ⟨by omega, fun hdeg_eq => ?_⟩
    have hNP0 : (N_in G (colorClass c_min P_ex) x).card = 0 := by omega
    have hNℋ0 : ∑ Y ∈ 𝒢.erase X, (N_in G (colorClass c_min Y) x).card = 0 := by
      change ∑ Y ∈ ℋ, (N_in G (colorClass c_min Y) x).card = 0; omega
    refine ⟨Finset.mem_filter.mpr ⟨hxX, fun q hq hadj => by
        have := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩; omega⟩,
      by omega, fun U hU q hq hadj => by
        have hpos : 0 < (N_in G (colorClass c_min U) x).card := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩
        have hle := Finset.single_le_sum (f := fun Y => (N_in G (colorClass c_min Y) x).card) (fun _ _ => Nat.zero_le _) hU
        omega⟩
  -- Every site in `S_good := (red.F.filter (fun x => k_of x ≤ 1)).filter (fun x => degIn G B x = 2 * b + 1)`
  -- contributes `1`, and every other inactive site contributes `≤ 0`, so `2 ≤ S_good.card`!
  let S_good := (red.F.filter (fun x => k_of x ≤ 1)).filter (fun x => degIn G (Bset G c_min iS) x = 2 * b + 1)
  have hS_card : 2 ≤ S_good.card := by
    have hsum_le : ∑ x ∈ red.F.filter (fun x => k_of x ≤ 1), ((degIn G (Bset G c_min iS) x : ℤ) - 2 * (b : ℤ)) ≤
        (S_good.card : ℤ) := by
      calc _ ≤ ∑ x ∈ red.F.filter (fun x => k_of x ≤ 1),
              if degIn G (Bset G c_min iS) x = 2 * b + 1 then (1 : ℤ) else 0 :=
            Finset.sum_le_sum (fun x hx => by
              have hle := (hsite x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2).1
              split_ifs <;> omega)
        _ = (S_good.card : ℤ) := by rw [← Finset.sum_filter]; simp [S_good]
    omega
  refine ⟨c_min, iL_min, hP_min, hclean_min, hS_card.trans (Finset.card_le_card (fun x hx => ?_))⟩
  have hx1 := (Finset.mem_filter.mp hx).1
  rcases (hsite x (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx1).2).2 (Finset.mem_filter.mp hx).2 with
    ⟨hwit, hdeg, hmiss⟩
  exact Finset.mem_filter.mpr ⟨hwit, hdeg, hmiss⟩

/-- **Lemma 11.1 (`witness`)** in the starting coloring `c₀`! -/
theorem lemma_witness (hmin : IsMinCounterexample r s G)
    {c₀ : V → Fin r} {iS iL : Fin r} (hmax₀ : HasMaxAccess G r s c₀ iS iL)
    {𝒢 : Finset (Fin r)} (h𝒢_sub : 𝒢 ⊆ (accClasses G c₀ iS).erase iS)
    {P_ex : Fin r} (hP_out : P_ex ∈ accClasses G c₀ iS \ 𝒢)
    (hout_reach : ∀ Z ∈ accClasses G c₀ iS \ 𝒢, ReachesIn G c₀ (accClasses G c₀ iS \ 𝒢) Z iS)
    (hout_contacts : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c₀ U, ∀ Z ∈ (accClasses G c₀ iS \ 𝒢).erase P_ex,
      Meets G (colorClass c₀ Z) x)
    (h𝒢_term_fam : ∀ c' iL', WitnessFamily G s c₀ iS 𝒢 P_ex none c' iL' →
      ∀ U ∈ 𝒢, IsTerminal G c' iS U)
    {X : Fin r} (hX_mem : X ∈ 𝒢) :
    2 ≤ ((DirectWitnesses G c₀ X P_ex).filter (fun w =>
      G.degree w = 2 * inaccCount G c₀ iS + accCount G c₀ iS - 𝒢.card ∧
      ∀ U ∈ 𝒢.erase X, ∀ w' ∈ DirectWitnesses G c₀ U P_ex, ¬ G.Adj w w')).card := by
  obtain ⟨c_min, _, hP_min, _, hcard⟩ :=
    lemma_witness_min hmin hmax₀ h𝒢_sub hP_out hout_reach hout_contacts hX_mem none (fun _ h => by cases h) h𝒢_term_fam
  refine hcard.trans (Finset.card_le_card (fun w hw => ?_))
  rcases Finset.mem_filter.mp hw with ⟨hw_min, hdeg, hmiss⟩
  refine Finset.mem_filter.mpr ⟨hP_min.2.2.2.2.1 X hX_mem ▸ hw_min, hdeg, fun U hU w' hw' => ?_⟩
  have hw'_min : w' ∈ colorClass c_min U :=
    (Finset.mem_filter.mp (hP_min.2.2.2.2.1 U (Finset.mem_erase.mp hU).2 ▸ hw')).1
  exact hmiss U hU w' hw'_min

end WitnessSection

/-! ## Part 2: Section 11.1 — When a Path Test Fails (`failed_path_test`, eq. (14)) -/

section FailedPathTest
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ}

/-- **Section 11.1 (`failed`, eq. (14))**:
When `H` is the only outside exit of a terminal group `𝒰` (`X ∈ 𝒰`, `iS ∉ 𝒰`) where every class
in `𝒰` reaches `H` directly (or in `𝒰`), and root `v ∈ B₀` (`2 ≤ d_X(v)`, `N_H(v) = {p₀}`)
FAILS the path test for `OnlyExitHelperData` at `H`:
let `𝒦` be the nonempty set of failed classes in `𝒰` (`j := 𝒦.card`).
Whenever `WitnessFamily` on `𝒦` with exit `H` preserves terminality of `𝒦`:
1. `degIn G B₀ v = 0` (`t = 0`), `G.degree v = a + j`, `X ∈ 𝒦`;
2. Every `U ∈ 𝒦` has `N_in G (colorClass c₀ U) v = DirectWitnesses G c₀ U H`, of size `2`,
   with both vertices having degree `2b + a - j`! -/
theorem failed_path_test (hmin : IsMinCounterexample r s G)
    {c₀ : V → Fin r} {iS iL X H : Fin r}
    (hmax₀ : HasMaxAccess G r s c₀ iS iL) (_hb2 : 2 ≤ inaccCount G c₀ iS)
    (_hclean : IsClean G c₀ iS)
    {𝒰 : Finset (Fin r)} (hH_acc : H ∈ accClasses G c₀ iS)
    (h𝒰_sub : 𝒰 ⊆ (accClasses G c₀ iS).erase H)
    (hX_mem : X ∈ 𝒰) (hS_not : iS ∉ 𝒰)
    (_h𝒰_term : ∀ U ∈ 𝒰, IsTerminal G c₀ iS U)
    (hout_reach : ∀ Z ∈ accClasses G c₀ iS \ 𝒰, ReachesIn G c₀ (accClasses G c₀ iS \ 𝒰) Z iS)
    (honly_exit : ∀ U ∈ 𝒰, ∀ Z ∈ (accClasses G c₀ iS \ 𝒰).erase H, ¬ MoveArc G c₀ U Z)
    {v : V} (hvB : v ∈ Bset G c₀ iS) (hvX2 : 2 ≤ (N_in G (colorClass c₀ X) v).card)
    (hfail_test : ¬ ∀ U ∈ 𝒰, ∃ U_last ∈ 𝒰, ReachesIn G c₀ 𝒰 U U_last ∧
      ∃ w_last ∈ DirectWitnesses G c₀ U_last H, ¬ G.Adj w_last v)
    (h𝒦_term : ∀ (𝒦 : Finset (Fin r)), 𝒦 ⊆ 𝒰 → 𝒦.Nonempty →
      ∀ c' iL', WitnessFamily G s c₀ iS 𝒦 H none c' iL' → ∀ U ∈ 𝒦, IsTerminal G c' iS U) :
    let 𝒦 := 𝒰.filter (fun U => ¬ ∃ U_last ∈ 𝒰, ReachesIn G c₀ 𝒰 U U_last ∧
      ∃ w_last ∈ DirectWitnesses G c₀ U_last H, ¬ G.Adj w_last v)
    𝒦.Nonempty ∧ 𝒦 ⊆ 𝒰 ∧ X ∈ 𝒦 ∧
    degIn G (Bset G c₀ iS) v = 0 ∧
    G.degree v = accCount G c₀ iS + 𝒦.card ∧
    (∀ U ∈ 𝒦,
      (DirectWitnesses G c₀ U H).card = 2 ∧
      N_in G (colorClass c₀ U) v = DirectWitnesses G c₀ U H ∧
      ∀ w ∈ DirectWitnesses G c₀ U H, G.degree w = 2 * inaccCount G c₀ iS + accCount G c₀ iS - 𝒦.card) := by
  intro 𝒦
  let acc₀ := accClasses G c₀ iS
  let a := accCount G c₀ iS
  let b := inaccCount G c₀ iS
  have h𝒦_sub_𝒰 : 𝒦 ⊆ 𝒰 := Finset.filter_subset _ _
  have h𝒦_ne : 𝒦.Nonempty := by
    push Not at hfail_test
    rcases hfail_test with ⟨U, hU, hnot⟩
    exact ⟨U, Finset.mem_filter.mpr ⟨hU, fun ⟨U_l, hUl, hr, w, hw, hwv⟩ => hwv (hnot U_l hUl hr w hw)⟩⟩
  have h𝒦_sub_erS : 𝒦 ⊆ acc₀.erase iS := fun U hU =>
    Finset.mem_erase.mpr ⟨fun h => hS_not (h ▸ h𝒦_sub_𝒰 hU), (Finset.mem_erase.mp (h𝒰_sub (h𝒦_sub_𝒰 hU))).2⟩
  have hH_out : H ∈ acc₀ \ 𝒦 :=
    Finset.mem_sdiff.mpr ⟨hH_acc, fun h => (Finset.mem_erase.mp (h𝒰_sub (h𝒦_sub_𝒰 h))).1 rfl⟩
  -- 1. Every `Z ∈ acc₀ \ 𝒦` reaches `iS` inside `acc₀ \ 𝒦`!
  have hout_reach_𝒦 : ∀ Z ∈ acc₀ \ 𝒦, ReachesIn G c₀ (acc₀ \ 𝒦) Z iS := by
    intro Z hZ
    have hZ_acc := (Finset.mem_sdiff.mp hZ).1
    have hZ_not𝒦 := (Finset.mem_sdiff.mp hZ).2
    by_cases hZ𝒰 : Z ∈ 𝒰
    · have hex : ∃ U_last ∈ 𝒰, ReachesIn G c₀ 𝒰 Z U_last ∧ ∃ w_last ∈ DirectWitnesses G c₀ U_last H, ¬ G.Adj w_last v := by
        by_contra hn; exact hZ_not𝒦 (Finset.mem_filter.mpr ⟨hZ𝒰, hn⟩)
      rcases hex with ⟨U_last, hUl, hreach_U, w_last, hw_last, hwv⟩
      -- Every class on the path from `Z` to `U_last` inside `𝒰` ALSO lies in `𝒰 \ 𝒦`!
      have hZU_out : ReachesIn G c₀ (acc₀ \ 𝒦) Z U_last := by
        obtain ⟨p, _, hp_mem, hp_hd, hp_ls, hp_ch⟩ := exists_simple_path_of_reachesIn hreach_U
        -- Every `Y ∈ p` reaches `U_last` inside `𝒰`, hence `Y ∉ 𝒦`!
        have hp_out : ∀ Y ∈ p, Y ∈ acc₀ \ 𝒦 := by
          intro Y hY
          have hY𝒰 := hp_mem Y hY
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (h𝒰_sub hY𝒰)).2, fun hY𝒦 => ?_⟩
          rcases List.append_of_mem hY with ⟨l₁, l₂, hp_eq⟩
          have hch_suf : (Y :: l₂).IsChain (MoveArc G c₀) := by
            rw [hp_eq] at hp_ch; exact (List.isChain_append.mp hp_ch).2.1
          have hls_suf : (Y :: l₂).getLast? = some U_last := by
            rw [hp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hp_ls; exact hp_ls
          have hY_reach_Ul : ReachesIn G c₀ 𝒰 Y U_last :=
            reachesIn_of_chain (fun A hA => hp_mem A (by rw [hp_eq]; exact List.mem_append_right l₁ hA)) rfl hls_suf hch_suf
          exact (Finset.mem_filter.mp hY𝒦).2 ⟨U_last, hUl, hY_reach_Ul, w_last, hw_last, hwv⟩
        exact reachesIn_of_chain hp_out hp_hd hp_ls hp_ch
      have hUl_H : ReachesIn G c₀ (acc₀ \ 𝒦) U_last H :=
        reachesIn_step (reachesIn_end_mem hZU_out) hH_out
          ⟨w_last, (Finset.mem_erase.mp (h𝒰_sub hUl)).1, (Finset.mem_filter.mp (Finset.mem_filter.mp hw_last).1).2,
            (Finset.mem_filter.mp hw_last).2⟩
      have hH_iS : ReachesIn G c₀ (acc₀ \ 𝒦) H iS :=
        reachesIn_mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h𝒦_sub_𝒰)
          (hout_reach H (Finset.mem_sdiff.mpr ⟨hH_acc, fun h => (Finset.mem_erase.mp (h𝒰_sub h)).1 rfl⟩))
      exact reachesIn_trans hZU_out (reachesIn_trans hUl_H hH_iS)
    · exact reachesIn_mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h𝒦_sub_𝒰)
        (hout_reach Z (Finset.mem_sdiff.mpr ⟨hZ_acc, hZ𝒰⟩))
  -- 2. No `U ∈ 𝒦` has a move arc to any `Z ∈ (acc₀ \ 𝒦).erase H`, so every `x ∈ U` meets every such `Z`!
  have hout_contacts_𝒦 : ∀ U ∈ 𝒦, ∀ x ∈ colorClass c₀ U, ∀ Z ∈ (acc₀ \ 𝒦).erase H, Meets G (colorClass c₀ Z) x := by
    intro U hU x hxU Z hZ
    have hZH : Z ≠ H := (Finset.mem_erase.mp hZ).1
    have hZ_acc := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).1
    have hZ_not𝒦 := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).2
    by_contra hmiss
    have hUZ : U ≠ Z := fun h => hZ_not𝒦 (h ▸ hU)
    have harc : MoveArc G c₀ U Z := ⟨x, hUZ, (Finset.mem_filter.mp hxU).2, (not_meets_iff_misses G _ x).mp hmiss⟩
    by_cases hZ𝒰 : Z ∈ 𝒰
    · have hex : ∃ U_last ∈ 𝒰, ReachesIn G c₀ 𝒰 Z U_last ∧ ∃ w_last ∈ DirectWitnesses G c₀ U_last H, ¬ G.Adj w_last v := by
        by_contra hn; exact hZ_not𝒦 (Finset.mem_filter.mpr ⟨hZ𝒰, hn⟩)
      rcases hex with ⟨U_last, hUl, hreach_Z, w_last, hw_last, hwv⟩
      exact (Finset.mem_filter.mp hU).2 ⟨U_last, hUl,
        reachesIn_trans (reachesIn_step (h𝒦_sub_𝒰 hU) hZ𝒰 harc) hreach_Z, w_last, hw_last, hwv⟩
    · exact honly_exit U (h𝒦_sub_𝒰 hU) Z (Finset.mem_erase.mpr ⟨hZH, Finset.mem_sdiff.mpr ⟨hZ_acc, hZ𝒰⟩⟩) harc
  -- 3. Apply `lemma_witness` to `𝒦` with exit `H`: every `U ∈ 𝒦` has `≥ 2` witnesses in `DirectWitnesses G c₀ U H`
  --    of degree `2b + a - 𝒦.card`, and ALL of them are adjacent to `v`!
  have h𝒦_wit : ∀ U ∈ 𝒦,
      2 ≤ ((DirectWitnesses G c₀ U H).filter (fun w => G.degree w = 2 * b + a - 𝒦.card)).card ∧
      ∀ w ∈ DirectWitnesses G c₀ U H, G.Adj w v := by
    intro U hU
    have hw := lemma_witness hmin hmax₀ h𝒦_sub_erS hH_out hout_reach_𝒦 hout_contacts_𝒦
      (h𝒦_term 𝒦 h𝒦_sub_𝒰 h𝒦_ne) hU
    refine ⟨hw.trans (Finset.card_le_card (fun w hw' => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw').1, (Finset.mem_filter.mp hw').2.1⟩)),
      fun w hw_mem => ?_⟩
    by_contra hnadj
    exact (Finset.mem_filter.mp hU).2 ⟨U, h𝒦_sub_𝒰 hU, reachesIn_refl (h𝒦_sub_𝒰 hU), w, hw_mem, hnadj⟩
  -- 4. Degree count on `v`: `a + 𝒦.card + degIn G B₀ v ≤ G.degree v ≤ a + 𝒦.card`!
  obtain ⟨U₀, hU₀⟩ := h𝒦_ne
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by have := (h𝒦_wit U₀ hU₀).1; omega :
    0 < ((DirectWitnesses G c₀ U₀ H).filter (fun w => G.degree w = 2 * b + a - 𝒦.card)).card)
  have hw₀_deg : G.degree w₀ = 2 * b + a - 𝒦.card := (Finset.mem_filter.mp hw₀).2
  have hw₀_adj : G.Adj w₀ v := (h𝒦_wit U₀ hU₀).2 w₀ (Finset.mem_filter.mp hw₀).1
  have hdv_ub : G.degree v ≤ a + 𝒦.card := by
    have hor := hmin.hadm.1 w₀ v hw₀_adj
    have hr := accCount_add_inaccCount G c₀ iS
    have h𝒦_le : 𝒦.card ≤ a := (Finset.card_le_card h𝒦_sub_erS).trans (Finset.card_le_card (Finset.erase_subset _ _))
    omega
  -- Partition `v`'s neighbors across `acc₀` and `B₀`:
  have hdisj_acc : Set.PairwiseDisjoint (acc₀ : Set (Fin r)) (fun Y => N_in G (colorClass c₀ Y) v) := by
    intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
  have hdisj_AB : Disjoint (acc₀.biUnion (fun Y => N_in G (colorClass c₀ Y) v)) (N_in G (Bset G c₀ iS) v) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
      ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ hY)
  have hsubN : acc₀.biUnion (fun Y => N_in G (colorClass c₀ Y) v) ∪ N_in G (Bset G c₀ iS) v ⊆ G.neighborFinset v := by
    intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset v q).mpr (mem_N_in.mp hqY).1
    · exact (G.mem_neighborFinset v q).mpr (mem_N_in.mp h2).1
  have hpart := Finset.card_le_card hsubN
  rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_acc,
    SimpleGraph.card_neighborFinset_eq_degree] at hpart
  have h𝒦_sub_acc : 𝒦 ⊆ acc₀ := fun U hU => (Finset.mem_erase.mp (h𝒦_sub_erS hU)).2
  have hsplit_sum : ∑ Y ∈ acc₀, (N_in G (colorClass c₀ Y) v).card =
      (∑ Y ∈ 𝒦, (N_in G (colorClass c₀ Y) v).card) + (∑ Y ∈ acc₀ \ 𝒦, (N_in G (colorClass c₀ Y) v).card) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h𝒦_sub_acc]
  have hge1 : ∀ Y ∈ acc₀, 1 ≤ (N_in G (colorClass c₀ Y) v).card := fun Y hY => by
    rcases Bset_meets_acc hvB hY with ⟨q, hqY, hvq⟩; exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hvq, hqY⟩⟩
  have hge2_𝒦 : ∀ U ∈ 𝒦, 2 ≤ (N_in G (colorClass c₀ U) v).card := fun U hU => by
    have hsub : DirectWitnesses G c₀ U H ⊆ N_in G (colorClass c₀ U) v := fun w hw =>
      mem_N_in.mpr ⟨((h𝒦_wit U hU).2 w hw).symm, (Finset.mem_filter.mp hw).1⟩
    exact (h𝒦_wit U hU).1.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card hsub))
  have hsum_𝒦 : 2 * 𝒦.card ≤ ∑ Y ∈ 𝒦, (N_in G (colorClass c₀ Y) v).card := by
    calc 2 * 𝒦.card = ∑ _Y ∈ 𝒦, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hge2_𝒦
  have hsum_out : (acc₀ \ 𝒦).card ≤ ∑ Y ∈ acc₀ \ 𝒦, (N_in G (colorClass c₀ Y) v).card := by
    calc (acc₀ \ 𝒦).card = ∑ _Y ∈ acc₀ \ 𝒦, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun Y hY => hge1 Y (Finset.mem_sdiff.mp hY).1)
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card h𝒦_sub_acc
  change (acc₀ \ 𝒦).card + 𝒦.card = a at hcard_sdiff
  rw [hsplit_sum] at hpart
  have hdv_eq : G.degree v = a + 𝒦.card := by omega
  have ht0 : degIn G (Bset G c₀ iS) v = 0 := by unfold degIn; omega
  have hall_out_1 : ∀ Y ∈ acc₀ \ 𝒦, (N_in G (colorClass c₀ Y) v).card = 1 := by
    intro Y hY; by_contra hne
    have hge2 : 2 ≤ (N_in G (colorClass c₀ Y) v).card := by have := hge1 Y (Finset.mem_sdiff.mp hY).1; omega
    have hstrict : (acc₀ \ 𝒦).card < ∑ Z ∈ acc₀ \ 𝒦, (N_in G (colorClass c₀ Z) v).card := by
      have h1 : (acc₀ \ 𝒦).card = ∑ _Z ∈ acc₀ \ 𝒦, 1 := by simp
      rw [h1]
      exact Finset.sum_lt_sum (fun Z hZ => hge1 Z (Finset.mem_sdiff.mp hZ).1) ⟨Y, hY, by omega⟩
    omega
  have hall_𝒦_2 : ∀ U ∈ 𝒦, (N_in G (colorClass c₀ U) v).card = 2 := by
    intro U hU; by_contra hne
    have hge3 : 3 ≤ (N_in G (colorClass c₀ U) v).card := by have := hge2_𝒦 U hU; omega
    have hstrict : 2 * 𝒦.card < ∑ Z ∈ 𝒦, (N_in G (colorClass c₀ Z) v).card := by
      have h1 : 2 * 𝒦.card = ∑ _Z ∈ 𝒦, 2 := by simp [mul_comm]
      rw [h1]
      exact Finset.sum_lt_sum hge2_𝒦 ⟨U, hU, by omega⟩
    omega
  have hX_in_𝒦 : X ∈ 𝒦 := by
    by_contra hn
    have h1 := hall_out_1 X (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (h𝒰_sub hX_mem)).2, hn⟩)
    omega
  refine ⟨⟨U₀, hU₀⟩, h𝒦_sub_𝒰, hX_in_𝒦, ht0, hdv_eq, fun U hU => ?_⟩
  have hsub : DirectWitnesses G c₀ U H ⊆ N_in G (colorClass c₀ U) v := fun w hw =>
    mem_N_in.mpr ⟨((h𝒦_wit U hU).2 w hw).symm, (Finset.mem_filter.mp hw).1⟩
  have hcard_N : (N_in G (colorClass c₀ U) v).card = 2 := hall_𝒦_2 U hU
  have hcard_f : 2 ≤ ((DirectWitnesses G c₀ U H).filter (fun w => G.degree w = 2 * b + a - 𝒦.card)).card := (h𝒦_wit U hU).1
  have hcard_w_ge : 2 ≤ (DirectWitnesses G c₀ U H).card := hcard_f.trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hcard_w_le : (DirectWitnesses G c₀ U H).card ≤ 2 := (Finset.card_le_card hsub).trans (le_of_eq hcard_N)
  have hN_eq : N_in G (colorClass c₀ U) v = DirectWitnesses G c₀ U H :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hfilt_eq : (DirectWitnesses G c₀ U H).filter (fun w => G.degree w = 2 * b + a - 𝒦.card) = DirectWitnesses G c₀ U H :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  refine ⟨by omega, hN_eq, fun w hw => (Finset.mem_filter.mp (show w ∈ (DirectWitnesses G c₀ U H).filter _ by rw [hfilt_eq]; exact hw)).2⟩

end FailedPathTest

/-! ## Part 3: Proposition 11.2 — Two Possible Outside Exits (`d ≥ a - 2`) -/

section BottomGroup
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ}

/-- Unified two-exit setup after picking a second leaf `J` or shifting the last arc `Q_last → iS`. -/
private structure TwoExitSetup (G : SimpleGraph V) [DecidableRel G.Adj] (r s d : ℕ) where
  c₂ : V → Fin r
  iS₂ : Fin r
  iL₂ : Fin r
  𝒢 : Finset (Fin r)
  P : Fin r
  J : Fin r
  w_P : V
  Z_P : Fin r
  w_J : V
  Z_J : Fin r
  Excl : Finset V
  hmax : HasMaxAccess G r s c₂ iS₂ iL₂
  h𝒢_sub : 𝒢 ⊆ (accClasses G c₂ iS₂).erase iS₂
  h𝒢_card : 𝒢.card = d
  h𝒢_ne : 𝒢.Nonempty
  hP_out : P ∈ accClasses G c₂ iS₂ \ 𝒢
  hJ_out : J ∈ accClasses G c₂ iS₂ \ 𝒢
  hPJ : P ≠ J
  hPS : P ≠ iS₂
  hJS : J ≠ iS₂
  hFix_reach : ∀ Z ∈ ((accClasses G c₂ iS₂ \ 𝒢).erase P).erase J,
    ReachesIn G c₂ (((accClasses G c₂ iS₂ \ 𝒢).erase P).erase J) Z iS₂
  hZP_in : Z_P ∈ ((accClasses G c₂ iS₂ \ 𝒢).erase P).erase J
  hwP_in : w_P ∈ colorClass c₂ P
  hwP_miss : Misses G (colorClass c₂ Z_P) w_P
  hZJ_in : Z_J ∈ ((accClasses G c₂ iS₂ \ 𝒢).erase P).erase J
  hwJ_in : w_J ∈ colorClass c₂ J
  hwJ_miss : Misses G (colorClass c₂ Z_J) w_J
  hExcl_sub : Excl ⊆ {w_J}
  hcontacts : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c₂ U,
    accCount G c₂ iS₂ - d - 2 ≤
      degIn G (Excl ∪ (((accClasses G c₂ iS₂ \ 𝒢).erase P).erase J).biUnion (colorClass c₂)) x

/-- Helper: build `TwoExitSetup` from a realizing bottom parent `(c₁, iS₁, iL₁, P)` with `d ≤ a - 3` (`f ≥ 2`)! -/
private lemma build_twoExitSetup (hmin : IsMinCounterexample r s G)
    {c₁ : V → Fin r} {iS₁ iL₁ P : Fin r}
    (hmax₁ : HasMaxAccess G r s c₁ iS₁ iL₁)
    (hbp : IsBottomParent G c₁ iS₁ P)
    (hf2 : 2 ≤ accCount G c₁ iS₁ - (domChildren G c₁ iS₁ P).card - 1) :
    Nonempty (TwoExitSetup G r s (domChildren G c₁ iS₁ P).card) := by
  let acc₀ := accClasses G c₁ iS₁
  let 𝒢 := domChildren G c₁ iS₁ P
  let d := 𝒢.card
  let a := accCount G c₁ iS₁
  let Out := acc₀ \ 𝒢
  have h𝒢_sub_S : 𝒢 ⊆ acc₀.erase iS₁ := fun U hU => (Finset.mem_filter.mp hU).1
  have h𝒢_acc : 𝒢 ⊆ acc₀ := fun U hU => (Finset.mem_erase.mp (h𝒢_sub_S hU)).2
  have hP_not𝒢 : P ∉ 𝒢 := fun h => by
    have hpar : domParent G c₁ iS₁ P = P := (Finset.mem_filter.mp h).2
    have hPS : P ≠ iS₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1
    have hdom := (domParent_spec hbp.1 hPS).1
    rw [hpar] at hdom; exact strictlyDominates_irrefl hdom
  have hP_out : P ∈ Out := Finset.mem_sdiff.mpr ⟨hbp.1, hP_not𝒢⟩
  -- First, `P ≠ iS₁` (otherwise every class in `acc₀.erase iS₁` is a leaf child of `P`, forcing `d = a - 1`, contradicting `hf2`)!
  have hPS : P ≠ iS₁ := by
    intro hEq; subst hEq
    have hsub : acc₀.erase P ⊆ 𝒢 := by
      intro U hU
      have hU_acc := (Finset.mem_erase.mp hU).2
      have hUP := (Finset.mem_erase.mp hU).1
      have hPU : StrictlyDominates G c₁ P P U := strictlyDominates_root hU_acc hUP
      obtain ⟨C, hC, hCU⟩ := exists_domChild_of_strictlyDominates hPU
      rcases hCU with rfl | hdom
      · exact hC
      · exact False.elim (hdom.2.2.2 ((hbp.2.2 C hC).2.2 U hU_acc hdom.2.2.1.symm))
    have hle : (acc₀.erase P).card ≤ (domChildren G c₁ P P).card := Finset.card_le_card hsub
    have h1 : (acc₀.erase P).card + 1 = accCount G c₁ P := Finset.card_erase_add_one hbp.1
    change 2 ≤ accCount G c₁ P - (domChildren G c₁ P P).card - 1 at hf2; omega
  -- Every `Z ∈ Out.erase P` reaches `iS₁` inside `Out.erase P`!
  have hOut_er_reach : ∀ Z ∈ Out.erase P, ReachesIn G c₁ (Out.erase P) Z iS₁ := by
    intro Z hZ
    have hZP : Z ≠ P := (Finset.mem_erase.mp hZ).1
    have hZ_acc : Z ∈ acc₀ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).1
    have hZ_not𝒢 : Z ∉ 𝒢 := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).2
    have hnot_dom : ¬ StrictlyDominates G c₁ iS₁ P Z := by
      intro hPZ
      obtain ⟨C, hC, hCZ⟩ := exists_domChild_of_strictlyDominates hPZ
      rcases hCZ with rfl | hdom
      · exact hZ_not𝒢 hC
      · exact hdom.2.2.2 ((hbp.2.2 C hC).2.2 Z hZ_acc hdom.2.2.1.symm)
    have hreach_noP : ReachesIn G c₁ (acc₀.erase P) Z iS₁ := by
      by_contra hn; exact hnot_dom ⟨hbp.1, hZ_acc, Ne.symm hZP, hn⟩
    obtain ⟨p, _, hp_mem, hp_hd, hp_ls, hp_ch⟩ := exists_simple_path_of_reachesIn hreach_noP
    refine reachesIn_of_chain (fun Y hY => ?_) hp_hd hp_ls hp_ch
    have hYP : Y ≠ P := (Finset.mem_erase.mp (hp_mem Y hY)).1
    have hYacc : Y ∈ acc₀ := (Finset.mem_erase.mp (hp_mem Y hY)).2
    refine Finset.mem_erase.mpr ⟨hYP, Finset.mem_sdiff.mpr ⟨hYacc, fun hY𝒢 => ?_⟩⟩
    -- Suffix of `p` from `Y` reaches `iS₁` in `acc₀.erase P`, contradicting `P` strictly dominating `Y ∈ 𝒢`!
    rcases List.append_of_mem hY with ⟨l₁, l₂, hp_eq⟩
    have hch_suf : (Y :: l₂).IsChain (MoveArc G c₁) := by rw [hp_eq] at hp_ch; exact (List.isChain_append.mp hp_ch).2.1
    have hls_suf : (Y :: l₂).getLast? = some iS₁ := by
      rw [hp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hp_ls; exact hp_ls
    have hY_noP : ReachesIn G c₁ (acc₀.erase P) Y iS₁ :=
      reachesIn_of_chain (fun A hA => hp_mem A (by rw [hp_eq]; exact List.mem_append_right l₁ hA)) rfl hls_suf hch_suf
    have hPY : StrictlyDominates G c₁ iS₁ P Y := by
      have hpar := (Finset.mem_filter.mp hY𝒢).2; rw [← hpar]
      exact (domParent_spec hYacc (Finset.mem_erase.mp (Finset.mem_filter.mp hY𝒢).1).1).1
    exact hPY.2.2.2 hY_noP
  -- `P` has a direct move arc to some `Z_P ∈ Out.erase P` (first step of a simple path from `P` to `iS₁` in `Out`)!
  have hP_exit : ∃ Z_P ∈ Out.erase P, MoveArc G c₁ P Z_P := by
    obtain ⟨p, hnod, hp_mem, hp_hd, hp_ls, hp_ch⟩ :=
      exists_simple_path_of_reachesIn (bottomParent_outside_reaches hbp hP_out)
    cases p with
    | nil => simp at hp_hd
    | cons u rest =>
      have hu : u = P := Option.some.inj hp_hd; subst u
      cases rest with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hp_ls; exact False.elim (hPS hp_ls)
      | cons z rest' =>
        have hPZ : MoveArc G c₁ P z := (List.isChain_cons_cons.mp hp_ch).1
        have hzP : z ≠ P := fun h => (List.nodup_cons.mp hnod).1 (by simp [h])
        exact ⟨z, Finset.mem_erase.mpr ⟨hzP, hp_mem z (by simp)⟩, hPZ⟩
  rcases hP_exit with ⟨Z_P, hZP_er, ⟨w_P, _, hwP_col, hwP_miss⟩⟩
  have hwP_in : w_P ∈ colorClass c₁ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwP_col⟩
  -- Build a shortest-path in-tree `(par, dist)` on `Out.erase P` rooted at `iS₁`!
  have hiS_er : iS₁ ∈ Out.erase P :=
    Finset.mem_erase.mpr ⟨hPS.symm, Finset.mem_sdiff.mpr ⟨mem_accClasses_self G c₁ iS₁, fun h => (Finset.mem_erase.mp (h𝒢_sub_S h)).1 rfl⟩⟩
  have hcard_er : 2 ≤ (Out.erase P).card := by
    have h1 : Out.card + (domChildren G c₁ iS₁ P).card = accCount G c₁ iS₁ := Finset.card_sdiff_add_card_eq_card h𝒢_acc
    have h2 := Finset.card_erase_add_one hP_out
    change 2 ≤ accCount G c₁ iS₁ - (domChildren G c₁ iS₁ P).card - 1 at hf2; omega
  obtain ⟨par, dist, hdistS, hpar⟩ := exists_inTree hiS_er hOut_er_reach
  -- Check whether `Out.erase P` has a leaf `J ≠ iS₁` with `J ≠ Z_P`!
  by_cases hsecond : ∃ J ∈ Out.erase P, J ≠ iS₁ ∧ J ≠ Z_P ∧ ∀ u ∈ Out.erase P, u ≠ iS₁ → par u ≠ J
  · -- Case 1: Second leaf `J ≠ Z_P`! Keep `c₂ = c₁`, `Excl = ∅`!
    rcases hsecond with ⟨J, hJ_er, hJS, hJ_ne_ZP, hJ_leaf⟩
    have hJP : J ≠ P := (Finset.mem_erase.mp hJ_er).1
    have hJ_out : J ∈ Out := (Finset.mem_erase.mp hJ_er).2
    rcases hpar J hJ_er hJS with ⟨hparJ_in, ⟨w_J, _, hwJ_col, hwJ_miss⟩, hparJ_dist⟩
    have hparJ_ne_J : par J ≠ J := fun h => by rw [h] at hparJ_dist; omega
    have hFix_reach := reachesIn_erase_leaf_of_inTree hdistS hpar hJ_leaf
    have hcontacts : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c₁ U,
        a - d - 2 ≤ degIn G (∅ ∪ ((Out.erase P).erase J).biUnion (colorClass c₁)) x := by
      intro U hU x hxU
      rw [Finset.empty_union]
      have hdisj : Set.PairwiseDisjoint (((Out.erase P).erase J) : Set (Fin r)) (fun Z => N_in G (colorClass c₁ Z) x) := by
        intro Z₁ _ Z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
      have hsub : ((Out.erase P).erase J).biUnion (fun Z => N_in G (colorClass c₁ Z) x) ⊆
          N_in G (((Out.erase P).erase J).biUnion (colorClass c₁)) x := by
        intro q hq; rcases Finset.mem_biUnion.mp hq with ⟨Z, hZ, hqZ⟩
        exact mem_N_in.mpr ⟨(mem_N_in.mp hqZ).1, Finset.mem_biUnion.mpr ⟨Z, hZ, (mem_N_in.mp hqZ).2⟩⟩
      have hcard_Fix : ((Out.erase P).erase J).card = a - d - 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card h𝒢_acc
        have h2 := Finset.card_erase_add_one hP_out
        have h3 := Finset.card_erase_add_one hJ_er
        change Out.card + d = a at h1; omega
      have hle := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj] at hle
      have hge : a - d - 2 ≤ ∑ Z ∈ (Out.erase P).erase J, (N_in G (colorClass c₁ Z) x).card := by
        calc a - d - 2 = ∑ _Z ∈ (Out.erase P).erase J, 1 := by simp [hcard_Fix]
          _ ≤ _ := Finset.sum_le_sum (fun Z hZ => by
              by_contra h0; push Not at h0
              have hZ_erP := (Finset.mem_erase.mp hZ).2
              have hZ_acc := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ_erP).2).1
              have hUZ : U ≠ Z := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ_erP).2).2 (h ▸ hU)
              have harc : MoveArc G c₁ U Z := ⟨x, hUZ, (Finset.mem_filter.mp hxU).2,
                fun q hq hadj => by have := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩; omega⟩
              rcases bottomParent_child_arc_mem hbp hU hZ_acc harc with hZ𝒢 | hZP
              · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ_erP).2).2 hZ𝒢
              · exact (Finset.mem_erase.mp hZ_erP).1 hZP)
      unfold degIn; omega
    exact ⟨⟨c₁, iS₁, iL₁, 𝒢, P, J, w_P, Z_P, w_J, par J, ∅, hmax₁, h𝒢_sub_S, rfl, hbp.2.1,
      hP_out, hJ_out, hJP.symm, hPS, hJS, fun Z hZ => hFix_reach Z (Finset.mem_erase.mp hZ).2 (Finset.mem_erase.mp hZ).1,
      Finset.mem_erase.mpr ⟨hJ_ne_ZP.symm, hZP_er⟩, hwP_in, hwP_miss,
      Finset.mem_erase.mpr ⟨hparJ_ne_J, hparJ_in⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwJ_col⟩, hwJ_miss,
      Finset.empty_subset _, hcontacts⟩⟩
  · -- Case 2: `Z_P` is the UNIQUE leaf of `Out.erase P`!
    -- Therefore there is a UNIQUE `Q_last ∈ (Out.erase P).erase iS₁` with `par Q_last = iS₁`, and every
    -- `Z ∈ (Out.erase P).erase iS₁` reaches `Q_last` inside `(Out.erase P).erase iS₁`!
    push Not at hsecond
    -- Prove existence of a unique `Q_last` with `dist Q_last = 1`:
    have hex_d1 : ∀ u ∈ (Out.erase P).erase iS₁, ∃ q ∈ (Out.erase P).erase iS₁,
        dist q = 1 ∧ ReachesIn G c₁ ((Out.erase P).erase iS₁) u q := by
      suffices ∀ k : ℕ, ∀ u ∈ (Out.erase P).erase iS₁, dist u = k + 1 →
          ∃ q ∈ (Out.erase P).erase iS₁, dist q = 1 ∧ ReachesIn G c₁ ((Out.erase P).erase iS₁) u q by
        intro u hu
        have hd_pos : 0 < dist u := by
          have := (hpar u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1).2.2; omega
        exact this (dist u - 1) u hu (by omega)
      intro k; induction k with
      | zero => intro u hu hd; exact ⟨u, hu, hd, reachesIn_refl hu⟩
      | succ k ih =>
        intro u hu hd
        rcases hpar u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1 with ⟨hp_in, hp_arc, hp_dist⟩
        have hp_ne_S : par u ≠ iS₁ := fun h => by rw [h, hdistS] at hp_dist; omega
        have hp_er : par u ∈ (Out.erase P).erase iS₁ := Finset.mem_erase.mpr ⟨hp_ne_S, hp_in⟩
        rcases ih (par u) hp_er (by omega) with ⟨q, hq, hqd, hqr⟩
        exact ⟨q, hq, hqd, reachesIn_trans (reachesIn_step hu hp_er hp_arc) hqr⟩
    -- Prove `Q_last` is UNIQUE: if `q₁ ≠ q₂` both had `dist = 1`, each would have a distinct leaf above it!
    have huniq_d1 : ∀ q₁ ∈ (Out.erase P).erase iS₁, dist q₁ = 1 →
        ∀ q₂ ∈ (Out.erase P).erase iS₁, dist q₂ = 1 → q₁ = q₂ := by
      intro q₁ hq₁ hd₁ q₂ hq₂ hd₂
      by_contra hne
      -- Define for each `q` the nonempty set of `u ∈ (Out.erase P).erase iS₁` whose `par`-chain hits `q`!
      let hits : Fin r → Fin r → Prop := fun q u =>
        ∃ k : ℕ, (par^[k]) u = q ∧ ∀ j < k, (par^[j]) u ∈ (Out.erase P).erase iS₁
      have hleaf_in : ∀ q ∈ (Out.erase P).erase iS₁, dist q = 1 →
          ∃ L ∈ (Out.erase P).erase iS₁, hits q L ∧ ∀ y ∈ Out.erase P, y ≠ iS₁ → par y ≠ L := by
        intro q hq hqd
        let S_q := ((Out.erase P).erase iS₁).filter (hits q)
        have hq_in : q ∈ S_q := Finset.mem_filter.mpr ⟨hq, 0, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
        obtain ⟨L, hL_mem, hL_max⟩ := Finset.exists_max_image S_q dist ⟨q, hq_in⟩
        refine ⟨L, (Finset.mem_filter.mp hL_mem).1, (Finset.mem_filter.mp hL_mem).2, fun y hy hyS hpy => ?_⟩
        rcases (Finset.mem_filter.mp hL_mem).2 with ⟨k, hk, hkj⟩
        have hy_er : y ∈ (Out.erase P).erase iS₁ := Finset.mem_erase.mpr ⟨hyS, hy⟩
        have hy_hits : hits q y := ⟨k + 1, by rw [Function.iterate_succ_apply, hpy]; exact hk, fun j hj => by
          cases j with
          | zero => exact hy_er
          | succ j' => rw [Function.iterate_succ_apply, hpy]; exact hkj j' (Nat.lt_of_succ_lt_succ hj)⟩
        have hle := hL_max y (Finset.mem_filter.mpr ⟨hy_er, hy_hits⟩)
        have hd_y := (hpar y hy hyS).2.2; rw [hpy] at hd_y; omega
      rcases hleaf_in q₁ hq₁ hd₁ with ⟨L₁, hL₁_er, ⟨k₁, hk₁, hk₁_in⟩, hL₁_leaf⟩
      rcases hleaf_in q₂ hq₂ hd₂ with ⟨L₂, hL₂_er, ⟨k₂, hk₂, hk₂_in⟩, hL₂_leaf⟩
      -- Since `L₁` and `L₂` are both leaves, BOTH must equal `Z_P` (`hsecond`), so `L₁ = L₂`!
      have hL1_ZP : L₁ = Z_P := by
        by_contra hne1
        rcases hsecond L₁ (Finset.mem_erase.mp hL₁_er).2 (Finset.mem_erase.mp hL₁_er).1 hne1 with ⟨y, hy, hyS, hpy⟩
        exact hL₁_leaf y hy hyS hpy
      have hL2_ZP : L₂ = Z_P := by
        by_contra hne2
        rcases hsecond L₂ (Finset.mem_erase.mp hL₂_er).2 (Finset.mem_erase.mp hL₂_er).1 hne2 with ⟨y, hy, hyS, hpy⟩
        exact hL₂_leaf y hy hyS hpy
      have hL_eq : L₁ = L₂ := hL1_ZP.trans hL2_ZP.symm
      rw [hL_eq] at hk₁ hk₁_in
      -- Since `dist ((par^[m]) L₂) = dist L₂ - m`, `k₁ = dist L₂ - 1 = k₂`, forcing `q₁ = q₂`!
      have hdist_iter : ∀ m, (∀ j < m, (par^[j]) L₂ ∈ (Out.erase P).erase iS₁) →
          dist ((par^[m]) L₂) + m = dist L₂ := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hall
          have hprev := ihm (fun j hj => hall j (Nat.lt_succ_of_lt hj))
          have hm_in := hall m (Nat.lt_succ_self m)
          have hstep := (hpar _ (Finset.mem_erase.mp hm_in).2 (Finset.mem_erase.mp hm_in).1).2.2
          rw [Function.iterate_succ_apply']; omega
      have h1 := hdist_iter k₁ hk₁_in; rw [hk₁, hd₁] at h1
      have h2 := hdist_iter k₂ hk₂_in; rw [hk₂, hd₂] at h2
      have hkeq : k₁ = k₂ := by omega
      exact hne (hk₁.symm.trans (hkeq ▸ hk₂))
    -- Obtain the unique `Q_last` (`dist Q_last = 1`, `par Q_last = iS₁`)!
    obtain ⟨L₀, hL₀_in, hL₀_neS, hL₀_leaf⟩ := exists_leaf_of_inTree hcard_er hiS_er
      (fun u hu huS => ⟨(hpar u hu huS).1, (hpar u hu huS).2.2⟩)
    obtain ⟨Q_last, hQ_er, hQd1, _⟩ := hex_d1 L₀ (Finset.mem_erase.mpr ⟨hL₀_neS, hL₀_in⟩)
    have hQ_ne_S : Q_last ≠ iS₁ := (Finset.mem_erase.mp hQ_er).1
    have hQ_in : Q_last ∈ Out.erase P := (Finset.mem_erase.mp hQ_er).2
    have hQ_ne_P : Q_last ≠ P := (Finset.mem_erase.mp hQ_in).1
    have hparQ_S : par Q_last = iS₁ := by
      have h1 := (hpar Q_last hQ_in hQ_ne_S).2.2
      have h2 := (hpar Q_last hQ_in hQ_ne_S).1
      by_contra hne
      have h3 := (hpar (par Q_last) h2 hne).2.2; omega
    have hQ_arc : MoveArc G c₁ Q_last iS₁ := hparQ_S ▸ (hpar Q_last hQ_in hQ_ne_S).2.1
    rcases hQ_arc with ⟨w, _, hw_col, hw_miss⟩
    have hw_in : w ∈ colorClass c₁ Q_last := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_col⟩
    -- Shift the single arc `Q_last → iS₁` via `w`!
    let c₂ : V → Fin r := shiftOne c₁ iS₁ w
    have hc₂_prop : IsProper G c₂ := shiftOne_proper hmax₁.1.2.1 ⟨hQ_ne_S, hw_col, hw_miss⟩
    have hc₂_Q : colorClass c₂ Q_last = (colorClass c₁ Q_last).erase w := shiftOne_colorClass_source c₁ hQ_ne_S
    have hc₂_S : colorClass c₂ iS₁ = insert w (colorClass c₁ iS₁) := shiftOne_colorClass_target c₁
    have hc₂_oth : ∀ k, k ≠ Q_last → k ≠ iS₁ → colorClass c₂ k = colorClass c₁ k :=
      fun k hkQ hkS => shiftOne_colorClass_other c₁ hw_col hkQ hkS
    have hw_not_S : w ∉ colorClass c₁ iS₁ := fun h => hQ_ne_S (hw_col.symm.trans (Finset.mem_filter.mp h).2)
    have hQL : Q_last ≠ iL₁ := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hmax₁.1 hmin.hfail)).2
      (h ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hQ_in).2).1)
    have hnear₂ : IsNearColoring G r s c₂ Q_last iL₁ := by
      refine ⟨hQL, hc₂_prop, ?_, ?_, ?_⟩
      · rw [hc₂_Q]; have h1 := Finset.card_erase_add_one hw_in
        have h2 := hmax₁.1.2.2.2.2 Q_last hQ_ne_S hQL; omega
      · rw [hc₂_oth iL₁ hQL.symm (fun h => hmax₁.1.1 h.symm)]; exact hmax₁.1.2.2.2.1
      · intro k hkQ hkL
        by_cases hkS : k = iS₁
        · subst k; rw [hc₂_S, Finset.card_insert_of_notMem hw_not_S, hmax₁.1.2.2.1]
        · rw [hc₂_oth k hkQ hkS]; exact hmax₁.1.2.2.2.2 k hkS hkL
    -- Every `Z ∈ Fix := (Out.erase P).erase iS₁` reaches `Q_last` inside `Fix` in `c₂`!
    have hFix_reach_c₂ : ∀ Z ∈ (Out.erase P).erase iS₁, ReachesIn G c₂ ((Out.erase P).erase iS₁) Z Q_last := by
      intro Z hZ
      rcases hex_d1 Z hZ with ⟨q, hq, hqd, hqr⟩
      have hq_eq : q = Q_last := huniq_d1 q hq hqd Q_last hQ_er hQd1
      rw [hq_eq] at hqr
      obtain ⟨p, hnod, hp_mem, hp_hd, hp_ls, hp_ch⟩ := exists_simple_path_of_reachesIn hqr
      have hch_c₂ : p.IsChain (MoveArc G c₂) := by
        have haux : ∀ (l : List (Fin r)), l.Nodup → (∀ x ∈ l, x ∈ (Out.erase P).erase iS₁) →
            l.getLast? = some Q_last → l.IsChain (MoveArc G c₁) → l.IsChain (MoveArc G c₂) := by
          intro l; induction l with
          | nil => intro _ _ _ _; exact .nil
          | cons A rest ih =>
            intro hnd hmem hls hch
            cases rest with
            | nil => exact List.isChain_singleton A
            | cons B tl =>
              have hAB := (List.isChain_cons_cons.mp hch).1
              have hA_in := hmem A (by simp)
              have hB_in := hmem B (by simp)
              have hA_ne_S : A ≠ iS₁ := (Finset.mem_erase.mp hA_in).1
              have hB_ne_S : B ≠ iS₁ := (Finset.mem_erase.mp hB_in).1
              have hls_rest : (B :: tl).getLast? = some Q_last := by
                simpa using hls
              have hQ_in_rest : Q_last ∈ B :: tl := List.mem_of_getLast? hls_rest
              have hA_ne_Q : A ≠ Q_last := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hQ_in_rest)
              have hB_sub : colorClass c₂ B ⊆ colorClass c₁ B := by
                by_cases hBQ : B = Q_last
                · rw [hBQ, hc₂_Q]; exact Finset.erase_subset _ _
                · rw [hc₂_oth B hBQ hB_ne_S]
              rcases hAB with ⟨u, hne, hcu, hmu⟩
              have hu_in : u ∈ colorClass c₂ A := by
                rw [hc₂_oth A hA_ne_Q hA_ne_S]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
              exact List.isChain_cons_cons.mpr ⟨⟨u, hne, (Finset.mem_filter.mp hu_in).2, fun y hy => hmu y (hB_sub hy)⟩,
                ih (List.nodup_cons.mp hnd).2 (fun x hx => hmem x (List.mem_cons_of_mem A hx)) hls_rest (List.isChain_cons_cons.mp hch).2⟩
        exact haux p hnod hp_mem hp_ls hp_ch
      exact reachesIn_of_chain hp_mem hp_hd hp_ls hch_c₂
    -- Check `Z_P ∈ (Out.erase P).erase iS₁` (`Z_P ≠ iS₁` because `Z_P` is the unique leaf of `Out.erase P`!)
    have hZP_ne_S : Z_P ≠ iS₁ := by
      intro hEq
      rcases hsecond L₀ hL₀_in hL₀_neS (hEq.symm ▸ hL₀_neS) with ⟨y, hy, hyS, hpy⟩
      exact hL₀_leaf y hy hyS hpy
    -- Wait: let's compute `accClasses G c₂ Q_last = acc₀` cleanly!
    have hacc₂ : accClasses G c₂ Q_last = acc₀ := by
      have hsub : acc₀ ⊆ accClasses G c₂ Q_last := by
        intro Z hZ
        refine (mem_accClasses_iff G c₂ Q_last Z).mpr (reachesIn_mono (Finset.subset_univ acc₀) ?_)
        by_cases hZ_Fix : Z ∈ (Out.erase P).erase iS₁
        · exact reachesIn_mono (fun U hU => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2).1)
            (hFix_reach_c₂ Z hZ_Fix)
        · by_cases hZS : Z = iS₁
          · subst Z
            have hw_c₂ : c₂ w = iS₁ := by
              have : w ∈ colorClass c₂ iS₁ := by rw [hc₂_S]; exact Finset.mem_insert_self _ _
              exact (Finset.mem_filter.mp this).2
            exact reachesIn_step hZ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hQ_in).2).1
              ⟨w, hQ_ne_S.symm, hw_c₂,
                fun q hq hadj => by rw [hc₂_Q] at hq; exact hmax₁.1.2.1 w q hadj (hw_col.trans (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2.symm)⟩
          · -- Either `Z = P` or `Z ∈ 𝒢`! First show `P` reaches `Q_last` via `P → Z_P → ... → Q_last`:
            have hP_c₂ : ReachesIn G c₂ acc₀ P Q_last := by
              have hZP_sub : colorClass c₂ Z_P ⊆ colorClass c₁ Z_P := by
                by_cases hZQ : Z_P = Q_last
                · rw [hZQ, hc₂_Q]; exact Finset.erase_subset _ _
                · rw [hc₂_oth Z_P hZQ hZP_ne_S]
              have hwP_c₂ : c₂ w_P = P := by
                have : w_P ∈ colorClass c₂ P := by rw [hc₂_oth P hQ_ne_P.symm hPS]; exact hwP_in
                exact (Finset.mem_filter.mp this).2
              have hstep : ReachesIn G c₂ acc₀ P Z_P :=
                reachesIn_step hbp.1 (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZP_er).2).1
                  ⟨w_P, (Finset.mem_erase.mp hZP_er).1.symm, hwP_c₂, fun q hq => hwP_miss q (hZP_sub hq)⟩
              exact reachesIn_trans hstep
                (reachesIn_mono (fun U hU => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2).1)
                  (hFix_reach_c₂ Z_P (Finset.mem_erase.mpr ⟨hZP_ne_S, hZP_er⟩)))
            by_cases hZP_eq : Z = P
            · exact hZP_eq ▸ hP_c₂
            · -- `Z ∈ 𝒢`! Every `U ∈ 𝒢` reaches `P` inside `insert P 𝒢` in `c₁`, and ALL classes in `insert P 𝒢` are unchanged in `c₂`!
              have hZ𝒢 : Z ∈ 𝒢 := by
                by_contra hn; exact hZ_Fix (Finset.mem_erase.mpr ⟨hZS, Finset.mem_erase.mpr ⟨hZP_eq, Finset.mem_sdiff.mpr ⟨hZ, hn⟩⟩⟩)
              have hZ_to_P : ReachesIn G c₁ (insert P 𝒢) Z P := by
                obtain ⟨p, hp_nd, hp_mem, hp_hd, hp_ls, hp_ch⟩ :=
                  exists_simple_path_of_reachesIn (reaches_iff_reachesIn_accClasses.mp ((mem_accClasses_iff G c₁ iS₁ Z).mp hZ))
                have hP_in_p : P ∈ p := by
                  have hPZ : StrictlyDominates G c₁ iS₁ P Z := by
                    rw [← (Finset.mem_filter.mp hZ𝒢).2]
                    exact (domParent_spec hZ (Finset.mem_erase.mp (h𝒢_sub_S hZ𝒢)).1).1
                  exact strictlyDominates_mem_every_path hPZ ⟨hp_nd, hp_mem, hp_hd, hp_ls, hp_ch⟩
                have hwalk : ∀ (l : List (Fin r)) (u : Fin r), u ∈ 𝒢 → l.head? = some u → P ∈ l →
                    (∀ x ∈ l, x ∈ acc₀) → l.IsChain (MoveArc G c₁) → ReachesIn G c₁ (insert P 𝒢) u P := by
                  intro l; induction l with
                  | nil => intro _ _ _ hP; simp at hP
                  | cons a t ihl =>
                    intro u hu hhd hP hmem hch
                    have hua : u = a := (Option.some.inj hhd).symm; subst hua
                    cases t with
                    | nil =>
                      simp only [List.mem_singleton] at hP; subst hP; exact False.elim (hP_not𝒢 hu)
                    | cons b rest =>
                      have hab : MoveArc G c₁ u b := (List.isChain_cons_cons.mp hch).1
                      have hb_acc : b ∈ acc₀ := hmem b (by simp)
                      rcases bottomParent_child_arc_mem hbp hu hb_acc hab with hb𝒢 | hbP
                      · have hP_t : P ∈ b :: rest := (List.mem_cons.mp hP).resolve_left (fun h => hP_not𝒢 (h ▸ hu))
                        exact reachesIn_trans (reachesIn_step (Finset.mem_insert.mpr (Or.inr hu)) (Finset.mem_insert.mpr (Or.inr hb𝒢)) hab)
                          (ihl b hb𝒢 rfl hP_t (fun x hx => hmem x (List.mem_cons_of_mem u hx)) (List.isChain_cons_cons.mp hch).2)
                      · subst b
                        exact reachesIn_step (Finset.mem_insert.mpr (Or.inr hu)) (Finset.mem_insert_self P 𝒢) hab
                exact hwalk p Z hZ𝒢 hp_hd hP_in_p hp_mem hp_ch
              have hZ_P_c₂ : ReachesIn G c₂ acc₀ Z P :=
                reachesIn_transfer hZ_to_P
                  (fun A hA => by rcases Finset.mem_insert.mp hA with rfl | h; exact hbp.1; exact h𝒢_acc h)
                  (fun A hA => hc₂_oth A
                    (fun h => by rcases Finset.mem_insert.mp hA with rfl | h'; exact hQ_ne_P h.symm; exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hQ_in).2).2 (h ▸ h'))
                    (fun h => by rcases Finset.mem_insert.mp hA with rfl | h'; exact hPS h; exact (Finset.mem_erase.mp (h𝒢_sub_S h')).1 h))
              exact reachesIn_trans hZ_P_c₂ hP_c₂
      exact (Finset.eq_of_subset_of_card_le hsub (hmax₁.2 c₂ Q_last iL₁ hnear₂)).symm
    have hmax₂ : HasMaxAccess G r s c₂ Q_last iL₁ :=
      ⟨hnear₂, fun c'' iS'' iL''' hn'' => by
        have h1 := hmax₁.2 c'' iS'' iL''' hn''
        unfold accCount at h1 ⊢; rw [hacc₂]; exact h1⟩
    have hcontacts₂ : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c₂ U,
        accCount G c₂ Q_last - d - 2 ≤
          degIn G ({w} ∪ (((accClasses G c₂ Q_last \ 𝒢).erase P).erase iS₁).biUnion (colorClass c₂)) x := by
      intro U hU x hxU
      have hU_neQ : U ≠ Q_last := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hQ_in).2).2 (h ▸ hU)
      have hU_neS : U ≠ iS₁ := (Finset.mem_erase.mp (h𝒢_sub_S hU)).1
      rw [hc₂_oth U hU_neQ hU_neS] at hxU
      have hFix_eq : ((accClasses G c₂ Q_last \ 𝒢).erase P).erase iS₁ = (Out.erase P).erase iS₁ := by rw [hacc₂]
      rw [hFix_eq]
      -- `{w} ∪ Fix.biUnion (colorClass c₂) = Fix.biUnion (colorClass c₁)`!
      have hunion_eq : {w} ∪ ((Out.erase P).erase iS₁).biUnion (colorClass c₂) =
          ((Out.erase P).erase iS₁).biUnion (colorClass c₁) := by
        ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
        constructor
        · rintro (rfl | ⟨Z, hZ, hqZ⟩)
          · exact ⟨Q_last, hQ_er, hw_in⟩
          · refine ⟨Z, hZ, ?_⟩
            by_cases hZQ : Z = Q_last
            · rw [hZQ, hc₂_Q] at hqZ; exact hZQ ▸ (Finset.mem_erase.mp hqZ).2
            · rw [hc₂_oth Z hZQ (Finset.mem_erase.mp hZ).1] at hqZ; exact hqZ
        · rintro ⟨Z, hZ, hqZ⟩
          by_cases hqw : q = w
          · exact Or.inl hqw
          · right; refine ⟨Z, hZ, ?_⟩
            by_cases hZQ : Z = Q_last
            · rw [hZQ, hc₂_Q]; exact Finset.mem_erase.mpr ⟨hqw, hZQ ▸ hqZ⟩
            · rw [hc₂_oth Z hZQ (Finset.mem_erase.mp hZ).1]; exact hqZ
      rw [hunion_eq]
      have hdisj : Set.PairwiseDisjoint (((Out.erase P).erase iS₁) : Set (Fin r)) (fun Z => N_in G (colorClass c₁ Z) x) := by
        intro Z₁ _ Z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
      have hsub : ((Out.erase P).erase iS₁).biUnion (fun Z => N_in G (colorClass c₁ Z) x) ⊆
          N_in G (((Out.erase P).erase iS₁).biUnion (colorClass c₁)) x := by
        intro q hq; rcases Finset.mem_biUnion.mp hq with ⟨Z, hZ, hqZ⟩
        exact mem_N_in.mpr ⟨(mem_N_in.mp hqZ).1, Finset.mem_biUnion.mpr ⟨Z, hZ, (mem_N_in.mp hqZ).2⟩⟩
      have hcard_Fix : ((Out.erase P).erase iS₁).card = a - d - 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card h𝒢_acc
        have h2 := Finset.card_erase_add_one hP_out
        have h3 := Finset.card_erase_add_one hiS_er
        change Out.card + d = a at h1; omega
      have hle := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj] at hle
      have hge : a - d - 2 ≤ ∑ Z ∈ (Out.erase P).erase iS₁, (N_in G (colorClass c₁ Z) x).card := by
        calc a - d - 2 = ∑ _Z ∈ (Out.erase P).erase iS₁, 1 := by simp [hcard_Fix]
          _ ≤ _ := Finset.sum_le_sum (fun Z hZ => by
              by_contra h0; push Not at h0
              have hZ_erP := (Finset.mem_erase.mp hZ).2
              have hZ_acc := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ_erP).2).1
              have hUZ : U ≠ Z := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ_erP).2).2 (h ▸ hU)
              have harc : MoveArc G c₁ U Z := ⟨x, hUZ, (Finset.mem_filter.mp hxU).2,
                fun q hq hadj => by have := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩; omega⟩
              rcases bottomParent_child_arc_mem hbp hU hZ_acc harc with hZ𝒢 | hZP
              · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ_erP).2).2 hZ𝒢
              · exact (Finset.mem_erase.mp hZ_erP).1 hZP)
      have ha_eq : accCount G c₂ Q_last = a := by unfold accCount; rw [hacc₂]; rfl
      rw [ha_eq]; unfold degIn; omega
    have hZP_sub : colorClass c₂ Z_P ⊆ colorClass c₁ Z_P := by
      by_cases hZQ : Z_P = Q_last
      · rw [hZQ, hc₂_Q]; exact Finset.erase_subset _ _
      · rw [hc₂_oth Z_P hZQ hZP_ne_S]
    exact ⟨⟨c₂, Q_last, iL₁, 𝒢, P, iS₁, w_P, Z_P, w, Q_last, {w}, hmax₂,
      by rw [hacc₂]; exact fun U hU => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hQ_in).2).2 (h ▸ hU), h𝒢_acc hU⟩,
      rfl, hbp.2.1, by rw [hacc₂]; exact hP_out, by rw [hacc₂]; exact (Finset.mem_erase.mp hiS_er).2,
      hPS, hQ_ne_P.symm, hQ_ne_S.symm,
      by rw [hacc₂]; exact hFix_reach_c₂,
      by rw [hacc₂]; exact Finset.mem_erase.mpr ⟨hZP_ne_S, hZP_er⟩,
      by rw [hc₂_oth P hQ_ne_P.symm hPS]; exact hwP_in,
      fun q hq => hwP_miss q (hZP_sub hq),
      by rw [hacc₂]; exact hQ_er,
      by rw [hc₂_S]; exact Finset.mem_insert_self _ _,
      fun q hq hadj => by
        rw [hc₂_Q] at hq
        exact hmax₁.1.2.1 w q hadj (hw_col.trans (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2.symm),
      Finset.Subset.refl _, hcontacts₂⟩⟩

/-- Helper: given a `TwoExitSetup` at minimum bottom-parent child count `d` with `f = a - d - 1 ≥ 2`,
derive `False` via `run_comparison_cost_ineq` + `surplus_deficient_contradiction`! -/
private lemma twoExitSetup_false (hmin : IsMinCounterexample r s G) {d : ℕ}
    (setup : TwoExitSetup G r s d)
    (hd_min : ∀ (c : V → Fin r) (iS iL P : Fin r), HasMaxAccess G r s c iS iL →
      IsBottomParent G c iS P → d ≤ (domChildren G c iS P).card)
    (hf2 : 2 ≤ accCount G setup.c₂ setup.iS₂ - d - 1) :
    False := by
  let c₂ := setup.c₂; let iS₂ := setup.iS₂; let iL₂ := setup.iL₂
  let 𝒢 := setup.𝒢; let P := setup.P; let J := setup.J
  let acc₀ := accClasses G c₂ iS₂
  let a := accCount G c₂ iS₂; let b := inaccCount G c₂ iS₂
  let f_cnt := a - d - 1
  let Out := acc₀ \ 𝒢
  let Fix := (Out.erase P).erase J
  let FixSet := setup.Excl ∪ Fix.biUnion (colorClass c₂)
  have hb2 : 2 ≤ b := inaccCount_ge_two hmin setup.hmax.1
  have ha2 : 2 ≤ a := accCount_ge_two hmin setup.hmax
  have h𝒢_acc : 𝒢 ⊆ acc₀ := fun U hU => (Finset.mem_erase.mp (setup.h𝒢_sub hU)).2
  have hP_acc : P ∈ acc₀ := (Finset.mem_sdiff.mp setup.hP_out).1
  have hJ_acc : J ∈ acc₀ := (Finset.mem_sdiff.mp setup.hJ_out).1
  have hP_not𝒢 : P ∉ 𝒢 := (Finset.mem_sdiff.mp setup.hP_out).2
  have hJ_not𝒢 : J ∉ 𝒢 := (Finset.mem_sdiff.mp setup.hJ_out).2
  have hcard_Out : Out.card = f_cnt + 1 := by
    have h1 : Out.card + 𝒢.card = accCount G setup.c₂ setup.iS₂ := Finset.card_sdiff_add_card_eq_card h𝒢_acc
    rw [setup.h𝒢_card] at h1
    dsimp only [f_cnt, a, c₂, iS₂] at hf2 ⊢; omega
  have hcard_Fix : Fix.card = f_cnt - 1 := by
    have h2 : (Out.erase P).card + 1 = Out.card := Finset.card_erase_add_one setup.hP_out
    have h3 : Fix.card + 1 = (Out.erase P).card := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨setup.hPJ.symm, setup.hJ_out⟩)
    dsimp only [f_cnt, a, c₂, iS₂] at hcard_Out hf2 ⊢; omega
  -- Define `TwoExitFamily`:
  let P_fam : (V → Fin r) → Fin r → Prop := fun c iL =>
    HasMaxAccess G r s c iS₂ iL ∧
    accClasses G c iS₂ = acc₀ ∧
    (∀ Z ∈ Fix, colorClass c Z = colorClass c₂ Z) ∧
    setup.w_P ∈ colorClass c P ∧ setup.w_J ∈ colorClass c J ∧
    (∀ U ∈ 𝒢, ∀ x ∈ colorClass c U, f_cnt - 1 ≤ degIn G FixSet x)
  have hP₀ : P_fam c₂ iL₂ :=
    ⟨setup.hmax, rfl, fun _ _ => rfl, setup.hwP_in, setup.hwJ_in, setup.hcontacts⟩
  -- Key structural properties of EVERY `(c, iL) ∈ P_fam`:
  have hfam_struct : ∀ c iL, P_fam c iL →
      (∀ Z ∈ Fix, ReachesIn G c Fix Z iS₂) ∧
      (∀ Z ∈ Out.erase P, ReachesIn G c (Out.erase P) Z iS₂) ∧
      (∀ Z ∈ Out.erase J, ReachesIn G c (Out.erase J) Z iS₂) ∧
      (∀ Z ∈ Out, ReachesIn G c Out Z iS₂) ∧
      (∀ U ∈ 𝒢, IsTerminal G c iS₂ U) ∧
      (IsTerminal G c iS₂ P ∨ IsTerminal G c iS₂ J) ∧
      (∀ H_nt ∈ ({P, J} : Finset (Fin r)), ¬ IsTerminal G c iS₂ H_nt →
        (∀ U ∈ 𝒢, ∀ Z ∈ Out.erase H_nt, ¬ MoveArc G c U Z) ∧
        (∀ Z ∈ Out.erase H_nt, ReachesIn G c (Out.erase H_nt) Z iS₂) ∧
        (∃ w_out ∈ colorClass c H_nt, ∃ Z_out ∈ Out.erase H_nt, ¬ Meets G (colorClass c Z_out) w_out)) := by
    intro c iL ⟨hmax_c, hacc_c, hFix_eq, hwP_c, hwJ_c, _⟩
    have hFix_r : ∀ Z ∈ Fix, ReachesIn G c Fix Z iS₂ := fun Z hZ =>
      reachesIn_transfer (setup.hFix_reach Z hZ) (Finset.Subset.refl _) hFix_eq
    have hP_step : MoveArc G c P setup.Z_P :=
      ⟨setup.w_P, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp setup.hZP_in).2).1 h.symm,
        (Finset.mem_filter.mp hwP_c).2, fun q hq => setup.hwP_miss q (hFix_eq setup.Z_P setup.hZP_in ▸ hq)⟩
    have hJ_step : MoveArc G c J setup.Z_J :=
      ⟨setup.w_J, fun h => (Finset.mem_erase.mp setup.hZJ_in).1 h.symm,
        (Finset.mem_filter.mp hwJ_c).2, fun q hq => setup.hwJ_miss q (hFix_eq setup.Z_J setup.hZJ_in ▸ hq)⟩
    have hOut_erP : ∀ Z ∈ Out.erase P, ReachesIn G c (Out.erase P) Z iS₂ := by
      intro Z hZ
      by_cases hZJ : Z = J
      · subst Z
        exact reachesIn_trans (reachesIn_step hZ (Finset.mem_erase.mp setup.hZJ_in).2 hJ_step)
          (reachesIn_mono (Finset.erase_subset _ _) (hFix_r setup.Z_J setup.hZJ_in))
      · exact reachesIn_mono (Finset.erase_subset _ _) (hFix_r Z (Finset.mem_erase.mpr ⟨hZJ, hZ⟩))
    have hOut_erJ : ∀ Z ∈ Out.erase J, ReachesIn G c (Out.erase J) Z iS₂ := by
      intro Z hZ
      have hFix_sub : Fix ⊆ Out.erase J := fun A hA =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hA).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hA).2).2⟩
      by_cases hZP : Z = P
      · subst Z
        exact reachesIn_trans (reachesIn_step hZ (hFix_sub setup.hZP_in) hP_step)
          (reachesIn_mono hFix_sub (hFix_r setup.Z_P setup.hZP_in))
      · exact reachesIn_mono hFix_sub (hFix_r Z (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hZ).1,
          Finset.mem_erase.mpr ⟨hZP, (Finset.mem_erase.mp hZ).2⟩⟩))
    have hOut_r : ∀ Z ∈ Out, ReachesIn G c Out Z iS₂ := fun Z hZ => by
      by_cases hZP : Z = P
      · exact reachesIn_mono (Finset.erase_subset _ _) (hOut_erJ Z (Finset.mem_erase.mpr ⟨hZP ▸ setup.hPJ, hZ⟩))
      · exact reachesIn_mono (Finset.erase_subset _ _) (hOut_erP Z (Finset.mem_erase.mpr ⟨hZP, hZ⟩))
    have h𝒢_term : ∀ U ∈ 𝒢, IsTerminal G c iS₂ U := by
      intro U hU
      have hUacc : U ∈ accClasses G c iS₂ := hacc_c.symm ▸ h𝒢_acc hU
      have hUS : U ≠ iS₂ := (Finset.mem_erase.mp (setup.h𝒢_sub hU)).1
      rw [isTerminal_iff_domDescendants_empty hUacc hUS]
      by_contra hne
      have hsub_desc : domDescendants G c iS₂ U ⊆ 𝒢.erase U := by
        intro Z hZ
        have hdom := (Finset.mem_filter.mp hZ).2
        refine Finset.mem_erase.mpr ⟨hdom.2.2.1.symm, ?_⟩
        by_contra hn𝒢
        have hZout : Z ∈ Out := Finset.mem_sdiff.mpr ⟨hacc_c ▸ hdom.2.1, hn𝒢⟩
        exact hdom.2.2.2 (reachesIn_mono (fun A hA => Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_sdiff.mp hA).2 (h ▸ hU), hacc_c.symm ▸ (Finset.mem_sdiff.mp hA).1⟩) (hOut_r Z hZout))
      obtain ⟨P', _, hbp', hch_sub⟩ := exists_bottomParent_in_subtree hUacc (Finset.nonempty_iff_ne_empty.mpr hne)
      have hle := (Finset.card_le_card (hch_sub.trans hsub_desc))
      have hd_le := hd_min c iS₂ iL P' hmax_c hbp'
      have h1 := Finset.card_erase_add_one hU
      rw [setup.h𝒢_card] at h1; omega
    have hdesc_PJ : ∀ H_nt ∈ ({P, J} : Finset (Fin r)), ¬ IsTerminal G c iS₂ H_nt →
        domDescendants G c iS₂ H_nt = 𝒢 := by
      intro H_nt hH hnt
      have hH_acc : H_nt ∈ accClasses G c iS₂ := by
        rw [hacc_c]; rcases Finset.mem_insert.mp hH with rfl | h2; exact hP_acc; rw [Finset.mem_singleton.mp h2]; exact hJ_acc
      have hH_neS : H_nt ≠ iS₂ := by
        rcases Finset.mem_insert.mp hH with rfl | h2; exact setup.hPS; rw [Finset.mem_singleton.mp h2]; exact setup.hJS
      have hne : (domDescendants G c iS₂ H_nt).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (fun h => hnt ((isTerminal_iff_domDescendants_empty hH_acc hH_neS).mpr h))
      have hsub : domDescendants G c iS₂ H_nt ⊆ 𝒢 := by
        intro Z hZ
        have hdom := (Finset.mem_filter.mp hZ).2
        by_contra hn𝒢
        have hZ_er : Z ∈ Out.erase H_nt := Finset.mem_erase.mpr ⟨hdom.2.2.1.symm, Finset.mem_sdiff.mpr ⟨hacc_c ▸ hdom.2.1, hn𝒢⟩⟩
        have hreach : ReachesIn G c (Out.erase H_nt) Z iS₂ := by
          rcases Finset.mem_insert.mp hH with rfl | h2
          · exact hOut_erP Z hZ_er
          · rw [Finset.mem_singleton.mp h2] at hZ_er ⊢; exact hOut_erJ Z hZ_er
        exact hdom.2.2.2 (reachesIn_mono (fun A hA =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hA).1, hacc_c.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hA).2).1⟩) hreach)
      obtain ⟨P', _, hbp', hch_sub⟩ := exists_bottomParent_in_subtree hH_acc hne
      have hd_le := hd_min c iS₂ iL P' hmax_c hbp'
      have hcard_ge : d ≤ (domDescendants G c iS₂ H_nt).card := hd_le.trans (Finset.card_le_card hch_sub)
      exact Finset.eq_of_subset_of_card_le hsub (by rw [setup.h𝒢_card]; exact hcard_ge)
    have hPJ_term : IsTerminal G c iS₂ P ∨ IsTerminal G c iS₂ J := by
      by_contra hboth; push Not at hboth
      have h1 := hdesc_PJ P (by simp) hboth.1
      have h2 := hdesc_PJ J (by simp) hboth.2
      obtain ⟨U₀, hU₀⟩ := setup.h𝒢_ne
      have hPU : StrictlyDominates G c iS₂ P U₀ := (Finset.mem_filter.mp (show U₀ ∈ domDescendants G c iS₂ P by rw [h1]; exact hU₀)).2
      have hJU : StrictlyDominates G c iS₂ J U₀ := (Finset.mem_filter.mp (show U₀ ∈ domDescendants G c iS₂ J by rw [h2]; exact hU₀)).2
      rcases strictlyDominates_total_of_same hPU hJU setup.hPJ with hJP_dom | hPJ_dom
      · exact hJP_dom.2.2.2 (reachesIn_mono (fun A hA => Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hA).1, hacc_c.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hA).2).1⟩)
          (hOut_erJ P (Finset.mem_erase.mpr ⟨setup.hPJ, setup.hP_out⟩)))
      · exact hPJ_dom.2.2.2 (reachesIn_mono (fun A hA => Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hA).1, hacc_c.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hA).2).1⟩)
          (hOut_erP J (Finset.mem_erase.mpr ⟨setup.hPJ.symm, setup.hJ_out⟩)))
    refine ⟨hFix_r, hOut_erP, hOut_erJ, hOut_r, h𝒢_term, hPJ_term, fun H_nt hH hnt => ?_⟩
    have hdesc := hdesc_PJ H_nt hH hnt
    have hOut_erH : ∀ Z ∈ Out.erase H_nt, ReachesIn G c (Out.erase H_nt) Z iS₂ := by
      rcases Finset.mem_insert.mp hH with rfl | h2
      · exact hOut_erP
      · rw [Finset.mem_singleton.mp h2]; exact hOut_erJ
    refine ⟨fun U hU Z hZ harc => ?_, hOut_erH, ?_⟩
    · have hHU : StrictlyDominates G c iS₂ H_nt U := (Finset.mem_filter.mp (hdesc.symm ▸ hU)).2
      have hUZ : ReachesIn G c ((accClasses G c iS₂).erase H_nt) U Z :=
        reachesIn_step (Finset.mem_erase.mpr ⟨hHU.2.2.1.symm, hacc_c.symm ▸ h𝒢_acc hU⟩)
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hZ).1, hacc_c.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).1⟩) harc
      have hZiS : ReachesIn G c ((accClasses G c iS₂).erase H_nt) Z iS₂ :=
        reachesIn_mono (fun A hA => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hA).1, hacc_c.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hA).2).1⟩)
          (hOut_erH Z hZ)
      exact hHU.2.2.2 (reachesIn_trans hUZ hZiS)
    · rcases Finset.mem_insert.mp hH with rfl | h2
      · exact ⟨setup.w_P, hwP_c, setup.Z_P, (Finset.mem_erase.mp setup.hZP_in).2,
          fun ⟨q, hq, hadj⟩ => setup.hwP_miss q (hFix_eq setup.Z_P setup.hZP_in ▸ hq) hadj⟩
      · rw [Finset.mem_singleton.mp h2]
        exact ⟨setup.w_J, hwJ_c, setup.Z_J,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp setup.hZJ_in).1, (Finset.mem_erase.mp (Finset.mem_erase.mp setup.hZJ_in).2).2⟩,
          fun ⟨q, hq, hadj⟩ => setup.hwJ_miss q (hFix_eq setup.Z_J setup.hZJ_in ▸ hq) hadj⟩
  -- Pick target `X ∈ 𝒢` and prove `CleanFamily G r s iS₂ X P_fam`!
  obtain ⟨X, hX_mem⟩ := setup.h𝒢_ne
  have hX_acc : X ∈ acc₀ := h𝒢_acc hX_mem
  have hXS : X ≠ iS₂ := (Finset.mem_erase.mp (setup.h𝒢_sub hX_mem)).1
  have hXP : X ≠ P := fun h => hP_not𝒢 (h ▸ hX_mem)
  have hXJ : X ≠ J := fun h => hJ_not𝒢 (h ▸ hX_mem)
  have hfam : CleanFamily G r s iS₂ X P_fam := by
    refine ⟨⟨c₂, iL₂, hP₀⟩, fun c iL hc => ⟨hc.1, Or.inr ⟨by unfold accCount; rw [hc.2.1]; exact ha2,
      (hfam_struct c iL hc).2.2.2.2.1 X hX_mem⟩⟩, ?_⟩
    intro c iL c' iL' hc hnear' hexch
    rcases hc with ⟨hmax_c, hacc_c, hFix_c, hwP_c, hwJ_c, hcont_c⟩
    have hX_term_c := (hfam_struct c iL ⟨hmax_c, hacc_c, hFix_c, hwP_c, hwJ_c, hcont_c⟩).2.2.2.2.1 X hX_mem
    have hacc_c' : accClasses G c' iS₂ = acc₀ := by
      have hreach : ∀ Z ∈ acc₀, ReachesIn G c' acc₀ Z iS₂ := by
        intro Z hZ
        by_cases hZX : Z = X
        · subst Z
          obtain ⟨m, hmX, hm_mov⟩ := exists_movable_of_acc_ne (hacc_c.symm ▸ hX_acc) hXS
          rcases hm_mov with ⟨_, Y, hYacc, hYX, hmiss⟩
          have hY_er : Y ∈ (accClasses G c iS₂).erase X :=
            Finset.mem_erase.mpr ⟨by rw [(Finset.mem_filter.mp hmX).2] at hYX; exact hYX, hYacc⟩
          have hstep : ReachesIn G c' acc₀ X Y := reachesIn_step hX_acc (hacc_c ▸ hYacc)
            ⟨m, (Finset.mem_erase.mp hY_er).1.symm,
              (Finset.mem_filter.mp (hexch.2.1 m hmX ⟨(Finset.mem_filter.mp hmX).2.symm ▸ hX_term_c.1, Y, hYacc, hYX, hmiss⟩)).2,
              fun q hq => hmiss q (hexch.1 Y hY_er ▸ hq)⟩
          have hY_reach : ReachesIn G c' acc₀ Y iS₂ :=
            reachesIn_transfer (hX_term_c.2.2 Y hYacc (Finset.mem_erase.mp hY_er).1)
              (fun A hA => by rw [← hacc_c]; exact (Finset.mem_erase.mp hA).2) hexch.1
          exact reachesIn_trans hstep hY_reach
        · exact reachesIn_transfer (hX_term_c.2.2 Z (by rw [hacc_c]; exact hZ) hZX)
            (fun A hA => by rw [← hacc_c]; exact (Finset.mem_erase.mp hA).2) hexch.1
      exact (accClasses_eq_of_outside_unchanged hmax_c hnear' (by rw [hacc_c]; exact hreach)).trans hacc_c
    have hmax_c' : HasMaxAccess G r s c' iS₂ iL' :=
      ⟨hnear', fun c'' iS'' iL'' hn'' => by
        have h1 := hmax_c.2 c'' iS'' iL'' hn''; unfold accCount at h1 ⊢; rw [hacc_c', ← hacc_c]; exact h1⟩
    have hFix_c' : ∀ Z ∈ Fix, colorClass c' Z = colorClass c₂ Z := fun Z hZ => by
      have hZX : Z ≠ X := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).2 (h ▸ hX_mem)
      exact (hexch.1 Z (Finset.mem_erase.mpr ⟨hZX, hacc_c.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).1⟩)).trans (hFix_c Z hZ)
    have hwP_c' : setup.w_P ∈ colorClass c' P :=
      (hexch.1 P (Finset.mem_erase.mpr ⟨hXP.symm, hacc_c.symm ▸ hP_acc⟩)).symm ▸ hwP_c
    have hwJ_c' : setup.w_J ∈ colorClass c' J :=
      (hexch.1 J (Finset.mem_erase.mpr ⟨hXJ.symm, hacc_c.symm ▸ hJ_acc⟩)).symm ▸ hwJ_c
    have hcont_c' : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c' U, f_cnt - 1 ≤ degIn G FixSet x := by
      intro U hU x hxU
      by_cases hUX : U = X
      · subst U
        by_cases hx_old : x ∈ colorClass c X
        · exact hcont_c X hX_mem x hx_old
        · have hxB : x ∈ Bset G c iS₂ := (hexch.2.2 x (Finset.mem_sdiff.mpr ⟨hxU, hx_old⟩)).1
          -- `x ∈ B` meets all `f_cnt - 1` classes in `Fix` (unchanged from `c₂`)!
          have hdisj : Set.PairwiseDisjoint (Fix : Set (Fin r)) (fun Z => N_in G (colorClass c₂ Z) x) := by
            intro Z₁ _ Z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
          have hsub : Fix.biUnion (fun Z => N_in G (colorClass c₂ Z) x) ⊆ N_in G FixSet x := fun q hq => by
            rcases Finset.mem_biUnion.mp hq with ⟨Z, hZ, hqZ⟩
            exact mem_N_in.mpr ⟨(mem_N_in.mp hqZ).1, Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨Z, hZ, (mem_N_in.mp hqZ).2⟩))⟩
          have hle := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj] at hle
          have hge : f_cnt - 1 ≤ ∑ Z ∈ Fix, (N_in G (colorClass c₂ Z) x).card := by
            calc f_cnt - 1 = ∑ _Z ∈ Fix, 1 := by simp [hcard_Fix]
              _ ≤ _ := Finset.sum_le_sum (fun Z hZ => by
                  rcases Bset_meets_acc hxB (hacc_c.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).1) with ⟨q, hqZ, hxq⟩
                  exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hxq, hFix_c Z hZ ▸ hqZ⟩⟩)
          unfold degIn; omega
      · rw [hexch.1 U (Finset.mem_erase.mpr ⟨hUX, hacc_c.symm ▸ h𝒢_acc hU⟩)] at hxU
        exact hcont_c U hU x hxU
    exact ⟨hmax_c', hacc_c', hFix_c', hwP_c', hwJ_c', hcont_c'⟩
  -- Minimize over `P_fam` using `useMod = true`, `ℋ := insert P (insert J (𝒢.erase X))` (size `d + 1`)!
  let ℋ : Finset (Fin r) := insert P (insert J (𝒢.erase X))
  have hℋ_card : ℋ.card = d + 1 := by
    have hJ_not : J ∉ 𝒢.erase X := fun h => hJ_not𝒢 (Finset.mem_erase.mp h).2
    have hP_not : P ∉ insert J (𝒢.erase X) := fun h => by
      rcases Finset.mem_insert.mp h with hPJ | h'
      · exact setup.hPJ hPJ
      · exact hP_not𝒢 (Finset.mem_erase.mp h').2
    have her : (𝒢.erase X).card + 1 = d := by rw [← setup.h𝒢_card]; exact Finset.card_erase_add_one hX_mem
    have hd_pos : 1 ≤ d := by rw [← setup.h𝒢_card]; exact Finset.card_pos.mpr setup.h𝒢_ne
    change (insert P (insert J (𝒢.erase X))).card = d + 1
    rw [Finset.card_insert_of_notMem hP_not, Finset.card_insert_of_notMem hJ_not]; omega
  let k_of : V → ℕ := fun x => kValNat G a b ℋ.card x
  let f : V → ℕ → ℚ := fun x D => costFn true b (k_of x) D
  have hf_all : ∀ c iL, P_fam c iL → IsCostFn (inaccCount G c iS₂) f := fun c iL hc => by
    have hbc : inaccCount G c iS₂ = b := by unfold inaccCount inaccClasses; rw [hc.2.1]; rfl
    rw [hbc]
    exact ⟨fun _ _ => costFn_nonneg true hb2 _, fun _ _ _ h => costFn_mono true hb2 h,
      fun _ _ h => costFn_eq_zero_of_le_b_add_one true hb2 h⟩
  have hb2_all : ∀ c iL, P_fam c iL → 2 ≤ inaccCount G c iS₂ := fun c iL hc => by
    have hbc : inaccCount G c iS₂ = b := by unfold inaccCount inaccClasses; rw [hc.2.1]; rfl
    rw [hbc]; exact hb2
  obtain ⟨c_min, iL_min, hP_min, hmin_phi, hmax_lg, _, hclean_min, hno_lg_min⟩ :=
    exists_clean_minimizer hmin P_fam hfam hb2_all f hf_all
  have hacc_min : accClasses G c_min iS₂ = acc₀ := hP_min.2.1
  have ha_min : accCount G c_min iS₂ = a := by unfold accCount; rw [hacc_min]; rfl
  have hb_min : inaccCount G c_min iS₂ = b := by unfold inaccCount inaccClasses; rw [hacc_min]; rfl
  rcases hfam_struct c_min iL_min hP_min with ⟨hFix_r, hOut_erP, hOut_erJ, hOut_r, h𝒢_term, hPJ_term, hnt_props⟩
  have hX_term_min : IsTerminal G c_min iS₂ X := h𝒢_term X hX_mem
  obtain ⟨_, ⟨red⟩⟩ := exists_exhaustive_reduction hmin hfam (hb_min.symm ▸ hb2) f (hf_all c_min iL_min hP_min)
    hP_min hmin_phi hmax_lg hclean_min hno_lg_min
  -- Helper: any subgroup `𝒦 ⊆ 𝒢` stays terminal in `WitnessFamily G s c_min iS₂ 𝒦 H_nt none`!
  have h𝒦_term_min : ∀ H_nt ∈ ({P, J} : Finset (Fin r)), ¬ IsTerminal G c_min iS₂ H_nt →
      ∀ (𝒦 : Finset (Fin r)), 𝒦 ⊆ 𝒢 → 𝒦.Nonempty →
        ∀ c' iL', WitnessFamily G s c_min iS₂ 𝒦 H_nt none c' iL' → ∀ U ∈ 𝒦, IsTerminal G c' iS₂ U := by
    intro H_nt hH hnt 𝒦 h𝒦_sub _ c' iL' hw_c' U hU
    have hU_acc : U ∈ accClasses G c' iS₂ := hw_c'.2.1.symm ▸ hacc_min.symm ▸ h𝒢_acc (h𝒦_sub hU)
    have hU_neS : U ≠ iS₂ := (Finset.mem_erase.mp (setup.h𝒢_sub (h𝒦_sub hU))).1
    rw [isTerminal_iff_domDescendants_empty hU_acc hU_neS]
    by_contra hne
    -- Every class in `acc₀ \ 𝒦` is unchanged from `c_min` and reaches `iS₂` inside `acc₀ \ 𝒦`!
    -- Wait: what if `Z ∈ 𝒢 \ 𝒦`? `Z ∈ 𝒢` is in `acc₀ \ 𝒦`, unchanged in `c'`; in `c_min`, `Z` reaches `H_nt`
    -- via `𝒢`? No — we only need `Z ∈ Out` reaches `iS₂` inside `Out ⊆ acc₀ \ 𝒦`!
    -- For `Z ∈ 𝒢 \ 𝒦`, could `U ∈ 𝒦` dominate `Z`? YES if `Z` only escaped through `𝒦` — wait:
    -- Even better! `domDescendants G c' iS₂ U ⊆ 𝒢.erase U` STILL holds (because `Out ⊆ acc₀ \ 𝒦` is unchanged
    -- in `c'` and reaches `iS₂` inside `Out`!)! And `(𝒢.erase U).card = d - 1 < d`, contradicting `hd_min`!
    have hsub_desc : domDescendants G c' iS₂ U ⊆ 𝒢.erase U := by
      intro Z hZ
      have hdom := (Finset.mem_filter.mp hZ).2
      refine Finset.mem_erase.mpr ⟨hdom.2.2.1.symm, ?_⟩
      by_contra hn𝒢
      have hZ_out : Z ∈ Out := Finset.mem_sdiff.mpr ⟨hacc_min ▸ hw_c'.2.1 ▸ hdom.2.1, hn𝒢⟩
      have hOut_c' : ReachesIn G c' Out Z iS₂ :=
        reachesIn_transfer (hOut_r Z hZ_out) (Finset.Subset.refl _) (fun A hA =>
          hw_c'.2.2.1 A (Finset.mem_sdiff.mpr ⟨hacc_min.symm ▸ (Finset.mem_sdiff.mp hA).1, fun h => (Finset.mem_sdiff.mp hA).2 (h𝒦_sub h)⟩))
      exact hdom.2.2.2 (reachesIn_mono (fun A hA => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_sdiff.mp hA).2 (h ▸ h𝒦_sub hU),
          hw_c'.2.1.symm ▸ hacc_min.symm ▸ (Finset.mem_sdiff.mp hA).1⟩) hOut_c')
    obtain ⟨P', _, hbp', hch_sub⟩ := exists_bottomParent_in_subtree hU_acc (Finset.nonempty_iff_ne_empty.mpr hne)
    have hle := Finset.card_le_card (hch_sub.trans hsub_desc)
    have hd_le := hd_min c' iS₂ iL' P' hw_c'.1 hbp'
    have h1 := Finset.card_erase_add_one (h𝒦_sub hU)
    rw [setup.h𝒢_card] at h1; omega
  -- Define `H_circ`, `ReqOk`, and `DefSet`!
  let H_circ : Fin r → Finset V := fun H => if H = J then colorClass c_min J \ setup.Excl else colorClass c_min H
  let PathOk : Fin r → V → Prop := fun H v =>
    IsTerminal G c_min iS₂ H ∨
    (∀ U ∈ 𝒢, ∃ U_last ∈ 𝒢, ReachesIn G c_min 𝒢 U U_last ∧
      ∃ w_last ∈ DirectWitnesses G c_min U_last H, ¬ G.Adj w_last v)
  let ReqOk : V → Fin r → Prop := fun v H =>
    v ∈ Bset G c_min iS₂ ∧ H ∈ ℋ ∧ 2 ≤ (N_in G (colorClass c_min X) v).card ∧
    (0 < ∑ x ∈ (N_in G (colorClass c_min X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
      lamFn true b (k_of x) (degIn G (Bset G c_min iS₂) x)) ∧
    (N_in G (colorClass c_min H) v).card = 1 ∧ PathOk H v
  let DefSet : Finset V :=
    if hnt : ∃ H_nt ∈ ({P, J} : Finset (Fin r)), ¬ IsTerminal G c_min iS₂ H_nt ∧ (DirectWitnesses G c_min X H_nt).card ≤ 2 then
      (DirectWitnesses G c_min X hnt.choose).filter (fun x => k_of x = 3 ∧ degIn G (Bset G c_min iS₂) x ≤ 2 * b + 1)
    else ∅
  let ρ : V → ℕ := fun x => if x ∈ DefSet then 2 else k_of x
  -- Step 1: Run `run_comparison_cost_ineq` to get `∑ P_val true b (k_of x) (ρ x) (d_x) ≤ 0`!
  have hℋ_sub : ℋ ⊆ (accClasses G c_min iS₂).erase X := fun H hH => by
    rw [hacc_min]; rcases Finset.mem_insert.mp hH with rfl | h1
    · exact Finset.mem_erase.mpr ⟨hXP.symm, hP_acc⟩
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact Finset.mem_erase.mpr ⟨hXJ.symm, hJ_acc⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h2).1, h𝒢_acc (Finset.mem_erase.mp h2).2⟩
  have hcost : ∑ x ∈ red.F.filter (fun x => 2 ≤ k_of x),
      P_val true b (k_of x) (ρ x) (degIn G (Bset G c_min iS₂) x) ≤ 0 := by
    have hrun := run_comparison_cost_ineq hmin hfam hP_min (hb_min.symm ▸ hb2) (ha_min.symm ▸ ha2)
      hclean_min hX_term_min true k_of ρ (by rw [hb_min]; exact hmin_phi) red
      ℋ hℋ_sub H_circ ReqOk ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hb_min] at hrun; exact hrun
    · -- `hreq_valid`
      intro v H ⟨hvB, hHℋ, hvX2, hpos, hcard1, hpok⟩
      rcases Finset.card_eq_one.mp hcard1 with ⟨p₀, hp₀⟩
      have hp₀H : p₀ ∈ colorClass c_min H := (mem_N_in.mp (by rw [hp₀]; exact Finset.mem_singleton_self p₀)).2
      have hH_acc : H ∈ accClasses G c_min iS₂ := (Finset.mem_erase.mp (hℋ_sub hHℋ)).2
      have hHX : H ≠ X := (Finset.mem_erase.mp (hℋ_sub hHℋ)).1
      refine ⟨hvB, hHℋ, hvX2, by rw [hb_min]; exact hpos, ⟨p₀, hp₀H, hp₀⟩, ?_⟩
      by_cases hHt : IsTerminal G c_min iS₂ H
      · exact ⟨HelperExitData.terminal ⟨hH_acc, hHX, hHt.2.1, hHt, hX_term_min⟩⟩
      · have hHPJ : H ∈ ({P, J} : Finset (Fin r)) := by
          rcases Finset.mem_insert.mp hHℋ with rfl | h1; simp
          rcases Finset.mem_insert.mp h1 with rfl | h2; simp
          exact False.elim (hHt (h𝒢_term H (Finset.mem_erase.mp h2).2))
        have hH_neS : H ≠ iS₂ := by
          rcases Finset.mem_insert.mp hHPJ with rfl | h2; exact setup.hPS; rw [Finset.mem_singleton.mp h2]; exact setup.hJS
        have hpt := hpok.resolve_left hHt
        rcases hnt_props H hHPJ hHt with ⟨_, hOut_erH, hH_exit⟩
        have h𝒢_sub_H : 𝒢 ⊆ (accClasses G c_min iS₂).erase H := fun U hU =>
          Finset.mem_erase.mpr ⟨fun h => by
            rcases Finset.mem_insert.mp hHPJ with rfl | h2; exact hP_not𝒢 (h ▸ hU); exact hJ_not𝒢 ((Finset.mem_singleton.mp h2) ▸ h ▸ hU),
            hacc_min.symm ▸ h𝒢_acc hU⟩
        have hsdiff_eq : accClasses G c_min iS₂ \ insert H 𝒢 = Out.erase H := by
          rw [hacc_min]; ext Z; simp only [Out, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        refine ⟨HelperExitData.onlyExit ⟨𝒢, hH_acc, hHX, h𝒢_sub_H, hX_mem,
          fun h => (Finset.mem_erase.mp (setup.h𝒢_sub h)).1 rfl,
          fun h => False.elim (hH_neS h), fun _ => ⟨by rw [hsdiff_eq]; exact hH_exit, by rw [hsdiff_eq]; exact hOut_erH⟩,
          fun U hU => ?_⟩⟩
        rcases hpt U hU with ⟨U_last, hUl, hreach, w_last, hw_last, hwv⟩
        have hwU := (Finset.mem_filter.mp hw_last).1
        have hw_miss := (Finset.mem_filter.mp hw_last).2
        have hw_mov : IsMovable G c_min iS₂ w_last :=
          ⟨(Finset.mem_filter.mp hwU).2.symm ▸ (hacc_min.symm ▸ h𝒢_acc hUl), H, hH_acc,
            by rw [(Finset.mem_filter.mp hwU).2]; exact (Finset.mem_erase.mp (h𝒢_sub_H hUl)).1.symm, hw_miss⟩
        exact ⟨U_last, hUl, hreach, w_last, hwU, (not_meets_iff_misses G _ _).mpr hw_miss, hwv,
          no_solo_of_terminal_movable hmin hP_min.1 (hb_min.symm ▸ hb2) hclean_min (h𝒢_term U_last hUl) hwU hw_mov⟩
    · -- `hH_circ_immov`
      intro H hH z hzH hz_immov
      dsimp only [H_circ]; split_ifs with hHJ
      · subst hHJ
        refine Finset.mem_sdiff.mpr ⟨hzH, fun hzE => ?_⟩
        have hzw : z = setup.w_J := Finset.mem_singleton.mp (setup.hExcl_sub hzE)
        have hZJ_er : setup.Z_J ∈ (accClasses G c_min iS₂).erase J :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp setup.hZJ_in).1,
            hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp setup.hZJ_in).2).2).1⟩
        rcases hz_immov setup.Z_J hZJ_er with ⟨q, hq, hzq⟩
        exact setup.hwJ_miss q (hP_min.2.2.1 setup.Z_J setup.hZJ_in ▸ hq) (hzw ▸ hzq)
      · exact hzH
    · -- `hP_end_all`
      intro v H hok he ar' c_end iL_end hc_near hc_oth hc_H hB_end
      have hH_acc : H ∈ accClasses G c_min iS₂ := (Finset.mem_erase.mp (hℋ_sub hok.2.1)).2
      have hacc_end : accClasses G c_end iS₂ = acc₀ := by
        have hsub : accClasses G c_min iS₂ ⊆ accClasses G c_end iS₂ := fun Y hY =>
          (mem_accClasses_iff G c_end iS₂ Y).mpr
            (reachesIn_mono (Finset.subset_univ _) (ar'.hs.acc_reach_iS hc_oth hc_H Y hY))
        exact ((Finset.eq_of_subset_of_card_le hsub (hP_min.1.2 c_end iS₂ iL_end hc_near)).symm).trans hacc_min
      have hmax_end : HasMaxAccess G r s c_end iS₂ iL_end :=
        ⟨hc_near, fun c'' iS'' iL'' hn'' => by
          have h1 := hP_min.1.2 c'' iS'' iL'' hn''; unfold accCount at h1 ⊢; rw [hacc_end, ← hacc_min]; exact h1⟩
      have hH_notFix : H ∉ Fix := fun h => by
        rcases Finset.mem_insert.mp hok.2.1 with rfl | h1
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact (Finset.mem_erase.mp h).1 rfl
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).2 (Finset.mem_erase.mp h2).2
      have hFix_end : ∀ Z ∈ Fix, colorClass c_end Z = colorClass c₂ Z := fun Z hZ =>
        (hc_oth Z (Finset.mem_erase.mpr ⟨fun h => hH_notFix (h ▸ hZ),
          hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).1⟩)).trans (hP_min.2.2.1 Z hZ)
      have hwP_end : setup.w_P ∈ colorClass c_end P := by
        by_cases hHP : H = P
        · subst hHP; rw [hc_H]; refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hP_min.2.2.2.1, fun hOut => ?_⟩))
          have hZP_er : setup.Z_P ∈ (accClasses G c_min iS₂).erase P :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp setup.hZP_in).2).1,
              hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp setup.hZP_in).2).2).1⟩
          rcases ar'.hs.hD_meets_other setup.w_P (Finset.mem_union.mpr (Or.inr hOut)) setup.Z_P hZP_er with ⟨q, hq, hadj⟩
          exact setup.hwP_miss q (hP_min.2.2.1 setup.Z_P setup.hZP_in ▸ hq) hadj
        · rw [hc_oth P (Finset.mem_erase.mpr ⟨Ne.symm hHP, hacc_min.symm ▸ hP_acc⟩)]; exact hP_min.2.2.2.1
      have hwJ_end : setup.w_J ∈ colorClass c_end J := by
        by_cases hHJ : H = J
        · subst hHJ; rw [hc_H]; refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hP_min.2.2.2.2.1, fun hOut => ?_⟩))
          have hZJ_er : setup.Z_J ∈ (accClasses G c_min iS₂).erase J :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp setup.hZJ_in).1,
              hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp setup.hZJ_in).2).2).1⟩
          rcases ar'.hs.hD_meets_other setup.w_J (Finset.mem_union.mpr (Or.inr hOut)) setup.Z_J hZJ_er with ⟨q, hq, hadj⟩
          exact setup.hwJ_miss q (hP_min.2.2.1 setup.Z_J setup.hZJ_in ▸ hq) hadj
        · rw [hc_oth J (Finset.mem_erase.mpr ⟨Ne.symm hHJ, hacc_min.symm ▸ hJ_acc⟩)]; exact hP_min.2.2.2.2.1
      have hcont_end : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c_end U, f_cnt - 1 ≤ degIn G FixSet x := by
        intro U hU x hxU
        by_cases hUH : U = H
        · subst U; rw [hc_H] at hxU
          rcases Finset.mem_union.mp hxU with h1 | hIn
          · exact hP_min.2.2.2.2.2 H hU x (Finset.mem_sdiff.mp h1).1
          · have hdisj : Set.PairwiseDisjoint (Fix : Set (Fin r)) (fun Z => N_in G (colorClass c₂ Z) x) := by
              intro Z₁ _ Z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
            have hsub : Fix.biUnion (fun Z => N_in G (colorClass c₂ Z) x) ⊆ N_in G FixSet x := fun q hq => by
              rcases Finset.mem_biUnion.mp hq with ⟨Z, hZ, hqZ⟩
              exact mem_N_in.mpr ⟨(mem_N_in.mp hqZ).1, Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨Z, hZ, (mem_N_in.mp hqZ).2⟩))⟩
            have hle := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj] at hle
            have hge : f_cnt - 1 ≤ ∑ Z ∈ Fix, (N_in G (colorClass c₂ Z) x).card := by
              calc f_cnt - 1 = ∑ _Z ∈ Fix, 1 := by simp [hcard_Fix]
                _ ≤ _ := Finset.sum_le_sum (fun Z hZ => by
                    rcases Bset_meets_acc (ar'.hs.hIn_sub hIn) (hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).1) with ⟨q, hqZ, hxq⟩
                    exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hxq, hP_min.2.2.1 Z hZ ▸ hqZ⟩⟩)
            unfold degIn; omega
        · rw [hc_oth U (Finset.mem_erase.mpr ⟨hUH, hacc_min.symm ▸ h𝒢_acc hU⟩)] at hxU
          exact hP_min.2.2.2.2.2 U hU x hxU
      have hP_end_c : P_fam c_end iL_end := ⟨hmax_end, hacc_end, hFix_end, hwP_end, hwJ_end, hcont_end⟩
      exact ⟨hP_end_c, (hfam_struct c_end iL_end hP_end_c).2.2.2.2.1 X hX_mem⟩
    · -- `hSurv_all`
      intro v H hok he ar' _
      refine survivesXSwap_of_terminal_or_outside ar'.hs hmin hP_min.1 (hb_min.symm ▸ hb2) (ha_min.symm ▸ ha2) hclean_min ?_
      intro U hU
      have hU_acc : U ∈ acc₀ := hacc_min ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2
      have hUH : U ≠ H := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).1
      by_cases hU𝒢 : U ∈ 𝒢
      · exact Or.inl (h𝒢_term U hU𝒢)
      · right; left
        have hOut_sub : ∀ S_dom : Finset (Fin r), S_dom ⊆ Out.erase H → S_dom ⊆ ((accClasses G c_min iS₂).erase H).erase X :=
          fun S_dom hS Z hZ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hS hZ)).2).2 (h ▸ hX_mem),
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hS hZ)).1, hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hS hZ)).2).1⟩⟩
        by_cases hHP : H = P
        · exact reachesIn_mono (hOut_sub (Out.erase P) (by rw [hHP]))
            (hOut_erP U (Finset.mem_erase.mpr ⟨hHP ▸ hUH, Finset.mem_sdiff.mpr ⟨hU_acc, hU𝒢⟩⟩))
        · by_cases hHJ : H = J
          · exact reachesIn_mono (hOut_sub (Out.erase J) (by rw [hHJ]))
              (hOut_erJ U (Finset.mem_erase.mpr ⟨hHJ ▸ hUH, Finset.mem_sdiff.mpr ⟨hU_acc, hU𝒢⟩⟩))
          · -- `H ∈ 𝒢`, so `Out ⊆ Out.erase H`!
            have hH_notOut : H ∉ Out := fun h => by
              rcases Finset.mem_insert.mp hok.2.1 with rfl | h1; exact hHP rfl
              rcases Finset.mem_insert.mp h1 with rfl | h2; exact hHJ rfl
              exact (Finset.mem_sdiff.mp h).2 (Finset.mem_erase.mp h2).2
            exact reachesIn_mono (hOut_sub Out (fun Z hZ => Finset.mem_erase.mpr ⟨fun h => hH_notOut (h ▸ hZ), hZ⟩))
              (hOut_r U (Finset.mem_sdiff.mpr ⟨hU_acc, hU𝒢⟩))
    · -- `hP_tri_all`
      intro v H hok he ar' u_sw c c_tri iL_tri _ huB hcX hc_immov hu_solo hc_near hc_oth hc_H hc_X hB_tri _
      have hsurv : ar'.hs.SurvivesXSwap := by
        refine survivesXSwap_of_terminal_or_outside ar'.hs hmin hP_min.1 (hb_min.symm ▸ hb2) (ha_min.symm ▸ ha2) hclean_min ?_
        intro U hU
        have hU_acc : U ∈ acc₀ := hacc_min ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2
        have hUH : U ≠ H := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).1
        by_cases hU𝒢 : U ∈ 𝒢
        · exact Or.inl (h𝒢_term U hU𝒢)
        · right; left
          have hOut_sub : ∀ S_dom : Finset (Fin r), S_dom ⊆ Out.erase H → S_dom ⊆ ((accClasses G c_min iS₂).erase H).erase X :=
            fun S_dom hS Z hZ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hS hZ)).2).2 (h ▸ hX_mem),
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hS hZ)).1, hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hS hZ)).2).1⟩⟩
          by_cases hHP : H = P
          · exact reachesIn_mono (hOut_sub (Out.erase P) (by rw [hHP]))
              (hOut_erP U (Finset.mem_erase.mpr ⟨hHP ▸ hUH, Finset.mem_sdiff.mpr ⟨hU_acc, hU𝒢⟩⟩))
          · by_cases hHJ : H = J
            · exact reachesIn_mono (hOut_sub (Out.erase J) (by rw [hHJ]))
                (hOut_erJ U (Finset.mem_erase.mpr ⟨hHJ ▸ hUH, Finset.mem_sdiff.mpr ⟨hU_acc, hU𝒢⟩⟩))
            · have hH_notOut : H ∉ Out := fun h => by
                rcases Finset.mem_insert.mp hok.2.1 with rfl | h1; exact hHP rfl
                rcases Finset.mem_insert.mp h1 with rfl | h2; exact hHJ rfl
                exact (Finset.mem_sdiff.mp h).2 (Finset.mem_erase.mp h2).2
              exact reachesIn_mono (hOut_sub Out (fun Z hZ => Finset.mem_erase.mpr ⟨fun h => hH_notOut (h ▸ hZ), hZ⟩))
                (hOut_r U (Finset.mem_sdiff.mpr ⟨hU_acc, hU𝒢⟩))
      have hacc_tri : accClasses G c_tri iS₂ = acc₀ := by
        have hsub : accClasses G c_min iS₂ ⊆ accClasses G c_tri iS₂ := fun Y hY =>
          (mem_accClasses_iff G c_tri iS₂ Y).mpr
            (reachesIn_mono (Finset.subset_univ _) (hsurv c u_sw hcX hc_immov huB hu_solo c_tri hc_oth hc_H hc_X Y hY))
        exact ((Finset.eq_of_subset_of_card_le hsub (hP_min.1.2 c_tri iS₂ iL_tri hc_near)).symm).trans hacc_min
      have hmax_tri : HasMaxAccess G r s c_tri iS₂ iL_tri :=
        ⟨hc_near, fun c'' iS'' iL'' hn'' => by
          have h1 := hP_min.1.2 c'' iS'' iL'' hn''; unfold accCount at h1 ⊢; rw [hacc_tri, ← hacc_min]; exact h1⟩
      have hH_notFix : H ∉ Fix := fun h => by
        rcases Finset.mem_insert.mp hok.2.1 with rfl | h1
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact (Finset.mem_erase.mp h).1 rfl
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).2 (Finset.mem_erase.mp h2).2
      have hFix_tri : ∀ Z ∈ Fix, colorClass c_tri Z = colorClass c₂ Z := fun Z hZ =>
        (hc_oth Z (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).2 (h ▸ hX_mem),
          Finset.mem_erase.mpr ⟨fun h => hH_notFix (h ▸ hZ),
            hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).1⟩⟩)).trans (hP_min.2.2.1 Z hZ)
      have hwP_tri : setup.w_P ∈ colorClass c_tri P := by
        by_cases hHP : H = P
        · subst hHP; rw [hc_H]; refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hP_min.2.2.2.1, fun hOut => ?_⟩))
          have hZP_er : setup.Z_P ∈ (accClasses G c_min iS₂).erase P :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp setup.hZP_in).2).1,
              hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp setup.hZP_in).2).2).1⟩
          rcases ar'.hs.hD_meets_other setup.w_P (Finset.mem_union.mpr (Or.inr hOut)) setup.Z_P hZP_er with ⟨q, hq, hadj⟩
          exact setup.hwP_miss q (hP_min.2.2.1 setup.Z_P setup.hZP_in ▸ hq) hadj
        · rw [hc_oth P (Finset.mem_erase.mpr ⟨hXP.symm, Finset.mem_erase.mpr ⟨Ne.symm hHP, hacc_min.symm ▸ hP_acc⟩⟩)]
          exact hP_min.2.2.2.1
      have hwJ_tri : setup.w_J ∈ colorClass c_tri J := by
        by_cases hHJ : H = J
        · subst hHJ; rw [hc_H]; refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hP_min.2.2.2.2.1, fun hOut => ?_⟩))
          have hZJ_er : setup.Z_J ∈ (accClasses G c_min iS₂).erase J :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp setup.hZJ_in).1,
              hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp setup.hZJ_in).2).2).1⟩
          rcases ar'.hs.hD_meets_other setup.w_J (Finset.mem_union.mpr (Or.inr hOut)) setup.Z_J hZJ_er with ⟨q, hq, hadj⟩
          exact setup.hwJ_miss q (hP_min.2.2.1 setup.Z_J setup.hZJ_in ▸ hq) hadj
        · rw [hc_oth J (Finset.mem_erase.mpr ⟨hXJ.symm, Finset.mem_erase.mpr ⟨Ne.symm hHJ, hacc_min.symm ▸ hJ_acc⟩⟩)]
          exact hP_min.2.2.2.2.1
      have hB_meets_Fix : ∀ x ∈ Bset G c_min iS₂, f_cnt - 1 ≤ degIn G FixSet x := fun x hxB => by
        have hdisj : Set.PairwiseDisjoint (Fix : Set (Fin r)) (fun Z => N_in G (colorClass c₂ Z) x) := by
          intro Z₁ _ Z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
        have hsub : Fix.biUnion (fun Z => N_in G (colorClass c₂ Z) x) ⊆ N_in G FixSet x := fun q hq => by
          rcases Finset.mem_biUnion.mp hq with ⟨Z, hZ, hqZ⟩
          exact mem_N_in.mpr ⟨(mem_N_in.mp hqZ).1, Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨Z, hZ, (mem_N_in.mp hqZ).2⟩))⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_biUnion hdisj] at hle
        have hge : f_cnt - 1 ≤ ∑ Z ∈ Fix, (N_in G (colorClass c₂ Z) x).card := by
          calc f_cnt - 1 = ∑ _Z ∈ Fix, 1 := by simp [hcard_Fix]
            _ ≤ _ := Finset.sum_le_sum (fun Z hZ => by
                rcases Bset_meets_acc hxB (hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).1) with ⟨q, hqZ, hxq⟩
                exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hxq, hP_min.2.2.1 Z hZ ▸ hqZ⟩⟩)
        unfold degIn; omega
      have hcont_tri : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c_tri U, f_cnt - 1 ≤ degIn G FixSet x := by
        intro U hU x hxU
        by_cases hUH : U = H
        · subst U; rw [hc_H] at hxU
          rcases Finset.mem_union.mp hxU with h1 | hIn
          · exact hP_min.2.2.2.2.2 H hU x (Finset.mem_sdiff.mp h1).1
          · exact hB_meets_Fix x (ar'.hs.hIn_sub hIn)
        · by_cases hUX : U = X
          · subst U; rw [hc_X] at hxU
            rcases Finset.mem_insert.mp hxU with hx_eq | h1
            · rw [hx_eq]; exact hB_meets_Fix u_sw huB
            · exact hP_min.2.2.2.2.2 X hX_mem x (Finset.mem_erase.mp h1).2
          · rw [hc_oth U (Finset.mem_erase.mpr ⟨hUX, Finset.mem_erase.mpr ⟨hUH, hacc_min.symm ▸ h𝒢_acc hU⟩⟩)] at hxU
            exact hP_min.2.2.2.2.2 U hU x hxU
      have hP_tri_c : P_fam c_tri iL_tri := ⟨hmax_tri, hacc_tri, hFix_tri, hwP_tri, hwJ_tri, hcont_tri⟩
      exact ⟨hP_tri_c, (hfam_struct c_tri iL_tri hP_tri_c).2.2.2.2.1 X hX_mem⟩
    · -- `hroot_helpers`
      intro x hxF hkx hlam_pos v hvN
      have hvB : v ∈ Bset G c_min iS₂ := (mem_N_in.mp hvN).2
      have hpos_v : 0 < ∑ y ∈ (N_in G (colorClass c_min X) v).filter (fun y => y ∈ red.F ∧ 2 ≤ k_of y),
          lamFn true b (k_of y) (degIn G (Bset G c_min iS₂) y) := by
        have hx_in : x ∈ (N_in G (colorClass c_min X) v).filter (fun y => y ∈ red.F ∧ 2 ≤ k_of y) :=
          Finset.mem_filter.mpr ⟨mem_N_in.mpr ⟨(mem_N_in.mp hvN).1.symm, red.hF_X hxF⟩, hxF, hkx⟩
        have hle := Finset.single_le_sum (f := fun y => lamFn true b (k_of y) (degIn G (Bset G c_min iS₂) y))
          (fun _ _ => lamFn_nonneg true hb2 _) hx_in
        rw [hb_min] at hlam_pos; linarith
      have hrl_pos : 0 < rootLoss true G (accCount G c_min iS₂) (inaccCount G c_min iS₂) ℋ.card
          (colorClass c_min X) (Bset G c_min iS₂) v := by
        unfold rootLoss vertexLam
        have hx_in : x ∈ N_in G (colorClass c_min X) v := mem_N_in.mpr ⟨(mem_N_in.mp hvN).1.symm, red.hF_X hxF⟩
        have hle := Finset.single_le_sum (f := fun y => lamFn true (inaccCount G c_min iS₂)
            (kValNat G (accCount G c_min iS₂) (inaccCount G c_min iS₂) ℋ.card y) (degIn G (Bset G c_min iS₂) y))
          (fun _ _ => lamFn_nonneg true (hb_min.symm ▸ hb2) _) hx_in
        rw [ha_min, hb_min] at hle ⊢; dsimp only [k_of] at hlam_pos; rw [hb_min] at hlam_pos; linarith
      have hv_X2 : 2 ≤ (N_in G (colorClass c_min X) v).card :=
        root_doubles_in_X hmin hP_min.1 (Or.inr ⟨ha_min.symm ▸ ha2, hX_term_min⟩)
          (hb_min.symm ▸ hb2) hclean_min hno_lg_min true hvB hrl_pos
      have hreq := request_count_ge_kVal hmin.hadm.1 (hacc_min.symm ▸ hX_acc) hℋ_sub hvB hv_X2 (mem_N_in.mp hvN).1.symm
      rw [ha_min, hb_min] at hreq
      have hkx_int : (k_of x : ℤ) = kValInt G a b ℋ.card x :=
        kValNat_eq_of_nonneg (by have := kValNat_ge_two_iff.mp hkx; omega)
      have hrho_le_k : ρ x ≤ k_of x := by dsimp only [ρ]; split_ifs <;> omega
      let SoloH := ℋ.filter (fun H => (N_in G (colorClass c_min H) v).card = 1)
      change kValInt G a b ℋ.card x - 1 + (degIn G (Bset G c_min iS₂) v : ℤ) ≤ (SoloH.card : ℤ) at hreq
      have hfilt_card : ∀ (inst : DecidablePred (fun H => ReqOk v H)),
          (@Finset.filter _ (fun H => ReqOk v H) inst ℋ).card = (SoloH.filter (fun H => PathOk H v)).card := fun inst => by
        congr 1; ext H; simp only [SoloH, Finset.mem_filter, ReqOk]
        exact ⟨fun ⟨h1, _, _, _, _, h5, h6⟩ => ⟨⟨h1, h5⟩, h6⟩, fun ⟨⟨h1, h5⟩, h6⟩ => ⟨h1, hvB, h1, hv_X2, hpos_v, h5, h6⟩⟩
      rw [hfilt_card]
      by_cases hall_ok : ∀ H ∈ SoloH, PathOk H v
      · have heq : SoloH.filter (fun H => PathOk H v) = SoloH := Finset.filter_true_of_mem hall_ok
        rw [heq]; constructor
        · intro hiso; rw [hiso] at hreq; omega
        · intro hge1; omega
      · push Not at hall_ok
        rcases hall_ok with ⟨H_nt, hH_solo, hfail_H⟩
        have hH_mem : H_nt ∈ ℋ := (Finset.mem_filter.mp hH_solo).1
        have hH_nt : ¬ IsTerminal G c_min iS₂ H_nt := fun h => hfail_H (Or.inl h)
        have hH_PJ : H_nt ∈ ({P, J} : Finset (Fin r)) := by
          rcases Finset.mem_insert.mp hH_mem with rfl | h1; simp
          rcases Finset.mem_insert.mp h1 with rfl | h2; simp
          exact False.elim (hH_nt (h𝒢_term H_nt (Finset.mem_erase.mp h2).2))
        -- Every OTHER `H ∈ SoloH.erase H_nt` IS terminal (hence `PathOk H v`)!
        have hother_ok : SoloH.erase H_nt ⊆ SoloH.filter (fun H => PathOk H v) := by
          intro H hH
          have hH_ne := (Finset.mem_erase.mp hH).1
          have hH_s := (Finset.mem_erase.mp hH).2
          have hH_m := (Finset.mem_filter.mp hH_s).1
          refine Finset.mem_filter.mpr ⟨hH_s, Or.inl ?_⟩
          rcases Finset.mem_insert.mp hH_m with rfl | h1
          · exact hPJ_term.resolve_right (fun hJ => by
              rcases Finset.mem_insert.mp hH_PJ with rfl | h2
              · exact hH_ne rfl
              · exact hH_nt ((Finset.mem_singleton.mp h2).symm ▸ hJ))
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact hPJ_term.resolve_left (fun hP => by
                rcases Finset.mem_insert.mp hH_PJ with rfl | h2
                · exact hH_nt hP
                · exact hH_ne (Finset.mem_singleton.mp h2).symm)
            · exact h𝒢_term H (Finset.mem_erase.mp h2).2
        have hcard_ge : SoloH.card - 1 ≤ (SoloH.filter (fun H => PathOk H v)).card := by
          have := Finset.card_erase_add_one hH_solo
          have := Finset.card_le_card hother_ok; omega
        -- Apply `failed_path_test` at `H_nt`!
        rcases hnt_props H_nt hH_PJ hH_nt with ⟨honly_ex, _, _⟩
        have h𝒢_sub_H : 𝒢 ⊆ (accClasses G c_min iS₂).erase H_nt := fun U hU =>
          Finset.mem_erase.mpr ⟨fun h => by
            rcases Finset.mem_insert.mp hH_PJ with rfl | h2; exact hP_not𝒢 (h ▸ hU); exact hJ_not𝒢 ((Finset.mem_singleton.mp h2) ▸ h ▸ hU),
            hacc_min.symm ▸ h𝒢_acc hU⟩
        have hfail_pt : ¬ ∀ U ∈ 𝒢, ∃ U_last ∈ 𝒢, ReachesIn G c_min 𝒢 U U_last ∧
            ∃ w_last ∈ DirectWitnesses G c_min U_last H_nt, ¬ G.Adj w_last v := fun h => hfail_H (Or.inr h)
        rcases failed_path_test hmin hP_min.1 (hb_min.symm ▸ hb2) hclean_min
            (Finset.mem_erase.mp (hℋ_sub hH_mem)).2 h𝒢_sub_H hX_mem
            (fun h => (Finset.mem_erase.mp (setup.h𝒢_sub h)).1 rfl)
            h𝒢_term (by rw [hacc_min]; exact hOut_r)
            (by rw [hacc_min]; exact honly_ex) hvB hv_X2 hfail_pt (h𝒦_term_min H_nt hH_PJ hH_nt) with
          ⟨h𝒦_ne, h𝒦_sub_𝒢, hX_in_𝒦, ht0, _, h𝒦_props⟩
        -- Since `t = 0`, the second branch `1 ≤ t` is vacuous!
        refine ⟨fun _ => ?_, fun h1 => by omega⟩
        rcases h𝒦_props X hX_in_𝒦 with ⟨hcard_w2, hNX_eq, hX_deg⟩
        have hx_wit : x ∈ DirectWitnesses G c_min X H_nt :=
          hNX_eq ▸ mem_N_in.mpr ⟨(mem_N_in.mp hvN).1.symm, red.hF_X hxF⟩
        have hdx_eq := hX_deg x hx_wit
        rw [ha_min, hb_min] at hdx_eq
        have hj_le_d : (𝒢.filter (fun U => ¬ ∃ U_last ∈ 𝒢, ReachesIn G c_min 𝒢 U U_last ∧
            ∃ w_last ∈ DirectWitnesses G c_min U_last H_nt, ¬ G.Adj w_last v)).card ≤ d := by
          rw [← setup.h𝒢_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
        set j := (𝒢.filter (fun U => ¬ ∃ U_last ∈ 𝒢, ReachesIn G c_min 𝒢 U U_last ∧
            ∃ w_last ∈ DirectWitnesses G c_min U_last H_nt, ¬ G.Adj w_last v)).card
        have hj_le_a : j ≤ a := by dsimp only [a, c₂, iS₂]; omega
        have hkx_eq : k_of x = d + 3 - j := by
          have h1 : kValInt G a b ℋ.card x = (d : ℤ) + 3 - (j : ℤ) := by
            unfold kValInt; rw [hℋ_card, hdx_eq]
            have hsub : ((2 * b + a - j : ℕ) : ℤ) = 2 * (b : ℤ) + (a : ℤ) - (j : ℤ) := by
              rw [Nat.cast_sub (by omega : j ≤ 2 * b + a)]; push_cast; ring
            rw [hsub]; push_cast; ring
          omega
        by_cases hj_lt : j < d
        · -- `k_of x ≥ 4`, so `2 * (k_of x - 2) ≥ k_of x ≥ ρ x`!
          rw [ht0] at hreq; omega
        · -- `j = d`, so `k_of x = 3`, `x ∈ DefSet`, and `ρ x = 2 ≤ 2 * (3 - 2)`!
          have hj_eq : j = d := by omega
          have hkx3 : k_of x = 3 := by omega
          -- `x` meets all `f_cnt` classes in `Out.erase H_nt` (since `H_nt` is the only outside exit of `𝒢`!),
          -- so `degIn G B x ≤ G.degree x - f_cnt = (2b + f_cnt + 1) - f_cnt = 2b + 1`!
          have hdegB_le : degIn G (Bset G c_min iS₂) x ≤ 2 * b + 1 := by
            have hdisj_O : Set.PairwiseDisjoint ((Out.erase H_nt) : Set (Fin r)) (fun Y => N_in G (colorClass c_min Y) x) := by
              intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
            have hdisj_OB : Disjoint ((Out.erase H_nt).biUnion (fun Y => N_in G (colorClass c_min Y) x))
                (N_in G (Bset G c_min iS₂) x) := by
              rw [Finset.disjoint_left]; intro q h1 h2
              rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
                ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ (hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hY).2).1))
            have hsubN : (Out.erase H_nt).biUnion (fun Y => N_in G (colorClass c_min Y) x) ∪
                N_in G (Bset G c_min iS₂) x ⊆ G.neighborFinset x := by
              intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
              · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp hqY).1
              · exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp h2).1
            have hcle := Finset.card_le_card hsubN
            rw [Finset.card_union_of_disjoint hdisj_OB, Finset.card_biUnion hdisj_O,
              SimpleGraph.card_neighborFinset_eq_degree] at hcle
            have hH_out : H_nt ∈ Out := by
              rcases Finset.mem_insert.mp hH_PJ with rfl | h2; exact setup.hP_out; rw [Finset.mem_singleton.mp h2]; exact setup.hJ_out
            have hcard_Oer : (Out.erase H_nt).card = f_cnt := by
              have := Finset.card_erase_add_one hH_out; omega
            have hO_lb : f_cnt ≤ ∑ Y ∈ Out.erase H_nt, (N_in G (colorClass c_min Y) x).card := by
              calc f_cnt = ∑ _Y ∈ Out.erase H_nt, 1 := by simp [hcard_Oer]
                _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
                    by_contra h0; push Not at h0
                    have hXY : X ≠ Y := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hY).2).2 (h ▸ hX_mem)
                    exact honly_ex X hX_mem Y hY ⟨x, hXY, (Finset.mem_filter.mp (red.hF_X hxF)).2,
                      fun q hq hadj => by have := Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hadj, hq⟩⟩; omega⟩)
            unfold degIn; omega
          have hex_nt : ∃ H' ∈ ({P, J} : Finset (Fin r)), ¬ IsTerminal G c_min iS₂ H' ∧ (DirectWitnesses G c_min X H').card ≤ 2 :=
            ⟨H_nt, hH_PJ, hH_nt, by omega⟩
          have hchoose_eq : hex_nt.choose = H_nt := by
            by_contra hne
            have h1 := hex_nt.choose_spec.1; have h2 := hex_nt.choose_spec.2.1
            rcases Finset.mem_insert.mp hH_PJ with rfl | hH2
            · rcases Finset.mem_insert.mp h1 with hP | hJ
              · exact hne hP
              · exact h2 ((Finset.mem_singleton.mp hJ).symm ▸ hPJ_term.resolve_left hH_nt)
            · have hHJ := Finset.mem_singleton.mp hH2; subst hHJ
              rcases Finset.mem_insert.mp h1 with hP | hJ
              · exact h2 (hP.symm ▸ hPJ_term.resolve_right hH_nt)
              · exact hne (Finset.mem_singleton.mp hJ)
          have hx_def : x ∈ DefSet := by
            dsimp only [DefSet]; simp only [hex_nt, ↓reduceDIte, hchoose_eq]
            exact Finset.mem_filter.mpr ⟨hx_wit, hkx3, hdegB_le⟩
          have hrho2 : ρ x = 2 := by dsimp only [ρ]; simp only [hx_def, ↓reduceIte]
          rw [ht0] at hreq; omega
    · -- `hhelper_bd` (eq. (4) with 1 unit to spare!):
      intro x hxF hkx _
      have hxX : x ∈ colorClass c_min X := red.hF_X hxF
      have hdisj_ℋ : Set.PairwiseDisjoint (ℋ : Set (Fin r)) (fun H => N_in G (H_circ H) x) := by
        intro H₁ _ H₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro q h1 h2
        have hsub : ∀ H, H_circ H ⊆ colorClass c_min H := fun H => by
          dsimp only [H_circ]; split_ifs with hHJ
          · subst hHJ; exact Finset.sdiff_subset
          · exact Finset.Subset.refl _
        exact hne ((Finset.mem_filter.mp (hsub H₁ (mem_N_in.mp h1).2)).2.symm.trans
          (Finset.mem_filter.mp (hsub H₂ (mem_N_in.mp h2).2)).2)
      have hdisj_Fix_ℋ : Disjoint (N_in G FixSet x) (ℋ.biUnion (fun H => N_in G (H_circ H) x)) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        rcases Finset.mem_biUnion.mp h2 with ⟨H, hH, hqH⟩
        rcases Finset.mem_union.mp (mem_N_in.mp h1).2 with hqE | hqF
        · have hqw : q = setup.w_J := Finset.mem_singleton.mp (setup.hExcl_sub hqE)
          have hqJ : c_min q = J := hqw ▸ (Finset.mem_filter.mp hP_min.2.2.2.2.1).2
          by_cases hHJ : H = J
          · subst hHJ; have hmem := (mem_N_in.mp hqH).2; simp only [H_circ, ↓reduceIte] at hmem
            exact (Finset.mem_sdiff.mp hmem).2 hqE
          · have hmem := (mem_N_in.mp hqH).2; simp only [H_circ, hHJ, ↓reduceIte] at hmem
            exact hHJ ((Finset.mem_filter.mp hmem).2.symm.trans hqJ)
        · rcases Finset.mem_biUnion.mp hqF with ⟨Z, hZ, hqZ⟩
          have hqZ_min : c_min q = Z := (Finset.mem_filter.mp (show q ∈ colorClass c_min Z by rw [hP_min.2.2.1 Z hZ]; exact hqZ)).2
          have hsub : H_circ H ⊆ colorClass c_min H := by
            dsimp only [H_circ]; split_ifs with hHJ
            · subst hHJ; exact Finset.sdiff_subset
            · exact Finset.Subset.refl _
          have hqH_min : c_min q = H := (Finset.mem_filter.mp (hsub (mem_N_in.mp hqH).2)).2
          have hZH : Z = H := hqZ_min.symm.trans hqH_min
          subst hZH
          rcases Finset.mem_insert.mp hH with rfl | h1'
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).1 rfl
          · rcases Finset.mem_insert.mp h1' with rfl | h2'
            · exact (Finset.mem_erase.mp hZ).1 rfl
            · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).2 (Finset.mem_erase.mp h2').2
      have hdisj_All_B : Disjoint (N_in G FixSet x ∪ ℋ.biUnion (fun H => N_in G (H_circ H) x))
          (N_in G (Bset G c_min iS₂) x) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have hqAcc : c_min q ∈ accClasses G c_min iS₂ := by
          rcases Finset.mem_union.mp h1 with hF | hℋ'
          · rcases Finset.mem_union.mp (mem_N_in.mp hF).2 with hE | hFix'
            · have hqw := Finset.mem_singleton.mp (setup.hExcl_sub hE)
              exact hqw ▸ (Finset.mem_filter.mp hP_min.2.2.2.2.1).2.symm ▸ (hacc_min.symm ▸ hJ_acc)
            · rcases Finset.mem_biUnion.mp hFix' with ⟨Z, hZ, hqZ⟩
              exact (Finset.mem_filter.mp ((hP_min.2.2.1 Z hZ).symm ▸ hqZ)).2.symm ▸
                (hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).1)
          · rcases Finset.mem_biUnion.mp hℋ' with ⟨H, hH, hqH⟩
            have hsub : H_circ H ⊆ colorClass c_min H := by
              dsimp only [H_circ]; split_ifs with hHJ
              · subst hHJ; exact Finset.sdiff_subset
              · exact Finset.Subset.refl _
            exact (Finset.mem_filter.mp (hsub (mem_N_in.mp hqH).2)).2.symm ▸ (Finset.mem_erase.mp (hℋ_sub hH)).2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2 hqAcc
      have hsubN : (N_in G FixSet x ∪ ℋ.biUnion (fun H => N_in G (H_circ H) x)) ∪
          N_in G (Bset G c_min iS₂) x ⊆ G.neighborFinset x := by
        intro q hq; rcases Finset.mem_union.mp hq with h1 | hB
        · rcases Finset.mem_union.mp h1 with hF | hℋ'
          · exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp hF).1
          · rcases Finset.mem_biUnion.mp hℋ' with ⟨_, _, hqH⟩; exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp hqH).1
        · exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp hB).1
      have hcle := Finset.card_le_card hsubN
      rw [Finset.card_union_of_disjoint hdisj_All_B, Finset.card_union_of_disjoint hdisj_Fix_ℋ,
        Finset.card_biUnion hdisj_ℋ, SimpleGraph.card_neighborFinset_eq_degree] at hcle
      have hFix_lb := hP_min.2.2.2.2.2 X hX_mem x hxX
      have hkx_int : (k_of x : ℤ) = kValInt G a b ℋ.card x :=
        kValNat_eq_of_nonneg (by have := kValNat_ge_two_iff.mp hkx; omega)
      have hnat : ((∑ H ∈ ℋ, (N_in G (H_circ H) x).card : ℕ) : ℤ) ≤
          2 * (b : ℤ) + (k_of x : ℤ) - (degIn G (Bset G c_min iS₂) x : ℤ) := by
        unfold kValInt at hkx_int; rw [hℋ_card] at hkx_int; dsimp only [f_cnt, a] at hFix_lb hkx_int hf2; unfold degIn at hFix_lb ⊢; omega
      have hq : (((∑ H ∈ ℋ, (N_in G (H_circ H) x).card : ℕ) : ℤ) : ℚ) ≤
          ((2 * (b : ℤ) + (k_of x : ℤ) - (degIn G (Bset G c_min iS₂) x : ℤ) : ℤ) : ℚ) := by exact_mod_cast hnat
      rw [hb_min]
      simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hq
  -- Step 2: Check `DefSet.card ≤ 2`!
  have hDef_card : DefSet.card ≤ 2 := by
    dsimp only [DefSet]; split_ifs with hnt
    · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hnt.choose_spec.2.2
    · simp
  -- Step 3: Apply `surplus_deficient_contradiction`!
  have hsurp := red.hsurplus_int; rw [hb_min] at hsurp
  refine surplus_deficient_contradiction true red.F k_of (fun x => degIn G (Bset G c_min iS₂) x) ρ hsurp hcost ?_ ?_
  · -- Inactive sites (`k_of x ≤ 1`) satisfy `degIn G B x ≤ 2 * b`!
    intro x hxF hkx
    have hkx_int : kValInt G a b ℋ.card x ≤ 1 := by
      by_contra h2; push Not at h2; have := kValNat_ge_two_iff.mpr h2; change 2 ≤ k_of x at this; omega
    have hdx_le : G.degree x ≤ 2 * b + f_cnt - 1 := by unfold kValInt at hkx_int; omega
    have hdisj_FB : Disjoint (N_in G FixSet x) (N_in G (Bset G c_min iS₂) x) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have hqAcc : c_min q ∈ accClasses G c_min iS₂ := by
        rcases Finset.mem_union.mp (mem_N_in.mp h1).2 with hE | hFix'
        · exact (Finset.mem_singleton.mp (setup.hExcl_sub hE)) ▸ (Finset.mem_filter.mp hP_min.2.2.2.2.1).2.symm ▸ (hacc_min.symm ▸ hJ_acc)
        · rcases Finset.mem_biUnion.mp hFix' with ⟨Z, hZ, hqZ⟩
          exact (Finset.mem_filter.mp ((hP_min.2.2.1 Z hZ).symm ▸ hqZ)).2.symm ▸
            (hacc_min.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2).1)
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2 hqAcc
    have hsubN : N_in G FixSet x ∪ N_in G (Bset G c_min iS₂) x ⊆ G.neighborFinset x := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
      · exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp h1).1
      · exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp h2).1
    have hcle := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_FB, SimpleGraph.card_neighborFinset_eq_degree] at hcle
    have hFix_lb := hP_min.2.2.2.2.2 X hX_mem x (red.hF_X hxF)
    unfold degIn at hFix_lb ⊢; omega
  · -- Total active slack `< 2` (≤ 8/9 for `b ≥ 3`, ≤ 2/5 for `b = 2`)!
    let Fact := red.F.filter (fun x => 2 ≤ k_of x)
    have hterm_le : ∀ x ∈ Fact,
        (((degIn G (Bset G c_min iS₂) x : ℚ) - 2 * (b : ℚ)) - P_val true b (k_of x) (ρ x) (degIn G (Bset G c_min iS₂) x)) ≤
        if x ∈ DefSet then (4 / 9 : ℚ) else 0 := by
      intro x hx
      have hkx := (Finset.mem_filter.mp hx).2
      by_cases hxD : x ∈ DefSet
      · simp only [hxD, ↓reduceIte]
        have hrho2 : ρ x = 2 := by dsimp only [ρ]; simp only [hxD, ↓reduceIte]
        have hxD_props : k_of x = 3 ∧ degIn G (Bset G c_min iS₂) x ≤ 2 * b + 1 := by
          dsimp only [DefSet] at hxD; split_ifs at hxD
          · exact (Finset.mem_filter.mp hxD).2
          · exact False.elim (Finset.notMem_empty x hxD)
        rw [hrho2, hxD_props.1]
        by_cases hb_eq : b = 2
        · rw [hb_eq]; have h1 := P_val_mod_deficient (degIn G (Bset G c_min iS₂) x) (by omega); push_cast; linarith
        · have hb3 : 3 ≤ b := by omega
          have hP_eq : P_val true b 3 2 (degIn G (Bset G c_min iS₂) x) =
              P_val false b 3 2 (degIn G (Bset G c_min iS₂) x) := by
            have hb_f : (b == 2) = false := beq_false_of_ne hb_eq
            unfold P_val lamFn muFn costFn
            simp only [hb_f, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hP_eq]; linarith [P_val_std_k3_deficient hb3 hxD_props.2]
      · simp only [hxD, ↓reduceIte]
        have hrho_k : ρ x = k_of x := by dsimp only [ρ]; simp only [hxD, ↓reduceIte]
        rw [hrho_k]
        by_cases hmod : b = 2 ∧ k_of x = 3
        · rcases hmod with ⟨hb_eq, hk3⟩; rw [hb_eq, hk3]; have h1 := P_val_mod_ge (degIn G (Bset G c_min iS₂) x); push_cast; linarith
        · have hP_eq : P_val true b (k_of x) (k_of x) (degIn G (Bset G c_min iS₂) x) =
              P_val false b (k_of x) (k_of x) (degIn G (Bset G c_min iS₂) x) := by
            have hfalse : (true && (b == 2) && (k_of x == 3)) = false := by
              by_cases hb2' : b = 2
              · have hk3' : k_of x ≠ 3 := fun h => hmod ⟨hb2', h⟩
                rw [beq_false_of_ne hk3']; simp
              · rw [beq_false_of_ne hb2']; simp
            unfold P_val lamFn muFn costFn
            simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hP_eq]; linarith [P_val_std_ge hb2 hkx (d := degIn G (Bset G c_min iS₂) x)]
    calc ∑ x ∈ Fact, (((degIn G (Bset G c_min iS₂) x : ℚ) - 2 * (b : ℚ)) - P_val true b (k_of x) (ρ x) (degIn G (Bset G c_min iS₂) x))
        ≤ ∑ x ∈ Fact, if x ∈ DefSet then (4 / 9 : ℚ) else 0 := Finset.sum_le_sum hterm_le
      _ = ((Fact.filter (· ∈ DefSet)).card : ℚ) * (4 / 9 : ℚ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℚ) * (4 / 9 : ℚ) := by
          have hle : (Fact.filter (· ∈ DefSet)).card ≤ 2 :=
            (Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)).trans hDef_card
          have hq : ((Fact.filter (· ∈ DefSet)).card : ℚ) ≤ 2 := by exact_mod_cast hle
          linarith
      _ < 2 := by norm_num

/-- **Proposition 11.2 (`bottom`, eq. (15))**:
Every bottom parent in every maximum-access near coloring of `G` has at least `a - 2` children! -/
theorem bottom_parent_children_ge (hmin : IsMinCounterexample r s G)
    {c₀ : V → Fin r} {iS₀ iL₀ P₀ : Fin r}
    (hmax₀ : HasMaxAccess G r s c₀ iS₀ iL₀)
    (hbp₀ : IsBottomParent G c₀ iS₀ P₀) :
    accCount G c₀ iS₀ - 2 ≤ (domChildren G c₀ iS₀ P₀).card := by
  by_contra hlt; push Not at hlt
  -- Minimize `(domChildren G c iS P).card` over all `(c, iS, iL, P)` with `HasMaxAccess ∧ IsBottomParent`!
  let AllBP : Finset ((V → Fin r) × Fin r × Fin r × Fin r) :=
    Finset.univ.filter (fun t => HasMaxAccess G r s t.1 t.2.1 t.2.2.1 ∧ IsBottomParent G t.1 t.2.1 t.2.2.2)
  have h0_mem : (c₀, iS₀, iL₀, P₀) ∈ AllBP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax₀, hbp₀⟩
  obtain ⟨⟨c₁, iS₁, iL₁, P₁⟩, h1_mem, h1_min⟩ :=
    Finset.exists_min_image AllBP (fun t => (domChildren G t.1 t.2.1 t.2.2.2).card) ⟨_, h0_mem⟩
  have hmax₁ := (Finset.mem_filter.mp h1_mem).2.1
  have hbp₁ := (Finset.mem_filter.mp h1_mem).2.2
  have ha_eq : accCount G c₁ iS₁ = accCount G c₀ iS₀ :=
    le_antisymm (hmax₀.2 c₁ iS₁ iL₁ hmax₁.1) (hmax₁.2 c₀ iS₀ iL₀ hmax₀.1)
  have hle_0 : (domChildren G c₁ iS₁ P₁).card ≤ (domChildren G c₀ iS₀ P₀).card :=
    h1_min (c₀, iS₀, iL₀, P₀) h0_mem
  have hf2 : 2 ≤ accCount G c₁ iS₁ - (domChildren G c₁ iS₁ P₁).card - 1 := by omega
  obtain ⟨setup⟩ := build_twoExitSetup hmin hmax₁ hbp₁ hf2
  have ha_eq2 : accCount G setup.c₂ setup.iS₂ = accCount G c₁ iS₁ :=
    le_antisymm (hmax₁.2 setup.c₂ setup.iS₂ setup.iL₂ setup.hmax.1) (setup.hmax.2 c₁ iS₁ iL₁ hmax₁.1)
  exact twoExitSetup_false hmin setup
    (fun c iS iL P hmax hbp => h1_min (c, iS, iL, P) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax, hbp⟩))
    (by rw [ha_eq2]; exact hf2)

/-- **Immediate Consequence of Proposition 11.2 (`bottom`) for Open Colorings**:
In ANY open maximum-access coloring (`min 2 (a - 1)` full accessible classes point directly to `iS`),
EVERY full accessible class is TERMINAL (`IsTerminal G c iS X`)! -/
theorem isTerminal_of_open_coloring (hmin : IsMinCounterexample r s G)
    {c : V → Fin r} {iS iL : Fin r}
    (hmax : HasMaxAccess G r s c iS iL)
    (hopen : min 2 (accCount G c iS - 1) ≤
      (((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS)).card)
    {X : Fin r} (hX : X ∈ (accClasses G c iS).erase iS) :
    IsTerminal G c iS X := by
  have hXacc := (Finset.mem_erase.mp hX).2
  have hXS := (Finset.mem_erase.mp hX).1
  rw [isTerminal_iff_domDescendants_empty hXacc hXS]
  by_contra hne
  obtain ⟨P, _, hbp, hch_sub⟩ := exists_bottomParent_in_subtree hXacc (Finset.nonempty_iff_ne_empty.mpr hne)
  have hge := bottom_parent_children_ge hmin hmax hbp
  have hdesc_ge : accCount G c iS - 2 ≤ (domDescendants G c iS X).card := hge.trans (Finset.card_le_card hch_sub)
  -- Every class `U ∈ (accClasses.erase iS).filter (MoveArc U iS)` with `U ≠ X` reaches `iS` in 1 step avoiding `X`,
  -- so `U ∉ domDescendants X`! And `X ∉ domDescendants X`, `iS ∉ domDescendants X`!
  have ha2 : 2 ≤ accCount G c iS := accCount_ge_two hmin hmax
  by_cases ha3 : 3 ≤ accCount G c iS
  · have h2 : 2 ≤ (((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS)).card := by omega
    obtain ⟨U₀, hU₀_er⟩ := Finset.card_pos.mp (show 0 < ((((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS)).erase X).card by
      have := Finset.card_erase_le (s := ((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS)) (a := X)
      by_cases hXin : X ∈ ((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS)
      · have := Finset.card_erase_add_one hXin; omega
      · rw [Finset.erase_eq_of_notMem hXin]; omega)
    have hU₀_neX : U₀ ≠ X := (Finset.mem_erase.mp hU₀_er).1
    have hU₀_f := (Finset.mem_erase.mp hU₀_er).2
    have hU₀_acc := (Finset.mem_erase.mp (Finset.mem_filter.mp hU₀_f).1).2
    have hU₀_neS := (Finset.mem_erase.mp (Finset.mem_filter.mp hU₀_f).1).1
    have hU₀_arc := (Finset.mem_filter.mp hU₀_f).2
    have hsub : domDescendants G c iS X ⊆ (((accClasses G c iS).erase iS).erase X).erase U₀ := by
      intro Z hZ
      have hdom := (Finset.mem_filter.mp hZ).2
      refine Finset.mem_erase.mpr ⟨fun hEq => ?_, Finset.mem_erase.mpr ⟨hdom.2.2.1.symm,
        Finset.mem_erase.mpr ⟨fun hZS => not_strictlyDominates_root (hZS ▸ hdom), hdom.2.1⟩⟩⟩
      subst hEq
      exact hdom.2.2.2 (reachesIn_step (Finset.mem_erase.mpr ⟨hU₀_neX, hU₀_acc⟩)
        (Finset.mem_erase.mpr ⟨hXS.symm, mem_accClasses_self G c iS⟩) hU₀_arc)
    have hle := Finset.card_le_card hsub
    have h1 := Finset.card_erase_add_one (mem_accClasses_self G c iS)
    have h2' := Finset.card_erase_add_one hX
    have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hU₀_neX, (Finset.mem_filter.mp hU₀_f).1⟩)
    change (accClasses G c iS).card - 2 ≤ (domDescendants G c iS X).card at hdesc_ge
    omega
  · -- `a = 2`: `accClasses = {iS, X}`, so `domDescendants X ⊆ ∅`!
    have hsub : domDescendants G c iS X ⊆ ((accClasses G c iS).erase iS).erase X := fun Z hZ =>
      let hdom := (Finset.mem_filter.mp hZ).2
      Finset.mem_erase.mpr ⟨hdom.2.2.1.symm, Finset.mem_erase.mpr ⟨fun hZS => not_strictlyDominates_root (hZS ▸ hdom), hdom.2.1⟩⟩
    have h1 := Finset.card_erase_add_one (mem_accClasses_self G c iS)
    have h2' := Finset.card_erase_add_one hX
    have hle := Finset.card_le_card hsub
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have ha2_eq : (accClasses G c iS).card = 2 := by change accCount G c iS = 2; omega
    omega

end BottomGroup

end KKOre
