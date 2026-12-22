module

public import KKOre.DirectMoves
public import KKOre.Reserve
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Section 12: Using the Short Class (`open_witnesses`, `sole_donor_witnesses`, `lemma_three`, `lemma_shift`, `exists_paired_config`)

Formalizes Section 12 of `main.tex` (lines 2134–2331), including the proof by avoidance of Lemma 12.2 (`P_shift`) when `a ≥ 4` and `Avail(v) = {X}`:
1. `open_witnesses` (`KKOre.Reserve.OpenRule`), `sole_donor_witnesses` (`KKOre.Reserve.SoleRule`),
   and `exists_open_coloring`.
2. **Lemma 12.1 (`lemma_three`)**: At `a = 3`, no open coloring has a degree-`2b + 2` direct
   witness to `iS`.
3. **Lemma 12.2 (`paired_of_one_free_witness`, `lemma_shift_all_hit`, `lemma_shift_one_avail`)**:
   Constructs a `KKOre.Reserve.IsPairedConfig` from either an all-witnesses-hit root (`a ≥ 2`)
   or a root hitting all direct witnesses outside `X` (`a ≥ 4`).
4. **Proposition 12.3 (`exists_paired_config`)**: Every minimal counterexample admits a
   paired configuration `KKOre.Reserve.IsPairedConfig`.
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate
open KKOre.Poly

namespace KKOre

/-! ## Part 1: Shift Operations, Clean `B - v` Balancing, Open/Sole Rules, and Open Existence -/

section OpenAndSole
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ}

private lemma degIn_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) :
    degIn G U v ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma shiftOne_colorClass_eq {c : V → Fin r} {iS U : Fin r} {w : V}
    (hwU : w ∈ colorClass c U) (hUS : U ≠ iS) :
    colorClass (shiftOne c iS w) U = (colorClass c U).erase w ∧
    colorClass (shiftOne c iS w) iS = insert w (colorClass c iS) ∧
    ∀ Z : Fin r, Z ≠ U → Z ≠ iS → colorClass (shiftOne c iS w) Z = colorClass c Z := by
  have hcw : c w = U := (Finset.mem_filter.mp hwU).2
  exact ⟨shiftOne_colorClass_source c hUS, shiftOne_colorClass_target c,
    fun _ hZU hZS => shiftOne_colorClass_other c hcw hZU hZS⟩

lemma shiftOne_nearColoring {c : V → Fin r} {iS iL U : Fin r} {w : V}
    (hnear : IsNearColoring G r s c iS iL) (hUL : U ≠ iL) (hUS : U ≠ iS)
    (hw : w ∈ DirectWitnesses G c U iS) :
    IsNearColoring G r s (shiftOne c iS w) U iL := by
  have hwit : IsWitness G c U iS w :=
    ⟨hUS, (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2, (Finset.mem_filter.mp hw).2⟩
  exact SingleClass.slide hnear hUL (SingleClass.memC.mpr hwit.2.1) hwit.2.2

lemma shiftOne_moveArc_back {c : V → Fin r} {iS U : Fin r} {w : V}
    (hprop : IsProper G c) (hwU : w ∈ colorClass c U) (hUS : U ≠ iS) :
    MoveArc G (shiftOne c iS w) iS U := by
  rcases shiftOne_colorClass_eq hwU hUS with ⟨hU_eq, _, _⟩
  refine ⟨w, hUS.symm, by simp [shiftOne], fun q hq hadj => ?_⟩
  rw [hU_eq] at hq
  exact hprop w q hadj ((Finset.mem_filter.mp hwU).2.trans (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2.symm)

lemma shiftOne_maxAccess {c : V → Fin r} {iS iL U : Fin r} {w : V}
    (hfail : ¬ EquitablyColorableFin G r)
    (hmax : HasMaxAccess G r s c iS iL)
    (hU : U ∈ (accClasses G c iS).erase iS)
    (hw : w ∈ DirectWitnesses G c U iS)
    (hreach : ∀ Z ∈ accClasses G c iS, ReachesIn G (shiftOne c iS w) (accClasses G c iS) Z U) :
    HasMaxAccess G r s (shiftOne c iS w) U iL ∧
    accClasses G (shiftOne c iS w) U = accClasses G c iS ∧
    Bset G (shiftOne c iS w) U = Bset G c iS ∧
    inaccCount G (shiftOne c iS w) U = inaccCount G c iS := by
  have hUS : U ≠ iS := (Finset.mem_erase.mp hU).1
  have hUacc : U ∈ accClasses G c iS := (Finset.mem_erase.mp hU).2
  have hUL : U ≠ iL := fun h =>
    (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hmax.1 hfail)).2 (h ▸ hUacc)
  have hnear' := shiftOne_nearColoring hmax.1 hUL hUS hw
  have hsub : accClasses G c iS ⊆ accClasses G (shiftOne c iS w) U := fun Z hZ =>
    (mem_accClasses_iff G (shiftOne c iS w) U Z).mpr (reachesIn_mono (Finset.subset_univ _) (hreach Z hZ))
  have hacc_eq : accClasses G (shiftOne c iS w) U = accClasses G c iS :=
    (Finset.eq_of_subset_of_card_le hsub (hmax.2 _ U iL hnear')).symm
  have hmax' : HasMaxAccess G r s (shiftOne c iS w) U iL :=
    ⟨hnear', fun c'' iS'' iL'' hn'' => by
      have h1 := hmax.2 c'' iS'' iL'' hn''
      unfold accCount at h1 ⊢; rwa [hacc_eq]⟩
  have hB_eq : Bset G (shiftOne c iS w) U = Bset G c iS := by
    ext z; simp only [Bset, inaccClasses, hacc_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hzw : z = w
    · subst w
      have hcw : c z = U := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      simp [shiftOne, mem_accClasses_self G c iS, hcw, hUacc]
    · simp [shiftOne, hzw]
  have hb_eq : inaccCount G (shiftOne c iS w) U = inaccCount G c iS := by
    unfold inaccCount inaccClasses; rw [hacc_eq]
  exact ⟨hmax', hacc_eq, hB_eq, hb_eq⟩

private lemma incoming_arc {c : V → Fin r} {iS U : Fin r}
    (hU : U ∈ (accClasses G c iS).erase iS) :
    ∃ P ∈ (accClasses G c iS).erase iS, MoveArc G c P iS := by
  have hr := reaches_iff_reachesIn_accClasses.mp
    ((mem_accClasses_iff G c iS U).mp (Finset.mem_erase.mp hU).2)
  have last : ∀ Z, Relation.ReflTransGen (MoveStepIn G c (accClasses G c iS)) U Z →
      U ≠ Z → ∃ P ∈ (accClasses G c iS).erase Z, MoveArc G c P Z := by
    intro Z path hne
    cases path with
    | refl => exact (hne rfl).elim
    | tail _ step =>
      rcases step with ⟨hp, _, w, hw⟩
      exact ⟨_, Finset.mem_erase.mpr ⟨hw.1, hp⟩, w, hw⟩
  exact last iS hr.2 (Finset.mem_erase.mp hU).1

/-- Helper: in any maximum-access coloring with `a ≥ 3`, if `P ∈ acc₀.erase iS` is the SOLE donor
to `iS` (`∀ U ∈ (acc₀.erase iS).erase P, ¬ MoveArc G c U iS`), then `MoveArc G c P iS` and
EVERY `U ∈ (acc₀.erase iS).erase P` is TERMINAL (`IsTerminal G c iS U`)! -/
lemma sole_donor_props (hmin : IsMinCounterexample r s G)
    {c : V → Fin r} {iS iL P : Fin r}
    (hmax : HasMaxAccess G r s c iS iL)
    (ha3 : 3 ≤ accCount G c iS)
    (hP : P ∈ (accClasses G c iS).erase iS)
    (hsole : ∀ U ∈ ((accClasses G c iS).erase iS).erase P, ¬ MoveArc G c U iS) :
    MoveArc G c P iS ∧
    ∀ U ∈ ((accClasses G c iS).erase iS).erase P, IsTerminal G c iS U := by
  have hPacc : P ∈ accClasses G c iS := (Finset.mem_erase.mp hP).2
  have hP_arc : MoveArc G c P iS := by
    obtain ⟨Q, hQ, arc⟩ := incoming_arc hP
    by_cases eq : Q = P
    · subst Q; exact arc
    exact (hsole Q (Finset.mem_erase.mpr ⟨eq, hQ⟩) arc).elim
  refine ⟨hP_arc, fun U hU => ?_⟩
  have hUP : U ≠ P := (Finset.mem_erase.mp hU).1
  have hUS : U ≠ iS := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).1
  have hUacc : U ∈ accClasses G c iS := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2
  rw [isTerminal_iff_domDescendants_empty hUacc hUS]
  by_contra hne
  obtain ⟨Q, _, hbp, hch_sub⟩ := exists_bottomParent_in_subtree hUacc (Finset.nonempty_iff_ne_empty.mpr hne)
  have hge := bottom_parent_children_ge hmin hmax hbp
  have hdesc_ge : accCount G c iS - 2 ≤ (domDescendants G c iS U).card := hge.trans (Finset.card_le_card hch_sub)
  have hsub : domDescendants G c iS U ⊆ (((accClasses G c iS).erase iS).erase U).erase P := by
    intro Z hZ
    have hdom := (Finset.mem_filter.mp hZ).2
    refine Finset.mem_erase.mpr ⟨fun hEq => ?_, Finset.mem_erase.mpr ⟨hdom.2.2.1.symm,
      Finset.mem_erase.mpr ⟨fun hZS => not_strictlyDominates_root (hZS ▸ hdom), hdom.2.1⟩⟩⟩
    subst Z
    exact hdom.2.2.2 (reachesIn_step (Finset.mem_erase.mpr ⟨hUP.symm, hPacc⟩)
      (Finset.mem_erase.mpr ⟨hUS.symm, mem_accClasses_self G c iS⟩) hP_arc)
  have hle := Finset.card_le_card hsub
  have h1 := Finset.card_erase_add_one (mem_accClasses_self G c iS)
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hUS, hUacc⟩)
  have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hUP.symm, hP⟩)
  unfold accCount at ha3
  change (accClasses G c iS).card - 2 ≤ (domDescendants G c iS U).card at hdesc_ge
  omega

/-- **Open-coloring witness rule (`KKOre.Reserve.OpenRule`)**. -/
theorem open_witnesses (hmin : IsMinCounterexample r s G) :
    KKOre.Reserve.OpenRule G r s := by
  intro c iS iL X hopen hX
  let 𝒢 := (accClasses G c iS).erase iS
  have h𝒢_sub : 𝒢 ⊆ (accClasses G c iS).erase iS := Finset.Subset.refl _
  have hsdiff : accClasses G c iS \ 𝒢 = {iS} := by
    ext Z; simp only [𝒢, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hZ, hnot⟩; by_contra hne; exact hnot ⟨hne, hZ⟩
    · intro e; subst Z; exact ⟨mem_accClasses_self G c iS, fun h => h.1 rfl⟩
  have hS_out : iS ∈ accClasses G c iS \ 𝒢 := by rw [hsdiff]; exact Finset.mem_singleton_self _
  have hout_reach : ∀ Z ∈ accClasses G c iS \ 𝒢, ReachesIn G c (accClasses G c iS \ 𝒢) Z iS := by
    intro Z hZ; rw [hsdiff] at hZ; rw [Finset.mem_singleton.mp hZ]; exact reachesIn_refl hS_out
  have hout_contacts : ∀ U ∈ 𝒢, ∀ x ∈ colorClass c U, ∀ Z ∈ (accClasses G c iS \ 𝒢).erase iS,
      Meets G (colorClass c Z) x := by
    intro _ _ _ _ Z hZ; rw [hsdiff] at hZ; simp at hZ
  have h𝒢_term : ∀ c' iL', WitnessFamily G s c iS 𝒢 iS none c' iL' → ∀ U ∈ 𝒢, IsTerminal G c' iS U := by
    intro c' iL' hc' U hU
    have hacc' := hc'.2.1
    have hopen' : min 2 (accCount G c' iS - 1) ≤
        (((accClasses G c' iS).erase iS).filter (fun Z => MoveArc G c' Z iS)).card := by
      have ha_eq : accCount G c' iS = accCount G c iS := by unfold accCount; rw [hacc']
      rw [ha_eq]
      refine hopen.2.trans (Finset.card_le_card (fun Z hZ => ?_))
      rcases Finset.mem_filter.mp hZ with ⟨hZ𝒢, ⟨w, hne, hcw, hmiss⟩⟩
      refine Finset.mem_filter.mpr ⟨hacc'.symm ▸ hZ𝒢, ?_⟩
      have hw_dw : w ∈ DirectWitnesses G c Z iS :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩, hmiss⟩
      have hw_dw' : w ∈ DirectWitnesses G c' Z iS := (hc'.2.2.2.2.1 Z hZ𝒢).symm ▸ hw_dw
      exact ⟨w, hne, (Finset.mem_filter.mp (Finset.mem_filter.mp hw_dw').1).2, (Finset.mem_filter.mp hw_dw').2⟩
    exact isTerminal_of_open_coloring hmin hc'.1 hopen' (hacc'.symm ▸ hU)
  have hres := lemma_witness hmin hopen.1 h𝒢_sub hS_out hout_reach hout_contacts h𝒢_term hX
  have hg_card : 𝒢.card = accCount G c iS - 1 := by
    have := Finset.card_erase_add_one (mem_accClasses_self G c iS); unfold 𝒢 accCount; omega
  have ha2 := accCount_ge_two hmin hopen.1
  have hdeg_eq : 2 * inaccCount G c iS + accCount G c iS - 𝒢.card = 2 * inaccCount G c iS + 1 := by omega
  rw [hdeg_eq] at hres
  exact hres

/-- **Sole-donor witness rule (`KKOre.Reserve.SoleRule`)**. -/
theorem sole_donor_witnesses (hmin : IsMinCounterexample r s G) :
    KKOre.Reserve.SoleRule G r s := by
  intro c iS iL P hmax ha3 hP hsole U hU
  have hP_arc := (sole_donor_props hmin hmax ha3 hP hsole).1
  let 𝒢 := ((accClasses G c iS).erase iS).erase P
  have h𝒢_sub : 𝒢 ⊆ (accClasses G c iS).erase iS := Finset.erase_subset _ _
  have hPS : P ≠ iS := (Finset.mem_erase.mp hP).1
  have hPacc : P ∈ accClasses G c iS := (Finset.mem_erase.mp hP).2
  have hsdiff : accClasses G c iS \ 𝒢 = {iS, P} := by
    ext Z; simp only [𝒢, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hZ, hnot⟩
      by_cases h1 : Z = iS
      · exact Or.inl h1
      · by_cases h2 : Z = P
        · exact Or.inr h2
        · exact False.elim (hnot ⟨h2, h1, hZ⟩)
    · rintro (e | e)
      · subst Z; exact ⟨mem_accClasses_self G c iS, fun h => h.2.1 rfl⟩
      · subst Z; exact ⟨hPacc, fun h => h.1 rfl⟩
  have hP_out : P ∈ accClasses G c iS \ 𝒢 := by rw [hsdiff]; simp
  have hS_out : iS ∈ accClasses G c iS \ 𝒢 := by rw [hsdiff]; simp
  have hout_reach : ∀ Z ∈ accClasses G c iS \ 𝒢, ReachesIn G c (accClasses G c iS \ 𝒢) Z iS := by
    intro Z hZ; rw [hsdiff] at hZ
    rcases Finset.mem_insert.mp hZ with eq | h2
    · subst Z; exact reachesIn_refl hS_out
    · rw [Finset.mem_singleton.mp h2]; exact reachesIn_step hP_out hS_out hP_arc
  have hout_contacts : ∀ W ∈ 𝒢, ∀ x ∈ colorClass c W, ∀ Z ∈ (accClasses G c iS \ 𝒢).erase P,
      Meets G (colorClass c Z) x := by
    intro W hW x hxW Z hZ
    have hZS : Z = iS := by
      rw [hsdiff] at hZ
      rcases Finset.mem_insert.mp (Finset.mem_erase.mp hZ).2 with h1 | h2
      · exact h1
      · exact False.elim ((Finset.mem_erase.mp hZ).1 (Finset.mem_singleton.mp h2))
    subst Z
    by_contra hno
    exact hsole W hW ⟨x, (Finset.mem_erase.mp (Finset.mem_erase.mp hW).2).1,
      (Finset.mem_filter.mp hxW).2, (not_meets_iff_misses G _ _).mp hno⟩
  have h𝒢_term : ∀ c' iL', WitnessFamily G s c iS 𝒢 P none c' iL' → ∀ W ∈ 𝒢, IsTerminal G c' iS W := by
    intro c' iL' hc' W hW
    have hacc' := hc'.2.1
    have hS_eq' : colorClass c' iS = colorClass c iS := hc'.2.2.1 iS hS_out
    have hsole' : ∀ Z ∈ ((accClasses G c' iS).erase iS).erase P, ¬ MoveArc G c' Z iS := by
      intro Z hZ ⟨w, _, hcw, hmiss⟩
      have hZ𝒢 : Z ∈ 𝒢 := by dsimp only [𝒢]; rwa [← hacc']
      have hS_er : iS ∈ (accClasses G c iS \ 𝒢).erase P := Finset.mem_erase.mpr ⟨hPS.symm, hS_out⟩
      rcases hc'.2.2.2.1 Z hZ𝒢 w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩) iS hS_er with ⟨q, hqS, hwq⟩
      exact hmiss q (hS_eq'.symm ▸ hqS) hwq
    have ha3' : 3 ≤ accCount G c' iS := by unfold accCount; rw [hacc']; exact ha3
    exact (sole_donor_props hmin hc'.1 ha3' (hacc'.symm ▸ hP) hsole').2 W (hacc'.symm ▸ hW)
  have hres := lemma_witness hmin hmax h𝒢_sub hP_out hout_reach hout_contacts h𝒢_term hU
  have hg_card : 𝒢.card = accCount G c iS - 2 := by
    have h1 := Finset.card_erase_add_one (mem_accClasses_self G c iS)
    have h2 := Finset.card_erase_add_one hP
    unfold 𝒢 accCount; omega
  have hdeg_eq : 2 * inaccCount G c iS + accCount G c iS - 𝒢.card = 2 * inaccCount G c iS + 2 := by omega
  rw [hdeg_eq] at hres
  refine hres.trans (Finset.card_le_card (fun w hw => ?_))
  rcases Finset.mem_filter.mp hw with ⟨h1, h2, _⟩
  exact Finset.mem_filter.mpr ⟨h1, h2⟩

/-- Helper: if `(c, iS, iL)` is NOT open, there is a unique sole donor `P ∈ acc₀.erase iS` with `a ≥ 3`,
and shifting any `w_P ∈ DirectWitnesses G c P iS` produces an OPEN coloring `(shiftOne c iS w_P, P, iL)`
with the exact same `accClasses`, `Bset`, `inaccCount`, and all classes outside `{iS, P}` unchanged! -/
lemma shift_sole_donor_to_open (hmin : IsMinCounterexample r s G)
    {c : V → Fin r} {iS iL : Fin r}
    (hmax : HasMaxAccess G r s c iS iL)
    (hnot_open : ¬ KKOre.Reserve.IsOpenColoring G r s c iS iL) :
    3 ≤ accCount G c iS ∧
    ∃ P ∈ (accClasses G c iS).erase iS,
      (∀ U ∈ ((accClasses G c iS).erase iS).erase P, ¬ MoveArc G c U iS) ∧
      ∃ w_P ∈ DirectWitnesses G c P iS,
        let c' := shiftOne c iS w_P
        KKOre.Reserve.IsOpenColoring G r s c' P iL ∧
        accClasses G c' P = accClasses G c iS ∧
        Bset G c' P = Bset G c iS ∧
        inaccCount G c' P = inaccCount G c iS ∧
        ∀ Z : Fin r, Z ≠ P → Z ≠ iS → colorClass c' Z = colorClass c Z := by
  have ha2 : 2 ≤ accCount G c iS := accCount_ge_two hmin hmax
  have hlt_min : (((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS)).card < min 2 (accCount G c iS - 1) := by
    by_contra hge; exact hnot_open ⟨hmax, by omega⟩
  obtain ⟨U₀, hU₀⟩ := Finset.card_pos.mp (show 0 < ((accClasses G c iS).erase iS).card by
    have := Finset.card_erase_add_one (mem_accClasses_self G c iS); unfold accCount at ha2; omega)
  obtain ⟨P, hP, hP_arc⟩ := incoming_arc hU₀
  have hP_neS := (Finset.mem_erase.mp hP).1
  have hP_filt : P ∈ ((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS) :=
    Finset.mem_filter.mpr ⟨hP, hP_arc⟩
  have hcard_pos : 1 ≤ (((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS)).card :=
    Finset.card_pos.mpr ⟨P, hP_filt⟩
  have ha3 : 3 ≤ accCount G c iS := by
    have lt := lt_of_lt_of_le hlt_min (min_le_right _ _)
    omega
  have hsole : ∀ U ∈ ((accClasses G c iS).erase iS).erase P, ¬ MoveArc G c U iS := by
    intro U hU harc
    have hU_filt : U ∈ ((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hU).2, harc⟩
    have hone : (((accClasses G c iS).erase iS).filter (fun U => MoveArc G c U iS)).card ≤ 1 := by
      have lt := lt_of_lt_of_le hlt_min (min_le_left _ _)
      omega
    have hEq : U = P := Finset.card_le_one.mp hone U hU_filt P hP_filt
    exact (Finset.mem_erase.mp hU).1 hEq
  rcases hP_arc with ⟨w_P, _, hcwP, hmissP⟩
  have hwP_dw : w_P ∈ DirectWitnesses G c P iS :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcwP⟩, hmissP⟩
  let c' := shiftOne c iS w_P
  rcases shiftOne_colorClass_eq (Finset.mem_filter.mp hwP_dw).1 hP_neS with ⟨hP_eq', _, hoth_eq'⟩
  have hS_arc' : MoveArc G c' iS P := shiftOne_moveArc_back hmax.1.2.1 (Finset.mem_filter.mp hwP_dw).1 hP_neS
  have hU_arc' : ∀ U ∈ ((accClasses G c iS).erase iS).erase P, MoveArc G c' U P := by
    intro U hU
    have h2 := sole_donor_witnesses hmin c iS iL P hmax ha3 hP hsole U hU
    obtain ⟨w_U, hw_U⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hw_U).1 with ⟨hwU_c, hwU_miss⟩
    have hUP := (Finset.mem_erase.mp hU).1
    have hUS := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).1
    have hwU_c' : w_U ∈ colorClass c' U := by rw [hoth_eq' U hUP hUS]; exact hwU_c
    refine ⟨w_U, hUP, (Finset.mem_filter.mp hwU_c').2, ?_⟩
    intro q hq
    rw [hP_eq'] at hq
    exact hwU_miss q (Finset.mem_erase.mp hq).2
  have hreach' : ∀ Z ∈ accClasses G c iS, ReachesIn G c' (accClasses G c iS) Z P := by
    intro Z hZ
    by_cases hZP : Z = P
    · subst Z; exact reachesIn_refl hZ
    · by_cases hZS : Z = iS
      · subst Z; exact reachesIn_step hZ (Finset.mem_erase.mp hP).2 hS_arc'
      · exact reachesIn_step hZ (Finset.mem_erase.mp hP).2
          (hU_arc' Z (Finset.mem_erase.mpr ⟨hZP, Finset.mem_erase.mpr ⟨hZS, hZ⟩⟩))
  rcases shiftOne_maxAccess hmin.hfail hmax hP hwP_dw hreach' with ⟨hmax', hacc', hB', hb'⟩
  refine ⟨ha3, P, hP, hsole, w_P, hwP_dw, ?_, hacc', hB', hb', hoth_eq'⟩
  refine KKOre.Reserve.all_direct hmax' (fun Z hZ => ?_)
  rw [hacc'] at hZ
  by_cases hZS : Z = iS
  · subst Z; exact hS_arc'
  · exact hU_arc' Z (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hZ).1,
      Finset.mem_erase.mpr ⟨hZS, (Finset.mem_erase.mp hZ).2⟩⟩)

/-- **Existence of an open maximum-access near coloring** (`main.tex` lines 2140–2145). -/
theorem exists_open_coloring (hmin : IsMinCounterexample r s G) :
    ∃ c iS iL, KKOre.Reserve.IsOpenColoring G r s c iS iL := by
  obtain ⟨c, iS, iL, hmax⟩ := exists_maxAccess_nearColoring hmin
  by_cases hopen : KKOre.Reserve.IsOpenColoring G r s c iS iL
  · exact ⟨c, iS, iL, hopen⟩
  · rcases shift_sole_donor_to_open hmin hmax hopen with ⟨_, P, _, _, w_P, _, hopen', _⟩
    exact ⟨shiftOne c iS w_P, P, iL, hopen'⟩

end OpenAndSole

/-! ## Part 2: Lemma 12.1 (`lemma_three`) -/

section LemmaThree
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ}

section Trials
open LocalCount SingleClass

variable {c g : V → Fin r} {S L U P : Fin r} {v w : V}

private lemma trial_not_long (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (hi : U ∈ accClasses G c S) : U ≠ L :=
  fun eq => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses mx.1 m.hfail)).2 (eq ▸ hi)

private lemma delete_clean (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (hb : 2 ≤ inaccCount G c S)
    (cl : IsClean G c S) (hv : v ∈ Bset G c S) :
    EquitablyColorableFin (G.induce ((Bset G c S).erase v : Set V)) (inaccCount G c S) := by
  have br : inaccCount G c S < r := by
    have := accCount_pos G c S
    have := accCount_add_inaccCount G c S
    omega
  refine Reserve.delete_balance m hb br (card_Aset_and_Bset mx.1 m.hfail).2
    (ore_Bset m.hadm.1 c S) ?_ cl hv
  let e : inaccClasses G c S ≃ Fin (inaccCount G c S) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  refine ⟨Coloring.mk (fun z : (Bset G c S : Set V) => e ⟨c z.1,(Finset.mem_filter.mp z.2).2⟩) ?_⟩
  intro a z edge eq
  exact mx.1.2.1 _ _ edge (congrArg Subtype.val (e.injective eq))

private lemma trial_send (m : IsMinCounterexample r s G) (mx : HasMaxAccess G r s c S L)
    (h : Reserve.Trial G s c S L g P)
    (hu : U ∈ accClasses G c S) (hw : g w = U) (miss : Misses G (colorClass g P) w) :
    Reserve.Trial G s c S L (shiftOne g P w) U := by
  refine ⟨slide h.near (trial_not_long m mx hu) (memC.mpr hw) miss,hu,fun a => ?_⟩
  by_cases eq : a = w
  · subst a
    rw [shiftOne,Function.update_self]
    exact iff_of_true h.short ((h.same w).mp (by rw [hw]; exact hu))
  rw [shiftOne,Function.update_of_ne eq,h.same]

private lemma trial_blocked (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (hb : 2 ≤ inaccCount G c S)
    (cl : IsClean G c S) (h : Reserve.Trial G s c S L g P)
    (hv : v ∈ Bset G c S) (miss : Misses G (colorClass g P) v) : False := by
  let D := (Bset G c S).erase v
  let Z := Finset.univ \ D
  have nv : v ∉ Z.erase v := fun a => (Finset.mem_erase.mp a).1 rfl
  have gv : g v ∉ accClasses G c S := fun ha => memB.mp hv ((h.same v).mp ha)
  have eq : ∀ a, a ∈ Z.erase v ↔ a ≠ v ∧ g a ∈ accClasses G c S := by
    intro a
    simp only [Z,D,Finset.mem_erase,Finset.mem_sdiff,Finset.mem_univ,true_and,memB,h.same]
    by_cases av : a = v <;> simp [av]
  have sub : ∀ i ∈ accClasses G c S, (Z.erase v).filter (fun a => g a = i) = colorClass g i := by
    intro i hi
    ext a
    rw [Finset.mem_filter,eq,memC]
    exact ⟨And.right,fun e => ⟨⟨fun av => gv (by rw [← av,e]; exact hi),
      by rw [e]; exact hi⟩,e⟩⟩
  have vz : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun a => (Finset.mem_erase.mp a).1 rfl⟩
  have size : D.card = inaccCount G c S * s := by
    have := Finset.card_erase_add_one hv
    have := (card_Aset_and_Bset mx.1 m.hfail).2
    unfold D; omega
  let f' := shiftOne g P v
  have same : ∀ a ∈ Z.erase v, f' a = g a :=
    fun _ ha => by unfold f' shiftOne; rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
  have fv : f' v = P := by simp [f',shiftOne]
  have proper := shiftOne_proper h.near.2.1 (i := g v) (j := P) (w := v)
    ⟨fun e => gv (e.symm ▸ h.short),rfl,miss⟩
  apply m.hfail
  refine TermState.equal_coloring_of_split (c₀ := c) (iS := S) (S_rem := D) size (delete_clean m mx hb cl hv) (fun a => f' a.1)
    (fun a z => proper a.1 z.1) (fun a => ?_) (fun i hi => ?_)
  · by_cases av : a.1 = v
    · rw [av,fv]; exact h.short
    rw [same _ (Finset.mem_erase.mpr ⟨av,a.2⟩)]
    exact ((eq _).mp (Finset.mem_erase.mpr ⟨av,a.2⟩)).2
  · have restrict : (Finset.univ.filter (fun a : Z => f' a.1 = i)).card = tally Z f' i := by
      refine Finset.card_bij (fun a _ => a.1)
        (fun a ha => Finset.mem_filter.mpr ⟨a.2,(Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ he => Subtype.ext he) ?_
      intro z hz
      exact ⟨⟨z,(Finset.mem_filter.mp hz).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩,rfl⟩
    rw [restrict]
    have ht := tally_insert nv f' i
    rw [Finset.insert_erase vz,tally_congr same,fv] at ht
    rw [ht]
    unfold tally
    rw [sub i hi]
    by_cases pi : P = i
    · subst i; simpa using h.near.2.2.1
    simpa [pi] using h.near.2.2.2.2 i (Ne.symm pi) (trial_not_long m mx hi)

end Trials

/-- Helper: in a clean near coloring `(c, iS, iL)`, if `w ∈ DirectWitnesses G c T iS` (`T ∈ acc₀.erase iS`),
then NO payer `u ∈ B₀` can have `N_in G (colorClass c T) u = {w}` (even if `T` is nonterminal!). -/
private lemma no_solo_at_direct_witness (hmin : IsMinCounterexample r s G)
    {c : V → Fin r} {iS iL T : Fin r}
    (hmax : HasMaxAccess G r s c iS iL) (hb2 : 2 ≤ inaccCount G c iS) (hclean : IsClean G c iS)
    (hT : T ∈ (accClasses G c iS).erase iS)
    {w : V} (hw : w ∈ DirectWitnesses G c T iS)
    {u : V} (huB : u ∈ Bset G c iS) :
    N_in G (colorClass c T) u ≠ {w} := by
  intro hsolo
  have start : Reserve.Trial G s c iS iL c iS :=
    ⟨hmax.1, mem_accClasses_self G c iS, fun _ => Iff.rfl⟩
  have t := trial_send hmin hmax start (Finset.mem_erase.mp hT).2
    (SingleClass.memC.mp (Finset.mem_filter.mp hw).1) (Finset.mem_filter.mp hw).2
  apply trial_blocked hmin hmax hb2 hclean t huB
  rw [shiftOne_colorClass_source c (Finset.mem_erase.mp hT).1]
  intro q hq hadj
  exact (Finset.mem_erase.mp hq).1 (LocalCount.solo_only hsolo (Finset.mem_erase.mp hq).2 hadj)

/-! Counts shared by the three applications of the comparison inequality. -/

section Counts

variable {c : V → Fin r} {S L X : Fin r} {v x : V}

private lemma short_degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (iS : Fin r) (v : V) :
    (∑ j ∈ accClasses G c iS, (N_in G (colorClass c j) v).card) +
      degIn G (Bset G c iS) v = G.degree v := by
  have hbi : N_in G (Aset G c iS) v =
      (accClasses G c iS).biUnion (fun j => N_in G (colorClass c j) v) := by
    ext u
    simp only [N_in, Aset, colorClass, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    exact ⟨fun ⟨hadj, hacc⟩ => ⟨c u, hacc, hadj, rfl⟩,
      fun ⟨j, hj, hadj, hcu⟩ => ⟨hadj, hcu ▸ hj⟩⟩
  have hdisj : Set.PairwiseDisjoint (accClasses G c iS : Set (Fin r))
      (fun j => N_in G (colorClass c j) v) := by
    intro i _ j _ hij
    change Disjoint (N_in G (colorClass c i) v) (N_in G (colorClass c j) v)
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [N_in, colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hui huj
    exact hij (hui.2.symm.trans huj.2)
  have eq := degIn_Aset_add_degIn_Bset G c iS v
  unfold degIn at eq
  rw [hbi, Finset.card_biUnion (fun _ hi _ hj hij => hdisj hi hj hij)] at eq
  exact eq

lemma short_helper_bound {ℋ : Finset (Fin r)} {k : ℕ}
    (hsub : ℋ ⊆ (accClasses G c S).erase X)
    (hdeg : G.degree x ≤ 2 * inaccCount G c S + k) :
    ((∑ H ∈ ℋ, (N_in G (colorClass c H) x).card : ℕ) : ℚ) ≤
      2 * (inaccCount G c S : ℚ) + (k : ℚ) - (degIn G (Bset G c S) x : ℚ) := by
  have le : (∑ H ∈ ℋ, (N_in G (colorClass c H) x).card) ≤
      ∑ H ∈ accClasses G c S, (N_in G (colorClass c H) x).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans (Finset.erase_subset _ _))
      (fun _ _ _ => Nat.zero_le _)
  have bound := (Nat.add_le_add le (Nat.le_refl (degIn G (Bset G c S) x))).trans
    ((short_degree_sum G c S x).le.trans hdeg)
  rw [le_sub_iff_add_le]
  exact_mod_cast bound

private lemma short_double (m : IsMinCounterexample r s G) (mx : HasMaxAccess G r s c S L)
    (cl : IsClean G c S) (term : IsTerminal G c S X)
    (hx : x ∈ colorClass c X) (hv : v ∈ Bset G c S) (e : G.Adj v x)
    (small : N_in G (colorClass c X) v = {x} → ¬ IsLarge G r x)
    {mode : Bool} {k : ℕ}
    (pos : 0 < lamFn mode (inaccCount G c S) k (degIn G (Bset G c S) x)) :
    2 ≤ (N_in G (colorClass c X) v).card := by
  have hb := inaccCount_ge_two m mx.1
  by_contra low
  have solo := LocalCount.solo_of_le hx e (by unfold degIn; omega)
  have le := small solo
  unfold IsLarge at le
  have imm : ¬ IsMovable G c S x :=
    fun mov => no_solo_of_terminal_movable m mx hb cl term hx mov v hv solo
  have meets : ∀ Z ∈ (accClasses G c S).erase X, 1 ≤ (N_in G (colorClass c Z) x).card := by
    intro Z hZ
    change 0 < degIn G (colorClass c Z) x
    apply (meets_iff_degIn_pos G (colorClass c Z) x).mp
    by_contra miss
    apply imm
    rw [IsMovable, SingleClass.memC.mp hx]
    exact ⟨term.1, Z, (Finset.mem_erase.mp hZ).2, (Finset.mem_erase.mp hZ).1,
      (not_meets_iff_misses G _ _).mp miss⟩
  have lo : ((accClasses G c S).erase X).card ≤
      ∑ Z ∈ (accClasses G c S).erase X, (N_in G (colorClass c Z) x).card := by
    calc
      _ = ∑ _Z ∈ (accClasses G c S).erase X, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum meets
  have sum : (∑ Z ∈ accClasses G c S, (N_in G (colorClass c Z) x).card) +
      degIn G (Bset G c S) x = G.degree x := short_degree_sum G c S x
  rw [← Finset.add_sum_erase _ _ term.1] at sum
  have card := Finset.card_erase_add_one term.1
  have ab := accCount_add_inaccCount G c S
  unfold accCount at ab
  have th : inaccCount G c S + 1 ≤ threshold (inaccCount G c S) := by
    unfold threshold; split_ifs <;> omega
  exact (ne_of_gt pos) (lamFn_eq_zero_of_le_threshold mode hb (by omega))

private lemma short_sum_pos {F : Finset V} {k : V → ℕ} {mode : Bool}
    (hb : 2 ≤ inaccCount G c S) (hx : x ∈ colorClass c X) (e : G.Adj v x)
    (hf : x ∈ F) (hk : 2 ≤ k x)
    (pos : 0 < lamFn mode (inaccCount G c S) (k x) (degIn G (Bset G c S) x)) :
    0 < ∑ z ∈ (N_in G (colorClass c X) v).filter (fun z => z ∈ F ∧ 2 ≤ k z),
      lamFn mode (inaccCount G c S) (k z) (degIn G (Bset G c S) z) := by
  have mem : x ∈ (N_in G (colorClass c X) v).filter (fun z => z ∈ F ∧ 2 ≤ k z) :=
    Finset.mem_filter.mpr ⟨mem_N_in.mpr ⟨e, hx⟩, hf, hk⟩
  exact lt_of_lt_of_le pos (Finset.single_le_sum
    (f := fun z => lamFn mode (inaccCount G c S) (k z) (degIn G (Bset G c S) z))
    (fun _ _ => lamFn_nonneg mode hb _) mem)

private lemma short_requests {ℋ : Finset (Fin r)} {k ρ : ℕ}
    (hX : X ∈ accClasses G c S) (hsub : ℋ ⊆ (accClasses G c S).erase X)
    (hv : v ∈ Bset G c S) (hd : 2 ≤ (N_in G (colorClass c X) v).card)
    (hk : 2 ≤ k) (hr : ρ ≤ k) (hdeg : G.degree v + k ≤ accCount G c S + ℋ.card + 2)
    (req : Fin r → Prop)
    (ok : ∀ H ∈ ℋ, (N_in G (colorClass c H) v).card = 1 → req H) :
    (degIn G (Bset G c S) v = 0 → ρ ≤ 2 * (ℋ.filter req).card) ∧
    (1 ≤ degIn G (Bset G c S) v → ρ ≤ (ℋ.filter req).card) := by
  have h := request_count_lower hX hsub hv hd
  have sub : ℋ.filter (fun H => (N_in G (colorClass c H) v).card = 1) ⊆ ℋ.filter req := by
    intro H hH
    obtain ⟨mem, one⟩ := Finset.mem_filter.mp hH
    exact Finset.mem_filter.mpr ⟨mem, ok H mem one⟩
  have := Finset.card_le_card sub
  constructor <;> intro ht <;> omega

private lemma short_two (m : IsMinCounterexample r s G)
    (op : Reserve.IsOpenColoring G r s c S L) (hX : X ∈ (accClasses G c S).erase S) :
    2 ≤ (DirectWitnesses G c X S).card :=
  (open_witnesses m c S L X op hX).trans (Finset.card_le_card (Finset.filter_subset _ _))

private lemma short_witness_degree (m : IsMinCounterexample r s G)
    (op : Reserve.IsOpenColoring G r s c S L) (hX : X ∈ (accClasses G c S).erase S)
    (two : (DirectWitnesses G c X S).card = 2) (hx : x ∈ DirectWitnesses G c X S) :
    G.degree x = 2 * inaccCount G c S + 1 := by
  have h := open_witnesses m c S L X op hX
  have eq : (DirectWitnesses G c X S).filter (fun z =>
      G.degree z = 2 * inaccCount G c S + 1 ∧
        ∀ U ∈ ((accClasses G c S).erase S).erase X,
          ∀ w' ∈ DirectWitnesses G c U S, ¬ G.Adj z w') = DirectWitnesses G c X S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (two.le.trans h)
  rw [← eq] at hx
  exact (Finset.mem_filter.mp hx).2.1

private lemma short_tight (m : IsMinCounterexample r s G)
    (op : Reserve.IsOpenColoring G r s c S L) (one : 1 ≤ (N_in G (colorClass c S) v).card)
    (hd : G.degree v ≤ 2 * accCount G c S - 1)
    (hit : ∀ U ∈ (accClasses G c S).erase S,
      DirectWitnesses G c U S ⊆ N_in G (colorClass c U) v) :
    G.degree v = 2 * accCount G c S - 1 ∧ (N_in G (colorClass c S) v).card = 1 ∧
    degIn G (Bset G c S) v = 0 ∧
    ∀ U ∈ (accClasses G c S).erase S, (DirectWitnesses G c U S).card = 2 ∧
      N_in G (colorClass c U) v = DirectWitnesses G c U S := by
  have low : ∀ U ∈ (accClasses G c S).erase S, 2 ≤ (N_in G (colorClass c U) v).card :=
    fun U hU => (short_two m op hU).trans (Finset.card_le_card (hit U hU))
  have sum : (∑ U ∈ accClasses G c S, (N_in G (colorClass c U) v).card) +
      degIn G (Bset G c S) v = G.degree v := short_degree_sum G c S v
  have hs := mem_accClasses_self G c S
  rw [← Finset.add_sum_erase _ _ hs] at sum
  have card := Finset.card_erase_add_one hs
  have lo := Finset.sum_le_sum low
  rw [Finset.sum_const, smul_eq_mul] at lo
  unfold accCount at hd ⊢
  refine ⟨by omega, by omega, by omega, fun U hU => ?_⟩
  have hu : (N_in G (colorClass c U) v).card ≤ 2 := by
    by_contra high
    have lt := Finset.sum_lt_sum low ⟨U, hU, lt_of_not_ge high⟩
    rw [Finset.sum_const, smul_eq_mul] at lt
    omega
  have ge := short_two m op hU
  exact ⟨le_antisymm ((Finset.card_le_card (hit U hU)).trans hu) ge,
    (Finset.eq_of_subset_of_card_le (hit U hU) (hu.trans ge)).symm⟩

end Counts

private lemma standard_value {b k : ℕ} (h : ¬ (b = 2 ∧ k = 3)) (ρ d : ℕ) :
    P_val true b k ρ d = P_val false b k ρ d := by
  have off : (true && (b == 2) && (k == 3)) = false := by
    by_cases hb : b = 2
    · have hk : k ≠ 3 := fun e => h ⟨hb, e⟩
      rw [beq_false_of_ne hk]; simp
    rw [beq_false_of_ne hb]; simp
  unfold P_val lamFn muFn costFn
  simp only [off, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

omit [Fintype V] in
private lemma short_slack {mode : Bool} {b : ℕ} (hb : 2 ≤ b)
    (F D : Finset V) (k d ρ : V → ℕ) (two : D.card ≤ 2)
    (good : ∀ x ∉ D, ρ x = k x)
    (bad : ∀ x ∈ D, d x ≤ 2 * b + 1 ∧
      ((mode = true ∧ k x = 3 ∧ ρ x = 2) ∨ (mode = false ∧ k x = 2 ∧ ρ x = 1))) :
    ∑ x ∈ F.filter (fun x => 2 ≤ k x),
      (((d x : ℚ) - 2 * (b : ℚ)) - P_val mode b (k x) (ρ x) (d x)) < 2 := by
  let A := F.filter (fun x => 2 ≤ k x)
  let E := A.filter (fun x => x ∈ D)
  let gap := fun x => ((d x : ℚ) - 2 * (b : ℚ)) - P_val mode b (k x) (ρ x) (d x)
  have sub : E ⊆ A := Finset.filter_subset _ _
  have small : E.card ≤ 2 :=
    (Finset.card_le_card (show E ⊆ D from fun _ hx => (Finset.mem_filter.mp hx).2)).trans two
  have le : ∑ x ∈ A \ E, gap x ≤ 0 := by
    refine Finset.sum_nonpos (fun x hx => ?_)
    obtain ⟨ha, he⟩ := Finset.mem_sdiff.mp hx
    have hk : 2 ≤ k x := (Finset.mem_filter.mp ha).2
    dsimp only [gap]
    rw [good x (fun h => he (Finset.mem_filter.mpr ⟨ha, h⟩))]
    apply sub_nonpos.mpr
    cases mode
    · exact P_val_std_ge hb hk
    by_cases h : b = 2 ∧ k x = 3
    · rw [h.1, h.2]
      norm_num
      exact sub_le_iff_le_add.mp (P_val_mod_ge (d x))
    rw [standard_value h]
    exact P_val_std_ge hb hk
  have lt : ∀ x ∈ E, gap x < 1 := by
    intro x hx
    obtain ⟨hd, cases'⟩ := bad x (Finset.mem_filter.mp hx).2
    dsimp only [gap]
    rcases cases' with ⟨hm, hk, hr⟩ | ⟨hm, hk, hr⟩
    · rw [hm, hk, hr]
      by_cases eq : b = 2
      · rw [eq]
        have bound := P_val_mod_deficient (d x) (by omega)
        norm_num
        linarith only [bound]
      rw [standard_value (b := b) (k := 3) (fun h => eq h.1)]
      linarith only [P_val_std_k3_deficient (by omega : 3 ≤ b) hd]
    · rw [hm, hk, hr]
      linarith only [P_val_std_k2_deficient_gt hb hd]
  change ∑ x ∈ A, gap x < 2
  rw [← Finset.sum_sdiff sub]
  have el : ∑ x ∈ E, gap x < 2 := by
    by_cases hn : E.Nonempty
    · obtain ⟨x, hx⟩ := hn
      have hlt : ∑ z ∈ E, gap z < ∑ _z ∈ E, (1 : ℚ) :=
        Finset.sum_lt_sum (fun z hz => (lt z hz).le) ⟨x, hx, lt x hx⟩
      refine hlt.trans_le ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast small
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
    norm_num
  exact lt_of_le_of_lt (add_le_of_nonpos_left le) el

section RunFacts

variable {c g : V → Fin r} {S L X T H M : Fin r} {v w : V}

private lemma short_same_access (mx : HasMaxAccess G r s c S L) (ng : IsNearColoring G r s g S M)
    (reach : ∀ i ∈ accClasses G c S, ReachesIn G g (accClasses G c S) i S) :
    accClasses G g S = accClasses G c S ∧ HasMaxAccess G r s g S M := by
  have sub : accClasses G c S ⊆ accClasses G g S :=
    fun i hi => (mem_accClasses_iff G g S i).mpr (reachesIn_mono (Finset.subset_univ _) (reach i hi))
  have eq := (Finset.eq_of_subset_of_card_le sub (mx.2 _ _ _ ng)).symm
  have cnt : accCount G g S = accCount G c S := congrArg Finset.card eq
  exact ⟨eq, ng, fun a i j h => by rw [cnt]; exact mx.2 a i j h⟩

private lemma short_miss_run (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (cl : IsClean G c S)
    (ht : T ∈ (accClasses G c S).erase S) (hw : w ∈ DirectWitnesses G c T S)
    (nv : ¬ G.Adj w v) {he : HelperExitData G c S X S v} (hs : HelperState G c S X S v he) :
    Misses G hs.Hcur w := by
  intro q hq e
  rcases Finset.mem_union.mp hq with h0 | h1
  · exact (Finset.mem_filter.mp hw).2 q (Finset.mem_sdiff.mp h0).1 e
  rcases hs.hIn_solo_or_v q h1 with eq | solo
  · subst q; exact nv e
  exact no_solo_at_direct_witness m mx (inaccCount_ge_two m mx.1) cl ht hw (hs.hIn_sub h1)
    (LocalCount.solo_of_le (Finset.mem_filter.mp hw).1 e.symm (solo T ht).le)

private lemma short_exit_open (hmin : IsMinCounterexample r s G)
    {c₁ : V → Fin r} {iS iL₁ : Fin r}
    (hopen₁ : Reserve.IsOpenColoring G r s c₁ iS iL₁) (hclean₁ : IsClean G c₁ iS)
    (hX : X ∈ (accClasses G c₁ iS).erase iS)
    (hvB : v ∈ Bset G c₁ iS) (hvX2 : 2 ≤ (N_in G (colorClass c₁ X) v).card)
    (avail : ∃ U ∈ (accClasses G c₁ iS).erase iS, ∃ z ∈ DirectWitnesses G c₁ U iS, ¬ G.Adj z v) :
    Nonempty (HelperExitData G c₁ iS X iS v) := by
  have hb2 := inaccCount_ge_two hmin hopen₁.1.1
  have hXS := (Finset.mem_erase.mp hX).1
  let 𝒰 := (accClasses G c₁ iS).erase iS
  have hpath : ∀ U ∈ 𝒰, ∃ U_last ∈ 𝒰, ReachesIn G c₁ 𝒰 U U_last ∧
      ∃ w_last ∈ DirectWitnesses G c₁ U_last iS, ¬ G.Adj w_last v := by
    by_contra hfail_p
    have hfpt := failed_path_test hmin hopen₁.1 hb2 hclean₁ (𝒰 := 𝒰) (H := iS)
      (mem_accClasses_self G c₁ iS) (Finset.Subset.refl _) hX (fun h => (Finset.mem_erase.mp h).1 rfl)
      (fun _ hU => isTerminal_of_open_coloring hmin hopen₁.1 hopen₁.2 hU)
      (fun Z hZ => by
        have hZS : Z = iS := by
          by_contra hne; exact (Finset.mem_sdiff.mp hZ).2 (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hZ).1⟩)
        subst Z; exact reachesIn_refl hZ)
      (fun _ _ Z hZ => by
        exfalso; have hZS : Z = iS := by
          by_contra hne; exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).2
            (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hZ).2).1⟩)
        exact (Finset.mem_erase.mp hZ).1 hZS)
      hvB hvX2 hfail_p
      (fun 𝒦 h𝒦_sub _ c' iL' hc' U hU => by
        have hS_out : iS ∈ accClasses G c₁ iS \ 𝒦 := Finset.mem_sdiff.mpr
          ⟨mem_accClasses_self G c₁ iS, fun h => (Finset.mem_erase.mp (h𝒦_sub h)).1 rfl⟩
        have hopen' : KKOre.Reserve.IsOpenColoring G r s c' iS iL' :=
          KKOre.Reserve.all_direct hc'.1 (fun Z hZ => by
            have hZ₁ : Z ∈ 𝒰 := by rw [hc'.2.1] at hZ; exact hZ
            have hposZ : 0 < (DirectWitnesses G c₁ Z iS).card := by
              exact lt_of_lt_of_le (by decide : 0 < 2) (short_two hmin hopen₁ hZ₁)
            by_cases hZ𝒦 : Z ∈ 𝒦
            · apply Reserve.direct_arc (Finset.mem_erase.mp hZ).1
              change 0 < (DirectWitnesses G c' Z iS).card
              rw [hc'.2.2.2.2.1 Z hZ𝒦]
              exact hposZ
            · have hZ_out : Z ∈ accClasses G c₁ iS \ 𝒦 := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hZ₁).2, hZ𝒦⟩
              have hdw : DirectWitnesses G c' Z iS = DirectWitnesses G c₁ Z iS := by
                unfold DirectWitnesses; rw [hc'.2.2.1 Z hZ_out, hc'.2.2.1 iS hS_out]
              apply Reserve.direct_arc (Finset.mem_erase.mp hZ).1
              change 0 < (DirectWitnesses G c' Z iS).card
              rw [hdw]
              exact hposZ)
        exact isTerminal_of_open_coloring hmin hc'.1 hopen'.2 (hc'.2.1.symm ▸ h𝒦_sub hU))
    let 𝒦 := 𝒰.filter (fun U => ¬ ∃ U_last ∈ 𝒰, ReachesIn G c₁ 𝒰 U U_last ∧
      ∃ w_last ∈ DirectWitnesses G c₁ U_last iS, ¬ G.Adj w_last v)
    obtain ⟨U₀, hU₀_er, w₀, hw₀, hw₀v⟩ := avail
    have hU₀_not𝒦 : U₀ ∉ 𝒦 := fun hmem =>
      (Finset.mem_filter.mp hmem).2 ⟨U₀, hU₀_er, reachesIn_refl (hU₀_er), w₀, hw₀, hw₀v⟩
    have h𝒦_lt : 𝒦.card < accCount G c₁ iS - 1 := by
      have hsub : 𝒦 ⊆ 𝒰.erase U₀ := fun Z hZ =>
        Finset.mem_erase.mpr ⟨fun h => hU₀_not𝒦 (h ▸ hZ), hfpt.2.1 hZ⟩
      have hle := Finset.card_le_card hsub
      have h1 := Finset.card_erase_add_one (mem_accClasses_self G c₁ iS)
      have h2 := Finset.card_erase_add_one (show U₀ ∈ 𝒰 from hU₀_er)
      change 𝒰.card + 1 = accCount G c₁ iS at h1; omega
    have hdegX := (hfpt.2.2.2.2.2 X hfpt.2.2.1).2.2
    have h2 := open_witnesses hmin c₁ iS iL₁ X hopen₁ hX
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
    have h1 := (Finset.mem_filter.mp hw₁).2.1
    have h3 := hdegX w₁ (Finset.mem_filter.mp hw₁).1
    change G.degree w₁ = 2 * inaccCount G c₁ iS + accCount G c₁ iS - 𝒦.card at h3
    omega
  refine ⟨HelperExitData.onlyExit ⟨𝒰, mem_accClasses_self G c₁ iS, hXS.symm, Finset.Subset.refl _,
    hX, fun h => (Finset.mem_erase.mp h).1 rfl, fun _ => rfl, fun h => False.elim (h rfl), fun U hU => ?_⟩⟩
  rcases hpath U hU with ⟨Ul, hUl, hreach, w_last, hw_last, hw_nv⟩
  exact ⟨Ul, hUl, hreach, w_last, (Finset.mem_filter.mp hw_last).1,
    (not_meets_iff_misses G _ _).mpr (Finset.mem_filter.mp hw_last).2, hw_nv,
    fun u huB => no_solo_at_direct_witness hmin hopen₁.1 hb2 hclean₁ hUl hw_last huB⟩

end RunFacts

section Three

variable {c g : V → Fin r} {S L T X H M : Fin r} {v w : V}

private lemma three_term (hX : X ∈ (accClasses G c S).erase S)
    (hT : T ∈ (accClasses G c S).erase S) (xt : X ≠ T)
    (shape : accClasses G c S = {S, T, X}) (hw : w ∈ DirectWitnesses G c T S) :
    IsTerminal G c S X := by
  have sx := (Finset.mem_erase.mp hX).1.symm
  have hs := Finset.mem_erase.mpr ⟨sx, mem_accClasses_self G c S⟩
  refine ⟨(Finset.mem_erase.mp hX).2, sx.symm, fun Z hZ hne => ?_⟩
  rw [shape] at hZ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
  rcases hZ with e | e | e
  · subst Z; exact reachesIn_refl hs
  · subst Z
    exact reachesIn_step (Finset.mem_erase.mpr ⟨xt.symm, (Finset.mem_erase.mp hT).2⟩) hs
      ⟨w, (Finset.mem_erase.mp hT).1, SingleClass.memC.mp (Finset.mem_filter.mp hw).1,
        (Finset.mem_filter.mp hw).2⟩
  exact (hne e).elim

private lemma three_open (mx : HasMaxAccess G r s c S L)
    (hT : T ∈ (accClasses G c S).erase S) (hX : X ∈ (accClasses G c S).erase S)
    (xt : X ≠ T) (hw : w ∈ DirectWitnesses G c T S) (arc : MoveArc G c X S) :
    Reserve.IsOpenColoring G r s c S L := by
  have ta : MoveArc G c T S := ⟨w, (Finset.mem_erase.mp hT).1,
    SingleClass.memC.mp (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  have sub : ({T, X} : Finset (Fin r)) ⊆
      ((accClasses G c S).erase S).filter (fun Z => MoveArc G c Z S) :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hT, ta⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hX, arc⟩)⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_pair xt.symm] at le
  exact ⟨mx, (min_le_left _ _).trans le⟩

private lemma three_failure (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (cl : IsClean G c S) (ha : accCount G c S = 3)
    (hT : T ∈ (accClasses G c S).erase S) (hX : X ∈ (accClasses G c S).erase S)
    (xt : X ≠ T) (shape : accClasses G c S = {S, T, X})
    (hw : w ∈ DirectWitnesses G c T S)
    (hv : v ∈ Bset G c S) (hd : 2 ≤ (N_in G (colorClass c X) v).card)
    (nt : ¬ IsTerminal G c S T) (allHit : ∀ z ∈ DirectWitnesses G c X T, G.Adj z v) :
    degIn G (Bset G c S) v = 0 ∧ (DirectWitnesses G c X T).card = 2 ∧
    N_in G (colorClass c X) v = DirectWitnesses G c X T ∧
    ∀ x ∈ DirectWitnesses G c X T, G.degree x - 2 * inaccCount G c S + 1 = 3 ∧
      degIn G (Bset G c S) x ≤ 2 * inaccCount G c S + 1 := by
  obtain ⟨ts, ta⟩ := Finset.mem_erase.mp hT
  obtain ⟨xs, xa⟩ := Finset.mem_erase.mp hX
  have term := three_term hX hT xt shape hw
  have no : ¬ MoveArc G c X S := fun arc =>
    nt (isTerminal_of_open_coloring m mx (three_open mx hT hX xt hw arc).2 hT)
  have casesZ : ∀ Z ∈ accClasses G c S \ ({X} : Finset (Fin r)), Z = S ∨ Z = T := by
    intro Z hZ
    obtain ⟨hz, ne⟩ := Finset.mem_sdiff.mp hZ
    rw [shape] at hz
    rcases Finset.mem_insert.mp hz with e | h
    · exact Or.inl e
    exact Or.inr ((Finset.mem_insert.mp h).resolve_right ne)
  have fail := failed_path_test m mx (inaccCount_ge_two m mx.1) cl (𝒰 := {X}) ta
    (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨xt, xa⟩))
    (Finset.mem_singleton_self X) (by simp [xs.symm])
    (fun U hU => by rw [Finset.mem_singleton.mp hU]; exact term)
    (fun Z hZ => by
      rcases casesZ Z hZ with e | e
      · subst Z; exact reachesIn_refl hZ
      subst Z
      exact reachesIn_step hZ (Finset.mem_sdiff.mpr ⟨mem_accClasses_self G c S, by simp [xs.symm]⟩)
        ⟨w, ts, SingleClass.memC.mp (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
    (fun U hU Z hZ => by
      have eq := (casesZ Z (Finset.mem_erase.mp hZ).2).resolve_right (Finset.mem_erase.mp hZ).1
      rw [Finset.mem_singleton.mp hU, eq]; exact no)
    hv hd
    (fun paths => by
      obtain ⟨U, hU, _, z, hz, miss⟩ := paths X (Finset.mem_singleton_self X)
      rw [Finset.mem_singleton.mp hU] at hz
      exact miss (allHit z hz))
    (fun K sub _ g _ hg U hU => by
      have kt : T ∈ accClasses G c S \ K :=
        Finset.mem_sdiff.mpr ⟨ta, fun h => xt.symm (Finset.mem_singleton.mp (sub h))⟩
      have ks : S ∈ accClasses G c S \ K :=
        Finset.mem_sdiff.mpr ⟨mem_accClasses_self G c S, fun h => xs.symm (Finset.mem_singleton.mp (sub h))⟩
      rw [Finset.mem_singleton.mp (sub hU)]
      apply three_term (T := T) (w := w) (by rw [hg.2.1]; exact hX)
        (by rw [hg.2.1]; exact hT) xt (hg.2.1.trans shape)
      unfold DirectWitnesses
      rw [hg.2.2.1 T kt, hg.2.2.1 S ks]
      exact hw)
  let K := ({X} : Finset (Fin r)).filter (fun U => ¬ ∃ U' ∈ ({X} : Finset (Fin r)),
    ReachesIn G c {X} U U' ∧ ∃ z ∈ DirectWitnesses G c U' T, ¬ G.Adj z v)
  have eq : K = {X} := Finset.Subset.antisymm fail.2.1 (Finset.singleton_subset_iff.mpr fail.2.2.1)
  obtain ⟨two, nv, deg⟩ := fail.2.2.2.2.2 X fail.2.2.1
  refine ⟨fail.2.2.2.1, two, nv, fun x hx => ?_⟩
  have dx : G.degree x = 2 * inaccCount G c S + accCount G c S - K.card := deg x hx
  rw [eq, Finset.card_singleton, ha] at dx
  have meet : 1 ≤ (N_in G (colorClass c S) x).card := by
    change 0 < degIn G (colorClass c S) x
    apply (meets_iff_degIn_pos G (colorClass c S) x).mp
    by_contra hn
    exact no ⟨x, xs, SingleClass.memC.mp (Finset.mem_filter.mp hx).1, (not_meets_iff_misses G _ _).mp hn⟩
  have sum := short_degree_sum G c S x
  rw [← Finset.add_sum_erase _ _ (mem_accClasses_self G c S)] at sum
  constructor <;> omega

private lemma three_exit (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (cl : IsClean G c S) (ha : accCount G c S = 3)
    (hT : T ∈ (accClasses G c S).erase S) (hX : X ∈ (accClasses G c S).erase S)
    (xt : X ≠ T) (shape : accClasses G c S = {S, T, X})
    (hw : w ∈ DirectWitnesses G c T S)
    (hv : v ∈ Bset G c S) (hd : 2 ≤ (N_in G (colorClass c X) v).card)
    (nw : ¬ G.Adj v w) (hh : H ∈ (accClasses G c S).erase X)
    (cond : H = T → IsTerminal G c S T ∨ ∃ z ∈ DirectWitnesses G c X T, ¬ G.Adj z v) :
    Nonempty (HelperExitData G c S X H v) := by
  obtain ⟨ts, ta⟩ := Finset.mem_erase.mp hT
  obtain ⟨xs, xa⟩ := Finset.mem_erase.mp hX
  have term := three_term hX hT xt shape hw
  have hb := inaccCount_ge_two m mx.1
  have casesU : ∀ U ∈ (accClasses G c S).erase S, U ≠ T → U = X := by
    intro U hu ne
    obtain ⟨us, ua⟩ := Finset.mem_erase.mp hu
    rw [shape] at ua
    exact Finset.mem_singleton.mp ((Finset.mem_insert.mp ((Finset.mem_insert.mp ua).resolve_left us)).resolve_left ne)
  by_cases hs : H = S
  · subst H
    by_cases arc : MoveArc G c X S
    · exact short_exit_open m (three_open mx hT hX xt hw arc) cl hX hv hd
        ⟨T, hT, w, hw, fun e => nw e.symm⟩
    have sole : ∀ U ∈ ((accClasses G c S).erase S).erase T, ¬ MoveArc G c U S := by
      intro U hu
      rw [casesU U (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1]
      exact arc
    have two := sole_donor_witnesses m c S L T mx ha.ge hT sole X (Finset.mem_erase.mpr ⟨xt, hX⟩)
    have atx : MoveArc G c X T := Reserve.direct_arc xt
      (lt_of_lt_of_le (by decide : 0 < 2) (two.trans (Finset.card_le_card (Finset.filter_subset _ _))))
    refine ⟨HelperExitData.onlyExit ⟨(accClasses G c S).erase S, mem_accClasses_self G c S,
      xs.symm, Finset.Subset.refl _, hX, by simp, fun _ => rfl, fun h => (h rfl).elim,
      fun U hu => ⟨T, hT, ?_, w, (Finset.mem_filter.mp hw).1,
        (not_meets_iff_misses G _ _).mpr (Finset.mem_filter.mp hw).2, fun e => nw e.symm,
        fun u huB => no_solo_at_direct_witness m mx hb cl hT hw huB⟩⟩⟩
    by_cases ut : U = T
    · subst U; exact reachesIn_refl hT
    rw [casesU U hu ut]
    exact reachesIn_step hX hT atx
  have ht : H = T := by
    by_contra ne
    exact (Finset.mem_erase.mp hh).1 (casesU H (Finset.mem_erase.mpr ⟨hs, (Finset.mem_erase.mp hh).2⟩) ne)
  subst H
  rcases cond rfl with tt | ⟨z, hz, nz⟩
  · exact ⟨HelperExitData.terminal ⟨ta, xt.symm, ts, tt, term⟩⟩
  have out : accClasses G c S \ insert T {X} = {S} := by
    ext Z
    rw [shape, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1.resolve_right h.2
    intro e
    subst Z
    exact ⟨Or.inl rfl, by simp [ts.symm, xs.symm]⟩
  have mov : IsMovable G c S z := by
    rw [IsMovable, SingleClass.memC.mp (Finset.mem_filter.mp hz).1]
    exact ⟨xa, T, ta, xt.symm, (Finset.mem_filter.mp hz).2⟩
  refine ⟨HelperExitData.onlyExit ⟨{X}, ta, xt.symm,
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨xt, xa⟩),
    Finset.mem_singleton_self X, by simp [xs.symm], fun h => (ts h).elim,
    fun _ => ⟨⟨w, (Finset.mem_filter.mp hw).1, S, by rw [out]; exact Finset.mem_singleton_self _,
      (not_meets_iff_misses G _ _).mpr (Finset.mem_filter.mp hw).2⟩,
      fun Z hZ => by rw [out] at hZ; rw [Finset.mem_singleton.mp hZ]; exact reachesIn_refl (by rw [out]; simp)⟩,
    fun U hU => ?_⟩⟩
  rw [Finset.mem_singleton.mp hU]
  exact ⟨X, Finset.mem_singleton_self X, reachesIn_refl (Finset.mem_singleton_self X),
    z, (Finset.mem_filter.mp hz).1, (not_meets_iff_misses G _ _).mpr (Finset.mem_filter.mp hz).2, nz,
    no_solo_of_terminal_movable m mx hb cl term (Finset.mem_filter.mp hz).1 mov⟩

private lemma three_miss (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (cl : IsClean G c S) (shape : accClasses G c S = {S, T, X})
    (hT : T ∈ (accClasses G c S).erase S) (xt : X ≠ T) (xs : X ≠ S)
    (hw : w ∈ DirectWitnesses G c T S) (dw : G.degree w = 2 * inaccCount G c S + 2)
    (ha : accCount G c S = 3) (hv : v ∈ Bset G c S)
    (hd : 2 ≤ (N_in G (colorClass c X) v).card) : ¬ G.Adj v w := by
  intro e
  have ore := m.hadm.1 v w e
  have eq := accCount_add_inaccCount G c S
  have one : 1 ≤ (N_in G (colorClass c S) v).card :=
    (meets_iff_degIn_pos G _ _).mp (Bset_meets_acc hv (mem_accClasses_self G c S))
  have sum := short_degree_sum G c S v
  have ts := (Finset.mem_erase.mp hT).1
  rw [shape, Finset.sum_insert (show S ∉ ({T, X} : Finset (Fin r)) from fun h =>
    (Finset.mem_insert.mp h).elim ts.symm (fun e => xs.symm (Finset.mem_singleton.mp e))), Finset.sum_pair xt.symm] at sum
  exact no_solo_at_direct_witness m mx (inaccCount_ge_two m mx.1) cl hT hw hv
    (LocalCount.solo_of_le (Finset.mem_filter.mp hw).1 e (by unfold degIn; omega))

private lemma three_survive (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (cl : IsClean G c S) (shape : accClasses G c S = {S, T, X})
    (hT : T ∈ (accClasses G c S).erase S) (hw : w ∈ DirectWitnesses G c T S)
    (nv : ¬ G.Adj v w) {he : HelperExitData G c S X H v} (hs : HelperState G c S X H v he) :
    hs.SurvivesXSwap := by
  refine survivesXSwap_of_terminal_or_outside hs m mx (inaccCount_ge_two m mx.1)
    (accCount_ge_two m mx) cl (fun U hU => ?_)
  obtain ⟨ux, uh⟩ := Finset.mem_erase.mp hU
  obtain ⟨ne, ua⟩ := Finset.mem_erase.mp uh
  rw [shape] at ua
  rcases Finset.mem_insert.mp ua with us | ut
  · subst U; exact Or.inr (Or.inl (reachesIn_refl hU))
  have eq := (Finset.mem_insert.mp ut).resolve_right (fun e => ux (Finset.mem_singleton.mp e))
  subst U
  have ha := he.hH_acc
  rw [shape] at ha
  have sh : H = S := (Finset.mem_insert.mp ha).resolve_right (fun h =>
    (Finset.mem_insert.mp h).elim ne.symm (fun e => he.hH_ne_X (Finset.mem_singleton.mp e)))
  subst H
  exact Or.inr (Or.inr ⟨w, (Finset.mem_filter.mp hw).1, (not_meets_iff_misses G _ _).mpr
    (short_miss_run m mx cl hT hw (fun e => nv e.symm) hs)⟩)

private lemma three_keep (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (cl : IsClean G c S)
    (hT : T ∈ (accClasses G c S).erase S) (xt : X ≠ T) (xs : X ≠ S)
    (hw : w ∈ DirectWitnesses G c T S) (nv : ¬ G.Adj v w)
    {he : HelperExitData G c S X H v} (hs : HelperState G c S X H v he)
    (other : ∀ Y ∈ ((accClasses G c S).erase H).erase X, colorClass g Y = colorClass c Y)
    (cur : colorClass g H = hs.Hcur) : w ∈ DirectWitnesses G g T S := by
  obtain ⟨ts, ta⟩ := Finset.mem_erase.mp hT
  obtain ⟨wt, miss⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · by_cases ht : T = H
    · subst H
      rw [cur]
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨wt, fun ho => ?_⟩))
      exact (not_meets_iff_misses G _ _).mpr miss (hs.hOut_immov w ho S
        (Finset.mem_erase.mpr ⟨ts.symm, mem_accClasses_self G c S⟩))
    rw [other T (Finset.mem_erase.mpr ⟨xt.symm, Finset.mem_erase.mpr ⟨ht, ta⟩⟩)]
    exact wt
  · by_cases sh : S = H
    · subst H
      rw [cur]
      exact short_miss_run m mx cl hT hw (fun e => nv e.symm) hs
    rw [other S (Finset.mem_erase.mpr ⟨xs.symm, Finset.mem_erase.mpr ⟨sh, mem_accClasses_self G c S⟩⟩)]
    exact miss

private lemma three_compare (m : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (fam : CleanFamily G r s S X P) (pc : P c L)
    (mx : HasMaxAccess G r s c S L) (cl : IsClean G c S)
    (closed : ∀ g M, HasMaxAccess G r s g S M → accClasses G g S = accClasses G c S →
      w ∈ DirectWitnesses G g T S → P g M)
    (ha : accCount G c S = 3) (hT : T ∈ (accClasses G c S).erase S)
    (hX : X ∈ (accClasses G c S).erase S) (xt : X ≠ T) (shape : accClasses G c S = {S, T, X})
    (hw : w ∈ DirectWitnesses G c T S) (dw : G.degree w = 2 * inaccCount G c S + 2)
    (small : ∀ v ∈ Bset G c S, ∀ x ∈ colorClass c X, N_in G (colorClass c X) v = {x} → ¬ IsLarge G r x)
    (red : ExhaustiveReduction G s c S X)
    (k : V → ℕ) (ke : ∀ x, k x = G.degree x - 2 * inaccCount G c S + 1)
    (best : ∀ g M, P g M →
      Phi G (fun x d => costFn true (inaccCount G c S) (k x) d) c S X ≤
      Phi G (fun x d => costFn true (inaccCount G c S) (k x) d) g S X) : False := by
  let b := inaccCount G c S
  have hb := inaccCount_ge_two m mx.1
  have term := three_term hX hT xt shape hw
  have xs := (Finset.mem_erase.mp hX).1
  let ℋ := (accClasses G c S).erase X
  let pass := fun v => IsTerminal G c S T ∨ ∃ z ∈ DirectWitnesses G c X T, ¬ G.Adj z v
  let Req := fun (v : V) (H : Fin r) =>
    v ∈ Bset G c S ∧ H ∈ ℋ ∧ 2 ≤ (N_in G (colorClass c X) v).card ∧
    (0 < ∑ x ∈ (N_in G (colorClass c X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k x),
      lamFn true b (k x) (degIn G (Bset G c S) x)) ∧
    (N_in G (colorClass c H) v).card = 1 ∧ (H = T → pass v)
  have miss : ∀ v H, Req v H → ¬ G.Adj v w :=
    fun _ _ ok => three_miss m mx cl shape hT xt xs hw dw ha ok.1 ok.2.2.1
  have fail : ∀ v ∈ Bset G c S, 2 ≤ (N_in G (colorClass c X) v).card → ¬ pass v →
      degIn G (Bset G c S) v = 0 ∧ (DirectWitnesses G c X T).card = 2 ∧
      N_in G (colorClass c X) v = DirectWitnesses G c X T ∧
      ∀ x ∈ DirectWitnesses G c X T, k x = 3 ∧ degIn G (Bset G c S) x ≤ 2 * b + 1 := by
    intro v hv hd np
    have h := three_failure m mx cl ha hT hX xt shape hw hv hd (fun t => np (Or.inl t))
      (fun z hz => by by_contra ne; exact np (Or.inr ⟨z, hz, ne⟩))
    exact ⟨h.1, h.2.1, h.2.2.1, fun x hx => by rw [ke]; exact h.2.2.2 x hx⟩
  let D := if ∃ v ∈ Bset G c S, 2 ≤ (N_in G (colorClass c X) v).card ∧ ¬ pass v
    then DirectWitnesses G c X T else ∅
  let ρ := fun x => if x ∈ D then 2 else k x
  have finish : ∀ g M, IsNearColoring G r s g S M →
      (∀ i ∈ accClasses G c S, ReachesIn G g (accClasses G c S) i S) →
      w ∈ DirectWitnesses G g T S → P g M ∧ IsTerminal G g S X := by
    intro g M ng reach wg
    obtain ⟨eq, mg⟩ := short_same_access mx ng reach
    exact ⟨closed g M mg eq wg,
      three_term (by rw [eq]; exact hX) (by rw [eq]; exact hT) xt (eq.trans shape) wg⟩
  have cost : ∑ x ∈ red.F.filter (fun x => 2 ≤ k x),
      P_val true b (k x) (ρ x) (degIn G (Bset G c S) x) ≤ 0 := by
    refine run_comparison_cost_ineq m fam pc hb (accCount_ge_two m mx) cl term true k ρ best red ℋ
      (Finset.Subset.refl _) (colorClass c) Req ?_ (fun _ _ _ hz _ => hz) ?_ ?_ ?_ ?_ ?_
    · intro v H ok
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp ok.2.2.2.2.1
      exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1,
        ⟨p, (mem_N_in.mp (show p ∈ N_in G (colorClass c H) v by rw [hp]; exact Finset.mem_singleton_self p)).2, hp⟩,
        three_exit m mx cl ha hT hX xt shape hw ok.1 ok.2.2.1 (miss v H ok) ok.2.1 ok.2.2.2.2.2⟩
    · intro v H ok he ar g M ng other cur _
      exact finish g M ng (ar.hs.acc_reach_iS other cur)
        (three_keep m mx cl hT xt xs hw (miss v H ok) ar.hs (fun Y h => other Y (Finset.mem_erase.mp h).2) cur)
    · intro v H ok he ar _
      exact three_survive m mx cl shape hT hw (miss v H ok) ar.hs
    · intro v H ok he ar u z g M _ hu hz imm solo ng other cur swap _ _
      have surv := three_survive m mx cl shape hT hw (miss v H ok) ar.hs
      exact finish g M ng (surv z u hz imm hu solo g other cur swap)
        (three_keep m mx cl hT xt xs hw (miss v H ok) ar.hs other cur)
    · intro x hx hk pos v hv
      have vb := (mem_N_in.mp hv).2
      have vx := (mem_N_in.mp hv).1.symm
      have xx := red.hF_X hx
      have hd := short_double m mx cl term xx vb vx (small v vb x xx) pos
      have sp := short_sum_pos (k := k) hb xx vx hx hk pos
      by_cases test : pass v
      · refine short_requests (ℋ := ℋ) term.1 (Finset.Subset.refl _) vb hd hk ?_ ?_ (Req v)
          (fun H hH one => ⟨vb, hH, hd, sp, one, fun _ => test⟩)
        · unfold ρ; split <;> omega
        · have card := Finset.card_erase_add_one term.1
          change ℋ.card + 1 = accCount G c S at card
          have ore := m.hadm.1 v x vx
          have ab := accCount_add_inaccCount G c S
          have eq := ke x
          omega
      have f := fail v vb hd test
      have xw : x ∈ DirectWitnesses G c X T := by
        rw [← f.2.2.1]
        exact mem_N_in.mpr ⟨vx, xx⟩
      have xd : x ∈ D := by
        unfold D
        split
        · exact xw
        · rename_i h
          exact (h ⟨v, vb, hd, test⟩).elim
      have one : (N_in G (colorClass c S) v).card = 1 := by
        have dx := (f.2.2.2 x xw).1
        have ore := m.hadm.1 v x vx
        have ab := accCount_add_inaccCount G c S
        have eq := ke x
        have ts := (Finset.mem_erase.mp hT).1
        have sum := short_degree_sum G c S v
        rw [shape, Finset.sum_insert (show S ∉ ({T, X} : Finset (Fin r)) from fun h =>
          (Finset.mem_insert.mp h).elim ts.symm (fun e => xs.symm (Finset.mem_singleton.mp e))),
          Finset.sum_pair xt.symm] at sum
        have p : 1 ≤ (N_in G (colorClass c S) v).card :=
          (meets_iff_degIn_pos G _ _).mp (Bset_meets_acc vb (mem_accClasses_self G c S))
        have q : 1 ≤ (N_in G (colorClass c T) v).card :=
          (meets_iff_degIn_pos G _ _).mp (Bset_meets_acc vb (Finset.mem_erase.mp hT).2)
        omega
      have sm : S ∈ ℋ := Finset.mem_erase.mpr ⟨xs.symm, mem_accClasses_self G c S⟩
      constructor
      · intro _
        have rh : ρ x = 2 * 1 := by simp only [ρ, xd, ↓reduceIte, mul_one]
        rw [rh]
        apply Nat.mul_le_mul_left
        refine Finset.card_pos.mpr ⟨S, ?_⟩
        exact (@Finset.mem_filter _ (Req v) (fun a => Classical.propDecidable (Req v a)) ℋ S).mpr
          ⟨sm, vb, sm, hd, sp, one, fun st => ((Finset.mem_erase.mp hT).1 st.symm).elim⟩
      · intro ht
        rw [f.1] at ht
        omega
    · intro x _ _ _
      apply short_helper_bound (X := X) (ℋ := ℋ) (Finset.Subset.refl _)
      rw [ke]; omega
  refine surplus_deficient_contradiction true red.F k (fun x => degIn G (Bset G c S) x) ρ
    red.hsurplus_int cost ?_ (short_slack (mode := true) hb red.F D k
      (fun x => degIn G (Bset G c S) x) ρ ?_ (fun _ hx => by simp only [ρ, hx, ↓reduceIte]) ?_)
  · intro x _ hk
    rw [ke] at hk
    exact (degIn_le_degree G _ x).trans (by omega)
  · unfold D; split
    · rename_i h
      obtain ⟨v, hv, hd, np⟩ := h
      exact (fail v hv hd np).2.1.le
    simp
  · intro x hx
    have rh : ρ x = 2 := by simp only [ρ, hx, ↓reduceIte]
    unfold D at hx; split at hx
    · rename_i h
      obtain ⟨v, hv, hd, np⟩ := h
      have p := (fail v hv hd np).2.2.2 x hx
      exact ⟨p.2, Or.inl ⟨rfl, p.1, rh⟩⟩
    exact (Finset.notMem_empty _ hx).elim

end Three

/-- **Lemma 12.1 (`lemma_three`)**: If `a = 3`, no open coloring has a direct witness to `iS`
of degree `2b + 2`! -/
theorem lemma_three (hmin : IsMinCounterexample r s G)
    {c₀ : V → Fin r} {iS iL T : Fin r}
    (hopen₀ : KKOre.Reserve.IsOpenColoring G r s c₀ iS iL)
    (ha3 : accCount G c₀ iS = 3)
    (hT : T ∈ (accClasses G c₀ iS).erase iS)
    {w : V} (hw : w ∈ DirectWitnesses G c₀ T iS) :
    G.degree w ≠ 2 * inaccCount G c₀ iS + 2 := by
  intro hw_deg
  let acc₀ := accClasses G c₀ iS
  let b := inaccCount G c₀ iS
  have hb2 : 2 ≤ b := inaccCount_ge_two hmin hopen₀.1.1
  have hTacc : T ∈ acc₀ := (Finset.mem_erase.mp hT).2
  have hcard_er : ((acc₀.erase iS).erase T).card = 1 := by
    have card : acc₀.card = 3 := ha3
    have ht : T ∈ acc₀.erase iS := hT
    have hs : iS ∈ acc₀ := mem_accClasses_self G c₀ iS
    rw [Finset.card_erase_of_mem ht, Finset.card_erase_of_mem hs]
    omega
  obtain ⟨X, hX_eq_s⟩ := Finset.card_eq_one.mp hcard_er
  have hX_mem_er : X ∈ (acc₀.erase iS).erase T := by rw [hX_eq_s]; exact Finset.mem_singleton_self X
  have hXT : X ≠ T := (Finset.mem_erase.mp hX_mem_er).1
  have hXS : X ≠ iS := (Finset.mem_erase.mp (Finset.mem_erase.mp hX_mem_er).2).1
  have hacc0_eq : acc₀ = {iS, T, X} := by
    have hs : iS ∈ acc₀ := mem_accClasses_self G c₀ iS
    have ht : T ∈ acc₀.erase iS := hT
    rw [← Finset.insert_erase hs, ← Finset.insert_erase ht, hX_eq_s]
  have term : ∀ c, accClasses G c iS = acc₀ →
      w ∈ DirectWitnesses G c T iS → IsTerminal G c iS X := by
    intro c eq wc
    exact three_term (by rw [eq]; exact (Finset.mem_erase.mp hX_mem_er).2)
      (by rw [eq]; exact hT) hXT (eq.trans hacc0_eq) wc
  let P_three : (V → Fin r) → Fin r → Prop := fun c iL' =>
    HasMaxAccess G r s c iS iL' ∧ accClasses G c iS = acc₀ ∧ w ∈ DirectWitnesses G c T iS
  have hfam : CleanFamily G r s iS X P_three := by
    refine ⟨⟨c₀, iL, hopen₀.1, rfl, hw⟩,
      fun c _ hc => ⟨hc.1, Or.inr ⟨accCount_ge_two hmin hc.1, term c hc.2.1 hc.2.2⟩⟩, ?_⟩
    intro c iL' c' iL'' hc hnear' hexch
    have target : IsTargetClass G c iS X :=
      Or.inr ⟨accCount_ge_two hmin hc.1, term c hc.2.1 hc.2.2⟩
    obtain ⟨eq, mx, _⟩ := LocalCount.exchange_access hc.1 target hnear' hexch
    have hT_eq : colorClass c' T = colorClass c T :=
      hexch.1 T (Finset.mem_erase.mpr ⟨hXT.symm, hc.2.1.symm ▸ hTacc⟩)
    have hS_eq : colorClass c' iS = colorClass c iS :=
      hexch.1 iS (Finset.mem_erase.mpr ⟨hXS.symm, mem_accClasses_self G c iS⟩)
    have hw' : w ∈ DirectWitnesses G c' T iS := by
      unfold DirectWitnesses; rw [hT_eq, hS_eq]; exact hc.2.2
    exact ⟨mx, eq.trans hc.2.1, hw'⟩
  let k_of : V → ℕ := fun x => G.degree x - 2 * b + 1
  let f : V → ℕ → ℚ := fun x D => costFn true b (k_of x) D
  have hf_all : ∀ c iL', P_three c iL' → IsCostFn (inaccCount G c iS) f := fun c iL' hc => by
    have hb_eq : inaccCount G c iS = b :=
      congrArg (fun A : Finset (Fin r) => (Finset.univ \ A).card) hc.2.1
    rw [hb_eq]
    exact ⟨fun _ D => costFn_nonneg true hb2 D, fun _ _ _ h => costFn_mono true hb2 h,
      fun _ _ h => costFn_eq_zero_of_le_b_add_one true hb2 h⟩
  obtain ⟨c₁, iL₁, hP₁, hmin_phi, hmax_lg, _, hclean₁, hno_lg₁⟩ :=
    exists_clean_minimizer hmin P_three hfam
      (fun _ _ hc => inaccCount_ge_two hmin hc.1.1) f hf_all
  have eq := hP₁.2.1
  have hb₁ : inaccCount G c₁ iS = b :=
    congrArg (fun A : Finset (Fin r) => (Finset.univ \ A).card) eq
  have ha₁ : accCount G c₁ iS = 3 := (congrArg Finset.card eq).trans ha3
  obtain ⟨_, ⟨red⟩⟩ := exists_exhaustive_reduction hmin hfam (inaccCount_ge_two hmin hP₁.1.1)
    f (hf_all c₁ iL₁ hP₁) hP₁ hmin_phi hmax_lg hclean₁ hno_lg₁
  refine three_compare hmin hfam hP₁ hP₁.1 hclean₁
    (fun _ _ mx e wc => ⟨mx, e.trans eq, wc⟩) ha₁
    (by rw [eq]; exact hT) (by rw [eq]; exact (Finset.mem_erase.mp hX_mem_er).2)
    hXT (eq.trans hacc0_eq) hP₁.2.2 (by rw [hb₁]; exact hw_deg) hno_lg₁ red k_of
    (fun x => congrArg (fun n => G.degree x - 2 * n + 1) hb₁.symm) ?_
  rw [hb₁]
  exact hmin_phi

end LemmaThree


/-! ## Part 3: Lemma 12.2 (`shift`) — All-Hit and Single-Available Paired Constructions -/

section LemmaShift
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ}

/-- Immediate corollary of `lemma_three` + `shift_sole_donor_to_open` + `sole_donor_witnesses`:
at `a = 3`, EVERY maximum-access near coloring is automatically OPEN! -/
theorem isOpen_of_accCount_eq_three (hmin : IsMinCounterexample r s G)
    {c : V → Fin r} {iS iL : Fin r}
    (hmax : HasMaxAccess G r s c iS iL) (ha3 : accCount G c iS = 3) :
    KKOre.Reserve.IsOpenColoring G r s c iS iL := by
  by_contra hnot
  rcases shift_sole_donor_to_open hmin hmax hnot with
    ⟨_, P, hP, hsole, w_P, hwP, hopen', hacc', _, hb', hoth'⟩
  have hPS : P ≠ iS := (Finset.mem_erase.mp hP).1
  have hcard1 : (((accClasses G c iS).erase iS).erase P).card = 1 := by
    have h1 := Finset.card_erase_add_one (mem_accClasses_self G c iS)
    have h2 := Finset.card_erase_add_one hP
    unfold accCount at ha3; omega
  obtain ⟨Z, hZ_eq⟩ := Finset.card_eq_one.mp hcard1
  have hZ : Z ∈ ((accClasses G c iS).erase iS).erase P := by rw [hZ_eq]; exact Finset.mem_singleton_self Z
  have hZP : Z ≠ P := (Finset.mem_erase.mp hZ).1
  have hZS : Z ≠ iS := (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).1
  have hZacc : Z ∈ accClasses G c iS := (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2
  have h2 := sole_donor_witnesses hmin c iS iL P hmax (by omega) hP hsole Z hZ
  obtain ⟨wZ, hwZ⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
  rcases Finset.mem_filter.mp hwZ with ⟨hwZ_dw, hwZ_deg⟩
  rcases shiftOne_colorClass_eq (Finset.mem_filter.mp hwP).1 hPS with ⟨hP_eq', _, _⟩
  have hwZ_dw' : wZ ∈ DirectWitnesses G (shiftOne c iS w_P) Z P := by
    refine Finset.mem_filter.mpr ⟨by rw [hoth' Z hZP hZS]; exact (Finset.mem_filter.mp hwZ_dw).1, ?_⟩
    intro q hq
    rw [hP_eq'] at hq
    exact (Finset.mem_filter.mp hwZ_dw).2 q (Finset.mem_erase.mp hq).2
  have ha3' : accCount G (shiftOne c iS w_P) P = 3 := by unfold accCount; rw [hacc']; exact ha3
  have hZ_er' : Z ∈ (accClasses G (shiftOne c iS w_P) P).erase P :=
    Finset.mem_erase.mpr ⟨hZP, hacc'.symm ▸ hZacc⟩
  have hne := lemma_three hmin hopen' ha3' hZ_er' hwZ_dw'
  rw [hb'] at hne
  exact hne hwZ_deg

/-- After moving the free witness, every remaining direct witness meets the payer.
Otherwise move it into the vacancy, return the free witness to its class if needed,
and use the second witness to leave a class the payer misses. -/
private lemma shifted_hit (m : IsMinCounterexample r s G)
    {c : V → Fin r} {S L Y : Fin r} {v p q : V}
    (mx : HasMaxAccess G r s c S L) (cl : IsClean G c S)
    (hy : Y ∈ (accClasses G c S).erase S) (hv : v ∈ Bset G c S)
    (hp : p ∈ DirectWitnesses G c Y S) (hq : q ∈ DirectWitnesses G c Y S)
    (free : ∀ U ∈ (accClasses G c S).erase Y, Misses G (colorClass c U) p)
    (solo : N_in G (colorClass (shiftOne c S p) Y) v = {q})
    (U : Fin r) (hu : U ∈ (accClasses G c S).erase Y) :
    DirectWitnesses G (shiftOne c S p) U Y ⊆ N_in G (colorClass (shiftOne c S p) U) v := by
  let f := shiftOne c S p
  obtain ⟨ys, ya⟩ := Finset.mem_erase.mp hy
  obtain ⟨uy, ua⟩ := Finset.mem_erase.mp hu
  obtain ⟨py, pm⟩ := Finset.mem_filter.mp hp
  obtain ⟨qy, qm⟩ := Finset.mem_filter.mp hq
  have start : Reserve.Trial G s c S L c S := ⟨mx.1, mem_accClasses_self G c S, fun _ => Iff.rfl⟩
  have t : Reserve.Trial G s c S L f Y := trial_send m mx start ya (SingleClass.memC.mp py) pm
  have qf : q ∈ colorClass f Y :=
    (mem_N_in.mp (show q ∈ N_in G (colorClass f Y) v by rw [solo]; simp)).2
  have miss : Misses G (colorClass f S) q := by
    intro a ha e
    rw [shiftOne_colorClass_target c] at ha
    rcases Finset.mem_insert.mp ha with eq | old
    · subst a
      exact mx.1.2.1 q p e ((SingleClass.memC.mp qy).trans (SingleClass.memC.mp py).symm)
    exact qm a old e
  intro z hz
  obtain ⟨zu, zm⟩ := Finset.mem_filter.mp hz
  refine mem_N_in.mpr ⟨?_, zu⟩
  by_contra nv
  let g := shiftOne f Y z
  have tg : Reserve.Trial G s c S L g U := trial_send m mx t ua (SingleClass.memC.mp zu) zm
  have gy : colorClass g Y = insert z (colorClass f Y) := shiftOne_colorClass_target f
  have gu : colorClass g U = (colorClass f U).erase z := shiftOne_colorClass_source f uy
  obtain ⟨a, trial, ay, sub⟩ : ∃ a, Reserve.Trial G s c S L a S ∧
      colorClass a Y = insert z (colorClass f Y) ∧ colorClass a S ⊆ colorClass f S := by
    by_cases us : U = S
    · subst U
      exact ⟨g, tg, gy, by rw [gu]; exact Finset.erase_subset _ _⟩
    have gs : colorClass g S = colorClass f S :=
      shiftOne_colorClass_other f (SingleClass.memC.mp zu) (Ne.symm us) ys.symm
    have ps : p ∈ colorClass g S := by
      rw [gs, shiftOne_colorClass_target c]
      exact Finset.mem_insert_self _ _
    have fu : colorClass f U = colorClass c U :=
      shiftOne_colorClass_other c (SingleClass.memC.mp py) uy us
    have pu : Misses G (colorClass g U) p := by
      rw [gu, fu]
      exact fun a ha => free U hu a (Finset.mem_erase.mp ha).2
    refine ⟨shiftOne g U p, trial_send m mx tg (mem_accClasses_self G c S) (SingleClass.memC.mp ps) pu,
      (shiftOne_colorClass_other g (SingleClass.memC.mp ps) ys uy.symm).trans gy, ?_⟩
    rw [shiftOne_colorClass_source g (Ne.symm us), gs]
    exact Finset.erase_subset _ _
  have qa : q ∈ colorClass a Y := by rw [ay]; exact Finset.mem_insert_of_mem qf
  have last := trial_send m mx trial ya (SingleClass.memC.mp qa) (fun w hw => miss w (sub hw))
  apply trial_blocked m mx (inaccCount_ge_two m mx.1) cl last hv
  rw [shiftOne_colorClass_source a ys, ay]
  intro w hw e
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hw
  rcases Finset.mem_insert.mp mem with eq | old
  · subst w; exact nv e
  exact ne (LocalCount.solo_only solo old e)

/-- **Core Shift Step of Lemma 12.2 (`paired_of_one_free_witness`)**:
Given a clean open coloring `(c₁, iS, iL₁)`, a full class `Y` whose direct witnesses to `iS`
form `N_in G Y v = {w₁, w₂}` (with `w₁` FREE in `c₁`), `G.degree v = 2a - 1`, `|N_S(v)| = 1`,
and the openness condition (`a = 2` or some `Z ∈ (acc₀.erase iS).erase Y` has no degree-`2b + 2`
direct witness to `iS`), shifting `w₁ : Y → iS` yields a `KKOre.Reserve.IsPairedConfig`! -/
lemma paired_of_one_free_witness (hmin : IsMinCounterexample r s G)
    {c₁ : V → Fin r} {iS iL₁ Y : Fin r}
    (hopen₁ : KKOre.Reserve.IsOpenColoring G r s c₁ iS iL₁)
    (hclean₁ : IsClean G c₁ iS)
    (hY : Y ∈ (accClasses G c₁ iS).erase iS)
    {v : V} (hvB : v ∈ Bset G c₁ iS)
    (hdeg_v : G.degree v = 2 * accCount G c₁ iS - 1)
    (hwY_card : (DirectWitnesses G c₁ Y iS).card = 2)
    (hwY_N : N_in G (colorClass c₁ Y) v = DirectWitnesses G c₁ Y iS)
    {w₁ : V} (hw₁_dw : w₁ ∈ DirectWitnesses G c₁ Y iS)
    (hw₁_free : ∀ U ∈ (accClasses G c₁ iS).erase Y, Misses G (colorClass c₁ U) w₁)
    (hopen_after : accCount G c₁ iS = 2 ∨
      ∃ Z ∈ ((accClasses G c₁ iS).erase iS).erase Y,
        ∀ wZ ∈ DirectWitnesses G c₁ Z iS, G.degree wZ ≤ 2 * inaccCount G c₁ iS + 1) :
    ∃ c₂ iS₂ iL₂ y, KKOre.Reserve.IsPairedConfig G r s c₂ iS₂ iL₂ y := by
  let acc₀ := accClasses G c₁ iS
  let a := accCount G c₁ iS
  have hYS : Y ≠ iS := (Finset.mem_erase.mp hY).1
  have hYacc : Y ∈ acc₀ := (Finset.mem_erase.mp hY).2
  -- Extract the second witness `w₂` with `DirectWitnesses G c₁ Y iS = {w₁, w₂}`, `w₁ ≠ w₂`!
  have hcard_er : ((DirectWitnesses G c₁ Y iS).erase w₁).card = 1 := by
    have := Finset.card_erase_add_one hw₁_dw; omega
  obtain ⟨w₂, hw₂_s⟩ := Finset.card_eq_one.mp hcard_er
  have hw₂_er : w₂ ∈ (DirectWitnesses G c₁ Y iS).erase w₁ := by rw [hw₂_s]; exact Finset.mem_singleton_self w₂
  have hw21 : w₂ ≠ w₁ := (Finset.mem_erase.mp hw₂_er).1
  have hw₂_dw : w₂ ∈ DirectWitnesses G c₁ Y iS := (Finset.mem_erase.mp hw₂_er).2
  have hdw_eq : DirectWitnesses G c₁ Y iS = {w₁, w₂} := by
    rw [← Finset.insert_erase hw₁_dw, hw₂_s]
  have hw₁Y : w₁ ∈ colorClass c₁ Y := (Finset.mem_filter.mp hw₁_dw).1
  have hw₂Y : w₂ ∈ colorClass c₁ Y := (Finset.mem_filter.mp hw₂_dw).1
  have hvw₂ : G.Adj v w₂ := (mem_N_in.mp (show w₂ ∈ N_in G (colorClass c₁ Y) v by rw [hwY_N]; exact hw₂_dw)).1
  have hw₂_deg := short_witness_degree hmin hopen₁ hY hwY_card hw₂_dw
  -- Shift `w₁ : Y → iS`: `c₂ := shiftOne c₁ iS w₁`!
  let c₂ := shiftOne c₁ iS w₁
  rcases shiftOne_colorClass_eq hw₁Y hYS with ⟨hY_eq₂, hS_eq₂, hoth_eq₂⟩
  have hS_arc₂ : MoveArc G c₂ iS Y := shiftOne_moveArc_back hopen₁.1.1.2.1 hw₁Y hYS
  have hreach₂ : ∀ Z ∈ acc₀, ReachesIn G c₂ acc₀ Z Y := by
    intro Z hZ
    by_cases hZY : Z = Y
    · subst Z; exact reachesIn_refl hYacc
    · by_cases hZS : Z = iS
      · subst Z; exact reachesIn_step (mem_accClasses_self G c₁ iS) hYacc hS_arc₂
      · have hZ_er : Z ∈ acc₀.erase iS := Finset.mem_erase.mpr ⟨hZS, hZ⟩
        have h2 := open_witnesses hmin c₁ iS iL₁ Z hopen₁ hZ_er
        obtain ⟨wZ, hwZ⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
        have hwZ_dw := (Finset.mem_filter.mp hwZ).1
        have hwZ_c₂ : wZ ∈ colorClass c₂ Z := by rw [hoth_eq₂ Z hZY hZS]; exact (Finset.mem_filter.mp hwZ_dw).1
        have hwZ_miss₂ : Misses G (colorClass c₂ iS) wZ := by
          intro q hq hadj
          rw [hS_eq₂] at hq
          rcases Finset.mem_insert.mp hq with e | hqS
          · subst q; exact hw₁_free Z (Finset.mem_erase.mpr ⟨hZY, hZ⟩) wZ (Finset.mem_filter.mp hwZ_dw).1 hadj.symm
          · exact (Finset.mem_filter.mp hwZ_dw).2 q hqS hadj
        have hZ_arc₂ : MoveArc G c₂ Z iS := ⟨wZ, hZS, (Finset.mem_filter.mp hwZ_c₂).2, hwZ_miss₂⟩
        exact reachesIn_trans (reachesIn_step hZ (mem_accClasses_self G c₁ iS) hZ_arc₂)
          (reachesIn_step (mem_accClasses_self G c₁ iS) hYacc hS_arc₂)
  rcases shiftOne_maxAccess hmin.hfail hopen₁.1 hY hw₁_dw hreach₂ with ⟨hmax₂, hacc₂, hB₂, hb₂_eq⟩
  have ha₂_eq : accCount G c₂ Y = a := congrArg Finset.card hacc₂
  have hopen₂ : KKOre.Reserve.IsOpenColoring G r s c₂ Y iL₁ := by
    by_contra hnot_open
    have ha3 := (shift_sole_donor_to_open hmin hmax₂ hnot_open).1
    have hS_er₂ : iS ∈ (accClasses G c₂ Y).erase Y :=
      Finset.mem_erase.mpr ⟨hYS.symm, hacc₂.symm ▸ mem_accClasses_self G c₁ iS⟩
    have hsole₂ : ∀ U ∈ ((accClasses G c₂ Y).erase Y).erase iS, ¬ MoveArc G c₂ U Y := by
      intro U hU harc
      have hUS : U ≠ iS := (Finset.mem_erase.mp hU).1
      have hsub : ({iS, U} : Finset (Fin r)) ⊆ ((accClasses G c₂ Y).erase Y).filter (fun Z => MoveArc G c₂ Z Y) :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hS_er₂, hS_arc₂⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hU).2, harc⟩)⟩
      have hc2 := Finset.card_le_card hsub; rw [Finset.card_pair hUS.symm] at hc2
      exact hnot_open ⟨hmax₂, (min_le_left _ _).trans hc2⟩
    rcases hopen_after with ha2' | ⟨Z, hZ, hZ_deg⟩
    · rw [ha₂_eq] at ha3; change a = 2 at ha2'; omega
    · have hZY : Z ≠ Y := (Finset.mem_erase.mp hZ).1
      have hZS : Z ≠ iS := (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).1
      have hZacc : Z ∈ acc₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2
      have hZ_er₂ : Z ∈ ((accClasses G c₂ Y).erase Y).erase iS :=
        Finset.mem_erase.mpr ⟨hZS, Finset.mem_erase.mpr ⟨hZY, hacc₂.symm ▸ hZacc⟩⟩
      have h2 := sole_donor_witnesses hmin c₂ Y iL₁ iS hmax₂ ha3 hS_er₂ hsole₂ Z hZ_er₂
      obtain ⟨wZ, hwZ⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
      rcases Finset.mem_filter.mp hwZ with ⟨hwZ_dw₂, hwZ_deg⟩
      have hwZ_dw₁ : wZ ∈ DirectWitnesses G c₁ Z iS := by
        refine Finset.mem_filter.mpr ⟨by rw [← hoth_eq₂ Z hZY hZS]; exact (Finset.mem_filter.mp hwZ_dw₂).1, ?_⟩
        intro q hq
        apply (Finset.mem_filter.mp hwZ_dw₂).2 q
        rw [hS_eq₂]; exact Finset.mem_insert_of_mem hq
      have hle := hZ_deg wZ hwZ_dw₁
      rw [hb₂_eq] at hwZ_deg; omega
  have hY_v₂ : N_in G (colorClass c₂ Y) v = {w₂} := by
    ext q
    change q ∈ N_in G (colorClass (shiftOne c₁ iS w₁) Y) v ↔ q ∈ ({w₂} : Finset V)
    rw [mem_N_in, hY_eq₂, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hvq, hq1, hqY⟩
      have hmem : q ∈ N_in G (colorClass c₁ Y) v := mem_N_in.mpr ⟨hvq, hqY⟩
      rw [hwY_N, hdw_eq] at hmem
      rcases Finset.mem_insert.mp hmem with e | h2
      · exact (hq1 e).elim
      · exact Finset.mem_singleton.mp h2
    · intro e; subst q; exact ⟨hvw₂, hw21, hw₂Y⟩
  have hvB₂ : v ∈ Bset G c₂ Y := by rw [hB₂]; exact hvB
  have dh : G.degree v = 2 * accCount G c₂ Y - 1 := by rw [ha₂_eq]; exact hdeg_v
  have one : (N_in G (colorClass c₂ Y) v).card = 1 := by rw [hY_v₂, Finset.card_singleton]
  obtain ⟨_, _, hB_zero, exactU⟩ := short_tight hmin hopen₂ one.ge dh.le
    (fun U hu => shifted_hit hmin hopen₁.1 hclean₁ hY hvB hw₁_dw hw₂_dw hw₁_free hY_v₂ U
      (by rw [← hacc₂]; exact hu))
  have ha : ∀ q ∈ G.neighborFinset v, c₂ q ∈ accClasses G c₂ Y := by
    intro q hq
    by_contra hn
    have inB : q ∈ Bset G c₂ Y := LocalCount.memB.mpr hn
    have ne : 0 < degIn G (Bset G c₂ Y) v :=
      Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨(G.mem_neighborFinset v q).mp hq, inB⟩⟩
    exact (ne_of_gt ne) hB_zero
  refine ⟨c₂, Y, iL₁, v, hopen₂, hvB₂, fun q hq => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ha q hq⟩, fun q hq => ?_, one, exactU⟩
  have edge := (G.mem_neighborFinset v q).mp hq
  by_cases eq : c₂ q = Y
  · have qw := LocalCount.solo_only hY_v₂ (SingleClass.memC.mpr eq) edge
    rw [qw, hb₂_eq]; exact hw₂_deg
  have hu := Finset.mem_erase.mpr ⟨eq, ha q hq⟩
  apply short_witness_degree hmin hopen₂ hu (exactU _ hu).1
  rw [← (exactU _ hu).2]
  exact mem_N_in.mpr ⟨edge, SingleClass.memC.mpr rfl⟩

/-- **Lemma 12.2, Case 1 (`lemma_shift_all_hit`)**:
When `Avail(v) = ∅` in an open coloring `(c₀, iS, iL)` (so `G.degree v = 2a - 1`, `|N_S(v)| = 1`,
and `N_U(v) = DirectWitnesses G c₀ U iS` of size 2 for EVERY `U ∈ acc₀.erase iS`),
there exists a `KKOre.Reserve.IsPairedConfig`! -/
theorem lemma_shift_all_hit (hmin : IsMinCounterexample r s G)
    {c₀ : V → Fin r} {iS iL : Fin r}
    (hopen₀ : KKOre.Reserve.IsOpenColoring G r s c₀ iS iL)
    {v : V} (hvB : v ∈ Bset G c₀ iS)
    (hdeg_v : G.degree v = 2 * accCount G c₀ iS - 1)
    (hS1 : (N_in G (colorClass c₀ iS) v).card = 1)
    (hall_hit : ∀ U ∈ (accClasses G c₀ iS).erase iS,
      (DirectWitnesses G c₀ U iS).card = 2 ∧
      N_in G (colorClass c₀ U) v = DirectWitnesses G c₀ U iS) :
    ∃ c₂ iS₂ iL₂ y, KKOre.Reserve.IsPairedConfig G r s c₂ iS₂ iL₂ y := by
  let acc₀ := accClasses G c₀ iS
  let a := accCount G c₀ iS
  let 𝒢 := acc₀.erase iS
  have ha2 : 2 ≤ a := accCount_ge_two hmin hopen₀.1
  have h𝒢_card : 𝒢.card = a - 1 := Finset.card_erase_of_mem (mem_accClasses_self G c₀ iS)
  obtain ⟨Y, hY⟩ := Finset.card_pos.mp (show 0 < 𝒢.card by omega)
  have hsdiff : acc₀ \ 𝒢 = {iS} := by
    ext Z; simp only [𝒢, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hZ, hnot⟩; by_contra hne; exact hnot ⟨hne, hZ⟩
    · intro e; subst Z; exact ⟨mem_accClasses_self G c₀ iS, fun h => h.1 rfl⟩
  have hS_out : iS ∈ acc₀ \ 𝒢 := by rw [hsdiff]; exact Finset.mem_singleton_self _
  obtain ⟨c₁, iL₁, hP₁, hclean₁, hfree_card⟩ := lemma_witness_min hmin hopen₀.1
    (Finset.Subset.refl _) hS_out
    (fun Z hZ => by rw [hsdiff] at hZ; rw [Finset.mem_singleton.mp hZ]; exact reachesIn_refl hS_out)
    (fun _ _ _ _ Z hZ => by rw [hsdiff] at hZ; simp at hZ)
    hY (some v)
    (fun y hy => by
      cases hy
      refine ⟨hvB, ?_, hdeg_v⟩
      have hsub : DirectWitnesses G c₀ Y iS ⊆ N_in G (DirectWitnesses G c₀ Y iS) v := fun w hw =>
        mem_N_in.mpr ⟨(mem_N_in.mp (show w ∈ N_in G (colorClass c₀ Y) v by rw [(hall_hit Y hY).2]; exact hw)).1, hw⟩
      exact (hall_hit Y hY).1.symm.le.trans (Finset.card_le_card hsub))
    (fun c' iL' hc' U hU => by
      have hopen' : KKOre.Reserve.IsOpenColoring G r s c' iS iL' :=
        KKOre.Reserve.all_direct hc'.1 (fun Z hZ =>
          KKOre.Reserve.direct_arc (Finset.mem_erase.mp hZ).1 (by
            have hZ' : Z ∈ 𝒢 := by rw [hc'.2.1] at hZ; exact hZ
            change 0 < (DirectWitnesses G c' Z iS).card
            rw [hc'.2.2.2.2.1 Z hZ', (hall_hit Z hZ').1]
            exact (by decide : 0 < 2)))
      exact isTerminal_of_open_coloring hmin hc'.1 hopen'.2 (hc'.2.1.symm ▸ hU))
  have hacc₁ : accClasses G c₁ iS = acc₀ := hP₁.2.1
  have ha₁ : accCount G c₁ iS = a := congrArg Finset.card hacc₁
  have hopen₁ : KKOre.Reserve.IsOpenColoring G r s c₁ iS iL₁ :=
    KKOre.Reserve.all_direct hP₁.1 (fun Z hZ =>
      KKOre.Reserve.direct_arc (Finset.mem_erase.mp hZ).1 (by
        have hZ' : Z ∈ 𝒢 := by rw [hacc₁] at hZ; exact hZ
        change 0 < (DirectWitnesses G c₁ Z iS).card
        rw [hP₁.2.2.2.2.1 Z hZ', (hall_hit Z hZ').1]
        exact (by decide : 0 < 2)))
  have hvB₁ : v ∈ Bset G c₁ iS := hP₁.2.2.2.2.2 v rfl
  have one : (N_in G (colorClass c₁ iS) v).card = 1 := by rw [hP₁.2.2.1 iS hS_out]; exact hS1
  have deg : G.degree v = 2 * accCount G c₁ iS - 1 := by rw [ha₁]; exact hdeg_v
  have hit : ∀ U ∈ (accClasses G c₁ iS).erase iS,
      DirectWitnesses G c₁ U iS ⊆ N_in G (colorClass c₁ U) v := by
    intro U hU w hw
    rw [hacc₁] at hU
    refine mem_N_in.mpr ⟨?_, (Finset.mem_filter.mp hw).1⟩
    rw [hP₁.2.2.2.2.1 U hU, ← (hall_hit U hU).2] at hw
    exact (mem_N_in.mp hw).1
  have pairs := (short_tight hmin hopen₁ one.ge deg.le hit).2.2.2
  have hy : Y ∈ (accClasses G c₁ iS).erase iS := by rw [hacc₁]; exact hY
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hfree_card)
  rcases Finset.mem_filter.mp hw₁ with ⟨hw₁_dw, _, hw₁_miss_𝒢⟩
  refine paired_of_one_free_witness hmin hopen₁ hclean₁ hy hvB₁ deg
    (pairs Y hy).1 (pairs Y hy).2 hw₁_dw ?_ ?_
  · intro U hU
    by_cases hUS : U = iS
    · subst U; exact (Finset.mem_filter.mp hw₁_dw).2
    · rw [hacc₁] at hU
      exact hw₁_miss_𝒢 U (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hU).1,
        Finset.mem_erase.mpr ⟨hUS, (Finset.mem_erase.mp hU).2⟩⟩)
  · by_cases ha_eq2 : a = 2
    · exact Or.inl (ha₁.trans ha_eq2)
    · right
      have hpos : 0 < (𝒢.erase Y).card := by
        have := Finset.card_erase_add_one hY; omega
      obtain ⟨Z, hZ⟩ := Finset.card_pos.mp hpos
      have hz : Z ∈ (accClasses G c₁ iS).erase iS := by rw [hacc₁]; exact (Finset.mem_erase.mp hZ).2
      exact ⟨Z, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hZ).1, hz⟩,
        fun _ hw => (short_witness_degree hmin hopen₁ hz (pairs Z hz).1 hw).le⟩

section Preserve

variable {c g : V → Fin r} {S X H L M : Fin r} {v y z u : V}
  {he : HelperExitData G c S X H v}

lemma short_survive (m : IsMinCounterexample r s G)
    (op : Reserve.IsOpenColoring G r s c S L) (cl : IsClean G c S)
    (hs : HelperState G c S X H v he) : hs.SurvivesXSwap := by
  refine survivesXSwap_of_terminal_or_outside hs m op.1 (inaccCount_ge_two m op.1.1)
    (accCount_ge_two m op.1) cl (fun U hU => ?_)
  by_cases us : U = S
  · subst U; exact Or.inr (Or.inl (reachesIn_refl hU))
  exact Or.inl (isTerminal_of_open_coloring m op.1 op.2
    (Finset.mem_erase.mpr ⟨us, (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2⟩))

lemma short_stays (hs : HelperState G c S X H v he) (hy : y ∈ Bset G c S)
    (hx : X ∈ accClasses G c S) (two : (N_in G (colorClass c X) y).card = 2)
    (ne : y ≠ v) : y ∈ hs.Dcur := by
  refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hy, fun h => ?_⟩))
  have solo := (hs.hIn_solo_or_v y h).resolve_left ne
  have one := solo X (Finset.mem_erase.mpr ⟨he.hH_ne_X.symm, hx⟩)
  omega

lemma short_change (hx : X ∈ (accClasses G c S).erase S)
    (hu : u ∈ Bset G c S) (imm : ¬ IsMovable G c S z)
    (swap : colorClass g X = insert u ((colorClass c X).erase z)) :
    DirectWitnesses G c X S ⊆ colorClass g X ∧
    ∀ a ∈ colorClass g X, a ∈ colorClass c X ∨ a ∈ Bset G c S := by
  rw [swap]
  constructor
  · intro w hw
    have ne : w ≠ z := by
      intro e
      subst w
      exact imm (Reserve.witness_movable hx hw)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne, (Finset.mem_filter.mp hw).1⟩)
  · intro a ha
    rcases Finset.mem_insert.mp ha with e | h
    · subst a; exact Or.inr hu
    exact Or.inl (Finset.mem_erase.mp h).2

lemma short_witnesses (hs : HelperState G c S X H v he) (ne : H ≠ S)
    (cur : colorClass g H = hs.Hcur) (same : colorClass g S = colorClass c S)
    (other : ∀ Y ∈ ((accClasses G c S).erase H).erase X, colorClass g Y = colorClass c Y)
    (keep : DirectWitnesses G c X S ⊆ colorClass g X)
    (add : ∀ a ∈ colorClass g X, a ∈ colorClass c X ∨ a ∈ Bset G c S) :
    ∀ U ∈ (accClasses G c S).erase S, DirectWitnesses G g U S = DirectWitnesses G c U S := by
  intro U hU
  have stable : DirectWitnesses G c U S ⊆ colorClass g U ∧
      ∀ a ∈ colorClass g U, a ∈ colorClass c U ∨ a ∈ Bset G c S := by
    by_cases uh : U = H
    · subst U
      rw [cur]
      constructor
      · intro w hw
        refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, fun ho => ?_⟩))
        exact (not_meets_iff_misses G _ _).mpr (Finset.mem_filter.mp hw).2
          (hs.hOut_immov w ho S (Finset.mem_erase.mpr ⟨ne.symm, mem_accClasses_self G c S⟩))
      · intro a ha
        exact (Finset.mem_union.mp ha).imp (fun h => (Finset.mem_sdiff.mp h).1) (fun h => hs.hIn_sub h)
    by_cases ux : U = X
    · subst U; exact ⟨keep, add⟩
    rw [other U (Finset.mem_erase.mpr ⟨ux, Finset.mem_erase.mpr ⟨uh, (Finset.mem_erase.mp hU).2⟩⟩)]
    exact ⟨Finset.filter_subset _ _, fun _ h => Or.inl h⟩
  unfold DirectWitnesses
  rw [same]
  apply Finset.Subset.antisymm
  · intro w hw
    obtain ⟨wg, miss⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(stable.2 w wg).resolve_right (fun wb =>
      (not_meets_iff_misses G _ _).mpr miss (Bset_meets_acc wb (mem_accClasses_self G c S))), miss⟩
  · intro w hw
    exact Finset.mem_filter.mpr ⟨stable.1 hw, (Finset.mem_filter.mp hw).2⟩

lemma short_direct_open (m : IsMinCounterexample r s G)
    (op : Reserve.IsOpenColoring G r s c S L) (ng : IsNearColoring G r s g S M)
    (dw : ∀ U ∈ (accClasses G c S).erase S, DirectWitnesses G g U S = DirectWitnesses G c U S) :
    accClasses G g S = accClasses G c S ∧ Reserve.IsOpenColoring G r s g S M := by
  have arcs : ∀ U ∈ (accClasses G c S).erase S, MoveArc G g U S := by
    intro U hu
    apply Reserve.direct_arc (Finset.mem_erase.mp hu).1
    change 0 < (DirectWitnesses G g U S).card
    rw [dw U hu]
    exact lt_of_lt_of_le (by decide : 0 < 2) (short_two m op hu)
  have reach : ∀ U ∈ accClasses G c S, ReachesIn G g (accClasses G c S) U S := by
    intro U hu
    by_cases e : U = S
    · subst U; exact reachesIn_refl hu
    exact reachesIn_step hu (mem_accClasses_self G c S) (arcs U (Finset.mem_erase.mpr ⟨e, hu⟩))
  obtain ⟨eq, mx⟩ := short_same_access op.1 ng reach
  exact ⟨eq, Reserve.all_direct mx (fun U hu => arcs U (by rw [eq] at hu; exact hu))⟩

end Preserve

section Avoid

variable {c : V → Fin r} {S X L : Fin r} {v : V}

private noncomputable def shortSkip (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin r) (S X : Fin r) (v x : V) : Finset V :=
  (N_in G (Bset G c S) v).filter (fun q => N_in G (colorClass c X) q = {x})

private lemma skip_bound (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (term : IsTerminal G c S X) (cl : IsClean G c S)
    (red : ReductionData G s c S X) (k : V → ℕ) (one : degIn G (Bset G c S) v ≤ 1) :
    ∑ x ∈ red.F.filter (fun x => 2 ≤ k x), (k x : ℚ) * ((shortSkip G c S X v x).card : ℚ) *
      lamFn false (inaccCount G c S) (k x) (degIn G (Bset G c S) x) < 1 / 2 := by
  let A := red.F.filter (fun x => 2 ≤ k x)
  let skip := shortSkip G c S X v
  let D := A.filter (fun x => (skip x).Nonempty)
  let f := fun x => (k x : ℚ) * ((skip x).card : ℚ) *
    lamFn false (inaccCount G c S) (k x) (degIn G (Bset G c S) x)
  have sub : D ⊆ A := Finset.filter_subset _ _
  have sum : ∑ x ∈ D, f x = ∑ x ∈ A, f x := by
    apply Finset.sum_subset sub
    intro x hx hn
    have empty : skip x = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun h => hn (Finset.mem_filter.mpr ⟨hx, h⟩))
    simp [f, empty]
  change ∑ x ∈ A, f x < 1 / 2
  rw [← sum]
  by_cases hD : D.Nonempty
  · obtain ⟨x, hx⟩ := hD
    obtain ⟨ha, q, hq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hqv, solo⟩ := Finset.mem_filter.mp hq
    have deq : D = {x} := by
      refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hx)
      intro y hy
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨hpv, sp⟩ := Finset.mem_filter.mp hp
      have e : p = q := Finset.card_le_one.mp one p hpv q hqv
      subst p
      have same : ({y} : Finset V) = {x} := sp.symm.trans solo
      rw [← same]; exact Finset.mem_singleton_self _
    have eq : (skip x).card = 1 := le_antisymm
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans one) (Finset.card_pos.mpr ⟨q, hq⟩)
    obtain ⟨hf, hk⟩ := Finset.mem_filter.mp ha
    have hb := inaccCount_ge_two m mx.1
    have imm : ¬ IsMovable G c S x := fun mov =>
      no_solo_of_terminal_movable m mx hb cl term (red.hF_X hf) mov q (mem_N_in.mp hqv).2 solo
    rw [deq, Finset.sum_singleton]
    dsimp only [f]
    rw [eq, Nat.cast_one, mul_one]
    exact k_mul_lamFn_lt_half hb hk (red.hF_unmarked_deg_le x hf imm)
  rw [Finset.not_nonempty_iff_eq_empty.mp hD, Finset.sum_empty]
  norm_num

private lemma free_of_surplus {c₁ : V → Fin r} {iS Y : Fin r}
    (hb2 : 2 ≤ inaccCount G c₁ iS) (hYS : Y ≠ iS)
    (red : ReductionData G s c₁ iS Y) (k_of : V → ℕ)
    (ke : ∀ x, k_of x = G.degree x - 2 * inaccCount G c₁ iS)
    (hsurp1 : (1 : ℤ) ≤ ∑ x ∈ red.F, ((degIn G (Bset G c₁ iS) x : ℤ) - 2 * (inaccCount G c₁ iS : ℤ)))
    (lt : ∑ x ∈ red.F.filter (fun x => 2 ≤ k_of x),
      P_val false (inaccCount G c₁ iS) (k_of x) (k_of x) (degIn G (Bset G c₁ iS) x) < 1 / 2) :
    ∃ w ∈ DirectWitnesses G c₁ Y iS,
      ∀ U ∈ (accClasses G c₁ iS).erase Y, Misses G (colorClass c₁ U) w := by
  let b := inaccCount G c₁ iS
  let Fact := red.F.filter (fun x => 2 ≤ k_of x)
  let Finact := red.F.filter (fun x => k_of x ≤ 1)
  have hpart : ∑ x ∈ red.F, ((degIn G (Bset G c₁ iS) x : ℚ) - 2 * (b : ℚ)) =
      (∑ x ∈ Fact, ((degIn G (Bset G c₁ iS) x : ℚ) - 2 * (b : ℚ))) +
      (∑ x ∈ Finact, ((degIn G (Bset G c₁ iS) x : ℚ) - 2 * (b : ℚ))) := by
    have h1 := Finset.sum_filter_add_sum_filter_not red.F (fun x => 2 ≤ k_of x)
      (fun x => (degIn G (Bset G c₁ iS) x : ℚ) - 2 * (b : ℚ))
    rw [← h1]; congr 2; ext x; simp only [Finset.mem_filter, Finact]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  have hact_lt : ∑ x ∈ Fact, ((degIn G (Bset G c₁ iS) x : ℚ) - 2 * (b : ℚ)) < 1 / 2 :=
    lt_of_le_of_lt (Finset.sum_le_sum (fun x hx => P_val_std_ge hb2 (Finset.mem_filter.mp hx).2)) lt
  have hsurp_q : (1 : ℚ) ≤ ∑ x ∈ red.F, ((degIn G (Bset G c₁ iS) x : ℚ) - 2 * (b : ℚ)) := by
    have hcast : ((1 : ℤ) : ℚ) ≤ ((∑ x ∈ red.F, ((degIn G (Bset G c₁ iS) x : ℤ) - 2 * (b : ℤ)) : ℤ) : ℚ) := by
      exact_mod_cast hsurp1
    simpa using hcast
  have hinact_pos : (0 : ℚ) < ∑ x ∈ Finact, ((degIn G (Bset G c₁ iS) x : ℚ) - 2 * (b : ℚ)) := by linarith only [hpart, hact_lt, hsurp_q]
  have hex_w₁ : ∃ w₁ ∈ Finact, (0 : ℚ) < (degIn G (Bset G c₁ iS) w₁ : ℚ) - 2 * (b : ℚ) := by
    by_contra hall
    push Not at hall
    exact (not_le_of_gt hinact_pos) (Finset.sum_nonpos hall)
  rcases hex_w₁ with ⟨w₁, hw₁_inact, hw₁_pos⟩
  have hw₁_F : w₁ ∈ red.F := (Finset.mem_filter.mp hw₁_inact).1
  have hw₁_k1 : k_of w₁ ≤ 1 := (Finset.mem_filter.mp hw₁_inact).2
  have hw₁_Y : w₁ ∈ colorClass c₁ Y := red.hF_X hw₁_F
  have hw₁_degB_ge : 2 * b + 1 ≤ degIn G (Bset G c₁ iS) w₁ := by
    by_contra hlt; push Not at hlt
    have hq : (degIn G (Bset G c₁ iS) w₁ : ℚ) ≤ 2 * (b : ℚ) := by exact_mod_cast (show degIn G (Bset G c₁ iS) w₁ ≤ 2 * b by omega)
    exact (not_le_of_gt (sub_pos.mp hw₁_pos)) hq
  have hw₁_deg_le : G.degree w₁ ≤ 2 * b + 1 := by
    have eq : k_of w₁ = G.degree w₁ - 2 * b := ke w₁
    omega
  have hw₁_deg_eq : G.degree w₁ = degIn G (Bset G c₁ iS) w₁ :=
    le_antisymm (hw₁_deg_le.trans hw₁_degB_ge) (degIn_le_degree G (Bset G c₁ iS) w₁)
  -- Since `G.degree w₁ = degIn G B₁ w₁`, ALL neighbors of `w₁` lie in `Bset G c₁ iS` → `w₁` is FREE!
  have hw₁_free : ∀ U ∈ (accClasses G c₁ iS).erase Y, Misses G (colorClass c₁ U) w₁ := by
    intro U hU q hq hadj
    have hsub : N_in G (Bset G c₁ iS) w₁ ⊆ G.neighborFinset w₁ := fun z hz => (G.mem_neighborFinset w₁ z).mpr (mem_N_in.mp hz).1
    have heq : N_in G (Bset G c₁ iS) w₁ = G.neighborFinset w₁ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hw₁_deg_eq.le)
    have hmem : q ∈ N_in G (Bset G c₁ iS) w₁ := by rw [heq]; exact (G.mem_neighborFinset w₁ q).mpr hadj
    exact LocalCount.memB.mp (mem_N_in.mp hmem).2 (by rw [SingleClass.memC.mp hq]; exact (Finset.mem_erase.mp hU).2)
  have hw₁_dw : w₁ ∈ DirectWitnesses G c₁ Y iS :=
    Finset.mem_filter.mpr ⟨hw₁_Y, hw₁_free iS (Finset.mem_erase.mpr ⟨hYS.symm, mem_accClasses_self G c₁ iS⟩)⟩
  exact ⟨w₁, hw₁_dw, hw₁_free⟩

lemma short_full_count (m : IsMinCounterexample r s G)
    (mx : HasMaxAccess G r s c S L) (term : IsTerminal G c S X) (cl : IsClean G c S)
    (k : V → ℕ) (ke : ∀ x, k x = G.degree x - 2 * inaccCount G c S)
    (F : Finset V) (sub : F ⊆ colorClass c X)
    {x : V} (hx : x ∈ F) (hk : 2 ≤ k x)
    (pos : 0 < lamFn false (inaccCount G c S) (k x) (degIn G (Bset G c S) x))
    (hv : v ∈ N_in G (Bset G c S) x)
    (small : N_in G (colorClass c X) v = {x} → ¬ IsLarge G r x)
    (req : Fin r → Prop)
    (ok : ∀ H ∈ ((accClasses G c S).erase S).erase X, 2 ≤ (N_in G (colorClass c X) v).card →
      (0 < ∑ z ∈ (N_in G (colorClass c X) v).filter (fun z => z ∈ F ∧ 2 ≤ k z),
        lamFn false (inaccCount G c S) (k z) (degIn G (Bset G c S) z)) →
      (N_in G (colorClass c H) v).card = 1 → req H) :
    (degIn G (Bset G c S) v = 0 →
      k x ≤ 2 * ((((accClasses G c S).erase S).erase X).filter req).card) ∧
    (1 ≤ degIn G (Bset G c S) v → k x ≤ ((((accClasses G c S).erase S).erase X).filter req).card) := by
  have vx := (mem_N_in.mp hv).1.symm
  have vb := (mem_N_in.mp hv).2
  have hd := short_double m mx cl term (sub hx) vb vx small pos
  have sp := short_sum_pos (k := k) (inaccCount_ge_two m mx.1) (sub hx) vx hx hk pos
  refine short_requests (ℋ := ((accClasses G c S).erase S).erase X) term.1 ?_ vb hd hk le_rfl ?_ req (fun H hh => ok H hh hd sp)
  · intro H hh
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hh).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).2⟩
  have h1 := Finset.card_erase_add_one (mem_accClasses_self G c S)
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨term.2.1, term.1⟩)
  have ore := m.hadm.1 v x vx
  have eq := ke x
  have ab := accCount_add_inaccCount G c S
  unfold accCount at ab ⊢
  omega

private lemma avoid_compare (m : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (fam : CleanFamilyAvoid G r s S X (some v) P) (pc : P c L)
    (op : Reserve.IsOpenColoring G r s c S L) (cl : IsClean G c S)
    (closed : ∀ g M, HasMaxAccess G r s g S M → accClasses G g S = accClasses G c S →
      colorClass g S = colorClass c S →
      (∀ U ∈ (accClasses G c S).erase S, DirectWitnesses G g U S = DirectWitnesses G c U S) →
      v ∈ Bset G g S → N_in G (colorClass g X) v = N_in G (colorClass c X) v → P g M)
    (ha : 4 ≤ accCount G c S) (hx : X ∈ (accClasses G c S).erase S)
    (hv : v ∈ Bset G c S) (dv : G.degree v = 2 * accCount G c S - 1)
    (two : (N_in G (colorClass c X) v).card = 2) (nv : N_in G (colorClass c X) v = DirectWitnesses G c X S)
    (one : degIn G (Bset G c S) v ≤ 1)
    (small : ∀ u ∈ Bset G c S, ¬ G.Adj u v → ∀ x ∈ colorClass c X,
      N_in G (colorClass c X) u = {x} → ¬ IsLarge G r x)
    (red : ReductionData G s c S X) (k : V → ℕ)
    (ke : ∀ x, k x = G.degree x - 2 * inaccCount G c S)
    (best : ∀ g M, P g M →
      Phi G (fun x d => costFn false (inaccCount G c S) (k x) d) c S X ≤
      Phi G (fun x d => costFn false (inaccCount G c S) (k x) d) g S X)
    (surp : (1 : ℤ) ≤ ∑ x ∈ red.F, ((degIn G (Bset G c S) x : ℤ) - 2 * (inaccCount G c S : ℤ))) :
    ∃ w ∈ DirectWitnesses G c X S,
      ∀ U ∈ (accClasses G c S).erase X, Misses G (colorClass c U) w := by
  have hb := inaccCount_ge_two m op.1.1
  have term := isTerminal_of_open_coloring m op.1 op.2 hx
  have ab := accCount_add_inaccCount G c S
  let ℋ := ((accClasses G c S).erase S).erase X
  have sub : ℋ ⊆ (accClasses G c S).erase X := fun _ hh =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hh).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).2⟩
  let req := fun (u : V) (H : Fin r) =>
    u ∈ Bset G c S ∧ H ∈ ℋ ∧ 2 ≤ (N_in G (colorClass c X) u).card ∧
    (0 < ∑ x ∈ (N_in G (colorClass c X) u).filter (fun x => x ∈ red.F ∧ 2 ≤ k x),
      lamFn false (inaccCount G c S) (k x) (degIn G (Bset G c S) x)) ∧
    (N_in G (colorClass c H) u).card = 1
  have never : ∀ H, ¬ req v H := by
    intro H ok
    apply (not_le_of_gt ok.2.2.2.1)
    refine Finset.sum_nonpos (fun x h => ?_)
    have ore := m.hadm.1 v x (mem_N_in.mp (Finset.mem_filter.mp h).1).1
    have hk := (Finset.mem_filter.mp h).2.2
    have eq := ke x
    exfalso; omega
  have finish : ∀ g M, IsNearColoring G r s g S M → colorClass g S = colorClass c S →
      (∀ U ∈ (accClasses G c S).erase S, DirectWitnesses G g U S = DirectWitnesses G c U S) →
      v ∈ Bset G g S → N_in G (colorClass g X) v = N_in G (colorClass c X) v →
      P g M ∧ IsTerminal G g S X := by
    intro g M ng same dw vb eq
    obtain ⟨acc, og⟩ := short_direct_open m op ng dw
    exact ⟨closed g M og.1 acc same dw vb eq, isTerminal_of_open_coloring m og.1 og.2 (by rw [acc]; exact hx)⟩
  refine free_of_surplus hb term.2.1 red k ke surp (lt_of_le_of_lt ?_ (skip_bound m op.1 term cl red k one))
  refine run_comparison_cost_ineq_avoid m fam pc hb (accCount_ge_two m op.1) cl term
    false k k (shortSkip G c S X v) best red ℋ sub (colorClass c) req
    ?_ (fun _ _ _ h _ => h) ?_ (fun _ _ _ _ ar _ => short_survive m op cl ar.hs) ?_ ?_ ?_ ?_
  · intro u H ok
    have hh := (Finset.mem_erase.mp ok.2.1).2
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp ok.2.2.2.2
    exact ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1,
      ⟨p, (mem_N_in.mp (show p ∈ N_in G (colorClass c H) u by rw [hp]; exact Finset.mem_singleton_self p)).2, hp⟩,
      ⟨HelperExitData.terminal ⟨(Finset.mem_erase.mp hh).2, (Finset.mem_erase.mp ok.2.1).1,
        (Finset.mem_erase.mp hh).1, isTerminal_of_open_coloring m op.1 op.2 hh, term⟩⟩⟩
  · intro u H ok he ar g M ng other cur pay
    have hs := (Finset.mem_erase.mp (Finset.mem_erase.mp ok.2.1).2).1
    have same := other S (Finset.mem_erase.mpr ⟨hs.symm, mem_accClasses_self G c S⟩)
    have gx := other X (Finset.mem_erase.mpr ⟨he.hH_ne_X.symm, term.1⟩)
    have dw := short_witnesses ar.hs hs cur same (fun Y hy => other Y (Finset.mem_erase.mp hy).2)
      (by rw [gx]; exact Finset.filter_subset _ _) (by rw [gx]; exact fun _ h => Or.inl h)
    apply finish g M ng same dw
    · rw [pay]
      exact short_stays ar.hs hv term.1 two (fun e => by subst u; exact never H ok)
    rw [gx]
  · intro u H ok he ar t z g M b2 tb reg _ imm solo ng other cur swap pay _
    have hs := (Finset.mem_erase.mp (Finset.mem_erase.mp ok.2.1).2).1
    have same := other S (Finset.mem_erase.mpr ⟨term.2.1.symm, Finset.mem_erase.mpr
      ⟨hs.symm, mem_accClasses_self G c S⟩⟩)
    obtain ⟨keep, add⟩ := short_change hx tb imm swap
    have dw := short_witnesses ar.hs hs cur same other keep add
    have ne : v ≠ t := by
      intro e; subst t
      have h := solo X (Finset.mem_erase.mpr ⟨he.hH_ne_X.symm, term.1⟩)
      omega
    apply finish g M ng same dw
    · rw [pay]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne, short_stays ar.hs hv term.1 two
        (fun e => by subst u; exact never H ok)⟩)
    have nt : ¬ G.Adj t v := by
      intro e
      have ore := m.hadm.1 t v e
      unfold IsRegular at reg
      omega
    ext w
    rw [mem_N_in, mem_N_in]
    constructor
    · rintro ⟨e, hw⟩
      rw [swap] at hw
      rcases Finset.mem_insert.mp hw with wt | old
      · subst w; exact (nt e.symm).elim
      exact ⟨e, (Finset.mem_erase.mp old).2⟩
    · rintro ⟨e, hw⟩
      exact ⟨e, keep (by rw [← nv]; exact mem_N_in.mpr ⟨e, hw⟩)⟩
  · intro x xf hk pos u hu
    obtain ⟨hn, ns⟩ := Finset.mem_sdiff.mp hu
    have ub := (mem_N_in.mp hn).2
    refine short_full_count m op.1 term cl k ke red.F red.hF_X xf hk pos hn ?_ (req u)
      (fun _ hh hd sp h => ⟨ub, hh, hd, sp, h⟩)
    intro solo
    exact small u ub (fun e => ns (Finset.mem_filter.mpr ⟨mem_N_in.mpr ⟨e.symm, ub⟩, solo⟩))
      x (red.hF_X xf) solo
  · intro x _ _ _
    apply short_helper_bound sub
    rw [ke]; omega
  · intro y eq
    cases eq
    exact ⟨hv, two.ge, never⟩

end Avoid

private def shiftFamily (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (c₀ : V → Fin r) (iS Y : Fin r) (v : V) (c : V → Fin r) (iL : Fin r) : Prop :=
  HasMaxAccess G r s c iS iL ∧
  accClasses G c iS = accClasses G c₀ iS ∧
  colorClass c iS = colorClass c₀ iS ∧
  (∀ U ∈ (accClasses G c₀ iS).erase iS, DirectWitnesses G c U iS = DirectWitnesses G c₀ U iS) ∧
  v ∈ Bset G c iS ∧
  N_in G (colorClass c Y) v = DirectWitnesses G c₀ Y iS

private lemma shift_family_clean (hmin : IsMinCounterexample r s G)
    {c₀ : V → Fin r} {iS iL Y : Fin r} {v : V}
    (hopen₀ : Reserve.IsOpenColoring G r s c₀ iS iL)
    (hY : Y ∈ (accClasses G c₀ iS).erase iS) (hvB : v ∈ Bset G c₀ iS)
    (hYv : N_in G (colorClass c₀ Y) v = DirectWitnesses G c₀ Y iS) :
    CleanFamilyAvoid G r s iS Y (some v) (shiftFamily G s c₀ iS Y v) ∧
    ∀ c iL', shiftFamily G s c₀ iS Y v c iL' → Reserve.IsOpenColoring G r s c iS iL' := by
  let acc₀ := accClasses G c₀ iS
  have hYS := (Finset.mem_erase.mp hY).1
  have hdw_pos₀ : ∀ U ∈ acc₀.erase iS, 0 < (DirectWitnesses G c₀ U iS).card := fun U hU => by
    exact lt_of_lt_of_le (by decide : 0 < 2) (short_two hmin hopen₀ hU)
  let P_shift := shiftFamily G s c₀ iS Y v
  have hopen_of_P : ∀ c iL', P_shift c iL' → KKOre.Reserve.IsOpenColoring G r s c iS iL' := fun c iL' hc =>
    KKOre.Reserve.all_direct hc.1 (fun U hU =>
      KKOre.Reserve.direct_arc (Finset.mem_erase.mp hU).1 (by
        have hU₀ : U ∈ acc₀.erase iS := by rw [hc.2.1] at hU; exact hU
        change 0 < (DirectWitnesses G c U iS).card
        rw [hc.2.2.2.1 U hU₀]; exact hdw_pos₀ U hU₀))
  have hP₀ : P_shift c₀ iL := ⟨hopen₀.1, rfl, rfl, fun _ _ => rfl, hvB, hYv⟩
  have hfam : CleanFamilyAvoid G r s iS Y (some v) P_shift := by
    refine ⟨⟨c₀, iL, hP₀⟩, fun c iL' hc =>
      ⟨hc.1, Or.inr ⟨accCount_ge_two hmin hc.1,
        isTerminal_of_open_coloring hmin hc.1 (hopen_of_P c iL' hc).2 (by rw [hc.2.1]; exact hY)⟩⟩, ?_⟩
    intro c iL' c' iL'' hc hnear' hexch
    have hS_eq : colorClass c' iS = colorClass c iS :=
      hexch.1.1 iS (Finset.mem_erase.mpr ⟨hYS.symm, mem_accClasses_self G c iS⟩)
    have hdw_eq' : ∀ U ∈ acc₀.erase iS, DirectWitnesses G c' U iS = DirectWitnesses G c₀ U iS := by
      intro U hU
      rw [← hc.2.2.2.1 U hU]
      by_cases hUY : U = Y
      · subst U
        ext w; simp only [DirectWitnesses, Finset.mem_filter, hS_eq]
        constructor
        · rintro ⟨hwY', hmiss⟩
          by_cases hwY : w ∈ colorClass c Y
          · exact ⟨hwY, hmiss⟩
          · exfalso
            have hwB := (hexch.1.2.2 w (Finset.mem_sdiff.mpr ⟨hwY', hwY⟩)).1
            rcases Bset_meets_acc hwB (mem_accClasses_self G c iS) with ⟨q, hqS, hwq⟩
            exact hmiss q hqS hwq
        · rintro ⟨hwY, hmiss⟩
          have hy : Y ∈ (accClasses G c iS).erase iS := by rw [hc.2.1]; exact hY
          exact ⟨hexch.1.2.1 w hwY (Reserve.witness_movable hy (Finset.mem_filter.mpr ⟨hwY, hmiss⟩)), hmiss⟩
      · have hU_eq : colorClass c' U = colorClass c U :=
          hexch.1.1 U (Finset.mem_erase.mpr ⟨hUY, by rw [hc.2.1]; exact (Finset.mem_erase.mp hU).2⟩)
        unfold DirectWitnesses; rw [hU_eq, hS_eq]
    have target : IsTargetClass G c iS Y := Or.inr ⟨accCount_ge_two hmin hc.1,
      isTerminal_of_open_coloring hmin hc.1 (hopen_of_P c iL' hc).2 (by rw [hc.2.1]; exact hY)⟩
    obtain ⟨eq, hmax', _⟩ := LocalCount.exchange_access hc.1 target hnear' hexch.1
    have hacc' : accClasses G c' iS = acc₀ := eq.trans hc.2.1
    have hvB' : v ∈ Bset G c' iS := by
      apply LocalCount.memB.mpr
      rw [hacc']
      intro hvAcc
      by_cases hcvY : c' v = Y
      · obtain ⟨w, hw₀⟩ := Finset.card_pos.mp (hdw_pos₀ Y hY)
        have hw_c' : w ∈ DirectWitnesses G c' Y iS := by rw [hdw_eq' Y hY]; exact hw₀
        rw [← hYv] at hw₀
        exact hnear'.2.1 v w (mem_N_in.mp hw₀).1
          (hcvY.trans (SingleClass.memC.mp (Finset.mem_filter.mp hw_c').1).symm)
      have acc : c' v ∈ accClasses G c iS := by rw [hc.2.1]; exact hvAcc
      have mem : v ∈ colorClass c (c' v) := by
        rw [← hexch.1.1 (c' v) (Finset.mem_erase.mpr ⟨hcvY, acc⟩)]
        exact SingleClass.memC.mpr rfl
      exact LocalCount.memB.mp hc.2.2.2.2.1 (by rw [SingleClass.memC.mp mem]; exact acc)
    have hNY' : N_in G (colorClass c' Y) v = DirectWitnesses G c₀ Y iS := by
      ext w; simp only [mem_N_in]
      constructor
      · rintro ⟨hvw, hwY'⟩
        by_cases hwY : w ∈ colorClass c Y
        · rw [← hc.2.2.2.2.2]; exact mem_N_in.mpr ⟨hvw, hwY⟩
        · exact False.elim (hexch.2 v rfl w (Finset.mem_sdiff.mpr ⟨hwY', hwY⟩) hvw.symm)
      · intro hw₀
        have hw_c' : w ∈ DirectWitnesses G c' Y iS := by rw [hdw_eq' Y hY]; exact hw₀
        rw [← hYv] at hw₀
        exact ⟨(mem_N_in.mp hw₀).1, (Finset.mem_filter.mp hw_c').1⟩
    exact ⟨hmax', hacc', hS_eq.trans hc.2.2.1, hdw_eq', hvB', hNY'⟩
  exact ⟨hfam, hopen_of_P⟩

/-- **Lemma 12.2, Case 2 (`lemma_shift_one_avail`)**:
At `a ≥ 4`, when `Avail(v) = {T}` and `v` doubles in `T` (so `G.degree v = 2a - 1`,
`|N_S(v)| = 1`, and `N_U(v) = DirectWitnesses G c₀ U iS` of size 2 for EVERY `U ∈ (acc₀.erase iS).erase T`),
picking any `Y ∈ (acc₀.erase iS).erase T` and minimizing over `P_shift` (`CleanFamilyAvoid (some v)`)
produces a free direct witness `w₁ ∈ DirectWitnesses G c₁ Y iS`, yielding a `KKOre.Reserve.IsPairedConfig`! -/
theorem lemma_shift_one_avail (hmin : IsMinCounterexample r s G)
    {c₀ : V → Fin r} {iS iL T : Fin r}
    (hopen₀ : KKOre.Reserve.IsOpenColoring G r s c₀ iS iL)
    (ha4 : 4 ≤ accCount G c₀ iS)
    (hT : T ∈ (accClasses G c₀ iS).erase iS)
    {v : V} (hvB : v ∈ Bset G c₀ iS)
    (hdeg_v : G.degree v = 2 * accCount G c₀ iS - 1)
    (hS1 : (N_in G (colorClass c₀ iS) v).card = 1)
    (hother_hit : ∀ U ∈ ((accClasses G c₀ iS).erase iS).erase T,
      (DirectWitnesses G c₀ U iS).card = 2 ∧
      N_in G (colorClass c₀ U) v = DirectWitnesses G c₀ U iS) :
    ∃ c₂ iS₂ iL₂ y, KKOre.Reserve.IsPairedConfig G r s c₂ iS₂ iL₂ y := by
  let acc₀ := accClasses G c₀ iS
  let a := accCount G c₀ iS
  let b := inaccCount G c₀ iS
  have hb2 : 2 ≤ b := inaccCount_ge_two hmin hopen₀.1.1
  have hr_eq : a + b = r := accCount_add_inaccCount G c₀ iS
  change 4 ≤ a at ha4
  change G.degree v = 2 * a - 1 at hdeg_v
  have hTacc : T ∈ acc₀ := (Finset.mem_erase.mp hT).2
  -- Pick `Y ∈ (acc₀.erase iS).erase T` (exists since `a ≥ 4` ⇒ `(acc₀.erase iS).erase T` has size `a - 2 ≥ 2`)!
  have hcard_erT : ((acc₀.erase iS).erase T).card = a - 2 := by
    have sum : (acc₀.erase iS).card + 1 = a :=
      Finset.card_erase_add_one (mem_accClasses_self G c₀ iS)
    have er : ((acc₀.erase iS).erase T).card + 1 = (acc₀.erase iS).card :=
      Finset.card_erase_add_one hT
    omega
  obtain ⟨Y, hY_erT⟩ := Finset.card_pos.mp (show 0 < ((acc₀.erase iS).erase T).card by omega)
  have hY : Y ∈ acc₀.erase iS := (Finset.mem_erase.mp hY_erT).2
  have hYS : Y ≠ iS := (Finset.mem_erase.mp hY).1
  let P_shift := shiftFamily G s c₀ iS Y v
  obtain ⟨hfam, hopen_of_P⟩ := shift_family_clean hmin hopen₀ hY hvB (hother_hit Y hY_erT).2
  -- Key helper: for EVERY `(c, iL')` in `P_shift`, `degIn G B v ≤ 1`!
  have hdegB_v_le1 : ∀ c iL', P_shift c iL' → degIn G (Bset G c iS) v ≤ 1 := by
    intro c iL' hc
    have hcle : (∑ U ∈ accClasses G c iS, (N_in G (colorClass c U) v).card) +
        degIn G (Bset G c iS) v = G.degree v := short_degree_sum G c iS v
    rw [hc.2.1, ← Finset.add_sum_erase _ _ (mem_accClasses_self G c₀ iS),
      ← Finset.add_sum_erase _ _ hT, hdeg_v] at hcle
    have hS_ge1 : (N_in G (colorClass c iS) v).card = 1 := by rw [hc.2.2.1]; exact hS1
    have hT_ge1 : 1 ≤ (N_in G (colorClass c T) v).card := by
      rcases Bset_meets_acc hc.2.2.2.2.1 (show T ∈ accClasses G c iS by rw [hc.2.1]; exact hTacc) with ⟨q, hqT, hvq⟩
      exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hvq, hqT⟩⟩
    have hrest_ge : 2 * (a - 2) ≤ ∑ U ∈ (acc₀.erase iS).erase T, (N_in G (colorClass c U) v).card := by
      calc 2 * (a - 2) = ∑ _U ∈ (acc₀.erase iS).erase T, 2 := by
            rw [Finset.sum_const, hcard_erT, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun U hU => by
            have hU_er : U ∈ acc₀.erase iS := (Finset.mem_erase.mp hU).2
            have hsub : DirectWitnesses G c U iS ⊆ N_in G (colorClass c U) v := fun w hw => by
              have hw₀ : w ∈ DirectWitnesses G c₀ U iS := by rw [← hc.2.2.2.1 U hU_er]; exact hw
              rw [← (hother_hit U hU).2] at hw₀
              exact mem_N_in.mpr ⟨(mem_N_in.mp hw₀).1, (Finset.mem_filter.mp hw).1⟩
            have hc2 : (DirectWitnesses G c U iS).card = 2 := by rw [hc.2.2.2.1 U hU_er]; exact (hother_hit U hU).1
            exact hc2.symm.le.trans (Finset.card_le_card hsub))
    have lower : 1 + (1 + 2 * (a - 2)) + degIn G (Bset G c iS) v ≤ 2 * a - 1 :=
      (Nat.add_le_add (Nat.add_le_add hS_ge1.ge (Nat.add_le_add hT_ge1 hrest_ge))
        (Nat.le_refl _)).trans hcle.le
    omega
  -- Minimize `Phi` with `k_of x = G.degree x - 2 * b`, `useMod = false`!
  let k_of : V → ℕ := fun x => G.degree x - 2 * b
  let f : V → ℕ → ℚ := fun x D => costFn false b (k_of x) D
  have hf_all : ∀ c iL', P_shift c iL' → IsCostFn (inaccCount G c iS) f := fun c iL' hc => by
    have hb_eq : inaccCount G c iS = b :=
      congrArg (fun A : Finset (Fin r) => (Finset.univ \ A).card) hc.2.1
    rw [hb_eq]
    exact ⟨fun _ D => costFn_nonneg false hb2 D, fun _ _ _ h => costFn_mono false hb2 h,
      fun _ _ h => costFn_eq_zero_of_le_b_add_one false hb2 h⟩
  obtain ⟨c₁, iL₁, hP₁, hmin_phi, hmax_lg, _, hclean₁, hno_lg₁⟩ :=
    exists_clean_minimizer_avoid hmin P_shift hfam
      (fun _ _ hc => inaccCount_ge_two hmin hc.1.1)
      f hf_all
      (fun c iL' hc v_f hvf_eq => by
        cases hvf_eq
        have hb_eq : inaccCount G c iS = b :=
          congrArg (fun A : Finset (Fin r) => (Finset.univ \ A).card) hc.2.1
        refine ⟨hc.2.2.2.2.1, hdegB_v_le1 c iL' hc, fun u huB huv => ?_, fun x hxY hx_immov hxv => ?_⟩
        · have hore := hmin.hadm.1 u v huv
          have ha_eq : accCount G c iS = a := congrArg Finset.card hc.2.1
          have sum := degIn_Aset_add_degIn_Bset G c iS u
          have low := degIn_Aset_ge_accCount huB
          rw [hb_eq]; omega
        · have hx_mem : x ∈ DirectWitnesses G c Y iS := by
            rw [hc.2.2.2.1 Y hY, ← hc.2.2.2.2.2]
            exact mem_N_in.mpr ⟨hxv.symm, hxY⟩
          exact hx_immov (Reserve.witness_movable (by rw [hc.2.1]; exact hY) hx_mem))
  have hacc₁ : accClasses G c₁ iS = acc₀ := hP₁.2.1
  have ha₁ : accCount G c₁ iS = a := congrArg Finset.card hacc₁
  have hb₁ : inaccCount G c₁ iS = b :=
    congrArg (fun A : Finset (Fin r) => (Finset.univ \ A).card) hacc₁
  have hopen₁ : KKOre.Reserve.IsOpenColoring G r s c₁ iS iL₁ := hopen_of_P c₁ iL₁ hP₁
  have hvB₁ : v ∈ Bset G c₁ iS := hP₁.2.2.2.2.1
  have hdegB_v1 : degIn G (Bset G c₁ iS) v ≤ 1 := hdegB_v_le1 c₁ iL₁ hP₁
  -- Pick `q₁ ∈ Bset G c₁ iS` covering the at-most-one neighbor of `v` in `Bset G c₁ iS`!
  let q₁ : V := if hne : (N_in G (Bset G c₁ iS) v).Nonempty then hne.choose else v
  have hq₁_B : q₁ ∈ Bset G c₁ iS := by
    dsimp only [q₁]; split_ifs with hne
    · exact (mem_N_in.mp hne.choose_spec).2
    · exact hvB₁
  have hq₁_only : ∀ p ∈ Bset G c₁ iS, G.Adj p v → p = q₁ := by
    intro p hpB hpv
    have hpN : p ∈ N_in G (Bset G c₁ iS) v := mem_N_in.mpr ⟨hpv.symm, hpB⟩
    have hne : (N_in G (Bset G c₁ iS) v).Nonempty := ⟨p, hpN⟩
    simp only [q₁, hne, ↓reduceDIte]
    exact Finset.card_le_one.mp hdegB_v1 p hpN hne.choose hne.choose_spec
  have small : ∀ u ∈ Bset G c₁ iS, ¬ G.Adj u v → ∀ x ∈ colorClass c₁ Y,
      N_in G (colorClass c₁ Y) u = {x} → ¬ IsLarge G r x :=
    fun u huB huv x hxY hsolo => hno_lg₁ u huB (fun _ e => by cases e; exact huv) x hxY hsolo
  obtain ⟨red, hsurp1⟩ := exists_exhaustive_reduction_avoid_one hmin hfam hYS
    (inaccCount_ge_two hmin hP₁.1.1) f (hf_all c₁ iL₁ hP₁) hP₁ hmin_phi hmax_lg hclean₁ small hq₁_B hq₁_only
  have hy : Y ∈ (accClasses G c₁ iS).erase iS := by rw [hacc₁]; exact hY
  have dy : G.degree v = 2 * accCount G c₁ iS - 1 := by rw [ha₁]; exact hdeg_v
  have nY : N_in G (colorClass c₁ Y) v = DirectWitnesses G c₁ Y iS :=
    hP₁.2.2.2.2.2.trans (hP₁.2.2.2.1 Y hY).symm
  have two : (DirectWitnesses G c₁ Y iS).card = 2 := by
    rw [hP₁.2.2.2.1 Y hY]; exact (hother_hit Y hY_erT).1
  have free : ∃ w ∈ DirectWitnesses G c₁ Y iS,
      ∀ U ∈ (accClasses G c₁ iS).erase Y, Misses G (colorClass c₁ U) w := by
    refine avoid_compare hmin hfam hP₁ hopen₁ hclean₁ ?_ (by rw [ha₁]; exact ha4) hy hvB₁ dy
      (by rw [nY]; exact two) nY hdegB_v1 small red k_of
      (fun x => congrArg (fun n => G.degree x - 2 * n) hb₁.symm) ?_ hsurp1
    · intro g M mx eq same dw vb ny
      refine ⟨mx, eq.trans hacc₁, same.trans hP₁.2.2.1, fun U hu => ?_, vb, ny.trans hP₁.2.2.2.2.2⟩
      exact (dw U (by rw [hacc₁]; exact hu)).trans (hP₁.2.2.2.1 U hu)
    · rw [hb₁]; exact hmin_phi
  obtain ⟨w₁, hw₁_dw, hw₁_free⟩ := free
  have hcard_erTY : (((acc₀.erase iS).erase T).erase Y).card = a - 3 := by
    have := Finset.card_erase_add_one hY_erT; omega
  obtain ⟨Z, hZ⟩ := Finset.card_pos.mp (show 0 < (((acc₀.erase iS).erase T).erase Y).card by omega)
  have hZY : Z ≠ Y := (Finset.mem_erase.mp hZ).1
  have hZ_erT : Z ∈ (acc₀.erase iS).erase T := (Finset.mem_erase.mp hZ).2
  have hZ_erS : Z ∈ acc₀.erase iS := (Finset.mem_erase.mp hZ_erT).2
  have hz : Z ∈ (accClasses G c₁ iS).erase iS := by rw [hacc₁]; exact hZ_erS
  refine paired_of_one_free_witness hmin hopen₁ hclean₁ hy hvB₁ dy two nY hw₁_dw hw₁_free
    (Or.inr ⟨Z, Finset.mem_erase.mpr ⟨hZY, hz⟩, fun _ hw => ?_⟩)
  exact (short_witness_degree hmin hopen₁ hz
    (by rw [hP₁.2.2.2.1 Z hZ_erS]; exact (hother_hit Z hZ_erT).1) hw).le

end LemmaShift


/-! ## Part 4: Proposition 12.3 (`exists_paired_config`) -/

section ExistsPairedConfig
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ}

section Available

variable {c g : V → Fin r} {S L X T H M : Fin r} {v x : V}

/-- Classes with a direct witness that misses the payer. -/
private noncomputable def available (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin r) (S : Fin r) (v : V) : Finset (Fin r) :=
  ((accClasses G c S).erase S).filter (fun U => ∃ w ∈ DirectWitnesses G c U S, ¬ G.Adj w v)

private def shortTest (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (S : Fin r) (v : V) : Prop :=
  (accCount G c S ≤ 3 ∧ (available G c S v).Nonempty) ∨ 2 ≤ (available G c S v).card

private lemma unavailable (hu : T ∈ (accClasses G c S).erase S) (hn : T ∉ available G c S v) :
    DirectWitnesses G c T S ⊆ N_in G (colorClass c T) v := by
  intro w hw
  have e : G.Adj w v := by
    by_contra ne
    exact hn (Finset.mem_filter.mpr ⟨hu, w, hw, ne⟩)
  exact mem_N_in.mpr ⟨e.symm, (Finset.mem_filter.mp hw).1⟩

private lemma failed_short_test (m : IsMinCounterexample r s G)
    (op : Reserve.IsOpenColoring G r s c S L)
    (no : ¬ ∃ g P M y, Reserve.IsPairedConfig G r s g P M y)
    (hv : v ∈ Bset G c S) (hd : G.degree v ≤ 2 * accCount G c S - 1)
    (fail : ¬ shortTest G c S v) :
    ∃ T ∈ (accClasses G c S).erase S, (N_in G (colorClass c T) v).card = 1 ∧
      ∀ U ∈ ((accClasses G c S).erase S).erase T,
        DirectWitnesses G c U S ⊆ N_in G (colorClass c U) v := by
  have hs := mem_accClasses_self G c S
  have one : 1 ≤ (N_in G (colorClass c S) v).card :=
    (meets_iff_degIn_pos G _ _).mp (Bset_meets_acc hv hs)
  have ne : (available G c S v).Nonempty := by
    by_contra empty
    obtain ⟨deg, ns, _, hit⟩ := short_tight m op one hd
      (fun U hu => unavailable hu (fun h => empty ⟨U, h⟩))
    exact no (lemma_shift_all_hit m op hv deg ns hit)
  have ha : 4 ≤ accCount G c S := by
    by_contra low
    exact fail (Or.inl ⟨by omega, ne⟩)
  have card : (available G c S v).card = 1 := by
    have pos := Finset.card_pos.mpr ne
    by_contra many; exact fail (Or.inr (by omega))
  obtain ⟨T, ht⟩ := Finset.card_eq_one.mp card
  have mem : T ∈ available G c S v := by rw [ht]; exact Finset.mem_singleton_self _
  have hT : T ∈ (accClasses G c S).erase S := (Finset.mem_filter.mp mem).1
  have hit : ∀ U ∈ ((accClasses G c S).erase S).erase T,
      DirectWitnesses G c U S ⊆ N_in G (colorClass c U) v := by
    intro U hu
    apply unavailable (Finset.mem_erase.mp hu).2
    rw [ht]; exact fun h => (Finset.mem_erase.mp hu).1 (Finset.mem_singleton.mp h)
  refine ⟨T, hT, ?_, hit⟩
  have pos : 1 ≤ (N_in G (colorClass c T) v).card :=
    (meets_iff_degIn_pos G _ _).mp (Bset_meets_acc hv (Finset.mem_erase.mp hT).2)
  by_contra notOne
  have lo : ∀ U ∈ ((accClasses G c S).erase S).erase T, 2 ≤ (N_in G (colorClass c U) v).card :=
    fun U hu => (short_two m op (Finset.mem_erase.mp hu).2).trans (Finset.card_le_card (hit U hu))
  have sum : (∑ U ∈ accClasses G c S, (N_in G (colorClass c U) v).card) +
        degIn G (Bset G c S) v = G.degree v := short_degree_sum G c S v
  rw [← Finset.add_sum_erase _ _ hs, ← Finset.add_sum_erase _ _ hT] at sum
  have h1 := Finset.card_erase_add_one hs
  have h2 := Finset.card_erase_add_one hT
  have lower := Finset.sum_le_sum lo
  rw [Finset.sum_const, smul_eq_mul] at lower
  unfold accCount at hd
  apply no
  refine lemma_shift_one_avail m op ha hT hv (by unfold accCount; omega) (by omega) (fun U hu => ?_)
  have le : (N_in G (colorClass c U) v).card ≤ 2 := by
    by_contra high
    have lt := Finset.sum_lt_sum lo ⟨U, hu, lt_of_not_ge high⟩
    rw [Finset.sum_const, smul_eq_mul] at lt
    omega
  have ge := short_two m op (Finset.mem_erase.mp hu).2
  exact ⟨le_antisymm ((Finset.card_le_card (hit U hu)).trans le) ge,
    (Finset.eq_of_subset_of_card_le (hit U hu) (le.trans ge)).symm⟩

/-- With one available class, the missing request can cost at most one unit
at each of the two direct witnesses of the target. -/
private lemma rare_requests (m : IsMinCounterexample r s G)
    (op : Reserve.IsOpenColoring G r s c S L)
    (no : ¬ ∃ g P M y, Reserve.IsPairedConfig G r s g P M y)
    (hX : X ∈ (accClasses G c S).erase S) (hx : x ∈ colorClass c X)
    (hv : v ∈ Bset G c S) (e : G.Adj v x) (hd : 2 ≤ (N_in G (colorClass c X) v).card)
    {k ρ : ℕ} (hk : 2 ≤ k) (ke : k = G.degree x - 2 * inaccCount G c S + 1)
    (hr : ρ ≤ k) (drop : (DirectWitnesses G c X S).card = 2 → x ∈ DirectWitnesses G c X S → ρ = 1)
    (fail : ¬ shortTest G c S v) (req : Fin r → Prop)
    (ok : ∀ H ∈ (accClasses G c S).erase X, H ≠ S → (N_in G (colorClass c H) v).card = 1 → req H) :
    (degIn G (Bset G c S) v = 0 → ρ ≤ 2 * (((accClasses G c S).erase X).filter req).card) ∧
    (1 ≤ degIn G (Bset G c S) v → ρ ≤ (((accClasses G c S).erase X).filter req).card) := by
  have ore := m.hadm.1 v x e
  have ab := accCount_add_inaccCount G c S
  obtain ⟨T, ht, one, hit⟩ := failed_short_test m op no hv (by omega) fail
  have xt : X ≠ T := by intro eq; subst T; omega
  have th := Finset.mem_erase.mpr ⟨xt.symm, (Finset.mem_erase.mp ht).2⟩
  have pos : 0 < (((accClasses G c S).erase X).filter req).card :=
    Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨th, ok T th (Finset.mem_erase.mp ht).1 one⟩⟩
  have xe := Finset.mem_erase.mpr ⟨xt, hX⟩
  have bound : (N_in G (colorClass c X) v).card + degIn G (Bset G c S) v + k ≤ 5 := by
    have hs := mem_accClasses_self G c S
    have ps : 1 ≤ (N_in G (colorClass c S) v).card :=
      (meets_iff_degIn_pos G _ _).mp (Bset_meets_acc hv hs)
    have lo : ∀ U ∈ (((accClasses G c S).erase S).erase T).erase X,
        2 ≤ (N_in G (colorClass c U) v).card := by
      intro U hu
      have ut := (Finset.mem_erase.mp hu).2
      exact (short_two m op (Finset.mem_erase.mp ut).2).trans (Finset.card_le_card (hit U ut))
    have lower := Finset.sum_le_sum lo
    rw [Finset.sum_const, smul_eq_mul] at lower
    have sum : (∑ U ∈ accClasses G c S, (N_in G (colorClass c U) v).card) +
        degIn G (Bset G c S) v = G.degree v := short_degree_sum G c S v
    rw [← Finset.add_sum_erase _ _ hs, ← Finset.add_sum_erase _ _ ht, ← Finset.add_sum_erase _ _ xe] at sum
    have h1 := Finset.card_erase_add_one hs
    have h2 := Finset.card_erase_add_one ht
    have h3 := Finset.card_erase_add_one xe
    unfold accCount at ab
    omega
  by_cases le : (N_in G (colorClass c X) v).card ≤ 2
  · have ge := short_two m op hX
    have count := le_antisymm ((Finset.card_le_card (hit X xe)).trans le) ge
    have eq := Finset.eq_of_subset_of_card_le (hit X xe) (le.trans ge)
    have rh := drop count (by rw [eq]; exact mem_N_in.mpr ⟨e, hx⟩)
    constructor <;> intro h <;> omega
  constructor <;> intro h <;> omega

private lemma available_finish (m : IsMinCounterexample r s G)
    (op : Reserve.IsOpenColoring G r s c S L) (cl : IsClean G c S)
    (hX : X ∈ (accClasses G c S).erase S)
    (test : H = S → shortTest G c S v)
    {he : HelperExitData G c S X H v} (hs : HelperState G c S X H v he)
    (ng : IsNearColoring G r s g S M)
    (reach : ∀ U ∈ accClasses G c S, ReachesIn G g (accClasses G c S) U S)
    (other : ∀ Y ∈ ((accClasses G c S).erase H).erase X, colorClass g Y = colorClass c Y)
    (cur : colorClass g H = hs.Hcur)
    (keep : DirectWitnesses G c X S ⊆ colorClass g X)
    (add : ∀ a ∈ colorClass g X, a ∈ colorClass c X ∨ a ∈ Bset G c S) :
    accClasses G g S = accClasses G c S ∧ Reserve.IsOpenColoring G r s g S M := by
  by_cases eq : H = S
  · subst H
    obtain ⟨acc, mx⟩ := short_same_access op.1 ng reach
    refine ⟨acc, ?_⟩
    rcases test rfl with ⟨small, _⟩ | many
    · have cnt : accCount G g S = accCount G c S := congrArg Finset.card acc
      by_contra hn
      have ge := (shift_sole_donor_to_open m mx hn).1
      exact hn (isOpen_of_accCount_eq_three m mx (by omega))
    refine ⟨mx, (min_le_left _ _).trans (many.trans (Finset.card_le_card ?_))⟩
    intro U hu
    obtain ⟨uo, w, hw, nw⟩ := Finset.mem_filter.mp hu
    have wg : w ∈ colorClass g U := by
      by_cases ux : U = X
      · subst U; exact keep hw
      rw [other U (Finset.mem_erase.mpr ⟨ux, uo⟩)]
      exact (Finset.mem_filter.mp hw).1
    refine Finset.mem_filter.mpr ⟨by rw [acc]; exact uo, w, (Finset.mem_erase.mp uo).1, SingleClass.memC.mp wg, ?_⟩
    rw [cur]
    exact short_miss_run m op.1 cl uo hw nw hs
  have same := other S (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hX).1.symm,
    Finset.mem_erase.mpr ⟨Ne.symm eq, mem_accClasses_self G c S⟩⟩)
  exact short_direct_open m op ng (short_witnesses hs eq cur same other keep add)

private lemma available_compare (m : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (fam : CleanFamily G r s S X P) (pc : P c L)
    (op : Reserve.IsOpenColoring G r s c S L) (cl : IsClean G c S)
    (closed : ∀ g M, Reserve.IsOpenColoring G r s g S M → accClasses G g S = accClasses G c S → P g M)
    (hX : X ∈ (accClasses G c S).erase S)
    (small : ∀ v ∈ Bset G c S, ∀ x ∈ colorClass c X, N_in G (colorClass c X) v = {x} → ¬ IsLarge G r x)
    (red : ExhaustiveReduction G s c S X)
    (k : V → ℕ) (ke : ∀ x, k x = G.degree x - 2 * inaccCount G c S + 1)
    (best : ∀ g M, P g M →
      Phi G (fun x d => costFn false (inaccCount G c S) (k x) d) c S X ≤
      Phi G (fun x d => costFn false (inaccCount G c S) (k x) d) g S X)
    (no : ¬ ∃ g P M y, Reserve.IsPairedConfig G r s g P M y) : False := by
  have hb := inaccCount_ge_two m op.1.1
  have term := isTerminal_of_open_coloring m op.1 op.2 hX
  let ℋ := (accClasses G c S).erase X
  let req := fun (v : V) (H : Fin r) =>
    v ∈ Bset G c S ∧ H ∈ ℋ ∧ 2 ≤ (N_in G (colorClass c X) v).card ∧
    (0 < ∑ x ∈ (N_in G (colorClass c X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k x),
      lamFn false (inaccCount G c S) (k x) (degIn G (Bset G c S) x)) ∧
    (N_in G (colorClass c H) v).card = 1 ∧ (H = S → shortTest G c S v)
  let D := if (DirectWitnesses G c X S).card = 2 then DirectWitnesses G c X S else ∅
  let ρ := fun x => if x ∈ D then 1 else k x
  have finish : ∀ g M, accClasses G g S = accClasses G c S ∧ Reserve.IsOpenColoring G r s g S M →
      P g M ∧ IsTerminal G g S X := fun g M h =>
    ⟨closed g M h.2 h.1, isTerminal_of_open_coloring m h.2.1 h.2.2 (by rw [h.1]; exact hX)⟩
  have cost : ∑ x ∈ red.F.filter (fun x => 2 ≤ k x),
      P_val false (inaccCount G c S) (k x) (ρ x) (degIn G (Bset G c S) x) ≤ 0 := by
    refine run_comparison_cost_ineq m fam pc hb (accCount_ge_two m op.1) cl term false k ρ best red ℋ
      (Finset.Subset.refl _) (colorClass c) req ?_ (fun _ _ _ hz _ => hz) ?_
      (fun _ _ _ _ ar _ => short_survive m op cl ar.hs) ?_ ?_ ?_
    · intro v H ok
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp ok.2.2.2.2.1
      have pm : p ∈ N_in G (colorClass c H) v := by rw [hp]; exact Finset.mem_singleton_self _
      refine ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ⟨p, (mem_N_in.mp pm).2, hp⟩, ?_⟩
      by_cases hs : H = S
      · subst H
        have ne : (available G c S v).Nonempty := by
          rcases ok.2.2.2.2.2 rfl with h | h
          · exact h.2
          exact Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h)
        obtain ⟨U, hu⟩ := ne
        exact short_exit_open m op cl hX ok.1 ok.2.2.1 ⟨U, Finset.mem_filter.mp hu⟩
      obtain ⟨ne, ha⟩ := Finset.mem_erase.mp ok.2.1
      exact ⟨HelperExitData.terminal ⟨ha, ne, hs,
        isTerminal_of_open_coloring m op.1 op.2 (Finset.mem_erase.mpr ⟨hs, ha⟩), term⟩⟩
    · intro v H ok he ar g M ng other cur _
      have gx := other X (Finset.mem_erase.mpr ⟨he.hH_ne_X.symm, term.1⟩)
      exact finish g M (available_finish m op cl hX ok.2.2.2.2.2 ar.hs ng (ar.hs.acc_reach_iS other cur)
        (fun Y hy => other Y (Finset.mem_erase.mp hy).2) cur
        (by rw [gx]; exact Finset.filter_subset _ _) (by rw [gx]; exact fun _ h => Or.inl h))
    · intro v H ok he ar t z g M _ tb zx imm solo ng other cur swap _ _
      have reach := short_survive m op cl ar.hs z t zx imm tb solo g other cur swap
      obtain ⟨keep, add⟩ := short_change hX tb imm swap
      exact finish g M (available_finish m op cl hX ok.2.2.2.2.2 ar.hs ng reach other cur keep add)
    · intro x xf hk pos v hv
      have vb := (mem_N_in.mp hv).2
      have vx := (mem_N_in.mp hv).1.symm
      have xx := red.hF_X xf
      have hd := short_double m op.1 cl term xx vb vx (small v vb x xx) pos
      have sp := short_sum_pos (k := k) hb xx vx xf hk pos
      have hr : ρ x ≤ k x := by unfold ρ; split <;> omega
      by_cases test : shortTest G c S v
      · refine short_requests (ℋ := ℋ) term.1 (Finset.Subset.refl _) vb hd hk hr ?_ (req v)
          (fun H hh one => ⟨vb, hh, hd, sp, one, fun _ => test⟩)
        have card := Finset.card_erase_add_one term.1
        change ℋ.card + 1 = accCount G c S at card
        have ore := m.hadm.1 v x vx
        have ab := accCount_add_inaccCount G c S
        have eq := ke x
        omega
      refine rare_requests m op no hX xx vb vx hd hk (ke x) hr ?_ test (req v)
        (fun _ hh ne one => ⟨vb, hh, hd, sp, one, fun h => (ne h).elim⟩)
      intro two dw
      have mem : x ∈ D := by
        unfold D
        split
        · exact dw
        · rename_i h
          exact (h two).elim
      simp only [ρ, mem, ↓reduceIte]
    · intro x _ _ _
      apply short_helper_bound (X := X) (ℋ := ℋ) (Finset.Subset.refl _)
      rw [ke]; omega
  refine surplus_deficient_contradiction false red.F k (fun x => degIn G (Bset G c S) x) ρ
    red.hsurplus_int cost ?_ (short_slack (mode := false) hb red.F D k
      (fun x => degIn G (Bset G c S) x) ρ ?_ (fun _ hx => by simp only [ρ, hx, ↓reduceIte]) ?_)
  · intro x _ hk
    rw [ke] at hk
    exact (degIn_le_degree G _ x).trans (by omega)
  · unfold D; split
    · rename_i eq; exact eq.le
    simp
  · intro x hx
    have rh : ρ x = 1 := by simp only [ρ, hx, ↓reduceIte]
    unfold D at hx; split at hx
    · rename_i eq
      have dx := short_witness_degree m op hX eq hx
      exact ⟨(degIn_le_degree G _ x).trans dx.le, Or.inr ⟨rfl, by rw [ke]; omega, rh⟩⟩
    exact (Finset.notMem_empty _ hx).elim

end Available

/-- **Proposition 12.3 (`exists_paired_config`)**:
Every minimal counterexample admits a paired configuration `KKOre.Reserve.IsPairedConfig`! -/
theorem exists_paired_config (hmin : IsMinCounterexample r s G) :
    ∃ c₀ iS₀ iL₀ y, KKOre.Reserve.IsPairedConfig G r s c₀ iS₀ iL₀ y := by
  by_contra hno_paired
  obtain ⟨c₀, iS, iL₀, hopen₀⟩ := exists_open_coloring hmin
  let acc₀ := accClasses G c₀ iS
  let a := accCount G c₀ iS
  let b := inaccCount G c₀ iS
  have ha2 : 2 ≤ a := accCount_ge_two hmin hopen₀.1
  have hb2 : 2 ≤ b := inaccCount_ge_two hmin hopen₀.1.1
  have cnt : (acc₀.erase iS).card = a - 1 := Finset.card_erase_of_mem (mem_accClasses_self G c₀ iS)
  obtain ⟨X, hX⟩ := Finset.card_pos.mp (show 0 < (acc₀.erase iS).card by omega)
  have hXS : X ≠ iS := (Finset.mem_erase.mp hX).1
  -- Open coloring family `P_open` preserving `accClasses = acc₀`!
  let P_open : (V → Fin r) → Fin r → Prop := fun c iL' =>
    KKOre.Reserve.IsOpenColoring G r s c iS iL' ∧ accClasses G c iS = acc₀
  have hfam : CleanFamily G r s iS X P_open := by
    refine ⟨⟨c₀, iL₀, hopen₀, rfl⟩, fun c iL' hc =>
      ⟨hc.1.1, Or.inr ⟨by unfold accCount; rw [hc.2]; exact ha2,
        isTerminal_of_open_coloring hmin hc.1.1 hc.1.2 (hc.2.symm ▸ hX)⟩⟩, ?_⟩
    intro c iL' c' iL'' hc hnear' hexch
    have htarg : IsTargetClass G c iS X :=
      Or.inr ⟨by unfold accCount; rw [hc.2]; exact ha2,
        isTerminal_of_open_coloring hmin hc.1.1 hc.1.2 (hc.2.symm ▸ hX)⟩
    obtain ⟨hacc', hmax', _⟩ := LocalCount.exchange_access hc.1.1 htarg hnear' hexch
    have hacc'0 : accClasses G c' iS = acc₀ := hacc'.trans hc.2
    have hS_eq : colorClass c' iS = colorClass c iS :=
      hexch.1 iS (Finset.mem_erase.mpr ⟨hXS.symm, mem_accClasses_self G c iS⟩)
    have hopen' : KKOre.Reserve.IsOpenColoring G r s c' iS iL'' := by
      refine KKOre.Reserve.all_direct hmax' (fun U hU => ?_)
      have hU_c : U ∈ (accClasses G c iS).erase iS := hacc' ▸ hU
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (short_two hmin hc.1 hU_c))
      obtain ⟨wc, miss⟩ := Finset.mem_filter.mp hw
      refine ⟨w, (Finset.mem_erase.mp hU).1, SingleClass.memC.mp ?_, by rw [hS_eq]; exact miss⟩
      by_cases ux : U = X
      · subst U; exact hexch.2.1 w wc (Reserve.witness_movable hU_c hw)
      rw [hexch.1 U (Finset.mem_erase.mpr ⟨ux, (Finset.mem_erase.mp hU_c).2⟩)]
      exact wc
    exact ⟨hopen', hacc'0⟩
  -- Minimize `Phi` with `useMod = false`, `k_of x = G.degree x - 2 * b + 1`!
  let k_of : V → ℕ := fun x => G.degree x - 2 * b + 1
  let f : V → ℕ → ℚ := fun x D => costFn false b (k_of x) D
  have hf_all : ∀ c iL', P_open c iL' → IsCostFn (inaccCount G c iS) f := fun c iL' hc => by
    have hb_eq : inaccCount G c iS = b :=
      congrArg (fun A : Finset (Fin r) => (Finset.univ \ A).card) hc.2
    rw [hb_eq]
    exact ⟨fun _ D => costFn_nonneg false hb2 D, fun _ _ _ h => costFn_mono false hb2 h,
      fun _ _ h => costFn_eq_zero_of_le_b_add_one false hb2 h⟩
  obtain ⟨c₁, iL₁, hP₁, hmin_phi, hmax_lg, _, hclean₁, hno_lg₁⟩ :=
    exists_clean_minimizer hmin P_open hfam
      (fun _ _ hc => inaccCount_ge_two hmin hc.1.1.1) f hf_all
  have hb₁ : inaccCount G c₁ iS = b :=
    congrArg (fun A : Finset (Fin r) => (Finset.univ \ A).card) hP₁.2
  obtain ⟨_, ⟨red⟩⟩ := exists_exhaustive_reduction hmin hfam (inaccCount_ge_two hmin hP₁.1.1.1)
    f (hf_all c₁ iL₁ hP₁) hP₁ hmin_phi hmax_lg hclean₁ hno_lg₁
  refine available_compare hmin hfam hP₁ hP₁.1 hclean₁
    (fun _ _ op eq => ⟨op, eq.trans hP₁.2⟩) (by rw [hP₁.2]; exact hX) hno_lg₁ red k_of
    (fun x => congrArg (fun n => G.degree x - 2 * n + 1) hb₁.symm) ?_ hno_paired
  rw [hb₁]
  exact hmin_phi

end ExistsPairedConfig

end KKOre
