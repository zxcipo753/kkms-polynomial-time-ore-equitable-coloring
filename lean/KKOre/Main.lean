module

public import KKOre.ShortClass
public import KKOre.Reserve
public import KKOre.Corollaries
public import KKOre.Exact
public import Mathlib.Tactic.Linarith

/-!
# Main Assembly: Kierstead–Kostochka Conjecture 3 & Corollaries

Completes the end-to-end formalization of the 2008 Kierstead–Kostochka Ore-Type Equitable
Coloring Conjecture (`KKOre.kierstead_kostochka_ore`), the 1994 Chen–Lih–Wu Conjecture for
all `r ≥ 3` (`KKOre.chen_lih_wu`), and 2008 Kierstead–Kostochka Theorem 1
(`KKOre.kierstead_kostochka_2008_thm1`).
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate
open KKOre.Poly

namespace KKOre

section MainAssembly
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ}

private lemma paired_finish (hmin : IsMinCounterexample r s G)
    {acc₀ : Finset (Fin r)} {iS₀ X : Fin r} {y : V} {c₀ c_end : V → Fin r} {iL₀ iL_end : Fin r}
    (hsub : KKOre.Reserve.PairedSubfamily G r s acc₀ iS₀ X y c₀ c₀ iL₀)
    (hc_near : IsNearColoring G r s c_end iS₀ iL_end)
    (hS_eq : colorClass c_end iS₀ = colorClass c₀ iS₀)
    (hdw_end : ∀ U ∈ (accClasses G c₀ iS₀).erase iS₀,
      DirectWitnesses G c_end U iS₀ = DirectWitnesses G c₀ U iS₀)
    (hyB_end : y ∈ Bset G c_end iS₀) :
    Reserve.PairedSubfamily G r s acc₀ iS₀ X y c₀ c_end iL_end ∧ IsTerminal G c_end iS₀ X := by
  obtain ⟨hacc_end, hopen_end⟩ := short_direct_open hmin hsub.1.1 hc_near hdw_end
  have hacc₀ : accClasses G c₀ iS₀ = acc₀ := hsub.2.1
  have hX_er : X ∈ (accClasses G c₀ iS₀).erase iS₀ := hacc₀.symm ▸ hsub.2.2.1
  have hkeep_y : ∀ w ∈ G.neighborFinset y, c_end w = c₀ w := by
    intro w hw
    have hwA := hsub.1.2.2.1 hw
    have hcw_acc : c₀ w ∈ accClasses G c₀ iS₀ := (Finset.mem_filter.mp hwA).2
    by_cases hcwS : c₀ w = iS₀
    · have hm : w ∈ colorClass c_end iS₀ := by rw [hS_eq]; exact SingleClass.memC.mpr hcwS
      exact (Finset.mem_filter.mp hm).2.trans hcwS.symm
    · have hU_er : c₀ w ∈ (accClasses G c₀ iS₀).erase iS₀ := Finset.mem_erase.mpr ⟨hcwS, hcw_acc⟩
      have hw_dw₀ : w ∈ Reserve.DirectWitnesses G c₀ (c₀ w) iS₀ := by
        rw [← (hsub.1.2.2.2.2.2 (c₀ w) hU_er).2]
        exact mem_N_in.mpr ⟨(G.mem_neighborFinset y w).mp hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hw_dw' : w ∈ DirectWitnesses G c_end (c₀ w) iS₀ := by
        rw [hdw_end (c₀ w) hU_er]
        exact hw_dw₀
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw_dw').1).2
  have hsame_y : ∀ U, N_in G (colorClass c_end U) y = N_in G (colorClass c₀ U) y := fun U => by
    ext w
    rw [mem_N_in, mem_N_in, SingleClass.memC, SingleClass.memC]
    exact and_congr_right (fun hadj => by rw [hkeep_y w ((G.mem_neighborFinset y w).mpr hadj)])
  have hpaired_end : KKOre.Reserve.IsPairedConfig G r s c_end iS₀ iL_end y :=
    ⟨hopen_end, hyB_end,
     fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hacc_end, hkeep_y w hw]; exact (Finset.mem_filter.mp (hsub.1.2.2.1 hw)).2⟩,
     fun w hw => by unfold inaccCount inaccClasses; rw [hacc_end]; exact hsub.1.2.2.2.1 w hw,
     by rw [hsame_y]; exact hsub.1.2.2.2.2.1,
     fun U hU => by
       rw [hacc_end] at hU
       have dw : Reserve.DirectWitnesses G c_end U iS₀ = Reserve.DirectWitnesses G c₀ U iS₀ := hdw_end U hU
       rw [hsame_y, dw]
       exact hsub.1.2.2.2.2.2 U hU⟩
  exact ⟨⟨hpaired_end, hacc_end.trans hacc₀, hsub.2.2.1, hS_eq, hkeep_y⟩,
    isTerminal_of_open_coloring hmin hopen_end.1 hopen_end.2 (by rw [hacc_end]; exact hX_er)⟩

/-- Verification of the Section 13 comparison-inequality obligation `hA0_cost` for
`KKOre.Reserve.PairedSubfamily`: combines `KKOre.Reserve.subfamily_clean`,
`exists_exhaustive_reduction`, and `run_comparison_cost_ineq`. -/
private lemma paired_subfamily_cost (hmin : IsMinCounterexample r s G)
    (acc₀ : Finset (Fin r)) (iS₀ X : Fin r) (y : V) (c₀ : V → Fin r) (iL₀ : Fin r)
    (hsub : KKOre.Reserve.PairedSubfamily G r s acc₀ iS₀ X y c₀ c₀ iL₀)
    (hopt : let f := KKOre.Reserve.stdReserveCost G (inaccCount G c₀ iS₀);
      (∀ c' iL', KKOre.Reserve.PairedSubfamily G r s acc₀ iS₀ X y c₀ c' iL' →
        Phi G f c₀ iS₀ X ≤ Phi G f c' iS₀ X) ∧
      (∀ c' iL', KKOre.Reserve.PairedSubfamily G r s acc₀ iS₀ X y c₀ c' iL' →
        Phi G f c' iS₀ X = Phi G f c₀ iS₀ X →
        largePayerCount G r c' iS₀ ≤ largePayerCount G r c₀ iS₀) ∧
      (∀ c' iL', KKOre.Reserve.PairedSubfamily G r s acc₀ iS₀ X y c₀ c' iL' →
        Phi G f c' iS₀ X = Phi G f c₀ iS₀ X →
        largePayerCount G r c' iS₀ = largePayerCount G r c₀ iS₀ →
        excBicliqueCount G c₀ iS₀ ≤ excBicliqueCount G c' iS₀))
    (hclean : IsClean G c₀ iS₀) :
    ∃ red : ExhaustiveReduction G s c₀ iS₀ X,
      ∑ x ∈ red.F.filter (fun x => 2 ≤ G.degree x - 2 * inaccCount G c₀ iS₀),
        P_val false (inaccCount G c₀ iS₀)
          (G.degree x - 2 * inaccCount G c₀ iS₀)
          (G.degree x - 2 * inaccCount G c₀ iS₀)
          (degIn G (Bset G c₀ iS₀) x) ≤ 0 := by
  let P := KKOre.Reserve.PairedSubfamily G r s acc₀ iS₀ X y c₀
  let b := inaccCount G c₀ iS₀
  let a := accCount G c₀ iS₀
  let k_of : V → ℕ := fun x => G.degree x - 2 * b
  let f := KKOre.Reserve.stdReserveCost G b
  have hterm_rule : KKOre.Reserve.TerminalRule G r s :=
    fun _ _ _ _ ho hU => isTerminal_of_open_coloring hmin ho.1 ho.2 hU
  have hfam : CleanFamily G r s iS₀ X P := KKOre.Reserve.subfamily_clean hmin hterm_rule hsub
  have hmax₀ : HasMaxAccess G r s c₀ iS₀ iL₀ := hsub.1.1.1
  have hopen₀ : KKOre.Reserve.IsOpenColoring G r s c₀ iS₀ iL₀ := hsub.1.1
  have hacc₀ : accClasses G c₀ iS₀ = acc₀ := hsub.2.1
  have hX_er : X ∈ (accClasses G c₀ iS₀).erase iS₀ := hacc₀.symm ▸ hsub.2.2.1
  have hXS : X ≠ iS₀ := (Finset.mem_erase.mp hX_er).1
  have hXacc : X ∈ accClasses G c₀ iS₀ := (Finset.mem_erase.mp hX_er).2
  have hb2 : 2 ≤ b := inaccCount_ge_two hmin hmax₀.1
  have ha2 : 2 ≤ a := accCount_ge_two hmin hmax₀
  have hX_term : IsTerminal G c₀ iS₀ X := hterm_rule c₀ iS₀ iL₀ X hopen₀ hX_er
  have hf : IsCostFn b f := KKOre.Reserve.std_cost G hb2
  -- Step 1: No solo at `X` has a large recipient (from `hopt` + `hclean`)!
  have hno_lg : ∀ v ∈ Bset G c₀ iS₀, ∀ x ∈ colorClass c₀ X,
      N_in G (colorClass c₀ X) v = {x} → ¬ IsLarge G r x := by
    intro v hvB x hxX hsolo hx_lg
    have hmem : x ∈ N_in G (colorClass c₀ X) v := by rw [hsolo]; exact Finset.mem_singleton_self _
    have hv_adj_x := (mem_N_in.mp hmem).1
    have hv_nl : ¬ IsLarge G r v := by
      have hore := hmin.hadm.1 v x hv_adj_x
      unfold IsLarge at hx_lg ⊢; omega
    let cs₀ := CleanState.ofBase hmax₀.1 hXacc
    have hD0 : cs₀.st.D = Bset G c₀ iS₀ := TermState.D_ofBase hmax₀.1 hXacc
    have hv_del : cs₀.st.IsDeletable v := by
      refine ⟨by rwa [hD0], ?_⟩
      have base : Reserve.Base G s c₀ iS₀ iL₀ y := ⟨hmin, hsub.1, hclean⟩
      rw [hD0]
      exact base.delete hvB
    exact cs₀.no_large_recipient hmin hfam hsub hb2 hf hopt.1 hopt.2.1 hvB hv_nl hv_del
      ⟨by rwa [hD0], hxX, hsolo⟩ hxX hx_lg
  -- Step 2: Obtain the exhaustive reduction `red`!
  obtain ⟨_, ⟨red⟩⟩ := exists_exhaustive_reduction hmin hfam hb2 f hf hsub hopt.1 hopt.2.1 hclean hno_lg
  refine ⟨red, ?_⟩
  -- Step 3: Run `run_comparison_cost_ineq` with helpers `ℋ = ((accClasses G c₀ iS₀).erase iS₀).erase X`!
  let ℋ : Finset (Fin r) := ((accClasses G c₀ iS₀).erase iS₀).erase X
  have hℋ_sub : ℋ ⊆ (accClasses G c₀ iS₀).erase X := fun H hH =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hH).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hH).2).2⟩
  let ReqOk : V → Fin r → Prop := fun v H =>
    v ∈ Bset G c₀ iS₀ ∧ H ∈ ℋ ∧ 2 ≤ (N_in G (colorClass c₀ X) v).card ∧
    (0 < ∑ x ∈ (N_in G (colorClass c₀ X) v).filter (fun x => x ∈ red.F ∧ 2 ≤ k_of x),
      lamFn false b (k_of x) (degIn G (Bset G c₀ iS₀) x)) ∧
    (N_in G (colorClass c₀ H) v).card = 1
  have hy_notReq : ∀ H, ¬ ReqOk y H := by
    intro H hok
    apply not_le_of_gt hok.2.2.2.1
    refine Finset.sum_nonpos (fun x hx => ?_)
    have hyx : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr (mem_N_in.mp (Finset.mem_filter.mp hx).1).1
    have hdx := hsub.1.2.2.2.1 x hyx
    have hkx : 2 ≤ k_of x := (Finset.mem_filter.mp hx).2.2
    change G.degree x = 2 * b + 1 at hdx
    change 2 ≤ G.degree x - 2 * b at hkx
    exfalso; omega
  have hy_X2 : (N_in G (colorClass c₀ X) y).card = 2 := by
    rw [(hsub.1.2.2.2.2.2 X hX_er).2]; exact (hsub.1.2.2.2.2.2 X hX_er).1
  refine run_comparison_cost_ineq hmin hfam hsub hb2 ha2 hclean hX_term
    false k_of k_of hopt.1 red ℋ hℋ_sub (fun H => colorClass c₀ H) ReqOk
    ?_ (fun _ _ z hz _ => hz) ?_ ?_ ?_ ?_ ?_
  · -- 1. `hreq_valid`
    intro v H hok
    rcases hok with ⟨hvB, hHℋ, hvX2, hlam_pos, hH1⟩
    have hH_erS : H ∈ (accClasses G c₀ iS₀).erase iS₀ := (Finset.mem_erase.mp hHℋ).2
    refine ⟨hvB, hHℋ, hvX2, hlam_pos, ?_,
      ⟨HelperExitData.terminal ⟨(Finset.mem_erase.mp hH_erS).2, (Finset.mem_erase.mp hHℋ).1,
        (Finset.mem_erase.mp hH_erS).1, hterm_rule c₀ iS₀ iL₀ H hopen₀ hH_erS, hX_term⟩⟩⟩
    rcases Finset.card_eq_one.mp hH1 with ⟨p₀, hp₀⟩
    have hp : p₀ ∈ N_in G (colorClass c₀ H) v := by rw [hp₀]; exact Finset.mem_singleton_self _
    exact ⟨p₀, (mem_N_in.mp hp).2, hp₀⟩
  · -- 2. `hP_end_all`
    intro v H hok he ar' c_end iL_end hc_near hc_oth hc_H hB_end
    have hHS : H ≠ iS₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hok.2.1).2).1
    have hHX : H ≠ X := (Finset.mem_erase.mp hok.2.1).1
    have hS_eq : colorClass c_end iS₀ = colorClass c₀ iS₀ :=
      hc_oth iS₀ (Finset.mem_erase.mpr ⟨hHS.symm, mem_accClasses_self G c₀ iS₀⟩)
    have gx := hc_oth X (Finset.mem_erase.mpr ⟨hHX.symm, hXacc⟩)
    have dw := short_witnesses ar'.hs hHS hc_H hS_eq (fun Y hy => hc_oth Y (Finset.mem_erase.mp hy).2)
      (by rw [gx]; exact Finset.filter_subset _ _) (by rw [gx]; exact fun _ h => Or.inl h)
    refine paired_finish hmin hsub hc_near hS_eq dw ?_
    rw [hB_end]
    exact short_stays ar'.hs hsub.1.2.1 hXacc hy_X2 (fun e => by subst v; exact hy_notReq H hok)
  · intro _ _ _ _ ar _
    exact short_survive hmin hopen₀ hclean ar.hs
  · intro v H hok he ar t z g M _ tb _ imm solo ng other cur swap pay _
    have hs := (Finset.mem_erase.mp (Finset.mem_erase.mp hok.2.1).2).1
    have same := other iS₀ (Finset.mem_erase.mpr ⟨hXS.symm, Finset.mem_erase.mpr
      ⟨hs.symm, mem_accClasses_self G c₀ iS₀⟩⟩)
    obtain ⟨keep, add⟩ := short_change hX_er tb imm swap
    have dw := short_witnesses ar.hs hs cur same other keep add
    have ne : y ≠ t := by
      intro e; subst t
      have h := solo X (Finset.mem_erase.mpr ⟨he.hH_ne_X.symm, hXacc⟩)
      omega
    refine paired_finish hmin hsub ng same dw ?_
    rw [pay]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne, short_stays ar.hs hsub.1.2.1 hXacc hy_X2
      (fun e => by subst v; exact hy_notReq H hok)⟩)
  · intro x hx hk pos v hv
    have vb := (mem_N_in.mp hv).2
    exact short_full_count hmin hmax₀ hX_term hclean k_of (fun _ => rfl) red.F red.hF_X hx hk pos hv
      (hno_lg v vb x (red.hF_X hx)) (ReqOk v) (fun _ hh hd sp h => ⟨vb, hh, hd, sp, h⟩)
  · intro x _ _ _
    apply short_helper_bound hℋ_sub
    change G.degree x ≤ 2 * b + (G.degree x - 2 * b)
    omega

/-- No minimal counterexample to Kierstead–Kostochka Conjecture 3 exists. -/
theorem min_counterexample_false (hmin : IsMinCounterexample r s G) : False :=
  KKOre.Reserve.min_counterexample_false_of_paired hmin
    (exists_paired_config hmin)
    (fun _ _ _ _ hopen hX => isTerminal_of_open_coloring hmin hopen.1 hopen.2 hX)
    (open_witnesses hmin)
    (sole_donor_witnesses hmin)
    (paired_subfamily_cost hmin)

/-- Base universe (`Type 0`) proof of Kierstead–Kostochka Conjecture 3. -/
private theorem kierstead_kostochka_ore_zero : KKOre.SpecGate.kierstead_kostochka_ore.{0} := by
  by_contra hfail
  obtain ⟨r, s, G, d, hmin⟩ := exists_min_counterexample hfail
  let : DecidableRel G.Adj := d
  exact min_counterexample_false hmin

end MainAssembly

/-- **Main Theorem (2008 Kierstead–Kostochka Conjecture 3)**:
For `r ≥ 3`, every finite simple graph `G` with `θ(G) ≤ 2r` admits an equitable `r`-coloring
unless some connected component of `G` is isomorphic to `K_{r+1}` or to `K_{m, 2r - m}`
for an odd integer `m` with `1 ≤ m ≤ 2r - 1`. -/
theorem kierstead_kostochka_ore.{u} : KKOre.SpecGate.kierstead_kostochka_ore.{u} :=
  kierstead_kostochka_ore_of_zero.{u} kierstead_kostochka_ore_zero

/-- **Corollary (1994 Chen–Lih–Wu Conjecture, all `r ≥ 3`)**:
For `r ≥ 3`, every connected finite simple graph `G` with `Δ(G) ≤ r` admits an equitable
`r`-coloring unless `G ≃g K_{r+1}` or (`r` is odd and `G ≃g K_{r, r}`). -/
theorem chen_lih_wu.{u} : KKOre.SpecGate.chen_lih_wu.{u} :=
  chen_lih_wu_of_ore.{u} kierstead_kostochka_ore.{u}

/-- **Corollary (2008 Kierstead–Kostochka Theorem 1)**:
For `r ≥ 2`, every finite simple graph `G` with `θ(G) ≤ 2r + 1` admits an equitable
`(r + 1)`-coloring. -/
theorem kierstead_kostochka_2008_thm1.{u} : KKOre.SpecGate.kierstead_kostochka_2008_thm1.{u} :=
  kierstead_kostochka_2008_thm1_of_ore.{u} kierstead_kostochka_ore.{u}

theorem disconnected_exact_criterion.{u} : KKOre.SpecGate.disconnected_exact_criterion.{u} :=
  Full.exact_criterion.{u} kierstead_kostochka_ore.{u}

theorem equal_coloring_iff_kr_factor_ge_6.{u} : KKOre.SpecGate.equal_coloring_iff_kr_factor_ge_6.{u} :=
  Full.factor_criterion.{u} kierstead_kostochka_ore.{u}

theorem prescribed_monochromatic_edges.{u} : KKOre.SpecGate.prescribed_monochromatic_edges.{u} :=
  Full.prescribe.{u} kierstead_kostochka_ore.{u}

theorem set_aside_hall_allocation.{u} : KKOre.SpecGate.set_aside_hall_allocation.{u} :=
  Full.set_aside.{u} kierstead_kostochka_ore.{u}

theorem degree_sequence_clique_criterion.{u} : KKOre.SpecGate.degree_sequence_clique_criterion.{u} :=
  Full.sequence.{u} kierstead_kostochka_ore.{u}

theorem clsw_conjecture_sufficient.{u} : KKOre.SpecGate.clsw_conjecture_sufficient.{u} :=
  Full.clsw.{u} kierstead_kostochka_ore.{u}

theorem clsw_conjecture_r3.{u} : KKOre.SpecGate.clsw_conjecture_r3.{u} :=
  Full.clsw_three.{u} kierstead_kostochka_ore.{u}

theorem one_vertex_exact_obstruction.{u} : KKOre.SpecGate.one_vertex_exact_obstruction.{u} :=
  Full.one_vertex.{u} kierstead_kostochka_ore.{u}

theorem one_vertex_tightness_k1_2r_sub_1 : KKOre.SpecGate.one_vertex_tightness_k1_2r_sub_1 :=
  Full.tight_star

theorem one_vertex_tightness_k3_2r_sub_3 : KKOre.SpecGate.one_vertex_tightness_k3_2r_sub_3 :=
  Full.tight_three

end KKOre
