module

public import KKMS.StageSearch
public import KKMS.Compensation
public import KKMS.CliqueRestore
public import KKMS.CycleSearch
public import KKMS.ContactRows
public import KKMS.PortWalk
public import KKMS.SquareSearch

@[expose] public section

/-! Section 7. The recursive cases and the path-square lift follow
ImbalanceRegular. Here the large-palette descent uses one rigidity
test. Only small palettes reach the bounded-radius search. The class size bounds the number of descents. -/

namespace KKMS.StageSearch

open SimpleGraph Imbalance ImbalanceRegular

variable {N : ℕ}

private lemma classCardSplit {r : ℕ} {V T : Finset (Fin N)} (hT : T ⊆ V)
    (g : Fin N → Fin r) (j : Fin r) :
    (colorClassOn V g j).card =
      (colorClassOn (V \ T) g j).card + (colorClassOn T g j).card := by
  unfold colorClassOn
  conv_lhs => rw [← Finset.sdiff_union_of_subset hT]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter Finset.sdiff_disjoint

private lemma fourthColor {a b c d x : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hxa : x ≠ a) (hxc : x ≠ c) (hxd : x ≠ d) : x = b := by
  by_contra hxb
  have hle := Finset.card_le_univ ({x, a, b, c, d} : Finset (Fin 4))
  rw [Finset.card_insert_of_notMem (by simp [hxa, hxb, hxc, hxd]),
      Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd,
      Fintype.card_fin] at hle
  omega

structure Stats where
  rigidityCalls : ℕ := 0
  templateTrials : ℕ := 0
  descents : ℕ := 0
  endpointRotations : ℕ := 0
  portRecolorings : ℕ := 0
  switchStates : ℕ := 0
  matchingProbes : ℕ := 0
  cycleWork : ℕ := 0
  squareTests : ℕ := 0
  deriving DecidableEq, Repr

lemma lift_charge {a d r p : ℕ} (ha : a ≤ d * (2 * r ^ 2)) (hp : p ≤ 2 * r ^ 2) :
    a + p ≤ (d + 1) * (2 * r ^ 2) := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add ha hp

def descend (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) : ℕ → (Fin N → Fin r) → Option (Fin N → Fin r) × Stats
  | 0, _ => (none, {})
  | fuel + 1, f =>
    let a := ContactRows.start G V f
    match a.1 with
    | some c' => (some c', { switchStates := 1 })
    | none =>
      match a.2 with
      | some Q =>
        let H := V \ Q
        if (Q.sort (· ≤ ·)).any (fun q => decide (degIn G H q = 0)) then
          let subResult := descend G H r fuel f
          let res := subResult.1
          let st := subResult.2
          match res with
          | some g =>
            let lifted := DenseLift.restoreCounted G V Q g
            (lifted.1, { st with descents := st.descents + 1, matchingProbes := st.matchingProbes + lifted.2 })
          | none => (none, st)
        else
          let portsResult := portTest G V Q f
          let xy? := portsResult.1
          let rc := portsResult.2.1
          let tr := portsResult.2.2
          match xy? with
          | none => (none, { rigidityCalls := rc, templateTrials := tr })
          | some (x, y) =>
            if f x ≠ f y then
              let subResult := descend (addEdge G x y) H r fuel f
              let res := subResult.1
              let st := subResult.2
              match res with
              | some g =>
                let lifted := DenseLift.restoreCounted G V Q g
                (lifted.1, {
                  rigidityCalls := st.rigidityCalls + rc,
                  templateTrials := st.templateTrials + tr,
                  descents := st.descents + 1,
                  endpointRotations := st.endpointRotations,
                  portRecolorings := st.portRecolorings,
                  switchStates := st.switchStates,
                  cycleWork := st.cycleWork, squareTests := st.squareTests,
                  matchingProbes := st.matchingProbes + lifted.2 })
              | none => (none, { st with rigidityCalls := st.rigidityCalls + rc, templateTrials := st.templateTrials + tr })
            else
              let P := Q.biUnion (fun q => nbrsIn G H q)
              let z := ((P.sort (· ≤ ·)).find? (fun w => decide (f w ≠ f x))).getD x
              match PortWalk.separate G H f x y z with
              | Sum.inl f' =>
                let lifted := DenseLift.restoreCounted G V Q f'
                (lifted.1, {
                  rigidityCalls := rc,
                  templateTrials := tr,
                  descents := 1,
                  portRecolorings := 1,
                  matchingProbes := lifted.2 })
              | Sum.inr f' =>
                let subResult := descend (addEdge G x y) H r fuel f'
                let res := subResult.1
                let st := subResult.2
                match res with
                | some g =>
                  let lifted := DenseLift.restoreCounted G V Q g
                  (lifted.1, {
                    rigidityCalls := st.rigidityCalls + rc,
                    templateTrials := st.templateTrials + tr,
                    descents := st.descents + 1,
                    endpointRotations := st.endpointRotations,
                    portRecolorings := st.portRecolorings + 1,
                    switchStates := st.switchStates,
                    cycleWork := st.cycleWork, squareTests := st.squareTests,
                    matchingProbes := st.matchingProbes + lifted.2 })
                | none => (none, { st with rigidityCalls := st.rigidityCalls + rc, templateTrials := st.templateTrials + tr })
      | none =>
        -- Regular `K_r`-free case!
        if hr4 : r = 4 then
          let f4 : Fin N → Fin 4 := fun v => Fin.cast hr4 (f v)
          let sq := SquareSearch.run G V
          match sq.1 with
          | some (a, b, c, d, e, z) =>
            let f' := separateSquareEnds G V f4 a b c d z
            let W : Finset (Fin N) := {b, c, d, e}
            let H := addEdge G a z
            if f' b = f' e then
              match directListLift G V W f' with
              | some c4 => (some (fun v => Fin.cast hr4.symm (c4 v)), { descents := 1, endpointRotations := 1, squareTests := sq.2 })
              | none => (none, { descents := 1, endpointRotations := 1, squareTests := sq.2 })
            else
              let subResult := descend H (V \ W) 4 fuel f'
              let res := subResult.1
              let st := subResult.2
              match res with
              | some g4 =>
                match directListLift G V W g4 with
                | some c4 => (some (fun v => Fin.cast hr4.symm (c4 v)), {
                    st with descents := st.descents + 1, endpointRotations := st.endpointRotations + 1, squareTests := st.squareTests + sq.2 })
                | none => (none, { st with descents := st.descents + 1, endpointRotations := st.endpointRotations + 1, squareTests := st.squareTests + sq.2 })
              | none => (none, st)
          | none =>
            (switches G V f, { switchStates := stateBound V.card, squareTests := sq.2 })
        else
          match switches G V f with
          | some c' => (some c', { switchStates := stateBound V.card })
          | none =>
            if hr3 : r = 3 then
              let f3 : Fin N → Fin 3 := fun v => Fin.cast hr3 (f v)
              match CycleSearch.run G V f3 with
              | some c3 => (some (fun v => Fin.cast hr3.symm (c3 v)), {
                  switchStates := stateBound V.card, cycleWork := CycleSearch.work G V f3 })
              | none => (none, { switchStates := stateBound V.card })
            else
              (none, { switchStates := stateBound V.card })

set_option maxHeartbeats 8000000 in
theorem descend_spec (fuel : ℕ) :
    ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V : Finset (Fin N)) (r s : ℕ) (f : Fin N → Fin r),
      V.card ≤ fuel → 3 ≤ r → V.card = r * s →
      HasOreOn G V (2 * r) → IsEqualOn G V r f →
      ¬ ((∀ v ∈ V, degIn G V v ≤ r) ∧ HasBasicDecomp G V r) →
      let res := descend G V r fuel f
      (∃ c', res.1 = some c' ∧ IsNearOn G V r c') ∧
      res.2.descents ≤ s ∧
      res.2.endpointRotations ≤ res.2.descents ∧
      res.2.portRecolorings ≤ res.2.descents ∧
      res.2.rigidityCalls ≤ 25 * res.2.descents ∧
      res.2.templateTrials ≤ res.2.rigidityCalls * (6 * (2 * 5 ^ 11 - 2) * V.card) ∧
      res.2.switchStates ≤ stateBound V.card ∧
      res.2.matchingProbes ≤ res.2.descents * (2 * r ^ 2) ∧
      res.2.cycleWork ≤ cycleFactor * N ^ 2 ∧
      res.2.squareTests ≤ (res.2.descents + 1) * (1365 * N) := by
  induction fuel with
  | zero =>
    intro G _ V r s f hle _ _ _ _ hnot
    exfalso
    have hVe : V = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hVe
    exact hnot ⟨fun _ h => by simp at h, ⟨[], List.Pairwise.nil, rfl, fun _ h => by simp at h⟩⟩
  | succ fuel ih =>
    intro G _ V r s f hle hr hcard hOre heq hnot
    have hVne : V.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h; subst h
      exact hnot ⟨fun _ h => by simp at h, ⟨[], List.Pairwise.nil, rfl, fun _ h => by simp at h⟩⟩
    have hVpos : 1 ≤ V.card := Finset.card_pos.mpr hVne
    have hspos : 1 ≤ s := by
      by_contra hn
      rw [show s = 0 by omega, Nat.mul_zero] at hcard
      omega
    have hbudget := state_pos V.card
    have hstart := LargeBlocks.start_spec G hr hcard hOre heq hVne
    rw [descend, ContactRows.start_eq]
    dsimp only
    cases hfirst : (LargeBlocks.start G V f).1 with
    | some c' =>
      dsimp only
      refine ⟨⟨c', rfl, hstart.1 c' hfirst⟩,
        by omega, by omega, by omega, by omega, by omega, by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | none =>
      dsimp only
      have hDeg : ∀ v ∈ V, degIn G V v ≤ r := (hstart.2 hfirst).1
      have hnotbd : ¬ HasBasicDecomp G V r := fun hbd => hnot ⟨hDeg, hbd⟩
      cases hQopt : (LargeBlocks.start G V f).2 with
      | some Q =>
        dsimp only
        obtain ⟨hQV, hQc, hQcl⟩ := (hstart.2 hfirst).2.1 Q hQopt
        set H := V \ Q
        have hHcard_lt : H.card < V.card := by unfold H; rw [Finset.card_sdiff_of_subset hQV, hQc]; omega
        have hHle : H.card ≤ fuel := by omega
        have ⟨hHcard, heqH⟩ := isEqualOn_sdiff_clique G (by omega) hcard heq hQV hQc hQcl
        have hq_deg1 : ∀ q ∈ Q, degIn G H q ≤ 1 := fun q hq => by
          have hQsub : Q.erase q ⊆ nbrsIn G Q q := fun u hu =>
            (mem_nbrsIn G).mpr ⟨Finset.mem_of_mem_erase hu, hQcl q hq u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1.symm⟩
          have hge : r - 1 ≤ degIn G Q q := by have := Finset.card_le_card hQsub; rw [Finset.card_erase_of_mem hq, hQc] at this; exact this
          have hsp := degIn_sdiff G hQV q
          have hd := hDeg q (hQV hq)
          unfold H
          omega
        by_cases hmiss : (Q.sort (· ≤ ·)).any (fun q => decide (degIn G H q = 0)) = true
        · simp only [hmiss, ↓reduceIte]
          obtain ⟨q0, hq0_s, hq0_0⟩ := List.any_eq_true.mp hmiss
          have hq0Q : q0 ∈ Q := (Finset.mem_sort (· ≤ ·)).mp hq0_s
          have hq0_deg0 : degIn G H q0 = 0 := of_decide_eq_true hq0_0
          have hDegH : ∀ u ∈ H, degIn G H u ≤ r := fun u hu => le_trans (degIn_mono G Finset.sdiff_subset u) (hDeg u (Finset.sdiff_subset hu))
          have hOreH : HasOreOn G H (2 * r) := fun u hu v hv _ => by have := hDegH u hu; have := hDegH v hv; omega
          have hnotH : ¬ ((∀ u ∈ H, degIn G H u ≤ r) ∧ HasBasicDecomp G H r) := fun ⟨_, hbdH⟩ =>
            hnotbd (hasBasicDecomp_of_insert_part G hQV (Or.inl ⟨hQc, hQcl⟩) hbdH)
          have hrec := ih G H r (s - 1) f hHle hr hHcard hOreH heqH hnotH
          obtain ⟨g, hg_eq, hg_near⟩ := hrec.1
          rw [hg_eq]; dsimp only
          obtain ⟨hmatch, c', hc'_lift, _, hc'_prop, hc'_cc⟩ :=
            DenseLift.restore_spec G (by omega) hQV hQc hq_deg1 hg_near.1 (Or.inl ⟨q0, hq0Q, hq0_deg0⟩)
          have hHleV : H.card ≤ V.card := Finset.card_le_card Finset.sdiff_subset
          refine ⟨⟨c', hc'_lift, isNearOn_of_rainbow_lift G hg_near hc'_prop hc'_cc⟩,
            by have := hrec.2.1; omega, by have := hrec.2.2.1; omega, by have := hrec.2.2.2.1; omega,
            by have := hrec.2.2.2.2.1; omega,
            le_trans hrec.2.2.2.2.2.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hHleV)),
            le_trans hrec.2.2.2.2.2.2.1 (state_mono hHleV),
            lift_charge hrec.2.2.2.2.2.2.2.1 hmatch,
            hrec.2.2.2.2.2.2.2.2.1,
            hrec.2.2.2.2.2.2.2.2.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
        · simp only [Bool.not_eq_true] at hmiss
          simp only [hmiss, Bool.false_eq_true, ↓reduceIte]
          have hall1 : ∀ q ∈ Q, degIn G H q = 1 := fun q hq => by
            have hne0 : degIn G H q ≠ 0 := fun h0 => by
              have hhit : (Q.sort (· ≤ ·)).any (fun x => decide (degIn G H x = 0)) = true :=
                List.any_eq_true.mpr ⟨q, (Finset.mem_sort (· ≤ ·)).mpr hq, decide_eq_true h0⟩
              rw [hmiss] at hhit; cases hhit
            have := hq_deg1 q hq; omega
          have hfp := portTest_spec G hr hDeg hcard heq hnotbd hQV hQc hQcl hall1
          set fp := portTest G V Q f
          obtain ⟨x, y, hxy_eq, hxP, hyP, hxy, hDeg_add, _, hnotbd_add⟩ := hfp.2.2
          change fp.1 = some (x, y) at hxy_eq
          rw [hxy_eq]; dsimp only
          set P := Q.biUnion (fun q => nbrsIn G H q)
          have hPH : P ⊆ H := fun u hu => by obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu; exact ((mem_nbrsIn G).mp hq).1
          have hHleV : H.card ≤ V.card := Finset.card_le_card Finset.sdiff_subset
          have hOre_add : HasOreOn (addEdge G x y) H (2 * r) := fun u hu v hv _ => by
            rw [two_mul]
            exact Nat.add_le_add (hDeg_add u hu) (hDeg_add v hv)
          have hnot_add : ¬ ((∀ u ∈ H, degIn (addEdge G x y) H u ≤ r) ∧ HasBasicDecomp (addEdge G x y) H r) :=
            fun ⟨_, hbd⟩ => hnotbd_add hbd
          have hrc_le : fp.2.1 ≤ 25 := hfp.1
          have htr_sum : ∀ st_rc st_tr : ℕ, st_tr ≤ st_rc * (6 * (2 * 5 ^ 11 - 2) * H.card) →
              st_tr + fp.2.2 ≤ (st_rc + fp.2.1) * (6 * (2 * 5 ^ 11 - 2) * V.card) := fun st_rc st_tr hst => by
            have h1 : st_tr ≤ st_rc * (6 * (2 * 5 ^ 11 - 2) * V.card) :=
              le_trans hst (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hHleV))
            rw [Nat.add_mul]
            exact Nat.add_le_add h1 hfp.2.1
          by_cases hfxy : f x ≠ f y
          · simp only [eq_true hfxy, ↓reduceIte]
            have heq_add : IsEqualOn (addEdge G x y) H r f := ⟨fun u hu v hv huv => by
              rcases huv with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact heqH.1 u hu v hv hG
              · exact hfxy
              · exact hfxy.symm, heqH.2⟩
            have hrec := ih (addEdge G x y) H r (s - 1) f hHle hr hHcard hOre_add heq_add hnot_add
            obtain ⟨g, hg_eq, hg_near⟩ := hrec.1
            rw [hg_eq]; dsimp only
            have hg_propG : IsProperOn G H r g := fun u hu v hv huv => hg_near.1 u hu v hv (Or.inl huv)
            have hg_xy : g x ≠ g y := hg_near.1 x (hPH hxP) y (hPH hyP) (Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩)
            obtain ⟨q1, hq1Q, hxq1⟩ := Finset.mem_biUnion.mp hxP
            obtain ⟨q2, hq2Q, hyq2⟩ := Finset.mem_biUnion.mp hyP
            obtain ⟨hmatch, c', hc'_lift, _, hc'_prop, hc'_cc⟩ :=
              DenseLift.restore_spec G (by omega) hQV hQc hq_deg1 hg_propG
                (Or.inr ⟨q1, hq1Q, q2, hq2Q, x, hxq1, y, hyq2, hg_xy⟩)
            have hg_nearG : IsNearOn G H r g := ⟨hg_propG, hg_near.2⟩
            refine ⟨⟨c', hc'_lift, isNearOn_of_rainbow_lift G hg_nearG hc'_prop hc'_cc⟩,
              by have := hrec.2.1; omega, by have := hrec.2.2.1; omega, by have := hrec.2.2.2.1; omega,
              by have := hrec.2.2.2.2.1; omega, htr_sum _ _ hrec.2.2.2.2.2.1,
              le_trans hrec.2.2.2.2.2.2.1 (state_mono hHleV),
              lift_charge hrec.2.2.2.2.2.2.2.1 hmatch,
              hrec.2.2.2.2.2.2.2.2.1,
              hrec.2.2.2.2.2.2.2.2.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
          · rw [ite_eq_right hfxy]
            have hfx_eq : f x = f y := not_not.mp hfxy
            -- Since `Q` is rainbow under `f`, some `q0 ∈ Q` has `f q0 = f x`, and its port `z0 ∈ P` satisfies `f z0 ≠ f x`!
            have hex_z : ∃ z ∈ P, f z ≠ f x := by
              have hinj : Set.InjOn f (Q : Set (Fin N)) := fun u hu v hv heqf => by
                by_contra huv
                exact heq.1 u (hQV hu) v (hQV hv) (hQcl u hu v hv huv) heqf
              have hQimg : Q.image f = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
                rw [Finset.card_image_of_injOn hinj, hQc, Finset.card_univ, Fintype.card_fin])
              obtain ⟨q0, hq0Q, hfq0⟩ := Finset.mem_image.mp (hQimg.symm ▸ Finset.mem_univ (f x))
              have hzpos : 0 < (nbrsIn G H q0).card := by
                rw [show (nbrsIn G H q0).card = 1 from hall1 q0 hq0Q]
                exact Nat.zero_lt_one
              obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hzpos
              exact ⟨z0, Finset.mem_biUnion.mpr ⟨q0, hq0Q, hz0⟩,
                fun hbad => heq.1 q0 (hQV hq0Q) z0 (Finset.sdiff_subset ((mem_nbrsIn G).mp hz0).1) ((mem_nbrsIn G).mp hz0).2 (hfq0.trans hbad.symm)⟩
            have hz_found : ∃ z : Fin N, (P.sort (· ≤ ·)).find? (fun w => decide (f w ≠ f x)) = some z := by
              cases hfz : (P.sort (· ≤ ·)).find? (fun w => decide (f w ≠ f x)) with
              | some z => exact ⟨z, rfl⟩
              | none =>
                exfalso; obtain ⟨z0, hz0P, hfz0⟩ := hex_z
                exact List.find?_eq_none.mp hfz z0 ((Finset.mem_sort (· ≤ ·)).mpr hz0P) (decide_eq_true hfz0)
            obtain ⟨z, hz_eq⟩ := hz_found
            have hzP : z ∈ P := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hz_eq)
            have hz_test := List.find?_some hz_eq
            have hfz_ne : f z ≠ f x := of_decide_eq_true hz_test
            have hz_get : ((P.sort (· ≤ ·)).find? (fun w => decide (f w ≠ f x))).getD x = z := by rewrite [hz_eq]; rfl
            rw [hz_get, PortWalk.separate_eq]
            have hDegH : ∀ u ∈ H, degIn G H u ≤ r := fun u hu => le_trans (degIn_mono G Finset.sdiff_subset u) (hDeg u (Finset.sdiff_subset hu))
            have hport_d : ∀ w ∈ P, degIn G H w ≤ r - 1 := fun w hw => by
              obtain ⟨q, hqQ, hqw⟩ := Finset.mem_biUnion.mp hw
              have hq_pos : 1 ≤ degIn G Q w := Finset.card_pos.mpr ⟨q, (mem_nbrsIn G).mpr ⟨hqQ, ((mem_nbrsIn G).mp hqw).2.symm⟩⟩
              have hsp := degIn_sdiff G hQV w; have hd := hDeg w (Finset.sdiff_subset (hPH hw)); unfold H; omega
            have hks := kempeSeparatePorts_spec G hr hHcard heqH hDegH (hPH hxP) (hPH hyP) (hPH hzP)
              (hport_d x hxP) (hport_d y hyP) hxy hfx_eq hfz_ne
            cases hkem : kempeSeparatePorts G H r f x y z with
            | inl f' =>
              rw [hkem] at hks; dsimp only at hks ⊢
              obtain ⟨hf'_near, hsep⟩ := hks
              obtain ⟨q1, hq1Q, hxq1⟩ := Finset.mem_biUnion.mp hxP
              obtain ⟨q2, hq2Q, hyq2⟩ := Finset.mem_biUnion.mp hyP
              obtain ⟨q3, hq3Q, hzq3⟩ := Finset.mem_biUnion.mp hzP
              have hnonm : ∃ qa ∈ Q, ∃ qb ∈ Q, ∃ u ∈ nbrsIn G H qa, ∃ v ∈ nbrsIn G H qb, f' u ≠ f' v := by
                rcases hsep with h1 | h2 | h3
                · exact ⟨q1, hq1Q, q2, hq2Q, x, hxq1, y, hyq2, h1⟩
                · exact ⟨q1, hq1Q, q3, hq3Q, x, hxq1, z, hzq3, h2⟩
                · exact ⟨q2, hq2Q, q3, hq3Q, y, hyq2, z, hzq3, h3⟩
              obtain ⟨hmatch, c', hc'_lift, _, hc'_prop, hc'_cc⟩ :=
                DenseLift.restore_spec G (by omega) hQV hQc hq_deg1 hf'_near.1 (Or.inr hnonm)
              refine ⟨⟨c', hc'_lift, isNearOn_of_rainbow_lift G hf'_near hc'_prop hc'_cc⟩,
                by omega, by omega, by omega,
                hrc_le, hfp.2.1, by omega, by rw [one_mul]; exact hmatch, Nat.zero_le _, Nat.zero_le _⟩
            | inr f' =>
              rw [hkem] at hks; dsimp only at hks ⊢
              have hrec := ih (addEdge G x y) H r (s - 1) f' hHle hr hHcard hOre_add hks hnot_add
              obtain ⟨g, hg_eq, hg_near⟩ := hrec.1
              rw [hg_eq]; dsimp only
              have hg_propG : IsProperOn G H r g := fun u hu v hv huv => hg_near.1 u hu v hv (Or.inl huv)
              have hg_xy : g x ≠ g y := hg_near.1 x (hPH hxP) y (hPH hyP) (Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩)
              obtain ⟨q1, hq1Q, hxq1⟩ := Finset.mem_biUnion.mp hxP
              obtain ⟨q2, hq2Q, hyq2⟩ := Finset.mem_biUnion.mp hyP
              obtain ⟨hmatch, c', hc'_lift, _, hc'_prop, hc'_cc⟩ :=
                DenseLift.restore_spec G (by omega) hQV hQc hq_deg1 hg_propG
                  (Or.inr ⟨q1, hq1Q, q2, hq2Q, x, hxq1, y, hyq2, hg_xy⟩)
              have hg_nearG : IsNearOn G H r g := ⟨hg_propG, hg_near.2⟩
              refine ⟨⟨c', hc'_lift, isNearOn_of_rainbow_lift G hg_nearG hc'_prop hc'_cc⟩,
                by have := hrec.2.1; omega, by have := hrec.2.2.1; omega, by have := hrec.2.2.2.1; omega,
                by have := hrec.2.2.2.2.1; omega, htr_sum _ _ hrec.2.2.2.2.2.1,
                le_trans hrec.2.2.2.2.2.2.1 (state_mono hHleV),
                lift_charge hrec.2.2.2.2.2.2.2.1 hmatch,
                hrec.2.2.2.2.2.2.2.2.1,
                hrec.2.2.2.2.2.2.2.2.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      | none =>
        dsimp only
        obtain ⟨hsmall, hloc, hKr_free⟩ := (hstart.2 hfirst).2.2 hQopt
        obtain ⟨hreg, _, _, _⟩ := regular_of_Kfree_no_local G hr hOre heq.1 hKr_free hloc
        by_cases hr4 : r = 4
        · rw [dite_eq_left hr4]
          subst r
          have hcast4 : (fun v => Fin.cast (show 4 = 4 from rfl) (f v)) = f := rfl
          have hsqTime := SquareSearch.visits G V hDeg
          rw [hcast4]
          rw [SquareSearch.run_eq]
          cases hsq_opt : findPathSquare6 G V with
          | some tup =>
            obtain ⟨a, b, c, d, e, z⟩ := tup
            dsimp only
            have hsq := (findPathSquare6_spec G (V := V)).1 a b c d e z hsq_opt
            obtain ⟨hf'_eq, hf'_az⟩ := separateSquareEnds_spec G hOre heq hKr_free hloc hsq
            set f' := separateSquareEnds G V f a b c d z
            set W : Finset (Fin N) := {b, c, d, e}
            set H := addEdge G a z
            obtain ⟨hDegH, _, hnotbdH⟩ := pathSquare_descent_nonbasic G hreg hKr_free hnotbd hsq
            obtain ⟨hnd, hmem, ha1, ha2⟩ := id hsq
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
            obtain ⟨_, ⟨hbc, hbd, hbe, _⟩, ⟨hcd, hce, _⟩, ⟨hde, _⟩, _⟩ := hnd
            have hWV : W ⊆ V := Finset.insert_subset (hmem b (by simp))
              (Finset.insert_subset (hmem c (by simp)) (Finset.insert_subset (hmem d (by simp)) (Finset.singleton_subset_iff.mpr (hmem e (by simp)))))
            have hWc : W.card = 4 := by
              unfold W
              rw [Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]), Finset.card_insert_of_notMem (by simp [hcd, hce]),
                  Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
            have hpropH : IsProperOn H (V \ W) 4 f' := fun u hu v hv huv => by
              rcases huv with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact hf'_eq.1 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) hG
              · exact hf'_az
              · exact hf'_az.symm
            -- Compute `colorClassOn (V \ W) f' j` from `W = {b, c, d, e}` (where `b, c, d` is a triangle and `e` sees `c, d`)!
            have hf'bc : f' b ≠ f' c := hf'_eq.1 b (hmem b (by simp)) c (hmem c (by simp)) (ha1 1 (by simp))
            have hf'bd : f' b ≠ f' d := hf'_eq.1 b (hmem b (by simp)) d (hmem d (by simp)) (ha2 1 (by simp))
            have hf'cd : f' c ≠ f' d := hf'_eq.1 c (hmem c (by simp)) d (hmem d (by simp)) (ha1 2 (by simp))
            have hf'ec : f' e ≠ f' c := (hf'_eq.1 c (hmem c (by simp)) e (hmem e (by simp)) (ha2 2 (by simp))).symm
            have hf'ed : f' e ≠ f' d := (hf'_eq.1 d (hmem d (by simp)) e (hmem e (by simp)) (ha1 3 (by simp))).symm
            have hspW : ∀ j : Fin 4, (colorClassOn (V \ W) f' j).card + (colorClassOn W f' j).card = s :=
              fun j => (classCardSplit hWV f' j).symm.trans (equalOn_class_card (by omega) hcard hf'_eq j)
            have hWsum (j : Fin 4) : (colorClassOn W f' j).card =
                (if f' b = j then 1 else 0) + ((if f' c = j then 1 else 0) +
                  ((if f' d = j then 1 else 0) + (if f' e = j then 1 else 0))) := by
              unfold colorClassOn W
              rw [Finset.card_filter, Finset.sum_insert (by simp [hbc, hbd, hbe]),
                Finset.sum_insert (by simp [hcd, hce]), Finset.sum_insert (by simp [hde]),
                Finset.sum_singleton]
            by_cases hbe_col : f' b = f' e
            · simp only [eq_true hbe_col, ↓reduceIte]
              obtain ⟨c4, hc4_lift, _, hc4_prop, hc4_cc⟩ := liftPathSquare4_spec G hDeg hsq hpropH
              rw [hc4_lift]; dsimp only
              -- Find the 4th color `δ` absent from `{f' b, f' c, f' d}`:
              have h4th : ∃ δ : Fin 4, δ ≠ f' b ∧ δ ≠ f' c ∧ δ ≠ f' d := by
                have hcard1 : ((Finset.univ : Finset (Fin 4)) \ {f' b, f' c, f' d}).card = 1 := by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                      Finset.card_insert_of_notMem (by simp [hf'bc, hf'bd]), Finset.card_pair hf'cd]
                obtain ⟨δ, hδ⟩ := Finset.card_eq_one.mp hcard1
                have hδm : δ ∈ (Finset.univ : Finset (Fin 4)) \ {f' b, f' c, f' d} := by rw [hδ]; simp
                have h2 := (Finset.mem_sdiff.mp hδm).2
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2; exact ⟨δ, h2⟩
              obtain ⟨δ, hδb, hδc, hδd⟩ := h4th
              have hWcc : ∀ j : Fin 4, (colorClassOn W f' j).card =
                  if j = f' b then 2 else if j = δ then 0 else 1 := fun j => by
                rw [hWsum, ← hbe_col]
                by_cases hjb : j = f' b
                · subst j
                  simp [hf'bc.symm, hf'bd.symm]
                by_cases hjc : j = f' c
                · subst j
                  simp [hf'bc, hf'bc.symm, hf'cd.symm, hδc.symm]
                by_cases hjd : j = f' d
                · subst j
                  simp [hf'bd, hf'bd.symm, hf'cd, hδd.symm]
                have hjδ : j = δ :=
                  fourthColor hδb.symm hf'bc hf'bd hδc hδd hf'cd hjb hjc hjd
                subst j
                simp [hδb, hδb.symm, hδc.symm, hδd.symm]
              have hnear4 : IsNearOn G V 4 c4 := by
                refine ⟨hc4_prop, s, f' b, δ, hδb.symm, ?_, ?_, fun j hjb hjδ => ?_⟩
                · have hs := hspW (f' b)
                  rw [hWcc, ite_eq_left (show f' b = f' b from rfl)] at hs
                  rw [hc4_cc]
                  exact hs
                · have hs := hspW δ
                  rw [hWcc, ite_eq_right hδb, ite_eq_left (show δ = δ from rfl)] at hs
                  rw [hc4_cc]
                  exact congrArg Nat.succ hs
                · have hs := hspW j
                  rw [hWcc, ite_eq_right hjb, ite_eq_right hjδ] at hs
                  rw [hc4_cc]
                  exact hs
              refine ⟨⟨c4, rfl, hnear4⟩, by omega, by omega, by omega, by omega, by omega, by omega, Nat.zero_le _, Nat.zero_le _, hsqTime.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 1 + 1))⟩
            · simp only [eq_false hbe_col, ↓reduceIte]
              -- `f' b, f' c, f' d, f' e` are ALL 4 DISTINCT colors of `Fin 4`, so `f'` is `IsEqualOn H (V \ W) 4`!
              have hWcc1 : ∀ j : Fin 4, (colorClassOn W f' j).card = 1 := fun j => by
                rw [hWsum]
                by_cases hjb : j = f' b
                · subst j
                  simp [hf'bc.symm, hf'bd.symm, Ne.symm hbe_col]
                by_cases hjc : j = f' c
                · subst j
                  simp [hf'bc, hf'cd.symm, hf'ec]
                by_cases hjd : j = f' d
                · subst j
                  simp [hf'bd, hf'cd, hf'ed]
                have hje : j = f' e :=
                  fourthColor hbe_col hf'bc hf'bd hf'ec hf'ed hf'cd hjb hjc hjd
                subst j
                simp [hbe_col, hf'ec.symm, hf'ed.symm]
              have heqH : IsEqualOn H (V \ W) 4 f' :=
                ⟨hpropH, fun i j => by have h1 := hspW i; have h2 := hspW j; rw [hWcc1 i] at h1; rw [hWcc1 j] at h2; omega⟩
              have hVWcard : (V \ W).card = 4 * (s - 1) := by
                rw [Finset.card_sdiff_of_subset hWV, hcard, hWc, Nat.mul_sub_left_distrib, Nat.mul_one]
              have hVWle : (V \ W).card ≤ fuel := by rw [Finset.card_sdiff_of_subset hWV, hWc]; omega
              have hVWleV : (V \ W).card ≤ V.card := Finset.card_le_card Finset.sdiff_subset
              have hOreH : HasOreOn H (V \ W) 8 := fun u hu v hv _ =>
                Nat.add_le_add (hDegH u hu) (hDegH v hv)
              have hrec := ih H (V \ W) 4 (s - 1) f' hVWle (by omega) hVWcard hOreH heqH (fun ⟨_, hbd⟩ => hnotbdH hbd)
              obtain ⟨g4, hg4_eq, hg4_near⟩ := hrec.1
              rw [hg4_eq]; dsimp only
              obtain ⟨c4, hc4_lift, _, hc4_prop, hc4_cc⟩ := liftPathSquare4_spec G hDeg hsq hg4_near.1
              rw [hc4_lift]; dsimp only
              have hg4_nearG : IsNearOn G (V \ W) 4 g4 := ⟨fun u hu v hv huv => hg4_near.1 u hu v hv (Or.inl huv), hg4_near.2⟩
              refine ⟨⟨c4, rfl, isNearOn_of_rainbow_lift G hg4_nearG hc4_prop hc4_cc⟩,
                by have h1 : (descend (addEdge G a z) (V \ W) 4 fuel f').2.descents ≤ s - 1 := hrec.2.1; omega,
                Nat.add_le_add_right hrec.2.2.1 1,
                hrec.2.2.2.1.trans (Nat.le_add_right _ 1),
                by have h2 : (descend (addEdge G a z) (V \ W) 4 fuel f').2.rigidityCalls ≤ 25 * (descend (addEdge G a z) (V \ W) 4 fuel f').2.descents := hrec.2.2.2.2.1; omega,
                le_trans hrec.2.2.2.2.2.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hVWleV)),
                le_trans hrec.2.2.2.2.2.2.1 (state_mono hVWleV),
                hrec.2.2.2.2.2.2.2.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
                hrec.2.2.2.2.2.2.2.2.1,
                by rw [Nat.succ_mul (_ + 1) (1365 * N)]
                   exact Nat.add_le_add hrec.2.2.2.2.2.2.2.2.2 hsqTime⟩
          | none =>
            dsimp only
            cases hts : switches G V f with
            | some c' =>
              refine ⟨⟨c', rfl, (switches_spec G hr hcard hOre heq).2 c' hts⟩,
                by omega, by omega, by omega, by omega, by omega, by omega, Nat.zero_le _, Nat.zero_le _, by simpa using hsqTime⟩
            | none =>
              exfalso
              have hh : trialSwaps G V 4 3 f = none := (switches_spec G hr hcard hOre heq).1.mp hts
              obtain ⟨a, b, c, d, e, z, hsq⟩ := exists_pathSquare6_r4 G hOre heq hKr_free hVne hh
              exact (findPathSquare6_spec G (V := V)).2 hsq_opt a b c d e z hsq
        · rw [dite_eq_right hr4]
          cases hts : switches G V f with
          | some c' =>
            dsimp only
            refine ⟨⟨c', rfl, (switches_spec G hr hcard hOre heq).2 c' hts⟩,
              by omega, by omega, by omega, by omega, by omega, by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
          | none =>
            dsimp only
            have hh := (switches_spec G hr hcard hOre heq).1.mp hts
            by_cases hr3 : r = 3
            · rw [dite_eq_left hr3]
              subst r
              have hcast3 : (fun v => Fin.cast (show 3 = 3 from rfl) (f v)) = f := rfl
              rw [hcast3]
              cases htc : CycleSearch.run G V f with
              | some c3 =>
                dsimp only
                refine ⟨⟨c3, rfl, (CycleSearch.run_spec G V hcard hOre f).2 _ htc⟩,
                  by omega, by omega, by omega, by omega, by omega, by omega, Nat.zero_le _,
                  CycleSearch.work_bound G V f hDeg, Nat.zero_le _⟩
              | none =>
                exfalso
                exact tryThreeCycle_complete G hOre heq hKr_free hVne (trialSwaps_none_mono G (by decide : 1 ≤ 2) hh)
                  ((CycleSearch.run_spec G V hcard hOre f).1.mp htc)
            · exfalso
              have hr5 : r = 5 := by omega
              subst r
              exact hnotbd (regular_Kfree_r5_hasBasicDecomp G hOre heq hKr_free hh)

end KKMS.StageSearch
