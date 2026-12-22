module

public import KKMS.EqualityDecision

@[expose] public section

/-! Section 8. The reduction driver already returns counts of pair augmentations
and strict calls. If both vanish, the final class size distinguishes the singleton
base case from an irreducible problem. This distinguishes a stopped chain from a
negative answer to the coloring problem. -/

namespace KKMS.ReductionChain

open SimpleGraph Finset

variable {N : ℕ}

set_option maxHeartbeats 1500000 in
/-- Only a base case can produce a coloring used by this interface. The fourth
conclusion holds for every residual implementation, with no correctness premise
on it. Each of the three reductions advances exactly one level. -/
theorem base_sound (r : ℕ) (hr : 3 ≤ r)
    (solveRes : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (_V : Finset (Fin N))
      (_s : ℕ), Fin N → Fin r) :
    ∀ (fuel : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V : Finset (Fin N)) (s : ℕ),
      s ≤ fuel → 1 ≤ s → V.card = r * s → IsAdmissibleOn G V r →
      let out := section6Solve r hr solveRes fuel G V s
      out.2.1 < s ∧ out.2.2.1 ≤ r ∧ out.2.2.2 ≤ 1 ∧
        (s ≤ out.2.1 + 1 ∨ 0 < out.2.2.1 ∨ 0 < out.2.2.2 → IsEqualOn G V r out.1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ s hle hs _ _; omega
  | succ fuel ih =>
    intro G _ V s hle hs hVc hAdm
    dsimp only [section6Solve]
    by_cases hs1 : s ≤ 1
    · simp only [hs1, ↓reduceIte]
      have hs_eq : s = 1 := by omega
      exact ⟨by omega, Nat.zero_le _, Nat.zero_le _, fun _ =>
        baseColor1r_spec G (by omega) (by rw [hVc, hs_eq, mul_one])⟩
    · simp only [hs1, ↓reduceIte]
      by_cases hs2 : s = 2
      · simp only [hs2, ↓reduceIte]
        exact ⟨by omega, le_rfl, Nat.zero_le _, fun _ =>
          pairColor2r_spec G (by omega) (by rw [hVc, hs2, mul_comm]) hAdm⟩
      · simp only [hs2, ↓reduceIte]
        have hs3 : 3 ≤ s := by omega
        by_cases hstr : ∀ u ∈ V, ∀ v ∈ V, G.Adj u v → degIn G V u + degIn G V v ≤ 2 * r - 1
        · simp only [decide_eq_true hstr, ↓reduceIte]
          exact ⟨by omega, Nat.zero_le _, le_rfl, fun _ => baseColorStrictOre_spec G (by omega) hs hVc hstr⟩
        · simp only [decide_eq_false hstr, Bool.false_eq_true, ↓reduceIte]
          cases hfx : (V.sort (· ≤ ·)).find? (fun x => decide (degIn G V x = 2 * r - 2)) with
          | some x =>
            dsimp only
            have hxV : x ∈ V := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hfx)
            have hdx : degIn G V x = 2 * r - 2 := by simpa using List.find?_some hfx
            set nl := (nbrsIn G V x).sort (· ≤ ·)
            cases hpair : nl.findSome? (fun y₁ => (nl.find? (fun y₂ => decide (G.Adj y₁ y₂))).map (fun y₂ => (y₁, y₂))) with
            | some yy =>
              obtain ⟨y₁, y₂⟩ := yy
              dsimp only
              obtain ⟨y₁', hy1'_m, hmap⟩ := List.exists_of_findSome?_eq_some hpair
              cases hfy2 : nl.find? (fun y₂ => decide (G.Adj y₁' y₂)) with
              | none => simp [hfy2] at hmap
              | some y₂' =>
                rw [hfy2] at hmap; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
                obtain ⟨h1, h2⟩ := hmap
                rw [h1] at hfy2 hy1'_m
                rw [h2] at hfy2
                have hy1 : y₁ ∈ nbrsIn G V x := (Finset.mem_sort (· ≤ ·)).mp hy1'_m
                have hy2 : y₂ ∈ nbrsIn G V x := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hfy2)
                have hy12 : G.Adj y₁ y₂ := by simpa using List.find?_some hfy2
                obtain ⟨hQV, hQc, hAdm', hLift⟩ := highDegAdj_spec G hr hAdm hxV hdx hy1 hy2 hy12
                set Q := highDegAdjSet G V x y₁ y₂ r
                have hcard' : (V \ Q).card = r * (s - 1) := by
                  rw [Finset.card_sdiff_of_subset hQV, hVc, hQc]
                  have : r * (s - 1) + r = r * s := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
                  omega
                have hrec := ih G (V \ Q) (s - 1) (by omega) (by omega) hcard' hAdm'
                cases hres : section6Solve r hr solveRes fuel G (V \ Q) (s - 1) with
                | mk c' rest =>
                  obtain ⟨red, pa, sc⟩ := rest
                  rw [hres] at hrec; dsimp only at hrec ⊢
                  obtain ⟨hred, hpa, hsc, hif⟩ := hrec
                  refine ⟨by omega, hpa, hsc, ?_⟩
                  intro hhit
                  have heq' := hif (by omega)
                  obtain ⟨c, hdl, _, hprop, hcnt⟩ := hLift c' heq'.1
                  rw [hdl, Option.getD_some]
                  exact ⟨hprop, fun i j => by rw [hcnt i, hcnt j, heq'.2 i j]⟩
            | none =>
              dsimp only
              have hind : IsIndep G (nbrsIn G V x) := by
                intro y₁ hy1 y₂ hy2 hadj
                have h1 := List.findSome?_eq_none_iff.mp hpair y₁ ((Finset.mem_sort (· ≤ ·)).mpr hy1)
                cases hfy2 : nl.find? (fun w => decide (G.Adj y₁ w)) with
                | some _ => simp [hfy2] at h1
                | none =>
                  have := List.find?_eq_none.mp hfy2 y₂ ((Finset.mem_sort (· ≤ ·)).mpr hy2)
                  simp [hadj] at this
              obtain ⟨hQdel, hQcard, hAdm', hLift⟩ := foldIndep_spec G hr hAdm hxV hdx hind
              set ps := pairConsecutive nl
              set Qdel := insert x (ps.map Prod.snd).toFinset
              set G' := foldGraph G ps
              have hcard' : (V \ Qdel).card = r * (s - 1) := by
                rw [Finset.card_sdiff_of_subset hQdel, hVc, hQcard]
                have : r * (s - 1) + r = r * s := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
                omega
              have hrec := ih G' (V \ Qdel) (s - 1) (by omega) (by omega) hcard' hAdm'
              cases hres : section6Solve r hr solveRes fuel G' (V \ Qdel) (s - 1) with
              | mk c' rest =>
                obtain ⟨red, pa, sc⟩ := rest
                rw [hres] at hrec; dsimp only at hrec ⊢
                obtain ⟨hred, hpa, hsc, hif⟩ := hrec
                refine ⟨by omega, hpa, hsc, ?_⟩
                intro hhit
                have heq' := hif (by omega)
                obtain ⟨c, hlf, hprop, hcnt⟩ := hLift c' heq'.1
                rw [hlf, Option.getD_some]
                exact ⟨hprop, fun i j => by rw [hcnt i, hcnt j, heq'.2 i j]⟩
          | none =>
            dsimp only
            cases hcl : findRClique G V r with
            | some Q =>
              dsimp only
              obtain ⟨hQV, hQc, hQcl⟩ := (findRClique_spec G (by omega) hAdm.1).1 Q hcl
              obtain ⟨hAdm', _, hLift⟩ := cliquePorts_spec G hr hAdm hQV hQc hQcl
              set G' := portGraph G V Q r
              have hcard' : (V \ Q).card = r * (s - 1) := by
                rw [Finset.card_sdiff_of_subset hQV, hVc, hQc]
                have : r * (s - 1) + r = r * s := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
                omega
              have hrec := ih G' (V \ Q) (s - 1) (by omega) (by omega) hcard' hAdm'
              cases hres : section6Solve r hr solveRes fuel G' (V \ Q) (s - 1) with
              | mk c' rest =>
                obtain ⟨red, pa, sc⟩ := rest
                rw [hres] at hrec; dsimp only at hrec ⊢
                obtain ⟨hred, hpa, hsc, hif⟩ := hrec
                refine ⟨by omega, hpa, hsc, ?_⟩
                intro hhit
                have heq' := hif (by omega)
                obtain ⟨c, hdl, _, hprop, hcnt⟩ := hLift c' heq'.1
                rw [hdl, Option.getD_some]
                exact ⟨hprop, fun i j => by rw [hcnt i, hcnt j, heq'.2 i j]⟩
            | none =>
              dsimp only
              exact ⟨by omega, Nat.zero_le _, Nat.zero_le _, fun h => by omega⟩

variable {r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- For larger ordinary components, run the deterministic chain on the smallest
divisible padded order. The Boolean reports reaching a base, not colorability. -/
def padded (hr : 3 ≤ r) (C : Finset (Fin N)) : Bool × (Fin N → Fin r) :=
  let s := (C.card + r - 1) / r
  let p := r * s - C.card
  let H := BicliqueTransfer.paddedGraph G p
  let W := BicliqueTransfer.paddedSet C p
  let out := section6Solve r hr (fun _ _ _ _ _ => ⟨0, by omega⟩) s H W s
  (decide (s ≤ out.2.1 + 1 ∨ 0 < out.2.2.1 ∨ 0 < out.2.2.2),
    fun v => out.1 (Fin.castAdd p v))

lemma padded_spec (hr : 3 ≤ r) {C : Finset (Fin N)} (hsize : r < C.card)
    (ha : IsAdmissibleOn G C r) (hh : (padded G hr C).1 = true) :
    BicliqueTransfer.IsEquitableOn G C r (padded G hr C).2 := by
  obtain ⟨hn, hlt, _, hs⟩ := padSize_bounds (by omega) (by omega) hsize
  set s := (C.card + r - 1) / r
  set p := r * s - C.card
  have hp : p < r := by omega
  have hpad := BicliqueTransfer.paddedSet_spec G (C := C) hp
  set H := BicliqueTransfer.paddedGraph G p
  set W := BicliqueTransfer.paddedSet C p
  have hW : W.card = r * s := hpad.1.trans (by omega)
  have hadm := hpad.2.2.2.2.2.1 ha
  let stop : ∀ (J : SimpleGraph (Fin (N + p))) [DecidableRel J.Adj],
      Finset (Fin (N + p)) → ℕ → Fin (N + p) → Fin r := fun _ _ _ _ _ => ⟨0, by omega⟩
  have hb := base_sound r hr stop s H W s le_rfl (by omega) hW hadm
  let out := section6Solve r hr stop s H W s
  change decide (s ≤ out.2.1 + 1 ∨ 0 < out.2.2.1 ∨ 0 < out.2.2.2) = true at hh
  have he : IsEqualOn H W r out.1 :=
    hb.2.2.2 (of_decide_eq_true hh)
  exact hpad.2.2.2.2.2.2 out.1 he

/-- Direct base cases use the same dedicated routines as the original solver. -/
def piece (hr : 3 ≤ r) (C : Finset (Fin N)) : Bool × (Fin N → Fin r) :=
  if C.card ≤ 2 * r ∨
      (∀ u ∈ C, ∀ v ∈ C, G.Adj u v → degIn G C u + degIn G C v ≤ 2 * r - 1) then
    (true, EqualityDecision.solveSmallOrStrictEquitable G r hr C)
  else padded G hr C

lemma immediate (hr : 3 ≤ r) {C : Finset (Fin N)}
    (h : C.card ≤ 2 * r ∨ HasOreOn G C (2 * r - 1)) :
    (piece G hr C).1 = true := by
  unfold piece
  rw [ite_eq_left (show C.card ≤ 2 * r ∨
    (∀ u ∈ C, ∀ v ∈ C, G.Adj u v → degIn G C u + degIn G C v ≤ 2 * r - 1) from h)]

lemma piece_spec (hr : 3 ≤ r) {C : Finset (Fin N)} (ha : IsAdmissibleOn G C r)
    (hh : (piece G hr C).1 = true) :
    BicliqueTransfer.IsEquitableOn G C r (piece G hr C).2 := by
  unfold piece at hh ⊢
  by_cases h : C.card ≤ 2 * r ∨
      (∀ u ∈ C, ∀ v ∈ C, G.Adj u v → degIn G C u + degIn G C v ≤ 2 * r - 1)
  · rw [ite_eq_left h]
    exact EqualityDecision.solveSmallOrStrictEquitable_spec G hr ha h
  rw [ite_eq_right h] at hh ⊢
  exact padded_spec G hr (by have := not_or.mp h; omega) ha hh

/-- The domain depends only on scans of the input. In particular, membership
does not depend on whether the returned labeling is proper or equitable. -/
def ReachesBase (hr : 3 ≤ r) : Prop :=
  ∀ C ∈ componentsOf G univ, BicliqueTransfer.classifyComp G r C =
    BicliqueTransfer.CompKind.ordinary → (piece G hr C).1 = true

def construct (hr : 3 ≤ r) : Option (Fin N → Fin r) × EqualityCost :=
  BicliqueTransfer.solveByComponents G univ r hr (fun C => (piece G hr C).2)

theorem construct_spec (hn : 1 ≤ N) (hr : 3 ≤ r) (ho : HasOreDegreeLe G (2 * r))
    (hd : ReachesBase G hr) :
    let res := construct G hr
    (res.1.isSome ↔ EquitablyColorable G r) ∧
    (∀ c, res.1 = some c → IsEquitableColoring G r c) ∧ res.2.Valid N := by
  have hu := (KKMS.hasOreOn_univ_iff G _).mpr ho
  have h := BicliqueTransfer.solveByComponents_spec G hr hu (fun C => (piece G hr C).2)
    (fun C hc hk => by
      obtain ⟨hsub, hne, hcl, hconn⟩ := (componentsOf_spec G univ).1 C hc
      have ha := (BicliqueTransfer.classifyComp_spec G hr hu hsub hne hcl hconn).2.2.2.2 hk
      exact piece_spec G hr ha (hd C hc hk))
  refine ⟨h.1.trans (EqualityDecision.equitablyColorableOn_univ_iff G r),
    fun c hc => (KKMS.isEquitableOn_univ_iff G r c).mp (h.2.1 c hc), ?_⟩
  have hv := h.2.2 (by simpa using hn)
  rwa [Finset.card_univ, Fintype.card_fin] at hv

end KKMS.ReductionChain
