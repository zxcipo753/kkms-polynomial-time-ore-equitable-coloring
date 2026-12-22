module

public import KKMS.ReductionChain
public import KKMS.Insertion

@[expose] public section

/-! Continue a reduction chain by inserting edges of the irreducible graph.
Return a coloring only after every insertion and every lift has succeeded. -/

namespace KKMS.ResidualChain

open SimpleGraph Finset

variable {N : ℕ}

def finish {r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (hr : 3 ≤ r) : Option (Fin N → Fin r) :=
  match (Insertion.run G V s hr).1 with
  | .done c => some c
  | .paused _ _ _ => none

lemma finish_spec {r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hc : V.card = r * s) (ho : HasOreOn G V (2 * r))
    (hk : ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q) :
    ∀ c, finish G V s hr = some c → IsEqualOn G V r c := by
  have h := (Insertion.run_spec G hr hs hc ho hk).2
  unfold finish
  cases he : (Insertion.run G V s hr).1 with
  | done g =>
    rw [he] at h
    intro c hcg
    cases hcg
    exact h
  | paused built tl g => intro c hcg; cases hcg

def solve (r : ℕ) (hr : 3 ≤ r) :
    ℕ → ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], Finset (Fin N) → ℕ → Option (Fin N → Fin r)
  | 0, _, _, _, _ => none
  | fuel + 1, G, _, V, s =>
    if s ≤ 1 then
      some (baseColor1r V r (by omega))
    else if s = 2 then
      some (pairColor2r G V r (by omega))
    else if decide (∀ u ∈ V, ∀ v ∈ V, G.Adj u v → degIn G V u + degIn G V v ≤ 2 * r - 1) then
      some (baseColorStrictOre G V r s (by omega))
    else
      -- Try Lemma 6.3 (`lem:fold`): find vertex `x ∈ V` of degree `2 * r - 2`
      match (V.sort (· ≤ ·)).find? (fun x => decide (degIn G V x = 2 * r - 2)) with
      | some x =>
        let nl := (nbrsIn G V x).sort (· ≤ ·)
        match nl.findSome? (fun y₁ => (nl.find? (fun y₂ => decide (G.Adj y₁ y₂))).map (fun y₂ => (y₁, y₂))) with
        | some (y₁, y₂) =>
          let Q := highDegAdjSet G V x y₁ y₂ r
          (solve r hr fuel G (V \ Q) (s - 1)).bind (directListLift G V Q)
        | none =>
          let ps := pairConsecutive nl
          let Qdel := insert x (ps.map Prod.snd).toFinset
          let G' := foldGraph G ps
          (solve r hr fuel G' (V \ Qdel) (s - 1)).bind (liftFold G V x ps r)
      | none =>
        -- Try Lemma 6.4 (`lem:ports`): find an `r`-clique `Q`
        match findRClique G V r with
        | some Q =>
          let G' := portGraph G V Q r
          (solve r hr fuel G' (V \ Q) (s - 1)).bind (directListLift G V Q)
        | none =>
          finish G V s hr

set_option maxHeartbeats 1600000 in
theorem solve_spec (r : ℕ) (hr : 3 ≤ r) :
    ∀ (fuel : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V : Finset (Fin N)) (s : ℕ),
      s ≤ fuel → 1 ≤ s → V.card = r * s → IsAdmissibleOn G V r →
      ∀ c, solve r hr fuel G V s = some c → IsEqualOn G V r c := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ s hle hs _ _; omega
  | succ fuel ih =>
    intro G _ V s hle hs hVc hAdm
    dsimp only [solve]
    by_cases hs1 : s ≤ 1
    · simp only [hs1, ↓reduceIte]
      have hs_eq : s = 1 := by omega
      intro c he
      cases he
      exact baseColor1r_spec G (by omega) (by rw [hVc, hs_eq, mul_one])
    · simp only [hs1, ↓reduceIte]
      by_cases hs2 : s = 2
      · simp only [hs2, ↓reduceIte]
        intro c he
        cases he
        exact pairColor2r_spec G (by omega) (by rw [hVc, hs2, mul_comm]) hAdm
      · simp only [hs2, ↓reduceIte]
        by_cases hstr : ∀ u ∈ V, ∀ v ∈ V, G.Adj u v → degIn G V u + degIn G V v ≤ 2 * r - 1
        · simp only [decide_eq_true hstr, ↓reduceIte]
          intro c he
          cases he
          exact baseColorStrictOre_spec G (by omega) hs hVc hstr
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
                cases hres : solve r hr fuel G (V \ Q) (s - 1) with
                | none => intro c he; cases he
                | some c' =>
                  have heq' := hrec c' hres
                  obtain ⟨c, hlf, _, hprop, hcnt⟩ := hLift c' heq'.1
                  change ∀ f, directListLift G V Q c' = some f → IsEqualOn G V r f
                  rw [hlf]
                  intro f he
                  cases he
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
              cases hres : solve r hr fuel G' (V \ Qdel) (s - 1) with
              | none => intro c he; cases he
              | some c' =>
                have heq' := hrec c' hres
                obtain ⟨c, hlf, hprop, hcnt⟩ := hLift c' heq'.1
                change ∀ f, liftFold G V x ps r c' = some f → IsEqualOn G V r f
                rw [hlf]
                intro f he
                cases he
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
              cases hres : solve r hr fuel G' (V \ Q) (s - 1) with
              | none => intro c he; cases he
              | some c' =>
                have heq' := hrec c' hres
                obtain ⟨c, hlf, _, hprop, hcnt⟩ := hLift c' heq'.1
                change ∀ f, directListLift G V Q c' = some f → IsEqualOn G V r f
                rw [hlf]
                intro f he
                cases he
                exact ⟨hprop, fun i j => by rw [hcnt i, hcnt j, heq'.2 i j]⟩
            | none =>
              dsimp only
              apply finish_spec G hr hs hVc hAdm.1
              intro Q hQV hQc hclique
              have h := (findRClique_spec G (by omega) hAdm.1).2 ⟨Q,hQV,hQc,hclique⟩
              rw [hcl] at h
              exact Bool.false_ne_true h

variable {r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

def padded (hr : 3 ≤ r) (C : Finset (Fin N)) : Option (Fin N → Fin r) :=
  let s := (C.card + r - 1) / r
  let p := r * s - C.card
  let H := BicliqueTransfer.paddedGraph G p
  let W := BicliqueTransfer.paddedSet C p
  (solve r hr s H W s).map (fun g v => g (Fin.castAdd p v))

lemma padded_spec (hr : 3 ≤ r) {C : Finset (Fin N)} (hsize : r < C.card)
    (ha : IsAdmissibleOn G C r) {c : Fin N → Fin r} (hh : padded G hr C = some c) :
    BicliqueTransfer.IsEquitableOn G C r c := by
  obtain ⟨hn, hlt, _, hs⟩ := padSize_bounds (by omega) (by omega) hsize
  set s := (C.card + r - 1) / r
  set p := r * s - C.card
  have hp : p < r := by omega
  have hpad := BicliqueTransfer.paddedSet_spec G (C := C) hp
  set H := BicliqueTransfer.paddedGraph G p
  set W := BicliqueTransfer.paddedSet C p
  have hW : W.card = r * s := hpad.1.trans (by omega)
  have hadm := hpad.2.2.2.2.2.1 ha
  change (solve r hr s H W s).map (fun g v => g (Fin.castAdd p v)) = some c at hh
  cases he : solve r hr s H W s with
  | none => rw [he] at hh; cases hh
  | some g =>
    rw [he] at hh
    cases hh
    exact hpad.2.2.2.2.2.2 g (solve_spec r hr s H W s le_rfl (by omega) hW hadm g he)

/-- Evaluate the cheap base test first. A successful insertion run can
also discharge a component beyond the base cases. -/
def piece (hr : 3 ≤ r) (C : Finset (Fin N)) : Option (Fin N → Fin r) :=
  if C.card ≤ r then some (EqualityDecision.solveSmallOrStrictEquitable G r hr C)
  else padded G hr C

lemma piece_spec (hr : 3 ≤ r) {C : Finset (Fin N)} (ha : IsAdmissibleOn G C r)
    {c : Fin N → Fin r} (hh : piece G hr C = some c) :
    BicliqueTransfer.IsEquitableOn G C r c := by
  unfold piece at hh
  by_cases h : C.card ≤ r
  · rw [ite_eq_left h] at hh
    cases hh
    exact EqualityDecision.solveSmallOrStrictEquitable_spec G hr ha (Or.inl (by omega))
  rw [ite_eq_right h] at hh
  exact padded_spec G hr (by omega) ha hh

end KKMS.ResidualChain
