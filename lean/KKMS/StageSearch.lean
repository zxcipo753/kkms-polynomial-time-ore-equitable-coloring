module

public import KKMS.PortTrials
public import KKMS.LocalSearch

@[expose] public section

namespace KKMS.StageSearch

open SimpleGraph Imbalance ImbalanceRegular

variable {N r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- At most 25 port tests, and at most one for large palettes.
The last field counts the template trials. There are no templates
for r ≥ 6. -/
def portTest (V Q : Finset (Fin N)) (f : Fin N → Fin r) :
    Option (Fin N × Fin N) × ℕ × ℕ :=
  if 6 ≤ r then
    match PortTrials.largeTrial G V Q f with
    | none => (none, 0, 0)
    | some (xy, cost) => (some xy, 1, cost.images)
  else findNonBasicPortPair G V Q r

lemma images_zero (V : Finset (Fin N)) (hr : 6 ≤ r) :
    (Linear.rigidity G V r 0).2.images = 0 := by
  have ht : templatesFor r = [] := by
    rw [show r = (r - 6) + 6 by omega]
    rfl
  have hzero : (removeAllTemplates G V r).2.1 = 0 := by
    simp only [removeAllTemplates, ht, removeAllTemplates.go]
  unfold Linear.rigidity
  by_cases hd : ∀ v ∈ V, degIn G V v ≤ r
  · rw [ite_eq_left hd]
    exact hzero
  simp only [ite_eq_right hd, Linear.trivialCost]

lemma trial_images {V Q : Finset (Fin N)} {f : Fin N → Fin r}
    {x y : Fin N} {cost : LinearDecisionCost} (hr : 6 ≤ r)
    (h : PortTrials.largeTrial G V Q f = some ((x,y),cost)) : cost.images = 0 := by
  unfold PortTrials.largeTrial at h
  dsimp only at h
  split at h
  next =>
    have hs := congrArg (fun z : (Fin N × Fin N) × LinearDecisionCost => z.2.images)
      (Option.some.inj h)
    rw [← hs]
    simp only [PortTrials.select]
    split
    · split <;> exact images_zero _ _ hr
    · exact images_zero _ _ hr
  next => cases h

set_option maxHeartbeats 800000 in
theorem portTest_spec {V Q : Finset (Fin N)} {s : ℕ} {f : Fin N → Fin r}
    (hr : 3 ≤ r) (hDeg : ∀ v ∈ V, degIn G V v ≤ r)
    (hcard : V.card = r * s) (heq : IsEqualOn G V r f)
    (hnotbd : ¬ HasBasicDecomp G V r)
    (hQV : Q ⊆ V) (hQc : Q.card = r) (hQcl : IsCliqueIn G Q)
    (hall1 : ∀ q ∈ Q, degIn G (V \ Q) q = 1) :
    let P := Q.biUnion (fun q => nbrsIn G (V \ Q) q)
    let res := portTest G V Q f
    res.2.1 ≤ 25 ∧
    res.2.2 ≤ res.2.1 * (6 * (2 * 5 ^ 11 - 2) * V.card) ∧
    ∃ x y, res.1 = some (x, y) ∧ x ∈ P ∧ y ∈ P ∧ x ≠ y ∧
      (∀ u ∈ V \ Q, degIn (addEdge G x y) (V \ Q) u ≤ r) ∧
      (∀ K ⊆ V \ Q, K.card = r + 1 → ¬ IsCliqueIn (addEdge G x y) K) ∧
      ¬ HasBasicDecomp (addEdge G x y) (V \ Q) r := by
  unfold portTest
  by_cases h6 : 6 ≤ r
  · obtain ⟨x, hx, y, hy, cost, hc, hf, he, hd, hn, _⟩ :=
      PortTrials.largeTrial_spec G h6 hDeg hnotbd heq hcard hQV hQc hQcl hall1
    rw [ite_eq_left h6, hc]
    have hz := trial_images G h6 hc
    exact ⟨show 1 ≤ 25 by decide, hz.le.trans (Nat.zero_le _), x, y, rfl, hx, hy,
      fun e => hf (congrArg f e), hd, kFree_succ_of_properOn _ he.1, hn⟩
  rw [ite_eq_right h6]
  have hh := findNonBasicPortPair_spec G hr hDeg (kFree_succ_of_properOn G heq.1)
    hnotbd hQV hQc hQcl hall1
  have hp : (Q.biUnion (fun q => nbrsIn G (V \ Q) q)).card ≤ 5 := by
    calc _ ≤ ∑ q ∈ Q, (nbrsIn G (V \ Q) q).card := Finset.card_biUnion_le
         _ = ∑ _q ∈ Q, (1 : ℕ) := Finset.sum_congr rfl hall1
         _ = r := by simp [hQc]
         _ ≤ 5 := by omega
  exact ⟨hh.1.trans (Nat.mul_le_mul hp hp), hh.2⟩

/-- The stage driver enters this search only at the three small palettes. -/
def depth (r : ℕ) := if 6 ≤ r then 1 else if r = 4 then 3 else 2

def switches (V : Finset (Fin N)) (f : Fin N → Fin r) : Option (Fin N → Fin r) :=
  SwitchRadius.search G V (depth r) f

theorem switches_spec {V : Finset (Fin N)} {s : ℕ} {f : Fin N → Fin r}
    (hr : 3 ≤ r) (hc : V.card = r * s) (ho : HasOreOn G V (2 * r))
    (he : IsEqualOn G V r f) :
    (switches G V f = none ↔ trialSwaps G V r (depth r) f = none) ∧
      ∀ c, switches G V f = some c → IsNearOn G V r c := by
  exact SwitchRadius.search_spec G V hr hc ho f he (depth r)

/-- Number of mutual switch states reserved for a terminal search.
The separate three-color cycle routine does not use this reserve. -/
def stateBound (n : ℕ) : ℕ := 1 + n ^ 2 + n * (1 + (6 ^ 7) ^ 2) ^ 3

theorem local_states (V : Finset (Fin N)) (hd : ∀ v ∈ V, degIn G V v ≤ 5) (k : ℕ) :
    (∑ x ∈ V, SwitchRadius.nodes (SwitchRadius.ball G V x (2 * depth k + 1)).card
      (depth k)) ≤ stateBound V.card :=
  (SwitchRadius.search_size G hd (by unfold depth; split_ifs <;> decide : depth k ≤ 3)).trans
    (Nat.le_add_left _ _)

lemma state_mono {n m : ℕ} (h : n ≤ m) : stateBound n ≤ stateBound m :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.pow_le_pow_left h 2) 1)
    (Nat.mul_le_mul_right _ h)

lemma state_pos (n : ℕ) : 1 ≤ stateBound n := by
  unfold stateBound
  omega

end KKMS.StageSearch
