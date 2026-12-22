module

public import KKMS.ResidualChain

@[expose] public section

/-! Additional domains for Section 8. Test the degree cap on the current
ordinary component after each reduction. Exceptional components are handled
by the transfer routine and need no such cap. -/

namespace KKMS.MixedConstruction

open SimpleGraph Finset

variable {n r : ℕ}

/-- Every successful reduction deletes four vertices. A failure to find
a suitable next reduction is distinct from a negative coloring decision. -/
def peelFour :
    ℕ → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Finset (Fin n) → Option (Fin n → Fin 4)
  | 0, _, _, _ => none
  | fuel + 1, G, _, C =>
    if ∀ u ∈ C, degIn G C u ≤ 4 then
      some (RepairFour.solveOrdinaryFourEquitable G C)
    else
      match findRClique G C 4 with
      | none => none
      | some Q =>
        (peelFour fuel (portGraph G C Q 4) (C \ Q)).bind (directListLift G C Q)

theorem cap (fuel : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C : Finset (Fin n)} (hd : ∀ u ∈ C, degIn G C u ≤ 4) :
    peelFour (fuel + 1) G C = some (RepairFour.solveOrdinaryFourEquitable G C) := by
  rw [peelFour, ite_eq_left hd]

set_option maxHeartbeats 600000 in
theorem peelFour_spec (fuel : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C : Finset (Fin n)} (ha : IsAdmissibleOn G C 4)
    {c : Fin n → Fin 4} (hc : peelFour fuel G C = some c) :
    BicliqueTransfer.IsEquitableOn G C 4 c := by
  induction fuel generalizing G C c with
  | zero => rw [peelFour] at hc; cases hc
  | succ fuel ih =>
    by_cases hd : ∀ u ∈ C, degIn G C u ≤ 4
    · rw [cap fuel G hd] at hc
      cases hc
      exact RepairFour.solveOrdinaryFourEquitable_spec G ha hd
    rw [peelFour, ite_eq_right hd] at hc
    cases hq : findRClique G C 4 with
    | none => rw [hq] at hc; cases hc
    | some Q =>
      rw [hq] at hc
      obtain ⟨hs, hsize, hcl⟩ := (findRClique_spec G (by decide) ha.1).1 Q hq
      obtain ⟨ha', _, hlift⟩ := cliquePorts_spec G (by decide) ha hs hsize hcl
      change (peelFour fuel (portGraph G C Q 4) (C \ Q)).bind
        (directListLift G C Q) = some c at hc
      cases hr : peelFour fuel (portGraph G C Q 4) (C \ Q) with
      | none => rw [hr] at hc; cases hc
      | some g =>
        have hg := ih _ ha' hr
        obtain ⟨f, hf, _, hproper, hcount⟩ := hlift g hg.1
        rw [hr] at hc
        change directListLift G C Q g = some c at hc
        rw [hf] at hc
        cases hc
        refine ⟨hproper, fun i j => ?_⟩
        rw [hcount i, hcount j]
        exact Nat.add_le_add_right (hg.2 i j) 1

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def continueChain (hr : 3 ≤ r) (C : Finset (Fin n)) : Fin n → Fin r :=
  let out := ReductionChain.piece G hr C
  if out.1 then out.2 else (ResidualChain.piece G hr C).getD out.2

lemma continueChain_spec (hr : 3 ≤ r) {C : Finset (Fin n)} (ha : IsAdmissibleOn G C r)
    (hs : (ReductionChain.piece G hr C).1 = true ∨ (ResidualChain.piece G hr C).isSome) :
    BicliqueTransfer.IsEquitableOn G C r (continueChain G hr C) := by
  unfold continueChain
  dsimp only
  by_cases h : (ReductionChain.piece G hr C).1 = true
  · rw [ite_eq_left h]
    exact ReductionChain.piece_spec G hr ha h
  rw [ite_eq_right h]
  have hhit := hs.resolve_left h
  cases he : ResidualChain.piece G hr C with
  | none => rw [he] at hhit; exact (Bool.false_ne_true hhit).elim
  | some c => exact ResidualChain.piece_spec G hr ha he

def ordinary (hr : 3 ≤ r) (C : Finset (Fin n)) : Fin n → Fin r :=
  if h3 : r = 3 then
    fun v => (BicliqueTransfer.solveOrdinaryThreeEquitable G C v).cast h3.symm
  else if h4 : r = 4 then
    match peelFour (C.card / 4 + 1) G C with
    | some f => fun v => (f v).cast h4.symm
    | none => continueChain G hr C
  else continueChain G hr C

def SupportedOn (hr : 3 ≤ r) (C : Finset (Fin n)) : Prop :=
  r = 3 ∨ (r = 4 ∧ (peelFour (C.card / 4 + 1) G C).isSome) ∨
    (ReductionChain.piece G hr C).1 = true ∨ (ResidualChain.piece G hr C).isSome

lemma ordinary_spec (hr : 3 ≤ r) {C : Finset (Fin n)} (ha : IsAdmissibleOn G C r)
    (hs : SupportedOn G hr C) :
    BicliqueTransfer.IsEquitableOn G C r (ordinary G hr C) := by
  unfold ordinary
  unfold SupportedOn at hs
  by_cases h3 : r = 3
  · rw [dite_eq_left h3]
    subst r
    exact BicliqueTransfer.solveOrdinaryThreeEquitable_spec G ha
  rw [dite_eq_right h3]
  have hs' := hs.resolve_left h3
  by_cases h4 : r = 4
  · rw [dite_eq_left h4]
    subst r
    cases hp : peelFour (C.card / 4 + 1) G C with
    | some f => exact peelFour_spec _ G ha hp
    | none =>
      have h := hs'.resolve_left (by intro h; rw [hp] at h; exact Bool.false_ne_true h.2)
      exact continueChain_spec G hr ha h
  rw [dite_eq_right h4]
  exact continueChain_spec G hr ha (hs'.resolve_left (fun h => h4 h.1))

def Supported (hr : 3 ≤ r) : Prop :=
  ∀ C ∈ componentsOf G univ, BicliqueTransfer.classifyComp G r C =
    BicliqueTransfer.CompKind.ordinary → SupportedOn G hr C

lemma four_components (hr : 3 ≤ 4)
    (hd : ∀ C ∈ componentsOf G univ, BicliqueTransfer.classifyComp G 4 C =
      BicliqueTransfer.CompKind.ordinary → ∀ v ∈ C, degIn G C v ≤ 4) :
    Supported G hr := by
  intro C hc hk
  refine Or.inr (Or.inl ⟨rfl, ?_⟩)
  rw [cap _ G (hd C hc hk)]
  rfl

theorem includes_chain (hr : 3 ≤ r) (hh : ReductionChain.ReachesBase G hr) :
    Supported G hr :=
  fun C hc hk => Or.inr (Or.inr (Or.inl (hh C hc hk)))

def construct (hr : 3 ≤ r) : Option (Fin n → Fin r) × EqualityCost :=
  BicliqueTransfer.solveByComponents G univ r hr (ordinary G hr)

theorem construct_spec (hn : 1 ≤ n) (hr : 3 ≤ r) (ho : HasOreDegreeLe G (2 * r))
    (hd : Supported G hr) :
    SpecGate.ReductionChainResult G r (construct G hr) := by
  have hu := (KKMS.hasOreOn_univ_iff G _).mpr ho
  have h := BicliqueTransfer.solveByComponents_spec G hr hu (ordinary G hr)
    (fun C hc hk => by
      obtain ⟨hsub, hne, hcl, hconn⟩ := (componentsOf_spec G univ).1 C hc
      have ha := (BicliqueTransfer.classifyComp_spec G hr hu hsub hne hcl hconn).2.2.2.2 hk
      exact ordinary_spec G hr ha (hd C hc hk))
  refine ⟨h.1.trans (EqualityDecision.equitablyColorableOn_univ_iff G r),
    fun c hc => (KKMS.isEquitableOn_univ_iff G r c).mp (h.2.1 c hc), ?_⟩
  have hv := h.2.2 (by simpa using hn)
  rwa [Finset.card_univ, Fintype.card_fin] at hv

end KKMS.MixedConstruction
