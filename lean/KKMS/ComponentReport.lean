module

public import KKMS.LinearDecision

@[expose] public section

namespace KKMS.Linear

open SimpleGraph Finset SpecGate
open EqualityDecision (connectedComponent_iff_mem_componentsOf isCliqueException_iff_on
  isOddShoreBiclique_iff_on)

variable {n r : ℕ}

def describe (S : Finset (Fin n)) : BicliqueTransfer.CompKind n → Option (ComponentReport n)
  | .clique => some (S, none)
  | .oddBiclique A B => some (S, some (A,B))
  | .ordinary => none

lemma describe_none (S : Finset (Fin n)) (t : BicliqueTransfer.CompKind n) :
    describe S t = none ↔ t = .ordinary := by
  cases t <;> simp [describe]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def report (r : ℕ) : Option (ComponentReport n) :=
  (components G).1.findSome? (fun S => describe S (classify G r S))

set_option maxHeartbeats 600000 in
theorem report_spec (hr : 3 ≤ r) (ho : HasOreDegreeLe G (2 * r)) :
    (report G r = none ↔ IsAdmissible G r) ∧
    ∀ e, report G r = some e → ValidReport G r e := by
  have hu := (KKMS.hasOreOn_univ_iff G _).mpr ho
  have hp := (componentsOf_spec G univ).1
  have hm := connectedComponent_iff_mem_componentsOf G
  unfold report
  rw [(components_spec G).1, classify_eq]
  constructor
  · rw [List.findSome?_eq_none_iff]
    constructor
    · intro h
      refine ⟨ho, ?_⟩
      intro C he
      classical
      let S := univ.filter (fun v => G.connectedComponentMk v = C)
      have hs : S ∈ componentsOf G univ := (hm.1 C).1
      have hsC : ∀ v, v ∈ S ↔ v ∈ C.supp := (hm.1 C).2
      obtain ⟨hsub, hne, hcl, hconn⟩ := hp S hs
      have hh := (BicliqueTransfer.classifyComp_spec G hr hu hsub hne hcl hconn).2.2.2.1.mp
        ((describe_none S _).mp (h S hs))
      rcases he with he | he
      · exact hh.1 ((isCliqueException_iff_on G hsC).mp he)
      · exact hh.2 ((isOddShoreBiclique_iff_on G (hasOreOn_mono_vertices hsub hu) hsC).mp he)
    · intro ha S hs
      obtain ⟨C, hsC⟩ := hm.2 S hs
      obtain ⟨hsub, hne, hcl, hconn⟩ := hp S hs
      apply (describe_none S _).mpr
      apply (BicliqueTransfer.classifyComp_spec G hr hu hsub hne hcl hconn).2.2.2.1.mpr
      exact ⟨fun h => ha.2 C (Or.inl ((isCliqueException_iff_on G hsC).mpr h)),
        fun h => ha.2 C (Or.inr ((isOddShoreBiclique_iff_on G
          (hasOreOn_mono_vertices hsub hu) hsC).mpr h))⟩
  · intro e he
    obtain ⟨S, hs, hit⟩ := List.exists_of_findSome?_eq_some he
    obtain ⟨C, hsC⟩ := hm.2 S hs
    obtain ⟨hsub, hne, hcl, hconn⟩ := hp S hs
    have ht := BicliqueTransfer.classifyComp_spec G hr hu hsub hne hcl hconn
    change describe S (BicliqueTransfer.classifyComp G r S) = some e at hit
    cases hc : BicliqueTransfer.classifyComp G r S with
    | ordinary => rw [hc] at hit; cases hit
    | clique =>
      rw [hc] at hit
      change some (S, none) = some e at hit
      cases hit
      have hk := ht.1.mp hc
      exact ⟨C, hsC, (isCliqueException_iff_on G hsC).mpr hk, hk⟩
    | oddBiclique A B =>
      rw [hc] at hit
      change some (S, some (A,B)) = some e at hit
      cases hit
      have hb := ht.2.2.1.mp ⟨A,B,hc⟩
      exact ⟨C, hsC, (isOddShoreBiclique_iff_on G
        (hasOreOn_mono_vertices hsub hu) hsC).mpr hb, ht.2.1 A B hc⟩

theorem theorem1_7_componentReport : SpecGate.Theorem1_7_ComponentReportStmt :=
  ⟨fun _ r G _ => report G r, fun _ _ hr G _ => report_spec G hr⟩

end KKMS.Linear
