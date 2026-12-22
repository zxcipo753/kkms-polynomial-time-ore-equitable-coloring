module

public import KKMS.Insertion
public import KKMS.HelperChoice

@[expose] public section

namespace KKMS.PhaseResults

open SimpleGraph Finset FixedPhase

theorem theorem1_7_soloFive : SpecGate.Theorem1_7_SoloFiveStmt := by
  refine ⟨fun _ s G _ S => SoloFive.repair G univ S 0 s, ?_⟩
  intro n s G _ S hc hd hk hs hi hmeet
  have hdeg (x : Fin n) (_hx : x ∈ univ) : degIn G univ x ≤ 5 := by
    rw [degIn_univ]
    exact (G.degree_le_maxDegree x).trans hd
  have hfree (Q : Finset (Fin n)) (_hq : Q ⊆ univ) (he : Q.card = 5) :
      ¬ IsCliqueIn G Q := fun h => hk Q ⟨by intro x hx y hy hne; exact h x hx y hy hne, he⟩
  have hstate : RepairFour.CleanState G univ s S := by
    refine ⟨subset_univ _, hs, hi, ?_⟩
    intro x hx
    obtain ⟨z,hz,he⟩ := hmeet x (mem_sdiff.mp hx).2
    exact card_pos.mpr ⟨z,(mem_nbrsIn G).mpr ⟨hz,he⟩⟩
  have hu : (univ : Finset (Fin n)).card = 5 * s := by rw [card_univ, Fintype.card_fin, hc]
  obtain ⟨g, hg, hres⟩ := SoloFive.repair_spec G hu hdeg hfree hstate 0
  refine ⟨g, hg, ?_⟩
  rcases hres with he | ⟨j,h,ha⟩
  · exact Or.inl ((isEqualOn_univ_iff G 5 g).mp he)
  have hn : IsNearOn G univ 5 g :=
    ⟨h.proper, s, 0, j, h.ne, h.short, h.long, h.full⟩
  refine Or.inr ⟨(isNearOn_univ_iff G 5 g).mp hn, h.short, ?_⟩
  have hacc := accessibleClasses_spec G univ 5 g 0
  obtain ⟨k,hk'⟩ := card_pos.mp (show 0 < ((accessibleClasses G univ 5 g 0).erase 0).card by
    rw [card_erase_of_mem hacc.1]; omega)
  obtain ⟨hne, hm⟩ := mem_erase.mp hk'
  obtain ⟨p, _, hp, hp1, h0, hl⟩ := hacc.2.2 k hm
  have hp2 : 2 ≤ p.length := by
    by_contra hh
    have e : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
    rw [h0, hl] at e
    exact hne e
  have hlast := hp.2 (p.length - 2) (by omega)
  have hidx : p.length - 2 + 1 = p.length - 1 := by omega
  have hz : p[p.length - 2 + 1]'(by omega) = 0 := by simpa only [hidx] using hl
  rw [hz] at hlast
  obtain ⟨x, hx, hmem, hno⟩ := hlast
  exact ⟨x, fun e => hx ((mem_filter.mp hmem).2.symm.trans e), hno⟩

theorem theorem1_8_accessPhase : SpecGate.Theorem1_8_AccessPhaseStmt := by
  refine ⟨fun _ r G _ f i j => (shift G univ f i j, accessibleClasses G univ r f i), ?_⟩
  intro n r s G _ f i j hd hp hn hi hj hf
  have h : Near G univ f s i j :=
    ⟨(isProperOn_univ_iff G r f).mpr hp, hn, hi, hj, hf⟩
  have hdeg (x : Fin n) (_hx : x ∈ univ) : degIn G univ x ≤ r := by
    rw [degIn_univ]
    exact (G.degree_le_maxDegree x).trans hd
  have ha := accessibleClasses_spec G univ r f i
  have ht := shift_spec G h
  refine ⟨ha.1, ht.1, fun g he => (isEqualOn_univ_iff G r g).mp (ht.2 g he), ?_, ?_⟩
  · intro k hk
    obtain ⟨p, _, hpath, hh⟩ := ha.2.2 k hk
    refine ⟨p, hpath.1, hh, ?_⟩
    intro t hlen
    obtain ⟨x, _, hx, he⟩ := hpath.2 t hlen
    exact ⟨x,(mem_filter.mp hx).2,he⟩
  · intro he
    have hl : j ∈ colors G univ f i := mem_sdiff.mpr ⟨mem_univ _, ht.1.mp he⟩
    have hlt : (colors G univ f i).card < r := by
      have hpos := card_pos.mpr (show (accessibleClasses G univ r f i).Nonempty from ⟨i,ha.1⟩)
      have hr := i.isLt
      rw [colors, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    exact ⟨card_pos.mpr ⟨j,hl⟩, hlt, FixedPhase.size G h he, capacity G h he hdeg,
      fun _ hx => induced_degree G hdeg hx, fun _ hx _ hk => contacts G hx hk⟩

theorem theorem1_8_contactMatching : SpecGate.Theorem1_8_ContactMatchingStmt := by
  refine ⟨fun _ G _ D X =>
    let out := ExposureQueue.solve G D X
    (out.1.used, out.1.mate, ExposureQueue.exposed D out.1 out.2.1, out.2.2), ?_⟩
  intro n G _ D X
  have h := ExposureQueue.solve_spec G D X
  exact ⟨h.2.2.2.2,h.1.sub,h.1.hits,h.1.inj,sdiff_subset,h.2.2.2.1,fun Z p hz hp hi =>
    h.2.2.1 ⟨Z,p⟩ ⟨hz,hp,hi⟩⟩

end KKMS.PhaseResults
