module

public import KKOre.Basic
public import Mathlib.Tactic.Linarith

/-!
# Universe Lifting and Corollaries of Kierstead–Kostochka Conjecture 3

Derives:
1. Universe-polymorphic `kierstead_kostochka_ore.{u}` from `kierstead_kostochka_ore.{0}`
   via `Fintype.equivFin`.
2. `chen_lih_wu.{u}` (1994 Chen–Lih–Wu Conjecture for all `r ≥ 3`).
3. `kierstead_kostochka_2008_thm1.{u}` (2008 Kierstead–Kostochka Theorem 1 for all `r ≥ 2`).
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate

namespace KKOre

section Corollaries
open Classical

/-- Lift `kierstead_kostochka_ore.{0}` to arbitrary universe `u` via `Fintype.equivFin`. -/
theorem kierstead_kostochka_ore_of_zero.{u} (h0 : KKOre.SpecGate.kierstead_kostochka_ore.{0}) :
    KKOre.SpecGate.kierstead_kostochka_ore.{u} := by
  intro V _ G _ r hr hore hnoK hnoB
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let instG' : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hIso : G ≃g G' := { toEquiv := e, map_rel_iff' := fun {a b} => by simp [G'] }
  have hadmG : IsAdmissible r G := by
    refine ⟨hore, fun C hforb => ?_⟩
    rcases hforb with hK | ⟨m, hodd, hm1, hm2, hB⟩
    · exact hnoK C hK
    · exact hnoB C m hodd hm1 hm2 hB
  have hadmG' : IsAdmissible r G' := isAdmissible_of_iso hIso hadmG
  have hcol' : EquitablyColorableFin G' r :=
    h0 G' hr hadmG'.1 (fun C hK => hadmG'.2 C (Or.inl hK))
      (fun C m hodd hm1 hm2 hB => hadmG'.2 C (Or.inr ⟨m, hodd, hm1, hm2, hB⟩))
  exact equitablyColorableFin_of_iso hIso hcol'

/-- Derive the 1994 Chen–Lih–Wu Conjecture (`r ≥ 3`) from `kierstead_kostochka_ore`. -/
theorem chen_lih_wu_of_ore.{u} (hKK : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.chen_lih_wu.{u} := by
  intro V _ G _ r hr hconn hmaxDeg hnoK hnoB
  have hore : HasOreDegreeLe G (2 * r) := fun x y _ => by
    have hx : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
    have hy : G.degree y ≤ G.maxDegree := G.degree_le_maxDegree y
    omega
  have hcomp_iso : ∀ C : G.ConnectedComponent, Nonempty (G.induce C.supp ≃g G) := by
    intro C
    obtain ⟨w, hw⟩ := C.exists_rep
    have hall : ∀ v : V, v ∈ C.supp := fun v =>
      (ConnectedComponent.mem_supp_iff C v).mpr ((ConnectedComponent.eq.mpr (hconn v w)).trans hw)
    exact ⟨{ toFun := fun z => z.1
             invFun := fun v => ⟨v, hall v⟩
             left_inv := fun _ => Subtype.ext rfl
             right_inv := fun _ => rfl
             map_rel_iff' := Iff.rfl }⟩
  refine hKK G hr hore ?_ ?_
  · rintro C ⟨φ⟩
    rcases hcomp_iso C with ⟨ψ⟩
    exact hnoK ⟨ψ.symm.trans φ⟩
  · rintro C m hodd hm1 hm2 ⟨φ⟩
    rcases hcomp_iso C with ⟨ψ⟩
    have e : G ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m)) := ψ.symm.trans φ
    by_cases hmr : m = r
    · subst hmr
      have heq : 2 * m - m = m := by omega
      let eSym : completeBipartiteGraph (Fin m) (Fin (2 * m - m)) ≃g completeBipartiteGraph (Fin m) (Fin m) :=
        { toEquiv := Equiv.sumCongr (Equiv.refl _) (finCongr heq)
          map_rel_iff' := by
            rintro (a | a) (b | b) <;> simp }
      exact hnoB hodd ⟨e.trans eSym⟩
    · by_cases hlt : m < r
      · -- Some `inl` vertex has degree `2 * r - m ≥ r + 1`, contradicting `G.maxDegree ≤ r`!
        let v := e.symm (.inl ⟨0, by omega⟩)
        have hdv : G.degree v = 2 * r - m := by
          have h1 := (e.degree_eq v).symm
          rw [RelIso.apply_symm_apply, degree_completeBipartiteGraph_inl] at h1
          exact h1
        have hle : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
        omega
      · -- `m > r`: some `inr` vertex has degree `m ≥ r + 1`, contradicting `G.maxDegree ≤ r`!
        let v := e.symm (.inr ⟨0, by omega⟩)
        have hdv : G.degree v = m := by
          have h1 := (e.degree_eq v).symm
          rw [RelIso.apply_symm_apply, degree_completeBipartiteGraph_inr] at h1
          exact h1
        have hle : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
        omega

/-- Derive 2008 Kierstead–Kostochka Theorem 1 (`θ(G) ≤ 2r + 1` → equitable `(r + 1)`-coloring, `r ≥ 2`)
from `kierstead_kostochka_ore` at `r + 1`. -/
theorem kierstead_kostochka_2008_thm1_of_ore.{u} (hKK : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.kierstead_kostochka_2008_thm1.{u} := by
  intro V _ G _ r hr hore
  have hr1 : 3 ≤ r + 1 := by omega
  have hore1 : HasOreDegreeLe G (2 * (r + 1)) := fun x y hxy => by
    have := hore x y hxy; omega
  have hdeg_comp_le : ∀ (C : G.ConnectedComponent) (z : C.supp),
      (G.induce C.supp).degree z ≤ G.degree z.1 := by
    intro C z
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun w => w.1)
      (fun w hw => Finset.mem_coe.mpr ((G.mem_neighborFinset z.1 w.1).mpr
        ((SimpleGraph.mem_neighborFinset (G.induce C.supp) z w).mp (Finset.mem_coe.mp hw))))
      (fun _ _ _ _ h => Subtype.ext h)
  refine hKK G hr1 hore1 ?_ ?_
  · rintro C ⟨φ⟩
    let x := φ.symm ⟨0, by omega⟩
    let y := φ.symm ⟨1, by omega⟩
    have hadj : G.Adj x.1 y.1 := by
      have h1 : (G.induce C.supp).Adj x y := φ.map_adj_iff.mp (by
        rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply]; simp)
      exact h1
    have htop_deg : ∀ i : Fin (r + 2), (⊤ : SimpleGraph (Fin (r + 2))).degree i = r + 1 := fun i => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hne : (⊤ : SimpleGraph (Fin (r + 2))).neighborFinset i = Finset.univ.erase i := by
        ext w; simp [ne_comm]
      rw [hne, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hdx : (G.induce C.supp).degree x = r + 1 := by
      have h1 := (φ.degree_eq x).symm
      rw [RelIso.apply_symm_apply] at h1
      exact h1.trans (htop_deg _)
    have hdy : (G.induce C.supp).degree y = r + 1 := by
      have h1 := (φ.degree_eq y).symm
      rw [RelIso.apply_symm_apply] at h1
      exact h1.trans (htop_deg _)
    have h1 := hdeg_comp_le C x
    have h2 := hdeg_comp_le C y
    have h3 := hore x.1 y.1 hadj
    omega
  · rintro C m _ hm1 hm2 ⟨φ⟩
    let x := φ.symm (.inl ⟨0, by omega⟩)
    let y := φ.symm (.inr ⟨0, by omega⟩)
    have hadj : G.Adj x.1 y.1 := by
      have h1 : (G.induce C.supp).Adj x y := φ.map_adj_iff.mp (by
        rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply]; simp)
      exact h1
    have hdx : (G.induce C.supp).degree x = 2 * (r + 1) - m := by
      have h1 := (φ.degree_eq x).symm
      rw [RelIso.apply_symm_apply, degree_completeBipartiteGraph_inl] at h1
      exact h1
    have hdy : (G.induce C.supp).degree y = m := by
      have h1 := (φ.degree_eq y).symm
      rw [RelIso.apply_symm_apply, degree_completeBipartiteGraph_inr] at h1
      exact h1
    have h1 := hdeg_comp_le C x
    have h2 := hdeg_comp_le C y
    have h3 := hore x.1 y.1 hadj
    omega

end Corollaries

end KKOre
