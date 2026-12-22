module

public import KKOre.SpecGate

@[expose] public section

namespace KKOre.Lift
open SimpleGraph KKOre.SpecGate

lemma isEquitableColoring_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {c : W → Fin k}
    (hc : IsEquitableColoring H k c) : IsEquitableColoring G k (fun v => c (e v)) := by
  refine ⟨fun u v huv => hc.1 (e u) (e v) (e.map_adj_iff.mpr huv), fun i j => ?_⟩
  have hcard : ∀ t : Fin k,
      (Finset.univ.filter (fun v => c (e v) = t)).card =
      (Finset.univ.filter (fun w => c w = t)).card := by
    intro t
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv
    · intro v₁ _ v₂ _ h
      exact e.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨e.symm w, by simp [hw], by simp⟩
  rw [hcard i, hcard j]
  exact hc.2 i j

lemma connectedComponent_iso_of_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (C : H.ConnectedComponent) :
    ∃ D : G.ConnectedComponent, Nonempty (G.induce D.supp ≃g H.induce C.supp) := by
  obtain ⟨w, hw⟩ := C.exists_rep
  have hw' : H.connectedComponentMk w = C := hw
  let v : V := e.symm w
  let D : G.ConnectedComponent := G.connectedComponentMk v
  refine ⟨D, ⟨?_⟩⟩
  have hmem : ∀ x : V, x ∈ D.supp ↔ e x ∈ C.supp := by
    intro x
    rw [← hw', ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq, ConnectedComponent.eq]
    constructor
    · intro h
      have h1 : H.Reachable (e x) (e v) := h.map e.toHom
      simpa [v] using h1
    · intro h
      have h1 : G.Reachable (e.symm (e x)) (e.symm w) := h.map e.symm.toHom
      simpa [v] using h1
  exact
    { toFun := fun x => ⟨e x.1, (hmem x.1).mp x.2⟩
      invFun := fun y => ⟨e.symm y.1, (hmem (e.symm y.1)).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y)
      map_rel_iff' := fun {a b} => e.map_rel_iff' }

theorem lift_kierstead_kostochka_ore.{u}
    (h0 : KKOre.SpecGate.kierstead_kostochka_ore.{0}) :
    KKOre.SpecGate.kierstead_kostochka_ore.{u} := by
  classical
  intro V _ G _ r hr hore hnoK hnoB
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e
  let φ : G ≃g G' := SimpleGraph.Iso.map e G
  have hore' : HasOreDegreeLe G' (2 * r) := by
    intro u v huv
    have huv0 : G.Adj (φ.symm u) (φ.symm v) := φ.symm.map_adj_iff.mpr huv
    have hdu : G.degree (φ.symm u) = G'.degree u := φ.symm.degree_eq u
    have hdv : G.degree (φ.symm v) = G'.degree v := φ.symm.degree_eq v
    rw [← hdu, ← hdv]
    exact hore _ _ huv0
  have hnoK' : ∀ C : G'.ConnectedComponent, ¬ Nonempty (G'.induce C.supp ≃g completeGraph (Fin (r + 1))) := by
    intro C ⟨ψ⟩
    obtain ⟨D, ⟨θ⟩⟩ := connectedComponent_iso_of_iso φ C
    exact hnoK D ⟨θ.trans ψ⟩
  have hnoB' : ∀ C : G'.ConnectedComponent, ∀ m : ℕ, Odd m → 1 ≤ m → m ≤ 2 * r - 1 →
      ¬ Nonempty (G'.induce C.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m))) := by
    intro C m hodd hm1 hm2 ⟨ψ⟩
    obtain ⟨D, ⟨θ⟩⟩ := connectedComponent_iso_of_iso φ C
    exact hnoB D m hodd hm1 hm2 ⟨θ.trans ψ⟩
  obtain ⟨c, hc⟩ := h0 G' hr hore' hnoK' hnoB'
  exact ⟨fun v => c (φ v), isEquitableColoring_of_iso φ hc⟩

open Classical in
private lemma degree_completeBipartite_inl (m n : ℕ) (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inl i) = n := by
  let H := completeBipartiteGraph (Fin m) (Fin n)
  have eNbr : H.neighborSet (.inl i) ≃ Fin n :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl _ => False.elim (by simp [H] at hx)
        | .inr j => j
      invFun := fun j => ⟨.inr j, by simp [H]⟩
      left_inv := fun ⟨x, hx⟩ => by
        cases x with
        | inl _ => simp [H] at hx
        | inr _ => rfl
      right_inv := fun _ => rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr eNbr, Fintype.card_fin]

open Classical in
private lemma degree_completeBipartite_inr (m n : ℕ) (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inr j) = m := by
  let H := completeBipartiteGraph (Fin m) (Fin n)
  have eNbr : H.neighborSet (.inr j) ≃ Fin m :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | .inl i => i
        | .inr _ => False.elim (by simp [H] at hx)
      invFun := fun i => ⟨.inl i, by simp [H]⟩
      left_inv := fun ⟨x, hx⟩ => by
        cases x with
        | inl _ => rfl
        | inr _ => simp [H] at hx
      right_inv := fun _ => rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr eNbr, Fintype.card_fin]

theorem chen_lih_wu_of_kierstead_kostochka_ore.{u}
    (hkk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.chen_lih_wu.{u} := by
  classical
  intro V _ G _ r hr hconn hmax hnoK hnoKrr
  have hore : HasOreDegreeLe G (2 * r) := by
    intro u v _
    have hu : G.degree u ≤ r := (G.degree_le_maxDegree u).trans hmax
    have hv : G.degree v ≤ r := (G.degree_le_maxDegree v).trans hmax
    omega
  have hcomp_iso : ∀ C : G.ConnectedComponent, Nonempty (G.induce C.supp ≃g G) := by
    intro C
    have hsupp : ∀ v : V, v ∈ C.supp := by
      intro v
      obtain ⟨w, hw⟩ := C.exists_rep
      have hw' : G.connectedComponentMk w = C := hw
      rw [← hw', ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact hconn v w
    exact ⟨{ toFun := fun x => x.1
             invFun := fun v => ⟨v, hsupp v⟩
             left_inv := fun ⟨_, _⟩ => rfl
             right_inv := fun _ => rfl
             map_rel_iff' := fun {_ _} => Iff.rfl }⟩
  have hnoK' : ∀ C : G.ConnectedComponent, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin (r + 1))) := by
    intro C ⟨ψ⟩
    obtain ⟨θ⟩ := hcomp_iso C
    exact hnoK ⟨θ.symm.trans ψ⟩
  have hnoB' : ∀ C : G.ConnectedComponent, ∀ m : ℕ, Odd m → 1 ≤ m → m ≤ 2 * r - 1 →
      ¬ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m))) := by
    intro C m hodd hm1 hm2 ⟨ψ⟩
    obtain ⟨θ⟩ := hcomp_iso C
    let φ : G ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m)) := θ.symm.trans ψ
    have hm_pos : 0 < m := by omega
    have hn_pos : 0 < 2 * r - m := by omega
    have hdeg_inl := degree_completeBipartite_inl m (2 * r - m) ⟨0, hm_pos⟩
    have hdeg_inr := degree_completeBipartite_inr m (2 * r - m) ⟨0, hn_pos⟩
    have hle1 : 2 * r - m ≤ r := by
      have h1 := (G.degree_le_maxDegree (φ.symm (.inl ⟨0, hm_pos⟩))).trans hmax
      have h2 := φ.symm.degree_eq (.inl ⟨0, hm_pos⟩)
      omega
    have hle2 : m ≤ r := by
      have h1 := (G.degree_le_maxDegree (φ.symm (.inr ⟨0, hn_pos⟩))).trans hmax
      have h2 := φ.symm.degree_eq (.inr ⟨0, hn_pos⟩)
      omega
    have hmr : m = r := by omega
    subst hmr
    have hsub : 2 * m - m = m := by omega
    have φ' : G ≃g completeBipartiteGraph (Fin m) (Fin m) :=
      φ.trans {
        toEquiv := Equiv.sumCongr (Equiv.refl _) (finCongr hsub)
        map_rel_iff' := by
          rintro (a | b) (c | d) <;> simp }
    exact hnoKrr hodd ⟨φ'⟩
  exact hkk G hr hore hnoK' hnoB'

theorem kk2008_thm1_of_kierstead_kostochka_ore.{u}
    (hkk : KKOre.SpecGate.kierstead_kostochka_ore.{u}) :
    KKOre.SpecGate.kierstead_kostochka_2008_thm1.{u} := by
  classical
  intro V _ G _ r hr hore
  let r' : ℕ := r + 1
  have hr' : 3 ≤ r' := by omega
  have hore' : HasOreDegreeLe G (2 * r') := by
    intro u v huv
    have h := hore u v huv
    omega
  have hdeg_induce_le : ∀ (C : G.ConnectedComponent) (x : C.supp),
      (G.induce C.supp).degree x ≤ G.degree x.1 := by
    intro C x
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    refine Fintype.card_le_of_injective
      (fun y : (G.induce C.supp).neighborSet x => (⟨y.1.1, y.2⟩ : G.neighborSet x.1)) ?_
    rintro ⟨⟨a, ha⟩, hadj⟩ ⟨⟨b, hb⟩, hbdj⟩ h
    have hab : a = b := by simpa using congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hab)
  have hnoK' : ∀ C : G.ConnectedComponent, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin (r' + 1))) := by
    intro C ⟨ψ⟩
    let u0 : Fin (r' + 1) := ⟨0, by omega⟩
    let v0 : Fin (r' + 1) := ⟨1, by omega⟩
    have huv_ne : u0 ≠ v0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [u0, v0])
    have hadjH : (completeGraph (Fin (r' + 1))).Adj u0 v0 := huv_ne
    have hadjC : (G.induce C.supp).Adj (ψ.symm u0) (ψ.symm v0) := ψ.symm.map_adj_iff.mpr hadjH
    have hadjG : G.Adj (ψ.symm u0).1 (ψ.symm v0).1 := hadjC
    have hdegK : ∀ w : Fin (r' + 1), (completeGraph (Fin (r' + 1))).degree w = r' := by
      intro w
      rw [← SimpleGraph.card_neighborSet_eq_degree]
      have hcard : Fintype.card ((completeGraph (Fin (r' + 1))).neighborSet w) =
          (Finset.univ.erase w).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨y, hy⟩ => ⟨y, Finset.mem_erase.mpr ⟨Ne.symm hy, Finset.mem_univ y⟩⟩
            invFun := fun ⟨y, hy⟩ => ⟨y, Ne.symm (Finset.mem_erase.mp hy).1⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
      omega
    have hdu : r' ≤ G.degree (ψ.symm u0).1 := by
      have h1 := hdeg_induce_le C (ψ.symm u0)
      have h2 := ψ.symm.degree_eq u0
      have h3 := hdegK u0
      omega
    have hdv : r' ≤ G.degree (ψ.symm v0).1 := by
      have h1 := hdeg_induce_le C (ψ.symm v0)
      have h2 := ψ.symm.degree_eq v0
      have h3 := hdegK v0
      omega
    have hsum := hore _ _ hadjG
    omega
  have hnoB' : ∀ C : G.ConnectedComponent, ∀ m : ℕ, Odd m → 1 ≤ m → m ≤ 2 * r' - 1 →
      ¬ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r' - m))) := by
    intro C m _ hm1 hm2 ⟨ψ⟩
    let H := completeBipartiteGraph (Fin m) (Fin (2 * r' - m))
    have hm_pos : 0 < m := by omega
    have hn_pos : 0 < 2 * r' - m := by omega
    let u0 : Fin m ⊕ Fin (2 * r' - m) := .inl ⟨0, hm_pos⟩
    let v0 : Fin m ⊕ Fin (2 * r' - m) := .inr ⟨0, hn_pos⟩
    have hadjH : H.Adj u0 v0 := by simp [H, u0, v0]
    have hadjC : (G.induce C.supp).Adj (ψ.symm u0) (ψ.symm v0) := ψ.symm.map_adj_iff.mpr hadjH
    have hadjG : G.Adj (ψ.symm u0).1 (ψ.symm v0).1 := hadjC
    have hdeg_u0 : (completeBipartiteGraph (Fin m) (Fin (2 * r' - m))).degree u0 = 2 * r' - m :=
      degree_completeBipartite_inl m (2 * r' - m) ⟨0, hm_pos⟩
    have hdeg_v0 : (completeBipartiteGraph (Fin m) (Fin (2 * r' - m))).degree v0 = m :=
      degree_completeBipartite_inr m (2 * r' - m) ⟨0, hn_pos⟩
    have hdu : 2 * r' - m ≤ G.degree (ψ.symm u0).1 := by
      have h1 := hdeg_induce_le C (ψ.symm u0)
      have h2 := ψ.symm.degree_eq u0
      omega
    have hdv : m ≤ G.degree (ψ.symm v0).1 := by
      have h1 := hdeg_induce_le C (ψ.symm v0)
      have h2 := ψ.symm.degree_eq v0
      omega
    have hsum := hore _ _ hadjG
    omega
  exact hkk G hr' hore' hnoK' hnoB'

end KKOre.Lift
