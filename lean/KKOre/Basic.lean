module

public import KKOre.SpecGate
public import KKOre.EquitableColoring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Core Definitions, Admissibility, Padding, and Minimal Counterexamples (Sections 1–2)

Provides:
- `EquitablyColorableFin` and `equitable_disjoint_union`, `equitable_components`
- `IsExceptionalBicliqueAt`, `IsForbiddenComp`, `IsAdmissible`
- Saturation lemma: any saturated subgraph (including `K_{r+1}` and `K_{m, 2r-m}`) is a
  connected component under `θ(G) ≤ 2r`
- Hereditary admissibility (`IsAdmissible.of_le`, `IsAdmissible.induce`, `IsAdmissible.cliqueFree`)
- Clique padding `G ⊕g K_j` (`0 ≤ j < r`) and `exists_min_counterexample`
- Coloring vocabulary: `colorClass`, `IsProper`, `IsEqualColoring`, `IsNearColoring`,
  `IsLarge`, `IsRegular`, `IsLow`, `eps`, `N_in`, `degIn`
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate

namespace KKOre

section CoreColoring
open Classical

/-- A finite simple graph admits an equitable `k`-coloring (with `Fin k` palette). -/
def EquitablyColorableFin {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsEquitableColoring G k c

/-- Bridge between `EquitablyColorableFin` and `SimpleGraph.EquitablyColorable`. -/
theorem equitablyColorableFin_iff_equitablyColorable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    EquitablyColorableFin G k ↔ G.EquitablyColorable k := by
  constructor
  · rintro ⟨c, hproper, heq⟩
    let col : G.Coloring (Fin k) := Coloring.mk c fun h => hproper _ _ h
    exact ⟨col, (Coloring.isEquitable_iff_card_filter (c := col)).mpr heq⟩
  · rintro ⟨col, hcol⟩
    refine ⟨col, fun u v h => col.valid h, ?_⟩
    exact (Coloring.isEquitable_iff_card_filter (c := col)).mp hcol

theorem equitablyColorableFin_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (hH : EquitablyColorableFin H k) : EquitablyColorableFin G k := by
  rw [equitablyColorableFin_iff_equitablyColorable] at hH ⊢
  exact e.equitablyColorable_iff.mpr hH

theorem equitablyColorableFin_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    EquitablyColorableFin G k ↔ EquitablyColorableFin H k := by
  simp only [equitablyColorableFin_iff_equitablyColorable]
  exact e.equitablyColorable_iff

theorem equitablyColorableFin_of_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hGH : G ≤ H) {k : ℕ} (hH : EquitablyColorableFin H k) : EquitablyColorableFin G k := by
  rw [equitablyColorableFin_iff_equitablyColorable] at hH ⊢
  exact hH.mono hGH

theorem equitablyColorableFin_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) {k : ℕ} : EquitablyColorableFin G k := by
  refine ⟨fun v => isEmptyElim v, fun u => isEmptyElim u, fun i j => ?_⟩
  simp [Finset.univ_eq_empty]

/-- If `|V| ≤ k`, any graph on `V` is equitably `k`-colorable by distinct singletons. -/
theorem equitablyColorableFin_of_card_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hcard : Fintype.card V ≤ k) : EquitablyColorableFin G k := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let c : V → Fin k := fun v => Fin.castLE hcard (e v)
  have hc_inj : Function.Injective c := (Fin.castLE_injective hcard).comp e.injective
  refine ⟨c, fun u v huv hEq => huv.ne (hc_inj hEq), fun i j => ?_⟩
  have hi : (Finset.univ.filter (fun v => c v = i)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hc_inj (hu.trans hv.symm)
  omega

/-- Disjoint union of two equitably `k`-colorable parts yields an equitably `k`-colorable graph. -/
theorem equitable_disjoint_union {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (P : V → Prop) [DecidablePred P] (_hk : 0 < k)
    (hsep : ∀ u v, G.Adj u v → (P u ↔ P v))
    (hP : EquitablyColorableFin (G.induce {v | P v}) k)
    (hnP : EquitablyColorableFin (G.induce {v | ¬ P v}) k) :
    EquitablyColorableFin G k := by
  classical
  rcases hP with ⟨c₁, hc₁_prop, hc₁_eq⟩
  rcases hnP with ⟨c₂, hc₂_prop, hc₂_eq⟩
  let f₁ : Fin k → ℕ := fun i => (Finset.univ.filter (fun v : {v | P v} => c₁ v = i)).card
  let f₂ : Fin k → ℕ := fun i => (Finset.univ.filter (fun v : {v | ¬ P v} => c₂ v = i)).card
  let revEquiv : Equiv.Perm (Fin k) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let e₁ : Fin k ≃ Fin k := revEquiv.trans (Tuple.sort f₁)
  let e₂ : Fin k ≃ Fin k := Tuple.sort f₂
  let c : V → Fin k := fun v =>
    if hv : P v then e₁.symm (c₁ ⟨v, hv⟩) else e₂.symm (c₂ ⟨v, hv⟩)
  have hc_pos : ∀ {v : V} (hp : P v), c v = e₁.symm (c₁ ⟨v, hp⟩) := by
    intro v hp; change (if hv : P v then _ else _) = _; split_ifs; rfl
  have hc_neg : ∀ {v : V} (hp : ¬ P v), c v = e₂.symm (c₂ ⟨v, hp⟩) := by
    intro v hp; change (if hv : P v then _ else _) = _; split_ifs; rfl
  have hfiber : ∀ i : Fin k,
      (Finset.univ.filter (fun v : V => c v = i)).card = f₁ (e₁ i) + f₂ (e₂ i) := by
    intro i
    let eSub : {v : V // c v = i} ≃
        {u : {v : V | P v} // c₁ u = e₁ i} ⊕ {u : {v : V | ¬ P v} // c₂ u = e₂ i} :=
      { toFun := fun ⟨v, hv⟩ =>
          if hp : P v then
            .inl ⟨⟨v, hp⟩, by
              have hc' : e₁.symm (c₁ ⟨v, hp⟩) = i := (hc_pos hp).symm.trans hv
              exact (Equiv.symm_apply_eq e₁).mp hc'⟩
          else
            .inr ⟨⟨v, hp⟩, by
              have hc' : e₂.symm (c₂ ⟨v, hp⟩) = i := (hc_neg hp).symm.trans hv
              exact (Equiv.symm_apply_eq e₂).mp hc'⟩
        invFun := Sum.elim
          (fun ⟨⟨v, hp⟩, hv⟩ => ⟨v, by rw [hc_pos hp, hv, Equiv.symm_apply_apply]⟩)
          (fun ⟨⟨v, hp⟩, hv⟩ => ⟨v, by rw [hc_neg hp, hv, Equiv.symm_apply_apply]⟩)
        left_inv := fun ⟨v, hv⟩ => by by_cases hp : P v <;> simp [hp]
        right_inv := by
          rintro (⟨⟨v, (hp : P v)⟩, hv⟩ | ⟨⟨v, (hp : ¬ P v)⟩, hv⟩)
          · simp [hp]
          · simp [hp] }
    rw [← Fintype.card_subtype (fun v : V => c v = i), Fintype.card_congr eSub, Fintype.card_sum,
      Fintype.card_subtype, Fintype.card_subtype]
  refine ⟨c, ?_, ?_⟩
  · intro u v huv
    by_cases hu : P u
    · have hv : P v := (hsep u v huv).mp hu
      have hadj : (G.induce {v | P v}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      have hne : c₁ ⟨u, hu⟩ ≠ c₁ ⟨v, hv⟩ := hc₁_prop _ _ hadj
      simpa [c, hu, hv] using e₁.symm.injective.ne hne
    · have hv : ¬ P v := mt (hsep u v huv).mpr hu
      have hadj : (G.induce {v | ¬ P v}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      have hne : c₂ ⟨u, hu⟩ ≠ c₂ ⟨v, hv⟩ := hc₂_prop _ _ hadj
      simpa [c, hu, hv] using e₂.symm.injective.ne hne
  · intro i j
    rw [hfiber i, hfiber j]
    rcases le_total i j with hij | hji
    · have h1 : f₁ (e₁ i) ≤ f₁ (e₁ j) + 1 := hc₁_eq (e₁ i) (e₁ j)
      have h2 : f₂ (e₂ i) ≤ f₂ (e₂ j) := Tuple.monotone_sort f₂ hij
      omega
    · have hrev : i.rev ≤ j.rev := by simpa [Fin.rev_le_rev] using hji
      have h1 : f₁ (e₁ i) ≤ f₁ (e₁ j) := by
        simpa [e₁, revEquiv] using Tuple.monotone_sort f₁ hrev
      have h2 : f₂ (e₂ i) ≤ f₂ (e₂ j) + 1 := hc₂_eq (e₂ i) (e₂ j)
      omega

private lemma equitable_components_aux : ∀ n : ℕ, ∀ {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ}, Fintype.card V ≤ n → 0 < k →
    (∀ C : G.ConnectedComponent, EquitablyColorableFin (G.induce C.supp) k) →
    EquitablyColorableFin G k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G k hcard hk hcomp
    by_cases hV : IsEmpty V
    · exact equitablyColorableFin_of_isEmpty G
    · rw [not_isEmpty_iff] at hV
      obtain ⟨v₀⟩ := hV
      let C₀ : G.ConnectedComponent := G.connectedComponentMk v₀
      let P : V → Prop := fun v => v ∈ C₀.supp
      have hsep : ∀ u v, G.Adj u v → (P u ↔ P v) := by
        intro u v huv
        have hcomp_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
          ConnectedComponent.eq.mpr huv.reachable
        simp only [P, (C₀.mem_supp_iff _).eq, hcomp_eq]
      have hP : EquitablyColorableFin (G.induce {v | P v}) k := by
        simpa [P] using hcomp C₀
      let V' := {v : V | ¬ P v}
      let G' : SimpleGraph V' := G.induce {v | ¬ P v}
      have hv₀_in : P v₀ := (C₀.mem_supp_iff v₀).mpr rfl
      have hlt : Fintype.card V' < Fintype.card V :=
        Fintype.card_subtype_lt (x := v₀) (by simpa [V', P] using hv₀_in)
      have hcard' : Fintype.card V' ≤ Fintype.card V - 1 := Nat.le_pred_of_lt hlt
      have hlt_n : Fintype.card V - 1 < n := by omega
      have hcomp' : ∀ C' : G'.ConnectedComponent, EquitablyColorableFin (G'.induce C'.supp) k := by
        intro C'
        rcases C'.exists_rep with ⟨w', rfl⟩
        let C : G.ConnectedComponent := G.connectedComponentMk w'.1
        have hmem_supp : ∀ x : V', x ∈ (G'.connectedComponentMk w').supp ↔ x.1 ∈ C.supp := by
          intro x
          rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
            ConnectedComponent.eq, ConnectedComponent.eq]
          constructor
          · rintro ⟨p⟩
            exact ⟨p.map (Embedding.induce {v | ¬ P v}).toHom⟩
          · rintro ⟨p⟩
            have hp_not : ∀ z ∈ p.support, ¬ P z := by
              intro z hz hpz
              have hz_w : G.Reachable z w'.1 := Walk.reachable (p.dropUntil z hz)
              have hc_eq : G.connectedComponentMk z = G.connectedComponentMk w'.1 :=
                ConnectedComponent.eq.mpr hz_w
              have hpz' : G.connectedComponentMk z = C₀ := (C₀.mem_supp_iff z).mp hpz
              exact w'.2 ((C₀.mem_supp_iff w'.1).mpr (hc_eq.symm.trans hpz'))
            refine ⟨Walk.induce {v | ¬ P v} p (fun z hz => hp_not z hz)⟩
        let eIso : (G'.induce (G'.connectedComponentMk w').supp) ≃g (G.induce C.supp) :=
          { toFun := fun x => ⟨x.1.1, (hmem_supp x.1).mp x.2⟩
            invFun := fun x => ⟨⟨x.1, by
              intro hpx
              have hxc : G.connectedComponentMk x.1 = C := (C.mem_supp_iff x.1).mp x.2
              have hxc0 : G.connectedComponentMk x.1 = C₀ := (C₀.mem_supp_iff x.1).mp hpx
              exact w'.2 ((C₀.mem_supp_iff w'.1).mpr (hxc.symm.trans hxc0))⟩,
              (hmem_supp _).mpr x.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl
            map_rel_iff' := fun {a b} => Iff.rfl }
        exact equitablyColorableFin_of_iso eIso (hcomp C)
      have hnP : EquitablyColorableFin G' k := ih (Fintype.card V - 1) hlt_n G' hcard' hk hcomp'
      exact equitable_disjoint_union G P hk hsep hP hnP

theorem equitable_components {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 0 < k) (hcomp : ∀ C : G.ConnectedComponent, EquitablyColorableFin (G.induce C.supp) k) :
    EquitablyColorableFin G k :=
  equitable_components_aux (Fintype.card V) G le_rfl hk hcomp

end CoreColoring

section Admissibility
open Classical

/-- An exceptional biclique at palette `b`: isomorphic to `K_{m, 2b - m}` for odd `1 ≤ m ≤ 2b - 1`. -/
def IsExceptionalBicliqueAt (b : ℕ) {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * b - 1 ∧
    Nonempty (H ≃g completeBipartiteGraph (Fin m) (Fin (2 * b - m)))

/-- A forbidden component at palette `r`: either `K_{r+1}` or an exceptional biclique at `r`. -/
def IsForbiddenComp (r : ℕ) {V : Type*} (H : SimpleGraph V) : Prop :=
  Nonempty (H ≃g completeGraph (Fin (r + 1))) ∨ IsExceptionalBicliqueAt r H

/-- Admissibility at palette `r`: `θ(G) ≤ 2r` and no component is `K_{r+1}` or `K_{m, 2r - m}` (odd `m`). -/
def IsAdmissible (r : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  HasOreDegreeLe G (2 * r) ∧ ∀ C : G.ConnectedComponent, ¬ IsForbiddenComp r (G.induce C.supp)

lemma isForbiddenComp_of_iso {r : ℕ} {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) (h : IsForbiddenComp r H₁) : IsForbiddenComp r H₂ := by
  rcases h with hK | ⟨m, hodd, hm1, hm2, hB⟩
  · rcases hK with ⟨φ⟩
    exact Or.inl ⟨e.symm.trans φ⟩
  · rcases hB with ⟨φ⟩
    exact Or.inr ⟨m, hodd, hm1, hm2, ⟨e.symm.trans φ⟩⟩

lemma isAdmissible_of_iso {r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hG : IsAdmissible r G) : IsAdmissible r H := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    have huv0 : G.Adj (e.symm u) (e.symm v) := e.symm.map_adj_iff.mpr huv
    have hdu : G.degree (e.symm u) = H.degree u := e.symm.degree_eq u
    have hdv : G.degree (e.symm v) = H.degree v := e.symm.degree_eq v
    rw [← hdu, ← hdv]
    exact hG.1 _ _ huv0
  · intro C hforb
    obtain ⟨w, hw⟩ := C.exists_rep
    have hw' : H.connectedComponentMk w = C := hw
    let D : G.ConnectedComponent := G.connectedComponentMk (e.symm w)
    have hmem : ∀ x : V, x ∈ D.supp ↔ e x ∈ C.supp := by
      intro x
      rw [← hw', ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
        ConnectedComponent.eq, ConnectedComponent.eq]
      constructor
      · intro h
        simpa using h.map e.toHom
      · intro h
        simpa using h.map e.symm.toHom
    let θ : G.induce D.supp ≃g H.induce C.supp :=
      { toFun := fun x => ⟨e x.1, (hmem x.1).mp x.2⟩
        invFun := fun y => ⟨e.symm y.1, (hmem (e.symm y.1)).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y)
        map_rel_iff' := fun {a b} => e.map_rel_iff' }
    exact hG.2 D (isForbiddenComp_of_iso θ.symm hforb)

lemma degree_completeGraph (n : ℕ) (v : Fin n) :
    (completeGraph (Fin n)).degree v = n - 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have hcard : Fintype.card ((completeGraph (Fin n)).neighborSet v) =
      (Finset.univ.erase v).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ => ⟨y, Finset.mem_erase.mpr ⟨Ne.symm hy, Finset.mem_univ y⟩⟩
        invFun := fun ⟨y, hy⟩ => ⟨y, Ne.symm (Finset.mem_erase.mp hy).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

lemma degree_completeBipartiteGraph_inl (m n : ℕ) (i : Fin m) :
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

lemma degree_completeBipartiteGraph_inr (m n : ℕ) (j : Fin n) :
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

/-- Saturation Lemma: under `θ(G) ≤ k`, any connected subgraph `f : H →g G` (injective) in which
every vertex has positive degree and every edge sums to `k` has no extra internal or external edges,
hence forms an exact connected component of `G` isomorphic to `H`. -/
theorem saturated_subgraph_is_component {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} (hore : HasOreDegreeLe G k)
    (hconn : H.Connected)
    (hpos : ∀ u : W, 0 < H.degree u)
    (hsat : ∀ u v : W, H.Adj u v → H.degree u + H.degree v = k)
    (f : H →g G) (hf : Function.Injective f) :
    ∃ C : G.ConnectedComponent,
      C.supp = Set.range f ∧ Nonempty (G.induce C.supp ≃g H) := by
  have hdeg_le : ∀ u : W, H.degree u ≤ G.degree (f u) := by
    intro u
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    refine Fintype.card_le_of_injective
      (fun x : H.neighborSet u => (⟨f x.1, f.map_adj x.2⟩ : G.neighborSet (f u))) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  have hdeg_eq : ∀ u : W, G.degree (f u) = H.degree u := by
    intro u
    have hne : (H.neighborFinset u).Nonempty := Finset.card_pos.mp (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hpos u)
    rcases hne with ⟨v, hv⟩
    have huv : H.Adj u v := (H.mem_neighborFinset u v).mp hv
    have h1 := hdeg_le u
    have h2 := hdeg_le v
    have h3 := hore (f u) (f v) (f.map_adj huv)
    have h4 := hsat u v huv
    omega
  -- Every neighbor of `f u` in `G` is `f v` for a neighbor `v` of `u` in `H`.
  have hnbr_img : ∀ u : W, (H.neighborFinset u).image f = G.neighborFinset (f u) := by
    intro u
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      exact (G.mem_neighborFinset _ _).mpr (f.map_adj ((H.mem_neighborFinset _ _).mp hv))
    · rw [Finset.card_image_of_injective _ hf, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg_eq u]
  have hclosed : ∀ u : W, ∀ y : V, G.Adj (f u) y → ∃ v : W, y = f v ∧ H.Adj u v := by
    intro u y hy
    have hy' : y ∈ (H.neighborFinset u).image f := by
      rw [hnbr_img u]
      exact (G.mem_neighborFinset _ _).mpr hy
    rcases Finset.mem_image.mp hy' with ⟨v, hv, rfl⟩
    exact ⟨v, rfl, (H.mem_neighborFinset _ _).mp hv⟩
  obtain ⟨w₀⟩ := hconn.nonempty
  let C : G.ConnectedComponent := G.connectedComponentMk (f w₀)
  have hsupp : C.supp = Set.range f := by
    ext y
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    constructor
    · rintro ⟨p⟩
      -- Walk from `y` to `f w₀`, reverse to walk from `f w₀` to `y`
      have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ Set.range f → b ∈ Set.range f := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x z w hxz q ih =>
          rintro ⟨u, rfl⟩
          rcases hclosed u z hxz with ⟨v, rfl, _⟩
          exact ih ⟨v, rfl⟩
      exact hwalk p.reverse ⟨w₀, rfl⟩
    · rintro ⟨u, rfl⟩
      exact (hconn u w₀).map f
  refine ⟨C, hsupp, ⟨?_⟩⟩
  have hex : ∀ x : C.supp, ∃ u : W, f u = x.1 := fun ⟨v, hv⟩ => by
    rw [hsupp] at hv; exact hv
  refine
    { toFun := fun x => Classical.choose (hex x)
      invFun := fun u => ⟨f u, by rw [hsupp]; exact ⟨u, rfl⟩⟩
      left_inv := fun x => Subtype.ext (Classical.choose_spec (hex x))
      right_inv := fun u => hf (Classical.choose_spec (hex ⟨f u, by rw [hsupp]; exact ⟨u, rfl⟩⟩))
      map_rel_iff' := by
        intro x y
        change H.Adj (Classical.choose (hex x)) (Classical.choose (hex y)) ↔ G.Adj x.1 y.1
        have hux : f (Classical.choose (hex x)) = x.1 := Classical.choose_spec (hex x)
        have huy : f (Classical.choose (hex y)) = y.1 := Classical.choose_spec (hex y)
        constructor
        · intro hadj
          have hG := f.map_adj hadj
          rwa [hux, huy] at hG
        · intro hG
          rw [← hux, ← huy] at hG
          rcases hclosed _ _ hG with ⟨v, hv, huv⟩
          have hv_eq : Classical.choose (hex y) = v := hf hv
          rwa [hv_eq] }

lemma completeGraph_connected_of_pos {n : ℕ} (hn : 0 < n) : (completeGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases h : u = v
  · subst h; exact Reachable.refl u
  · exact Adj.reachable h

lemma completeBipartiteGraph_connected {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (completeBipartiteGraph (Fin m) (Fin n)).Connected := by
  let H := completeBipartiteGraph (Fin m) (Fin n)
  let i0 : Fin m := ⟨0, hm⟩
  let j0 : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin m ⊕ Fin n) := ⟨.inl i0⟩
  refine ⟨fun u v => ?_⟩
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      have h1 : H.Adj (.inl a) (.inr j0) := by simp [H]
      have h2 : H.Adj (.inr j0) (.inl b) := by simp [H]
      exact h1.reachable.trans h2.reachable
    | inr b => exact (show H.Adj (.inl a) (.inr b) by simp [H]).reachable
  | inr a =>
    cases v with
    | inl b => exact (show H.Adj (.inr a) (.inl b) by simp [H]).reachable
    | inr b =>
      have h1 : H.Adj (.inr a) (.inl i0) := by simp [H]
      have h2 : H.Adj (.inl i0) (.inr b) := by simp [H]
      exact h1.reachable.trans h2.reachable

lemma forbidden_subgraph_is_component {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    {r : ℕ} (hr : 1 ≤ r) (hore : HasOreDegreeLe G (2 * r))
    (hforb : IsForbiddenComp r H) (f : H →g G) (hf : Function.Injective f) :
    ∃ C : G.ConnectedComponent, IsForbiddenComp r (G.induce C.supp) := by
  rcases hforb with hK | ⟨m, hodd, hm1, hm2, hB⟩
  · rcases hK with ⟨φ⟩
    let f' : completeGraph (Fin (r + 1)) →g G := f.comp φ.symm.toHom
    have hf' : Function.Injective f' := hf.comp φ.symm.injective
    obtain ⟨C, _, ⟨ψ⟩⟩ := saturated_subgraph_is_component hore
      (completeGraph_connected_of_pos (by omega))
      (fun u => by rw [degree_completeGraph]; omega)
      (fun u v _ => by rw [degree_completeGraph, degree_completeGraph]; omega)
      f' hf'
    exact ⟨C, Or.inl ⟨ψ⟩⟩
  · rcases hB with ⟨φ⟩
    let f' : completeBipartiteGraph (Fin m) (Fin (2 * r - m)) →g G := f.comp φ.symm.toHom
    have hf' : Function.Injective f' := hf.comp φ.symm.injective
    have hm_pos : 0 < m := by omega
    have hn_pos : 0 < 2 * r - m := by omega
    obtain ⟨C, _, ⟨ψ⟩⟩ := saturated_subgraph_is_component hore
      (completeBipartiteGraph_connected hm_pos hn_pos)
      (by rintro (i | j)
          · rw [degree_completeBipartiteGraph_inl]; exact hn_pos
          · rw [degree_completeBipartiteGraph_inr]; exact hm_pos)
      (by rintro (i | j) (a | b) h
          · simp at h
          · rw [degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr]; omega
          · rw [degree_completeBipartiteGraph_inr, degree_completeBipartiteGraph_inl]; omega
          · simp at h)
      f' hf'
    exact ⟨C, Or.inr ⟨m, hodd, hm1, hm2, ⟨ψ⟩⟩⟩

/-- Hereditary admissibility under spanning subgraphs `G' ≤ G`. -/
lemma IsAdmissible.of_le {r : ℕ} {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hr : 1 ≤ r) (hGG : G' ≤ G) (hG : IsAdmissible r G) : IsAdmissible r G' := by
  have hdeg : ∀ v : V, G'.degree v ≤ G.degree v := fun v =>
    SimpleGraph.degree_le_of_le hGG
  refine ⟨fun u v huv => ?_, fun C hforb => ?_⟩
  · have h1 := hdeg u
    have h2 := hdeg v
    have h3 := hG.1 u v (hGG huv)
    omega
  · let inc : G'.induce C.supp →g G :=
      { toFun := fun x => x.1
        map_rel' := fun h => hGG h }
    obtain ⟨D, hD⟩ := forbidden_subgraph_is_component hr hG.1 hforb inc Subtype.val_injective
    exact hG.2 D hD

/-- Hereditary admissibility under induced subgraphs `G.induce S`. -/
lemma IsAdmissible.induce {r : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Set V)
    (hr : 1 ≤ r) (hG : IsAdmissible r G) : IsAdmissible r (G.induce S) := by
  have hdeg : ∀ v : S, (G.induce S).degree v ≤ G.degree v.1 := by
    intro v
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    refine Fintype.card_le_of_injective
      (fun x : (G.induce S).neighborSet v => (⟨x.1.1, x.2⟩ : G.neighborSet v.1)) ?_
    rintro ⟨⟨a, ha⟩, hadj⟩ ⟨⟨b, hb⟩, hbdj⟩ h
    have hab : a = b := by simpa using congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hab)
  refine ⟨fun u v huv => ?_, fun C hforb => ?_⟩
  · have h1 := hdeg u
    have h2 := hdeg v
    have h3 := hG.1 u.1 v.1 huv
    omega
  · let inc : (G.induce S).induce C.supp →g G :=
      { toFun := fun x => x.1.1
        map_rel' := fun h => h }
    have hinc_inj : Function.Injective inc := fun a b h => Subtype.ext (Subtype.ext h)
    obtain ⟨D, hD⟩ := forbidden_subgraph_is_component hr hG.1 hforb inc hinc_inj
    exact hG.2 D hD

/-- An admissible graph at `r ≥ 1` is `K_{r+1}`-free. -/
lemma IsAdmissible.cliqueFree {r : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hr : 1 ≤ r) (hG : IsAdmissible r G) :
    G.CliqueFree (r + 1) := by
  intro t ht
  have e : Fin (r + 1) ≃ t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ht.card_eq])).symm
  let f : completeGraph (Fin (r + 1)) →g G :=
    { toFun := fun i => (e i).1
      map_rel' := by
        intro i j hij
        exact ht.isClique (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h))) }
  have hf : Function.Injective f := fun i j h => e.injective (Subtype.ext h)
  obtain ⟨C, hC⟩ := forbidden_subgraph_is_component hr hG.1 (Or.inl ⟨Iso.refl⟩) f hf
  exact hG.2 C hC

/-- An admissible graph at `r ≥ 1` has no `K_{m, 2r - m}` subgraph for odd `1 ≤ m ≤ 2r - 1`. -/
lemma IsAdmissible.no_exceptional_subgraph {r m : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hr : 1 ≤ r) (hG : IsAdmissible r G)
    (hodd : Odd m) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * r - 1)
    (f : completeBipartiteGraph (Fin m) (Fin (2 * r - m)) →g G) (hf : Function.Injective f) :
    False := by
  obtain ⟨C, hC⟩ := forbidden_subgraph_is_component hr hG.1
    (Or.inr ⟨m, hodd, hm1, hm2, ⟨Iso.refl⟩⟩) f hf
  exact hG.2 C hC

end Admissibility

section MinCounterexample
open Classical

/-- Padding `G` with a disjoint clique `K_p` (`0 ≤ p < r`) preserves admissibility at `r`. -/
lemma isAdmissible_sum_completeGraph {r n p : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 3 ≤ r) (hp : p < r) (hG : IsAdmissible r G) :
    IsAdmissible r (G ⊕g (⊤ : SimpleGraph (Fin p))) := by
  let Gpad : SimpleGraph (Fin n ⊕ Fin p) := G ⊕g (⊤ : SimpleGraph (Fin p))
  have hdeg_inl : ∀ (v : Fin n) (inst : Fintype (Gpad.neighborSet (.inl v))),
      @SimpleGraph.degree _ Gpad (.inl v) inst = G.degree v := by
    intro v inst
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => match x with
          | .inl y => ⟨y, by simpa [Gpad] using hx⟩
          | .inr _ => False.elim (by simp [Gpad] at hx)
        invFun := fun ⟨y, hy⟩ => ⟨.inl y, by simpa [Gpad] using hy⟩
        left_inv := fun ⟨x, hx⟩ => by
          cases x with
          | inl _ => rfl
          | inr _ => simp [Gpad] at hx
        right_inv := fun ⟨_, _⟩ => rfl }
  have hdeg_inr : ∀ (j : Fin p) (inst : Fintype (Gpad.neighborSet (.inr j))),
      @SimpleGraph.degree _ Gpad (.inr j) inst = p - 1 := by
    intro j inst
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    have hcard : Fintype.card (Gpad.neighborSet (.inr j)) = (Finset.univ.erase j).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => match x with
            | .inl _ => False.elim (by simp [Gpad] at hx)
            | .inr k => ⟨k, Finset.mem_erase.mpr ⟨Ne.symm (by simpa [Gpad] using hx), Finset.mem_univ k⟩⟩
          invFun := fun ⟨k, hk⟩ => ⟨.inr k, by simpa [Gpad] using Ne.symm (Finset.mem_erase.mp hk).1⟩
          left_inv := fun ⟨x, hx⟩ => by
            cases x with
            | inl _ => simp [Gpad] at hx
            | inr _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hore : HasOreDegreeLe Gpad (2 * r) := by
    rintro (u | i) (v | j) huv
    · rw [hdeg_inl u, hdeg_inl v]
      exact hG.1 u v (by simpa [Gpad] using huv)
    · simp [Gpad] at huv
    · simp [Gpad] at huv
    · rw [hdeg_inr i, hdeg_inr j]
      omega
  refine ⟨hore, fun C hforb => ?_⟩
  obtain ⟨rep, hrep⟩ := C.exists_rep
  have hrep' : Gpad.connectedComponentMk rep = C := hrep
  cases rep with
  | inl u =>
    -- Component lies entirely in `Fin n`
    have hall_inl : ∀ x : Fin n ⊕ Fin p, x ∈ C.supp →
        ∃ v : Fin n, x = .inl v ∧ v ∈ (G.connectedComponentMk u).supp := by
      intro x hx
      rw [← hrep', ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx
      rcases hx with ⟨q⟩
      have hwalk : ∀ {a b : Fin n ⊕ Fin p}, Gpad.Walk a b →
          ∀ {va : Fin n}, a = .inl va → ∃ vb : Fin n, b = .inl vb ∧ G.Reachable va vb := by
        intro a b w
        induction w with
        | nil => intro va hva; exact ⟨va, hva, Reachable.refl va⟩
        | @cons x y z hxy w ih =>
          intro vx hvx
          subst hvx
          cases y with
          | inl vy =>
            have hxyG : G.Adj vx vy := by simpa [Gpad] using hxy
            rcases ih rfl with ⟨vz, hvz, hreach⟩
            exact ⟨vz, hvz, hxyG.reachable.trans hreach⟩
          | inr _ => simp [Gpad] at hxy
      rcases hwalk q.reverse rfl with ⟨vx, hvx, hreach⟩
      exact ⟨vx, hvx, (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hreach.symm)⟩
    let D : G.ConnectedComponent := G.connectedComponentMk u
    let θ : Gpad.induce C.supp ≃g G.induce D.supp :=
      { toFun := fun x => ⟨Classical.choose (hall_inl x.1 x.2), (Classical.choose_spec (hall_inl x.1 x.2)).2⟩
        invFun := fun y => ⟨.inl y.1, by
          rw [← hrep', ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
          have hy : G.Reachable y.1 u := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp y.2)
          exact hy.map ⟨Sum.inl, fun h => by simpa [Gpad] using h⟩⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (Classical.choose_spec (hall_inl x hx)).1.symm
        right_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext
          dsimp only
          have h := (Classical.choose_spec (hall_inl (.inl y) (by
            rw [← hrep', ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
            have hy' : G.Reachable y u := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp hy)
            exact hy'.map ⟨Sum.inl, fun h => by simpa [Gpad] using h⟩))).1
          exact Sum.inl.inj h.symm
        map_rel_iff' := by
          intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
          have h1 := (Classical.choose_spec (hall_inl x₁ hx₁)).1
          have h2 := (Classical.choose_spec (hall_inl x₂ hx₂)).1
          change G.Adj (Classical.choose (hall_inl x₁ hx₁)) (Classical.choose (hall_inl x₂ hx₂)) ↔ Gpad.Adj x₁ x₂
          conv_rhs => rw [h1, h2]
          simp [Gpad] }
    exact hG.2 D (isForbiddenComp_of_iso θ hforb)
  | inr j =>
    -- Component lies entirely in `Fin p`, so has cardinality `≤ p < r`
    have hno_inl : ∀ v : Fin n, (.inl v : Fin n ⊕ Fin p) ∉ C.supp := by
      intro v hv
      rw [← hrep', ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hv
      rcases hv with ⟨q⟩
      have hwalk : ∀ {a b : Fin n ⊕ Fin p}, Gpad.Walk a b →
          (∃ va, a = .inl va) → (∃ vb, b = .inl vb) := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons x y z hxy w ih =>
          rintro ⟨vx, rfl⟩
          cases y with
          | inl vy => exact ih ⟨vy, rfl⟩
          | inr _ => simp [Gpad] at hxy
      rcases hwalk q ⟨v, rfl⟩ with ⟨vb, hvb⟩
      cases hvb
    have hcard_le : Fintype.card C.supp ≤ p := by
      have hinj : Function.Injective (fun x : C.supp =>
          match hx : x.1 with
          | .inr k => k
          | .inl v => False.elim (hno_inl v (hx ▸ x.2))) := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        cases a with
        | inl v => exact False.elim (hno_inl v ha)
        | inr ka =>
          cases b with
          | inl v => exact False.elim (hno_inl v hb)
          | inr kb =>
            simp only at hab
            exact Subtype.ext (congrArg Sum.inr hab)
      exact (Fintype.card_le_of_injective _ hinj).trans (Fintype.card_fin p).le
    rcases hforb with hK | ⟨m, _, hm1, hm2, hB⟩
    · rcases hK with ⟨φ⟩
      have hc := Fintype.card_congr φ.toEquiv
      rw [Fintype.card_fin] at hc
      omega
    · rcases hB with ⟨φ⟩
      have hc := Fintype.card_congr φ.toEquiv
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
      have hsum_eq : m + (2 * r - m) = 2 * r := by omega
      omega

/-- Padding counterexample to divisible order `r * s` with `s ≥ 2`. -/
theorem exists_padded_counterexample_ore {r n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 3 ≤ r) (hadm : IsAdmissible r G) (hfail : ¬ EquitablyColorableFin G r) :
    ∃ (s : ℕ) (G' : SimpleGraph (Fin (r * s))) (_ : DecidableRel G'.Adj),
      2 ≤ s ∧ IsAdmissible r G' ∧ ¬ EquitablyColorableFin G' r := by
  have hn_gt : r < n := by
    by_contra hle
    exact hfail (equitablyColorableFin_of_card_le G (by rw [Fintype.card_fin]; omega))
  let p : ℕ := (r - n % r) % r
  have hr_pos : 0 < r := by omega
  have hp_lt : p < r := Nat.mod_lt _ hr_pos
  have hdvd : r ∣ n + p := by
    by_cases hmod : n % r = 0
    · have hp0 : p = 0 := by simp [p, hmod]
      rw [hp0, add_zero]
      exact Nat.dvd_of_mod_eq_zero hmod
    · have hmod_lt : n % r < r := Nat.mod_lt _ hr_pos
      have hp_eq : p = r - n % r := Nat.mod_eq_of_lt (by omega)
      rw [hp_eq]
      refine ⟨n / r + 1, ?_⟩
      have hdm := Nat.div_add_mod n r
      have hmul : r * (n / r + 1) = r * (n / r) + r := Nat.mul_succ r (n / r)
      omega
  let s : ℕ := (n + p) / r
  have hrs_eq : r * s = n + p := Nat.mul_div_cancel' hdvd
  have hs_ge2 : 2 ≤ s := by
    by_contra hs_lt
    have hs_le1 : s ≤ 1 := by omega
    have hmul : r * s ≤ r * 1 := Nat.mul_le_mul_left r hs_le1
    omega
  let Gpad : SimpleGraph (Fin n ⊕ Fin p) := G ⊕g (⊤ : SimpleGraph (Fin p))
  have e : Fin n ⊕ Fin p ≃ Fin (r * s) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, hrs_eq])
  let G' : SimpleGraph (Fin (r * s)) := Gpad.comap e.symm
  let instG' : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hIso : Gpad ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by simp [G'] }
  have hadm_pad : IsAdmissible r Gpad := isAdmissible_sum_completeGraph G hr hp_lt hadm
  have hfail_pad : ¬ EquitablyColorableFin Gpad r := by
    intro heq
    rcases heq with ⟨c, hc_prop, hc_eq⟩
    let col : Gpad.Coloring (Fin r) := Coloring.mk c fun h => hc_prop _ _ h
    have hcol_eq : col.IsEquitable :=
      (Coloring.isEquitable_iff_card_filter (c := col)).mpr hc_eq
    have hcard_mul : Fintype.card (Fin n ⊕ Fin p) = r * s := by
      simp [Fintype.card_sum, hrs_eq]
    have hall_s : ∀ i : Fin r, (Finset.univ.filter (fun u => c u = i)).card = s := by
      intro i
      have hdiv : Fintype.card (Fin n ⊕ Fin p) / Fintype.card (Fin r) = s := by
        rw [hcard_mul, Fintype.card_fin]
        exact Nat.mul_div_right s hr_pos
      have hcard_eq := Coloring.card_filter_eq_div_of_isEquitable_of_dvd hcol_eq
        ⟨s, by simp [hcard_mul]⟩ i
      rw [hdiv] at hcard_eq
      exact hcard_eq
    have hsplit : ∀ i : Fin r,
        (Finset.univ.filter (fun u => c u = i)).card =
        (Finset.univ.filter (fun v : Fin n => c (.inl v) = i)).card +
        (Finset.univ.filter (fun j : Fin p => c (.inr j) = i)).card := by
      intro i
      let eSplit : {u : Fin n ⊕ Fin p // c u = i} ≃
          {v : Fin n // c (.inl v) = i} ⊕ {j : Fin p // c (.inr j) = i} :=
        { toFun := by rintro ⟨v | j, hx⟩; exact .inl ⟨v, hx⟩; exact .inr ⟨j, hx⟩
          invFun := Sum.elim (fun v => ⟨.inl v.1, v.2⟩) (fun j => ⟨.inr j.1, j.2⟩)
          left_inv := by rintro ⟨v | j, hx⟩ <;> rfl
          right_inv := by rintro (⟨v, hv⟩ | ⟨j, hj⟩) <;> rfl }
      rw [← Fintype.card_subtype (fun u => c u = i), Fintype.card_congr eSplit, Fintype.card_sum,
        Fintype.card_subtype, Fintype.card_subtype]
    have hp_le_one : ∀ i : Fin r,
        (Finset.univ.filter (fun j : Fin p => c (.inr j) = i)).card ≤ 1 := by
      intro i
      rw [Finset.card_le_one]
      intro j₁ hj₁ j₂ hj₂
      by_contra hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have hadj : Gpad.Adj (.inr j₁) (.inr j₂) := by simpa [Gpad] using hne
      exact hc_prop _ _ hadj (hj₁.trans hj₂.symm)
    apply hfail
    refine ⟨fun v => c (.inl v), ?_, ?_⟩
    · intro u v huv
      exact hc_prop (.inl u) (.inl v) (by simpa [Gpad] using huv)
    · intro i j
      have hi := hsplit i
      have hj := hsplit j
      rw [hall_s i] at hi
      rw [hall_s j] at hj
      have hpi := hp_le_one i
      have hpj := hp_le_one j
      dsimp only
      omega
  refine ⟨s, G', instG', hs_ge2, isAdmissible_of_iso hIso hadm_pad, fun hc => hfail_pad (equitablyColorableFin_of_iso hIso hc)⟩

/-- Minimal counterexample `(r, s, G)` to Kierstead–Kostochka Conjecture 3:
minimal first in `r ≥ 3`, then in `s ≥ 2` at order `r * s`, then in `|E(G)|`. -/
structure IsMinCounterexample (r s : ℕ) {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  hr : 3 ≤ r
  hs : 2 ≤ s
  hcard : Fintype.card V = r * s
  hadm : IsAdmissible r G
  hfail : ¬ EquitablyColorableFin G r
  hmin_r : ∀ b n, 3 ≤ b → b < r → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    IsAdmissible b H → EquitablyColorableFin H b
  hmin_s : ∀ s', s' < s → ∀ (H : SimpleGraph (Fin (r * s'))) [DecidableRel H.Adj],
    IsAdmissible r H → EquitablyColorableFin H r
  hmin_e : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
    Nat.card H.edgeSet < Nat.card G.edgeSet →
    IsAdmissible r H → EquitablyColorableFin H r

/-- If the main theorem fails at universe `0`, a minimal counterexample exists. -/
theorem exists_min_counterexample (hfail_all : ¬ KKOre.SpecGate.kierstead_kostochka_ore.{0}) :
    ∃ (r s : ℕ) (G : SimpleGraph (Fin (r * s))) (_ : DecidableRel G.Adj),
      IsMinCounterexample r s G := by
  have hex₀ : ∃ r₀ : ℕ, 3 ≤ r₀ ∧ ∃ n₀ : ℕ,
      ∃ (H : SimpleGraph (Fin n₀)) (_ : DecidableRel H.Adj),
        IsAdmissible r₀ H ∧ ¬ EquitablyColorableFin H r₀ := by
    by_contra hnone
    apply hfail_all
    intro V _ G _ r hr hore hnoK hnoB
    have hadmG : IsAdmissible r G := by
      refine ⟨hore, fun C hforb => ?_⟩
      rcases hforb with hK | ⟨m, hodd, hm1, hm2, hB⟩
      · exact hnoK C hK
      · exact hnoB C m hodd hm1 hm2 hB
    let n := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let G' : SimpleGraph (Fin n) := G.comap e.symm
    let instG' : DecidableRel G'.Adj := Classical.decRel G'.Adj
    have hIso : G ≃g G' := { toEquiv := e, map_rel_iff' := fun {a b} => by simp [G'] }
    by_contra hfailG
    apply hnone
    exact ⟨r, hr, n, G', instG', isAdmissible_of_iso hIso hadmG,
      fun hc => hfailG (equitablyColorableFin_of_iso hIso hc)⟩
  let BadAt (r n : ℕ) : Prop :=
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsAdmissible r H ∧ ¬ EquitablyColorableFin H r
  let BadR (r : ℕ) : Prop := 3 ≤ r ∧ ∃ n, BadAt r n
  have hexR : ∃ r, BadR r := hex₀
  let r : ℕ := Nat.find hexR
  have hr_spec : BadR r := Nat.find_spec hexR
  have hmin_r : ∀ b n, 3 ≤ b → b < r → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      IsAdmissible b H → EquitablyColorableFin H b := by
    intro b n hb hlt H _ hadmH
    by_contra hfailH
    exact Nat.find_min hexR hlt ⟨hb, n, H, inferInstance, hadmH, hfailH⟩
  rcases hr_spec with ⟨hr3, n₁, H₁, _, hadm₁, hfail₁⟩
  obtain ⟨s₁, G₁, instG₁, hs₁_ge2, hadm_p, hfail_p⟩ :=
    exists_padded_counterexample_ore H₁ hr3 hadm₁ hfail₁
  let BadS (s : ℕ) : Prop := 2 ≤ s ∧ BadAt r (r * s)
  have hexS : ∃ s, BadS s := ⟨s₁, hs₁_ge2, G₁, instG₁, hadm_p, hfail_p⟩
  let s : ℕ := Nat.find hexS
  have hs_spec : BadS s := Nat.find_spec hexS
  have hmin_s : ∀ s', s' < s → ∀ (H : SimpleGraph (Fin (r * s'))) [DecidableRel H.Adj],
      IsAdmissible r H → EquitablyColorableFin H r := by
    intro s' hs'_lt H _ hadmH
    by_cases hs'2 : 2 ≤ s'
    · by_contra hfailH
      exact Nat.find_min hexS hs'_lt ⟨hs'2, H, inferInstance, hadmH, hfailH⟩
    · apply equitablyColorableFin_of_card_le H
      rw [Fintype.card_fin]
      have hs'_le1 : s' ≤ 1 := by omega
      have := Nat.mul_le_mul_left r hs'_le1
      omega
  rcases hs_spec with ⟨hs2, H₂, _, hadm₂, hfail₂⟩
  let BadE (m : ℕ) : Prop :=
    ∃ (G' : SimpleGraph (Fin (r * s))) (_ : DecidableRel G'.Adj),
      Nat.card G'.edgeSet = m ∧ IsAdmissible r G' ∧ ¬ EquitablyColorableFin G' r
  have hexE : ∃ m, BadE m := ⟨Nat.card H₂.edgeSet, H₂, inferInstance, rfl, hadm₂, hfail₂⟩
  let m : ℕ := Nat.find hexE
  rcases Nat.find_spec hexE with ⟨G', instG', hm_eq, hadm', hfail'⟩
  have hmin_e : ∀ (H : SimpleGraph (Fin (r * s))) [DecidableRel H.Adj],
      Nat.card H.edgeSet < Nat.card G'.edgeSet →
      IsAdmissible r H → EquitablyColorableFin H r := by
    intro H _ hlt hadmH
    by_contra hfailH
    rw [hm_eq] at hlt
    exact Nat.find_min hexE hlt ⟨H, inferInstance, rfl, hadmH, hfailH⟩
  exact ⟨r, s, G', instG',
    { hr := hr3
      hs := hs2
      hcard := Fintype.card_fin (r * s)
      hadm := hadm'
      hfail := hfail'
      hmin_r := hmin_r
      hmin_s := hmin_s
      hmin_e := hmin_e }⟩

end MinCounterexample

section ColoringVocab
open Classical

/-- Color class of `i` under `c : V → Fin r`. -/
def colorClass {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) (i : Fin r) : Finset V :=
  Finset.univ.filter (fun v => c v = i)

/-- Properness of a coloring `c : V → Fin r`. -/
def IsProper {V : Type*} {r : ℕ} (G : SimpleGraph V) (c : V → Fin r) : Prop :=
  ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Equal `r`-coloring of a graph of order `r * s`: every class has size `s`. -/
def IsEqualColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (r s : ℕ) (c : V → Fin r) : Prop :=
  IsProper G c ∧ ∀ i : Fin r, (colorClass c i).card = s

/-- Near `r`-coloring of a graph of order `r * s`: short class `iS` of size `s - 1`,
surplus class `iL` of size `s + 1`, and all other classes of size `s`. -/
def IsNearColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (r s : ℕ)
    (c : V → Fin r) (iS iL : Fin r) : Prop :=
  iS ≠ iL ∧
  IsProper G c ∧
  (colorClass c iS).card + 1 = s ∧
  (colorClass c iL).card = s + 1 ∧
  ∀ j : Fin r, j ≠ iS → j ≠ iL → (colorClass c j).card = s

lemma IsEqualColoring.equitablyColorableFin {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r s : ℕ} {c : V → Fin r}
    (hc : IsEqualColoring G r s c) : EquitablyColorableFin G r :=
  ⟨c, hc.1, fun i j => by
    change (colorClass c i).card ≤ (colorClass c j).card + 1
    rw [hc.2 i, hc.2 j]; omega⟩

lemma isEqualColoring_of_equitablyColorableFin {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r s : ℕ} (hr : 0 < r) (hcard : Fintype.card V = r * s)
    {c : V → Fin r} (hc : IsEquitableColoring G r c) : IsEqualColoring G r s c := by
  refine ⟨hc.1, fun i => ?_⟩
  let col : G.Coloring (Fin r) := Coloring.mk c fun h => hc.1 _ _ h
  have heq : col.IsEquitable := (Coloring.isEquitable_iff_card_filter (c := col)).mpr hc.2
  have hdiv : Fintype.card V / Fintype.card (Fin r) = s := by
    rw [hcard, Fintype.card_fin]
    exact Nat.mul_div_right s hr
  have hci := Coloring.card_filter_eq_div_of_isEquitable_of_dvd heq ⟨s, by simp [hcard]⟩ i
  rw [hdiv] at hci
  exact hci

/-- Neighbors of `v` in a finset `U`. -/
noncomputable def N_in {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : Finset V :=
  (G.neighborFinset v).filter (· ∈ U)

/-- Number of neighbors of `v` in `U`. -/
noncomputable def degIn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : ℕ :=
  (N_in G U v).card

/-- `v` meets `U` if it has at least one neighbor in `U`. -/
def Meets {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : Prop :=
  ∃ u ∈ U, G.Adj v u

/-- `v` misses `U` if it has no neighbor in `U`. -/
def Misses {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : Prop :=
  ∀ u ∈ U, ¬ G.Adj v u

lemma meets_iff_degIn_pos {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : Meets G U v ↔ 0 < degIn G U v := by
  simp only [Meets, degIn, N_in, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨u, hu, hadj⟩ => ⟨u, hadj, hu⟩, fun ⟨u, hadj, hu⟩ => ⟨u, hu, hadj⟩⟩

lemma misses_iff_degIn_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : Misses G U v ↔ degIn G U v = 0 := by
  simp only [Misses, degIn, N_in, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    Finset.mem_filter, SimpleGraph.mem_neighborFinset, not_and]
  exact ⟨fun h u huv huU => h u huU huv, fun h u huU huv => h u huv huU⟩

lemma not_meets_iff_misses {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : ¬ Meets G U v ↔ Misses G U v := by
  simp [Meets, Misses]

/-- Degree classification relative to `r`: large (`> r`), regular (`= r`), low (`< r`). -/
def IsLarge {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (v : V) : Prop :=
  r < G.degree v

def IsRegular {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (v : V) : Prop :=
  G.degree v = r

def IsLow {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (v : V) : Prop :=
  G.degree v < r

/-- Signed excess `ε_v = d(v) - r`. -/
def eps {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (v : V) : ℤ :=
  (G.degree v : ℤ) - (r : ℤ)

lemma ore_eps_add_le_zero {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hore : HasOreDegreeLe G (2 * r)) {u v : V} (huv : G.Adj u v) :
    eps G r u + eps G r v ≤ 0 := by
  have h := hore u v huv
  unfold eps
  omega

lemma ore_neighbor_low {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hore : HasOreDegreeLe G (2 * r)) {u v : V} (huv : G.Adj u v)
    (hu : IsLarge G r u) : IsLow G r v := by
  have h := hore u v huv
  unfold IsLarge IsLow at *
  omega

/-- Sum of `degIn` over all color classes equals `G.degree v`. -/
lemma sum_degIn_colorClass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (v : V) :
    ∑ i : Fin r, degIn G (colorClass c i) v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbi : (G.neighborFinset v) = Finset.univ.biUnion (fun i : Fin r => N_in G (colorClass c i) v) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, N_in, colorClass, Finset.mem_filter]
    exact ⟨fun hu => ⟨c u, hu, rfl⟩, fun ⟨_, hu, _⟩ => hu⟩
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin r)) (fun i => N_in G (colorClass c i) v) := by
    intro i _ j _ hij
    change Disjoint (N_in G (colorClass c i) v) (N_in G (colorClass c j) v)
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [N_in, colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hui huj
    exact hij (hui.2.symm.trans huj.2)
  conv_rhs => rw [hbi, Finset.card_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
  rfl

/-- Sum of `degIn` over a partition `U ∪ W` (disjoint) equals `degIn` into `U ∪ W`. -/
lemma degIn_union_disjoint {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U W : Finset V} (hdisj : Disjoint U W) (v : V) :
    degIn G (U ∪ W) v = degIn G U v + degIn G W v := by
  unfold degIn N_in
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro x hxU hxW
    simp only [Finset.mem_filter] at hxU hxW
    exact Finset.disjoint_left.mp hdisj hxU.2 hxW.2

/-- For a proper coloring, a vertex has 0 neighbors in its own color class. -/
lemma degIn_self_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} (hprop : IsProper G c) (v : V) :
    degIn G (colorClass c (c v)) v = 0 := by
  rw [← misses_iff_degIn_zero]
  intro u hu hadj
  simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact hprop v u hadj hu.symm

end ColoringVocab

end KKOre
