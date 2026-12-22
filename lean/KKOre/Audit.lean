module

public import KKOre.Main

/-!
# Independent Spec-Gate & Audit Bundle (`KKOre.Audit`)

Verifies by definitional equality (`rfl`) that the exported theorems in `KKOre.Main` match
the exact expanded textbook definitions (proper coloring, equitable color-class sizes differing
by at most `1`, Ore degree bound `deg(u) + deg(v) ≤ k`, and excluded components `K_{r+1}` and
`K_{m, 2r - m}`), bundles the exported results, and audits all exported targets.
-/

@[expose] public section

open SimpleGraph

namespace KKOre.Audit

/-- Definitional spec-gate for the Main Theorem (2008 Kierstead–Kostochka Conjecture 3):
equates `KKOre.SpecGate.kierstead_kostochka_ore.{u}` with the full expanded textbook statement
by `rfl`. -/
theorem spec_gate_kierstead_kostochka_ore.{u} :
    KKOre.SpecGate.kierstead_kostochka_ore.{u} =
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
        3 ≤ r →
        (∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ 2 * r) →
        (∀ C : G.ConnectedComponent, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin (r + 1)))) →
        (∀ C : G.ConnectedComponent, ∀ m : ℕ, Odd m → 1 ≤ m → m ≤ 2 * r - 1 →
          ¬ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m)))) →
        ∃ c : V → Fin r,
          (∀ u v, G.Adj u v → c u ≠ c v) ∧
            ∀ i j : Fin r,
              (Finset.univ.filter (fun v => c v = i)).card ≤
                (Finset.univ.filter (fun v => c v = j)).card + 1) :=
  rfl

/-- Definitional spec-gate for the 1994 Chen–Lih–Wu Conjecture (`r ≥ 3`):
equates `KKOre.SpecGate.chen_lih_wu.{u}` with the full expanded textbook statement by `rfl`. -/
theorem spec_gate_chen_lih_wu.{u} :
    KKOre.SpecGate.chen_lih_wu.{u} =
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
        3 ≤ r →
        G.Connected →
        G.maxDegree ≤ r →
        ¬ Nonempty (G ≃g completeGraph (Fin (r + 1))) →
        (Odd r → ¬ Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin r))) →
        ∃ c : V → Fin r,
          (∀ u v, G.Adj u v → c u ≠ c v) ∧
            ∀ i j : Fin r,
              (Finset.univ.filter (fun v => c v = i)).card ≤
                (Finset.univ.filter (fun v => c v = j)).card + 1) :=
  rfl

/-- Definitional spec-gate for 2008 Kierstead–Kostochka Theorem 1:
equates `KKOre.SpecGate.kierstead_kostochka_2008_thm1.{u}` with the full expanded textbook
statement by `rfl`. -/
theorem spec_gate_kierstead_kostochka_2008_thm1.{u} :
    KKOre.SpecGate.kierstead_kostochka_2008_thm1.{u} =
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
        2 ≤ r →
        (∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ 2 * r + 1) →
        ∃ c : V → Fin (r + 1),
          (∀ u v, G.Adj u v → c u ≠ c v) ∧
            ∀ i j : Fin (r + 1),
              (Finset.univ.filter (fun v => c v = i)).card ≤
                (Finset.univ.filter (fun v => c v = j)).card + 1) :=
  rfl

open Classical

theorem spec_gate_disconnected_exact_criterion.{u} :
    KKOre.SpecGate.disconnected_exact_criterion.{u} =
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → (∀ u v, G.Adj u v → G.degree u + G.degree v ≤ (2 * r)) →
    (∀ C : G.ConnectedComponent, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin (r + 1)))) →
    (¬ (∃ c : V → Fin r, ((∀ u v, G.Adj u v → c u ≠ c v) ∧
        ∀ i j : Fin r, (Finset.univ.filter (fun v => c v = i)).card ≤
          (Finset.univ.filter (fun v => c v = j)).card + 1)) ↔
      r ∣ Fintype.card V ∧ ∃ H : G.ConnectedComponent,
        (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * r - 1 ∧
        Nonempty (G.induce H.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m)))) ∧
        (∀ c : (H.suppᶜ : Set V) → Fin r, (∀ u v, (G.induce H.suppᶜ).Adj u v → c u ≠ c v) →
        ∀ i j : Fin r, (Finset.univ.filter fun v => c v = i).card =
          (Finset.univ.filter fun v => c v = j).card))) :=
  rfl

theorem spec_gate_equal_coloring_iff_kr_factor_ge_6.{u} :
    KKOre.SpecGate.equal_coloring_iff_kr_factor_ge_6.{u} =
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    6 ≤ r → (∀ u v, G.Adj u v → G.degree u + G.degree v ≤ (2 * r)) → r ∣ Fintype.card V →
    (∀ C : G.ConnectedComponent, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin (r + 1)))) →
    ∀ H : G.ConnectedComponent, (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * r - 1 ∧
        Nonempty (G.induce H.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m)))) →
      ((∀ c : (H.suppᶜ : Set V) → Fin r, (∀ u v, (G.induce H.suppᶜ).Adj u v → c u ≠ c v) →
        ∀ i j : Fin r, (Finset.univ.filter fun v => c v = i).card =
          (Finset.univ.filter fun v => c v = j).card) ↔
       (∃ (m : ℕ) (e : (H.suppᶜ : Set V) ≃ Fin m × Fin r), ∀ i (a b : Fin r), a ≠ b →
        (G.induce H.suppᶜ).Adj (e.symm (i, a)) (e.symm (i, b))))) :=
  rfl

theorem spec_gate_prescribed_monochromatic_edges.{u} :
    KKOre.SpecGate.prescribed_monochromatic_edges.{u} =
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → (∀ u v, G.Adj u v → G.degree u + G.degree v ≤ (2 * r)) → ¬ (∃ c : V → Fin r, ((∀ u v, G.Adj u v → c u ≠ c v) ∧
        ∀ i j : Fin r, (Finset.univ.filter (fun v => c v = i)).card ≤
          (Finset.univ.filter (fun v => c v = j)).card + 1)) →
    let K := (@Finset.univ G.ConnectedComponent (Fintype.ofFinite _)).filter fun C =>
      Nonempty (G.induce C.supp ≃g completeGraph (Fin (r + 1)))
    let balanced := fun f : V → Fin r => ∀ i j : Fin r,
      (Finset.univ.filter fun v => f v = i).card ≤
        (Finset.univ.filter fun v => f v = j).card + 1
    let internal := fun f : V → Fin r => G.edgeFinset.filter fun e =>
      ∃ u v, e = s(u, v) ∧ f u = f v
    (0 < K.card → ∀ pick : G.ConnectedComponent → Sym2 V,
      (∀ C ∈ K, ∃ u ∈ C.supp, ∃ v ∈ C.supp, G.Adj u v ∧ pick C = s(u, v)) →
      ∃ f, balanced f ∧ internal f = K.image pick) ∧
    (K.card = 0 → ∀ H : G.ConnectedComponent, (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * r - 1 ∧
        Nonempty (G.induce H.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m)))) →
      ∀ u ∈ H.supp, ∀ v ∈ H.supp, G.Adj u v →
        ∃ f, balanced f ∧ internal f = {s(u, v)}) ∧
    (∃ f, balanced f ∧ (internal f).card = max 1 K.card) ∧
    (∀ f, balanced f → max 1 K.card ≤ (internal f).card)) :=
  rfl

theorem spec_gate_set_aside_hall_allocation.{u} :
    KKOre.SpecGate.set_aside_hall_allocation.{u} =
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → r < Fintype.card V → ∀ {t : ℕ}, 1 ≤ t → t < r → ∀ z : Fin t ↪ V,
    let b := r - t
    let w := max 1 (Fintype.card V / r - 1)
    let Z := Finset.univ.image z
    let H := G.induce (Zᶜ : Set V)
    (∀ u v, H.Adj u v → H.degree u + H.degree v ≤ (2 * b)) →
    (∀ i : Fin t, ((G.neighborFinset (z i)).filter (· ∉ Z)).card ≤
        2 * b + (t - 1 - i.val) * w) →
    (∀ C : H.ConnectedComponent,
      (Nonempty (H.induce C.supp ≃g completeGraph (Fin (b + 1))) ∨
        (2 ≤ b ∧ (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * b - 1 ∧
        Nonempty (H.induce C.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * b - m))))) ∨
        (b = 2 ∧ (H.induce C.supp).IsRegularOfDegree 2 ∧
          ¬ (H.induce C.supp).Colorable 2)) →
      ∃ i : Fin t, ∃ y ∈ C.supp, ¬ G.Adj (z i) y.1) →
    ∃ c : V → Fin r, ((∀ u v, G.Adj u v → c u ≠ c v) ∧
        ∀ i j : Fin r, (Finset.univ.filter (fun v => c v = i)).card ≤
          (Finset.univ.filter (fun v => c v = j)).card + 1) ∧ Function.Injective (c ∘ z)) :=
  rfl

theorem spec_gate_degree_sequence_clique_criterion.{u} :
    KKOre.SpecGate.degree_sequence_clique_criterion.{u} =
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → r < Fintype.card V →
    (∃ e : Fin (Fintype.card V) ≃ V, Antitone (fun i => G.degree (e i)) ∧
      (∀ i : Fin (Fintype.card V), i.val + 1 < r → G.degree (e i) < 2 * r - (i.val + 1)) ∧
      (∀ i : Fin (Fintype.card V), i.val = r → G.degree (e i) < r)) →
    (∃ Z : Finset V, Z.card < r ∧ G.IsClique (Z : Set V) ∧
      (∀ u v, (G.induce (Zᶜ : Set V)).Adj u v → (G.induce (Zᶜ : Set V)).degree u + (G.induce (Zᶜ : Set V)).degree v ≤ (2 * (r - Z.card)))) →
    (∃ c : V → Fin r, ((∀ u v, G.Adj u v → c u ≠ c v) ∧
        ∀ i j : Fin r, (Finset.univ.filter (fun v => c v = i)).card ≤
          (Finset.univ.filter (fun v => c v = j)).card + 1))) :=
  rfl

theorem spec_gate_clsw_conjecture_sufficient.{u} :
    KKOre.SpecGate.clsw_conjecture_sufficient.{u} =
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → r < Fintype.card V →
    ((∀ i : ℕ, 1 ≤ i → i < r →
        (Finset.univ.filter fun v => 2 * r - i ≤ G.degree v).card < i) ∧
      (Finset.univ.filter fun v => r ≤ G.degree v).card ≤ r) →
    (Finset.univ.filter fun v => r < G.degree v).card ≤ 1 →
    ∀ x : V, (∀ v, G.degree v ≤ G.degree x) →
    let s := (Fintype.card V + r - 1) / r
    let k := (Finset.univ.filter fun v => v ≠ x ∧ ¬ G.Adj x v ∧ G.degree v = r).card
    (k ≤ 1 ∨ (2 * k ≤ s ∧ (G.induce ({x}ᶜ : Set V)).CliqueFree r)) →
    (∃ c : V → Fin r, ((∀ u v, G.Adj u v → c u ≠ c v) ∧
        ∀ i j : Fin r, (Finset.univ.filter (fun v => c v = i)).card ≤
          (Finset.univ.filter (fun v => c v = j)).card + 1))) :=
  rfl

theorem spec_gate_clsw_conjecture_r3.{u} :
    KKOre.SpecGate.clsw_conjecture_r3.{u} =
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 < Fintype.card V →
    ((∀ i : ℕ, 1 ≤ i → i < 3 →
        (Finset.univ.filter fun v => 2 * 3 - i ≤ G.degree v).card < i) ∧
      (Finset.univ.filter fun v => 3 ≤ G.degree v).card ≤ 3) →
    (∃ c : V → Fin 3, ((∀ u v, G.Adj u v → c u ≠ c v) ∧
        ∀ i j : Fin 3, (Finset.univ.filter (fun v => c v = i)).card ≤
          (Finset.univ.filter (fun v => c v = j)).card + 1))) :=
  rfl

theorem spec_gate_one_vertex_exact_obstruction.{u} :
    KKOre.SpecGate.one_vertex_exact_obstruction.{u} =
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → ∀ x : V, G.degree x ≤ 2 * r - 2 →
    (∀ u v, (G.induce ({x}ᶜ : Set V)).Adj u v → (G.induce ({x}ᶜ : Set V)).degree u + (G.induce ({x}ᶜ : Set V)).degree v ≤ (2 * r - 2)) →
    (¬ (∃ c : V → Fin r, ((∀ u v, G.Adj u v → c u ≠ c v) ∧
        ∀ i j : Fin r, (Finset.univ.filter (fun v => c v = i)).card ≤
          (Finset.univ.filter (fun v => c v = j)).card + 1)) ↔
     (¬ G.CliqueFree (r + 1) ∨
      (∃ D : G.ConnectedComponent, x ∈ D.supp ∧
      (∀ y ∈ D.supp, y ≠ x → G.Adj x y) ∧
      (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * (r - 1) - 1 ∧
        Nonempty (G.induce (D.supp ∩ ({x}ᶜ)) ≃g completeBipartiteGraph (Fin m) (Fin (2 * (r - 1) - m)))) ∧
      (∀ C : G.ConnectedComponent, C ≠ D →
        Nonempty (G.induce C.supp ≃g completeGraph (Fin r)) ∨ Nat.card C.supp = 1 ∨
          (r = 3 ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin 1) (Fin 3)))) ∧
      (∀ C E : G.ConnectedComponent, C ≠ D → E ≠ D →
        ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin r)) → ¬ Nonempty (G.induce E.supp ≃g completeGraph (Fin r)) → C = E))))) :=
  rfl

theorem spec_gate_one_vertex_tightness_k1_2r_sub_1 :
    KKOre.SpecGate.one_vertex_tightness_k1_2r_sub_1 =
    (∀ r : ℕ, 3 ≤ r →
    let V := Fin 1 ⊕ Fin (2 * r - 1)
    let G := completeBipartiteGraph (Fin 1) (Fin (2 * r - 1))
    ∀ j : Fin 1,
    let x : V := Sum.inl j
    let H := G.induce ({x}ᶜ : Set V)
    G.degree x = 2 * r - 1 ∧
    (∀ u v, H.Adj u v → H.degree u + H.degree v ≤ (0)) ∧
    (∀ u v, H.Adj u v → H.degree u + H.degree v ≤ (2 * r - 2)) ∧
    ¬ (¬ G.CliqueFree (r + 1) ∨
      (∃ D : G.ConnectedComponent, x ∈ D.supp ∧
      (∀ y ∈ D.supp, y ≠ x → G.Adj x y) ∧
      (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * (r - 1) - 1 ∧
        Nonempty (G.induce (D.supp ∩ ({x}ᶜ)) ≃g completeBipartiteGraph (Fin m) (Fin (2 * (r - 1) - m)))) ∧
      (∀ C : G.ConnectedComponent, C ≠ D →
        Nonempty (G.induce C.supp ≃g completeGraph (Fin r)) ∨ Nat.card C.supp = 1 ∨
          (r = 3 ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin 1) (Fin 3)))) ∧
      (∀ C E : G.ConnectedComponent, C ≠ D → E ≠ D →
        ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin r)) → ¬ Nonempty (G.induce E.supp ≃g completeGraph (Fin r)) → C = E))) ∧
    ¬ (∃ c : V → Fin r, ((∀ u v, G.Adj u v → c u ≠ c v) ∧
        ∀ i j : Fin r, (Finset.univ.filter (fun v => c v = i)).card ≤
          (Finset.univ.filter (fun v => c v = j)).card + 1))) :=
  rfl

theorem spec_gate_one_vertex_tightness_k3_2r_sub_3 :
    KKOre.SpecGate.one_vertex_tightness_k3_2r_sub_3 =
    (∀ r : ℕ, 3 ≤ r →
    let V := Fin 3 ⊕ Fin (2 * r - 3)
    let G := completeBipartiteGraph (Fin 3) (Fin (2 * r - 3))
    ∀ j : Fin 3,
    let x : V := Sum.inl j
    let H := G.induce ({x}ᶜ : Set V)
    G.degree x = 2 * r - 3 ∧ G.degree x ≤ 2 * r - 2 ∧
    (∀ u v, H.Adj u v → H.degree u + H.degree v ≤ (2 * r - 1)) ∧
    (∃ u v, H.Adj u v ∧ H.degree u + H.degree v = 2 * r - 1) ∧
    ¬ (¬ G.CliqueFree (r + 1) ∨
      (∃ D : G.ConnectedComponent, x ∈ D.supp ∧
      (∀ y ∈ D.supp, y ≠ x → G.Adj x y) ∧
      (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * (r - 1) - 1 ∧
        Nonempty (G.induce (D.supp ∩ ({x}ᶜ)) ≃g completeBipartiteGraph (Fin m) (Fin (2 * (r - 1) - m)))) ∧
      (∀ C : G.ConnectedComponent, C ≠ D →
        Nonempty (G.induce C.supp ≃g completeGraph (Fin r)) ∨ Nat.card C.supp = 1 ∨
          (r = 3 ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin 1) (Fin 3)))) ∧
      (∀ C E : G.ConnectedComponent, C ≠ D → E ≠ D →
        ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin r)) → ¬ Nonempty (G.induce E.supp ≃g completeGraph (Fin r)) → C = E))) ∧
    ¬ (∃ c : V → Fin r, ((∀ u v, G.Adj u v → c u ≠ c v) ∧
        ∀ i j : Fin r, (Finset.univ.filter (fun v => c v = i)).card ≤
          (Finset.univ.filter (fun v => c v = j)).card + 1))) :=
  rfl

theorem verified_bundle.{u} :
    KKOre.SpecGate.kierstead_kostochka_ore.{u} ∧
    KKOre.SpecGate.chen_lih_wu.{u} ∧
    KKOre.SpecGate.kierstead_kostochka_2008_thm1.{u} ∧
    KKOre.SpecGate.disconnected_exact_criterion.{u} ∧
    KKOre.SpecGate.equal_coloring_iff_kr_factor_ge_6.{u} ∧
    KKOre.SpecGate.prescribed_monochromatic_edges.{u} ∧
    KKOre.SpecGate.set_aside_hall_allocation.{u} ∧
    KKOre.SpecGate.degree_sequence_clique_criterion.{u} ∧
    KKOre.SpecGate.clsw_conjecture_sufficient.{u} ∧
    KKOre.SpecGate.clsw_conjecture_r3.{u} ∧
    KKOre.SpecGate.one_vertex_exact_obstruction.{u} ∧
    KKOre.SpecGate.one_vertex_tightness_k1_2r_sub_1 ∧
    KKOre.SpecGate.one_vertex_tightness_k3_2r_sub_3 :=
  ⟨KKOre.kierstead_kostochka_ore.{u},
   KKOre.chen_lih_wu.{u},
   KKOre.kierstead_kostochka_2008_thm1.{u},
   KKOre.disconnected_exact_criterion.{u},
   KKOre.equal_coloring_iff_kr_factor_ge_6.{u},
   KKOre.prescribed_monochromatic_edges.{u},
   KKOre.set_aside_hall_allocation.{u},
   KKOre.degree_sequence_clique_criterion.{u},
   KKOre.clsw_conjecture_sufficient.{u},
   KKOre.clsw_conjecture_r3.{u},
   KKOre.one_vertex_exact_obstruction.{u},
   KKOre.one_vertex_tightness_k1_2r_sub_1,
   KKOre.one_vertex_tightness_k3_2r_sub_3⟩

end KKOre.Audit

#print axioms KKOre.kierstead_kostochka_ore
#print axioms KKOre.chen_lih_wu
#print axioms KKOre.kierstead_kostochka_2008_thm1
#print axioms KKOre.disconnected_exact_criterion
#print axioms KKOre.equal_coloring_iff_kr_factor_ge_6
#print axioms KKOre.prescribed_monochromatic_edges
#print axioms KKOre.set_aside_hall_allocation
#print axioms KKOre.degree_sequence_clique_criterion
#print axioms KKOre.clsw_conjecture_sufficient
#print axioms KKOre.clsw_conjecture_r3
#print axioms KKOre.one_vertex_exact_obstruction
#print axioms KKOre.one_vertex_tightness_k1_2r_sub_1
#print axioms KKOre.one_vertex_tightness_k3_2r_sub_3
#print axioms KKOre.Audit.spec_gate_kierstead_kostochka_ore
#print axioms KKOre.Audit.spec_gate_chen_lih_wu
#print axioms KKOre.Audit.spec_gate_kierstead_kostochka_2008_thm1
#print axioms KKOre.Audit.spec_gate_disconnected_exact_criterion
#print axioms KKOre.Audit.spec_gate_equal_coloring_iff_kr_factor_ge_6
#print axioms KKOre.Audit.spec_gate_prescribed_monochromatic_edges
#print axioms KKOre.Audit.spec_gate_set_aside_hall_allocation
#print axioms KKOre.Audit.spec_gate_degree_sequence_clique_criterion
#print axioms KKOre.Audit.spec_gate_clsw_conjecture_sufficient
#print axioms KKOre.Audit.spec_gate_clsw_conjecture_r3
#print axioms KKOre.Audit.spec_gate_one_vertex_exact_obstruction
#print axioms KKOre.Audit.spec_gate_one_vertex_tightness_k1_2r_sub_1
#print axioms KKOre.Audit.spec_gate_one_vertex_tightness_k3_2r_sub_3
#print axioms KKOre.Audit.verified_bundle
