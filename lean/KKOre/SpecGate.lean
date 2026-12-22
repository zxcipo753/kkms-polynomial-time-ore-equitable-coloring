module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

namespace KKOre.SpecGate
open SimpleGraph

/-- Exact textbook definition of an equitable `k`-coloring of a finite simple graph:
a proper coloring `c : V → Fin k` whose color-class sizes differ by at most `1`. -/
def IsEquitableColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧
    ∀ i j : Fin k,
      (Finset.univ.filter (fun v => c v = i)).card ≤
        (Finset.univ.filter (fun v => c v = j)).card + 1

/-- Exact textbook Ore-degree bound `θ(G) ≤ k`: every edge `u ~ v` satisfies
`deg(u) + deg(v) ≤ k`. -/
def HasOreDegreeLe {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ k

/-- Exact statement of the Main Theorem (2008 Kierstead–Kostochka Conjecture 3):
For `r ≥ 3`, every finite simple graph `G` with `θ(G) ≤ 2r` admits an equitable `r`-coloring
unless some connected component of `G` is isomorphic to `K_{r+1}` or to `K_{m, 2r - m}`
for an odd integer `m` with `1 ≤ m ≤ 2r - 1`. -/
def kierstead_kostochka_ore.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r →
    HasOreDegreeLe G (2 * r) →
    (∀ C : G.ConnectedComponent, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin (r + 1)))) →
    (∀ C : G.ConnectedComponent, ∀ m : ℕ, Odd m → 1 ≤ m → m ≤ 2 * r - 1 →
      ¬ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m)))) →
    ∃ c : V → Fin r, IsEquitableColoring G r c

/-- Exact statement of the Corollary (1994 Chen–Lih–Wu Conjecture, all `r ≥ 3`):
For `r ≥ 3`, every connected finite simple graph `G` with `Δ(G) ≤ r` admits an equitable
`r`-coloring unless `G ≃g K_{r+1}` or (`r` is odd and `G ≃g K_{r, r}`). -/
def chen_lih_wu.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r →
    G.Connected →
    G.maxDegree ≤ r →
    ¬ Nonempty (G ≃g completeGraph (Fin (r + 1))) →
    (Odd r → ¬ Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin r))) →
    ∃ c : V → Fin r, IsEquitableColoring G r c

/-- Immediate corollary (2008 Kierstead–Kostochka Theorem 1):
For `r ≥ 2`, every finite simple graph `G` with `θ(G) ≤ 2r + 1` admits an equitable
`(r + 1)`-coloring. -/
def kierstead_kostochka_2008_thm1.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    2 ≤ r →
    HasOreDegreeLe G (2 * r + 1) →
    ∃ c : V → Fin (r + 1), IsEquitableColoring G (r + 1) c

open Classical

def disconnected_exact_criterion.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → HasOreDegreeLe G (2 * r) →
    (∀ C : G.ConnectedComponent, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin (r + 1)))) →
    (¬ (∃ c : V → Fin r, IsEquitableColoring G r c) ↔
      r ∣ Fintype.card V ∧ ∃ H : G.ConnectedComponent,
        (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * r - 1 ∧
        Nonempty (G.induce H.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m)))) ∧
        (∀ c : (H.suppᶜ : Set V) → Fin r, (∀ u v, (G.induce H.suppᶜ).Adj u v → c u ≠ c v) →
        ∀ i j : Fin r, (Finset.univ.filter fun v => c v = i).card =
          (Finset.univ.filter fun v => c v = j).card))

def equal_coloring_iff_kr_factor_ge_6.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    6 ≤ r → HasOreDegreeLe G (2 * r) → r ∣ Fintype.card V →
    (∀ C : G.ConnectedComponent, ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin (r + 1)))) →
    ∀ H : G.ConnectedComponent, (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * r - 1 ∧
        Nonempty (G.induce H.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * r - m)))) →
      ((∀ c : (H.suppᶜ : Set V) → Fin r, (∀ u v, (G.induce H.suppᶜ).Adj u v → c u ≠ c v) →
        ∀ i j : Fin r, (Finset.univ.filter fun v => c v = i).card =
          (Finset.univ.filter fun v => c v = j).card) ↔
       (∃ (m : ℕ) (e : (H.suppᶜ : Set V) ≃ Fin m × Fin r), ∀ i (a b : Fin r), a ≠ b →
        (G.induce H.suppᶜ).Adj (e.symm (i, a)) (e.symm (i, b))))

def prescribed_monochromatic_edges.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → HasOreDegreeLe G (2 * r) → ¬ (∃ c : V → Fin r, IsEquitableColoring G r c) →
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
    (∀ f, balanced f → max 1 K.card ≤ (internal f).card)

def set_aside_hall_allocation.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → r < Fintype.card V → ∀ {t : ℕ}, 1 ≤ t → t < r → ∀ z : Fin t ↪ V,
    let b := r - t
    let w := max 1 (Fintype.card V / r - 1)
    let Z := Finset.univ.image z
    let H := G.induce (Zᶜ : Set V)
    HasOreDegreeLe H (2 * b) →
    (∀ i : Fin t, ((G.neighborFinset (z i)).filter (· ∉ Z)).card ≤
        2 * b + (t - 1 - i.val) * w) →
    (∀ C : H.ConnectedComponent,
      (Nonempty (H.induce C.supp ≃g completeGraph (Fin (b + 1))) ∨
        (2 ≤ b ∧ (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * b - 1 ∧
        Nonempty (H.induce C.supp ≃g completeBipartiteGraph (Fin m) (Fin (2 * b - m))))) ∨
        (b = 2 ∧ (H.induce C.supp).IsRegularOfDegree 2 ∧
          ¬ (H.induce C.supp).Colorable 2)) →
      ∃ i : Fin t, ∃ y ∈ C.supp, ¬ G.Adj (z i) y.1) →
    ∃ c : V → Fin r, IsEquitableColoring G r c ∧ Function.Injective (c ∘ z)

def degree_sequence_clique_criterion.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → r < Fintype.card V →
    (∃ e : Fin (Fintype.card V) ≃ V, Antitone (fun i => G.degree (e i)) ∧
      (∀ i : Fin (Fintype.card V), i.val + 1 < r → G.degree (e i) < 2 * r - (i.val + 1)) ∧
      (∀ i : Fin (Fintype.card V), i.val = r → G.degree (e i) < r)) →
    (∃ Z : Finset V, Z.card < r ∧ G.IsClique (Z : Set V) ∧
      HasOreDegreeLe (G.induce (Zᶜ : Set V)) (2 * (r - Z.card))) →
    (∃ c : V → Fin r, IsEquitableColoring G r c)

def clsw_conjecture_sufficient.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → r < Fintype.card V →
    ((∀ i : ℕ, 1 ≤ i → i < r →
        (Finset.univ.filter fun v => 2 * r - i ≤ G.degree v).card < i) ∧
      (Finset.univ.filter fun v => r ≤ G.degree v).card ≤ r) →
    (Finset.univ.filter fun v => r < G.degree v).card ≤ 1 →
    ∀ x : V, (∀ v, G.degree v ≤ G.degree x) →
    let s := (Fintype.card V + r - 1) / r
    let k := (Finset.univ.filter fun v => v ≠ x ∧ ¬ G.Adj x v ∧ G.degree v = r).card
    (k ≤ 1 ∨ (2 * k ≤ s ∧ (G.induce ({x}ᶜ : Set V)).CliqueFree r)) →
    (∃ c : V → Fin r, IsEquitableColoring G r c)

def clsw_conjecture_r3.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 < Fintype.card V →
    ((∀ i : ℕ, 1 ≤ i → i < 3 →
        (Finset.univ.filter fun v => 2 * 3 - i ≤ G.degree v).card < i) ∧
      (Finset.univ.filter fun v => 3 ≤ G.degree v).card ≤ 3) →
    (∃ c : V → Fin 3, IsEquitableColoring G 3 c)

def one_vertex_exact_obstruction.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ},
    3 ≤ r → ∀ x : V, G.degree x ≤ 2 * r - 2 →
    HasOreDegreeLe (G.induce ({x}ᶜ : Set V)) (2 * r - 2) →
    (¬ (∃ c : V → Fin r, IsEquitableColoring G r c) ↔
     (¬ G.CliqueFree (r + 1) ∨
      (∃ D : G.ConnectedComponent, x ∈ D.supp ∧
      (∀ y ∈ D.supp, y ≠ x → G.Adj x y) ∧
      (∃ m : ℕ, Odd m ∧ 1 ≤ m ∧ m ≤ 2 * (r - 1) - 1 ∧
        Nonempty (G.induce (D.supp ∩ ({x}ᶜ)) ≃g completeBipartiteGraph (Fin m) (Fin (2 * (r - 1) - m)))) ∧
      (∀ C : G.ConnectedComponent, C ≠ D →
        Nonempty (G.induce C.supp ≃g completeGraph (Fin r)) ∨ Nat.card C.supp = 1 ∨
          (r = 3 ∧ Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin 1) (Fin 3)))) ∧
      (∀ C E : G.ConnectedComponent, C ≠ D → E ≠ D →
        ¬ Nonempty (G.induce C.supp ≃g completeGraph (Fin r)) → ¬ Nonempty (G.induce E.supp ≃g completeGraph (Fin r)) → C = E))))

def one_vertex_tightness_k1_2r_sub_1 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    let V := Fin 1 ⊕ Fin (2 * r - 1)
    let G := completeBipartiteGraph (Fin 1) (Fin (2 * r - 1))
    ∀ j : Fin 1,
    let x : V := Sum.inl j
    let H := G.induce ({x}ᶜ : Set V)
    G.degree x = 2 * r - 1 ∧
    HasOreDegreeLe H (0) ∧ HasOreDegreeLe H (2 * r - 2) ∧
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
    ¬ (∃ c : V → Fin r, IsEquitableColoring G r c)

def one_vertex_tightness_k3_2r_sub_3 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    let V := Fin 3 ⊕ Fin (2 * r - 3)
    let G := completeBipartiteGraph (Fin 3) (Fin (2 * r - 3))
    ∀ j : Fin 3,
    let x : V := Sum.inl j
    let H := G.induce ({x}ᶜ : Set V)
    G.degree x = 2 * r - 3 ∧ G.degree x ≤ 2 * r - 2 ∧
    HasOreDegreeLe H (2 * r - 1) ∧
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
    ¬ (∃ c : V → Fin r, IsEquitableColoring G r c)

end KKOre.SpecGate
