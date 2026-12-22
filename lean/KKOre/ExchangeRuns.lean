module

public import KKOre.Exchanges
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sections 8.3–8.4: Exchange Runs, Lemma 8.1 (`fresh`), and Ordinary Stops (`ordinary`)

Formalizes Sections 8.3 and 8.4 of `main.tex` (lines 1359–1537):
- Hard-component and exceptional-biclique saturation on `HelperState` (`hardComp_props`,
  `exceptionalBiclique_props`, `balance_Dcur_of_no_hardComp`).
- Deleting one or two adjacent vertices from a hard component (`hardComp_delete_one_props`,
  `hardComp_delete_two_part_coloring`).
- `RunPiece` and `ActiveRun`: ordered exchange history `(u_0, p_0), ..., (u_k, p_k)` with `u_0 = v`.
- **Lemma 8.1 (`fresh`)**: `ActiveRun.init`, `ActiveRun.fresh_hardComp`, `ActiveRun.fresh_continuations`,
  `ActiveRun.advance` — disjoint original components `Q_i - p_i` of `G[B₀ - v]`, at least `b - t`
  qualifying continuations with unique unused helper neighbors, witness preservation, and termination.
- **Section 8.4 (`ordinary`)**: `ordinary_stop_intermediate_deletable`, `ordinary_stop_props` —
  deletability of intermediate insertions via `balance_piece_biclique_remainder`, zero final cost at
  intermediate recipients, `≥ 2` target contacts at the final insertion `z`, final cleanliness, and
  the per-run cost comparison inequality.
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate

namespace KKOre

open TermState (otherAcc mem_otherAcc_iff equal_coloring_of_split)

private noncomputable instance instFintypeConnectedComponentRuns {W : Type*} [Fintype W] (H : SimpleGraph W) :
    Fintype H.ConnectedComponent := Fintype.ofFinite _

lemma equitablyColorableFin_of_iso_cast' {V₁ V₂ : Type*} [Fintype V₁] [inst₂ : Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ} (e : G₁ ≃g G₂)
    {inst₂' : Fintype V₂} (h : @EquitablyColorableFin V₂ inst₂' G₂ k) :
    EquitablyColorableFin G₁ k := by
  have heq : inst₂' = inst₂ := Subsingleton.elim _ _
  subst heq
  exact equitablyColorableFin_of_iso e h

lemma connected_of_iso' {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (hc : H₁.Connected) : H₂.Connected := by
  have : Nonempty W₂ := ⟨e hc.nonempty.some⟩
  refine ⟨fun y₁ y₂ => ?_⟩
  have hr := (hc (e.symm y₁) (e.symm y₂)).map e.toHom
  change H₂.Reachable (e (e.symm y₁)) (e (e.symm y₂)) at hr
  rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hr

/-! ## Part 1: Component Finsets, Saturation on `HelperState`, and Hard-Component Deletion -/

section HardCompHelpers
open Classical

/-- Finset of vertices belonging to a connected component `C` of `G[S]`. -/
noncomputable def compFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (C : (G.induce (S : Set V)).ConnectedComponent) : Finset V :=
  Finset.univ.filter (fun u => ∃ h : u ∈ S, (⟨u, h⟩ : ↥(S : Set V)) ∈ C.supp)

lemma mem_compFinset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {C : (G.induce (S : Set V)).ConnectedComponent} {u : V} :
    u ∈ compFinset G S C ↔ ∃ h : u ∈ S, (⟨u, h⟩ : ↥(S : Set V)) ∈ C.supp := by
  simp [compFinset]

lemma compFinset_subset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (C : (G.induce (S : Set V)).ConnectedComponent) :
    compFinset G S C ⊆ S :=
  fun _ hu => (mem_compFinset.mp hu).choose

lemma compFinset_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (C : (G.induce (S : Set V)).ConnectedComponent) :
    (compFinset G S C).Nonempty := by
  obtain ⟨z, hz⟩ := C.exists_rep
  exact ⟨z.1, mem_compFinset.mpr ⟨Finset.mem_coe.mp z.2, (ConnectedComponent.mem_supp_iff C z).mpr hz⟩⟩

lemma compFinset_closed {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (C : (G.induce (S : Set V)).ConnectedComponent)
    {u w : V} (hu : u ∈ compFinset G S C) (hw : w ∈ S) (huw : G.Adj u w) :
    w ∈ compFinset G S C := by
  rcases mem_compFinset.mp hu with ⟨huS, huC⟩
  refine mem_compFinset.mpr ⟨hw, ?_⟩
  rw [ConnectedComponent.mem_supp_iff] at huC ⊢
  exact (ConnectedComponent.eq.mpr
    (show (G.induce (S : Set V)).Adj ⟨u, Finset.mem_coe.mpr huS⟩ ⟨w, Finset.mem_coe.mpr hw⟩ from huw).reachable).symm.trans huC

/-- Natural isomorphism between `G.induce (compFinset G S C)` and `(G.induce S).induce C.supp`. -/
noncomputable def compFinsetIso {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (C : (G.induce (S : Set V)).ConnectedComponent) :
    G.induce (compFinset G S C : Set V) ≃g (G.induce (S : Set V)).induce C.supp where
  toFun := fun z =>
    let h := mem_compFinset.mp (Finset.mem_coe.mp z.2)
    ⟨⟨z.1, Finset.mem_coe.mpr h.choose⟩, h.choose_spec⟩
  invFun := fun z => ⟨z.1.1, Finset.mem_coe.mpr (mem_compFinset.mpr ⟨Finset.mem_coe.mp z.1.2, z.2⟩)⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
  map_rel_iff' := Iff.rfl

lemma degIn_eq_degIn_compFinset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (C : (G.induce (S : Set V)).ConnectedComponent)
    {u : V} (hu : u ∈ compFinset G S C) :
    degIn G S u = degIn G (compFinset G S C) u := by
  unfold degIn
  congr 1; ext w; simp only [mem_N_in]
  exact ⟨fun ⟨hadj, hwS⟩ => ⟨hadj, compFinset_closed C hu hwS hadj⟩,
    fun ⟨hadj, hwC⟩ => ⟨hadj, compFinset_subset C hwC⟩⟩

lemma degIn_compFinset_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (C : (G.induce (S : Set V)).ConnectedComponent)
    {u : V} (hu : u ∈ compFinset G S C) :
    degIn G (compFinset G S C) u =
      ((G.induce (S : Set V)).induce C.supp).degree
        ⟨⟨u, Finset.mem_coe.mpr (mem_compFinset.mp hu).choose⟩, (mem_compFinset.mp hu).choose_spec⟩ := by
  let e := compFinsetIso G S C
  have h1 := (e.degree_eq ⟨u, Finset.mem_coe.mpr hu⟩).symm
  change degIn G (compFinset G S C) u = ((G.induce (S : Set V)).induce C.supp).degree (e ⟨u, Finset.mem_coe.mpr hu⟩)
  rw [← h1, ← SimpleGraph.card_neighborFinset_eq_degree]
  unfold degIn
  refine Finset.card_bij (fun w hw => ⟨w, Finset.mem_coe.mpr (mem_N_in.mp hw).2⟩)
    (fun w hw => (SimpleGraph.mem_neighborFinset (G.induce (compFinset G S C : Set V)) _ _).mpr (mem_N_in.mp hw).1)
    (fun _ _ _ _ h => Subtype.mk.inj h)
    (fun z hz => ⟨z.1, mem_N_in.mpr ⟨(SimpleGraph.mem_neighborFinset (G.induce (compFinset G S C : Set V)) _ _).mp hz,
      Finset.mem_coe.mp z.2⟩, Subtype.ext rfl⟩)

/-- Predicate: `Q` is a connected component of `G[S]`. -/
def IsCompIn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Q : Finset V) : Prop :=
  Q.Nonempty ∧ Q ⊆ S ∧ (G.induce (Q : Set V)).Connected ∧
    ∀ u ∈ Q, ∀ w ∈ S, G.Adj u w → w ∈ Q

lemma compFinset_isCompIn {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (C : (G.induce (S : Set V)).ConnectedComponent) :
    IsCompIn G S (compFinset G S C) := by
  refine ⟨compFinset_nonempty C, compFinset_subset C, ?_, fun u hu w hw hadj => compFinset_closed C hu hw hadj⟩
  have hconnC : ((G.induce (S : Set V)).induce C.supp).Connected := by
    obtain ⟨w, hw⟩ := C.exists_rep
    have hw_mem : w ∈ C.supp := (ConnectedComponent.mem_supp_iff C w).mpr hw
    have : Nonempty C.supp := ⟨⟨w, hw_mem⟩⟩
    refine ⟨fun x y => ?_⟩
    have hx : (G.induce (S : Set V)).connectedComponentMk x.1 = C := (ConnectedComponent.mem_supp_iff C x.1).mp x.2
    have hy : (G.induce (S : Set V)).connectedComponentMk y.1 = C := (ConnectedComponent.mem_supp_iff C y.1).mp y.2
    rcases ConnectedComponent.eq.mp (hx.trans hy.symm) with ⟨p⟩
    refine ⟨Walk.induce C.supp p (fun z hz => ?_)⟩
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr (Walk.reachable (p.takeUntil z hz).reverse)).trans hx
  exact connected_of_iso' (compFinsetIso G S C).symm hconnC

lemma isCompIn_eq_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Q₁ Q₂ : Finset V} (h1 : IsCompIn G S Q₁) (h2 : IsCompIn G S Q₂)
    {u : V} (hu1 : u ∈ Q₁) (hu2 : u ∈ Q₂) : Q₁ = Q₂ := by
  have hsub : ∀ {A B : Finset V}, IsCompIn G S A → IsCompIn G S B → u ∈ A → u ∈ B → A ⊆ B := by
    intro A B hA hB huA huB x hxA
    rcases hA.2.2.1 ⟨u, Finset.mem_coe.mpr huA⟩ ⟨x, Finset.mem_coe.mpr hxA⟩ with ⟨p⟩
    have hwalk : ∀ {a b : ↥(A : Set V)}, (G.induce (A : Set V)).Walk a b → a.1 ∈ B → b.1 ∈ B := by
      intro a b q; induction q with
      | nil => exact id
      | @cons a₁ a₂ _ hadj _ ih => intro ha1; exact ih (hB.2.2.2 a₁.1 ha1 a₂.1 (hA.2.1 (Finset.mem_coe.mp a₂.2)) hadj)
    exact hwalk p huB
  exact Finset.Subset.antisymm (hsub h1 h2 hu1 hu2) (hsub h2 h1 hu2 hu1)

/-- Saturation lemma on `HelperState`: if two adjacent vertices `u, w ∈ hs.Dcur` satisfy
`degIn G hs.Dcur u + degIn G hs.Dcur w = 2 * b`, then BOTH have:
- `degIn G hs.Dcur + accCount = G.degree`
- exact contact `1` in EVERY unchanged accessible class `Y ∈ acc₀.erase H`
- exact contact `1` in `hs.Hcur`! -/
lemma HelperState.ore_Dcur_tight {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c₀ : V → Fin r} {iS X H : Fin r} {v : V} {he : HelperExitData G c₀ iS X H v}
    (hs : HelperState G c₀ iS X H v he) (hore : HasOreDegreeLe G (2 * r))
    {u w : V} (huD : u ∈ hs.Dcur) (hwD : w ∈ hs.Dcur) (huw : G.Adj u w)
    (hsum : degIn G hs.Dcur u + degIn G hs.Dcur w = 2 * inaccCount G c₀ iS) :
    (degIn G hs.Dcur u + accCount G c₀ iS = G.degree u ∧
      (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u).card = 1) ∧
      (N_in G hs.Hcur u).card = 1) ∧
    (degIn G hs.Dcur w + accCount G c₀ iS = G.degree w ∧
      (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) w).card = 1) ∧
      (N_in G hs.Hcur w).card = 1) := by
  have hpart : ∀ z ∈ hs.Dcur,
      (∑ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) z).card) +
      (N_in G hs.Hcur z).card + degIn G hs.Dcur z ≤ G.degree z ∧
      (∀ Y ∈ (accClasses G c₀ iS).erase H, 1 ≤ (N_in G (colorClass c₀ Y) z).card) ∧
      1 ≤ (N_in G hs.Hcur z).card := by
    intro z hzD
    have hge_other : ∀ Y ∈ (accClasses G c₀ iS).erase H, 1 ≤ (N_in G (colorClass c₀ Y) z).card := by
      intro Y hY; rcases hs.hD_meets_other z hzD Y hY with ⟨q, hqY, hzq⟩
      exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hzq, hqY⟩⟩
    have hge_H : 1 ≤ (N_in G hs.Hcur z).card := by
      rcases hs.hD_meets_H z hzD with ⟨q, hqH, hzq⟩
      exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hzq, hqH⟩⟩
    have hdisj_O : Set.PairwiseDisjoint (((accClasses G c₀ iS).erase H) : Set (Fin r))
        (fun Y => N_in G (colorClass c₀ Y) z) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2
      exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    let NO := ((accClasses G c₀ iS).erase H).biUnion (fun Y => N_in G (colorClass c₀ Y) z)
    have hNO_sub : NO ⊆ otherAcc G c₀ iS H := fun q hq => by
      rcases Finset.mem_biUnion.mp hq with ⟨Y, hY, hqY⟩
      exact mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2.symm ▸ hY)
    have hdisj_OH : Disjoint NO (N_in G hs.Hcur z) :=
      Finset.disjoint_left.mpr (fun q h1 h2 => Finset.disjoint_left.mp hs.disj_otherAcc_Hcur (hNO_sub h1) (mem_N_in.mp h2).2)
    have hdisj_AD : Disjoint hs.Acur hs.Dcur := by rw [hs.Acur_eq_compl_Dcur]; exact Finset.sdiff_disjoint
    have hdisj_OHD : Disjoint (NO ∪ N_in G hs.Hcur z) (N_in G hs.Dcur z) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have hqA : q ∈ hs.Acur := by
        rcases Finset.mem_union.mp h1 with hO | hH
        · exact Finset.mem_union.mpr (Or.inl (hNO_sub hO))
        · exact Finset.mem_union.mpr (Or.inr (mem_N_in.mp hH).2)
      exact Finset.disjoint_left.mp hdisj_AD hqA (mem_N_in.mp h2).2
    have hsubN : (NO ∪ N_in G hs.Hcur z) ∪ N_in G hs.Dcur z ⊆ G.neighborFinset z := by
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | hD
      · rcases Finset.mem_union.mp h1 with hO | hH
        · rcases Finset.mem_biUnion.mp hO with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hqY).1
        · exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hH).1
      · exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hD).1
    have hc := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_OHD, Finset.card_union_of_disjoint hdisj_OH,
      Finset.card_biUnion hdisj_O, SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact ⟨hc, hge_other, hge_H⟩
  rcases hpart u huD with ⟨hu_le, hu_O, hu_H⟩
  rcases hpart w hwD with ⟨hw_le, hw_O, hw_H⟩
  have hsum_O_lb : ∀ z, (∀ Y ∈ (accClasses G c₀ iS).erase H, 1 ≤ (N_in G (colorClass c₀ Y) z).card) →
      accCount G c₀ iS - 1 ≤ ∑ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) z).card := by
    intro z hz
    have her : ((accClasses G c₀ iS).erase H).card = accCount G c₀ iS - 1 := by
      rw [Finset.card_erase_of_mem he.hH_acc]; rfl
    calc accCount G c₀ iS - 1 = ∑ _Y ∈ (accClasses G c₀ iS).erase H, 1 := by simp [her]
      _ ≤ _ := Finset.sum_le_sum hz
  have huO_lb := hsum_O_lb u hu_O
  have hwO_lb := hsum_O_lb w hw_O
  have hor := hore u w huw
  have hr := accCount_add_inaccCount G c₀ iS
  have ha := accCount_pos G c₀ iS
  have hexact : ∀ z,
      (∑ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) z).card) = accCount G c₀ iS - 1 →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, 1 ≤ (N_in G (colorClass c₀ Y) z).card) →
      ∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) z).card = 1 := by
    intro z hseq hge Y hY
    by_contra hne
    have hgt : 1 < (N_in G (colorClass c₀ Y) z).card := by have := hge Y hY; omega
    have hlt := Finset.sum_lt_sum hge ⟨Y, hY, hgt⟩
    have her : ((accClasses G c₀ iS).erase H).card = accCount G c₀ iS - 1 := by
      rw [Finset.card_erase_of_mem he.hH_acc]; rfl
    simp only [Finset.sum_const, smul_eq_mul, mul_one, her] at hlt; omega
  exact ⟨⟨by omega, hexact u (by omega) hu_O, by omega⟩,
    ⟨by omega, hexact w (by omega) hw_O, by omega⟩⟩

/-- Saturation on a `b`-hard component `C` of `G[hs.Dcur]`: every vertex `w ∈ compFinset G hs.Dcur C`
is regular (`G.degree w = r`), has internal degree `b` inside `Q`, has exact contact `1` in every
unchanged accessible class `Y ∈ acc₀.erase H`, and has exact contact `1` in `hs.Hcur`! -/
lemma HelperState.hardComp_props {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c₀ : V → Fin r} {iS X H : Fin r} {v : V} {he : HelperExitData G c₀ iS X H v}
    (hs : HelperState G c₀ iS X H v he) (hore : HasOreDegreeLe G (2 * r))
    (hb2 : 2 ≤ inaccCount G c₀ iS)
    (C : (G.induce (hs.Dcur : Set V)).ConnectedComponent)
    (hC : IsHardComp (inaccCount G c₀ iS) ((G.induce (hs.Dcur : Set V)).induce C.supp))
    {w : V} (hw : w ∈ compFinset G hs.Dcur C) :
    IsRegular G r w ∧
    degIn G hs.Dcur w = inaccCount G c₀ iS ∧
    degIn G (compFinset G hs.Dcur C) w = inaccCount G c₀ iS ∧
    (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) w).card = 1) ∧
    (N_in G hs.Hcur w).card = 1 := by
  let b := inaccCount G c₀ iS
  let Q := compFinset G hs.Dcur C
  have hdeg_all : ∀ z ∈ Q, degIn G hs.Dcur z = b ∧ degIn G Q z = b := by
    intro z hz
    have h1 := degIn_eq_degIn_compFinset C hz
    have h2 := degIn_compFinset_eq_degree C hz
    have h3 := hardComp_degree hC ⟨⟨z, Finset.mem_coe.mpr (mem_compFinset.mp hz).choose⟩, (mem_compFinset.mp hz).choose_spec⟩
    exact ⟨h1.trans (h2.trans h3), h2.trans h3⟩
  have hdw := hdeg_all w hw
  obtain ⟨u, huN⟩ := Finset.card_pos.mp (by unfold degIn at hdw; omega : 0 < (N_in G Q w).card)
  have hwu : G.Adj w u := (mem_N_in.mp huN).1
  have huQ : u ∈ Q := (mem_N_in.mp huN).2
  have hdu := hdeg_all u huQ
  have htight := (hs.ore_Dcur_tight hore (compFinset_subset C hw) (compFinset_subset C huQ) hwu (by omega)).1
  have hr := accCount_add_inaccCount G c₀ iS
  exact ⟨by unfold IsRegular; omega, hdw.1, hdw.2, htight.2.1, htight.2.2⟩

/-- Saturation on an exceptional biclique component `C` of `G[hs.Dcur]`: every vertex `w ∈ Q`
has exact contact `1` in every unchanged accessible class `Y ∈ acc₀.erase H`, exact contact `1` in
`hs.Hcur`, and `degIn G hs.Dcur w + a = G.degree w`! -/
lemma HelperState.exceptionalBiclique_props {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c₀ : V → Fin r} {iS X H : Fin r} {v : V} {he : HelperExitData G c₀ iS X H v}
    (hs : HelperState G c₀ iS X H v he) (hore : HasOreDegreeLe G (2 * r))
    (C : (G.induce (hs.Dcur : Set V)).ConnectedComponent)
    (hC : IsExceptionalBicliqueAt (inaccCount G c₀ iS) ((G.induce (hs.Dcur : Set V)).induce C.supp))
    {w : V} (hw : w ∈ compFinset G hs.Dcur C) :
    degIn G hs.Dcur w + accCount G c₀ iS = G.degree w ∧
    (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) w).card = 1) ∧
    (N_in G hs.Hcur w).card = 1 := by
  let b := inaccCount G c₀ iS
  rcases hC with ⟨m, _, hm1, hmb, ⟨φ⟩⟩
  let z_w : C.supp := ⟨⟨w, Finset.mem_coe.mpr (mem_compFinset.mp hw).choose⟩, (mem_compFinset.mp hw).choose_spec⟩
  have hdeg_z : ∀ z : C.supp, degIn G hs.Dcur z.1.1 =
      (completeBipartiteGraph (Fin m) (Fin (2 * b - m))).degree (φ z) := by
    intro z
    have hzQ : z.1.1 ∈ compFinset G hs.Dcur C := mem_compFinset.mpr ⟨Finset.mem_coe.mp z.1.2, z.2⟩
    have h1 := degIn_eq_degIn_compFinset C hzQ
    have h2 := degIn_compFinset_eq_degree C hzQ
    have h3 := (φ.degree_eq z).symm
    have hzeq : (⟨⟨z.1.1, Finset.mem_coe.mpr (mem_compFinset.mp hzQ).choose⟩, (mem_compFinset.mp hzQ).choose_spec⟩ : C.supp) = z :=
      Subtype.ext (Subtype.ext rfl)
    rw [hzeq] at h2
    exact h1.trans (h2.trans h3)
  have hex_nbr : ∃ z' : C.supp, G.Adj w z'.1.1 ∧ degIn G hs.Dcur w + degIn G hs.Dcur z'.1.1 = 2 * b := by
    cases hφ : φ z_w with
    | inl i =>
      let z' : C.supp := φ.symm (.inr ⟨0, by omega⟩)
      have hφz' : φ z' = .inr ⟨0, by omega⟩ := RelIso.apply_symm_apply _ _
      have hadj : ((G.induce (hs.Dcur : Set V)).induce C.supp).Adj z_w z' :=
        φ.map_adj_iff.mp (by rw [hφ, hφz']; simp)
      have h1 := hdeg_z z_w; dsimp only [z_w] at h1; rw [hφ, degree_completeBipartiteGraph_inl] at h1
      have h2 := hdeg_z z'; rw [hφz', degree_completeBipartiteGraph_inr] at h2
      dsimp only [b] at h1 h2 ⊢; exact ⟨z', hadj, by omega⟩
    | inr j =>
      let z' : C.supp := φ.symm (.inl ⟨0, by omega⟩)
      have hφz' : φ z' = .inl ⟨0, by omega⟩ := RelIso.apply_symm_apply _ _
      have hadj : ((G.induce (hs.Dcur : Set V)).induce C.supp).Adj z_w z' :=
        φ.map_adj_iff.mp (by rw [hφ, hφz']; simp)
      have h1 := hdeg_z z_w; dsimp only [z_w] at h1; rw [hφ, degree_completeBipartiteGraph_inr] at h1
      have h2 := hdeg_z z'; rw [hφz', degree_completeBipartiteGraph_inl] at h2
      dsimp only [b] at h1 h2 ⊢; exact ⟨z', hadj, by omega⟩
  rcases hex_nbr with ⟨z', hadj, hsum⟩
  exact (hs.ore_Dcur_tight hore (compFinset_subset C hw) (Finset.mem_coe.mp z'.1.2) hadj hsum).1

/-- If `G[hs.Dcur]` has NO `b`-hard component, then `hs.Dcur` (order `bs + 1`) balances into `b`
classes (Section 8.3 ordinary stop)! -/
theorem HelperState.balance_Dcur_of_no_hardComp {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r} {v : V} {he : HelperExitData G c₀ iS X H v}
    (hs : HelperState G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hnear : IsNearColoring G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS)
    (hno : ∀ C : (G.induce (hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (hs.Dcur : Set V)).induce C.supp)) :
    EquitablyColorableFin (G.induce (hs.Dcur : Set V)) (inaccCount G c₀ iS) := by
  let b := inaccCount G c₀ iS
  have hbr : b < r := by have := accCount_pos G c₀ iS; have := accCount_add_inaccCount G c₀ iS; omega
  have hcard : Fintype.card ↥(hs.Dcur : Set V) = b * s + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    rw [hs.card_Dcur]; exact (card_Aset_and_Bset hnear hmin.hfail).2
  have hndvd : ¬ b ∣ Fintype.card ↥(hs.Dcur : Set V) := by
    rw [hcard]; rintro ⟨k, hk⟩; have hmod := congrArg (· % b) hk; simp [Nat.mod_eq_of_lt (by omega : 1 < b)] at hmod
  have horeD := hs.ore_Dcur hmin.hadm.1
  exact balance_nondivisible hmin (G.induce (hs.Dcur : Set V)) hb2 hbr horeD
    (no_hard_obstruction_of_no_hardComp hb2 horeD hno) hndvd

/-- Deleting 1 vertex `u` from a `b`-hard component `Q` leaves a CONNECTED graph `Q \ {u}` where
every neighbor `p ∈ Q \ {u}` of `u` has degree `b - 1` (and for `b ≥ 3`, EVERY `p ∈ Q \ {u}` is
adjacent to `u`)! -/
lemma hardComp_delete_one_props {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : ℕ} (hb2 : 2 ≤ b) {Q : Finset V} (hQ : IsHardComp b (G.induce (Q : Set V)))
    {u : V} (huQ : u ∈ Q) :
    (G.induce (Q.erase u : Set V)).Connected ∧
    (∀ p ∈ Q.erase u, degIn G (Q.erase u) p = if G.Adj u p then b - 1 else b) ∧
    (3 ≤ b → ∀ p ∈ Q.erase u, G.Adj u p) := by
  have hdeg_Q : ∀ z ∈ Q, degIn G Q z = b := by
    intro z hz
    have h1 := hardComp_degree hQ ⟨z, Finset.mem_coe.mpr hz⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    rw [← h1]; unfold degIn
    refine Finset.card_bij (fun w hw => ⟨w, Finset.mem_coe.mpr (mem_N_in.mp hw).2⟩)
      (fun w hw => (SimpleGraph.mem_neighborFinset (G.induce (Q : Set V)) _ _).mpr (mem_N_in.mp hw).1)
      (fun _ _ _ _ h => Subtype.mk.inj h)
      (fun w hw => ⟨w.1, mem_N_in.mpr ⟨(SimpleGraph.mem_neighborFinset (G.induce (Q : Set V)) _ _).mp hw, Finset.mem_coe.mp w.2⟩,
        Subtype.ext rfl⟩)
  have hdeg_er : ∀ p ∈ Q.erase u, degIn G (Q.erase u) p = if G.Adj u p then b - 1 else b := by
    intro p hp
    have hpQ := (Finset.mem_erase.mp hp).2
    have hNeq : N_in G (Q.erase u) p = (N_in G Q p).erase u := by
      ext w; simp only [mem_N_in, Finset.mem_erase]; tauto
    unfold degIn; rw [hNeq]
    by_cases hadj : G.Adj u p
    · simp only [hadj, ↓reduceIte]
      have huN : u ∈ N_in G Q p := mem_N_in.mpr ⟨hadj.symm, huQ⟩
      have h1 := Finset.card_erase_add_one huN; have h2 := hdeg_Q p hpQ; unfold degIn at h2; omega
    · simp only [hadj, ↓reduceIte]
      have huN : u ∉ N_in G Q p := fun h => hadj (mem_N_in.mp h).1.symm
      rw [Finset.erase_eq_of_notMem huN]; exact hdeg_Q p hpQ
  let eEr : (G.induce (Q : Set V)).induce {z : ↥(Q : Set V) | z ≠ ⟨u, Finset.mem_coe.mpr huQ⟩} ≃g
      G.induce (Q.erase u : Set V) :=
    { toFun := fun z => ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), Finset.mem_coe.mp z.1.2⟩)⟩
      invFun := fun z => ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩,
        fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  rcases hQ with ⟨rfl, hodd⟩ | ⟨hb3, ⟨φ⟩⟩
  · exact ⟨connected_of_iso' eEr (oddCycleComp_delete_props hodd ⟨u, Finset.mem_coe.mpr huQ⟩).1,
      hdeg_er, fun h => by omega⟩
  · have hconn : (G.induce (Q.erase u : Set V)).Connected := by
      have hc := (hardComp_delete_connected_and_equitable (Or.inr ⟨hb3, ⟨φ⟩⟩) ⟨u, Finset.mem_coe.mpr huQ⟩).1
      exact connected_of_iso' eEr hc
    refine ⟨hconn, hdeg_er, fun _ p hp => ?_⟩
    have hpQ := (Finset.mem_erase.mp hp).2
    have hne : (⟨u, Finset.mem_coe.mpr huQ⟩ : ↥(Q : Set V)) ≠ ⟨p, Finset.mem_coe.mpr hpQ⟩ :=
      fun h => (Finset.mem_erase.mp hp).1 (congrArg Subtype.val h).symm
    exact φ.map_adj_iff.mp (φ.injective.ne hne)

/-- Section 8.4 helper: deleting TWO ADJACENT vertices `{p, u}` from a `b`-hard component `Q`
leaves a graph `Q \ {p, u}` admitting a proper `b`-coloring with ONE short class of size `t - 1`
and all other `b - 1` classes of size `t` (`K_{b-1}` for `b ≥ 3`, odd-order path `P_{2m-1}` for `b = 2`)! -/
lemma hardComp_delete_two_part_coloring {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : ℕ} (hb2 : 2 ≤ b) {Q : Finset V} (hQ : IsHardComp b (G.induce (Q : Set V)))
    {p u : V} (hpQ : p ∈ Q) (huQ : u ∈ Q) (hpu : G.Adj p u) :
    ∃ (t : ℕ) (cP : ↥(((Q.erase u).erase p : Finset V) : Set V) → Fin b) (i_short : Fin b),
      IsProper (G.induce (((Q.erase u).erase p : Finset V) : Set V)) cP ∧
      (colorClass cP i_short).card + 1 = t ∧
      (∀ j : Fin b, j ≠ i_short → (colorClass cP j).card = t) := by
  let S_part : Finset V := (Q.erase u).erase p
  have hpu_ne : p ≠ u := hpu.ne
  rcases hQ with ⟨rfl, hodd⟩ | ⟨hb3, ⟨φ⟩⟩
  · -- `b = 2`: `Q` is an odd cycle `C_{2m+1}`; deleting `p` leaves a connected bipartite graph `P_{2m}`
    -- where `u` has degree `1` (`oddCycleComp_delete_props`), so deleting `u` leaves a connected
    -- bipartite graph `S_part` of ODD order `2m - 1` with `maxDegree ≤ 2`!
    rcases hodd with ⟨hconnQ, hcard_odd, hcard3, hdeg2⟩
    have hprops_p := oddCycleComp_delete_props ⟨hconnQ, hcard_odd, hcard3, hdeg2⟩ ⟨p, Finset.mem_coe.mpr hpQ⟩
    let Qp := {z : ↥(Q : Set V) | z ≠ ⟨p, Finset.mem_coe.mpr hpQ⟩}
    let u' : Qp := ⟨⟨u, Finset.mem_coe.mpr huQ⟩, fun h => hpu_ne (congrArg Subtype.val h).symm⟩
    have hdu' : ((G.induce (Q : Set V)).induce Qp).degree u' = 1 := by
      have h1 := hprops_p.2.2.2 u'
      have hadj : (G.induce (Q : Set V)).Adj ⟨p, Finset.mem_coe.mpr hpQ⟩ u'.1 := hpu
      simp only [hadj, ↓reduceIte] at h1
      convert h1
    -- Deleting a degree-1 vertex `u'` from a connected graph `H_p` leaves a connected graph!
    have hconn_part : (G.induce (S_part : Set V)).Connected := by
      -- Since `|Q| ≥ 3`, `S_part` is nonempty!
      have hcard_Q : Q.card = Fintype.card ↥(Q : Set V) := (Fintype.card_coe Q).symm
      have hcard_S : S_part.card = Q.card - 2 := by
        dsimp only [S_part]
        have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hpu_ne, hpQ⟩ : p ∈ Q.erase u)
        have h2 := Finset.card_erase_add_one huQ; omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < S_part.card)
      have : Nonempty ↥(S_part : Set V) := ⟨⟨w₀, Finset.mem_coe.mpr hw₀⟩⟩
      refine ⟨fun x y => ?_⟩
      let x' : Qp := ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).2).2⟩,
        fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).1 (congrArg Subtype.val h)⟩
      let y' : Qp := ⟨⟨y.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).2).2⟩,
        fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).1 (congrArg Subtype.val h)⟩
      obtain ⟨w_path, hw_path⟩ := (hprops_p.1 x' y').exists_isPath
      -- Since `u'` has degree `1` in `H_p` and `u' ≠ x', u' ≠ y'`, `u'` CANNOT lie on any simple path between `x'` and `y'`!
      have hu'_not_mem : u' ∉ w_path.support := by
        intro hmem
        have hux : x' ≠ u' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).2).1 (congrArg (fun t : Qp => t.1.1) h)
        have huy : y' ≠ u' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).2).1 (congrArg (fun t : Qp => t.1.1) h)
        have hsplit : ∀ {a c : Qp} (q1 : ((G.induce (Q : Set V)).induce Qp).Walk a u')
            (q2 : ((G.induce (Q : Set V)).induce Qp).Walk u' c),
            (q1.append q2).IsPath → a ≠ u' → c ≠ u' → False := by
          intro a c q1 q2 hpath ha hc
          cases q2 with
          | nil => exact hc rfl
          | @cons _ b_nbr _ hadj_ub q2' =>
            cases hrev : q1.reverse with
            | nil =>
              have hq1_nil := congrArg Walk.reverse hrev
              simp only [Walk.reverse_reverse, Walk.reverse_nil] at hq1_nil
              exact ha (by cases hq1_nil; rfl)
            | @cons _ a_nbr _ hadj_ua q1r' =>
              have hab_ne : a_nbr ≠ b_nbr := by
                intro hab; subst hab
                have hnodup := hpath.support_nodup
                rw [Walk.support_append] at hnodup
                have ha_in_q1 : a_nbr ∈ q1.support := by
                  rw [← Walk.reverse_reverse q1, Walk.support_reverse, hrev, List.mem_reverse]
                  exact List.mem_cons_of_mem _ (Walk.start_mem_support q1r')
                have ha_in_q2t : a_nbr ∈ (Walk.cons hadj_ub q2').support.tail := by
                  change a_nbr ∈ q2'.support
                  exact Walk.start_mem_support q2'
                exact (List.nodup_append.mp hnodup).2.2 a_nbr ha_in_q1 a_nbr ha_in_q2t rfl
              have ha_mem : a_nbr ∈ ((G.induce (Q : Set V)).induce Qp).neighborFinset u' :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_ua
              have hb_mem : b_nbr ∈ ((G.induce (Q : Set V)).induce Qp).neighborFinset u' :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_ub
              have h2 : 2 ≤ (((G.induce (Q : Set V)).induce Qp).neighborFinset u').card := by
                have hsub : ({a_nbr, b_nbr} : Finset Qp) ⊆ ((G.induce (Q : Set V)).induce Qp).neighborFinset u' :=
                  Finset.insert_subset_iff.mpr ⟨ha_mem, Finset.singleton_subset_iff.mpr hb_mem⟩
                have hc2 := Finset.card_le_card hsub
                rw [Finset.card_pair hab_ne] at hc2; exact hc2
              rw [SimpleGraph.card_neighborFinset_eq_degree] at h2; omega
        exact hsplit (w_path.takeUntil u' hmem) (w_path.dropUntil u' hmem)
          (by rwa [Walk.take_spec w_path hmem]) hux huy
      -- Lift `w_path` into `S_part`!
      have hlift : ∀ {a b : Qp} (q : ((G.induce (Q : Set V)).induce Qp).Walk a b),
          u' ∉ q.support → ∀ (ha : a.1.1 ∈ S_part) (hb : b.1.1 ∈ S_part),
            (G.induce (S_part : Set V)).Reachable ⟨a.1.1, Finset.mem_coe.mpr ha⟩ ⟨b.1.1, Finset.mem_coe.mpr hb⟩ := by
        intro a b q; induction q with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ h12 q' ih =>
          intro hnot ha1 ha3
          have ha2_ne_u : a₂.1.1 ≠ u := fun h => hnot (by
            have : a₂ = u' := Subtype.ext (Subtype.ext h)
            subst this; exact List.mem_cons_of_mem _ (Walk.start_mem_support q'))
          have ha2_S : a₂.1.1 ∈ S_part :=
            Finset.mem_erase.mpr ⟨fun h => a₂.2 (Subtype.ext h),
              Finset.mem_erase.mpr ⟨ha2_ne_u, Finset.mem_coe.mp a₂.1.2⟩⟩
          exact (show (G.induce (S_part : Set V)).Adj ⟨a₁.1.1, Finset.mem_coe.mpr ha1⟩ ⟨a₂.1.1, Finset.mem_coe.mpr ha2_S⟩ from h12).reachable.trans
            (ih (fun hm => hnot (List.mem_cons_of_mem a₁ hm)) ha2_S ha3)
      exact hlift w_path hu'_not_mem (Finset.mem_coe.mp x.2) (Finset.mem_coe.mp y.2)
    have hbip_part : (G.induce (S_part : Set V)).Colorable 2 := by
      let emb : G.induce (S_part : Set V) →g ((G.induce (Q : Set V)).induce Qp) :=
        { toFun := fun z => ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2).2⟩,
            fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).1 (congrArg Subtype.val h)⟩
          map_rel' := id }
      exact hprops_p.2.1.of_hom emb
    have hdeg_part : ∀ z : ↥(S_part : Set V), (G.induce (S_part : Set V)).degree z ≤ 2 := by
      intro z
      have hzQ : z.1 ∈ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2).2
      have hle : (G.induce (S_part : Set V)).degree z ≤ (G.induce (Q : Set V)).degree ⟨z.1, Finset.mem_coe.mpr hzQ⟩ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn
          (fun w => ⟨w.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_coe.mp w.2)).2).2⟩)
          (fun w hw => Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset (G.induce (Q : Set V)) _ _).mpr
            ((SimpleGraph.mem_neighborFinset (G.induce (S_part : Set V)) _ _).mp (Finset.mem_coe.mp hw))))
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      rw [hdeg2] at hle; exact hle
    rcases equitable_two_of_connected_bipartite_maxDeg_le_two (G.induce (S_part : Set V)) hconn_part hbip_part hdeg_part with ⟨cP, hcP_prop, hcP_eq⟩
    have hcard_S_odd : Odd (Fintype.card ↥(S_part : Set V)) := by
      rcases hcard_odd with ⟨m, hm⟩
      have hcard_Q : Q.card = 2 * m + 1 := by rw [← Fintype.card_coe]; exact hm
      have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hpu_ne, hpQ⟩ : p ∈ Q.erase u)
      have h2 := Finset.card_erase_add_one huQ
      have hm1 : 1 ≤ m := by omega
      refine ⟨m - 1, ?_⟩
      simp only [Finset.coe_sort_coe, Fintype.card_coe]; dsimp only [S_part]; omega
    rcases hcard_S_odd with ⟨m, hm⟩
    have hsum : (colorClass cP 0).card + (colorClass cP 1).card = 2 * m + 1 := by
      have hs := Finset.card_eq_sum_card_fiberwise (f := cP) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [Finset.card_univ, hm, h2, Finset.sum_pair (by decide)] at hs
      exact hs.symm
    have h01 : (colorClass cP 0).card ≤ (colorClass cP 1).card + 1 := hcP_eq 0 1
    have h10 : (colorClass cP 1).card ≤ (colorClass cP 0).card + 1 := hcP_eq 1 0
    by_cases h0s : (colorClass cP 0).card = m
    · refine ⟨m + 1, cP, 0, hcP_prop, by omega, fun j hj => ?_⟩
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1; omega
    · refine ⟨m + 1, cP, 1, hcP_prop, by omega, fun j hj => ?_⟩
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0; omega
  · -- `b ≥ 3`: `Q ≃g K_{b+1}`, so `S_part` has size `b - 1`! Give each vertex a distinct color in `Fin b`!
    have hcard_Q : Q.card = b + 1 := by
      have hc := Fintype.card_congr φ.toEquiv
      simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at hc; exact hc
    have hcard_S : Fintype.card ↥(S_part : Set V) = b - 1 := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]; dsimp only [S_part]
      have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hpu_ne, hpQ⟩ : p ∈ Q.erase u)
      have h2 := Finset.card_erase_add_one huQ; omega
    let eS : ↥(S_part : Set V) ≃ Fin (b - 1) := Fintype.equivFinOfCardEq hcard_S
    let cP : ↥(S_part : Set V) → Fin b := fun z => ⟨(eS z).1, by omega⟩
    let i_short : Fin b := ⟨b - 1, by omega⟩
    refine ⟨1, cP, i_short, ?_, ?_, ?_⟩
    · intro x y hxy hEq
      exact hxy.ne (eS.injective (Fin.ext (by simpa [cP] using congrArg Fin.val hEq)))
    · have hemp : colorClass cP i_short = ∅ := by
        ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; have h1 := congrArg Fin.val h; dsimp only [cP, i_short] at h1; omega
      rw [hemp, Finset.card_empty]
    · intro j hj
      have hjlt : j.1 < b - 1 := by
        have hne : j.1 ≠ b - 1 := fun h => hj (Fin.ext h)
        omega
      let z₀ : ↥(S_part : Set V) := eS.symm ⟨j.1, hjlt⟩
      have heq : colorClass cP j = {z₀} := by
        ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; apply eS.injective; rw [Equiv.apply_symm_apply]
          exact Fin.ext (by simpa [cP] using congrArg Fin.val h)
        · rintro rfl; exact Fin.ext (by simp [cP, z₀])
      rw [heq, Finset.card_singleton]

end HardCompHelpers

/-! ## Part 2: Exchange Runs and Lemma 8.1 (`fresh`) -/

section ExchangeRunSection
open Classical

/-- One completed hard exchange step `(u_i, p_i)` with its hard component `Q_i` of `D_i`,
chosen continuation `u_{i+1} ∈ N_{Q_i}(p_i)` missing the root `v`, and next recipient `p_{i+1}`. -/
structure RunPiece (V : Type*) where
  u_dep : V
  p_ins : V
  Q : Finset V
  u_next : V
  p_next : V

/-- An active exchange run after `k + 1` exchanges `(u_0, p_0), ..., (u_k, p_k)` (`u_0 = v`):
`prev` records the `k` completed hard steps `(u_0, p_0, Q_0, u_1, p_1), ..., (u_{k-1}, p_{k-1}, Q_{k-1}, u_k, p_k)`,
`hs_pre` is the state just before the last exchange `(u_last, p_last)`, and `hs` is the state right after! -/
structure ActiveRun {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c₀ : V → Fin r) (iS X H : Fin r) (v : V)
    (he : HelperExitData G c₀ iS X H v) where
  hs : HelperState G c₀ iS X H v he
  hs_pre : HelperState G c₀ iS X H v he
  prev : List (RunPiece V)
  u_last : V
  p_last : V
  hu_last_In : u_last ∈ hs.InH
  hp_last_Out : p_last ∈ hs.OutH
  hlast_adj : G.Adj u_last p_last
  /-- Exact transition from `hs_pre` to `hs` via `(u_last, p_last)`. -/
  hpre_step : u_last ∈ Bset G c₀ iS ∧ u_last ∉ hs_pre.InH ∧
    p_last ∈ colorClass c₀ H ∧ p_last ∉ hs_pre.OutH ∧
    N_in G hs_pre.Hcur u_last = {p_last} ∧
    EquitablyColorableFin (G.induce (hs_pre.Dcur.erase u_last : Set V)) (inaccCount G c₀ iS) ∧
    hs.InH = insert u_last hs_pre.InH ∧ hs.OutH = insert p_last hs_pre.OutH
  /-- `hs.Dcur \ {p_last}` balances into `b` equal classes (because `u_last` was deletable before this step!). -/
  hdel_p_last : EquitablyColorableFin (G.induce (hs.Dcur.erase p_last : Set V)) (inaccCount G c₀ iS)
  /-- Exact sets `InH` and `OutH` accounted for by the ordered exchanges! -/
  hIn_eq : ∀ z, z ∈ hs.InH ↔ z = u_last ∨ ∃ rp ∈ prev, z = rp.u_dep
  hOut_eq : ∀ z, z ∈ hs.OutH ↔ z = p_last ∨ ∃ rp ∈ prev, z = rp.p_ins
  /-- Every departed payer has all its original `H₀`-neighbors inside `hs.OutH`. -/
  hIn_H0_sub : ∀ u ∈ hs.InH, N_in G (colorClass c₀ H) u ⊆ hs.OutH
  /-- The last recipient `p_last` misses every earlier departure `u ∈ hs.InH.erase u_last`. -/
  hp_last_miss_prev : ∀ u ∈ hs.InH.erase u_last, ¬ G.Adj p_last u
  /-- Root `v` is the very first departure (`u_0 = v`), and every later departure is regular & solo in `acc₀.erase H`. -/
  hv_mem_In : v ∈ hs.InH
  hdep_chain : (prev = [] → u_last = v) ∧
    (∀ rp ∈ prev, rp.u_next ∈ hs.InH) ∧
    (∀ z ∈ hs.InH, z ≠ v → ∃ rp ∈ prev, rp.u_next = z)
  /-- Exact chronological chain linkage of `prev` with `v` and `(u_last, p_last)`. -/
  hchain : (∀ h : prev ≠ [], (prev.head h).u_dep = v ∧ (prev.getLast h).u_next = u_last ∧ (prev.getLast h).p_next = p_last) ∧
    prev.IsChain (fun r₁ r₂ => r₁.u_next = r₂.u_dep ∧ r₁.p_next = r₂.p_ins)
  /-- Exact original `H₀` and `B₀` neighborhood identities for history recovery (Lemma 10.1 `cap`). -/
  hprev_nbrs : ∀ rp ∈ prev,
    rp.p_ins ≠ rp.p_next ∧
    rp.u_dep ∉ rp.Q.erase rp.p_ins ∧
    N_in G (colorClass c₀ H) rp.u_next = {rp.p_ins, rp.p_next} ∧
    N_in G (Bset G c₀ iS) rp.p_ins = insert rp.u_dep (N_in G (rp.Q.erase rp.p_ins) rp.p_ins)
  /-- Properties of every completed earlier hard step `rp ∈ prev`: -/
  hprev_props : ∀ rp ∈ prev,
    IsHardComp (inaccCount G c₀ iS) (G.induce (rp.Q : Set V)) ∧
    rp.p_ins ∈ rp.Q ∧ rp.u_next ∈ rp.Q ∧ G.Adj rp.p_ins rp.u_next ∧ ¬ G.Adj rp.u_next v ∧
    rp.p_ins ≠ p_last ∧
    IsCompIn G ((Bset G c₀ iS).erase v) (rp.Q.erase rp.p_ins) ∧
    rp.Q.erase rp.u_next ⊆ hs.Dcur.erase p_last ∧
    (G.induce (rp.Q.erase rp.u_next : Set V)).Connected ∧
    degIn G (rp.Q.erase rp.u_next) rp.p_ins + 1 = inaccCount G c₀ iS ∧
    -- Every vertex in `rp.Q` is regular, solo in every `Y ∈ acc₀.erase H`, and the remnant `rp.Q.erase rp.u_next`
    -- has no neighbors in `hs.Dcur \ {p_last}` outside itself!
    (∀ z ∈ rp.Q, IsRegular G r z ∧
      (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) z).card = 1)) ∧
    (∀ z ∈ rp.Q.erase rp.u_next, ∀ w ∈ hs.Dcur.erase p_last, G.Adj z w → w ∈ rp.Q.erase rp.u_next)
  /-- Pairwise disjointness of the completed hard components `rp.Q`! -/
  hprev_nodup : prev.Pairwise (fun r₁ r₂ => Disjoint r₁.Q r₂.Q)
  /-- Every nonroot departure `u_dep` (`rp.u_next`) missed every surviving payer outside its own hard component! -/
  hIn_prev_sep : ∀ rp ∈ prev, ∀ w ∈ Bset G c₀ iS \ hs.InH, G.Adj rp.u_next w → w ∈ rp.Q.erase rp.u_next
  /-- At step 0, `p_0` was adjacent to `v`; if `prev` is nonempty then `p_0` was regular (`G.degree v ≤ r`, hence `t ≤ b - 1`)! -/
  hp0_reg : ∀ h : prev ≠ [], IsRegular G r (prev.head h).p_ins ∧ G.Adj v (prev.head h).p_ins

namespace ActiveRun

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r} {v : V}
variable {he : HelperExitData G c₀ iS X H v}

/-- **Step 0 (`ActiveRun.init`)**: initialize a run at clean coloring `c₀` from root `v ∈ B₀`
with unique helper neighbor `p₀` (`N_in G H₀ v = {p₀}`) and `2 ≤ (N_in G X₀ v).card`! -/
noncomputable def init (hmin : IsMinCounterexample r s G)
    (hmax : HasMaxAccess G r s c₀ iS iL) (hb2 : 2 ≤ inaccCount G c₀ iS)
    (hclean : IsClean G c₀ iS) (he : HelperExitData G c₀ iS X H v)
    (hvB : v ∈ Bset G c₀ iS) (hX2 : 2 ≤ (N_in G (colorClass c₀ X) v).card)
    {p₀ : V} (hv_soloH : N_in G (colorClass c₀ H) v = {p₀}) :
    ActiveRun G c₀ iS X H v he := by
  have hnear := hmax.1
  have hXacc : X ∈ accClasses G c₀ iS := by
    cases he with
    | terminal d => exact d.hX_term.1
    | onlyExit d => exact (Finset.mem_erase.mp (d.h𝒰_sub d.hX_mem)).2
  let hs₀ := HelperState.ofBase hnear.2.1 he
  have hHcur0 : hs₀.Hcur = colorClass c₀ H := by simp [HelperState.Hcur, hs₀, HelperState.ofBase]
  have hDcur0 : hs₀.Dcur = Bset G c₀ iS := by simp [HelperState.Dcur, hs₀, HelperState.ofBase]
  have hp₀_memN : p₀ ∈ N_in G (colorClass c₀ H) v := by rw [hv_soloH]; exact Finset.mem_singleton_self p₀
  have hp₀H0 : p₀ ∈ colorClass c₀ H := (mem_N_in.mp hp₀_memN).2
  have hvp₀ : G.Adj v p₀ := (mem_N_in.mp hp₀_memN).1
  have hv_deg : accCount G c₀ iS + 1 ≤ G.degree v := by
    have hdisj : Set.PairwiseDisjoint (accClasses G c₀ iS : Set (Fin r)) (fun Y => N_in G (colorClass c₀ Y) v) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    have hsub : (accClasses G c₀ iS).biUnion (fun Y => N_in G (colorClass c₀ Y) v) ⊆ G.neighborFinset v := by
      intro q hq; rcases Finset.mem_biUnion.mp hq with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset v q).mpr (mem_N_in.mp hqY).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, SimpleGraph.card_neighborFinset_eq_degree, ← Finset.add_sum_erase _ _ hXacc] at hc
    have hrest : accCount G c₀ iS - 1 ≤ ∑ Y ∈ (accClasses G c₀ iS).erase X, (N_in G (colorClass c₀ Y) v).card := by
      have her : ((accClasses G c₀ iS).erase X).card = accCount G c₀ iS - 1 := by
        rw [Finset.card_erase_of_mem hXacc]; rfl
      calc accCount G c₀ iS - 1 = ∑ _Y ∈ (accClasses G c₀ iS).erase X, 1 := by simp [her]
        _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
            rcases Bset_meets_acc hvB (Finset.mem_erase.mp hY).2 with ⟨q, hqY, hvq⟩
            exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hvq, hqY⟩⟩)
    have ha := accCount_pos G c₀ iS; omega
  have hv_del0 : EquitablyColorableFin (G.induce (hs₀.Dcur.erase v : Set V)) (inaccCount G c₀ iS) := by
    let b := inaccCount G c₀ iS
    have hbr : b < r := by have := accCount_pos G c₀ iS; have := accCount_add_inaccCount G c₀ iS; omega
    have hcardB : Fintype.card ↥(Bset G c₀ iS : Set V) = b * s + 1 := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact (card_Aset_and_Bset hnear hmin.hfail).2
    have horeB : HasOreDegreeLe (G.induce (Bset G c₀ iS : Set V)) (2 * b) := by
      have h1 := hs₀.ore_Dcur hmin.hadm.1
      let eB : G.induce (hs₀.Dcur : Set V) ≃g G.induce (Bset G c₀ iS : Set V) :=
        { toFun := fun z => ⟨z.1, hDcur0 ▸ z.2⟩
          invFun := fun z => ⟨z.1, hDcur0.symm ▸ z.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      intro z₁ z₂ h12
      have h3 := h1 (eB.symm z₁) (eB.symm z₂) (eB.symm.map_adj_iff.mpr h12)
      rw [eB.symm.degree_eq z₁, eB.symm.degree_eq z₂] at h3; exact h3
    have hcolB : (G.induce (Bset G c₀ iS : Set V)).Colorable b := by
      let eB : inaccClasses G c₀ iS ≃ Fin b := Fintype.equivFinOfCardEq (Fintype.card_coe _)
      refine ⟨Coloring.mk (fun z : ↥(Bset G c₀ iS : Set V) => eB ⟨c₀ z.1, (Finset.mem_filter.mp z.2).2⟩) ?_⟩
      intro z₁ z₂ h12 hEq; exact hnear.2.1 z₁.1 z₂.1 h12 (congrArg Subtype.val (eB.injective hEq))
    have hbal := balance_delete_from_clean hmin (G.induce (Bset G c₀ iS : Set V)) hb2 hbr hcardB horeB hcolB hclean ⟨v, hvB⟩
    let eDel : G.induce (hs₀.Dcur.erase v : Set V) ≃g
        ((G.induce (Bset G c₀ iS : Set V)).induce {u : ↥(Bset G c₀ iS : Set V) | u ≠ ⟨v, hvB⟩}) :=
      { toFun := fun z => ⟨⟨z.1, hDcur0 ▸ (Finset.mem_erase.mp z.2).2⟩, fun h => (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h)⟩
        invFun := fun z => ⟨z.1.1, Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), hDcur0.symm ▸ z.1.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact equitablyColorableFin_of_iso_cast' eDel hbal
  let hs₁ := hs₀.step hmax hmin.hfail hmin.hadm.1 hvB (Finset.notMem_empty v) hp₀H0 (Finset.notMem_empty p₀)
    (by rw [hHcur0]; exact hv_soloH) hv_deg hv_del0 (Or.inl rfl)
  have hD₁_er : hs₁.Dcur.erase p₀ = hs₀.Dcur.erase v := by
    have hdisj := HelperState.disj_H0_B0 (G := G) (c₀ := c₀) (iS := iS) he.hH_acc
    have hp₀_notB : p₀ ∉ Bset G c₀ iS := Finset.disjoint_left.mp hdisj hp₀H0
    ext z; simp only [HelperState.Dcur, hs₁, HelperState.step, hs₀, HelperState.ofBase,
      Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty, or_false]
    by_cases hzp : z = p₀
    · subst z; simp [hp₀_notB]
    · by_cases hzv : z = v
      · subst z; simp [hzp]
      · simp [hzp, hzv]
  refine
    { hs := hs₁
      hs_pre := hs₀
      prev := []
      u_last := v
      p_last := p₀
      hu_last_In := Finset.mem_insert_self v _
      hp_last_Out := Finset.mem_insert_self p₀ _
      hlast_adj := hvp₀
      hpre_step := ⟨hvB, Finset.notMem_empty v, hp₀H0, Finset.notMem_empty p₀,
        by rw [hHcur0]; exact hv_soloH, hv_del0, rfl, rfl⟩
      hdel_p_last := by
        let eEq : G.induce (hs₁.Dcur.erase p₀ : Set V) ≃g G.induce (hs₀.Dcur.erase v : Set V) :=
          { toFun := fun z => ⟨z.1, hD₁_er ▸ z.2⟩
            invFun := fun z => ⟨z.1, hD₁_er.symm ▸ z.2⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl
            map_rel_iff' := Iff.rfl }
        exact equitablyColorableFin_of_iso eEq hv_del0
      hIn_eq := fun z => by simp [hs₁, HelperState.step, hs₀, HelperState.ofBase]
      hOut_eq := fun z => by simp [hs₁, HelperState.step, hs₀, HelperState.ofBase]
      hIn_H0_sub := fun u hu => by
        simp only [hs₁, HelperState.step, hs₀, HelperState.ofBase, Finset.mem_insert, Finset.notMem_empty, or_false] at hu ⊢
        subst hu; rw [hv_soloH]; exact Finset.Subset.rfl
      hp_last_miss_prev := fun u hu => by
        simp [hs₁, HelperState.step, hs₀, HelperState.ofBase] at hu
      hv_mem_In := Finset.mem_insert_self v _
      hdep_chain := ⟨fun _ => rfl, fun _ h => False.elim (by simp at h), fun z hz hne => by
        simp only [hs₁, HelperState.step, hs₀, HelperState.ofBase, Finset.mem_insert, Finset.notMem_empty, or_false] at hz
        exact False.elim (hne hz)⟩
      hchain := ⟨fun h => False.elim (h rfl), List.isChain_nil⟩
      hprev_nbrs := fun _ h => False.elim (by simp at h)
      hprev_props := fun _ h => False.elim (by simp at h)
      hprev_nodup := List.Pairwise.nil
      hIn_prev_sep := fun _ h => False.elim (by simp at h)
      hp0_reg := fun h => False.elim (h rfl) }

/-- **Lemma 8.1 (`fresh`), Part A**: at any hard component `C` of `G[ar.hs.Dcur]`,
1. `ar.p_last ∈ Q` (`Q := compFinset G ar.hs.Dcur C`) and EVERY `w ∈ Q` is deletable in `ar.hs.Dcur`,
2. `Q` is DISJOINT from EVERY earlier remnant `rp.Q.erase rp.u_next` (and from EVERY earlier `rp.Q`!),
3. `Q.erase ar.p_last` consists entirely of original payers in `B₀.erase v` and is a connected component
   of `G[B₀.erase v]`! -/
theorem fresh_hardComp (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hnear : IsNearColoring G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS)
    (C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent)
    (hC : IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp)) :
    let Q := compFinset G ar.hs.Dcur C
    ar.p_last ∈ Q ∧
    (∀ u ∈ Q, EquitablyColorableFin (G.induce (ar.hs.Dcur.erase u : Set V)) (inaccCount G c₀ iS)) ∧
    (∀ rp ∈ ar.prev, Disjoint Q rp.Q) ∧
    IsCompIn G ((Bset G c₀ iS).erase v) (Q.erase ar.p_last) := by
  let b := inaccCount G c₀ iS
  let Q := compFinset G ar.hs.Dcur C
  have hcardD : Fintype.card ↥(ar.hs.Dcur : Set V) = b * s + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    rw [ar.hs.card_Dcur]; exact (card_Aset_and_Bset hnear hmin.hfail).2
  have hp_D : ar.p_last ∈ ar.hs.Dcur := Finset.mem_union.mpr (Or.inr ar.hp_last_Out)
  -- Translate `ar.hdel_p_last` to `H.induce {u | u ≠ ⟨p_last, hp_D⟩}` and apply `hardComp_contains_and_deletable`!
  let eDel_p : ((G.induce (ar.hs.Dcur : Set V)).induce {z : ↥(ar.hs.Dcur : Set V) | z ≠ ⟨ar.p_last, Finset.mem_coe.mpr hp_D⟩}) ≃g
      G.induce (ar.hs.Dcur.erase ar.p_last : Set V) :=
    { toFun := fun z => ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), Finset.mem_coe.mp z.1.2⟩)⟩
      invFun := fun z => ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩,
        fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have hdel_p' : EquitablyColorableFin
      ((G.induce (ar.hs.Dcur : Set V)).induce {z : ↥(ar.hs.Dcur : Set V) | z ≠ ⟨ar.p_last, Finset.mem_coe.mpr hp_D⟩}) b :=
    equitablyColorableFin_of_iso eDel_p ar.hdel_p_last
  have hcd := hardComp_contains_and_deletable hb2 C hC ⟨ar.p_last, Finset.mem_coe.mpr hp_D⟩
    (by convert hdel_p') hcardD
  have hp_Q : ar.p_last ∈ Q := mem_compFinset.mpr ⟨hp_D, hcd.1⟩
  have hdel_all : ∀ u ∈ Q, EquitablyColorableFin (G.induce (ar.hs.Dcur.erase u : Set V)) b := by
    intro u huQ
    rcases mem_compFinset.mp huQ with ⟨huD, huC⟩
    let eDel_u : G.induce (ar.hs.Dcur.erase u : Set V) ≃g
        ((G.induce (ar.hs.Dcur : Set V)).induce {z : ↥(ar.hs.Dcur : Set V) | z ≠ ⟨u, Finset.mem_coe.mpr huD⟩}) :=
      { toFun := fun z => ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩,
          fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).1 (congrArg Subtype.val h)⟩
        invFun := fun z => ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), Finset.mem_coe.mp z.1.2⟩)⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact equitablyColorableFin_of_iso_cast' eDel_u (hcd.2 ⟨u, Finset.mem_coe.mpr huD⟩ huC)
  -- Separation from all earlier pieces `rp ∈ ar.prev`!
  have hdisj_prev : ∀ rp ∈ ar.prev, Disjoint Q rp.Q := by
    intro rp hrp
    rcases ar.hprev_props rp hrp with ⟨_, hp_rp, hu_rp, _, _, hp_ne_last, _, hR_sub, hR_conn, hdeg_rp, hsat_rp, hsep_rp⟩
    rw [Finset.disjoint_left]
    intro w hwQ hw_rp
    -- First `w` cannot be `rp.u_next` (since `rp.u_next ∈ hs.InH` is NOT in `hs.Dcur`!).
    have hwD : w ∈ ar.hs.Dcur := compFinset_subset C hwQ
    have hw_ne_unext : w ≠ rp.u_next := by
      intro hEq; subst hEq
      have h1 : rp.u_next ∈ ar.hs.InH := ar.hdep_chain.2.1 rp hrp
      have h2 : rp.u_next ∉ ar.hs.Dcur := by
        have h3 : rp.u_next ∈ ar.hs.Acur := Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr h1)))
        rw [ar.hs.Acur_eq_compl_Dcur] at h3; exact (Finset.mem_sdiff.mp h3).2
      exact h2 hwD
    have hwR : w ∈ rp.Q.erase rp.u_next := Finset.mem_erase.mpr ⟨hw_ne_unext, hw_rp⟩
    have hp_in_R : rp.p_ins ∈ rp.Q.erase rp.u_next :=
      Finset.mem_erase.mpr ⟨(ar.hprev_props rp hrp).2.2.2.1.ne, hp_rp⟩
    -- Since `R = rp.Q.erase rp.u_next` is CONNECTED and `R ⊆ hs.Dcur`, `w ∈ Q ∩ R` puts `rp.p_ins ∈ Q`!
    have hp_in_Q : rp.p_ins ∈ Q := by
      rcases hR_conn ⟨w, Finset.mem_coe.mpr hwR⟩ ⟨rp.p_ins, Finset.mem_coe.mpr hp_in_R⟩ with ⟨q⟩
      have hwalk : ∀ {a b' : ↥(rp.Q.erase rp.u_next : Set V)},
          (G.induce (rp.Q.erase rp.u_next : Set V)).Walk a b' → a.1 ∈ Q → b'.1 ∈ Q := by
        intro a b' p'; induction p' with
        | nil => exact id
        | @cons a₁ a₂ _ h12 _ ih =>
          intro ha1
          exact ih (compFinset_closed C ha1 (Finset.mem_erase.mp (hR_sub (Finset.mem_coe.mp a₂.2))).2 h12)
      exact hwalk q hwQ
    -- By saturation on `Q`, `degIn G ar.hs.Dcur rp.p_ins = b`!
    have hdeg_b := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_in_Q).2.1
    -- Yet `rp.p_ins ∈ H₀` is nonadjacent to `ar.p_last ∈ H₀` (`H₀` independent!), and all its other
    -- neighbors in `ar.hs.Dcur \ {ar.p_last}` lie in `rp.Q.erase rp.u_next`, so `degIn G ar.hs.Dcur rp.p_ins ≤ b - 1`!
    have hp_nadj_last : ¬ G.Adj rp.p_ins ar.p_last := by
      have h1 : rp.p_ins ∈ colorClass c₀ H := ar.hs.hOut_sub ((ar.hOut_eq rp.p_ins).mpr (Or.inr ⟨rp, hrp, rfl⟩))
      have h2 : ar.p_last ∈ colorClass c₀ H := ar.hs.hOut_sub ar.hp_last_Out
      exact fun hadj => hnear.2.1 rp.p_ins ar.p_last hadj ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have hsubN : N_in G ar.hs.Dcur rp.p_ins ⊆ N_in G (rp.Q.erase rp.u_next) rp.p_ins := by
      intro z hz
      have h1 := mem_N_in.mp hz
      have hzne : z ≠ ar.p_last := fun h => hp_nadj_last (h ▸ h1.1)
      exact mem_N_in.mpr ⟨h1.1, hsep_rp rp.p_ins hp_in_R z (Finset.mem_erase.mpr ⟨hzne, h1.2⟩) h1.1⟩
    have hle := Finset.card_le_card hsubN
    change degIn G ar.hs.Dcur rp.p_ins ≤ degIn G (rp.Q.erase rp.u_next) rp.p_ins at hle
    omega
  -- Now prove `Q.erase ar.p_last` is a connected component of `G[B₀.erase v]`!
  have hQ_hard : IsHardComp b (G.induce (Q : Set V)) := by
    have e := compFinsetIso G ar.hs.Dcur C
    rcases hC with ⟨hb_eq, hodd⟩ | ⟨hb3, ⟨φ⟩⟩
    · exact Or.inl ⟨hb_eq, isOddCycleComp_of_iso e.symm hodd⟩
    · exact Or.inr ⟨hb3, ⟨e.trans φ⟩⟩
  have hQer_sub : Q.erase ar.p_last ⊆ (Bset G c₀ iS).erase v := by
    intro w hw
    have hwQ := (Finset.mem_erase.mp hw).2
    have hw_ne_p : w ≠ ar.p_last := (Finset.mem_erase.mp hw).1
    have hwD := compFinset_subset C hwQ
    rcases Finset.mem_union.mp hwD with hB | hOut
    · have hwB := (Finset.mem_sdiff.mp hB).1
      have hw_notIn := (Finset.mem_sdiff.mp hB).2
      exact Finset.mem_erase.mpr ⟨fun h => hw_notIn (h ▸ ar.hv_mem_In), hwB⟩
    · exfalso
      rcases (ar.hOut_eq w).mp hOut with rfl | ⟨rp, hrp, rfl⟩
      · exact hw_ne_p rfl
      · exact Finset.disjoint_left.mp (hdisj_prev rp hrp) hwQ (ar.hprev_props rp hrp).2.1
  have hQer_ne : (Q.erase ar.p_last).Nonempty := by
    have hdeg_p := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_Q).2.2.1
    change (N_in G Q ar.p_last).card = inaccCount G c₀ iS at hdeg_p
    obtain ⟨w, hwN⟩ := Finset.card_pos.mp (by omega : 0 < (N_in G Q ar.p_last).card)
    exact ⟨w, Finset.mem_erase.mpr ⟨(mem_N_in.mp hwN).1.ne.symm, (mem_N_in.mp hwN).2⟩⟩
  have hQer_conn : (G.induce (Q.erase ar.p_last : Set V)).Connected :=
    (hardComp_delete_one_props hb2 hQ_hard hp_Q).1
  have hQer_closed : ∀ u ∈ Q.erase ar.p_last, ∀ w ∈ (Bset G c₀ iS).erase v, G.Adj u w → w ∈ Q.erase ar.p_last := by
    intro u hu w hw hadj
    have huQ := (Finset.mem_erase.mp hu).2
    have hwB := (Finset.mem_erase.mp hw).2
    have hw_ne_v := (Finset.mem_erase.mp hw).1
    -- If `w ∈ ar.hs.Dcur`, then `w ∈ Q` by closure of `Q`, and `w ≠ ar.p_last` since `w ∈ B₀` and `p_last ∈ H₀`!
    by_cases hwIn : w ∈ ar.hs.InH
    · -- `w ∈ hs.InH \ {v}`: so `w = rp.u_next` for some `rp ∈ ar.prev`, contradicting `hIn_prev_sep` + `hdisj_prev`!
      exfalso
      rcases ar.hdep_chain.2.2 w hwIn hw_ne_v with ⟨rp, hrp, hEq⟩
      have hu_notIn : u ∉ ar.hs.InH := fun h => by
        have h1 : u ∈ ar.hs.Acur := Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr h)))
        rw [ar.hs.Acur_eq_compl_Dcur] at h1; exact (Finset.mem_sdiff.mp h1).2 (compFinset_subset C huQ)
      have hu_in_R := ar.hIn_prev_sep rp hrp u (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (hQer_sub hu)).2, hu_notIn⟩) (hEq ▸ hadj.symm)
      exact Finset.disjoint_left.mp (hdisj_prev rp hrp) huQ (Finset.mem_erase.mp hu_in_R).2
    · have hwD : w ∈ ar.hs.Dcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hwB, hwIn⟩))
      have hwQ : w ∈ Q := compFinset_closed C huQ hwD hadj
      have hwp : w ≠ ar.p_last := fun h => Finset.disjoint_right.mp (HelperState.disj_H0_B0 (G := G) he.hH_acc)
        hwB (h ▸ ar.hs.hOut_sub ar.hp_last_Out)
      exact Finset.mem_erase.mpr ⟨hwp, hwQ⟩
  exact ⟨hp_Q, hdel_all, hdisj_prev, ⟨hQer_ne, hQer_sub, hQer_conn, hQer_closed⟩⟩

/-- **Lemma 8.1 (`fresh`), Part B**: at any hard component `C` of `G[ar.hs.Dcur]`:
1. `degIn G B₀ v ≤ b - 1` (since `p_0` is regular, adjacent to `v`, and `v` doubles at `X`),
2. At least `b - degIn G B₀ v` vertices `u ∈ N_in G Q ar.p_last` miss `v` (`¬ G.Adj u v`),
3. Every such `u` lies in `B₀ \ ar.hs.InH`, is regular (`G.degree u = r`), is deletable in `ar.hs.Dcur`,
   is solo in EVERY unchanged accessible class `Y ∈ acc₀.erase H`, and has a UNIQUE neighbor `p_next` in
   `ar.hs.Hcur`, which lies in the UNUSED part `colorClass c₀ H \ ar.hs.OutH`! -/
theorem fresh_continuations (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hnear : IsNearColoring G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (hvB : v ∈ Bset G c₀ iS)
    (hX2 : 2 ≤ (N_in G (colorClass c₀ X) v).card)
    (C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent)
    (hC : IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp)) :
    let Q := compFinset G ar.hs.Dcur C
    degIn G (Bset G c₀ iS) v ≤ inaccCount G c₀ iS - 1 ∧
    inaccCount G c₀ iS - degIn G (Bset G c₀ iS) v ≤
      ((N_in G Q ar.p_last).filter (fun u => ¬ G.Adj u v)).card ∧
    ∀ u ∈ N_in G Q ar.p_last, ¬ G.Adj u v →
      u ∈ Bset G c₀ iS ∧ u ∉ ar.hs.InH ∧ IsRegular G r u ∧
      EquitablyColorableFin (G.induce (ar.hs.Dcur.erase u : Set V)) (inaccCount G c₀ iS) ∧
      (∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u).card = 1) ∧
      ∃ p_next ∈ colorClass c₀ H \ ar.hs.OutH, N_in G ar.hs.Hcur u = {p_next} := by
  let b := inaccCount G c₀ iS
  let Q := compFinset G ar.hs.Dcur C
  rcases ar.fresh_hardComp hmin hnear hb2 C hC with ⟨hp_Q, hdel_all, hdisj_prev, hQer_comp⟩
  have hXacc : X ∈ accClasses G c₀ iS := by
    cases he with
    | terminal d => exact d.hX_term.1
    | onlyExit d => exact (Finset.mem_erase.mp (d.h𝒰_sub d.hX_mem)).2
  -- First show `∃ p₀, IsRegular G r p₀ ∧ G.Adj v p₀` (either `ar.p_last` if `prev = []`, or `prev.head.p_ins`)!
  have hp0_exists : ∃ p₀ : V, IsRegular G r p₀ ∧ G.Adj v p₀ := by
    by_cases hnil : ar.prev = []
    · exact ⟨ar.p_last, (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_Q).1, by
        have h1 := ar.hlast_adj; rw [ar.hdep_chain.1 hnil] at h1; exact h1⟩
    · rcases ar.hp0_reg hnil with ⟨hreg, hadj⟩; exact ⟨_, hreg, hadj⟩
  -- Hence `G.degree v ≤ r` and `degIn G B₀ v ≤ b - 1`!
  have ht_le : degIn G (Bset G c₀ iS) v ≤ b - 1 := by
    rcases hp0_exists with ⟨p₀, hreg0, hvp0⟩
    have hdv_le : G.degree v ≤ r := by have := hmin.hadm.1 v p₀ hvp0; unfold IsRegular at hreg0; omega
    have hdisj_acc : Set.PairwiseDisjoint (accClasses G c₀ iS : Set (Fin r)) (fun Y => N_in G (colorClass c₀ Y) v) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    have hdisj_AB : Disjoint ((accClasses G c₀ iS).biUnion (fun Y => N_in G (colorClass c₀ Y) v)) (N_in G (Bset G c₀ iS) v) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2 ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ hY)
    have hsubN : (accClasses G c₀ iS).biUnion (fun Y => N_in G (colorClass c₀ Y) v) ∪ N_in G (Bset G c₀ iS) v ⊆ G.neighborFinset v := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset v q).mpr (mem_N_in.mp hqY).1
      · exact (G.mem_neighborFinset v q).mpr (mem_N_in.mp h2).1
    have hc := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_acc,
      SimpleGraph.card_neighborFinset_eq_degree, ← Finset.add_sum_erase _ _ hXacc] at hc
    have hrest : accCount G c₀ iS - 1 ≤ ∑ Y ∈ (accClasses G c₀ iS).erase X, (N_in G (colorClass c₀ Y) v).card := by
      have her : ((accClasses G c₀ iS).erase X).card = accCount G c₀ iS - 1 := by rw [Finset.card_erase_of_mem hXacc]; rfl
      calc accCount G c₀ iS - 1 = ∑ _Y ∈ (accClasses G c₀ iS).erase X, 1 := by simp [her]
        _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
            rcases Bset_meets_acc hvB (Finset.mem_erase.mp hY).2 with ⟨q, hqY, hvq⟩
            exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hvq, hqY⟩⟩)
    have hr := accCount_add_inaccCount G c₀ iS; have ha := accCount_pos G c₀ iS
    unfold degIn; omega
  -- Counting: `N_in G Q ar.p_last` has size `b`, and every member adjacent to `v` lies in `N_in G B₀ v`!
  have hcnt : b - degIn G (Bset G c₀ iS) v ≤ ((N_in G Q ar.p_last).filter (fun u => ¬ G.Adj u v)).card := by
    have hdeg_p := (ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_Q).2.2.1
    have hsplit := Finset.card_filter_add_card_filter_not (s := N_in G Q ar.p_last) (p := fun u => G.Adj u v)
    have hhit_sub : (N_in G Q ar.p_last).filter (fun u => G.Adj u v) ⊆ N_in G (Bset G c₀ iS) v := by
      intro u hu
      have huN := (Finset.mem_filter.mp hu).1
      have huv := (Finset.mem_filter.mp hu).2
      have hu_er : u ∈ Q.erase ar.p_last := Finset.mem_erase.mpr ⟨(mem_N_in.mp huN).1.ne.symm, (mem_N_in.mp huN).2⟩
      exact mem_N_in.mpr ⟨huv.symm, (Finset.mem_erase.mp (hQer_comp.2.1 hu_er)).2⟩
    have hle := Finset.card_le_card hhit_sub
    change (N_in G Q ar.p_last).card = b at hdeg_p
    unfold degIn; omega
  refine ⟨ht_le, hcnt, ?_⟩
  intro u huN huv_nadj
  have huQ : u ∈ Q := (mem_N_in.mp huN).2
  have hup_ne : u ≠ ar.p_last := (mem_N_in.mp huN).1.ne.symm
  have hu_er : u ∈ Q.erase ar.p_last := Finset.mem_erase.mpr ⟨hup_ne, huQ⟩
  have huB : u ∈ Bset G c₀ iS := (Finset.mem_erase.mp (hQer_comp.2.1 hu_er)).2
  have hu_notIn : u ∉ ar.hs.InH := fun h => by
    have h1 : u ∈ ar.hs.Acur := Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr h)))
    rw [ar.hs.Acur_eq_compl_Dcur] at h1; exact (Finset.mem_sdiff.mp h1).2 (compFinset_subset C huQ)
  rcases ar.hs.hardComp_props hmin.hadm.1 hb2 C hC huQ with ⟨hu_reg, _, _, hu_solo_O, hu_solo_H⟩
  rcases Finset.card_eq_one.mp hu_solo_H with ⟨p_next, hp_next_eq⟩
  have hp_memN : p_next ∈ N_in G ar.hs.Hcur u := by rw [hp_next_eq]; exact Finset.mem_singleton_self p_next
  have hup_next : G.Adj u p_next := (mem_N_in.mp hp_memN).1
  have hp_Hcur : p_next ∈ ar.hs.Hcur := (mem_N_in.mp hp_memN).2
  -- Show `p_next ∉ ar.hs.InH`, hence `p_next ∈ colorClass c₀ H \ ar.hs.OutH`!
  have hp_notIn : p_next ∉ ar.hs.InH := by
    intro hIn
    by_cases hpv : p_next = v
    · exact huv_nadj (hpv ▸ hup_next)
    · rcases ar.hdep_chain.2.2 p_next hIn hpv with ⟨rp, hrp, hEq⟩
      have hu_in_R := ar.hIn_prev_sep rp hrp u (Finset.mem_sdiff.mpr ⟨huB, hu_notIn⟩) (hEq ▸ hup_next.symm)
      exact Finset.disjoint_left.mp (hdisj_prev rp hrp) huQ (Finset.mem_erase.mp hu_in_R).2
  have hp_unused : p_next ∈ colorClass c₀ H \ ar.hs.OutH := (Finset.mem_union.mp hp_Hcur).resolve_right hp_notIn
  exact ⟨huB, hu_notIn, hu_reg, hdel_all u huQ, hu_solo_O, p_next, hp_unused, hp_next_eq⟩

/-- **Advance an `ActiveRun` across a hard component `C` via a qualifying continuation `(u_next, p_next)`**!
Strictly increases `hs.OutH.card` (hence every run terminates in at most `(colorClass c₀ H).card` steps!). -/
noncomputable def advance (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (hvB : v ∈ Bset G c₀ iS)
    (hX2 : 2 ≤ (N_in G (colorClass c₀ X) v).card)
    (C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent)
    (hC : IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    {u_next p_next : V}
    (hu_mem : u_next ∈ N_in G (compFinset G ar.hs.Dcur C) ar.p_last)
    (hu_miss_v : ¬ G.Adj u_next v)
    (hp_unused : p_next ∈ colorClass c₀ H \ ar.hs.OutH)
    (hu_soloH : N_in G ar.hs.Hcur u_next = {p_next}) :
    ActiveRun G c₀ iS X H v he := by
  let b := inaccCount G c₀ iS
  let Q := compFinset G ar.hs.Dcur C
  rcases ar.fresh_hardComp hmin hmax.1 hb2 C hC with ⟨hp_Q, hdel_all, hdisj_prev, hQer_comp⟩
  rcases ar.fresh_continuations hmin hmax.1 hb2 hvB hX2 C hC with ⟨_, _, hcont⟩
  rcases hcont u_next hu_mem hu_miss_v with ⟨huB, hu_notIn, hu_reg, hu_del, hu_solo_O, _⟩
  have hpH0 : p_next ∈ colorClass c₀ H := (Finset.mem_sdiff.mp hp_unused).1
  have hp_notOut : p_next ∉ ar.hs.OutH := (Finset.mem_sdiff.mp hp_unused).2
  have hu_deg : accCount G c₀ iS + 1 ≤ G.degree u_next := by
    have hr := accCount_add_inaccCount G c₀ iS; unfold IsRegular at hu_reg; omega
  let hs' := ar.hs.step hmax hmin.hfail hmin.hadm.1 huB hu_notIn hpH0 hp_notOut hu_soloH hu_deg hu_del (Or.inr hu_solo_O)
  have hD'_er : hs'.Dcur.erase p_next = ar.hs.Dcur.erase u_next := by
    have hdisj := HelperState.disj_H0_B0 (G := G) (c₀ := c₀) (iS := iS) he.hH_acc
    have hp_notB : p_next ∉ Bset G c₀ iS := Finset.disjoint_left.mp hdisj hpH0
    have hu_notH : u_next ∉ colorClass c₀ H := Finset.disjoint_right.mp hdisj huB
    ext z; simp only [HelperState.Dcur, hs', HelperState.step, Finset.mem_erase, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_insert]
    by_cases hzp : z = p_next
    · subst z; simp [hp_notB, hp_notOut]
    · by_cases hzu : z = u_next
      · subst z; simp [hzp]; exact fun h => hu_notH (ar.hs.hOut_sub h)
      · simp [hzp, hzu]
  have hQ_hard : IsHardComp b (G.induce (Q : Set V)) := by
    have e := compFinsetIso G ar.hs.Dcur C
    rcases hC with ⟨hb_eq, hodd⟩ | ⟨hb3, ⟨φ⟩⟩
    · exact Or.inl ⟨hb_eq, isOddCycleComp_of_iso e.symm hodd⟩
    · exact Or.inr ⟨hb3, ⟨e.trans φ⟩⟩
  have huQ : u_next ∈ Q := (mem_N_in.mp hu_mem).2
  have hpu_adj : G.Adj ar.p_last u_next := (mem_N_in.mp hu_mem).1
  have hQ_del1 := hardComp_delete_one_props hb2 hQ_hard huQ
  have hdeg_R : degIn G (Q.erase u_next) ar.p_last + 1 = b := by
    have h1 := hQ_del1.2.1 ar.p_last (Finset.mem_erase.mpr ⟨hpu_adj.ne, hp_Q⟩)
    simp only [hpu_adj.symm, ↓reduceIte] at h1; omega
  let rp_new : RunPiece V := ⟨ar.u_last, ar.p_last, Q, u_next, p_next⟩
  have hN_H0_unext : N_in G (colorClass c₀ H) u_next = {ar.p_last, p_next} := by
    ext h; simp only [mem_N_in, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hadj, hhH0⟩
      by_cases hhOut : h ∈ ar.hs.OutH
      · have hhQ : h ∈ Q := compFinset_closed C huQ (Finset.mem_union.mpr (Or.inr hhOut)) hadj
        rcases (ar.hOut_eq h).mp hhOut with rfl | ⟨rp, hrp, rfl⟩
        · exact Or.inl rfl
        · exact False.elim (Finset.disjoint_left.mp (hdisj_prev rp hrp) hhQ (ar.hprev_props rp hrp).2.1)
      · have hhHcur : h ∈ ar.hs.Hcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hhH0, hhOut⟩))
        have hmem : h ∈ N_in G ar.hs.Hcur u_next := mem_N_in.mpr ⟨hadj, hhHcur⟩
        rw [hu_soloH] at hmem; exact Or.inr (Finset.mem_singleton.mp hmem)
    · rintro (hEq | hEq)
      · rw [hEq]; exact ⟨hpu_adj.symm, ar.hs.hOut_sub ar.hp_last_Out⟩
      · rw [hEq]; exact ⟨(mem_N_in.mp (show p_next ∈ N_in G ar.hs.Hcur u_next by rw [hu_soloH]; exact Finset.mem_singleton_self p_next)).1, hpH0⟩
  have hN_B0_plast : N_in G (Bset G c₀ iS) ar.p_last = insert ar.u_last (N_in G (Q.erase ar.p_last) ar.p_last) := by
    ext w; simp only [mem_N_in, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hadj, hwB⟩
      by_cases hwu : w = ar.u_last
      · exact Or.inl hwu
      · right
        have hw_notIn : w ∉ ar.hs.InH := fun hIn => ar.hp_last_miss_prev w (Finset.mem_erase.mpr ⟨hwu, hIn⟩) hadj
        have hwD : w ∈ ar.hs.Dcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hwB, hw_notIn⟩))
        exact ⟨hadj, hadj.ne.symm, compFinset_closed C hp_Q hwD hadj⟩
    · rintro (rfl | ⟨hadj, hne, hwQ⟩)
      · exact ⟨ar.hlast_adj.symm, ar.hs.hIn_sub ar.hu_last_In⟩
      · exact ⟨hadj, (Finset.mem_erase.mp (hQer_comp.2.1 (Finset.mem_erase.mpr ⟨hne, hwQ⟩))).2⟩
  have hu_last_not_Qer : ar.u_last ∉ Q.erase ar.p_last := fun h => by
    have h1 : ar.u_last ∈ ar.hs.Acur := Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ar.hu_last_In)))
    rw [ar.hs.Acur_eq_compl_Dcur] at h1
    exact (Finset.mem_sdiff.mp h1).2 (compFinset_subset C (Finset.mem_erase.mp h).2)
  refine
    { hs := hs'
      hs_pre := ar.hs
      prev := ar.prev ++ [rp_new]
      u_last := u_next
      p_last := p_next
      hu_last_In := Finset.mem_insert_self u_next _
      hp_last_Out := Finset.mem_insert_self p_next _
      hlast_adj := (mem_N_in.mp (show p_next ∈ N_in G ar.hs.Hcur u_next by rw [hu_soloH]; exact Finset.mem_singleton_self p_next)).1
      hpre_step := ⟨huB, hu_notIn, hpH0, hp_notOut, hu_soloH, hu_del, rfl, rfl⟩
      hdel_p_last := by
        let eEq : G.induce (hs'.Dcur.erase p_next : Set V) ≃g G.induce (ar.hs.Dcur.erase u_next : Set V) :=
          { toFun := fun z => ⟨z.1, hD'_er ▸ z.2⟩
            invFun := fun z => ⟨z.1, hD'_er.symm ▸ z.2⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl
            map_rel_iff' := Iff.rfl }
        exact equitablyColorableFin_of_iso eEq hu_del
      hIn_eq := fun z => by
        simp only [hs', HelperState.step, Finset.mem_insert, List.mem_append, List.mem_singleton, rp_new]
        rw [ar.hIn_eq z]
        constructor
        · rintro (rfl | rfl | ⟨rp, hrp, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨rp_new, Or.inr rfl, rfl⟩
          · exact Or.inr ⟨rp, Or.inl hrp, rfl⟩
        · rintro (rfl | ⟨rp, hrp | rfl, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨rp, hrp, rfl⟩)
          · exact Or.inr (Or.inl rfl)
      hOut_eq := fun z => by
        simp only [hs', HelperState.step, Finset.mem_insert, List.mem_append, List.mem_singleton, rp_new]
        rw [ar.hOut_eq z]
        constructor
        · rintro (rfl | rfl | ⟨rp, hrp, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨rp_new, Or.inr rfl, rfl⟩
          · exact Or.inr ⟨rp, Or.inl hrp, rfl⟩
        · rintro (rfl | ⟨rp, hrp | rfl, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨rp, hrp, rfl⟩)
          · exact Or.inr (Or.inl rfl)
      hIn_H0_sub := fun u hu h hh => by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rw [hN_H0_unext] at hh
          rcases Finset.mem_insert.mp hh with rfl | hh'
          · exact Finset.mem_insert.mpr (Or.inr ar.hp_last_Out)
          · rw [Finset.mem_singleton.mp hh']; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert.mpr (Or.inr (ar.hIn_H0_sub u hu' hh))
      hp_last_miss_prev := fun u hu hadj => by
        have hu_prev : u ∈ ar.hs.InH := (Finset.mem_insert.mp (Finset.mem_erase.mp hu).2).resolve_left (Finset.mem_erase.mp hu).1
        exact hp_notOut (ar.hIn_H0_sub u hu_prev (mem_N_in.mpr ⟨hadj.symm, hpH0⟩))
      hv_mem_In := Finset.mem_insert.mpr (Or.inr ar.hv_mem_In)
      hdep_chain := ⟨fun h => False.elim (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) h),
        fun rp hrp => by
          rcases List.mem_append.mp hrp with h1 | h2
          · exact Finset.mem_insert.mpr (Or.inr (ar.hdep_chain.2.1 rp h1))
          · rw [List.mem_singleton.mp h2]; exact Finset.mem_insert_self u_next _,
        fun z hz hne => by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ⟨rp_new, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), rfl⟩
          · rcases ar.hdep_chain.2.2 z hz' hne with ⟨rp, hrp, rfl⟩
            exact ⟨rp, List.mem_append.mpr (Or.inl hrp), rfl⟩⟩
      hchain := ⟨fun hne => by
        have hlast : (ar.prev ++ [rp_new]).getLast hne = rp_new := List.getLast_append_singleton ar.prev
        by_cases hnil : ar.prev = []
        · have hhead : (ar.prev ++ [rp_new]).head hne = rp_new := by simp [hnil]
          rw [hhead, hlast]
          exact ⟨ar.hdep_chain.1 hnil, rfl, rfl⟩
        · have hhead : (ar.prev ++ [rp_new]).head hne = ar.prev.head hnil := List.head_append_of_ne_nil hnil
          rw [hhead, hlast]
          exact ⟨(ar.hchain.1 hnil).1, rfl, rfl⟩,
        by
          rw [List.isChain_append]
          refine ⟨ar.hchain.2, List.isChain_singleton _, fun x hx y hy => ?_⟩
          have hy_eq : y = rp_new := (by simpa using hy : rp_new = y).symm
          subst hy_eq
          have hnil : ar.prev ≠ [] := by intro h; simp [h] at hx
          have hx_eq : x = ar.prev.getLast hnil := by
            have := List.getLast?_eq_some_getLast hnil; rw [this] at hx; exact Option.some.inj hx.symm
          subst hx_eq
          exact ⟨(ar.hchain.1 hnil).2.1, (ar.hchain.1 hnil).2.2⟩⟩
      hprev_nbrs := fun rp hrp => by
        rcases List.mem_append.mp hrp with h1 | h2
        · exact ar.hprev_nbrs rp h1
        · rcases List.mem_singleton.mp h2 with rfl
          exact ⟨fun h => hp_notOut (by change ar.p_last = p_next at h; rw [← h]; exact ar.hp_last_Out), hu_last_not_Qer, hN_H0_unext, hN_B0_plast⟩
      hprev_props := fun rp hrp => by
        rcases List.mem_append.mp hrp with h1 | h2
        · rcases ar.hprev_props rp h1 with ⟨hH, hpQ_r, huQ_r, hadj_r, hmv_r, _, hcomp_r, hRsub_r, hRconn_r, hdeg_r, hsat_r, hsep_r⟩
          have hp_ne_next : rp.p_ins ≠ p_next := fun h => hp_notOut (h ▸ (ar.hOut_eq rp.p_ins).mpr (Or.inr ⟨rp, h1, rfl⟩))
          have hR_sub' : rp.Q.erase rp.u_next ⊆ hs'.Dcur.erase p_next := by
            rw [hD'_er]; intro w hw
            have hwD : w ∈ ar.hs.Dcur := (Finset.mem_erase.mp (hRsub_r hw)).2
            have hw_ne_unext : w ≠ u_next := fun h => Finset.disjoint_left.mp (hdisj_prev rp h1) (h ▸ huQ) (Finset.mem_erase.mp hw).2
            exact Finset.mem_erase.mpr ⟨hw_ne_unext, hwD⟩
          refine ⟨hH, hpQ_r, huQ_r, hadj_r, hmv_r, hp_ne_next, hcomp_r, hR_sub', hRconn_r, hdeg_r, hsat_r, fun z hz w hw hadj => ?_⟩
          rw [hD'_er] at hw
          have hwD : w ∈ ar.hs.Dcur := (Finset.mem_erase.mp hw).2
          have hw_ne_pl : w ≠ ar.p_last := by
            intro hEq; subst hEq
            have hzQ : z ∈ Q := compFinset_closed C hp_Q (Finset.mem_erase.mp (hRsub_r hz)).2 hadj.symm
            exact Finset.disjoint_left.mp (hdisj_prev rp h1) hzQ (Finset.mem_erase.mp hz).2
          exact hsep_r z hz w (Finset.mem_erase.mpr ⟨hw_ne_pl, hwD⟩) hadj
        · rw [List.mem_singleton.mp h2]
          refine ⟨hQ_hard, hp_Q, huQ, hpu_adj, hu_miss_v, fun h => hp_notOut (h ▸ ar.hp_last_Out),
            hQer_comp, by rw [hD'_er]; exact Finset.erase_subset_erase u_next (compFinset_subset C),
            hQ_del1.1, hdeg_R,
            fun z hz =>
              let hp := ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hz
              ⟨hp.1, hp.2.2.2.1⟩,
            fun z hz w hw hadj => ?_⟩
          rw [hD'_er] at hw
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
            compFinset_closed C (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hw).2 hadj⟩
      hprev_nodup := by
        rw [List.pairwise_append]
        exact ⟨ar.hprev_nodup, List.pairwise_singleton _ _, fun rp hrp _ h2 => by
          rw [List.mem_singleton.mp h2]; exact (hdisj_prev rp hrp).symm⟩
      hIn_prev_sep := fun rp hrp w hw hadj => by
        rcases List.mem_append.mp hrp with h1 | h2
        · have hw' : w ∈ Bset G c₀ iS \ ar.hs.InH := Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hw).1, fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert.mpr (Or.inr h))⟩
          exact ar.hIn_prev_sep rp h1 w hw' hadj
        · rcases List.mem_singleton.mp h2 with rfl
          have hw_notIn : w ∉ ar.hs.InH := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert.mpr (Or.inr h))
          have hw_ne_u : w ≠ u_next := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self _ _)
          have hwD : w ∈ ar.hs.Dcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, hw_notIn⟩))
          exact Finset.mem_erase.mpr ⟨hw_ne_u, compFinset_closed C huQ hwD hadj⟩
      hp0_reg := fun hne => by
        by_cases hnil : ar.prev = []
        · have hhead : (ar.prev ++ [rp_new]).head hne = rp_new := by simp [hnil]
          rw [hhead]
          exact ⟨(ar.hs.hardComp_props hmin.hadm.1 hb2 C hC hp_Q).1, by
            have h1 := ar.hlast_adj; rw [ar.hdep_chain.1 hnil] at h1; exact h1⟩
        · have hhead : (ar.prev ++ [rp_new]).head hne = ar.prev.head hnil := List.head_append_of_ne_nil hnil
          rw [hhead]
          exact ar.hp0_reg hnil }

end ActiveRun

end ExchangeRunSection

/-! ## Part 3: Section 8.4 — The Effect of an Ordinary Stop -/

section OrdinaryStopSection
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r} {v : V}
variable {he : HelperExitData G c₀ iS X H v}

/-- Every `Y ∈ acc₀` still reaches `iS` in `acc₀` under ANY coloring `c'` agreeing with `c₀`
on `acc₀.erase H` and having `colorClass c' H = hs.Hcur`! -/
lemma HelperState.acc_reach_iS (hs : HelperState G c₀ iS X H v he)
    {c' : V → Fin r}
    (hc'_other : ∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c' Y = colorClass c₀ Y)
    (hc'_H : colorClass c' H = hs.Hcur) :
    ∀ Y ∈ accClasses G c₀ iS, ReachesIn G c' (accClasses G c₀ iS) Y iS := by
  have hHacc := he.hH_acc
  have htransfer : ∀ {S_dom : Finset (Fin r)}, S_dom ⊆ (accClasses G c₀ iS).erase H →
      ∀ {A B : Fin r}, ReachesIn G c₀ S_dom A B → ReachesIn G c' (accClasses G c₀ iS) A B := by
    intro S_dom hS_sub A B hr
    rcases hr with ⟨hA, hrt⟩
    refine ⟨(Finset.mem_erase.mp (hS_sub hA)).2, ?_⟩
    induction hrt with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨h1, h2, ⟨w, hne, hcw, hmiss⟩⟩
      have hcw_in : w ∈ colorClass c₀ _ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
      rw [← hc'_other _ (hS_sub h1)] at hcw_in
      refine Relation.ReflTransGen.tail ih ⟨(Finset.mem_erase.mp (hS_sub h1)).2, (Finset.mem_erase.mp (hS_sub h2)).2,
        ⟨w, hne, (Finset.mem_filter.mp hcw_in).2, fun z hz => hmiss z (by rw [← hc'_other _ (hS_sub h2)]; exact hz)⟩⟩
  cases he with
  | terminal d =>
    have hother : ∀ Y ∈ (accClasses G c₀ iS).erase H, ReachesIn G c' (accClasses G c₀ iS) Y iS :=
      fun Y hY => htransfer Finset.Subset.rfl (d.hH_term.2.2 Y (Finset.mem_erase.mp hY).2 (Finset.mem_erase.mp hY).1)
    have hH_reach : ReachesIn G c' (accClasses G c₀ iS) H iS := by
      have hH_step : ReachesIn G c₀ Finset.univ H iS := (mem_accClasses_iff G c₀ iS H).mp hHacc
      obtain ⟨p_lst, _, hp_mem, hp_head, hp_last, hp_ch⟩ := exists_simple_path_of_reachesIn hH_step
      cases p_lst with
      | nil => simp at hp_head
      | cons A rest =>
        simp only [List.head?_cons, Option.some.injEq] at hp_head; subst A
        cases rest with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hp_last; exact False.elim (d.hH_term.2.1 hp_last)
        | cons U_next rest' =>
          rw [List.isChain_cons_cons] at hp_ch
          rcases hp_ch.1 with ⟨w, hHU, hcw, hmiss⟩
          have hU_acc : U_next ∈ accClasses G c₀ iS := by
            rw [mem_accClasses_iff]; exact reachesIn_of_chain (by simp) (by simp)
              (by simpa [List.getLast?_cons_cons] using hp_last) hp_ch.2
          have hU_er : U_next ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hHU.symm, hU_acc⟩
          have hw_notOut : w ∉ hs.OutH := fun h => by
            rcases hs.hOut_immov w h U_next hU_er with ⟨z, hz, hadj⟩
            exact hmiss z hz hadj
          have hw_Hcur : w ∈ hs.Hcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩, hw_notOut⟩))
          rw [← hc'_H] at hw_Hcur
          exact reachesIn_trans
            (reachesIn_step hHacc hU_acc ⟨w, hHU, (Finset.mem_filter.mp hw_Hcur).2,
              fun z hz => hmiss z (by rw [← hc'_other U_next hU_er]; exact hz)⟩)
            (hother U_next hU_er)
    intro Y hY
    by_cases hYH : Y = H
    · subst hYH; exact hH_reach
    · exact hother Y (Finset.mem_erase.mpr ⟨hYH, hY⟩)
  | onlyExit d =>
    have hSub_out : (accClasses G c₀ iS) \ insert H d.𝒰 ⊆ (accClasses G c₀ iS).erase H := by
      intro Y hY
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hY).2 (by rw [h]; exact Finset.mem_insert_self _ _),
        (Finset.mem_sdiff.mp hY).1⟩
    have hSub_in : d.𝒰 ⊆ (accClasses G c₀ iS).erase H := d.h𝒰_sub
    have hH_reach : ReachesIn G c' (accClasses G c₀ iS) H iS := by
      by_cases hHS : H = iS
      · subst hHS; exact reachesIn_refl hHacc
      · rcases d.hfull_exit hHS with ⟨⟨w_out, hw_out_mem, Z_out, hZ_out_mem, hw_out_miss⟩, hreach_out⟩
        have hZ_er : Z_out ∈ (accClasses G c₀ iS).erase H := hSub_out hZ_out_mem
        have hw_notOut : w_out ∉ hs.OutH := fun h => by
          rcases hs.hOut_immov w_out h Z_out hZ_er with ⟨z, hz, hadj⟩
          exact hw_out_miss ⟨z, hz, hadj⟩
        have hw_Hcur : w_out ∈ hs.Hcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hw_out_mem, hw_notOut⟩))
        rw [← hc'_H] at hw_Hcur
        exact reachesIn_trans
          (reachesIn_step hHacc (Finset.mem_erase.mp hZ_er).2
            ⟨w_out, (Finset.mem_erase.mp hZ_er).1.symm, (Finset.mem_filter.mp hw_Hcur).2,
              fun z hz hadj => hw_out_miss ⟨z, by rw [← hc'_other Z_out hZ_er]; exact hz, hadj⟩⟩)
          (htransfer hSub_out (hreach_out Z_out hZ_out_mem))
    intro Y hY
    by_cases hYH : Y = H
    · subst hYH; exact hH_reach
    · by_cases hYU : Y ∈ d.𝒰
      · rcases d.hpath_test Y hYU with ⟨U_last, hU_last_mem, hreach_in, w_last, hw_last_mem, hw_last_miss, hw_last_miss_v, hw_last_no_solo⟩
        have hUlast_er : U_last ∈ (accClasses G c₀ iS).erase H := d.h𝒰_sub hU_last_mem
        have hw_mem' : w_last ∈ colorClass c' U_last := by rw [hc'_other U_last hUlast_er]; exact hw_last_mem
        have hw_miss_Hcur : ∀ z ∈ colorClass c' H, ¬ G.Adj w_last z := by
          intro z hz hadj
          rw [hc'_H] at hz
          rcases Finset.mem_union.mp hz with hH0 | hIn
          · exact hw_last_miss ⟨z, (Finset.mem_sdiff.mp hH0).1, hadj⟩
          · rcases hs.hIn_solo_or_v z hIn with rfl | hsolo
            · exact hw_last_miss_v hadj
            · have hcard1 := hsolo U_last hUlast_er
              have hw_in_N : w_last ∈ N_in G (colorClass c₀ U_last) z := mem_N_in.mpr ⟨hadj.symm, hw_last_mem⟩
              have hsing : N_in G (colorClass c₀ U_last) z = {w_last} := by
                rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq⟩
                rw [hq] at hw_in_N ⊢; rw [Finset.mem_singleton.mp hw_in_N]
              exact hw_last_no_solo z (hs.hIn_sub hIn) hsing
        exact reachesIn_trans (htransfer hSub_in hreach_in)
          (reachesIn_trans
            (reachesIn_step (Finset.mem_erase.mp hUlast_er).2 hHacc
              ⟨w_last, (Finset.mem_erase.mp hUlast_er).1, (Finset.mem_filter.mp hw_mem').2, hw_miss_Hcur⟩)
            hH_reach)
      · by_cases hHS : H = iS
        · exfalso
          have h1 := d.hshort_full hHS
          have hY_er : Y ∈ (accClasses G c₀ iS).erase iS := Finset.mem_erase.mpr ⟨hHS ▸ hYH, hY⟩
          exact hYU (h1.symm ▸ hY_er)
        · exact htransfer hSub_out ((d.hfull_exit hHS).2 Y (Finset.mem_sdiff.mpr ⟨hY, fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hYH rfl
            · exact hYU h'⟩))

/-- **Build the balanced near-coloring `(c_end, iL_end)` at an ordinary stop** (`G[ar.hs.Dcur]` has no hard component)! -/
theorem ActiveRun.extend_ordinary_stop (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS)
    (hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp)) :
    ∃ c_end iL_end,
      IsNearColoring G r s c_end iS iL_end ∧
      HasMaxAccess G r s c_end iS iL_end ∧
      accClasses G c_end iS = accClasses G c₀ iS ∧
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) ∧
      colorClass c_end H = ar.hs.Hcur ∧
      Bset G c_end iS = ar.hs.Dcur := by
  let b := inaccCount G c₀ iS
  have hnear := hmax.1
  have hHacc := he.hH_acc
  obtain ⟨fD, hfD_prop, hfD_eq⟩ := ar.hs.balance_Dcur_of_no_hardComp hmin hnear hb2 hno
  have hcardD : Fintype.card ↥(ar.hs.Dcur : Set V) = b * s + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    rw [ar.hs.card_Dcur]; exact (card_Aset_and_Bset hnear hmin.hfail).2
  -- From `|Dcur| = b * s + 1` and `fD` equitable, there is a unique color `jL : Fin b` of size `s + 1` and all others `s`!
  have hex_jL : ∃ jL : Fin b, (colorClass fD jL).card = s + 1 ∧ ∀ j : Fin b, j ≠ jL → (colorClass fD j).card = s := by
    have hsum : ∑ j : Fin b, (colorClass fD j).card = b * s + 1 := by
      have hs1 := Finset.card_eq_sum_card_fiberwise (f := fD) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, hcardD] at hs1; exact hs1.symm
    have hgt : ∃ jL : Fin b, s < (colorClass fD jL).card := by
      by_contra hall; push Not at hall
      have hle : ∑ j : Fin b, (colorClass fD j).card ≤ ∑ _j : Fin b, s := Finset.sum_le_sum (fun j _ => hall j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle; omega
    rcases hgt with ⟨jL, hjL_gt⟩
    have hjL_le : (colorClass fD jL).card ≤ s + 1 := by
      by_contra h2; push Not at h2
      have hge : ∀ j : Fin b, s + 1 ≤ (colorClass fD j).card := fun j => by
        have := hfD_eq jL j; change (colorClass fD jL).card ≤ (colorClass fD j).card + 1 at this; omega
      have hsum_ge : ∑ _j : Fin b, (s + 1) ≤ ∑ j : Fin b, (colorClass fD j).card := Finset.sum_le_sum (fun j _ => hge j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge
      have : b * (s + 1) = b * s + b := by ring
      omega
    have hjL_eq : (colorClass fD jL).card = s + 1 := by omega
    refine ⟨jL, hjL_eq, fun j hj => ?_⟩
    have hlo : ∀ k : Fin b, s ≤ (colorClass fD k).card := fun k => by
      have := hfD_eq jL k; change (colorClass fD jL).card ≤ (colorClass fD k).card + 1 at this; omega
    have hhi : (colorClass fD j).card ≤ s := by
      by_contra hbig; push Not at hbig
      have hsum_ge : (colorClass fD jL).card + (colorClass fD j).card +
          ∑ k ∈ (Finset.univ.erase jL).erase j, (colorClass fD k).card ≤ ∑ k : Fin b, (colorClass fD k).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jL),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]; omega
      have hrest : ∑ k ∈ (Finset.univ.erase jL).erase j, s ≤ ∑ k ∈ (Finset.univ.erase jL).erase j, (colorClass fD k).card :=
        Finset.sum_le_sum (fun k _ => hlo k)
      have hcard_er : ((Finset.univ.erase jL).erase j).card = b - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
            Finset.card_erase_of_mem (Finset.mem_univ jL), Finset.card_univ, Fintype.card_fin]; omega
      simp only [Finset.sum_const, hcard_er, smul_eq_mul] at hrest
      have : (b - 2) * s + (s + 1) + (s + 1) = b * s + 2 := by
        have h2 : (b - 2) * s + 2 * s = b * s := by rw [← Nat.add_mul, Nat.sub_add_cancel hb2]
        omega
      omega
    have := hlo j; omega
  rcases hex_jL with ⟨jL, hjL_sz, hj_oth_sz⟩
  let eB : Fin b ≃ inaccClasses G c₀ iS := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let iL_end : Fin r := (eB jL).1
  let c_end : V → Fin r := fun u =>
    if huD : u ∈ ar.hs.Dcur then (eB (fD ⟨u, Finset.mem_coe.mpr huD⟩)).1
    else if huH : u ∈ ar.hs.Hcur then H
    else c₀ u
  have hc_other : ∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y := by
    intro Y hY; ext u; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
    have hYacc := (Finset.mem_erase.mp hY).2
    have hYH := (Finset.mem_erase.mp hY).1
    by_cases huD : u ∈ ar.hs.Dcur
    · simp only [c_end, huD, ↓reduceDIte]
      refine ⟨fun h => False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (h ▸ hYacc)), fun hcu => ?_⟩
      exfalso
      have huO : u ∈ otherAcc G c₀ iS H := mem_otherAcc_iff.mpr (by rw [hcu]; exact hY)
      have huA : u ∈ ar.hs.Acur := Finset.mem_union.mpr (Or.inl huO)
      rw [ar.hs.Acur_eq_compl_Dcur] at huA; exact (Finset.mem_sdiff.mp huA).2 huD
    · by_cases huH : u ∈ ar.hs.Hcur
      · simp only [c_end, huD, huH, ↓reduceDIte]
        refine ⟨fun h => False.elim (hYH h.symm), fun hcu => ?_⟩
        exfalso
        have huO : u ∈ otherAcc G c₀ iS H := mem_otherAcc_iff.mpr (by rw [hcu]; exact hY)
        exact Finset.disjoint_left.mp ar.hs.disj_otherAcc_Hcur huO huH
      · simp only [c_end, huD, huH, ↓reduceDIte]
  have hc_H : colorClass c_end H = ar.hs.Hcur := by
    ext u; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases huD : u ∈ ar.hs.Dcur
    · simp only [c_end, huD, ↓reduceDIte]
      have hu_notH : u ∉ ar.hs.Hcur := fun h => by
        have huA : u ∈ ar.hs.Acur := Finset.mem_union.mpr (Or.inr h)
        rw [ar.hs.Acur_eq_compl_Dcur] at huA; exact (Finset.mem_sdiff.mp huA).2 huD
      exact ⟨fun h => False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (h ▸ hHacc)), fun h => False.elim (hu_notH h)⟩
    · by_cases huH : u ∈ ar.hs.Hcur
      · simp only [c_end, huD, huH, ↓reduceDIte]
      · simp only [c_end, huD, huH, ↓reduceDIte, iff_false]
        intro hc0
        have huA : u ∈ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huD⟩
        have huO : u ∈ otherAcc G c₀ iS H := (Finset.mem_union.mp huA).resolve_right huH
        exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp huO)).1 hc0
  have hc_inacc : ∀ j : Fin b, (colorClass c_end (eB j).1).card = (colorClass fD j).card := by
    intro j
    refine Finset.card_bij (fun u hu => ⟨u, Finset.mem_coe.mpr (by
        by_contra huD
        have hcu := (Finset.mem_filter.mp hu).2
        by_cases huH : u ∈ ar.hs.Hcur
        · simp only [c_end, huD, huH, ↓reduceDIte] at hcu
          exact (Finset.mem_sdiff.mp (eB j).2).2 (hcu ▸ hHacc)
        · simp only [c_end, huD, huH, ↓reduceDIte] at hcu
          have huA : u ∈ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huD⟩
          have huO := (Finset.mem_union.mp huA).resolve_right huH
          exact (Finset.mem_sdiff.mp (eB j).2).2 (hcu ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp huO)).2))⟩)
      (fun u hu => by
        have hcu := (Finset.mem_filter.mp hu).2
        have huD : u ∈ ar.hs.Dcur := by
          by_contra huD'
          by_cases huH : u ∈ ar.hs.Hcur
          · simp only [c_end, huD', huH, ↓reduceDIte] at hcu
            exact (Finset.mem_sdiff.mp (eB j).2).2 (hcu ▸ hHacc)
          · simp only [c_end, huD', huH, ↓reduceDIte] at hcu
            have huA : u ∈ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huD'⟩
            have huO := (Finset.mem_union.mp huA).resolve_right huH
            exact (Finset.mem_sdiff.mp (eB j).2).2 (hcu ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp huO)).2)
        simp only [c_end, huD, ↓reduceDIte] at hcu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eB.injective (Subtype.ext hcu)⟩)
      (fun _ _ _ _ h => Subtype.mk.inj h)
      (fun z hz => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [c_end, Finset.mem_coe.mp z.2, ↓reduceDIte]
        exact congrArg Subtype.val (congrArg eB (Finset.mem_filter.mp hz).2)⟩, Subtype.ext rfl⟩)
  have hc_prop : IsProper G c_end := by
    intro u w huw hEq
    by_cases huD : u ∈ ar.hs.Dcur
    · by_cases hwD : w ∈ ar.hs.Dcur
      · simp only [c_end, huD, hwD, ↓reduceDIte] at hEq
        exact hfD_prop ⟨u, Finset.mem_coe.mpr huD⟩ ⟨w, Finset.mem_coe.mpr hwD⟩ huw (eB.injective (Subtype.ext hEq))
      · have hcu_in : c_end u ∈ inaccClasses G c₀ iS := by simp only [c_end, huD, ↓reduceDIte]; exact (eB _).2
        rw [hEq] at hcu_in
        by_cases hwH : w ∈ ar.hs.Hcur
        · simp only [c_end, hwD, hwH, ↓reduceDIte] at hcu_in; exact (Finset.mem_sdiff.mp hcu_in).2 hHacc
        · simp only [c_end, hwD, hwH, ↓reduceDIte] at hcu_in
          have hwA : w ∈ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwD⟩
          exact (Finset.mem_sdiff.mp hcu_in).2 (Finset.mem_erase.mp (mem_otherAcc_iff.mp ((Finset.mem_union.mp hwA).resolve_right hwH))).2
    · by_cases hwD : w ∈ ar.hs.Dcur
      · have hcw_in : c_end w ∈ inaccClasses G c₀ iS := by simp only [c_end, hwD, ↓reduceDIte]; exact (eB _).2
        rw [← hEq] at hcw_in
        by_cases huH : u ∈ ar.hs.Hcur
        · simp only [c_end, huD, huH, ↓reduceDIte] at hcw_in; exact (Finset.mem_sdiff.mp hcw_in).2 hHacc
        · simp only [c_end, huD, huH, ↓reduceDIte] at hcw_in
          have huA : u ∈ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huD⟩
          exact (Finset.mem_sdiff.mp hcw_in).2 (Finset.mem_erase.mp (mem_otherAcc_iff.mp ((Finset.mem_union.mp huA).resolve_right huH))).2
      · by_cases huH : u ∈ ar.hs.Hcur
        · by_cases hwH : w ∈ ar.hs.Hcur
          · exact ar.hs.hH_indep u huH w hwH huw
          · simp only [c_end, huD, huH, hwD, hwH, ↓reduceDIte] at hEq
            have hwA : w ∈ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwD⟩
            exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp ((Finset.mem_union.mp hwA).resolve_right hwH))).1 hEq.symm
        · by_cases hwH : w ∈ ar.hs.Hcur
          · simp only [c_end, huD, huH, hwD, hwH, ↓reduceDIte] at hEq
            have huA : u ∈ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huD⟩
            exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp ((Finset.mem_union.mp huA).resolve_right huH))).1 hEq
          · simp only [c_end, huD, huH, hwD, hwH, ↓reduceDIte] at hEq
            exact hnear.2.1 u w huw hEq
  have hiS_ne_iL : iS ≠ iL_end := fun h => (Finset.mem_sdiff.mp (eB jL).2).2
    (by change iL_end ∈ accClasses G c₀ iS; rw [← h]; exact mem_accClasses_self G c₀ iS)
  have hc_near : IsNearColoring G r s c_end iS iL_end := by
    refine ⟨hiS_ne_iL, hc_prop, ?_, ?_, ?_⟩
    · by_cases hSH : iS = H
      · rw [hSH, hc_H, ar.hs.card_Hcur, ← hSH]; exact hnear.2.2.1
      · rw [hc_other iS (Finset.mem_erase.mpr ⟨hSH, mem_accClasses_self G c₀ iS⟩)]; exact hnear.2.2.1
    · rw [hc_inacc jL]; exact hjL_sz
    · intro k hkS hkL
      by_cases hkacc : k ∈ accClasses G c₀ iS
      · by_cases hkH : k = H
        · rw [hkH, hc_H, ar.hs.card_Hcur, ← hkH]
          exact hnear.2.2.2.2 k hkS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hmin.hfail)).2 (h ▸ hkacc))
        · rw [hc_other k (Finset.mem_erase.mpr ⟨hkH, hkacc⟩)]
          exact hnear.2.2.2.2 k hkS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hmin.hfail)).2 (h ▸ hkacc))
      · have hkin : k ∈ inaccClasses G c₀ iS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkacc⟩
        let j : Fin b := eB.symm ⟨k, hkin⟩
        have hkj : (eB j).1 = k := congrArg Subtype.val (eB.apply_symm_apply ⟨k, hkin⟩)
        rw [← hkj, hc_inacc j]
        exact hj_oth_sz j (fun h => hkL (by rw [← hkj, h]))
  have hacc_sub : accClasses G c₀ iS ⊆ accClasses G c_end iS := fun Y hY =>
    (mem_accClasses_iff G c_end iS Y).mpr (reachesIn_mono (Finset.subset_univ _) (ar.hs.acc_reach_iS hc_other hc_H Y hY))
  have hacc_eq : accClasses G c_end iS = accClasses G c₀ iS :=
    (Finset.eq_of_subset_of_card_le hacc_sub (hmax.2 c_end iS iL_end hc_near)).symm
  have hmax_end : HasMaxAccess G r s c_end iS iL_end :=
    ⟨hc_near, fun c' iS' iL' hc' => by
      have h1 := hmax.2 c' iS' iL' hc'
      unfold accCount at h1 ⊢; rw [hacc_eq]; exact h1⟩
  have hB_end : Bset G c_end iS = ar.hs.Dcur := by
    ext u; simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, inaccClasses, hacc_eq, Finset.mem_sdiff]
    by_cases huD : u ∈ ar.hs.Dcur
    · simp only [c_end, huD, ↓reduceDIte, iff_true]; exact (Finset.mem_sdiff.mp (eB _).2).2
    · simp only [huD, iff_false, not_not]
      by_cases huH : u ∈ ar.hs.Hcur
      · simp only [c_end, huD, huH, ↓reduceDIte]; exact hHacc
      · simp only [c_end, huD, huH, ↓reduceDIte]
        have huA : u ∈ ar.hs.Acur := by rw [ar.hs.Acur_eq_compl_Dcur]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huD⟩
        exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp ((Finset.mem_union.mp huA).resolve_right huH))).2
  exact ⟨c_end, iL_end, hc_near, hmax_end, hacc_eq, hc_other, hc_H, hB_end⟩

/-- Any exceptional biclique `Q_exc` of `ar.hs.Dcur` is DISJOINT from every earlier hard piece `rp.Q`
and MUST contain `ar.p_last`! -/
lemma ActiveRun.ordinary_stop_excBiclique_props (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hnear : IsNearColoring G r s c₀ iS iL)
    (hclean : IsClean G c₀ iS)
    (C_exc : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent)
    (hC_exc : IsExceptionalBicliqueAt (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C_exc.supp)) :
    let Q_exc := compFinset G ar.hs.Dcur C_exc
    (∀ rp ∈ ar.prev, Disjoint Q_exc rp.Q) ∧ ar.p_last ∈ Q_exc := by
  let b := inaccCount G c₀ iS
  let Q_exc := compFinset G ar.hs.Dcur C_exc
  have hdisj_prev : ∀ rp ∈ ar.prev, Disjoint Q_exc rp.Q := by
    intro rp hrp
    rcases ar.hprev_props rp hrp with ⟨_, hp_rp, _, hpu_rp, _, _, _, hR_sub, hR_conn, hdeg_rp, hsat_rp, hsep_rp⟩
    rw [Finset.disjoint_left]
    intro w hwQ hw_rp
    have hwD := compFinset_subset C_exc hwQ
    have hw_ne_unext : w ≠ rp.u_next := by
      intro hEq; subst hEq
      have h1 : rp.u_next ∈ ar.hs.InH := ar.hdep_chain.2.1 rp hrp
      have h2 : rp.u_next ∈ ar.hs.Acur := Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr h1)))
      rw [ar.hs.Acur_eq_compl_Dcur] at h2; exact (Finset.mem_sdiff.mp h2).2 hwD
    have hwR : w ∈ rp.Q.erase rp.u_next := Finset.mem_erase.mpr ⟨hw_ne_unext, hw_rp⟩
    have hp_in_R : rp.p_ins ∈ rp.Q.erase rp.u_next := Finset.mem_erase.mpr ⟨hpu_rp.ne, hp_rp⟩
    have hp_in_Q : rp.p_ins ∈ Q_exc := by
      rcases hR_conn ⟨w, Finset.mem_coe.mpr hwR⟩ ⟨rp.p_ins, Finset.mem_coe.mpr hp_in_R⟩ with ⟨q⟩
      have hwalk : ∀ {a b' : ↥(rp.Q.erase rp.u_next : Set V)},
          (G.induce (rp.Q.erase rp.u_next : Set V)).Walk a b' → a.1 ∈ Q_exc → b'.1 ∈ Q_exc := by
        intro a b' p'; induction p' with
        | nil => exact id
        | @cons a₁ a₂ _ h12 _ ih =>
          intro ha1; exact ih (compFinset_closed C_exc ha1 (Finset.mem_erase.mp (hR_sub (Finset.mem_coe.mp a₂.2))).2 h12)
      exact hwalk q hwQ
    have hp_tight := (ar.hs.exceptionalBiclique_props hmin.hadm.1 C_exc hC_exc hp_in_Q).1
    have hp_reg := (hsat_rp rp.p_ins hp_rp).1
    have hr := accCount_add_inaccCount G c₀ iS
    have hp_nadj_last : ¬ G.Adj rp.p_ins ar.p_last := by
      have h1 : rp.p_ins ∈ colorClass c₀ H := ar.hs.hOut_sub ((ar.hOut_eq rp.p_ins).mpr (Or.inr ⟨rp, hrp, rfl⟩))
      have h2 : ar.p_last ∈ colorClass c₀ H := ar.hs.hOut_sub ar.hp_last_Out
      exact fun hadj => hnear.2.1 rp.p_ins ar.p_last hadj ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have hsubN : N_in G ar.hs.Dcur rp.p_ins ⊆ N_in G (rp.Q.erase rp.u_next) rp.p_ins := by
      intro z hz; have h1 := mem_N_in.mp hz
      have hzne : z ≠ ar.p_last := fun h => hp_nadj_last (h ▸ h1.1)
      exact mem_N_in.mpr ⟨h1.1, hsep_rp rp.p_ins hp_in_R z (Finset.mem_erase.mpr ⟨hzne, h1.2⟩) h1.1⟩
    have hle := Finset.card_le_card hsubN
    change degIn G ar.hs.Dcur rp.p_ins ≤ degIn G (rp.Q.erase rp.u_next) rp.p_ins at hle
    unfold IsRegular at hp_reg; omega
  refine ⟨hdisj_prev, ?_⟩
  by_contra hp_not_Q
  -- Then `Q_exc ⊆ B₀ \ ar.hs.InH` and NO vertex of `Q_exc` sees `ar.hs.InH`, so `Q_exc` is a component of `G[B₀]`, contradicting `hclean`!
  have hQ_sub_B : Q_exc ⊆ Bset G c₀ iS \ ar.hs.InH := by
    intro w hwQ
    rcases Finset.mem_union.mp (compFinset_subset C_exc hwQ) with hB | hOut
    · exact hB
    · exfalso
      rcases (ar.hOut_eq w).mp hOut with rfl | ⟨rp, hrp, rfl⟩
      · exact hp_not_Q hwQ
      · exact Finset.disjoint_left.mp (hdisj_prev rp hrp) hwQ (ar.hprev_props rp hrp).2.1
  have hQ_miss_InH : ∀ w ∈ Q_exc, ∀ u ∈ ar.hs.InH, ¬ G.Adj w u := by
    intro w hwQ u huIn hadj
    by_cases huv : u = v
    · subst u
      -- `w ∈ B₀` meets `H₀` at some `h ∈ colorClass c₀ H`; `h` cannot be in `OutH` (else `h ∈ Q_exc`),
      -- and cannot be in `H₀ \ OutH` (else `{h, v} ⊆ N_in G hs.Hcur w`, contradicting `card = 1`!)!
      have hwB := (Finset.mem_sdiff.mp (hQ_sub_B hwQ)).1
      rcases Bset_meets_acc hwB he.hH_acc with ⟨h, hhH0, hwh⟩
      by_cases hhOut : h ∈ ar.hs.OutH
      · have hhD : h ∈ ar.hs.Dcur := Finset.mem_union.mpr (Or.inr hhOut)
        have hhQ : h ∈ Q_exc := compFinset_closed C_exc hwQ hhD hwh
        have hhB : h ∈ Bset G c₀ iS := (Finset.mem_sdiff.mp (hQ_sub_B hhQ)).1
        exact Finset.disjoint_left.mp (HelperState.disj_H0_B0 (G := G) he.hH_acc) hhH0 hhB
      · have hh_Hcur : h ∈ ar.hs.Hcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hhH0, hhOut⟩))
        have hv_Hcur : v ∈ ar.hs.Hcur := Finset.mem_union.mpr (Or.inr ar.hv_mem_In)
        have hhv_ne : h ≠ v := fun hEq =>
          Finset.disjoint_left.mp (HelperState.disj_H0_B0 (G := G) he.hH_acc) hhH0 (hEq ▸ ar.hs.hIn_sub ar.hv_mem_In)
        have hsub : ({h, v} : Finset V) ⊆ N_in G ar.hs.Hcur w :=
          Finset.insert_subset_iff.mpr ⟨mem_N_in.mpr ⟨hwh, hh_Hcur⟩, Finset.singleton_subset_iff.mpr (mem_N_in.mpr ⟨hadj, hv_Hcur⟩)⟩
        have hc2 := Finset.card_le_card hsub
        rw [Finset.card_pair hhv_ne] at hc2
        have h1 := (ar.hs.exceptionalBiclique_props hmin.hadm.1 C_exc hC_exc hwQ).2.2
        omega
    · rcases ar.hdep_chain.2.2 u huIn huv with ⟨rp, hrp, rfl⟩
      have hw_in_R := ar.hIn_prev_sep rp hrp w (hQ_sub_B hwQ) hadj.symm
      exact Finset.disjoint_left.mp (hdisj_prev rp hrp) hwQ (Finset.mem_erase.mp hw_in_R).2
  -- Pick a representative `w₀ ∈ Q_exc` and show its component `C_B` in `G[B₀]` has `C_B.supp ≃g C_exc.supp`!
  obtain ⟨w₀, hw₀Q⟩ := compFinset_nonempty C_exc
  have hw₀B : w₀ ∈ Bset G c₀ iS := (Finset.mem_sdiff.mp (hQ_sub_B hw₀Q)).1
  let C_B : (G.induce (Bset G c₀ iS : Set V)).ConnectedComponent :=
    (G.induce (Bset G c₀ iS : Set V)).connectedComponentMk ⟨w₀, Finset.mem_coe.mpr hw₀B⟩
  have hQ_isCompB : IsCompIn G (Bset G c₀ iS) Q_exc := by
    refine ⟨⟨w₀, hw₀Q⟩, fun w hw => (Finset.mem_sdiff.mp (hQ_sub_B hw)).1, (compFinset_isCompIn C_exc).2.2.1, ?_⟩
    intro u huQ w hwB hadj
    have hw_notIn : w ∉ ar.hs.InH := fun h => hQ_miss_InH u huQ w h hadj
    exact compFinset_closed C_exc huQ (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hwB, hw_notIn⟩))) hadj
  have hCB_eq : compFinset G (Bset G c₀ iS) C_B = Q_exc :=
    isCompIn_eq_of_mem (compFinset_isCompIn C_B) hQ_isCompB
      (mem_compFinset.mpr ⟨hw₀B, (ConnectedComponent.mem_supp_iff C_B _).mpr rfl⟩) hw₀Q
  let e_eq : G.induce (compFinset G (Bset G c₀ iS) C_B : Set V) ≃g G.induce (Q_exc : Set V) :=
    { toFun := fun z => ⟨z.1, hCB_eq ▸ z.2⟩
      invFun := fun z => ⟨z.1, hCB_eq.symm ▸ z.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have e_iso := ((compFinsetIso G (Bset G c₀ iS) C_B).symm.trans e_eq).trans (compFinsetIso G ar.hs.Dcur C_exc)
  rcases hC_exc with ⟨m, hodd, hm1, hmb, ⟨φ⟩⟩
  exact hclean C_B ⟨m, hodd, hm1, hmb, ⟨e_iso.trans φ⟩⟩

/-- **Section 8.4 Deletability of every intermediate insertion `rp.p_ins` (`rp ∈ ar.prev`)** at an ordinary stop! -/
theorem ActiveRun.ordinary_stop_intermediate_deletable (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    {rp : RunPiece V} (hrp : rp ∈ ar.prev) :
    EquitablyColorableFin (G.induce (ar.hs.Dcur.erase rp.p_ins : Set V)) (inaccCount G c₀ iS) := by
  let b := inaccCount G c₀ iS
  have hnear := hmax.1
  have hbr : b < r := by have := accCount_pos G c₀ iS; have := accCount_add_inaccCount G c₀ iS; omega
  have hcardD : Fintype.card ↥(ar.hs.Dcur : Set V) = b * s + 1 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    rw [ar.hs.card_Dcur]; exact (card_Aset_and_Bset hnear hmin.hfail).2
  have horeD : HasOreDegreeLe (G.induce (ar.hs.Dcur : Set V)) (2 * b) := ar.hs.ore_Dcur hmin.hadm.1
  have hbalD := ar.hs.balance_Dcur_of_no_hardComp hmin hnear hb2 hno
  rcases ar.hprev_props rp hrp with ⟨hQ_hard, hp_rp, hu_rp, hpu_rp, _, hp_ne_last, _, hR_sub, _, _, _, hsep_rp⟩
  have hp_in_R : rp.p_ins ∈ rp.Q.erase rp.u_next := Finset.mem_erase.mpr ⟨hpu_rp.ne, hp_rp⟩
  have hp_in_D : rp.p_ins ∈ ar.hs.Dcur := (Finset.mem_erase.mp (hR_sub hp_in_R)).2
  by_cases hexc : ∃ C_exc : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      IsExceptionalBicliqueAt b ((G.induce (ar.hs.Dcur : Set V)).induce C_exc.supp)
  · -- Case 2: An exceptional biclique `Q_exc` exists! Partition `Dcur.erase rp.p_ins` into `(S_part, Q_exc, S_rem)`!
    rcases hexc with ⟨C_exc, hC_exc⟩
    rcases ar.ordinary_stop_excBiclique_props hmin hnear hclean C_exc hC_exc with ⟨hdisj_all, hp_last_exc⟩
    let Q_exc := compFinset G ar.hs.Dcur C_exc
    have hdisj_rp : Disjoint Q_exc rp.Q := hdisj_all rp hrp
    have hp_not_exc : rp.p_ins ∉ Q_exc := fun h => Finset.disjoint_left.mp hdisj_rp h hp_rp
    let D_er : Finset V := ar.hs.Dcur.erase rp.p_ins
    let S_part_f : Finset V := (rp.Q.erase rp.u_next).erase rp.p_ins
    have hSpart_sub : S_part_f ⊆ D_er := fun z hz =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, (Finset.mem_erase.mp (hR_sub (Finset.mem_erase.mp hz).2)).2⟩
    have hQexc_sub : Q_exc ⊆ D_er := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => hp_not_exc (h ▸ hz), compFinset_subset C_exc hz⟩
    have hdisj_part_exc : Disjoint S_part_f Q_exc :=
      Finset.disjoint_left.mpr (fun z h1 h2 => Finset.disjoint_left.mp hdisj_rp h2 (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2)
    let S_rem_f : Finset V := D_er \ (S_part_f ∪ Q_exc)
    -- Lift the 3 Finsets to `Set ↥(D_er : Set V)`!
    let S_part : Set ↥(D_er : Set V) := {z | z.1 ∈ S_part_f}
    let S_bic : Set ↥(D_er : Set V) := {z | z.1 ∈ Q_exc}
    let S_rem : Set ↥(D_er : Set V) := {z | z.1 ∈ S_rem_f}
    -- Component closure of `S_part` inside `D_er`:
    have hsep_part : ∀ x y : ↥(D_er : Set V), (G.induce (D_er : Set V)).Adj x y → (x ∈ S_part ↔ y ∈ S_part) := by
      have hdir : ∀ x y : ↥(D_er : Set V), G.Adj x.1 y.1 → x.1 ∈ S_part_f → y.1 ∈ S_part_f := by
        intro x y hxy hx
        have hxR : x.1 ∈ rp.Q.erase rp.u_next := (Finset.mem_erase.mp hx).2
        have hyD : y.1 ∈ ar.hs.Dcur := (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).2
        have hy_ne_p : y.1 ≠ rp.p_ins := (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).1
        have hy_ne_last : y.1 ≠ ar.p_last := fun hEq => by
          have hxQexc : x.1 ∈ Q_exc := compFinset_closed C_exc (hEq ▸ hp_last_exc) (Finset.mem_erase.mp (hR_sub hxR)).2 hxy.symm
          exact Finset.disjoint_left.mp hdisj_rp hxQexc (Finset.mem_erase.mp hxR).2
        exact Finset.mem_erase.mpr ⟨hy_ne_p, hsep_rp x.1 hxR y.1 (Finset.mem_erase.mpr ⟨hy_ne_last, hyD⟩) hxy⟩
      intro x y hxy; exact ⟨hdir x y hxy, hdir y x hxy.symm⟩
    have hsep_bic : ∀ x y : ↥(D_er : Set V), (G.induce (D_er : Set V)).Adj x y → (x ∈ S_bic ↔ y ∈ S_bic) := by
      intro x y hxy
      exact ⟨fun hx => compFinset_closed C_exc hx (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).2 hxy,
        fun hy => compFinset_closed C_exc hy (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).2 hxy.symm⟩
    -- 1. Proper `b`-coloring of `S_part` via `hardComp_delete_two_part_coloring`!
    obtain ⟨t, cP0, i_short, hcP0_prop, hcP0_short, hcP0_oth⟩ :=
      hardComp_delete_two_part_coloring hb2 hQ_hard hp_rp hu_rp hpu_rp
    let ePart : ((G.induce (D_er : Set V)).induce S_part) ≃g G.induce (S_part_f : Set V) :=
      { toFun := fun z => ⟨z.1.1, Finset.mem_coe.mpr z.2⟩
        invFun := fun z => ⟨⟨z.1, Finset.mem_coe.mpr (hSpart_sub (Finset.mem_coe.mp z.2))⟩, Finset.mem_coe.mp z.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    have hpart_col : ∃ (cP : S_part → Fin b) (i_sh : Fin b),
        IsProper ((G.induce (D_er : Set V)).induce S_part) cP ∧ (colorClass cP i_sh).card + 1 = t ∧
        ∀ j, j ≠ i_sh → (colorClass cP j).card = t := by
      refine ⟨fun z => cP0 (ePart z), i_short, fun x y hxy => hcP0_prop (ePart x) (ePart y) hxy, ?_, fun j hj => ?_⟩
      · have hcard : (colorClass (fun z => cP0 (ePart z)) i_short).card = (colorClass cP0 i_short).card :=
          Finset.card_bij (fun z _ => ePart z)
            (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
            (fun _ _ _ _ h => ePart.injective h)
            (fun w hw => ⟨ePart.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; rw [RelIso.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩, RelIso.apply_symm_apply _ _⟩)
        rw [hcard]; exact hcP0_short
      · have hcard : (colorClass (fun z => cP0 (ePart z)) j).card = (colorClass cP0 j).card :=
          Finset.card_bij (fun z _ => ePart z)
            (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
            (fun _ _ _ _ h => ePart.injective h)
            (fun w hw => ⟨ePart.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; rw [RelIso.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩, RelIso.apply_symm_apply _ _⟩)
        rw [hcard]; exact hcP0_oth j hj
    -- 2. Exceptional biclique isomorphism on `S_bic`!
    let eBic : ((G.induce (D_er : Set V)).induce S_bic) ≃g ((G.induce (ar.hs.Dcur : Set V)).induce C_exc.supp) :=
      { toFun := fun z => (compFinsetIso G ar.hs.Dcur C_exc) ⟨z.1.1, Finset.mem_coe.mpr z.2⟩
        invFun := fun z => ⟨⟨((compFinsetIso G ar.hs.Dcur C_exc).symm z).1,
            Finset.mem_coe.mpr (hQexc_sub (Finset.mem_coe.mp ((compFinsetIso G ar.hs.Dcur C_exc).symm z).2))⟩,
            Finset.mem_coe.mp ((compFinsetIso G ar.hs.Dcur C_exc).symm z).2⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (congrArg (fun q : ↥(Q_exc : Set V) => q.1)
          (RelIso.symm_apply_apply (compFinsetIso G ar.hs.Dcur C_exc) ⟨z.1.1, Finset.mem_coe.mpr z.2⟩)))
        right_inv := fun z => RelIso.apply_symm_apply (compFinsetIso G ar.hs.Dcur C_exc) z
        map_rel_iff' := Iff.rfl }
    have hbic : IsExceptionalBicliqueAt b ((G.induce (D_er : Set V)).induce S_bic) := by
      rcases hC_exc with ⟨m, hodd, hm1, hmb, ⟨φ⟩⟩
      exact ⟨m, hodd, hm1, hmb, ⟨eBic.trans φ⟩⟩
    -- 3. `S_rem` has order `≡ 1 (mod b)`, Ore ≤ `2b`, and NO hard component → balances via `balance_nondivisible`!
    have hcard_Spart : S_part_f.card = b * t - 1 := by
      have hsum : ∑ j : Fin b, (colorClass cP0 j).card = S_part_f.card := by
        have hs1 := Finset.card_eq_sum_card_fiberwise (f := cP0) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ] at hs1
        simp only [Finset.coe_sort_coe, Fintype.card_coe] at hs1
        exact hs1.symm
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_short)]
      have hoth : ∑ j ∈ Finset.univ.erase i_short, (colorClass cP0 j).card = (b - 1) * t := by
        calc _ = ∑ _j ∈ Finset.univ.erase i_short, t := Finset.sum_congr rfl (fun j hj => hcP0_oth j (Finset.mem_erase.mp hj).1)
          _ = (b - 1) * t := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hoth]
      have ht1 : 1 ≤ t := by omega
      have hmul : (b - 1) * t + t = b * t := by
        calc (b - 1) * t + t = (b - 1) * t + 1 * t := by ring
          _ = (b - 1 + 1) * t := (Nat.add_mul (b - 1) 1 t).symm
          _ = b * t := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      omega
    have hcard_Qexc : Q_exc.card = 2 * b := by
      rcases hC_exc with ⟨m, _, hm1, hmb, ⟨φ⟩⟩
      have h1 := Fintype.card_congr ((compFinsetIso G ar.hs.Dcur C_exc).trans φ).toEquiv
      simp only [Fintype.card_sum, Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at h1
      dsimp only [b, Q_exc] at h1 ⊢; omega
    have hcard_Der : D_er.card = b * s := by
      have h1 := Finset.card_erase_add_one hp_in_D
      have h2 : ar.hs.Dcur.card = b * s + 1 := by rw [← Fintype.card_coe]; exact hcardD
      dsimp only [D_er]; omega
    have hcard_Srem : Fintype.card S_rem = S_rem_f.card := by
      refine (Fintype.card_congr
        { toFun := fun z : S_rem => (⟨z.1.1, Finset.mem_coe.mpr z.2⟩ : ↥(S_rem_f : Set V))
          invFun := fun z : ↥(S_rem_f : Set V) =>
            (⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp z.2)).1⟩, Finset.mem_coe.mp z.2⟩ : S_rem)
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }).trans (Fintype.card_coe S_rem_f)
    have hsub_union : S_part_f ∪ Q_exc ⊆ D_er := Finset.union_subset hSpart_sub hQexc_sub
    have hcard_Srem_mod : S_rem_f.card + (b * t - 1) + 2 * b = b * s := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub_union
      rw [Finset.card_union_of_disjoint hdisj_part_exc, hcard_Spart, hcard_Qexc, hcard_Der] at h1
      dsimp only [S_rem_f]; omega
    have ht1 : 1 ≤ t := by omega
    have hbt1 : 1 ≤ b * t := Nat.mul_pos (by omega) ht1
    have hSrem_mod : S_rem_f.card % b = 1 := by
      have h1 : S_rem_f.card + b * t + 2 * b = b * s + 1 := by omega
      have h2 : S_rem_f.card + b * (t + 2) = b * s + 1 := by linarith
      have h3 := congrArg (· % b) h2
      rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < b)] at h3
      exact h3
    have hSrem_ndvd : ¬ b ∣ Fintype.card S_rem := by
      rw [hcard_Srem]; rintro ⟨k, hk⟩; rw [hk, Nat.mul_mod_right] at hSrem_mod; omega
    -- Ore ≤ `2b` on `S_rem` (induced subgraph of `ar.hs.Dcur`!):
    have hore_Srem : HasOreDegreeLe ((G.induce (D_er : Set V)).induce S_rem) (2 * b) := by
      intro x y hxy
      have hdeg_le : ∀ z : S_rem, ((G.induce (D_er : Set V)).induce S_rem).degree z ≤
          (G.induce (ar.hs.Dcur : Set V)).degree ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.1.2)).2⟩ := by
        intro z
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn
          (fun w => ⟨w.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp w.1.2)).2⟩)
          (fun w hw => Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset (G.induce (ar.hs.Dcur : Set V)) _ _).mpr
            ((SimpleGraph.mem_neighborFinset ((G.induce (D_er : Set V)).induce S_rem) _ _).mp (Finset.mem_coe.mp hw))))
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
      have h1 := horeD ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp x.1.2)).2⟩
        ⟨y.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp y.1.2)).2⟩ hxy
      have hdx := hdeg_le x; have hdy := hdeg_le y; omega
    -- No hard component in `S_rem` (any component of `S_rem` is closed in `ar.hs.Dcur`, hence a component of `ar.hs.Dcur`!):
    have hno_Srem : ∀ C : ((G.induce (D_er : Set V)).induce S_rem).ConnectedComponent,
        ¬ IsHardComp b (((G.induce (D_er : Set V)).induce S_rem).induce C.supp) := by
      intro C hC
      obtain ⟨w₀, hw₀⟩ := C.exists_rep
      have hw₀D : w₀.1.1 ∈ ar.hs.Dcur := (Finset.mem_erase.mp (Finset.mem_coe.mp w₀.1.2)).2
      let C_D : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent :=
        (G.induce (ar.hs.Dcur : Set V)).connectedComponentMk ⟨w₀.1.1, Finset.mem_coe.mpr hw₀D⟩
      -- Show `S_rem_f` is closed under adjacency in `ar.hs.Dcur`!
      have hSrem_closed : ∀ u ∈ S_rem_f, ∀ w ∈ ar.hs.Dcur, G.Adj u w → w ∈ S_rem_f := by
        intro u hu w hwD hadj
        have huDer := (Finset.mem_sdiff.mp hu).1
        have hu_notU := (Finset.mem_sdiff.mp hu).2
        have hw_ne_p : w ≠ rp.p_ins := by
          intro hEq; subst hEq
          have hu_ne_last : u ≠ ar.p_last := fun h => hu_notU (Finset.mem_union.mpr (Or.inr (h ▸ hp_last_exc)))
          have huR := hsep_rp rp.p_ins hp_in_R u (Finset.mem_erase.mpr ⟨hu_ne_last, (Finset.mem_erase.mp huDer).2⟩) hadj.symm
          exact hu_notU (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huDer).1, huR⟩)))
        have hwDer : w ∈ D_er := Finset.mem_erase.mpr ⟨hw_ne_p, hwD⟩
        refine Finset.mem_sdiff.mpr ⟨hwDer, fun hwU => hu_notU ?_⟩
        rcases Finset.mem_union.mp hwU with hwP | hwE
        · exact Finset.mem_union.mpr (Or.inl ((hsep_part ⟨u, Finset.mem_coe.mpr huDer⟩ ⟨w, Finset.mem_coe.mpr hwDer⟩ hadj).mpr hwP))
        · exact Finset.mem_union.mpr (Or.inr ((hsep_bic ⟨u, Finset.mem_coe.mpr huDer⟩ ⟨w, Finset.mem_coe.mpr hwDer⟩ hadj).mpr hwE))
      -- Lift `C.supp ≃g C_D.supp`!
      have hcomp_eq : ∀ z : ↥(ar.hs.Dcur : Set V), z ∈ C_D.supp → z.1 ∈ S_rem_f := by
        intro z hz
        have hreach : (G.induce (ar.hs.Dcur : Set V)).Reachable ⟨w₀.1.1, Finset.mem_coe.mpr hw₀D⟩ z :=
          ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff C_D z).mp hz).symm
        rcases hreach with ⟨p⟩
        have hwalk : ∀ {a b' : ↥(ar.hs.Dcur : Set V)}, (G.induce (ar.hs.Dcur : Set V)).Walk a b' →
            a.1 ∈ S_rem_f → b'.1 ∈ S_rem_f := by
          intro a b' q; induction q with
          | nil => exact id
          | @cons a₁ a₂ _ h12 _ ih => intro ha1; exact ih (hSrem_closed a₁.1 ha1 a₂.1 (Finset.mem_coe.mp a₂.2) h12)
        exact hwalk p w₀.2
      let eC : (((G.induce (D_er : Set V)).induce S_rem).induce C.supp) ≃g
          ((G.induce (ar.hs.Dcur : Set V)).induce C_D.supp) :=
        { toFun := fun z => ⟨⟨z.1.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.1.1.2)).2⟩, by
            rw [ConnectedComponent.mem_supp_iff]
            have hreach : ((G.induce (D_er : Set V)).induce S_rem).Reachable z.1 w₀ :=
              ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff C z.1).mp z.2).trans hw₀.symm)
            rcases hreach with ⟨p⟩
            let hom : ((G.induce (D_er : Set V)).induce S_rem) →g (G.induce (ar.hs.Dcur : Set V)) :=
              { toFun := fun q => ⟨q.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp q.1.2)).2⟩
                map_rel' := id }
            exact ConnectedComponent.eq.mpr (p.map hom).reachable⟩
          invFun := fun z => ⟨⟨⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mp (hcomp_eq z.1 z.2)).1⟩, hcomp_eq z.1 z.2⟩, by
            rw [ConnectedComponent.mem_supp_iff]
            have hreach : (G.induce (ar.hs.Dcur : Set V)).Reachable ⟨w₀.1.1, Finset.mem_coe.mpr hw₀D⟩ z.1 :=
              ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff C_D z.1).mp z.2).symm
            rcases hreach with ⟨p⟩
            have hlift : ∀ {a b' : ↥(ar.hs.Dcur : Set V)}, (G.induce (ar.hs.Dcur : Set V)).Walk a b' →
                ∀ (ha : a.1 ∈ S_rem_f) (hb : b'.1 ∈ S_rem_f),
                  ((G.induce (D_er : Set V)).induce S_rem).Reachable
                    ⟨⟨a.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mp ha).1⟩, ha⟩
                    ⟨⟨b'.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mp hb).1⟩, hb⟩ := by
              intro a b' q; induction q with
              | nil => intro _ _; exact SimpleGraph.Reachable.refl _
              | @cons a₁ a₂ a₃ h12 q' ih =>
                intro ha1 ha3
                have ha2 := hSrem_closed a₁.1 ha1 a₂.1 (Finset.mem_coe.mp a₂.2) h12
                exact (show ((G.induce (D_er : Set V)).induce S_rem).Adj
                  ⟨⟨a₁.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mp ha1).1⟩, ha1⟩
                  ⟨⟨a₂.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mp ha2).1⟩, ha2⟩ from h12).reachable.trans (ih ha2 ha3)
            exact (ConnectedComponent.eq.mpr (hlift p w₀.2 (hcomp_eq z.1 z.2)).symm).trans hw₀⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := Iff.rfl }
      rcases hC with ⟨hb_eq, hodd⟩ | ⟨hb3, ⟨φ⟩⟩
      · exact hno C_D (Or.inl ⟨hb_eq, isOddCycleComp_of_iso eC hodd⟩)
      · exact hno C_D (Or.inr ⟨hb3, ⟨eC.symm.trans φ⟩⟩)
    obtain ⟨cR, hcR_prop, hcR_eq⟩ := balance_nondivisible hmin ((G.induce (D_er : Set V)).induce S_rem) hb2 hbr
      hore_Srem (no_hard_obstruction_of_no_hardComp hb2 hore_Srem hno_Srem) hSrem_ndvd
    let u := S_rem_f.card / b
    have hcard_Srem_eq : Fintype.card S_rem = b * u + 1 := by
      rw [hcard_Srem]; have := Nat.div_add_mod S_rem_f.card b; rw [hSrem_mod] at this
      dsimp only [u]; omega
    -- Extract the single long color `i_long` of size `u + 1` in `cR`!
    have hrem_col : ∃ (cR' : S_rem → Fin b) (i_long : Fin b),
        IsProper ((G.induce (D_er : Set V)).induce S_rem) cR' ∧ (colorClass cR' i_long).card = u + 1 ∧
        ∀ j, j ≠ i_long → (colorClass cR' j).card = u := by
      have hsum : ∑ j : Fin b, (colorClass cR j).card = b * u + 1 := by
        have hs1 := Finset.card_eq_sum_card_fiberwise (f := cR) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ, hcard_Srem_eq] at hs1; exact hs1.symm
      have hgt : ∃ iL0 : Fin b, u < (colorClass cR iL0).card := by
        by_contra hall; push Not at hall
        have hle := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hall j)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle; omega
      rcases hgt with ⟨iL0, hiL0_gt⟩
      have hiL0_le : (colorClass cR iL0).card ≤ u + 1 := by
        by_contra h2; push Not at h2
        have hge : ∀ j : Fin b, u + 1 ≤ (colorClass cR j).card := fun j => by
          have := hcR_eq iL0 j; change (colorClass cR iL0).card ≤ (colorClass cR j).card + 1 at this; omega
        have hsum_ge := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hge j)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge
        have : b * (u + 1) = b * u + b := by ring
        omega
      have hiL0_eq : (colorClass cR iL0).card = u + 1 := by omega
      refine ⟨cR, iL0, hcR_prop, hiL0_eq, fun j hj => ?_⟩
      have hlo : ∀ k : Fin b, u ≤ (colorClass cR k).card := fun k => by
        have := hcR_eq iL0 k; change (colorClass cR iL0).card ≤ (colorClass cR k).card + 1 at this; omega
      have hhi : (colorClass cR j).card ≤ u := by
        by_contra hbig; push Not at hbig
        have hsum_ge : (colorClass cR iL0).card + (colorClass cR j).card +
            ∑ k ∈ (Finset.univ.erase iL0).erase j, (colorClass cR k).card ≤ ∑ k : Fin b, (colorClass cR k).card := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iL0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]; omega
        have hrest := Finset.sum_le_sum (s := (Finset.univ.erase iL0).erase j) (fun k _ => hlo k)
        have hcard_er : ((Finset.univ.erase iL0).erase j).card = b - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
              Finset.card_erase_of_mem (Finset.mem_univ iL0), Finset.card_univ, Fintype.card_fin]; omega
        simp only [Finset.sum_const, hcard_er, smul_eq_mul] at hrest
        have : (b - 2) * u + (u + 1) + (u + 1) = b * u + 2 := by
          have h2 : (b - 2) * u + 2 * u = b * u := by rw [← Nat.add_mul, Nat.sub_add_cancel hb2]
          omega
        omega
      have := hlo j; omega
    exact balance_piece_biclique_remainder (G.induce (D_er : Set V)) hb2 S_part S_bic S_rem
      (fun z => by
        by_cases h1 : z.1 ∈ S_part_f
        · exact Or.inl h1
        · by_cases h2 : z.1 ∈ Q_exc
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp z.2, fun h => by
              rcases Finset.mem_union.mp h with ha | hb'
              · exact h1 ha
              · exact h2 hb'⟩)))
      (fun z h1 h2 => Finset.disjoint_left.mp hdisj_part_exc h1 h2)
      (fun z h1 h3 => (Finset.mem_sdiff.mp h3).2 (Finset.mem_union.mpr (Or.inl h1)))
      (fun z h2 h3 => (Finset.mem_sdiff.mp h3).2 (Finset.mem_union.mpr (Or.inr h2)))
      hsep_part hsep_bic (by convert hpart_col) hbic (by convert hrem_col)
  · -- Case 1: No exceptional biclique in `ar.hs.Dcur`, so `balance_delete_from_clean` applies directly!
    push Not at hexc
    have hcolD : (G.induce (ar.hs.Dcur : Set V)).Colorable b := by
      rcases hbalD with ⟨cD, hcD_prop, _⟩; exact ⟨Coloring.mk cD (fun hxy h => hcD_prop _ _ hxy h)⟩
    have hbal := balance_delete_from_clean hmin (G.induce (ar.hs.Dcur : Set V)) hb2 hbr hcardD horeD hcolD hexc ⟨rp.p_ins, Finset.mem_coe.mpr hp_in_D⟩
    let eDel : G.induce (ar.hs.Dcur.erase rp.p_ins : Set V) ≃g
        ((G.induce (ar.hs.Dcur : Set V)).induce {z : ↥(ar.hs.Dcur : Set V) | z ≠ ⟨rp.p_ins, Finset.mem_coe.mpr hp_in_D⟩}) :=
      { toFun := fun z => ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).2⟩,
          fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp z.2)).1 (congrArg Subtype.val h)⟩
        invFun := fun z => ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), Finset.mem_coe.mp z.1.2⟩)⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact equitablyColorableFin_of_iso_cast' eDel hbal

/-- **Site-level degree and zero-cost bounds at an ordinary stop**!
For every `x ∈ colorClass c₀ X`:
1. If `x` sees any intermediate insertion `rp.p_ins` (`rp ∈ ar.prev`), then `degIn G ar.hs.Dcur x ≤ b + 1` (hence `f x (d₁ x) = 0`)!
2. If `¬ G.Adj ar.p_last x` and `x` misses all `rp.p_ins`, then `d₁ x ≤ d₀ x - (if G.Adj v x then 1 else 0)`.
3. If `G.Adj ar.p_last x` and `x` misses all `rp.p_ins`, then `d₁ x ≤ d₀ x + (if G.Adj v x then 0 else 1)`. -/
lemma ActiveRun.ordinary_stop_site_bounds (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    {c_end : V → Fin r} {iL_end : Fin r}
    (hc_near : IsNearColoring G r s c_end iS iL_end)
    (hacc_eq : accClasses G c_end iS = accClasses G c₀ iS)
    (hc_other : ∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y)
    (hB_end : Bset G c_end iS = ar.hs.Dcur)
    (hX_term_end : IsTerminal G c_end iS X)
    (ha2 : 2 ≤ accCount G c₀ iS) (hvB : v ∈ Bset G c₀ iS) :
    (∀ rp ∈ ar.prev, ∀ x ∈ colorClass c₀ X, G.Adj rp.p_ins x → degIn G ar.hs.Dcur x ≤ inaccCount G c₀ iS + 1) ∧
    (∀ x ∈ colorClass c₀ X, (∀ rp ∈ ar.prev, ¬ G.Adj rp.p_ins x) →
      (¬ G.Adj ar.p_last x →
        (G.Adj v x → degIn G ar.hs.Dcur x + 1 ≤ degIn G (Bset G c₀ iS) x) ∧
        (¬ G.Adj v x → degIn G ar.hs.Dcur x ≤ degIn G (Bset G c₀ iS) x)) ∧
      (G.Adj ar.p_last x →
        (G.Adj v x → degIn G ar.hs.Dcur x ≤ degIn G (Bset G c₀ iS) x) ∧
        (¬ G.Adj v x → degIn G ar.hs.Dcur x ≤ degIn G (Bset G c₀ iS) x + 1))) := by
  let b := inaccCount G c₀ iS
  have hXacc : X ∈ accClasses G c₀ iS := hacc_eq ▸ hX_term_end.1
  have hXH : X ≠ H := he.hH_ne_X.symm
  have hX_eq : colorClass c_end X = colorClass c₀ X := hc_other X (Finset.mem_erase.mpr ⟨hXH, hXacc⟩)
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hXH, hXacc⟩
  have hpart1 : ∀ rp ∈ ar.prev, ∀ x ∈ colorClass c₀ X, G.Adj rp.p_ins x → degIn G ar.hs.Dcur x ≤ b + 1 := by
    intro rp hrp x hxX hadj
    rcases ar.hprev_props rp hrp with ⟨_, hp_rp, _, hpu_rp, _, _, _, hR_sub, _, _, hsat_rp, _⟩
    have hp_reg : IsRegular G r rp.p_ins := (hsat_rp rp.p_ins hp_rp).1
    have hp_solo_X_card : (N_in G (colorClass c₀ X) rp.p_ins).card = 1 := (hsat_rp rp.p_ins hp_rp).2 X hX_er
    have hp_solo_X : N_in G (colorClass c_end X) rp.p_ins = {x} := by
      rw [hX_eq]
      rcases Finset.card_eq_one.mp hp_solo_X_card with ⟨q, hq⟩
      have hxN : x ∈ N_in G (colorClass c₀ X) rp.p_ins := mem_N_in.mpr ⟨hadj, hxX⟩
      rw [hq] at hxN ⊢; rw [Finset.mem_singleton.mp hxN]
    have hp_in_D : rp.p_ins ∈ ar.hs.Dcur := (Finset.mem_erase.mp (hR_sub (Finset.mem_erase.mpr ⟨hpu_rp.ne, hp_rp⟩))).2
    have hp_del := ar.ordinary_stop_intermediate_deletable hmin hmax hb2 hclean hno hrp
    -- Apply `TermState.solo_immovable` at `c_end`!
    let st_end := TermState.ofBase hc_near hX_term_end.1
    have hD_end : st_end.D = ar.hs.Dcur := (TermState.D_ofBase hc_near hX_term_end.1).trans hB_end
    have hX_st : st_end.Xset = colorClass c_end X := rfl
    have htarg_end : IsTargetClass G c_end iS X := Or.inr ⟨by unfold accCount; rw [hacc_eq]; exact ha2, hX_term_end⟩
    have hdel_st : st_end.IsDeletable rp.p_ins := ⟨hD_end.symm ▸ hp_in_D, by
      let eD : G.induce (st_end.D.erase rp.p_ins : Set V) ≃g G.induce (ar.hs.Dcur.erase rp.p_ins : Set V) :=
        { toFun := fun z => ⟨z.1, hD_end ▸ z.2⟩
          invFun := fun z => ⟨z.1, hD_end.symm ▸ z.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      have hb_eq : inaccCount G c_end iS = b := by unfold inaccCount inaccClasses; rw [hacc_eq]; rfl
      rw [hb_eq]; exact equitablyColorableFin_of_iso eD hp_del⟩
    have hsolo_st : st_end.IsSolo rp.p_ins x := ⟨hD_end.symm ▸ hp_in_D, by change x ∈ colorClass c_end X; rw [hX_eq]; exact hxX, hp_solo_X⟩
    have hx_immov := st_end.solo_immovable hc_near hmin.hfail htarg_end hdel_st hsolo_st
    -- Hence `x` meets EVERY `Y ∈ (accClasses G c_end iS).erase X`, and `G.degree x ≤ r` (adjacent to regular `rp.p_ins`)!
    have hx_meets_all : ∀ Y ∈ (accClasses G c_end iS).erase X, 1 ≤ (N_in G (colorClass c_end Y) x).card := by
      intro Y hY
      by_contra h0; push Not at h0
      have hemp : N_in G (colorClass c_end Y) x = ∅ := Finset.card_eq_zero.mp (by omega)
      refine hx_immov ⟨hX_term_end.2.1, by change x ∈ colorClass c_end X; rw [hX_eq]; exact hxX, Y, hY, fun z hz hadj => ?_⟩
      have : z ∈ N_in G (colorClass c_end Y) x := mem_N_in.mpr ⟨hadj, hz⟩
      rw [hemp] at this; exact Finset.notMem_empty z this
    have hdx_le : G.degree x ≤ r := by have := hmin.hadm.1 rp.p_ins x hadj; unfold IsRegular at hp_reg; omega
    have hdisj_acc : Set.PairwiseDisjoint (((accClasses G c_end iS).erase X) : Set (Fin r))
        (fun Y => N_in G (colorClass c_end Y) x) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    have hdisj_AB : Disjoint (((accClasses G c_end iS).erase X).biUnion (fun Y => N_in G (colorClass c_end Y) x))
        (N_in G (Bset G c_end iS) x) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
        ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ (Finset.mem_erase.mp hY).2)
    have hsubN : ((accClasses G c_end iS).erase X).biUnion (fun Y => N_in G (colorClass c_end Y) x) ∪
        N_in G (Bset G c_end iS) x ⊆ G.neighborFinset x := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp hqY).1
      · exact (G.mem_neighborFinset x q).mpr (mem_N_in.mp h2).1
    have hc := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_acc,
      SimpleGraph.card_neighborFinset_eq_degree, hB_end] at hc
    have hsum_ge : accCount G c₀ iS - 1 ≤ ∑ Y ∈ (accClasses G c_end iS).erase X, (N_in G (colorClass c_end Y) x).card := by
      have her : ((accClasses G c_end iS).erase X).card = accCount G c₀ iS - 1 := by
        rw [hacc_eq, Finset.card_erase_of_mem hXacc]; rfl
      calc accCount G c₀ iS - 1 = ∑ _Y ∈ (accClasses G c_end iS).erase X, 1 := by simp [her]
        _ ≤ _ := Finset.sum_le_sum hx_meets_all
    have hr := accCount_add_inaccCount G c₀ iS
    unfold degIn; omega
  refine ⟨hpart1, fun x _ hmiss_prev => ?_⟩
  -- For `x` missing every `rp.p_ins`, `N_in G ar.hs.Dcur x ⊆ (N_in G B₀ x \ {v}) ∪ (if G.Adj ar.p_last x then {ar.p_last} else ∅)`!
  have hsub_base : N_in G ar.hs.Dcur x ⊆
      (if G.Adj ar.p_last x then insert ar.p_last ((N_in G (Bset G c₀ iS) x).erase v)
       else (N_in G (Bset G c₀ iS) x).erase v) := by
    intro w hw
    have h1 := mem_N_in.mp hw
    rcases Finset.mem_union.mp h1.2 with hB | hOut
    · have hwB := (Finset.mem_sdiff.mp hB).1
      have hw_nev : w ≠ v := fun h => (Finset.mem_sdiff.mp hB).2 (h ▸ ar.hv_mem_In)
      have hmem_er : w ∈ (N_in G (Bset G c₀ iS) x).erase v := Finset.mem_erase.mpr ⟨hw_nev, mem_N_in.mpr ⟨h1.1, hwB⟩⟩
      split_ifs
      · exact Finset.mem_insert.mpr (Or.inr hmem_er)
      · exact hmem_er
    · rcases (ar.hOut_eq w).mp hOut with rfl | ⟨rp, hrp, rfl⟩
      · have hadj : G.Adj ar.p_last x := h1.1.symm
        simp only [hadj, ↓reduceIte]; exact Finset.mem_insert_self _ _
      · exact False.elim (hmiss_prev rp hrp h1.1.symm)
  have hcard_le := Finset.card_le_card hsub_base
  constructor
  · intro hmiss_last
    simp only [hmiss_last, ↓reduceIte] at hcard_le
    constructor
    · intro hvx
      have hvN : v ∈ N_in G (Bset G c₀ iS) x := mem_N_in.mpr ⟨hvx.symm, hvB⟩
      have h1 := Finset.card_erase_add_one hvN
      unfold degIn; omega
    · intro _
      have h1 := Finset.card_erase_le (s := N_in G (Bset G c₀ iS) x) (a := v)
      unfold degIn; omega
  · intro hhit_last
    simp only [hhit_last, ↓reduceIte] at hcard_le
    have hins := Finset.card_insert_le ar.p_last ((N_in G (Bset G c₀ iS) x).erase v)
    constructor
    · intro hvx
      have hvN : v ∈ N_in G (Bset G c₀ iS) x := mem_N_in.mpr ⟨hvx.symm, hvB⟩
      have h1 := Finset.card_erase_add_one hvN
      unfold degIn; omega
    · intro _
      have h1 := Finset.card_erase_le (s := N_in G (Bset G c₀ iS) x) (a := v)
      unfold degIn; omega

/-- **Section 8.4 Main Theorem (Avoid-generalized)**: at an ordinary stop of a run from a root `v`
with strictly positive loss (`0 < λ(v)`) under a clean minimizer `(c₀, iL)` of `Phi G f · iS X` in
a `CleanFamilyAvoid G r s iS X v_f_opt P`:
1. Either `2 ≤ (N_in G X₀ ar.p_last).card`, OR `v_f_opt = some v_f` with `G.Adj ar.p_last v_f`
   and `ar.p_last` is solo in `X₀` at a large vertex `x₀`;
2. The final payer graph `G[ar.hs.Dcur]` is CLEAN (no exceptional biclique component)! -/
theorem ActiveRun.ordinary_stop_props_avoid (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP₀ : P c₀ iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hvB : v ∈ Bset G c₀ iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c₀ iS) f)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c₀ iS X ≤ Phi G f c' iS X)
    (hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    (hv_pos : 0 < ∑ x ∈ N_in G (colorClass c₀ X) v,
      (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)))
    (hP_end : ∀ c_end iL_end, IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar.hs.Hcur → Bset G c_end iS = ar.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X)
    (hvf_info : ∀ v_f, v_f_opt = some v_f →
      v_f ∈ Bset G c₀ iS ∧ 2 ≤ (N_in G (colorClass c₀ X) v_f).card ∧ v_f ∉ ar.hs.InH) :
    (2 ≤ (N_in G (colorClass c₀ X) ar.p_last).card ∨
      ∃ v_f, v_f_opt = some v_f ∧ G.Adj ar.p_last v_f ∧
        ∃ x₀ ∈ colorClass c₀ X, N_in G (colorClass c₀ X) ar.p_last = {x₀} ∧ IsLarge G r x₀) ∧
    ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsExceptionalBicliqueAt (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp) := by
  let b := inaccCount G c₀ iS
  have hmax := (hfam.valid c₀ iL hP₀).1
  have hnear := hmax.1
  obtain ⟨c_end, iL_end, hc_near, hc_max, hacc_eq, hc_other, hc_H, hB_end⟩ :=
    ar.extend_ordinary_stop hmin hmax hb2 hno
  obtain ⟨hP_end_c, hX_term_end⟩ := hP_end c_end iL_end hc_near hc_other hc_H hB_end
  have hXacc : X ∈ accClasses G c₀ iS := hacc_eq ▸ hX_term_end.1
  have hXH : X ≠ H := he.hH_ne_X.symm
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := Finset.mem_erase.mpr ⟨hXH, hXacc⟩
  have hX_eq : colorClass c_end X = colorClass c₀ X := hc_other X hX_er
  have hb_end : inaccCount G c_end iS = b := by unfold inaccCount inaccClasses; rw [hacc_eq]; rfl
  rcases ar.ordinary_stop_site_bounds hmin hmax hb2 hclean hno hc_near hacc_eq hc_other hB_end hX_term_end ha2 hvB with
    ⟨hzero_prev, hdeg_other⟩
  have h2_or : 2 ≤ (N_in G (colorClass c₀ X) ar.p_last).card ∨
      ∃ v_f, v_f_opt = some v_f ∧ G.Adj ar.p_last v_f ∧
        ∃ x₀ ∈ colorClass c₀ X, N_in G (colorClass c₀ X) ar.p_last = {x₀} ∧ IsLarge G r x₀ := by
    by_cases h2 : 2 ≤ (N_in G (colorClass c₀ X) ar.p_last).card
    · exact Or.inl h2
    · have hp_D : ar.p_last ∈ ar.hs.Dcur := Finset.mem_union.mpr (Or.inr ar.hp_last_Out)
      rcases ar.hs.hD_meets_other ar.p_last hp_D X hX_er with ⟨x₀, hx₀X, hpx₀⟩
      have hcard1 : (N_in G (colorClass c₀ X) ar.p_last).card = 1 := by
        have hge1 : 1 ≤ (N_in G (colorClass c₀ X) ar.p_last).card := Finset.card_pos.mpr ⟨x₀, mem_N_in.mpr ⟨hpx₀, hx₀X⟩⟩
        omega
      have hsolo_X : N_in G (colorClass c₀ X) ar.p_last = {x₀} := by
        rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq⟩
        have hmem : x₀ ∈ N_in G (colorClass c₀ X) ar.p_last := mem_N_in.mpr ⟨hpx₀, hx₀X⟩
        rw [hq] at hmem ⊢; rw [Finset.mem_singleton.mp hmem]
      by_cases hbad : ∃ v_f, v_f_opt = some v_f ∧ G.Adj ar.p_last v_f ∧ IsLarge G r x₀
      · rcases hbad with ⟨v_f, hvf_eq, hadj, hx₀_lg⟩
        exact Or.inr ⟨v_f, hvf_eq, hadj, x₀, hx₀X, hsolo_X, hx₀_lg⟩
      · exfalso
        push Not at hbad
        have hex_cmp : ∃ c_cmp iL_cmp, P c_cmp iL_cmp ∧
            Phi G f c_cmp iS X ≤ ∑ y ∈ (colorClass c₀ X).erase x₀, f y (degIn G ar.hs.Dcur y) := by
          let st_end := TermState.ofBase hc_near hX_term_end.1
          have hD_end : st_end.D = ar.hs.Dcur := (TermState.D_ofBase hc_near hX_term_end.1).trans hB_end
          have htarg_end : IsTargetClass G c_end iS X := Or.inr ⟨by unfold accCount; rw [hacc_eq]; exact ha2, hX_term_end⟩
          have hp_del_st : st_end.IsDeletable ar.p_last := ⟨hD_end.symm ▸ hp_D, by
            let eD : G.induce (st_end.D.erase ar.p_last : Set V) ≃g G.induce (ar.hs.Dcur.erase ar.p_last : Set V) :=
              { toFun := fun z => ⟨z.1, hD_end ▸ z.2⟩
                invFun := fun z => ⟨z.1, hD_end.symm ▸ z.2⟩
                left_inv := fun _ => Subtype.ext rfl
                right_inv := fun _ => Subtype.ext rfl
                map_rel_iff' := Iff.rfl }
            rw [hb_end]; exact equitablyColorableFin_of_iso eD ar.hdel_p_last⟩
          have hsolo_st : st_end.IsSolo ar.p_last x₀ :=
            ⟨hD_end.symm ▸ hp_D, by change x₀ ∈ colorClass c_end X; rw [hX_eq]; exact hx₀X,
             by change N_in G (colorClass c_end X) ar.p_last = {x₀}; rw [hX_eq]; exact hsolo_X⟩
          by_cases hx₀_lg : IsLarge G r x₀
          · have hp_nl : ¬ IsLarge G r ar.p_last := by
              have := hmin.hadm.1 ar.p_last x₀ hpx₀; unfold IsLarge at hx₀_lg ⊢; omega
            let cs₀ := CleanState.ofBase hc_near hX_term_end.1
            let cs₁ := cs₀.step hmin hc_max (hb_end.symm ▸ hb2) htarg_end (hB_end.symm ▸ hp_D) hp_nl hp_del_st hsolo_st (hX_eq.symm ▸ hx₀X)
            have hno_hard1 : ∀ C : (G.induce (cs₁.st.D : Set V)).ConnectedComponent,
                ¬ IsHardComp (inaccCount G c_end iS) ((G.induce (cs₁.st.D : Set V)).induce C.supp) := by
              intro C hC
              have hD1 : cs₁.st.D = insert x₀ (cs₀.st.D.erase ar.p_last) :=
                cs₀.st.D_swap hc_max hmin.hfail hmin.hadm.1 htarg_end hp_del_st hsolo_st
                  (cs₀.st.degIn_D_le_two_mul_b hmin hc_max (hb_end.symm ▸ hb2) htarg_end hp_del_st hsolo_st)
              have hx₀_in_D1 : x₀ ∈ cs₁.st.D := by rw [hD1]; exact Finset.mem_insert_self _ _
              have hx₀_not_er : x₀ ∉ cs₀.st.D.erase ar.p_last := fun h =>
                (cs₀.st.mem_D_iff.mp (Finset.mem_erase.mp h).2).1 hsolo_st.2.1
              let eDel1 : ((G.induce (cs₁.st.D : Set V)).induce {u | u ≠ ⟨x₀, hx₀_in_D1⟩}) ≃g
                  G.induce (cs₀.st.D.erase ar.p_last : Set V) :=
                { toFun := fun u => ⟨u.1.1, by
                    let v₀ : V := u.1.1
                    have hu : v₀ ∈ cs₁.st.D := Finset.mem_coe.mp u.1.2
                    rw [hD1] at hu
                    exact (Finset.mem_insert.mp hu).resolve_left (fun h => u.2 (Subtype.ext h))⟩
                  invFun := fun u => ⟨⟨u.1, by rw [hD1]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp u.2))⟩,
                    fun h => by
                      have hux : u.1 = x₀ := congrArg Subtype.val h
                      exact hx₀_not_er (hux ▸ Finset.mem_coe.mp u.2)⟩
                  left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
                  right_inv := fun _ => Subtype.ext rfl
                  map_rel_iff' := Iff.rfl }
              have hdel_x₀ : EquitablyColorableFin ((G.induce (cs₁.st.D : Set V)).induce {u | u ≠ ⟨x₀, hx₀_in_D1⟩})
                  (inaccCount G c_end iS) := equitablyColorableFin_of_iso eDel1 hp_del_st.2
              have hcard_D1 : Fintype.card ↥(cs₁.st.D : Set V) = inaccCount G c_end iS * s + 1 := by
                simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact cs₁.st.card_D hc_near hmin.hfail hX_term_end.1
              have hx₀_in_C : (⟨x₀, hx₀_in_D1⟩ : ↥(cs₁.st.D : Set V)) ∈ C.supp :=
                (hardComp_contains_and_deletable (hb_end.symm ▸ hb2) C hC ⟨x₀, hx₀_in_D1⟩ (by convert hdel_x₀) hcard_D1).1
              have hreg := (cs₁.st.hardComp_in_D_props hmin.hadm.1 (hb_end.symm ▸ hb2) hX_term_end.1 C hC hx₀_in_C).1
              dsimp only at hreg; unfold IsRegular at hreg; unfold IsLarge at hx₀_lg; omega
            have hbal1 := cs₁.st.balance_D_of_no_hardComp hmin hc_near (hb_end.symm ▸ hb2) hX_term_end.1 hno_hard1
            rcases hbal1 with ⟨fD1, hfD1_prop, hfD1_eq⟩
            obtain ⟨c_sw, iL_sw, hc_sw_near, _, _, _, hc_sw_X, hc_sw_oth, hB_sw, _⟩ :=
              cs₁.st.extend_near hc_max hmin.hfail htarg_end fD1 hfD1_prop hfD1_eq
            have hmem_InX : ∀ u ∈ colorClass c_sw X \ colorClass c_end X, u ∈ cs₁.InX := by
              intro u hu
              rw [hc_sw_X, cs₁.hX_eq] at hu
              rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hu).1 with h1 | h2
              · exact False.elim ((Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp h1).1)
              · exact h2
            have hexch : IsCleanExchangeAvoid G iS X v_f_opt c_end c_sw := by
              refine ⟨⟨hc_sw_oth, fun m hm hmov => ?_, fun u hu => ?_⟩, fun v_f hvf_eq u hu hadj => ?_⟩
              · rw [hc_sw_X, cs₁.hX_eq]
                exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hm, fun h => cs₁.hOut_immov m h hmov⟩))
              · have hu_in := hmem_InX u hu
                exact ⟨cs₁.hIn_sub hu_in, cs₁.hIn_nonlarge u hu_in, cs₁.hIn_miss_mov u hu_in⟩
              · have hu_in := hmem_InX u hu
                have hu_eq : u = ar.p_last := by
                  simpa [cs₁, CleanState.step, cs₀, CleanState.ofBase] using hu_in
                exact hbad v_f hvf_eq (hu_eq ▸ hadj) hx₀_lg
            have hP_sw : P c_sw iL_sw := hfam.closed c_end iL_end c_sw iL_sw hP_end_c hc_sw_near hexch
            refine ⟨c_sw, iL_sw, hP_sw, ?_⟩
            unfold Phi; rw [hc_sw_X, hB_sw]
            have hX1_eq : cs₁.st.Xset = insert ar.p_last ((colorClass c₀ X).erase x₀) := by
              rw [cs₁.hX_eq, hX_eq]; ext u
              simp only [cs₁, CleanState.step, cs₀, CleanState.ofBase, Finset.mem_union, Finset.mem_sdiff,
                Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_erase]
              tauto
            rw [hX1_eq, Finset.sum_insert (fun h =>
              (Finset.mem_erase.mp hX_er).1 ((Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2.symm.trans
                (Finset.mem_filter.mp (ar.hs.hOut_sub ar.hp_last_Out)).2))]
            have hp_zero : f ar.p_last (degIn G cs₁.st.D ar.p_last) = 0 := by
              have hle := cs₁.degIn_D_le_b_add_one hX_term_end.1 (Finset.mem_insert_self ar.p_last _)
              rw [hb_end] at hle; exact hf.2.2 ar.p_last _ hle
            rw [hp_zero, zero_add]
            refine le_of_eq (Finset.sum_congr rfl (fun y hy => ?_))
            have hy_sdiff : y ∈ colorClass c_end X \ cs₁.OutX := by
              rw [hX_eq]; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hy).2, by
                simp [cs₁, CleanState.step, cs₀, CleanState.ofBase, (Finset.mem_erase.mp hy).1]⟩
            rw [cs₁.hdeg_surv y hy_sdiff, hB_end]
          · have hx₀_immov := st_end.solo_immovable hc_near hmin.hfail htarg_end hp_del_st hsolo_st
            have hx₀_meets_all : ∀ Y ∈ (accClasses G c_end iS).erase X, 1 ≤ (N_in G (colorClass c_end Y) x₀).card := by
              intro Y hY; by_contra h0; push Not at h0
              have hemp : N_in G (colorClass c_end Y) x₀ = ∅ := Finset.card_eq_zero.mp (by omega)
              refine hx₀_immov ⟨hX_term_end.2.1, by change x₀ ∈ colorClass c_end X; rw [hX_eq]; exact hx₀X, Y, hY, fun z hz hadj => ?_⟩
              have : z ∈ N_in G (colorClass c_end Y) x₀ := mem_N_in.mpr ⟨hadj, hz⟩
              rw [hemp] at this; exact Finset.notMem_empty z this
            have hdx₀_le : G.degree x₀ ≤ r := by unfold IsLarge at hx₀_lg; omega
            have hdisj_acc : Set.PairwiseDisjoint (((accClasses G c_end iS).erase X) : Set (Fin r))
                (fun Y => N_in G (colorClass c_end Y) x₀) := by
              intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
            have hdisj_AB : Disjoint (((accClasses G c_end iS).erase X).biUnion (fun Y => N_in G (colorClass c_end Y) x₀))
                (N_in G (Bset G c_end iS) x₀) := by
              rw [Finset.disjoint_left]; intro q h1 h2
              rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
                ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ (Finset.mem_erase.mp hY).2)
            have hsubN : ((accClasses G c_end iS).erase X).biUnion (fun Y => N_in G (colorClass c_end Y) x₀) ∪
                N_in G (Bset G c_end iS) x₀ ⊆ G.neighborFinset x₀ := by
              intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
              · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset x₀ q).mpr (mem_N_in.mp hqY).1
              · exact (G.mem_neighborFinset x₀ q).mpr (mem_N_in.mp h2).1
            have hc := Finset.card_le_card hsubN
            rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_acc,
              SimpleGraph.card_neighborFinset_eq_degree, hB_end] at hc
            have hsum_ge : accCount G c₀ iS - 1 ≤ ∑ Y ∈ (accClasses G c_end iS).erase X, (N_in G (colorClass c_end Y) x₀).card := by
              have her : ((accClasses G c_end iS).erase X).card = accCount G c₀ iS - 1 := by
                rw [hacc_eq, Finset.card_erase_of_mem hXacc]; rfl
              calc accCount G c₀ iS - 1 = ∑ _Y ∈ (accClasses G c_end iS).erase X, 1 := by simp [her]
                _ ≤ _ := Finset.sum_le_sum hx₀_meets_all
            have hr := accCount_add_inaccCount G c₀ iS
            have hdeg_le : degIn G ar.hs.Dcur x₀ ≤ b + 1 := by unfold degIn; omega
            refine ⟨c_end, iL_end, hP_end_c, ?_⟩
            unfold Phi; rw [hX_eq, hB_end, ← Finset.add_sum_erase _ _ hx₀X, hf.2.2 x₀ _ hdeg_le, zero_add]
        rcases hex_cmp with ⟨c_cmp, iL_cmp, hP_cmp, hphi_cmp⟩
        have hphi_ge := hmin_phi c_cmp iL_cmp hP_cmp
        have hterm : ∀ x ∈ colorClass c₀ X,
            (if x = x₀ then (0 : ℚ) else f x (degIn G ar.hs.Dcur x)) +
            (if x ∈ N_in G (colorClass c₀ X) v then
              f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1) else 0) ≤
            f x (degIn G (Bset G c₀ iS) x) := by
          intro x hxX
          by_cases hx0 : x = x₀
          · subst hx0; simp only [↓reduceIte, zero_add]
            split_ifs
            · linarith [hf.1 x (degIn G (Bset G c₀ iS) x - 1)]
            · exact hf.1 x _
          · simp only [hx0, ↓reduceIte]
            have hmiss_last : ¬ G.Adj ar.p_last x := fun hadj => by
              have hmem : x ∈ N_in G (colorClass c₀ X) ar.p_last := mem_N_in.mpr ⟨hadj, hxX⟩
              rw [hsolo_X] at hmem; exact hx0 (Finset.mem_singleton.mp hmem)
            by_cases hhit_prev : ∃ rp ∈ ar.prev, G.Adj rp.p_ins x
            · rcases hhit_prev with ⟨rp, hrp, hadj⟩
              rw [hf.2.2 x _ (hzero_prev rp hrp x hxX hadj), zero_add]
              split_ifs
              · linarith [hf.1 x (degIn G (Bset G c₀ iS) x - 1)]
              · exact hf.1 x _
            · push Not at hhit_prev
              have hbd := (hdeg_other x hxX hhit_prev).1 hmiss_last
              by_cases hvx : x ∈ N_in G (colorClass c₀ X) v
              · simp only [hvx, ↓reduceIte]
                have hle := hbd.1 (mem_N_in.mp hvx).1
                have hmon := hf.2.1 x (degIn G ar.hs.Dcur x) (degIn G (Bset G c₀ iS) x - 1) (by omega)
                linarith
              · simp only [hvx, ↓reduceIte, add_zero]
                have hnv : ¬ G.Adj v x := fun hadj => hvx (mem_N_in.mpr ⟨hadj, hxX⟩)
                exact hf.2.1 x _ _ (hbd.2 hnv)
        have hsum_le := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib] at hsum_le
        have hsum1 : ∑ x ∈ colorClass c₀ X, (if x = x₀ then (0 : ℚ) else f x (degIn G ar.hs.Dcur x)) =
            ∑ y ∈ (colorClass c₀ X).erase x₀, f y (degIn G ar.hs.Dcur y) := by
          rw [← Finset.add_sum_erase _ _ hx₀X]; simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl (fun y hy => by simp [(Finset.mem_erase.mp hy).1])
        have hsum2 : ∑ x ∈ colorClass c₀ X, (if x ∈ N_in G (colorClass c₀ X) v then
              f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1) else 0) =
            ∑ x ∈ N_in G (colorClass c₀ X) v,
              (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)) := by
          rw [← Finset.sum_filter]
          congr 1; ext x; simp only [Finset.mem_filter, mem_N_in]; tauto
        rw [hsum1, hsum2] at hsum_le
        change ∑ x ∈ colorClass c₀ X, f x (degIn G (Bset G c₀ iS) x) ≤ Phi G f c_cmp iS X at hphi_ge
        linarith
  refine ⟨h2_or, fun C_exc hC_exc => ?_⟩
  have hp_in_exc := (ar.ordinary_stop_excBiclique_props hmin hnear hclean C_exc hC_exc).2
  rcases h2_or with h2 | ⟨v_f, hvf_eq, hadj, _⟩
  · have h1 := (ar.hs.exceptionalBiclique_props hmin.hadm.1 C_exc hC_exc hp_in_exc).2.1 X hX_er
    omega
  · rcases hvf_info v_f hvf_eq with ⟨hvf_B, hvf_X2, hvf_notIn⟩
    have hvf_D : v_f ∈ ar.hs.Dcur := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hvf_B, hvf_notIn⟩))
    have hvf_in_exc : v_f ∈ compFinset G ar.hs.Dcur C_exc :=
      compFinset_closed C_exc hp_in_exc hvf_D hadj
    have h1 := (ar.hs.exceptionalBiclique_props hmin.hadm.1 C_exc hC_exc hvf_in_exc).2.1 X hX_er
    omega

/-- **Section 8.4 Main Theorem (`ordinary_stop_props`)**: at an ordinary stop of a run from a root `v`
with strictly positive loss (`0 < λ(v)`) under a clean minimizer `(c₀, iL)` of `Phi G f · iS X` in `P`:
1. The final insertion `ar.p_last` has AT LEAST TWO target contacts (`2 ≤ (N_in G X₀ ar.p_last).card`),
2. The final payer graph `G[ar.hs.Dcur]` is CLEAN (no exceptional biclique component)! -/
theorem ActiveRun.ordinary_stop_props (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (hfam : CleanFamily G r s iS X P) (hP₀ : P c₀ iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hvB : v ∈ Bset G c₀ iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c₀ iS) f)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c₀ iS X ≤ Phi G f c' iS X)
    (hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    (hv_pos : 0 < ∑ x ∈ N_in G (colorClass c₀ X) v,
      (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)))
    (hP_end : ∀ c_end iL_end, IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar.hs.Hcur → Bset G c_end iS = ar.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X) :
    2 ≤ (N_in G (colorClass c₀ X) ar.p_last).card ∧
    ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsExceptionalBicliqueAt (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp) := by
  rcases ar.ordinary_stop_props_avoid hmin hfam.toAvoid hP₀ hb2 ha2 hclean hvB hf hmin_phi hno hv_pos hP_end
      (fun _ h => by simp at h) with ⟨h1 | ⟨_, h, _⟩, hclean'⟩
  · exact ⟨h1, hclean'⟩
  · simp at h

/-- Avoid-generalized version of `ordinary_stop_cost_ineq_subset` for `CleanFamilyAvoid`. -/
theorem ActiveRun.ordinary_stop_cost_ineq_subset_avoid (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP₀ : P c₀ iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hvB : v ∈ Bset G c₀ iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c₀ iS) f)
    (hconv : ∀ x d, 1 ≤ d → f x d - f x (d - 1) ≤ f x (d + 1) - f x d)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c₀ iS X ≤ Phi G f c' iS X)
    (hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    (hP_end : ∀ c_end iL_end, IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar.hs.Hcur → Bset G c_end iS = ar.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X)
    (S_gain : Finset V) (hS_sub : S_gain ⊆ N_in G (colorClass c₀ X) ar.p_last)
    (hS_zero : ∀ x ∈ N_in G (colorClass c₀ X) ar.p_last, x ∉ S_gain → f x (degIn G ar.hs.Dcur x) = 0) :
    ∑ x ∈ N_in G (colorClass c₀ X) v,
      (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)) ≤
    ∑ x ∈ S_gain,
      (f x (degIn G (Bset G c₀ iS) x + 1) - f x (degIn G (Bset G c₀ iS) x)) := by
  have hmax := (hfam.valid c₀ iL hP₀).1
  obtain ⟨c_end, iL_end, hc_near, _, hacc_eq, hc_other, hc_H, hB_end⟩ :=
    ar.extend_ordinary_stop hmin hmax hb2 hno
  obtain ⟨hP_end_c, hX_term_end⟩ := hP_end c_end iL_end hc_near hc_other hc_H hB_end
  have hXacc : X ∈ accClasses G c₀ iS := hacc_eq ▸ hX_term_end.1
  have hXH : X ≠ H := he.hH_ne_X.symm
  have hX_eq : colorClass c_end X = colorClass c₀ X := hc_other X (Finset.mem_erase.mpr ⟨hXH, hXacc⟩)
  rcases ar.ordinary_stop_site_bounds hmin hmax hb2 hclean hno hc_near hacc_eq hc_other hB_end hX_term_end ha2 hvB with
    ⟨hzero_prev, hdeg_other⟩
  have hphi_le : Phi G f c₀ iS X ≤ Phi G f c_end iS X := hmin_phi c_end iL_end hP_end_c
  unfold Phi at hphi_le; rw [hX_eq, hB_end] at hphi_le
  have hterm : ∀ x ∈ colorClass c₀ X,
      (if x ∈ N_in G (colorClass c₀ X) v then
        f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1) else 0) -
      (if x ∈ S_gain then
        f x (degIn G (Bset G c₀ iS) x + 1) - f x (degIn G (Bset G c₀ iS) x) else 0) ≤
      f x (degIn G (Bset G c₀ iS) x) - f x (degIn G ar.hs.Dcur x) := by
    intro x hxX
    have hzero_case : f x (degIn G ar.hs.Dcur x) = 0 →
        (if x ∈ N_in G (colorClass c₀ X) v then
          f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1) else 0) -
        (if x ∈ S_gain then
          f x (degIn G (Bset G c₀ iS) x + 1) - f x (degIn G (Bset G c₀ iS) x) else 0) ≤
        f x (degIn G (Bset G c₀ iS) x) - f x (degIn G ar.hs.Dcur x) := by
      intro hz; rw [hz, sub_zero]
      have h1 : (if x ∈ N_in G (colorClass c₀ X) v then
          f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1) else 0) ≤
          f x (degIn G (Bset G c₀ iS) x) := by
        split_ifs
        · linarith [hf.1 x (degIn G (Bset G c₀ iS) x - 1)]
        · exact hf.1 x _
      have h2 : 0 ≤ (if x ∈ S_gain then
          f x (degIn G (Bset G c₀ iS) x + 1) - f x (degIn G (Bset G c₀ iS) x) else 0) := by
        split_ifs
        · linarith [hf.2.1 x (degIn G (Bset G c₀ iS) x) (degIn G (Bset G c₀ iS) x + 1) (by omega)]
        · exact le_refl 0
      linarith
    by_cases hhit_prev : ∃ rp ∈ ar.prev, G.Adj rp.p_ins x
    · rcases hhit_prev with ⟨rp, hrp, hadj⟩
      exact hzero_case (hf.2.2 x _ (hzero_prev rp hrp x hxX hadj))
    · push Not at hhit_prev
      have hbd := hdeg_other x hxX hhit_prev
      by_cases hxS : x ∈ S_gain
      · have hpx : G.Adj ar.p_last x := (mem_N_in.mp (hS_sub hxS)).1
        simp only [hxS, ↓reduceIte]
        by_cases hvx : x ∈ N_in G (colorClass c₀ X) v
        · simp only [hvx, ↓reduceIte]
          have hd1 : 1 ≤ degIn G (Bset G c₀ iS) x :=
            Finset.card_pos.mpr ⟨v, mem_N_in.mpr ⟨(mem_N_in.mp hvx).1.symm, hvB⟩⟩
          have hc1 := hconv x (degIn G (Bset G c₀ iS) x) hd1
          have hmon := hf.2.1 x _ _ ((hbd.2 hpx).1 (mem_N_in.mp hvx).1)
          linarith
        · simp only [hvx, ↓reduceIte, zero_sub]
          have hnv : ¬ G.Adj v x := fun h => hvx (mem_N_in.mpr ⟨h, hxX⟩)
          have hmon := hf.2.1 x _ _ ((hbd.2 hpx).2 hnv)
          linarith
      · simp only [hxS, ↓reduceIte, sub_zero]
        by_cases hpx : G.Adj ar.p_last x
        · have hz := hS_zero x (mem_N_in.mpr ⟨hpx, hxX⟩) hxS
          simpa [hxS] using hzero_case hz
        · by_cases hvx : x ∈ N_in G (colorClass c₀ X) v
          · simp only [hvx, ↓reduceIte]
            have hle := (hbd.1 hpx).1 (mem_N_in.mp hvx).1
            have hmon := hf.2.1 x (degIn G ar.hs.Dcur x) (degIn G (Bset G c₀ iS) x - 1) (by omega)
            linarith
          · simp only [hvx, ↓reduceIte]
            have hnv : ¬ G.Adj v x := fun h => hvx (mem_N_in.mpr ⟨h, hxX⟩)
            have hmon := hf.2.1 x _ _ ((hbd.1 hpx).2 hnv)
            linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_le
  have hsum_v : ∑ x ∈ colorClass c₀ X, (if x ∈ N_in G (colorClass c₀ X) v then
        f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1) else 0) =
      ∑ x ∈ N_in G (colorClass c₀ X) v,
        (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)) := by
    rw [← Finset.sum_filter]; congr 1; ext x; simp only [Finset.mem_filter, mem_N_in]; tauto
  have hsum_S : ∑ x ∈ colorClass c₀ X, (if x ∈ S_gain then
        f x (degIn G (Bset G c₀ iS) x + 1) - f x (degIn G (Bset G c₀ iS) x) else 0) =
      ∑ x ∈ S_gain, (f x (degIn G (Bset G c₀ iS) x + 1) - f x (degIn G (Bset G c₀ iS) x)) := by
    rw [← Finset.sum_filter]; congr 1; ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hxS; exact (mem_N_in.mp (hS_sub hxS)).2
  rw [hsum_v, hsum_S] at hsum_le
  linarith

/-- **Parameterized Ordinary-Stop Cost Inequality (eq. (11) for any convex `f` and gain set `S_gain`)**:
Whenever `S_gain ⊆ N_in G (colorClass c₀ X) ar.p_last` contains every neighbor of `ar.p_last` in `X`
whose final cost `f x (degIn G ar.hs.Dcur x)` is nonzero, we have:
`∑_{x ∈ N_X(v)} (f_x(d₀) - f_x(d₀ - 1)) ≤ ∑_{x ∈ S_gain} (f_x(d₀ + 1) - f_x(d₀))`! -/
theorem ActiveRun.ordinary_stop_cost_ineq_subset (ar : ActiveRun G c₀ iS X H v he)
    (hmin : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (hfam : CleanFamily G r s iS X P) (hP₀ : P c₀ iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    (hvB : v ∈ Bset G c₀ iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c₀ iS) f)
    (hconv : ∀ x d, 1 ≤ d → f x d - f x (d - 1) ≤ f x (d + 1) - f x d)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c₀ iS X ≤ Phi G f c' iS X)
    (hno : ∀ C : (G.induce (ar.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar.hs.Dcur : Set V)).induce C.supp))
    (hP_end : ∀ c_end iL_end, IsNearColoring G r s c_end iS iL_end →
      (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
      colorClass c_end H = ar.hs.Hcur → Bset G c_end iS = ar.hs.Dcur →
      P c_end iL_end ∧ IsTerminal G c_end iS X)
    (S_gain : Finset V) (hS_sub : S_gain ⊆ N_in G (colorClass c₀ X) ar.p_last)
    (hS_zero : ∀ x ∈ N_in G (colorClass c₀ X) ar.p_last, x ∉ S_gain → f x (degIn G ar.hs.Dcur x) = 0) :
    ∑ x ∈ N_in G (colorClass c₀ X) v,
      (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)) ≤
    ∑ x ∈ S_gain,
      (f x (degIn G (Bset G c₀ iS) x + 1) - f x (degIn G (Bset G c₀ iS) x)) :=
  ar.ordinary_stop_cost_ineq_subset_avoid hmin hfam.toAvoid hP₀ hb2 ha2 hclean hvB hf hconv
    hmin_phi hno hP_end S_gain hS_sub hS_zero

end OrdinaryStopSection

end KKOre
