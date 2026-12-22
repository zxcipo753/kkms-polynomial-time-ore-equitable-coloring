module

public import KKMS.Insertion

@[expose] public section

/-! Read the next payer palette from a stopped insertion. A trace of
these observations inherits the short-class capacity bound directly
from the computed prefixes. -/

namespace KKMS.Insertion

open SimpleGraph Finset FixedPhase

variable {n r s b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {V : Finset (Fin n)}

def request (V : Finset (Fin n)) (s : ℕ) : Result n r → Option ℕ
  | .done _ => none
  | .paused built _ f =>
    ((List.finRange r).find? (fun i => decide ((colorClassOn V f i).card + 1 = s))).map
      (fun i => (colors (graphOfEdgeList built) V f i).card)

lemma subgraph {built tl : Edges n} (he : (edgesInList G V).reverse = tl.reverse ++ built) :
    ∀ x y, (graphOfEdgeList built).Adj x y → G.Adj x y := by
  have hsub (x y : Fin n) (h : (x,y) ∈ built) : G.Adj x y := by
    have ht : (x,y) ∈ (edgesInList G V).reverse := by
      rw [he]
      exact List.mem_append.mpr (Or.inr h)
    exact (edge_rows G V _ (List.mem_reverse.mp ht)).2.2
  intro x y h
  exact h.2.elim (hsub x y) (fun e => (hsub y x e).symm)

theorem prefix_spec (hr : 3 ≤ r) (hs : 1 ≤ s) (hc : V.card = r * s)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hk : ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q) :
    let out := (run G V s hr).1
    (request V s out = none ↔ ∃ g, out = .done g ∧ IsEqualOn G V r g) ∧
      ∀ b, request V s out = some b →
        1 ≤ b ∧ b < r ∧ b * s + 1 ≤ r * (s - 1) ∧ r ≠ 4 ∧ (r = 5 → b ≤ 3) := by
  have ho : HasOreOn G V (2 * r) := fun x hx y hy _ =>
    (Nat.add_le_add (hd x hx) (hd y hy)).trans (by omega)
  have hp := (run_spec G hr hs hc ho hk).2
  dsimp only
  cases he : (run G V s hr).1 with
  | done g =>
    rw [he] at hp
    exact ⟨iff_of_true rfl ⟨g,rfl,hp⟩, fun _ e => by cases e⟩
  | paused built tl f =>
    rw [he] at hp
    obtain ⟨hes,⟨i,j,hn,hpend⟩,hmiss⟩ := hp
    let H := graphOfEdgeList built
    have hd' (x) (hx : x ∈ V) : degIn H V x ≤ r :=
      (degIn_mono_graph (subgraph G hes) V x).trans (hd x hx)
    obtain ⟨h4,h5⟩ := hpend hd'
    have hroute : shift H V f i j = none := (route_eq H hn).symm.trans hmiss
    have hcap := capacity H hn hroute hd'
    have hj : j ∈ colors H V f i := mem_sdiff.mpr ⟨mem_univ _,(shift_spec H hn).1.mp hroute⟩
    have hpos := card_pos.mpr (show (accessibleClasses H V r f i).Nonempty from
      ⟨i,(accessibleClasses_spec H V r f i).1⟩)
    have heq : (colors H V f i).card = r - (accessibleClasses H V r f i).card := by
      rw [colors,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    rw [request,(labels H hn).1,Option.map_some]
    refine ⟨iff_of_false (Option.some_ne_none _) (by rintro ⟨g,hg,_⟩; cases hg),?_⟩
    intro t ht
    cases ht
    refine ⟨card_pos.mpr ⟨j,hj⟩,?_,hcap,h4,?_⟩
    · have := i.isLt
      change (colors H V f i).card < r
      omega
    · intro h
      subst h
      have := h5 rfl
      unfold H at heq
      change (colors (graphOfEdgeList built) V f i).card ≤ 3
      omega

theorem four_complete (hs : 1 ≤ s) (hc : V.card = 4 * s)
    (hd : ∀ x ∈ V, degIn G V x ≤ 4) (hk : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q) :
    let out := run G V s (by decide : 3 ≤ 4)
    (∃ g, out.1 = .done g ∧ IsEqualOn G V 4 g) ∧ out.2 ≤ 8 * V.card := by
  have ht := prefix_spec G (by decide : 3 ≤ 4) hs hc hd hk
  have ho : HasOreOn G V (2 * 4) := fun x hx y hy _ => by
    have := hd x hx; have := hd y hy; omega
  refine ⟨ht.1.mp ?_,(run_spec G (by decide) hs hc ho hk).1.trans ?_⟩
  · cases he : request V s (run G V s (by decide : 3 ≤ 4)).1 with
    | none => rfl
    | some t => exact ((ht.2 t he).2.2.2.1 rfl).elim
  · rw [mul_comm 8]
    exact Nat.mul_le_mul_left _ (min_le_right _ _)

/-- Each link is witnessed by an insertion run with the indicated output.
There is no work, branching or capacity premise. -/
inductive Trace (S R : ℕ) : ℕ → ℕ → Prop
  | root (hr : 1 ≤ R) : Trace S R 0 R
  | step {d k j m a : ℕ} (prev : Trace S R d k)
      (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (W : Finset (Fin m))
      (hk : 3 ≤ k) (ha : 1 ≤ a) (haS : a ≤ S) (hc : W.card = k * a)
      (hd : ∀ x ∈ W, degIn H W x ≤ k) (hf : ∀ Q ⊆ W, Q.card = k → ¬ IsCliqueIn H Q)
      (he : request W a (run H W a hk).1 = some j) :
      Trace S R (d + 1) j

theorem trace_bound {S R d : ℕ} (h : Trace S R d b) :
    1 ≤ b ∧ b + d ≤ R ∧ b * S ^ d ≤ R * (S - 1) ^ d := by
  induction h with
  | root hr => exact ⟨hr, by simp, by simp⟩
  | @step d k j m a _ H _ W hk ha haS hc hd hf he ih =>
    obtain ⟨hj,hjk,hcap,_,_⟩ := (prefix_spec H hk ha hc hd hf).2 j he
    refine ⟨hj,by omega,?_⟩
    calc j * S ^ (d + 1) = j * S * S ^ d := by rw [pow_succ]; ring
         _ ≤ k * (S - 1) * S ^ d :=
           Nat.mul_le_mul_right _ (FixedSchedule.contraction ha haS hcap)
         _ = k * S ^ d * (S - 1) := by ring
         _ ≤ R * (S - 1) ^ d * (S - 1) := Nat.mul_le_mul_right _ ih.2.2
         _ = _ := by rw [pow_succ,mul_assoc]

lemma trace_prefix {S R d : ℕ} (h : Trace S R d b) (t : ℕ) (ht : t ≤ d) :
    ∃ j, Trace S R t j := by
  induction h with
  | root hr =>
    rw [show t = 0 by omega]
    exact ⟨_,.root hr⟩
  | @step d k j m a prev H _inst W hk ha haS hc hd hf he ih =>
    by_cases hl : t ≤ d
    · exact ih hl
    rw [show t = d + 1 by omega]
    exact ⟨j,.step prev H W hk ha haS hc hd hf he⟩

theorem trace_depth {S R d q : ℕ} (h : Trace S R d b) (hs : 1 ≤ S) (hq : R < 2 ^ q) :
    d < S * q := by
  by_contra he
  obtain ⟨_,hp⟩ := trace_prefix h (S*q) (le_of_not_gt he)
  obtain ⟨hj,_,hc⟩ := trace_bound hp
  exact (Nat.not_lt.mpr ((Nat.le_mul_of_pos_left _ hj).trans hc)) (FixedSchedule.cutoff hs hq)

end KKMS.Insertion
