module

public import KKOre.Basic
public import KKOre.Hole
public import Mathlib.Logic.Relation

/-!
# Move Digraph, Accessible Classes, Terminal Classes, and Dominator Tree (Sections 2.1–2.2)

Implements:
- Move arcs (`MoveArc`), witnesses (`IsWitness`), restricted reachability (`ReachesIn`)
- Simple path extraction (`exists_simple_path_of_reachesIn`) and path shifting (`shift_simple_path`)
- Accessible and inaccessible color classes (`accClasses`, `inaccClasses`, `Aset`, `Bset`)
- Basic structural invariants eq. (1) (`access`):
  `|A| + 1 = a * s`, `|B| = b * s + 1`, `d_A(v) ≥ a` for `v ∈ B`, `HasOreDegreeLe (G.induce B) (2 * b)`
- Maximum-access near colorings (`HasMaxAccess`, `exists_maxAccess_nearColoring`)
- Terminal classes (`IsTerminal`), movable vertices (`IsMovable`), exporting (`export_movable`)
- Dominator tree (`StrictlyDominates`, linear order of dominators, `domParent`, `IsBottomParent`,
  children arc confinement, outside reachability, `nonterminal_dominates_ge_minChildren`)
- Rooted in-tree of shortest paths (`exists_inTree`)
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate

namespace KKOre

section MoveDigraph
open Classical

/-- `v` witnesses the directed move arc `i → j` in coloring `c`: `i ≠ j`, `c v = i`,
and `v` has no neighbor in color class `j`. -/
def IsWitness {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (i j : Fin r) (v : V) : Prop :=
  i ≠ j ∧ c v = i ∧ Misses G (colorClass c j) v

/-- There is a move arc `i → j` in coloring `c`. -/
def MoveArc {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (i j : Fin r) : Prop :=
  ∃ v : V, IsWitness G c i j v

/-- Restricted single-step move arc within an allowed set of colors `allowed`. -/
def MoveStepIn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (allowed : Finset (Fin r)) (i j : Fin r) : Prop :=
  i ∈ allowed ∧ j ∈ allowed ∧ MoveArc G c i j

/-- Reachability from `u` to `v` in the move digraph using only colors in `allowed`. -/
def ReachesIn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (allowed : Finset (Fin r)) (u v : Fin r) : Prop :=
  u ∈ allowed ∧ Relation.ReflTransGen (MoveStepIn G c allowed) u v

/-- Unrestricted reachability in the move digraph. -/
def Reaches {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (u v : Fin r) : Prop :=
  ReachesIn G c Finset.univ u v

lemma reachesIn_refl {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {allowed : Finset (Fin r)} {u : Fin r} (hu : u ∈ allowed) :
    ReachesIn G c allowed u u :=
  ⟨hu, Relation.ReflTransGen.refl⟩

lemma reachesIn_trans {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {allowed : Finset (Fin r)} {u v w : Fin r}
    (h1 : ReachesIn G c allowed u v) (h2 : ReachesIn G c allowed v w) :
    ReachesIn G c allowed u w :=
  ⟨h1.1, h1.2.trans h2.2⟩

lemma reachesIn_step {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {allowed : Finset (Fin r)} {u v : Fin r}
    (hu : u ∈ allowed) (hv : v ∈ allowed) (harc : MoveArc G c u v) :
    ReachesIn G c allowed u v :=
  ⟨hu, Relation.ReflTransGen.single ⟨hu, hv, harc⟩⟩

lemma reachesIn_mono {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {S₁ S₂ : Finset (Fin r)} (hsub : S₁ ⊆ S₂) {u v : Fin r}
    (h : ReachesIn G c S₁ u v) : ReachesIn G c S₂ u v := by
  rcases h with ⟨hu, hrt⟩
  refine ⟨hsub hu, ?_⟩
  induction hrt with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

lemma reachesIn_end_mem {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {allowed : Finset (Fin r)} {u v : Fin r}
    (h : ReachesIn G c allowed u v) : v ∈ allowed := by
  rcases h with ⟨hu, hrt⟩
  induction hrt with
  | refl => exact hu
  | tail _ hstep _ => exact hstep.2.1

/-- A simple directed path in `allowed` from `u` to `v`. -/
def IsSimpleMovePath {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (allowed : Finset (Fin r)) (u v : Fin r) (p : List (Fin r)) : Prop :=
  p.Nodup ∧ (∀ x ∈ p, x ∈ allowed) ∧ p.head? = some u ∧ p.getLast? = some v ∧
    p.IsChain (MoveArc G c)

/-- A valid chain in `allowed` from `u` to `v` yields `ReachesIn`. -/
lemma reachesIn_of_chain {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {allowed : Finset (Fin r)} {p : List (Fin r)} {u v : Fin r}
    (hmem : ∀ x ∈ p, x ∈ allowed) (hhead : p.head? = some u) (hlast : p.getLast? = some v)
    (hchain : p.IsChain (MoveArc G c)) : ReachesIn G c allowed u v := by
  induction p generalizing u with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact reachesIn_refl (hmem a (by simp))
    | cons b rest =>
      have hab : MoveArc G c a b := (List.isChain_cons_cons.mp hchain).1
      have hchain_t : (b :: rest).IsChain (MoveArc G c) := (List.isChain_cons_cons.mp hchain).2
      have hlast_t : (b :: rest).getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hlast
      have h1 : ReachesIn G c allowed a b :=
        reachesIn_step (hmem a (by simp)) (hmem b (by simp)) hab
      have h2 : ReachesIn G c allowed b v :=
        ih (fun x hx => hmem x (List.mem_cons_of_mem a hx)) rfl hlast_t hchain_t
      exact reachesIn_trans h1 h2

/-- Every `ReachesIn` relation is witnessed by a simple directed path `IsSimpleMovePath`. -/
lemma exists_simple_path_of_reachesIn {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {allowed : Finset (Fin r)} {u v : Fin r}
    (h : ReachesIn G c allowed u v) :
    ∃ p : List (Fin r), IsSimpleMovePath G c allowed u v p := by
  have hex_chain : ∃ p : List (Fin r),
      (∀ x ∈ p, x ∈ allowed) ∧ p.head? = some u ∧ p.getLast? = some v ∧ p.IsChain (MoveArc G c) := by
    rcases h with ⟨hu, hrt⟩
    induction hrt with
    | refl =>
      exact ⟨[u], by simp [hu], rfl, rfl, List.isChain_singleton _⟩
    | @tail b d _ hbd ih =>
      rcases ih with ⟨p, hp_mem, hp_head, hp_last, hp_chain⟩
      refine ⟨p ++ [d], ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hp_mem x h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hbd.2.1
      · cases p with
        | nil => simp at hp_head
        | cons a t => simpa using hp_head
      · simp
      · cases p with
        | nil => simp at hp_last
        | cons a t =>
          rw [List.isChain_append]
          refine ⟨hp_chain, List.isChain_singleton _, ?_⟩
          intro x hx y hy
          rw [hp_last] at hx
          simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
          subst hx; subst hy
          exact hbd.2.2
  let P (k : ℕ) : Prop := ∃ p : List (Fin r), p.length = k ∧
    (∀ x ∈ p, x ∈ allowed) ∧ p.head? = some u ∧ p.getLast? = some v ∧ p.IsChain (MoveArc G c)
  have hexP : ∃ k, P k := by
    rcases hex_chain with ⟨p, h1, h2, h3, h4⟩
    exact ⟨p.length, p, rfl, h1, h2, h3, h4⟩
  let k := Nat.find hexP
  rcases Nat.find_spec hexP with ⟨p, hp_len, hp_mem, hp_head, hp_last, hp_chain⟩
  refine ⟨p, ?_, hp_mem, hp_head, hp_last, hp_chain⟩
  by_contra hnot
  rw [List.nodup_iff_injective_get] at hnot
  have hex_dup : ∃ i j : Fin p.length, p.get i = p.get j ∧ i ≠ j := by
    by_contra hnone
    apply hnot
    intro i j hij
    by_contra hne
    exact hnone ⟨i, j, hij, hne⟩
  rcases hex_dup with ⟨i, j, hij_eq, hij_ne⟩
  wlog hlt : i.val < j.val generalizing i j
  · have hgt : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
      omega
    exact this j i hij_eq.symm hij_ne.symm hgt
  let q := p.take (i.val + 1) ++ p.drop (j.val + 1)
  have hi_lt : i.val < p.length := i.isLt
  have hj_lt : j.val < p.length := j.isLt
  have hq_lt : q.length < k := by
    have h1 : (p.take (i.val + 1)).length = i.val + 1 := List.length_take_of_le (by omega)
    have h2 : (p.drop (j.val + 1)).length = p.length - (j.val + 1) := List.length_drop
    rw [List.length_append, h1, h2]
    omega
  have hq_mem : ∀ x ∈ q, x ∈ allowed := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hp_mem x (List.mem_of_mem_take h1)
    · exact hp_mem x (List.mem_of_mem_drop h2)
  have hq_head : q.head? = some u := by
    cases hp : p with
    | nil => simp [hp] at hp_head
    | cons a t =>
      simp only [q, hp, List.take_succ_cons, List.cons_append, List.head?_cons]
      simpa [hp] using hp_head
  have hq_last : q.getLast? = some v := by
    by_cases hdrop : p.drop (j.val + 1) = []
    · have hj_last : j.val + 1 = p.length := by
        have := congrArg List.length hdrop
        rw [List.length_drop, List.length_nil] at this
        omega
      have hq_eq : q = p.take (i.val + 1) := by simp [q, hdrop]
      rw [hq_eq]
      have hlen_t : (p.take (i.val + 1)).length = i.val + 1 := List.length_take_of_le (by omega)
      have hne_take : p.take (i.val + 1) ≠ [] := by
        intro h0; rw [h0, List.length_nil] at hlen_t; omega
      rw [List.getLast?_eq_some_getLast hne_take]
      have hlast_take : (p.take (i.val + 1)).getLast hne_take = p[i.val] := by
        rw [List.getLast_eq_getElem]
        simp [List.getElem_take, hlen_t]
      have hlast_p : p[j.val] = v := by
        have hne_p : p ≠ [] := by intro h0; subst h0; simp at hj_lt
        rw [List.getLast?_eq_some_getLast hne_p] at hp_last
        have hv' := Option.some.inj hp_last
        rw [List.getLast_eq_getElem] at hv'
        convert hv' using 2
        omega
      have hij' : p[i.val] = p[j.val] := hij_eq
      rw [hlast_take, hij', hlast_p]
    · rw [List.getLast?_append_of_ne_nil _ hdrop]
      rw [List.getLast?_eq_some_getLast hdrop]
      have hne_p : p ≠ [] := by intro h0; subst h0; simp at hj_lt
      rw [List.getLast?_eq_some_getLast hne_p] at hp_last
      have hv' := Option.some.inj hp_last
      rw [List.getLast_eq_getElem] at hv' ⊢
      have hlen_d : (p.drop (j.val + 1)).length = p.length - (j.val + 1) := List.length_drop
      have hpos_d : 0 < p.length - (j.val + 1) := by
        by_contra h0; apply hdrop; exact List.eq_nil_of_length_eq_zero (by rw [hlen_d]; omega)
      congr 1
      rw [List.getElem_drop]
      convert hv' using 2
      omega
  have hq_chain : q.IsChain (MoveArc G c) := by
    rw [List.isChain_append]
    refine ⟨hp_chain.take (i.val + 1), hp_chain.drop (j.val + 1), ?_⟩
    intro x hx y hy
    have hlen_t : (p.take (i.val + 1)).length = i.val + 1 := List.length_take_of_le (by omega)
    have hne_take : p.take (i.val + 1) ≠ [] := by
      intro h0; rw [h0, List.length_nil] at hlen_t; omega
    rw [List.getLast?_eq_some_getLast hne_take] at hx
    have hx_eq : x = p[i.val] := by
      have h1 : (p.take (i.val + 1)).getLast hne_take = x := Option.some.inj (Option.mem_def.mp hx)
      rw [← h1, List.getLast_eq_getElem]
      simp [List.getElem_take, hlen_t]
    have hj1_lt : j.val + 1 < p.length := by
      by_contra hge
      have hdrop_nil : p.drop (j.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp [hdrop_nil] at hy
    have hy_eq : y = p[j.val + 1] := by
      have hne_d : p.drop (j.val + 1) ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [List.length_drop, List.length_nil] at this; omega
      rw [List.head?_eq_some_head hne_d] at hy
      have h1 : (p.drop (j.val + 1)).head hne_d = y := Option.some.inj (Option.mem_def.mp hy)
      rw [← h1, List.head_eq_getElem, List.getElem_drop]
    have hij' : p[i.val] = p[j.val] := hij_eq
    rw [hx_eq, hij', hy_eq]
    exact List.isChain_iff_getElem.mp hp_chain j.val hj1_lt
  exact Nat.find_min hexP hq_lt ⟨q, rfl, hq_mem, hq_head, hq_last, hq_chain⟩

/-- Shifting a single move witness `w` from class `i` to class `j` (`i ≠ j`). -/
noncomputable def shiftOne {V : Type*} {r : ℕ} (c : V → Fin r) (j : Fin r) (w : V) : V → Fin r :=
  Function.update c w j

lemma shiftOne_proper {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} (hprop : IsProper G c) {i j : Fin r} {w : V}
    (hw : IsWitness G c i j w) : IsProper G (shiftOne c j w) := by
  intro a b hab
  unfold shiftOne
  by_cases ha : a = w
  · subst ha
    have hb : b ≠ a := hab.ne.symm
    simp only [Function.update_self, Function.update_of_ne hb]
    intro hEq
    exact hw.2.2 b (by simp [colorClass, hEq.symm]) hab
  · by_cases hb : b = w
    · subst hb
      simp only [Function.update_self, Function.update_of_ne ha]
      intro hEq
      exact hw.2.2 a (by simp [colorClass, hEq]) hab.symm
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb]
      exact hprop a b hab

lemma shiftOne_colorClass_source {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r)
    {i j : Fin r} {w : V} (hne : i ≠ j) :
    colorClass (shiftOne c j w) i = (colorClass c i).erase w := by
  ext x
  unfold colorClass shiftOne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hx : x = w
  · subst hx; simp [Function.update_self, hne.symm]
  · simp [hx]

lemma shiftOne_colorClass_target {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r)
    {j : Fin r} {w : V} :
    colorClass (shiftOne c j w) j = insert w (colorClass c j) := by
  ext x
  unfold colorClass shiftOne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hx : x = w
  · subst hx; simp [Function.update_self]
  · simp [hx]

lemma shiftOne_colorClass_other {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r)
    {i j k : Fin r} {w : V} (hcw : c w = i) (hki : k ≠ i) (hkj : k ≠ j) :
    colorClass (shiftOne c j w) k = colorClass c k := by
  ext x
  unfold colorClass shiftOne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : x = w
  · subst hx; simp [Function.update_self, hkj.symm, hcw, hki.symm]
  · simp [Function.update_of_ne hx]

/-- Auxiliary strengthened version of `shift_simple_path` tracking that each reverse-arc witness
came from its former class (needed to prove every reverse arc survives earlier shifts). -/
private theorem shift_simple_path_strong {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} (hprop : IsProper G c) {p : List (Fin r)} {u v : Fin r}
    (hnodup : p.Nodup) (hhead : p.head? = some u) (hlast : p.getLast? = some v)
    (hchain : p.IsChain (MoveArc G c)) :
    ∃ c' : V → Fin r,
      IsProper G c' ∧
      colorClass c' u ⊆ colorClass c u ∧
      (∀ k : Fin r, k ∉ p → colorClass c' k = colorClass c k) ∧
      (∀ x : V, c' x ≠ c x → c x ∈ p ∧ c' x ∈ p) ∧
      (u = v → c' = c) ∧
      (u ≠ v →
        (colorClass c' u).card + 1 = (colorClass c u).card ∧
        (colorClass c' v).card = (colorClass c v).card + 1 ∧
        (∀ k : Fin r, k ≠ u → k ≠ v → (colorClass c' k).card = (colorClass c k).card)) ∧
      (p.reverse.IsChain (fun y z => ∃ w_rev, IsWitness G c' y z w_rev ∧ c w_rev = z)) := by
  induction p generalizing u with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      refine ⟨c, hprop, Finset.Subset.refl _, fun _ _ => rfl, fun x h => False.elim (h rfl),
        fun _ => rfl, fun hne => False.elim (hne rfl), by simp⟩
    | cons b rest =>
      have hab : MoveArc G c a b := (List.isChain_cons_cons.mp hchain).1
      have hchain_t : (b :: rest).IsChain (MoveArc G c) := (List.isChain_cons_cons.mp hchain).2
      have hnodup_t : (b :: rest).Nodup := (List.nodup_cons.mp hnodup).2
      have ha_not_t : a ∉ b :: rest := (List.nodup_cons.mp hnodup).1
      have hab_ne : a ≠ b := fun h => ha_not_t (by simp [h])
      have hlast_t : (b :: rest).getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hlast
      have hav : a ≠ v := fun h => ha_not_t (h ▸ List.mem_of_getLast? hlast_t)
      obtain ⟨c₁, hc₁_prop, hc₁_sub_b, hc₁_out, hc₁_moved, hc₁_eq, hc₁_sizes, hc₁_rev⟩ :=
        ih hnodup_t rfl hlast_t hchain_t
      rcases hab with ⟨w, _, hcw, hw_miss⟩
      have hc₁_a : colorClass c₁ a = colorClass c a := hc₁_out a ha_not_t
      have hc₁w : c₁ w = a := by
        have hw_in : w ∈ colorClass c₁ a := by rw [hc₁_a]; simp [colorClass, hcw]
        simpa [colorClass] using hw_in
      have hw_wit_c₁ : IsWitness G c₁ a b w := by
        refine ⟨hab_ne, hc₁w, fun y hy => hw_miss y (hc₁_sub_b hy)⟩
      let c' : V → Fin r := shiftOne c₁ b w
      have hc'_prop : IsProper G c' := shiftOne_proper hc₁_prop hw_wit_c₁
      have hc'_a : colorClass c' a = (colorClass c a).erase w := by
        rw [shiftOne_colorClass_source c₁ hab_ne, hc₁_a]
      have hc'_b : colorClass c' b = insert w (colorClass c₁ b) :=
        shiftOne_colorClass_target c₁
      have hw_not_c₁b : w ∉ colorClass c₁ b := by
        intro hmem; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hab_ne (hc₁w.symm.trans hmem)
      have hw_in_ca : w ∈ colorClass c a := by simp [colorClass, hcw]
      refine ⟨c', hc'_prop, ?_, ?_, ?_, fun h => False.elim (hav h), ?_, ?_⟩
      · rw [hc'_a]; exact Finset.erase_subset w (colorClass c a)
      · intro k hk
        have hka : k ≠ a := fun h => hk (by simp [h])
        have hk_not_t : k ∉ b :: rest := fun h => hk (List.mem_cons_of_mem a h)
        have hkb : k ≠ b := fun h => hk_not_t (by simp [h])
        rw [shiftOne_colorClass_other c₁ hc₁w hka hkb, hc₁_out k hk_not_t]
      · intro x hx
        by_cases hxw : x = w
        · subst hxw
          refine ⟨by simp [hcw], by simp [c', shiftOne]⟩
        · have hx1 : c' x = c₁ x := Function.update_of_ne hxw _ _
          rw [hx1] at hx ⊢
          rcases hc₁_moved x hx with ⟨h1, h2⟩
          exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [hc'_a, Finset.card_erase_add_one hw_in_ca]
        · by_cases hbv : b = v
          · subst hbv
            have hc1c : c₁ = c := hc₁_eq rfl
            rw [hc'_b, Finset.card_insert_of_notMem hw_not_c₁b, hc1c]
          · rw [shiftOne_colorClass_other c₁ hc₁w hav.symm (Ne.symm hbv)]
            exact (hc₁_sizes hbv).2.1
        · intro k hka hkv
          by_cases hkb : k = b
          · subst hkb
            rw [hc'_b, Finset.card_insert_of_notMem hw_not_c₁b]
            exact (hc₁_sizes hkv).1
          · rw [shiftOne_colorClass_other c₁ hc₁w hka hkb]
            by_cases hbv : b = v
            · subst hbv; rw [hc₁_eq rfl]
            · exact (hc₁_sizes hbv).2.2 k hkb hkv
      · -- Reverse chain: `(a :: b :: rest).reverse = (b :: rest).reverse ++ [a]`
        rw [List.reverse_cons, List.isChain_append]
        refine ⟨?_, List.isChain_singleton _, ?_⟩
        · -- Every arc `y → z` in `(b :: rest).reverse` retains its witness `w_rev`!
          rw [List.isChain_iff_getElem] at hc₁_rev ⊢
          intro idx hidx
          have hrev_idx := hc₁_rev idx hidx
          have hy_mem : (b :: rest).reverse[idx] ∈ b :: rest :=
            List.mem_reverse.mp (List.getElem_mem _)
          have hz_mem : (b :: rest).reverse[idx + 1] ∈ b :: rest :=
            List.mem_reverse.mp (List.getElem_mem _)
          have hza : (b :: rest).reverse[idx + 1] ≠ a := fun h => ha_not_t (h ▸ hz_mem)
          rcases hrev_idx with ⟨w_rev, ⟨hyz, hc₁_wrev, hwrev_miss⟩, hc_wrev⟩
          have hwrev_ne : w_rev ≠ w := fun h => hza (hc_wrev.symm.trans (h ▸ hcw))
          refine ⟨w_rev, ⟨hyz, ?_, ?_⟩, hc_wrev⟩
          · exact (Function.update_of_ne hwrev_ne _ _).trans hc₁_wrev
          · intro q hq
            by_cases hzb : (b :: rest).reverse[idx + 1] = b
            · rw [hzb, hc'_b, Finset.mem_insert] at hq
              rcases hq with rfl | hq1
              · intro hadj
                have hc_wrev_b : c w_rev = b := hc_wrev.trans hzb
                exact hw_miss w_rev (by simp [colorClass, hc_wrev_b]) hadj.symm
              · rw [← hzb] at hq1
                exact hwrev_miss q hq1
            · rw [shiftOne_colorClass_other c₁ hc₁w hza hzb] at hq
              exact hwrev_miss q hq
        · intro x hx y hy
          have hxb : x = b := by
            rw [List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
            simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
            exact hx.symm
          have hya : y = a := by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            exact hy.symm
          subst hxb; subst hya
          refine ⟨w, ⟨hab_ne.symm, by simp [c', shiftOne], ?_⟩, hcw⟩
          intro z hz hadj
          rw [hc'_a] at hz
          have hz_ca : z ∈ colorClass c y := (Finset.mem_erase.mp hz).2
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hz_ca
          exact hprop w z hadj (hcw.trans hz_ca.symm)

/-- Shifting along a simple directed move path `p` from `u` to `v`. -/
theorem shift_simple_path {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} (hprop : IsProper G c) {p : List (Fin r)} {u v : Fin r}
    (hnodup : p.Nodup) (hhead : p.head? = some u) (hlast : p.getLast? = some v)
    (hchain : p.IsChain (MoveArc G c)) :
    ∃ c' : V → Fin r,
      IsProper G c' ∧
      colorClass c' u ⊆ colorClass c u ∧
      (∀ k : Fin r, k ∉ p → colorClass c' k = colorClass c k) ∧
      (∀ x : V, c' x ≠ c x → c x ∈ p ∧ c' x ∈ p) ∧
      (u = v → c' = c) ∧
      (u ≠ v →
        (colorClass c' u).card + 1 = (colorClass c u).card ∧
        (colorClass c' v).card = (colorClass c v).card + 1 ∧
        (∀ k : Fin r, k ≠ u → k ≠ v → (colorClass c' k).card = (colorClass c k).card)) ∧
      (p.reverse.IsChain (MoveArc G c')) := by
  obtain ⟨c', h1, h2, h3, h4, h5, h6, h7⟩ :=
    shift_simple_path_strong hprop hnodup hhead hlast hchain
  refine ⟨c', h1, h2, h3, h4, h5, h6, h7.imp (fun _ _ ⟨w, hw, _⟩ => ⟨w, hw⟩)⟩

/-- Shifting a near coloring along a simple path from `u` to `iS` (with `u ≠ iL`) transports
the vacancy to `u` while keeping `iL` surplus and all classes off `p` unchanged. -/
theorem shift_nearColoring {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c : V → Fin r} {iS iL : Fin r} (hnear : IsNearColoring G r s c iS iL)
    {p : List (Fin r)} {u : Fin r} (huL : u ≠ iL)
    (hnodup : p.Nodup) (hhead : p.head? = some u) (hlast : p.getLast? = some iS)
    (hchain : p.IsChain (MoveArc G c)) :
    ∃ c' : V → Fin r,
      IsNearColoring G r s c' u iL ∧
      colorClass c' u ⊆ colorClass c u ∧
      (∀ k : Fin r, k ∉ p → colorClass c' k = colorClass c k) ∧
      (∀ x : V, c' x ≠ c x → c x ∈ p ∧ c' x ∈ p) ∧
      (p.reverse.IsChain (MoveArc G c')) := by
  rcases hnear with ⟨hSL, hprop, hcardS, hcardL, hcardOther⟩
  obtain ⟨c', hc'_prop, hsub, hout, hmoved, heq, hsizes, hrev⟩ :=
    shift_simple_path hprop hnodup hhead hlast hchain
  refine ⟨c', ?_, hsub, hout, hmoved, hrev⟩
  by_cases huS : u = iS
  · subst huS
    rw [heq rfl]
    exact ⟨hSL, hprop, hcardS, hcardL, hcardOther⟩
  · obtain ⟨hcu, hcS, hcOther⟩ := hsizes huS
    refine ⟨huL, hc'_prop, ?_, ?_, ?_⟩
    · have hcu0 := hcardOther u huS huL
      omega
    · rw [hcOther iL huL.symm hSL.symm]
      exact hcardL
    · intro k hku hkL
      by_cases hkS : k = iS
      · subst hkS; omega
      · rw [hcOther k hku hkS]; exact hcardOther k hkS hkL

/-- If `iL` can reach `iS` in a near coloring, then `G` admits an equal `r`-coloring! -/
theorem equalColoring_of_reaches_surplus {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c : V → Fin r} {iS iL : Fin r} (hnear : IsNearColoring G r s c iS iL)
    (hreach : Reaches G c iL iS) : EquitablyColorableFin G r := by
  rcases hnear with ⟨hSL, hprop, hcardS, hcardL, hcardOther⟩
  obtain ⟨p, hnodup, _, hhead, hlast, hchain⟩ := exists_simple_path_of_reachesIn hreach
  obtain ⟨c', hc'_prop, _, _, _, _, hsizes, _⟩ :=
    shift_simple_path hprop hnodup hhead hlast hchain
  obtain ⟨hcL, hcS, hcOther⟩ := hsizes hSL.symm
  refine IsEqualColoring.equitablyColorableFin (s := s) ⟨hc'_prop, fun k => ?_⟩
  by_cases hkL : k = iL
  · subst hkL; omega
  · by_cases hkS : k = iS
    · subst hkS; omega
    · rw [hcOther k hkL hkS]; exact hcardOther k hkS hkL

end MoveDigraph

section AccessibleSets
open Classical

/-- Accessible color classes: colors that can reach `iS` in the move digraph. -/
noncomputable def accClasses {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : Finset (Fin r) :=
  Finset.univ.filter (fun i => Reaches G c i iS)

/-- Inaccessible color classes: complement of `accClasses`. -/
noncomputable def inaccClasses {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : Finset (Fin r) :=
  Finset.univ \ accClasses G c iS

/-- Vertex set `A`: union of all accessible classes. -/
noncomputable def Aset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : Finset V :=
  Finset.univ.filter (fun v => c v ∈ accClasses G c iS)

/-- Vertex set `B`: union of all inaccessible classes. -/
noncomputable def Bset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : Finset V :=
  Finset.univ.filter (fun v => c v ∈ inaccClasses G c iS)

noncomputable def accCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : ℕ :=
  (accClasses G c iS).card

noncomputable def inaccCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : ℕ :=
  (inaccClasses G c iS).card

lemma mem_accClasses_self {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : iS ∈ accClasses G c iS := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ iS, reachesIn_refl (Finset.mem_univ iS)⟩

lemma mem_accClasses_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS i : Fin r) : i ∈ accClasses G c iS ↔ Reaches G c i iS := by
  simp [accClasses]

lemma mem_inaccClasses_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS i : Fin r) : i ∈ inaccClasses G c iS ↔ ¬ Reaches G c i iS := by
  simp [inaccClasses, accClasses]

lemma accCount_pos {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : 1 ≤ accCount G c iS :=
  Finset.card_pos.mpr ⟨iS, mem_accClasses_self G c iS⟩

lemma accCount_add_inaccCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : accCount G c iS + inaccCount G c iS = r := by
  unfold accCount inaccCount inaccClasses
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (accClasses G c iS))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

lemma surplus_mem_inaccClasses {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c : V → Fin r} {iS iL : Fin r} (hnear : IsNearColoring G r s c iS iL)
    (hfail : ¬ EquitablyColorableFin G r) : iL ∈ inaccClasses G c iS := by
  rw [mem_inaccClasses_iff]
  intro hreach
  exact hfail (equalColoring_of_reaches_surplus hnear hreach)

lemma inaccCount_pos {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c : V → Fin r} {iS iL : Fin r} (hnear : IsNearColoring G r s c iS iL)
    (hfail : ¬ EquitablyColorableFin G r) : 1 ≤ inaccCount G c iS :=
  Finset.card_pos.mpr ⟨iL, surplus_mem_inaccClasses hnear hfail⟩

/-- No move arc goes from an inaccessible class to an accessible class. -/
lemma not_moveArc_inacc_acc {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS i j : Fin r}
    (hi : i ∈ inaccClasses G c iS) (hj : j ∈ accClasses G c iS) : ¬ MoveArc G c i j := by
  intro harc
  rw [mem_inaccClasses_iff] at hi
  rw [mem_accClasses_iff] at hj
  exact hi (reachesIn_trans (reachesIn_step (Finset.mem_univ i) (Finset.mem_univ j) harc) hj)

/-- Every vertex in `B` meets every accessible class. -/
lemma Bset_meets_acc {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS : Fin r} {v : V} (hv : v ∈ Bset G c iS)
    {j : Fin r} (hj : j ∈ accClasses G c iS) : Meets G (colorClass c j) v := by
  simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  by_contra hnot
  have hmiss : Misses G (colorClass c j) v := (not_meets_iff_misses G (colorClass c j) v).mp hnot
  have hne : c v ≠ j := by
    intro hEq
    rw [hEq] at hv
    exact (Finset.mem_sdiff.mp hv).2 hj
  exact not_moveArc_inacc_acc hv hj ⟨v, hne, rfl, hmiss⟩

/-- Eq. (1): Every vertex `v ∈ B` has `d_A(v) ≥ a`. -/
lemma degIn_Aset_ge_accCount {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS : Fin r} {v : V} (hv : v ∈ Bset G c iS) :
    accCount G c iS ≤ degIn G (Aset G c iS) v := by
  have hbi : N_in G (Aset G c iS) v =
      (accClasses G c iS).biUnion (fun j => N_in G (colorClass c j) v) := by
    ext u
    simp only [N_in, Aset, colorClass, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    exact ⟨fun ⟨hadj, hacc⟩ => ⟨c u, hacc, hadj, rfl⟩,
      fun ⟨j, hj, hadj, hcu⟩ => ⟨hadj, hcu ▸ hj⟩⟩
  have hdisj : Set.PairwiseDisjoint (accClasses G c iS : Set (Fin r))
      (fun j => N_in G (colorClass c j) v) := by
    intro i _ j _ hij
    change Disjoint (N_in G (colorClass c i) v) (N_in G (colorClass c j) v)
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [N_in, colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hui huj
    exact hij (hui.2.symm.trans huj.2)
  have hsum : degIn G (Aset G c iS) v = ∑ j ∈ accClasses G c iS, degIn G (colorClass c j) v := by
    unfold degIn
    rw [hbi, Finset.card_biUnion (fun i hi j hj hij => hdisj hi hj hij)]
  rw [hsum]
  calc accCount G c iS = ∑ _j ∈ accClasses G c iS, 1 := by simp [accCount]
    _ ≤ ∑ j ∈ accClasses G c iS, degIn G (colorClass c j) v := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        exact (meets_iff_degIn_pos G (colorClass c j) v).mp (Bset_meets_acc hv hj)

/-- `Aset` and `Bset` partition `V`, so `degIn A v + degIn B v = G.degree v`. -/
lemma degIn_Aset_add_degIn_Bset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) (v : V) :
    degIn G (Aset G c iS) v + degIn G (Bset G c iS) v = G.degree v := by
  have hdisj : Disjoint (Aset G c iS) (Bset G c iS) := by
    rw [Finset.disjoint_left]
    intro u huA huB
    simp only [Aset, Bset, inaccClasses, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff] at huA huB
    exact huB huA
  rw [← degIn_union_disjoint G hdisj v]
  have hunion : Aset G c iS ∪ Bset G c iS = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Aset, Bset, inaccClasses, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff]
    tauto
  rw [hunion]
  unfold degIn N_in
  simp [SimpleGraph.card_neighborFinset_eq_degree]

/-- Eq. (1): `|A| + 1 = a * s` and `|B| = b * s + 1`. -/
lemma card_Aset_and_Bset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c : V → Fin r} {iS iL : Fin r} (hnear : IsNearColoring G r s c iS iL)
    (hfail : ¬ EquitablyColorableFin G r) :
    (Aset G c iS).card + 1 = accCount G c iS * s ∧
    (Bset G c iS).card = inaccCount G c iS * s + 1 := by
  rcases hnear with ⟨hSL, _, hcardS, hcardL, hcardOther⟩
  have hS_acc : iS ∈ accClasses G c iS := mem_accClasses_self G c iS
  have hL_inacc : iL ∈ inaccClasses G c iS := surplus_mem_inaccClasses ⟨hSL, ‹_›, hcardS, hcardL, hcardOther⟩ hfail
  have hL_not_acc : iL ∉ accClasses G c iS := (Finset.mem_sdiff.mp hL_inacc).2
  have hS_not_inacc : iS ∉ inaccClasses G c iS := fun h => (Finset.mem_sdiff.mp h).2 hS_acc
  have hcard_union : ∀ S : Finset (Fin r),
      (Finset.univ.filter (fun v : V => c v ∈ S)).card = ∑ j ∈ S, (colorClass c j).card := by
    intro S
    have hbi : Finset.univ.filter (fun v : V => c v ∈ S) = S.biUnion (fun j => colorClass c j) := by
      ext v; simp [colorClass]
    rw [hbi, Finset.card_biUnion]
    intro i _ j _ hij
    change Disjoint (colorClass c i) (colorClass c j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  constructor
  · unfold Aset accCount
    rw [hcard_union, ← Finset.add_sum_erase _ _ hS_acc]
    have hrest : ∑ j ∈ (accClasses G c iS).erase iS, (colorClass c j).card =
        ((accClasses G c iS).erase iS).card * s := by
      have hcongr : ∑ j ∈ (accClasses G c iS).erase iS, (colorClass c j).card =
          ∑ _j ∈ (accClasses G c iS).erase iS, s := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjS : j ≠ iS := (Finset.mem_erase.mp hj).1
        have hjL : j ≠ iL := fun h => hL_not_acc (h ▸ (Finset.mem_erase.mp hj).2)
        exact hcardOther j hjS hjL
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    rw [hrest]
    have hca : ((accClasses G c iS).erase iS).card + 1 = (accClasses G c iS).card :=
      Finset.card_erase_add_one hS_acc
    have hmul : (accClasses G c iS).card * s = ((accClasses G c iS).erase iS).card * s + s := by
      rw [← hca, Nat.succ_mul]
    omega
  · unfold Bset inaccCount
    rw [hcard_union, ← Finset.add_sum_erase _ _ hL_inacc]
    have hrest : ∑ j ∈ (inaccClasses G c iS).erase iL, (colorClass c j).card =
        ((inaccClasses G c iS).erase iL).card * s := by
      have hcongr : ∑ j ∈ (inaccClasses G c iS).erase iL, (colorClass c j).card =
          ∑ _j ∈ (inaccClasses G c iS).erase iL, s := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjL : j ≠ iL := (Finset.mem_erase.mp hj).1
        have hjS : j ≠ iS := fun h => hS_not_inacc (h ▸ (Finset.mem_erase.mp hj).2)
        exact hcardOther j hjS hjL
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    rw [hrest, hcardL]
    have hcb : ((inaccClasses G c iS).erase iL).card + 1 = (inaccClasses G c iS).card :=
      Finset.card_erase_add_one hL_inacc
    have hmul : (inaccClasses G c iS).card * s = ((inaccClasses G c iS).erase iL).card * s + s := by
      rw [← hcb, Nat.succ_mul]
    omega

/-- Degree in induced subgraph `G.induce (U : Set V)` equals `degIn G U v`. -/
lemma degree_induce_eq_degIn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : (U : Set V)) :
    (G.induce (U : Set V)).degree v = degIn G U v.1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  unfold degIn N_in
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨u, hu⟩, hadj⟩ => ⟨u, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v.1 u).mpr hadj, hu⟩⟩
      invFun := fun ⟨u, hu⟩ => ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, (G.mem_neighborFinset v.1 u).mp (Finset.mem_filter.mp hu).1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Eq. (1): `θ(G[B]) ≤ 2b`, and equality on an edge `uv` in `B` forces every accessible class
to be met exactly once by both `u` and `v`. -/
lemma ore_Bset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hore : HasOreDegreeLe G (2 * r)) (c : V → Fin r) (iS : Fin r) :
    HasOreDegreeLe (G.induce (Bset G c iS : Set V)) (2 * inaccCount G c iS) := by
  intro u v huv
  rw [degree_induce_eq_degIn, degree_induce_eq_degIn]
  have h1 := degIn_Aset_add_degIn_Bset G c iS u.1
  have h2 := degIn_Aset_add_degIn_Bset G c iS v.1
  have ha1 := degIn_Aset_ge_accCount u.2
  have ha2 := degIn_Aset_ge_accCount v.2
  have hsum := hore u.1 v.1 huv
  have hr_eq := accCount_add_inaccCount G c iS
  omega

/-- Tightness of `θ(G[B]) ≤ 2b`: if `u, v ∈ B` are adjacent with `degIn B u + degIn B v = 2b`,
then both `u` and `v` have `degIn (colorClass j) = 1` for every `j ∈ accClasses`. -/
lemma ore_Bset_tight {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hore : HasOreDegreeLe G (2 * r)) {c : V → Fin r} {iS : Fin r}
    {u v : V} (hu : u ∈ Bset G c iS) (hv : v ∈ Bset G c iS) (huv : G.Adj u v)
    (htight : degIn G (Bset G c iS) u + degIn G (Bset G c iS) v = 2 * inaccCount G c iS) :
    (∀ j ∈ accClasses G c iS, degIn G (colorClass c j) u = 1) ∧
    (∀ j ∈ accClasses G c iS, degIn G (colorClass c j) v = 1) := by
  have h1 := degIn_Aset_add_degIn_Bset G c iS u
  have h2 := degIn_Aset_add_degIn_Bset G c iS v
  have ha1 := degIn_Aset_ge_accCount hu
  have ha2 := degIn_Aset_ge_accCount hv
  have hsum := hore u v huv
  have hr_eq := accCount_add_inaccCount G c iS
  have heq_u : degIn G (Aset G c iS) u = accCount G c iS := by omega
  have heq_v : degIn G (Aset G c iS) v = accCount G c iS := by omega
  have hall_one : ∀ w : V, w ∈ Bset G c iS → degIn G (Aset G c iS) w = accCount G c iS →
      ∀ j ∈ accClasses G c iS, degIn G (colorClass c j) w = 1 := by
    intro w hw hdw j hj
    have hbi : N_in G (Aset G c iS) w =
        (accClasses G c iS).biUnion (fun i => N_in G (colorClass c i) w) := by
      ext x
      simp only [N_in, Aset, colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨hadj, hacc⟩ => ⟨c x, hacc, hadj, rfl⟩, fun ⟨i, hi, hadj, hcx⟩ => ⟨hadj, hcx ▸ hi⟩⟩
    have hdisj : Set.PairwiseDisjoint (accClasses G c iS : Set (Fin r))
        (fun i => N_in G (colorClass c i) w) := by
      intro a _ b _ hab
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [N_in, colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
      exact hab (hxa.2.symm.trans hxb.2)
    have hsum_w : ∑ i ∈ accClasses G c iS, degIn G (colorClass c i) w = ∑ _i ∈ accClasses G c iS, 1 := by
      have h1' : degIn G (Aset G c iS) w = ∑ i ∈ accClasses G c iS, degIn G (colorClass c i) w := by
        unfold degIn; rw [hbi, Finset.card_biUnion (fun a ha b hb hab => hdisj ha hb hab)]
      rw [← h1', hdw]; simp [accCount]
    have hge : ∀ i ∈ accClasses G c iS, 1 ≤ degIn G (colorClass c i) w := fun i hi =>
      (meets_iff_degIn_pos G (colorClass c i) w).mp (Bset_meets_acc hw hi)
    exact ((Finset.sum_eq_sum_iff_of_le hge).mp hsum_w.symm j hj).symm
  exact ⟨hall_one u hu heq_u, hall_one v hv heq_v⟩

/-- Maximum-access near coloring: maximizes `accCount G c iS` over all near colorings of `G`. -/
def HasMaxAccess {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : ℕ) (c : V → Fin r) (iS iL : Fin r) : Prop :=
  IsNearColoring G r s c iS iL ∧
    ∀ (c' : V → Fin r) (iS' iL' : Fin r),
      IsNearColoring G r s c' iS' iL' → accCount G c' iS' ≤ accCount G c iS

/-- Every minimal counterexample admits a maximum-access near coloring. -/
theorem exists_maxAccess_nearColoring {r s : ℕ} {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample r s G) :
    ∃ (c : V → Fin r) (iS iL : Fin r), HasMaxAccess G r s c iS iL := by
  obtain ⟨c₀, iS₀, iL₀, hnear₀⟩ := exists_nearColoring hmin
  let S : Finset ℕ := (Finset.range (r + 1)).filter
    (fun k => ∃ c iS iL, IsNearColoring G r s c iS iL ∧ accCount G c iS = k)
  have hS_ne : S.Nonempty := by
    refine ⟨accCount G c₀ iS₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, c₀, iS₀, iL₀, hnear₀, rfl⟩⟩
    have := accCount_add_inaccCount G c₀ iS₀
    omega
  let kmax := S.max' hS_ne
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS_ne
  rcases (Finset.mem_filter.mp hkmax_mem).2 with ⟨c, iS, iL, hnear, hacc⟩
  refine ⟨c, iS, iL, hnear, fun c' iS' iL' hnear' => ?_⟩
  rw [hacc]
  refine Finset.le_max' S (accCount G c' iS') (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, c', iS', iL', hnear', rfl⟩)
  have := accCount_add_inaccCount G c' iS'
  omega

/-- Every reachability path inside `Finset.univ` to `iS` stays entirely inside `accClasses G c iS`. -/
lemma reaches_iff_reachesIn_accClasses {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS u : Fin r} :
    Reaches G c u iS ↔ ReachesIn G c (accClasses G c iS) u iS := by
  constructor
  · intro h
    obtain ⟨p, _, _, hhead, hlast, hchain⟩ := exists_simple_path_of_reachesIn h
    -- Every element on `p` reaches `iS`!
    have hmem_acc : ∀ x ∈ p, x ∈ accClasses G c iS := by
      intro x hx
      rw [mem_accClasses_iff]
      -- Take suffix of `p` from `x`
      obtain ⟨l₁, l₂, hp_eq⟩ := List.append_of_mem hx
      have hchain_suf : (x :: l₂).IsChain (MoveArc G c) := by
        rw [hp_eq, List.isChain_append] at hchain
        exact hchain.2.1
      have hlast_suf : (x :: l₂).getLast? = some iS := by
        rw [hp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x l₂)] at hlast
        exact hlast
      exact reachesIn_of_chain (fun y _ => Finset.mem_univ y) rfl hlast_suf hchain_suf
    exact reachesIn_of_chain hmem_acc hhead hlast hchain
  · exact reachesIn_mono (Finset.subset_univ _)

end AccessibleSets

section TerminalAndDominators
open Classical

/-- An accessible full class `X ≠ iS` is *terminal* if every other accessible class can reach `iS`
avoiding `X`. -/
def IsTerminal {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS X : Fin r) : Prop :=
  X ∈ accClasses G c iS ∧ X ≠ iS ∧
    ∀ U ∈ accClasses G c iS, U ≠ X → ReachesIn G c ((accClasses G c iS).erase X) U iS

/-- A vertex `v` in an accessible class is *movable* if it misses some other accessible class. -/
def IsMovable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) (v : V) : Prop :=
  c v ∈ accClasses G c iS ∧ ∃ Y ∈ accClasses G c iS, Y ≠ c v ∧ Misses G (colorClass c Y) v

/-- Every full accessible class has at least one movable vertex (since it reaches `iS`). -/
lemma exists_movable_of_acc_ne {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS X : Fin r} (hX : X ∈ accClasses G c iS) (hXS : X ≠ iS) :
    ∃ v ∈ colorClass c X, IsMovable G c iS v := by
  have hreach := (reaches_iff_reachesIn_accClasses).mp ((mem_accClasses_iff G c iS X).mp hX)
  obtain ⟨p, hnodup, hmem, hhead, hlast, hchain⟩ := exists_simple_path_of_reachesIn hreach
  cases p with
  | nil => simp at hhead
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst a
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact False.elim (hXS hlast)
    | cons b rest =>
      have hab : MoveArc G c X b := (List.isChain_cons_cons.mp hchain).1
      rcases hab with ⟨v, hXb, hcv, hmiss⟩
      refine ⟨v, by simp [colorClass, hcv], by rw [hcv]; exact hX,
        b, hmem b (by simp), by rw [hcv]; exact hXb.symm, hmiss⟩

/-- Exporting a movable vertex `v` from a terminal class `X`: shifts a simple path from the missed
class `Y` to `iS` avoiding `X`, then moves `v` into `Y`. Leaves `X` short (`erase v`), `B` fixed,
and all classes outside `{X} ∪ path` fixed. -/
theorem export_movable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c : V → Fin r} {iS iL X : Fin r} {v : V}
    (hnear : IsNearColoring G r s c iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (hterm : IsTerminal G c iS X) (hvX : c v = X) (hmov : IsMovable G c iS v) :
    ∃ c' : V → Fin r,
      IsNearColoring G r s c' X iL ∧
      colorClass c' X = (colorClass c X).erase v ∧
      (∀ k ∈ inaccClasses G c iS, colorClass c' k = colorClass c k) ∧
      (∀ x : V, c' x ≠ c x → c x ∈ accClasses G c iS ∧ c' x ∈ accClasses G c iS) := by
  rcases hmov with ⟨_, Y, hYacc, hYX, hv_missY⟩
  rw [hvX] at hYX
  have hreachY : ReachesIn G c ((accClasses G c iS).erase X) Y iS := hterm.2.2 Y hYacc hYX
  obtain ⟨p, hnodup, hmem, hhead, hlast, hchain⟩ := exists_simple_path_of_reachesIn hreachY
  have hX_not_p : X ∉ p := fun h => (Finset.mem_erase.mp (hmem X h)).1 rfl
  have hL_inacc : iL ∈ inaccClasses G c iS := surplus_mem_inaccClasses hnear hfail
  have hL_not_acc : iL ∉ accClasses G c iS := (Finset.mem_sdiff.mp hL_inacc).2
  have hYL : Y ≠ iL := fun h => hL_not_acc (h ▸ hYacc)
  have hXL : X ≠ iL := fun h => hL_not_acc (h ▸ hterm.1)
  obtain ⟨c₁, hc₁_near, hc₁_subY, hc₁_out, hc₁_moved, _⟩ :=
    shift_nearColoring hnear hYL hnodup hhead hlast hchain
  have hc₁_X : colorClass c₁ X = colorClass c X := hc₁_out X hX_not_p
  have hc₁v : c₁ v = X := by
    have : v ∈ colorClass c₁ X := by rw [hc₁_X]; simp [colorClass, hvX]
    simpa [colorClass] using this
  have hv_wit : IsWitness G c₁ X Y v := ⟨hYX.symm, hc₁v, fun u hu => hv_missY u (hc₁_subY hu)⟩
  let c' : V → Fin r := shiftOne c₁ Y v
  have hc'_prop : IsProper G c' := shiftOne_proper hc₁_near.2.1 hv_wit
  have hc'_X : colorClass c' X = (colorClass c X).erase v := by
    rw [shiftOne_colorClass_source c₁ hYX.symm, hc₁_X]
  have hc'_Y : colorClass c' Y = insert v (colorClass c₁ Y) := shiftOne_colorClass_target c₁
  have hv_not_c₁Y : v ∉ colorClass c₁ Y := by
    intro hmemY; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hmemY
    exact hYX (hmemY.symm.trans hc₁v)
  have hv_in_cX : v ∈ colorClass c X := by simp [colorClass, hvX]
  refine ⟨c', ?_, hc'_X, ?_, ?_⟩
  · refine ⟨hXL, hc'_prop, ?_, ?_, ?_⟩
    · rw [hc'_X, Finset.card_erase_add_one hv_in_cX]
      exact hnear.2.2.2.2 X hterm.2.1 hXL
    · rw [shiftOne_colorClass_other c₁ hc₁v hXL.symm hYL.symm]
      exact hc₁_near.2.2.2.1
    · intro k hkX hkL
      by_cases hkY : k = Y
      · subst hkY
        rw [hc'_Y, Finset.card_insert_of_notMem hv_not_c₁Y]
        exact hc₁_near.2.2.1
      · rw [shiftOne_colorClass_other c₁ hc₁v hkX hkY]
        exact hc₁_near.2.2.2.2 k hkY hkL
  · intro k hk
    have hk_not_acc : k ∉ accClasses G c iS := (Finset.mem_sdiff.mp hk).2
    have hkX : k ≠ X := fun h => hk_not_acc (h ▸ hterm.1)
    have hkY : k ≠ Y := fun h => hk_not_acc (h ▸ hYacc)
    have hk_not_p : k ∉ p := fun h => hk_not_acc (Finset.mem_erase.mp (hmem k h)).2
    rw [shiftOne_colorClass_other c₁ hc₁v hkX hkY, hc₁_out k hk_not_p]
  · intro x hx
    by_cases hxv : x = v
    · subst hxv
      exact ⟨hvX ▸ hterm.1, by simp [c', shiftOne, hYacc]⟩
    · have hx1 : c' x = c₁ x := Function.update_of_ne hxv _ _
      rw [hx1] at hx ⊢
      rcases hc₁_moved x hx with ⟨h1, h2⟩
      exact ⟨(Finset.mem_erase.mp (hmem _ h1)).2, (Finset.mem_erase.mp (hmem _ h2)).2⟩

/-- `P` strictly dominates `U` on `accClasses G c iS` if `P ≠ U` and every path from `U` to `iS`
uses `P`. -/
def StrictlyDominates {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS P U : Fin r) : Prop :=
  P ∈ accClasses G c iS ∧ U ∈ accClasses G c iS ∧ P ≠ U ∧
    ¬ ReachesIn G c ((accClasses G c iS).erase P) U iS

lemma strictlyDominates_irrefl {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS P : Fin r} : ¬ StrictlyDominates G c iS P P :=
  fun h => h.2.2.1 rfl

lemma strictlyDominates_root {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS U : Fin r} (hU : U ∈ accClasses G c iS) (hUS : U ≠ iS) :
    StrictlyDominates G c iS iS U := by
  refine ⟨mem_accClasses_self G c iS, hU, hUS.symm, fun hreach => ?_⟩
  exact (Finset.mem_erase.mp (reachesIn_end_mem hreach)).1 rfl

lemma not_strictlyDominates_root {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS P : Fin r} : ¬ StrictlyDominates G c iS P iS := by
  rintro ⟨_, _, hPS, hno⟩
  exact hno (reachesIn_refl (Finset.mem_erase.mpr ⟨hPS.symm, mem_accClasses_self G c iS⟩))

/-- `P` strictly dominates `U` iff every simple path in `accClasses` from `U` to `iS` passes through `P`. -/
lemma strictlyDominates_mem_every_path {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS P U : Fin r} (hdom : StrictlyDominates G c iS P U)
    {p : List (Fin r)} (hp : IsSimpleMovePath G c (accClasses G c iS) U iS p) :
    P ∈ p := by
  by_contra hPnot
  apply hdom.2.2.2
  exact reachesIn_of_chain
    (fun x hx => Finset.mem_erase.mpr ⟨fun h => hPnot (h ▸ hx), hp.2.1 x hx⟩)
    hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2

/-- Transitivity of strict domination (`main.tex` §2.2: "every strict dominator of `P` also dominates `U`"). -/
lemma strictlyDominates_trans {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS Q P U : Fin r}
    (hQP : StrictlyDominates G c iS Q P) (hPU : StrictlyDominates G c iS P U) :
    StrictlyDominates G c iS Q U := by
  have hQU_ne : Q ≠ U := by
    intro hEq; subst Q
    have hU_reach := (reaches_iff_reachesIn_accClasses).mp ((mem_accClasses_iff G c iS U).mp hPU.2.1)
    obtain ⟨p, hp⟩ := exists_simple_path_of_reachesIn hU_reach
    have hP_in : P ∈ p := strictlyDominates_mem_every_path hPU hp
    cases p with
    | nil => simp at hP_in
    | cons a t =>
      have ha : a = U := Option.some.inj hp.2.2.1
      subst a
      have hU_not_t : U ∉ t := (List.nodup_cons.mp hp.1).1
      have hP_in_t : P ∈ t := by
        rcases List.mem_cons.mp hP_in with hEq' | ht
        · exact False.elim (hPU.2.2.1 hEq')
        · exact ht
      obtain ⟨l₁, l₂, ht_eq⟩ := List.append_of_mem hP_in_t
      have hchain_suf : (P :: l₂).IsChain (MoveArc G c) := by
        have hct : t.IsChain (MoveArc G c) := (List.isChain_cons.mp hp.2.2.2.2).2
        rw [ht_eq, List.isChain_append] at hct
        exact hct.2.1
      have hlast_suf : (P :: l₂).getLast? = some iS := by
        have hlt : t.getLast? = some iS := by
          cases t with
          | nil => simp at hP_in_t
          | cons b rest => simpa [List.getLast?_cons_cons] using hp.2.2.2.1
        rw [ht_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil P l₂)] at hlt
        exact hlt
      have hmem_suf : ∀ x ∈ P :: l₂, x ∈ (accClasses G c iS).erase U := by
        intro x hx
        have hxt : x ∈ t := by rw [ht_eq]; exact List.mem_append_right l₁ hx
        exact Finset.mem_erase.mpr ⟨fun h => hU_not_t (h ▸ hxt), hp.2.1 x (List.mem_cons_of_mem U hxt)⟩
      exact hQP.2.2.2 (reachesIn_of_chain hmem_suf rfl hlast_suf hchain_suf)
  refine ⟨hQP.1, hPU.2.1, hQU_ne, fun hreach => ?_⟩
  obtain ⟨p, hp⟩ := exists_simple_path_of_reachesIn hreach
  have hp_acc : IsSimpleMovePath G c (accClasses G c iS) U iS p :=
    ⟨hp.1, fun x hx => (Finset.mem_erase.mp (hp.2.1 x hx)).2, hp.2.2⟩
  have hP_in : P ∈ p := strictlyDominates_mem_every_path hPU hp_acc
  obtain ⟨l₁, l₂, hp_eq⟩ := List.append_of_mem hP_in
  have hchain_suf : (P :: l₂).IsChain (MoveArc G c) := by
    have hch := hp.2.2.2.2
    rw [hp_eq, List.isChain_append] at hch
    exact hch.2.1
  have hlast_suf : (P :: l₂).getLast? = some iS := by
    have hlt := hp.2.2.2.1
    rw [hp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil P l₂)] at hlt
    exact hlt
  have hmem_suf : ∀ x ∈ P :: l₂, x ∈ (accClasses G c iS).erase Q := fun x hx =>
    hp.2.1 x (by rw [hp_eq]; exact List.mem_append_right l₁ hx)
  exact hQP.2.2.2 (reachesIn_of_chain hmem_suf rfl hlast_suf hchain_suf)

lemma strictlyDominates_asymm {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS P Q : Fin r}
    (h1 : StrictlyDominates G c iS P Q) (h2 : StrictlyDominates G c iS Q P) : False :=
  strictlyDominates_irrefl (strictlyDominates_trans h1 h2)

/-- Strict dominators of `U` are linearly ordered: if `P ≠ Q` both strictly dominate `U`,
then one strictly dominates the other! -/
lemma strictlyDominates_total_of_same {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS P Q U : Fin r}
    (hPU : StrictlyDominates G c iS P U) (hQU : StrictlyDominates G c iS Q U) (hPQ : P ≠ Q) :
    StrictlyDominates G c iS Q P ∨ StrictlyDominates G c iS P Q := by
  have hU_reach := (reaches_iff_reachesIn_accClasses).mp ((mem_accClasses_iff G c iS U).mp hPU.2.1)
  obtain ⟨p, hp⟩ := exists_simple_path_of_reachesIn hU_reach
  have hP_in : P ∈ p := strictlyDominates_mem_every_path hPU hp
  have hQ_in : Q ∈ p := strictlyDominates_mem_every_path hQU hp
  -- Compare positions of `P` and `Q` in `p`
  obtain ⟨iP, hiP_lt, hiP_eq⟩ := List.getElem_of_mem hP_in
  obtain ⟨iQ, hiQ_lt, hiQ_eq⟩ := List.getElem_of_mem hQ_in
  rcases Nat.lt_or_gt_of_ne (show iP ≠ iQ from fun h => hPQ (by rw [← hiP_eq, ← hiQ_eq]; congr)) with hlt | hgt
  · left
    refine ⟨hQU.1, hPU.1, hPQ.symm, fun hP_avoid_Q => ?_⟩
    have hpre : ReachesIn G c ((accClasses G c iS).erase Q) U P := by
      let pre := p.take (iP + 1)
      have hlen_pre : pre.length = iP + 1 := by simp [pre]; omega
      have hne_pre : pre ≠ [] := by intro h0; rw [h0, List.length_nil] at hlen_pre; omega
      have hmem_pre : ∀ x ∈ pre, x ∈ (accClasses G c iS).erase Q := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, hp.2.1 x (List.mem_of_mem_take hx)⟩
        intro hxQ; subst x
        obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hx
        have hk_p_lt : k < p.length := by omega
        have hk_p : p[k]'hk_p_lt = Q := by simpa [pre, List.getElem_take] using hk_eq
        have hk_eq_iQ : (⟨k, hk_p_lt⟩ : Fin p.length) = ⟨iQ, hiQ_lt⟩ :=
          (List.nodup_iff_injective_get.mp hp.1) (by simpa using hk_p.trans hiQ_eq.symm)
        have : k = iQ := congrArg Fin.val hk_eq_iQ
        omega
      have hhead_pre : pre.head? = some U := by
        cases hpeq : p with
        | nil => simp [hpeq] at hiP_lt
        | cons a t =>
          simp only [pre, hpeq, List.take_succ_cons, List.head?_cons]
          simpa [hpeq] using hp.2.2.1
      have hlast_pre : pre.getLast? = some P := by
        rw [List.getLast?_eq_some_getLast hne_pre, List.getLast_eq_getElem]
        congr 1
        simp only [pre, List.getElem_take, hlen_pre, Nat.add_sub_cancel]
        exact hiP_eq
      exact reachesIn_of_chain hmem_pre hhead_pre hlast_pre (hp.2.2.2.2.take (iP + 1))
    exact hQU.2.2.2 (reachesIn_trans hpre hP_avoid_Q)
  · right
    refine ⟨hPU.1, hQU.1, hPQ, fun hQ_avoid_P => ?_⟩
    have hpre : ReachesIn G c ((accClasses G c iS).erase P) U Q := by
      let pre := p.take (iQ + 1)
      have hlen_pre : pre.length = iQ + 1 := by simp [pre]; omega
      have hne_pre : pre ≠ [] := by intro h0; rw [h0, List.length_nil] at hlen_pre; omega
      have hmem_pre : ∀ x ∈ pre, x ∈ (accClasses G c iS).erase P := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, hp.2.1 x (List.mem_of_mem_take hx)⟩
        intro hxP; subst x
        obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hx
        have hk_p_lt : k < p.length := by omega
        have hk_p : p[k]'hk_p_lt = P := by simpa [pre, List.getElem_take] using hk_eq
        have hk_eq_iP : (⟨k, hk_p_lt⟩ : Fin p.length) = ⟨iP, hiP_lt⟩ :=
          (List.nodup_iff_injective_get.mp hp.1) (by simpa using hk_p.trans hiP_eq.symm)
        have : k = iP := congrArg Fin.val hk_eq_iP
        omega
      have hhead_pre : pre.head? = some U := by
        cases hpeq : p with
        | nil => simp [hpeq] at hiQ_lt
        | cons a t =>
          simp only [pre, hpeq, List.take_succ_cons, List.head?_cons]
          simpa [hpeq] using hp.2.2.1
      have hlast_pre : pre.getLast? = some Q := by
        rw [List.getLast?_eq_some_getLast hne_pre, List.getLast_eq_getElem]
        congr 1
        simp only [pre, List.getElem_take, hlen_pre, Nat.add_sub_cancel]
        exact hiQ_eq
      exact reachesIn_of_chain hmem_pre hhead_pre hlast_pre (hp.2.2.2.2.take (iQ + 1))
    exact hPU.2.2.2 (reachesIn_trans hpre hQ_avoid_P)

/-- The set of strict dominators of `U`. -/
noncomputable def strictDoms {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS U : Fin r) : Finset (Fin r) :=
  (accClasses G c iS).filter (fun P => StrictlyDominates G c iS P U)

/-- Every `U ∈ accClasses \ {iS}` has a unique immediate dominator (parent) `P`:
`P ∈ strictDoms U` and every `Q ∈ strictDoms U` with `Q ≠ P` strictly dominates `P`. -/
lemma exists_unique_domParent {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS U : Fin r} (hU : U ∈ accClasses G c iS) (hUS : U ≠ iS) :
    ∃! P : Fin r, StrictlyDominates G c iS P U ∧
      ∀ Q : Fin r, StrictlyDominates G c iS Q U → Q ≠ P → StrictlyDominates G c iS Q P := by
  have hne : (strictDoms G c iS U).Nonempty :=
    ⟨iS, Finset.mem_filter.mpr ⟨mem_accClasses_self G c iS, strictlyDominates_root hU hUS⟩⟩
  -- Pick `P ∈ strictDoms U` maximizing `(strictDoms P).card`!
  -- Wait: if `Q` strictly dominates `P`, then `strictDoms Q ⊂ strictDoms P` (since `Q ∈ strictDoms P` and `Q ∉ strictDoms Q`).
  -- So minimizing `(strictDoms P).card` gives `iS`, whereas MAXIMIZING `(strictDoms P).card` gives the immediate dominator `P`!
  obtain ⟨P, hP_mem, hP_max⟩ := Finset.exists_max_image (strictDoms G c iS U)
    (fun X => (strictDoms G c iS X).card) hne
  have hPU : StrictlyDominates G c iS P U := (Finset.mem_filter.mp hP_mem).2
  have hP_min_dom : ∀ Q : Fin r, StrictlyDominates G c iS Q U → Q ≠ P → StrictlyDominates G c iS Q P := by
    intro Q hQU hQP
    rcases strictlyDominates_total_of_same hPU hQU hQP.symm with hQP_dom | hPQ_dom
    · exact hQP_dom
    · exfalso
      have hsub : insert P (strictDoms G c iS P) ⊆ strictDoms G c iS Q := by
        intro Z hZ
        rcases Finset.mem_insert.mp hZ with rfl | hZP
        · exact Finset.mem_filter.mpr ⟨hPU.1, hPQ_dom⟩
        · have hZP_dom := (Finset.mem_filter.mp hZP).2
          exact Finset.mem_filter.mpr ⟨hZP_dom.1, strictlyDominates_trans hZP_dom hPQ_dom⟩
      have hP_not : P ∉ strictDoms G c iS P := fun h => strictlyDominates_irrefl (Finset.mem_filter.mp h).2
      have hlt : (strictDoms G c iS P).card < (strictDoms G c iS Q).card := by
        calc (strictDoms G c iS P).card < (insert P (strictDoms G c iS P)).card := by
              rw [Finset.card_insert_of_notMem hP_not]; omega
          _ ≤ (strictDoms G c iS Q).card := Finset.card_le_card hsub
      have hle := hP_max Q (Finset.mem_filter.mpr ⟨hQU.1, hQU⟩)
      omega
  refine ⟨P, ⟨hPU, hP_min_dom⟩, fun P' ⟨hP'U, hP'_min⟩ => ?_⟩
  by_contra hne'
  exact strictlyDominates_asymm (hP_min_dom P' hP'U hne') (hP'_min P hPU (Ne.symm hne'))

/-- Immediate dominator (parent in the dominator tree) of `U ∈ accClasses \ {iS}`. -/
noncomputable def domParent {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS U : Fin r) : Fin r :=
  if h : U ∈ accClasses G c iS ∧ U ≠ iS then
    Classical.choose (exists_unique_domParent h.1 h.2)
  else iS

lemma domParent_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS U : Fin r} (hU : U ∈ accClasses G c iS) (hUS : U ≠ iS) :
    StrictlyDominates G c iS (domParent G c iS U) U ∧
    ∀ Q : Fin r, StrictlyDominates G c iS Q U → Q ≠ domParent G c iS U →
      StrictlyDominates G c iS Q (domParent G c iS U) := by
  have h : U ∈ accClasses G c iS ∧ U ≠ iS := ⟨hU, hUS⟩
  have hdef : domParent G c iS U = Classical.choose (exists_unique_domParent hU hUS) := by
    simp [domParent, h]
  rw [hdef]
  exact (Classical.choose_spec (exists_unique_domParent hU hUS)).1

/-- Children of `P` in the dominator tree. -/
noncomputable def domChildren {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS P : Fin r) : Finset (Fin r) :=
  ((accClasses G c iS).erase iS).filter (fun U => domParent G c iS U = P)

/-- Strict descendants of `P` in the dominator tree. -/
noncomputable def domDescendants {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS P : Fin r) : Finset (Fin r) :=
  (accClasses G c iS).filter (fun U => StrictlyDominates G c iS P U)

/-- `X` is terminal iff `X ∈ accClasses \ {iS}` and `X` strictly dominates nothing. -/
lemma isTerminal_iff_domDescendants_empty {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS X : Fin r} (hX : X ∈ accClasses G c iS) (hXS : X ≠ iS) :
    IsTerminal G c iS X ↔ domDescendants G c iS X = ∅ := by
  constructor
  · intro hterm
    rw [Finset.eq_empty_iff_forall_notMem]
    intro U hU
    have hdom := (Finset.mem_filter.mp hU).2
    exact hdom.2.2.2 (hterm.2.2 U hdom.2.1 hdom.2.2.1.symm)
  · intro hemp
    refine ⟨hX, hXS, fun U hU hUX => ?_⟩
    by_contra hno
    have hmem : U ∈ domDescendants G c iS X :=
      Finset.mem_filter.mpr ⟨hU, hX, hU, hUX.symm, hno⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty U hmem

/-- If `P` strictly dominates `U`, then `U` has a descendant chain starting from some child of `P`. -/
lemma exists_domChild_of_strictlyDominates {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS P U : Fin r} (hPU : StrictlyDominates G c iS P U) :
    ∃ C ∈ domChildren G c iS P, C = U ∨ StrictlyDominates G c iS C U := by
  -- Induction on `(strictDoms U).card`
  suffices ∀ n : ℕ, ∀ U : Fin r, (strictDoms G c iS U).card ≤ n →
      StrictlyDominates G c iS P U →
      ∃ C ∈ domChildren G c iS P, C = U ∨ StrictlyDominates G c iS C U from
    this (strictDoms G c iS U).card U le_rfl hPU
  intro n
  induction n with
  | zero =>
    intro U hcard hPU'
    have hmem : P ∈ strictDoms G c iS U := Finset.mem_filter.mpr ⟨hPU'.1, hPU'⟩
    have hpos : 0 < (strictDoms G c iS U).card := Finset.card_pos.mpr ⟨P, hmem⟩
    omega
  | succ k ih =>
    intro U hcard hPU'
    have hUS : U ≠ iS := fun h => not_strictlyDominates_root (h ▸ hPU')
    obtain ⟨hpar_dom, hpar_min⟩ := domParent_spec hPU'.2.1 hUS
    set Q := domParent G c iS U
    by_cases hPQ : P = Q
    · subst hPQ
      exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hUS, hPU'.2.1⟩, rfl⟩, Or.inl rfl⟩
    · have hPQ_dom : StrictlyDominates G c iS P Q := hpar_min P hPU' hPQ
      have hsub : insert Q (strictDoms G c iS Q) ⊆ strictDoms G c iS U := by
        intro Z hZ
        rcases Finset.mem_insert.mp hZ with rfl | hZQ
        · exact Finset.mem_filter.mpr ⟨hpar_dom.1, hpar_dom⟩
        · have hZQ_dom := (Finset.mem_filter.mp hZQ).2
          exact Finset.mem_filter.mpr ⟨hZQ_dom.1, strictlyDominates_trans hZQ_dom hpar_dom⟩
      have hQ_not : Q ∉ strictDoms G c iS Q := fun h => strictlyDominates_irrefl (Finset.mem_filter.mp h).2
      have hlt : (strictDoms G c iS Q).card < (strictDoms G c iS U).card := by
        calc (strictDoms G c iS Q).card < (insert Q (strictDoms G c iS Q)).card := by
              rw [Finset.card_insert_of_notMem hQ_not]; omega
          _ ≤ (strictDoms G c iS U).card := Finset.card_le_card hsub
      obtain ⟨C, hC_child, hCU⟩ := ih Q (by omega) hPQ_dom
      refine ⟨C, hC_child, Or.inr ?_⟩
      rcases hCU with rfl | hCQ
      · exact hpar_dom
      · exact strictlyDominates_trans hCQ hpar_dom

/-- A *bottom parent* is an accessible class `P` that has at least one child in the dominator tree
and all of whose children are terminal. -/
def IsBottomParent {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS P : Fin r) : Prop :=
  P ∈ accClasses G c iS ∧ (domChildren G c iS P).Nonempty ∧
    ∀ X ∈ domChildren G c iS P, IsTerminal G c iS X

/-- Every nonterminal accessible class `U` has a bottom parent `P` with `P = U` or `U` strictly
dominating `P`, and every child of `P` is strictly dominated by `U`! -/
lemma exists_bottomParent_in_subtree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS U : Fin r}
    (hU : U ∈ accClasses G c iS) (hne : (domDescendants G c iS U).Nonempty) :
    ∃ P : Fin r, (P = U ∨ StrictlyDominates G c iS U P) ∧
      IsBottomParent G c iS P ∧ domChildren G c iS P ⊆ domDescendants G c iS U := by
  let sub := insert U (domDescendants G c iS U)
  let nonleaves := sub.filter (fun P => (domDescendants G c iS P).Nonempty)
  have hU_in : U ∈ nonleaves := Finset.mem_filter.mpr ⟨Finset.mem_insert_self U _, hne⟩
  -- Pick `P ∈ nonleaves` minimizing `(domDescendants P).card`!
  obtain ⟨P, hP_mem, hP_min⟩ := Finset.exists_min_image nonleaves
    (fun X => (domDescendants G c iS X).card) ⟨U, hU_in⟩
  have hP_sub : P ∈ sub := (Finset.mem_filter.mp hP_mem).1
  have hP_ne : (domDescendants G c iS P).Nonempty := (Finset.mem_filter.mp hP_mem).2
  have hPU : P = U ∨ StrictlyDominates G c iS U P := by
    rcases Finset.mem_insert.mp hP_sub with rfl | hdesc
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_filter.mp hdesc).2
  have hP_acc : P ∈ accClasses G c iS := by
    rcases hPU with rfl | hdom
    · exact hU
    · exact hdom.2.1
  rcases hP_ne with ⟨W, hW⟩
  obtain ⟨C₀, hC₀, _⟩ := exists_domChild_of_strictlyDominates (Finset.mem_filter.mp hW).2
  have hchildren_term : ∀ X ∈ domChildren G c iS P, IsTerminal G c iS X := by
    intro X hX
    have hX_er := (Finset.mem_filter.mp hX).1
    have hX_par : domParent G c iS X = P := (Finset.mem_filter.mp hX).2
    have hXS : X ≠ iS := (Finset.mem_erase.mp hX_er).1
    have hX_acc : X ∈ accClasses G c iS := (Finset.mem_erase.mp hX_er).2
    have hPX : StrictlyDominates G c iS P X := by rw [← hX_par]; exact (domParent_spec hX_acc hXS).1
    rw [isTerminal_iff_domDescendants_empty hX_acc hXS]
    by_contra hX_nonempty
    have hX_ne : (domDescendants G c iS X).Nonempty := Finset.nonempty_iff_ne_empty.mpr hX_nonempty
    have hX_in_nonleaves : X ∈ nonleaves := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hX_acc, ?_⟩), hX_ne⟩
      rcases hPU with rfl | hUP
      · exact hPX
      · exact strictlyDominates_trans hUP hPX
    have hdesc_sub : insert X (domDescendants G c iS X) ⊆ domDescendants G c iS P := by
      intro Z hZ
      rcases Finset.mem_insert.mp hZ with rfl | hZX
      · exact Finset.mem_filter.mpr ⟨hX_acc, hPX⟩
      · have hZX_dom := (Finset.mem_filter.mp hZX).2
        exact Finset.mem_filter.mpr ⟨hZX_dom.2.1, strictlyDominates_trans hPX hZX_dom⟩
    have hX_not : X ∉ domDescendants G c iS X := fun h => strictlyDominates_irrefl (Finset.mem_filter.mp h).2
    have hlt : (domDescendants G c iS X).card < (domDescendants G c iS P).card := by
      calc (domDescendants G c iS X).card < (insert X (domDescendants G c iS X)).card := by
            rw [Finset.card_insert_of_notMem hX_not]; omega
        _ ≤ (domDescendants G c iS P).card := Finset.card_le_card hdesc_sub
    have hle := hP_min X hX_in_nonleaves
    omega
  refine ⟨P, hPU, ⟨hP_acc, ⟨C₀, hC₀⟩, hchildren_term⟩, fun X hX => ?_⟩
  have hX_er := (Finset.mem_filter.mp hX).1
  have hX_par : domParent G c iS X = P := (Finset.mem_filter.mp hX).2
  have hXS : X ≠ iS := (Finset.mem_erase.mp hX_er).1
  have hX_acc : X ∈ accClasses G c iS := (Finset.mem_erase.mp hX_er).2
  have hPX : StrictlyDominates G c iS P X := by rw [← hX_par]; exact (domParent_spec hX_acc hXS).1
  refine Finset.mem_filter.mpr ⟨hX_acc, ?_⟩
  rcases hPU with rfl | hUP
  · exact hPX
  · exact strictlyDominates_trans hUP hPX

/-- If `P` is a bottom parent with children `ℱ = domChildren G c iS P`, then every outgoing move arc
from any `X ∈ ℱ` lands in `ℱ ∪ {P}` (`main.tex` §2.2). -/
lemma bottomParent_child_arc_mem {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS P X Y : Fin r}
    (hbp : IsBottomParent G c iS P) (hX : X ∈ domChildren G c iS P)
    (hY : Y ∈ accClasses G c iS) (harc : MoveArc G c X Y) :
    Y ∈ domChildren G c iS P ∨ Y = P := by
  by_cases hYP : Y = P
  · exact Or.inr hYP
  · left
    have hX_er := (Finset.mem_filter.mp hX).1
    have hX_par : domParent G c iS X = P := (Finset.mem_filter.mp hX).2
    have hXS : X ≠ iS := (Finset.mem_erase.mp hX_er).1
    have hX_acc : X ∈ accClasses G c iS := (Finset.mem_erase.mp hX_er).2
    have hPX : StrictlyDominates G c iS P X := by rw [← hX_par]; exact (domParent_spec hX_acc hXS).1
    -- `P` must strictly dominate `Y`, else `Y` reaches `iS` avoiding `P`, so `X → Y → ... → iS` avoids `P`!
    have hPY : StrictlyDominates G c iS P Y := by
      refine ⟨hbp.1, hY, Ne.symm hYP, fun hY_avoid_P => ?_⟩
      have hXP : X ≠ P := hPX.2.2.1.symm
      have hstep : ReachesIn G c ((accClasses G c iS).erase P) X Y :=
        reachesIn_step (Finset.mem_erase.mpr ⟨hXP, hX_acc⟩) (Finset.mem_erase.mpr ⟨hYP, hY⟩) harc
      exact hPX.2.2.2 (reachesIn_trans hstep hY_avoid_P)
    -- By `exists_domChild_of_strictlyDominates`, some child `C` of `P` has `C = Y ∨ StrictlyDominates C Y`.
    obtain ⟨C, hC_child, hCY⟩ := exists_domChild_of_strictlyDominates hPY
    rcases hCY with rfl | hCY_dom
    · exact hC_child
    · exfalso
      have hC_term := hbp.2.2 C hC_child
      exact hCY_dom.2.2.2 (hC_term.2.2 Y hY hCY_dom.2.2.1.symm)

/-- For a bottom parent `P` with children `ℱ = domChildren G c iS P`, every accessible class outside `ℱ`
reaches `iS` entirely within `accClasses \ ℱ` (`main.tex` §2.2). -/
lemma bottomParent_outside_reaches {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS P U : Fin r}
    (hbp : IsBottomParent G c iS P)
    (hU : U ∈ accClasses G c iS \ domChildren G c iS P) :
    ReachesIn G c (accClasses G c iS \ domChildren G c iS P) U iS := by
  have hU_acc : U ∈ accClasses G c iS := (Finset.mem_sdiff.mp hU).1
  have hU_not : U ∉ domChildren G c iS P := (Finset.mem_sdiff.mp hU).2
  -- First show `P` reaches `iS` avoiding `domChildren P` (any simple path from `P` avoids descendants of `P`).
  have hP_reaches : ReachesIn G c (accClasses G c iS \ domChildren G c iS P) P iS := by
    have hP_acc_reach := (reaches_iff_reachesIn_accClasses).mp ((mem_accClasses_iff G c iS P).mp hbp.1)
    obtain ⟨p, hp⟩ := exists_simple_path_of_reachesIn hP_acc_reach
    refine reachesIn_of_chain (fun x hx => Finset.mem_sdiff.mpr ⟨hp.2.1 x hx, ?_⟩)
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    intro hx_child
    -- If `x ∈ p` is a child of `P`, then `P` strictly dominates `x`, so `x ≠ P`,
    -- and the suffix of `p` from `x` avoids `P` (since `p.Nodup` and `p.head? = some P`)!
    have hx_er := (Finset.mem_filter.mp hx_child).1
    have hx_par : domParent G c iS x = P := (Finset.mem_filter.mp hx_child).2
    have hPx : StrictlyDominates G c iS P x := by
      rw [← hx_par]; exact (domParent_spec (Finset.mem_erase.mp hx_er).2 (Finset.mem_erase.mp hx_er).1).1
    cases p with
    | nil => simp at hx
    | cons a t =>
      have ha : a = P := Option.some.inj hp.2.2.1
      subst a
      have hP_not_t : P ∉ t := (List.nodup_cons.mp hp.1).1
      have hx_t : x ∈ t := by
        rcases List.mem_cons.mp hx with hEq | ht
        · exact False.elim (hPx.2.2.1 hEq.symm)
        · exact ht
      obtain ⟨l₁, l₂, ht_eq⟩ := List.append_of_mem hx_t
      have hchain_suf : (x :: l₂).IsChain (MoveArc G c) := by
        have hct : t.IsChain (MoveArc G c) := (List.isChain_cons.mp hp.2.2.2.2).2
        rw [ht_eq, List.isChain_append] at hct
        exact hct.2.1
      have hlast_suf : (x :: l₂).getLast? = some iS := by
        have hlt : t.getLast? = some iS := by
          cases t with
          | nil => simp at hx_t
          | cons b rest => simpa [List.getLast?_cons_cons] using hp.2.2.2.1
        rw [ht_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x l₂)] at hlt
        exact hlt
      have hmem_suf : ∀ y ∈ x :: l₂, y ∈ (accClasses G c iS).erase P := by
        intro y hy
        have hyt : y ∈ t := by rw [ht_eq]; exact List.mem_append_right l₁ hy
        exact Finset.mem_erase.mpr ⟨fun h => hP_not_t (h ▸ hyt), hp.2.1 y (List.mem_cons_of_mem P hyt)⟩
      exact hPx.2.2.2 (reachesIn_of_chain hmem_suf rfl hlast_suf hchain_suf)
  by_cases hUP : U = P
  · subst hUP; exact hP_reaches
  · have hnot_dom : ¬ StrictlyDominates G c iS P U := by
      intro hPU
      obtain ⟨C, hC_child, hCU⟩ := exists_domChild_of_strictlyDominates hPU
      rcases hCU with rfl | hCU_dom
      · exact hU_not hC_child
      · exact hCU_dom.2.2.2 ((hbp.2.2 C hC_child).2.2 U hU_acc hCU_dom.2.2.1.symm)
    have hU_avoid_P : ReachesIn G c ((accClasses G c iS).erase P) U iS := by
      by_contra hno
      exact hnot_dom ⟨hbp.1, hU_acc, Ne.symm hUP, hno⟩
    obtain ⟨p, hp⟩ := exists_simple_path_of_reachesIn hU_avoid_P
    refine reachesIn_of_chain (fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (hp.2.1 x hx)).2, ?_⟩)
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    intro hx_child
    have hx_er := (Finset.mem_filter.mp hx_child).1
    have hx_par : domParent G c iS x = P := (Finset.mem_filter.mp hx_child).2
    have hPx : StrictlyDominates G c iS P x := by
      rw [← hx_par]; exact (domParent_spec (Finset.mem_erase.mp hx_er).2 (Finset.mem_erase.mp hx_er).1).1
    obtain ⟨l₁, l₂, hp_eq⟩ := List.append_of_mem hx
    have hchain_suf : (x :: l₂).IsChain (MoveArc G c) := by
      have hch := hp.2.2.2.2
      rw [hp_eq, List.isChain_append] at hch
      exact hch.2.1
    have hlast_suf : (x :: l₂).getLast? = some iS := by
      have hlt := hp.2.2.2.1
      rw [hp_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x l₂)] at hlt
      exact hlt
    have hmem_suf : ∀ y ∈ x :: l₂, y ∈ (accClasses G c iS).erase P := fun y hy =>
      hp.2.1 y (by rw [hp_eq]; exact List.mem_append_right l₁ hy)
    exact hPx.2.2.2 (reachesIn_of_chain hmem_suf rfl hlast_suf hchain_suf)

/-- Rooted in-tree of shortest paths on any allowed set `S_set` containing `iS` where every
member reaches `iS` inside `S_set`. Gives `parent : Fin r → Fin r` and `dist : Fin r → ℕ` such that:
- `dist iS = 0`
- For every `u ∈ S_set \ {iS}`, `parent u ∈ S_set`, `MoveArc G c u (parent u)`, and `dist (parent u) + 1 = dist u`. -/
theorem exists_inTree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {S_set : Finset (Fin r)} {iS : Fin r}
    (hiS : iS ∈ S_set) (hreach : ∀ u ∈ S_set, ReachesIn G c S_set u iS) :
    ∃ (par : Fin r → Fin r) (dist : Fin r → ℕ),
      dist iS = 0 ∧
      ∀ u ∈ S_set, u ≠ iS →
        par u ∈ S_set ∧ MoveArc G c u (par u) ∧ dist (par u) + 1 = dist u := by
  -- Define `dist u` as the minimum length of a chain in `S_set` from `u` to `iS` (minus 1).
  have hex_len : ∀ u ∈ S_set, ∃ k : ℕ, ∃ p : List (Fin r),
      p.length = k + 1 ∧ (∀ x ∈ p, x ∈ S_set) ∧ p.head? = some u ∧ p.getLast? = some iS ∧
      p.IsChain (MoveArc G c) := by
    intro u hu
    obtain ⟨p, _, hmem, hhead, hlast, hchain⟩ := exists_simple_path_of_reachesIn (hreach u hu)
    cases p with
    | nil => simp at hhead
    | cons a t => exact ⟨t.length, a :: t, by simp, hmem, hhead, hlast, hchain⟩
  let dist : Fin r → ℕ := fun u =>
    if hu : u ∈ S_set then Nat.find (hex_len u hu) else 0
  have hdist_iS : dist iS = 0 := by
    have hdef : dist iS = Nat.find (hex_len iS hiS) := by simp [dist, hiS]
    rw [hdef]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex_len iS hiS) ⟨[iS], rfl, by simp [hiS], rfl, rfl, List.isChain_singleton _⟩)
  have hex_par : ∀ u : Fin r, u ∈ S_set → u ≠ iS →
      ∃ v ∈ S_set, MoveArc G c u v ∧ dist v + 1 = dist u := by
    intro u hu huS
    have hdu : dist u = Nat.find (hex_len u hu) := by simp [dist, hu]
    rcases Nat.find_spec (hex_len u hu) with ⟨p, hlen, hmem, hhead, hlast, hchain⟩
    cases p with
    | nil => simp at hhead
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact False.elim (huS hlast)
      | cons b rest =>
        have hab : MoveArc G c u b := (List.isChain_cons_cons.mp hchain).1
        have hchain_t : (b :: rest).IsChain (MoveArc G c) := (List.isChain_cons_cons.mp hchain).2
        have hb : b ∈ S_set := hmem b (by simp)
        have hlast_t : (b :: rest).getLast? = some iS := by simpa [List.getLast?_cons_cons] using hlast
        have hmem_t : ∀ x ∈ b :: rest, x ∈ S_set := fun x hx => hmem x (List.mem_cons_of_mem u hx)
        have hdb : dist b = Nat.find (hex_len b hb) := by simp [dist, hb]
        have hdb_le : dist b ≤ rest.length := by
          rw [hdb]
          exact Nat.find_min' (hex_len b hb) ⟨b :: rest, rfl, hmem_t, rfl, hlast_t, hchain_t⟩
        have hdu_eq : dist u = rest.length + 1 := by
          rw [hdu]; simp only [List.length_cons] at hlen; omega
        have hdu_le : dist u ≤ dist b + 1 := by
          rw [hdu]
          rcases Nat.find_spec (hex_len b hb) with ⟨q, hqlen, hqmem, hqhead, hqlast, hqchain⟩
          have hqne : q ≠ [] := by intro h0; subst h0; simp at hqhead
          refine Nat.find_min' (hex_len u hu) ⟨u :: q, by simp [hqlen, hdb], ?_, rfl, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxq
            · exact hu
            · exact hqmem x hxq
          · cases q with
            | nil => exact False.elim (hqne rfl)
            | cons c cs => simpa [List.getLast?_cons_cons] using hqlast
          · cases q with
            | nil => exact False.elim (hqne rfl)
            | cons c cs =>
              simp only [List.head?_cons, Option.some.injEq] at hqhead
              subst c
              exact List.isChain_cons_cons.mpr ⟨hab, hqchain⟩
        refine ⟨b, hb, hab, by omega⟩
  let par : Fin r → Fin r := fun u =>
    if h : u ∈ S_set ∧ u ≠ iS then Classical.choose (hex_par u h.1 h.2) else iS
  refine ⟨par, dist, hdist_iS, fun u hu huS => ?_⟩
  have h : u ∈ S_set ∧ u ≠ iS := ⟨hu, huS⟩
  have hdef : par u = Classical.choose (hex_par u hu huS) := by simp [par, h]
  rw [hdef]
  exact Classical.choose_spec (hex_par u hu huS)

/-- Every non-root vertex in an in-tree `par` on `S_set` with `dist` reaches `iS` by following `par`
without visiting any leaf other than itself; and if `|S_set| ≥ 2`, there exists a leaf `L ∈ S_set \ {iS}`
(no `u ∈ S_set \ {iS}` has `par u = L`). -/
lemma exists_leaf_of_inTree {r : ℕ} {S_set : Finset (Fin r)} {iS : Fin r}
    {par : Fin r → Fin r} {dist : Fin r → ℕ}
    (hcard : 2 ≤ S_set.card) (hiS : iS ∈ S_set)
    (hpar : ∀ u ∈ S_set, u ≠ iS → par u ∈ S_set ∧ dist (par u) + 1 = dist u) :
    ∃ L ∈ S_set, L ≠ iS ∧ ∀ u ∈ S_set, u ≠ iS → par u ≠ L := by
  have hne : (S_set.erase iS).Nonempty := by
    have h1 : (S_set.erase iS).card + 1 = S_set.card := Finset.card_erase_add_one hiS
    exact Finset.card_pos.mp (by omega)
  obtain ⟨L, hL_mem, hL_max⟩ := Finset.exists_max_image (S_set.erase iS) dist hne
  have hLS : L ≠ iS := (Finset.mem_erase.mp hL_mem).1
  have hL_in : L ∈ S_set := (Finset.mem_erase.mp hL_mem).2
  refine ⟨L, hL_in, hLS, fun u hu huS hpar_eq => ?_⟩
  have hdu := (hpar u hu huS).2
  rw [hpar_eq] at hdu
  have hle := hL_max u (Finset.mem_erase.mpr ⟨huS, hu⟩)
  omega

/-- Every `u ∈ S_set` reaches `iS` in `S_set` avoiding any leaf `L ≠ u` of the in-tree. -/
lemma reachesIn_erase_leaf_of_inTree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {S_set : Finset (Fin r)} {iS L : Fin r}
    {par : Fin r → Fin r} {dist : Fin r → ℕ}
    (hdistS : dist iS = 0)
    (hpar : ∀ u ∈ S_set, u ≠ iS → par u ∈ S_set ∧ MoveArc G c u (par u) ∧ dist (par u) + 1 = dist u)
    (hleaf : ∀ u ∈ S_set, u ≠ iS → par u ≠ L) :
    ∀ u ∈ S_set, u ≠ L → ReachesIn G c (S_set.erase L) u iS := by
  suffices ∀ d : ℕ, ∀ u ∈ S_set, dist u = d → u ≠ L → ReachesIn G c (S_set.erase L) u iS from
    fun u hu huL => this (dist u) u hu rfl huL
  intro d
  induction d with
  | zero =>
    intro u hu hd huL
    have huS : u = iS := by
      by_contra hne
      have := (hpar u hu hne).2.2
      omega
    subst huS
    exact reachesIn_refl (Finset.mem_erase.mpr ⟨huL, hu⟩)
  | succ k ih =>
    intro u hu hd huL
    have huS : u ≠ iS := fun h => by rw [h, hdistS] at hd; omega
    obtain ⟨hp_in, hp_arc, hp_dist⟩ := hpar u hu huS
    have hpL : par u ≠ L := hleaf u hu huS
    have hstep : ReachesIn G c (S_set.erase L) u (par u) :=
      reachesIn_step (Finset.mem_erase.mpr ⟨huL, hu⟩) (Finset.mem_erase.mpr ⟨hpL, hp_in⟩) hp_arc
    exact reachesIn_trans hstep (ih (par u) hp_in (by omega) hpL)

end TerminalAndDominators

end KKOre
