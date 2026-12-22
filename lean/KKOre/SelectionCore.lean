module

public import KKOre.Basic
public import KKOre.AccessDom
public import KKOre.Balance
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 6.1 Core: Terminal States, Solo Exchanges, Extreme `2b+1` Exclusion, and Hard Components

Formalizes Section 6.1 of the paper (`main.tex`, lines 783–860):
- `IsTargetClass`: either `a = 1 ∧ X = iS` or `1 < a ∧ IsTerminal G c iS X`
- `TermState`: intermediate (possibly uncolored) payer state keeping all accessible classes
  `Y ∈ acc₀.erase X` fixed, maintaining an independent `Xset` of old size, payer set `D` of order
  `b * s + 1` meeting all accessible classes, and a retained outgoing witness when `X ≠ iS`
- `TermState.ore_D`, `TermState.ore_D_tight`
- `TermState.extend_near` and `TermState.extend_equal`
- Lemma 6.1 (`solo`): `TermState.solo_immovable`, `TermState.solo_adj_of_deg_le`, `TermState.swap`
- Extreme `2b + 1` exclusion: `TermState.degIn_D_le_two_mul_b`
- Hard components (`IsHardComp`: `K_{b+1}` for `b ≥ 3`, `IsOddCycleComp` for `b = 2`),
  regularity, containment of the insertion, isomorphism/equitability of all 1-vertex deletions,
  and balancing when no hard component is present (`balance_of_no_hardComp`).
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate

namespace KKOre

lemma mem_N_in {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {v u : V} : u ∈ N_in G U v ↔ G.Adj v u ∧ u ∈ U := by
  simp [N_in, SimpleGraph.mem_neighborFinset]

section HardComponents
open Classical

/-- A 2-regular connected graph of odd order `≥ 3` (an odd cycle component for `b = 2`). -/
def IsOddCycleComp {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  H.Connected ∧ Odd (Fintype.card W) ∧ 3 ≤ Fintype.card W ∧ ∀ u : W, H.degree u = 2

/-- A *hard component* at palette `b`: `K_{b+1}` when `b ≥ 3`, or an odd cycle component when `b = 2`. -/
def IsHardComp (b : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  (b = 2 ∧ IsOddCycleComp H) ∨ (3 ≤ b ∧ Nonempty (H ≃g completeGraph (Fin (b + 1))))

lemma isOddCycleComp_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e : H₁ ≃g H₂) (h : IsOddCycleComp H₁) : IsOddCycleComp H₂ := by
  rcases h with ⟨hconn, hodd, h3, hdeg⟩
  have : Nonempty W₂ := ⟨e hconn.nonempty.some⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun u v => ?_⟩
    have := hconn (e.symm u) (e.symm v)
    have hmap := this.map e.toHom
    simpa using hmap
  · rwa [← Fintype.card_congr e.toEquiv]
  · rwa [← Fintype.card_congr e.toEquiv]
  · intro u
    have h1 := e.degree_eq (e.symm u)
    rw [e.apply_symm_apply] at h1
    rw [h1]; exact hdeg (e.symm u)

/-- Every non-2-colorable graph `H` of Ore degree `≤ 4` contains a connected component satisfying
`IsOddCycleComp`. -/
theorem exists_oddCycleComp_of_not_colorable_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hore : HasOreDegreeLe H 4) (hnc : ¬ H.Colorable 2) :
    ∃ C : H.ConnectedComponent, IsOddCycleComp (H.induce C.supp) := by
  have hex_odd : ∃ n : ℕ, Odd n ∧ ∃ u : W, ∃ w : H.Walk u u, w.length = n := by
    by_contra hno
    push Not at hno
    apply hnc
    rw [SimpleGraph.two_colorable_iff_forall_loop_even]
    intro u w
    by_contra hneven
    exact hno w.length (Nat.not_even_iff_odd.mp hneven) u w rfl
  let m := Nat.find hex_odd
  have hm_spec : Odd m ∧ ∃ u : W, ∃ w : H.Walk u u, w.length = m := Nat.find_spec hex_odd
  have hm_min : ∀ n < m, ¬ (Odd n ∧ ∃ u : W, ∃ w : H.Walk u u, w.length = n) :=
    fun n hn => Nat.find_min hex_odd hn
  rcases hm_spec with ⟨hm_odd, u₀, w, hw_len⟩
  have hm_ge3 : 3 ≤ m := by
    rcases hm_odd with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hw1 : w.length = 1 := by omega
      cases w with
      | nil => simp at hw1
      | cons hadj w' =>
        cases w' with
        | nil => exact False.elim (H.loopless.irrefl _ hadj)
        | cons _ _ => simp at hw1
    · omega
  -- Minimal odd closed walk has `w.support.tail.Nodup`!
  have hnodup_tail : w.support.tail.Nodup := by
    by_contra hdup
    -- `w.support.tail` has length `m` and has a duplicate vertex `x`, splitting `w` into two
    -- strictly shorter closed walks whose lengths sum to `m`!
    rw [List.nodup_iff_injective_get] at hdup
    unfold Function.Injective at hdup
    push Not at hdup
    rcases hdup with ⟨i, j, hget, hij⟩
    -- WLOG `i.val < j.val`
    have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
    suffices hsplit : ∀ (a b : Fin w.support.tail.length), a.val < b.val →
        w.support.tail.get a = w.support.tail.get b → False by
      rcases hlt_or with hlt | hgt
      · exact hsplit i j hlt hget
      · exact hsplit j i hgt hget.symm
    intro a b hab hEq
    have hlen_supp : w.support.length = w.length + 1 := w.length_support
    have hlen_tail : w.support.tail.length = w.length := by
      rw [List.length_tail, hlen_supp]; omega
    -- Use `w.takeUntil` / `w.dropUntil`? Even cleaner: index vertices along `w` using `w.getVert`!
    have hgetVert_eq : ∀ k : Fin w.support.tail.length,
        w.support.tail.get k = w.getVert (k.val + 1) := by
      intro k
      have hk1 : k.val + 1 < w.support.length := by omega
      have h1 : w.support.tail.get k = w.support[k.val + 1]'hk1 := by
        rw [List.get_eq_getElem, List.getElem_tail]
      rw [h1, ← SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
    have hv_eq : w.getVert (a.val + 1) = w.getVert (b.val + 1) := by
      rw [← hgetVert_eq a, ← hgetVert_eq b, hEq]
    -- Split `w` at index `i₁ = a.val + 1` and `i₂ = b.val + 1` (`1 ≤ i₁ < i₂ ≤ w.length`)
    let i₁ := a.val + 1
    let i₂ := b.val + 1
    have hi₁_le : i₁ ≤ w.length := by omega
    have hi₂_le : i₂ ≤ w.length := by omega
    have hi₁_lt : i₁ < i₂ := by omega
    -- Build subwalk helper by induction on a walk!
    have hwalk_split : ∀ {x y : W} (q : H.Walk x y) (k : ℕ), k ≤ q.length →
        ∃ (q1 : H.Walk x (q.getVert k)) (q2 : H.Walk (q.getVert k) y),
          q1.length = k ∧ q2.length = q.length - k ∧
          ∀ j, k ≤ j → j ≤ q.length → q2.getVert (j - k) = q.getVert j := by
      intro x y q
      induction q with
      | nil =>
        intro k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        exact ⟨.nil, .nil, rfl, rfl, fun j hj1 hj2 => by simp [SimpleGraph.Walk.length_nil] at hj2; subst hj2; rfl⟩
      | @cons x z y hxz q' ih =>
        intro k hk
        cases k with
        | zero =>
          exact ⟨.nil, .cons hxz q', rfl, rfl, fun j _ _ => rfl⟩
        | succ k' =>
          have hk' : k' ≤ q'.length := by simp at hk; omega
          obtain ⟨q1, q2, h1, h2, hget'⟩ := ih k' hk'
          refine ⟨.cons hxz q1, q2, by simp [h1], by simp [h2], fun j hj1 hj2 => ?_⟩
          cases j with
          | zero => omega
          | succ j' =>
            have : j' + 1 - (k' + 1) = j' - k' := by omega
            rw [this]
            exact hget' j' (by omega) (by simp at hj2; omega)
    obtain ⟨w1, w23, hw1_len, hw23_len, hw23_get⟩ := hwalk_split w i₁ hi₁_le
    obtain ⟨w2, w3, hw2_len, hw3_len, _⟩ := hwalk_split w23 (i₂ - i₁) (by omega)
    have hmid_eq : w23.getVert (i₂ - i₁) = w.getVert i₁ := by
      rw [hw23_get i₂ (by omega) hi₂_le]
      exact hv_eq.symm
    -- Now `w2` is a closed walk from `w.getVert i₁` to `w23.getVert (i₂ - i₁) = w.getVert i₁` of length `i₂ - i₁`!
    -- And `w1.append (hmid_eq.symm ▸ w3)` is a closed walk from `u₀` to `u₀` of length `i₁ + (m - i₂)`!
    let loopA : H.Walk (w.getVert i₁) (w.getVert i₁) := w2.copy rfl hmid_eq
    let loopB : H.Walk u₀ u₀ := w1.append (w3.copy hmid_eq rfl)
    have hlenA : loopA.length = i₂ - i₁ := by simp [loopA, hw2_len]
    have hlenB : loopB.length = i₁ + (w.length - i₂) := by
      simp [loopB, hw1_len, hw3_len, hw23_len]; omega
    have hsum_len : loopA.length + loopB.length = m := by omega
    have hltA : loopA.length < m := by omega
    have hltB : loopB.length < m := by omega
    by_cases hoddA : Odd loopA.length
    · exact hm_min loopA.length hltA ⟨hoddA, w.getVert i₁, loopA, rfl⟩
    · have hevenA : Even loopA.length := Nat.not_odd_iff_even.mp hoddA
      have hoddB : Odd loopB.length := by
        rcases hm_odd with ⟨km, hkm⟩
        rcases hevenA with ⟨ka, hka⟩
        exact ⟨km - ka, by omega⟩
      exact hm_min loopB.length hltB ⟨hoddB, u₀, loopB, rfl⟩
  -- Now let `S : Finset W := w.support.tail.toFinset`. Every vertex in `S` has degree ≥ 2 inside `S`!
  let S : Finset W := w.support.tail.toFinset
  have hS_card : S.card = m := by
    rw [List.toFinset_card_of_nodup hnodup_tail, List.length_tail, w.length_support, hw_len]
    omega
  -- Map `f : Fin m → W := fun i => w.getVert i.val` is injective with cyclic adjacencies!
  have hf_inj : Function.Injective (fun i : Fin m => w.getVert i.val) := by
    intro i j hEq
    have hlen_tail : w.support.tail.length = m := by
      rw [List.length_tail, w.length_support, hw_len]; omega
    let idx : Fin m → Fin w.support.tail.length := fun k =>
      ⟨if k.val = 0 then m - 1 else k.val - 1, by split_ifs <;> omega⟩
    have hidx_get : ∀ k : Fin m, w.support.tail.get (idx k) = w.getVert k.val := by
      intro k
      have hgt : w.support.tail.get (idx k) = w.support[(idx k).val + 1]'(by
          rw [w.length_support, hw_len]; simp only [idx]; split_ifs <;> omega) := by
        rw [List.get_eq_getElem, List.getElem_tail]
      rw [hgt, ← SimpleGraph.Walk.getVert_eq_support_getElem w (by simp only [idx]; split_ifs <;> omega)]
      simp only [idx]
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        rw [← hw_len, w.getVert_length, SimpleGraph.Walk.getVert_zero]
      · simp only [hk0, ↓reduceIte, Nat.sub_add_cancel (by omega : 1 ≤ k.val)]
    have hidx_eq : idx i = idx j :=
      (List.nodup_iff_injective_get.mp hnodup_tail) (by
        rw [hidx_get i, hidx_get j]; exact hEq)
    have hval := congrArg Fin.val hidx_eq
    simp only [idx] at hval
    apply Fin.ext
    split_ifs at hval with hi0 hj0 hj0 <;> omega
  -- Cyclic edges `f i` adjacent to `f ((i + 1) % m)`!
  let nextIdx : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin m → Fin m := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hadj_next : ∀ i : Fin m, H.Adj (w.getVert i.val) (w.getVert (nextIdx i).val) := by
    intro i
    by_cases hlast : i.val + 1 = m
    · have hnext0 : (nextIdx i).val = 0 := by simp [nextIdx, hlast]
      rw [hnext0, SimpleGraph.Walk.getVert_zero]
      have h1 : H.Adj (w.getVert i.val) (w.getVert (i.val + 1)) :=
        w.adj_getVert_succ (by omega)
      have h2 : w.getVert (i.val + 1) = u₀ := by
        rw [hlast, ← hw_len]; exact w.getVert_length
      rwa [h2] at h1
    · have hnext : (nextIdx i).val = i.val + 1 := by
        simp [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnext]
      exact w.adj_getVert_succ (by omega)
  have hprev_next : ∀ i : Fin m, nextIdx (prevIdx i) = i := by
    intro i
    apply Fin.ext
    simp only [nextIdx, prevIdx]
    have hi : i.val < m := i.isLt
    by_cases hi0 : i.val = 0
    · rw [hi0]; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ m)]
    · have h1 : (i.val + m - 1) % m = i.val - 1 := by
        have : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
  have hnext_ne_prev : ∀ i : Fin m, nextIdx i ≠ prevIdx i := by
    intro i hEq
    have hval := congrArg Fin.val hEq
    simp only [nextIdx, prevIdx] at hval
    have hi : i.val < m := i.isLt
    by_cases hi0 : i.val = 0
    · rw [hi0] at hval
      simp [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hval
      omega
    · by_cases hlast : i.val + 1 = m
      · rw [hlast] at hval
        have h1 : (i.val + m - 1) % m = m - 2 := by
          have : i.val + m - 1 = (m - 2) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_self, h1] at hval; omega
      · have h1 : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (i.val + m - 1) % m = i.val - 1 := by
          have : i.val + m - 1 = (i.val - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hval; omega
  -- Every vertex `f i` has `H.degree (f i) ≥ 2`!
  have hdeg_ge2 : ∀ i : Fin m, 2 ≤ H.degree (w.getVert i.val) := by
    intro i
    have h1 : H.Adj (w.getVert i.val) (w.getVert (nextIdx i).val) := hadj_next i
    have h2 : H.Adj (w.getVert i.val) (w.getVert (prevIdx i).val) := by
      have := hadj_next (prevIdx i)
      rw [hprev_next i] at this
      exact this.symm
    have hne : w.getVert (nextIdx i).val ≠ w.getVert (prevIdx i).val :=
      fun h => hnext_ne_prev i (hf_inj h)
    have hsub : ({w.getVert (nextIdx i).val, w.getVert (prevIdx i).val} : Finset W) ⊆
        H.neighborFinset (w.getVert i.val) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard
  -- By `HasOreDegreeLe H 4`, every vertex `f i` has `H.degree (f i) = 2`!
  have hdeg_eq2 : ∀ i : Fin m, H.degree (w.getVert i.val) = 2 := by
    intro i
    have h1 := hdeg_ge2 i
    have h2 := hdeg_ge2 (nextIdx i)
    have hsum := hore _ _ (hadj_next i)
    omega
  -- Define the `m`-cycle graph on `Fin m` and embed it via `f`!
  let Cyc : SimpleGraph (Fin m) :=
    { Adj := fun i j => j = nextIdx i ∨ i = nextIdx j
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => by
        rcases h with h | h
        · have hval := congrArg Fin.val h
          simp only [nextIdx] at hval
          have hi : i.val < m := i.isLt
          by_cases hlast : i.val + 1 = m
          · rw [hlast, Nat.mod_self] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
        · have hval := congrArg Fin.val h
          simp only [nextIdx] at hval
          have hi : i.val < m := i.isLt
          by_cases hlast : i.val + 1 = m
          · rw [hlast, Nat.mod_self] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega⟩ }
  have hCyc_conn : Cyc.Connected := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hreach0 : ∀ k : ℕ, (hk : k < m) → Cyc.Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k' ih =>
        intro hk
        have hstep : Cyc.Adj ⟨k', by omega⟩ ⟨k' + 1, hk⟩ := by
          left; apply Fin.ext; simp [nextIdx, Nat.mod_eq_of_lt hk]
        exact (ih (by omega)).trans hstep.reachable
    refine ⟨fun i j => (hreach0 i.val i.isLt).symm.trans (hreach0 j.val j.isLt)⟩
  have hCyc_deg : ∀ i : Fin m, Cyc.degree i = 2 := by
    intro i
    have hnbr : Cyc.neighborFinset i = {nextIdx i, prevIdx i} := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Cyc]
      constructor
      · rintro (rfl | h)
        · left; rfl
        · right
          have h1 := congrArg prevIdx h
          have hpn : prevIdx (nextIdx j) = j := by
            apply Fin.ext; simp only [prevIdx, nextIdx]
            have hj : j.val < m := j.isLt
            by_cases hlast : j.val + 1 = m
            · rw [hlast, Nat.mod_self]
              have : (0 + m - 1) % m = m - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
              rw [this]; omega
            · have hlt : j.val + 1 < m := by omega
              rw [Nat.mod_eq_of_lt hlt]
              have : j.val + 1 + m - 1 = j.val + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          rw [hpn] at h1; exact h1.symm
      · rintro (rfl | rfl)
        · left; rfl
        · right; exact (hprev_next i).symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_pair (hnext_ne_prev i)]
  let fHom : Cyc →g H :=
    { toFun := fun i => w.getVert i.val
      map_rel' := by
        intro i j hij
        rcases hij with rfl | rfl
        · exact hadj_next i
        · exact (hadj_next j).symm }
  obtain ⟨C, _, ⟨ψ⟩⟩ := saturated_subgraph_is_component hore hCyc_conn
    (fun i => by rw [hCyc_deg i]; omega)
    (fun i j _ => by rw [hCyc_deg i, hCyc_deg j])
    fHom hf_inj
  refine ⟨C, isOddCycleComp_of_iso ψ.symm ⟨hCyc_conn, ?_, ?_, hCyc_deg⟩⟩
  · simpa [Fintype.card_fin] using hm_odd
  · simpa [Fintype.card_fin] using hm_ge3

/-- Deleting any single vertex `p` from an odd cycle component `H` leaves a connected bipartite
graph of even order `|W| - 1` and max degree `≤ 2`, which admits an equitable 2-coloring with
equal color classes (and `p`'s two neighbors are the unique degree-1 vertices of `H - p`). -/
lemma oddCycleComp_delete_props {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hodd : IsOddCycleComp H) (p : W) :
    (H.induce {u : W | u ≠ p}).Connected ∧
    (H.induce {u : W | u ≠ p}).Colorable 2 ∧
    EquitablyColorableFin (H.induce {u : W | u ≠ p}) 2 ∧
    ∀ u : {u : W | u ≠ p},
      (H.induce {u : W | u ≠ p}).degree u = if H.Adj p u.1 then 1 else 2 := by
  rcases hodd with ⟨hconn, hcard_odd, hcard3, hdeg⟩
  let S : Set W := {u : W | u ≠ p}
  have hdegS : ∀ u : S, (H.induce S).degree u = if H.Adj p u.1 then 1 else 2 := by
    intro u
    have hcard_all : (H.neighborFinset u.1).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u.1
    have hbij : (H.induce S).degree u = ((H.neighborFinset u.1).erase p).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        exact Finset.mem_erase.mpr ⟨x.2, (H.mem_neighborFinset _ _).mpr hx⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyp, hyN⟩
        exact ⟨⟨y, hyp⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((H.mem_neighborFinset _ _).mp hyN), rfl⟩
    rw [hbij]
    by_cases hp : H.Adj p u.1
    · simp only [hp, ↓reduceIte]
      have hp_mem : p ∈ H.neighborFinset u.1 := (H.mem_neighborFinset _ _).mpr hp.symm
      have := Finset.card_erase_add_one hp_mem
      omega
    · simp only [hp, ↓reduceIte]
      have hp_not : p ∉ H.neighborFinset u.1 := fun h => hp ((H.mem_neighborFinset _ _).mp h).symm
      rw [Finset.erase_eq_of_notMem hp_not, hcard_all]
  -- Handshaking lemma on any connected component `K` of `H.induce S`:
  -- Every component `K` must contain a vertex adjacent to `p` (since `H` is connected),
  -- and has an even number of vertices of odd degree (i.e. neighbors of `p`). Since `p` has only 2
  -- neighbors total, there can be only ONE connected component!
  have hconnS : (H.induce S).Connected := by
    have hneS : Nonempty S := by
      have hcardS : Fintype.card S = Fintype.card W - 1 := by
        have h1 := Fintype.card_subtype_compl (fun u : W => u = p)
        have hcu : Fintype.card {u : W // u = p} = 1 := Fintype.card_unique
        rw [hcu] at h1; convert h1; rfl
      exact Fintype.card_pos_iff.mp (by omega)
    -- Every component `K` of `H.induce S` has at least one neighbor of `p` in `H`, and an even number of them!
    have hK_ge2 : ∀ K : (H.induce S).ConnectedComponent,
        2 ≤ (Finset.univ.filter (fun u : S => u ∈ K.supp ∧ H.Adj p u.1)).card := by
      intro K
      obtain ⟨w₀, hw₀⟩ := K.exists_rep
      have hw₀' : (H.induce S).connectedComponentMk w₀ = K := hw₀
      have hw₀_mem : w₀ ∈ K.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hw₀'
      -- `w₀` reaches `p` in `H`; take the last vertex before first hitting `p` → a vertex in `K` adjacent to `p`!
      have hex_adj : ∃ u : S, u ∈ K.supp ∧ H.Adj p u.1 := by
        obtain ⟨q⟩ := hconn w₀.1 p
        have hwalk : ∀ {x y : W} (r : H.Walk x y), y = p → (hx : x ≠ p) →
            (⟨x, hx⟩ : S) ∈ K.supp → ∃ u : S, u ∈ K.supp ∧ H.Adj p u.1 := by
          intro x y r
          induction r with
          | nil => intro hyp hx; exact False.elim (hx hyp)
          | @cons x y z hxy r' ih =>
            intro hzp hx hxK
            by_cases hy : y = p
            · subst hy; exact ⟨⟨x, hx⟩, hxK, hxy.symm⟩
            · have hyK : (⟨y, hy⟩ : S) ∈ K.supp := by
                rw [ConnectedComponent.mem_supp_iff] at hxK ⊢
                exact (ConnectedComponent.eq.mpr (show (H.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy).reachable).symm.trans hxK
              exact ih hzp hy hyK
        exact hwalk q rfl w₀.2 hw₀_mem
      -- Sum of degrees inside `K` is even (`SimpleGraph.sum_degrees_eq_twice_card_edges`), and
      -- each vertex in `K` has degree 1 (if adj to `p`) or 2 (if not)!
      have hdegK : ∀ u : K.supp, ((H.induce S).induce K.supp).degree u = (H.induce S).degree u.1 := by
        intro u
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro x hx
          exact ((H.induce S).mem_neighborFinset _ _).mpr (((H.induce S).induce K.supp).mem_neighborFinset _ _ |>.mp hx)
        · intro y hy
          have hadj : (H.induce S).Adj u.1 y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          have hyK : y ∈ K.supp := by
            have huK := u.2
            rw [ConnectedComponent.mem_supp_iff] at huK ⊢
            exact (ConnectedComponent.eq.mpr hadj.reachable).symm.trans huK
          exact ⟨⟨y, hyK⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
      have hsum_even : Even (∑ u : K.supp, ((H.induce S).induce K.supp).degree u) := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
        exact ⟨_, two_mul _⟩
      -- Express sum as `2 * |K| - |{u ∈ K | H.Adj p u.1}|`!
      let A_K := Finset.univ.filter (fun u : S => u ∈ K.supp ∧ H.Adj p u.1)
      let B_K := Finset.univ.filter (fun u : S => u ∈ K.supp ∧ ¬ H.Adj p u.1)
      have hsum_eq : ∑ u : K.supp, ((H.induce S).induce K.supp).degree u = A_K.card + 2 * B_K.card := by
        have h1 : ∑ u : K.supp, ((H.induce S).induce K.supp).degree u =
            ∑ u ∈ Finset.univ.filter (fun u : S => u ∈ K.supp), (H.induce S).degree u := by
          refine Finset.sum_bij (fun u _ => u.1) (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
            (fun u _ => hdegK u)
        rw [h1]
        have hpart : Finset.univ.filter (fun u : S => u ∈ K.supp) = A_K ∪ B_K := by
          ext u; simp only [A_K, B_K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        have hdisj : Disjoint A_K B_K := by
          rw [Finset.disjoint_left]; intro u ha hb
          exact (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp ha).2.2
        rw [hpart, Finset.sum_union hdisj]
        have hA : ∑ u ∈ A_K, (H.induce S).degree u = A_K.card := by
          calc ∑ u ∈ A_K, (H.induce S).degree u
              = ∑ _u ∈ A_K, 1 := Finset.sum_congr rfl (fun u hu => by
                  rw [hdegS u]; simp [(Finset.mem_filter.mp hu).2.2])
            _ = A_K.card := by simp
        have hB : ∑ u ∈ B_K, (H.induce S).degree u = 2 * B_K.card := by
          calc ∑ u ∈ B_K, (H.induce S).degree u
              = ∑ _u ∈ B_K, 2 := Finset.sum_congr rfl (fun u hu => by
                  rw [hdegS u]; simp [(Finset.mem_filter.mp hu).2.2])
            _ = 2 * B_K.card := by simp [mul_comm]
        rw [hA, hB]
      rw [hsum_eq] at hsum_even
      have hA_even : Even A_K.card := by
        rcases hsum_even with ⟨t, ht⟩
        exact ⟨t - B_K.card, by omega⟩
      have hA_pos : 0 < A_K.card := by
        rcases hex_adj with ⟨u, huK, hpu⟩
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK, hpu⟩⟩
      change 2 ≤ A_K.card
      rcases hA_even with ⟨t, ht⟩; omega
    -- Total neighbors of `p` in `S` is `H.degree p = 2`, so two distinct components would need `2 + 2 = 4 ≤ 2`, impossible!
    refine ⟨fun u v => ?_⟩
    by_contra hnr
    let Ku := (H.induce S).connectedComponentMk u
    let Kv := (H.induce S).connectedComponentMk v
    have hK_ne : Ku ≠ Kv := fun h => hnr (ConnectedComponent.eq.mp h)
    let Au := Finset.univ.filter (fun x : S => x ∈ Ku.supp ∧ H.Adj p x.1)
    let Av := Finset.univ.filter (fun x : S => x ∈ Kv.supp ∧ H.Adj p x.1)
    have hdisj : Disjoint Au Av := by
      rw [Finset.disjoint_left]; intro x ha hb
      have h1 := (Finset.mem_filter.mp ha).2.1
      have h2 := (Finset.mem_filter.mp hb).2.1
      rw [ConnectedComponent.mem_supp_iff] at h1 h2
      exact hK_ne (h1.symm.trans h2)
    have hsub : (Au ∪ Av).image Subtype.val ⊆ H.neighborFinset p := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.mp hx with ha | hb
      · exact (Finset.mem_filter.mp ha).2.2
      · exact (Finset.mem_filter.mp hb).2.2
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_union_of_disjoint hdisj,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg p] at hcard_le
    have hu2 : 2 ≤ Au.card := hK_ge2 Ku
    have hv2 : 2 ≤ Av.card := hK_ge2 Kv
    omega
  -- `H.induce S` has max degree ≤ 2 and contains a degree-1 vertex (any neighbor of `p`), so it has
  -- NO 2-regular connected component — hence by `exists_oddCycleComp_of_not_colorable_two` it IS 2-colorable!
  have hmax2 : ∀ u : S, (H.induce S).degree u ≤ 2 := fun u => by rw [hdegS u]; split_ifs <;> omega
  have hcol2 : (H.induce S).Colorable 2 := by
    by_contra hnc
    have horeS : HasOreDegreeLe (H.induce S) 4 := fun u v _ => by
      have := hmax2 u; have := hmax2 v; omega
    obtain ⟨C, hC⟩ := exists_oddCycleComp_of_not_colorable_two horeS hnc
    -- Since `H.induce S` is connected, `C.supp = Set.univ`, so every vertex of `S` has degree 2,
    -- contradicting that `p` has a neighbor in `S` (of degree 1)!
    have hex_p : ∃ u : S, H.Adj p u.1 := by
      have hne : (H.neighborFinset p).Nonempty :=
        Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg p]; omega)
      rcases hne with ⟨y, hy⟩
      have hpy : H.Adj p y := (H.mem_neighborFinset _ _).mp hy
      exact ⟨⟨y, hpy.ne.symm⟩, hpy⟩
    rcases hex_p with ⟨u, hpu⟩
    have hu_in_C : u ∈ C.supp := by
      obtain ⟨w₀, hw₀⟩ := C.exists_rep
      have hw₀' : (H.induce S).connectedComponentMk w₀ = C := hw₀
      rw [ConnectedComponent.mem_supp_iff, ← hw₀', ConnectedComponent.eq]
      exact hconnS u w₀
    have hdeg_C : ((H.induce S).induce C.supp).degree ⟨u, hu_in_C⟩ = 2 := hC.2.2.2 ⟨u, hu_in_C⟩
    have hdeg_le : ((H.induce S).induce C.supp).degree ⟨u, hu_in_C⟩ ≤ (H.induce S).degree u := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      exact Fintype.card_le_of_injective
        (fun x => (⟨x.1.1, x.2⟩ : (H.induce S).neighborSet u))
        (fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
    have hdu1 : (H.induce S).degree u = 1 := by rw [hdegS u]; simp [hpu]
    omega
  refine ⟨hconnS, hcol2, equitable_two_of_connected_bipartite_maxDeg_le_two (H.induce S) hconnS hcol2 hmax2, hdegS⟩

/-- Every vertex in a `b`-hard component has internal degree `b`. -/
lemma hardComp_degree {b : ℕ} {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hhard : IsHardComp b H) (u : W) : H.degree u = b := by
  rcases hhard with ⟨rfl, _, _, _, hdeg⟩ | ⟨_, ⟨φ⟩⟩
  · exact hdeg u
  · have h1 := φ.degree_eq u
    rw [degree_completeGraph] at h1
    exact h1.symm.trans (by omega)

/-- Every `b`-hard component is connected. -/
lemma hardComp_connected {b : ℕ} {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hhard : IsHardComp b H) : H.Connected := by
  rcases hhard with ⟨_, hconn, _⟩ | ⟨hb3, ⟨φ⟩⟩
  · exact hconn
  · have : Nonempty W := ⟨φ.symm ⟨0, by omega⟩⟩
    refine ⟨fun u v => ?_⟩
    have h1 := (completeGraph_connected_of_pos (n := b + 1) (by omega)) (φ u) (φ v)
    simpa using h1.map φ.symm.toHom

/-- Deleting ANY vertex from a `b`-hard component leaves a connected graph admitting an equitable
`b`-coloring with equal color classes! -/
lemma hardComp_delete_connected_and_equitable {b : ℕ} {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hhard : IsHardComp b H) (p : W) :
    (H.induce {u : W | u ≠ p}).Connected ∧
    EquitablyColorableFin (H.induce {u : W | u ≠ p}) b := by
  rcases hhard with ⟨rfl, hodd⟩ | ⟨hb3, ⟨φ⟩⟩
  · obtain ⟨hconn, _, heq, _⟩ := oddCycleComp_delete_props hodd p
    exact ⟨hconn, heq⟩
  · -- `H ≃g K_{b+1}`, so `H - p ≃g K_b`!
    have hcard : Fintype.card {u : W | u ≠ p} = b := by
      have h1 : Fintype.card W = b + 1 := by
        simpa [Fintype.card_fin] using Fintype.card_congr φ.toEquiv
      have h2 := Fintype.card_subtype_compl (fun u : W => u = p)
      have hcu : Fintype.card {u : W // u = p} = 1 := Fintype.card_unique
      rw [hcu] at h2
      have h3 : Fintype.card {u : W | u ≠ p} = Fintype.card W - 1 := by convert h2; rfl
      omega
    have hconn : (H.induce {u : W | u ≠ p}).Connected := by
      have : Nonempty {u : W | u ≠ p} := Fintype.card_pos_iff.mp (by omega)
      refine ⟨fun x y => ?_⟩
      by_cases hxy : x = y
      · subst hxy; exact SimpleGraph.Reachable.refl _
      · have hadj : H.Adj x.1 y.1 := φ.map_adj_iff.mp (fun h => hxy (Subtype.ext (φ.injective h)))
        exact (show (H.induce {u : W | u ≠ p}).Adj x y from hadj).reachable
    have heq : EquitablyColorableFin (H.induce {u : W | u ≠ p}) b := by
      let e : {u : W | u ≠ p} ≃ Fin b := Fintype.equivFinOfCardEq hcard
      refine ⟨e, fun x y hxy he => hxy.ne (e.injective he), fun i j => ?_⟩
      have h1 : ∀ k : Fin b, (Finset.univ.filter (fun x : {u : W | u ≠ p} => e x = k)).card = 1 := by
        intro k
        have : Finset.univ.filter (fun x : {u : W | u ≠ p} => e x = k) = {e.symm k} := by
          ext x; simp [Equiv.eq_symm_apply]
        rw [this, Finset.card_singleton]
      rw [h1 i, h1 j]; omega
    exact ⟨hconn, heq⟩

/-- If `H` has `θ(H) ≤ 2b` (`b ≥ 2`) and NO connected component of `H` is a hard component,
then `H` has no hard obstruction (`b = 2 → H.Colorable 2` and `3 ≤ b → H.CliqueFree (b + 1)`). -/
lemma no_hard_obstruction_of_no_hardComp {b : ℕ} {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hb2 : 2 ≤ b) (hore : HasOreDegreeLe H (2 * b))
    (hno : ∀ C : H.ConnectedComponent, ¬ IsHardComp b (H.induce C.supp)) :
    (b = 2 → H.Colorable 2) ∧ (3 ≤ b → H.CliqueFree (b + 1)) := by
  refine ⟨fun hb => ?_, fun hb3 t ht => ?_⟩
  · subst hb
    by_contra hnc
    obtain ⟨C, hC⟩ := exists_oddCycleComp_of_not_colorable_two hore hnc
    exact hno C (Or.inl ⟨rfl, hC⟩)
  · have e : Fin (b + 1) ≃ t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ht.card_eq])).symm
    let f : completeGraph (Fin (b + 1)) →g H :=
      { toFun := fun i => (e i).1
        map_rel' := fun {i j} hij => ht.isClique (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h))) }
    have hf : Function.Injective f := fun i j h => e.injective (Subtype.ext h)
    obtain ⟨C, _, ⟨ψ⟩⟩ := saturated_subgraph_is_component hore
      (completeGraph_connected_of_pos (by omega))
      (fun u => by rw [degree_completeGraph]; omega)
      (fun u v _ => by rw [degree_completeGraph, degree_completeGraph]; omega)
      f hf
    exact hno C (Or.inr ⟨hb3, ⟨ψ⟩⟩)

/-- Helper: splicing an equal `b`-coloring `cCu` of `C \ {u}` into an equitable `b`-coloring `cP`
of `W \ {p}` (where `p, u ∈ C` and `cP` has equal color counts on `C \ {p}`) yields an equitable
`b`-coloring of `W \ {u}`. -/
private lemma equitable_of_replace_comp {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {b s : ℕ} (C : H.ConnectedComponent)
    {p u : W} (hp_mem : p ∈ C.supp) (hu : u ∈ C.supp)
    (hcard : Fintype.card W = b * s + 1)
    (cP : {x : W | x ≠ p} → Fin b)
    (hcP_prop : IsProper (H.induce {x : W | x ≠ p}) cP)
    (hcP_eq : ∀ i j : Fin b, (colorClass cP i).card ≤ (colorClass cP j).card + 1)
    (hcP_C_eq : ∀ i j : Fin b,
      (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp ∧ cP x = i)).card =
      (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp ∧ cP x = j)).card)
    (cCu : {z : C.supp | z ≠ ⟨u, hu⟩} → Fin b)
    (hcCu_prop : IsProper ((H.induce C.supp).induce {z : C.supp | z ≠ ⟨u, hu⟩}) cCu)
    (hcCu_all_eq : ∀ i j : Fin b, (colorClass cCu i).card = (colorClass cCu j).card) :
    EquitablyColorableFin (H.induce {x : W | x ≠ u}) b := by
  let cU : {x : W | x ≠ u} → Fin b := fun x =>
    if hxC : x.1 ∈ C.supp then cCu ⟨⟨x.1, hxC⟩, fun h => x.2 (congrArg Subtype.val h)⟩
    else cP ⟨x.1, fun h => hxC (h ▸ hp_mem)⟩
  have hcU_in : ∀ (x : {x : W | x ≠ u}) (hx : x.1 ∈ C.supp),
      cU x = cCu ⟨⟨x.1, hx⟩, fun h => x.2 (congrArg Subtype.val h)⟩ := fun _ hx => by
    simp only [cU, hx, ↓reduceDIte]
  have hcU_out : ∀ (x : {x : W | x ≠ u}) (hx : x.1 ∉ C.supp),
      cU x = cP ⟨x.1, fun h => hx (h ▸ hp_mem)⟩ := fun _ hx => by
    simp only [cU, hx, ↓reduceDIte]
  refine ⟨cU, ?_, ?_⟩
  · intro x y hxy
    have hHxy : H.Adj x.1 y.1 := hxy
    by_cases hxC : x.1 ∈ C.supp
    · have hyC : y.1 ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hxC ⊢
        exact (ConnectedComponent.eq.mpr hHxy.reachable).symm.trans hxC
      rw [hcU_in x hxC, hcU_in y hyC]
      exact hcCu_prop _ _ hHxy
    · have hyC : y.1 ∉ C.supp := fun hyC => hxC (by
        rw [ConnectedComponent.mem_supp_iff] at hyC ⊢
        exact (ConnectedComponent.eq.mpr hHxy.reachable).trans hyC)
      rw [hcU_out x hxC, hcU_out y hyC]
      exact hcP_prop _ _ hHxy
  · have hcard_P : Fintype.card {x : W | x ≠ p} = b * s := by
      have h1 := Fintype.card_subtype_compl (fun x : W => x = p)
      have hcu : Fintype.card {x : W // x = p} = 1 := Fintype.card_unique
      rw [hcu] at h1
      have h2 : Fintype.card {x : W | x ≠ p} = Fintype.card W - 1 := by convert h1; rfl
      omega
    have hcP_all_s : ∀ k : Fin b, (colorClass cP k).card = s := by
      have hsum : ∑ k : Fin b, (colorClass cP k).card = b * s := by
        rw [← hcard_P, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := cP) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]; rfl
      intro k; by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ∀ j : Fin b, (colorClass cP j).card ≤ s := fun j => by
          have := hcP_eq j k; omega
        have hlt' := Finset.sum_lt_sum (fun j _ => hle j) ⟨k, Finset.mem_univ k, hlt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt'; omega
      · have hge : ∀ j : Fin b, s ≤ (colorClass cP j).card := fun j => by
          have := hcP_eq k j; omega
        have hgt' := Finset.sum_lt_sum (fun j _ => hge j) ⟨k, Finset.mem_univ k, hgt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hgt'; omega
    have hsplit_P : ∀ k : Fin b,
        (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp ∧ cP x = k)).card +
        (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∉ C.supp ∧ cP x = k)).card = s := by
      intro k
      have h1 : Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp ∧ cP x = k) ∪
          Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∉ C.supp ∧ cP x = k) = colorClass cP k := by
        ext x; simp only [colorClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have h2 : Disjoint (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp ∧ cP x = k))
          (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∉ C.supp ∧ cP x = k)) := by
        rw [Finset.disjoint_left]; intro x ha hb
        exact (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp ha).2.1
      rw [← Finset.card_union_of_disjoint h2, h1, hcP_all_s k]
    have hsplit_U : ∀ k : Fin b,
        (colorClass cU k).card = (colorClass cCu k).card +
        (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∉ C.supp ∧ cP x = k)).card := by
      intro k
      have h1 : (colorClass cU k).card =
          (Finset.univ.filter (fun x : {x : W | x ≠ u} => x.1 ∈ C.supp ∧ cU x = k)).card +
          (Finset.univ.filter (fun x : {x : W | x ≠ u} => x.1 ∉ C.supp ∧ cU x = k)).card := by
        have hu1 : Finset.univ.filter (fun x : {x : W | x ≠ u} => x.1 ∈ C.supp ∧ cU x = k) ∪
            Finset.univ.filter (fun x : {x : W | x ≠ u} => x.1 ∉ C.supp ∧ cU x = k) = colorClass cU k := by
          ext x; simp only [colorClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hu2 : Disjoint (Finset.univ.filter (fun x : {x : W | x ≠ u} => x.1 ∈ C.supp ∧ cU x = k))
            (Finset.univ.filter (fun x : {x : W | x ≠ u} => x.1 ∉ C.supp ∧ cU x = k)) := by
          rw [Finset.disjoint_left]; intro x ha hb
          exact (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp ha).2.1
        rw [← Finset.card_union_of_disjoint hu2, hu1]
      have hA : (Finset.univ.filter (fun x : {x : W | x ≠ u} => x.1 ∈ C.supp ∧ cU x = k)).card =
          (colorClass cCu k).card := by
        refine Finset.card_bij
          (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2.1⟩, fun h => x.2 (congrArg Subtype.val h)⟩)
          ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {z : C.supp | z ≠ ⟨u, hu⟩} => z.1.1) h)) ?_
        · intro x hx
          have hxC : x.1 ∈ C.supp := (Finset.mem_filter.mp hx).2.1
          have hcx : cU x = k := (Finset.mem_filter.mp hx).2.2
          rw [hcU_in x hxC] at hcx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩
        · rintro ⟨⟨z0, hz0⟩, hzu⟩ hz
          have hcz : cCu ⟨⟨z0, hz0⟩, hzu⟩ = k := (Finset.mem_filter.mp hz).2
          refine ⟨⟨z0, fun h => hzu (Subtype.ext h)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0, ?_⟩, Subtype.ext (Subtype.ext rfl)⟩
          rw [hcU_in ⟨z0, fun h => hzu (Subtype.ext h)⟩ hz0]
          exact hcz
      have hB : (Finset.univ.filter (fun x : {x : W | x ≠ u} => x.1 ∉ C.supp ∧ cU x = k)).card =
          (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∉ C.supp ∧ cP x = k)).card := by
        refine Finset.card_bij
          (fun x hx => ⟨x.1, fun h => (Finset.mem_filter.mp hx).2.1 (h ▸ hp_mem)⟩)
          ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {x : W | x ≠ p} => z.1) h)) ?_
        · intro x hx
          have hxC : x.1 ∉ C.supp := (Finset.mem_filter.mp hx).2.1
          have hcx : cU x = k := (Finset.mem_filter.mp hx).2.2
          rw [hcU_out x hxC] at hcx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC, hcx⟩
        · rintro ⟨y0, hyp⟩ hy
          have hyC : y0 ∉ C.supp := (Finset.mem_filter.mp hy).2.1
          have hcy : cP ⟨y0, hyp⟩ = k := (Finset.mem_filter.mp hy).2.2
          refine ⟨⟨y0, fun h => hyC (h ▸ hu)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC, ?_⟩, Subtype.ext rfl⟩
          rw [hcU_out ⟨y0, fun h => hyC (h ▸ hu)⟩ hyC]; exact hcy
      rw [h1, hA, hB]
    intro i j
    change (colorClass cU i).card ≤ (colorClass cU j).card + 1
    rw [hsplit_U i, hsplit_U j, hcCu_all_eq i j]
    have hP1 := hsplit_P i
    have hP2 := hsplit_P j
    have hCeq := hcP_C_eq i j
    omega

/-- For `H` with `θ(H) ≤ 2b` (`b ≥ 2`), if `H` has a hard component `C` and `H - p` is properly
`b`-colorable, then `p ∈ C.supp`, and deleting ANY vertex `u ∈ C.supp` leaves `H - u` admitting
an equitable `b`-coloring whenever `H - p` admits one of equal class sizes `s`! -/
lemma hardComp_contains_and_deletable {b s : ℕ} {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hb2 : 2 ≤ b)
    (C : H.ConnectedComponent) (hC : IsHardComp b (H.induce C.supp))
    (p : W) (hdel_p : EquitablyColorableFin (H.induce {u : W | u ≠ p}) b)
    (hcard_W : Fintype.card W = b * s + 1) :
    p ∈ C.supp ∧ ∀ u ∈ C.supp, EquitablyColorableFin (H.induce {x : W | x ≠ u}) b := by
  -- First `p ∈ C.supp`: otherwise `H.induce C.supp` embeds into `H.induce {u | u ≠ p}`, which is `b`-colorable,
  -- impossible since a hard component is NOT `b`-colorable!
  have hnot_col_C : ¬ (H.induce C.supp).Colorable b := by
    rcases hC with ⟨rfl, hodd⟩ | ⟨hb3, ⟨φ⟩⟩
    · -- An odd cycle component has an odd closed walk? Wait: easier — if 2-colorable, every vertex has
      -- degree 2, so the two color classes have equal sum of degrees `2|A| = 2|B|` → `|A| = |B|` → `|C|` is EVEN!
      rintro ⟨col⟩
      let A := Finset.univ.filter (fun x : C.supp => col x = 0)
      let B := Finset.univ.filter (fun x : C.supp => col x = 1)
      have hpart : A.card + B.card = Fintype.card C.supp := by
        have h1 : A ∪ B = Finset.univ := by
          ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          generalize hfc : col x = cx; fin_cases cx <;> simp
        have h2 : Disjoint A B := by
          rw [Finset.disjoint_left]; intro x ha hb
          have hha := (Finset.mem_filter.mp ha).2
          have hhb := (Finset.mem_filter.mp hb).2
          rw [hha] at hhb; exact absurd hhb (by decide)
        rw [← Finset.card_union_of_disjoint h2, h1, Finset.card_univ]
      -- Double count edges between `A` and `B`: `2 * |A| = 2 * |B|`!
      have hcnt : ∑ x ∈ A, (H.induce C.supp).degree x = ∑ y ∈ B, (H.induce C.supp).degree y := by
        have hA_eq : ∑ x ∈ A, (H.induce C.supp).degree x =
            ∑ x ∈ A, (B.filter (fun y => (H.induce C.supp).Adj x y)).card := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, B, Finset.mem_univ, true_and]
          refine ⟨fun hxy => ⟨?_, hxy⟩, fun h => h.2⟩
          have hx0 := (Finset.mem_filter.mp hx).2
          have hne := col.valid hxy
          rw [hx0] at hne
          generalize hfc : col y = cy; rw [hfc] at hne; fin_cases cy
          · exact False.elim (hne rfl)
          · rfl
        have hB_eq : ∑ y ∈ B, (H.induce C.supp).degree y =
            ∑ y ∈ B, (A.filter (fun x => (H.induce C.supp).Adj y x)).card := by
          refine Finset.sum_congr rfl (fun y hy => ?_)
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext x
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, A, Finset.mem_univ, true_and]
          refine ⟨fun hyx => ⟨?_, hyx⟩, fun h => h.2⟩
          have hy1 := (Finset.mem_filter.mp hy).2
          have hne := col.valid hyx
          rw [hy1] at hne
          generalize hfc : col x = cx; rw [hfc] at hne; fin_cases cx
          · rfl
          · exact False.elim (hne rfl)
        rw [hA_eq, hB_eq]
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        by_cases hxy : H.Adj x.1 y.1
        · simp [hxy, hxy.symm]
        · have hyx : ¬ H.Adj y.1 x.1 := fun h => hxy h.symm
          simp [hxy, hyx]
      have hA2 : ∑ x ∈ A, (H.induce C.supp).degree x = 2 * A.card := by
        calc _ = ∑ _x ∈ A, 2 := Finset.sum_congr rfl (fun x _ => hodd.2.2.2 x)
          _ = 2 * A.card := by simp [mul_comm]
      have hB2 : ∑ y ∈ B, (H.induce C.supp).degree y = 2 * B.card := by
        calc _ = ∑ _y ∈ B, 2 := Finset.sum_congr rfl (fun y _ => hodd.2.2.2 y)
          _ = 2 * B.card := by simp [mul_comm]
      rcases hodd.2.1 with ⟨k, hk⟩; omega
    · rintro ⟨col⟩
      have hinj : Function.Injective (fun i : Fin (b + 1) => col (φ.symm i)) := fun i j h => by
        by_contra hne
        exact col.valid (φ.symm.map_adj_iff.mpr hne) h
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle; omega
  have hp_mem : p ∈ C.supp := by
    by_contra hp_not
    apply hnot_col_C
    rcases hdel_p with ⟨cP, hcP_prop, _⟩
    exact ⟨Coloring.mk (fun x : C.supp => cP ⟨x.1, fun h => hp_not (h ▸ x.2)⟩)
      (fun {x y} hxy => hcP_prop _ _ hxy)⟩
  refine ⟨hp_mem, fun u hu => ?_⟩
  -- Outside `C.supp`, keep the coloring `cP` of `H - p`!
  -- On `C.supp \ {u}`, both `C.supp \ {p}` and `C.supp \ {u}` have order `k * b` (since `|C| = 2k+1` for `b=2`
  -- or `b+1` for `b≥3`), so `C - u` has an EQUAL `b`-coloring of the exact same class sizes as `C - p`!
  rcases hdel_p with ⟨cP, hcP_prop, hcP_eq⟩
  -- Wait: on `C.supp \ {p}`, `cP` itself might NOT be equal across all `b` colors (Wait: could `cP` color `C - p`
  -- unequally? Check!).
  -- For `b ≥ 3`: `C - p ≅ K_b`, so `cP` MUST be injective on `C - p` — every color appears EXACTLY ONCE on `C - p`!!
  -- For `b = 2`: `C - p` is a CONNECTED bipartite graph of EVEN order `2k` (`P_{2k}`), which has a UNIQUE 2-coloring
  -- up to swapping colors — so BOTH colors appear EXACTLY `k` times on `C - p`!!
  -- WHOA!! In BOTH cases (`b ≥ 3` AND `b = 2`), `cP` ALREADY has EQUAL color-class sizes on `C.supp \ {p}`!!
  have hcP_C_eq : ∀ i j : Fin b,
      (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp ∧ cP x = i)).card =
      (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp ∧ cP x = j)).card := by
    rcases hC with ⟨rfl, hodd⟩ | ⟨hb3, ⟨φ⟩⟩
    · -- `b = 2`: `C - p` is connected of even order `2k` with max degree ≤ 2!
      -- Wait: every vertex of `C - p` has degree `2` except the 2 neighbors of `p` (degree `1`).
      -- Let `f0, f1` be the counts of colors 0 and 1 on `C - p`. Since `C - p` is bipartite, sum of
      -- degrees on color 0 equals sum of degrees on color 1!
      -- Wait: what if BOTH degree-1 vertices have the SAME color? On a path `P_{2k}` (even order!),
      -- the two endpoints are at ODD distance `2k - 1`, so they MUST have OPPOSITE colors!!
      -- Even simpler: prove `f0 = f1` directly by induction on `k` or via `equitable_two_of_connected_bipartite_maxDeg_le_two`!
      -- Wait: `C - p` is connected, so ANY two 2-colorings of `C - p` either agree everywhere or are opposite!
      -- Since `C - p` has an equitable 2-coloring (of equal sizes `k, k` because `|C - p|` is even!),
      -- EVERY 2-coloring of `C - p` has equal sizes `k, k`!!
      obtain ⟨hconnCp, _, ⟨cEq, hcEq_prop, hcEq_bal⟩, _⟩ := oddCycleComp_delete_props hodd ⟨p, hp_mem⟩
      -- Map `cP` restricted to `C - p` onto the subtype `{z : C.supp | z ≠ ⟨p, hp_mem⟩}`!
      let eCp : {z : C.supp | z ≠ ⟨p, hp_mem⟩} ≃ {x : {x : W | x ≠ p} // x.1 ∈ C.supp} :=
        { toFun := fun z => ⟨⟨z.1.1, fun h => z.2 (Subtype.ext h)⟩, z.1.2⟩
          invFun := fun x => ⟨⟨x.1.1, x.2⟩, fun h => x.1.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let cP_sub : {z : C.supp | z ≠ ⟨p, hp_mem⟩} → Fin 2 := fun z => cP (eCp z).1
      have hcP_sub_prop : IsProper ((H.induce C.supp).induce {z : C.supp | z ≠ ⟨p, hp_mem⟩}) cP_sub :=
        fun x y hxy => hcP_prop (eCp x).1 (eCp y).1 hxy
      -- Since `(H.induce C.supp).induce {z ≠ p}` is CONNECTED, either `cP_sub = cEq` or `cP_sub = (1 - ·) ∘ cEq`!
      have hne_sub : Nonempty {z : C.supp | z ≠ ⟨p, hp_mem⟩} := hconnCp.nonempty
      obtain ⟨z₀⟩ := hne_sub
      have hagree_or_flip : (∀ z, cP_sub z = cEq z) ∨ (∀ z, cP_sub z ≠ cEq z) := by
        have hstep : ∀ {x y : {z : C.supp | z ≠ ⟨p, hp_mem⟩}},
            ((H.induce C.supp).induce {z : C.supp | z ≠ ⟨p, hp_mem⟩}).Adj x y →
            (cP_sub x = cEq x ↔ cP_sub y = cEq y) := by
          intro x y hxy
          have h1 := hcP_sub_prop x y hxy
          have h2 := hcEq_prop x y hxy
          generalize h1x : cP_sub x = a1; generalize h2x : cEq x = a2; generalize h1y : cP_sub y = b1; generalize h2y : cEq y = b2
          rw [h1x, h1y] at h1; rw [h2x, h2y] at h2
          fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp_all
        have hwalk : ∀ {x y}, ((H.induce C.supp).induce {z : C.supp | z ≠ ⟨p, hp_mem⟩}).Walk x y →
            (cP_sub x = cEq x ↔ cP_sub y = cEq y) := by
          intro x y q
          induction q with
          | nil => exact Iff.rfl
          | cons hadj _ ih => exact (hstep hadj).trans ih
        by_cases h0 : cP_sub z₀ = cEq z₀
        · left; intro z; obtain ⟨q⟩ := hconnCp z₀ z; exact (hwalk q).mp h0
        · right; intro z; obtain ⟨q⟩ := hconnCp z₀ z; exact fun hz => h0 ((hwalk q).mpr hz)
      have heven_Cp : Even (Fintype.card {z : C.supp | z ≠ ⟨p, hp_mem⟩}) := by
        rcases hodd.2.1 with ⟨k, hk⟩
        have hcard_sub : Fintype.card {z : C.supp | z ≠ ⟨p, hp_mem⟩} = Fintype.card C.supp - 1 := by
          have h1 := Fintype.card_subtype_compl (fun z : C.supp => z = ⟨p, hp_mem⟩)
          have hcu : Fintype.card {z : C.supp // z = ⟨p, hp_mem⟩} = 1 := Fintype.card_unique
          rw [hcu] at h1; convert h1; rfl
        exact ⟨k, by omega⟩
      have hcEq_eq : (colorClass cEq 0).card = (colorClass cEq 1).card := by
        have hsum : (colorClass cEq 0).card + (colorClass cEq 1).card =
            Fintype.card {z : C.supp | z ≠ ⟨p, hp_mem⟩} := by
          have h1 : colorClass cEq 0 ∪ colorClass cEq 1 = Finset.univ := by
            ext z; simp only [colorClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            generalize hfc : cEq z = cz; fin_cases cz <;> simp
          have h2 : Disjoint (colorClass cEq 0) (colorClass cEq 1) := by
            rw [Finset.disjoint_left]; intro z ha hb
            have hha := (Finset.mem_filter.mp ha).2; have hhb := (Finset.mem_filter.mp hb).2
            rw [hha] at hhb; exact absurd hhb (by decide)
          rw [← Finset.card_union_of_disjoint h2, h1, Finset.card_univ]
        have hle1 : (colorClass cEq 0).card ≤ (colorClass cEq 1).card + 1 := by unfold colorClass; convert hcEq_bal 0 1
        have hle2 : (colorClass cEq 1).card ≤ (colorClass cEq 0).card + 1 := by unfold colorClass; convert hcEq_bal 1 0
        rcases heven_Cp with ⟨k, hk⟩; omega
      have hfib_sub : ∀ k : Fin 2,
          (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp ∧ cP x = k)).card =
          (colorClass cP_sub k).card := by
        intro k
        refine Finset.card_bij (fun x hx => eCp.symm ⟨x, (Finset.mem_filter.mp hx).2.1⟩) ?_ ?_ ?_
        · intro x hx
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, cP_sub]
          have h2 := (Finset.mem_filter.mp hx).2.2
          simpa [eCp] using h2
        · intro x₁ hx₁ x₂ hx₂ h
          have h1 := congrArg eCp h
          simp only [Equiv.apply_symm_apply] at h1
          exact congrArg Subtype.val h1
        · intro z hz
          refine ⟨(eCp z).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eCp z).2, ?_⟩, ?_⟩
          · simpa [colorClass, cP_sub] using hz
          · exact Equiv.symm_apply_apply eCp z
      intro i j
      rw [hfib_sub i, hfib_sub j]
      have hcard_cP_eq : (colorClass cP_sub 0).card = (colorClass cP_sub 1).card := by
        rcases hagree_or_flip with hall | hflip
        · have h0 : colorClass cP_sub 0 = colorClass cEq 0 := by ext z; simp [colorClass, hall z]
          have h1 : colorClass cP_sub 1 = colorClass cEq 1 := by ext z; simp [colorClass, hall z]
          rw [h0, h1, hcEq_eq]
        · have h0 : colorClass cP_sub 0 = colorClass cEq 1 := by
            ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
            have hz := hflip z
            generalize hfc1 : cP_sub z = cp; generalize hfc2 : cEq z = cz
            rw [hfc1, hfc2] at hz
            fin_cases cp <;> fin_cases cz <;> first | exact False.elim (hz rfl) | decide
          have h1 : colorClass cP_sub 1 = colorClass cEq 0 := by
            ext z; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
            have hz := hflip z
            generalize hfc1 : cP_sub z = cp; generalize hfc2 : cEq z = cz
            rw [hfc1, hfc2] at hz
            fin_cases cp <;> fin_cases cz <;> first | exact False.elim (hz rfl) | decide
          rw [h0, h1, hcEq_eq]
      fin_cases i <;> fin_cases j <;> simp [hcard_cP_eq]
    · -- `b ≥ 3`: `C ≅ K_{b+1}`, so `cP` is injective on `C - p` of size `b`, hence each color appears ONCE!
      have hC_card : Fintype.card C.supp = b + 1 := by
        simpa [Fintype.card_fin] using Fintype.card_congr φ.toEquiv
      let Cp := Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp)
      have hCp_card : Cp.card = b := by
        have hbij : Cp.card = Fintype.card {z : C.supp // z ≠ ⟨p, hp_mem⟩} := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, fun h => x.2 (congrArg Subtype.val h)⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h))
            (fun z _ => ⟨⟨z.1.1, fun h => z.2 (Subtype.ext h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.2⟩, rfl⟩)
        rw [hbij]
        have hsub := Fintype.card_subtype_compl (fun z : C.supp => z = ⟨p, hp_mem⟩)
        have hcu : Fintype.card {z : C.supp // z = ⟨p, hp_mem⟩} = 1 := Fintype.card_unique
        rw [hcu] at hsub
        have hsub' : Fintype.card {z : C.supp // z ≠ ⟨p, hp_mem⟩} = Fintype.card C.supp - 1 := by convert hsub
        omega
      have hinj : Set.InjOn cP (Cp : Set {x : W | x ≠ p}) := by
        intro x hx y hy hEq
        by_contra hne
        have hxC := (Finset.mem_filter.mp hx).2
        have hyC := (Finset.mem_filter.mp hy).2
        have hadj : H.Adj x.1 y.1 :=
          (show (H.induce C.supp).Adj ⟨x.1, hxC⟩ ⟨y.1, hyC⟩ from
            φ.map_adj_iff.mp (fun h => hne (Subtype.ext (congrArg (fun z : C.supp => z.1) (φ.injective h)))))
        exact hcP_prop x y hadj hEq
      have himg : Cp.image cP = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_image_of_injOn hinj, hCp_card, Finset.card_univ, Fintype.card_fin]
      have h1 : ∀ k : Fin b, (Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp ∧ cP x = k)).card = 1 := by
        intro k
        have hk : k ∈ Cp.image cP := by rw [himg]; exact Finset.mem_univ k
        rcases Finset.mem_image.mp hk with ⟨x₀, hx₀, hcx₀⟩
        have hset : Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ C.supp ∧ cP x = k) = {x₀} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun ⟨hxC, hcx⟩ => hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC⟩) hx₀ (hcx.trans hcx₀.symm),
            fun h => h ▸ ⟨(Finset.mem_filter.mp hx₀).2, hcx₀⟩⟩
        rw [hset, Finset.card_singleton]
      intro i j; rw [h1 i, h1 j]
  -- Now color `C - u` equitably (equal sizes!) and keep `cP` outside `C`!
  obtain ⟨_, ⟨cCu, hcCu_prop, hcCu_eq⟩⟩ := hardComp_delete_connected_and_equitable hC ⟨u, hu⟩
  -- Check that `b ∣ |C - u|` so `cCu` has EQUAL class sizes (same as `cP` on `C - p`)!
  have hb_dvd_Cu : b ∣ Fintype.card {z : C.supp | z ≠ ⟨u, hu⟩} := by
    have hcard_Cu : Fintype.card {z : C.supp | z ≠ ⟨u, hu⟩} = Fintype.card C.supp - 1 := by
      have h1 := Fintype.card_subtype_compl (fun z : C.supp => z = ⟨u, hu⟩)
      have hcu : Fintype.card {z : C.supp // z = ⟨u, hu⟩} = 1 := Fintype.card_unique
      rw [hcu] at h1; convert h1; rfl
    rcases hC with ⟨rfl, hodd⟩ | ⟨_, ⟨φ⟩⟩
    · rcases hodd.2.1 with ⟨k, hk⟩; exact ⟨k, by omega⟩
    · have : Fintype.card C.supp = b + 1 := by
        simpa [Fintype.card_fin] using Fintype.card_congr φ.toEquiv
      exact ⟨1, by omega⟩
  have hcCu_all_eq : ∀ i j : Fin b, (colorClass cCu i).card = (colorClass cCu j).card := by
    rcases hb_dvd_Cu with ⟨qC, hqC⟩
    have hsum : ∑ k : Fin b, (colorClass cCu k).card = b * qC := by
      rw [← hqC, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := cCu) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]; rfl
    have hq : ∀ k : Fin b, (colorClass cCu k).card = qC := by
      intro k
      by_contra hne
      have hlt_or : (colorClass cCu k).card < qC ∨ qC < (colorClass cCu k).card := Nat.lt_or_gt_of_ne hne
      rcases hlt_or with hlt | hgt
      · have hle : ∀ j : Fin b, (colorClass cCu j).card ≤ qC := fun j => by
          have h1 : (colorClass cCu j).card ≤ (colorClass cCu k).card + 1 := by unfold colorClass; convert hcCu_eq j k
          omega
        have hsum_lt : ∑ j : Fin b, (colorClass cCu j).card < ∑ _j : Fin b, qC :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨k, Finset.mem_univ k, hlt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt; omega
      · have hge : ∀ j : Fin b, qC ≤ (colorClass cCu j).card := fun j => by
          have h1 : (colorClass cCu k).card ≤ (colorClass cCu j).card + 1 := by unfold colorClass; convert hcCu_eq k j
          omega
        have hsum_gt : ∑ _j : Fin b, qC < ∑ j : Fin b, (colorClass cCu j).card :=
          Finset.sum_lt_sum (fun j _ => hge j) ⟨k, Finset.mem_univ k, hgt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_gt; omega
    intro i j; rw [hq i, hq j]
  exact equitable_of_replace_comp C hp_mem hu hcard_W cP hcP_prop hcP_eq hcP_C_eq cCu hcCu_prop hcCu_all_eq

end HardComponents

section TerminalStateAndSolo
open Classical

/-- Target class predicate for Section 6: either `a = 1 ∧ X = iS`, or `1 < a ∧ IsTerminal G c iS X`. -/
def IsTargetClass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS X : Fin r) : Prop :=
  (accCount G c iS = 1 ∧ X = iS) ∨ (1 < accCount G c iS ∧ IsTerminal G c iS X)

lemma IsTargetClass.mem_acc {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS X : Fin r} (ht : IsTargetClass G c iS X) :
    X ∈ accClasses G c iS := by
  rcases ht with ⟨_, hXS⟩ | ⟨_, hterm⟩
  · rw [hXS]; exact mem_accClasses_self G c iS
  · exact hterm.1

lemma IsTargetClass.reaches_avoid {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {c : V → Fin r} {iS X : Fin r} (ht : IsTargetClass G c iS X)
    {U : Fin r} (hU : U ∈ (accClasses G c iS).erase X) :
    ReachesIn G c ((accClasses G c iS).erase X) U iS := by
  rcases ht with ⟨ha1, hXS⟩ | ⟨_, hterm⟩
  · exfalso
    rw [hXS] at hU
    have h1 : ((accClasses G c iS).erase iS).card + 1 = (accClasses G c iS).card :=
      Finset.card_erase_add_one (mem_accClasses_self G c iS)
    have hpos : 0 < ((accClasses G c iS).erase iS).card := Finset.card_pos.mpr ⟨U, hU⟩
    unfold accCount at ha1; omega
  · exact hterm.2.2 U (Finset.mem_erase.mp hU).2 (Finset.mem_erase.mp hU).1

/-- Intermediate (possibly uncolored) payer state at target class `X` relative to a base
maximum-access near coloring `c₀`:
all other accessible classes `Y ∈ acc₀.erase X` remain fixed to `colorClass c₀ Y`, `Xset` is an
independent set of size `|colorClass c₀ X|` disjoint from them, `D` is the complementary payer set
of size `b * s + 1`, every payer meets `Xset` and every other accessible class, and when `X ≠ iS`
an outgoing witness `x_wit ∈ Xset` missing some `Y_wit ∈ acc₀.erase X` is retained. -/
structure TermState {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c₀ : V → Fin r) (iS X : Fin r) where
  Xset : Finset V
  hX_indep : G.IsIndepSet (Xset : Set V)
  hX_card : Xset.card = (colorClass c₀ X).card
  hX_disj : ∀ Y ∈ (accClasses G c₀ iS).erase X, Disjoint Xset (colorClass c₀ Y)
  hD_meets_X : ∀ v : V, v ∉ Xset → (∀ Y ∈ (accClasses G c₀ iS).erase X, v ∉ colorClass c₀ Y) →
    Meets G Xset v
  hD_meets_other : ∀ v : V, v ∉ Xset → (∀ Y ∈ (accClasses G c₀ iS).erase X, v ∉ colorClass c₀ Y) →
    ∀ Y ∈ (accClasses G c₀ iS).erase X, Meets G (colorClass c₀ Y) v
  h_wit : X ≠ iS → ∃ x_wit ∈ Xset, ∃ Y_wit ∈ (accClasses G c₀ iS).erase X,
    Misses G (colorClass c₀ Y_wit) x_wit

namespace TermState

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {r s : ℕ} {c₀ : V → Fin r} {iS iL X : Fin r}

/-- Fixed union of all accessible classes other than `X`. -/
noncomputable def otherAcc (G : SimpleGraph V) [DecidableRel G.Adj] (c₀ : V → Fin r) (iS X : Fin r) : Finset V :=
  ((accClasses G c₀ iS).erase X).biUnion (colorClass c₀)

/-- Current accessible vertex set `Xset ∪ otherAcc`. -/
noncomputable def Acur (st : TermState G c₀ iS X) : Finset V :=
  st.Xset ∪ otherAcc G c₀ iS X

/-- Current payer set `D = V \ Acur`. -/
noncomputable def D (st : TermState G c₀ iS X) : Finset V :=
  Finset.univ \ st.Acur

lemma mem_otherAcc_iff {v : V} :
    v ∈ otherAcc G c₀ iS X ↔ c₀ v ∈ (accClasses G c₀ iS).erase X := by
  simp only [otherAcc, Finset.mem_biUnion, colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨Y, hY, hcv⟩ => hcv ▸ hY, fun h => ⟨c₀ v, h, rfl⟩⟩

lemma mem_D_iff (st : TermState G c₀ iS X) {v : V} :
    v ∈ st.D ↔ v ∉ st.Xset ∧ ∀ Y ∈ (accClasses G c₀ iS).erase X, v ∉ colorClass c₀ Y := by
  simp only [D, Acur, otherAcc, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and]

lemma disj_Xset_otherAcc (st : TermState G c₀ iS X) : Disjoint st.Xset (otherAcc G c₀ iS X) := by
  rw [Finset.disjoint_left]
  intro v hvX hvO
  rcases Finset.mem_biUnion.mp hvO with ⟨Y, hY, hvY⟩
  exact Finset.disjoint_left.mp (st.hX_disj Y hY) hvX hvY

lemma card_Acur (st : TermState G c₀ iS X) (hXacc : X ∈ accClasses G c₀ iS) :
    st.Acur.card = (Aset G c₀ iS).card := by
  rw [Acur, Finset.card_union_of_disjoint st.disj_Xset_otherAcc, st.hX_card]
  have hdisj₀ : Disjoint (colorClass c₀ X) (otherAcc G c₀ iS X) := by
    rw [Finset.disjoint_left]; intro v hvX hvO
    rw [mem_otherAcc_iff] at hvO
    simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hvX
    exact (Finset.mem_erase.mp hvO).1 hvX
  have hunion₀ : colorClass c₀ X ∪ otherAcc G c₀ iS X = Aset G c₀ iS := by
    ext v
    simp only [Finset.mem_union, colorClass, Aset, mem_otherAcc_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases h : c₀ v = X
    · simp [h, hXacc]
    · simp [h]
  rw [← Finset.card_union_of_disjoint hdisj₀, hunion₀]

lemma card_D (st : TermState G c₀ iS X)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (hXacc : X ∈ accClasses G c₀ iS) :
    st.D.card = inaccCount G c₀ iS * s + 1 := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ st.Acur)
  have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Aset G c₀ iS))
  have hB : (Finset.univ \ Aset G c₀ iS) = Bset G c₀ iS := by
    ext v; simp [Aset, Bset, inaccClasses]
  rw [hB] at h2
  have hB_card := (card_Aset_and_Bset hnear hfail).2
  rw [st.card_Acur hXacc] at h1
  change st.D.card + (Aset G c₀ iS).card = (Finset.univ : Finset V).card at h1
  omega

lemma D_meets_X (st : TermState G c₀ iS X) {v : V} (hv : v ∈ st.D) : Meets G st.Xset v := by
  rw [mem_D_iff] at hv; exact st.hD_meets_X v hv.1 hv.2

lemma D_meets_other (st : TermState G c₀ iS X) {v : V} (hv : v ∈ st.D)
    {Y : Fin r} (hY : Y ∈ (accClasses G c₀ iS).erase X) : Meets G (colorClass c₀ Y) v := by
  rw [mem_D_iff] at hv; exact st.hD_meets_other v hv.1 hv.2 Y hY

lemma degIn_Acur_ge (st : TermState G c₀ iS X) (hXacc : X ∈ accClasses G c₀ iS)
    {v : V} (hv : v ∈ st.D) : accCount G c₀ iS ≤ degIn G st.Acur v := by
  have hpart : N_in G st.Acur v =
      N_in G st.Xset v ∪ ((accClasses G c₀ iS).erase X).biUnion (fun Y => N_in G (colorClass c₀ Y) v) := by
    ext u
    simp only [mem_N_in, Acur, otherAcc,
      Finset.mem_union, Finset.mem_biUnion]
    tauto
  have hdisj1 : Disjoint (N_in G st.Xset v)
      (((accClasses G c₀ iS).erase X).biUnion (fun Y => N_in G (colorClass c₀ Y) v)) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    rcases Finset.mem_biUnion.mp hu2 with ⟨Y, hY, huY⟩
    exact Finset.disjoint_left.mp (st.hX_disj Y hY) (mem_N_in.mp hu1).2 (mem_N_in.mp huY).2
  have hdisj2 : Set.PairwiseDisjoint ((accClasses G c₀ iS).erase X : Set (Fin r))
      (fun Y => N_in G (colorClass c₀ Y) v) := by
    intro Y₁ _ Y₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro u h1 h2
    have c1 : c₀ u = Y₁ := (Finset.mem_filter.mp (mem_N_in.mp h1).2).2
    have c2 : c₀ u = Y₂ := (Finset.mem_filter.mp (mem_N_in.mp h2).2).2
    exact hne (c1.symm.trans c2)
  have hdeg_eq : degIn G st.Acur v =
      degIn G st.Xset v + ∑ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) v := by
    unfold degIn
    rw [hpart, Finset.card_union_of_disjoint hdisj1,
      Finset.card_biUnion (fun a ha b hb hab => hdisj2 ha hb hab)]
  rw [hdeg_eq]
  have hXpos : 1 ≤ degIn G st.Xset v := (meets_iff_degIn_pos G st.Xset v).mp (st.D_meets_X hv)
  have hOge : ((accClasses G c₀ iS).erase X).card ≤
      ∑ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) v := by
    calc ((accClasses G c₀ iS).erase X).card
        = ∑ _Y ∈ (accClasses G c₀ iS).erase X, 1 := by simp
      _ ≤ ∑ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) v :=
          Finset.sum_le_sum (fun Y hY => (meets_iff_degIn_pos _ _ _).mp (st.D_meets_other hv hY))
  have her : ((accClasses G c₀ iS).erase X).card + 1 = accCount G c₀ iS :=
    Finset.card_erase_add_one hXacc
  omega

lemma degIn_Acur_add_degIn_D (st : TermState G c₀ iS X) (v : V) :
    degIn G st.Acur v + degIn G st.D v = G.degree v := by
  have h1 : N_in G st.Acur v ∪ N_in G st.D v = G.neighborFinset v := by
    ext u
    simp only [mem_N_in, D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    tauto
  have h2 : Disjoint (N_in G st.Acur v) (N_in G st.D v) := by
    rw [Finset.disjoint_left]; intro u hA hD
    exact (Finset.mem_sdiff.mp (mem_N_in.mp hD).2).2 (mem_N_in.mp hA).2
  unfold degIn
  rw [← Finset.card_union_of_disjoint h2, h1, SimpleGraph.card_neighborFinset_eq_degree]

lemma ore_D (st : TermState G c₀ iS X) (hore : HasOreDegreeLe G (2 * r))
    (hXacc : X ∈ accClasses G c₀ iS) :
    HasOreDegreeLe (G.induce (st.D : Set V)) (2 * inaccCount G c₀ iS) := by
  intro u v huv
  have hdu : (G.induce (st.D : Set V)).degree u = degIn G st.D u.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; unfold degIn
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => mem_N_in.mpr ⟨((G.induce (st.D : Set V)).mem_neighborFinset _ _).mp hx, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (mem_N_in.mp hy).2⟩,
        ((G.induce (st.D : Set V)).mem_neighborFinset _ _).mpr (mem_N_in.mp hy).1, rfl⟩)
  have hdv : (G.induce (st.D : Set V)).degree v = degIn G st.D v.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; unfold degIn
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => mem_N_in.mpr ⟨((G.induce (st.D : Set V)).mem_neighborFinset _ _).mp hx, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (mem_N_in.mp hy).2⟩,
        ((G.induce (st.D : Set V)).mem_neighborFinset _ _).mpr (mem_N_in.mp hy).1, rfl⟩)
  have h1 := st.degIn_Acur_add_degIn_D u.1
  have h2 := st.degIn_Acur_add_degIn_D v.1
  have ha1 := st.degIn_Acur_ge hXacc u.2
  have ha2 := st.degIn_Acur_ge hXacc v.2
  have hsum := hore u.1 v.1 huv
  have hr := accCount_add_inaccCount G c₀ iS
  omega

/-- Tightness of `ore_D`: an edge `u ~ v` in `st.D` with `degIn D u + degIn D v = 2b` forces
`degIn Xset = 1`, `degIn (colorClass Y) = 1` for all `Y ∈ acc₀.erase X`, and `degIn D = d - a`
for both endpoints. -/
lemma ore_D_tight (st : TermState G c₀ iS X) (hore : HasOreDegreeLe G (2 * r))
    (hXacc : X ∈ accClasses G c₀ iS) {u v : V} (hu : u ∈ st.D) (hv : v ∈ st.D) (huv : G.Adj u v)
    (htight : degIn G st.D u + degIn G st.D v = 2 * inaccCount G c₀ iS) :
    (degIn G st.Xset u = 1 ∧ (∀ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) u = 1) ∧
      degIn G st.D u + accCount G c₀ iS = G.degree u) ∧
    (degIn G st.Xset v = 1 ∧ (∀ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) v = 1) ∧
      degIn G st.D v + accCount G c₀ iS = G.degree v) := by
  have h1 := st.degIn_Acur_add_degIn_D u
  have h2 := st.degIn_Acur_add_degIn_D v
  have ha1 := st.degIn_Acur_ge hXacc hu
  have ha2 := st.degIn_Acur_ge hXacc hv
  have hsum := hore u v huv
  have hr := accCount_add_inaccCount G c₀ iS
  have heq_u : degIn G st.Acur u = accCount G c₀ iS := by omega
  have heq_v : degIn G st.Acur v = accCount G c₀ iS := by omega
  have hone : ∀ w : V, w ∈ st.D → degIn G st.Acur w = accCount G c₀ iS →
      degIn G st.Xset w = 1 ∧ ∀ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) w = 1 := by
    intro w hw hdw
    have hpart : N_in G st.Acur w =
        N_in G st.Xset w ∪ ((accClasses G c₀ iS).erase X).biUnion (fun Y => N_in G (colorClass c₀ Y) w) := by
      ext x; simp only [mem_N_in, Acur, otherAcc,
        Finset.mem_union, Finset.mem_biUnion]; tauto
    have hdisj1 : Disjoint (N_in G st.Xset w)
        (((accClasses G c₀ iS).erase X).biUnion (fun Y => N_in G (colorClass c₀ Y) w)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx2 with ⟨Y, hY, hxY⟩
      exact Finset.disjoint_left.mp (st.hX_disj Y hY) (mem_N_in.mp hx1).2 (mem_N_in.mp hxY).2
    have hdisj2 : Set.PairwiseDisjoint ((accClasses G c₀ iS).erase X : Set (Fin r))
        (fun Y => N_in G (colorClass c₀ Y) w) := by
      intro Y₁ _ Y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1' h2'
      exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1').2).2.symm.trans
        (Finset.mem_filter.mp (mem_N_in.mp h2').2).2)
    have hdeg_eq : degIn G st.Acur w =
        degIn G st.Xset w + ∑ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) w := by
      unfold degIn; rw [hpart, Finset.card_union_of_disjoint hdisj1,
        Finset.card_biUnion (fun a ha b hb hab => hdisj2 ha hb hab)]
    have hXpos : 1 ≤ degIn G st.Xset w := (meets_iff_degIn_pos _ _ _).mp (st.D_meets_X hw)
    have hOge : ∀ Y ∈ (accClasses G c₀ iS).erase X, 1 ≤ degIn G (colorClass c₀ Y) w := fun Y hY =>
      (meets_iff_degIn_pos _ _ _).mp (st.D_meets_other hw hY)
    have hOsum_ge : ((accClasses G c₀ iS).erase X).card ≤
        ∑ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) w := by
      calc ((accClasses G c₀ iS).erase X).card = ∑ _Y ∈ (accClasses G c₀ iS).erase X, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum hOge
    have her : ((accClasses G c₀ iS).erase X).card + 1 = accCount G c₀ iS :=
      Finset.card_erase_add_one hXacc
    have hX1 : degIn G st.Xset w = 1 := by omega
    have hOsum_eq : ∑ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) w =
        ∑ _Y ∈ (accClasses G c₀ iS).erase X, 1 := by simp; omega
    exact ⟨hX1, fun Y hY => ((Finset.sum_eq_sum_iff_of_le hOge).mp hOsum_eq.symm Y hY).symm⟩
  exact ⟨⟨(hone u hu heq_u).1, (hone u hu heq_u).2, by omega⟩,
         ⟨(hone v hv heq_v).1, (hone v hv heq_v).2, by omega⟩⟩

/-- Initial `TermState` from the base coloring `c₀` itself. -/
noncomputable def ofBase (hnear : IsNearColoring G r s c₀ iS iL)
    (hXacc : X ∈ accClasses G c₀ iS) : TermState G c₀ iS X where
  Xset := colorClass c₀ X
  hX_indep := fun u hu v hv _ huv => hnear.2.1 u v huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  hX_card := rfl
  hX_disj := fun Y hY => by
    rw [Finset.disjoint_left]; intro v hvX hvY
    exact (Finset.mem_erase.mp hY).1 ((Finset.mem_filter.mp hvY).2.symm.trans (Finset.mem_filter.mp hvX).2)
  hD_meets_X := fun v hvX hvO => by
    have hvB : v ∈ Bset G c₀ iS := by
      simp only [Bset, inaccClasses, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      intro hacc
      by_cases h : c₀ v = X
      · exact hvX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact hvO (c₀ v) (Finset.mem_erase.mpr ⟨h, hacc⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    exact Bset_meets_acc hvB hXacc
  hD_meets_other := fun v hvX hvO Y hY => by
    have hvB : v ∈ Bset G c₀ iS := by
      simp only [Bset, inaccClasses, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      intro hacc
      by_cases h : c₀ v = X
      · exact hvX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact hvO (c₀ v) (Finset.mem_erase.mpr ⟨h, hacc⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    exact Bset_meets_acc hvB (Finset.mem_erase.mp hY).2
  h_wit := fun hXS => by
    obtain ⟨v, hvX, _, Y, hYacc, hYX, hmiss⟩ := exists_movable_of_acc_ne hXacc hXS
    have hcv : c₀ v = X := (Finset.mem_filter.mp hvX).2
    rw [hcv] at hYX
    exact ⟨v, hvX, Y, Finset.mem_erase.mpr ⟨hYX, hYacc⟩, hmiss⟩

lemma D_ofBase (hnear : IsNearColoring G r s c₀ iS iL) (hXacc : X ∈ accClasses G c₀ iS) :
    (ofBase hnear hXacc).D = Bset G c₀ iS := by
  ext v
  simp only [mem_D_iff, ofBase, Bset, inaccClasses, colorClass, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    exact fun hacc => h2 (c₀ v) ⟨h1, hacc⟩ rfl
  · intro hnot
    exact ⟨fun h => hnot (h ▸ hXacc), fun Y hY hcv => hnot (hcv ▸ hY.2)⟩

/-- Local movability inside `st`: `X ≠ iS` and `x ∈ st.Xset` misses some `Y ∈ acc₀.erase X`. -/
def IsLocMovable (st : TermState G c₀ iS X) (x : V) : Prop :=
  X ≠ iS ∧ x ∈ st.Xset ∧ ∃ Y ∈ (accClasses G c₀ iS).erase X, Misses G (colorClass c₀ Y) x

/-- `v ∈ st.D` is *deletable* if `st.D.erase v` admits a balanced `b`-coloring (hence `b` equal classes
of size `s`). -/
def IsDeletable (st : TermState G c₀ iS X) (v : V) : Prop :=
  v ∈ st.D ∧ EquitablyColorableFin (G.induce (st.D.erase v : Set V)) (inaccCount G c₀ iS)

/-- `v ∈ st.D` is a *solo* at `x ∈ st.Xset` if `x` is the unique neighbor of `v` in `st.Xset`. -/
def IsSolo (st : TermState G c₀ iS X) (v x : V) : Prop :=
  v ∈ st.D ∧ x ∈ st.Xset ∧ N_in G st.Xset v = {x}

lemma IsSolo.adj {st : TermState G c₀ iS X} {v x : V} (hs : st.IsSolo v x) : G.Adj v x := by
  have hx : x ∈ N_in G st.Xset v := by rw [hs.2.2]; exact Finset.mem_singleton_self x
  exact (mem_N_in.mp hx).1

lemma IsSolo.misses_erase {st : TermState G c₀ iS X} {v x : V} (hs : st.IsSolo v x) :
    Misses G (st.Xset.erase x) v := by
  intro u hu huv
  have hu' : u ∈ N_in G st.Xset v := mem_N_in.mpr ⟨huv, (Finset.mem_erase.mp hu).2⟩
  rw [hs.2.2, Finset.mem_singleton] at hu'
  exact (Finset.mem_erase.mp hu).1 hu'

/-- Helper: given any proper coloring `fD` of `G[st.D]` using colors in `inaccClasses G c₀ iS`
(as an equitable `Fin b`-coloring), build the full near coloring `c'` of `G` with `colorClass c' X = st.Xset`,
`colorClass c' Y = colorClass c₀ Y` for `Y ∈ acc₀.erase X`, and `accClasses G c' iS = accClasses G c₀ iS`! -/
theorem extend_near (st : TermState G c₀ iS X)
    (hmax : HasMaxAccess G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (htarg : IsTargetClass G c₀ iS X)
    (fD : ↥(st.D : Set V) → Fin (inaccCount G c₀ iS))
    (hfD_prop : IsProper (G.induce (st.D : Set V)) fD)
    (hfD_eq : ∀ i j : Fin (inaccCount G c₀ iS), (colorClass fD i).card ≤ (colorClass fD j).card + 1) :
    ∃ (c' : V → Fin r) (iL' : Fin r),
      IsNearColoring G r s c' iS iL' ∧
      HasMaxAccess G r s c' iS iL' ∧
      accClasses G c' iS = accClasses G c₀ iS ∧
      iL' ∈ inaccClasses G c₀ iS ∧
      colorClass c' X = st.Xset ∧
      (∀ Y ∈ (accClasses G c₀ iS).erase X, colorClass c' Y = colorClass c₀ Y) ∧
      Bset G c' iS = st.D ∧
      ∀ (eB : Fin (inaccCount G c₀ iS) ≃ inaccClasses G c₀ iS),
        ∃ (c'' : V → Fin r) (iL'' : Fin r),
          IsNearColoring G r s c'' iS iL'' ∧
          accClasses G c'' iS = accClasses G c₀ iS ∧
          colorClass c'' X = st.Xset ∧
          (∀ Y ∈ (accClasses G c₀ iS).erase X, colorClass c'' Y = colorClass c₀ Y) ∧
          (∀ u : ↥(st.D : Set V), c'' u.1 = (eB (fD u)).1) := by
  have hnear := hmax.1
  have hXacc : X ∈ accClasses G c₀ iS := htarg.mem_acc
  have hb_pos : 0 < inaccCount G c₀ iS := inaccCount_pos hnear hfail
  -- Build `c'` for ANY bijection `eB : Fin b ≃ inaccClasses G c₀ iS`!
  have hbuild : ∀ (eB : Fin (inaccCount G c₀ iS) ≃ inaccClasses G c₀ iS),
      ∃ (c' : V → Fin r) (iL' : Fin r),
        IsNearColoring G r s c' iS iL' ∧
        HasMaxAccess G r s c' iS iL' ∧
        accClasses G c' iS = accClasses G c₀ iS ∧
        iL' ∈ inaccClasses G c₀ iS ∧
        colorClass c' X = st.Xset ∧
        (∀ Y ∈ (accClasses G c₀ iS).erase X, colorClass c' Y = colorClass c₀ Y) ∧
        Bset G c' iS = st.D ∧
        (∀ u : ↥(st.D : Set V), c' u.1 = (eB (fD u)).1) := by
    intro eB
    let b := inaccCount G c₀ iS
    -- `fD` is equitable on `st.D` of size `b * s + 1`, so there is a UNIQUE `jL : Fin b` of size `s + 1`
    -- and all other `j ≠ jL` have size `s`!
    have hcardD : Fintype.card ↥(st.D : Set V) = b * s + 1 := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact st.card_D hnear hfail hXacc
    have hsum_fD : ∑ j : Fin b, (colorClass fD j).card = b * s + 1 := by
      rw [← hcardD, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fD) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]; rfl
    have hrange : ∀ j : Fin b, (colorClass fD j).card = s ∨ (colorClass fD j).card = s + 1 := by
      intro j
      by_contra hnot
      push Not at hnot
      by_cases hlt : (colorClass fD j).card < s
      · have hle : ∀ k : Fin b, (colorClass fD k).card ≤ s := fun k => by have : (colorClass fD k).card ≤ (colorClass fD j).card + 1 := hfD_eq k j; omega
        have hsum_le : ∑ k : Fin b, (colorClass fD k).card ≤ b * s := by
          calc _ ≤ ∑ _k : Fin b, s := Finset.sum_le_sum (fun k _ => hle k)
            _ = b * s := by simp
        omega
      · have hgt : s + 2 ≤ (colorClass fD j).card := by omega
        have hge : ∀ k : Fin b, s + 1 ≤ (colorClass fD k).card := fun k => by have : (colorClass fD j).card ≤ (colorClass fD k).card + 1 := hfD_eq j k; omega
        have hsum_ge : ∑ k : Fin b, (colorClass fD k).card ≥ b * (s + 1) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hrest : (b - 1) * (s + 1) ≤ ∑ k ∈ (Finset.univ : Finset (Fin b)).erase j, (colorClass fD k).card := by
            calc (b - 1) * (s + 1) = ∑ _k ∈ (Finset.univ : Finset (Fin b)).erase j, (s + 1) := by
                  simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
              _ ≤ _ := Finset.sum_le_sum (fun k _ => hge k)
          have hmul : (b - 1) * (s + 1) + (s + 1) = b * (s + 1) := by
            calc _ = ((b - 1) + 1) * (s + 1) := by ring
              _ = b * (s + 1) := by rw [Nat.sub_add_cancel hb_pos]
          omega
        have : b * (s + 1) = b * s + b := by ring
        omega
    have hex_jL : ∃ jL : Fin b, (colorClass fD jL).card = s + 1 := by
      by_contra hno; push Not at hno
      have hall : ∀ j : Fin b, (colorClass fD j).card = s := fun j => (hrange j).resolve_right (hno j)
      have hsum' : ∑ j : Fin b, (colorClass fD j).card = b * s := by
        calc _ = ∑ _j : Fin b, s := Finset.sum_congr rfl (fun j _ => hall j)
          _ = b * s := by simp
      omega
    rcases hex_jL with ⟨jL, hjL⟩
    have hother_j : ∀ j : Fin b, j ≠ jL → (colorClass fD j).card = s := by
      intro j hj
      rcases hrange j with h | h
      · exact h
      · exfalso
        have hge : ∀ k : Fin b, s ≤ (colorClass fD k).card := fun k => by rcases hrange k with h' | h' <;> omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jL)] at hsum_fD
        have hj_in : j ∈ (Finset.univ : Finset (Fin b)).erase jL := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_in] at hsum_fD
        have hrest : (((Finset.univ : Finset (Fin b)).erase jL).erase j).card * s ≤
            ∑ k ∈ ((Finset.univ : Finset (Fin b)).erase jL).erase j, (colorClass fD k).card := by
          calc _ = ∑ _k ∈ ((Finset.univ : Finset (Fin b)).erase jL).erase j, s := by simp
            _ ≤ _ := Finset.sum_le_sum (fun k _ => hge k)
        have hcard_er : (((Finset.univ : Finset (Fin b)).erase jL).erase j).card + 2 = b := by
          rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ jL),
            Finset.card_univ, Fintype.card_fin]; omega
        have hmul : (((Finset.univ : Finset (Fin b)).erase jL).erase j).card * s + 2 * s = b * s := by
          calc _ = ((((Finset.univ : Finset (Fin b)).erase jL).erase j).card + 2) * s := by ring
            _ = b * s := by rw [hcard_er]
        omega
    let c' : V → Fin r := fun v =>
      if hvX : v ∈ st.Xset then X
      else if hvO : v ∈ otherAcc G c₀ iS X then c₀ v
      else (eB (fD ⟨v, by
        simp only [Finset.mem_coe, D, Acur, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        exact not_or.mpr ⟨hvX, hvO⟩⟩)).1
    have hc'_X : colorClass c' X = st.Xset := by
      ext v
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c']
      by_cases hvX : v ∈ st.Xset
      · simp [hvX]
      · simp only [hvX, ↓reduceDIte, iff_false]
        by_cases hvO : v ∈ otherAcc G c₀ iS X
        · simp only [hvO, ↓reduceDIte]
          exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp hvO)).1
        · simp only [hvO, ↓reduceDIte]
          intro hEq
          exact (Finset.mem_sdiff.mp (eB (fD _)).2).2 (hEq ▸ hXacc)
    have hc'_other : ∀ Y ∈ (accClasses G c₀ iS).erase X, colorClass c' Y = colorClass c₀ Y := by
      intro Y hY
      have hYX : Y ≠ X := (Finset.mem_erase.mp hY).1
      have hYacc : Y ∈ accClasses G c₀ iS := (Finset.mem_erase.mp hY).2
      ext v
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c']
      by_cases hvX : v ∈ st.Xset
      · simp only [hvX, ↓reduceDIte, hYX.symm, false_iff]
        intro hcv
        exact Finset.disjoint_left.mp (st.hX_disj Y hY) hvX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩)
      · simp only [hvX, ↓reduceDIte]
        by_cases hvO : v ∈ otherAcc G c₀ iS X
        · simp only [hvO, ↓reduceDIte]
        · simp only [hvO, ↓reduceDIte]
          refine ⟨fun hEq => False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (hEq ▸ hYacc)),
            fun hcv => False.elim (hvO (mem_otherAcc_iff.mpr (hcv ▸ hY)))⟩
    have hc'_D : ∀ u : ↥(st.D : Set V), c' u.1 = (eB (fD u)).1 := by
      intro u
      have hu : u.1 ∉ st.Xset ∧ u.1 ∉ otherAcc G c₀ iS X := by
        have := u.2; simp only [Finset.mem_coe, D, Acur, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at this
        exact this
      simp only [c', hu.1, hu.2, ↓reduceDIte]
    have hc'_inacc_card : ∀ j : Fin b, (colorClass c' (eB j).1).card = (colorClass fD j).card := by
      intro j
      refine Finset.card_bij
        (fun v hv => ⟨v, by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c'] at hv
          simp only [Finset.mem_coe, D, Acur, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
          refine ⟨fun hvX => ?_, fun hvO => ?_⟩
          · simp only [hvX, ↓reduceDIte] at hv
            exact (Finset.mem_sdiff.mp (eB j).2).2 (hv ▸ hXacc)
          · by_cases hvX' : v ∈ st.Xset
            · simp only [hvX', ↓reduceDIte] at hv
              exact (Finset.mem_sdiff.mp (eB j).2).2 (hv ▸ hXacc)
            · simp only [hvX', hvO, ↓reduceDIte] at hv
              exact (Finset.mem_sdiff.mp (eB j).2).2 (hv ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hvO)).2)⟩)
        ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      · intro v hv
        have hcv : c' v = (eB j).1 := (Finset.mem_filter.mp hv).2
        have hvD : v ∈ st.D := by
          by_contra hnotD
          simp only [D, Acur, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
            not_and_or, not_not] at hnotD
          rcases hnotD with hvX | hvO
          · have : c' v = X := by simp [c', hvX]
            rw [this] at hcv; exact (Finset.mem_sdiff.mp (eB j).2).2 (hcv ▸ hXacc)
          · by_cases hvX : v ∈ st.Xset
            · have : c' v = X := by simp [c', hvX]
              rw [this] at hcv; exact (Finset.mem_sdiff.mp (eB j).2).2 (hcv ▸ hXacc)
            · have : c' v = c₀ v := by simp [c', hvX, hvO]
              rw [this] at hcv
              exact (Finset.mem_sdiff.mp (eB j).2).2 (hcv ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hvO)).2)
        have hEq := hc'_D ⟨v, hvD⟩
        rw [hcv] at hEq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eB.injective (Subtype.ext hEq.symm)⟩
      · intro u hu
        refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
        rw [hc'_D u, (Finset.mem_filter.mp hu).2]
    have hc'_prop : IsProper G c' := by
      intro u v huv heq
      by_cases huX : u ∈ st.Xset
      · have hcu : c' u = X := by simp [c', huX]
        have hvX : v ∈ st.Xset := by
          have : v ∈ colorClass c' X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hcu⟩
          rwa [hc'_X] at this
        exact st.hX_indep huX hvX huv.ne huv
      · by_cases huO : u ∈ otherAcc G c₀ iS X
        · have hcu : c' u = c₀ u := by simp [c', huX, huO]
          have hY : c₀ u ∈ (accClasses G c₀ iS).erase X := mem_otherAcc_iff.mp huO
          have hvY : v ∈ colorClass c₀ (c₀ u) := by
            rw [← hc'_other (c₀ u) hY]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hcu⟩
          exact hnear.2.1 u v huv (Finset.mem_filter.mp hvY).2.symm
        · have huD : u ∈ st.D := by
            simp only [D, Acur, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
            exact not_or.mpr ⟨huX, huO⟩
          have hvD : v ∈ st.D := by
            by_contra hvnotD
            simp only [D, Acur, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
              not_or, not_and_or, not_not] at hvnotD
            have hcu := hc'_D ⟨u, huD⟩
            rcases hvnotD with hvX | hvO
            · have hcv : c' v = X := by simp [c', hvX]
              rw [hcu, hcv] at heq
              exact (Finset.mem_sdiff.mp (eB _).2).2 (heq.symm ▸ hXacc)
            · by_cases hvX : v ∈ st.Xset
              · have hcv : c' v = X := by simp [c', hvX]
                rw [hcu, hcv] at heq
                exact (Finset.mem_sdiff.mp (eB _).2).2 (heq.symm ▸ hXacc)
              · have hcv : c' v = c₀ v := by simp [c', hvX, hvO]
                rw [hcu, hcv] at heq
                exact (Finset.mem_sdiff.mp (eB _).2).2 (heq.symm ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hvO)).2)
          have hcu := hc'_D ⟨u, huD⟩
          have hcv := hc'_D ⟨v, hvD⟩
          rw [hcu, hcv] at heq
          exact hfD_prop ⟨u, huD⟩ ⟨v, hvD⟩ huv (eB.injective (Subtype.ext heq))
    let iL' : Fin r := (eB jL).1
    have hiSL' : iS ≠ iL' := fun h => (Finset.mem_sdiff.mp (eB jL).2).2 (by dsimp only [iL'] at h; rw [← h]; exact mem_accClasses_self G c₀ iS)
    have hc'_near : IsNearColoring G r s c' iS iL' := by
      refine ⟨hiSL', hc'_prop, ?_, ?_, ?_⟩
      · by_cases hXS : X = iS
        · subst hXS; rw [hc'_X, st.hX_card]; exact hnear.2.2.1
        · rw [hc'_other iS (Finset.mem_erase.mpr ⟨Ne.symm hXS, mem_accClasses_self G c₀ iS⟩)]
          exact hnear.2.2.1
      · rw [hc'_inacc_card jL, hjL]
      · intro k hkS hkL'
        by_cases hkacc : k ∈ accClasses G c₀ iS
        · by_cases hkX : k = X
          · subst hkX; rw [hc'_X, st.hX_card]
            have hkL₀ : k ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hkacc)
            exact hnear.2.2.2.2 k hkS hkL₀
          · rw [hc'_other k (Finset.mem_erase.mpr ⟨hkX, hkacc⟩)]
            have hkL₀ : k ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hkacc)
            exact hnear.2.2.2.2 k hkS hkL₀
        · have hk_inacc : k ∈ inaccClasses G c₀ iS :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkacc⟩
          let j : Fin b := eB.symm ⟨k, hk_inacc⟩
          have hkj : (eB j).1 = k := by simp [j]
          have hj_ne : j ≠ jL := fun h => hkL' (by rw [← hkj, h])
          rw [← hkj, hc'_inacc_card j, hother_j j hj_ne]
    -- Every class in `accClasses G c₀ iS` STILL reaches `iS` in `c'`!
    have hacc_sub : accClasses G c₀ iS ⊆ accClasses G c' iS := by
      intro U hU
      rw [mem_accClasses_iff]
      have hreach_other : ∀ W ∈ (accClasses G c₀ iS).erase X, Reaches G c' W iS := by
        intro W hW
        have hr0 := htarg.reaches_avoid hW
        obtain ⟨p, _, hmem, hhead, hlast, hchain⟩ := exists_simple_path_of_reachesIn hr0
        refine reachesIn_of_chain (fun x _ => Finset.mem_univ x) hhead hlast ?_
        -- Every arc on `p` uses classes in `acc₀.erase X`, which are identical in `c'` and `c₀`!
        have hchain_lift : ∀ l : List (Fin r), (∀ x ∈ l, x ∈ (accClasses G c₀ iS).erase X) →
            l.IsChain (MoveArc G c₀) → l.IsChain (MoveArc G c') := by
          intro l
          induction l with
          | nil => intro _ _; exact List.isChain_nil
          | cons a t ih =>
            cases t with
            | nil => intro _ _; exact List.isChain_singleton _
            | cons b' rest =>
              intro hm hc
              rw [List.isChain_cons_cons] at hc ⊢
              refine ⟨?_, ih (fun x hx => hm x (List.mem_cons_of_mem a hx)) hc.2⟩
              rcases hc.1 with ⟨w, hab, hcw, hmiss⟩
              have ha := hm a (by simp)
              have hb' := hm b' (by simp)
              have hw' : c' w = a := by
                have : w ∈ colorClass c' a := by rw [hc'_other a ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
                exact (Finset.mem_filter.mp this).2
              exact ⟨w, hab, hw', fun z hz => hmiss z (by rwa [hc'_other b' hb'] at hz)⟩
        exact hchain_lift p hmem hchain
      by_cases hUX : U = X
      · subst U
        by_cases hXS : X = iS
        · subst hXS; exact reachesIn_refl (Finset.mem_univ X)
        · obtain ⟨x_wit, hx_wit, Y_wit, hY_wit, hmiss⟩ := st.h_wit hXS
          have hXY : X ≠ Y_wit := (Finset.mem_erase.mp hY_wit).1.symm
          have hcx : c' x_wit = X := by simp [c', hx_wit]
          have harc : MoveArc G c' X Y_wit :=
            ⟨x_wit, hXY, hcx, fun z hz => hmiss z (by rwa [hc'_other Y_wit hY_wit] at hz)⟩
          exact reachesIn_trans (reachesIn_step (Finset.mem_univ X) (Finset.mem_univ Y_wit) harc)
            (hreach_other Y_wit hY_wit)
      · exact hreach_other U (Finset.mem_erase.mpr ⟨hUX, hU⟩)
    have hacc_eq : accClasses G c' iS = accClasses G c₀ iS := by
      refine Finset.eq_of_subset_of_card_le hacc_sub (hmax.2 c' iS iL' hc'_near) |>.symm
    have hmax' : HasMaxAccess G r s c' iS iL' :=
      ⟨hc'_near, fun c'' iS'' iL'' h'' => by
        change (accClasses G c'' iS'').card ≤ (accClasses G c' iS).card
        rw [hacc_eq]; exact hmax.2 c'' iS'' iL'' h''⟩
    have hB'_eq : Bset G c' iS = st.D := by
      ext v
      simp only [Bset, inaccClasses, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hacc_eq]
      constructor
      · intro hnot
        by_contra hnotD
        simp only [D, Acur, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          not_or, not_and_or, not_not] at hnotD
        rcases hnotD with hvX | hvO
        · have : c' v = X := by simp [c', hvX]
          exact hnot (this ▸ hXacc)
        · by_cases hvX : v ∈ st.Xset
          · have : c' v = X := by simp [c', hvX]
            exact hnot (this ▸ hXacc)
          · have : c' v = c₀ v := by simp [c', hvX, hvO]
            exact hnot (this ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hvO)).2)
      · intro hvD
        rw [hc'_D ⟨v, hvD⟩]
        exact (Finset.mem_sdiff.mp (eB _).2).2
    exact ⟨c', iL', hc'_near, hmax', hacc_eq, (eB jL).2, hc'_X, hc'_other, hB'_eq, hc'_D⟩
  let eB0 : Fin (inaccCount G c₀ iS) ≃ inaccClasses G c₀ iS :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  obtain ⟨c', iL', hn, hm, ha, hiL, hX, ho, hB, _⟩ := hbuild eB0
  exact ⟨c', iL', hn, hm, ha, hiL, hX, ho, hB, fun eB => by
    obtain ⟨c'', iL'', hn'', _, ha'', _, hX'', ho'', _, hD''⟩ := hbuild eB
    exact ⟨c'', iL'', hn'', ha'', hX'', ho'', hD''⟩⟩

/-- Helper: given ANY valid proper coloring of the accessible side where `X` has size `s - 1` (or
all accessible classes have size `s`) and `st.D \ {v}` admits a balanced `b`-coloring, we get an
equal `r`-coloring of `G` (contradicting `hfail`)!
Specifically, shifting any `Y ∈ acc₀.erase X` to `iS` inside `acc₀.erase X` leaves `Y` of size `s - 1`,
every other `U ∈ acc₀.erase X` of size `s`, and `st.Xset` untouched! -/
lemma shift_otherAcc_to_short (_st : TermState G c₀ iS X)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (htarg : IsTargetClass G c₀ iS X)
    {Y : Fin r} (hY : Y ∈ (accClasses G c₀ iS).erase X) :
    ∃ g : ↥(otherAcc G c₀ iS X : Set V) → Fin r,
      IsProper (G.induce (otherAcc G c₀ iS X : Set V)) g ∧
      (∀ u, g u ∈ (accClasses G c₀ iS).erase X) ∧
      (Finset.univ.filter (fun u => g u = Y)).card + 1 = s ∧
      (∀ U ∈ (accClasses G c₀ iS).erase X, U ≠ Y →
        (Finset.univ.filter (fun u => g u = U)).card = s) ∧
      (∀ u : ↥(otherAcc G c₀ iS X : Set V), g u = Y → u.1 ∈ colorClass c₀ Y) := by
  have hreach := htarg.reaches_avoid hY
  obtain ⟨p, hnodup, hmem, hhead, hlast, hchain⟩ := exists_simple_path_of_reachesIn hreach
  have hYacc := (Finset.mem_erase.mp hY).2
  have hYL : Y ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hYacc)
  obtain ⟨c₁, hc₁_near, hc₁_subY, hc₁_out, hc₁_moved, _⟩ :=
    shift_nearColoring hnear hYL hnodup hhead hlast hchain
  -- `c₁` agrees with `c₀` outside `p`, and only moves vertices within `p ⊆ acc₀.erase X`,
  -- so `c₁` maps `otherAcc` onto `acc₀.erase X`!
  have hstay : ∀ v : V, v ∈ otherAcc G c₀ iS X ↔ c₁ v ∈ (accClasses G c₀ iS).erase X := by
    intro v
    rw [mem_otherAcc_iff]
    by_cases hchg : c₁ v = c₀ v
    · rw [hchg]
    · have hm := hc₁_moved v hchg
      exact ⟨fun _ => hmem _ hm.2, fun _ => hmem _ hm.1⟩
  let g : ↥(otherAcc G c₀ iS X : Set V) → Fin r := fun u => c₁ u.1
  have hcard_g : ∀ U ∈ (accClasses G c₀ iS).erase X,
      (Finset.univ.filter (fun u : ↥(otherAcc G c₀ iS X : Set V) => g u = U)).card =
      (colorClass c₁ U).card := by
    intro U hU
    refine Finset.card_bij (fun u _ => u.1)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, (hstay v).mpr ((Finset.mem_filter.mp hv).2.symm ▸ hU)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
  refine ⟨g, fun u v huv => hc₁_near.2.1 u.1 v.1 huv, fun u => (hstay u.1).mp u.2, ?_, ?_, ?_⟩
  · rw [hcard_g Y hY]; exact hc₁_near.2.2.1
  · intro U hU hUY
    rw [hcard_g U hU]
    have hUL : U ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hU).2)
    exact hc₁_near.2.2.2.2 U hUY hUL
  · intro u hu
    exact hc₁_subY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)

/-- Helper: combining a proper coloring `fA` of `V \ S_rem` (using `acc₀`, all `a` classes of size `s`)
with a balanced `b`-coloring of `S_rem` (size `b * s`, hence all `b` classes of size `s`) gives an
equal `r`-coloring of `G`! -/
lemma equal_coloring_of_split {S_rem : Finset V}
    (hcard_rem : S_rem.card = inaccCount G c₀ iS * s)
    (hbal : EquitablyColorableFin (G.induce (S_rem : Set V)) (inaccCount G c₀ iS))
    (fA : ↥(Finset.univ \ S_rem : Finset V) → Fin r)
    (hfA_prop : IsProper (G.induce ((Finset.univ \ S_rem : Finset V) : Set V)) fA)
    (hfA_mem : ∀ u, fA u ∈ accClasses G c₀ iS)
    (hfA_card : ∀ U ∈ accClasses G c₀ iS, (Finset.univ.filter (fun u => fA u = U)).card = s) :
    EquitablyColorableFin G r := by
  let b := inaccCount G c₀ iS
  rcases hbal with ⟨fB, hfB_prop, hfB_eq⟩
  have hcardB : Fintype.card ↥(S_rem : Set V) = b * s := by simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact hcard_rem
  have hfB_all_s : ∀ j : Fin b, (colorClass fB j).card = s := by
    have hsum : ∑ j : Fin b, (colorClass fB j).card = b * s := by
      rw [← hcardB, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fB) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]; rfl
    intro j
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ∀ k : Fin b, (colorClass fB k).card ≤ s := fun k => by have : (colorClass fB k).card ≤ (colorClass fB j).card + 1 := hfB_eq k j; omega
      have hlt' := Finset.sum_lt_sum (fun k _ => hle k) ⟨j, Finset.mem_univ j, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt'; omega
    · have hge : ∀ k : Fin b, s ≤ (colorClass fB k).card := fun k => by have : (colorClass fB j).card ≤ (colorClass fB k).card + 1 := hfB_eq j k; omega
      have hgt' := Finset.sum_lt_sum (fun k _ => hge k) ⟨j, Finset.mem_univ j, hgt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hgt'; omega
  let eB : Fin b ≃ inaccClasses G c₀ iS := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let col : V → Fin r := fun v =>
    if hv : v ∈ S_rem then (eB (fB ⟨v, hv⟩)).1
    else fA ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
  refine ⟨col, ?_, ?_⟩
  · intro u v huv heq
    by_cases hu : u ∈ S_rem <;> by_cases hv : v ∈ S_rem
    · simp only [col, hu, hv, ↓reduceDIte] at heq
      exact hfB_prop ⟨u, hu⟩ ⟨v, hv⟩ huv (eB.injective (Subtype.ext heq))
    · simp only [col, hu, hv, ↓reduceDIte] at heq
      exact (Finset.mem_sdiff.mp (eB _).2).2 (heq ▸ hfA_mem _)
    · simp only [col, hu, hv, ↓reduceDIte] at heq
      exact (Finset.mem_sdiff.mp (eB _).2).2 (heq.symm ▸ hfA_mem _)
    · simp only [col, hu, hv, ↓reduceDIte] at heq
      exact hfA_prop ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩ huv heq
  · have hcard_col : ∀ k : Fin r, (colorClass col k).card = s := by
      intro k
      by_cases hk : k ∈ accClasses G c₀ iS
      · rw [← hfA_card k hk]
        refine Finset.card_bij
          (fun v hv => ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvS => ?_⟩⟩)
          ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
        · have hcv := (Finset.mem_filter.mp hv).2
          simp only [col, hvS, ↓reduceDIte] at hcv
          exact (Finset.mem_sdiff.mp (eB _).2).2 (hcv ▸ hk)
        · intro v hv
          have hvS : v ∉ S_rem := fun hvS => by
            have hcv := (Finset.mem_filter.mp hv).2
            simp only [col, hvS, ↓reduceDIte] at hcv
            exact (Finset.mem_sdiff.mp (eB _).2).2 (hcv ▸ hk)
          have hcv := (Finset.mem_filter.mp hv).2
          simp only [col, hvS, ↓reduceDIte] at hcv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩
        · intro u hu
          have huS : u.1 ∉ S_rem := (Finset.mem_sdiff.mp u.2).2
          refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
          simp only [col, huS, ↓reduceDIte]
          exact (Finset.mem_filter.mp hu).2
      · have hk_in : k ∈ inaccClasses G c₀ iS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩
        let j := eB.symm ⟨k, hk_in⟩
        have hkj : (eB j).1 = k := by simp [j]
        rw [← hfB_all_s j]
        refine Finset.card_bij
          (fun v hv => ⟨v, by
            change v ∈ S_rem
            by_contra hvS
            have hcv := (Finset.mem_filter.mp hv).2
            simp only [col, hvS, ↓reduceDIte] at hcv
            exact hk (by rw [← hcv]; exact hfA_mem ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩⟩)⟩)
          ?_ (fun _ _ _ _ h => congrArg (fun z : ↥(S_rem : Set V) => z.1) h) ?_
        · intro v hv
          have hvS : v ∈ S_rem := by
            by_contra hvS
            have hcv := (Finset.mem_filter.mp hv).2
            simp only [col, hvS, ↓reduceDIte] at hcv
            exact hk (by rw [← hcv]; exact hfA_mem ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩⟩)
          have hcv := (Finset.mem_filter.mp hv).2
          simp only [col, hvS, ↓reduceDIte] at hcv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eB.injective (Subtype.ext (hcv.trans hkj.symm))⟩
        · intro u hu
          have hu2 : u.1 ∈ S_rem := u.2
          refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
          simp only [col, hu2, ↓reduceDIte, (Finset.mem_filter.mp hu).2, hkj]
    intro i j
    change (colorClass col i).card ≤ (colorClass col j).card + 1
    rw [hcard_col i, hcard_col j]; omega

/-- Helper: given a `TermState` `st`, if we can put `v ∈ st.D` into `X` while balancing `st.D.erase v`
and exporting some locally movable vertex `x_exp ∈ st.Xset` (when `X ≠ iS`, or nothing when `X = iS`),
provided `Misses G (st.Xset.erase x_exp) v` (or `Misses G st.Xset v` when `X = iS`), we get an
equal `r`-coloring of `G`! -/
lemma equal_coloring_of_insert_into_X (st : TermState G c₀ iS X)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (htarg : IsTargetClass G c₀ iS X)
    {v : V} (hv_del : st.IsDeletable v)
    (hcan : (X = iS ∧ Misses G st.Xset v) ∨
      ∃ x ∈ st.Xset, st.IsLocMovable x ∧ Misses G (st.Xset.erase x) v) :
    EquitablyColorableFin G r := by
  have hXacc := htarg.mem_acc
  have hcard_rem : (st.D.erase v).card = inaccCount G c₀ iS * s := by
    have h1 := Finset.card_erase_add_one hv_del.1
    have h2 := st.card_D hnear hfail hXacc
    omega
  rcases hcan with ⟨hXS, hmiss⟩ | ⟨x, hxX, ⟨hXS, _, Y, hY, hx_missY⟩, hv_miss⟩
  · -- `X = iS`, `st.Xset` has size `s - 1`, `acc₀ = {iS}`!
    have hacc1 : accClasses G c₀ iS = {iS} := by
      rcases htarg with ⟨ha1, _⟩ | ⟨_, hterm⟩
      · exact Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_accClasses_self G c₀ iS, fun U hU => by
          by_contra hne
          have h2 : ({iS, U} : Finset (Fin r)) ⊆ accClasses G c₀ iS := by
            intro z hz; rcases Finset.mem_insert.mp hz with hz1 | hz'
            · rw [hz1]; exact mem_accClasses_self G c₀ iS
            · rw [Finset.mem_singleton.mp hz']; exact hU
          have hc := Finset.card_le_card h2
          rw [Finset.card_pair (Ne.symm hne)] at hc; unfold accCount at ha1; omega⟩
      · exact False.elim (hterm.2.1 hXS)
    let fA : (Finset.univ \ st.D.erase v : Finset V) → Fin r := fun _ => iS
    refine equal_coloring_of_split hcard_rem hv_del.2 fA ?_ (fun _ => mem_accClasses_self G c₀ iS) ?_
    · intro u w huw _
      have hu_in : u.1 ∈ insert v st.Xset := by
        have hu := (Finset.mem_sdiff.mp u.2).2
        by_cases h1 : u.1 = v
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · refine Finset.mem_insert.mpr (Or.inr ?_)
          have huA : u.1 ∈ st.Acur := by
            by_contra hnotA; exact hu (Finset.mem_erase.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotA⟩⟩)
          rcases Finset.mem_union.mp huA with huX | huO
          · exact huX
          · exfalso; have h1 := mem_otherAcc_iff.mp huO; subst hXS; rw [hacc1, Finset.erase_singleton] at h1; simp at h1
      have hw_in : w.1 ∈ insert v st.Xset := by
        have hw := (Finset.mem_sdiff.mp w.2).2
        by_cases h1 : w.1 = v
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · refine Finset.mem_insert.mpr (Or.inr ?_)
          have hwA : w.1 ∈ st.Acur := by
            by_contra hnotA; exact hw (Finset.mem_erase.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotA⟩⟩)
          rcases Finset.mem_union.mp hwA with hwX | hwO
          · exact hwX
          · exfalso; have h1 := mem_otherAcc_iff.mp hwO; subst hXS; rw [hacc1, Finset.erase_singleton] at h1; simp at h1
      rcases Finset.mem_insert.mp hu_in with hu_v | huX <;> rcases Finset.mem_insert.mp hw_in with hw_v | hwX
      · exact huw.ne (Subtype.ext (hu_v.trans hw_v.symm))
      · have hG : G.Adj u.1 w.1 := huw; rw [hu_v] at hG; exact hmiss w.1 hwX hG
      · have hG : G.Adj w.1 u.1 := huw.symm; rw [hw_v] at hG; exact hmiss u.1 huX hG
      · exact st.hX_indep huX hwX (fun h => huw.ne (Subtype.ext h)) huw
    · intro U hU
      rw [hacc1, Finset.mem_singleton] at hU; rw [hU]
      have hcard_univ : (Finset.univ \ st.D.erase v : Finset V).card = s := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (st.D.erase v))
        have h2 := st.card_Acur hXacc
        have h3 := (card_Aset_and_Bset hnear hfail).1
        have h4 := (card_Aset_and_Bset hnear hfail).2
        have htot : (Aset G c₀ iS).card + (Bset G c₀ iS).card = (Finset.univ : Finset V).card := by
          have ha := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Aset G c₀ iS))
          have hb : (Finset.univ \ Aset G c₀ iS) = Bset G c₀ iS := by ext z; simp [Aset, Bset, inaccClasses]
          rw [hb] at ha; omega
        have ha1 : accCount G c₀ iS = 1 := by unfold accCount; rw [hacc1, Finset.card_singleton]
        rw [ha1, one_mul] at h3; omega
      simpa [fA, Fintype.card_coe] using hcard_univ
  · -- `X ≠ iS`: export `x` into `Y` (shifting `Y → ... → iS` inside `otherAcc`) and put `v` into `X`!
    obtain ⟨g, hg_prop, hg_mem, hg_Y, hg_oth, hg_subY⟩ := st.shift_otherAcc_to_short hnear hfail htarg hY
    have hv_not_X : v ∉ st.Xset := (st.mem_D_iff.mp hv_del.1).1
    have hv_not_O : v ∉ otherAcc G c₀ iS X := by
      intro hO; rcases Finset.mem_biUnion.mp hO with ⟨Z, hZ, hvZ⟩
      exact (st.mem_D_iff.mp hv_del.1).2 Z hZ hvZ
    have hx_not_O : x ∉ otherAcc G c₀ iS X := Finset.disjoint_left.mp st.disj_Xset_otherAcc hxX
    have hx_ne_v : x ≠ v := fun h => hv_not_X (h ▸ hxX)
    let S_A := Finset.univ \ st.D.erase v
    let fA : ↥(S_A : Set V) → Fin r := fun u =>
      if hu : u.1 = x then Y
      else if huO : u.1 ∈ otherAcc G c₀ iS X then g ⟨u.1, huO⟩
      else X
    have hfA_mem : ∀ u : ↥(S_A : Set V), fA u ∈ accClasses G c₀ iS := by
      intro u; simp only [fA]
      split_ifs with h1 h2
      · exact (Finset.mem_erase.mp hY).2
      · exact (Finset.mem_erase.mp (hg_mem _)).2
      · exact hXacc
    have hfA_prop : IsProper (G.induce (S_A : Set V)) fA := by
      intro u w huw heq
      have hmem_X_or : ∀ z : ↥(S_A : Set V), z.1 ≠ x → z.1 ∉ otherAcc G c₀ iS X →
          z.1 = v ∨ z.1 ∈ st.Xset.erase x := by
        intro z hzx hzO
        by_cases hzv : z.1 = v
        · exact Or.inl hzv
        · right
          have hzA : z.1 ∈ st.Acur := by
            by_contra hnotA
            exact (Finset.mem_sdiff.mp z.2).2 (Finset.mem_erase.mpr ⟨hzv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotA⟩⟩)
          exact Finset.mem_erase.mpr ⟨hzx, (Finset.mem_union.mp hzA).resolve_right hzO⟩
      have hYX : Y ≠ X := (Finset.mem_erase.mp hY).1
      by_cases hux : u.1 = x <;> by_cases hwx : w.1 = x
      · exact huw.ne (Subtype.ext (hux.trans hwx.symm))
      · simp only [fA, hux, hwx, ↓reduceDIte] at heq
        by_cases hwO : w.1 ∈ otherAcc G c₀ iS X
        · simp only [hwO, ↓reduceDIte] at heq
          have hwY : w.1 ∈ colorClass c₀ Y := hg_subY ⟨w.1, hwO⟩ heq.symm
          exact hx_missY w.1 hwY (hux ▸ huw)
        · simp only [hwO, ↓reduceDIte] at heq; exact hYX heq
      · simp only [fA, hux, hwx, ↓reduceDIte] at heq
        by_cases huO : u.1 ∈ otherAcc G c₀ iS X
        · simp only [huO, ↓reduceDIte] at heq
          have huY : u.1 ∈ colorClass c₀ Y := hg_subY ⟨u.1, huO⟩ heq
          exact hx_missY u.1 huY (hwx ▸ huw.symm)
        · simp only [huO, ↓reduceDIte] at heq; exact hYX heq.symm
      · simp only [fA, hux, hwx, ↓reduceDIte] at heq
        by_cases huO : u.1 ∈ otherAcc G c₀ iS X <;> by_cases hwO : w.1 ∈ otherAcc G c₀ iS X
        · simp only [huO, hwO, ↓reduceDIte] at heq
          exact hg_prop ⟨u.1, huO⟩ ⟨w.1, hwO⟩ huw heq
        · simp only [huO, hwO, ↓reduceDIte] at heq
          exact (Finset.mem_erase.mp (hg_mem ⟨u.1, huO⟩)).1 heq
        · simp only [huO, hwO, ↓reduceDIte] at heq
          exact (Finset.mem_erase.mp (hg_mem ⟨w.1, hwO⟩)).1 heq.symm
        · rcases hmem_X_or u hux huO with huv' | huX' <;> rcases hmem_X_or w hwx hwO with hwv' | hwX'
          · exact huw.ne (Subtype.ext (huv'.trans hwv'.symm))
          · exact hv_miss w.1 hwX' (huv' ▸ huw)
          · exact hv_miss u.1 huX' (hwv' ▸ huw.symm)
          · exact st.hX_indep (Finset.mem_erase.mp huX').2 (Finset.mem_erase.mp hwX').2 (fun h => huw.ne (Subtype.ext h)) huw
    have hfA_card : ∀ U ∈ accClasses G c₀ iS, (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = U)).card = s := by
      intro U hU
      by_cases hUX : U = X
      · subst U
        have hbij : (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = X)).card =
            (insert v (st.Xset.erase x)).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro u hu
            have hcu := (Finset.mem_filter.mp hu).2
            simp only [fA] at hcu
            by_cases hux : u.1 = x
            · simp only [hux, ↓reduceDIte] at hcu; exact False.elim ((Finset.mem_erase.mp hY).1 hcu)
            · simp only [hux, ↓reduceDIte] at hcu
              by_cases huO : u.1 ∈ otherAcc G c₀ iS X
              · simp only [huO, ↓reduceDIte] at hcu; exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hcu)
              · by_cases huv' : u.1 = v
                · exact Finset.mem_insert.mpr (Or.inl huv')
                · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hux, ?_⟩))
                  have huA : u.1 ∈ st.Acur := by
                    by_contra hnotA
                    exact (Finset.mem_sdiff.mp u.2).2 (Finset.mem_erase.mpr ⟨huv', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotA⟩⟩)
                  exact (Finset.mem_union.mp huA).resolve_right huO
          · intro z hz
            have hzS : z ∈ S_A := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases Finset.mem_insert.mp hz with hzv | hzX
              · rw [hzv]; exact Finset.notMem_erase v st.D
              · intro hD; exact (st.mem_D_iff.mp (Finset.mem_erase.mp hD).2).1 (Finset.mem_erase.mp hzX).2
            have hzx : z ≠ x := by
              rcases Finset.mem_insert.mp hz with hzv | hzX
              · rw [hzv]; exact hx_ne_v.symm
              · exact (Finset.mem_erase.mp hzX).1
            have hzO : z ∉ otherAcc G c₀ iS X := by
              rcases Finset.mem_insert.mp hz with hzv | hzX
              · rw [hzv]; exact hv_not_O
              · exact Finset.disjoint_left.mp st.disj_Xset_otherAcc (Finset.mem_erase.mp hzX).2
            exact ⟨⟨z, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, hzx, hzO]⟩, rfl⟩
        rw [hbij, Finset.card_insert_of_notMem (fun h => hv_not_X (Finset.mem_erase.mp h).2),
          Finset.card_erase_add_one hxX, st.hX_card]
        have hXL : X ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hXacc)
        exact hnear.2.2.2.2 X hXS hXL
      · have hU_er : U ∈ (accClasses G c₀ iS).erase X := Finset.mem_erase.mpr ⟨hUX, hU⟩
        by_cases hUY : U = Y
        · subst U
          have hcard_eq : (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = Y)).card =
              (Finset.univ.filter (fun u : ↥(otherAcc G c₀ iS X : Set V) => g u = Y)).card + 1 := by
            have hxSA : x ∈ S_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hD =>
              (st.mem_D_iff.mp (Finset.mem_erase.mp hD).2).1 hxX⟩
            let xS : ↥(S_A : Set V) := ⟨x, hxSA⟩
            have hx_mem : xS ∈ Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = Y) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, xS]⟩
            rw [← Finset.card_erase_add_one hx_mem]; congr 1
            refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(otherAcc G c₀ iS X : Set V) => z.1) h)) ?_
            · have hne : u ≠ xS := (Finset.mem_erase.mp hu).1
              have hux : u.1 ≠ x := fun h => hne (Subtype.ext h)
              have hcu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
              simp only [fA, hux, ↓reduceDIte] at hcu
              change u.1 ∈ otherAcc G c₀ iS X; by_contra huO; simp only [huO, ↓reduceDIte] at hcu; exact (Finset.mem_erase.mp hU_er).1 hcu.symm
            · intro u hu
              have hux : u.1 ≠ x := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
              have hcu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
              simp only [fA, hux, ↓reduceDIte] at hcu
              have huO : u.1 ∈ otherAcc G c₀ iS X := by
                by_contra h; simp only [h, ↓reduceDIte] at hcu; exact (Finset.mem_erase.mp hY).1 hcu.symm
              simp only [huO, ↓reduceDIte] at hcu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
            · intro z hz
              have hzSA : z.1 ∈ S_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hD =>
                (Finset.mem_sdiff.mp (Finset.mem_erase.mp hD).2).2 (Finset.mem_union.mpr (Or.inr z.2))⟩
              have hzx : z.1 ≠ x := fun h => hx_not_O (h ▸ z.2)
              refine ⟨⟨z.1, hzSA⟩, Finset.mem_erase.mpr ⟨fun h => hzx (congrArg (fun q : ↥(S_A : Set V) => q.1) h),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Subtype.ext rfl⟩
              have hzO : z.1 ∈ otherAcc G c₀ iS X := z.2
              simp only [fA, hzx, hzO, ↓reduceDIte]
              exact (Finset.mem_filter.mp hz).2
          rw [hcard_eq]; omega
        · rw [← hg_oth U hU_er hUY]
          refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(otherAcc G c₀ iS X : Set V) => z.1) h)) ?_
          · have hcu := (Finset.mem_filter.mp hu).2
            simp only [fA] at hcu
            by_cases hux : u.1 = x
            · simp only [hux, ↓reduceDIte] at hcu; exact False.elim (hUY hcu.symm)
            · simp only [hux, ↓reduceDIte] at hcu
              change u.1 ∈ otherAcc G c₀ iS X; by_contra huO; simp only [huO, ↓reduceDIte] at hcu; exact (Finset.mem_erase.mp hU_er).1 hcu.symm
          · intro u hu
            have hcu := (Finset.mem_filter.mp hu).2
            simp only [fA] at hcu
            have hux : u.1 ≠ x := fun h => by simp only [h, ↓reduceDIte] at hcu; exact hUY hcu.symm
            simp only [hux, ↓reduceDIte] at hcu
            have huO : u.1 ∈ otherAcc G c₀ iS X := by
              by_contra h; simp only [h, ↓reduceDIte] at hcu; exact (Finset.mem_erase.mp hU_er).1 hcu.symm
            simp only [huO, ↓reduceDIte] at hcu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
          · intro z hz
            have hzSA : z.1 ∈ S_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hD =>
              (Finset.mem_sdiff.mp (Finset.mem_erase.mp hD).2).2 (Finset.mem_union.mpr (Or.inr z.2))⟩
            have hzx : z.1 ≠ x := fun h => hx_not_O (h ▸ z.2)
            refine ⟨⟨z.1, hzSA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
            have hzO : z.1 ∈ otherAcc G c₀ iS X := z.2
            simp only [fA, hzx, hzO, ↓reduceDIte]
            exact (Finset.mem_filter.mp hz).2
    exact equal_coloring_of_split hcard_rem hv_del.2 fA hfA_prop hfA_mem hfA_card

/-- **Lemma 6.1 (`solo`, Part 1)**: If `v` is a deletable solo at `x`, then `x` is immovable! -/
theorem solo_immovable (st : TermState G c₀ iS X)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (htarg : IsTargetClass G c₀ iS X)
    {v x : V} (hv_del : st.IsDeletable v) (hsolo : st.IsSolo v x) :
    ¬ st.IsLocMovable x := by
  intro hmov
  exact hfail (st.equal_coloring_of_insert_into_X hnear hfail htarg hv_del
    (Or.inr ⟨x, hsolo.2.1, hmov, hsolo.misses_erase⟩))

/-- Private helper factored out of `solo_adj_of_deg_le` to keep heartbeats low:
if `x` has unique neighbor `z` in balanced class `Ccls jz` and `z` misses `X' = insert v (st.Xset.erase x)`,
replacing `z` by `x` in `Ccls jz` and putting `z` into `X'` (exporting `x_wit` if `X ≠ iS`) yields an equal coloring. -/
private lemma solo_adj_put_in_X' (st : TermState G c₀ iS X)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (htarg : IsTargetClass G c₀ iS X)
    {v x : V} (hv_del : st.IsDeletable v) (hsolo : st.IsSolo v x)
    (hx_imm : ¬ st.IsLocMovable x)
    (fD : ↥(st.D.erase v : Set V) → Fin (inaccCount G c₀ iS))
    (hfD_prop : IsProper (G.induce (st.D.erase v : Set V)) fD)
    (hfD_all_s : ∀ j : Fin (inaccCount G c₀ iS), (colorClass fD j).card = s)
    (z : V) (jz : Fin (inaccCount G c₀ iS))
    (hz_in : z ∈ (st.D.erase v).filter (fun u => ∃ h : u ∈ st.D.erase v, fD ⟨u, h⟩ = jz))
    (hNz : N_in G ((st.D.erase v).filter (fun u => ∃ h : u ∈ st.D.erase v, fD ⟨u, h⟩ = jz)) x = {z})
    (hz_missX' : Misses G (insert v (st.Xset.erase x)) z) : False := by
  have hXacc := htarg.mem_acc
  let b := inaccCount G c₀ iS
  let X' : Finset V := insert v (st.Xset.erase x)
  have hv_notX : v ∉ st.Xset := (st.mem_D_iff.mp hv_del.1).1
  have hX'_indep : G.IsIndepSet (X' : Set V) := by
    intro a ha b' hb' hne hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb' with rfl | hb''
    · exact hne rfl
    · exact hsolo.misses_erase b' hb'' hab
    · exact hsolo.misses_erase a ha' hab.symm
    · exact st.hX_indep (Finset.mem_erase.mp ha').2 (Finset.mem_erase.mp hb'').2 hne hab
  have hX'_card : X'.card = (colorClass c₀ X).card := by
    rw [Finset.card_insert_of_notMem (fun h => hv_notX (Finset.mem_erase.mp h).2),
      Finset.card_erase_add_one hsolo.2.1, st.hX_card]
  let Ccls : Fin b → Finset V := fun j => (st.D.erase v).filter (fun u => ∃ h : u ∈ st.D.erase v, fD ⟨u, h⟩ = j)
  have hCcls_card : ∀ j : Fin b, (Ccls j).card = s := by
    intro j; rw [← hfD_all_s j]
    refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩)
      (fun u hu => by rcases (Finset.mem_filter.mp hu).2 with ⟨_, h⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u hu => ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, (Finset.mem_filter.mp hu).2⟩, Subtype.ext rfl⟩)
  -- `st_swapped` has `X' = insert v (st.Xset.erase x)`, and `S_rem = insert x ((st.D.erase v).erase z)`
  -- admits a balanced `b`-coloring of equal sizes `s` (replacing `z` by `x` in `Ccls jz`)!
  have hzDv : z ∈ st.D.erase v := (Finset.mem_filter.mp hz_in).1
  have hx_not_Dv : x ∉ st.D.erase v := fun h => (st.mem_D_iff.mp (Finset.mem_erase.mp h).2).1 hsolo.2.1
  have hzx : z ≠ x := fun h => hx_not_Dv (h ▸ hzDv)
  let S_rem : Finset V := insert x ((st.D.erase v).erase z)
  have hcard_Srem : S_rem.card = b * s := by
    rw [Finset.card_insert_of_notMem (fun h => hx_not_Dv (Finset.mem_erase.mp h).2),
      Finset.card_erase_add_one hzDv]
    have h1 := Finset.card_erase_add_one hv_del.1
    have h2 := st.card_D hnear hfail hXacc; dsimp only [b]; omega
  have hbal_Srem : EquitablyColorableFin (G.induce (S_rem : Set V)) b := by
    let fB' : ↥(S_rem : Set V) → Fin b := fun u =>
      if hu : u.1 = x then jz
      else fD ⟨u.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp u.2).resolve_left hu)).2⟩
    refine ⟨fB', ?_, ?_⟩
    · intro a b' hab heq
      by_cases hax : a.1 = x <;> by_cases hbx : b'.1 = x
      · exact hab.ne (Subtype.ext (hax.trans hbx.symm))
      · simp only [fB', hax, hbx, ↓reduceDIte] at heq
        have hb_er := (Finset.mem_insert.mp b'.2).resolve_left hbx
        have hb_in : b'.1 ∈ Ccls jz := Finset.mem_filter.mpr
          ⟨(Finset.mem_erase.mp hb_er).2, (Finset.mem_erase.mp hb_er).2, heq.symm⟩
        have hb_N : b'.1 ∈ N_in G (Ccls jz) x := mem_N_in.mpr ⟨hax ▸ hab, hb_in⟩
        rw [hNz, Finset.mem_singleton] at hb_N
        exact (Finset.mem_erase.mp hb_er).1 hb_N
      · simp only [fB', hax, hbx, ↓reduceDIte] at heq
        have ha_er := (Finset.mem_insert.mp a.2).resolve_left hax
        have ha_in : a.1 ∈ Ccls jz := Finset.mem_filter.mpr
          ⟨(Finset.mem_erase.mp ha_er).2, (Finset.mem_erase.mp ha_er).2, heq⟩
        have ha_N : a.1 ∈ N_in G (Ccls jz) x := mem_N_in.mpr ⟨hbx ▸ hab.symm, ha_in⟩
        rw [hNz, Finset.mem_singleton] at ha_N
        exact (Finset.mem_erase.mp ha_er).1 ha_N
      · simp only [fB', hax, hbx, ↓reduceDIte] at heq
        exact hfD_prop ⟨a.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp a.2).resolve_left hax)).2⟩ ⟨b'.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp b'.2).resolve_left hbx)).2⟩ hab heq
    · have hfB'_card : ∀ k : Fin b, (colorClass fB' k).card = s := by
        intro k
        have hbij : (colorClass fB' k).card = (if k = jz then insert x ((Ccls jz).erase z) else Ccls k).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro u hu
            have hfu := (Finset.mem_filter.mp hu).2
            by_cases hux : u.1 = x
            · simp only [fB', hux, ↓reduceDIte] at hfu
              subst hfu; simp [hux]
            · simp only [fB', hux, ↓reduceDIte] at hfu
              have hu_er := (Finset.mem_insert.mp u.2).resolve_left hux
              split_ifs with hkj
              · subst hkj; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
                  ⟨(Finset.mem_erase.mp hu_er).1, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hu_er).2, _, hfu⟩⟩))
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hu_er).2, _, hfu⟩
          · intro y hy
            by_cases hkj : k = jz
            · subst hkj; simp only [↓reduceIte] at hy
              rcases Finset.mem_insert.mp hy with hyx' | hy'
              · exact ⟨⟨x, Finset.mem_insert_self _ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fB']⟩, hyx'.symm⟩
              · rcases Finset.mem_erase.mp hy' with ⟨hyz, hyC⟩
                rcases (Finset.mem_filter.mp hyC).2 with ⟨hyDv, hfy⟩
                have hyx : y ≠ x := fun h => hx_not_Dv (h ▸ hyDv)
                exact ⟨⟨y, Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hyz, hyDv⟩))⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fB', hyx, hfy]⟩, rfl⟩
            · simp only [hkj, ↓reduceIte] at hy
              rcases (Finset.mem_filter.mp hy).2 with ⟨hyDv, hfy⟩
              have hyx : y ≠ x := fun h => hx_not_Dv (h ▸ hyDv)
              have hyz : y ≠ z := fun h => by
                subst h; rcases (Finset.mem_filter.mp hz_in).2 with ⟨_, hfz⟩
                exact hkj (hfy.symm.trans hfz)
              exact ⟨⟨y, Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hyz, hyDv⟩))⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fB', hyx, hfy]⟩, rfl⟩
        rw [hbij]
        split_ifs with hkj
        · subst k
          rw [Finset.card_insert_of_notMem (fun h => hx_not_Dv (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1),
            Finset.card_erase_add_one hz_in, hCcls_card jz]
        · exact hCcls_card k
      intro i j; change (colorClass fB' i).card ≤ (colorClass fB' j).card + 1
      rw [hfB'_card i, hfB'_card j]; omega
  -- Now put `z` into `X'` (and export `x_wit` if `X ≠ iS`) to get an equal `r`-coloring of `G`!
  have hcomp_eq : Finset.univ \ S_rem = insert z (X' ∪ otherAcc G c₀ iS X) := by
    ext u
    simp only [S_rem, X', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_union, D, Acur]
    by_cases huz : u = z
    · subst huz; simp [hzx]
    · by_cases hux : u = x
      · subst hux
        have hxv : u ≠ v := fun h => hv_notX (h ▸ hsolo.2.1)
        have hxO : u ∉ otherAcc G c₀ iS X := Finset.disjoint_left.mp st.disj_Xset_otherAcc hsolo.2.1
        simp [huz, hxv, hxO]
      · by_cases huv' : u = v
        · subst huv'; simp [huz, hux]
        · tauto
  -- Apply `equal_coloring_of_split` directly!
  by_cases hXS : X = iS
  · have hacc1 : accClasses G c₀ iS = {iS} := by
      rcases htarg with ⟨ha1, _⟩ | ⟨_, hterm⟩
      · exact Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_accClasses_self G c₀ iS, fun U hU => by
          by_contra hne
          have hc := Finset.card_le_card (show ({iS, U} : Finset (Fin r)) ⊆ accClasses G c₀ iS from by
            intro y hy; rcases Finset.mem_insert.mp hy with hy1 | hy'
            · rw [hy1]; exact mem_accClasses_self G c₀ iS
            · rw [Finset.mem_singleton.mp hy']; exact hU)
          rw [Finset.card_pair (Ne.symm hne)] at hc; unfold accCount at ha1; omega⟩
      · exact False.elim (hterm.2.1 hXS)
    have hO_empty : otherAcc G c₀ iS X = ∅ := by
      simp [otherAcc, hXS, hacc1]
    apply hfail
    refine equal_coloring_of_split hcard_Srem hbal_Srem (fun _ => iS) ?_ (fun _ => mem_accClasses_self G c₀ iS) ?_
    · intro a b' hab _
      have hcomp_simp : Finset.univ \ S_rem = insert z X' := by rw [hcomp_eq, hO_empty, Finset.union_empty]
      have ha : a.1 ∈ insert z X' := hcomp_simp ▸ a.2
      have hb' : b'.1 ∈ insert z X' := hcomp_simp ▸ b'.2
      rcases Finset.mem_insert.mp ha with haz | ha' <;> rcases Finset.mem_insert.mp hb' with hbz | hb''
      · exact hab.ne (Subtype.ext (haz.trans hbz.symm))
      · have hG : G.Adj a.1 b'.1 := hab; rw [haz] at hG; exact hz_missX' b'.1 hb'' hG
      · have hG : G.Adj b'.1 a.1 := hab.symm; rw [hbz] at hG; exact hz_missX' a.1 ha' hG
      · exact hX'_indep ha' hb'' (fun h => hab.ne (Subtype.ext h)) hab
    · intro U hU
      rw [hacc1, Finset.mem_singleton] at hU; rw [hU]
      have hcard_ins : (Finset.univ \ S_rem : Finset V).card = s := by
        rw [hcomp_eq, hO_empty, Finset.union_empty, Finset.card_insert_of_notMem, hX'_card, hXS]
        · have := hnear.2.2.1; omega
        · intro hzX'; rcases Finset.mem_insert.mp hzX' with h1 | h2
          · exact (Finset.mem_erase.mp hzDv).1 h1
          · exact (st.mem_D_iff.mp (Finset.mem_erase.mp hzDv).2).1 (Finset.mem_erase.mp h2).2
      simpa [Fintype.card_coe] using hcard_ins
  · -- `X ≠ iS`: export `x_wit ∈ X'` along `Y_wit`!
    obtain ⟨x_wit, hx_wit, Y_wit, hY_wit, hxw_miss⟩ := st.h_wit hXS
    have hxw_ne_x : x_wit ≠ x := fun h => hx_imm ⟨hXS, hsolo.2.1, Y_wit, hY_wit, h ▸ hxw_miss⟩
    have hxw_in_X' : x_wit ∈ X' := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxw_ne_x, hx_wit⟩))
    have hxw_not_O : x_wit ∉ otherAcc G c₀ iS X := Finset.disjoint_left.mp st.disj_Xset_otherAcc hx_wit
    obtain ⟨g, hg_prop, hg_mem, hg_Y, hg_oth, hg_subY⟩ := st.shift_otherAcc_to_short hnear hfail htarg hY_wit
    have hz_not_X' : z ∉ X' := fun hzX' => by
      rcases Finset.mem_insert.mp hzX' with h1 | h2
      · exact (Finset.mem_erase.mp hzDv).1 h1
      · exact (st.mem_D_iff.mp (Finset.mem_erase.mp hzDv).2).1 (Finset.mem_erase.mp h2).2
    have hz_not_O : z ∉ otherAcc G c₀ iS X := fun hO =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzDv).2).2 (Finset.mem_union.mpr (Or.inr hO))
    have hxw_ne_z : x_wit ≠ z := fun h => hz_not_X' (h ▸ hxw_in_X')
    let S_A := Finset.univ \ S_rem
    let fA : ↥(S_A : Set V) → Fin r := fun u =>
      if hu : u.1 = x_wit then Y_wit
      else if huO : u.1 ∈ otherAcc G c₀ iS X then g ⟨u.1, huO⟩
      else X
    have hdisj_X'_O : Disjoint X' (otherAcc G c₀ iS X) := by
      rw [Finset.disjoint_left]; intro u huX' huO
      rcases Finset.mem_insert.mp huX' with rfl | hu'
      · exact (Finset.mem_sdiff.mp hv_del.1).2 (Finset.mem_union.mpr (Or.inr huO))
      · exact Finset.disjoint_left.mp st.disj_Xset_otherAcc (Finset.mem_erase.mp hu').2 huO
    apply hfail
    refine equal_coloring_of_split hcard_Srem hbal_Srem fA ?_ ?_ ?_
    · intro a b' hab heq
      have hYX : Y_wit ≠ X := (Finset.mem_erase.mp hY_wit).1
      have hmem_zX : ∀ u : ↥(S_A : Set V), u.1 ≠ x_wit → u.1 ∉ otherAcc G c₀ iS X →
          u.1 = z ∨ u.1 ∈ X'.erase x_wit := by
        intro u huxw huO
        have hu : u.1 ∈ Finset.univ \ S_rem := u.2; rw [hcomp_eq] at hu
        rcases Finset.mem_insert.mp hu with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Finset.mem_erase.mpr ⟨huxw, (Finset.mem_union.mp h2).resolve_right huO⟩)
      by_cases hax : a.1 = x_wit <;> by_cases hbx : b'.1 = x_wit
      · exact hab.ne (Subtype.ext (hax.trans hbx.symm))
      · simp only [fA, hax, hbx, ↓reduceDIte] at heq
        by_cases hbO : b'.1 ∈ otherAcc G c₀ iS X
        · simp only [hbO, ↓reduceDIte] at heq
          have hG : G.Adj a.1 b'.1 := hab; rw [hax] at hG; exact hxw_miss b'.1 (hg_subY ⟨b'.1, hbO⟩ heq.symm) hG
        · simp only [hbO, ↓reduceDIte] at heq; exact hYX heq
      · simp only [fA, hax, hbx, ↓reduceDIte] at heq
        by_cases haO : a.1 ∈ otherAcc G c₀ iS X
        · simp only [haO, ↓reduceDIte] at heq
          have hG : G.Adj b'.1 a.1 := hab.symm; rw [hbx] at hG; exact hxw_miss a.1 (hg_subY ⟨a.1, haO⟩ heq) hG
        · simp only [haO, ↓reduceDIte] at heq; exact hYX heq.symm
      · simp only [fA, hax, hbx, ↓reduceDIte] at heq
        by_cases haO : a.1 ∈ otherAcc G c₀ iS X <;> by_cases hbO : b'.1 ∈ otherAcc G c₀ iS X
        · simp only [haO, hbO, ↓reduceDIte] at heq; exact hg_prop ⟨a.1, haO⟩ ⟨b'.1, hbO⟩ hab heq
        · simp only [haO, hbO, ↓reduceDIte] at heq; exact (Finset.mem_erase.mp (hg_mem _)).1 heq
        · simp only [haO, hbO, ↓reduceDIte] at heq; exact (Finset.mem_erase.mp (hg_mem _)).1 heq.symm
        · rcases hmem_zX a hax haO with haz | ha' <;> rcases hmem_zX b' hbx hbO with hbz | hb''
          · exact hab.ne (Subtype.ext (haz.trans hbz.symm))
          · have hG : G.Adj a.1 b'.1 := hab; rw [haz] at hG; exact hz_missX' b'.1 (Finset.mem_erase.mp hb'').2 hG
          · have hG : G.Adj b'.1 a.1 := hab.symm; rw [hbz] at hG; exact hz_missX' a.1 (Finset.mem_erase.mp ha').2 hG
          · exact hX'_indep (Finset.mem_erase.mp ha').2 (Finset.mem_erase.mp hb'').2 (fun h => hab.ne (Subtype.ext h)) hab
    · intro u; simp only [fA]; split_ifs
      · exact (Finset.mem_erase.mp hY_wit).2
      · exact (Finset.mem_erase.mp (hg_mem _)).2
      · exact hXacc
    · intro U hU
      by_cases hUX : U = X
      · subst U
        have hbij : (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = X)).card =
            (insert z (X'.erase x_wit)).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro u hu
            have hfu := (Finset.mem_filter.mp hu).2; simp only [fA] at hfu
            by_cases hux : u.1 = x_wit
            · simp only [hux, ↓reduceDIte] at hfu; exact False.elim ((Finset.mem_erase.mp hY_wit).1 hfu)
            · simp only [hux, ↓reduceDIte] at hfu
              by_cases huO : u.1 ∈ otherAcc G c₀ iS X
              · simp only [huO, ↓reduceDIte] at hfu; exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hfu)
              · have hu2 : u.1 ∈ Finset.univ \ S_rem := u.2; rw [hcomp_eq] at hu2
                rcases Finset.mem_insert.mp hu2 with h1 | h2
                · exact Finset.mem_insert.mpr (Or.inl h1)
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hux, (Finset.mem_union.mp h2).resolve_right huO⟩))
          · intro y hy
            have hySA : y ∈ S_A := by
              dsimp only [S_A]; rw [hcomp_eq]; rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mp hy').2)))
            have hyx : y ≠ x_wit := by
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hxw_ne_z.symm
              · exact (Finset.mem_erase.mp hy').1
            have hyO : y ∉ otherAcc G c₀ iS X := by
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hz_not_O
              · exact Finset.disjoint_left.mp hdisj_X'_O (Finset.mem_erase.mp hy').2
            exact ⟨⟨y, hySA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, hyx, hyO]⟩, rfl⟩
        change (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = X)).card = s
        rw [hbij, Finset.card_insert_of_notMem (fun h => hz_not_X' (Finset.mem_erase.mp h).2),
          Finset.card_erase_add_one hxw_in_X', hX'_card]
        exact hnear.2.2.2.2 X hXS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hXacc))
      · have hU_er : U ∈ (accClasses G c₀ iS).erase X := Finset.mem_erase.mpr ⟨hUX, hU⟩
        by_cases hUY : U = Y_wit
        · subst U
          have hxwSA : x_wit ∈ S_A := by
            dsimp only [S_A]; rw [hcomp_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hxw_in_X')))
          let xwS : ↥(S_A : Set V) := ⟨x_wit, hxwSA⟩
          have hx_mem : xwS ∈ Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = Y_wit) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, xwS]⟩
          change (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = Y_wit)).card = s
          rw [← Finset.card_erase_add_one hx_mem]
          have hbij : ((Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = Y_wit)).erase xwS).card =
              (Finset.univ.filter (fun u : ↥(otherAcc G c₀ iS X : Set V) => g u = Y_wit)).card := by
            refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(otherAcc G c₀ iS X : Set V) => z.1) h)) ?_
            · have hux : u.1 ≠ x_wit := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
              have hfu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
              simp only [fA, hux, ↓reduceDIte] at hfu
              change u.1 ∈ otherAcc G c₀ iS X; by_contra huO; simp only [huO, ↓reduceDIte] at hfu; exact (Finset.mem_erase.mp hU_er).1 hfu.symm
            · intro u hu
              have hux : u.1 ≠ x_wit := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
              have hfu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
              simp only [fA, hux, ↓reduceDIte] at hfu
              have huO : u.1 ∈ otherAcc G c₀ iS X := by
                by_contra h; simp only [h, ↓reduceDIte] at hfu; exact (Finset.mem_erase.mp hY_wit).1 hfu.symm
              simp only [huO, ↓reduceDIte] at hfu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩
            · intro y hy
              have hySA : y.1 ∈ S_A := by
                dsimp only [S_A]; rw [hcomp_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr y.2)))
              have hyx : y.1 ≠ x_wit := fun h => hxw_not_O (h ▸ y.2)
              refine ⟨⟨y.1, hySA⟩, Finset.mem_erase.mpr ⟨fun h => hyx (congrArg Subtype.val h),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Subtype.ext rfl⟩
              have hyO : y.1 ∈ otherAcc G c₀ iS X := y.2; simp only [fA, hyx, hyO, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2
          rw [hbij]; omega
        · rw [← hg_oth U hU_er hUY]
          refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(otherAcc G c₀ iS X : Set V) => z.1) h)) ?_
          · have hfu := (Finset.mem_filter.mp hu).2; simp only [fA] at hfu
            by_cases hux : u.1 = x_wit
            · simp only [hux, ↓reduceDIte] at hfu; exact False.elim (hUY hfu.symm)
            · simp only [hux, ↓reduceDIte] at hfu
              change u.1 ∈ otherAcc G c₀ iS X; by_contra huO; simp only [huO, ↓reduceDIte] at hfu; exact (Finset.mem_erase.mp hU_er).1 hfu.symm
          · intro u hu
            have hfu := (Finset.mem_filter.mp hu).2; simp only [fA] at hfu
            have hux : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceDIte] at hfu; exact hUY hfu.symm
            simp only [hux, ↓reduceDIte] at hfu
            have huO : u.1 ∈ otherAcc G c₀ iS X := by
              by_contra h; simp only [h, ↓reduceDIte] at hfu; exact (Finset.mem_erase.mp hU_er).1 hfu.symm
            simp only [huO, ↓reduceDIte] at hfu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩
          · intro y hy
            have hySA : y.1 ∈ S_A := by
              dsimp only [S_A]; rw [hcomp_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr y.2)))
            have hyx : y.1 ≠ x_wit := fun h => hxw_not_O (h ▸ y.2)
            refine ⟨⟨y.1, hySA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
            have hyO : y.1 ∈ otherAcc G c₀ iS X := y.2; simp only [fA, hyx, hyO, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2

/-- Helper for `solo_adj_finish_z`: when the free color `k_free` is inaccessible, build near-coloring
`(c', iS, k_free)` and apply `hcontra_near`. -/
private lemma solo_adj_finish_z_inacc (st : TermState G c₀ iS X)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (htarg : IsTargetClass G c₀ iS X)
    {v x w z : V} (hv_del : st.IsDeletable v) (hsolo : st.IsSolo v x)
    (hw_solo : st.IsSolo w x) (hwv : w ≠ v) (hzw : z ≠ w)
    (hzx : z ≠ x) (hz_not_X' : z ∉ insert v (st.Xset.erase x)) (hz_not_O : z ∉ otherAcc G c₀ iS X)
    (fB' : ↥((insert x ((st.D.erase v).erase z) : Finset V) : Set V) → Fin (inaccCount G c₀ iS))
    (hfB'_prop : IsProper (G.induce ((insert x ((st.D.erase v).erase z) : Finset V) : Set V)) fB')
    (hfB'_card : ∀ k : Fin (inaccCount G c₀ iS), (colorClass fB' k).card = s)
    (k_free : Fin r) (hkX : k_free ≠ X) (hk_acc : k_free ∉ (accClasses G c₀ iS).erase X)
    (hk_free : ∀ u, G.Adj z u →
      (if _huX : u ∈ insert v (st.Xset.erase x) then X
       else if _huO : u ∈ otherAcc G c₀ iS X then c₀ u
       else if huS : u ∈ insert x ((st.D.erase v).erase z) then
         ((Fintype.equivFinOfCardEq (Fintype.card_coe (inaccClasses G c₀ iS))).symm (fB' ⟨u, huS⟩)).1
       else X) ≠ k_free)
    (hcontra_near : ∀ (c' : V → Fin r) (iL' : Fin r),
      IsNearColoring G r s c' iS iL' →
      colorClass c' X = insert v (st.Xset.erase x) →
      (∀ Y ∈ (accClasses G c₀ iS).erase X, colorClass c' Y = colorClass c₀ Y) →
      c' w ∈ inaccClasses G c₀ iS → False) : False := by
  have hXacc := htarg.mem_acc
  let b := inaccCount G c₀ iS
  let X' : Finset V := insert v (st.Xset.erase x)
  let S_rem : Finset V := insert x ((st.D.erase v).erase z)
  let eB : Fin b ≃ inaccClasses G c₀ iS := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let c_part : V → Fin r := fun u =>
    if _huX : u ∈ X' then X
    else if _huO : u ∈ otherAcc G c₀ iS X then c₀ u
    else if huS : u ∈ S_rem then (eB (fB' ⟨u, huS⟩)).1
    else X
  have hv_notX : v ∉ st.Xset := (st.mem_D_iff.mp hv_del.1).1
  have hX'_indep : G.IsIndepSet (X' : Set V) := by
    intro a ha b' hb' hne hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb' with rfl | hb''
    · exact hne rfl
    · exact hsolo.misses_erase b' hb'' hab
    · exact hsolo.misses_erase a ha' hab.symm
    · exact st.hX_indep (Finset.mem_erase.mp ha').2 (Finset.mem_erase.mp hb'').2 hne hab
  have hX'_card : X'.card = (colorClass c₀ X).card := by
    rw [Finset.card_insert_of_notMem (fun h => hv_notX (Finset.mem_erase.mp h).2),
      Finset.card_erase_add_one hsolo.2.1, st.hX_card]
  have hw_in_Dv : w ∈ st.D.erase v := Finset.mem_erase.mpr ⟨hwv, hw_solo.1⟩
  have hx_not_O : x ∉ otherAcc G c₀ iS X := Finset.disjoint_left.mp st.disj_Xset_otherAcc hsolo.2.1
  have hdisj_X'_O : Disjoint X' (otherAcc G c₀ iS X) := by
    rw [Finset.disjoint_left]; intro u huX' huO
    rcases Finset.mem_insert.mp huX' with rfl | hu'
    · exact (Finset.mem_sdiff.mp hv_del.1).2 (Finset.mem_union.mpr (Or.inr huO))
    · exact Finset.disjoint_left.mp st.disj_Xset_otherAcc (Finset.mem_erase.mp hu').2 huO
  have hc_part_cover : ∀ u : V, u ≠ z → u ∈ X' ∨ u ∈ otherAcc G c₀ iS X ∨ u ∈ S_rem := by
    intro u huz
    by_cases h1 : u ∈ X'
    · exact Or.inl h1
    · by_cases h2 : u ∈ otherAcc G c₀ iS X
      · exact Or.inr (Or.inl h2)
      · right; right
        by_cases hux : u = x
        · exact hux ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨huz, Finset.mem_erase.mpr
            ⟨fun h => h1 (h ▸ Finset.mem_insert_self _ _), ?_⟩⟩))
          simp only [D, Acur, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
          exact ⟨fun huX => h1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hux, huX⟩))), h2⟩
  -- where `w ≠ z` STILL sits in `inaccClasses` and misses `X'`, contradicting `hmax`!
  have hk_inacc : k_free ∈ inaccClasses G c₀ iS := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hacc => hk_acc (Finset.mem_erase.mpr ⟨hkX, hacc⟩)⟩
  let c' : V → Fin r := fun u => if u = z then k_free else c_part u
  have hc'_X : colorClass c' X = X' := by
    ext u; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c']
    by_cases huz : u = z
    · subst u; simp only [↓reduceIte, X']
      exact ⟨fun h => False.elim (hkX h), fun h => False.elim (hz_not_X' h)⟩
    · simp only [huz, ↓reduceIte, c_part]
      by_cases huX : u ∈ X'
      · simp [huX]
      · simp only [huX, ↓reduceDIte, iff_false]
        by_cases huO : u ∈ otherAcc G c₀ iS X
        · simp only [huO, ↓reduceDIte]; exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp huO)).1
        · simp only [huO, ↓reduceDIte]
          have huS : u ∈ S_rem := (hc_part_cover u huz).resolve_left huX |>.resolve_left huO
          simp only [huS, ↓reduceDIte]
          exact fun h => (Finset.mem_sdiff.mp (eB _).2).2 (h ▸ hXacc)
  have hc'_oth : ∀ Y ∈ (accClasses G c₀ iS).erase X, colorClass c' Y = colorClass c₀ Y := by
    intro Y hY; ext u; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c']
    have hYX := (Finset.mem_erase.mp hY).1; have hYacc := (Finset.mem_erase.mp hY).2
    by_cases huz : u = z
    · subst huz; simp only [↓reduceIte]
      exact ⟨fun h => False.elim ((Finset.mem_sdiff.mp hk_inacc).2 (h ▸ hYacc)),
        fun huY => False.elim (hz_not_O (mem_otherAcc_iff.mpr (huY.symm ▸ hY)))⟩
    · simp only [huz, ↓reduceIte, c_part]
      by_cases huX : u ∈ X'
      · simp only [huX, ↓reduceDIte, hYX.symm, false_iff]
        intro hcu
        exact Finset.disjoint_left.mp hdisj_X'_O huX (mem_otherAcc_iff.mpr (hcu.symm ▸ hY))
      · simp only [huX, ↓reduceDIte]
        by_cases huO : u ∈ otherAcc G c₀ iS X
        · simp only [huO, ↓reduceDIte]
        · simp only [huO, ↓reduceDIte]
          have huS : u ∈ S_rem := (hc_part_cover u huz).resolve_left huX |>.resolve_left huO
          simp only [huS, ↓reduceDIte]
          exact ⟨fun h => False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (h ▸ hYacc)),
            fun hcu => False.elim (huO (mem_otherAcc_iff.mpr (hcu ▸ hY)))⟩
  have hc'_prop : IsProper G c' := by
    intro a b' hab heq
    by_cases haz : a = z
    · subst a
      have hbz : b' ≠ z := hab.ne.symm
      simp only [c', ↓reduceIte, hbz] at heq
      exact hk_free b' hab heq.symm
    · by_cases hbz : b' = z
      · subst b'
        simp only [c', ↓reduceIte, haz] at heq
        exact hk_free a hab.symm heq
      · simp only [c', haz, hbz, ↓reduceIte] at heq
        -- Both `a, b' ≠ z`, so `c_part a = c_part b'`!
        by_cases haX : a ∈ X'
        · have hca : c' a = X := by simp [c', haz, c_part, haX]
          have hbX : b' ∈ X' := by rw [← hc'_X]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c', hbz, ← heq, ← hca, haz]⟩
          exact hX'_indep haX hbX hab.ne hab
        · by_cases haO : a ∈ otherAcc G c₀ iS X
          · have hca : c' a = c₀ a := by simp [c', haz, c_part, haX, haO]
            have hY := mem_otherAcc_iff.mp haO
            have hbY : b' ∈ colorClass c₀ (c₀ a) := by
              rw [← hc'_oth (c₀ a) hY]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c', hbz, ← heq, ← hca, haz]⟩
            exact hnear.2.1 a b' hab (Finset.mem_filter.mp hbY).2.symm
          · have haS : a ∈ S_rem := (hc_part_cover a haz).resolve_left haX |>.resolve_left haO
            have hca : c_part a = (eB (fB' ⟨a, haS⟩)).1 := by simp [c_part, haX, haO, haS]
            have hbS : b' ∈ S_rem := by
              rcases hc_part_cover b' hbz with hbX | hbO | hbS
              · have hcb : c_part b' = X := by simp [c_part, hbX]
                rw [hca, hcb] at heq; exact False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (heq.symm ▸ hXacc))
              · have hbNotX : b' ∉ X' := Finset.disjoint_right.mp hdisj_X'_O hbO
                have hcb : c_part b' = c₀ b' := by simp [c_part, hbNotX, hbO]
                rw [hca, hcb] at heq
                exact False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (heq.symm ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp hbO)).2))
              · exact hbS
            have hbNotX : b' ∉ X' := fun hbX => by
              rcases Finset.mem_insert.mp hbS with rfl | hb'
              · rcases Finset.mem_insert.mp hbX with h1 | h2
                · exact hv_notX (h1 ▸ hsolo.2.1)
                · exact (Finset.mem_erase.mp h2).1 rfl
              · have hbDv := (Finset.mem_erase.mp hb').2
                rcases Finset.mem_insert.mp hbX with h1 | h2
                · exact (Finset.mem_erase.mp hbDv).1 h1
                · exact (st.mem_D_iff.mp (Finset.mem_erase.mp hbDv).2).1 (Finset.mem_erase.mp h2).2
            have hbNotO : b' ∉ otherAcc G c₀ iS X := fun hbO => by
              rcases Finset.mem_insert.mp hbS with rfl | hb'
              · exact hx_not_O hbO
              · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb').2).2).2 (Finset.mem_union.mpr (Or.inr hbO))
            have hcb : c_part b' = (eB (fB' ⟨b', hbS⟩)).1 := by simp [c_part, hbNotX, hbNotO, hbS]
            rw [hca, hcb] at heq
            exact hfB'_prop ⟨a, haS⟩ ⟨b', hbS⟩ hab (eB.injective (Subtype.ext heq))
  have hc'_inacc_card : ∀ j : Fin b, (colorClass c' (eB j).1).card =
      if (eB j).1 = k_free then s + 1 else s := by
    intro j
    have hz_not_S : z ∉ S_rem := by
      intro h; rcases Finset.mem_insert.mp h with h1 | h2
      · exact hzx h1
      · exact (Finset.mem_erase.mp h2).1 rfl
    have hdisj_S_X' : ∀ u ∈ S_rem, u ∉ X' := fun u huS huX => by
      rcases Finset.mem_insert.mp huS with rfl | hu'
      · rcases Finset.mem_insert.mp huX with h1 | h2
        · exact hv_notX (h1 ▸ hsolo.2.1)
        · exact (Finset.mem_erase.mp h2).1 rfl
      · have huDv := (Finset.mem_erase.mp hu').2
        rcases Finset.mem_insert.mp huX with h1 | h2
        · exact (Finset.mem_erase.mp huDv).1 h1
        · exact (st.mem_D_iff.mp (Finset.mem_erase.mp huDv).2).1 (Finset.mem_erase.mp h2).2
    have hdisj_S_O : ∀ u ∈ S_rem, u ∉ otherAcc G c₀ iS X := fun u huS huO => by
      rcases Finset.mem_insert.mp huS with rfl | hu'
      · exact hx_not_O huO
      · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu').2).2).2 (Finset.mem_union.mpr (Or.inr huO))
    have hbase_eq : ((colorClass c' (eB j).1).erase z).card = s := by
      rw [← hfB'_card j]
      refine Finset.card_bij (fun u hu => ⟨u, ?_⟩) ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      · have huz : u ≠ z := (Finset.mem_erase.mp hu).1
        have hcu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
        simp only [c', huz, ↓reduceIte] at hcu
        rcases hc_part_cover u huz with h1 | h2 | h3
        · simp only [c_part, h1, ↓reduceDIte] at hcu
          exact False.elim ((Finset.mem_sdiff.mp (eB j).2).2 (hcu ▸ hXacc))
        · have h1 : u ∉ X' := Finset.disjoint_right.mp hdisj_X'_O h2
          simp only [c_part, h1, h2, ↓reduceDIte] at hcu
          exact False.elim ((Finset.mem_sdiff.mp (eB j).2).2 (hcu ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp h2)).2))
        · exact h3
      · intro u hu
        have huz : u ≠ z := (Finset.mem_erase.mp hu).1
        have hcu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
        simp only [c', huz, ↓reduceIte] at hcu
        have huS : u ∈ S_rem := by
          rcases hc_part_cover u huz with h1 | h2 | h3
          · simp only [c_part, h1, ↓reduceDIte] at hcu
            exact False.elim ((Finset.mem_sdiff.mp (eB j).2).2 (hcu ▸ hXacc))
          · have h1 : u ∉ X' := Finset.disjoint_right.mp hdisj_X'_O h2
            simp only [c_part, h1, h2, ↓reduceDIte] at hcu
            exact False.elim ((Finset.mem_sdiff.mp (eB j).2).2 (hcu ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp h2)).2))
          · exact h3
        simp only [c_part, hdisj_S_X' u huS, hdisj_S_O u huS, huS, ↓reduceDIte] at hcu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eB.injective (Subtype.ext hcu)⟩
      · intro u hu
        have huz : u.1 ≠ z := fun h => hz_not_S (h ▸ u.2)
        have huS : u.1 ∈ S_rem := Finset.mem_coe.mp u.2
        refine ⟨u.1, Finset.mem_erase.mpr ⟨huz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Subtype.ext rfl⟩
        simp only [c', huz, ↓reduceIte, c_part, hdisj_S_X' u.1 huS, hdisj_S_O u.1 huS, huS, ↓reduceDIte,
          (Finset.mem_filter.mp hu).2]
    by_cases hjk : (eB j).1 = k_free
    · simp only [hjk, ↓reduceIte]
      have hz_mem' : z ∈ colorClass c' k_free := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c']⟩
      rw [← Finset.card_erase_add_one hz_mem', ← hjk, hbase_eq]
    · simp only [hjk, ↓reduceIte]
      have hz_not' : z ∉ colorClass c' (eB j).1 := by simp [colorClass, c', Ne.symm hjk]
      rw [← Finset.erase_eq_of_notMem hz_not', hbase_eq]
  have hc'_near : IsNearColoring G r s c' iS k_free := by
    refine ⟨fun h => (Finset.mem_sdiff.mp hk_inacc).2 (h ▸ mem_accClasses_self G c₀ iS), hc'_prop, ?_, ?_, ?_⟩
    · by_cases hXS : X = iS
      · subst hXS; rw [hc'_X, hX'_card]; exact hnear.2.2.1
      · rw [hc'_oth iS (Finset.mem_erase.mpr ⟨Ne.symm hXS, mem_accClasses_self G c₀ iS⟩)]; exact hnear.2.2.1
    · let jk := eB.symm ⟨k_free, hk_inacc⟩
      have hjk : (eB jk).1 = k_free := by simp [jk]
      rw [← hjk, hc'_inacc_card jk, ite_eq_left_iff.mpr (fun h => False.elim (h hjk))]
    · intro k hkS hkk
      by_cases hkacc : k ∈ accClasses G c₀ iS
      · by_cases hkX' : k = X
        · subst hkX'; rw [hc'_X, hX'_card]
          exact hnear.2.2.2.2 k hkS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hkacc))
        · rw [hc'_oth k (Finset.mem_erase.mpr ⟨hkX', hkacc⟩)]
          exact hnear.2.2.2.2 k hkS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hkacc))
      · have hkin : k ∈ inaccClasses G c₀ iS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkacc⟩
        let j := eB.symm ⟨k, hkin⟩
        have hkj : (eB j).1 = k := by simp [j]
        rw [← hkj, hc'_inacc_card j, ite_eq_right_iff.mpr (fun h => False.elim (hkk (hkj.symm.trans h)))]
  have hcw_inacc : c' w ∈ inaccClasses G c₀ iS := by
    have hwz : w ≠ z := Ne.symm hzw
    have hwS : w ∈ S_rem := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hwz, hw_in_Dv⟩))
    have hw_notX' : w ∉ X' := fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hwv h1
      · exact (st.mem_D_iff.mp hw_solo.1).1 (Finset.mem_erase.mp h2).2
    have hw_notO : w ∉ otherAcc G c₀ iS X := fun hO =>
      (Finset.mem_sdiff.mp hw_solo.1).2 (Finset.mem_union.mpr (Or.inr hO))
    simp only [c', hwz, ↓reduceIte, c_part, hw_notX', hw_notO, hwS, ↓reduceDIte]
    exact (eB _).2
  exact hcontra_near c' k_free hc'_near hc'_X hc'_oth hcw_inacc


/-- Helper for `solo_adj_of_deg_le`: when `z ≠ w` and `G.degree z < r`, recolor `G` by putting `x`
in `z`'s slot inside `st.D.erase v` and picking a free color `k_free` for `z`. -/
private lemma solo_adj_finish_z (st : TermState G c₀ iS X)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (htarg : IsTargetClass G c₀ iS X)
    {v x w z : V} (hv_del : st.IsDeletable v) (hsolo : st.IsSolo v x)
    (hx_imm : ¬ st.IsLocMovable x)
    (hw_solo : st.IsSolo w x) (hwv : w ≠ v) (hzw : z ≠ w)
    (fD : ↥(st.D.erase v : Set V) → Fin (inaccCount G c₀ iS))
    (hfD_prop : IsProper (G.induce (st.D.erase v : Set V)) fD)
    (hfD_all_s : ∀ j : Fin (inaccCount G c₀ iS), (colorClass fD j).card = s)
    (jz : Fin (inaccCount G c₀ iS))
    (hz_in : z ∈ (st.D.erase v).filter (fun u => ∃ h : u ∈ st.D.erase v, fD ⟨u, h⟩ = jz))
    (hNz : N_in G ((st.D.erase v).filter (fun u => ∃ h : u ∈ st.D.erase v, fD ⟨u, h⟩ = jz)) x = {z})
    (hdz_lt : G.degree z < r)
    (hcontra_near : ∀ (c' : V → Fin r) (iL' : Fin r),
      IsNearColoring G r s c' iS iL' →
      colorClass c' X = insert v (st.Xset.erase x) →
      (∀ Y ∈ (accClasses G c₀ iS).erase X, colorClass c' Y = colorClass c₀ Y) →
      c' w ∈ inaccClasses G c₀ iS → False) : False := by
  have hXacc := htarg.mem_acc
  let b := inaccCount G c₀ iS
  let X' : Finset V := insert v (st.Xset.erase x)
  have hv_notX : v ∉ st.Xset := (st.mem_D_iff.mp hv_del.1).1
  have hX'_indep : G.IsIndepSet (X' : Set V) := by
    intro a ha b' hb' hne hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb' with rfl | hb''
    · exact hne rfl
    · exact hsolo.misses_erase b' hb'' hab
    · exact hsolo.misses_erase a ha' hab.symm
    · exact st.hX_indep (Finset.mem_erase.mp ha').2 (Finset.mem_erase.mp hb'').2 hne hab
  have hX'_card : X'.card = (colorClass c₀ X).card := by
    rw [Finset.card_insert_of_notMem (fun h => hv_notX (Finset.mem_erase.mp h).2),
      Finset.card_erase_add_one hsolo.2.1, st.hX_card]
  have hw_in_Dv : w ∈ st.D.erase v := Finset.mem_erase.mpr ⟨hwv, hw_solo.1⟩
  let eB : Fin b ≃ inaccClasses G c₀ iS := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let Ccls : Fin b → Finset V := fun j => (st.D.erase v).filter (fun u => ∃ h : u ∈ st.D.erase v, fD ⟨u, h⟩ = j)
  have hCcls_card : ∀ j : Fin b, (Ccls j).card = s := by
    intro j; rw [← hfD_all_s j]
    refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩)
      (fun u hu => by rcases (Finset.mem_filter.mp hu).2 with ⟨_, h⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u hu => ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, (Finset.mem_filter.mp hu).2⟩, Subtype.ext rfl⟩)
  -- Define `S_rem = insert x ((st.D.erase v).erase z)` (balanced into `b` equal classes of size `s`)
  -- and partial coloring `c_part : V → Fin r` agreeing on `V \ {z}`!
  have hzDv : z ∈ st.D.erase v := (Finset.mem_filter.mp hz_in).1
  have hx_not_Dv : x ∉ st.D.erase v := fun h => (st.mem_D_iff.mp (Finset.mem_erase.mp h).2).1 hsolo.2.1
  have hzx : z ≠ x := fun h => hx_not_Dv (h ▸ hzDv)
  have hz_not_X' : z ∉ X' := fun hzX' => by
    rcases Finset.mem_insert.mp hzX' with h1 | h2
    · exact (Finset.mem_erase.mp hzDv).1 h1
    · exact (st.mem_D_iff.mp (Finset.mem_erase.mp hzDv).2).1 (Finset.mem_erase.mp h2).2
  have hz_not_O : z ∉ otherAcc G c₀ iS X := fun hO =>
    (Finset.mem_sdiff.mp (Finset.mem_erase.mp hzDv).2).2 (Finset.mem_union.mpr (Or.inr hO))
  have hx_not_O : x ∉ otherAcc G c₀ iS X := Finset.disjoint_left.mp st.disj_Xset_otherAcc hsolo.2.1
  have hdisj_X'_O : Disjoint X' (otherAcc G c₀ iS X) := by
    rw [Finset.disjoint_left]; intro u huX' huO
    rcases Finset.mem_insert.mp huX' with rfl | hu'
    · exact (Finset.mem_sdiff.mp hv_del.1).2 (Finset.mem_union.mpr (Or.inr huO))
    · exact Finset.disjoint_left.mp st.disj_Xset_otherAcc (Finset.mem_erase.mp hu').2 huO
  let S_rem : Finset V := insert x ((st.D.erase v).erase z)
  have hcard_Srem : S_rem.card = b * s := by
    rw [Finset.card_insert_of_notMem (fun h => hx_not_Dv (Finset.mem_erase.mp h).2),
      Finset.card_erase_add_one hzDv]
    have h1 := Finset.card_erase_add_one hv_del.1
    have h2 := st.card_D hnear hfail hXacc; dsimp only [b]; omega
  let fB' : ↥(S_rem : Set V) → Fin b := fun u =>
    if hu : u.1 = x then jz
    else fD ⟨u.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp u.2).resolve_left hu)).2⟩
  have hfB'_prop : IsProper (G.induce (S_rem : Set V)) fB' := by
    intro a b' hab heq
    by_cases hax : a.1 = x <;> by_cases hbx : b'.1 = x
    · exact hab.ne (Subtype.ext (hax.trans hbx.symm))
    · simp only [fB', hax, hbx, ↓reduceDIte] at heq
      have hb_er := (Finset.mem_insert.mp b'.2).resolve_left hbx
      have hb_in : b'.1 ∈ Ccls jz := Finset.mem_filter.mpr
        ⟨(Finset.mem_erase.mp hb_er).2, (Finset.mem_erase.mp hb_er).2, heq.symm⟩
      have hb_N : b'.1 ∈ N_in G (Ccls jz) x := mem_N_in.mpr ⟨hax ▸ hab, hb_in⟩
      rw [hNz, Finset.mem_singleton] at hb_N
      exact (Finset.mem_erase.mp hb_er).1 hb_N
    · simp only [fB', hax, hbx, ↓reduceDIte] at heq
      have ha_er := (Finset.mem_insert.mp a.2).resolve_left hax
      have ha_in : a.1 ∈ Ccls jz := Finset.mem_filter.mpr
        ⟨(Finset.mem_erase.mp ha_er).2, (Finset.mem_erase.mp ha_er).2, heq⟩
      have ha_N : a.1 ∈ N_in G (Ccls jz) x := mem_N_in.mpr ⟨hbx ▸ hab.symm, ha_in⟩
      rw [hNz, Finset.mem_singleton] at ha_N
      exact (Finset.mem_erase.mp ha_er).1 ha_N
    · simp only [fB', hax, hbx, ↓reduceDIte] at heq
      exact hfD_prop ⟨a.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp a.2).resolve_left hax)).2⟩ ⟨b'.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp b'.2).resolve_left hbx)).2⟩ hab heq
  have hfB'_card : ∀ k : Fin b, (colorClass fB' k).card = s := by
    intro k
    have hbij : (colorClass fB' k).card = (if k = jz then insert x ((Ccls jz).erase z) else Ccls k).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro u hu
        have hfu := (Finset.mem_filter.mp hu).2
        by_cases hux : u.1 = x
        · simp only [fB', hux, ↓reduceDIte] at hfu; subst hfu; simp [hux]
        · simp only [fB', hux, ↓reduceDIte] at hfu
          have hu_er := (Finset.mem_insert.mp u.2).resolve_left hux
          split_ifs with hkj
          · subst hkj; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hu_er).1, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hu_er).2, _, hfu⟩⟩))
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hu_er).2, _, hfu⟩
      · intro y hy
        by_cases hkj : k = jz
        · subst hkj; simp only [↓reduceIte] at hy
          rcases Finset.mem_insert.mp hy with hyx' | hy'
          · exact ⟨⟨x, Finset.mem_insert_self _ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fB']⟩, hyx'.symm⟩
          · rcases Finset.mem_erase.mp hy' with ⟨hyz, hyC⟩
            rcases (Finset.mem_filter.mp hyC).2 with ⟨hyDv, hfy⟩
            have hyx : y ≠ x := fun h => hx_not_Dv (h ▸ hyDv)
            exact ⟨⟨y, Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hyz, hyDv⟩))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fB', hyx, hfy]⟩, rfl⟩
        · simp only [hkj, ↓reduceIte] at hy
          rcases (Finset.mem_filter.mp hy).2 with ⟨hyDv, hfy⟩
          have hyx : y ≠ x := fun h => hx_not_Dv (h ▸ hyDv)
          have hyz : y ≠ z := fun h => by
            subst h; rcases (Finset.mem_filter.mp hz_in).2 with ⟨_, hfz⟩
            exact hkj (hfy.symm.trans hfz)
          exact ⟨⟨y, Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hyz, hyDv⟩))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fB', hyx, hfy]⟩, rfl⟩
    rw [hbij]
    split_ifs with hkj
    · subst k
      rw [Finset.card_insert_of_notMem (fun h => hx_not_Dv (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1),
        Finset.card_erase_add_one hz_in, hCcls_card jz]
    · exact hCcls_card k
  have hbal_Srem : EquitablyColorableFin (G.induce (S_rem : Set V)) b :=
    ⟨fB', hfB'_prop, fun i j => by change (colorClass fB' i).card ≤ (colorClass fB' j).card + 1; rw [hfB'_card i, hfB'_card j]; omega⟩
  -- Define `c_part : V → Fin r` on all `u ≠ z` (dummy `X` at `z`, never queried on neighbors of `z`)!
  let c_part : V → Fin r := fun u =>
    if _huX : u ∈ X' then X
    else if _huO : u ∈ otherAcc G c₀ iS X then c₀ u
    else if huS : u ∈ S_rem then (eB (fB' ⟨u, huS⟩)).1
    else X
  have hc_part_cover : ∀ u : V, u ≠ z → u ∈ X' ∨ u ∈ otherAcc G c₀ iS X ∨ u ∈ S_rem := by
    intro u huz
    by_cases h1 : u ∈ X'
    · exact Or.inl h1
    · by_cases h2 : u ∈ otherAcc G c₀ iS X
      · exact Or.inr (Or.inl h2)
      · right; right
        by_cases hux : u = x
        · exact hux ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨huz, Finset.mem_erase.mpr
            ⟨fun h => h1 (h ▸ Finset.mem_insert_self _ _), ?_⟩⟩))
          simp only [D, Acur, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
          exact ⟨fun huX => h1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hux, huX⟩))), h2⟩
  -- Since `G.degree z < r`, there exists a color `k_free : Fin r` unused among `G.neighborFinset z`!
  have hex_free : ∃ k_free : Fin r, ∀ u, G.Adj z u → c_part u ≠ k_free := by
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Fin r)) ⊆ (G.neighborFinset z).image c_part := by
      intro k _
      rcases hno k with ⟨u, hzu, hcu⟩
      exact Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset _ _).mpr hzu, hcu⟩
    have hc := Finset.card_le_card hsub
    have himg := Finset.card_image_le (s := G.neighborFinset z) (f := c_part)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    rw [SimpleGraph.card_neighborFinset_eq_degree] at himg
    omega
  rcases hex_free with ⟨k_free, hk_free⟩
  -- Split on `k_free = X`, `k_free ∈ acc₀.erase X`, or `k_free ∈ inaccClasses`!
  by_cases hkX : k_free = X
  · subst k_free
    have hz_missX' : Misses G X' z := fun u hu hzu => hk_free u hzu (by simp [c_part, hu])
    exact solo_adj_put_in_X' st hnear hfail htarg hv_del hsolo hx_imm fD hfD_prop hfD_all_s z jz hz_in hNz hz_missX'
  · by_cases hk_acc : k_free ∈ (accClasses G c₀ iS).erase X
    · -- Accessible free color `k_free ≠ X`: shift `k_free → ... → iS` inside `otherAcc`, put `z` into `k_free`!
      have hz_miss_k : Misses G (colorClass c₀ k_free) z := by
        intro u hu hzu
        have huO : u ∈ otherAcc G c₀ iS X := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hu).2.symm ▸ hk_acc)
        have huNotX' : u ∉ X' := Finset.disjoint_right.mp hdisj_X'_O huO
        exact hk_free u hzu (by simp [c_part, huNotX', huO, (Finset.mem_filter.mp hu).2])
      obtain ⟨g, hg_prop, hg_mem, hg_Y, hg_oth, hg_subY⟩ := st.shift_otherAcc_to_short hnear hfail htarg hk_acc
      have hcomp_eq : Finset.univ \ S_rem = insert z (X' ∪ otherAcc G c₀ iS X) := by
        ext u
        simp only [S_rem, X', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, Finset.mem_union, D, Acur]
        by_cases huz : u = z
        · subst huz; simp [hzx]
        · by_cases hux : u = x
          · subst hux
            have hxv : u ≠ v := fun h => hv_notX (h ▸ hsolo.2.1)
            simp [huz, hxv, hx_not_O]
          · by_cases huv' : u = v
            · subst huv'; simp [huz, hux]
            · tauto
      let S_A := Finset.univ \ S_rem
      let fA : ↥(S_A : Set V) → Fin r := fun u =>
        if hu : u.1 = z then k_free
        else if huO : u.1 ∈ otherAcc G c₀ iS X then g ⟨u.1, huO⟩
        else X
      apply hfail
      refine equal_coloring_of_split hcard_Srem hbal_Srem fA ?_ ?_ ?_
      · intro a b' hab heq
        have hmem_X' : ∀ u : ↥(S_A : Set V), u.1 ≠ z → u.1 ∉ otherAcc G c₀ iS X → u.1 ∈ X' := by
          intro u huz huO; have hu : u.1 ∈ Finset.univ \ S_rem := u.2; rw [hcomp_eq] at hu
          exact (Finset.mem_union.mp ((Finset.mem_insert.mp hu).resolve_left huz)).resolve_right huO
        by_cases haz : a.1 = z <;> by_cases hbz : b'.1 = z
        · exact hab.ne (Subtype.ext (haz.trans hbz.symm))
        · simp only [fA, haz, hbz, ↓reduceDIte] at heq
          by_cases hbO : b'.1 ∈ otherAcc G c₀ iS X
          · simp only [hbO, ↓reduceDIte] at heq
            have hG : G.Adj a.1 b'.1 := hab; rw [haz] at hG; exact hz_miss_k b'.1 (hg_subY ⟨b'.1, hbO⟩ heq.symm) hG
          · simp only [hbO, ↓reduceDIte] at heq; exact hkX heq
        · simp only [fA, haz, hbz, ↓reduceDIte] at heq
          by_cases haO : a.1 ∈ otherAcc G c₀ iS X
          · simp only [haO, ↓reduceDIte] at heq
            have hG : G.Adj b'.1 a.1 := hab.symm; rw [hbz] at hG; exact hz_miss_k a.1 (hg_subY ⟨a.1, haO⟩ heq) hG
          · simp only [haO, ↓reduceDIte] at heq; exact hkX heq.symm
        · simp only [fA, haz, hbz, ↓reduceDIte] at heq
          by_cases haO : a.1 ∈ otherAcc G c₀ iS X <;> by_cases hbO : b'.1 ∈ otherAcc G c₀ iS X
          · simp only [haO, hbO, ↓reduceDIte] at heq; exact hg_prop ⟨a.1, haO⟩ ⟨b'.1, hbO⟩ hab heq
          · simp only [haO, hbO, ↓reduceDIte] at heq; exact (Finset.mem_erase.mp (hg_mem _)).1 heq
          · simp only [haO, hbO, ↓reduceDIte] at heq; exact (Finset.mem_erase.mp (hg_mem _)).1 heq.symm
          · exact hX'_indep (hmem_X' a haz haO) (hmem_X' b' hbz hbO) (fun h => hab.ne (Subtype.ext h)) hab
      · intro u; simp only [fA]; split_ifs
        · exact (Finset.mem_erase.mp hk_acc).2
        · exact (Finset.mem_erase.mp (hg_mem _)).2
        · exact hXacc
      · intro U hU
        by_cases hUX : U = X
        · subst U
          have hXS : X ≠ iS := by
            intro h; rcases htarg with ⟨ha1, _⟩ | ⟨_, hterm⟩
            · have h1 := Finset.card_erase_add_one hXacc
              have h2 := Finset.card_pos.mpr ⟨k_free, hk_acc⟩; unfold accCount at ha1; omega
            · exact hterm.2.1 h
          have hbij : (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = X)).card = X'.card := by
            refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
            · intro u hu
              have hfu := (Finset.mem_filter.mp hu).2; simp only [fA] at hfu
              by_cases huz : u.1 = z
              · simp only [huz, ↓reduceDIte] at hfu; exact False.elim (hkX hfu)
              · simp only [huz, ↓reduceDIte] at hfu
                by_cases huO : u.1 ∈ otherAcc G c₀ iS X
                · simp only [huO, ↓reduceDIte] at hfu; exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hfu)
                · have hu2 : u.1 ∈ Finset.univ \ S_rem := u.2; rw [hcomp_eq] at hu2
                  exact (Finset.mem_union.mp ((Finset.mem_insert.mp hu2).resolve_left huz)).resolve_right huO
            · intro y hy
              have hySA : y ∈ S_A := by dsimp only [S_A]; rw [hcomp_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hy)))
              have hyz : y ≠ z := fun h => hz_not_X' (h ▸ hy)
              have hyO : y ∉ otherAcc G c₀ iS X := Finset.disjoint_left.mp hdisj_X'_O hy
              exact ⟨⟨y, hySA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, hyz, hyO]⟩, rfl⟩
          change (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = X)).card = s
          rw [hbij, hX'_card]
          exact hnear.2.2.2.2 X hXS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hXacc))
        · have hU_er : U ∈ (accClasses G c₀ iS).erase X := Finset.mem_erase.mpr ⟨hUX, hU⟩
          by_cases hUk : U = k_free
          · subst U
            have hzSA : z ∈ S_A := by dsimp only [S_A]; rw [hcomp_eq]; exact Finset.mem_insert_self _ _
            let zS : ↥(S_A : Set V) := ⟨z, hzSA⟩
            have hz_mem' : zS ∈ Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = k_free) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, zS]⟩
            change (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = k_free)).card = s
            rw [← Finset.card_erase_add_one hz_mem']
            have hbij : ((Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = k_free)).erase zS).card =
                (Finset.univ.filter (fun u : ↥(otherAcc G c₀ iS X : Set V) => g u = k_free)).card := by
              refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(otherAcc G c₀ iS X : Set V) => z.1) h)) ?_
              · have huz : u.1 ≠ z := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
                have hfu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
                simp only [fA, huz, ↓reduceDIte] at hfu
                change u.1 ∈ otherAcc G c₀ iS X
                by_contra huO; simp only [huO, ↓reduceDIte] at hfu; exact hkX hfu.symm
              · intro u hu
                have huz : u.1 ≠ z := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
                have hfu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
                simp only [fA, huz, ↓reduceDIte] at hfu
                have huO : u.1 ∈ otherAcc G c₀ iS X := by
                  by_contra h; simp only [h, ↓reduceDIte] at hfu; exact hkX hfu.symm
                simp only [huO, ↓reduceDIte] at hfu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩
              · intro y hy
                have hySA : y.1 ∈ S_A := by
                  dsimp only [S_A]; rw [hcomp_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr y.2)))
                have hyz : y.1 ≠ z := fun h => hz_not_O (h ▸ y.2)
                refine ⟨⟨y.1, hySA⟩, Finset.mem_erase.mpr ⟨fun h => hyz (congrArg Subtype.val h),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Subtype.ext rfl⟩
                have hyO : y.1 ∈ otherAcc G c₀ iS X := y.2; simp only [fA, hyz, hyO, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2
            rw [hbij]; omega
          · rw [← hg_oth U hU_er hUk]
            refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(otherAcc G c₀ iS X : Set V) => z.1) h)) ?_
            · have hfu := (Finset.mem_filter.mp hu).2; simp only [fA] at hfu
              by_cases huz : u.1 = z
              · simp only [huz, ↓reduceDIte] at hfu; exact False.elim (hUk hfu.symm)
              · simp only [huz, ↓reduceDIte] at hfu
                change u.1 ∈ otherAcc G c₀ iS X; by_contra huO; simp only [huO, ↓reduceDIte] at hfu; exact (Finset.mem_erase.mp hU_er).1 hfu.symm
            · intro u hu
              have hfu := (Finset.mem_filter.mp hu).2; simp only [fA] at hfu
              have huz : u.1 ≠ z := fun h => by simp only [h, ↓reduceDIte] at hfu; exact hUk hfu.symm
              simp only [huz, ↓reduceDIte] at hfu
              have huO : u.1 ∈ otherAcc G c₀ iS X := by
                by_contra h; simp only [h, ↓reduceDIte] at hfu; exact (Finset.mem_erase.mp hU_er).1 hfu.symm
              simp only [huO, ↓reduceDIte] at hfu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩
            · intro y hy
              have hySA : y.1 ∈ S_A := by
                dsimp only [S_A]; rw [hcomp_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr y.2)))
              have hyz : y.1 ≠ z := fun h => hz_not_O (h ▸ y.2)
              refine ⟨⟨y.1, hySA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
              have hyO : y.1 ∈ otherAcc G c₀ iS X := y.2; simp only [fA, hyz, hyO, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2
    · exact solo_adj_finish_z_inacc st hnear hfail htarg hv_del hsolo hw_solo hwv hzw hzx hz_not_X' hz_not_O fB' hfB'_prop hfB'_card k_free hkX hk_acc hk_free hcontra_near

/-- **Lemma 6.1 (`solo`, Part 2)**: If `v` is a deletable solo at `x` and `degIn st.D x ≤ 2b`,
then every other solo `w` at `x` is adjacent to `v`! -/
theorem solo_adj_of_deg_le (st : TermState G c₀ iS X)
    (hmax : HasMaxAccess G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (hore : HasOreDegreeLe G (2 * r)) (htarg : IsTargetClass G c₀ iS X)
    {v x : V} (hv_del : st.IsDeletable v) (hsolo : st.IsSolo v x)
    (hdeg : degIn G st.D x ≤ 2 * inaccCount G c₀ iS)
    {w : V} (hw_solo : st.IsSolo w x) (hwv : w ≠ v) :
    G.Adj w v := by
  have hnear := hmax.1
  have hXacc := htarg.mem_acc
  have hx_imm : ¬ st.IsLocMovable x := st.solo_immovable hnear hfail htarg hv_del hsolo
  by_contra hnotadj
  -- Balance `st.D.erase v` into `b` equal classes of size `s`!
  let b := inaccCount G c₀ iS
  rcases hv_del.2 with ⟨fD, hfD_prop, hfD_eq⟩
  have hcard_Dv : Fintype.card ↥(st.D.erase v : Set V) = b * s := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    have h1 := Finset.card_erase_add_one hv_del.1
    have h2 := st.card_D hnear hfail hXacc
    dsimp only [b]; omega
  have hfD_all_s : ∀ j : Fin b, (colorClass fD j).card = s := by
    have hsum : ∑ j : Fin b, (colorClass fD j).card = b * s := by
      rw [← hcard_Dv, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fD) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]; rfl
    intro j; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ∀ k : Fin b, (colorClass fD k).card ≤ s := fun k => by have : (colorClass fD k).card ≤ (colorClass fD j).card + 1 := hfD_eq k j; omega
      have hlt' := Finset.sum_lt_sum (fun k _ => hle k) ⟨j, Finset.mem_univ j, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt'; omega
    · have hge : ∀ k : Fin b, s ≤ (colorClass fD k).card := fun k => by have : (colorClass fD j).card ≤ (colorClass fD k).card + 1 := hfD_eq j k; omega
      have hgt' := Finset.sum_lt_sum (fun k _ => hge k) ⟨j, Finset.mem_univ j, hgt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hgt'; omega
  -- Swap `v` into `Xset` (replacing `x`): `X' = insert v (st.Xset.erase x)`.
  let X' : Finset V := insert v (st.Xset.erase x)
  have hv_notX : v ∉ st.Xset := (st.mem_D_iff.mp hv_del.1).1
  have hX'_indep : G.IsIndepSet (X' : Set V) := by
    intro a ha b' hb' hne hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb' with rfl | hb''
    · exact hne rfl
    · exact hsolo.misses_erase b' hb'' hab
    · exact hsolo.misses_erase a ha' hab.symm
    · exact st.hX_indep (Finset.mem_erase.mp ha').2 (Finset.mem_erase.mp hb'').2 hne hab
  have hX'_card : X'.card = (colorClass c₀ X).card := by
    rw [Finset.card_insert_of_notMem (fun h => hv_notX (Finset.mem_erase.mp h).2),
      Finset.card_erase_add_one hsolo.2.1, st.hX_card]
  have hw_miss_X' : Misses G X' w := by
    intro u hu huw
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hnotadj huw
    · exact hw_solo.misses_erase u hu' huw
  have hw_in_Dv : w ∈ st.D.erase v := Finset.mem_erase.mpr ⟨hwv, hw_solo.1⟩
  let eB : Fin b ≃ inaccClasses G c₀ iS := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  -- Helper: given ANY valid coloring `c'` of `G` that agrees with `c₀` on `otherAcc`, has `colorClass c' X = X'`,
  -- is a near-coloring `(c', iS, iL')` with `iL' ∈ inaccClasses`, AND has `w` in some `inaccClasses`,
  -- we contradict `hmax` (`accCount c' ≥ a + 1`)!
  have hcontra_near : ∀ (c' : V → Fin r) (iL' : Fin r),
      IsNearColoring G r s c' iS iL' →
      colorClass c' X = X' →
      (∀ Y ∈ (accClasses G c₀ iS).erase X, colorClass c' Y = colorClass c₀ Y) →
      c' w ∈ inaccClasses G c₀ iS → False := by
    intro c' iL' hc'_near hc'_X hc'_oth hcw_inacc
    -- All `acc₀` stay accessible in `c'`!
    have hacc_sub : accClasses G c₀ iS ⊆ accClasses G c' iS := by
      intro U hU; rw [mem_accClasses_iff]
      have hreach_other : ∀ W ∈ (accClasses G c₀ iS).erase X, Reaches G c' W iS := by
        intro W hW
        obtain ⟨p, _, hmem, hhead, hlast, hchain⟩ := exists_simple_path_of_reachesIn (htarg.reaches_avoid hW)
        refine reachesIn_of_chain (fun z _ => Finset.mem_univ z) hhead hlast ?_
        have hlift : ∀ l : List (Fin r), (∀ z ∈ l, z ∈ (accClasses G c₀ iS).erase X) →
            l.IsChain (MoveArc G c₀) → l.IsChain (MoveArc G c') := by
          intro l; induction l with
          | nil => intro _ _; exact List.isChain_nil
          | cons a t ih =>
            cases t with
            | nil => intro _ _; exact List.isChain_singleton _
            | cons b' rest =>
              intro hm hc; rw [List.isChain_cons_cons] at hc ⊢
              refine ⟨?_, ih (fun z hz => hm z (List.mem_cons_of_mem a hz)) hc.2⟩
              rcases hc.1 with ⟨u, hab, hcu, hmiss⟩
              have ha := hm a (by simp); have hb' := hm b' (by simp)
              have hu_mem : u ∈ colorClass c' a := by rw [hc'_oth a ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
              have hu' : c' u = a := (Finset.mem_filter.mp hu_mem).2
              exact ⟨u, hab, hu', fun z hz => hmiss z (by rwa [hc'_oth b' hb'] at hz)⟩
        exact hlift p hmem hchain
      by_cases hUX : U = X
      · subst U
        by_cases hXS : X = iS
        · subst hXS; exact reachesIn_refl (Finset.mem_univ X)
        · obtain ⟨x_wit, hx_wit, Y_wit, hY_wit, hmiss⟩ := st.h_wit hXS
          have hxw_ne : x_wit ≠ x := fun h => hx_imm ⟨hXS, hsolo.2.1, Y_wit, hY_wit, h ▸ hmiss⟩
          have hxw_in : x_wit ∈ X' := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxw_ne, hx_wit⟩))
          have hxw_cls : x_wit ∈ colorClass c' X := by rw [hc'_X]; exact hxw_in
          have hcxw : c' x_wit = X := (Finset.mem_filter.mp hxw_cls).2
          have harc : MoveArc G c' X Y_wit :=
            ⟨x_wit, (Finset.mem_erase.mp hY_wit).1.symm, hcxw,
              fun z hz => hmiss z (by rwa [hc'_oth Y_wit hY_wit] at hz)⟩
          exact reachesIn_trans (reachesIn_step (Finset.mem_univ X) (Finset.mem_univ Y_wit) harc)
            (hreach_other Y_wit hY_wit)
      · exact hreach_other U (Finset.mem_erase.mpr ⟨hUX, hU⟩)
    -- Plus `c' w ∉ acc₀` has a move arc to `X ∈ acc₀`, so `c' w ∈ accClasses G c' iS`!
    have hcw_not_acc : c' w ∉ accClasses G c₀ iS := (Finset.mem_sdiff.mp hcw_inacc).2
    have hcw_ne_X : c' w ≠ X := fun h => hcw_not_acc (h ▸ hXacc)
    have harc_w : MoveArc G c' (c' w) X := ⟨w, hcw_ne_X, rfl, fun z hz => hw_miss_X' z (by rwa [← hc'_X])⟩
    have hcw_acc' : c' w ∈ accClasses G c' iS := by
      rw [mem_accClasses_iff]
      exact reachesIn_trans (reachesIn_step (Finset.mem_univ _) (Finset.mem_univ X) harc_w)
        ((mem_accClasses_iff G c' iS X).mp (hacc_sub hXacc))
    have hsub_ins : insert (c' w) (accClasses G c₀ iS) ⊆ accClasses G c' iS :=
      Finset.insert_subset hcw_acc' hacc_sub
    have hlt := Finset.card_le_card hsub_ins
    rw [Finset.card_insert_of_notMem hcw_not_acc] at hlt
    have hle := hmax.2 c' iS iL' hc'_near
    unfold accCount at hle; omega
  -- Helper: coloring `st.D.erase v` with `fD` and `otherAcc` with `c₀` and `X'` with `X`,
  -- leaving `x` uncolored (every balanced class `C_j` is `Finset.univ.filter (fun u => fD u = j)`).
  let Ccls : Fin b → Finset V := fun j => (st.D.erase v).filter (fun u => ∃ h : u ∈ st.D.erase v, fD ⟨u, h⟩ = j)
  have hCcls_card : ∀ j : Fin b, (Ccls j).card = s := by
    intro j; rw [← hfD_all_s j]
    refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩)
      (fun u hu => by rcases (Finset.mem_filter.mp hu).2 with ⟨_, h⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u hu => ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, (Finset.mem_filter.mp hu).2⟩, Subtype.ext rfl⟩)
  -- Case 1: `x` misses some balanced class `Ccls j`!
  by_cases hmissC : ∃ j : Fin b, Misses G (Ccls j) x
  · rcases hmissC with ⟨j₀, hj₀_miss⟩
    let D' := insert x (st.D.erase v)
    have hx_not_Dv : x ∉ st.D.erase v := fun h => (st.mem_D_iff.mp (Finset.mem_erase.mp h).2).1 hsolo.2.1
    have hx_not_O : x ∉ otherAcc G c₀ iS X := Finset.disjoint_left.mp st.disj_Xset_otherAcc hsolo.2.1
    let c' : V → Fin r := fun u =>
      if huX : u ∈ X' then X
      else if huO : u ∈ otherAcc G c₀ iS X then c₀ u
      else if hux : u = x then (eB j₀).1
      else (eB (fD ⟨u, by
        have huD : u ∈ st.D := by
          simp only [D, Acur, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
          exact ⟨fun h1 => huX (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hux, h1⟩))), huO⟩
        exact Finset.mem_erase.mpr ⟨fun h => huX (h ▸ Finset.mem_insert_self v _), huD⟩⟩)).1
    have hc'_X : colorClass c' X = X' := by
      ext u; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c']
      by_cases huX : u ∈ X'
      · simp [huX]
      · simp only [huX, ↓reduceDIte, iff_false]
        by_cases huO : u ∈ otherAcc G c₀ iS X
        · simp only [huO, ↓reduceDIte]; exact (Finset.mem_erase.mp (mem_otherAcc_iff.mp huO)).1
        · simp only [huO, ↓reduceDIte]
          split_ifs with hux
          · exact fun h => (Finset.mem_sdiff.mp (eB j₀).2).2 (h ▸ hXacc)
          · exact fun h => (Finset.mem_sdiff.mp (eB _).2).2 (h ▸ hXacc)
    have hc'_oth : ∀ Y ∈ (accClasses G c₀ iS).erase X, colorClass c' Y = colorClass c₀ Y := by
      intro Y hY; ext u; simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c']
      have hYX := (Finset.mem_erase.mp hY).1
      have hYacc := (Finset.mem_erase.mp hY).2
      by_cases huX : u ∈ X'
      · simp only [huX, ↓reduceDIte, hYX.symm, false_iff]
        intro hcu
        rcases Finset.mem_insert.mp huX with rfl | huX'
        · exact (st.mem_D_iff.mp hv_del.1).2 Y hY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩)
        · exact Finset.disjoint_left.mp (st.hX_disj Y hY) (Finset.mem_erase.mp huX').2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩)
      · simp only [huX, ↓reduceDIte]
        by_cases huO : u ∈ otherAcc G c₀ iS X
        · simp only [huO, ↓reduceDIte]
        · simp only [huO, ↓reduceDIte]
          refine ⟨fun h => ?_, fun hcu => False.elim (huO (mem_otherAcc_iff.mpr (hcu ▸ hY)))⟩
          split_ifs at h with hux
          · exact False.elim ((Finset.mem_sdiff.mp (eB j₀).2).2 (h ▸ hYacc))
          · exact False.elim ((Finset.mem_sdiff.mp (eB _).2).2 (h ▸ hYacc))
    have hc'_inacc : ∀ j : Fin b, colorClass c' (eB j).1 =
        if j = j₀ then insert x (Ccls j) else Ccls j := by
      intro j; ext u
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, c']
      by_cases huX : u ∈ X'
      · simp only [huX, ↓reduceDIte]
        have hL : X ≠ (eB j).1 := fun h => (Finset.mem_sdiff.mp (eB j).2).2 (h ▸ hXacc)
        simp only [hL, false_iff]
        split_ifs with hj
        · intro hmem; rcases Finset.mem_insert.mp hmem with rfl | hC
          · rcases Finset.mem_insert.mp huX with hxv | hx'
            · exact hv_notX (hxv ▸ hsolo.2.1)
            · exact (Finset.mem_erase.mp hx').1 rfl
          · have hDv := (Finset.mem_filter.mp hC).1
            rcases Finset.mem_insert.mp huX with rfl | hu'
            · exact (Finset.mem_erase.mp hDv).1 rfl
            · exact (st.mem_D_iff.mp (Finset.mem_erase.mp hDv).2).1 (Finset.mem_erase.mp hu').2
        · intro hC
          have hDv := (Finset.mem_filter.mp hC).1
          rcases Finset.mem_insert.mp huX with rfl | hu'
          · exact (Finset.mem_erase.mp hDv).1 rfl
          · exact (st.mem_D_iff.mp (Finset.mem_erase.mp hDv).2).1 (Finset.mem_erase.mp hu').2
      · simp only [huX, ↓reduceDIte]
        by_cases huO : u ∈ otherAcc G c₀ iS X
        · simp only [huO, ↓reduceDIte]
          have hL : c₀ u ≠ (eB j).1 := fun h =>
            (Finset.mem_sdiff.mp (eB j).2).2 (h ▸ (Finset.mem_erase.mp (mem_otherAcc_iff.mp huO)).2)
          simp only [hL, false_iff]
          split_ifs with hj
          · intro hmem; rcases Finset.mem_insert.mp hmem with rfl | hC
            · exact hx_not_O huO
            · have hDv := (Finset.mem_filter.mp hC).1
              exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hDv).2).2 (Finset.mem_union.mpr (Or.inr huO))
          · intro hC
            have hDv := (Finset.mem_filter.mp hC).1
            exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hDv).2).2 (Finset.mem_union.mpr (Or.inr huO))
        · simp only [huO, ↓reduceDIte]
          by_cases hux : u = x
          · subst hux; simp only [↓reduceDIte]
            split_ifs with hj
            · subst hj; simp
            · constructor
              · intro h; exact False.elim (hj (eB.injective (Subtype.ext h)).symm)
              · intro hC; exact False.elim (hx_not_Dv (Finset.mem_filter.mp hC).1)
          · simp only [hux, ↓reduceDIte]
            have huDv : u ∈ st.D.erase v := Finset.mem_erase.mpr
              ⟨fun h => huX (h ▸ Finset.mem_insert_self v _),
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hA => by
                  rcases Finset.mem_union.mp hA with h1 | h2
                  · exact huX (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hux, h1⟩)))
                  · exact huO h2⟩⟩
            split_ifs with hj
            · simp only [Finset.mem_insert, hux, false_or, Ccls, Finset.mem_filter]
              exact ⟨fun h => ⟨huDv, huDv, eB.injective (Subtype.ext h)⟩, fun ⟨_, _, h⟩ => congrArg (fun t => (eB t).1) h⟩
            · simp only [Ccls, Finset.mem_filter]
              exact ⟨fun h => ⟨huDv, huDv, eB.injective (Subtype.ext h)⟩, fun ⟨_, _, h⟩ => congrArg (fun t => (eB t).1) h⟩
    have hc'_prop : IsProper G c' := by
      intro a b' hab heq
      by_cases haX : a ∈ X'
      · have hca : c' a = X := by simp [c', haX]
        have hb'X : b' ∈ X' := by rw [← hc'_X]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hca⟩
        exact hX'_indep haX hb'X hab.ne hab
      · by_cases haO : a ∈ otherAcc G c₀ iS X
        · have hca : c' a = c₀ a := by simp [c', haX, haO]
          have hY := mem_otherAcc_iff.mp haO
          have hb'Y : b' ∈ colorClass c₀ (c₀ a) := by
            rw [← hc'_oth (c₀ a) hY]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hca⟩
          exact hnear.2.1 a b' hab (Finset.mem_filter.mp hb'Y).2.symm
        · have ha_inacc : c' a ∈ inaccClasses G c₀ iS := by
            simp only [c', haX, haO, ↓reduceDIte]; split_ifs <;> exact (eB _).2
          let j := eB.symm ⟨c' a, ha_inacc⟩
          have hcj : c' a = (eB j).1 := by simp [j]
          have ha_mem : a ∈ colorClass c' (eB j).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
          have hb'_mem : b' ∈ colorClass c' (eB j).1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hcj⟩
          rw [hc'_inacc j] at ha_mem hb'_mem
          by_cases hj : j = j₀
          · simp only [hj, ↓reduceIte] at ha_mem hb'_mem
            rcases Finset.mem_insert.mp ha_mem with rfl | haC <;> rcases Finset.mem_insert.mp hb'_mem with rfl | hbC
            · exact hab.ne rfl
            · exact hj₀_miss b' hbC hab
            · exact hj₀_miss a haC hab.symm
            · rcases (Finset.mem_filter.mp haC).2 with ⟨haD, hfa⟩
              rcases (Finset.mem_filter.mp hbC).2 with ⟨hbD, hfb⟩
              exact hfD_prop ⟨a, haD⟩ ⟨b', hbD⟩ hab (hfa.trans hfb.symm)
          · simp only [hj, ↓reduceIte] at ha_mem hb'_mem
            rcases (Finset.mem_filter.mp ha_mem).2 with ⟨haD, hfa⟩
            rcases (Finset.mem_filter.mp hb'_mem).2 with ⟨hbD, hfb⟩
            exact hfD_prop ⟨a, haD⟩ ⟨b', hbD⟩ hab (hfa.trans hfb.symm)
    have hc'_near : IsNearColoring G r s c' iS (eB j₀).1 := by
      refine ⟨fun h => (Finset.mem_sdiff.mp (eB j₀).2).2 (h ▸ mem_accClasses_self G c₀ iS), hc'_prop, ?_, ?_, ?_⟩
      · by_cases hXS : X = iS
        · subst hXS; rw [hc'_X, hX'_card]; exact hnear.2.2.1
        · rw [hc'_oth iS (Finset.mem_erase.mpr ⟨Ne.symm hXS, mem_accClasses_self G c₀ iS⟩)]; exact hnear.2.2.1
      · rw [hc'_inacc j₀, ite_eq_left_iff.mpr (fun h => False.elim (h rfl)), Finset.card_insert_of_notMem (fun h => hx_not_Dv (Finset.mem_filter.mp h).1),
          hCcls_card j₀]
      · intro k hkS hkL
        by_cases hkacc : k ∈ accClasses G c₀ iS
        · by_cases hkX : k = X
          · subst hkX; rw [hc'_X, hX'_card]
            exact hnear.2.2.2.2 k hkS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hkacc))
          · rw [hc'_oth k (Finset.mem_erase.mpr ⟨hkX, hkacc⟩)]
            exact hnear.2.2.2.2 k hkS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hkacc))
        · have hk_in : k ∈ inaccClasses G c₀ iS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkacc⟩
          let j := eB.symm ⟨k, hk_in⟩
          have hkj : (eB j).1 = k := by simp [j]
          have hj_ne : j ≠ j₀ := fun h => hkL (by rw [← hkj, h])
          rw [← hkj, hc'_inacc j, ite_eq_right_iff.mpr (fun h => False.elim (hj_ne h)), hCcls_card j]
    have hcw_inacc : c' w ∈ inaccClasses G c₀ iS := by
      have hw_notX' : w ∉ X' := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hwv h1
        · exact (st.mem_D_iff.mp hw_solo.1).1 (Finset.mem_erase.mp h2).2
      have hw_notO : w ∉ otherAcc G c₀ iS X := fun hO => by
        rcases Finset.mem_biUnion.mp hO with ⟨Z, hZ, hwZ⟩
        exact (st.mem_D_iff.mp hw_solo.1).2 Z hZ hwZ
      have hwx : w ≠ x := fun h => (st.mem_D_iff.mp hw_solo.1).1 (h ▸ hsolo.2.1)
      simp only [c', hw_notX', hw_notO, hwx, ↓reduceDIte]
      exact (eB _).2
    exact hcontra_near c' (eB j₀).1 hc'_near hc'_X hc'_oth hcw_inacc
  -- Case 2: `x` meets EVERY balanced class `Ccls j`!
  push Not at hmissC
  have hx_meets_all : ∀ j : Fin b, 1 ≤ degIn G (Ccls j) x := fun j =>
    (meets_iff_degIn_pos G (Ccls j) x).mp ((not_not.mp (mt (not_meets_iff_misses G (Ccls j) x).mp (hmissC j))))
  -- Total degree of `x` in `st.D.erase v` is `degIn G st.D x - 1 ≤ 2b - 1`!
  have hsum_Ccls : ∑ j : Fin b, degIn G (Ccls j) x = degIn G (st.D.erase v) x := by
    have hbi : N_in G (st.D.erase v) x = Finset.univ.biUnion (fun j : Fin b => N_in G (Ccls j) x) := by
      ext u; simp only [mem_N_in, Ccls, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨hadj, huDv⟩ => ⟨fD ⟨u, huDv⟩, hadj, huDv, huDv, rfl⟩,
        fun ⟨_, hadj, huDv, _, _⟩ => ⟨hadj, huDv⟩⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin b)) : Set (Fin b)) (fun j => N_in G (Ccls j) x) := by
      intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro u hi hj
      rcases (Finset.mem_filter.mp (mem_N_in.mp hi).2).2 with ⟨h1, hf1⟩
      rcases (Finset.mem_filter.mp (mem_N_in.mp hj).2).2 with ⟨h2, hf2⟩
      exact hij (hf1.symm.trans hf2)
    unfold degIn; rw [hbi, Finset.card_biUnion (fun i hi j hj hij => hdisj hi hj hij)]
  have hv_mem_Nx : v ∈ N_in G st.D x := mem_N_in.mpr ⟨hsolo.adj.symm, hv_del.1⟩
  have hdeg_Dv : degIn G (st.D.erase v) x + 1 = degIn G st.D x := by
    have h1 : N_in G (st.D.erase v) x = (N_in G st.D x).erase v := by
      ext u; simp [N_in, Finset.mem_erase]; tauto
    unfold degIn; rw [h1]; exact Finset.card_erase_add_one hv_mem_Nx
  have hfinish_put_in_X' : ∀ (z : V) (jz : Fin b), z ∈ Ccls jz → N_in G (Ccls jz) x = {z} → Misses G X' z → False :=
    fun z jz hz hN hm => st.solo_adj_put_in_X' hnear hfail htarg hv_del hsolo hx_imm fD hfD_prop hfD_all_s z jz hz hN hm
  -- Subcase 2a: `x` sees EVERY balanced class `Ccls j` exactly once!
  by_cases hall1 : ∀ j : Fin b, degIn G (Ccls j) x = 1
  · let jw := fD ⟨w, hw_in_Dv⟩
    have hw_in : w ∈ Ccls jw := Finset.mem_filter.mpr ⟨hw_in_Dv, hw_in_Dv, rfl⟩
    have hw_Nx : w ∈ N_in G (Ccls jw) x := mem_N_in.mpr ⟨hw_solo.adj.symm, hw_in⟩
    have hNw : N_in G (Ccls jw) x = {w} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨hw_Nx, fun u hu => by
        by_contra hne
        have h2 := Finset.card_le_card (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hw_Nx))
        rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at h2
        have h1 := hall1 jw; unfold degIn at h1; omega⟩)
    exact hfinish_put_in_X' w jw hw_in hNw hw_miss_X'
  -- Subcase 2b: `b + 1 ≤ degIn G (st.D.erase v) x ≤ 2b - 1`!
  push Not at hall1
  rcases hall1 with ⟨j₁, hj₁_ne⟩
  have hj₁_ge2 : 2 ≤ degIn G (Ccls j₁) x := by have := hx_meets_all j₁; omega
  have hdeg_Dv_ge : b + 1 ≤ degIn G (st.D.erase v) x := by
    rw [← hsum_Ccls, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
    have hrest : b - 1 ≤ ∑ j ∈ (Finset.univ : Finset (Fin b)).erase j₁, degIn G (Ccls j) x := by
      calc b - 1 = ∑ _j ∈ (Finset.univ : Finset (Fin b)).erase j₁, 1 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j₁)]
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hx_meets_all j)
    have hb_pos : 1 ≤ b := inaccCount_pos hnear hfail
    omega
  -- By pigeonhole, some `jz : Fin b` has `degIn G (Ccls jz) x = 1`!
  have hex_jz : ∃ jz : Fin b, degIn G (Ccls jz) x = 1 := by
    by_contra hno; push Not at hno
    have hge2 : ∀ j : Fin b, 2 ≤ degIn G (Ccls j) x := fun j => by have := hx_meets_all j; have := hno j; omega
    have hsum_ge : 2 * b ≤ ∑ j : Fin b, degIn G (Ccls j) x := by
      calc 2 * b = ∑ _j : Fin b, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hge2 j)
    omega
  rcases hex_jz with ⟨jz, hjz⟩
  obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp (by unfold degIn at hjz; omega : 0 < (N_in G (Ccls jz) x).card)
  have hNz : N_in G (Ccls jz) x = {z} := Finset.card_eq_one.mp hjz |> fun ⟨u, hu⟩ => by
    rw [hu] at hz_mem; rw [(Finset.mem_singleton.mp hz_mem).symm] at hu; exact hu
  have hz_adj : G.Adj x z := (mem_N_in.mp hz_mem).1
  have hz_in : z ∈ Ccls jz := (mem_N_in.mp hz_mem).2
  -- If `z = w`, finish immediately via `hfinish_put_in_X'`!
  by_cases hzw : z = w
  · subst hzw; exact hfinish_put_in_X' z jz hz_in hNz hw_miss_X'
  -- Otherwise `z ≠ w`, and `G.degree x ≥ (a - 1) + (b + 2) = r + 1`, so `G.degree z ≤ r - 1`!
  have hdx_ge : r + 1 ≤ G.degree x := by
    have hx_oth : accCount G c₀ iS - 1 ≤ degIn G (otherAcc G c₀ iS X) x := by
      have hbi : N_in G (otherAcc G c₀ iS X) x =
          ((accClasses G c₀ iS).erase X).biUnion (fun Y => N_in G (colorClass c₀ Y) x) := by
        ext u; simp only [mem_N_in, mem_otherAcc_iff, Finset.mem_biUnion, colorClass, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨c₀ u, h2, h1, rfl⟩, fun ⟨Y, hY, h1, h2⟩ => ⟨h1, h2 ▸ hY⟩⟩
      have hdisj : Set.PairwiseDisjoint ((accClasses G c₀ iS).erase X : Set (Fin r))
          (fun Y => N_in G (colorClass c₀ Y) x) := by
        intro Y₁ _ Y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro u h1 h2
        exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans
          (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
      unfold degIn; rw [hbi, Finset.card_biUnion (fun a ha b' hb' hab => hdisj ha hb' hab)]
      have hge1 : ∀ Y ∈ (accClasses G c₀ iS).erase X, 1 ≤ degIn G (colorClass c₀ Y) x := fun Y hY => by
        by_cases hXS : X = iS
        · exfalso; rcases htarg with ⟨ha1, _⟩ | ⟨_, hterm⟩
          · have h1 := Finset.card_erase_add_one (mem_accClasses_self G c₀ iS)
            have h2 := Finset.card_pos.mpr ⟨Y, hXS ▸ hY⟩; unfold accCount at ha1; omega
          · exact hterm.2.1 hXS
        · by_contra h0; push Not at h0
          have hmiss : Misses G (colorClass c₀ Y) x :=
            (not_meets_iff_misses _ _ _).mp (fun h => by have := (meets_iff_degIn_pos _ _ _).mp h; omega)
          exact hx_imm ⟨hXS, hsolo.2.1, Y, hY, hmiss⟩
      calc accCount G c₀ iS - 1 = ((accClasses G c₀ iS).erase X).card := by
            have := Finset.card_erase_add_one hXacc; unfold accCount; omega
        _ = ∑ _Y ∈ (accClasses G c₀ iS).erase X, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum hge1
    have hdisj_OD : Disjoint (N_in G (otherAcc G c₀ iS X) x) (N_in G st.D x) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_sdiff.mp (mem_N_in.mp h2).2).2 (Finset.mem_union.mpr (Or.inr (mem_N_in.mp h1).2))
    have hsub : N_in G (otherAcc G c₀ iS X) x ∪ N_in G st.D x ⊆ G.neighborFinset x := by
      intro u hu; rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (mem_N_in.mp h1).1
      · exact (mem_N_in.mp h2).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_OD, SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hr := accCount_add_inaccCount G c₀ iS
    have ha_pos := accCount_pos G c₀ iS
    have hN_er : N_in G (st.D.erase v) x = (N_in G st.D x).erase v := by
      ext u; simp only [mem_N_in, Finset.mem_erase]; tauto
    have hv_Nx : v ∈ N_in G st.D x := mem_N_in.mpr ⟨hsolo.adj.symm, hv_del.1⟩
    have hdeg_link : (N_in G (st.D.erase v) x).card + 1 = (N_in G st.D x).card := by
      rw [hN_er]; exact Finset.card_erase_add_one hv_Nx
    have hdeg_Dv' : b + 1 ≤ (N_in G (st.D.erase v) x).card := hdeg_Dv_ge
    unfold degIn at hx_oth; dsimp only [b] at hdeg_Dv'; omega
  have hdz_lt : G.degree z < r := by have := hore x z hz_adj; omega
  exact solo_adj_finish_z st hnear hfail htarg hv_del hsolo hx_imm hw_solo hwv hzw fD hfD_prop hfD_all_s jz hz_in hNz hdz_lt hcontra_near

/-- **Lemma 6.1 (`solo`, Part 3 — Swap)**: Exchanging a deletable solo `v` with its recipient `x`
(when `degIn st.D x ≤ 2b`) produces a valid new `TermState` with `Xset' = insert v (st.Xset.erase x)`
and `D' = insert x (st.D.erase v)`! -/
noncomputable def swap (st : TermState G c₀ iS X)
    (hmax : HasMaxAccess G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (hore : HasOreDegreeLe G (2 * r)) (htarg : IsTargetClass G c₀ iS X)
    {v x : V} (hv_del : st.IsDeletable v) (hsolo : st.IsSolo v x)
    (hdeg : degIn G st.D x ≤ 2 * inaccCount G c₀ iS) : TermState G c₀ iS X where
  Xset := insert v (st.Xset.erase x)
  hX_indep := fun a ha b' hb' hne hab => by
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb' with rfl | hb''
    · exact hne rfl
    · exact hsolo.misses_erase b' hb'' hab
    · exact hsolo.misses_erase a ha' hab.symm
    · exact st.hX_indep (Finset.mem_erase.mp ha').2 (Finset.mem_erase.mp hb'').2 hne hab
  hX_card := by
    rw [Finset.card_insert_of_notMem (fun h => (st.mem_D_iff.mp hv_del.1).1 (Finset.mem_erase.mp h).2),
      Finset.card_erase_add_one hsolo.2.1, st.hX_card]
  hX_disj := fun Y hY => by
    rw [Finset.disjoint_left]; intro u huX huY
    rcases Finset.mem_insert.mp huX with rfl | hu'
    · exact (st.mem_D_iff.mp hv_del.1).2 Y hY huY
    · exact Finset.disjoint_left.mp (st.hX_disj Y hY) (Finset.mem_erase.mp hu').2 huY
  hD_meets_X := fun u huX huO => by
    by_cases hux : u = x
    · subst hux; exact ⟨v, Finset.mem_insert_self _ _, hsolo.adj.symm⟩
    · have huD : u ∈ st.D := by
        rw [st.mem_D_iff]; refine ⟨fun h => huX (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hux, h⟩))), huO⟩
      have huv : u ≠ v := fun h => huX (h ▸ Finset.mem_insert_self _ _)
      by_cases hother : ∃ y ∈ st.Xset.erase x, G.Adj u y
      · rcases hother with ⟨y, hy, huy⟩
        exact ⟨y, Finset.mem_insert.mpr (Or.inr hy), huy⟩
      · push Not at hother
        -- `u` meets `st.Xset` only at `x`, so `u` is another solo at `x` → adjacent to `v`!
        have hu_solo : st.IsSolo u x := by
          refine ⟨huD, hsolo.2.1, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y hy => ?_⟩⟩
          · rcases st.D_meets_X huD with ⟨y, hyX, huy⟩
            by_cases hyx : y = x
            · subst hyx; exact mem_N_in.mpr ⟨huy, hyX⟩
            · exact False.elim (hother y (Finset.mem_erase.mpr ⟨hyx, hyX⟩) huy)
          · by_contra hyx
            exact hother y (Finset.mem_erase.mpr ⟨hyx, (mem_N_in.mp hy).2⟩) (mem_N_in.mp hy).1
        exact ⟨v, Finset.mem_insert_self _ _, st.solo_adj_of_deg_le hmax hfail hore htarg hv_del hsolo hdeg hu_solo huv⟩
  hD_meets_other := fun u huX huO Y hY => by
    by_cases hux : u = x
    · subst hux
      have hx_imm := st.solo_immovable hmax.1 hfail htarg hv_del hsolo
      by_cases hXS : X = iS
      · exfalso; rcases htarg with ⟨ha1, _⟩ | ⟨_, hterm⟩
        · have h1 := Finset.card_erase_add_one (mem_accClasses_self G c₀ iS)
          have h2 := Finset.card_pos.mpr ⟨Y, hXS ▸ hY⟩; unfold accCount at ha1; omega
        · exact hterm.2.1 hXS
      · by_contra hnot
        exact hx_imm ⟨hXS, hsolo.2.1, Y, hY, (not_meets_iff_misses _ _ _).mp hnot⟩
    · have huD : u ∈ st.D := by
        rw [st.mem_D_iff]; exact ⟨fun h => huX (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hux, h⟩))), huO⟩
      exact st.D_meets_other huD hY
  h_wit := fun hXS => by
    obtain ⟨x_wit, hx_wit, Y_wit, hY_wit, hmiss⟩ := st.h_wit hXS
    have hxw_ne : x_wit ≠ x := fun h =>
      st.solo_immovable hmax.1 hfail htarg hv_del hsolo ⟨hXS, hsolo.2.1, Y_wit, hY_wit, h ▸ hmiss⟩
    exact ⟨x_wit, Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxw_ne, hx_wit⟩)), Y_wit, hY_wit, hmiss⟩

lemma D_swap (st : TermState G c₀ iS X)
    (hmax : HasMaxAccess G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (hore : HasOreDegreeLe G (2 * r)) (htarg : IsTargetClass G c₀ iS X)
    {v x : V} (hv_del : st.IsDeletable v) (hsolo : st.IsSolo v x)
    (hdeg : degIn G st.D x ≤ 2 * inaccCount G c₀ iS) :
    (st.swap hmax hfail hore htarg hv_del hsolo hdeg).D = insert x (st.D.erase v) := by
  ext u
  simp only [swap, mem_D_iff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
  have hx_notO : ∀ Y ∈ (accClasses G c₀ iS).erase X, x ∉ colorClass c₀ Y :=
    fun Y hY => Finset.disjoint_left.mp (st.hX_disj Y hY) hsolo.2.1
  have hv_notX : v ∉ st.Xset := (st.mem_D_iff.mp hv_del.1).1
  by_cases hux : u = x
  · subst hux
    have hxv : u ≠ v := fun h => hv_notX (h ▸ hsolo.2.1)
    refine ⟨fun _ => Or.inl rfl, fun _ => ⟨⟨hxv, fun h => False.elim (h rfl)⟩, fun Y hY => hx_notO Y (Finset.mem_erase.mpr hY)⟩⟩
  · by_cases huv : u = v
    · subst huv; simp [hux]
    · simp [hux, huv]

/-- Helper for `degIn_D_le_two_mul_b` Subcase B: splice `p₁, p₂` into `(st.Xset.erase x_wit).erase x`,
put `x` into `H` (replacing `w`), and merge with balanced `S_rem` to obtain an equal `r`-coloring. -/
private lemma degIn_D_finish_B {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r}
    (st : TermState G c₀ iS X)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (hXacc : X ∈ accClasses G c₀ iS) (hXS : X ≠ iS)
    (hH_in : H ∈ (accClasses G c₀ iS).erase X)
    {v x w x_wit : V} (hsolo : st.IsSolo v x)
    (hwH : w ∈ colorClass c₀ H) (hx_wit : x_wit ∈ st.Xset) (hxw_ne_x : x_wit ≠ x)
    (g₁ : ↥((insert x_wit (otherAcc G c₀ iS X) : Finset V) : Set V) → Fin r)
    (hg₁_prop : IsProper (G.induce ((insert x_wit (otherAcc G c₀ iS X) : Finset V) : Set V)) g₁)
    (hg₁_mem : ∀ u, g₁ u ∈ (accClasses G c₀ iS).erase X)
    (hg₁_card : ∀ U ∈ (accClasses G c₀ iS).erase X, (Finset.univ.filter (fun u => g₁ u = U)).card = s)
    (hg₁_w : g₁ ⟨w, Finset.mem_insert.mpr (Or.inr (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hwH).2.symm ▸ hH_in)))⟩ = H)
    (hx_miss_g1H : ∀ u : ↥((insert x_wit (otherAcc G c₀ iS X) : Finset V) : Set V),
      g₁ u = H → u.1 ≠ w → ¬ G.Adj x u.1)
    (p₁ p₂ : V) (S_rem : Finset V)
    (hp_ne : p₁ ≠ p₂) (hp_nadj : ¬ G.Adj p₁ p₂)
    (hp1_miss : Misses G ((st.Xset.erase x_wit).erase x) p₁)
    (hp2_miss : Misses G ((st.Xset.erase x_wit).erase x) p₂)
    (hp1_noW : p₁ ∉ insert x_wit (otherAcc G c₀ iS X) \ {w})
    (hp2_noW : p₂ ∉ insert x_wit (otherAcc G c₀ iS X) \ {w})
    (hp1_noX : p₁ ∉ (st.Xset.erase x_wit).erase x)
    (hp2_noX : p₂ ∉ (st.Xset.erase x_wit).erase x)
    (hp1_nx : p₁ ≠ x) (hp2_nx : p₂ ≠ x)
    (hcard_Sr : S_rem.card = inaccCount G c₀ iS * s)
    (hbal_Sr : EquitablyColorableFin (G.induce (S_rem : Set V)) (inaccCount G c₀ iS))
    (hcomp_Sr : Finset.univ \ S_rem =
      insert p₁ (insert p₂ ((st.Xset.erase x_wit).erase x)) ∪
      insert x ((insert x_wit (otherAcc G c₀ iS X)).erase w)) : False := by
  let S_set : Finset (Fin r) := (accClasses G c₀ iS).erase X
  let W1 := insert x_wit (otherAcc G c₀ iS X)
  let X_rem := (st.Xset.erase x_wit).erase x
  let X_new := insert p₁ (insert p₂ X_rem)
  let W_new := insert x (W1.erase w)
  have hdisj_XW : Disjoint X_new W_new := by
    rw [Finset.disjoint_left]; intro y hyX hyW
    have hW1_noX : ∀ z ∈ X_rem, z ∉ W1 := fun z hz hW => by
      rcases Finset.mem_insert.mp hW with rfl | hzO
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 rfl
      · exact Finset.disjoint_left.mp st.disj_Xset_otherAcc (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2 hzO
    rcases Finset.mem_insert.mp hyX with rfl | hyX'
    · rcases Finset.mem_insert.mp hyW with h1 | h2
      · exact hp1_nx h1
      · exact hp1_noW (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp h2).2, Finset.mem_singleton.not.mpr (Finset.mem_erase.mp h2).1⟩)
    · rcases Finset.mem_insert.mp hyX' with rfl | hyX''
      · rcases Finset.mem_insert.mp hyW with h1 | h2
        · exact hp2_nx h1
        · exact hp2_noW (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp h2).2, Finset.mem_singleton.not.mpr (Finset.mem_erase.mp h2).1⟩)
      · rcases Finset.mem_insert.mp hyW with h1 | h2
        · exact (Finset.mem_erase.mp hyX'').1 h1
        · exact hW1_noX y hyX'' (Finset.mem_erase.mp h2).2
  let S_A := Finset.univ \ S_rem
  let fA : ↥(S_A : Set V) → Fin r := fun u =>
    if u.1 ∈ X_new then X
    else if u.1 = x then H
    else if huW : u.1 ∈ W1.erase w then g₁ ⟨u.1, (Finset.mem_erase.mp huW).2⟩
    else X
  have hmem_W_er : ∀ u : ↥(S_A : Set V), u.1 ∉ X_new → u.1 ≠ x → u.1 ∈ W1.erase w := by
    intro u h1 h2
    let v₀ : V := u.1
    have hu : v₀ ∈ S_A := Finset.mem_coe.mp u.2; dsimp only [S_A] at hu; rw [hcomp_Sr] at hu
    exact (Finset.mem_insert.mp ((Finset.mem_union.mp hu).resolve_left h1)).resolve_left h2
  have hfA_X : ∀ u : ↥(S_A : Set V), u.1 ∈ X_new → fA u = X := fun u h => by simp only [fA, h, ↓reduceIte]
  have hfA_x : ∀ u : ↥(S_A : Set V), u.1 ∉ X_new → u.1 = x → fA u = H := fun u h1 h2 => by
    simp only [fA, h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
  have hfA_W : ∀ (u : ↥(S_A : Set V)) (h1 : u.1 ∉ X_new) (h2 : u.1 ≠ x) (h3 : u.1 ∈ W1.erase w),
      fA u = g₁ ⟨u.1, (Finset.mem_erase.mp h3).2⟩ := fun u h1 h2 h3 => by
    simp only [fA, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
  apply hfail
  refine equal_coloring_of_split hcard_Sr hbal_Sr fA ?_ ?_ ?_
  · intro a b' hab heq
    have hab' : G.Adj a.1 b'.1 := hab
    have hXH : X ≠ H := (Finset.mem_erase.mp hH_in).1.symm
    by_cases haX : a.1 ∈ X_new
    · have hca : fA a = X := hfA_X a haX
      have hbX : b'.1 ∈ X_new := by
        by_contra hbnot
        by_cases hbx : b'.1 = x
        · have hcb : fA b' = H := hfA_x b' hbnot hbx
          exact hXH (hca.symm.trans (heq.trans hcb))
        · have hbW := hmem_W_er b' hbnot hbx
          have hcb : fA b' = g₁ ⟨b'.1, (Finset.mem_erase.mp hbW).2⟩ := hfA_W b' hbnot hbx hbW
          exact (Finset.mem_erase.mp (hg₁_mem _)).1 (hcb.symm.trans (heq.symm.trans hca))
      rcases Finset.mem_insert.mp haX with ha1 | ha' <;> rcases Finset.mem_insert.mp hbX with hb1 | hb'
      · exact hab.ne (Subtype.ext (ha1.trans hb1.symm))
      · rcases Finset.mem_insert.mp hb' with hb2 | hbX'
        · exact hp_nadj (ha1 ▸ hb2 ▸ hab')
        · exact hp1_miss b'.1 hbX' (ha1 ▸ hab')
      · rcases Finset.mem_insert.mp ha' with ha2 | haX'
        · exact hp_nadj (hb1 ▸ ha2 ▸ hab'.symm)
        · exact hp1_miss a.1 haX' (hb1 ▸ hab'.symm)
      · rcases Finset.mem_insert.mp ha' with ha2 | haX' <;> rcases Finset.mem_insert.mp hb' with hb2 | hbX'
        · exact hab.ne (Subtype.ext (ha2.trans hb2.symm))
        · exact hp2_miss b'.1 hbX' (ha2 ▸ hab')
        · exact hp2_miss a.1 haX' (hb2 ▸ hab'.symm)
        · exact st.hX_indep (Finset.mem_erase.mp (Finset.mem_erase.mp haX').2).2
            (Finset.mem_erase.mp (Finset.mem_erase.mp hbX').2).2 (fun h => hab.ne (Subtype.ext h)) hab'
    · have hbnotX : b'.1 ∉ X_new := fun hbX => by
        have hcb : fA b' = X := hfA_X b' hbX
        by_cases hax : a.1 = x
        · have hca : fA a = H := hfA_x a haX hax
          exact hXH (hcb.symm.trans (heq.symm.trans hca))
        · have haW := hmem_W_er a haX hax
          have hca : fA a = g₁ ⟨a.1, (Finset.mem_erase.mp haW).2⟩ := hfA_W a haX hax haW
          exact (Finset.mem_erase.mp (hg₁_mem _)).1 (hca.symm.trans (heq.trans hcb))
      by_cases hax : a.1 = x <;> by_cases hbx : b'.1 = x
      · exact hab.ne (Subtype.ext (hax.trans hbx.symm))
      · have hbW := hmem_W_er b' hbnotX hbx
        rw [hfA_x a haX hax, hfA_W b' hbnotX hbx hbW] at heq
        exact hx_miss_g1H ⟨b'.1, (Finset.mem_erase.mp hbW).2⟩ heq.symm (Finset.mem_erase.mp hbW).1 (hax ▸ hab')
      · have haW := hmem_W_er a haX hax
        rw [hfA_W a haX hax haW, hfA_x b' hbnotX hbx] at heq
        exact hx_miss_g1H ⟨a.1, (Finset.mem_erase.mp haW).2⟩ heq (Finset.mem_erase.mp haW).1 (hbx ▸ hab'.symm)
      · have haW := hmem_W_er a haX hax; have hbW := hmem_W_er b' hbnotX hbx
        rw [hfA_W a haX hax haW, hfA_W b' hbnotX hbx hbW] at heq
        exact hg₁_prop ⟨a.1, (Finset.mem_erase.mp haW).2⟩ ⟨b'.1, (Finset.mem_erase.mp hbW).2⟩ hab' heq
  · intro u; simp only [fA]; split_ifs
    · exact hXacc
    · exact (Finset.mem_erase.mp hH_in).2
    · exact (Finset.mem_erase.mp (hg₁_mem _)).2
    · exact hXacc
  · intro U hU
    by_cases hUX : U = X
    · subst U
      have hbij : (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = X)).card = X_new.card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro u hu; have hfu := (Finset.mem_filter.mp hu).2
          by_cases huX : u.1 ∈ X_new
          · exact huX
          · by_cases hux : u.1 = x
            · rw [hfA_x u huX hux] at hfu; exact False.elim ((Finset.mem_erase.mp hH_in).1 hfu)
            · have huW := hmem_W_er u huX hux
              rw [hfA_W u huX hux huW] at hfu
              exact False.elim ((Finset.mem_erase.mp (hg₁_mem _)).1 hfu)
        · intro y hy
          have hySA : y ∈ S_A := by dsimp only [S_A]; rw [hcomp_Sr]; exact Finset.mem_union.mpr (Or.inl hy)
          exact ⟨⟨y, hySA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, hy]⟩, rfl⟩
      change (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = X)).card = s
      rw [hbij]
      have hXnew_card : X_new.card = st.Xset.card := by
        simp only [X_new, X_rem]
        rw [Finset.card_insert_of_notMem (by simp [hp_ne, hp1_noX]),
          Finset.card_insert_of_notMem hp2_noX]
        have h1 : (st.Xset.erase x_wit).card + 1 = st.Xset.card := Finset.card_erase_add_one hx_wit
        have h2 : ((st.Xset.erase x_wit).erase x).card + 1 = (st.Xset.erase x_wit).card :=
          Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxw_ne_x.symm, hsolo.2.1⟩)
        omega
      rw [hXnew_card, st.hX_card]
      exact hnear.2.2.2.2 X hXS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hXacc))
    · have hU_S : U ∈ S_set := Finset.mem_erase.mpr ⟨hUX, hU⟩
      rw [← hg₁_card U hU_S]
      have hw_W1 : w ∈ W1 := Finset.mem_insert.mpr (Or.inr (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hwH).2.symm ▸ hH_in)))
      have hx_not_W1 : x ∉ W1 := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hxw_ne_x h1.symm
        · exact Finset.disjoint_left.mp st.disj_Xset_otherAcc hsolo.2.1 h2
      by_cases hUH : U = H
      · subst U
        change (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = H)).card =
          (Finset.univ.filter (fun u : ↥(W1 : Set V) => g₁ u = H)).card
        refine Finset.card_bij
          (fun u hu => if hux : u.1 = x then ⟨w, hw_W1⟩ else ⟨u.1, (Finset.mem_erase.mp (by
            have hfu := (Finset.mem_filter.mp hu).2
            have huX : u.1 ∉ X_new := fun h => by rw [hfA_X u h] at hfu; exact hUX hfu.symm
            exact hmem_W_er u huX hux)).2⟩) ?_ ?_ ?_
        · intro u hu; split_ifs with hux
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁_w⟩
          · have hfu := (Finset.mem_filter.mp hu).2
            have huX : u.1 ∉ X_new := fun h => by rw [hfA_X u h] at hfu; exact hUX hfu.symm
            have huW := hmem_W_er u huX hux
            rw [hfA_W u huX hux huW] at hfu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩
        · intro u₁ hu₁ u₂ hu₂ hEq
          have hu1X : u₁.1 ∉ X_new := fun h => by
            have h1 := (Finset.mem_filter.mp hu₁).2; rw [hfA_X u₁ h] at h1; exact hUX h1.symm
          have hu2X : u₂.1 ∉ X_new := fun h => by
            have h2 := (Finset.mem_filter.mp hu₂).2; rw [hfA_X u₂ h] at h2; exact hUX h2.symm
          by_cases h1 : u₁.1 = x <;> by_cases h2 : u₂.1 = x
          · exact Subtype.ext (h1.trans h2.symm)
          · simp only [h1, h2, ↓reduceDIte] at hEq
            exact False.elim ((Finset.mem_erase.mp (hmem_W_er u₂ hu2X h2)).1 (congrArg Subtype.val hEq).symm)
          · simp only [h1, h2, ↓reduceDIte] at hEq
            exact False.elim ((Finset.mem_erase.mp (hmem_W_er u₁ hu1X h1)).1 (congrArg Subtype.val hEq))
          · simp only [h1, h2, ↓reduceDIte] at hEq; exact Subtype.ext (congrArg (fun z : ↥(W1 : Set V) => z.1) hEq)
        · intro z hz
          by_cases hzw : z.1 = w
          · have hxW : x ∈ W_new := Finset.mem_insert_self _ _
            have hxSA : x ∈ S_A := by dsimp only [S_A]; rw [hcomp_Sr]; exact Finset.mem_union.mpr (Or.inr hxW)
            have hxNotX : x ∉ X_new := Finset.disjoint_right.mp hdisj_XW hxW
            refine ⟨⟨x, hxSA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfA_x ⟨x, hxSA⟩ hxNotX rfl⟩, ?_⟩
            simp only [↓reduceDIte]; exact Subtype.ext hzw.symm
          · have hzW1 : z.1 ∈ W1 := Finset.mem_coe.mp z.2
            have hzW : z.1 ∈ W_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hzw, hzW1⟩))
            have hzSA : z.1 ∈ S_A := by dsimp only [S_A]; rw [hcomp_Sr]; exact Finset.mem_union.mpr (Or.inr hzW)
            have hzNotX : z.1 ∉ X_new := Finset.disjoint_right.mp hdisj_XW hzW
            have hzx : z.1 ≠ x := fun h => hx_not_W1 (h ▸ hzW1)
            have hz_er : z.1 ∈ W1.erase w := Finset.mem_erase.mpr ⟨hzw, hzW1⟩
            refine ⟨⟨z.1, hzSA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hfA_W ⟨z.1, hzSA⟩ hzNotX hzx hz_er]
              exact (Finset.mem_filter.mp hz).2
            · simp only [hzx, ↓reduceDIte]
      · change (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = U)).card =
          (Finset.univ.filter (fun u : ↥(W1 : Set V) => g₁ u = U)).card
        refine Finset.card_bij
          (fun u hu => ⟨u.1, (Finset.mem_erase.mp (by
            have hfu := (Finset.mem_filter.mp hu).2
            have huX : u.1 ∉ X_new := fun h => by rw [hfA_X u h] at hfu; exact hUX hfu.symm
            have hux : u.1 ≠ x := fun h => by rw [hfA_x u huX h] at hfu; exact hUH hfu.symm
            exact hmem_W_er u huX hux)).2⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(W1 : Set V) => z.1) h)) ?_
        · intro u hu
          have hfu := (Finset.mem_filter.mp hu).2
          have huX : u.1 ∉ X_new := fun h => by rw [hfA_X u h] at hfu; exact hUX hfu.symm
          have hux : u.1 ≠ x := fun h => by rw [hfA_x u huX h] at hfu; exact hUH hfu.symm
          have huW := hmem_W_er u huX hux
          rw [hfA_W u huX hux huW] at hfu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩
        · intro z hz
          have hzw : z.1 ≠ w := fun h => by
            have hgz := (Finset.mem_filter.mp hz).2
            have hz_eq : z = ⟨w, hw_W1⟩ := Subtype.ext h
            rw [hz_eq, hg₁_w] at hgz; exact hUH hgz.symm
          have hzW1 : z.1 ∈ W1 := Finset.mem_coe.mp z.2
          have hzW : z.1 ∈ W_new := Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hzw, hzW1⟩))
          have hzSA : z.1 ∈ S_A := by dsimp only [S_A]; rw [hcomp_Sr]; exact Finset.mem_union.mpr (Or.inr hzW)
          have hzNotX : z.1 ∉ X_new := Finset.disjoint_right.mp hdisj_XW hzW
          have hzx : z.1 ≠ x := fun h => hx_not_W1 (h ▸ hzW1)
          have hz_er : z.1 ∈ W1.erase w := Finset.mem_erase.mpr ⟨hzw, hzW1⟩
          refine ⟨⟨z.1, hzSA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
          rw [hfA_W ⟨z.1, hzSA⟩ hzNotX hzx hz_er]
          exact (Finset.mem_filter.mp hz).2

/-- Helper for `degIn_D_le_two_mul_b` Subcase B: export `x_wit ∈ st.Xset` into `otherAcc`,
producing an equal `s`-coloring `g₁` of `insert x_wit (otherAcc)` with `g₁ w = H`. -/
private lemma degIn_D_build_g1 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r}
    (st : TermState G c₀ iS X)
    (hnear : IsNearColoring G r s c₀ iS iL) (hfail : ¬ EquitablyColorableFin G r)
    (hiS_in : iS ∈ (accClasses G c₀ iS).erase X)
    (hH_in : H ∈ (accClasses G c₀ iS).erase X)
    (par : Fin r → Fin r)
    (hH_avoid : ∀ U ∈ ((accClasses G c₀ iS).erase X).erase H, ReachesIn G c₀ (((accClasses G c₀ iS).erase X).erase H) U iS)
    (hH_par : H ≠ iS → par H ∈ ((accClasses G c₀ iS).erase X).erase H ∧ MoveArc G c₀ H (par H))
    {w x_wit : V} (hwH : w ∈ colorClass c₀ H)
    (hmissZ : ∀ Z ∈ ((accClasses G c₀ iS).erase X).erase H, ¬ Misses G (colorClass c₀ Z) w)
    (hshift_avoidH : ∀ Z ∈ ((accClasses G c₀ iS).erase X).erase H,
      ∃ g : ↥((otherAcc G c₀ iS X \ colorClass c₀ H : Finset V) : Set V) → Fin r,
        IsProper (G.induce ((otherAcc G c₀ iS X \ colorClass c₀ H : Finset V) : Set V)) g ∧
        (∀ u, g u ∈ ((accClasses G c₀ iS).erase X).erase H) ∧
        (Finset.univ.filter (fun u => g u = Z)).card + 1 = s ∧
        (∀ U ∈ ((accClasses G c₀ iS).erase X).erase H, U ≠ Z → (Finset.univ.filter (fun u => g u = U)).card = s) ∧
        (∀ u, g u = Z → u.1 ∈ colorClass c₀ Z))
    {Y_wit : Fin r} (hY_wit : Y_wit ∈ (accClasses G c₀ iS).erase X)
    (hxw_miss : Misses G (colorClass c₀ Y_wit) x_wit)
    (hxw_not_O : x_wit ∉ otherAcc G c₀ iS X) :
    ∃ g₁ : ↥((insert x_wit (otherAcc G c₀ iS X) : Finset V) : Set V) → Fin r,
      IsProper (G.induce ((insert x_wit (otherAcc G c₀ iS X) : Finset V) : Set V)) g₁ ∧
      (∀ u, g₁ u ∈ (accClasses G c₀ iS).erase X) ∧
      (∀ U ∈ (accClasses G c₀ iS).erase X, (Finset.univ.filter (fun u => g₁ u = U)).card = s) ∧
      g₁ ⟨w, Finset.mem_insert.mpr (Or.inr (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hwH).2.symm ▸ hH_in)))⟩ = H ∧
      ∀ u, g₁ u = H → u.1 ∈ insert x_wit (colorClass c₀ H) := by
  let S_set : Finset (Fin r) := (accClasses G c₀ iS).erase X
  let W1 := insert x_wit (otherAcc G c₀ iS X)
  let O_noH := otherAcc G c₀ iS X \ colorClass c₀ H
  have hw_O : w ∈ otherAcc G c₀ iS X := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hwH).2.symm ▸ hH_in)
  have hxw_not_H : x_wit ∉ colorClass c₀ H := fun h => hxw_not_O (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp h).2.symm ▸ hH_in))
  by_cases hYH : Y_wit = H
  · subst Y_wit
    by_cases hHS : H = iS
    · -- `Y_wit = H = iS`: just put `x_wit` directly into `iS` and keep `c₀` on `otherAcc`!
      let g₁ : ↥(W1 : Set V) → Fin r := fun u => if u.1 = x_wit then iS else c₀ u.1
      have hS_card_s : ∀ U ∈ S_set, U ≠ iS → (colorClass c₀ U).card = s := fun U hU hUiS =>
        hnear.2.2.2.2 U hUiS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hU).2))
      refine ⟨g₁, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b' hab heq
        have hab' : G.Adj a.1 b'.1 := hab
        by_cases h1 : a.1 = x_wit <;> by_cases h2 : b'.1 = x_wit
        · exact hab.ne (Subtype.ext (h1.trans h2.symm))
        · simp only [g₁, h1, h2, ↓reduceIte] at heq
          rw [h1] at hab'
          exact hxw_miss b'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHS ▸ heq.symm⟩) hab'
        · simp only [g₁, h1, h2, ↓reduceIte] at heq
          rw [h2] at hab'
          exact hxw_miss a.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHS ▸ heq⟩) hab'.symm
        · simp only [g₁, h1, h2, ↓reduceIte] at heq; exact hnear.2.1 a.1 b'.1 hab heq
      · intro u; simp only [g₁]; split_ifs with h
        · exact hiS_in
        · exact mem_otherAcc_iff.mp ((Finset.mem_insert.mp u.2).resolve_left h)
      · intro U hU
        by_cases hUiS : U = iS
        · subst U
          have hbij : (Finset.univ.filter (fun u : ↥(W1 : Set V) => g₁ u = iS)).card =
              (insert x_wit (colorClass c₀ iS)).card := by
            refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
            · intro u hu; have hgu := (Finset.mem_filter.mp hu).2; simp only [g₁] at hgu
              by_cases h1 : u.1 = x_wit
              · exact Finset.mem_insert.mpr (Or.inl h1)
              · simp only [h1, ↓reduceIte] at hgu
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu⟩))
            · intro y hy; rcases Finset.mem_insert.mp hy with hy1 | hy'
              · exact ⟨⟨y, hy1 ▸ Finset.mem_insert_self _ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g₁, hy1]⟩, rfl⟩
              · have hyO : y ∈ otherAcc G c₀ iS X := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hy').2.symm ▸ hiS_in)
                have hyx : y ≠ x_wit := fun h => hxw_not_O (h ▸ hyO)
                exact ⟨⟨y, Finset.mem_insert.mpr (Or.inr hyO)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g₁, hyx, (Finset.mem_filter.mp hy').2]⟩, rfl⟩
          rw [hbij, Finset.card_insert_of_notMem (hHS ▸ hxw_not_H), hnear.2.2.1]
        · rw [← hS_card_s U hU hUiS]
          refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro u hu; have hgu := (Finset.mem_filter.mp hu).2; simp only [g₁] at hgu
            have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hUiS hgu.symm
            simp only [h1, ↓reduceIte] at hgu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu⟩
          · intro y hy
            have hyO : y ∈ otherAcc G c₀ iS X := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hy).2.symm ▸ hU)
            have hyx : y ≠ x_wit := fun h => hxw_not_O (h ▸ hyO)
            exact ⟨⟨y, Finset.mem_insert.mpr (Or.inr hyO)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g₁, hyx, (Finset.mem_filter.mp hy).2]⟩, rfl⟩
      · have hwxw : w ≠ x_wit := fun h => hxw_not_H (h ▸ hwH)
        simp [g₁, hwxw, (Finset.mem_filter.mp hwH).2, hHS]
      · intro u hgu; simp only [g₁] at hgu
        by_cases h1 : u.1 = x_wit
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · simp only [h1, ↓reduceIte] at hgu
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu⟩))
    · -- `Y_wit = H` and `H ≠ iS`: move witness `w' ∈ H` (`w' ≠ w`!) to `par H`, shift `par H → iS` in `S_set.erase H`, put `x_wit` in `H`!
      obtain ⟨hpar_mem, w', hHp, hcw', hw'_miss⟩ := hH_par hHS
      have hw'_H : w' ∈ colorClass c₀ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw'⟩
      have hw'_ne_w : w' ≠ w := fun h => hmissZ (par H) hpar_mem (h ▸ hw'_miss)
      obtain ⟨g, hg_prop, hg_mem, hg_P, hg_oth, hg_subP⟩ := hshift_avoidH (par H) hpar_mem
      let g₁ : ↥(W1 : Set V) → Fin r := fun u =>
        if u.1 = x_wit then H
        else if u.1 = w' then par H
        else if u.1 ∈ colorClass c₀ H then H
        else if huO : u.1 ∈ O_noH then g ⟨u.1, huO⟩
        else H
      have hmem_O : ∀ u : ↥(W1 : Set V), u.1 ≠ x_wit → u.1 ∉ colorClass c₀ H → u.1 ∈ O_noH := fun u h1 h2 =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp u.2).resolve_left h1, h2⟩
      have hxw_ne_w' : x_wit ≠ w' := fun h => hxw_not_H (h ▸ hw'_H)
      refine ⟨g₁, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b' hab heq
        have htoH : ∀ u : ↥(W1 : Set V), g₁ u = H → u.1 = x_wit ∨ u.1 ∈ (colorClass c₀ H).erase w' := by
          intro u hgu; simp only [g₁] at hgu
          by_cases h1 : u.1 = x_wit
          · exact Or.inl h1
          · simp only [h1, ↓reduceIte] at hgu
            by_cases h2 : u.1 = w'
            · simp only [h2, ↓reduceIte] at hgu; exact False.elim (hHp hgu.symm)
            · simp only [h2, ↓reduceIte] at hgu
              by_cases h3 : u.1 ∈ colorClass c₀ H
              · exact Or.inr (Finset.mem_erase.mpr ⟨h2, h3⟩)
              · have hO := hmem_O u h1 h3
                simp only [h3, ↓reduceIte, hO, ↓reduceDIte] at hgu
                exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hgu)
        have htoP : ∀ u : ↥(W1 : Set V), g₁ u = par H → u.1 = w' ∨ ∃ huO : u.1 ∈ O_noH, g ⟨u.1, huO⟩ = par H := by
          intro u hgu; simp only [g₁] at hgu
          have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hHp hgu
          simp only [h1, ↓reduceIte] at hgu
          by_cases h2 : u.1 = w'
          · exact Or.inl h2
          · simp only [h2, ↓reduceIte] at hgu
            have h3 : u.1 ∉ colorClass c₀ H := fun h => by simp only [h, ↓reduceIte] at hgu; exact hHp hgu
            have hO := hmem_O u h1 h3
            simp only [h3, ↓reduceIte, hO, ↓reduceDIte] at hgu
            exact Or.inr ⟨hO, hgu⟩
        by_cases hcH : g₁ a = H
        · rcases htoH a hcH with ha1 | haH <;> rcases htoH b' (heq.symm.trans hcH) with hb1 | hbH
          · exact hab.ne (Subtype.ext (ha1.trans hb1.symm))
          · have hab' : G.Adj a.1 b'.1 := hab; rw [ha1] at hab'
            exact hxw_miss b'.1 (Finset.mem_erase.mp hbH).2 hab'
          · have hab' : G.Adj a.1 b'.1 := hab; rw [hb1] at hab'
            exact hxw_miss a.1 (Finset.mem_erase.mp haH).2 hab'.symm
          · exact hnear.2.1 a.1 b'.1 hab ((Finset.mem_filter.mp (Finset.mem_erase.mp haH).2).2.trans
              (Finset.mem_filter.mp (Finset.mem_erase.mp hbH).2).2.symm)
        · by_cases hcP : g₁ a = par H
          · rcases htoP a hcP with ha1 | ⟨haO, hga⟩ <;> rcases htoP b' (heq.symm.trans hcP) with hb1 | ⟨hbO, hgb⟩
            · exact hab.ne (Subtype.ext (ha1.trans hb1.symm))
            · have hab' : G.Adj a.1 b'.1 := hab; rw [ha1] at hab'
              exact hw'_miss b'.1 (hg_subP ⟨b'.1, hbO⟩ hgb) hab'
            · have hab' : G.Adj a.1 b'.1 := hab; rw [hb1] at hab'
              exact hw'_miss a.1 (hg_subP ⟨a.1, haO⟩ hga) hab'.symm
            · exact hg_prop ⟨a.1, haO⟩ ⟨b'.1, hbO⟩ hab (hga.trans hgb.symm)
          · have htoO : ∀ u : ↥(W1 : Set V), g₁ u ≠ H → g₁ u ≠ par H → ∃ huO : u.1 ∈ O_noH, g ⟨u.1, huO⟩ = g₁ u := by
              intro u h1 h2; simp only [g₁] at h1 h2 ⊢
              have hu1 : u.1 ≠ x_wit := fun h => h1 (by simp [h])
              have hu2 : u.1 ≠ w' := fun h => h2 (by simp [hxw_ne_w'.symm, h])
              have hu3 : u.1 ∉ colorClass c₀ H := fun h => h1 (by simp [hu1, hu2, h])
              have huO := hmem_O u hu1 hu3
              exact ⟨huO, by simp [hu1, hu2, hu3, huO]⟩
            obtain ⟨haO, hga⟩ := htoO a hcH hcP
            obtain ⟨hbO, hgb⟩ := htoO b' (heq ▸ hcH) (heq ▸ hcP)
            exact hg_prop ⟨a.1, haO⟩ ⟨b'.1, hbO⟩ hab (hga.trans (heq.trans hgb.symm))
      · intro u; simp only [g₁]; split_ifs
        · exact hH_in
        · exact (Finset.mem_erase.mp hpar_mem).2
        · exact hH_in
        · exact (Finset.mem_erase.mp (hg_mem _)).2
        · exact hH_in
      · intro U hU
        by_cases hUH : U = H
        · subst U
          have hbij : (Finset.univ.filter (fun u : ↥(W1 : Set V) => g₁ u = H)).card =
              (insert x_wit ((colorClass c₀ H).erase w')).card := by
            refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
            · intro u hu; have hgu := (Finset.mem_filter.mp hu).2; simp only [g₁] at hgu
              by_cases h1 : u.1 = x_wit
              · exact Finset.mem_insert.mpr (Or.inl h1)
              · simp only [h1, ↓reduceIte] at hgu
                have h2 : u.1 ≠ w' := fun h => by simp only [h, ↓reduceIte] at hgu; exact hHp hgu.symm
                simp only [h2, ↓reduceIte] at hgu
                by_cases h3 : u.1 ∈ colorClass c₀ H
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h2, h3⟩))
                · have hO := hmem_O u h1 h3
                  simp only [h3, ↓reduceIte, hO, ↓reduceDIte] at hgu
                  exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hgu)
            · intro y hy; rcases Finset.mem_insert.mp hy with hy1 | hy'
              · exact ⟨⟨y, hy1 ▸ Finset.mem_insert_self _ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g₁, hy1]⟩, rfl⟩
              · have hyO : y ∈ otherAcc G c₀ iS X := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp (Finset.mem_erase.mp hy').2).2.symm ▸ hH_in)
                have hyx : y ≠ x_wit := fun h => hxw_not_O (h ▸ hyO)
                exact ⟨⟨y, Finset.mem_insert.mpr (Or.inr hyO)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g₁, hyx, (Finset.mem_erase.mp hy').1, (Finset.mem_erase.mp hy').2]⟩, rfl⟩
          rw [hbij, Finset.card_insert_of_notMem (fun h => hxw_not_H (Finset.mem_erase.mp h).2),
            Finset.card_erase_add_one hw'_H]
          exact hnear.2.2.2.2 H hHS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hH_in).2))
        · have hU_er : U ∈ S_set.erase H := Finset.mem_erase.mpr ⟨hUH, hU⟩
          by_cases hUP : U = par H
          · subst U
            have hw'W : w' ∈ W1 := Finset.mem_insert.mpr (Or.inr (mem_otherAcc_iff.mpr (hcw'.symm ▸ hH_in)))
            let w'S : ↥(W1 : Set V) := ⟨w', hw'W⟩
            have hw'_mem : w'S ∈ Finset.univ.filter (fun u : ↥(W1 : Set V) => g₁ u = par H) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g₁, w'S, hxw_ne_w'.symm]⟩
            rw [← Finset.card_erase_add_one hw'_mem]
            have hbij : ((Finset.univ.filter (fun u : ↥(W1 : Set V) => g₁ u = par H)).erase w'S).card =
                (Finset.univ.filter (fun u : ↥(O_noH : Set V) => g u = par H)).card := by
              refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(O_noH : Set V) => z.1) h)) ?_
              · have h2 : u.1 ≠ w' := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
                have hgu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
                simp only [g₁] at hgu
                have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hHp hgu
                have h3 : u.1 ∉ colorClass c₀ H := fun h => by simp only [h1, h2, h, ↓reduceIte] at hgu; exact hHp hgu
                exact hmem_O u h1 h3
              · intro u hu
                have h2 : u.1 ≠ w' := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
                have hgu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
                simp only [g₁] at hgu
                have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hHp hgu
                have h3 : u.1 ∉ colorClass c₀ H := fun h => by simp only [h1, h2, h, ↓reduceIte] at hgu; exact hHp hgu
                have hO := hmem_O u h1 h3
                simp only [h1, h2, h3, ↓reduceIte, hO, ↓reduceDIte] at hgu
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu⟩
              · intro y hy
                have hyO : y.1 ∈ otherAcc G c₀ iS X := (Finset.mem_sdiff.mp y.2).1
                have hyH : y.1 ∉ colorClass c₀ H := (Finset.mem_sdiff.mp y.2).2
                have hy1 : y.1 ≠ x_wit := fun h => hxw_not_O (h ▸ hyO)
                have hy2 : y.1 ≠ w' := fun h => hyH (h ▸ hw'_H)
                refine ⟨⟨y.1, Finset.mem_insert.mpr (Or.inr hyO)⟩,
                  Finset.mem_erase.mpr ⟨fun h => hy2 (congrArg Subtype.val h),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Subtype.ext rfl⟩
                have hyO' : y.1 ∈ O_noH := Finset.mem_coe.mp y.2
                simp only [g₁, hy1, hy2, hyH, hyO', ↓reduceIte, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2
            rw [hbij]; omega
          · rw [← hg_oth U hU_er hUP]
            refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(O_noH : Set V) => z.1) h)) ?_
            · have hgu := (Finset.mem_filter.mp hu).2; simp only [g₁] at hgu
              have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hUH hgu.symm
              have h2 : u.1 ≠ w' := fun h => by simp only [hxw_ne_w'.symm, h, ↓reduceIte] at hgu; exact hUP hgu.symm
              have h3 : u.1 ∉ colorClass c₀ H := fun h => by simp only [h1, h2, h, ↓reduceIte] at hgu; exact hUH hgu.symm
              exact hmem_O u h1 h3
            · intro u hu
              have hgu := (Finset.mem_filter.mp hu).2; simp only [g₁] at hgu
              have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hUH hgu.symm
              have h2 : u.1 ≠ w' := fun h => by simp only [hxw_ne_w'.symm, h, ↓reduceIte] at hgu; exact hUP hgu.symm
              have h3 : u.1 ∉ colorClass c₀ H := fun h => by simp only [h1, h2, h, ↓reduceIte] at hgu; exact hUH hgu.symm
              have hO := hmem_O u h1 h3
              simp only [h1, h2, h3, ↓reduceIte, hO, ↓reduceDIte] at hgu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu⟩
            · intro y hy
              have hyO : y.1 ∈ otherAcc G c₀ iS X := (Finset.mem_sdiff.mp y.2).1
              have hyH : y.1 ∉ colorClass c₀ H := (Finset.mem_sdiff.mp y.2).2
              have hy1 : y.1 ≠ x_wit := fun h => hxw_not_O (h ▸ hyO)
              have hy2 : y.1 ≠ w' := fun h => hyH (h ▸ hw'_H)
              refine ⟨⟨y.1, Finset.mem_insert.mpr (Or.inr hyO)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
              have hyO' : y.1 ∈ O_noH := Finset.mem_coe.mp y.2
              simp only [g₁, hy1, hy2, hyH, hyO', ↓reduceIte, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2
      · have hwxw : w ≠ x_wit := fun h => hxw_not_H (h ▸ hwH)
        simp [g₁, hwxw, hw'_ne_w.symm, hwH]
      · intro u hgu; simp only [g₁] at hgu
        by_cases h1 : u.1 = x_wit
        · exact Finset.mem_insert.mpr (Or.inl h1)
        · simp only [h1, ↓reduceIte] at hgu
          by_cases h2 : u.1 = w'
          · simp only [h2, ↓reduceIte] at hgu; exact False.elim (hHp hgu.symm)
          · simp only [h2, ↓reduceIte] at hgu
            by_cases h3 : u.1 ∈ colorClass c₀ H
            · exact Finset.mem_insert.mpr (Or.inr h3)
            · have hO := hmem_O u h1 h3
              simp only [h3, ↓reduceIte, hO, ↓reduceDIte] at hgu
              exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hgu)
  · -- `Y_wit ≠ H`: shift `Y_wit → iS` in `S_set.erase H` (leaving `H` untouched!) and put `x_wit` in `Y_wit`!
    have hY_er : Y_wit ∈ S_set.erase H := Finset.mem_erase.mpr ⟨hYH, hY_wit⟩
    obtain ⟨g, hg_prop, hg_mem, hg_Y, hg_oth, hg_subY⟩ := hshift_avoidH Y_wit hY_er
    have hHS : H ≠ iS := fun h => by
      subst h; exact (Finset.mem_erase.mp (reachesIn_end_mem (hH_avoid Y_wit hY_er))).1 rfl
    let g₁ : ↥(W1 : Set V) → Fin r := fun u =>
      if u.1 = x_wit then Y_wit
      else if u.1 ∈ colorClass c₀ H then H
      else if huO : u.1 ∈ O_noH then g ⟨u.1, huO⟩
      else H
    have hmem_O : ∀ u : ↥(W1 : Set V), u.1 ≠ x_wit → u.1 ∉ colorClass c₀ H → u.1 ∈ O_noH := fun u h1 h2 =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp u.2).resolve_left h1, h2⟩
    refine ⟨g₁, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b' hab heq
      have htoH : ∀ u : ↥(W1 : Set V), g₁ u = H → u.1 ∈ colorClass c₀ H := by
        intro u hgu; simp only [g₁] at hgu
        have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hYH hgu
        simp only [h1, ↓reduceIte] at hgu
        by_cases h2 : u.1 ∈ colorClass c₀ H
        · exact h2
        · have hO := hmem_O u h1 h2
          simp only [h2, ↓reduceIte, hO, ↓reduceDIte] at hgu
          exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hgu)
      have htoY : ∀ u : ↥(W1 : Set V), g₁ u = Y_wit → u.1 = x_wit ∨ ∃ huO : u.1 ∈ O_noH, g ⟨u.1, huO⟩ = Y_wit := by
        intro u hgu; simp only [g₁] at hgu
        by_cases h1 : u.1 = x_wit
        · exact Or.inl h1
        · simp only [h1, ↓reduceIte] at hgu
          have h2 : u.1 ∉ colorClass c₀ H := fun h => by simp only [h, ↓reduceIte] at hgu; exact hYH hgu.symm
          have hO := hmem_O u h1 h2
          simp only [h2, ↓reduceIte, hO, ↓reduceDIte] at hgu
          exact Or.inr ⟨hO, hgu⟩
      by_cases hcH : g₁ a = H
      · exact hnear.2.1 a.1 b'.1 hab ((Finset.mem_filter.mp (htoH a hcH)).2.trans
          (Finset.mem_filter.mp (htoH b' (heq.symm.trans hcH))).2.symm)
      · by_cases hcY : g₁ a = Y_wit
        · rcases htoY a hcY with ha1 | ⟨haO, hga⟩ <;> rcases htoY b' (heq.symm.trans hcY) with hb1 | ⟨hbO, hgb⟩
          · exact hab.ne (Subtype.ext (ha1.trans hb1.symm))
          · have hab' : G.Adj a.1 b'.1 := hab; rw [ha1] at hab'
            exact hxw_miss b'.1 (hg_subY ⟨b'.1, hbO⟩ hgb) hab'
          · have hab' : G.Adj a.1 b'.1 := hab; rw [hb1] at hab'
            exact hxw_miss a.1 (hg_subY ⟨a.1, haO⟩ hga) hab'.symm
          · exact hg_prop ⟨a.1, haO⟩ ⟨b'.1, hbO⟩ hab (hga.trans hgb.symm)
        · have htoO : ∀ u : ↥(W1 : Set V), g₁ u ≠ H → g₁ u ≠ Y_wit → ∃ huO : u.1 ∈ O_noH, g ⟨u.1, huO⟩ = g₁ u := by
            intro u h1 h2; simp only [g₁] at h1 h2 ⊢
            have hu1 : u.1 ≠ x_wit := fun h => h2 (by simp [h])
            have hu2 : u.1 ∉ colorClass c₀ H := fun h => h1 (by simp [hu1, h])
            have huO := hmem_O u hu1 hu2
            exact ⟨huO, by simp [hu1, hu2, huO]⟩
          obtain ⟨haO, hga⟩ := htoO a hcH hcY
          obtain ⟨hbO, hgb⟩ := htoO b' (heq ▸ hcH) (heq ▸ hcY)
          exact hg_prop ⟨a.1, haO⟩ ⟨b'.1, hbO⟩ hab (hga.trans (heq.trans hgb.symm))
    · intro u; simp only [g₁]; split_ifs
      · exact hY_wit
      · exact hH_in
      · exact (Finset.mem_erase.mp (hg_mem _)).2
      · exact hH_in
    · intro U hU
      by_cases hUH : U = H
      · subst U
        have hbij : (Finset.univ.filter (fun u : ↥(W1 : Set V) => g₁ u = H)).card = (colorClass c₀ H).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro u hu; have hgu := (Finset.mem_filter.mp hu).2; simp only [g₁] at hgu
            have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hYH hgu
            simp only [h1, ↓reduceIte] at hgu
            by_cases h2 : u.1 ∈ colorClass c₀ H
            · exact h2
            · have hO := hmem_O u h1 h2; simp only [h2, ↓reduceIte, hO, ↓reduceDIte] at hgu
              exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hgu)
          · intro y hy
            have hyO : y ∈ otherAcc G c₀ iS X := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hy).2.symm ▸ hH_in)
            have hyx : y ≠ x_wit := fun h => hxw_not_O (h ▸ hyO)
            exact ⟨⟨y, Finset.mem_insert.mpr (Or.inr hyO)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g₁, hyx, hy]⟩, rfl⟩
        rw [hbij]
        exact hnear.2.2.2.2 H hHS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hH_in).2))
      · have hU_er : U ∈ S_set.erase H := Finset.mem_erase.mpr ⟨hUH, hU⟩
        by_cases hUY : U = Y_wit
        · subst U
          let xwS : ↥(W1 : Set V) := ⟨x_wit, Finset.mem_insert_self _ _⟩
          have hxw_mem : xwS ∈ Finset.univ.filter (fun u : ↥(W1 : Set V) => g₁ u = Y_wit) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g₁, xwS]⟩
          rw [← Finset.card_erase_add_one hxw_mem]
          have hbij : ((Finset.univ.filter (fun u : ↥(W1 : Set V) => g₁ u = Y_wit)).erase xwS).card =
              (Finset.univ.filter (fun u : ↥(O_noH : Set V) => g u = Y_wit)).card := by
            refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(O_noH : Set V) => z.1) h)) ?_
            · have h1 : u.1 ≠ x_wit := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
              have hgu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2; simp only [g₁, h1, ↓reduceIte] at hgu
              have h2 : u.1 ∉ colorClass c₀ H := fun h => by simp only [h, ↓reduceIte] at hgu; exact hYH hgu.symm
              exact hmem_O u h1 h2
            · intro u hu
              have h1 : u.1 ≠ x_wit := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
              have hgu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2; simp only [g₁, h1, ↓reduceIte] at hgu
              have h2 : u.1 ∉ colorClass c₀ H := fun h => by simp only [h, ↓reduceIte] at hgu; exact hYH hgu.symm
              have hO := hmem_O u h1 h2
              simp only [h2, ↓reduceIte, hO, ↓reduceDIte] at hgu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu⟩
            · intro y hy
              have hyO : y.1 ∈ otherAcc G c₀ iS X := (Finset.mem_sdiff.mp y.2).1
              have hyH : y.1 ∉ colorClass c₀ H := (Finset.mem_sdiff.mp y.2).2
              have hy1 : y.1 ≠ x_wit := fun h => hxw_not_O (h ▸ hyO)
              refine ⟨⟨y.1, Finset.mem_insert.mpr (Or.inr hyO)⟩,
                Finset.mem_erase.mpr ⟨fun h => hy1 (congrArg Subtype.val h),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Subtype.ext rfl⟩
              have hyO' : y.1 ∈ O_noH := Finset.mem_coe.mp y.2
              simp only [g₁, hy1, hyH, hyO', ↓reduceIte, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2
          rw [hbij]; omega
        · rw [← hg_oth U hU_er hUY]
          refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(O_noH : Set V) => z.1) h)) ?_
          · have hgu := (Finset.mem_filter.mp hu).2; simp only [g₁] at hgu
            have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hUY hgu.symm
            have h2 : u.1 ∉ colorClass c₀ H := fun h => by simp only [h1, h, ↓reduceIte] at hgu; exact hUH hgu.symm
            exact hmem_O u h1 h2
          · intro u hu
            have hgu := (Finset.mem_filter.mp hu).2; simp only [g₁] at hgu
            have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hUY hgu.symm
            have h2 : u.1 ∉ colorClass c₀ H := fun h => by simp only [h1, h, ↓reduceIte] at hgu; exact hUH hgu.symm
            have hO := hmem_O u h1 h2
            simp only [h1, h2, ↓reduceIte, hO, ↓reduceDIte] at hgu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu⟩
          · intro y hy
            have hyO : y.1 ∈ otherAcc G c₀ iS X := (Finset.mem_sdiff.mp y.2).1
            have hyH : y.1 ∉ colorClass c₀ H := (Finset.mem_sdiff.mp y.2).2
            have hy1 : y.1 ≠ x_wit := fun h => hxw_not_O (h ▸ hyO)
            refine ⟨⟨y.1, Finset.mem_insert.mpr (Or.inr hyO)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
            have hyO' : y.1 ∈ O_noH := Finset.mem_coe.mp y.2
            simp only [g₁, hy1, hyH, hyO', ↓reduceIte, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2
    · have hwxw : w ≠ x_wit := fun h => hxw_not_H (h ▸ hwH)
      simp [g₁, hwxw, hwH]
    · intro u hgu; simp only [g₁] at hgu
      have h1 : u.1 ≠ x_wit := fun h => by simp only [h, ↓reduceIte] at hgu; exact hYH hgu
      simp only [h1, ↓reduceIte] at hgu
      by_cases h2 : u.1 ∈ colorClass c₀ H
      · exact Finset.mem_insert.mpr (Or.inr h2)
      · have hO := hmem_O u h1 h2; simp only [h2, ↓reduceIte, hO, ↓reduceDIte] at hgu
        exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hgu)

/-- **Section 6.1 Extreme `2b + 1` Exclusion**: For any deletable solo `v` at `x` (when `b ≥ 2` and
`hmin : IsMinCounterexample r s G`), `degIn G st.D x ≤ 2 * b` ALWAYS holds! -/
theorem degIn_D_le_two_mul_b {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c₀ : V → Fin r} {iS iL X : Fin r}
    (st : TermState G c₀ iS X)
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (htarg : IsTargetClass G c₀ iS X)
    {v x : V} (hv_del : st.IsDeletable v) (hsolo : st.IsSolo v x) :
    degIn G st.D x ≤ 2 * inaccCount G c₀ iS := by
  have hnear := hmax.1
  have hfail := hmin.hfail
  have hore := hmin.hadm.1
  have hXacc := htarg.mem_acc
  have hx_imm : ¬ st.IsLocMovable x := st.solo_immovable hnear hfail htarg hv_del hsolo
  let a := accCount G c₀ iS
  let b := inaccCount G c₀ iS
  have hr : a + b = r := accCount_add_inaccCount G c₀ iS
  have ha_pos : 1 ≤ a := accCount_pos G c₀ iS
  -- `x` meets every `Y ∈ acc₀.erase X` (by immovability!)
  have hx_meets_O : ∀ Y ∈ (accClasses G c₀ iS).erase X, 1 ≤ degIn G (colorClass c₀ Y) x := by
    intro Y hY
    by_cases hXS : X = iS
    · exfalso; rcases htarg with ⟨ha1, _⟩ | ⟨_, hterm⟩
      · have h1 := Finset.card_erase_add_one (mem_accClasses_self G c₀ iS)
        have h2 := Finset.card_pos.mpr ⟨Y, hXS ▸ hY⟩; unfold accCount at ha1; omega
      · exact hterm.2.1 hXS
    · by_contra h0; push Not at h0
      exact hx_imm ⟨hXS, hsolo.2.1, Y, hY,
        (not_meets_iff_misses _ _ _).mp (fun h => by have := (meets_iff_degIn_pos _ _ _).mp h; omega)⟩
  have hx_Acur_eq : degIn G st.Acur x = ∑ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) x := by
    have hX0 : N_in G st.Xset x = ∅ := by
      ext u; simp only [mem_N_in, Finset.notMem_empty, iff_false, not_and]
      intro hxu huX; exact st.hX_indep hsolo.2.1 huX hxu.ne hxu
    have hbi : N_in G st.Acur x = ((accClasses G c₀ iS).erase X).biUnion (fun Y => N_in G (colorClass c₀ Y) x) := by
      ext u; simp only [mem_N_in, Acur, otherAcc, Finset.mem_union,
        Finset.mem_biUnion]
      constructor
      · rintro ⟨hxu, huX | ⟨Y, hY, huY⟩⟩
        · exact False.elim (st.hX_indep hsolo.2.1 huX hxu.ne hxu)
        · exact ⟨Y, hY, hxu, huY⟩
      · rintro ⟨Y, hY, hxu, huY⟩; exact ⟨hxu, Or.inr ⟨Y, hY, huY⟩⟩
    have hdisj : Set.PairwiseDisjoint ((accClasses G c₀ iS).erase X : Set (Fin r))
        (fun Y => N_in G (colorClass c₀ Y) x) := by
      intro Y₁ _ Y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro u h1 h2
      exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans
        (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    unfold degIn; rw [hbi, Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne => hdisj hc₁ hc₂ hne)]
  have hx_Acur_ge : a - 1 ≤ degIn G st.Acur x := by
    rw [hx_Acur_eq]
    calc a - 1 = ((accClasses G c₀ iS).erase X).card := by have := Finset.card_erase_add_one hXacc; dsimp only [a, accCount]; omega
      _ = ∑ _Y ∈ (accClasses G c₀ iS).erase X, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hx_meets_O
  have hdx_eq := st.degIn_Acur_add_degIn_D x
  have hdv_ge : a ≤ G.degree v := by
    have h1 := st.degIn_Acur_ge hXacc hv_del.1
    have h2 := st.degIn_Acur_add_degIn_D v; dsimp only [a] at *; omega
  have hore_xv := hore x v hsolo.adj.symm
  -- Thus `degIn G st.D x ≤ 2 * b + 1`! Assume for contradiction equality `= 2 * b + 1`!
  by_contra hgt
  have hdxD : degIn G st.D x = 2 * b + 1 := by omega
  have hdxA : degIn G st.Acur x = a - 1 := by omega
  have hdx_tot : G.degree x = a + 2 * b := by omega
  -- Tightness for `x` on every `Y ∈ acc₀.erase X`: `degIn (colorClass c₀ Y) x = 1`!
  have hx_O_one : ∀ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) x = 1 := by
    intro Y hY
    have hsum_eq : ∑ Z ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Z) x =
        ∑ _Z ∈ (accClasses G c₀ iS).erase X, 1 := by
      rw [← hx_Acur_eq, hdxA]; simp; have := Finset.card_erase_add_one hXacc; dsimp only [a, accCount]; omega
    exact ((Finset.sum_eq_sum_iff_of_le hx_meets_O).mp hsum_eq.symm Y hY).symm
  -- Tightness for EVERY `u ∈ N_in G st.D x`: `G.degree u = a`, `degIn st.D u = 0`, `st.IsSolo u x`!
  have hu_tight : ∀ u ∈ N_in G st.D x,
      G.degree u = a ∧ degIn G st.D u = 0 ∧ st.IsSolo u x := by
    intro u hu
    have hxu : G.Adj x u := (mem_N_in.mp hu).1
    have huD : u ∈ st.D := (mem_N_in.mp hu).2
    have hduA := st.degIn_Acur_ge hXacc huD
    have hdu_sum := st.degIn_Acur_add_degIn_D u
    have hore_xu := hore x u hxu
    have hdu_a : G.degree u = a := by omega
    have hduD0 : degIn G st.D u = 0 := by omega
    have hduA_eq : degIn G st.Acur u = a := by omega
    -- `degIn st.Xset u = 1` since `degIn st.Xset u + ∑_{Y ≠ X} degIn (colorClass Y) u = a` and each ≥ 1!
    have hu_X1 : degIn G st.Xset u = 1 := by
      have hpart : N_in G st.Acur u =
          N_in G st.Xset u ∪ ((accClasses G c₀ iS).erase X).biUnion (fun Y => N_in G (colorClass c₀ Y) u) := by
        ext z; simp only [mem_N_in, Acur, otherAcc,
          Finset.mem_union, Finset.mem_biUnion]; tauto
      have hdisj1 : Disjoint (N_in G st.Xset u)
          (((accClasses G c₀ iS).erase X).biUnion (fun Y => N_in G (colorClass c₀ Y) u)) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        rcases Finset.mem_biUnion.mp h2 with ⟨Y, hY, hzY⟩
        exact Finset.disjoint_left.mp (st.hX_disj Y hY) (mem_N_in.mp h1).2 (mem_N_in.mp hzY).2
      have hdisj2 : Set.PairwiseDisjoint ((accClasses G c₀ iS).erase X : Set (Fin r))
          (fun Y => N_in G (colorClass c₀ Y) u) := by
        intro Y₁ _ Y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z h1 h2
        exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans
          (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
      have heq : degIn G st.Acur u = degIn G st.Xset u + ∑ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) u := by
        unfold degIn; rw [hpart, Finset.card_union_of_disjoint hdisj1,
          Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne => hdisj2 hc₁ hc₂ hne)]
      have hXpos : 1 ≤ degIn G st.Xset u := (meets_iff_degIn_pos _ _ _).mp (st.D_meets_X huD)
      have hOge : a - 1 ≤ ∑ Y ∈ (accClasses G c₀ iS).erase X, degIn G (colorClass c₀ Y) u := by
        calc a - 1 = ((accClasses G c₀ iS).erase X).card := by have := Finset.card_erase_add_one hXacc; dsimp only [a, accCount]; omega
          _ = ∑ _Y ∈ (accClasses G c₀ iS).erase X, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun Y hY => (meets_iff_degIn_pos _ _ _).mp (st.D_meets_other huD hY))
      omega
    have hx_mem : x ∈ N_in G st.Xset u := mem_N_in.mpr ⟨hxu.symm, hsolo.2.1⟩
    have hNu : N_in G st.Xset u = {x} := Finset.card_eq_one.mp hu_X1 |> fun ⟨z, hz⟩ => by
      rw [hz] at hx_mem; rw [(Finset.mem_singleton.mp hx_mem).symm] at hz; exact hz
    exact ⟨hdu_a, hduD0, huD, hsolo.2.1, hNu⟩
  -- Every `u ∈ N_in G st.D x` is deletable (swap `u` with `v` in `st.D.erase v` since both are isolated in `st.D`!)
  have hu_del : ∀ u ∈ N_in G st.D x, st.IsDeletable u := by
    intro u hu
    have huD : u ∈ st.D := (mem_N_in.mp hu).2
    refine ⟨huD, ?_⟩
    by_cases huv : u = v
    · subst huv; exact hv_del.2
    · -- Swap `v` into `u`'s spot in `fD : (st.D.erase v) → Fin b`!
      rcases hv_del.2 with ⟨fD, hfD_prop, hfD_eq⟩
      have hu_in_Dv : u ∈ st.D.erase v := Finset.mem_erase.mpr ⟨huv, huD⟩
      let j_u := fD ⟨u, hu_in_Dv⟩
      have hv_iso : ∀ y ∈ st.D, ¬ G.Adj v y := fun y hy hvy => by
        have hv0 := (hu_tight v (mem_N_in.mpr ⟨hsolo.adj.symm, hv_del.1⟩)).2.1
        have hmem : y ∈ N_in G st.D v := mem_N_in.mpr ⟨hvy, hy⟩
        have hpos : 0 < (N_in G st.D v).card := Finset.card_pos.mpr ⟨y, hmem⟩
        unfold degIn at hv0; omega
      let eUV : ↥(st.D.erase u : Set V) ≃ (st.D.erase v : Set V) :=
        { toFun := fun y =>
            if hy : y.1 = v then ⟨u, hu_in_Dv⟩
            else ⟨y.1, Finset.mem_erase.mpr ⟨hy, (Finset.mem_erase.mp y.2).2⟩⟩
          invFun := fun y =>
            if hy : y.1 = u then ⟨v, Finset.mem_erase.mpr ⟨Ne.symm huv, hv_del.1⟩⟩
            else ⟨y.1, Finset.mem_erase.mpr ⟨hy, (Finset.mem_erase.mp y.2).2⟩⟩
          left_inv := fun y => by
            apply Subtype.ext; by_cases hy : y.1 = v
            · simp [hy]
            · have hyu : y.1 ≠ u := (Finset.mem_erase.mp y.2).1
              simp [hy, hyu]
          right_inv := fun y => by
            apply Subtype.ext; by_cases hy : y.1 = u
            · simp [hy]
            · have hyv : y.1 ≠ v := (Finset.mem_erase.mp y.2).1
              simp [hy, hyv] }
      let fU : ↥(st.D.erase u : Set V) → Fin b := fun y => fD (eUV y)
      refine ⟨fU, ?_, ?_⟩
      · intro y₁ y₂ hy heq
        by_cases h1 : y₁.1 = v
        · exact hv_iso y₂.1 (Finset.mem_erase.mp y₂.2).2 (h1 ▸ hy)
        · by_cases h2 : y₂.1 = v
          · exact hv_iso y₁.1 (Finset.mem_erase.mp y₁.2).2 (h2 ▸ hy.symm)
          · have h1' : (eUV y₁).1 = y₁.1 := by simp [eUV, h1]
            have h2' : (eUV y₂).1 = y₂.1 := by simp [eUV, h2]
            exact hfD_prop (eUV y₁) (eUV y₂) (by change G.Adj (eUV y₁).1 (eUV y₂).1; rw [h1', h2']; exact hy) heq
      · intro i j
        have hfib : ∀ k : Fin b, (colorClass fU k).card = (colorClass fD k).card := fun k =>
          Finset.card_bij (fun y _ => eUV y)
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
            (fun _ _ _ _ h => eUV.injective h)
            (fun z hz => ⟨eUV.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fU, (Finset.mem_filter.mp hz).2]⟩, eUV.apply_symm_apply z⟩)
        change (colorClass fU i).card ≤ (colorClass fU j).card + 1
        rw [hfib i, hfib j]; exact hfD_eq i j
  -- Now split on `a = 1` vs `1 < a`!
  rcases htarg with ⟨ha1, hXS⟩ | ⟨ha_gt1, hterm⟩
  · -- Case `a = 1`: `K_{1, 2r - 1}` is a forbidden exceptional biclique component of `G`, contradicting `hmin.hadm`!
    have hcard_Nx : (N_in G st.D x).card = 2 * r - 1 := by
      unfold degIn at hdxD; change (N_in G st.D x).card = 2 * b + 1 at hdxD; omega
    let eN : Fin (2 * r - 1) ≃ N_in G st.D x :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_Nx)).symm
    let fStar : completeBipartiteGraph (Fin 1) (Fin (2 * r - 1)) →g G :=
      { toFun := Sum.elim (fun _ => x) (fun j => (eN j).1)
        map_rel' := by
          rintro (i | i) (j | j) h
          · simp at h
          · exact (mem_N_in.mp (eN j).2).1
          · exact (mem_N_in.mp (eN i).2).1.symm
          · simp at h }
    have hfStar_inj : Function.Injective fStar := by
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (Subsingleton.elim i j)
      · exact False.elim ((mem_N_in.mp (eN j).2).1.ne h)
      · exact False.elim ((mem_N_in.mp (eN i).2).1.ne h.symm)
      · exact congrArg Sum.inr (eN.injective (Subtype.ext h))
    have hforb : IsForbiddenComp r (completeBipartiteGraph (Fin 1) (Fin (2 * r - 1))) :=
      Or.inr ⟨1, ⟨0, rfl⟩, le_rfl, by omega, ⟨SimpleGraph.Iso.refl⟩⟩
    obtain ⟨C, hC⟩ := forbidden_subgraph_is_component (by omega : 1 ≤ r) hore hforb fStar hfStar_inj
    exact hmin.hadm.2 C hC
  · -- Case `1 < a`: `IsTerminal G c₀ iS X`, so `X ≠ iS`, `S_set := acc₀.erase X` has `iS ∈ S_set`!
    have hXS : X ≠ iS := hterm.2.1
    let S_set : Finset (Fin r) := (accClasses G c₀ iS).erase X
    have hiS_in : iS ∈ S_set := Finset.mem_erase.mpr ⟨Ne.symm hXS, mem_accClasses_self G c₀ iS⟩
    have hS_reach : ∀ U ∈ S_set, ReachesIn G c₀ S_set U iS := fun U hU =>
      hterm.2.2 U (Finset.mem_erase.mp hU).2 (Finset.mem_erase.mp hU).1
    obtain ⟨par, dist, hdistS, hpar⟩ := exists_inTree hiS_in hS_reach
    -- Choose `H ∈ S_set` (a nonroot leaf if `2 ≤ S_set.card`, else `H = iS`)!
    have hex_H : ∃ H ∈ S_set,
        (∀ U ∈ S_set.erase H, ReachesIn G c₀ (S_set.erase H) U iS) ∧
        (H ≠ iS → par H ∈ S_set.erase H ∧ MoveArc G c₀ H (par H)) := by
      by_cases hcard2 : 2 ≤ S_set.card
      · obtain ⟨H, hH_in, hHS, hleaf⟩ := exists_leaf_of_inTree hcard2 hiS_in
          (fun u hu huS => ⟨(hpar u hu huS).1, (hpar u hu huS).2.2⟩)
        refine ⟨H, hH_in, fun U hU =>
          reachesIn_erase_leaf_of_inTree hdistS hpar hleaf U (Finset.mem_erase.mp hU).2 (Finset.mem_erase.mp hU).1,
          fun hHS' => ⟨Finset.mem_erase.mpr ⟨hleaf H hH_in hHS', (hpar H hH_in hHS').1⟩, (hpar H hH_in hHS').2.1⟩⟩
      · have hS_eq : S_set = {iS} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hiS_in, fun U hU => by
          by_contra hne
          have hc := Finset.card_le_card (show ({iS, U} : Finset (Fin r)) ⊆ S_set from by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hiS_in
            · rw [Finset.mem_singleton.mp hz']; exact hU)
          rw [Finset.card_pair (Ne.symm hne)] at hc; omega⟩
        refine ⟨iS, hiS_in, fun U hU => by rw [hS_eq, Finset.erase_singleton] at hU; simp at hU,
          fun h => False.elim (h rfl)⟩
    rcases hex_H with ⟨H, hH_in, hH_avoid, hH_par⟩
    -- Let `w` be the unique neighbor of `x` in `colorClass c₀ H`!
    have hxH1 : degIn G (colorClass c₀ H) x = 1 := hx_O_one H hH_in
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by unfold degIn at hxH1; omega : 0 < (N_in G (colorClass c₀ H) x).card)
    have hNxH : N_in G (colorClass c₀ H) x = {w} := Finset.card_eq_one.mp hxH1 |> fun ⟨z, hz⟩ => by
      rw [hz] at hw_mem; rw [(Finset.mem_singleton.mp hw_mem).symm] at hz; exact hz
    have hxw : G.Adj x w := (mem_N_in.mp hw_mem).1
    have hwH : w ∈ colorClass c₀ H := (mem_N_in.mp hw_mem).2
    have hdw_le : G.degree w ≤ a := by have := hore x w hxw; omega
    -- Helper: shift a path inside `S_set.erase H` from any `Z ∈ S_set.erase H` to `iS`, returning a proper
    -- coloring `g` of `otherAcc \ colorClass c₀ H` (colors in `S_set.erase H`, `Z` has size `s - 1`, others `s`).
    have hshift_avoidH : ∀ Z ∈ S_set.erase H,
        ∃ g : ↥((otherAcc G c₀ iS X \ colorClass c₀ H : Finset V) : Set V) → Fin r,
          IsProper (G.induce ((otherAcc G c₀ iS X \ colorClass c₀ H : Finset V) : Set V)) g ∧
          (∀ u, g u ∈ S_set.erase H) ∧
          (Finset.univ.filter (fun u => g u = Z)).card + 1 = s ∧
          (∀ U ∈ S_set.erase H, U ≠ Z → (Finset.univ.filter (fun u => g u = U)).card = s) ∧
          (∀ u, g u = Z → u.1 ∈ colorClass c₀ Z) := by
      intro Z hZ
      obtain ⟨p, hnodup, hmem, hhead, hlast, hchain⟩ := exists_simple_path_of_reachesIn (hH_avoid Z hZ)
      have hZacc : Z ∈ accClasses G c₀ iS := (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2
      have hZL : Z ≠ iL := fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hZacc)
      obtain ⟨c₁, hc₁_near, hc₁_subZ, hc₁_out, hc₁_moved, _⟩ :=
        shift_nearColoring hnear hZL hnodup hhead hlast hchain
      have hstay : ∀ y : V, y ∈ otherAcc G c₀ iS X \ colorClass c₀ H ↔ c₁ y ∈ S_set.erase H := by
        intro y
        have hLHS : y ∈ otherAcc G c₀ iS X \ colorClass c₀ H ↔ c₀ y ∈ S_set.erase H := by
          simp only [Finset.mem_sdiff, mem_otherAcc_iff, colorClass, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_erase, S_set]; tauto
        rw [hLHS]
        by_cases hchg : c₁ y = c₀ y
        · rw [hchg]
        · have hm := hc₁_moved y hchg; exact ⟨fun _ => hmem _ hm.2, fun _ => hmem _ hm.1⟩
      let g : ↥((otherAcc G c₀ iS X \ colorClass c₀ H : Finset V) : Set V) → Fin r := fun u => c₁ u.1
      have hcard_g : ∀ U ∈ S_set.erase H,
          (Finset.univ.filter (fun u => g u = U)).card = (colorClass c₁ U).card := fun U hU =>
        Finset.card_bij (fun u _ => u.1)
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (hstay y).mpr ((Finset.mem_filter.mp hy).2.symm ▸ hU)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
      refine ⟨g, fun u₁ u₂ hu => hc₁_near.2.1 u₁.1 u₂.1 hu, fun u => (hstay u.1).mp u.2, ?_, ?_, ?_⟩
      · rw [hcard_g Z hZ]; exact hc₁_near.2.2.1
      · intro U hU hUZ; rw [hcard_g U hU]
        have hUacc := (Finset.mem_erase.mp (Finset.mem_erase.mp hU).2).2
        exact hc₁_near.2.2.2.2 U hUZ (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hUacc))
      · intro u hu; exact hc₁_subZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    -- Subcase A: `w` misses some `Z ∈ S_set.erase H`!
    by_cases hmissZ : ∃ Z ∈ S_set.erase H, Misses G (colorClass c₀ Z) w
    · rcases hmissZ with ⟨Z, hZ, hw_missZ⟩
      obtain ⟨g, hg_prop, hg_mem, hg_Z, hg_oth, hg_subZ⟩ := hshift_avoidH Z hZ
      -- Move `w` into `Z`, `x` into `H` (replacing `w`), `v` into `st.Xset.erase x`, and balance `st.D.erase v`!
      have hcard_rem : (st.D.erase v).card = b * s := by
        have h1 := Finset.card_erase_add_one hv_del.1; have h2 := st.card_D hnear hfail hXacc; dsimp only [b]; omega
      let S_A := Finset.univ \ st.D.erase v
      let O_noH := otherAcc G c₀ iS X \ colorClass c₀ H
      have hcomp_A : S_A = insert v (st.Xset ∪ (colorClass c₀ H ∪ O_noH)) := by
        ext y; simp only [S_A, O_noH, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_union, D, Acur]
        by_cases hyv : y = v
        · subst hyv; simp
        · by_cases hyH : y ∈ colorClass c₀ H
          · have hyO : y ∈ otherAcc G c₀ iS X := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hyH).2.symm ▸ hH_in)
            simp [hyv, hyH, hyO]
          · simp [hyv, hyH]; tauto
      have hw_not_X : w ∉ st.Xset := Finset.disjoint_right.mp (st.hX_disj H hH_in) hwH
      have hx_not_H : x ∉ colorClass c₀ H := Finset.disjoint_left.mp (st.hX_disj H hH_in) hsolo.2.1
      have hv_not_X : v ∉ st.Xset := (st.mem_D_iff.mp hv_del.1).1
      have hv_not_O : v ∉ otherAcc G c₀ iS X := fun hO => (Finset.mem_sdiff.mp hv_del.1).2 (Finset.mem_union.mpr (Or.inr hO))
      have hv_not_H : v ∉ colorClass c₀ H := fun hH => hv_not_O (mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hH).2.symm ▸ hH_in))
      let fA : ↥(S_A : Set V) → Fin r := fun u =>
        if u.1 = w then Z
        else if u.1 = x then H
        else if u.1 ∈ colorClass c₀ H then H
        else if huO : u.1 ∈ O_noH then g ⟨u.1, huO⟩
        else X
      have hXH : X ≠ H := (Finset.mem_erase.mp hH_in).1.symm
      have hZH : Z ≠ H := (Finset.mem_erase.mp hZ).1
      have hZX : Z ≠ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).1
      have hwx : w ≠ x := hxw.ne.symm
      have hdisj_X_O : Disjoint st.Xset (otherAcc G c₀ iS X) := st.disj_Xset_otherAcc
      have hmem_X_or_v : ∀ u : ↥(S_A : Set V), u.1 ≠ w → u.1 ≠ x → u.1 ∉ colorClass c₀ H → u.1 ∉ O_noH →
          u.1 = v ∨ u.1 ∈ st.Xset.erase x := by
        intro u huw hux huH huO
        let v₀ : V := u.1
        have hu2 : v₀ ∈ S_A := Finset.mem_coe.mp u.2; rw [hcomp_A] at hu2
        rcases Finset.mem_insert.mp hu2 with h1 | h2
        · exact Or.inl h1
        · rcases Finset.mem_union.mp h2 with h3 | h4
          · exact Or.inr (Finset.mem_erase.mpr ⟨hux, h3⟩)
          · rcases Finset.mem_union.mp h4 with h5 | h6
            · exact False.elim (huH h5)
            · exact False.elim (huO h6)
      apply hfail
      refine equal_coloring_of_split hcard_rem hv_del.2 fA ?_ ?_ ?_
      · intro a b' hab heq
        -- Case split cleanly on the color `fA a = fA b'`!
        have hfa_Z : ∀ u : ↥(S_A : Set V), fA u = Z → u.1 = w ∨ (∃ huO : u.1 ∈ O_noH, g ⟨u.1, huO⟩ = Z) := by
          intro u hfu; simp only [fA] at hfu
          by_cases huw : u.1 = w
          · exact Or.inl huw
          · simp only [huw, ↓reduceIte] at hfu
            by_cases hux : u.1 = x
            · simp only [hux, ↓reduceIte] at hfu; exact False.elim (hZH hfu.symm)
            · simp only [hux, ↓reduceIte] at hfu
              by_cases huH : u.1 ∈ colorClass c₀ H
              · simp only [huH, ↓reduceIte] at hfu; exact False.elim (hZH hfu.symm)
              · simp only [huH, ↓reduceIte] at hfu
                by_cases huO : u.1 ∈ O_noH
                · simp only [huO, ↓reduceDIte] at hfu; exact Or.inr ⟨huO, hfu⟩
                · simp only [huO, ↓reduceDIte] at hfu; exact False.elim (hZX hfu.symm)
        have hfa_H : ∀ u : ↥(S_A : Set V), fA u = H → u.1 = x ∨ u.1 ∈ (colorClass c₀ H).erase w := by
          intro u hfu; simp only [fA] at hfu
          by_cases huw : u.1 = w
          · simp only [huw, ↓reduceIte] at hfu; exact False.elim (hZH hfu)
          · simp only [huw, ↓reduceIte] at hfu
            by_cases hux : u.1 = x
            · exact Or.inl hux
            · simp only [hux, ↓reduceIte] at hfu
              by_cases huH : u.1 ∈ colorClass c₀ H
              · exact Or.inr (Finset.mem_erase.mpr ⟨huw, huH⟩)
              · simp only [huH, ↓reduceIte] at hfu
                by_cases huO : u.1 ∈ O_noH
                · simp only [huO, ↓reduceDIte] at hfu; exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hfu)
                · simp only [huO, ↓reduceDIte] at hfu; exact False.elim (hXH hfu)
        have hfa_X : ∀ u : ↥(S_A : Set V), fA u = X → u.1 = v ∨ u.1 ∈ st.Xset.erase x := by
          intro u hfu; simp only [fA] at hfu
          have huw : u.1 ≠ w := fun h => by simp only [h, ↓reduceIte] at hfu; exact hZX hfu
          simp only [huw, ↓reduceIte] at hfu
          have hux : u.1 ≠ x := fun h => by simp only [h, ↓reduceIte] at hfu; exact hXH hfu.symm
          simp only [hux, ↓reduceIte] at hfu
          have huH : u.1 ∉ colorClass c₀ H := fun h => by simp only [h, ↓reduceIte] at hfu; exact hXH hfu.symm
          simp only [huH, ↓reduceIte] at hfu
          have huO : u.1 ∉ O_noH := fun h => by
            simp only [h, ↓reduceDIte] at hfu; exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hg_mem _)).2).1 hfu
          exact hmem_X_or_v u huw hux huH huO
        by_cases hcZ : fA a = Z
        · rcases hfa_Z a hcZ with ha1 | ⟨haO, hga⟩ <;> rcases hfa_Z b' (heq.symm.trans hcZ) with hb1 | ⟨hbO, hgb⟩
          · exact hab.ne (Subtype.ext (ha1.trans hb1.symm))
          · have hG : G.Adj a.1 b'.1 := hab; rw [ha1] at hG; exact hw_missZ b'.1 (hg_subZ ⟨b'.1, hbO⟩ hgb) hG
          · have hG : G.Adj b'.1 a.1 := hab.symm; rw [hb1] at hG; exact hw_missZ a.1 (hg_subZ ⟨a.1, haO⟩ hga) hG
          · exact hg_prop ⟨a.1, haO⟩ ⟨b'.1, hbO⟩ hab (hga.trans hgb.symm)
        · by_cases hcH : fA a = H
          · rcases hfa_H a hcH with ha1 | haH <;> rcases hfa_H b' (heq.symm.trans hcH) with hb1 | hbH
            · exact hab.ne (Subtype.ext (ha1.trans hb1.symm))
            · have hmem : b'.1 ∈ N_in G (colorClass c₀ H) x :=
                mem_N_in.mpr ⟨ha1 ▸ hab, (Finset.mem_erase.mp hbH).2⟩
              rw [hNxH, Finset.mem_singleton] at hmem; exact (Finset.mem_erase.mp hbH).1 hmem
            · have hmem : a.1 ∈ N_in G (colorClass c₀ H) x :=
                mem_N_in.mpr ⟨hb1 ▸ hab.symm, (Finset.mem_erase.mp haH).2⟩
              rw [hNxH, Finset.mem_singleton] at hmem; exact (Finset.mem_erase.mp haH).1 hmem
            · exact hnear.2.1 a.1 b'.1 hab ((Finset.mem_filter.mp (Finset.mem_erase.mp haH).2).2.trans
                (Finset.mem_filter.mp (Finset.mem_erase.mp hbH).2).2.symm)
          · by_cases hcX : fA a = X
            · rcases hfa_X a hcX with ha1 | haX <;> rcases hfa_X b' (heq.symm.trans hcX) with hb1 | hbX
              · exact hab.ne (Subtype.ext (ha1.trans hb1.symm))
              · have hG : G.Adj a.1 b'.1 := hab; rw [ha1] at hG; exact hsolo.misses_erase b'.1 hbX hG
              · have hG : G.Adj b'.1 a.1 := hab.symm; rw [hb1] at hG; exact hsolo.misses_erase a.1 haX hG
              · exact st.hX_indep (Finset.mem_erase.mp haX).2 (Finset.mem_erase.mp hbX).2 (fun h => hab.ne (Subtype.ext h)) hab
            · -- Both `a, b' ∈ O_noH`!
              have htoO : ∀ u : ↥(S_A : Set V), fA u ≠ Z → fA u ≠ H → fA u ≠ X →
                  ∃ huO : u.1 ∈ O_noH, g ⟨u.1, huO⟩ = fA u := by
                intro u h1 h2 h3; simp only [fA] at h1 h2 h3 ⊢
                have huw : u.1 ≠ w := fun h => h1 (by simp [h])
                have hux : u.1 ≠ x := fun h => h2 (by simp [h, hwx.symm])
                have huH : u.1 ∉ colorClass c₀ H := fun h => h2 (by simp [huw, hux, h])
                have huO : u.1 ∈ O_noH := by by_contra h; exact h3 (by simp [huw, hux, huH, h])
                exact ⟨huO, by simp [huw, hux, huH, huO]⟩
              obtain ⟨haO, hga⟩ := htoO a hcZ hcH hcX
              obtain ⟨hbO, hgb⟩ := htoO b' (heq ▸ hcZ) (heq ▸ hcH) (heq ▸ hcX)
              exact hg_prop ⟨a.1, haO⟩ ⟨b'.1, hbO⟩ hab (hga.trans (heq.trans hgb.symm))
      · intro u; simp only [fA]; split_ifs
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).2
        · exact (Finset.mem_erase.mp hH_in).2
        · exact (Finset.mem_erase.mp hH_in).2
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hg_mem _)).2).2
        · exact hXacc
      · intro U hU
        by_cases hUX : U = X
        · subst U
          have hbij : (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = X)).card =
              (insert v (st.Xset.erase x)).card := by
            refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
            · intro u hu
              have hfu := (Finset.mem_filter.mp hu).2; simp only [fA] at hfu
              have huw : u.1 ≠ w := fun h => by simp only [h, ↓reduceIte] at hfu; exact hZX hfu
              simp only [huw, ↓reduceIte] at hfu
              have hux : u.1 ≠ x := fun h => by simp only [h, ↓reduceIte] at hfu; exact hXH hfu.symm
              simp only [hux, ↓reduceIte] at hfu
              have huH : u.1 ∉ colorClass c₀ H := fun h => by simp only [h, ↓reduceIte] at hfu; exact hXH hfu.symm
              simp only [huH, ↓reduceIte] at hfu
              have huO : u.1 ∉ O_noH := fun h => by
                simp only [h, ↓reduceDIte] at hfu; exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hg_mem _)).2).1 hfu
              rcases hmem_X_or_v u huw hux huH huO with h1 | h2
              · exact Finset.mem_insert.mpr (Or.inl h1)
              · exact Finset.mem_insert.mpr (Or.inr h2)
            · intro y hy
              have hySA : y ∈ S_A := by
                rw [hcomp_A]; rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mp hy').2)))
              have hyw : y ≠ w := by
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact fun h => hv_not_H (h ▸ hwH)
                · exact fun h => hw_not_X (h ▸ (Finset.mem_erase.mp hy').2)
              have hyx : y ≠ x := by
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact fun h => hv_not_X (h ▸ hsolo.2.1)
                · exact (Finset.mem_erase.mp hy').1
              have hyH : y ∉ colorClass c₀ H := by
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact hv_not_H
                · exact Finset.disjoint_left.mp (st.hX_disj H hH_in) (Finset.mem_erase.mp hy').2
              have hyO : y ∉ O_noH := by
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact fun h => hv_not_O (Finset.mem_sdiff.mp h).1
                · exact fun h => Finset.disjoint_left.mp hdisj_X_O (Finset.mem_erase.mp hy').2 (Finset.mem_sdiff.mp h).1
              exact ⟨⟨y, hySA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, hyw, hyx, hyH, hyO]⟩, rfl⟩
          change (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = X)).card = s
          rw [hbij, Finset.card_insert_of_notMem (fun h => hv_not_X (Finset.mem_erase.mp h).2),
            Finset.card_erase_add_one hsolo.2.1, st.hX_card]
          exact hnear.2.2.2.2 X hXS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ hXacc))
        · by_cases hUH : U = H
          · subst U
            have hHS : H ≠ iS := by
              intro h
              have h2 := hH_avoid Z hZ
              rw [h] at h2
              exact (Finset.mem_erase.mp (reachesIn_end_mem h2)).1 rfl
            have hbij : (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = H)).card =
                (insert x ((colorClass c₀ H).erase w)).card := by
              refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
              · intro u hu
                have hfu := (Finset.mem_filter.mp hu).2; simp only [fA] at hfu
                have huw : u.1 ≠ w := fun h => by simp only [h, ↓reduceIte] at hfu; exact hZH hfu
                simp only [huw, ↓reduceIte] at hfu
                by_cases hux : u.1 = x
                · exact Finset.mem_insert.mpr (Or.inl hux)
                · simp only [hux, ↓reduceIte] at hfu
                  by_cases huH : u.1 ∈ colorClass c₀ H
                  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨huw, huH⟩))
                  · simp only [huH, ↓reduceIte] at hfu
                    by_cases huO : u.1 ∈ O_noH
                    · simp only [huO, ↓reduceDIte] at hfu; exact False.elim ((Finset.mem_erase.mp (hg_mem _)).1 hfu)
                    · simp only [huO, ↓reduceDIte] at hfu; exact False.elim (hXH hfu)
              · intro y hy
                have hySA : y ∈ S_A := by
                  rw [hcomp_A]; rcases Finset.mem_insert.mp hy with rfl | hy'
                  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hsolo.2.1)))
                  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mp hy').2)))))
                have hyw : y ≠ w := by
                  rcases Finset.mem_insert.mp hy with rfl | hy'
                  · exact hwx.symm
                  · exact (Finset.mem_erase.mp hy').1
                refine ⟨⟨y, hySA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · simp [fA, hwx.symm]
                · simp [fA, hyw, (Finset.mem_erase.mp hy').2]
            change (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = H)).card = s
            rw [hbij, Finset.card_insert_of_notMem (fun h => hx_not_H (Finset.mem_erase.mp h).2),
              Finset.card_erase_add_one hwH]
            exact hnear.2.2.2.2 H hHS (fun h => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses hnear hfail)).2 (h ▸ (Finset.mem_erase.mp hH_in).2))
          · have hU_er : U ∈ S_set.erase H := Finset.mem_erase.mpr ⟨hUH, Finset.mem_erase.mpr ⟨hUX, hU⟩⟩
            by_cases hUZ : U = Z
            · subst U
              have hwSA : w ∈ S_A := by
                rw [hcomp_A]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hwH)))))
              let wS : ↥(S_A : Set V) := ⟨w, hwSA⟩
              have hw_mem' : wS ∈ Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = Z) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fA, wS]⟩
              change (Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = Z)).card = s
              rw [← Finset.card_erase_add_one hw_mem']
              have hbij : ((Finset.univ.filter (fun u : ↥(S_A : Set V) => fA u = Z)).erase wS).card =
                  (Finset.univ.filter (fun u : ↥(O_noH : Set V) => g u = Z)).card := by
                refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(O_noH : Set V) => z.1) h)) ?_
                · have huw : u.1 ≠ w := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
                  have hfu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
                  simp only [fA, huw, ↓reduceIte] at hfu
                  have hux : u.1 ≠ x := fun h => by simp only [h, ↓reduceIte] at hfu; exact hZH hfu.symm
                  simp only [hux, ↓reduceIte] at hfu
                  have huH : u.1 ∉ colorClass c₀ H := fun h => by simp only [h, ↓reduceIte] at hfu; exact hZH hfu.symm
                  simp only [huH, ↓reduceIte] at hfu
                  change u.1 ∈ O_noH; by_contra huO; simp only [huO, ↓reduceDIte] at hfu; exact hZX hfu.symm
                · intro u hu
                  have huw : u.1 ≠ w := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
                  have hfu := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
                  simp only [fA, huw, ↓reduceIte] at hfu
                  have hux : u.1 ≠ x := fun h => by simp only [h, ↓reduceIte] at hfu; exact hZH hfu.symm
                  simp only [hux, ↓reduceIte] at hfu
                  have huH : u.1 ∉ colorClass c₀ H := fun h => by simp only [h, ↓reduceIte] at hfu; exact hZH hfu.symm
                  simp only [huH, ↓reduceIte] at hfu
                  have huO : u.1 ∈ O_noH := by by_contra h; simp only [h, ↓reduceDIte] at hfu; exact hZX hfu.symm
                  simp only [huO, ↓reduceDIte] at hfu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩
                · intro y hy
                  have hySA : y.1 ∈ S_A := by
                    rw [hcomp_A]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr y.2)))))
                  have hyH : y.1 ∉ colorClass c₀ H := (Finset.mem_sdiff.mp y.2).2
                  have hyw : y.1 ≠ w := fun h => hyH (h ▸ hwH)
                  have hyx : y.1 ≠ x := fun h => Finset.disjoint_left.mp hdisj_X_O (h ▸ hsolo.2.1) (Finset.mem_sdiff.mp y.2).1
                  refine ⟨⟨y.1, hySA⟩, Finset.mem_erase.mpr ⟨fun h => hyw (congrArg Subtype.val h),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Subtype.ext rfl⟩
                  have hyO' : y.1 ∈ O_noH := Finset.mem_coe.mp y.2
                  simp only [fA, hyw, hyx, hyH, hyO', ↓reduceIte, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2
              rw [hbij]; omega
            · rw [← hg_oth U hU_er hUZ]
              refine Finset.card_bij (fun u hu => ⟨u.1, ?_⟩) ?_ (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥(O_noH : Set V) => z.1) h)) ?_
              · have hfu := (Finset.mem_filter.mp hu).2; simp only [fA] at hfu
                have huw : u.1 ≠ w := fun h => by simp only [h, ↓reduceIte] at hfu; exact hUZ hfu.symm
                simp only [huw, ↓reduceIte] at hfu
                have hux : u.1 ≠ x := fun h => by simp only [h, ↓reduceIte] at hfu; exact hUH hfu.symm
                simp only [hux, ↓reduceIte] at hfu
                have huH : u.1 ∉ colorClass c₀ H := fun h => by simp only [h, ↓reduceIte] at hfu; exact hUH hfu.symm
                simp only [huH, ↓reduceIte] at hfu
                change u.1 ∈ O_noH; by_contra huO; simp only [huO, ↓reduceDIte] at hfu; exact hUX hfu.symm
              · intro u hu
                have hfu := (Finset.mem_filter.mp hu).2; simp only [fA] at hfu
                have huw : u.1 ≠ w := fun h => by simp only [h, ↓reduceIte] at hfu; exact hUZ hfu.symm
                simp only [huw, ↓reduceIte] at hfu
                have hux : u.1 ≠ x := fun h => by simp only [h, ↓reduceIte] at hfu; exact hUH hfu.symm
                simp only [hux, ↓reduceIte] at hfu
                have huH : u.1 ∉ colorClass c₀ H := fun h => by simp only [h, ↓reduceIte] at hfu; exact hUH hfu.symm
                simp only [huH, ↓reduceIte] at hfu
                have huO : u.1 ∈ O_noH := by by_contra h; simp only [h, ↓reduceDIte] at hfu; exact hUX hfu.symm
                simp only [huO, ↓reduceDIte] at hfu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩
              · intro y hy
                have hySA : y.1 ∈ S_A := by
                  rw [hcomp_A]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr y.2)))))
                have hyH : y.1 ∉ colorClass c₀ H := (Finset.mem_sdiff.mp y.2).2
                have hyw : y.1 ≠ w := fun h => hyH (h ▸ hwH)
                have hyx : y.1 ≠ x := fun h => Finset.disjoint_left.mp hdisj_X_O (h ▸ hsolo.2.1) (Finset.mem_sdiff.mp y.2).1
                refine ⟨⟨y.1, hySA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
                have hyO' : y.1 ∈ O_noH := Finset.mem_coe.mp y.2
                simp only [fA, hyw, hyx, hyH, hyO', ↓reduceIte, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2
    -- Subcase B: `w` meets every `Z ∈ S_set.erase H`, so `degIn st.Xset w + degIn st.D w ≤ 2`!
    push Not at hmissZ
    have hw_meets_O : ∀ Z ∈ S_set.erase H, 1 ≤ degIn G (colorClass c₀ Z) w := fun Z hZ =>
      (meets_iff_degIn_pos _ _ _).mp ((not_not.mp (mt (not_meets_iff_misses _ _ _).mp (hmissZ Z hZ))))
    have hw_deg_sum : degIn G st.Xset w + degIn G st.D w ≤ 2 := by
      let O_noH := otherAcc G c₀ iS X \ colorClass c₀ H
      have hOnH_ge : a - 2 ≤ degIn G O_noH w := by
        have hbi : N_in G O_noH w = (S_set.erase H).biUnion (fun Z => N_in G (colorClass c₀ Z) w) := by
          ext y; simp only [mem_N_in, O_noH, Finset.mem_sdiff,
            mem_otherAcc_iff, colorClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase, S_set]
          constructor
          · rintro ⟨hwy, hO, hnotH⟩; exact ⟨c₀ y, ⟨hnotH, hO⟩, hwy, rfl⟩
          · rintro ⟨Z, ⟨hZH, hZ⟩, hwy, hcy⟩; exact ⟨hwy, hcy ▸ hZ, hcy ▸ hZH⟩
        have hdisj : Set.PairwiseDisjoint (S_set.erase H : Set (Fin r)) (fun Z => N_in G (colorClass c₀ Z) w) := by
          intro Z₁ _ Z₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro y h1 h2
          exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans
            (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
        unfold degIn; rw [hbi, Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne => hdisj hc₁ hc₂ hne)]
        calc a - 2 = (S_set.erase H).card := by
              have h1 := Finset.card_erase_add_one hXacc
              have h2 := Finset.card_erase_add_one hH_in; dsimp only [a, accCount, S_set] at *; omega
          _ = ∑ _Z ∈ S_set.erase H, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum hw_meets_O
      have hdisj_XO : Disjoint (N_in G st.Xset w) (N_in G O_noH w) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact Finset.disjoint_left.mp st.disj_Xset_otherAcc (mem_N_in.mp h1).2
          (Finset.mem_sdiff.mp (mem_N_in.mp h2).2).1
      have hdisj_XD : Disjoint (N_in G st.Xset w) (N_in G st.D w) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact (st.mem_D_iff.mp (mem_N_in.mp h2).2).1 (mem_N_in.mp h1).2
      have hdisj_OD : Disjoint (N_in G O_noH w) (N_in G st.D w) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact (Finset.mem_sdiff.mp (mem_N_in.mp h2).2).2
          (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp (mem_N_in.mp h1).2).1))
      have hsub : N_in G st.Xset w ∪ (N_in G O_noH w ∪ N_in G st.D w) ⊆ G.neighborFinset w := by
        intro y hy; rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_union.mp hy with h1 | h2
        · exact (mem_N_in.mp h1).1
        · rcases Finset.mem_union.mp h2 with h3 | h4
          · exact (mem_N_in.mp h3).1
          · exact (mem_N_in.mp h4).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_XO, hdisj_XD⟩),
        Finset.card_union_of_disjoint hdisj_OD, SimpleGraph.card_neighborFinset_eq_degree] at hc
      unfold degIn at hOnH_ge ⊢; omega
    -- Export `x_wit ∈ st.Xset` along the tree to produce a proper coloring `g₁` of `insert x_wit (otherAcc)`
    -- using colors in `S_set`, where every `U ∈ S_set` has size `s`, `g₁ w = H`, and
    -- `∀ y, g₁ y = H → y ∈ insert x_wit (colorClass c₀ H)`!
    obtain ⟨x_wit, hx_wit, Y_wit, hY_wit, hxw_miss⟩ := st.h_wit hXS
    have hxw_ne_x : x_wit ≠ x := fun h => hx_imm ⟨hXS, hsolo.2.1, Y_wit, hY_wit, h ▸ hxw_miss⟩
    have hxw_not_O : x_wit ∉ otherAcc G c₀ iS X := Finset.disjoint_left.mp st.disj_Xset_otherAcc hx_wit
    have hex_g1 := degIn_D_build_g1 st hnear hfail hiS_in hH_in par hH_avoid hH_par hwH hmissZ hshift_avoidH hY_wit hxw_miss hxw_not_O
    rcases hex_g1 with ⟨g₁, hg₁_prop, hg₁_mem, hg₁_card, hg₁_w, hg₁_H⟩
    -- Notice `x` misses every `y ∈ insert x_wit (colorClass c₀ H) \ {w}` (since `x, x_wit ∈ Xset` and `N_in H x = {w}`)!
    have hx_miss_g1H : ∀ u : ↥((insert x_wit (otherAcc G c₀ iS X) : Finset V) : Set V),
        g₁ u = H → u.1 ≠ w → ¬ G.Adj x u.1 := by
      intro u hgu huw hxu
      rcases Finset.mem_insert.mp (hg₁_H u hgu) with h1 | h2
      · exact st.hX_indep hsolo.2.1 hx_wit (h1 ▸ hxu).ne (h1 ▸ hxu)
      · have hmem : u.1 ∈ N_in G (colorClass c₀ H) x := mem_N_in.mpr ⟨hxu, h2⟩
        rw [hNxH, Finset.mem_singleton] at hmem; exact huw hmem
    let hfinish_B := degIn_D_finish_B st hnear hfail hXacc hXS hH_in hsolo hwH hx_wit hxw_ne_x
      g₁ hg₁_prop hg₁_mem hg₁_card hg₁_w hx_miss_g1H
    -- Split Subcase B into B1 (`degIn st.Xset w = 1`, `degIn st.D w ≤ 1`) and B2 (`degIn st.D w = 0`)!
    have hw_X_ge1 : 1 ≤ degIn G st.Xset w :=
      Finset.card_pos.mpr ⟨x, mem_N_in.mpr ⟨hxw.symm, hsolo.2.1⟩⟩
    by_cases hwX1 : degIn G st.Xset w = 1
    · -- Subcase B1: `N_in G st.Xset w = {x}` and `degIn G st.D w ≤ 1`!
      have hwD_le1 : degIn G st.D w ≤ 1 := by omega
      have hNwX : N_in G st.Xset w = {x} := Finset.card_eq_one.mp hwX1 |> fun ⟨z, hz⟩ => by
        have hx' : x ∈ N_in G st.Xset w := mem_N_in.mpr ⟨hxw.symm, hsolo.2.1⟩
        rw [hz] at hx'; rw [(Finset.mem_singleton.mp hx').symm] at hz; exact hz
      -- Pick `u ∈ N_in G st.D x` missing `w` (possible since `2b + 1 ≥ 5 > 1 ≥ degIn st.D w`)!
      have hex_u : ∃ u ∈ N_in G st.D x, ¬ G.Adj w u := by
        by_contra hno; push Not at hno
        have hsub : N_in G st.D x ⊆ N_in G st.D w := fun y hy =>
          mem_N_in.mpr ⟨hno y hy, (mem_N_in.mp hy).2⟩
        have hc := Finset.card_le_card hsub; unfold degIn at hdxD hwD_le1; omega
      rcases hex_u with ⟨u, hu_Nx, hwu_nadj⟩
      have hu_t := hu_tight u hu_Nx
      have hu_d := hu_del u hu_Nx
      have huD : u ∈ st.D := hu_t.2.2.1
      have hcard_Su : (st.D.erase u).card = b * s := by
        have h1 := Finset.card_erase_add_one huD; have h2 := st.card_D hnear hfail hXacc; dsimp only [b]; omega
      have hw_not_X : w ∉ st.Xset := Finset.disjoint_right.mp (st.hX_disj H hH_in) hwH
      have hu_not_X : u ∉ st.Xset := (st.mem_D_iff.mp huD).1
      have hu_not_O : u ∉ otherAcc G c₀ iS X := fun hO => (Finset.mem_sdiff.mp huD).2 (Finset.mem_union.mpr (Or.inr hO))
      have hw_O : w ∈ otherAcc G c₀ iS X := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hwH).2.symm ▸ hH_in)
      exact hfinish_B w u (st.D.erase u) (fun h => hu_not_O (h ▸ hw_O)) hwu_nadj
        (fun y hy hwy => by
          have hy' : y ∈ N_in G st.Xset w := mem_N_in.mpr ⟨hwy, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2⟩
          rw [hNwX, Finset.mem_singleton] at hy'; exact (Finset.mem_erase.mp hy).1 hy')
        (fun y hy huy => hu_t.2.2.misses_erase y (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2⟩) huy)
        (by simp)
        (fun h => by
          rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp h).1 with h1 | h2
          · exact hu_not_X (h1 ▸ hx_wit)
          · exact hu_not_O h2)
        (fun h => hw_not_X (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
        (fun h => hu_not_X (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
        hxw.ne.symm (fun h => hu_not_X (h ▸ hsolo.2.1))
        hcard_Su hu_d.2 (by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_union,
            Finset.mem_insert, D, Acur]
          by_cases hyu : y = u
          · subst y; simp
          · by_cases hyw : y = w
            · subst y; simp [hw_O]
            · by_cases hyx : y = x
              · subst y; simp [hsolo.2.1]
              · by_cases hyxw : y = x_wit
                · subst y; simp [hx_wit, hyu, hyw]
                · by_cases h1 : y ∈ st.Xset <;> by_cases h2 : y ∈ otherAcc G c₀ iS X <;>
                    simp [hyu, hyw, hyx, hyxw, h1, h2])
    · -- Subcase B2: `degIn st.D w = 0` (`Misses G st.D w`)!
      have hwD0 : degIn G st.D w = 0 := by omega
      have hw_missD : Misses G st.D w := fun y hy hyw => by
        have hpos : 0 < (N_in G st.D w).card := Finset.card_pos.mpr ⟨y, mem_N_in.mpr ⟨hyw, hy⟩⟩
        unfold degIn at hwD0; omega
      -- Pick a second neighbor `u ∈ (N_in G st.D x).erase v` (since `2b + 1 ≥ 5 ≥ 2`)!
      have hv_in_Nx : v ∈ N_in G st.D x := mem_N_in.mpr ⟨hsolo.adj.symm, hv_del.1⟩
      have hex_u : ∃ u ∈ (N_in G st.D x).erase v, True := by
        have h1 := Finset.card_erase_add_one hv_in_Nx
        unfold degIn at hdxD
        rcases Finset.card_pos.mp (by omega : 0 < ((N_in G st.D x).erase v).card) with ⟨u, hu⟩
        exact ⟨u, hu, trivial⟩
      rcases hex_u with ⟨u, hu_er, _⟩
      have huv : u ≠ v := (Finset.mem_erase.mp hu_er).1
      have hu_Nx : u ∈ N_in G st.D x := (Finset.mem_erase.mp hu_er).2
      have hu_t := hu_tight u hu_Nx
      have huD : u ∈ st.D := hu_t.2.2.1
      have huv_nadj : ¬ G.Adj v u := fun hvu => by
        have hpos : 0 < (N_in G st.D u).card := Finset.card_pos.mpr ⟨v, mem_N_in.mpr ⟨hvu.symm, hv_del.1⟩⟩
        have h0 := hu_t.2.1; unfold degIn at h0; omega
      -- Replace `u` by `w` in the balanced `b`-coloring of `st.D.erase v`!
      let S_rem := insert w ((st.D.erase v).erase u)
      have hw_O : w ∈ otherAcc G c₀ iS X := mem_otherAcc_iff.mpr ((Finset.mem_filter.mp hwH).2.symm ▸ hH_in)
      have hw_not_D : w ∉ st.D := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inr hw_O))
      have hu_in_Dv : u ∈ st.D.erase v := Finset.mem_erase.mpr ⟨huv, huD⟩
      have hcard_Sr : S_rem.card = b * s := by
        rw [Finset.card_insert_of_notMem (fun h => hw_not_D (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2),
          Finset.card_erase_add_one hu_in_Dv]
        have h1 := Finset.card_erase_add_one hv_del.1; have h2 := st.card_D hnear hfail hXacc; dsimp only [b]; omega
      have hbal_Sr : EquitablyColorableFin (G.induce (S_rem : Set V)) b := by
        rcases hv_del.2 with ⟨fD, hfD_prop, hfD_eq⟩
        let eWU : ↥(S_rem : Set V) ≃ (st.D.erase v : Set V) :=
          { toFun := fun y =>
              if hy : y.1 = w then ⟨u, hu_in_Dv⟩
              else ⟨y.1, (Finset.mem_erase.mp ((Finset.mem_insert.mp y.2).resolve_left hy)).2⟩
            invFun := fun y =>
              if hy : y.1 = u then ⟨w, Finset.mem_insert_self _ _⟩
              else ⟨y.1, Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hy, y.2⟩))⟩
            left_inv := fun y => by
              apply Subtype.ext; by_cases hy : y.1 = w
              · simp [hy]
              · have hyu : y.1 ≠ u := (Finset.mem_erase.mp ((Finset.mem_insert.mp y.2).resolve_left hy)).1
                simp [hy, hyu]
            right_inv := fun y => by
              apply Subtype.ext; by_cases hy : y.1 = u
              · simp [hy]
              · have hyw : y.1 ≠ w := fun h => hw_not_D (h ▸ (Finset.mem_erase.mp y.2).2)
                simp [hy, hyw] }
        refine ⟨fun y => fD (eWU y), ?_, ?_⟩
        · intro y₁ y₂ hy heq
          by_cases h1 : y₁.1 = w
          · have hy2 : y₂.1 ∈ st.D := (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_insert.mp y₂.2).resolve_left (fun h => hy.ne (Subtype.ext (h1.trans h.symm))))).2).2
            have hy' : G.Adj y₁.1 y₂.1 := hy; rw [h1] at hy'
            exact hw_missD y₂.1 hy2 hy'
          · by_cases h2 : y₂.1 = w
            · have hy1 : y₁.1 ∈ st.D := (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_insert.mp y₁.2).resolve_left h1)).2).2
              have hy' : G.Adj y₁.1 y₂.1 := hy; rw [h2] at hy'
              exact hw_missD y₁.1 hy1 hy'.symm
            · have h1' : (eWU y₁).1 = y₁.1 := by simp [eWU, h1]
              have h2' : (eWU y₂).1 = y₂.1 := by simp [eWU, h2]
              exact hfD_prop (eWU y₁) (eWU y₂) (by change G.Adj (eWU y₁).1 (eWU y₂).1; rw [h1', h2']; exact hy) heq
        · intro i j
          have hfib : ∀ k : Fin b, (colorClass (fun y => fD (eWU y)) k).card = (colorClass fD k).card := fun k =>
            Finset.card_bij (fun y _ => eWU y)
              (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
              (fun _ _ _ _ h => eWU.injective h)
              (fun z hz => ⟨eWU.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hz).2]⟩, eWU.apply_symm_apply z⟩)
          change (colorClass (fun y => fD (eWU y)) i).card ≤ (colorClass (fun y => fD (eWU y)) j).card + 1
          rw [hfib i, hfib j]; exact hfD_eq i j
      have hv_not_X : v ∉ st.Xset := (st.mem_D_iff.mp hv_del.1).1
      have hv_not_O : v ∉ otherAcc G c₀ iS X := fun hO => (Finset.mem_sdiff.mp hv_del.1).2 (Finset.mem_union.mpr (Or.inr hO))
      have hu_not_X : u ∉ st.Xset := (st.mem_D_iff.mp huD).1
      have hu_not_O : u ∉ otherAcc G c₀ iS X := fun hO => (Finset.mem_sdiff.mp huD).2 (Finset.mem_union.mpr (Or.inr hO))
      exact hfinish_B v u S_rem (Ne.symm huv) huv_nadj
        (fun y hy hvy => hsolo.misses_erase y (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2⟩) hvy)
        (fun y hy huy => hu_t.2.2.misses_erase y (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2⟩) huy)
        (fun h => by rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp h).1 with h1 | h2
                     · exact hv_not_X (h1 ▸ hx_wit)
                     · exact hv_not_O h2)
        (fun h => by rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp h).1 with h1 | h2
                     · exact hu_not_X (h1 ▸ hx_wit)
                     · exact hu_not_O h2)
        (fun h => hv_not_X (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
        (fun h => hu_not_X (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
        (fun h => hv_not_X (h ▸ hsolo.2.1))
        (fun h => hu_not_X (h ▸ hsolo.2.1))
        hcard_Sr hbal_Sr (by
          ext y; simp only [S_rem, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_union,
            Finset.mem_insert, D, Acur]
          by_cases hyw : y = w
          · subst y; simp only [hw_O, or_true, not_true_eq_false, true_or]
            have hw_not_X : w ∉ st.Xset := Finset.disjoint_right.mp (st.hX_disj H hH_in) hwH
            refine ⟨False.elim, fun h => ?_⟩
            rcases h with (h1 | h2 | ⟨_, _, h3⟩) | h4 | ⟨h5, _⟩
            · exact hv_not_O (h1 ▸ hw_O)
            · exact hu_not_O (h2 ▸ hw_O)
            · exact hw_not_X h3
            · exact hxw.ne.symm h4
            · exact h5 rfl
          · by_cases hyv : y = v
            · subst y; simp [hyw]
            · by_cases hyu : y = u
              · subst y; simp [hyw, huv]
              · by_cases hyx : y = x
                · subst y; simp [hsolo.2.1, hyw, hyv, hyu]
                · by_cases hyxw : y = x_wit
                  · subst y; simp [hx_wit, hyw, hyv, hyu]
                  · by_cases h1 : y ∈ st.Xset <;> by_cases h2 : y ∈ otherAcc G c₀ iS X <;>
                      simp [hyw, hyv, hyu, hyx, hyxw, h1, h2])

/-- Helper: degree of `u ∈ C.supp` inside the connected component `C` of `G[st.D]` equals `degIn G st.D u.1`. -/
lemma degIn_D_eq_degree_comp (st : TermState G c₀ iS X)
    (C : (G.induce (st.D : Set V)).ConnectedComponent)
    {u : ↥(st.D : Set V)} (hu : u ∈ C.supp) :
    degIn G st.D u.1 = ((G.induce (st.D : Set V)).induce C.supp).degree ⟨u, hu⟩ := by
  let HD := G.induce (st.D : Set V)
  have h1 : HD.degree u = (HD.induce C.supp).degree ⟨u, hu⟩ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun y hy => ⟨y, by
        have hadj : HD.Adj u y := (HD.mem_neighborFinset u y).mp hy
        rw [ConnectedComponent.mem_supp_iff] at hu ⊢
        exact (ConnectedComponent.eq.mpr hadj.reachable).symm.trans hu⟩)
      (fun y hy => ((HD.induce C.supp).mem_neighborFinset ⟨u, hu⟩ _).mpr ((HD.mem_neighborFinset u y).mp hy))
      (fun _ _ _ _ h => congrArg (fun z : C.supp => z.1) h)
      (fun z hz => ⟨z.1, (HD.mem_neighborFinset u z.1).mpr (((HD.induce C.supp).mem_neighborFinset ⟨u, hu⟩ z).mp hz),
        Subtype.ext rfl⟩)
  have h2 : HD.degree u = degIn G st.D u.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; unfold degIn
    refine Finset.card_bij (fun y _ => y.1)
      (fun y hy => mem_N_in.mpr ⟨(HD.mem_neighborFinset u y).mp hy, y.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (mem_N_in.mp hy).2⟩, (HD.mem_neighborFinset u _).mpr (mem_N_in.mp hy).1, rfl⟩)
  rw [← h2, h1]

/-- Every vertex on a `b`-hard component of `G[st.D]` is REGULAR (`IsRegular G r u`), sees `st.Xset`
once (hence is a solo at its unique neighbor in `st.Xset`!), and has `degIn G st.D u = b`. -/
lemma hardComp_in_D_props (st : TermState G c₀ iS X)
    (hore : HasOreDegreeLe G (2 * r)) (hb2 : 2 ≤ inaccCount G c₀ iS)
    (hXacc : X ∈ accClasses G c₀ iS)
    (C : (G.induce (st.D : Set V)).ConnectedComponent)
    (hC : IsHardComp (inaccCount G c₀ iS) ((G.induce (st.D : Set V)).induce C.supp))
    {u : ↥(st.D : Set V)} (hu : u ∈ C.supp) :
    IsRegular G r u.1 ∧ degIn G st.D u.1 = inaccCount G c₀ iS ∧
    degIn G st.Xset u.1 = 1 ∧ ∃ x ∈ st.Xset, st.IsSolo u.1 x := by
  let b := inaccCount G c₀ iS
  have hduC : ((G.induce (st.D : Set V)).induce C.supp).degree ⟨u, hu⟩ = b :=
    hardComp_degree hC ⟨u, hu⟩
  have hdu_eq : degIn G st.D u.1 = b := (st.degIn_D_eq_degree_comp C hu).trans hduC
  have hne : (((G.induce (st.D : Set V)).induce C.supp).neighborFinset ⟨u, hu⟩).Nonempty :=
    Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hduC]; omega)
  rcases hne with ⟨v, hv⟩
  have huv : G.Adj u.1 v.1.1 := (((G.induce (st.D : Set V)).induce C.supp).mem_neighborFinset ⟨u, hu⟩ v).mp hv
  have hdv_eq : degIn G st.D v.1.1 = b := (st.degIn_D_eq_degree_comp C v.2).trans (hardComp_degree hC v)
  have htight := (st.ore_D_tight hore hXacc u.2 v.1.2 huv (by omega)).1
  have hr := accCount_add_inaccCount G c₀ iS
  have hreg : IsRegular G r u.1 := by unfold IsRegular; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp htight.1
  have hx_mem : x ∈ N_in G st.Xset u.1 := by rw [hx]; exact Finset.mem_singleton_self x
  exact ⟨hreg, hdu_eq, htight.1, x, (mem_N_in.mp hx_mem).2, u.2, (mem_N_in.mp hx_mem).2, hx⟩

/-- Every vertex on an exceptional biclique component of `G[st.D]` sees `st.Xset` once (is a solo!),
and has prescribed internal degree `degIn G st.D u = G.degree u - a` (in particular, vertices on
the `n`-shore of `K_{m, n}` with `m ≤ b` are NONLARGE: `G.degree u = a + m ≤ r`!). -/
lemma exceptionalBiclique_in_D_props (st : TermState G c₀ iS X)
    (hore : HasOreDegreeLe G (2 * r)) (hb2 : 2 ≤ inaccCount G c₀ iS)
    (hXacc : X ∈ accClasses G c₀ iS)
    (C : (G.induce (st.D : Set V)).ConnectedComponent)
    {m : ℕ} (_hodd : Odd m) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * inaccCount G c₀ iS - 1)
    (φ : ((G.induce (st.D : Set V)).induce C.supp) ≃g
      completeBipartiteGraph (Fin m) (Fin (2 * inaccCount G c₀ iS - m)))
    {u : ↥(st.D : Set V)} (hu : u ∈ C.supp) :
    degIn G st.Xset u.1 = 1 ∧
    (∃ x ∈ st.Xset, st.IsSolo u.1 x) ∧
    degIn G st.D u.1 + accCount G c₀ iS = G.degree u.1 ∧
    (match φ ⟨u, hu⟩ with
      | .inl _ => degIn G st.D u.1 = 2 * inaccCount G c₀ iS - m
      | .inr _ => degIn G st.D u.1 = m) := by
  let b := inaccCount G c₀ iS
  have hdeg_C : ∀ z : C.supp, degIn G st.D z.1.1 = ((G.induce (st.D : Set V)).induce C.supp).degree z :=
    fun z => st.degIn_D_eq_degree_comp C z.2
  have hmatch : match φ ⟨u, hu⟩ with
      | .inl _ => degIn G st.D u.1 = 2 * b - m
      | .inr _ => degIn G st.D u.1 = m := by
    rw [hdeg_C ⟨u, hu⟩, ← φ.degree_eq ⟨u, hu⟩]
    cases hφ : φ ⟨u, hu⟩ with
    | inl i => exact degree_completeBipartiteGraph_inl m (2 * b - m) i
    | inr j => exact degree_completeBipartiteGraph_inr m (2 * b - m) j
  have hex_v : ∃ v : C.supp, G.Adj u.1 v.1.1 ∧ degIn G st.D u.1 + degIn G st.D v.1.1 = 2 * b := by
    cases hφ : φ ⟨u, hu⟩ with
    | inl i =>
      let v : C.supp := φ.symm (.inr ⟨0, by omega⟩)
      have huv : ((G.induce (st.D : Set V)).induce C.supp).Adj ⟨u, hu⟩ v :=
        φ.map_adj_iff.mp (by rw [hφ, RelIso.apply_symm_apply]; simp)
      have hdv : degIn G st.D v.1.1 = m := by
        rw [hdeg_C v, ← φ.degree_eq v]; dsimp only [v]; rw [RelIso.apply_symm_apply]; exact degree_completeBipartiteGraph_inr m (2 * b - m) _
      have hdu : degIn G st.D u.1 = 2 * b - m := by rw [hφ] at hmatch; exact hmatch
      exact ⟨v, huv, by omega⟩
    | inr j =>
      let v : C.supp := φ.symm (.inl ⟨0, by omega⟩)
      have huv : ((G.induce (st.D : Set V)).induce C.supp).Adj ⟨u, hu⟩ v :=
        φ.map_adj_iff.mp (by rw [hφ, RelIso.apply_symm_apply]; simp)
      have hdv : degIn G st.D v.1.1 = 2 * b - m := by
        rw [hdeg_C v, ← φ.degree_eq v]; dsimp only [v]; rw [RelIso.apply_symm_apply]; exact degree_completeBipartiteGraph_inl m (2 * b - m) _
      have hdu : degIn G st.D u.1 = m := by rw [hφ] at hmatch; exact hmatch
      exact ⟨v, huv, by omega⟩
  rcases hex_v with ⟨v, huv, hsum⟩
  have htight := (st.ore_D_tight hore hXacc u.2 v.1.2 huv hsum).1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp htight.1
  have hx_mem : x ∈ N_in G st.Xset u.1 := by rw [hx]; exact Finset.mem_singleton_self x
  exact ⟨htight.1, ⟨x, (mem_N_in.mp hx_mem).2, u.2, (mem_N_in.mp hx_mem).2, hx⟩,
    htight.2.2, hmatch⟩

/-- If `st` has NO hard component in `G[st.D]` and `2 ≤ b < r`, then `G[st.D]` BALANCES! -/
theorem balance_D_of_no_hardComp {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {c₀ : V → Fin r} {iS iL X : Fin r}
    (st : TermState G c₀ iS X)
    (hmin : IsMinCounterexample r s G) (hnear : IsNearColoring G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (hXacc : X ∈ accClasses G c₀ iS)
    (hno : ∀ C : (G.induce (st.D : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (st.D : Set V)).induce C.supp)) :
    EquitablyColorableFin (G.induce (st.D : Set V)) (inaccCount G c₀ iS) := by
  let b := inaccCount G c₀ iS
  have hbr : b < r := by
    have := accCount_pos G c₀ iS; have := accCount_add_inaccCount G c₀ iS; omega
  have horeD := st.ore_D hmin.hadm.1 hXacc
  have hndvd : ¬ b ∣ Fintype.card ↥(st.D : Set V) := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    rw [st.card_D hnear hmin.hfail hXacc]
    intro ⟨t, ht⟩
    have hmod := congrArg (· % b) ht
    rw [Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt (by omega : 1 < b)] at hmod
    omega
  exact balance_nondivisible hmin (G.induce (st.D : Set V)) hb2 hbr horeD
    (no_hard_obstruction_of_no_hardComp hb2 horeD hno) hndvd

end TermState

end TerminalStateAndSolo

end KKOre
