module

public import KKOre.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-
Copyright (c) 2026 Qian Peng, Peiwei Wu. All rights reserved.
Released under the Apache License v2.0 as described in the file LICENSE.
-/

/-!
# Kostochka–Nakprasit Vertex Extension Lemma (`[KN05]` Theorem 2)

This module proves `kn_vertex_extension`:
1. Hop-reachability from `(x, c₀)` among states missing one vertex color assignment;
2. When no state wins directly, every vertex reachable from `x` has degree `r`, neighborhood
   induced-`P₃`-freeness, and the `{v, q}` separation property;
3. Pure graph-theoretic contradiction on `r`-regular `K_{r+1}`-free connected graphs with `3 ≤ r`,
   induced-`P₃`-free neighborhoods, and `{v, q}` separation via minimal `1`/`2`-cuts.
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate
open KKOre

namespace KKOre.KNExtension

section ExtensionState

open Classical

private structure KNState {V : Type*} [Fintype V] (G : SimpleGraph V) (r s : ℕ) (i₀ : Fin r) where
  u : V
  c : V → Fin r
  proper : ∀ a b, a ≠ u → b ≠ u → G.Adj a b → c a ≠ c b
  size_i₀ : (Finset.univ.filter (fun v => v ≠ u ∧ c v = i₀)).card + 1 = s
  size_other : ∀ j : Fin r, j ≠ i₀ → (Finset.univ.filter (fun v => v ≠ u ∧ c v = j)).card = s

private def KNWin {V : Type*} [Fintype V] {G : SimpleGraph V} {r s : ℕ} {i₀ : Fin r}
    (st : KNState G r s i₀) : Prop :=
  ∃ j : Fin r, ∀ w, w ≠ st.u → G.Adj st.u w → st.c w ≠ j

private lemma outcome_of_knWin {V : Type*} [Fintype V] {G : SimpleGraph V} {r s : ℕ} {i₀ : Fin r}
    (st : KNState G r s i₀) (hwin : KNWin st) :
    EquitablyColorableFin G r ∨ ∃ c iS iL, IsNearColoring G r s c iS iL := by
  rcases hwin with ⟨j, hj⟩
  let c' : V → Fin r := Function.update st.c st.u j
  have hc'_prop : ∀ a b, G.Adj a b → c' a ≠ c' b := by
    intro a b hab
    by_cases ha : a = st.u
    · subst ha
      have hb : b ≠ st.u := hab.ne.symm
      simpa [c', hb] using (hj b hb hab).symm
    · by_cases hb : b = st.u
      · subst hb
        simpa [c', ha] using hj a ha hab.symm
      · simpa [c', ha, hb] using st.proper a b ha hb hab
  have hcard_j : (Finset.univ.filter (fun v => c' v = j)).card =
      (Finset.univ.filter (fun v => v ≠ st.u ∧ st.c v = j)).card + 1 := by
    let S := Finset.univ.filter (fun v => v ≠ st.u ∧ st.c v = j)
    have hnot : st.u ∉ S := by simp [S]
    have heq : Finset.univ.filter (fun v => c' v = j) = insert st.u S := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S, c']
      by_cases hv : v = st.u
      · subst hv; simp
      · simp [hv]
    rw [heq, Finset.card_insert_of_notMem hnot]
  have hcard_ne : ∀ k : Fin r, k ≠ j →
      (Finset.univ.filter (fun v => c' v = k)).card =
      (Finset.univ.filter (fun v => v ≠ st.u ∧ st.c v = k)).card := by
    intro k hkj
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c']
    by_cases hv : v = st.u
    · subst hv; simp [hkj.symm]
    · simp [hv]
  by_cases hji : j = i₀
  · subst hji
    left
    refine ⟨c', hc'_prop, ?_⟩
    have hall : ∀ k : Fin r, (Finset.univ.filter (fun v => c' v = k)).card = s := by
      intro k
      by_cases hk : k = j
      · subst hk; rw [hcard_j, st.size_i₀]
      · rw [hcard_ne k hk, st.size_other k hk]
    intro a b
    rw [hall a, hall b]
    omega
  · right
    refine ⟨c', i₀, j, Ne.symm hji, hc'_prop, ?_, ?_, ?_⟩
    · simp only [colorClass]; rw [hcard_ne i₀ (Ne.symm hji)]; exact st.size_i₀
    · simp only [colorClass]; rw [hcard_j, st.size_other j hji]
    · intro k hki hkj
      simp only [colorClass]; rw [hcard_ne k hkj]
      exact st.size_other k hki

private lemma degree_and_unique_color_of_not_win {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ} {i₀ : Fin r}
    (hdeg : G.maxDegree ≤ r) (st : KNState G r s i₀) (hnwin : ¬ KNWin st) :
    G.degree st.u = r ∧ ∀ j : Fin r, ∃! w, G.Adj st.u w ∧ st.c w = j := by
  have hex : ∀ j : Fin r, ∃ w : G.neighborSet st.u, st.c w.1 = j := by
    intro j
    by_contra hnone
    apply hnwin
    refine ⟨j, fun w _ hadj hcw => hnone ⟨⟨w, hadj⟩, hcw⟩⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro j₁ j₂ hff
    have h1 := hf j₁
    have h2 := hf j₂
    rw [hff] at h1
    exact h1.symm.trans h2
  have hle_deg : r ≤ G.degree st.u := by
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] at hcard
    exact hcard
  have hdeg_le : G.degree st.u ≤ r := (G.degree_le_maxDegree st.u).trans hdeg
  have hdeg_eq : G.degree st.u = r := le_antisymm hdeg_le hle_deg
  have hcard_eq : Fintype.card (Fin r) = Fintype.card (G.neighborSet st.u) := by
    rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree, hdeg_eq]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
  refine ⟨hdeg_eq, fun j => ?_⟩
  refine ⟨(f j).1, ⟨(f j).2, hf j⟩, ?_⟩
  rintro w ⟨hadjw, hcw⟩
  obtain ⟨k, hk⟩ := hbij.surjective ⟨w, hadjw⟩
  have hkj : k = j := by
    have := hf k
    rw [hk] at this
    exact this.symm.trans hcw
  subst hkj
  exact congrArg Subtype.val hk.symm

private lemma knHop_card {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r)
    {u z : V} (hne : u ≠ z) (k : Fin r) :
    (Finset.univ.filter (fun v => v ≠ z ∧ Function.update c u (c z) v = k)).card =
    (Finset.univ.filter (fun v => v ≠ u ∧ c v = k)).card := by
  let c' := Function.update c u (c z)
  let e : {v : V // v ≠ z ∧ c' v = k} ≃ {v : V // v ≠ u ∧ c v = k} :=
    { toFun := fun ⟨v, hvz, hcv⟩ =>
        if hvu : v = u then
          ⟨z, hne.symm, by simpa [c', hvu] using hcv⟩
        else
          ⟨v, hvu, by simpa [c', hvu] using hcv⟩
      invFun := fun ⟨v, hvu, hcv⟩ =>
        if hvz : v = z then
          ⟨u, hne, by subst hvz; simp [c', hcv]⟩
        else
          ⟨v, hvz, by simp [c', hvu, hcv]⟩
      left_inv := fun ⟨v, hvz, hcv⟩ => by
        by_cases hvu : v = u
        · subst hvu; simp
        · simp [hvz, hvu]
      right_inv := fun ⟨v, hvu, hcv⟩ => by
        by_cases hvz : v = z
        · subst hvz; simp
        · simp [hvu, hvz] }
  rw [← Fintype.card_subtype (fun v => v ≠ z ∧ c' v = k),
    ← Fintype.card_subtype (fun v => v ≠ u ∧ c v = k)]
  exact Fintype.card_congr e

private noncomputable def knHop {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {i₀ : Fin r} (hdeg : G.maxDegree ≤ r)
    (st : KNState G r s i₀) (hnwin : ¬ KNWin st) (z : V) (hadj : G.Adj st.u z) :
    KNState G r s i₀ :=
  let huniq := (degree_and_unique_color_of_not_win hdeg st hnwin).2 (st.c z)
  let c' : V → Fin r := Function.update st.c st.u (st.c z)
  { u := z
    c := c'
    proper := by
      intro a b ha hb hab
      by_cases hau : a = st.u
      · subst hau
        have hbz : b ≠ z := hb
        have hbu : b ≠ st.u := hab.ne.symm
        simp only [c', Function.update_self, Function.update_of_ne hbu]
        intro hcb
        exact hbz (huniq.unique ⟨hab, hcb.symm⟩ ⟨hadj, rfl⟩)
      · by_cases hbu : b = st.u
        · subst hbu
          have haz : a ≠ z := ha
          simp only [c', Function.update_of_ne hau, Function.update_self]
          intro hca
          exact haz (huniq.unique ⟨hab.symm, hca⟩ ⟨hadj, rfl⟩)
        · simpa [c', hau, hbu] using st.proper a b hau hbu hab
    size_i₀ := by
      rw [knHop_card st.c hadj.ne i₀]
      exact st.size_i₀
    size_other := fun k hk => by
      rw [knHop_card st.c hadj.ne k]
      exact st.size_other k hk }

private inductive KNReachable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {i₀ : Fin r} (hdeg : G.maxDegree ≤ r) :
    KNState G r s i₀ → KNState G r s i₀ → Prop
  | refl (st : KNState G r s i₀) : KNReachable hdeg st st
  | step {st₁ st₂ : KNState G r s i₀} (hreach : KNReachable hdeg st₁ st₂)
      (hnwin : ¬ KNWin st₂) (z : V) (hadj : G.Adj st₂.u z) :
      KNReachable hdeg st₁ (knHop hdeg st₂ hnwin z hadj)

private lemma state_of_walk_aux {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {i₀ : Fin r} (hdeg : G.maxDegree ≤ r)
    (hno : ∀ st' : KNState G r s i₀, ¬ KNWin st')
    {st₀ : KNState G r s i₀} {a b : V} (p : G.Walk a b) :
    ∀ st : KNState G r s i₀, KNReachable hdeg st₀ st → st.u = a →
      ∃ st' : KNState G r s i₀, KNReachable hdeg st₀ st' ∧ st'.u = b := by
  induction p with
  | nil =>
    intro st hreach hu
    exact ⟨st, hreach, hu⟩
  | @cons a m b ham p ih =>
    intro st hreach hu
    have hadj : G.Adj st.u m := hu ▸ ham
    exact ih (knHop hdeg st (hno st) m hadj) (.step hreach (hno st) m hadj) rfl

private lemma state_of_walk {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {i₀ : Fin r} (hdeg : G.maxDegree ≤ r)
    (hno : ∀ st' : KNState G r s i₀, ¬ KNWin st')
    (st₀ : KNState G r s i₀) {y : V} (p : G.Walk st₀.u y) :
    ∃ st : KNState G r s i₀, KNReachable hdeg st₀ st ∧ st.u = y :=
  state_of_walk_aux hdeg hno p st₀ (.refl st₀) rfl

private lemma no_induced_P3_of_not_win {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ} {i₀ : Fin r}
    (hdeg : G.maxDegree ≤ r) (hno : ∀ st' : KNState G r s i₀, ¬ KNWin st')
    (st : KNState G r s i₀) {y z_a z_c z_b : V} (hy : st.u = y)
    (hya : G.Adj y z_a) (hyc : G.Adj y z_c) (hyb : G.Adj y z_b)
    (hac : G.Adj z_a z_c) (hcb : G.Adj z_c z_b) (hnab : ¬ G.Adj z_a z_b) (hne_ab : z_a ≠ z_b) :
    False := by
  subst hy
  let a := st.c z_a
  let b := st.c z_b
  let cc := st.c z_c
  have ha_ne_c : a ≠ cc :=
    st.proper z_a z_c hya.ne.symm hyc.ne.symm hac
  have hb_ne_c : b ≠ cc :=
    st.proper z_b z_c hyb.ne.symm hyc.ne.symm hcb.symm
  have huniq_b :=
    (degree_and_unique_color_of_not_win hdeg (knHop hdeg st (hno st) z_b hyb) (hno _)).2 cc
  have hzc_eq_b : ∀ w, G.Adj z_b w → w ≠ st.u → st.c w = cc → w = z_c := by
    intro w hbw hwu hcw
    have hw1 : G.Adj (knHop hdeg st (hno st) z_b hyb).u w ∧
        (knHop hdeg st (hno st) z_b hyb).c w = cc := by
      refine ⟨hbw, ?_⟩
      simpa [knHop, hwu] using hcw
    have hzc1 : G.Adj (knHop hdeg st (hno st) z_b hyb).u z_c ∧
        (knHop hdeg st (hno st) z_b hyb).c z_c = cc := by
      refine ⟨hcb.symm, ?_⟩
      simp [knHop, hyc.ne.symm, cc]
    exact huniq_b.unique hw1 hzc1
  let st₁ := knHop hdeg st (hno st) z_a hya
  have hadj₁ : G.Adj st₁.u z_c := hac
  let st₂ := knHop hdeg st₁ (hno st₁) z_c hadj₁
  have hadj₂ : G.Adj st₂.u z_b := hcb
  let st₃ := knHop hdeg st₂ (hno st₂) z_b hadj₂
  apply hno st₃
  refine ⟨cc, fun w hwb hbw hcw => ?_⟩
  have hwu : w ≠ st.u := by
    intro hw
    subst w
    have hval : st₃.c st.u = a := by
      have h1 : st.u ≠ z_c := hyc.ne
      have h2 : st.u ≠ z_a := hya.ne
      simp [st₃, st₂, st₁, knHop, h1, h2, a]
    exact ha_ne_c (hval.symm.trans hcw)
  have hwz_a : w ≠ z_a := by
    intro hw; subst w; exact hnab hbw.symm
  have hwz_c : w ≠ z_c := by
    intro hw
    subst w
    have hne_zc_st : z_c ≠ st.u := hyc.ne.symm
    have hne_zc_za : z_c ≠ z_a := hac.ne.symm
    have hval : st₃.c z_c = b := by
      have h1 : st₂.c z_b = b := by
        dsimp [st₂, st₁, knHop]
        rw [Function.update_of_ne hne_ab.symm, Function.update_of_ne hyb.ne.symm]
      dsimp [st₃, knHop]
      change Function.update st₂.c z_c (st₂.c z_b) z_c = b
      rw [Function.update_self, h1]
    exact hb_ne_c (hval.symm.trans hcw)
  have hc₃_eq : st₃.c w = st.c w := by
    dsimp [st₃, st₂, st₁, knHop]
    rw [Function.update_of_ne hwz_c, Function.update_of_ne hwz_a, Function.update_of_ne hwu]
  have hcw' : st.c w = cc := hc₃_eq.symm.trans hcw
  exact hwz_c (hzc_eq_b w hbw hwu hcw')

private lemma walk_hop_preserves {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ} {i₀ : Fin r}
    (hdeg : G.maxDegree ≤ r) (hno : ∀ st' : KNState G r s i₀, ¬ KNWin st')
    {v q : V} {a : Fin r} :
    ∀ {u w : V} (p : G.Walk u w) (st : KNState G r s i₀),
      st.u = u → st.c v = a → st.c q = a →
      v ∉ p.support → q ∉ p.support →
      ∃ st' : KNState G r s i₀, st'.u = w ∧ st'.c v = a ∧ st'.c q = a := by
  intro u w p
  induction p with
  | nil =>
    intro st hu hv hq _ _
    exact ⟨st, hu, hv, hq⟩
  | @cons x m w hxm p ih =>
    intro st hx hv hq hnv hnq
    have hxv : st.u ≠ v := fun h => hnv (by simp [hx ▸ h])
    have hxq : st.u ≠ q := fun h => hnq (by simp [hx ▸ h])
    have hadj : G.Adj st.u m := hx ▸ hxm
    let st' := knHop hdeg st (hno st) m hadj
    have hv' : st'.c v = a := by simpa [st', knHop, hxv.symm] using hv
    have hq' : st'.c q = a := by simpa [st', knHop, hxq.symm] using hq
    exact ih st' rfl hv' hq' (fun h => hnv (by simp [h])) (fun h => hnq (by simp [h]))

private lemma sep_of_not_win {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ} {i₀ : Fin r}
    (hdeg : G.maxDegree ≤ r) (hno : ∀ st' : KNState G r s i₀, ¬ KNWin st')
    (st : KNState G r s i₀) {v u w : V} (hv : st.u = v)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (hne : u ≠ w) (hnuw : ¬ G.Adj u w) :
    ∃ q : V, G.Adj w q ∧ q ≠ v ∧ ∀ p : G.Walk u w, v ∈ p.support ∨ q ∈ p.support := by
  subst hv
  let a := st.c u
  let b := st.c w
  have hab : a ≠ b := by
    intro heq
    have huniq := (degree_and_unique_color_of_not_win hdeg st (hno st)).2 a
    exact hne (huniq.unique ⟨hvu, rfl⟩ ⟨hvw, heq.symm⟩)
  let st_w := knHop hdeg st (hno st) w hvw
  obtain ⟨q, ⟨hwq, hcq⟩, _⟩ := (degree_and_unique_color_of_not_win hdeg st_w (hno st_w)).2 a
  have hqv : q ≠ st.u := by
    intro hqu
    subst hqu
    have hval : st_w.c st.u = b := by simp [st_w, knHop, b]
    exact hab (hcq.symm.trans hval)
  have hqu : q ≠ u := by
    intro hqu
    subst hqu
    exact hnuw hwq.symm
  have hst_cq : st.c q = a := by
    simpa [st_w, knHop, hqv] using hcq
  refine ⟨q, hwq, hqv, fun p => ?_⟩
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hnv, hnq⟩
  let st_u := knHop hdeg st (hno st) u hvu
  have hst_u_v : st_u.c st.u = a := by simp [st_u, knHop, a]
  have hst_u_q : st_u.c q = a := by simpa [st_u, knHop, hqv] using hst_cq
  obtain ⟨st_end, hend_u, hend_v, hend_q⟩ :=
    walk_hop_preserves hdeg hno p st_u rfl hst_u_v hst_u_q hnv hnq
  have huniq_end := (degree_and_unique_color_of_not_win hdeg st_end (hno st_end)).2 a
  have hv_adj : G.Adj st_end.u st.u := hend_u ▸ hvw.symm
  have hq_adj : G.Adj st_end.u q := hend_u ▸ hwq
  exact hqv.symm (huniq_end.unique ⟨hv_adj, hend_v⟩ ⟨hq_adj, hend_q⟩)

end ExtensionState

section PureGraphCutContradiction

open Classical

private noncomputable def compMinus {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (S : Finset W) (u : W) : Finset W :=
  Finset.univ.filter (fun z => ∃ p : H.Walk u z, ∀ t ∈ p.support, t ∉ S)

private lemma mem_compMinus_self {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {S : Finset W} {u : W} (hu : u ∉ S) :
    u ∈ compMinus H S u := by
  simp only [compMinus, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨.nil, fun t ht => by simp_all⟩

private lemma notMem_compMinus_of_mem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {S : Finset W} {u s : W} (hs : s ∈ S) :
    s ∉ compMinus H S u := by
  simp only [compMinus, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨p, hp⟩
  exact hp s p.end_mem_support hs

private lemma compMinus_adj_mem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {S : Finset W} {u a b : W}
    (ha : a ∈ compMinus H S u) (hab : H.Adj a b) (hb : b ∉ S) :
    b ∈ compMinus H S u := by
  simp only [compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  rcases ha with ⟨p, hp⟩
  refine ⟨p.concat hab, fun t ht => ?_⟩
  rw [Walk.support_concat] at ht
  rcases List.mem_append.mp ht with ht1 | ht2
  · exact hp t ht1
  · simp only [List.mem_singleton] at ht2; subst ht2; exact hb

private lemma compMinus_eq_of_mem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {S : Finset W} {u a : W} (ha : a ∈ compMinus H S u) :
    compMinus H S a = compMinus H S u := by
  simp only [compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rcases ha with ⟨p, hp⟩
  ext z
  simp only [compMinus, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨p.append q, fun t ht => ?_⟩
    rcases (Walk.mem_support_append_iff p q).mp ht with ht1 | ht2
    · exact hp t ht1
    · exact hq t ht2
  · rintro ⟨q, hq⟩
    refine ⟨p.reverse.append q, fun t ht => ?_⟩
    rcases (Walk.mem_support_append_iff p.reverse q).mp ht with ht1 | ht2
    · exact hp t (by simpa [Walk.support_reverse] using ht1)
    · exact hq t ht2

private lemma compMinus_disjoint_of_notMem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {S : Finset W} {a b : W} (hb : b ∉ compMinus H S a) :
    Disjoint (compMinus H S a) (compMinus H S b) := by
  rw [Finset.disjoint_left]
  intro z hza hzb
  have h1 := compMinus_eq_of_mem H hza
  have h2 := compMinus_eq_of_mem H hzb
  have hb_self : b ∈ compMinus H S b := by
    simp only [compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hzb
    rcases hzb with ⟨p, hp⟩
    exact mem_compMinus_self H (hp b p.start_mem_support)
  rw [← h2, h1] at hb_self
  exact hb hb_self

private lemma compMinus_mono_subset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {S₁ S₂ : Finset W} (hS : S₁ ⊆ S₂) (u : W) :
    compMinus H S₂ u ⊆ compMinus H S₁ u := by
  intro z hz
  simp only [compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  rcases hz with ⟨p, hp⟩
  exact ⟨p, fun t ht hts => hp t ht (hS hts)⟩

private lemma compMinus_subset_of_closed {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {S K : Finset W} {u : W} (hu : u ∈ K)
    (hclosed : ∀ a ∈ K, ∀ b, H.Adj a b → b ∈ S ∨ b ∈ K) :
    compMinus H S u ⊆ K := by
  intro z hz
  simp only [compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  rcases hz with ⟨p, hp⟩
  have hwalk : ∀ {a b : W} (q : H.Walk a b), a ∈ K → (∀ t ∈ q.support, t ∉ S) → b ∈ K := by
    intro a b q
    induction q with
    | nil => intro ha _; exact ha
    | @cons x y c hxy q ih =>
      intro hx hq
      have hy_ns : y ∉ S := hq y (by simp [Walk.support_cons])
      have hy : y ∈ K := (hclosed x hx y hxy).resolve_left hy_ns
      exact ih hy (fun t ht => hq t (by simp [Walk.support_cons, ht]))
  exact hwalk p hu hp

private lemma compMinus_subset_erase_of_disjoint_S {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) {S K S' : Finset W}
    (hclosed : ∀ a ∈ K, ∀ b, H.Adj a b → b ∈ S ∨ b ∈ K)
    {c v' : W} (hcK : c ∈ K) (hv'S' : v' ∈ S')
    (hnoS : ∀ s ∈ S, s ∉ compMinus H S' c) :
    compMinus H S' c ⊆ K.erase v' := by
  intro z hz
  simp only [compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  rcases hz with ⟨p, hp⟩
  have hmem_comp : ∀ t ∈ p.support, t ∈ compMinus H S' c := by
    intro t ht
    simp only [compMinus, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨p.takeUntil t ht, fun x hx => hp x (Walk.support_takeUntil_subset_support p ht hx)⟩
  have hwalk : ∀ {a b : W} (q : H.Walk a b), a ∈ K →
      (∀ t ∈ q.support, t ∉ S' ∧ t ∉ S) → b ∈ K.erase v' := by
    intro a b q
    induction q with
    | @nil u =>
      intro ha hq
      have huS' := (hq u (by simp)).1
      exact Finset.mem_erase.mpr ⟨fun h => huS' (h.symm ▸ hv'S'), ha⟩
    | @cons x y d hxy q ih =>
      intro hx hq
      have hy_notS : y ∉ S := (hq y (by simp [Walk.support_cons])).2
      have hyK : y ∈ K := (hclosed x hx y hxy).resolve_left hy_notS
      exact ih hyK (fun t ht => hq t (by simp [Walk.support_cons, ht]))
  exact hwalk p hcK (fun t ht => ⟨hp t ht, fun hts => hnoS t hts (hmem_comp t ht)⟩)

private lemma walk_exit_mem {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (T : Finset W) {a b : W} (p : H.Walk a b) (ha : a ∈ T) (hb : b ∉ T) :
    ∃ x ∈ T, ∃ y ∉ T, x ∈ p.support ∧ y ∈ p.support ∧ H.Adj x y := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons x m b hxm p ih =>
    by_cases hm : m ∈ T
    · obtain ⟨u, huT, v, hvT, hus, hvs, huv⟩ := ih hm hb
      exact ⟨u, huT, v, hvT, by simp [Walk.support_cons, hus], by simp [Walk.support_cons, hvs], huv⟩
    · exact ⟨x, ha, m, hm, by simp, by simp [Walk.support_cons], hxm⟩

private lemma exists_walk_outside_cut_aux {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {v₀ : W} {K₀ : Finset W}
    (hK₀_closed : ∀ a ∈ K₀, ∀ b, H.Adj a b → b = v₀ ∨ b ∈ K₀) :
    ∀ {y z : W} (_p : H.Walk y z), z = v₀ → y ∉ insert v₀ K₀ →
      ∃ p' : H.Walk y v₀, ∀ t ∈ p'.support, t = v₀ ∨ t ∉ insert v₀ K₀ := by
  intro y z p
  induction p with
  | nil =>
    intro hz hy
    subst hz
    exact False.elim (hy (Finset.mem_insert_self _ _))
  | @cons x m d hxm _ ih =>
    intro hd hx
    by_cases hm_eq : m = v₀
    · subst hm_eq
      exact ⟨.cons hxm .nil, fun t ht => by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ht
        rcases ht with rfl | ht'
        · right; exact hx
        · left; exact ht'⟩
    · have hm_not_K₀ : m ∉ K₀ := by
        intro hmK
        rcases hK₀_closed m hmK x hxm.symm with hxv | hxK
        · exact hx (hxv ▸ Finset.mem_insert_self v₀ K₀)
        · exact hx (Finset.mem_insert_of_mem hxK)
      have hm_not : m ∉ insert v₀ K₀ := by
        simp [Finset.mem_insert, hm_eq, hm_not_K₀]
      obtain ⟨p', hp'⟩ := ih hd hm_not
      refine ⟨.cons hxm p', fun t ht => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · right; exact hx
      · exact hp' t ht'

private lemma exists_walk_outside_cut {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {v₀ : W} {K₀ : Finset W}
    (hK₀_closed : ∀ a ∈ K₀, ∀ b, H.Adj a b → b = v₀ ∨ b ∈ K₀)
    {y : W} (hy : y ∉ insert v₀ K₀) (p : H.Walk y v₀) :
    ∃ p' : H.Walk y v₀, ∀ t ∈ p'.support, t = v₀ ∨ t ∉ insert v₀ K₀ :=
  exists_walk_outside_cut_aux hK₀_closed p rfl hy

private lemma exists_nonadj_nbr_pair {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ} {v : W}
    (hdeg : H.degree v = r) (hcf : H.CliqueFree (r + 1)) :
    ∃ u w, H.Adj v u ∧ H.Adj v w ∧ u ≠ w ∧ ¬ H.Adj u w := by
  have hnot_cli : ¬ H.IsClique (H.neighborFinset v : Set W) := by
    intro hcli
    apply hcf (insert v (H.neighborFinset v))
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_neighborFinset] at ha hb
      rcases ha with rfl | haN <;> rcases hb with rfl | hbN
      · exact False.elim (hab rfl)
      · exact hbN
      · exact haN.symm
      · exact hcli ((mem_neighborFinset H v a).mpr haN) ((mem_neighborFinset H v b).mpr hbN) hab
    · rw [Finset.card_insert_of_notMem (notMem_neighborFinset_self H v)]
      have hcard : (H.neighborFinset v).card = r :=
        (congrArg (@SimpleGraph.degree _ H v) (Subsingleton.elim _ _)).trans hdeg
      rw [hcard]
  rw [SimpleGraph.IsClique] at hnot_cli
  simp only [Set.Pairwise, Finset.mem_coe, mem_neighborFinset] at hnot_cli
  push Not at hnot_cli
  rcases hnot_cli with ⟨u, hu, w, hw, huw, hnuw⟩
  exact ⟨u, w, hu, hw, huw, hnuw⟩

private structure IsCutComp {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (B K₀ S K : Finset W) : Prop where
  card_pos : 1 ≤ S.card
  card_le : S.card ≤ 2
  S_sub : S ⊆ B
  K_sub : K ⊆ K₀
  compl_nonempty : ∃ w, w ∉ S ∧ w ∉ K
  is_comp : ∃ u ∉ S, K = compMinus H S u

private lemma isCutComp_nonempty {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {B K₀ S K : Finset W} (h : IsCutComp H B K₀ S K) : K.Nonempty := by
  rcases h.is_comp with ⟨u, huS, rfl⟩
  exact ⟨u, mem_compMinus_self H huS⟩

private lemma isCutComp_disjoint {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {B K₀ S K : Finset W} (h : IsCutComp H B K₀ S K) : Disjoint S K := by
  rcases h.is_comp with ⟨u, _, rfl⟩
  rw [Finset.disjoint_left]
  intro s hs
  exact notMem_compMinus_of_mem H hs

private lemma isCutComp_closed {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {B K₀ S K : Finset W} (h : IsCutComp H B K₀ S K) :
    ∀ a ∈ K, ∀ b, H.Adj a b → b ∈ S ∨ b ∈ K := by
  rcases h.is_comp with ⟨u, _, rfl⟩
  intro a ha b hab
  by_cases hbs : b ∈ S
  · left; exact hbs
  · right; exact compMinus_adj_mem H ha hab hbs

private def HasOneCut {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) : Prop :=
  ∃ (v₀ : W) (K₀ : Finset W), IsCutComp H Finset.univ Finset.univ {v₀} K₀

private lemma contradiction_of_regular_cut_min {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ}
    (hHconn : H.Connected) (hr3 : 3 ≤ r)
    (hreg : ∀ v : W, H.degree v = r)
    (hcf : H.CliqueFree (r + 1))
    (hnoP3 : ∀ v u z w, H.Adj v u → H.Adj v z → H.Adj v w →
      H.Adj u z → H.Adj z w → u ≠ w → H.Adj u w)
    (hsep : ∀ v u w, H.Adj v u → H.Adj v w → u ≠ w → ¬ H.Adj u w →
      ∃ q, H.Adj w q ∧ q ≠ v ∧ ∀ p : H.Walk u w, v ∈ p.support ∨ q ∈ p.support)
    (B K₀ : Finset W)
    (hBK₀ : (B = Finset.univ ∧ K₀ = Finset.univ ∧ ¬ HasOneCut H) ∨
      (∃ v₀ : W, B = insert v₀ K₀ ∧ IsCutComp H Finset.univ Finset.univ {v₀} K₀ ∧
        ∀ v₁ K₁, IsCutComp H Finset.univ Finset.univ {v₁} K₁ → K₀.card ≤ K₁.card))
    (hex : ∃ S K, IsCutComp H B K₀ S K) :
    False := by
  let BadCut (m : ℕ) : Prop := ∃ S K, IsCutComp H B K₀ S K ∧ 3 * K.card + S.card = m
  have hexM : ∃ m, BadCut m := by
    rcases hex with ⟨S, K, hSK⟩
    exact ⟨3 * K.card + S.card, S, K, hSK, rfl⟩
  let m := Nat.find hexM
  rcases Nat.find_spec hexM with ⟨S, K, hSK, hm_eq⟩
  have hmin : ∀ S' K', IsCutComp H B K₀ S' K' → 3 * K.card + S.card ≤ 3 * K'.card + S'.card := by
    intro S' K' hSK'
    rw [hm_eq]
    exact Nat.find_min' hexM ⟨S', K', hSK', rfl⟩
  have hK_ne : K.Nonempty := isCutComp_nonempty hSK
  have hdisj : Disjoint S K := isCutComp_disjoint hSK
  have hclosed : ∀ a ∈ K, ∀ b, H.Adj a b → b ∈ S ∨ b ∈ K := isCutComp_closed hSK
  have hS_nbr_K : ∀ s ∈ S, ∃ a ∈ K, H.Adj s a := by
    intro s hs
    by_contra hno_nbr
    push Not at hno_nbr
    by_cases hS1 : S.card = 1
    · rw [Finset.card_eq_one] at hS1
      rcases hS1 with ⟨s', rfl⟩
      have hss : s = s' := Finset.mem_singleton.mp hs
      subst hss
      obtain ⟨a, haK⟩ := hK_ne
      obtain ⟨w, hwS, hwK⟩ := hSK.compl_nonempty
      obtain ⟨p⟩ := hHconn.preconnected a w
      obtain ⟨u, huK, v, hvK, _, _, huv⟩ := walk_exit_mem K p haK hwK
      rcases hclosed u huK v huv with hvS | hvK'
      · rw [Finset.mem_singleton] at hvS
        subst hvS
        exact hno_nbr u huK huv.symm
      · exact hvK hvK'
    · have hS2 : S.card = 2 := by have := hSK.card_pos; have := hSK.card_le; omega
      let S' := S.erase s
      have hS'_card : S'.card = 1 := by rw [Finset.card_erase_of_mem hs, hS2]
      have hK_closed' : ∀ a ∈ K, ∀ b, H.Adj a b → b ∈ S' ∨ b ∈ K := by
        intro a ha b hab
        rcases hclosed a ha b hab with hbS | hbK
        · by_cases hbs : b = s
          · subst hbs; exact False.elim (hno_nbr a ha hab.symm)
          · left; exact Finset.mem_erase.mpr ⟨hbs, hbS⟩
        · right; exact hbK
      obtain ⟨u₀, hu₀S, hu₀_eq⟩ := hSK.is_comp
      have hu₀K : u₀ ∈ K := hu₀_eq ▸ mem_compMinus_self H hu₀S
      have hK_comp' : K = compMinus H S' u₀ := by
        apply Finset.Subset.antisymm
        · rw [hu₀_eq]
          exact compMinus_mono_subset H (Finset.erase_subset s S) u₀
        · exact compMinus_subset_of_closed H hu₀K hK_closed'
      have hu₀S' : u₀ ∉ S' := fun h => hu₀S (Finset.erase_subset s S h)
      obtain ⟨w, hwS, hwK⟩ := hSK.compl_nonempty
      have hSK' : IsCutComp H B K₀ S' K :=
        { card_pos := by omega
          card_le := by omega
          S_sub := (Finset.erase_subset s S).trans hSK.S_sub
          K_sub := hSK.K_sub
          compl_nonempty := ⟨w, fun h => hwS (Finset.erase_subset s S h), hwK⟩
          is_comp := ⟨u₀, hu₀S', hK_comp'⟩ }
      have hlt := hmin S' K hSK'
      omega
  have hr_le_K : r ≤ K.card := by
    by_contra hK_lt
    have hK_le : K.card ≤ r - 1 := by omega
    by_cases hS1 : S.card = 1
    · obtain ⟨a, haK⟩ := hK_ne
      have hN_sub : H.neighborFinset a ⊆ K.erase a ∪ S := by
        intro b hb
        rw [mem_neighborFinset] at hb
        rcases hclosed a haK b hb with hbS | hbK
        · exact Finset.mem_union_right _ hbS
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hb.ne.symm, hbK⟩)
      have hcard := Finset.card_le_card hN_sub
      have hcard_union : (K.erase a ∪ S).card ≤ (K.erase a).card + S.card := Finset.card_union_le _ _
      have hdeg_a : (H.neighborFinset a).card = r :=
        (congrArg (@SimpleGraph.degree _ H a) (Subsingleton.elim _ _)).trans (hreg a)
      rw [hdeg_a] at hcard
      rw [Finset.card_erase_of_mem haK, hS1] at hcard_union
      omega
    · have hS2 : S.card = 2 := by have := hSK.card_pos; have := hSK.card_le; omega
      rw [Finset.card_eq_two] at hS2
      rcases hS2 with ⟨s₁, s₂, hs_ne, rfl⟩
      obtain ⟨a, haK⟩ := hK_ne
      have hN_sub : H.neighborFinset a ⊆ K.erase a ∪ {s₁, s₂} := by
        intro b hb
        rw [mem_neighborFinset] at hb
        rcases hclosed a haK b hb with hbS | hbK
        · exact Finset.mem_union_right _ hbS
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hb.ne.symm, hbK⟩)
      have hcard_le := Finset.card_le_card hN_sub
      have hcard_union : (K.erase a ∪ {s₁, s₂}).card ≤ (K.erase a).card + ({s₁, s₂} : Finset W).card :=
        Finset.card_union_le _ _
      have hS_card : ({s₁, s₂} : Finset W).card = 2 := Finset.card_pair hs_ne
      have ha_eq : K.card = r - 1 := by
        have hdeg_a : (H.neighborFinset a).card = r :=
          (congrArg (@SimpleGraph.degree _ H a) (Subsingleton.elim _ _)).trans (hreg a)
        rw [hdeg_a] at hcard_le
        rw [Finset.card_erase_of_mem haK, hS_card] at hcard_union
        omega
      have hall_full : ∀ x ∈ K, H.neighborFinset x = K.erase x ∪ {s₁, s₂} := by
        intro x hxK
        apply Finset.eq_of_subset_of_card_le
        · intro b hb
          rw [mem_neighborFinset] at hb
          rcases hclosed x hxK b hb with hbS | hbK
          · exact Finset.mem_union_right _ hbS
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hb.ne.symm, hbK⟩)
        · have hu : (K.erase x ∪ {s₁, s₂}).card ≤ (K.erase x).card + ({s₁, s₂} : Finset W).card :=
            Finset.card_union_le _ _
          have hdeg_x : (H.neighborFinset x).card = r :=
            (congrArg (@SimpleGraph.degree _ H x) (Subsingleton.elim _ _)).trans (hreg x)
          rw [Finset.card_erase_of_mem hxK, ha_eq, hS_card] at hu
          rw [hdeg_x]
          omega
      have hK_clique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → H.Adj x y := by
        intro x hx y hy hxy
        rw [← mem_neighborFinset, hall_full x hx]
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
      have hKs_adj : ∀ x ∈ K, H.Adj x s₁ ∧ H.Adj x s₂ := by
        intro x hx
        constructor <;> rw [← mem_neighborFinset, hall_full x hx]
        · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_right _ (by simp)
      have hns₁₂ : ¬ H.Adj s₁ s₂ := by
        intro hs12
        apply hcf (K ∪ {s₁, s₂})
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
          rcases hx with hxK | hxS <;> rcases hy with hyK | hyS
          · exact hK_clique x hxK y hyK hxy
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
            rcases hyS with rfl | rfl
            · exact (hKs_adj x hxK).1
            · exact (hKs_adj x hxK).2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
            rcases hxS with rfl | rfl
            · exact (hKs_adj y hyK).1.symm
            · exact (hKs_adj y hyK).2.symm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hyS
            rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
            · exact False.elim (hxy rfl)
            · exact hs12
            · exact hs12.symm
            · exact False.elim (hxy rfl)
        · have hdisj' : Disjoint K {s₁, s₂} := hdisj.symm
          rw [Finset.card_union_of_disjoint hdisj', ha_eq, hS_card]
          omega
      have hK2 : 2 ≤ K.card := by omega
      obtain ⟨b, hbK, ha_ne_b⟩ := Finset.exists_mem_ne hK2 a
      exact hns₁₂ (hnoP3 a s₁ b s₂ (hKs_adj a haK).1 (hK_clique a haK b hbK ha_ne_b.symm)
        (hKs_adj a haK).2 (hKs_adj b hbK).1.symm (hKs_adj b hbK).2 hs_ne)
  have hS_has_out : ∃ v ∈ S, ∃ y ∉ S ∪ K, H.Adj v y := by
    obtain ⟨a, haK⟩ := hK_ne
    obtain ⟨w, hwS, hwK⟩ := hSK.compl_nonempty
    obtain ⟨p⟩ := hHconn.preconnected a w
    have hw_not : w ∉ S ∪ K := by simp [hwS, hwK]
    obtain ⟨u, huSK, y, hySK, _, _, huy⟩ := walk_exit_mem (S ∪ K) p (Finset.mem_union_right _ haK) hw_not
    rcases Finset.mem_union.mp huSK with huS | huK
    · exact ⟨u, huS, y, hySK, huy⟩
    · exfalso
      rcases hclosed u huK y huy with hyS | hyK
      · exact hySK (Finset.mem_union_left _ hyS)
      · exact hySK (Finset.mem_union_right _ hyK)
  have hv_pick : ∃ v ∈ S, (∃ y ∉ S ∪ K, H.Adj v y) ∧
      (∀ v₀, IsCutComp H Finset.univ Finset.univ {v₀} K₀ → B = insert v₀ K₀ → v₀ ∈ S → v = v₀) := by
    rcases hBK₀ with ⟨rfl, rfl, hno1⟩ | ⟨v₀, rfl, hK₀, _⟩
    · rcases hS_has_out with ⟨v, hvS, hy⟩
      exact ⟨v, hvS, hy, fun v₁ h1 => False.elim (hno1 ⟨v₁, Finset.univ, h1⟩)⟩
    · by_cases hv₀S : v₀ ∈ S
      · refine ⟨v₀, hv₀S, ?_, fun v₁ h1 hv₁ _ => ?_⟩
        · obtain ⟨w, hwv₀, hwK₀⟩ := hK₀.compl_nonempty
          obtain ⟨a, haK₀⟩ := isCutComp_nonempty hK₀
          obtain ⟨p⟩ := hHconn.preconnected a w
          have hw_not : w ∉ insert v₀ K₀ := by
            intro hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hwv₀ (Finset.mem_singleton_self _)
            · exact hwK₀ hw'
          obtain ⟨u, huB, y, hyB, _, _, huy⟩ :=
            walk_exit_mem (insert v₀ K₀) p (Finset.mem_insert_of_mem haK₀) hw_not
          rcases Finset.mem_insert.mp huB with rfl | huK₀
          · refine ⟨y, fun hySK => hyB (Finset.mem_insert.mpr ?_), huy⟩
            rcases Finset.mem_union.mp hySK with hyS | hyK
            · exact Finset.mem_insert.mp (hSK.S_sub hyS)
            · right; exact hSK.K_sub hyK
          · exfalso
            rcases isCutComp_closed hK₀ u huK₀ y huy with hyS | hyK₀
            · rw [Finset.mem_singleton] at hyS; subst hyS; exact hyB (Finset.mem_insert_self _ _)
            · exact hyB (Finset.mem_insert_of_mem hyK₀)
        · have hv₁_in : v₁ ∈ insert v₀ K₀ := hv₁.symm ▸ Finset.mem_insert_self v₁ K₀
          rcases Finset.mem_insert.mp hv₁_in with rfl | hv₁K₀
          · rfl
          · exfalso
            exact Finset.disjoint_left.mp (isCutComp_disjoint h1)
              (Finset.mem_singleton_self v₁) hv₁K₀
      · rcases hS_has_out with ⟨v, hvS, hy⟩
        exact ⟨v, hvS, hy, fun v₁ _ hv₁ hv₁S => by
          exfalso
          have hv₁_in : v₁ ∈ insert v₀ K₀ := hv₁.symm ▸ Finset.mem_insert_self v₁ K₀
          rcases Finset.mem_insert.mp hv₁_in with rfl | hv₁K₀
          · exact hv₀S hv₁S
          · have hv₀_in : v₀ ∈ insert v₁ K₀ := hv₁ ▸ Finset.mem_insert_self v₀ K₀
            rcases Finset.mem_insert.mp hv₀_in with rfl | hv₀K₀
            · exact hv₀S hv₁S
            · exact Finset.disjoint_left.mp (isCutComp_disjoint hK₀)
                (Finset.mem_singleton_self v₀) hv₀K₀⟩
  rcases hv_pick with ⟨v, hvS, ⟨y₀, hy₀_not, hvy₀⟩, hv_pref⟩
  have hex_v' : ∃ v' ∈ K, ¬ H.Adj v v' := by
    by_contra hall_adj
    push Not at hall_adj
    have hsub : insert y₀ K ⊆ H.neighborFinset v := by
      intro z hz
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hzK
      · exact hvy₀
      · exact hall_adj z hzK
    have hy₀K : y₀ ∉ K := fun h => hy₀_not (Finset.mem_union_right _ h)
    have hcard := Finset.card_le_card hsub
    have hdeg_v : (H.neighborFinset v).card = r :=
      (congrArg (@SimpleGraph.degree _ H v) (Subsingleton.elim _ _)).trans (hreg v)
    rw [Finset.card_insert_of_notMem hy₀K, hdeg_v] at hcard
    omega
  rcases hex_v' with ⟨v', hv'K, hnvv'⟩
  have hv'_notS : v' ∉ S := fun h => Finset.disjoint_left.mp hdisj h hv'K
  have hex_pair : ∃ u' w', H.Adj v' u' ∧ H.Adj v' w' ∧ u' ≠ w' ∧ ¬ H.Adj u' w' ∧ u' ∈ K := by
    obtain ⟨a, b, haN, hbN, hab_ne, hnab⟩ := exists_nonadj_nbr_pair H (hreg v') hcf
    have hS_erase_le : (S.erase v).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hvS]; exact Nat.sub_le_of_le_add hSK.card_le
    by_cases haK : a ∈ K
    · exact ⟨a, b, haN, hbN, hab_ne, hnab, haK⟩
    · by_cases hbK : b ∈ K
      · exact ⟨b, a, hbN, haN, hab_ne.symm, fun h => hnab h.symm, hbK⟩
      · exfalso
        have haS : a ∈ S.erase v := by
          rcases hclosed v' hv'K a haN with haS | haK'
          · exact Finset.mem_erase.mpr ⟨fun h => hnvv' (h ▸ haN.symm), haS⟩
          · exact False.elim (haK haK')
        have hbS : b ∈ S.erase v := by
          rcases hclosed v' hv'K b hbN with hbS | hbK'
          · exact Finset.mem_erase.mpr ⟨fun h => hnvv' (h ▸ hbN.symm), hbS⟩
          · exact False.elim (hbK hbK')
        have hcard := Finset.one_lt_card.mpr ⟨a, haS, b, hbS, hab_ne⟩
        omega
  rcases hex_pair with ⟨u', w', hv'u', hv'w', huw_ne, hnuw, hu'K⟩
  obtain ⟨q', hw'q', hqv', hsep'⟩ := hsep v' u' w' hv'u' hv'w' huw_ne hnuw
  have hvq'_ne : v' ≠ q' := hqv'.symm
  have hw'_in : w' ∈ K ∪ S.erase v := by
    rcases hclosed v' hv'K w' hv'w' with hwS | hwK
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => hnvv' (h ▸ hv'w'.symm), hwS⟩)
    · exact Finset.mem_union_left _ hwK
  by_cases hq'_in : q' ∈ K ∪ S
  · let S' : Finset W := {v', q'}
    have hS'_card : S'.card = 2 := Finset.card_pair hvq'_ne
    have hS'_sub : S' ⊆ B := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rcases hBK₀ with ⟨rfl, rfl, _⟩ | ⟨v₀, rfl, _, _⟩
        · exact Finset.mem_univ _
        · exact Finset.mem_insert_of_mem (hSK.K_sub hv'K)
      · rw [Finset.mem_singleton] at hz'
        subst hz'
        rcases Finset.mem_union.mp hq'_in with hqK | hqS
        · rcases hBK₀ with ⟨rfl, rfl, _⟩ | ⟨v₀, rfl, _, _⟩
          · exact Finset.mem_univ _
          · exact Finset.mem_insert_of_mem (hSK.K_sub hqK)
        · exact hSK.S_sub hqS
    have hu'S' : u' ∉ S' := by
      simp only [S', Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hv'u'.ne.symm, fun h => hnuw (h ▸ hw'q'.symm)⟩
    have hw'S' : w' ∉ S' := by
      simp only [S', Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hv'w'.ne.symm, hw'q'.ne⟩
    let Ku := compMinus H S' u'
    let Kw := compMinus H S' w'
    have hw'_not_Ku : w' ∉ Ku := by
      simp only [Ku, compMinus, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      intro p hp
      rcases hsep' p with hv_mem | hq_mem
      · exact hp v' hv_mem (Finset.mem_insert_self v' _)
      · exact hp q' hq_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self q'))
    have hdisj_uw : Disjoint Ku Kw := compMinus_disjoint_of_notMem H hw'_not_Ku
    have hu'_not_Kw : u' ∉ Kw :=
      fun h => Finset.disjoint_left.mp hdisj_uw (mem_compMinus_self H hu'S') h
    have try_Ku_sub : Ku ⊆ K.erase v' → False := by
      intro hsub
      have hcard_lt : Ku.card < K.card := by
        calc Ku.card ≤ (K.erase v').card := Finset.card_le_card hsub
          _ = K.card - 1 := Finset.card_erase_of_mem hv'K
          _ < K.card := Nat.sub_lt (by omega) zero_lt_one
      have hSK' : IsCutComp H B K₀ S' Ku :=
        { card_pos := by omega
          card_le := by omega
          S_sub := hS'_sub
          K_sub := hsub.trans ((Finset.erase_subset v' K).trans hSK.K_sub)
          compl_nonempty := ⟨w', hw'S', hw'_not_Ku⟩
          is_comp := ⟨u', hu'S', rfl⟩ }
      have hlt := hmin S' Ku hSK'
      omega
    have try_Kw_sub : Kw ⊆ K.erase v' → False := by
      intro hsub
      have hcard_lt : Kw.card < K.card := by
        calc Kw.card ≤ (K.erase v').card := Finset.card_le_card hsub
          _ = K.card - 1 := Finset.card_erase_of_mem hv'K
          _ < K.card := Nat.sub_lt (by omega) zero_lt_one
      have hSK' : IsCutComp H B K₀ S' Kw :=
        { card_pos := by omega
          card_le := by omega
          S_sub := hS'_sub
          K_sub := hsub.trans ((Finset.erase_subset v' K).trans hSK.K_sub)
          compl_nonempty := ⟨u', hu'S', hu'_not_Kw⟩
          is_comp := ⟨w', hw'S', rfl⟩ }
      have hlt := hmin S' Kw hSK'
      omega
    have hKu_hits_S : ∃ s ∈ S, s ∉ S' ∧ s ∈ Ku := by
      by_contra hnone
      push Not at hnone
      apply try_Ku_sub
      exact compMinus_subset_erase_of_disjoint_S H hclosed hu'K (Finset.mem_insert_self v' _)
        (fun s hs hmem => by
          by_cases hs' : s ∈ S'
          · exact notMem_compMinus_of_mem H hs' hmem
          · exact hnone s hs hs' hmem)
    rcases hKu_hits_S with ⟨su, hsuS, hsuS', hsuKu⟩
    by_cases hS1 : S.card = 1
    · rw [Finset.card_eq_one] at hS1
      rcases hS1 with ⟨s₀, rfl⟩
      have hwK : w' ∈ K := by
        rcases Finset.mem_union.mp hw'_in with hwK | hwS
        · exact hwK
        · exfalso
          have hmem_s₀ := (Finset.mem_erase.mp hwS).2
          have hv_eq : v = s₀ := Finset.mem_singleton.mp hvS
          rw [hv_eq] at hwS
          exact (Finset.mem_erase.mp hwS).1 (Finset.mem_singleton.mp hmem_s₀)
      have hKw_hits_S : ∃ s ∈ ({s₀} : Finset W), s ∉ S' ∧ s ∈ Kw := by
        by_contra hnone
        push Not at hnone
        apply try_Kw_sub
        exact compMinus_subset_erase_of_disjoint_S H hclosed hwK (Finset.mem_insert_self v' _)
          (fun s hs hmem => by
            by_cases hs' : s ∈ S'
            · exact notMem_compMinus_of_mem H hs' hmem
            · exact hnone s hs hs' hmem)
      rcases hKw_hits_S with ⟨sw, hswS, _, hswKw⟩
      have h1 : su = s₀ := Finset.mem_singleton.mp hsuS
      have h2 : sw = s₀ := Finset.mem_singleton.mp hswS
      subst h1 h2
      exact Finset.disjoint_left.mp hdisj_uw hsuKu hswKw
    · have hS2 : S.card = 2 := by have := hSK.card_pos; have := hSK.card_le; omega
      have hSex : ∃ x ∈ S, x ≠ v ∧ S = {v, x} := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        by_cases hav : a = v
        · have hb_ne_v : v ≠ b := by rw [← hav]; exact hab
          exact ⟨b, hb, hb_ne_v.symm, (Finset.eq_of_subset_of_card_le
            (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            (by rw [Finset.card_pair hb_ne_v, hS2])).symm⟩
        · exact ⟨a, ha, hav, (Finset.eq_of_subset_of_card_le
            (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            (by rw [Finset.card_pair (Ne.symm hav), hS2])).symm⟩
      rcases hSex with ⟨x, hxS, hxv, rfl⟩
      by_cases hqS : q' ∈ ({v, x} : Finset W)
      · rcases Finset.mem_union.mp hw'_in with hwK | hwS
        · have hKw_hits_S : ∃ s ∈ ({v, x} : Finset W), s ∉ S' ∧ s ∈ Kw := by
            by_contra hnone
            push Not at hnone
            apply try_Kw_sub
            exact compMinus_subset_erase_of_disjoint_S H hclosed hwK (Finset.mem_insert_self v' _)
              (fun s hs hmem => by
                by_cases hs' : s ∈ S'
                · exact notMem_compMinus_of_mem H hs' hmem
                · exact hnone s hs hs' hmem)
          rcases hKw_hits_S with ⟨sw, hswS, hswS', hswKw⟩
          have hsu_ne_sw : su ≠ sw := fun heq => Finset.disjoint_left.mp hdisj_uw hsuKu (heq ▸ hswKw)
          have hsub_S : {su, sw} ⊆ ({v, x} : Finset W) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hq_not : q' ∉ ({su, sw} : Finset W) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hsuS' (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self q')),
              fun h => hswS' (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self q'))⟩
          have hcard1 := Finset.card_le_card (Finset.subset_erase.mpr ⟨hsub_S, hq_not⟩)
          rw [Finset.card_pair hsu_ne_sw, Finset.card_erase_of_mem hqS, Finset.card_pair hxv.symm] at hcard1
          omega
        · have hwx : w' = x := by
            rcases Finset.mem_erase.mp hwS with ⟨hwv, hwx⟩
            rcases Finset.mem_insert.mp hwx with rfl | hwx'
            · exact False.elim (hwv rfl)
            · exact Finset.mem_singleton.mp hwx'
          subst w'
          have hq_ne_w : q' ≠ x := hw'q'.ne.symm
          have hqv : q' = v := by
            rcases Finset.mem_insert.mp hqS with rfl | hqx
            · rfl
            · exact False.elim (hq_ne_w (Finset.mem_singleton.mp hqx))
          have hsux : su = x := by
            rcases Finset.mem_insert.mp hsuS with rfl | hsux'
            · exact False.elim (hsuS' (Finset.mem_insert_of_mem (hqv ▸ Finset.mem_singleton_self _)))
            · exact Finset.mem_singleton.mp hsux'
          subst su
          exact hw'_not_Ku hsuKu
      · have hqK : q' ∈ K := (Finset.mem_union.mp hq'_in).resolve_right hqS
        have hS'_disj_S : Disjoint ({v, x} : Finset W) S' := by
          rw [Finset.disjoint_left]
          intro z hz hz'
          rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact hv'_notS hz
          · rw [Finset.mem_singleton] at hz''
            exact hqS (hz'' ▸ hz)
        have hKw_hits_S : ∃ sw ∈ ({v, x} : Finset W), sw ∈ Kw := by
          rcases Finset.mem_union.mp hw'_in with hwK | hwS
          · by_contra hnone
            push Not at hnone
            apply try_Kw_sub
            exact compMinus_subset_erase_of_disjoint_S H hclosed hwK (Finset.mem_insert_self v' _)
              (fun s hs hmem => hnone s hs hmem)
          · have hwx : w' = x := by
              rcases Finset.mem_erase.mp hwS with ⟨hwv, hwx⟩
              rcases Finset.mem_insert.mp hwx with rfl | hwx'
              · exact False.elim (hwv rfl)
              · exact Finset.mem_singleton.mp hwx'
            exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
              hwx ▸ mem_compMinus_self H hw'S'⟩
        rcases hKw_hits_S with ⟨sw, hswS, hswKw⟩
        let M := compMinus H K v
        have hv_notK : v ∉ K := fun h => Finset.disjoint_left.mp hdisj hvS h
        have hx_notM : x ∉ M := by
          intro hxM
          have hx_S' : x ∈ compMinus H S' v :=
            compMinus_mono_subset H (fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hv'K
              · rw [Finset.mem_singleton] at hz'; exact hz' ▸ hqK) v hxM
          have hvx_eq := compMinus_eq_of_mem H hx_S'
          rcases Finset.mem_insert.mp hsuS with rfl | hsux <;>
            rcases Finset.mem_insert.mp hswS with rfl | hswx
          · exact Finset.disjoint_left.mp hdisj_uw hsuKu hswKw
          · have hswx' : sw = x := Finset.mem_singleton.mp hswx
            subst sw
            have h1 := compMinus_eq_of_mem H hsuKu
            rw [h1] at hx_S'
            exact Finset.disjoint_left.mp hdisj_uw hx_S' hswKw
          · have hsux' : su = x := Finset.mem_singleton.mp hsux
            subst su
            have h2 := compMinus_eq_of_mem H hswKw
            rw [h2] at hx_S'
            exact Finset.disjoint_left.mp hdisj_uw hsuKu hx_S'
          · have hsux' : su = x := Finset.mem_singleton.mp hsux
            have hswx' : sw = x := Finset.mem_singleton.mp hswx
            subst su sw
            exact Finset.disjoint_left.mp hdisj_uw hsuKu hswKw
        have hy₀M : y₀ ∈ M :=
          compMinus_adj_mem H (mem_compMinus_self H hv_notK) hvy₀ (fun h => hy₀_not (Finset.mem_union_right _ h))
        have hy₀_ne_v : y₀ ≠ v := fun h => hy₀_not (Finset.mem_union_left _ (h ▸ hvS))
        have hM_erase_closed : ∀ a ∈ M.erase v, ∀ b, H.Adj a b → b = v ∨ b ∈ M.erase v := by
          intro a ha b hab
          by_cases hbv : b = v
          · left; exact hbv
          · right
            rcases Finset.mem_erase.mp ha with ⟨hav, haM⟩
            have ha_notK : a ∉ K := fun haK => notMem_compMinus_of_mem H haK haM
            have ha_notS : a ∉ ({v, x} : Finset W) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hav, fun h => hx_notM (h ▸ haM)⟩
            have hb_notK : b ∉ K := by
              intro hbK
              rcases hclosed b hbK a hab.symm with haS | haK'
              · exact ha_notS haS
              · exact ha_notK haK'
            exact Finset.mem_erase.mpr ⟨hbv, compMinus_adj_mem H haM hab hb_notK⟩
        have hC_vy₀_sub : compMinus H {v} y₀ ⊆ M.erase v :=
          compMinus_subset_of_closed H (Finset.mem_erase.mpr ⟨hy₀_ne_v, hy₀M⟩) (fun a ha b hab => by
            rcases hM_erase_closed a ha b hab with rfl | hbM
            · left; exact Finset.mem_singleton_self _
            · right; exact hbM)
        rcases hBK₀ with ⟨rfl, rfl, hno1⟩ | ⟨v₀, rfl, hK₀, hmin₀⟩
        · apply hno1
          refine ⟨v, compMinus H {v} y₀, ?_⟩
          have hu'M : u' ∉ M.erase v := fun h => notMem_compMinus_of_mem H hu'K (Finset.mem_erase.mp h).2
          have hu'_not_v : u' ≠ v := fun h => Finset.disjoint_left.mp hdisj (h ▸ hvS) hu'K
          exact
            { card_pos := by simp
              card_le := by simp
              S_sub := Finset.subset_univ _
              K_sub := Finset.subset_univ _
              compl_nonempty := ⟨u', Finset.notMem_singleton.mpr hu'_not_v,
                fun h => hu'M (hC_vy₀_sub h)⟩
              is_comp := ⟨y₀, Finset.notMem_singleton.mpr hy₀_ne_v, rfl⟩ }
        · have hK₀_closed : ∀ a ∈ K₀, ∀ b, H.Adj a b → b = v₀ ∨ b ∈ K₀ := by
            intro a ha b hab
            rcases isCutComp_closed hK₀ a ha b hab with hbs | hbK₀
            · left; exact Finset.mem_singleton.mp hbs
            · right; exact hbK₀
          have hv₀_notK₀ : v₀ ∉ K₀ :=
            Finset.disjoint_left.mp (isCutComp_disjoint hK₀) (Finset.mem_singleton_self _)
          by_cases hv₀S : v₀ ∈ ({v, x} : Finset W)
          · have hv_eq : v = v₀ := hv_pref v₀ hK₀ rfl hv₀S
            subst v
            have hv₀_not_K : v₀ ∉ K := hv_notK
            by_cases hM₀ : ∃ y₁ ∈ K₀, y₁ ∉ K ∧ y₁ ≠ x
            · rcases hM₀ with ⟨y₁, hy₁K₀, hy₁K, hy₁x⟩
              have hy₁_ne_v₀ : y₁ ≠ v₀ := fun h => hv₀_notK₀ (h ▸ hy₁K₀)
              by_cases hy₁M : y₁ ∈ M
              · let TM := (K₀ \ insert x K) ∩ M
                have hTM_lt : TM.card < K₀.card := by
                  obtain ⟨a, haK⟩ := hK_ne
                  have haK₀ : a ∈ K₀ := hSK.K_sub haK
                  have haTM : a ∉ TM := fun h => by
                    have h1 := (Finset.mem_inter.mp h).1
                    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_of_mem haK)
                  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.inter_subset_left.trans Finset.sdiff_subset,
                     fun heq => haTM (heq ▸ haK₀)⟩)
                have hTM_closed : ∀ a ∈ TM, ∀ b, H.Adj a b → b ∈ ({v₀} : Finset W) ∨ b ∈ TM := by
                  intro a ha b hab
                  rcases Finset.mem_inter.mp ha with ⟨haSdiff, haM⟩
                  rcases Finset.mem_sdiff.mp haSdiff with ⟨haK₀, ha_not⟩
                  by_cases hbv : b = v₀
                  · left; exact Finset.mem_singleton.mpr hbv
                  · right
                    have hbK₀ : b ∈ K₀ := (hK₀_closed a haK₀ b hab).resolve_left hbv
                    have haK : a ∉ K := fun h => ha_not (Finset.mem_insert_of_mem h)
                    have hax : a ≠ x := fun h => ha_not (h ▸ Finset.mem_insert_self _ _)
                    have hbK : b ∉ K := by
                      intro hbK'
                      rcases hclosed b hbK' a hab.symm with haS | haK'
                      · rcases Finset.mem_insert.mp haS with rfl | hax'
                        · exact hv₀_notK₀ haK₀
                        · exact hax (Finset.mem_singleton.mp hax')
                      · exact haK haK'
                    have hbM : b ∈ M := compMinus_adj_mem H haM hab hbK
                    have hbx : b ≠ x := fun h => hx_notM (h ▸ hbM)
                    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbK₀, by simp [hbx, hbK]⟩, hbM⟩
                have hy₁TM : y₁ ∈ TM := Finset.mem_inter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hy₁K₀, by simp [hy₁x, hy₁K]⟩, hy₁M⟩
                let C₁ := compMinus H {v₀} y₁
                have hC₁_sub : C₁ ⊆ TM := compMinus_subset_of_closed H hy₁TM hTM_closed
                have hC₁_lt : C₁.card < K₀.card := (Finset.card_le_card hC₁_sub).trans_lt hTM_lt
                have hu'_not_C₁ : u' ∉ C₁ := fun h => by
                  have hu'TM := hC₁_sub h
                  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu'TM).1).2
                    (Finset.mem_insert_of_mem hu'K)
                have hu'_not_v₀ : u' ≠ v₀ := fun h => hv₀_not_K (h ▸ hu'K)
                have hcut₁ : IsCutComp H Finset.univ Finset.univ {v₀} C₁ :=
                  { card_pos := by simp
                    card_le := by simp
                    S_sub := Finset.subset_univ _
                    K_sub := Finset.subset_univ _
                    compl_nonempty := ⟨u', Finset.notMem_singleton.mpr hu'_not_v₀, hu'_not_C₁⟩
                    is_comp := ⟨y₁, Finset.notMem_singleton.mpr hy₁_ne_v₀, rfl⟩ }
                have := hmin₀ v₀ C₁ hcut₁
                omega
              · let TnM := (K₀ \ insert x K) \ M
                have hTnM_lt : TnM.card < K₀.card := by
                  obtain ⟨a, haK⟩ := hK_ne
                  have haK₀ : a ∈ K₀ := hSK.K_sub haK
                  have haTnM : a ∉ TnM := fun h =>
                    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_insert_of_mem haK)
                  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.sdiff_subset.trans Finset.sdiff_subset,
                     fun heq => haTnM (heq ▸ haK₀)⟩)
                have hTnM_closed : ∀ a ∈ TnM, ∀ b, H.Adj a b → b ∈ ({x} : Finset W) ∨ b ∈ TnM := by
                  intro a ha b hab
                  rcases Finset.mem_sdiff.mp ha with ⟨haSdiff, ha_notM⟩
                  rcases Finset.mem_sdiff.mp haSdiff with ⟨haK₀, ha_not⟩
                  by_cases hbx : b = x
                  · left; exact Finset.mem_singleton.mpr hbx
                  · right
                    have haK : a ∉ K := fun h => ha_not (Finset.mem_insert_of_mem h)
                    have hax : a ≠ x := fun h => ha_not (h ▸ Finset.mem_insert_self _ _)
                    have hbv₀ : b ≠ v₀ := by
                      intro hbv
                      subst b
                      exact ha_notM (compMinus_adj_mem H (mem_compMinus_self H hv₀_not_K) hab.symm haK)
                    have hbK₀ : b ∈ K₀ := (hK₀_closed a haK₀ b hab).resolve_left hbv₀
                    have hbK : b ∉ K := by
                      intro hbK'
                      rcases hclosed b hbK' a hab.symm with haS | haK'
                      · rcases Finset.mem_insert.mp haS with rfl | hax'
                        · exact hv₀_notK₀ haK₀
                        · exact hax (Finset.mem_singleton.mp hax')
                      · exact haK haK'
                    have hb_notM : b ∉ M := by
                      intro hbM
                      exact ha_notM (compMinus_adj_mem H hbM hab.symm haK)
                    exact Finset.mem_sdiff.mpr
                      ⟨Finset.mem_sdiff.mpr ⟨hbK₀, by simp [hbx, hbK]⟩, hb_notM⟩
                have hy₁TnM : y₁ ∈ TnM := Finset.mem_sdiff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hy₁K₀, by simp [hy₁x, hy₁K]⟩, hy₁M⟩
                let C₂ := compMinus H {x} y₁
                have hC₂_sub : C₂ ⊆ TnM := compMinus_subset_of_closed H hy₁TnM hTnM_closed
                have hC₂_lt : C₂.card < K₀.card := (Finset.card_le_card hC₂_sub).trans_lt hTnM_lt
                have hu'_not_C₂ : u' ∉ C₂ := fun h =>
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hC₂_sub h)).1).2
                    (Finset.mem_insert_of_mem hu'K)
                have hu'_not_x : u' ≠ x := fun h => Finset.disjoint_left.mp hdisj
                  (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self _)) hu'K
                have hcut₂ : IsCutComp H Finset.univ Finset.univ {x} C₂ :=
                  { card_pos := by simp
                    card_le := by simp
                    S_sub := Finset.subset_univ _
                    K_sub := Finset.subset_univ _
                    compl_nonempty := ⟨u', Finset.notMem_singleton.mpr hu'_not_x, hu'_not_C₂⟩
                    is_comp := ⟨y₁, Finset.notMem_singleton.mpr hy₁x, rfl⟩ }
                have := hmin₀ x C₂ hcut₂
                omega
            · push Not at hM₀
              have hK₀_sub : K₀ ⊆ insert x K := fun z hz => by
                by_cases hzx : z = x
                · exact hzx ▸ Finset.mem_insert_self _ _
                · refine Finset.mem_insert_of_mem ?_
                  by_contra hzK
                  exact hzx (hM₀ z hz hzK)
              have hK_res : ∃ (c_res o_res : W), (c_res = u' ∧ o_res = w' ∨ c_res = w' ∧ o_res = u') ∧
                  v₀ ∉ compMinus H S' c_res := by
                by_cases hv₀Ku : v₀ ∈ Ku
                · exact ⟨w', u', Or.inr ⟨rfl, rfl⟩,
                    fun hv₀Kw => Finset.disjoint_left.mp hdisj_uw hv₀Ku hv₀Kw⟩
                · exact ⟨u', w', Or.inl ⟨rfl, rfl⟩, hv₀Ku⟩
              rcases hK_res with ⟨c_res, o_res, hco, hv₀_not_res⟩
              have hcK₀ : c_res ∈ K₀ := by
                rcases hco with ⟨hc1, _⟩ | ⟨hc1, _⟩
                · rw [hc1]; exact hSK.K_sub hu'K
                · rw [hc1]
                  rcases Finset.mem_union.mp hw'_in with hwK | hwS
                  · exact hSK.K_sub hwK
                  · have hwx : w' = x := by
                      rcases Finset.mem_erase.mp hwS with ⟨hwv, hwx⟩
                      rcases Finset.mem_insert.mp hwx with rfl | hwx'
                      · exact False.elim (hwv rfl)
                      · exact Finset.mem_singleton.mp hwx'
                    have hx_in_B := hSK.S_sub hxS
                    rw [hwx]
                    exact (Finset.mem_insert.mp hx_in_B).resolve_left hxv
              have hco_props : c_res ∉ S' ∧ o_res ∉ S' ∧ o_res ∉ compMinus H S' c_res := by
                rcases hco with ⟨hc1, ho1⟩ | ⟨hc1, ho1⟩
                · rw [hc1, ho1]; exact ⟨hu'S', hw'S', hw'_not_Ku⟩
                · rw [hc1, ho1]; exact ⟨hw'S', hu'S', hu'_not_Kw⟩
              let Kres := compMinus H S' c_res
              have hKres_sub_K₀ : Kres ⊆ K₀ \ S' := by
                intro z hz
                simp only [Kres, compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hz
                rcases hz with ⟨p, hp⟩
                have hp_mem : ∀ t ∈ p.support, t ∈ Kres := fun t ht => by
                  simp only [Kres, compMinus, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨p.takeUntil t ht, fun a ha => hp a (Walk.support_takeUntil_subset_support p ht ha)⟩
                have hwalk : ∀ {a b : W} (q : H.Walk a b), a ∈ K₀ →
                    (∀ t ∈ q.support, t ≠ v₀ ∧ t ∉ S') → b ∈ K₀ \ S' := by
                  intro a b q
                  induction q with
                  | nil =>
                    intro ha hq
                    exact Finset.mem_sdiff.mpr ⟨ha, (hq _ (by simp)).2⟩
                  | @cons a m d ham q ih =>
                    intro ha hq
                    have hm_ne : m ≠ v₀ := (hq m (by simp [Walk.support_cons])).1
                    have hmK₀ : m ∈ K₀ := (hK₀_closed a ha m ham).resolve_left hm_ne
                    exact ih hmK₀ (fun t ht => hq t (by simp [Walk.support_cons, ht]))
                exact hwalk p hcK₀ (fun t ht => ⟨fun h => hv₀_not_res (h ▸ hp_mem t ht), hp t ht⟩)
              have hsub_Kres : Kres ⊆ insert x ((K.erase v').erase q') := by
                intro z hz
                rcases Finset.mem_sdiff.mp (hKres_sub_K₀ hz) with ⟨hzK₀, hzS'⟩
                rcases Finset.mem_insert.mp (hK₀_sub hzK₀) with rfl | hzK
                · exact Finset.mem_insert_self _ _
                · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hzK⟩⟩)
                  · exact fun h => hzS' (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self q'))
                  · exact fun h => hzS' (h ▸ Finset.mem_insert_self v' _)
              have hcard_rhs : (insert x ((K.erase v').erase q')).card ≤ K.card - 1 := by
                have h1 := Finset.card_insert_le x ((K.erase v').erase q')
                have hq_erase : q' ∈ K.erase v' := Finset.mem_erase.mpr ⟨hqv', hqK⟩
                rw [Finset.card_erase_of_mem hq_erase, Finset.card_erase_of_mem hv'K] at h1
                omega
              have hcard_lt : Kres.card < K.card :=
                (Finset.card_le_card hsub_Kres).trans_lt (by omega)
              have hSK_res : IsCutComp H (insert v₀ K₀) K₀ S' Kres :=
                { card_pos := by omega
                  card_le := by omega
                  S_sub := hS'_sub
                  K_sub := hKres_sub_K₀.trans Finset.sdiff_subset
                  compl_nonempty := ⟨o_res, hco_props.2.1, hco_props.2.2⟩
                  is_comp := ⟨c_res, hco_props.1, rfl⟩ }
              have := hmin S' Kres hSK_res
              omega
          · have hv_not_v₀ : v ≠ v₀ := fun h => hv₀S (h ▸ Finset.mem_insert_self _ _)
            have hx_not_v₀ : x ≠ v₀ := fun h => hv₀S (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self _))
            have hvK₀ : v ∈ K₀ := (Finset.mem_insert.mp (hSK.S_sub hvS)).resolve_left hv_not_v₀
            have hxK₀ : x ∈ K₀ := (Finset.mem_insert.mp (hSK.S_sub hxS)).resolve_left hx_not_v₀
            have hv₀_not_K : v₀ ∉ K := fun h => hv₀_notK₀ (hSK.K_sub h)
            have hK_disj_out : ∀ z, z ∉ insert v₀ K₀ → z ∉ K :=
              fun z hz hzK => hz (Finset.mem_insert_of_mem (hSK.K_sub hzK))
            by_cases hv₀M : v₀ ∈ M
            · have hv₀_eraseM : v₀ ∈ M.erase v := Finset.mem_erase.mpr ⟨hv_not_v₀.symm, hv₀M⟩
              have hout_M : ∀ z, z ∉ insert v₀ K₀ → z ∈ M.erase v := by
                intro z hz
                obtain ⟨p⟩ := hHconn.preconnected z v₀
                obtain ⟨p', hp'⟩ := exists_walk_outside_cut hK₀_closed hz p
                have hzM : z ∈ M := by
                  have hzK : z ∉ K := hK_disj_out z hz
                  have hp'_notK : ∀ t ∈ p'.support, t ∉ K := fun t ht => by
                    rcases hp' t ht with rfl | ht_out
                    · exact hv₀_not_K
                    · exact hK_disj_out t ht_out
                  have hp_rev : ∀ t ∈ p'.reverse.support, t ∉ K := fun t ht =>
                    hp'_notK t (by simpa [Walk.support_reverse] using ht)
                  have hv₀_S : v₀ ∈ compMinus H K v := hv₀M
                  simp only [M, compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀_S ⊢
                  rcases hv₀_S with ⟨q, hq⟩
                  exact ⟨q.append p'.reverse, fun t ht => by
                    rcases (Walk.mem_support_append_iff q p'.reverse).mp ht with h1 | h2
                    · exact hq t h1
                    · exact hp_rev t h2⟩
                have hz_ne_v : z ≠ v := fun h => hz (h ▸ Finset.mem_insert_of_mem hvK₀)
                exact Finset.mem_erase.mpr ⟨hz_ne_v, hzM⟩
              let C₂ := compMinus H {v} u'
              have hu'_not_Mv : u' ∉ M.erase v :=
                fun h => notMem_compMinus_of_mem H hu'K (Finset.mem_erase.mp h).2
              have hC₂_disj_Mv : Disjoint C₂ (M.erase v) := by
                rw [Finset.disjoint_left]
                intro z hzC hzMv
                simp only [C₂, compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hzC
                rcases hzC with ⟨p, hp⟩
                obtain ⟨a, haMv, b, hbMv, _, hb_sup, hab⟩ :=
                  walk_exit_mem (M.erase v) p.reverse hzMv hu'_not_Mv
                rcases hM_erase_closed a haMv b hab with hbv | hb'
                · subst b; exact hp v (by simpa [Walk.support_reverse] using hb_sup) (Finset.mem_singleton_self _)
                · exact hbMv hb'
              have hC₂_sub : C₂ ⊆ K₀.erase v := by
                intro z hzC
                have hz_not_Mv : z ∉ M.erase v := Finset.disjoint_left.mp hC₂_disj_Mv hzC
                have hz_ne_v : z ≠ v := fun h => notMem_compMinus_of_mem H (h ▸ Finset.mem_singleton_self _) hzC
                have hz_in_B : z ∈ insert v₀ K₀ := by
                  by_contra hz_out
                  exact hz_not_Mv (hout_M z hz_out)
                rcases Finset.mem_insert.mp hz_in_B with rfl | hzK₀
                · exact False.elim (hz_not_Mv hv₀_eraseM)
                · exact Finset.mem_erase.mpr ⟨hz_ne_v, hzK₀⟩
              have hC₂_lt : C₂.card < K₀.card := by
                calc C₂.card ≤ (K₀.erase v).card := Finset.card_le_card hC₂_sub
                  _ = K₀.card - 1 := Finset.card_erase_of_mem hvK₀
                  _ < K₀.card := Nat.sub_lt (Finset.card_pos.mpr (isCutComp_nonempty hK₀)) zero_lt_one
              have hv₀_not_C₂ : v₀ ∉ C₂ := fun h => Finset.disjoint_left.mp hC₂_disj_Mv h hv₀_eraseM
              have hu'_not_v : u' ≠ v := fun h => Finset.disjoint_left.mp hdisj (h ▸ hvS) hu'K
              have hcut₂ : IsCutComp H Finset.univ Finset.univ {v} C₂ :=
                { card_pos := by simp
                  card_le := by simp
                  S_sub := Finset.subset_univ _
                  K_sub := Finset.subset_univ _
                  compl_nonempty := ⟨v₀, Finset.notMem_singleton.mpr hv_not_v₀.symm, hv₀_not_C₂⟩
                  is_comp := ⟨u', Finset.notMem_singleton.mpr hu'_not_v, rfl⟩ }
              have := hmin₀ v C₂ hcut₂
              omega
            · have hM_sub_K₀ : M.erase v ⊆ K₀.erase v := by
                intro z hz
                rcases Finset.mem_erase.mp hz with ⟨hzv, hzM⟩
                refine Finset.mem_erase.mpr ⟨hzv, ?_⟩
                by_contra hzK₀
                have hz_out : z ∉ insert v₀ K₀ := by
                  intro hz_in
                  rcases Finset.mem_insert.mp hz_in with rfl | hzK₀'
                  · exact hv₀M hzM
                  · exact hzK₀ hzK₀'
                obtain ⟨p⟩ := hHconn.preconnected z v₀
                obtain ⟨p', hp'⟩ := exists_walk_outside_cut hK₀_closed hz_out p
                have hp'_notK : ∀ t ∈ p'.support, t ∉ K := fun t ht => by
                  rcases hp' t ht with rfl | ht_out
                  · exact hv₀_not_K
                  · exact hK_disj_out t ht_out
                simp only [M, compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hzM
                rcases hzM with ⟨q, hq⟩
                exact hv₀M (by
                  simp only [M, compMinus, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨q.append p', fun t ht => by
                    rcases (Walk.mem_support_append_iff q p').mp ht with h1 | h2
                    · exact hq t h1
                    · exact hp'_notK t h2⟩)
              let C₁ := compMinus H {v} y₀
              have hC₁_sub : C₁ ⊆ K₀.erase v := hC_vy₀_sub.trans hM_sub_K₀
              have hC₁_lt : C₁.card < K₀.card := by
                calc C₁.card ≤ (K₀.erase v).card := Finset.card_le_card hC₁_sub
                  _ = K₀.card - 1 := Finset.card_erase_of_mem hvK₀
                  _ < K₀.card := Nat.sub_lt (Finset.card_pos.mpr (isCutComp_nonempty hK₀)) zero_lt_one
              have hv₀_not_C₁ : v₀ ∉ C₁ := fun h => hv₀_notK₀ (Finset.erase_subset v K₀ (hC₁_sub h))
              have hcut₁ : IsCutComp H Finset.univ Finset.univ {v} C₁ :=
                { card_pos := by simp
                  card_le := by simp
                  S_sub := Finset.subset_univ _
                  K_sub := Finset.subset_univ _
                  compl_nonempty := ⟨v₀, Finset.notMem_singleton.mpr hv_not_v₀.symm, hv₀_not_C₁⟩
                  is_comp := ⟨y₀, Finset.notMem_singleton.mpr hy₀_ne_v, rfl⟩ }
              have := hmin₀ v C₁ hcut₁
              omega
  · have hw_notK : w' ∉ K := by
      intro hwK
      rcases hclosed w' hwK q' hw'q' with hqS | hqK
      · exact hq'_in (Finset.mem_union_right _ hqS)
      · exact hq'_in (Finset.mem_union_left _ hqK)
    have hwS : w' ∈ S.erase v := (Finset.mem_union.mp hw'_in).resolve_left hw_notK
    rcases Finset.mem_erase.mp hwS with ⟨hwv, hwS_mem⟩
    have hS2 : S = {v, w'} := by
      have hcardS : S.card = 2 := by
        have h1 := Finset.one_lt_card.mpr ⟨v, hvS, w', hwS_mem, hwv.symm⟩
        have h2 := hSK.card_le
        omega
      exact Finset.eq_of_subset_of_card_le
        (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hwv.symm, hcardS]) |>.symm
    let S₁ : Finset W := {v', v}
    have hv'v_ne : v' ≠ v := fun h => hv'_notS (h ▸ hvS)
    have hS₁_card : S₁.card = 2 := Finset.card_pair hv'v_ne
    have hu'S₁ : u' ∉ S₁ := by
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hv'u'.ne.symm, fun h => Finset.disjoint_left.mp hdisj (h ▸ hvS) hu'K⟩
    let K₁ := compMinus H S₁ u'
    have hK₁_walk : ∀ {z : W} (p : H.Walk u' z), (∀ t ∈ p.support, t ∉ S₁) → z ∈ K.erase v' := by
      intro z p hp
      have hind : ∀ {a b : W} (q : H.Walk a b) (pre : H.Walk u' a),
          a ∈ K.erase v' → (∀ t ∈ pre.support, t ∈ K.erase v') →
          (∀ t ∈ q.support, t ∉ S₁) → b ∈ K.erase v' := by
        intro a b q
        induction q with
        | nil =>
          intro _ ha _ _
          exact ha
        | @cons x m d hxm q ih =>
          intro pre hx_er hpre hq
          have hxK : x ∈ K := (Finset.mem_erase.mp hx_er).2
          have hm_notS₁ : m ∉ S₁ := hq m (by simp [Walk.support_cons])
          have hmv' : m ≠ v' := fun h => hm_notS₁ (h ▸ Finset.mem_insert_self _ _)
          have hmv : m ≠ v := fun h => hm_notS₁ (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self _))
          have hmK : m ∈ K := by
            rcases hclosed x hxK m hxm with hmS | hmK
            · rw [hS2] at hmS
              rcases Finset.mem_insert.mp hmS with rfl | hmw
              · exact False.elim (hmv rfl)
              · have hmw' : m = w' := Finset.mem_singleton.mp hmw
                subst m
                exfalso
                have hq_avoid : v' ∈ (pre.concat hxm).support ∨ q' ∈ (pre.concat hxm).support :=
                  hsep' (pre.concat hxm)
                rcases hq_avoid with h1 | h2
                · rw [Walk.support_concat] at h1
                  rcases List.mem_append.mp h1 with h1a | h1b
                  · exact (Finset.mem_erase.mp (hpre v' h1a)).1 rfl
                  · simp only [List.mem_singleton] at h1b
                    exact hmv' h1b.symm
                · rw [Walk.support_concat] at h2
                  rcases List.mem_append.mp h2 with h2a | h2b
                  · have hqK' := (Finset.mem_erase.mp (hpre q' h2a)).2
                    exact hq'_in (Finset.mem_union_left _ hqK')
                  · simp only [List.mem_singleton] at h2b
                    exact hw'q'.ne h2b.symm
            · exact hmK
          have hm_er : m ∈ K.erase v' := Finset.mem_erase.mpr ⟨hmv', hmK⟩
          refine ih (pre.concat hxm) hm_er (fun t ht => ?_) (fun t ht => hq t (by simp [Walk.support_cons, ht]))
          rw [Walk.support_concat] at ht
          rcases List.mem_append.mp ht with ht1 | ht2
          · exact hpre t ht1
          · simp only [List.mem_singleton] at ht2; subst ht2; exact hm_er
      exact hind p .nil (Finset.mem_erase.mpr ⟨hv'u'.ne.symm, hu'K⟩) (fun t ht => by
        simp only [Walk.support_nil, List.mem_singleton] at ht
        subst ht
        exact Finset.mem_erase.mpr ⟨hv'u'.ne.symm, hu'K⟩) hp
    have hK₁_sub : K₁ ⊆ K.erase v' := by
      intro z hz
      simp only [K₁, compMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨p, hp⟩
      exact hK₁_walk p hp
    have hK₁_lt : K₁.card < K.card := by
      calc K₁.card ≤ (K.erase v').card := Finset.card_le_card hK₁_sub
        _ = K.card - 1 := Finset.card_erase_of_mem hv'K
        _ < K.card := Nat.sub_lt (by omega) zero_lt_one
    have hS₁_sub : S₁ ⊆ B := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzv
      · rcases hBK₀ with ⟨rfl, rfl, _⟩ | ⟨v₀, rfl, _, _⟩
        · exact Finset.mem_univ _
        · exact Finset.mem_insert_of_mem (hSK.K_sub hv'K)
      · rw [Finset.mem_singleton] at hzv
        subst hzv
        exact hSK.S_sub hvS
    have hw'_not_S₁ : w' ∉ S₁ := by
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hv'w'.ne.symm, hwv⟩
    have hw'_not_K₁ : w' ∉ K₁ := fun h => hw_notK (Finset.erase_subset v' K (hK₁_sub h))
    have hSK₁ : IsCutComp H B K₀ S₁ K₁ :=
      { card_pos := by omega
        card_le := by omega
        S_sub := hS₁_sub
        K_sub := hK₁_sub.trans ((Finset.erase_subset v' K).trans hSK.K_sub)
        compl_nonempty := ⟨w', hw'_not_S₁, hw'_not_K₁⟩
        is_comp := ⟨u', hu'S₁, rfl⟩ }
    have := hmin S₁ K₁ hSK₁
    omega

private lemma contradiction_of_regular_cliqueFree_noP3_sep {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ}
    (hHconn : H.Connected) (hr3 : 3 ≤ r)
    (hreg : ∀ v : W, H.degree v = r)
    (hcf : H.CliqueFree (r + 1))
    (hnoP3 : ∀ v u z w, H.Adj v u → H.Adj v z → H.Adj v w →
      H.Adj u z → H.Adj z w → u ≠ w → H.Adj u w)
    (hsep : ∀ v u w, H.Adj v u → H.Adj v w → u ≠ w → ¬ H.Adj u w →
      ∃ q, H.Adj w q ∧ q ≠ v ∧ ∀ p : H.Walk u w, v ∈ p.support ∨ q ∈ p.support) :
    False := by
  by_cases h1 : HasOneCut H
  · let Bad1 (m : ℕ) : Prop := ∃ v₀ K₀, IsCutComp H Finset.univ Finset.univ {v₀} K₀ ∧ K₀.card = m
    have hex1 : ∃ m, Bad1 m := by
      rcases h1 with ⟨v₀, K₀, h⟩
      exact ⟨K₀.card, v₀, K₀, h, rfl⟩
    let m₀ := Nat.find hex1
    rcases Nat.find_spec hex1 with ⟨v₀, K₀, hK₀, hm₀⟩
    have hmin₀ : ∀ v₁ K₁, IsCutComp H Finset.univ Finset.univ {v₁} K₁ → K₀.card ≤ K₁.card := by
      intro v₁ K₁ h₁
      rw [hm₀]
      exact Nat.find_min' hex1 ⟨v₁, K₁, h₁, rfl⟩
    have hSK₀ : IsCutComp H (insert v₀ K₀) K₀ {v₀} K₀ :=
      { card_pos := by simp
        card_le := by simp
        S_sub := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
        K_sub := Finset.Subset.rfl
        compl_nonempty := hK₀.compl_nonempty
        is_comp := hK₀.is_comp }
    exact contradiction_of_regular_cut_min H hHconn hr3 hreg hcf hnoP3 hsep (insert v₀ K₀) K₀
      (Or.inr ⟨v₀, rfl, hK₀, hmin₀⟩) ⟨{v₀}, K₀, hSK₀⟩
  · obtain ⟨v⟩ := hHconn.nonempty
    obtain ⟨u, w, huN, hwN, huw_ne, hnuw⟩ := exists_nonadj_nbr_pair H (hreg v) hcf
    obtain ⟨q, hwq, hqv, hsep'⟩ := hsep v u w huN hwN huw_ne hnuw
    let S₁ : Finset W := {v, q}
    have huS₁ : u ∉ S₁ := by
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨huN.ne.symm, fun h => hnuw (h ▸ hwq.symm)⟩
    have hwS₁ : w ∉ S₁ := by
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hwN.ne.symm, hwq.ne⟩
    let K₁ := compMinus H S₁ u
    have hw_not_K₁ : w ∉ K₁ := by
      simp only [K₁, compMinus, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      intro p hp
      rcases hsep' p with h1' | h2'
      · exact hp v h1' (Finset.mem_insert_self _ _)
      · exact hp q h2' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hSK₁ : IsCutComp H Finset.univ Finset.univ S₁ K₁ :=
      { card_pos := by rw [Finset.card_pair hqv.symm]; omega
        card_le := by rw [Finset.card_pair hqv.symm]
        S_sub := Finset.subset_univ _
        K_sub := Finset.subset_univ _
        compl_nonempty := ⟨w, hwS₁, hw_not_K₁⟩
        is_comp := ⟨u, huS₁, rfl⟩ }
    exact contradiction_of_regular_cut_min H hHconn hr3 hreg hcf hnoP3 hsep Finset.univ Finset.univ
      (Or.inl ⟨rfl, rfl, h1⟩) ⟨S₁, K₁, hSK₁⟩

end PureGraphCutContradiction

section MainTheorem

open Classical

/-- Kostochka–Nakprasit vertex extension lemma (`[KN05]` Theorem 2): if `G \ {x}` has a proper
`r`-coloring with one class of size `s - 1` and `r - 1` classes of size `s`, and `G` has
`Δ ≤ r`, `K_{r+1}`-freeness, and `|V| = r * s` (`r ≥ 3`, `s ≥ 1`), then `G` admits either
an equitable `r`-coloring or a nearly equitable `r`-coloring. -/
theorem kn_vertex_extension {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r s : ℕ} (hr : 3 ≤ r) (_hs : 1 ≤ s) (_hcard : Fintype.card V = r * s)
    (hdeg : G.maxDegree ≤ r) (hcf : G.CliqueFree (r + 1)) (x : V)
    (hex : ∃ c₀ : {v : V // v ≠ x} → Fin r,
      (∀ u v, (G.induce {v : V | v ≠ x}).Adj u v → c₀ u ≠ c₀ v) ∧
      (∃ i₀ : Fin r,
        (Finset.univ.filter (fun v => c₀ v = i₀)).card + 1 = s ∧
        ∀ j : Fin r, j ≠ i₀ → (Finset.univ.filter (fun v => c₀ v = j)).card = s)) :
    EquitablyColorableFin G r ∨ ∃ c iS iL, IsNearColoring G r s c iS iL := by
  by_contra hfail
  rcases hex with ⟨c₀, hc₀_prop, i₀, hc₀_i₀, hc₀_other⟩
  let cInit : V → Fin r := fun v => if hv : v ≠ x then c₀ ⟨v, hv⟩ else i₀
  have hcard_init : ∀ k : Fin r,
      (Finset.univ.filter (fun v => v ≠ x ∧ cInit v = k)).card =
      (Finset.univ.filter (fun v : {v : V // v ≠ x} => c₀ v = k)).card := by
    intro k
    let e : {v : V // v ≠ x ∧ cInit v = k} ≃ {v : {v : V // v ≠ x} // c₀ v = k} :=
      { toFun := fun ⟨v, hvx, hcv⟩ => ⟨⟨v, hvx⟩, by simpa [cInit, hvx] using hcv⟩
        invFun := fun ⟨⟨v, hvx⟩, hcv⟩ => ⟨v, hvx, by simpa [cInit, hvx] using hcv⟩
        left_inv := fun ⟨v, hvx, hcv⟩ => rfl
        right_inv := fun ⟨⟨v, hvx⟩, hcv⟩ => rfl }
    rw [← Fintype.card_subtype (fun v => v ≠ x ∧ cInit v = k),
      ← Fintype.card_subtype (fun v : {v : V // v ≠ x} => c₀ v = k)]
    exact Fintype.card_congr e
  let st₀ : KNState G r s i₀ :=
    { u := x
      c := cInit
      proper := fun a b ha hb hab => by
        have hadj : (G.induce {v : V | v ≠ x}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
        simpa [cInit, ha, hb] using hc₀_prop ⟨a, ha⟩ ⟨b, hb⟩ hadj
      size_i₀ := by rw [hcard_init i₀]; exact hc₀_i₀
      size_other := fun j hj => by rw [hcard_init j]; exact hc₀_other j hj }
  have hno : ∀ st : KNState G r s i₀, ¬ KNWin st := fun st hwin =>
    hfail (outcome_of_knWin st hwin)
  let W := {v : V // G.Reachable x v}
  let H : SimpleGraph W := G.induce {v : V | G.Reachable x v}
  have hHconn : H.Connected :=
    { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        have reach_x : ∀ {v : V} (hv : G.Reachable x v), H.Reachable ⟨x, .refl x⟩ ⟨v, hv⟩ := by
          intro v ⟨p⟩
          have hp : ∀ t ∈ p.support, t ∈ {v : V | G.Reachable x v} := fun t ht =>
            Walk.reachable (p.takeUntil t ht)
          exact ⟨Walk.induce {v : V | G.Reachable x v} p hp⟩
        exact (reach_x ha).symm.trans (reach_x hb)
      nonempty := ⟨⟨x, .refl x⟩⟩ }
  have hstate : ∀ v : W, ∃ st : KNState G r s i₀, st.u = v.1 := fun ⟨v, ⟨p⟩⟩ => by
    obtain ⟨st, _, hst⟩ := state_of_walk hdeg hno st₀ p
    exact ⟨st, hst⟩
  have hreg : ∀ v : W, H.degree v = r := by
    intro v
    obtain ⟨st, hst⟩ := hstate v
    have hdegG : G.degree v.1 = r := by
      rw [← hst]
      exact (degree_and_unique_color_of_not_win hdeg st (hno st)).1
    let eN : H.neighborSet v ≃ G.neighborSet v.1 :=
      { toFun := fun ⟨y, hy⟩ => ⟨y.1, hy⟩
        invFun := fun ⟨y, hy⟩ => ⟨⟨y, v.2.trans hy.reachable⟩, hy⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    have h1 : Fintype.card (H.neighborSet v) = Fintype.card (G.neighborSet v.1) :=
      Fintype.card_congr eN
    rw [h1, SimpleGraph.card_neighborSet_eq_degree]
    exact hdegG
  have hcfH : H.CliqueFree (r + 1) := by
    intro t ht
    apply hcf (t.map (@Embedding.induce _ G {v : V | G.Reachable x v}).toEmbedding)
    refine ⟨fun a ha b hb hab => ?_, ?_⟩
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      exact ht.isClique ha' hb' (fun h => hab (congrArg Subtype.val h))
    · rw [Finset.card_map]
      exact ht.card_eq
  have hnoP3H : ∀ v u z w : W, H.Adj v u → H.Adj v z → H.Adj v w →
      H.Adj u z → H.Adj z w → u ≠ w → H.Adj u w := by
    intro v u z w hvu hvz hvw huz hzw huw
    obtain ⟨st, hst⟩ := hstate v
    by_contra hnuw
    exact no_induced_P3_of_not_win hdeg hno st hst hvu hvz hvw huz hzw hnuw
      (fun h => huw (Subtype.ext h))
  have hsepH : ∀ v u w : W, H.Adj v u → H.Adj v w → u ≠ w → ¬ H.Adj u w →
      ∃ q : W, H.Adj w q ∧ q ≠ v ∧ ∀ p : H.Walk u w, v ∈ p.support ∨ q ∈ p.support := by
    intro v u w hvu hvw huw hnuw
    obtain ⟨st, hst⟩ := hstate v
    obtain ⟨qG, hwqG, hqvG, hsepG⟩ :=
      sep_of_not_win hdeg hno st hst hvu hvw (fun h => huw (Subtype.ext h)) hnuw
    let q : W := ⟨qG, v.2.trans ((show G.Adj v.1 w.1 from hvw).reachable.trans hwqG.reachable)⟩
    refine ⟨q, hwqG, fun h => hqvG (congrArg Subtype.val h), fun p => ?_⟩
    have hsup := Walk.support_map (Embedding.induce {v : V | G.Reachable x v}).toHom p
    have hsep_p : v.1 ∈ (Walk.map (Embedding.induce {v : V | G.Reachable x v}).toHom p).support ∨
        qG ∈ (Walk.map (Embedding.induce {v : V | G.Reachable x v}).toHom p).support := hsepG _
    rcases hsep_p with h1 | h2
    · left
      rw [hsup, List.mem_map] at h1
      rcases h1 with ⟨t, ht, htv⟩
      have htv' : t = v := Subtype.ext htv
      subst t
      exact ht
    · right
      rw [hsup, List.mem_map] at h2
      rcases h2 with ⟨t, ht, htq⟩
      have htq' : t = q := Subtype.ext htq
      subst t
      exact ht
  exact contradiction_of_regular_cliqueFree_noP3_sep H hHconn hr hreg hcfH hnoP3H hsepH

end MainTheorem

end KKOre.KNExtension

