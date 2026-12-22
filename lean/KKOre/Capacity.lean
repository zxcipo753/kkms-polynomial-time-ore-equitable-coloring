module

public import KKOre.ExchangeRuns
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 10: Counting the Ends of the Exchanges (`cap`, `loss`, `cost`)

Formalizes Section 10 of `main.tex` (lines 1779–1918):
- Part 1: History recovery (`history_recovery`) — the last ordered edge `(u, z)` at a fixed
  helper `H` uniquely determines the entire ordered exchange history back to the root `v`,
  simultaneously for all `b ≥ 2`!
- Part 2: Endpoint capacity and multiplicity (Lemma 10.1 `cap`):
  - `ordinary_endpoint_cap`: at most `b` distinct last edges end at any ordinary endpoint `z ∈ H₀`
  - `multiplicity_isolated_root_unique`: a doubled `t = 0` first stop cannot share its endpoint
    with any different exchange history
  - `triangle_endpoint_unique`: at `b = 2`, a triangle-stop endpoint `p ∈ H₀` admits at most
    one distinct last edge (hence at most `2` counted runs)
  - `weighted_endpoint_cap`: unified weighted multiplicity bound `≤ b`
- Part 3: Global comparison inequality (eq. (12) `cost`) and surplus contradiction engines
  connecting directly to `KKOre.Poly` (`CapacityPoly.lean`) for Sections 11, 12, and 13!
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate
open KKOre.Poly

namespace KKOre

section HistoryRecovery
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r}

/-- Ordered sequence of exchange pairs `(u_0, p_0), ..., (u_k, p_k)` of an `ActiveRun`. -/
def ActiveRun.exchanges {v : V} {he : HelperExitData G c₀ iS X H v}
    (ar : ActiveRun G c₀ iS X H v he) : List (V × V) :=
  ar.prev.map (fun rp => (rp.u_dep, rp.p_ins)) ++ [(ar.u_last, ar.p_last)]

private def HeadMatch {V : Type*} (L : List (RunPiece V)) (u p v : V) : Prop :=
  match L with
  | [] => u = v
  | rp :: _ => rp.u_next = u ∧ rp.p_next = p

/-- Helper: given a list of reversed `RunPiece`s from two active runs `ar₁, ar₂` at the same helper `H`
(from roots `v₁, v₂` doubling at `X`), if the backward boundary `(u_cur, p_cur)` agrees, then the entire
remaining reversed lists agree (and the roots agree)! -/
private lemma recover_rev_lists
    {v₁ v₂ : V} {he₁ : HelperExitData G c₀ iS X H v₁} {he₂ : HelperExitData G c₀ iS X H v₂}
    (ar₁ : ActiveRun G c₀ iS X H v₁ he₁) (ar₂ : ActiveRun G c₀ iS X H v₂ he₂)
    (hX_er : X ∈ (accClasses G c₀ iS).erase H)
    (hv₁_X2 : 2 ≤ (N_in G (colorClass c₀ X) v₁).card)
    (hv₂_X2 : 2 ≤ (N_in G (colorClass c₀ X) v₂).card)
    (L₁ L₂ : List (RunPiece V)) (u_cur p_cur : V)
    (hL₁_sub : ∀ rp ∈ L₁, rp ∈ ar₁.prev) (hL₂_sub : ∀ rp ∈ L₂, rp ∈ ar₂.prev)
    (hL₁_head : HeadMatch L₁ u_cur p_cur v₁)
    (hL₂_head : HeadMatch L₂ u_cur p_cur v₂)
    (hL₁_ch : L₁.IsChain (fun r_hi r_lo => r_lo.u_next = r_hi.u_dep ∧ r_lo.p_next = r_hi.p_ins))
    (hL₂_ch : L₂.IsChain (fun r_hi r_lo => r_lo.u_next = r_hi.u_dep ∧ r_lo.p_next = r_hi.p_ins))
    (hL₁_end : ∀ h : L₁ ≠ [], (L₁.getLast h).u_dep = v₁)
    (hL₂_end : ∀ h : L₂ ≠ [], (L₂.getLast h).u_dep = v₂) :
    L₁ = L₂ ∧ v₁ = v₂ := by
  induction L₁ generalizing L₂ u_cur p_cur with
  | nil =>
    cases L₂ with
    | nil =>
      exact ⟨rfl, hL₁_head.symm.trans hL₂_head⟩
    | cons rp₂ rest₂ =>
      exfalso
      have hsolo := (ar₂.hprev_props rp₂ (hL₂_sub rp₂ (by simp))).2.2.2.2.2.2.2.2.2.2.1 rp₂.u_next
        (ar₂.hprev_props rp₂ (hL₂_sub rp₂ (by simp))).2.2.1 |>.2 X hX_er
      dsimp only [HeadMatch] at hL₁_head hL₂_head
      rw [hL₂_head.1, hL₁_head] at hsolo
      omega
  | cons rp₁ rest₁ ih =>
    cases L₂ with
    | nil =>
      exfalso
      have hsolo := (ar₁.hprev_props rp₁ (hL₁_sub rp₁ (by simp))).2.2.2.2.2.2.2.2.2.2.1 rp₁.u_next
        (ar₁.hprev_props rp₁ (hL₁_sub rp₁ (by simp))).2.2.1 |>.2 X hX_er
      dsimp only [HeadMatch] at hL₁_head hL₂_head
      rw [hL₁_head.1, hL₂_head] at hsolo
      omega
    | cons rp₂ rest₂ =>
      dsimp only [HeadMatch] at hL₁_head hL₂_head
      have hrp₁ := hL₁_sub rp₁ (by simp)
      have hrp₂ := hL₂_sub rp₂ (by simp)
      rcases ar₁.hprev_props rp₁ hrp₁ with ⟨_, hp₁Q, hu₁Q, hpu₁, _, _, hcomp₁, _, _, _, hsat₁, _⟩
      rcases ar₂.hprev_props rp₂ hrp₂ with ⟨_, hp₂Q, hu₂Q, hpu₂, _, _, hcomp₂, _, _, _, hsat₂, _⟩
      rcases ar₁.hprev_nbrs rp₁ hrp₁ with ⟨hp₁_ne, hu₁_notP, hH₁, hB₁⟩
      rcases ar₂.hprev_nbrs rp₂ hrp₂ with ⟨hp₂_ne, hu₂_notP, hH₂, hB₂⟩
      have hu_eq : rp₁.u_next = rp₂.u_next := hL₁_head.1.trans hL₂_head.1.symm
      have hpnext_eq : rp₁.p_next = rp₂.p_next := hL₁_head.2.trans hL₂_head.2.symm
      -- Step 1: Recover `rp₁.p_ins = rp₂.p_ins` from `N_in G H₀ u_next = {p_ins, p_next}`!
      have hp_eq : rp₁.p_ins = rp₂.p_ins := by
        have hpair : ({rp₁.p_ins, rp₁.p_next} : Finset V) = {rp₂.p_ins, rp₂.p_next} := by
          rw [← hH₁, ← hH₂, hu_eq]
        have hmem : rp₁.p_ins ∈ ({rp₂.p_ins, rp₂.p_next} : Finset V) := by
          rw [← hpair]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact h1
        · exact False.elim (hp₁_ne ((Finset.mem_singleton.mp h2).trans hpnext_eq.symm))
      -- Step 2: Recover `P₁ := rp₁.Q.erase rp₁.p_ins = rp₂.Q.erase rp₂.p_ins =: P₂` (unified for all `b ≥ 2`!)
      -- Every vertex in `P₁` is solo at `X`, hence `≠ v₂`, so `P₁ ⊆ B₀.erase v₂`; since `P₁` is connected
      -- and meets `P₂` at `u_cur` while `P₂` is closed in `B₀.erase v₂`, `P₁ ⊆ P₂` (and symmetrically `P₂ ⊆ P₁`)!
      have hP_sub : ∀ {w₁ w₂ : V} {A B : Finset V},
          IsCompIn G ((Bset G c₀ iS).erase w₁) A →
          IsCompIn G ((Bset G c₀ iS).erase w₂) B →
          (∀ z ∈ A, z ≠ w₂) →
          u_cur ∈ A → u_cur ∈ B → A ⊆ B := by
        intro w₁ w₂ A B hA hB hno2 huA huB z hzA
        rcases hA.2.2.1 ⟨u_cur, Finset.mem_coe.mpr huA⟩ ⟨z, Finset.mem_coe.mpr hzA⟩ with ⟨q⟩
        have hwalk : ∀ {a b' : ↥(A : Set V)}, (G.induce (A : Set V)).Walk a b' → a.1 ∈ B → b'.1 ∈ B := by
          intro a b' q'; induction q' with
          | nil => exact id
          | @cons a₁ a₂ _ h12 _ ih =>
            intro ha1
            have ha2_in : a₂.1 ∈ (Bset G c₀ iS).erase w₂ :=
              Finset.mem_erase.mpr ⟨hno2 a₂.1 (Finset.mem_coe.mp a₂.2),
                (Finset.mem_erase.mp (hA.2.1 (Finset.mem_coe.mp a₂.2))).2⟩
            exact ih (hB.2.2.2 a₁.1 ha1 a₂.1 ha2_in h12)
        exact hwalk q huB
      have hu_in_P₁ : u_cur ∈ rp₁.Q.erase rp₁.p_ins :=
        Finset.mem_erase.mpr ⟨hL₁_head.1 ▸ hpu₁.ne.symm, hL₁_head.1 ▸ hu₁Q⟩
      have hu_in_P₂ : u_cur ∈ rp₂.Q.erase rp₂.p_ins :=
        Finset.mem_erase.mpr ⟨hL₂_head.1 ▸ hpu₂.ne.symm, hL₂_head.1 ▸ hu₂Q⟩
      have hP₁_no_v₂ : ∀ z ∈ rp₁.Q.erase rp₁.p_ins, z ≠ v₂ := fun z hz hEq => by
        have h1 := (hsat₁ z (Finset.mem_erase.mp hz).2).2 X hX_er
        rw [hEq] at h1; omega
      have hP₂_no_v₁ : ∀ z ∈ rp₂.Q.erase rp₂.p_ins, z ≠ v₁ := fun z hz hEq => by
        have h1 := (hsat₂ z (Finset.mem_erase.mp hz).2).2 X hX_er
        rw [hEq] at h1; omega
      have hP_eq : rp₁.Q.erase rp₁.p_ins = rp₂.Q.erase rp₂.p_ins :=
        Finset.Subset.antisymm
          (hP_sub hcomp₁ hcomp₂ hP₁_no_v₂ hu_in_P₁ hu_in_P₂)
          (hP_sub hcomp₂ hcomp₁ hP₂_no_v₁ hu_in_P₂ hu_in_P₁)
      have hQ_eq : rp₁.Q = rp₂.Q := by
        rw [← Finset.insert_erase hp₁Q, ← Finset.insert_erase hp₂Q, hP_eq, hp_eq]
      -- Step 3: Recover `rp₁.u_dep = rp₂.u_dep` from `N_in G B₀ p_ins = insert u_dep (N_in G P p_ins)`!
      have hudep_eq : rp₁.u_dep = rp₂.u_dep := by
        have hN_eq : insert rp₁.u_dep (N_in G (rp₁.Q.erase rp₁.p_ins) rp₁.p_ins) =
            insert rp₂.u_dep (N_in G (rp₁.Q.erase rp₁.p_ins) rp₁.p_ins) := by
          rw [← hB₁, hp_eq, hB₂, hQ_eq]
        have hu1_notN : rp₁.u_dep ∉ N_in G (rp₁.Q.erase rp₁.p_ins) rp₁.p_ins := fun h => hu₁_notP (mem_N_in.mp h).2
        have hmem : rp₁.u_dep ∈ insert rp₂.u_dep (N_in G (rp₁.Q.erase rp₁.p_ins) rp₁.p_ins) := by
          rw [← hN_eq]; exact Finset.mem_insert_self _ _
        exact (Finset.mem_insert.mp hmem).resolve_right hu1_notN
      have hrp_eq : rp₁ = rp₂ := by
        cases rp₁; cases rp₂; simp only [RunPiece.mk.injEq] at hudep_eq hp_eq hQ_eq hu_eq hpnext_eq ⊢
        exact ⟨hudep_eq, hp_eq, hQ_eq, hu_eq, hpnext_eq⟩
      -- Step 4: Recurse on `(rest₁, rest₂)` at `(rp₁.u_dep, rp₁.p_ins)`!
      have hrest₁_head : HeadMatch rest₁ rp₁.u_dep rp₁.p_ins v₁ := by
        cases rest₁ with
        | nil =>
          have h := hL₁_end (List.cons_ne_nil _ _)
          simpa [HeadMatch] using h
        | cons r₁' _ =>
          rw [List.isChain_cons_cons] at hL₁_ch; exact hL₁_ch.1
      have hrest₂_head : HeadMatch rest₂ rp₁.u_dep rp₁.p_ins v₂ := by
        rw [hudep_eq, hp_eq]
        cases rest₂ with
        | nil =>
          have h := hL₂_end (List.cons_ne_nil _ _)
          simpa [HeadMatch] using h
        | cons r₂' _ =>
          rw [List.isChain_cons_cons] at hL₂_ch; exact hL₂_ch.1
      have hrest₁_ch : rest₁.IsChain (fun r_hi r_lo => r_lo.u_next = r_hi.u_dep ∧ r_lo.p_next = r_hi.p_ins) :=
        hL₁_ch.tail
      have hrest₂_ch : rest₂.IsChain (fun r_hi r_lo => r_lo.u_next = r_hi.u_dep ∧ r_lo.p_next = r_hi.p_ins) :=
        hL₂_ch.tail
      have hrest₁_end : ∀ h : rest₁ ≠ [], (rest₁.getLast h).u_dep = v₁ := fun h => by
        have hlast := hL₁_end (List.cons_ne_nil _ _)
        simpa [List.getLast_cons h] using hlast
      have hrest₂_end : ∀ h : rest₂ ≠ [], (rest₂.getLast h).u_dep = v₂ := fun h => by
        have hlast := hL₂_end (List.cons_ne_nil _ _)
        simpa [List.getLast_cons h] using hlast
      rcases ih rest₂ rp₁.u_dep rp₁.p_ins
        (fun rp hrp => hL₁_sub rp (List.mem_cons_of_mem _ hrp))
        (fun rp hrp => hL₂_sub rp (List.mem_cons_of_mem _ hrp))
        hrest₁_head hrest₂_head hrest₁_ch hrest₂_ch hrest₁_end hrest₂_end with ⟨hrest_eq, hv_eq⟩
      exact ⟨by rw [hrp_eq, hrest_eq], hv_eq⟩

/-- **Lemma 10.1 (`cap`), Part 1 — History Recovery**:
At a fixed helper `H`, the last ordered edge `(u_last, p_last)` of an `ActiveRun` (from any root
doubling at `X`) UNIQUELY determines the entire ordered exchange sequence `prev`, the root `v`,
and every intermediate hard piece `Q_i`! -/
theorem history_recovery
    {v₁ v₂ : V} {he₁ : HelperExitData G c₀ iS X H v₁} {he₂ : HelperExitData G c₀ iS X H v₂}
    (ar₁ : ActiveRun G c₀ iS X H v₁ he₁) (ar₂ : ActiveRun G c₀ iS X H v₂ he₂)
    (hv₁_X2 : 2 ≤ (N_in G (colorClass c₀ X) v₁).card)
    (hv₂_X2 : 2 ≤ (N_in G (colorClass c₀ X) v₂).card)
    (hu_eq : ar₁.u_last = ar₂.u_last) (hp_eq : ar₁.p_last = ar₂.p_last) :
    ar₁.prev = ar₂.prev ∧ v₁ = v₂ ∧ ar₁.exchanges = ar₂.exchanges := by
  have hX_er : X ∈ (accClasses G c₀ iS).erase H := by
    cases he₁ with
    | terminal d => exact Finset.mem_erase.mpr ⟨d.hH_ne_X.symm, d.hX_term.1⟩
    | onlyExit d => exact d.h𝒰_sub d.hX_mem
  have hrev_ch : ∀ {L : List (RunPiece V)},
      L.IsChain (fun r₁ r₂ => r₁.u_next = r₂.u_dep ∧ r₁.p_next = r₂.p_ins) →
      L.reverse.IsChain (fun r_hi r_lo => r_lo.u_next = r_hi.u_dep ∧ r_lo.p_next = r_hi.p_ins) := by
    intro L hL
    rw [List.isChain_reverse]
    exact hL
  have hhead_rev : ∀ {v : V} {he : HelperExitData G c₀ iS X H v} (ar : ActiveRun G c₀ iS X H v he),
      HeadMatch ar.prev.reverse ar.u_last ar.p_last v := by
    intro v he ar
    cases hrev : ar.prev.reverse with
    | nil =>
      have hnil : ar.prev = [] := List.reverse_eq_nil_iff.mp hrev
      exact ar.hdep_chain.1 hnil
    | cons rp rest =>
      have hne : ar.prev ≠ [] := fun h => by simp [h] at hrev
      have hrp : rp = ar.prev.getLast hne := by
        have h1 : (ar.prev.reverse).head? = ar.prev.getLast? := List.head?_reverse
        rw [hrev, List.head?_cons, List.getLast?_eq_some_getLast hne] at h1
        exact Option.some.inj h1
      rw [hrp]; exact ⟨(ar.hchain.1 hne).2.1, (ar.hchain.1 hne).2.2⟩
  have hend_rev : ∀ {v : V} {he : HelperExitData G c₀ iS X H v} (ar : ActiveRun G c₀ iS X H v he)
      (h : ar.prev.reverse ≠ []), (ar.prev.reverse.getLast h).u_dep = v := by
    intro v he ar h
    have hne : ar.prev ≠ [] := fun h0 => h (by simp [h0])
    have h1 : ar.prev.reverse.getLast h = ar.prev.head hne := List.getLast_reverse _
    rw [h1]; exact (ar.hchain.1 hne).1
  have hL₂_hd : HeadMatch ar₂.prev.reverse ar₁.u_last ar₁.p_last v₂ := by
    rw [hu_eq, hp_eq]; exact hhead_rev ar₂
  rcases recover_rev_lists ar₁ ar₂ hX_er hv₁_X2 hv₂_X2
    ar₁.prev.reverse ar₂.prev.reverse ar₁.u_last ar₁.p_last
    (fun rp hrp => List.mem_reverse.mp hrp) (fun rp hrp => List.mem_reverse.mp hrp)
    (hhead_rev ar₁) hL₂_hd (hrev_ch ar₁.hchain.2) (hrev_ch ar₂.hchain.2)
    (hend_rev ar₁) (hend_rev ar₂) with ⟨hrev_eq, hv_eq⟩
  have hprev_eq : ar₁.prev = ar₂.prev := List.reverse_injective hrev_eq
  refine ⟨hprev_eq, hv_eq, ?_⟩
  unfold ActiveRun.exchanges
  rw [hprev_eq, hu_eq, hp_eq]

end HistoryRecovery

/-! ## Part 2: Endpoint Capacity & Multiplicity (Lemma 10.1 `cap`) -/

section EndpointCap
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r s : ℕ} {c₀ : V → Fin r} {iS iL X H : Fin r}

private lemma missesTested_root {v : V} (he : HelperExitData G c₀ iS X H v) :
    he.MissesTestedWitnesses v := by
  cases he with
  | terminal _ => trivial
  | onlyExit d =>
    intro U hU
    rcases d.hpath_test U hU with ⟨U_last, hU_last, hreach, w_last, hw_mem, hw_H0, hw_v, hw_ns⟩
    exact ⟨U_last, hU_last, hreach, w_last, hw_mem, hw_H0, hw_v, hw_v, hw_ns⟩

private lemma missesTested_of_solo {v u : V} (he : HelperExitData G c₀ iS X H v)
    (huB : u ∈ Bset G c₀ iS)
    (hsolo : ∀ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) u).card = 1) :
    he.MissesTestedWitnesses u := by
  cases he with
  | terminal _ => trivial
  | onlyExit d =>
    intro U hU
    rcases d.hpath_test U hU with ⟨U_last, hU_last, hreach, w_last, hw_mem, hw_H0, hw_v, hw_ns⟩
    refine ⟨U_last, hU_last, hreach, w_last, hw_mem, hw_H0, hw_v, ?_, hw_ns⟩
    intro hadj
    have h1 := hsolo U_last (d.h𝒰_sub hU_last)
    have hw_in : w_last ∈ N_in G (colorClass c₀ U_last) u := mem_N_in.mpr ⟨hadj.symm, hw_mem⟩
    rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
    have hwy : w_last = y := Finset.mem_singleton.mp (hy ▸ hw_in)
    exact hw_ns u huB (by rwa [hwy])

private lemma deg_ge_acc_add_one_of_X2 {u : V} (huB : u ∈ Bset G c₀ iS)
    (hXacc : X ∈ accClasses G c₀ iS) (hX2 : 2 ≤ (N_in G (colorClass c₀ X) u).card) :
    accCount G c₀ iS + 1 ≤ G.degree u := by
  have hdisj : Set.PairwiseDisjoint (accClasses G c₀ iS : Set (Fin r)) (fun Y => N_in G (colorClass c₀ Y) u) := by
    intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
  have hsub : (accClasses G c₀ iS).biUnion (fun Y => N_in G (colorClass c₀ Y) u) ⊆ G.neighborFinset u := by
    intro q hq; rcases Finset.mem_biUnion.mp hq with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset u q).mpr (mem_N_in.mp hqY).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, SimpleGraph.card_neighborFinset_eq_degree, ← Finset.add_sum_erase _ _ hXacc] at hc
  have hrest : accCount G c₀ iS - 1 ≤ ∑ Y ∈ (accClasses G c₀ iS).erase X, (N_in G (colorClass c₀ Y) u).card := by
    have her : ((accClasses G c₀ iS).erase X).card = accCount G c₀ iS - 1 := by
      rw [Finset.card_erase_of_mem hXacc]; rfl
    calc accCount G c₀ iS - 1 = ∑ _Y ∈ (accClasses G c₀ iS).erase X, 1 := by simp [her]
      _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
          rcases Bset_meets_acc huB (Finset.mem_erase.mp hY).2 with ⟨q, hqY, huq⟩
          exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨huq, hqY⟩⟩)
  have ha := accCount_pos G c₀ iS; omega

/-- **Lemma 10.1 (`cap`), Part 2 — Ordinary Endpoint Cap (Avoid-generalized)**:
Allows EITHER `2 ≤ (N_in G X₀ z).card` OR a non-endpoint neighbor `v_f ∈ B₀ \ S_ends` of a nonlarge `z`. -/
theorem ordinary_endpoint_cap_avoid
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (hclean : IsClean G c₀ iS)
    {z : V} (hzH : z ∈ colorClass c₀ H)
    (hHacc : H ∈ accClasses G c₀ iS) (hX_er : X ∈ (accClasses G c₀ iS).erase H)
    (hz_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) z)
    (S_ends : Finset V)
    (hz_X2_or : 2 ≤ (N_in G (colorClass c₀ X) z).card ∨
      ∃ v_f ∈ Bset G c₀ iS, G.Adj z v_f ∧ v_f ∉ S_ends ∧ ¬ IsLarge G r z)
    (hS : ∀ u ∈ S_ends, ∃ (v : V) (he : HelperExitData G c₀ iS X H v)
      (ar : ActiveRun G c₀ iS X H v he),
      2 ≤ (N_in G (colorClass c₀ X) v).card ∧ ar.u_last = u ∧ ar.p_last = z) :
    S_ends.card ≤ inaccCount G c₀ iS := by
  let b := inaccCount G c₀ iS
  have hnear := hmax.1
  have hS_sub_N : S_ends ⊆ N_in G (Bset G c₀ iS) z := by
    intro u hu
    rcases hS u hu with ⟨v, he, ar, _, rfl, rfl⟩
    exact mem_N_in.mpr ⟨ar.hlast_adj.symm, ar.hs.hIn_sub ar.hu_last_In⟩
  by_cases hz_lg : IsLarge G r z
  · -- Case 2: `z` is LARGE (`r + 1 ≤ G.degree z`)!
    -- Every `u ∈ S_ends` has `G.degree u ≤ r - 1` (not regular!), so `ar.prev = []` (`u = v`, root!),
    -- `N_in G H₀ u = {z}`, and any two distinct `u₁, u₂ ∈ S_ends` are ADJACENT via `HelperState.solo_adj_at_H`!
    -- Thus `S_ends` is a CLIQUE in `B₀` (which is properly `b`-colorable), so `S_ends.card ≤ b`!
    have hS_solo : ∀ u ∈ S_ends, u ∈ Bset G c₀ iS ∧ 2 ≤ (N_in G (colorClass c₀ X) u).card ∧
        N_in G (colorClass c₀ H) u = {z} ∧ Nonempty (HelperExitData G c₀ iS X H u) := by
      intro u hu
      rcases hS u hu with ⟨v, he, ar, hv_X2, hu_eq, hp_eq⟩
      have hdu_lt : G.degree u < r := by
        have h1 := hmin.hadm.1 u z (hu_eq ▸ hp_eq ▸ ar.hlast_adj)
        unfold IsLarge at hz_lg; omega
      have hnil : ar.prev = [] := by
        by_contra hne
        have hreg := (ar.hprev_props (ar.prev.getLast hne) (List.getLast_mem hne)).2.2.2.2.2.2.2.2.2.2.1
          (ar.prev.getLast hne).u_next (ar.hprev_props _ (List.getLast_mem hne)).2.2.1 |>.1
        rw [(ar.hchain.1 hne).2.1, hu_eq] at hreg
        unfold IsRegular at hreg; omega
      have huv : u = v := hu_eq.symm.trans (ar.hdep_chain.1 hnil)
      subst huv
      have hH0 : N_in G (colorClass c₀ H) u = {z} := by
        have hpre := ar.hpre_step.2.2.2.2.1
        have hIn_pre : ar.hs_pre.InH = ∅ := by
          ext w; simp only [Finset.notMem_empty, iff_false]
          intro hw
          have h1 : w ∈ ar.hs.InH := ar.hpre_step.2.2.2.2.2.2.1 ▸ Finset.mem_insert.mpr (Or.inr hw)
          rcases (ar.hIn_eq w).mp h1 with rfl | ⟨rp, hrp, _⟩
          · exact ar.hpre_step.2.1 hw
          · simp [hnil] at hrp
        have hOut_pre : ar.hs_pre.OutH = ∅ := Finset.card_eq_zero.mp (by rw [← ar.hs_pre.hcard_eq, hIn_pre, Finset.card_empty])
        have hHcur_eq : ar.hs_pre.Hcur = colorClass c₀ H := by simp [HelperState.Hcur, hIn_pre, hOut_pre]
        rw [← hu_eq, ← hp_eq, ← hHcur_eq]; exact hpre
      exact ⟨hu_eq ▸ ar.hpre_step.1, hv_X2, hH0, ⟨he⟩⟩
    have hclique : ∀ u₁ ∈ S_ends, ∀ u₂ ∈ S_ends, u₁ ≠ u₂ → G.Adj u₁ u₂ := by
      intro u₁ hu₁ u₂ hu₂ hne
      rcases hS_solo u₁ hu₁ with ⟨hu₁B, hu₁_X2, hu₁_solo, ⟨he₁⟩⟩
      rcases hS_solo u₂ hu₂ with ⟨hu₂B, _, hu₂_solo, _⟩
      let hs₀ := HelperState.ofBase hnear.2.1 he₁
      have hHcur0 : hs₀.Hcur = colorClass c₀ H := by simp [HelperState.Hcur, hs₀, HelperState.ofBase]
      have hDcur0 : hs₀.Dcur = Bset G c₀ iS := by simp [HelperState.Dcur, hs₀, HelperState.ofBase]
      have hu₁_deg : accCount G c₀ iS + 1 ≤ G.degree u₁ :=
        deg_ge_acc_add_one_of_X2 hu₁B (Finset.mem_erase.mp hX_er).2 hu₁_X2
      have hu₁_del : EquitablyColorableFin (G.induce (hs₀.Dcur.erase u₁ : Set V)) b := by
        have hbr : b < r := by have := accCount_pos G c₀ iS; have := accCount_add_inaccCount G c₀ iS; omega
        have hcardB : Fintype.card ↥(Bset G c₀ iS : Set V) = b * s + 1 := by
          simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact (card_Aset_and_Bset hnear hmin.hfail).2
        have horeB : HasOreDegreeLe (G.induce (Bset G c₀ iS : Set V)) (2 * b) := by
          have h1 := hs₀.ore_Dcur hmin.hadm.1
          let eB : G.induce (hs₀.Dcur : Set V) ≃g G.induce (Bset G c₀ iS : Set V) :=
            { toFun := fun q => ⟨q.1, hDcur0 ▸ q.2⟩
              invFun := fun q => ⟨q.1, hDcur0.symm ▸ q.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl
              map_rel_iff' := Iff.rfl }
          intro x₁ x₂ h12
          have h3 := h1 (eB.symm x₁) (eB.symm x₂) (eB.symm.map_adj_iff.mpr h12)
          rw [eB.symm.degree_eq x₁, eB.symm.degree_eq x₂] at h3; exact h3
        have hcolB : (G.induce (Bset G c₀ iS : Set V)).Colorable b := by
          let eB : inaccClasses G c₀ iS ≃ Fin b := Fintype.equivFinOfCardEq (Fintype.card_coe _)
          refine ⟨Coloring.mk (fun q : ↥(Bset G c₀ iS : Set V) => eB ⟨c₀ q.1, (Finset.mem_filter.mp q.2).2⟩) ?_⟩
          intro x₁ x₂ h12 hEq; exact hnear.2.1 x₁.1 x₂.1 h12 (congrArg Subtype.val (eB.injective hEq))
        have hbal := balance_delete_from_clean hmin (G.induce (Bset G c₀ iS : Set V)) hb2 hbr hcardB horeB hcolB hclean ⟨u₁, hu₁B⟩
        let eDel : G.induce (hs₀.Dcur.erase u₁ : Set V) ≃g
            ((G.induce (Bset G c₀ iS : Set V)).induce {q : ↥(Bset G c₀ iS : Set V) | q ≠ ⟨u₁, hu₁B⟩}) :=
          { toFun := fun q => ⟨⟨q.1, hDcur0 ▸ (Finset.mem_erase.mp q.2).2⟩, fun h => (Finset.mem_erase.mp q.2).1 (congrArg Subtype.val h)⟩
            invFun := fun q => ⟨q.1.1, Finset.mem_erase.mpr ⟨fun h => q.2 (Subtype.ext h), hDcur0.symm ▸ q.1.2⟩⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            map_rel_iff' := Iff.rfl }
        exact equitablyColorableFin_of_iso_cast' eDel hbal
      exact hs₀.solo_adj_at_H hmax hmin.hfail hmin.hadm.1 (by rw [hHcur0]; exact hzH) (by rw [hDcur0]; exact hu₁B)
        (by rw [hHcur0]; exact hu₁_solo) hu₁_deg hu₁_del (missesTested_root he₁)
        (by rw [hDcur0]; exact hu₂B) hne.symm (by rw [hHcur0]; exact hu₂_solo)
    -- `c₀` maps `S_ends` injectively into `inaccClasses G c₀ iS` (size `b`)!
    have hinj : Set.InjOn c₀ (S_ends : Set V) := fun u₁ hu₁ u₂ hu₂ hEq => by
      by_contra hne
      exact hnear.2.1 u₁ u₂ (hclique u₁ (Finset.mem_coe.mp hu₁) u₂ (Finset.mem_coe.mp hu₂) hne) hEq
    have hmap : Set.MapsTo c₀ (S_ends : Set V) (inaccClasses G c₀ iS : Set (Fin r)) := fun u hu =>
      Finset.mem_coe.mpr (Finset.mem_filter.mp (hS_solo u (Finset.mem_coe.mp hu)).1).2
    exact Finset.card_le_card_of_injOn c₀ hmap hinj
  · -- Case 1: `z` is NONLARGE (`G.degree z ≤ r`)!
    -- `z` has `≥ a - 2` neighbors in `(acc₀.erase H).erase X` and `≥ 2` in `X₀`, so `degIn G B₀ z ≤ r - a = b`!
    have hdz_le : G.degree z ≤ r := by unfold IsLarge at hz_lg; omega
    have hdisj_acc : Set.PairwiseDisjoint (((accClasses G c₀ iS).erase H) : Set (Fin r))
        (fun Y => N_in G (colorClass c₀ Y) z) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    have hdisj_AB : Disjoint (((accClasses G c₀ iS).erase H).biUnion (fun Y => N_in G (colorClass c₀ Y) z))
        (N_in G (Bset G c₀ iS) z) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
        ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ (Finset.mem_erase.mp hY).2)
    have hsubN : ((accClasses G c₀ iS).erase H).biUnion (fun Y => N_in G (colorClass c₀ Y) z) ∪
        N_in G (Bset G c₀ iS) z ⊆ G.neighborFinset z := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp hqY).1
      · exact (G.mem_neighborFinset z q).mpr (mem_N_in.mp h2).1
    have hc := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_acc,
      SimpleGraph.card_neighborFinset_eq_degree, ← Finset.add_sum_erase _ _ hX_er] at hc
    have hrest : accCount G c₀ iS - 2 ≤ ∑ Y ∈ ((accClasses G c₀ iS).erase H).erase X, (N_in G (colorClass c₀ Y) z).card := by
      have her : (((accClasses G c₀ iS).erase H).erase X).card = accCount G c₀ iS - 2 := by
        rw [Finset.card_erase_of_mem hX_er, Finset.card_erase_of_mem hHacc]; rfl
      calc accCount G c₀ iS - 2 = ∑ _Y ∈ ((accClasses G c₀ iS).erase H).erase X, 1 := by simp [her]
        _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
            rcases hz_immov Y (Finset.mem_erase.mp hY).2 with ⟨q, hqY, hzq⟩
            exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hzq, hqY⟩⟩)
    have hr := accCount_add_inaccCount G c₀ iS
    have ha2 : 2 ≤ accCount G c₀ iS := by
      have h1 := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hHacc,
        Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hX_er).2⟩)
      rw [Finset.card_pair (Finset.mem_erase.mp hX_er).1.symm] at h1; exact h1
    rcases hz_X2_or with hz_X2 | ⟨v_f, hvf_B, hadj, hvf_notS, _⟩
    · have hS_le := Finset.card_le_card hS_sub_N
      omega
    · have hX1 : 1 ≤ (N_in G (colorClass c₀ X) z).card := by
        rcases hz_immov X hX_er with ⟨q, hqX, hzq⟩
        exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hzq, hqX⟩⟩
      have hvf_mem : v_f ∈ N_in G (Bset G c₀ iS) z := mem_N_in.mpr ⟨hadj, hvf_B⟩
      have hS_er : S_ends ⊆ (N_in G (Bset G c₀ iS) z).erase v_f :=
        fun u hu => Finset.mem_erase.mpr ⟨fun h => hvf_notS (h ▸ hu), hS_sub_N hu⟩
      have hS_le := Finset.card_le_card hS_er
      have her_card := Finset.card_erase_add_one hvf_mem
      omega

/-- **Lemma 10.1 (`cap`), Part 2 — Ordinary Endpoint Cap**:
For any `z ∈ colorClass c₀ H` that is an ordinary-stop recipient (`2 ≤ (N_in G X₀ z).card` and
`z` meets all `acc₀.erase H`), ANY set `S_ends` of distinct last departures `u` ending at `z`
(where each `u ∈ S_ends` is the `u_last` of an `ActiveRun` from a root doubling at `X` ending at `z`)
has cardinality **`≤ b`**! -/
theorem ordinary_endpoint_cap
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS) (hclean : IsClean G c₀ iS)
    {z : V} (hzH : z ∈ colorClass c₀ H)
    (hHacc : H ∈ accClasses G c₀ iS) (hX_er : X ∈ (accClasses G c₀ iS).erase H)
    (hz_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) z)
    (hz_X2 : 2 ≤ (N_in G (colorClass c₀ X) z).card)
    (S_ends : Finset V)
    (hS : ∀ u ∈ S_ends, ∃ (v : V) (he : HelperExitData G c₀ iS X H v)
      (ar : ActiveRun G c₀ iS X H v he),
      2 ≤ (N_in G (colorClass c₀ X) v).card ∧ ar.u_last = u ∧ ar.p_last = z) :
    S_ends.card ≤ inaccCount G c₀ iS :=
  ordinary_endpoint_cap_avoid hmin hmax hb2 hclean hzH hHacc hX_er hz_immov S_ends (Or.inl hz_X2) hS

/-- **Lemma 10.1 (`cap`), Part 3 — Multiplicity Uniqueness for Isolated (`t = 0`) First Stops**:
If an isolated root `v₁ ∈ B₀` (`degIn G B₀ v₁ = 0`, `2 ≤ (N_in G X₀ v₁).card`) has `N_in G H₀ v₁ = {z}`,
then NO active run `ar₂` (from any root `v₂` doubling at `X`) can end at `(ar₂.u_last, z)` with `ar₂.u_last ≠ v₁`! -/
theorem multiplicity_isolated_root_unique
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c₀ iS iL)
    (hb2 : 2 ≤ inaccCount G c₀ iS)
    {v₁ z : V} (hv₁B : v₁ ∈ Bset G c₀ iS) (hv₁_iso : degIn G (Bset G c₀ iS) v₁ = 0)
    (hv₁_X2 : 2 ≤ (N_in G (colorClass c₀ X) v₁).card) (hv₁_soloH : N_in G (colorClass c₀ H) v₁ = {z})
    {v₂ : V} {he₂ : HelperExitData G c₀ iS X H v₂} (ar₂ : ActiveRun G c₀ iS X H v₂ he₂)
    (hv₂_X2 : 2 ≤ (N_in G (colorClass c₀ X) v₂).card)
    (hX_er : X ∈ (accClasses G c₀ iS).erase H)
    (hp_eq : ar₂.p_last = z) :
    ar₂.u_last = v₁ := by
  by_contra hne
  -- Show `v₁ ∉ ar₂.hs_pre.InH`:
  -- First, `v₁ ≠ v₂` (otherwise `v₁` entered at step 0 with `z`, contradicting `z = ar₂.p_last ∉ ar₂.hs_pre.OutH`!).
  have hv₁_not_InPre : v₁ ∉ ar₂.hs_pre.InH := by
    intro hIn
    have hIn_ar : v₁ ∈ ar₂.hs.InH := ar₂.hpre_step.2.2.2.2.2.2.1 ▸ Finset.mem_insert.mpr (Or.inr hIn)
    by_cases hv12 : v₁ = v₂
    · -- `v₁ = v₂`, and `ar₂.prev ≠ []` (otherwise `ar₂.u_last = v₂ = v₁`, contradicting `hne`!)
      have hne_prev : ar₂.prev ≠ [] := fun h0 => hne ((ar₂.hdep_chain.1 h0).trans hv12.symm)
      -- Then `z ∈ N_in G H₀ v₁ = N_in G H₀ (prev.head.u_dep)` and `prev.head.p_ins ∈ ar₂.hs_pre.OutH`,
      -- in fact `v₁ = prev.head.u_dep` was solo in `H₀` at `prev.head.p_ins` AND at `z`, so `prev.head.p_ins = z`!
      have hz_mem : z ∈ N_in G (colorClass c₀ H) v₁ := by rw [hv₁_soloH]; exact Finset.mem_singleton_self z
      have hhead_p : (ar₂.prev.head hne_prev).p_ins = z := by
        have h1 := (ar₂.hprev_nbrs (ar₂.prev.head hne_prev) (List.head_mem hne_prev)).2.2.2
        have hdep := (ar₂.hchain.1 hne_prev).1
        have hadj : G.Adj (ar₂.prev.head hne_prev).p_ins v₁ := by
          have hmem : v₁ ∈ N_in G (Bset G c₀ iS) (ar₂.prev.head hne_prev).p_ins := by
            rw [h1, hdep]; rw [hv12]; exact Finset.mem_insert_self _ _
          exact (mem_N_in.mp hmem).1
        have hp_in_N : (ar₂.prev.head hne_prev).p_ins ∈ N_in G (colorClass c₀ H) v₁ :=
          mem_N_in.mpr ⟨hadj.symm, ar₂.hs.hOut_sub ((ar₂.hOut_eq _).mpr (Or.inr ⟨_, List.head_mem hne_prev, rfl⟩))⟩
        rw [hv₁_soloH] at hp_in_N; exact Finset.mem_singleton.mp hp_in_N
      exact (ar₂.hprev_props _ (List.head_mem hne_prev)).2.2.2.2.2.1 (hhead_p.trans hp_eq.symm)
    · -- `v₁ ≠ v₂`, so `v₁ = rp.u_next` for some `rp ∈ ar₂.prev`, contradicting `2 ≤ (N_in G X₀ v₁).card`!
      rcases ar₂.hdep_chain.2.2 v₁ hIn_ar hv12 with ⟨rp, hrp, rfl⟩
      have h1 := (ar₂.hprev_props rp hrp).2.2.2.2.2.2.2.2.2.2.1 rp.u_next (ar₂.hprev_props rp hrp).2.2.1 |>.2 X hX_er
      omega
  -- Therefore `v₁ ∈ ar₂.hs_pre.Dcur.erase ar₂.u_last` and `N_in G ar₂.hs_pre.Hcur v₁ = {z}`!
  have hv₁_Dpre : v₁ ∈ ar₂.hs_pre.Dcur.erase ar₂.u_last :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hv₁B, hv₁_not_InPre⟩))⟩
  have hv₁_miss_B : ∀ w ∈ Bset G c₀ iS, ¬ G.Adj v₁ w := fun w hw hadj => by
    have hpos : 0 < (N_in G (Bset G c₀ iS) v₁).card := Finset.card_pos.mpr ⟨w, mem_N_in.mpr ⟨hadj, hw⟩⟩
    unfold degIn at hv₁_iso; omega
  have hv₁_solo_pre : N_in G ar₂.hs_pre.Hcur v₁ = {z} := by
    ext h; simp only [mem_N_in, Finset.mem_singleton]
    constructor
    · rintro ⟨hadj, hhHcur⟩
      rcases Finset.mem_union.mp hhHcur with hH0 | hIn
      · have hmem : h ∈ N_in G (colorClass c₀ H) v₁ := mem_N_in.mpr ⟨hadj, (Finset.mem_sdiff.mp hH0).1⟩
        rw [hv₁_soloH] at hmem; exact Finset.mem_singleton.mp hmem
      · exact False.elim (hv₁_miss_B h (ar₂.hs_pre.hIn_sub hIn) hadj)
    · rintro hEq
      rw [hEq]
      have hmem : z ∈ N_in G (colorClass c₀ H) v₁ := by rw [hv₁_soloH]; exact Finset.mem_singleton_self z
      exact ⟨(mem_N_in.mp hmem).1, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
        ⟨(mem_N_in.mp hmem).2, hp_eq ▸ ar₂.hpre_step.2.2.2.1⟩))⟩
  -- Apply `HelperState.solo_adj_at_H` at `ar₂.hs_pre` to get `G.Adj ar₂.u_last v₁`, contradicting `hv₁_iso`!
  have hu_miss_wit : he₂.MissesTestedWitnesses ar₂.u_last := by
    rcases ar₂.hs.hIn_solo_or_v ar₂.u_last ar₂.hu_last_In with hEq | hsolo
    · rw [hEq]; exact missesTested_root he₂
    · exact missesTested_of_solo he₂ ar₂.hpre_step.1 hsolo
  have hu_deg : accCount G c₀ iS + 1 ≤ G.degree ar₂.u_last := by
    by_cases hnil : ar₂.prev = []
    · have h1 := ar₂.hdep_chain.1 hnil
      exact deg_ge_acc_add_one_of_X2 ar₂.hpre_step.1 (Finset.mem_erase.mp hX_er).2 (by rw [h1]; exact hv₂_X2)
    · have hreg := (ar₂.hprev_props (ar₂.prev.getLast hnil) (List.getLast_mem hnil)).2.2.2.2.2.2.2.2.2.2.1
        (ar₂.prev.getLast hnil).u_next (ar₂.hprev_props _ (List.getLast_mem hnil)).2.2.1 |>.1
      rw [(ar₂.hchain.1 hnil).2.1] at hreg
      have hr := accCount_add_inaccCount G c₀ iS; unfold IsRegular at hreg; omega
  have hu_Dpre : ar₂.u_last ∈ ar₂.hs_pre.Dcur :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ar₂.hpre_step.1, ar₂.hpre_step.2.1⟩))
  have hz_Hpre : z ∈ ar₂.hs_pre.Hcur :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hp_eq ▸ ar₂.hpre_step.2.2.1, hp_eq ▸ ar₂.hpre_step.2.2.2.1⟩))
  have hadj := ar₂.hs_pre.solo_adj_at_H hmax hmin.hfail hmin.hadm.1 hz_Hpre hu_Dpre
    (hp_eq ▸ ar₂.hpre_step.2.2.2.2.1) hu_deg ar₂.hpre_step.2.2.2.2.2.1 hu_miss_wit
    (Finset.mem_erase.mp hv₁_Dpre).2 (Ne.symm hne) hv₁_solo_pre
  exact hv₁_miss_B ar₂.u_last ar₂.hpre_step.1 hadj.symm

/-- **Lemma 10.1 (`cap`), Part 4 — Triangle Endpoint Uniqueness (Avoid-generalized, `b = 2`)**. -/
theorem triangle_endpoint_unique_avoid
    (hmin : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP₀ : P c₀ iL)
    (hb_eq : inaccCount G c₀ iS = 2) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c₀ iS) f)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c₀ iS X ≤ Phi G f c' iS X)
    {p e₁ e₂ : V} (hp_reg : IsRegular G r p)
    (hHacc : H ∈ accClasses G c₀ iS) (_hX_er : X ∈ (accClasses G c₀ iS).erase H)
    (hp_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) p)
    (hp_soloX : (N_in G (colorClass c₀ X) p).card = 1)
    (he₁_N : e₁ ∈ N_in G (Bset G c₀ iS) p) (he₂_N : e₂ ∈ N_in G (Bset G c₀ iS) p)
    (he12_adj : G.Adj e₁ e₂)
    (he₁_soloX : (N_in G (colorClass c₀ X) e₁).card = 1)
    (he₂_soloX : (N_in G (colorClass c₀ X) e₂).card = 1) :
    ((N_in G (Bset G c₀ iS) p \ {e₁, e₂}).card ≤ 1) ∧
    (∀ (e : V) (_he : e = e₁ ∨ e = e₂) (v' : V) (he' : HelperExitData G c₀ iS X H v')
      (ar' : ActiveRun G c₀ iS X H v' he'),
      v' ∈ Bset G c₀ iS →
      2 ≤ (N_in G (colorClass c₀ X) v').card →
      0 < ∑ x ∈ N_in G (colorClass c₀ X) v',
        (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)) →
      (∀ c_end iL_end, IsNearColoring G r s c_end iS iL_end →
        (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
        colorClass c_end H = ar'.hs.Hcur → Bset G c_end iS = ar'.hs.Dcur →
        P c_end iL_end ∧ IsTerminal G c_end iS X) →
      (∀ v_f, v_f_opt = some v_f →
        v_f ∈ Bset G c₀ iS ∧ 2 ≤ (N_in G (colorClass c₀ X) v_f).card ∧ v_f ∉ ar'.hs.InH) →
      ar'.u_last = e → ar'.p_last = p → False) := by
  have hmax := (hfam.valid c₀ iL hP₀).1
  have hb2 : 2 ≤ inaccCount G c₀ iS := by omega
  -- First bound `degIn G B₀ p ≤ 3`, hence `(N_in G B₀ p \ {e₁, e₂}).card ≤ 1`!
  have hdegB_p : (N_in G (Bset G c₀ iS) p).card ≤ 3 := by
    have hdisj_acc : Set.PairwiseDisjoint (((accClasses G c₀ iS).erase H) : Set (Fin r))
        (fun Y => N_in G (colorClass c₀ Y) p) := by
      intro Y₁ _ Y₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q h1 h2; exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    have hdisj_AB : Disjoint (((accClasses G c₀ iS).erase H).biUnion (fun Y => N_in G (colorClass c₀ Y) p))
        (N_in G (Bset G c₀ iS) p) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, hqY⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (mem_N_in.mp h2).2).2).2
        ((Finset.mem_filter.mp (mem_N_in.mp hqY).2).2 ▸ (Finset.mem_erase.mp hY).2)
    have hsubN : ((accClasses G c₀ iS).erase H).biUnion (fun Y => N_in G (colorClass c₀ Y) p) ∪
        N_in G (Bset G c₀ iS) p ⊆ G.neighborFinset p := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hqY⟩; exact (G.mem_neighborFinset p q).mpr (mem_N_in.mp hqY).1
      · exact (G.mem_neighborFinset p q).mpr (mem_N_in.mp h2).1
    have hc := Finset.card_le_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_AB, Finset.card_biUnion hdisj_acc,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hsum_ge : accCount G c₀ iS - 1 ≤ ∑ Y ∈ (accClasses G c₀ iS).erase H, (N_in G (colorClass c₀ Y) p).card := by
      have her : ((accClasses G c₀ iS).erase H).card = accCount G c₀ iS - 1 := by
        rw [Finset.card_erase_of_mem hHacc]; rfl
      calc accCount G c₀ iS - 1 = ∑ _Y ∈ (accClasses G c₀ iS).erase H, 1 := by simp [her]
        _ ≤ _ := Finset.sum_le_sum (fun Y hY => by
            rcases hp_immov Y hY with ⟨q, hqY, hpq⟩
            exact Finset.card_pos.mpr ⟨q, mem_N_in.mpr ⟨hpq, hqY⟩⟩)
    have hr := accCount_add_inaccCount G c₀ iS
    unfold IsRegular at hp_reg; omega
  have hsub12 : ({e₁, e₂} : Finset V) ⊆ N_in G (Bset G c₀ iS) p :=
    Finset.insert_subset_iff.mpr ⟨he₁_N, Finset.singleton_subset_iff.mpr he₂_N⟩
  have hcard_sdiff : (N_in G (Bset G c₀ iS) p \ {e₁, e₂}).card ≤ 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub12
    rw [Finset.card_pair he12_adj.ne] at h1; omega
  refine ⟨hcard_sdiff, fun e he_or v' he' ar' hv'B hv'_X2 hv'_pos hP_end hvf_info hu_eq hp_eq => ?_⟩
  -- WLOG let `(e, e')` be `(e₁, e₂)` or `(e₂, e₁)`!
  have hpair : ∃ e' : V, e' ∈ N_in G (Bset G c₀ iS) p ∧ G.Adj e e' ∧
      (N_in G (colorClass c₀ X) e).card = 1 ∧ (N_in G (colorClass c₀ X) e').card = 1 := by
    rcases he_or with rfl | rfl
    · exact ⟨e₂, he₂_N, he12_adj, he₁_soloX, he₂_soloX⟩
    · exact ⟨e₁, he₁_N, he12_adj.symm, he₂_soloX, he₁_soloX⟩
  rcases hpair with ⟨e', he'_N, hee'_adj, he_soloX, he'_soloX⟩
  -- `e` cannot be `v'` (since `2 ≤ d_X(v')`), so `ar'.prev ≠ []` and `rp' := ar'.prev.getLast` has `rp'.u_next = e`!
  have hne_prev : ar'.prev ≠ [] := fun h0 => by
    have h1 := (ar'.hdep_chain.1 h0).symm.trans hu_eq; rw [h1] at hv'_X2; omega
  let rp' := ar'.prev.getLast hne_prev
  have hrp'_mem : rp' ∈ ar'.prev := List.getLast_mem hne_prev
  have hrp'_unext : rp'.u_next = e := (ar'.hchain.1 hne_prev).2.1.trans hu_eq
  rcases ar'.hprev_props rp' hrp'_mem with ⟨_, _, hu'_Q, _, _, _, hcomp', hR'_sub, _, _, _, _⟩
  -- `e' ≠ v'` (since `d_X(e') = 1`), so `e' ∈ B₀.erase v'`, and `rp'.Q.erase rp'.p_ins` is closed in `B₀.erase v'`!
  have he'_nev' : e' ≠ v' := fun h => by rw [h] at he'_soloX; omega
  have he_in_P' : e ∈ rp'.Q.erase rp'.p_ins := by
    rw [← hrp'_unext]
    exact Finset.mem_erase.mpr ⟨(ar'.hprev_props rp' hrp'_mem).2.2.2.1.ne.symm, hu'_Q⟩
  have he'_in_P' : e' ∈ rp'.Q.erase rp'.p_ins :=
    hcomp'.2.2.2 e he_in_P' e' (Finset.mem_erase.mpr ⟨he'_nev', (mem_N_in.mp he'_N).2⟩) hee'_adj
  have he'_in_R' : e' ∈ rp'.Q.erase rp'.u_next :=
    Finset.mem_erase.mpr ⟨hrp'_unext ▸ hee'_adj.ne.symm, (Finset.mem_erase.mp he'_in_P').2⟩
  -- Show `G[ar'.hs.Dcur]` has NO hard component `C`:
  -- Any hard component `C` contains `p = ar'.p_last` and is disjoint from `rp'.Q` (`fresh_hardComp`),
  -- YET `e' ∈ rp'.Q.erase rp'.u_next ⊆ ar'.hs.Dcur` and `G.Adj p e'`!
  have hno_hard : ∀ C : (G.induce (ar'.hs.Dcur : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c₀ iS) ((G.induce (ar'.hs.Dcur : Set V)).induce C.supp) := by
    intro C hC
    rcases ar'.fresh_hardComp hmin hmax.1 hb2 C hC with ⟨hp_Q, _, hdisj_prev, _⟩
    have he'_D : e' ∈ ar'.hs.Dcur := (Finset.mem_erase.mp (hR'_sub he'_in_R')).2
    have he'_in_C : e' ∈ compFinset G ar'.hs.Dcur C :=
      compFinset_closed C (hp_eq ▸ hp_Q) he'_D (mem_N_in.mp he'_N).1
    exact Finset.disjoint_left.mp (hdisj_prev rp' hrp'_mem) he'_in_C (Finset.mem_erase.mp he'_in_R').2
  -- Therefore `ar'` is an ordinary stop at `p`: either `2 ≤ |N_X(p)|` (contradicting `hp_soloX`),
  -- or `p` hits a large `x₀ ∈ X₀` (contradicting `IsRegular G r p` via Ore)!
  rcases (ar'.ordinary_stop_props_avoid hmin hfam hP₀ hb2 ha2 hclean hv'B hf hmin_phi hno_hard hv'_pos hP_end hvf_info).1 with
    h2 | ⟨_, _, _, x₀, _, hsolo_x₀, hx₀_lg⟩
  · rw [hp_eq] at h2; omega
  · have hpx₀ : G.Adj p x₀ := (mem_N_in.mp (by rw [← hp_eq, hsolo_x₀]; exact Finset.mem_singleton_self x₀)).1
    have hore := hmin.hadm.1 p x₀ hpx₀
    unfold IsRegular at hp_reg; unfold IsLarge at hx₀_lg; omega

/-- **Lemma 10.1 (`cap`), Part 4 — Triangle Endpoint Uniqueness (at `b = 2`)**. -/
theorem triangle_endpoint_unique
    (hmin : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (hfam : CleanFamily G r s iS X P) (hP₀ : P c₀ iL)
    (hb_eq : inaccCount G c₀ iS = 2) (ha2 : 2 ≤ accCount G c₀ iS) (hclean : IsClean G c₀ iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c₀ iS) f)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c₀ iS X ≤ Phi G f c' iS X)
    {p e₁ e₂ : V} (hp_reg : IsRegular G r p)
    (hHacc : H ∈ accClasses G c₀ iS) (hX_er : X ∈ (accClasses G c₀ iS).erase H)
    (hp_immov : ∀ Y ∈ (accClasses G c₀ iS).erase H, Meets G (colorClass c₀ Y) p)
    (hp_soloX : (N_in G (colorClass c₀ X) p).card = 1)
    (he₁_N : e₁ ∈ N_in G (Bset G c₀ iS) p) (he₂_N : e₂ ∈ N_in G (Bset G c₀ iS) p)
    (he12_adj : G.Adj e₁ e₂)
    (he₁_soloX : (N_in G (colorClass c₀ X) e₁).card = 1)
    (he₂_soloX : (N_in G (colorClass c₀ X) e₂).card = 1) :
    ((N_in G (Bset G c₀ iS) p \ {e₁, e₂}).card ≤ 1) ∧
    (∀ (e : V) (_he : e = e₁ ∨ e = e₂) (v' : V) (he' : HelperExitData G c₀ iS X H v')
      (ar' : ActiveRun G c₀ iS X H v' he'),
      v' ∈ Bset G c₀ iS →
      2 ≤ (N_in G (colorClass c₀ X) v').card →
      0 < ∑ x ∈ N_in G (colorClass c₀ X) v',
        (f x (degIn G (Bset G c₀ iS) x) - f x (degIn G (Bset G c₀ iS) x - 1)) →
      (∀ c_end iL_end, IsNearColoring G r s c_end iS iL_end →
        (∀ Y ∈ (accClasses G c₀ iS).erase H, colorClass c_end Y = colorClass c₀ Y) →
        colorClass c_end H = ar'.hs.Hcur → Bset G c_end iS = ar'.hs.Dcur →
        P c_end iL_end ∧ IsTerminal G c_end iS X) →
      ar'.u_last = e → ar'.p_last = p → False) := by
  rcases triangle_endpoint_unique_avoid hmin hfam.toAvoid hP₀ hb_eq ha2 hclean hf hmin_phi
      hp_reg hHacc hX_er hp_immov hp_soloX he₁_N he₂_N he12_adj he₁_soloX he₂_soloX with ⟨h1, h2⟩
  exact ⟨h1, fun e he v' he' ar' hv'B hv'_X2 hv'_pos hP_end hu hp =>
    h2 e he v' he' ar' hv'B hv'_X2 hv'_pos hP_end (fun _ h => by simp at h) hu hp⟩

end EndpointCap

/-! ## Part 3: Section 10.1 — The Comparison Inequality (`cost`, eq. (12)) & Surplus Engines -/

section GlobalComparison
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {r : ℕ} {c₀ : V → Fin r} {iS X : Fin r}

/-- Abstract summary of a single counted exchange run (ordinary or triangle stop) for eq. (12).
`mult` is `2` for a duplicated `t = 0` first stop and `1` otherwise. -/
structure RunSummary (V : Type*) (r : ℕ) where
  root : V
  helper : Fin r
  last_z : V
  mult : ℕ

/- **Section 10.1 Comparison Inequality (eq. (12) `cost`)**:
Given:
- a set `F ⊆ colorClass c₀ X` of active/marked sites,
- a set of helpers `ℋ` with counted subsets `H_circ H ⊆ colorClass c₀ H`,
- a finite index set `ι` of counted runs `run : ι → RunSummary V r`,
- per-run loss inequality eq. (11): `λ(root) ≤ ∑_{x ∈ F ∩ N_X(last_z)} μ_x`,
- per-root run count lower bound `ρ x` (whenever `0 < λ_x`),
- per-endpoint capacity bound `≤ b` (Lemma 10.1 `cap`),
- helper degree bound eq. (4) (`helperbound`): `∑_{H ∈ ℋ} d_{H_circ H}(x) ≤ 2b + k_x - d_x`,
concludes eq. (12):
`∑_{x ∈ F, k_x ≥ 2} P_val useMod b (k_x) (ρ x) (d_x) ≤ 0`! -/
/-- **Global Comparison Inequality with optional skipped roots (`comparison_cost_ineq_skip`)**:
Same as `comparison_cost_ineq`, except for each `x ∈ F` we may omit a subset `skip x` of
`N_in G B₀ x` from `hroot_lb`, incurring at most `(ρ x) * (skip x).card * lamFn` on the RHS. -/
theorem comparison_cost_ineq_skip
    {b : ℕ} (useMod : Bool)
    (F : Finset V) (hF_sub : F ⊆ colorClass c₀ X)
    (ℋ : Finset (Fin r)) (H_circ : Fin r → Finset V)
    {ι : Type*} [Fintype ι] (runs : Finset ι) (run : ι → RunSummary V r)
    (hrun_H : ∀ i ∈ runs, (run i).helper ∈ ℋ ∧ (run i).last_z ∈ H_circ ((run i).helper))
    (k_of : V → ℕ) (d_of : V → ℕ) (ρ : V → ℕ) (skip : V → Finset V)
    (hd_eq : ∀ x ∈ F, d_of x = (N_in G (Bset G c₀ iS) x).card)
    -- Per-run loss inequality (eq. (11)):
    (hloss : ∀ i ∈ runs,
      ∑ x ∈ (N_in G (colorClass c₀ X) (run i).root).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
        lamFn useMod b (k_of x) (d_of x) ≤
      ∑ x ∈ (N_in G (colorClass c₀ X) (run i).last_z).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
        muFn useMod b (k_of x) (d_of x))
    -- Per-root run multiplicity lower bound (outside `skip x`):
    (hroot_lb : ∀ x ∈ F, 2 ≤ k_of x → 0 < lamFn useMod b (k_of x) (d_of x) →
      ∀ v ∈ N_in G (Bset G c₀ iS) x \ skip x,
        ρ x ≤ ∑ i ∈ runs.filter (fun i => (run i).root = v), (run i).mult)
    -- Per-endpoint capacity upper bound (Lemma 10.1 `cap`):
    (hcap_ub : ∀ H ∈ ℋ, ∀ z ∈ H_circ H,
      ∑ i ∈ runs.filter (fun i => (run i).helper = H ∧ (run i).last_z = z), (run i).mult ≤ b)
    -- Helper degree upper bound (eq. (4) `helperbound`, in ℚ so negative `2b + k - d` works cleanly too):
    (hhelper_bd : ∀ x ∈ F, 2 ≤ k_of x → 0 < muFn useMod b (k_of x) (d_of x) →
      ((∑ H ∈ ℋ, (N_in G (H_circ H) x).card : ℕ) : ℚ) ≤ 2 * (b : ℚ) + (k_of x : ℚ) - (d_of x : ℚ))
    -- Nonnegativity of `lamFn` and `muFn` (true for all `b ≥ 2` via `CapacityPoly.lean`!):
    (hlam_nn : ∀ x ∈ F, 0 ≤ lamFn useMod b (k_of x) (d_of x))
    (hmu_nn : ∀ x ∈ F, 0 ≤ muFn useMod b (k_of x) (d_of x)) :
    ∑ x ∈ F.filter (fun x => 2 ≤ k_of x), P_val useMod b (k_of x) (ρ x) (d_of x) ≤
      ∑ x ∈ F.filter (fun x => 2 ≤ k_of x),
        (ρ x : ℚ) * ((skip x).card : ℚ) * lamFn useMod b (k_of x) (d_of x) := by
  let Fact := F.filter (fun x => 2 ≤ k_of x)
  -- Step 1: Sum `mult_i * hloss i` over all `i ∈ runs`!
  have hsum_runs :
      ∑ i ∈ runs, ((run i).mult : ℚ) *
        (∑ x ∈ (N_in G (colorClass c₀ X) (run i).root).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
          lamFn useMod b (k_of x) (d_of x)) ≤
      ∑ i ∈ runs, ((run i).mult : ℚ) *
        (∑ x ∈ (N_in G (colorClass c₀ X) (run i).last_z).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
          muFn useMod b (k_of x) (d_of x)) :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hloss i hi) (Nat.cast_nonneg _))
  -- Step 2: Lower-bound the LHS by `∑ x ∈ Fact, (ρ x : ℚ) * ((d_of x : ℚ) - ((skip x).card : ℚ)) * lamFn ...`!
  have hLHS_ge :
      ∑ x ∈ Fact, (ρ x : ℚ) * ((d_of x : ℚ) - ((skip x).card : ℚ)) * lamFn useMod b (k_of x) (d_of x) ≤
      ∑ i ∈ runs, ((run i).mult : ℚ) *
        (∑ x ∈ (N_in G (colorClass c₀ X) (run i).root).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
          lamFn useMod b (k_of x) (d_of x)) := by
    -- Rewrite RHS by swapping the double sum over `(i ∈ runs, x ∈ Fact)`!
    have hswap :
        ∑ i ∈ runs, ((run i).mult : ℚ) *
          (∑ x ∈ (N_in G (colorClass c₀ X) (run i).root).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
            lamFn useMod b (k_of x) (d_of x)) =
        ∑ x ∈ Fact,
          ((∑ i ∈ runs.filter (fun i => G.Adj (run i).root x), ((run i).mult : ℚ)) *
            lamFn useMod b (k_of x) (d_of x)) := by
      have h1 : ∀ i ∈ runs,
          ((run i).mult : ℚ) *
            (∑ x ∈ (N_in G (colorClass c₀ X) (run i).root).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
              lamFn useMod b (k_of x) (d_of x)) =
          ∑ x ∈ Fact, if G.Adj (run i).root x then ((run i).mult : ℚ) * lamFn useMod b (k_of x) (d_of x) else 0 := by
        intro i _
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1; ext x; simp only [Finset.mem_filter, mem_N_in, Fact]
        constructor
        · rintro ⟨⟨hadj, _⟩, hxF, hkx⟩; exact ⟨⟨hxF, hkx⟩, hadj⟩
        · rintro ⟨⟨hxF, hkx⟩, hadj⟩; exact ⟨⟨hadj, hF_sub hxF⟩, hxF, hkx⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_mul, ← Finset.sum_filter]
    rw [hswap]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have hxF := (Finset.mem_filter.mp hx).1
    have hkx := (Finset.mem_filter.mp hx).2
    by_cases hlam0 : lamFn useMod b (k_of x) (d_of x) = 0
    · rw [hlam0, mul_zero, mul_zero]
    · have hlam_pos : 0 < lamFn useMod b (k_of x) (d_of x) := lt_of_le_of_ne (hlam_nn x hxF) (Ne.symm hlam0)
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hlam_pos)
      -- Partition `runs.filter (fun i => G.Adj (run i).root x)` by `v ∈ N_in G B₀ x \ skip x`!
      have hnat_ge : ρ x * (N_in G (Bset G c₀ iS) x \ skip x).card ≤
          ∑ i ∈ runs.filter (fun i => G.Adj (run i).root x), (run i).mult := by
        calc ρ x * (N_in G (Bset G c₀ iS) x \ skip x).card
            = ∑ _v ∈ N_in G (Bset G c₀ iS) x \ skip x, ρ x := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ N_in G (Bset G c₀ iS) x \ skip x, ∑ i ∈ runs.filter (fun i => (run i).root = v), (run i).mult :=
              Finset.sum_le_sum (fun v hv => hroot_lb x hxF hkx hlam_pos v hv)
          _ = ∑ i ∈ (N_in G (Bset G c₀ iS) x \ skip x).biUnion (fun v => runs.filter (fun i => (run i).root = v)), (run i).mult := by
              rw [Finset.sum_biUnion]
              intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          _ ≤ ∑ i ∈ runs.filter (fun i => G.Adj (run i).root x), (run i).mult := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
              intro i hi
              rcases Finset.mem_biUnion.mp hi with ⟨v, hvN, hiF⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiF).1,
                (Finset.mem_filter.mp hiF).2 ▸ (mem_N_in.mp (Finset.mem_sdiff.mp hvN).1).1.symm⟩
      have hcard_le : (d_of x : ℚ) - ((skip x).card : ℚ) ≤ ((N_in G (Bset G c₀ iS) x \ skip x).card : ℚ) := by
        have h1 : (N_in G (Bset G c₀ iS) x).card ≤ (N_in G (Bset G c₀ iS) x \ skip x).card + (skip x).card :=
          Finset.card_le_card_sdiff_add_card
        rw [hd_eq x hxF]
        have hq1 : ((N_in G (Bset G c₀ iS) x).card : ℚ) ≤
            ((N_in G (Bset G c₀ iS) x \ skip x).card : ℚ) + ((skip x).card : ℚ) := by exact_mod_cast h1
        linarith
      have hq : ((ρ x * (N_in G (Bset G c₀ iS) x \ skip x).card : ℕ) : ℚ) ≤
          ((∑ i ∈ runs.filter (fun i => G.Adj (run i).root x), (run i).mult : ℕ) : ℚ) := by
        exact_mod_cast hnat_ge
      have hq' : (ρ x : ℚ) * ((d_of x : ℚ) - ((skip x).card : ℚ)) ≤
          (ρ x : ℚ) * ((N_in G (Bset G c₀ iS) x \ skip x).card : ℚ) :=
        mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _)
      simpa [Nat.cast_mul, Nat.cast_sum] using hq'.trans (by simpa [Nat.cast_mul, Nat.cast_sum] using hq)
  -- Step 3: Upper-bound the RHS by `∑ x ∈ Fact, b * (2b + k_x - d_x) * muFn ...`!
  have hRHS_le :
      ∑ i ∈ runs, ((run i).mult : ℚ) *
        (∑ x ∈ (N_in G (colorClass c₀ X) (run i).last_z).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
          muFn useMod b (k_of x) (d_of x)) ≤
      ∑ x ∈ Fact, (b : ℚ) * (2 * (b : ℚ) + (k_of x : ℚ) - (d_of x : ℚ)) * muFn useMod b (k_of x) (d_of x) := by
    have hswap :
        ∑ i ∈ runs, ((run i).mult : ℚ) *
          (∑ x ∈ (N_in G (colorClass c₀ X) (run i).last_z).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
            muFn useMod b (k_of x) (d_of x)) =
        ∑ x ∈ Fact,
          ((∑ i ∈ runs.filter (fun i => G.Adj (run i).last_z x), ((run i).mult : ℚ)) *
            muFn useMod b (k_of x) (d_of x)) := by
      have h1 : ∀ i ∈ runs,
          ((run i).mult : ℚ) *
            (∑ x ∈ (N_in G (colorClass c₀ X) (run i).last_z).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
              muFn useMod b (k_of x) (d_of x)) =
          ∑ x ∈ Fact, if G.Adj (run i).last_z x then ((run i).mult : ℚ) * muFn useMod b (k_of x) (d_of x) else 0 := by
        intro i _
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1; ext x; simp only [Finset.mem_filter, mem_N_in, Fact]
        constructor
        · rintro ⟨⟨hadj, _⟩, hxF, hkx⟩; exact ⟨⟨hxF, hkx⟩, hadj⟩
        · rintro ⟨⟨hxF, hkx⟩, hadj⟩; exact ⟨⟨hadj, hF_sub hxF⟩, hxF, hkx⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_mul, ← Finset.sum_filter]
    rw [hswap]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have hxF := (Finset.mem_filter.mp hx).1
    have hkx := (Finset.mem_filter.mp hx).2
    by_cases hmu0 : muFn useMod b (k_of x) (d_of x) = 0
    · rw [hmu0, mul_zero, mul_zero]
    · have hmu_pos : 0 < muFn useMod b (k_of x) (d_of x) := lt_of_le_of_ne (hmu_nn x hxF) (Ne.symm hmu0)
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hmu_pos)
      -- Partition `runs.filter (fun i => G.Adj (run i).last_z x)` by `(H ∈ ℋ, z ∈ N_in G (H_circ H) x)`!
      have hnat_le :
          ∑ i ∈ runs.filter (fun i => G.Adj (run i).last_z x), (run i).mult ≤
          b * ∑ H ∈ ℋ, (N_in G (H_circ H) x).card := by
        calc ∑ i ∈ runs.filter (fun i => G.Adj (run i).last_z x), (run i).mult
            ≤ ∑ i ∈ ℋ.biUnion (fun H => (N_in G (H_circ H) x).biUnion
                (fun z => runs.filter (fun i => (run i).helper = H ∧ (run i).last_z = z))), (run i).mult := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
              intro i hi
              have hiR := (Finset.mem_filter.mp hi).1
              have hadj := (Finset.mem_filter.mp hi).2
              rcases hrun_H i hiR with ⟨hH, hzH⟩
              exact Finset.mem_biUnion.mpr ⟨(run i).helper, hH,
                Finset.mem_biUnion.mpr ⟨(run i).last_z, mem_N_in.mpr ⟨hadj.symm, hzH⟩,
                  Finset.mem_filter.mpr ⟨hiR, rfl, rfl⟩⟩⟩
          _ = ∑ H ∈ ℋ, ∑ z ∈ N_in G (H_circ H) x,
                ∑ i ∈ runs.filter (fun i => (run i).helper = H ∧ (run i).last_z = z), (run i).mult := by
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl (fun H _ => Finset.sum_biUnion (fun z₁ _ z₂ _ hne => ?_))
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
              · intro H₁ _ H₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
                rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hi1⟩
                rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hi2⟩
                exact hne ((Finset.mem_filter.mp hi1).2.1.symm.trans (Finset.mem_filter.mp hi2).2.1)
          _ ≤ ∑ H ∈ ℋ, ∑ _z ∈ N_in G (H_circ H) x, b :=
              Finset.sum_le_sum (fun H hH => Finset.sum_le_sum (fun z hz => hcap_ub H hH z (mem_N_in.mp hz).2))
          _ = b * ∑ H ∈ ℋ, (N_in G (H_circ H) x).card := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun H _ => by rw [Finset.sum_const, smul_eq_mul, mul_comm])
      have hq1 : ((∑ i ∈ runs.filter (fun i => G.Adj (run i).last_z x), (run i).mult : ℕ) : ℚ) ≤
          (b : ℚ) * ((∑ H ∈ ℋ, (N_in G (H_circ H) x).card : ℕ) : ℚ) := by
        exact_mod_cast hnat_le
      have hq2 := mul_le_mul_of_nonneg_left (hhelper_bd x hxF hkx hmu_pos) (Nat.cast_nonneg b)
      simpa [Nat.cast_sum] using hq1.trans hq2
  -- Combine Step 1, Step 2, Step 3!
  have hcomb :
      ∑ x ∈ Fact, (ρ x : ℚ) * ((d_of x : ℚ) - ((skip x).card : ℚ)) * lamFn useMod b (k_of x) (d_of x) ≤
      ∑ x ∈ Fact, (b : ℚ) * (2 * (b : ℚ) + (k_of x : ℚ) - (d_of x : ℚ)) * muFn useMod b (k_of x) (d_of x) :=
    hLHS_ge.trans (hsum_runs.trans hRHS_le)
  have hsplit :
      ∑ x ∈ Fact, (ρ x : ℚ) * ((d_of x : ℚ) - ((skip x).card : ℚ)) * lamFn useMod b (k_of x) (d_of x) =
      (∑ x ∈ Fact, (ρ x : ℚ) * (d_of x : ℚ) * lamFn useMod b (k_of x) (d_of x)) -
      (∑ x ∈ Fact, (ρ x : ℚ) * ((skip x).card : ℚ) * lamFn useMod b (k_of x) (d_of x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  have hsub :
      ∑ x ∈ Fact, P_val useMod b (k_of x) (ρ x) (d_of x) =
      (∑ x ∈ Fact, (ρ x : ℚ) * (d_of x : ℚ) * lamFn useMod b (k_of x) (d_of x)) -
      (∑ x ∈ Fact, (b : ℚ) * (2 * (b : ℚ) + (k_of x : ℚ) - (d_of x : ℚ)) * muFn useMod b (k_of x) (d_of x)) := by
    rw [← Finset.sum_sub_distrib]; rfl
  linarith

/-- **Global Comparison Inequality (eq. (12) `cost`)**:
Given a finite family of runs whose per-run loss inequality (eq. (11)) holds, whose total root
multiplicity at each positive-loss `(x, v)` edge is at least `ρ x`, whose endpoint multiplicity at
each `(H, z)` is at most `b` (Lemma 10.1), and whose helper-degree sum satisfies eq. (4):
`∑_{x ∈ F, k_x ≥ 2} P_val useMod b (k_of x) (ρ x) (d_of x) ≤ 0`! -/
theorem comparison_cost_ineq
    {b : ℕ} (useMod : Bool)
    (F : Finset V) (hF_sub : F ⊆ colorClass c₀ X)
    (ℋ : Finset (Fin r)) (H_circ : Fin r → Finset V)
    {ι : Type*} [Fintype ι] (runs : Finset ι) (run : ι → RunSummary V r)
    (hrun_H : ∀ i ∈ runs, (run i).helper ∈ ℋ ∧ (run i).last_z ∈ H_circ ((run i).helper))
    (k_of : V → ℕ) (d_of : V → ℕ) (ρ : V → ℕ)
    (hd_eq : ∀ x ∈ F, d_of x = (N_in G (Bset G c₀ iS) x).card)
    (hloss : ∀ i ∈ runs,
      ∑ x ∈ (N_in G (colorClass c₀ X) (run i).root).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
        lamFn useMod b (k_of x) (d_of x) ≤
      ∑ x ∈ (N_in G (colorClass c₀ X) (run i).last_z).filter (fun x => x ∈ F ∧ 2 ≤ k_of x),
        muFn useMod b (k_of x) (d_of x))
    (hroot_lb : ∀ x ∈ F, 2 ≤ k_of x → 0 < lamFn useMod b (k_of x) (d_of x) →
      ∀ v ∈ N_in G (Bset G c₀ iS) x,
        ρ x ≤ ∑ i ∈ runs.filter (fun i => (run i).root = v), (run i).mult)
    (hcap_ub : ∀ H ∈ ℋ, ∀ z ∈ H_circ H,
      ∑ i ∈ runs.filter (fun i => (run i).helper = H ∧ (run i).last_z = z), (run i).mult ≤ b)
    (hhelper_bd : ∀ x ∈ F, 2 ≤ k_of x → 0 < muFn useMod b (k_of x) (d_of x) →
      ((∑ H ∈ ℋ, (N_in G (H_circ H) x).card : ℕ) : ℚ) ≤ 2 * (b : ℚ) + (k_of x : ℚ) - (d_of x : ℚ))
    (hlam_nn : ∀ x ∈ F, 0 ≤ lamFn useMod b (k_of x) (d_of x))
    (hmu_nn : ∀ x ∈ F, 0 ≤ muFn useMod b (k_of x) (d_of x)) :
    ∑ x ∈ F.filter (fun x => 2 ≤ k_of x), P_val useMod b (k_of x) (ρ x) (d_of x) ≤ 0 := by
  have h := comparison_cost_ineq_skip useMod F hF_sub ℋ H_circ runs run hrun_H k_of d_of ρ (fun _ => ∅)
    hd_eq hloss (fun x hx hk hl v hv => hroot_lb x hx hk hl v (Finset.mem_sdiff.mp hv).1)
    hcap_ub hhelper_bd hlam_nn hmu_nn
  simpa using h

omit [Fintype V] in
/-- **Full-run surplus consequence (for Lemma 11.1 `witness` and Section 13 `corebound`)**:
Given `2 ≤ ∑_{x ∈ F} (d_x - 2b)` and `∑_{x ∈ F, k_x ≥ 2} P_val false b k_x k_x d_x ≤ 0`:
1. The inactive sites (`k_x ≤ 1`) MUST supply at least `2` units of surplus:
   `2 ≤ ∑_{x ∈ F, k_x ≤ 1} (d_x - 2b)`!
2. If the inactive sites supply AT MOST `2` units of surplus (e.g. equality `= 2` in Section 13!),
   then EVERY active site `x ∈ F` (`k_x ≥ 2`) satisfies **`d_x ≤ 2 * b`**! -/
theorem surplus_full_runs {b : ℕ} (hb : 2 ≤ b)
    (F : Finset V) (k_of d_of : V → ℕ)
    (hsurp : (2 : ℤ) ≤ ∑ x ∈ F, ((d_of x : ℤ) - 2 * (b : ℤ)))
    (hcost : ∑ x ∈ F.filter (fun x => 2 ≤ k_of x), P_val false b (k_of x) (k_of x) (d_of x) ≤ 0) :
    (2 : ℤ) ≤ ∑ x ∈ F.filter (fun x => k_of x ≤ 1), ((d_of x : ℤ) - 2 * (b : ℤ)) ∧
    ((∑ x ∈ F.filter (fun x => k_of x ≤ 1), ((d_of x : ℤ) - 2 * (b : ℤ)) ≤ 2) →
      ∀ x ∈ F, 2 ≤ k_of x → d_of x ≤ 2 * b) := by
  let Fact := F.filter (fun x => 2 ≤ k_of x)
  let Finact := F.filter (fun x => k_of x ≤ 1)
  have hpart : ∑ x ∈ F, ((d_of x : ℚ) - 2 * (b : ℚ)) =
      (∑ x ∈ Fact, ((d_of x : ℚ) - 2 * (b : ℚ))) +
      (∑ x ∈ Finact, ((d_of x : ℚ) - 2 * (b : ℚ))) := by
    have h1 := Finset.sum_filter_add_sum_filter_not F (fun x => 2 ≤ k_of x) (fun x => (d_of x : ℚ) - 2 * (b : ℚ))
    rw [← h1]; congr 2; ext x; simp only [Finset.mem_filter, Finact]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  have hact_le : ∑ x ∈ Fact, ((d_of x : ℚ) - 2 * (b : ℚ)) ≤ 0 :=
    (Finset.sum_le_sum (fun x hx => P_val_std_ge hb (Finset.mem_filter.mp hx).2)).trans hcost
  have hsurp_q : (2 : ℚ) ≤ ∑ x ∈ F, ((d_of x : ℚ) - 2 * (b : ℚ)) := by
    have hcast : ((2 : ℤ) : ℚ) ≤ ((∑ x ∈ F, ((d_of x : ℤ) - 2 * (b : ℤ)) : ℤ) : ℚ) := by exact_mod_cast hsurp
    simpa using hcast
  have hinact_q : (2 : ℚ) ≤ ∑ x ∈ Finact, ((d_of x : ℚ) - 2 * (b : ℚ)) := by linarith
  have hinact_z : (2 : ℤ) ≤ ∑ x ∈ Finact, ((d_of x : ℤ) - 2 * (b : ℤ)) := by
    have : ((2 : ℤ) : ℚ) ≤ ((∑ x ∈ Finact, ((d_of x : ℤ) - 2 * (b : ℤ)) : ℤ) : ℚ) := by simpa using hinact_q
    exact_mod_cast this
  refine ⟨hinact_z, fun hle2 x hxF hkx => ?_⟩
  by_contra hgt; push Not at hgt
  have hx_act : x ∈ Fact := Finset.mem_filter.mpr ⟨hxF, hkx⟩
  have hstrict : ∑ y ∈ Fact, ((d_of y : ℚ) - 2 * (b : ℚ)) <
      ∑ y ∈ Fact, P_val false b (k_of y) (k_of y) (d_of y) :=
    Finset.sum_lt_sum (fun y hy => P_val_std_ge hb (Finset.mem_filter.mp hy).2)
      ⟨x, hx_act, P_val_std_gt_of_gt hb hkx hgt⟩
  have hle2_q : ∑ y ∈ Finact, ((d_of y : ℚ) - 2 * (b : ℚ)) ≤ 2 := by
    have : ((∑ y ∈ Finact, ((d_of y : ℤ) - 2 * (b : ℤ)) : ℤ) : ℚ) ≤ ((2 : ℤ) : ℚ) := by exact_mod_cast hle2
    simpa using this
  linarith

omit [Fintype V] in
/-- **Deficient-run contradiction engine (for Proposition 11.2 `bottom`, Lemma 12.1 `three`, and Proposition 12.3 `paired`)**:
If every inactive site in `F` has `d_x ≤ 2b`, and the total slack across active sites
`∑_{x ∈ F, k_x ≥ 2} ((d_x - 2b) - P_val useMod b k_x (ρ x) d_x)` is strictly less than `2`,
then `2 ≤ ∑_{x ∈ F} (d_x - 2b)` and `∑_{x ∈ F, k_x ≥ 2} P_val ≤ 0` yield `False`! -/
theorem surplus_deficient_contradiction {b : ℕ} (useMod : Bool)
    (F : Finset V) (k_of d_of ρ : V → ℕ)
    (hsurp : (2 : ℤ) ≤ ∑ x ∈ F, ((d_of x : ℤ) - 2 * (b : ℤ)))
    (hcost : ∑ x ∈ F.filter (fun x => 2 ≤ k_of x), P_val useMod b (k_of x) (ρ x) (d_of x) ≤ 0)
    (hinact_le : ∀ x ∈ F, k_of x ≤ 1 → d_of x ≤ 2 * b)
    (hslack : ∑ x ∈ F.filter (fun x => 2 ≤ k_of x),
      (((d_of x : ℚ) - 2 * (b : ℚ)) - P_val useMod b (k_of x) (ρ x) (d_of x)) < 2) :
    False := by
  let Fact := F.filter (fun x => 2 ≤ k_of x)
  let Finact := F.filter (fun x => k_of x ≤ 1)
  have hpart : ∑ x ∈ F, ((d_of x : ℚ) - 2 * (b : ℚ)) =
      (∑ x ∈ Fact, ((d_of x : ℚ) - 2 * (b : ℚ))) +
      (∑ x ∈ Finact, ((d_of x : ℚ) - 2 * (b : ℚ))) := by
    have h1 := Finset.sum_filter_add_sum_filter_not F (fun x => 2 ≤ k_of x) (fun x => (d_of x : ℚ) - 2 * (b : ℚ))
    rw [← h1]; congr 2; ext x; simp only [Finset.mem_filter, Finact]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  have hinact_nonpos : ∑ x ∈ Finact, ((d_of x : ℚ) - 2 * (b : ℚ)) ≤ 0 := by
    calc _ ≤ ∑ _x ∈ Finact, (0 : ℚ) := Finset.sum_le_sum (fun x hx => by
          have h1 := hinact_le x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
          have hq : (d_of x : ℚ) ≤ 2 * (b : ℚ) := by exact_mod_cast h1
          linarith)
      _ = 0 := by simp
  have hsurp_q : (2 : ℚ) ≤ ∑ x ∈ F, ((d_of x : ℚ) - 2 * (b : ℚ)) := by
    have : ((2 : ℤ) : ℚ) ≤ ((∑ x ∈ F, ((d_of x : ℤ) - 2 * (b : ℤ)) : ℤ) : ℚ) := by exact_mod_cast hsurp
    simpa using this
  rw [Finset.sum_sub_distrib] at hslack
  linarith

end GlobalComparison

end KKOre
