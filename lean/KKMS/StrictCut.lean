module

public import KKMS.Basic
public import KKMS.StrictPeel

@[expose] public section

/-!
# Strict Ore Cut Search, Reservations, and Round Bounds (`Sections 2.2–2.5`)

Formalizes:
1. Cut potential `cutPhi` and vertex scores `vertexScore` (`eq:potential`),
   short-side closed forms (`eq:seed`, `eq:shortphi`), and seed initialization `initCut`
   satisfying `eq:cap` (`Φ₀ ≥ s - s²` and `Φ - Φ₀ ≤ s²` whenever `min(p₀, p₁) ≤ s`).
2. **Lemma 2.4 (`lem:score`)**: gain formula (`eq:gain`) and internal edge score bound (`eq:edge`).
3. **Section 2.3 (`lem:reserve`, `prop:full`)**: full-cut singleton scan, batch move of size
   `u = 2r - s + 1`, and terminal reservation `T` with charges `U`.
4. **Section 2.4 (`prop:shortstop`)**: short-cut rules 1–3 and stopping invariants (`eq:shortstop`).
5. **Section 2.5 (`lem:rounds`)**: deterministic cut search `runCutSearch` with exact prefix
   invariant proving termination within `16 p²` rounds, at most `12 s²` short rounds,
   `fullShifts ≤ gain`, and exact probe/pair-check accounting.
-/

namespace KKMS

open SimpleGraph Finset

section StrictCut

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-! ### 1. Potential, Scores, and Seed Initialization (`eq:potential`, `eq:seed`, `eq:cap`) -/

/-- Cut potential `Φ = s · e(V₀, V₁) - p₀ p₁ - (s - p₀)_+² - (s - p₁)_+²` (`eq:potential`),
where `V₁ ⊆ V` and `V₀ = V \ V₁`. -/
def cutPhi (V V₁ : Finset (Fin N)) (s : ℕ) : ℤ :=
  (s : ℤ) * (crossEdges G (V \ V₁) V₁ : ℤ) - ((V \ V₁).card : ℤ) * (V₁.card : ℤ)
    - (max ((s : ℤ) - ((V \ V₁).card : ℤ)) 0) ^ 2 - (max ((s : ℤ) - (V₁.card : ℤ)) 0) ^ 2

/-- Vertex score `h(x) = 2 d_{Vᵢ}(x) - d_V(x) + k - 2 qᵢ` (`eq:potential`) on side `side` of `V`. -/
def sideScore (V side : Finset (Fin N)) (k s : ℕ) (x : Fin N) : ℤ :=
  2 * (degIn G side x : ℤ) - (degIn G V x : ℤ) + (k : ℤ) - 2 * ((side.card / s : ℕ) : ℤ)

/-- Helper: for `2 ≤ k`, `1 ≤ a < s`, `(k * s - a) / s = k - 1`. -/
lemma div_sub_of_lt {k s a : ℕ} (hk : 2 ≤ k) (ha1 : 1 ≤ a) (has : a < s) :
    (k * s - a) / s = k - 1 := by
  have hks : k * s = (k - 1) * s + s := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.succ_mul]
  have heq : k * s - a = (k - 1) * s + (s - a) := by omega
  rw [heq, mul_comm (k - 1) s, Nat.mul_add_div (by omega : 0 < s),
      Nat.div_eq_of_lt (by omega : s - a < s)]
  omega

/-- Symmetry of `cutPhi` under swapping `V₁` and `V \ V₁`. -/
lemma cutPhi_sdiff {V V₁ : Finset (Fin N)} (hV₁ : V₁ ⊆ V) (s : ℕ) :
    cutPhi G V (V \ V₁) s = cutPhi G V V₁ s := by
  unfold cutPhi
  rw [Finset.sdiff_sdiff_eq_self hV₁, crossEdges_comm]
  ring

/-- Short-side potential identity (`eq:shortphi`): whenever `A = V₁` satisfies `1 ≤ |A| ≤ s`
and `|V| = k * s` with `k ≥ 2`,
`Φ = s (e(A, V \ A) - (k - 2)|A|) - s²`. -/
lemma cutPhi_short_eq {V A : Finset (Fin N)} {k s : ℕ} (hk : 2 ≤ k)
    (hVcard : V.card = k * s) (hAV : A ⊆ V) (hAs : A.card ≤ s) :
    cutPhi G V A s =
      (s : ℤ) * ((crossEdges G A (V \ A) : ℤ) - ((k : ℤ) - 2) * (A.card : ℤ)) - (s : ℤ) ^ 2 := by
  unfold cutPhi
  have hBcard : (V \ A).card = k * s - A.card := by
    rw [Finset.card_sdiff_of_subset hAV, hVcard]
  have h2s : 2 * s ≤ k * s := Nat.mul_le_mul_right s hk
  have hAle : A.card ≤ k * s := by omega
  have hBge : s ≤ (V \ A).card := by omega
  have hmaxB : max ((s : ℤ) - ((V \ A).card : ℤ)) 0 = 0 := max_eq_right (by omega)
  have hmaxA : max ((s : ℤ) - (A.card : ℤ)) 0 = (s : ℤ) - (A.card : ℤ) := max_eq_left (by omega)
  rw [hmaxB, hmaxA, crossEdges_comm]
  have hBint : ((V \ A).card : ℤ) = (k : ℤ) * (s : ℤ) - (A.card : ℤ) := by
    rw [hBcard]; omega
  rw [hBint]
  ring

/-- Seed potential identity (`eq:seed`): whenever `|A| ≤ s` and `|V| = k * s` (`k ≥ 2`),
`Φ = s (∑_{x ∈ A} (d_V(x) - k + 2) - 2 e(A)) - s²`. -/
lemma cutPhi_seed_eq {V A : Finset (Fin N)} {k s : ℕ} (hk : 2 ≤ k)
    (hVcard : V.card = k * s) (hAV : A ⊆ V) (hAs : A.card ≤ s) :
    cutPhi G V A s =
      (s : ℤ) * ((∑ x ∈ A, ((degIn G V x : ℤ) - (k : ℤ) + 2)) - (twiceEdges G A : ℤ))
        - (s : ℤ) ^ 2 := by
  rw [cutPhi_short_eq G hk hVcard hAV hAs]
  have hcross : (crossEdges G A (V \ A) : ℤ) =
      (∑ x ∈ A, (degIn G V x : ℤ)) - (twiceEdges G A : ℤ) := by
    have h := crossEdges_add_twiceEdges G hAV
    have h' : (crossEdges G A (V \ A) : ℤ) + (twiceEdges G A : ℤ) =
        ∑ x ∈ A, (degIn G V x : ℤ) := by
      exact_mod_cast h
    linarith
  have hsum : ∑ x ∈ A, ((degIn G V x : ℤ) - (k : ℤ) + 2) =
      (∑ x ∈ A, (degIn G V x : ℤ)) - ((k : ℤ) - 2) * (A.card : ℤ) := by
    have h1 : ∀ x ∈ A, ((degIn G V x : ℤ) - (k : ℤ) + 2) =
        (degIn G V x : ℤ) - ((k : ℤ) - 2) := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hcross, hsum]
  ring

/-- Global potential bounds `-p² ≤ Φ ≤ p²` (used in Lemma 2.8). -/
lemma cutPhi_bounds {V V₁ : Finset (Fin N)} {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k) (hV₁ : V₁ ⊆ V) :
    -((k * s : ℤ) ^ 2) ≤ cutPhi G V V₁ s ∧ cutPhi G V V₁ s ≤ (k * s : ℤ) ^ 2 := by
  set p := k * s
  set V₀ := V \ V₁
  have hdisj : Disjoint V₀ V₁ := Finset.sdiff_disjoint
  have hunion : V₀ ∪ V₁ = V := Finset.sdiff_union_of_subset hV₁
  have hp_sum : V₀.card + V₁.card = p := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hVcard]
  have hmaxdeg : ∀ x ∈ V, degIn G V x ≤ 2 * k - 2 := by
    intro x hx
    by_cases h0 : degIn G V x = 0
    · omega
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      rw [mem_nbrsIn] at hy
      have hy1 : 1 ≤ degIn G V y := Finset.card_pos.mpr ⟨x, (mem_nbrsIn G).mpr ⟨hx, hy.2.symm⟩⟩
      have hsum := hOre x hx y hy.1 hy.2
      omega
  have hcross_le : crossEdges G V₀ V₁ ≤ p * (k - 1) := by
    have h2 : 2 * crossEdges G V₀ V₁ ≤ ∑ x ∈ V, degIn G V x := by
      have h1 : crossEdges G V₀ V₁ ≤ ∑ x ∈ V₀, degIn G V x := by
        unfold crossEdges
        exact Finset.sum_le_sum (fun x _ => degIn_mono G hV₁ x)
      have h2' : crossEdges G V₁ V₀ ≤ ∑ x ∈ V₁, degIn G V x := by
        unfold crossEdges
        exact Finset.sum_le_sum (fun x _ => degIn_mono G Finset.sdiff_subset x)
      rw [crossEdges_comm G V₁ V₀] at h2'
      have hsumV : ∑ x ∈ V, degIn G V x = (∑ x ∈ V₀, degIn G V x) + ∑ x ∈ V₁, degIn G V x := by
        have h := Finset.sum_union hdisj (f := fun x => degIn G V x)
        rwa [hunion] at h
      omega
    have hsum_le : ∑ x ∈ V, degIn G V x ≤ p * (2 * k - 2) := by
      calc ∑ x ∈ V, degIn G V x
          ≤ ∑ _x ∈ V, (2 * k - 2) := Finset.sum_le_sum (fun x hx => hmaxdeg x hx)
        _ = V.card * (2 * k - 2) := by simp
        _ = p * (2 * k - 2) := by rw [hVcard]
    have h2k : p * (2 * k - 2) = 2 * (p * (k - 1)) := by
      have : 2 * k - 2 = 2 * (k - 1) := by omega
      rw [this]; ring
    omega
  have hs_cross : (s : ℤ) * (crossEdges G V₀ V₁ : ℤ) ≤ (p : ℤ) ^ 2 := by
    have h1 : s * crossEdges G V₀ V₁ ≤ s * (p * (k - 1)) := Nat.mul_le_mul_left s hcross_le
    have hsk : s * (k - 1) ≤ p := by
      calc s * (k - 1) ≤ s * k := Nat.mul_le_mul_left s (by omega)
        _ = p := mul_comm s k
    have h2 : s * (p * (k - 1)) ≤ p * p := by
      calc s * (p * (k - 1)) = p * (s * (k - 1)) := by ring
        _ ≤ p * p := Nat.mul_le_mul_left p hsk
    have h3 : s * crossEdges G V₀ V₁ ≤ p ^ 2 := by
      rw [sq]; exact le_trans h1 h2
    exact_mod_cast h3
  have h2prod_le : 2 * ((V₀.card : ℤ) * (V₁.card : ℤ)) ≤ (p : ℤ) ^ 2 := by
    have hsq : ((V₀.card : ℤ) + (V₁.card : ℤ)) ^ 2 = (p : ℤ) ^ 2 := by
      have : (V₀.card : ℤ) + (V₁.card : ℤ) = (p : ℤ) := by exact_mod_cast hp_sum
      rw [this]
    have hnonneg : 0 ≤ ((V₀.card : ℤ) - (V₁.card : ℤ)) ^ 2 := sq_nonneg _
    nlinarith
  have hpen0 : (max ((s : ℤ) - (V₀.card : ℤ)) 0) ^ 2 ≤ (s : ℤ) ^ 2 := by
    have h0 : 0 ≤ max ((s : ℤ) - (V₀.card : ℤ)) 0 := le_max_right _ _
    have h1 : max ((s : ℤ) - (V₀.card : ℤ)) 0 ≤ (s : ℤ) := max_le (by omega) (by omega)
    nlinarith
  have hpen1 : (max ((s : ℤ) - (V₁.card : ℤ)) 0) ^ 2 ≤ (s : ℤ) ^ 2 := by
    have h0 : 0 ≤ max ((s : ℤ) - (V₁.card : ℤ)) 0 := le_max_right _ _
    have h1 : max ((s : ℤ) - (V₁.card : ℤ)) 0 ≤ (s : ℤ) := max_le (by omega) (by omega)
    nlinarith
  have hs_le_p : 2 * (s : ℤ) ≤ (p : ℤ) := by
    have : 2 * s ≤ k * s := Nat.mul_le_mul_right s hk
    exact_mod_cast this
  have h4s2 : 4 * (s : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := by nlinarith
  unfold cutPhi
  have hcross_nn : 0 ≤ (s : ℤ) * (crossEdges G V₀ V₁ : ℤ) := by positivity
  have hprod_nn : 0 ≤ (V₀.card : ℤ) * (V₁.card : ℤ) := by positivity
  have hpen0_nn : 0 ≤ (max ((s : ℤ) - (V₀.card : ℤ)) 0) ^ 2 := sq_nonneg _
  have hpen1_nn : 0 ≤ (max ((s : ℤ) - (V₁.card : ℤ)) 0) ^ 2 := sq_nonneg _
  have hp_cast : (p : ℤ) = (k : ℤ) * (s : ℤ) := by exact_mod_cast rfl
  rw [← hp_cast]
  constructor <;> nlinarith

/-- Helper: take up to `s` vertices of highest `degIn G V` from a finite set `H`. -/
def topKByDeg (V H : Finset (Fin N)) (s : ℕ) : Finset (Fin N) :=
  let sorted := (H.sort (· ≤ ·)).mergeSort (fun x y => decide (degIn G V y ≤ degIn G V x))
  (sorted.take s).toFinset

lemma topKByDeg_spec (V H : Finset (Fin N)) (s : ℕ) :
    let T := topKByDeg G V H s
    T ⊆ H ∧ T.card = min H.card s ∧
      ∀ x ∈ T, ∀ y ∈ H \ T, degIn G V y ≤ degIn G V x := by
  intro T
  set L0 := H.sort (· ≤ ·)
  set cmp : Fin N → Fin N → Bool := fun x y => decide (degIn G V y ≤ degIn G V x)
  set L := L0.mergeSort cmp
  have hperm : L.Perm L0 := List.mergeSort_perm L0 cmp
  have hnodup0 : L0.Nodup := H.sort_nodup (· ≤ ·)
  have hnodupL : L.Nodup := hperm.nodup_iff.mpr hnodup0
  have hlenL : L.length = H.card := by
    rw [hperm.length_eq, Finset.length_sort]
  have hmemL : ∀ x, x ∈ L ↔ x ∈ H := by
    intro x; rw [hperm.mem_iff, Finset.mem_sort]
  have htrans : ∀ a b c : Fin N, cmp a b = true → cmp b c = true → cmp a c = true := by
    intro a b c hab hbc
    simp only [cmp, decide_eq_true_eq] at hab hbc ⊢
    omega
  have htotal : ∀ a b : Fin N, (cmp a b || cmp b a) = true := by
    intro a b
    simp only [Bool.or_eq_true, cmp, decide_eq_true_eq]
    omega
  have hsorted : L.Pairwise (fun a b => cmp a b = true) :=
    List.pairwise_mergeSort htrans htotal L0
  have hsub : T ⊆ H := by
    intro x hx
    have hx' : x ∈ L.take s := List.mem_toFinset.mp hx
    exact (hmemL x).mp (List.mem_of_mem_take hx')
  have hcard : T.card = min H.card s := by
    have hnd_take : (L.take s).Nodup := hnodupL.take
    rw [show T = (L.take s).toFinset from rfl, List.toFinset_card_of_nodup hnd_take,
        List.length_take, hlenL]
    omega
  have hdom : ∀ x ∈ T, ∀ y ∈ H \ T, degIn G V y ≤ degIn G V x := by
    intro x hx y hy
    have hx_take : x ∈ L.take s := List.mem_toFinset.mp hx
    have hyH : y ∈ H := (Finset.mem_sdiff.mp hy).1
    have hy_not : y ∉ L.take s := fun h => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr h)
    have hyL : y ∈ L := (hmemL y).mpr hyH
    obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp hx_take
    rw [List.length_take] at hix_lt
    have hix_L : ix < L.length := lt_of_lt_of_le hix_lt (Nat.min_le_right _ _)
    have hix_s : ix < s := lt_of_lt_of_le hix_lt (Nat.min_le_left _ _)
    have hLix : L[ix] = x := by
      rw [← hix_eq, List.getElem_take]
    obtain ⟨iy, hiy_L, hLiy⟩ := List.mem_iff_getElem.mp hyL
    have hiy_ge : s ≤ iy := by
      by_contra hlt
      push Not at hlt
      have : L[iy] ∈ L.take s := by
        rw [List.mem_iff_getElem]
        exact ⟨iy, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      rw [hLiy] at this
      exact hy_not this
    have hpair := List.pairwise_iff_getElem.mp hsorted ix iy hix_L hiy_L (by omega)
    rw [hLix, hLiy] at hpair
    simpa [cmp] using hpair
  exact ⟨hsub, hcard, hdom⟩

/-- Deterministic seed `V₁` for the cut search (`Section 2.2`):
take up to `s` highest-degree high vertices (`d(x) ≥ k`); if none exist, take the first
vertex of degree `k - 1`. -/
def initSeed (V : Finset (Fin N)) (k s : ℕ) : Finset (Fin N) :=
  let H := V.filter (fun x => k ≤ degIn G V x)
  if H.Nonempty then
    topKByDeg G V H s
  else
    match (V.filter (fun x => k - 1 ≤ degIn G V x)).sort (· ≤ ·) with
    | x :: _ => {x}
    | [] => ∅

/-- Seed properties and **Equation (3) (`eq:cap`)**:
assuming `k, s ≥ 2`, `|V| = k * s`, `HasStrictOreOn G V k`, and `∃ x ∈ V, k - 1 ≤ d_V(x)`:
1. `V₁ := initSeed G V k s` is nonempty, `V₁ ⊆ V`, `V₁.card ≤ s`, and `IsIndep G V₁`.
2. `Φ₀ := cutPhi G V V₁ s ≥ s - s²`.
3. For ANY `A ⊆ V` with `1 ≤ A.card ≤ s`, `cutPhi G V A s - Φ₀ ≤ s²`. -/
lemma initSeed_spec {V : Finset (Fin N)} {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hmax : ∃ x ∈ V, k - 1 ≤ degIn G V x) :
    let V₁ := initSeed G V k s
    V₁ ⊆ V ∧ 1 ≤ V₁.card ∧ V₁.card ≤ s ∧ IsIndep G V₁ ∧
    (s : ℤ) - (s : ℤ) ^ 2 ≤ cutPhi G V V₁ s ∧
    (∀ A : Finset (Fin N), A ⊆ V → 1 ≤ A.card → A.card ≤ s →
      cutPhi G V A s - cutPhi G V V₁ s ≤ (s : ℤ) ^ 2) := by
  intro V₁
  set H := V.filter (fun x => k ≤ degIn G V x)
  by_cases hH : H.Nonempty
  · have hV₁_eq : V₁ = topKByDeg G V H s := by simp [V₁, initSeed, hH, H]
    obtain ⟨hsubH, hcard, hdom⟩ := topKByDeg_spec G V H s
    rw [← hV₁_eq] at hsubH hcard hdom
    have hH_sub : H ⊆ V := Finset.filter_subset _ V
    have hV₁_sub : V₁ ⊆ V := Subset.trans hsubH hH_sub
    have hV₁_ge1 : 1 ≤ V₁.card := by
      have hHpos : 1 ≤ H.card := Finset.card_pos.mpr hH
      omega
    have hV₁_le : V₁.card ≤ s := by omega
    have hV₁_indep : IsIndep G V₁ := by
      intro x hx y hy
      exact isIndep_high_of_strictOre G hOre x (hsubH hx) y (hsubH hy)
    have hPhi0_eq : cutPhi G V V₁ s =
        (s : ℤ) * (∑ x ∈ V₁, ((degIn G V x : ℤ) - (k : ℤ) + 2)) - (s : ℤ) ^ 2 := by
      rw [cutPhi_seed_eq G hk hVcard hV₁_sub hV₁_le, twiceEdges_eq_zero_of_isIndep G hV₁_indep]
      simp
    have hterm_ge2 : ∀ x ∈ H, (2 : ℤ) ≤ (degIn G V x : ℤ) - (k : ℤ) + 2 := by
      intro x hx
      have hx_deg : k ≤ degIn G V x := (Finset.mem_filter.mp hx).2
      omega
    have hPhi0_ge : (s : ℤ) - (s : ℤ) ^ 2 ≤ cutPhi G V V₁ s := by
      rw [hPhi0_eq]
      have hsum_ge : (1 : ℤ) ≤ ∑ x ∈ V₁, ((degIn G V x : ℤ) - (k : ℤ) + 2) := by
        calc (1 : ℤ) ≤ (2 : ℤ) * (V₁.card : ℤ) := by omega
          _ = ∑ _x ∈ V₁, (2 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ x ∈ V₁, ((degIn G V x : ℤ) - (k : ℤ) + 2) :=
              Finset.sum_le_sum (fun x hx => hterm_ge2 x (hsubH hx))
      nlinarith
    have hcap : ∀ A : Finset (Fin N), A ⊆ V → 1 ≤ A.card → A.card ≤ s →
        cutPhi G V A s - cutPhi G V V₁ s ≤ (s : ℤ) ^ 2 := by
      intro A hAV _ hAs
      rw [cutPhi_seed_eq G hk hVcard hAV hAs, hPhi0_eq]
      set AH := A ∩ H
      set AL := A \ H
      have hdisj_AL : Disjoint AH AL :=
        Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
      have hunion_A : AH ∪ AL = A := by
        ext x; simp [AH, AL]; tauto
      have hsumA : ∑ x ∈ A, ((degIn G V x : ℤ) - (k : ℤ) + 2) =
          (∑ x ∈ AH, ((degIn G V x : ℤ) - (k : ℤ) + 2)) +
          (∑ x ∈ AL, ((degIn G V x : ℤ) - (k : ℤ) + 2)) := by
        rw [← hunion_A, Finset.sum_union hdisj_AL]
      have hAL_le : ∑ x ∈ AL, ((degIn G V x : ℤ) - (k : ℤ) + 2) ≤ (s : ℤ) := by
        have h1 : ∑ x ∈ AL, ((degIn G V x : ℤ) - (k : ℤ) + 2) ≤ ∑ _x ∈ AL, (1 : ℤ) := by
          apply Finset.sum_le_sum
          intro x hx
          have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
          have hxnotH : x ∉ H := (Finset.mem_sdiff.mp hx).2
          have hxdeg : degIn G V x < k := by
            by_contra hge
            exact hxnotH (Finset.mem_filter.mpr ⟨hAV hxA, by omega⟩)
          omega
        have hALcard : AL.card ≤ s := le_trans (Finset.card_le_card Finset.sdiff_subset) hAs
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        omega
      -- Key comparison: ∑_{AH} (deg - k + 2) ≤ ∑_{V₁} (deg - k + 2)
      have hAH_le : ∑ x ∈ AH, ((degIn G V x : ℤ) - (k : ℤ) + 2) ≤
          ∑ x ∈ V₁, ((degIn G V x : ℤ) - (k : ℤ) + 2) := by
        set I := AH ∩ V₁
        set P := AH \ V₁
        set Q := V₁ \ AH
        have hAH_split : AH = I ∪ P := by ext x; simp [I, P]; tauto
        have hV1_split : V₁ = I ∪ Q := by ext x; simp [I, Q]; tauto
        have hdisj1 : Disjoint I P :=
          Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
        have hdisj2 : Disjoint I Q :=
          Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)
        rw [hAH_split, Finset.sum_union hdisj1, hV1_split, Finset.sum_union hdisj2]
        apply Int.add_le_add_left
        by_cases hP : P.Nonempty
        · -- `P ⊆ H \ V₁` is nonempty, so `H.card > V₁.card`, hence `V₁.card = s`!
          have hPsub : P ⊆ H \ V₁ := by
            intro x hx
            rw [Finset.mem_sdiff] at hx ⊢
            exact ⟨(Finset.mem_inter.mp hx.1).2, hx.2⟩
          have hPcard_le_Qcard : P.card ≤ Q.card := by
            have hV1_eq_s : V₁.card = s := by
              by_contra hne
              have hlt : H.card < s := by omega
              have hV1H : V₁.card = H.card := by omega
              have hEq : V₁ = H := Finset.eq_of_subset_of_card_le hsubH (by omega)
              obtain ⟨x, hx⟩ := hP
              have hx' := hPsub hx
              rw [hEq] at hx'
              simp at hx'
            have hAH_le_s : AH.card ≤ s := le_trans (Finset.card_le_card Finset.inter_subset_left) hAs
            have h1 : I.card + P.card = AH.card := by
              rw [← Finset.card_union_of_disjoint hdisj1, ← hAH_split]
            have h2 : I.card + Q.card = V₁.card := by
              rw [← Finset.card_union_of_disjoint hdisj2, ← hV1_split]
            omega
          -- Pick minimum value on `Q` (every `x ∈ Q` dominates every `y ∈ P`!)
          have hQ_ne : Q.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hP) hPcard_le_Qcard)
          obtain ⟨q0, hq0Q, hq0_min⟩ := Finset.exists_min_image Q (fun x => degIn G V x) hQ_ne
          have hP_le_m : ∑ y ∈ P, ((degIn G V y : ℤ) - (k : ℤ) + 2) ≤
              (P.card : ℤ) * ((degIn G V q0 : ℤ) - (k : ℤ) + 2) := by
            calc ∑ y ∈ P, ((degIn G V y : ℤ) - (k : ℤ) + 2)
                ≤ ∑ _y ∈ P, ((degIn G V q0 : ℤ) - (k : ℤ) + 2) := by
                    apply Finset.sum_le_sum
                    intro y hy
                    have := hdom q0 (Finset.mem_sdiff.mp hq0Q).1 y (hPsub hy)
                    omega
              _ = (P.card : ℤ) * ((degIn G V q0 : ℤ) - (k : ℤ) + 2) := by simp
          have hm_le_Q : (Q.card : ℤ) * ((degIn G V q0 : ℤ) - (k : ℤ) + 2) ≤
              ∑ x ∈ Q, ((degIn G V x : ℤ) - (k : ℤ) + 2) := by
            calc (Q.card : ℤ) * ((degIn G V q0 : ℤ) - (k : ℤ) + 2)
                = ∑ _x ∈ Q, ((degIn G V q0 : ℤ) - (k : ℤ) + 2) := by simp
              _ ≤ ∑ x ∈ Q, ((degIn G V x : ℤ) - (k : ℤ) + 2) := by
                    apply Finset.sum_le_sum
                    intro x hx
                    have := hq0_min x hx
                    omega
          have hpos_q0 : (0 : ℤ) ≤ (degIn G V q0 : ℤ) - (k : ℤ) + 2 := by
            have := hterm_ge2 q0 (hsubH (Finset.mem_sdiff.mp hq0Q).1)
            omega
          have hPQ_int : (P.card : ℤ) ≤ (Q.card : ℤ) := by exact_mod_cast hPcard_le_Qcard
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.sum_empty]
          exact Finset.sum_nonneg (fun x hx => by
            have := hterm_ge2 x (hsubH (Finset.mem_sdiff.mp hx).1); omega)
      have htw_nn : (0 : ℤ) ≤ (twiceEdges G A : ℤ) := by positivity
      rw [hsumA]
      nlinarith
    exact ⟨hV₁_sub, hV₁_ge1, hV₁_le, hV₁_indep, hPhi0_ge, hcap⟩
  · -- `H = ∅`: every vertex has degree ≤ `k - 1`, and some vertex has degree `k - 1`.
    have hall_le : ∀ x ∈ V, degIn G V x ≤ k - 1 := by
      intro x hx
      by_contra hgt
      exact hH ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩⟩
    set L := (V.filter (fun x => k - 1 ≤ degIn G V x)).sort (· ≤ ·)
    have hL_ne : L ≠ [] := by
      intro hemp
      obtain ⟨x, hxV, hdx⟩ := hmax
      have : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hxV, hdx⟩)
      simp [hemp] at this
    cases hL : L with
    | nil => exact absurd hL hL_ne
    | cons x0 rest =>
      have hx0L : x0 ∈ L := by rw [hL]; exact List.mem_cons_self
      have hx0_mem : x0 ∈ V.filter (fun x => k - 1 ≤ degIn G V x) :=
        (Finset.mem_sort (· ≤ ·)).mp hx0L
      have hx0V : x0 ∈ V := (Finset.mem_filter.mp hx0_mem).1
      have hdx0 : degIn G V x0 = k - 1 := by
        have h1 := (Finset.mem_filter.mp hx0_mem).2
        have h2 := hall_le x0 hx0V
        omega
      have hV₁_eq : V₁ = {x0} := by
        dsimp only [V₁, initSeed]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hH)]
        change (match L with | x :: _ => {x} | [] => ∅) = {x0}
        rw [hL]
      have hV₁_sub : V₁ ⊆ V := by rw [hV₁_eq]; exact Finset.singleton_subset_iff.mpr hx0V
      have hV₁_card : V₁.card = 1 := by rw [hV₁_eq]; simp
      have hV₁_indep : IsIndep G V₁ := by
        rw [hV₁_eq]
        intro a ha b hb
        rw [Finset.mem_singleton] at ha hb
        subst ha; subst hb; exact G.loopless.irrefl _
      have hPhi0_eq : cutPhi G V V₁ s = (s : ℤ) - (s : ℤ) ^ 2 := by
        rw [cutPhi_seed_eq G hk hVcard hV₁_sub (by omega), twiceEdges_eq_zero_of_isIndep G hV₁_indep,
            hV₁_eq, Finset.sum_singleton, hdx0]
        have : ((k - 1 : ℕ) : ℤ) - (k : ℤ) + 2 = 1 := by omega
        rw [this]
        ring
      refine ⟨hV₁_sub, by omega, by omega, hV₁_indep, by omega, ?_⟩
      intro A hAV _ hAs
      rw [cutPhi_seed_eq G hk hVcard hAV hAs, hPhi0_eq]
      have hsum_le : ∑ x ∈ A, ((degIn G V x : ℤ) - (k : ℤ) + 2) ≤ (s : ℤ) := by
        calc ∑ x ∈ A, ((degIn G V x : ℤ) - (k : ℤ) + 2)
            ≤ ∑ _x ∈ A, (1 : ℤ) := Finset.sum_le_sum (fun x hx => by
              have := hall_le x (hAV hx); omega)
          _ = (A.card : ℤ) := by simp
          _ ≤ (s : ℤ) := by exact_mod_cast hAs
      have htw_nn : (0 : ℤ) ≤ (twiceEdges G A : ℤ) := by positivity
      nlinarith

/-! ### 2. Lemma 2.4 (`lem:score`): Gain Formula and Edge Score Bound -/

/-- Part 1 of Lemma 2.4 (`eq:gain`): moving an independent set `U ⊆ V₁` of size `u`
to `V₀ = V \ V₁` changes the unpenalized potential `s e(V₀, V₁) - p₀ p₁` by
`s ∑_{x ∈ U} h(x) - 2 r₁ u + u²`. -/
lemma score_gain_unpenalized {V V₁ U : Finset (Fin N)} {k s : ℕ}
    (hVcard : V.card = k * s) (hV₁ : V₁ ⊆ V) (hUV₁ : U ⊆ V₁) (hU : IsIndep G U) :
    let V₀ := V \ V₁
    let V₁' := V₁ \ U
    let V₀' := V \ V₁'
    let r₁ : ℤ := (V₁.card % s : ℕ)
    let u : ℤ := U.card
    ((s : ℤ) * (crossEdges G V₀' V₁' : ℤ) - (V₀'.card : ℤ) * (V₁'.card : ℤ)) -
    ((s : ℤ) * (crossEdges G V₀ V₁ : ℤ) - (V₀.card : ℤ) * (V₁.card : ℤ)) =
      (s : ℤ) * (∑ x ∈ U, sideScore G V V₁ k s x) - 2 * r₁ * u + u ^ 2 := by
  intro V₀ V₁' V₀' r₁ u
  have hdisj : Disjoint V₁ V₀ := Finset.disjoint_sdiff
  have hunion : V₁ ∪ V₀ = V := Finset.union_sdiff_of_subset hV₁
  have hV₀'_eq : V₀' = V₀ ∪ U := by
    ext x
    simp only [V₀', V₀, V₁', mem_sdiff, mem_union]
    constructor
    · rintro ⟨hxV, hnot⟩
      by_cases hxV₁ : x ∈ V₁
      · right
        by_contra hxU
        exact hnot ⟨hxV₁, hxU⟩
      · left; exact ⟨hxV, hxV₁⟩
    · rintro (⟨hxV, hxV₁⟩ | hxU)
      · exact ⟨hxV, fun h => hxV₁ h.1⟩
      · exact ⟨hV₁ (hUV₁ hxU), fun h => h.2 hxU⟩
  have hcross_diff : (crossEdges G V₀' V₁' : ℤ) - (crossEdges G V₀ V₁ : ℤ) =
      ∑ x ∈ U, (2 * (degIn G V₁ x : ℤ) - (degIn G V x : ℤ)) := by
    rw [hV₀'_eq, crossEdges_comm G (V₀ ∪ U) V₁', crossEdges_comm G V₀ V₁]
    simpa [V₁', hunion] using crossEdges_move_indep G hdisj hUV₁ hU
  have hUle : U.card ≤ V₁.card := Finset.card_le_card hUV₁
  have hV₁le : V₁.card ≤ k * s := by rw [← hVcard]; exact Finset.card_le_card hV₁
  have hp₀ : (V₀.card : ℤ) = (k : ℤ) * (s : ℤ) - (V₁.card : ℤ) := by
    rw [show V₀.card = V.card - V₁.card from Finset.card_sdiff_of_subset hV₁, hVcard]; omega
  have hp₁' : (V₁'.card : ℤ) = (V₁.card : ℤ) - u := by
    rw [show V₁'.card = V₁.card - U.card from Finset.card_sdiff_of_subset hUV₁]; omega
  have hp₀' : (V₀'.card : ℤ) = (V₀.card : ℤ) + u := by
    have hdisj_V0_U : Disjoint V₀ U := Disjoint.symm (Disjoint.mono_left hUV₁ hdisj)
    rw [hV₀'_eq, Finset.card_union_of_disjoint hdisj_V0_U]; push_cast; rfl
  have hdiv : (V₁.card : ℤ) = (s : ℤ) * ((V₁.card / s : ℕ) : ℤ) + r₁ := by
    have hnat : s * (V₁.card / s) + V₁.card % s = V₁.card := Nat.div_add_mod V₁.card s
    have hint : (s : ℤ) * ((V₁.card / s : ℕ) : ℤ) + ((V₁.card % s : ℕ) : ℤ) = (V₁.card : ℤ) := by
      exact_mod_cast hnat
    linarith
  have hsum_score : ∑ x ∈ U, sideScore G V V₁ k s x =
      (∑ x ∈ U, (2 * (degIn G V₁ x : ℤ) - (degIn G V x : ℤ))) +
      u * ((k : ℤ) - 2 * ((V₁.card / s : ℕ) : ℤ)) := by
    unfold sideScore
    have h1 : ∀ x ∈ U,
        (2 * (degIn G V₁ x : ℤ) - (degIn G V x : ℤ) + (k : ℤ) - 2 * ((V₁.card / s : ℕ) : ℤ)) =
        (2 * (degIn G V₁ x : ℤ) - (degIn G V x : ℤ)) +
        ((k : ℤ) - 2 * ((V₁.card / s : ℕ) : ℤ)) := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hprod_diff : -((V₀'.card : ℤ) * (V₁'.card : ℤ)) + (V₀.card : ℤ) * (V₁.card : ℤ) =
      (s : ℤ) * u * ((k : ℤ) - 2 * ((V₁.card / s : ℕ) : ℤ)) - 2 * r₁ * u + u ^ 2 := by
    rw [hp₀', hp₁', hp₀, hdiv]
    ring
  rw [hsum_score]
  nlinarith

/-- Part 2 of Lemma 2.4 (`eq:edge`): every edge `xy` internal to `side ⊆ V` satisfies
`h(x) + h(y) ≥ 2 (d_{side}(x) + d_{side}(y) - 2 q) + 1`. -/
lemma edge_score_sum {V side : Finset (Fin N)} {k s : ℕ} (hk : 1 ≤ k)
    (hOre : HasStrictOreOn G V k) (hside : side ⊆ V)
    {x y : Fin N} (hx : x ∈ side) (hy : y ∈ side) (hxy : G.Adj x y) :
    sideScore G V side k s x + sideScore G V side k s y ≥
      2 * ((degIn G side x : ℤ) + (degIn G side y : ℤ) - 2 * ((side.card / s : ℕ) : ℤ)) + 1 := by
  unfold sideScore
  have hsum := hOre x (hside hx) y (hside hy) hxy
  omega

/-- Low-vertex score lower bound (`eq:low`): if `d_V(x) ≤ k - 1`, then
`h(x) ≥ 2 (d_{side}(x) - q) + 1`. -/
lemma low_score_ge {V side : Finset (Fin N)} {k s : ℕ} {x : Fin N}
    (hlow : degIn G V x < k) :
    sideScore G V side k s x ≥
      2 * ((degIn G side x : ℤ) - ((side.card / s : ℕ) : ℤ)) + 1 := by
  unfold sideScore
  omega

/-- Singleton gain formula when both sides are full (`eq:single`). -/
lemma singleton_full_gain {V V₁ : Finset (Fin N)} {k s : ℕ} (_hk : 2 ≤ k) (hs : 2 ≤ s)
    (hVcard : V.card = k * s) (hV₁ : V₁ ⊆ V)
    (hfull0 : s ≤ (V \ V₁).card) (hfull1 : s ≤ V₁.card)
    {x : Fin N} (hx : x ∈ V₁) :
    cutPhi G V (V₁.erase x) s - cutPhi G V V₁ s =
      (s : ℤ) * sideScore G V V₁ k s x - 2 * ((V₁.card % s : ℕ) : ℤ) + 1
        - (if V₁.card = s then (1 : ℤ) else 0) := by
  have hsub : ({x} : Finset (Fin N)) ⊆ V₁ := Finset.singleton_subset_iff.mpr hx
  have hind : IsIndep G {x} := by
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact G.loopless.irrefl _
  have hunp := score_gain_unpenalized G hVcard hV₁ hsub hind
  have herase : V₁ \ {x} = V₁.erase x := Finset.sdiff_singleton_eq_erase x V₁
  rw [herase] at hunp
  simp only [Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, mul_one, one_pow] at hunp
  -- Compare penalties before and after
  have hp0_ge : s ≤ (V \ V₁).card := hfull0
  have hp0'_ge : s ≤ (V \ V₁.erase x).card := by
    have hsub' : V \ V₁ ⊆ V \ V₁.erase x := Finset.sdiff_subset_sdiff Subset.rfl (Finset.erase_subset x V₁)
    exact le_trans hp0_ge (Finset.card_le_card hsub')
  have hp1'_card : (V₁.erase x).card = V₁.card - 1 := Finset.card_erase_of_mem hx
  have hpen0 : max ((s : ℤ) - ((V \ V₁).card : ℤ)) 0 = 0 := max_eq_right (by omega)
  have hpen0' : max ((s : ℤ) - ((V \ V₁.erase x).card : ℤ)) 0 = 0 := max_eq_right (by omega)
  have hpen1 : max ((s : ℤ) - (V₁.card : ℤ)) 0 = 0 := max_eq_right (by omega)
  have hpen1' : (max ((s : ℤ) - ((V₁.erase x).card : ℤ)) 0) ^ 2 =
      if V₁.card = s then (1 : ℤ) else 0 := by
    rw [hp1'_card]
    split_ifs with heq
    · have : max ((s : ℤ) - ((V₁.card - 1 : ℕ) : ℤ)) 0 = 1 := by omega
      rw [this]; norm_num
    · have : max ((s : ℤ) - ((V₁.card - 1 : ℕ) : ℤ)) 0 = 0 := max_eq_right (by omega)
      rw [this]; norm_num
  unfold cutPhi
  rw [hpen0, hpen0', hpen1, hpen1']
  linarith

/-- Batch move gain formula when both sides stay full (`Section 2.3`): moving an independent
set `U ⊆ V₁` of size `u = 2r - s + 1` where every `x ∈ U` has `h(x) = 1` gives `ΔΦ = u`. -/
lemma batch_full_gain {V V₁ U : Finset (Fin N)} {k s : ℕ} (hs : 2 ≤ s)
    (hVcard : V.card = k * s) (hV₁ : V₁ ⊆ V)
    (hfull0 : s ≤ (V \ V₁).card) (hfull1 : s ≤ V₁.card)
    (hr_big : s < 2 * (V₁.card % s))
    (hUV₁ : U ⊆ V₁) (hU : IsIndep G U)
    (hUcard : U.card = 2 * (V₁.card % s) - s + 1)
    (hUscore : ∀ x ∈ U, sideScore G V V₁ k s x = 1) :
    s ≤ (V₁ \ U).card ∧ s ≤ (V \ (V₁ \ U)).card ∧
    cutPhi G V (V₁ \ U) s - cutPhi G V V₁ s = (U.card : ℤ) := by
  have hr_lt : V₁.card % s < s := Nat.mod_lt V₁.card (by omega)
  have hdiv := Nat.div_add_mod V₁.card s
  have hq_ge1 : 1 ≤ V₁.card / s := Nat.div_pos hfull1 (by omega)
  have hu_le_r : U.card ≤ V₁.card % s := by omega
  have hfull1' : s ≤ (V₁ \ U).card := by
    rw [Finset.card_sdiff_of_subset hUV₁]
    have : s ≤ s * (V₁.card / s) := Nat.le_mul_of_pos_right s hq_ge1
    omega
  have hfull0' : s ≤ (V \ (V₁ \ U)).card := by
    have hsub : V \ V₁ ⊆ V \ (V₁ \ U) := Finset.sdiff_subset_sdiff Subset.rfl Finset.sdiff_subset
    exact le_trans hfull0 (Finset.card_le_card hsub)
  refine ⟨hfull1', hfull0', ?_⟩
  have hunp := score_gain_unpenalized G hVcard hV₁ hUV₁ hU
  have hsum1 : ∑ x ∈ U, sideScore G V V₁ k s x = (U.card : ℤ) := by
    rw [Finset.sum_congr rfl hUscore]; simp
  rw [hsum1] at hunp
  have hpen0 : max ((s : ℤ) - ((V \ V₁).card : ℤ)) 0 = 0 := max_eq_right (by omega)
  have hpen0' : max ((s : ℤ) - ((V \ (V₁ \ U)).card : ℤ)) 0 = 0 := max_eq_right (by omega)
  have hpen1 : max ((s : ℤ) - (V₁.card : ℤ)) 0 = 0 := max_eq_right (by omega)
  have hpen1' : max ((s : ℤ) - ((V₁ \ U).card : ℤ)) 0 = 0 := max_eq_right (by omega)
  unfold cutPhi
  rw [hpen0, hpen0', hpen1, hpen1']
  have hu_int : (U.card : ℤ) = 2 * ((V₁.card % s : ℕ) : ℤ) - (s : ℤ) + 1 := by omega
  nlinarith

/-! ### 3. Full Stop, Batch Search, and Lemma 2.5 (`lem:reserve`) & Proposition 2.6 (`prop:full`) -/

/-- Score upper bound (`eq:hbound`) when no singleton move from `side` has positive gain. -/
lemma hbound_of_no_singleton {V side : Finset (Fin N)} {k s : ℕ} (hs : 2 ≤ s)
    (_hfull : s ≤ side.card)
    (hno : ∀ x ∈ side,
      (s : ℤ) * sideScore G V side k s x - 2 * ((side.card % s : ℕ) : ℤ) + 1
        - (if side.card = s then (1 : ℤ) else 0) ≤ 0) :
    (2 * (side.card % s) ≤ s → ∀ x ∈ side, sideScore G V side k s x ≤ 0) ∧
    (s < 2 * (side.card % s) → ∀ x ∈ side, sideScore G V side k s x ≤ 1) := by
  have hr_lt : side.card % s < s := Nat.mod_lt side.card (by omega)
  have hs_int : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hrl_int : ((side.card % s : ℕ) : ℤ) < (s : ℤ) := by exact_mod_cast hr_lt
  constructor
  · intro hle x hx
    have hgain := hno x hx
    have hle_int : 2 * ((side.card % s : ℕ) : ℤ) ≤ (s : ℤ) := by exact_mod_cast hle
    by_cases heq : side.card = s
    · have hmod : side.card % s = 0 := by rw [heq, Nat.mod_self]
      rw [hmod] at hgain
      simp only [heq, ↓reduceIte, Nat.cast_zero, mul_zero] at hgain
      nlinarith
    · simp only [heq, ↓reduceIte] at hgain
      by_contra hgt
      have hge1 : 1 ≤ sideScore G V side k s x := by omega
      nlinarith
  · intro hgt x hx
    have hgain := hno x hx
    have hne : side.card ≠ s := by
      intro heq
      rw [heq, Nat.mod_self] at hgt
      omega
    simp only [hne, ↓reduceIte] at hgain
    by_contra hge2
    have h2 : 2 ≤ sideScore G V side k s x := by omega
    nlinarith

/-- On a side with `h ≤ 0` everywhere, `G[side]` satisfies the `q`-bound and every low vertex
in `side` has internal degree `≤ q - 1`. -/
lemma nonexceptional_side_props {V side : Finset (Fin N)} {k s : ℕ} (hk : 1 ≤ k)
    (hOre : HasStrictOreOn G V k) (hside : side ⊆ V)
    (hh0 : ∀ x ∈ side, sideScore G V side k s x ≤ 0) :
    HasStrictOreOn G side (side.card / s) ∧
    ∀ x ∈ side, degIn G V x < k → degIn G side x + 1 ≤ side.card / s := by
  constructor
  · intro x hx y hy hxy
    have hsum := edge_score_sum G (s := s) hk hOre hside hx hy hxy
    have hx0 := hh0 x hx
    have hy0 := hh0 y hy
    omega
  · intro x hx hlow
    have h1 := low_score_ge G (side := side) (s := s) hlow
    have hx0 := hh0 x hx
    omega

/-- Greedy independent marking on the exceptional side `side` (`Section 2.3`):
first mark low vertices (`degIn G V x < k`) of score 1 independently up to `u`, then mark
high vertices (`k ≤ degIn G V x`) of score 1 missing the marked low set up to total `u`.
Returns `(M_low, U_all)` where `M_low ⊆ U_all`. -/
def greedyBatchMark (V side : Finset (Fin N)) (k s u : ℕ) :
    Finset (Fin N) × Finset (Fin N) :=
  let verts := side.sort (· ≤ ·)
  let M := verts.foldl (fun (acc : Finset (Fin N)) x =>
    if acc.card < u ∧ degIn G V x < k ∧ sideScore G V side k s x = 1 ∧
       ∀ y ∈ acc, ¬ G.Adj x y
    then insert x acc else acc) ∅
  let U := verts.foldl (fun (acc : Finset (Fin N)) x =>
    if acc.card < u ∧ k ≤ degIn G V x ∧ sideScore G V side k s x = 1 ∧
       ∀ y ∈ M, ¬ G.Adj x y
    then insert x acc else acc) M
  (M, U)

/-- Data used by the reservation proof when a batch is too small. -/
def BatchProperties (V side : Finset (Fin N)) (k s u : ℕ) (M U : Finset (Fin N)) : Prop :=
    M ⊆ U ∧ U ⊆ side ∧ U.card ≤ u ∧ IsIndep G U ∧
    (∀ x ∈ M, degIn G V x < k ∧ sideScore G V side k s x = 1) ∧
    (∀ x ∈ U, sideScore G V side k s x = 1) ∧
    (U.card < u →
      (∀ x ∈ side, degIn G V x < k → sideScore G V side k s x = 1 →
        x ∈ closedNbrsIn G side M) ∧
      (∀ x ∈ side, k ≤ degIn G V x → sideScore G V side k s x = 1 →
        (∀ y ∈ M, ¬ G.Adj x y) → x ∈ U))

lemma greedyBatchMark_spec {V side : Finset (Fin N)} {k s u : ℕ}
    (hOre : HasStrictOreOn G V k) (hside : side ⊆ V) :
    let (M, U) := greedyBatchMark G V side k s u
    M ⊆ U ∧ U ⊆ side ∧ U.card ≤ u ∧ IsIndep G U ∧
    (∀ x ∈ M, degIn G V x < k ∧ sideScore G V side k s x = 1) ∧
    (∀ x ∈ U, sideScore G V side k s x = 1) ∧
    (U.card < u →
      (∀ x ∈ side, degIn G V x < k → sideScore G V side k s x = 1 →
        x ∈ closedNbrsIn G side M) ∧
      (∀ x ∈ side, k ≤ degIn G V x → sideScore G V side k s x = 1 →
        (∀ y ∈ M, ¬ G.Adj x y) → x ∈ U)) := by
  dsimp only [greedyBatchMark]
  set verts := side.sort (· ≤ ·)
  set step1 : Finset (Fin N) → Fin N → Finset (Fin N) := fun acc x =>
    if acc.card < u ∧ degIn G V x < k ∧ sideScore G V side k s x = 1 ∧
       ∀ y ∈ acc, ¬ G.Adj x y
    then insert x acc else acc
  set M := verts.foldl step1 ∅
  set step2 : Finset (Fin N) → Fin N → Finset (Fin N) := fun acc x =>
    if acc.card < u ∧ k ≤ degIn G V x ∧ sideScore G V side k s x = 1 ∧
       ∀ y ∈ M, ¬ G.Adj x y
    then insert x acc else acc
  set U := verts.foldl step2 M
  -- Invariants for fold 1 (`M`)
  have hM_inv : ∀ (l : List (Fin N)) (init : Finset (Fin N)),
      (∀ z ∈ l, z ∈ side) →
      init ⊆ side → init.card ≤ u → IsIndep G init →
      (∀ x ∈ init, degIn G V x < k ∧ sideScore G V side k s x = 1) →
      let res := l.foldl step1 init
      init ⊆ res ∧ res ⊆ side ∧ res.card ≤ u ∧ IsIndep G res ∧
      (∀ x ∈ res, degIn G V x < k ∧ sideScore G V side k s x = 1) ∧
      (res.card < u → ∀ x ∈ l, degIn G V x < k → sideScore G V side k s x = 1 →
        x ∈ closedNbrsIn G side res) := by
    intro l
    induction l with
    | nil =>
      intro init _ hsub hle hind hprop
      exact ⟨Subset.rfl, hsub, hle, hind, hprop, fun _ _ hx => by simp at hx⟩
    | cons a t ih =>
      intro init hl hsub hle hind hprop
      simp only [List.foldl_cons]
      set init' := step1 init a
      have ha_side : a ∈ side := hl a (by simp)
      have hstep_props : init ⊆ init' ∧ init' ⊆ side ∧ init'.card ≤ u ∧ IsIndep G init' ∧
          (∀ x ∈ init', degIn G V x < k ∧ sideScore G V side k s x = 1) := by
        dsimp only [init', step1]
        split_ifs with hcond
        · refine ⟨Finset.subset_insert a init, Finset.insert_subset ha_side hsub, ?_, ?_, ?_⟩
          · exact le_trans (Finset.card_insert_le a init) (by omega)
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact G.loopless.irrefl _ hxy
            · exact hcond.2.2.2 y hy' hxy
            · exact hcond.2.2.2 x hx' ((hxy).symm)
            · exact hind x hx' y hy' hxy
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ⟨hcond.2.1, hcond.2.2.1⟩
            · exact hprop x hx'
        · exact ⟨Subset.rfl, hsub, hle, hind, hprop⟩
      obtain ⟨hsub', hside', hle', hind', hprop', hmax'⟩ :=
        ih init' (fun z hz => hl z (by simp [hz])) hstep_props.2.1 hstep_props.2.2.1
          hstep_props.2.2.2.1 hstep_props.2.2.2.2
      refine ⟨Subset.trans hstep_props.1 hsub', hside', hle', hind', hprop', ?_⟩
      intro hlt x hx hlow hsc
      rcases List.mem_cons.mp hx with rfl | hx'
      · by_cases hmem : x ∈ init'
        · exact Finset.mem_filter.mpr ⟨ha_side, Or.inl (hsub' hmem)⟩
        · have hcard_lt : init.card < u :=
            lt_of_le_of_lt (Finset.card_le_card (Subset.trans hstep_props.1 hsub')) hlt
          have hnot_ind : ¬ ∀ y ∈ init, ¬ G.Adj x y := by
            intro hall
            have : init' = insert x init := by
              dsimp only [init', step1]
              exact ite_eq_left_iff.mpr (fun h => absurd ⟨hcard_lt, hlow, hsc, hall⟩ h)
            exact hmem (this ▸ Finset.mem_insert_self x init)
          push Not at hnot_ind
          obtain ⟨y, hy_init, hadj⟩ := hnot_ind
          exact Finset.mem_filter.mpr
            ⟨ha_side, Or.inr ⟨y, hsub' (hstep_props.1 hy_init), hadj.symm⟩⟩
      · exact hmax' hlt x hx' hlow hsc
  obtain ⟨_, hM_side, hM_le, hM_ind, hM_prop, hM_max⟩ :=
    hM_inv verts ∅ (fun z hz => (Finset.mem_sort (· ≤ ·)).mp hz)
      (Finset.empty_subset _) (Nat.zero_le u) (fun _ h => by simp at h) (fun _ h => by simp at h)
  -- Invariants for fold 2 (`U`)
  have hU_inv : ∀ (l : List (Fin N)) (init : Finset (Fin N)),
      (∀ z ∈ l, z ∈ side) →
      M ⊆ init → init ⊆ side → init.card ≤ u → IsIndep G init →
      (∀ x ∈ init, sideScore G V side k s x = 1) →
      (∀ x ∈ init, x ∈ M ∨ (k ≤ degIn G V x ∧ ∀ y ∈ M, ¬ G.Adj x y)) →
      let res := l.foldl step2 init
      init ⊆ res ∧ res ⊆ side ∧ res.card ≤ u ∧ IsIndep G res ∧
      (∀ x ∈ res, sideScore G V side k s x = 1) ∧
      (res.card < u → ∀ x ∈ l, k ≤ degIn G V x → sideScore G V side k s x = 1 →
        (∀ y ∈ M, ¬ G.Adj x y) → x ∈ res) := by
    intro l
    induction l with
    | nil =>
      intro init _ _ hsub hle hind hsc _
      exact ⟨Subset.rfl, hsub, hle, hind, hsc, fun _ _ hx => by simp at hx⟩
    | cons a t ih =>
      intro init hl hMsub hsub hle hind hsc hcls
      simp only [List.foldl_cons]
      set init' := step2 init a
      have ha_side : a ∈ side := hl a (by simp)
      have hstep_props : init ⊆ init' ∧ init' ⊆ side ∧ init'.card ≤ u ∧ IsIndep G init' ∧
          (∀ x ∈ init', sideScore G V side k s x = 1) ∧
          (∀ x ∈ init', x ∈ M ∨ (k ≤ degIn G V x ∧ ∀ y ∈ M, ¬ G.Adj x y)) := by
        dsimp only [init', step2]
        split_ifs with hcond
        · refine ⟨Finset.subset_insert a init, Finset.insert_subset ha_side hsub, ?_, ?_, ?_, ?_⟩
          · exact le_trans (Finset.card_insert_le a init) (by omega)
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact G.loopless.irrefl _ hxy
            · rcases hcls y hy' with hyM | ⟨hyH, _⟩
              · exact hcond.2.2.2 y hyM hxy
              · have := hOre x (hside ha_side) y (hside (hsub hy')) hxy
                have hx1 : 1 ≤ degIn G V x := Finset.card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hside (hsub hy'), hxy⟩⟩
                have := hcond.2.1
                omega
            · rcases hcls x hx' with hxM | ⟨hxH, _⟩
              · exact hcond.2.2.2 x hxM hxy.symm
              · have := hOre x (hside (hsub hx')) y (hside ha_side) hxy
                have hx1 : 1 ≤ degIn G V x := Finset.card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hside ha_side, hxy⟩⟩
                have := hcond.2.1
                omega
            · exact hind x hx' y hy' hxy
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hcond.2.2.1
            · exact hsc x hx'
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Or.inr ⟨hcond.2.1, hcond.2.2.2⟩
            · exact hcls x hx'
        · exact ⟨Subset.rfl, hsub, hle, hind, hsc, hcls⟩
      obtain ⟨hsub', hside', hle', hind', hsc', hmax'⟩ :=
        ih init' (fun z hz => hl z (by simp [hz])) (Subset.trans hMsub hstep_props.1)
          hstep_props.2.1 hstep_props.2.2.1 hstep_props.2.2.2.1
          hstep_props.2.2.2.2.1 hstep_props.2.2.2.2.2
      refine ⟨Subset.trans hstep_props.1 hsub', hside', hle', hind', hsc', ?_⟩
      intro hlt x hx hhi hsc_x hnoM
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hcard_lt : init.card < u :=
          lt_of_le_of_lt (Finset.card_le_card (Subset.trans hstep_props.1 hsub')) hlt
        have hmem : x ∈ init' := by
          have : init' = insert x init := by
            dsimp only [init', step2]
            exact ite_eq_left_iff.mpr (fun h => absurd ⟨hcard_lt, hhi, hsc_x, hnoM⟩ h)
          rw [this]; exact Finset.mem_insert_self x init
        exact hsub' hmem
      · exact hmax' hlt x hx' hhi hsc_x hnoM
  obtain ⟨hMU, hU_side, hU_le, hU_ind, hU_sc, hU_max⟩ :=
    hU_inv verts M (fun z hz => (Finset.mem_sort (· ≤ ·)).mp hz)
      Subset.rfl hM_side hM_le hM_ind (fun x hx => (hM_prop x hx).2) (fun x hx => Or.inl hx)
  refine ⟨hMU, hU_side, hU_le, hU_ind, hM_prop, hU_sc, ?_⟩
  intro hlt
  have hM_lt : M.card < u := lt_of_le_of_lt (Finset.card_le_card hMU) hlt
  exact ⟨fun x hx hlow hsc => hM_max hM_lt x ((Finset.mem_sort (· ≤ ·)).mpr hx) hlow hsc,
         fun x hx hhi hsc hnoM => hU_max hlt x ((Finset.mem_sort (· ≤ ·)).mpr hx) hhi hsc hnoM⟩

/-- Ordered list of all tight internal edges `(x, y)` in `side` (`d_{side}(x) + d_{side}(y) = 2 q`). -/
def tightEdgesList (side : Finset (Fin N)) (q : ℕ) : List (Fin N × Fin N) :=
  let verts := side.sort (· ≤ ·)
  verts.flatMap fun x =>
    verts.filterMap fun y =>
      if x < y ∧ G.Adj x y ∧ degIn G side x + degIn G side y = 2 * q then some (x, y) else none

/-- **Lemma 2.5 (`lem:reserve`)**: constructive reservation `(T, U_ch)` on the exceptional side
when `greedyBatchMark` found fewer than `u = 2r - s + 1` vertices. -/
def buildReservation (V side : Finset (Fin N)) (k s : ℕ) (M : Finset (Fin N)) :
    Finset (Fin N) × Finset (Fin N) :=
  let q := side.card / s
  (tightEdgesList G side q).foldl (fun (acc : Finset (Fin N) × Finset (Fin N)) e =>
    let T := acc.1
    let Uch := acc.2
    let x := e.1
    let y := e.2
    if x ∉ closedNbrsIn G side T ∧ y ∉ closedNbrsIn G side T then
      if degIn G V x < k then (insert x T, insert y Uch)
      else (insert y T, insert x Uch)
    else acc) (M, M)

/-- Proof of **Lemma 2.5 (`lem:reserve`)** and **Proposition 2.6 (`prop:full`)** for the
exceptional side `side`. -/
lemma buildReservation_of_batch {V side : Finset (Fin N)} {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hside : side ⊆ V) (_hfull : s ≤ side.card) (_hfull_opp : s ≤ (V \ side).card)
    (hr_big : s < 2 * (side.card % s))
    (hh1 : ∀ x ∈ side, sideScore G V side k s x ≤ 1)
    {M U_batch : Finset (Fin N)}
    (hbm : BatchProperties G V side k s (2 * (side.card % s) - s + 1) M U_batch)
    (hfail : U_batch.card < 2 * (side.card % s) - s + 1) :
    let (T, _Uch) := buildReservation G V side k s M
    let q := side.card / s
    let b := (V \ side).card / s
    T ⊆ side ∧ IsIndep G T ∧ T.card ≤ 2 * (side.card % s) - s ∧
    (∀ x ∈ T, degIn G V x < k ∧ degIn G side x ≤ q ∧ degIn G (V \ side) x ≤ b) ∧
    HasStrictOreOn G (side \ T) q ∧
    (∀ x ∈ side \ T, degIn G V x < k → degIn G (side \ T) x + 1 ≤ q) := by
  dsimp only
  set u := 2 * (side.card % s) - s + 1
  obtain ⟨hMU, hU_side, _, hU_ind, hM_prop, hU_sc, hM_max_pair⟩ := hbm
  obtain ⟨hM_max, hU_hi_all⟩ := hM_max_pair hfail
  set q := side.card / s
  set r := side.card % s
  set b := (V \ side).card / s
  -- Arithmetic relation `k = q + b + 1` (since `r > 0` and `s ∣ |V|`)
  have hr_lt : r < s := Nat.mod_lt side.card (by omega)
  have hr_pos : 0 < r := by omega
  have hcard_sum : side.card + (V \ side).card = k * s := by
    rw [Finset.card_sdiff_of_subset hside, hVcard]
    have : side.card ≤ k * s := by rw [← hVcard]; exact Finset.card_le_card hside
    omega
  have hk_eq : k = q + b + 1 := by
    have hd1 := Nat.div_add_mod side.card s
    have hd2 := Nat.div_add_mod (V \ side).card s
    have hm2 := Nat.mod_lt (V \ side).card (by omega : 0 < s)
    -- `s * (q + b) + (r + r') = s * k`, `0 < r + r' < 2s` ⇒ `r + r' = s` and `q + b + 1 = k`
    have hmul : s * (q + b) + (r + (V \ side).card % s) = s * k := by
      have h1 : s * q + r = side.card := hd1
      have h2 : s * b + (V \ side).card % s = (V \ side).card := hd2
      have h3 : s * (q + b) = s * q + s * b := Nat.mul_add s q b
      have h4 : s * k = k * s := mul_comm s k
      omega
    have hrr : r + (V \ side).card % s = s := by
      have hlt2 : r + (V \ side).card % s < 2 * s := by omega
      have hpos : 0 < r + (V \ side).card % s := by omega
      have hdvd : s ∣ r + (V \ side).card % s := by
        refine ⟨k - (q + b), ?_⟩
        have hle : q + b ≤ k := by nlinarith
        have : s * (k - (q + b)) = s * k - s * (q + b) := Nat.mul_sub_left_distrib s k (q + b)
        omega
      rcases hdvd with ⟨c, hc⟩
      have hc1 : c = 1 := by nlinarith
      rw [hc1, mul_one] at hc
      exact hc
    nlinarith
  have hM_side : M ⊆ side := Subset.trans hMU hU_side
  have hM_ind : IsIndep G M := fun x hx y hy => hU_ind x (hMU hx) y (hMU hy)
  -- For any `x ∈ M`, `d_{side}(x) ≤ q` and `d_{V \ side}(x) ≤ b`
  have hM_degs : ∀ x ∈ M, degIn G side x ≤ q ∧ degIn G (V \ side) x ≤ b := by
    intro x hx
    have ⟨hlow, hsc⟩ := hM_prop x hx
    have h1 := low_score_ge G (side := side) (s := s) hlow
    have hdeg_sum := degIn_sdiff G hside x
    unfold sideScore at hsc
    omega
  -- Tight edge helper: if `e = (x, y)` is tight in `side` and neither end is in `cl(T)` (with `M ⊆ T`),
  -- then one end is low (score 0, `d_side ≤ q - 1`, `d_opp ≤ b`) and the other end is high (score 1, in `U_batch \ Uch`)!
  have htight_analyze : ∀ (T Uch : Finset (Fin N)),
      M ⊆ T → T ⊆ side → Uch ⊆ U_batch →
      (∀ z ∈ Uch \ M, ∃ t ∈ T, G.Adj z t) →
      ∀ x y : Fin N, x ∈ side → y ∈ side → G.Adj x y →
        degIn G side x + degIn G side y = 2 * q →
        x ∉ closedNbrsIn G side T → y ∉ closedNbrsIn G side T →
        ((degIn G V x < k ∧ k ≤ degIn G V y ∧ y ∈ U_batch ∧ y ∉ Uch ∧
          degIn G side x + 1 ≤ q ∧ degIn G (V \ side) x ≤ b) ∨
         (degIn G V y < k ∧ k ≤ degIn G V x ∧ x ∈ U_batch ∧ x ∉ Uch ∧
          degIn G side y + 1 ≤ q ∧ degIn G (V \ side) y ≤ b)) := by
    intro T Uch hMT _ _ hch_nbr x y hx hy hxy htight hx_not hy_not
    have hsum := edge_score_sum G (s := s) (by omega) hOre hside hx hy hxy
    have hsc_x := hh1 x hx
    have hsc_y := hh1 y hy
    have hsum1 : sideScore G V side k s x + sideScore G V side k s y ≥ 1 := by omega
    have hnotM_cl : ∀ w, w ∉ closedNbrsIn G side T → w ∉ closedNbrsIn G side M :=
      fun w hw h => hw (closedNbrsIn_mono_right G hMT h)
    have hcheck_side : ∀ a c : Fin N, a ∈ side → c ∈ side → G.Adj a c →
        degIn G side a + degIn G side c = 2 * q →
        a ∉ closedNbrsIn G side T → c ∉ closedNbrsIn G side T →
        sideScore G V side k s c = 1 →
        degIn G V a < k ∧ k ≤ degIn G V c ∧ c ∈ U_batch ∧ c ∉ Uch ∧
          degIn G side a + 1 ≤ q ∧ degIn G (V \ side) a ≤ b := by
      intro a c ha hc hac htg ha_not hc_not hsc_c
      -- `c` must be high (else `c ∈ cl(M) ⊆ cl(T)` by maximality of `M`)
      have hc_hi : k ≤ degIn G V c := by
        by_contra hlt
        exact hnotM_cl c hc_not (hM_max c hc (by omega) hsc_c)
      -- `a` must be low by `k`-bound
      have ha_low : degIn G V a < k := by
        have := hOre a (hside ha) c (hside hc) hac; omega
      -- `a` has score 0 (since `a ∉ cl(M)`, so `h(a) ≠ 1`, while `h(a) + h(c) ≥ 1` and `h(c) = 1`)
      have hsc_a : sideScore G V side k s a = 0 := by
        have hge : sideScore G V side k s a + sideScore G V side k s c ≥ 1 := by
          have := edge_score_sum G (s := s) (by omega) hOre hside ha hc hac; omega
        have hle : sideScore G V side k s a ≤ 1 := hh1 a ha
        have hne1 : sideScore G V side k s a ≠ 1 := by
          intro h1
          exact hnotM_cl a ha_not (hM_max a ha ha_low h1)
        omega
      -- `c` has no neighbor in `M`, so `c ∈ U_batch`
      have hc_noM : ∀ w ∈ M, ¬ G.Adj c w := by
        intro w hw hadj
        exact hnotM_cl c hc_not (Finset.mem_filter.mpr ⟨hc, Or.inr ⟨w, hw, (hadj).symm⟩⟩)
      have hc_in_U : c ∈ U_batch := hU_hi_all c hc hc_hi hsc_c hc_noM
      -- `c ∉ Uch`: `c ∉ M` (since `c` is high) and `c ∉ Uch \ M` (else `c` has neighbor in `T`)
      have hc_not_Uch : c ∉ Uch := by
        intro hmem
        by_cases hcM : c ∈ M
        · have := (hM_prop c hcM).1; omega
        · obtain ⟨t, htT, hct⟩ := hch_nbr c (Finset.mem_sdiff.mpr ⟨hmem, hcM⟩)
          exact hc_not (Finset.mem_filter.mpr ⟨hc, Or.inr ⟨t, htT, (hct).symm⟩⟩)
      -- Degree bounds on `a`: `h(c) = 1` and `d(c) ≥ k` ⇒ `2 d_side(c) ≥ 2q + 1` ⇒ `d_side(c) ≥ q + 1`
      -- so `d_side(a) ≤ q - 1`, and `h(a) = 0` ⇒ `d_{opp}(a) = d_side(a) + k - 2q ≤ b`!
      have hd_c : q + 1 ≤ degIn G side c := by
        unfold sideScore at hsc_c; omega
      have hd_a : degIn G side a + 1 ≤ q := by omega
      have hd_opp_a : degIn G (V \ side) a ≤ b := by
        have hsum_a := degIn_sdiff G hside a
        unfold sideScore at hsc_a
        omega
      exact ⟨ha_low, hc_hi, hc_in_U, hc_not_Uch, hd_a, hd_opp_a⟩
    by_cases hcy : sideScore G V side k s y = 1
    · exact Or.inl (hcheck_side x y hx hy hxy htight hx_not hy_not hcy)
    · have hcx : sideScore G V side k s x = 1 := by omega
      exact Or.inr (hcheck_side y x hy hx ((hxy).symm) (by omega) hy_not hx_not hcx)
  -- Fold invariant over `tightEdgesList G side q`
  set step : Finset (Fin N) × Finset (Fin N) → Fin N × Fin N → Finset (Fin N) × Finset (Fin N) :=
    fun acc e =>
      if e.1 ∉ closedNbrsIn G side acc.1 ∧ e.2 ∉ closedNbrsIn G side acc.1 then
        if degIn G V e.1 < k then (insert e.1 acc.1, insert e.2 acc.2)
        else (insert e.2 acc.1, insert e.1 acc.2)
      else acc
  have hfold : ∀ (es : List (Fin N × Fin N)) (init : Finset (Fin N) × Finset (Fin N)),
      (∀ e ∈ es, e.1 ∈ side ∧ e.2 ∈ side ∧ G.Adj e.1 e.2 ∧
        degIn G side e.1 + degIn G side e.2 = 2 * q) →
      M ⊆ init.1 → init.1 ⊆ side → IsIndep G init.1 →
      init.2 ⊆ U_batch → init.1.card = init.2.card →
      (∀ z ∈ init.2 \ M, ∃ t ∈ init.1, G.Adj z t) →
      (∀ x ∈ init.1, degIn G V x < k ∧ degIn G side x ≤ q ∧ degIn G (V \ side) x ≤ b) →
      let res := es.foldl step init
      init.1 ⊆ res.1 ∧ res.1 ⊆ side ∧ IsIndep G res.1 ∧
      res.2 ⊆ U_batch ∧ res.1.card = res.2.card ∧
      (∀ x ∈ res.1, degIn G V x < k ∧ degIn G side x ≤ q ∧ degIn G (V \ side) x ≤ b) ∧
      (∀ e ∈ es, e.1 ∈ closedNbrsIn G side res.1 ∨ e.2 ∈ closedNbrsIn G side res.1) := by
    intro es
    induction es with
    | nil =>
      intro init _ _ hTsub hTind hUsub hcard _ hTdeg
      exact ⟨Subset.rfl, hTsub, hTind, hUsub, hcard, hTdeg, fun _ h => by simp at h⟩
    | cons e rest ih =>
      intro init hes hMT hTsub hTind hUsub hcard hch hTdeg
      simp only [List.foldl_cons]
      obtain ⟨he1, he2, headj, hetight⟩ := hes e (by simp)
      set next := step init e
      have hnext_props :
          init.1 ⊆ next.1 ∧ M ⊆ next.1 ∧ next.1 ⊆ side ∧ IsIndep G next.1 ∧
          next.2 ⊆ U_batch ∧ next.1.card = next.2.card ∧
          (∀ z ∈ next.2 \ M, ∃ t ∈ next.1, G.Adj z t) ∧
          (∀ x ∈ next.1, degIn G V x < k ∧ degIn G side x ≤ q ∧ degIn G (V \ side) x ≤ b) ∧
          (e.1 ∈ closedNbrsIn G side next.1 ∨ e.2 ∈ closedNbrsIn G side next.1) := by
        dsimp only [next, step]
        split_ifs with hboth hlow1
        · rcases htight_analyze init.1 init.2 hMT hTsub hUsub hch e.1 e.2 he1 he2 headj hetight
              hboth.1 hboth.2 with
            ⟨_, _, he2U, he2not, hd1, hdopp1⟩ | ⟨_, hhi1, _, _, _, _⟩
          · have he1_notT : e.1 ∉ init.1 := fun h =>
              hboth.1 (Finset.mem_filter.mpr ⟨he1, Or.inl h⟩)
            have he1_noT : ∀ t ∈ init.1, ¬ G.Adj e.1 t := fun t ht hadj =>
              hboth.1 (Finset.mem_filter.mpr ⟨he1, Or.inr ⟨t, ht, (hadj).symm⟩⟩)
            refine ⟨Finset.subset_insert _ _, Subset.trans hMT (Finset.subset_insert _ _),
                    Finset.insert_subset he1 hTsub, ?_, Finset.insert_subset he2U hUsub, ?_, ?_, ?_, ?_⟩
            · intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact G.loopless.irrefl _ hab
              · exact he1_noT b hb' hab
              · exact he1_noT a ha' ((hab).symm)
              · exact hTind a ha' b hb' hab
            · rw [Finset.card_insert_of_notMem he1_notT, Finset.card_insert_of_notMem he2not, hcard]
            · intro z hz
              have hz1 := (Finset.mem_sdiff.mp hz).1
              have hz2 := (Finset.mem_sdiff.mp hz).2
              rcases Finset.mem_insert.mp hz1 with rfl | hz'
              · exact ⟨e.1, Finset.mem_insert_self _ _, (headj).symm⟩
              · obtain ⟨t, ht, hzt⟩ := hch z (Finset.mem_sdiff.mpr ⟨hz', hz2⟩)
                exact ⟨t, Finset.mem_insert_of_mem ht, hzt⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact ⟨hlow1, by omega, hdopp1⟩
              · exact hTdeg x hx'
            · exact Or.inl (Finset.mem_filter.mpr ⟨he1, Or.inl (Finset.mem_insert_self _ _)⟩)
          · omega
        · rcases htight_analyze init.1 init.2 hMT hTsub hUsub hch e.1 e.2 he1 he2 headj hetight
              hboth.1 hboth.2 with
            ⟨hlow1', _, _, _, _, _⟩ | ⟨hlow2, _, he1U, he1not, hd2, hdopp2⟩
          · exact absurd hlow1' hlow1
          · have he2_notT : e.2 ∉ init.1 := fun h =>
              hboth.2 (Finset.mem_filter.mpr ⟨he2, Or.inl h⟩)
            have he2_noT : ∀ t ∈ init.1, ¬ G.Adj e.2 t := fun t ht hadj =>
              hboth.2 (Finset.mem_filter.mpr ⟨he2, Or.inr ⟨t, ht, (hadj).symm⟩⟩)
            refine ⟨Finset.subset_insert _ _, Subset.trans hMT (Finset.subset_insert _ _),
                    Finset.insert_subset he2 hTsub, ?_, Finset.insert_subset he1U hUsub, ?_, ?_, ?_, ?_⟩
            · intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact G.loopless.irrefl _ hab
              · exact he2_noT b hb' hab
              · exact he2_noT a ha' ((hab).symm)
              · exact hTind a ha' b hb' hab
            · rw [Finset.card_insert_of_notMem he2_notT, Finset.card_insert_of_notMem he1not, hcard]
            · intro z hz
              have hz1 := (Finset.mem_sdiff.mp hz).1
              have hz2 := (Finset.mem_sdiff.mp hz).2
              rcases Finset.mem_insert.mp hz1 with rfl | hz'
              · exact ⟨e.2, Finset.mem_insert_self _ _, headj⟩
              · obtain ⟨t, ht, hzt⟩ := hch z (Finset.mem_sdiff.mpr ⟨hz', hz2⟩)
                exact ⟨t, Finset.mem_insert_of_mem ht, hzt⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact ⟨hlow2, by omega, hdopp2⟩
              · exact hTdeg x hx'
            · exact Or.inr (Finset.mem_filter.mpr ⟨he2, Or.inl (Finset.mem_insert_self _ _)⟩)
        · push Not at hboth
          refine ⟨Subset.rfl, hMT, hTsub, hTind, hUsub, hcard, hch, hTdeg, ?_⟩
          by_cases h1 : e.1 ∈ closedNbrsIn G side init.1
          · exact Or.inl h1
          · exact Or.inr (hboth h1)
      obtain ⟨hsub_r, hTsub_r, hTind_r, hUsub_r, hcard_r, hTdeg_r, hcov_r⟩ :=
        ih next (fun e' he' => hes e' (by simp [he'])) hnext_props.2.1 hnext_props.2.2.1
          hnext_props.2.2.2.1 hnext_props.2.2.2.2.1 hnext_props.2.2.2.2.2.1
          hnext_props.2.2.2.2.2.2.1 hnext_props.2.2.2.2.2.2.2.1
      refine ⟨Subset.trans hnext_props.1 hsub_r, hTsub_r, hTind_r, hUsub_r, hcard_r, hTdeg_r, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he''
      · rcases hnext_props.2.2.2.2.2.2.2.2 with h1 | h2
        · exact Or.inl (closedNbrsIn_mono_right G hsub_r h1)
        · exact Or.inr (closedNbrsIn_mono_right G hsub_r h2)
      · exact hcov_r e' he''
  have hes_valid : ∀ e ∈ tightEdgesList G side q,
      e.1 ∈ side ∧ e.2 ∈ side ∧ G.Adj e.1 e.2 ∧ degIn G side e.1 + degIn G side e.2 = 2 * q := by
    intro e he
    unfold tightEdgesList at he
    simp only [List.mem_flatMap, List.mem_filterMap] at he
    obtain ⟨x, hx, y, hy, hif⟩ := he
    split_ifs at hif with hcond
    simp only [Option.some.injEq] at hif
    subst hif
    exact ⟨(Finset.mem_sort (· ≤ ·)).mp hx, (Finset.mem_sort (· ≤ ·)).mp hy, hcond.2.1, hcond.2.2⟩
  obtain ⟨hMT, hTsub, hTind, hUsub, hcard, hTdeg, hcov⟩ :=
    hfold (tightEdgesList G side q) (M, M) hes_valid Subset.rfl hM_side hM_ind hMU rfl
      (fun z hz => by simp at hz) (fun x hx => ⟨(hM_prop x hx).1, (hM_degs x hx).1, (hM_degs x hx).2⟩)
  set T := (buildReservation G V side k s M).1
  set Uch := (buildReservation G V side k s M).2
  change T ⊆ side at hTsub
  change M ⊆ T at hMT
  change ∀ e ∈ tightEdgesList G side q,
    e.1 ∈ closedNbrsIn G side T ∨ e.2 ∈ closedNbrsIn G side T at hcov
  have hTcard_le : T.card ≤ 2 * r - s := by
    have h1 : T.card = Uch.card := hcard
    have h2 : Uch.card ≤ U_batch.card := Finset.card_le_card hUsub
    omega
  refine ⟨hTsub, hTind, hTcard_le, hTdeg, ?_, ?_⟩
  · -- `HasStrictOreOn G (side \ T) q`
    intro x hx y hy hxy
    have hx_s : x ∈ side := (Finset.mem_sdiff.mp hx).1
    have hx_notT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    have hy_s : y ∈ side := (Finset.mem_sdiff.mp hy).1
    have hy_notT : y ∉ T := (Finset.mem_sdiff.mp hy).2
    have hsum_orig : degIn G side x + degIn G side y ≤ 2 * q := by
      have h1 := edge_score_sum G (s := s) (by omega) hOre hside hx_s hy_s hxy
      have h2 := hh1 x hx_s
      have h3 := hh1 y hy_s
      omega
    have hdx_le := degIn_mono G (Finset.sdiff_subset : side \ T ⊆ side) x
    have hdy_le := degIn_mono G (Finset.sdiff_subset : side \ T ⊆ side) y
    by_cases htight : degIn G side x + degIn G side y = 2 * q
    · -- `(min, max)` is in `tightEdgesList`, so at least one of `x, y` has a neighbor in `T`!
      have hxy_ne : x ≠ y := fun h => G.loopless.irrefl x (h ▸ hxy)
      have hcov_xy : x ∈ closedNbrsIn G side T ∨ y ∈ closedNbrsIn G side T := by
        rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
        · have hmem : (x, y) ∈ tightEdgesList G side q := by
            unfold tightEdgesList
            rw [List.mem_flatMap]
            refine ⟨x, (Finset.mem_sort (· ≤ ·)).mpr hx_s, ?_⟩
            rw [List.mem_filterMap]
            exact ⟨y, (Finset.mem_sort (· ≤ ·)).mpr hy_s, by simp [hlt, hxy, htight]⟩
          exact hcov (x, y) hmem
        · have hmem : (y, x) ∈ tightEdgesList G side q := by
            unfold tightEdgesList
            rw [List.mem_flatMap]
            refine ⟨y, (Finset.mem_sort (· ≤ ·)).mpr hy_s, ?_⟩
            rw [List.mem_filterMap]
            exact ⟨x, (Finset.mem_sort (· ≤ ·)).mpr hx_s, by simp [hgt, (hxy).symm, add_comm, htight]⟩
          exact (hcov (y, x) hmem).symm
      rcases hcov_xy with hx_cl | hy_cl
      · simp only [closedNbrsIn, mem_filter] at hx_cl
        rcases hx_cl.2 with hxT | ⟨t, htT, htx⟩
        · exact absurd hxT hx_notT
        · have hdegT : 1 ≤ degIn G T x := Finset.card_pos.mpr ⟨t, (mem_nbrsIn G).mpr ⟨htT, (htx).symm⟩⟩
          have hsdiff_x := degIn_sdiff G hTsub x
          omega
      · simp only [closedNbrsIn, mem_filter] at hy_cl
        rcases hy_cl.2 with hyT | ⟨t, htT, hty⟩
        · exact absurd hyT hy_notT
        · have hdegT : 1 ≤ degIn G T y := Finset.card_pos.mpr ⟨t, (mem_nbrsIn G).mpr ⟨htT, (hty).symm⟩⟩
          have hsdiff_y := degIn_sdiff G hTsub y
          omega
    · omega
  · -- Every low vertex in `side \ T` has internal degree `≤ q - 1`
    intro x hx hlow
    have hx_s : x ∈ side := (Finset.mem_sdiff.mp hx).1
    have hx_notT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    have hdx_le := degIn_mono G (Finset.sdiff_subset : side \ T ⊆ side) x
    have hlow_sc := low_score_ge G (side := side) (s := s) hlow
    have hsc_x := hh1 x hx_s
    by_cases hge : q ≤ degIn G side x
    · have hdx_eq : degIn G side x = q := by omega
      have hsc_eq : sideScore G V side k s x = 1 := by omega
      have hx_clM : x ∈ closedNbrsIn G side M := hM_max x hx_s hlow hsc_eq
      have hx_clT : x ∈ closedNbrsIn G side T := closedNbrsIn_mono_right G hMT hx_clM
      simp only [closedNbrsIn, mem_filter] at hx_clT
      rcases hx_clT.2 with hxT | ⟨t, htT, htx⟩
      · exact absurd hxT hx_notT
      · have hdegT : 1 ≤ degIn G T x := Finset.card_pos.mpr ⟨t, (mem_nbrsIn G).mpr ⟨htT, (htx).symm⟩⟩
        have hsdiff_x := degIn_sdiff G hTsub x
        omega
    · omega

/-! ### 4. Short-Side Rules and Proposition 2.7 (`prop:shortstop`) -/

/-- Rule 1 gain on a short side `A` (`1 < |A| < s`): removing `x ∈ A` gives `ΔΦ = s (h(x) - 2)`. -/
lemma short_rule1_gain {V A : Finset (Fin N)} {k s : ℕ} (hk : 2 ≤ k)
    (hVcard : V.card = k * s) (hAV : A ⊆ V) (hA1 : 1 < A.card) (hAs : A.card < s)
    {x : Fin N} (hx : x ∈ A) :
    cutPhi G V (A.erase x) s - cutPhi G V A s =
      (s : ℤ) * (sideScore G V A k s x - 2) := by
  have hA'_sub : A.erase x ⊆ V := Subset.trans (Finset.erase_subset x A) hAV
  have hA'_card : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hx
  rw [cutPhi_short_eq G hk hVcard hA'_sub (by omega),
      cutPhi_short_eq G hk hVcard hAV (by omega)]
  have hsub : ({x} : Finset (Fin N)) ⊆ A := Finset.singleton_subset_iff.mpr hx
  have hind : IsIndep G {x} := by
    intro a ha b hb; rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact G.loopless.irrefl _
  have hdisj : Disjoint A (V \ A) := Finset.disjoint_sdiff
  have hunion : A ∪ (V \ A) = V := Finset.union_sdiff_of_subset hAV
  have hcross := crossEdges_move_indep G hdisj hsub hind
  rw [Finset.sdiff_singleton_eq_erase, hunion, Finset.sum_singleton] at hcross
  have hV_erase : V \ A.erase x = (V \ A) ∪ {x} := by
    ext y
    simp only [mem_sdiff, mem_erase, mem_union, mem_singleton]
    constructor
    · rintro ⟨hyV, hnot⟩
      by_cases hyx : y = x
      · exact Or.inr hyx
      · exact Or.inl ⟨hyV, fun hyA => hnot ⟨hyx, hyA⟩⟩
    · rintro (⟨hyV, hyA⟩ | rfl)
      · exact ⟨hyV, fun h => hyA h.2⟩
      · exact ⟨hAV hx, fun h => h.1 rfl⟩
  rw [hV_erase]
  have hq0 : A.card / s = 0 := Nat.div_eq_of_lt hAs
  unfold sideScore
  rw [hq0, hA'_card]
  have hA_int : ((A.card - 1 : ℕ) : ℤ) = (A.card : ℤ) - 1 := by omega
  rw [hA_int, Nat.cast_zero]
  nlinarith

/-- Rule 2 gain on a short side `A` (`1 ≤ |A| < s`, `B = V \ A`): moving `y ∈ B` into `A`
gives `ΔΦ = s · h_B(y)`. -/
lemma short_rule2_gain {V A : Finset (Fin N)} {k s : ℕ} (hk : 2 ≤ k)
    (hVcard : V.card = k * s) (hAV : A ⊆ V) (hA1 : 1 ≤ A.card) (hAs : A.card < s)
    {y : Fin N} (hy : y ∈ V \ A) :
    cutPhi G V (insert y A) s - cutPhi G V A s =
      (s : ℤ) * sideScore G V (V \ A) k s y := by
  have hyV : y ∈ V := (Finset.mem_sdiff.mp hy).1
  have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
  have hA'_sub : insert y A ⊆ V := Finset.insert_subset hyV hAV
  have hA'_card : (insert y A).card = A.card + 1 := Finset.card_insert_of_notMem hyA
  rw [cutPhi_short_eq G hk hVcard hA'_sub (by omega),
      cutPhi_short_eq G hk hVcard hAV (by omega)]
  have hsub : ({y} : Finset (Fin N)) ⊆ V \ A := Finset.singleton_subset_iff.mpr hy
  have hind : IsIndep G {y} := by
    intro a ha b hb; rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact G.loopless.irrefl _
  have hdisj : Disjoint (V \ A) A := Finset.sdiff_disjoint
  have hunion : (V \ A) ∪ A = V := Finset.sdiff_union_of_subset hAV
  have hcross := crossEdges_move_indep G hdisj hsub hind
  rw [hunion, Finset.sum_singleton] at hcross
  have hVA_ins : V \ insert y A = (V \ A) \ {y} := by
    ext z; simp only [mem_sdiff, mem_insert, mem_singleton]; tauto
  have hA_ins : A ∪ {y} = insert y A := by
    ext z; simp only [mem_union, mem_singleton, mem_insert]; tauto
  rw [hVA_ins, hA'_card, crossEdges_comm G (insert y A) _, ← hA_ins, crossEdges_comm G A (V \ A)]
  have hBcard : (V \ A).card = k * s - A.card := by
    rw [Finset.card_sdiff_of_subset hAV, hVcard]
  have hqB : (V \ A).card / s = k - 1 := by
    rw [hBcard]
    exact div_sub_of_lt hk hA1 hAs
  unfold sideScore
  rw [hqB]
  have hqB_int : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hqB_int]
  push_cast
  nlinarith

/-- When Rules 1 & 2 fail on short side `A` and `Φ(A) ≥ s - s²`, `A` is independent and
every `x ∈ A` has `d_V(x) ≥ k - 1`, and every `y ∈ V \ A` has `d_V(y) - 2 d_A(y) ≤ k - 2`
(first half of Proposition 2.7). -/
lemma short_rules12_fail_props {V A : Finset (Fin N)} {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hAV : A ⊆ V) (hA1 : 1 ≤ A.card) (hAs : A.card < s)
    (hPhi_ge : (s : ℤ) - (s : ℤ) ^ 2 ≤ cutPhi G V A s)
    (hno1 : 1 < A.card → ∀ x ∈ A, sideScore G V A k s x < 2)
    (hno2 : ∀ y ∈ V \ A, sideScore G V (V \ A) k s y ≤ 0) :
    IsIndep G A ∧
    (∀ x ∈ A, k - 1 ≤ degIn G V x) ∧
    (∀ y ∈ V \ A, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2) := by
  have hq0 : A.card / s = 0 := Nat.div_eq_of_lt hAs
  have hh1 : ∀ x ∈ A, sideScore G V A k s x ≤ 1 := by
    by_cases hgt : 1 < A.card
    · intro x hx; have := hno1 hgt x hx; omega
    · have hAeq1 : A.card = 1 := by omega
      obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hAeq1
      subst hx0
      intro x hx
      rw [Finset.mem_singleton] at hx; subst hx
      have hseed := cutPhi_seed_eq G hk hVcard hAV (by omega)
      have hind1 : IsIndep G {x} := by
        intro a ha b hb; rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact G.loopless.irrefl _
      rw [twiceEdges_eq_zero_of_isIndep G hind1, Finset.sum_singleton] at hseed
      have hd_ge : k - 1 ≤ degIn G V x := by
        have hs_pos : (0 : ℤ) < (s : ℤ) := by omega
        have h1 : (1 : ℤ) ≤ (degIn G V x : ℤ) - (k : ℤ) + 2 := by nlinarith
        omega
      unfold sideScore
      rw [hq0, degIn_eq_zero_of_isIndep G hind1 (Finset.mem_singleton_self x)]
      omega
  have hindA : IsIndep G A := by
    intro x hx y hy hxy
    have hsum := edge_score_sum G (s := s) (by omega) hOre hAV hx hy hxy
    have hx1 : 1 ≤ degIn G A x := Finset.card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hy, hxy⟩⟩
    have hy1 : 1 ≤ degIn G A y := Finset.card_pos.mpr ⟨x, (mem_nbrsIn G).mpr ⟨hx, (hxy).symm⟩⟩
    have h1 := hh1 x hx
    have h2 := hh1 y hy
    rw [hq0] at hsum
    omega
  have hd_A : ∀ x ∈ A, k - 1 ≤ degIn G V x := by
    intro x hx
    have h1 := hh1 x hx
    unfold sideScore at h1
    rw [hq0, degIn_eq_zero_of_isIndep G hindA hx] at h1
    omega
  have hd_B : ∀ y ∈ V \ A, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2 := by
    intro y hy
    have h2 := hno2 y hy
    have hBcard : (V \ A).card = k * s - A.card := by
      rw [Finset.card_sdiff_of_subset hAV, hVcard]
    have hqB : (V \ A).card / s = k - 1 := by
      rw [hBcard]
      exact div_sub_of_lt hk hA1 hAs
    have hsdiff_y := degIn_sdiff G hAV y
    unfold sideScore at h2
    rw [hqB] at h2
    have hqB_int : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hqB_int] at h2
    omega
  exact ⟨hindA, hd_A, hd_B⟩

/-- Rule 3 gain (Proposition 2.7): exchanging `x ∈ A` of degree `k` for two nonadjacent
`y, z ∈ V \ A` of degree `k - 1` whose only neighbor in `A` is `x` preserves independence,
increases `|A|` by 1, and has exact gain `ΔΦ = 0`. -/
lemma short_rule3_gain {V A : Finset (Fin N)} {k s : ℕ} (hk : 2 ≤ k)
    (hVcard : V.card = k * s) (hAV : A ⊆ V) (hAs : A.card < s) (hindA : IsIndep G A)
    {x y z : Fin N} (hx : x ∈ A) (hdx : degIn G V x = k)
    (hy : y ∈ V \ A) (hz : z ∈ V \ A) (hyz_ne : y ≠ z) (hyz_nadj : ¬ G.Adj y z)
    (hdy : degIn G V y = k - 1) (hdz : degIn G V z = k - 1)
    (hny : nbrsIn G A y = {x}) (hnz : nbrsIn G A z = {x}) :
    let A' := insert y (insert z (A.erase x))
    A' ⊆ V ∧ A'.card = A.card + 1 ∧ IsIndep G A' ∧
    cutPhi G V A' s = cutPhi G V A s := by
  intro A'
  have hyV : y ∈ V := (Finset.mem_sdiff.mp hy).1
  have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
  have hzV : z ∈ V := (Finset.mem_sdiff.mp hz).1
  have hzA : z ∉ A := (Finset.mem_sdiff.mp hz).2
  have hA'_sub : A' ⊆ V :=
    Finset.insert_subset hyV (Finset.insert_subset hzV (Subset.trans (Finset.erase_subset x A) hAV))
  have hz_not : z ∉ A.erase x := fun h => hzA (Finset.mem_of_mem_erase h)
  have hy_not : y ∉ insert z (A.erase x) := by
    simp only [mem_insert, not_or]
    exact ⟨hyz_ne, fun h => hyA (Finset.mem_of_mem_erase h)⟩
  have hA'_card : A'.card = A.card + 1 := by
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hx⟩
    rw [Finset.card_insert_of_notMem hy_not, Finset.card_insert_of_notMem hz_not,
        Finset.card_erase_of_mem hx]
    omega
  have hindA' : IsIndep G A' := by
    intro a ha b hb hab
    have hno_y : ∀ w ∈ A.erase x, ¬ G.Adj y w := by
      intro w hw hadj
      have hw_mem : w ∈ nbrsIn G A y := (mem_nbrsIn G).mpr ⟨Finset.mem_of_mem_erase hw, hadj⟩
      rw [hny, Finset.mem_singleton] at hw_mem
      exact (Finset.mem_erase.mp hw).1 hw_mem
    have hno_z : ∀ w ∈ A.erase x, ¬ G.Adj z w := by
      intro w hw hadj
      have hw_mem : w ∈ nbrsIn G A z := (mem_nbrsIn G).mpr ⟨Finset.mem_of_mem_erase hw, hadj⟩
      rw [hnz, Finset.mem_singleton] at hw_mem
      exact (Finset.mem_erase.mp hw).1 hw_mem
    rcases Finset.mem_insert.mp ha with rfl | ha1
    · rcases Finset.mem_insert.mp hb with rfl | hb1
      · exact G.loopless.irrefl _ hab
      · rcases Finset.mem_insert.mp hb1 with rfl | hb2
        · exact hyz_nadj hab
        · exact hno_y b hb2 hab
    · rcases Finset.mem_insert.mp ha1 with rfl | ha2
      · rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact hyz_nadj ((hab).symm)
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact G.loopless.irrefl _ hab
          · exact hno_z b hb2 hab
      · rcases Finset.mem_insert.mp hb with rfl | hb1
        · exact hno_y a ha2 ((hab).symm)
        · rcases Finset.mem_insert.mp hb1 with rfl | hb2
          · exact hno_z a ha2 ((hab).symm)
          · exact hindA a (Finset.mem_of_mem_erase ha2) b (Finset.mem_of_mem_erase hb2) hab
  refine ⟨hA'_sub, hA'_card, hindA', ?_⟩
  rw [cutPhi_seed_eq G hk hVcard hA'_sub (by omega),
      cutPhi_seed_eq G hk hVcard hAV (by omega),
      twiceEdges_eq_zero_of_isIndep G hindA', twiceEdges_eq_zero_of_isIndep G hindA]
  have hsum_A' : ∑ w ∈ A', ((degIn G V w : ℤ) - (k : ℤ) + 2) =
      ∑ w ∈ A, ((degIn G V w : ℤ) - (k : ℤ) + 2) := by
    rw [Finset.sum_insert hy_not, Finset.sum_insert hz_not]
    have herase := Finset.sum_erase_add A (fun w => ((degIn G V w : ℤ) - (k : ℤ) + 2)) hx
    rw [hdx] at herase
    rw [hdy, hdz]
    omega
  rw [hsum_A']

/-! ### 5. Deterministic Cut Search & Lemma 2.8 (`lem:rounds`) -/

/-- Outcome of one deterministic cut search round (`Section 2.3–2.5`). -/
inductive CutStepResult (N : ℕ) where
  | fullSingle (V₁' : Finset (Fin N)) (gain : ℕ) (enteredShort : Bool)
  | fullBatch (V₁' : Finset (Fin N)) (u : ℕ)
  | shortRule1 (V₁' : Finset (Fin N)) (gain : ℕ) (removedDegKm1 : Bool) (pending : List (Fin N))
  | shortRule2 (V₁' : Finset (Fin N)) (gain : ℕ) (pending : List (Fin N))
  | shortRule3 (V₁' : Finset (Fin N)) (pairChecks : ℕ) (pending : List (Fin N))
  | stopFull (T : Finset (Fin N)) (excSide : Bool)
  | stopShort (shortIsV1 : Bool) (pairChecks : ℕ)

/-- Scan candidate partners `zs` for nonadjacency with `y` (Rule 3 helper). -/
def rule3GoPairs (x y : Fin N) : List (Fin N) → ℕ → Option (Fin N × Fin N × Fin N) × ℕ
  | [], ch => (none, ch)
  | z :: zs', ch =>
    if ¬ G.Adj y z then (some (x, y, z), ch + 1)
    else rule3GoPairs x y zs' (ch + 1)

/-- Scan all unordered pairs within candidate list `cs` for a nonadjacent pair (Rule 3 helper). -/
def rule3GoCands (x : Fin N) : List (Fin N) → ℕ → Option (Fin N × Fin N × Fin N) × ℕ
  | [], checks => (none, checks)
  | y :: ys, checks =>
    match rule3GoPairs G x y ys checks with
    | (some res, ch') => (some res, ch')
    | (none, ch') => rule3GoCands x ys ch'

/-- Scan candidate centers `xs` in `A` for a Rule 3 exchange (Rule 3 helper). -/
def rule3GoCenters (V A : Finset (Fin N)) (k : ℕ) :
    List (Fin N) → ℕ → Option (Fin N × Fin N × Fin N) × ℕ
  | [], checks => (none, checks)
  | x :: xs', checks =>
    let cs := ((V \ A).filter (fun y => degIn G V y = k - 1 ∧ nbrsIn G A y = {x})).sort (· ≤ ·)
    match rule3GoCands G x cs checks with
    | (some res, ch') => (some res, ch')
    | (none, ch') => rule3GoCenters V A k xs' ch'

/-- Search for a Rule 3 exchange on short side `A`, returning `some (x, y, z, checks)` or
`none` along with exact pair-check count `≤ |A| * k²`. -/
def findShortRule3 (V A : Finset (Fin N)) (k : ℕ) :
    Option (Fin N × Fin N × Fin N) × ℕ :=
  let centers := (A.filter (fun x => degIn G V x = k)).sort (· ≤ ·)
  rule3GoCenters G V A k centers 0

lemma rule3GoPairs_spec (x y : Fin N) (zs : List (Fin N)) (ch : ℕ) :
    let res := rule3GoPairs G x y zs ch
    res.2 ≤ ch + zs.length ∧
    (∀ a b c, res.1 = some (a, b, c) → a = x ∧ b = y ∧ c ∈ zs ∧ ¬ G.Adj y c) ∧
    (res.1 = none → ∀ z ∈ zs, G.Adj y z) := by
  induction zs generalizing ch with
  | nil => simp [rule3GoPairs]
  | cons z zs' ih =>
    dsimp only [rule3GoPairs]
    by_cases hadj : G.Adj y z
    · simp only [hadj, not_true_eq_false, ↓reduceIte]
      obtain ⟨hlen, hsome, hnone⟩ := ih (ch + 1)
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro a b c heq
        obtain ⟨rfl, rfl, hc, hn⟩ := hsome a b c heq
        exact ⟨rfl, rfl, by simp [hc], hn⟩
      · intro hne w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hadj
        · exact hnone hne w hw'
    · simp only [hadj, not_false_eq_true, ↓reduceIte]
      refine ⟨by simp, ?_, by simp⟩
      intro a b c heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨rfl, rfl, by simp, hadj⟩

lemma rule3GoCands_spec (x : Fin N) (cs : List (Fin N)) (ch : ℕ) :
    let res := rule3GoCands G x cs ch
    res.2 ≤ ch + cs.length * cs.length ∧
    (cs.Nodup → ∀ a b c, res.1 = some (a, b, c) →
      a = x ∧ b ∈ cs ∧ c ∈ cs ∧ b ≠ c ∧ ¬ G.Adj b c) ∧
    (res.1 = none → cs.Nodup → ∀ y ∈ cs, ∀ z ∈ cs, y ≠ z → G.Adj y z) := by
  induction cs generalizing ch with
  | nil => simp [rule3GoCands]
  | cons y ys ih =>
    dsimp only [rule3GoCands]
    have hp := rule3GoPairs_spec G x y ys ch
    cases hpair : rule3GoPairs G x y ys ch with
    | mk opt ch' =>
      rw [hpair] at hp
      cases opt with
      | some ans =>
        obtain ⟨hlen, hsome, _⟩ := hp
        obtain ⟨a0, b0, c0⟩ := ans
        obtain ⟨rfl, rfl, hc0, hn0⟩ := hsome a0 b0 c0 rfl
        refine ⟨by simp; nlinarith, ?_, by simp⟩
        intro hnd a b c heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        rw [List.nodup_cons] at hnd
        refine ⟨rfl, by simp, by simp [hc0], ?_, hn0⟩
        intro hEq; subst hEq
        exact hnd.1 hc0
      | none =>
        obtain ⟨hlen, _, hnone⟩ := hp
        obtain ⟨hlen2, hsome2, hnone2⟩ := ih ch'
        refine ⟨by simp; nlinarith, ?_, ?_⟩
        · intro hnd a b c heq
          rw [List.nodup_cons] at hnd
          obtain ⟨rfl, hb, hc, hne, hn⟩ := hsome2 hnd.2 a b c heq
          exact ⟨rfl, by simp [hb], by simp [hc], hne, hn⟩
        · intro hne hnd u hu v hv huv
          rw [List.nodup_cons] at hnd
          rcases List.mem_cons.mp hu with rfl | hu' <;>
            rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd rfl huv
          · exact hnone rfl v hv'
          · exact (hnone rfl u hu').symm
          · exact hnone2 hne hnd.2 u hu' v hv' huv

/-- Specification of `findShortRule3` (Proposition 2.7 & `eq:privatecost`):
returns at most `|A| * k² ≤ s * k²` pair checks, a valid Rule 3 exchange if `some`,
and guarantees the clique property on all `x ∈ A` of degree `k` if `none`. -/
lemma findShortRule3_spec {V A : Finset (Fin N)} {k : ℕ} :
    let res := findShortRule3 G V A k
    res.2 ≤ A.card * (k * k) ∧
    (∀ x y z, res.1 = some (x, y, z) →
      x ∈ A ∧ degIn G V x = k ∧
      y ∈ V \ A ∧ z ∈ V \ A ∧ y ≠ z ∧ ¬ G.Adj y z ∧
      degIn G V y = k - 1 ∧ degIn G V z = k - 1 ∧
      nbrsIn G A y = {x} ∧ nbrsIn G A z = {x}) ∧
    (res.1 = none → ∀ x ∈ A, degIn G V x = k →
      ∀ y ∈ V \ A, ∀ z ∈ V \ A, y ≠ z →
      degIn G V y = k - 1 → degIn G V z = k - 1 →
      nbrsIn G A y = {x} → nbrsIn G A z = {x} → G.Adj y z) := by
  unfold findShortRule3
  set B := V \ A
  set centers := (A.filter (fun x => degIn G V x = k)).sort (· ≤ ·)
  let cands (x : Fin N) : List (Fin N) :=
    (B.filter (fun y => degIn G V y = k - 1 ∧ nbrsIn G A y = {x})).sort (· ≤ ·)
  have hcands_len : ∀ x ∈ A, degIn G V x = k → (cands x).length ≤ k := by
    intro x _ hdx
    dsimp only [cands]
    rw [Finset.length_sort]
    have hsub : B.filter (fun y => degIn G V y = k - 1 ∧ nbrsIn G A y = {x}) ⊆ nbrsIn G V x := by
      intro y hy
      simp only [B, mem_filter, mem_sdiff] at hy
      rw [mem_nbrsIn]
      have hx_in : x ∈ nbrsIn G A y := by rw [hy.2.2]; exact Finset.mem_singleton_self x
      rw [mem_nbrsIn] at hx_in
      exact ⟨hy.1.1, hx_in.2.symm⟩
    exact le_trans (Finset.card_le_card hsub) (by rw [← hdx]; rfl)
  have hgo : ∀ (xs : List (Fin N)) (ch : ℕ),
      (∀ x ∈ xs, x ∈ A ∧ degIn G V x = k) →
      let res := rule3GoCenters G V A k xs ch
      res.2 ≤ ch + xs.length * (k * k) ∧
      (∀ x y z, res.1 = some (x, y, z) →
        x ∈ A ∧ degIn G V x = k ∧
        y ∈ B ∧ z ∈ B ∧ y ≠ z ∧ ¬ G.Adj y z ∧
        degIn G V y = k - 1 ∧ degIn G V z = k - 1 ∧
        nbrsIn G A y = {x} ∧ nbrsIn G A z = {x}) ∧
      (res.1 = none → ∀ x ∈ xs,
        ∀ y ∈ B, ∀ z ∈ B, y ≠ z →
        degIn G V y = k - 1 → degIn G V z = k - 1 →
        nbrsIn G A y = {x} → nbrsIn G A z = {x} → G.Adj y z) := by
    intro xs
    induction xs with
    | nil =>
      intro ch _
      simp [rule3GoCenters]
    | cons x xs' ih =>
      intro ch hxs
      dsimp only [rule3GoCenters]
      have ⟨hxA, hdx⟩ := hxs x (by simp)
      have hc := rule3GoCands_spec G x (cands x) ch
      have hc_nd : (cands x).Nodup := (B.filter _).sort_nodup (· ≤ ·)
      have hc_len : (cands x).length ≤ k := hcands_len x hxA hdx
      have hc_sq : (cands x).length * (cands x).length ≤ k * k := Nat.mul_le_mul hc_len hc_len
      cases hgc : rule3GoCands G x (cands x) ch with
      | mk opt ch' =>
        rw [hgc] at hc
        cases opt with
        | some ans =>
          obtain ⟨hch', hsome, _⟩ := hc
          obtain ⟨a0, b0, c0⟩ := ans
          obtain ⟨rfl, hb, hc_m, hne, hnadj⟩ := hsome hc_nd a0 b0 c0 rfl
          have hbF := (Finset.mem_sort (· ≤ ·)).mp hb
          have hcF := (Finset.mem_sort (· ≤ ·)).mp hc_m
          rw [Finset.mem_filter] at hbF hcF
          refine ⟨by simp; nlinarith, ?_, by simp⟩
          intro a b c heq
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          exact ⟨hxA, hdx, hbF.1, hcF.1, hne, hnadj, hbF.2.1, hcF.2.1, hbF.2.2, hcF.2.2⟩
        | none =>
          obtain ⟨hch', _, hnone⟩ := hc
          obtain ⟨hch2, hsome2, hnone2⟩ := ih ch' (fun z hz => hxs z (by simp [hz]))
          refine ⟨by simp; nlinarith, hsome2, ?_⟩
          intro hne u hu y hy z hz hyz hdy hdz hny hnz
          rcases List.mem_cons.mp hu with rfl | hu'
          · have hyC : y ∈ cands u :=
              (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hy, hdy, hny⟩)
            have hzC : z ∈ cands u :=
              (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hz, hdz, hnz⟩)
            exact hnone rfl hc_nd y hyC z hzC hyz
          · exact hnone2 hne u hu' y hy z hz hyz hdy hdz hny hnz
  have hcenters_valid : ∀ x ∈ centers, x ∈ A ∧ degIn G V x = k := by
    intro x hx
    exact Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)
  obtain ⟨hch, hsome, hnone⟩ := hgo centers 0 hcenters_valid
  have hclen : centers.length ≤ A.card := by
    rw [Finset.length_sort]
    exact Finset.card_filter_le A _
  refine ⟨le_trans hch (by nlinarith), hsome, ?_⟩
  intro hne x hxA hdx y hy z hz hyz hdy hdz hny hnz
  have hxC : x ∈ centers :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hxA, hdx⟩)
  exact hnone hne x hxC y hy z hz hyz hdy hdz hny hnz

lemma buildReservation_spec {V side : Finset (Fin N)} {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hside : side ⊆ V) (_hfull : s ≤ side.card) (_hfull_opp : s ≤ (V \ side).card)
    (hr_big : s < 2 * (side.card % s))
    (hh1 : ∀ x ∈ side, sideScore G V side k s x ≤ 1)
    {M U_batch : Finset (Fin N)}
    (hMU_eq : greedyBatchMark G V side k s (2 * (side.card % s) - s + 1) = (M, U_batch))
    (hfail : U_batch.card < 2 * (side.card % s) - s + 1) :
    let (T, _Uch) := buildReservation G V side k s M
    let q := side.card / s
    let b := (V \ side).card / s
    T ⊆ side ∧ IsIndep G T ∧ T.card ≤ 2 * (side.card % s) - s ∧
    (∀ x ∈ T, degIn G V x < k ∧ degIn G side x ≤ q ∧ degIn G (V \ side) x ≤ b) ∧
    HasStrictOreOn G (side \ T) q ∧
    (∀ x ∈ side \ T, degIn G V x < k → degIn G (side \ T) x + 1 ≤ q) := by
  have h := greedyBatchMark_spec G (s := s) (u := 2 * (side.card % s) - s + 1) hOre hside
  rw [hMU_eq] at h
  exact buildReservation_of_batch G hk hs hVcard hOre hside _hfull _hfull_opp hr_big hh1
    (M := M) (U_batch := U_batch) h hfail

end StrictCut

end KKMS
