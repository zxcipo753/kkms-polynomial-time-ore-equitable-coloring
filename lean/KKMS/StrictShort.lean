module

public import KKMS.Basic
public import KKMS.StrictPeel
public import KKMS.StrictCut

@[expose] public section

/-!
# Short-Side Class Construction (`Section 4`)

Formalizes the complete short-stop construction leaving the `(k - 1)`-bound on `G[V \ S]`:
1. **Lemma 4.1 (`lem:criterion`)**: coverage criterion for an independent `s`-set `S` to
   yield `HasStrictOreOn G (V \ S) (k - 1)`.
2. **Bipartite Incidence Components & Lemma 4.2 (`lem:tree`)**: deterministic computation of
   center incidence components `D ⊆ C`, proving `|N(D)| ≤ (k - 1)|D| + 1`, with equality
   implying a center `x ∈ D` having at least `k - 1` private neighbors.
3. **Phase 1 (`lem:count`, `lem:private`, `prop:opening`)**: selection loop with fixed set `F`,
   retained centers `R`, low-degree `B`-vertices `W`, pool `P`, and recorded groups `(Q, y_bak, x_c)`.
4. **Phase 2 (`lem:spare`, `lem:pool`, `prop:short`)**: pool repair and group backup
   restoration, producing an independent `s`-set `S` satisfying `HasStrictOreOn G (V \ S) (k - 1)`
   in at most `3 * s` selection steps.
-/

namespace KKMS

open SimpleGraph Finset

section StrictShort

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-! ### 1. Lemma 4.1 (`lem:criterion`, Coverage Criterion) -/

/-- Structural degree consequences of Proposition 2.7 (`eq:shortstop`) on `B = V \ A`. -/
lemma shortstop_B_degrees {V A : Finset (Fin N)} {k : ℕ}
    (hOre : HasStrictOreOn G V k) (hAV : A ⊆ V)
    (hdA : ∀ x ∈ A, k - 1 ≤ degIn G V x)
    (hdB : ∀ y ∈ V \ A, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2) :
    (∀ y ∈ V \ A, k - 1 ≤ degIn G V y → (nbrsIn G A y).Nonempty ∧ degIn G V y ≤ k) ∧
    (∀ y ∈ V \ A, degIn G V y = k → ∀ x ∈ nbrsIn G A y, degIn G V x = k - 1) ∧
    (∀ y ∈ V \ A, degIn G V y = k - 1 → ∀ x ∈ nbrsIn G A y, degIn G V x ≤ k) := by
  have h1 : ∀ y ∈ V \ A, k - 1 ≤ degIn G V y → (nbrsIn G A y).Nonempty ∧ degIn G V y ≤ k := by
    intro y hy hdy
    have hdb := hdB y hy
    have hpos : 1 ≤ degIn G A y := by omega
    have hne : (nbrsIn G A y).Nonempty := Finset.card_pos.mp hpos
    obtain ⟨x, hx⟩ := hne
    rw [mem_nbrsIn] at hx
    have hsum := hOre x (hAV hx.1) y (Finset.sdiff_subset hy) hx.2.symm
    have hdx := hdA x hx.1
    exact ⟨⟨x, (mem_nbrsIn G).mpr hx⟩, by omega⟩
  refine ⟨h1, ?_, ?_⟩
  · intro y hy hdy x hx
    rw [mem_nbrsIn] at hx
    have hsum := hOre x (hAV hx.1) y (Finset.sdiff_subset hy) hx.2.symm
    have hdx := hdA x hx.1
    omega
  · intro y hy hdy x hx
    rw [mem_nbrsIn] at hx
    have hsum := hOre x (hAV hx.1) y (Finset.sdiff_subset hy) hx.2.symm
    omega

/-- **Lemma 4.1 (`lem:criterion`)**: An independent `s`-set `S ⊆ V` satisfying (a) and (b)
leaves `HasStrictOreOn G (V \ S) (k - 1)`. -/
lemma coverage_criterion {V A S : Finset (Fin N)} {k : ℕ} (hk : 2 ≤ k)
    (hOre : HasStrictOreOn G V k) (hAV : A ⊆ V) (hSV : S ⊆ V)
    (hdA : ∀ x ∈ A, k - 1 ≤ degIn G V x)
    (hdB : ∀ y ∈ V \ A, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2)
    (hL_sub : ∀ x ∈ A, degIn G V x = k - 1 → x ∈ S)
    (hB_cov : ∀ y ∈ V \ A, degIn G V y = k - 1 → y ∈ closedNbrsIn G V S)
    (hC_cov : ∀ x ∈ A, degIn G V x = k → x ∉ S → 1 ≤ degIn G S x)
    (hH_cov : ∀ x ∈ A, k < degIn G V x → x ∉ S → 2 ≤ degIn G S x) :
    HasStrictOreOn G (V \ S) (k - 1) := by
  obtain ⟨hB1, hBk, _⟩ := shortstop_B_degrees G hOre hAV hdA hdB
  intro u hu v hv huv
  have huV : u ∈ V := (Finset.mem_sdiff.mp hu).1
  have huNotS : u ∉ S := (Finset.mem_sdiff.mp hu).2
  have hvV : v ∈ V := (Finset.mem_sdiff.mp hv).1
  have hvNotS : v ∉ S := (Finset.mem_sdiff.mp hv).2
  have hsum_orig := hOre u huV v hvV huv
  have hdu_diff := degIn_sdiff G hSV u
  have hdv_diff := degIn_sdiff G hSV v
  -- If either endpoint is in `H`, its degree drops by `≥ 2`, so the sum drops by `≥ 2`!
  by_cases huH : u ∈ A ∧ k < degIn G V u
  · have := hH_cov u huH.1 huH.2 huNotS; omega
  · by_cases hvH : v ∈ A ∧ k < degIn G V v
    · have := hH_cov v hvH.1 hvH.2 hvNotS; omega
    · -- Neither endpoint is in `H`: every low vertex has residual degree `≤ k - 2`,
      -- and every high vertex has residual degree `≤ k - 1`!
      have hres_bound : ∀ w ∈ V \ S, ¬ (w ∈ A ∧ k < degIn G V w) →
          (degIn G V w < k → degIn G (V \ S) w ≤ k - 2) ∧
          (k ≤ degIn G V w → degIn G (V \ S) w ≤ k - 1) := by
        intro w hw hnotH
        have hwV : w ∈ V := (Finset.mem_sdiff.mp hw).1
        have hwNotS : w ∉ S := (Finset.mem_sdiff.mp hw).2
        have hdw_diff := degIn_sdiff G hSV w
        constructor
        · intro hlow
          by_cases hkm1 : degIn G V w = k - 1
          · by_cases hwA : w ∈ A
            · exact absurd (hL_sub w hwA hkm1) hwNotS
            · have hwB : w ∈ V \ A := Finset.mem_sdiff.mpr ⟨hwV, hwA⟩
              have hcl := hB_cov w hwB hkm1
              simp only [closedNbrsIn, mem_filter] at hcl
              rcases hcl.2 with hwS | ⟨z, hzS, hzw⟩
              · exact absurd hwS hwNotS
              · have hz1 : 1 ≤ degIn G S w :=
                  Finset.card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hzS, hzw.symm⟩⟩
                omega
          · omega
        · intro hhi
          by_cases hwA : w ∈ A
          · have hdw_eq : degIn G V w = k := by
              by_contra hne; exact hnotH ⟨hwA, by omega⟩
            have := hC_cov w hwA hdw_eq hwNotS
            omega
          · have hwB : w ∈ V \ A := Finset.mem_sdiff.mpr ⟨hwV, hwA⟩
            have hdw_le := (hB1 w hwB (by omega)).2
            have hdw_eq : degIn G V w = k := by omega
            obtain ⟨z, hz⟩ := (hB1 w hwB (by omega)).1
            have hzA : z ∈ A := (mem_nbrsIn G).mp hz |>.1
            have hzw : G.Adj w z := (mem_nbrsIn G).mp hz |>.2
            have hzL : degIn G V z = k - 1 := hBk w hwB hdw_eq z hz
            have hzS : z ∈ S := hL_sub z hzA hzL
            have hz1 : 1 ≤ degIn G S w := Finset.card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hzS, hzw⟩⟩
            omega
      have huB := hres_bound u hu huH
      have hvB := hres_bound v hv hvH
      -- Every edge has a low end (by `k`-bound)!
      by_cases hulow : degIn G V u < k
      · by_cases hvlow : degIn G V v < k
        · have := huB.1 hulow; have := hvB.1 hvlow; omega
        · have := huB.1 hulow; have := hvB.2 (by omega); omega
      · have hvlow : degIn G V v < k := by omega
        have := huB.2 (by omega); have := hvB.1 hvlow; omega

/-! ### 2. Bipartite Incidence Components and Lemma 4.2 (`lem:tree`) -/

/-- One BFS expansion step in the center-incidence graph on `C` via shared neighbors in `B`. -/
def incStep (C B S : Finset (Fin N)) : Finset (Fin N) :=
  S ∪ C.filter (fun c => ∃ y ∈ B, G.Adj c y ∧ ∃ x ∈ S, G.Adj x y)

/-- Iterated BFS closure starting from `S ⊆ C`. -/
def incExpand (C B : Finset (Fin N)) : ℕ → Finset (Fin N) → Finset (Fin N)
  | 0, S => S
  | t + 1, S => incExpand C B t (incStep G C B S)

/-- Incidence component of center `c ∈ C`. -/
def incCompOf (C B : Finset (Fin N)) (c : Fin N) : Finset (Fin N) :=
  incExpand G C B C.card {c}

/-- Deterministic list of distinct nonempty incidence components partitioning `C`. -/
def incComponentsAux (C B : Finset (Fin N)) :
    ℕ → Finset (Fin N) → List (Finset (Fin N))
  | 0, _ => []
  | fuel + 1, rem =>
    match rem.sort (· ≤ ·) with
    | [] => []
    | c :: _ =>
      let D := incCompOf G C B c
      D :: incComponentsAux C B fuel (rem \ D)

def incComponents (C B : Finset (Fin N)) : List (Finset (Fin N)) :=
  incComponentsAux G C B C.card C

lemma incStep_subset {C B S : Finset (Fin N)} (hSC : S ⊆ C) :
    S ⊆ incStep G C B S ∧ incStep G C B S ⊆ C :=
  ⟨Finset.subset_union_left, Finset.union_subset hSC (Finset.filter_subset _ C)⟩

lemma incExpand_subset {C B : Finset (Fin N)} :
    ∀ t (S : Finset (Fin N)), S ⊆ C → S ⊆ incExpand G C B t S ∧ incExpand G C B t S ⊆ C
  | 0, S, hSC => ⟨Subset.rfl, hSC⟩
  | t + 1, S, hSC => by
    obtain ⟨h1, h2⟩ := incStep_subset G hSC
    obtain ⟨h3, h4⟩ := incExpand_subset t (incStep G C B S) h2
    exact ⟨Subset.trans h1 h3, h4⟩

lemma incExpand_fixed {C B : Finset (Fin N)} :
    ∀ t (S : Finset (Fin N)), S ⊆ C → incStep G C B S = S → incExpand G C B t S = S
  | 0, _, _, _ => rfl
  | t + 1, S, hSC, hfix => by simp [incExpand, hfix, incExpand_fixed t S hSC hfix]

/-- After `C.card - S.card` steps, `incExpand` reaches a fixed point (closed under shared `B`-neighbors). -/
lemma incExpand_closed {C B : Finset (Fin N)} :
    ∀ t (S : Finset (Fin N)), S ⊆ C → C.card - S.card ≤ t →
      incStep G C B (incExpand G C B t S) = incExpand G C B t S := by
  intro t
  induction t with
  | zero =>
    intro S hSC hle
    have heq : S = C := Finset.eq_of_subset_of_card_le hSC (by omega)
    subst heq
    ext z; simp only [incExpand, incStep, mem_union]
    exact ⟨fun h => h.elim id (fun hf => (Finset.mem_filter.mp hf).1), Or.inl⟩
  | succ t ih =>
    intro S hSC hle
    dsimp only [incExpand]
    by_cases hfix : incStep G C B S = S
    · rw [hfix, incExpand_fixed G t S hSC hfix, hfix]
    · obtain ⟨hsub, hsubC⟩ := incStep_subset G hSC
      have hlt : S.card < (incStep G C B S).card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hfix h.symm⟩
      exact ih (incStep G C B S) hsubC (by omega)

/-- Every `D = incCompOf G C B c` is connected via `B`-neighbors: any proper nonempty `U ⊂ D`
shares a `B`-neighbor with `D \ U`. -/
lemma incExpand_connected {C B : Finset (Fin N)} :
    ∀ t (S : Finset (Fin N)), S ⊆ C →
      (∀ U : Finset (Fin N), U ⊆ S → U.Nonempty → (S \ U).Nonempty →
        ∃ u ∈ U, ∃ v ∈ S \ U, ∃ y ∈ B, G.Adj u y ∧ G.Adj v y) →
      ∀ U : Finset (Fin N), U ⊆ incExpand G C B t S → U.Nonempty →
        (incExpand G C B t S \ U).Nonempty →
        ∃ u ∈ U, ∃ v ∈ incExpand G C B t S \ U, ∃ y ∈ B, G.Adj u y ∧ G.Adj v y := by
  intro t
  induction t with
  | zero => intro S _ hconn; exact hconn
  | succ t ih =>
    intro S hSC hconn
    dsimp only [incExpand]
    apply ih (incStep G C B S) (incStep_subset G hSC).2
    intro U hU hUne hRest
    by_cases hUS : (U ∩ S).Nonempty
    · by_cases hSdiff : (S \ U).Nonempty
      · -- Both `U ∩ S` and `S \ U` are nonempty inside `S`: use `hconn`!
        obtain ⟨u, hu, v, hv, y, hyB, huy, hvy⟩ :=
          hconn (U ∩ S) Finset.inter_subset_right hUS (by
            obtain ⟨w, hw⟩ := hSdiff
            exact ⟨w, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
              fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp h).1⟩⟩)
        refine ⟨u, (Finset.mem_inter.mp hu).1, v, ?_, y, hyB, huy, hvy⟩
        have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
        have hvnot : v ∉ U := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨h, hvS⟩)
        exact Finset.mem_sdiff.mpr ⟨(incStep_subset G hSC).1 hvS, hvnot⟩
      · -- `S ⊆ U`, and `Rest = incStep \ U` is nonempty! Pick `v ∈ incStep \ U`, so `v ∈ incStep \ S`!
        have hSU : S ⊆ U := by
          intro x hx; by_contra hxU
          exact hSdiff ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxU⟩⟩
        obtain ⟨v, hv⟩ := hRest
        have hv_in : v ∈ incStep G C B S := (Finset.mem_sdiff.mp hv).1
        have hv_notU : v ∉ U := (Finset.mem_sdiff.mp hv).2
        have hv_notS : v ∉ S := fun h => hv_notU (hSU h)
        simp only [incStep, mem_union, mem_filter] at hv_in
        rcases hv_in with hvS | ⟨_, y, hyB, hvy, u, huS, huy⟩
        · exact absurd hvS hv_notS
        · exact ⟨u, hSU huS, v, hv, y, hyB, huy, hvy⟩
    · -- `U ∩ S = ∅`, so `U ⊆ incStep \ S`! Pick `u ∈ U`, it shares `y ∈ B` with some `v ∈ S ⊆ incStep \ U`!
      obtain ⟨u, huU⟩ := hUne
      have hu_notS : u ∉ S := fun h => hUS ⟨u, Finset.mem_inter.mpr ⟨huU, h⟩⟩
      have hu_in := hU huU
      simp only [incStep, mem_union, mem_filter] at hu_in
      rcases hu_in with huS | ⟨_, y, hyB, huy, v, hvS, hvy⟩
      · exact absurd huS hu_notS
      · have hv_notU : v ∉ U := fun h => hUS ⟨v, Finset.mem_inter.mpr ⟨h, hvS⟩⟩
        exact ⟨u, huU, v, Finset.mem_sdiff.mpr ⟨(incStep_subset G hSC).1 hvS, hv_notU⟩,
               y, hyB, huy, hvy⟩

lemma incCompOf_spec {C B : Finset (Fin N)} {c : Fin N} (hc : c ∈ C) :
    let D := incCompOf G C B c
    c ∈ D ∧ D ⊆ C ∧
    (∀ x ∈ D, ∀ z ∈ C, (∃ y ∈ B, G.Adj x y ∧ G.Adj z y) → z ∈ D) ∧
    (∀ U : Finset (Fin N), U ⊆ D → U.Nonempty → (D \ U).Nonempty →
      ∃ u ∈ U, ∃ v ∈ D \ U, ∃ y ∈ B, G.Adj u y ∧ G.Adj v y) := by
  dsimp only [incCompOf]
  have h1 : ({c} : Finset (Fin N)) ⊆ C := Finset.singleton_subset_iff.mpr hc
  obtain ⟨hmem, hsub⟩ := incExpand_subset G (B := B) C.card {c} h1
  have hclosed := incExpand_closed G (B := B) C.card {c} h1 (by simp)
  have hconn := incExpand_connected G (B := B) C.card {c} h1 (by
    intro U hU hUne hRest
    obtain ⟨u, hu⟩ := hUne
    obtain ⟨v, hv⟩ := hRest
    have hu' : u = c := Finset.mem_singleton.mp (hU hu)
    have hv' : v = c := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hv).1
    exact absurd (hv'.trans hu'.symm ▸ hu) (Finset.mem_sdiff.mp hv).2)
  refine ⟨hmem (Finset.mem_singleton_self c), hsub, ?_, hconn⟩
  intro x hx z hz ⟨y, hyB, hxy, hzy⟩
  rw [← hclosed]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, y, hyB, hzy, x, hx, hxy⟩)

lemma incCompOf_eq_of_mem {C B : Finset (Fin N)} {c₁ c₂ : Fin N}
    (hc₁ : c₁ ∈ C) (hmem : c₂ ∈ incCompOf G C B c₁) :
    incCompOf G C B c₂ = incCompOf G C B c₁ := by
  have hc₂ : c₂ ∈ C := (incCompOf_spec G hc₁).2.1 hmem
  have hsub : ∀ a b, a ∈ C → b ∈ incCompOf G C B a → incCompOf G C B b ⊆ incCompOf G C B a := by
    intro a b ha hb
    have hcl := (incCompOf_spec G (B := B) ha).2.2.1
    have hstep : ∀ t (S : Finset (Fin N)), S ⊆ incCompOf G C B a →
        incExpand G C B t S ⊆ incCompOf G C B a := by
      intro t
      induction t with
      | zero => intro S hS; exact hS
      | succ t ih =>
        intro S hS
        apply ih
        intro z hz
        simp only [incStep, mem_union, mem_filter] at hz
        rcases hz with hzS | ⟨hzC, y, hyB, hzy, x, hxS, hxy⟩
        · exact hS hzS
        · exact hcl x (hS hxS) z hzC ⟨y, hyB, hxy, hzy⟩
    exact hstep C.card {b} (Finset.singleton_subset_iff.mpr hb)
  have hsub1 := hsub c₁ c₂ hc₁ hmem
  -- Symmetry: if `c₁ ∉ incCompOf c₂`, then `D₂ = incCompOf c₂` is a proper nonempty subset of `D₁`,
  -- contradicting connectivity + closure of `D₂`!
  have hc₁_mem : c₁ ∈ incCompOf G C B c₂ := by
    by_contra hnot
    have hconn1 := (incCompOf_spec G (B := B) hc₁).2.2.2
    obtain ⟨u, hu, v, hv, y, hyB, huy, hvy⟩ :=
      hconn1 (incCompOf G C B c₂) hsub1 ⟨c₂, (incCompOf_spec G (B := B) hc₂).1⟩
        ⟨c₁, Finset.mem_sdiff.mpr ⟨(incCompOf_spec G (B := B) hc₁).1, hnot⟩⟩
    have hvC : v ∈ C := (incCompOf_spec G (B := B) hc₁).2.1 (Finset.mem_sdiff.mp hv).1
    have hv2 : v ∈ incCompOf G C B c₂ := (incCompOf_spec G (B := B) hc₂).2.2.1 u hu v hvC ⟨y, hyB, huy, hvy⟩
    exact (Finset.mem_sdiff.mp hv).2 hv2
  exact Finset.Subset.antisymm hsub1 (hsub c₂ c₁ hc₂ hc₁_mem)

/-- Right neighborhood of `D ⊆ C` inside `B`: `N_B(D)`. -/
def rightNbrs (B D : Finset (Fin N)) : Finset (Fin N) :=
  B.filter (fun y => ∃ x ∈ D, G.Adj x y)

/-- Private neighbors in `B` of `x ∈ C` (whose only neighbor in `C` is `x`). -/
def privateNbrs (C B : Finset (Fin N)) (x : Fin N) : Finset (Fin N) :=
  B.filter (fun y => nbrsIn G C y = {x})

/-- Specification of `incComponents`: partitions `C` into nonempty connected components
whose right neighborhoods `N_B(D)` are pairwise disjoint! -/
lemma incComponents_spec (C B : Finset (Fin N)) :
    let comps := incComponents G C B
    (∀ D ∈ comps, D.Nonempty ∧ D ⊆ C ∧
      (∀ U : Finset (Fin N), U ⊆ D → U.Nonempty → (D \ U).Nonempty →
        ∃ u ∈ U, ∃ v ∈ D \ U, ∃ y ∈ B, G.Adj u y ∧ G.Adj v y) ∧
      (∀ x ∈ D, ∀ z ∈ C, (∃ y ∈ B, G.Adj x y ∧ G.Adj z y) → z ∈ D)) ∧
    comps.Pairwise (fun D₁ D₂ => Disjoint D₁ D₂ ∧ Disjoint (rightNbrs G B D₁) (rightNbrs G B D₂)) ∧
    (∀ c ∈ C, ∃ D ∈ comps, c ∈ D) := by
  have haux : ∀ (fuel : ℕ) (rem : Finset (Fin N)),
      rem ⊆ C → rem.card ≤ fuel →
      (∀ x ∈ rem, ∀ z ∈ C, (∃ y ∈ B, G.Adj x y ∧ G.Adj z y) → z ∈ rem) →
      let comps := incComponentsAux G C B fuel rem
      (∀ D ∈ comps, D.Nonempty ∧ D ⊆ rem ∧
        (∀ U : Finset (Fin N), U ⊆ D → U.Nonempty → (D \ U).Nonempty →
          ∃ u ∈ U, ∃ v ∈ D \ U, ∃ y ∈ B, G.Adj u y ∧ G.Adj v y) ∧
        (∀ x ∈ D, ∀ z ∈ C, (∃ y ∈ B, G.Adj x y ∧ G.Adj z y) → z ∈ D)) ∧
      comps.Pairwise (fun D₁ D₂ => Disjoint D₁ D₂ ∧ Disjoint (rightNbrs G B D₁) (rightNbrs G B D₂)) ∧
      (∀ c ∈ rem, ∃ D ∈ comps, c ∈ D) := by
    intro fuel
    induction fuel with
    | zero =>
      intro rem _ hle _
      have hemp : rem = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hemp; simp [incComponentsAux]
    | succ fuel ih =>
      intro rem hremC hle hrem_cl
      dsimp only [incComponentsAux]
      cases hsort : rem.sort (· ≤ ·) with
      | nil =>
        have hemp : rem = ∅ := by
          ext z; rw [← Finset.mem_sort (· ≤ ·), hsort]; simp
        subst hemp; simp
      | cons c rest =>
        have hc_rem : c ∈ rem := (Finset.mem_sort (· ≤ ·)).mp (by simp [hsort])
        have hcC : c ∈ C := hremC hc_rem
        set D := incCompOf G C B c
        obtain ⟨hcD, hDC, hDcl, hDconn⟩ := incCompOf_spec G hcC
        -- Since `rem` is closed under shared `B`-neighbors and `c ∈ rem`, `D ⊆ rem`!
        have hD_rem : D ⊆ rem := by
          have hstep : ∀ t (S : Finset (Fin N)), S ⊆ rem → incExpand G C B t S ⊆ rem := by
            intro t
            induction t with
            | zero => intro S hS; exact hS
            | succ t ihs =>
              intro S hS
              apply ihs
              intro z hz
              simp only [incStep, mem_union, mem_filter] at hz
              rcases hz with hzS | ⟨hzC, y, hyB, hzy, x, hxS, hxy⟩
              · exact hS hzS
              · exact hrem_cl x (hS hxS) z hzC ⟨y, hyB, hxy, hzy⟩
          exact hstep C.card {c} (Finset.singleton_subset_iff.mpr hc_rem)
        have hrem'_card : (rem \ D).card ≤ fuel := by
          rw [Finset.card_sdiff_of_subset hD_rem]
          have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨c, hcD⟩
          omega
        have hrem'_cl : ∀ x ∈ rem \ D, ∀ z ∈ C, (∃ y ∈ B, G.Adj x y ∧ G.Adj z y) → z ∈ rem \ D := by
          intro x hx z hz ⟨y, hyB, hxy, hzy⟩
          refine Finset.mem_sdiff.mpr ⟨hrem_cl x (Finset.mem_sdiff.mp hx).1 z hz ⟨y, hyB, hxy, hzy⟩, ?_⟩
          intro hzD
          exact (Finset.mem_sdiff.mp hx).2
            (hDcl z hzD x (hremC (Finset.mem_sdiff.mp hx).1) ⟨y, hyB, hzy, hxy⟩)
        obtain ⟨hsub', hpw', hcov'⟩ := ih (rem \ D) (Subset.trans Finset.sdiff_subset hremC)
          hrem'_card hrem'_cl
        refine ⟨?_, ?_, ?_⟩
        · intro D' hD'
          rcases List.mem_cons.mp hD' with rfl | hD''
          · exact ⟨⟨c, hcD⟩, hD_rem, hDconn, hDcl⟩
          · obtain ⟨hne, hsub, hconn, hcl⟩ := hsub' D' hD''
            exact ⟨hne, Subset.trans hsub Finset.sdiff_subset, hconn, hcl⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, hpw'⟩
          intro D' hD'
          have hD'_sub := (hsub' D' hD').2.1
          have hdisjD : Disjoint D D' :=
            Disjoint.symm (Disjoint.mono_left hD'_sub Finset.sdiff_disjoint)
          refine ⟨hdisjD, ?_⟩
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          simp only [rightNbrs, mem_filter] at hy1 hy2
          obtain ⟨hyB, x₁, hx₁D, hx₁y⟩ := hy1
          obtain ⟨_, x₂, hx₂D', hx₂y⟩ := hy2
          have hx₂C : x₂ ∈ C := hremC (Finset.sdiff_subset (hD'_sub hx₂D'))
          have hx₂D : x₂ ∈ D := hDcl x₁ hx₁D x₂ hx₂C ⟨y, hyB, hx₁y, hx₂y⟩
          exact Finset.disjoint_left.mp hdisjD hx₂D hx₂D'
        · intro x hx
          by_cases hxD : x ∈ D
          · exact ⟨D, List.mem_cons_self, hxD⟩
          · obtain ⟨D', hD', hxD'⟩ := hcov' x (Finset.mem_sdiff.mpr ⟨hx, hxD⟩)
            exact ⟨D', List.mem_cons_of_mem D hD', hxD'⟩
  exact haux C.card C Subset.rfl le_rfl (fun _ _ z hz _ => hz)

/-- **Lemma 4.2 (`lem:tree`)**: For every connected incidence component `D ⊆ C` where every
center `x ∈ D` has `degIn G B x = k`:
1. `|N_B(D)| ≤ (k - 1) * |D| + 1`.
2. If equality holds (`|N_B(D)| = (k - 1) * |D| + 1`), then some `x ∈ D` has at least `k - 1`
   private neighbors in `B` (`(privateNbrs G C B x).card ≥ k - 1`). -/
lemma incComponent_tree_bound {C B D : Finset (Fin N)} {k : ℕ} (hk : 2 ≤ k)
    (hDC : D ⊆ C) (hDne : D.Nonempty)
    (hdeg : ∀ x ∈ D, degIn G B x = k)
    (hconn : ∀ U : Finset (Fin N), U ⊆ D → U.Nonempty → (D \ U).Nonempty →
      ∃ u ∈ U, ∃ v ∈ D \ U, ∃ y ∈ B, G.Adj u y ∧ G.Adj v y)
    (hDcl : ∀ x ∈ D, ∀ z ∈ C, (∃ y ∈ B, G.Adj x y ∧ G.Adj z y) → z ∈ D) :
    (rightNbrs G B D).card ≤ (k - 1) * D.card + 1 ∧
    ((rightNbrs G B D).card = (k - 1) * D.card + 1 →
      ∃ x ∈ D, k - 1 ≤ (privateNbrs G C B x).card) := by
  -- Part 1: grow a subset `U ⊆ D` one vertex at a time starting from `{c₀}`
  have hgrow : ∀ (t : ℕ) (U : Finset (Fin N)),
      U ⊆ D → U.Nonempty → (D \ U).card = t →
      (rightNbrs G B U).card ≤ (k - 1) * U.card + 1 →
      (rightNbrs G B D).card ≤ (k - 1) * D.card + 1 := by
    intro t
    induction t with
    | zero =>
      intro U hUD _ h0 hbound
      have heq : U = D := by
        have h1 := Finset.card_sdiff_of_subset hUD
        exact Finset.eq_of_subset_of_card_le hUD (by omega)
      rwa [heq] at hbound
    | succ t ih =>
      intro U hUD hUne hrem hbound
      have hRest : (D \ U).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, huU, v, hvRest, y0, hy0B, huy0, hvy0⟩ := hconn U hUD hUne hRest
      have hvD : v ∈ D := (Finset.mem_sdiff.mp hvRest).1
      have hvNotU : v ∉ U := (Finset.mem_sdiff.mp hvRest).2
      have hU'_sub : insert v U ⊆ D := Finset.insert_subset hvD hUD
      have hU'_card : (insert v U).card = U.card + 1 := Finset.card_insert_of_notMem hvNotU
      have hrem' : (D \ insert v U).card = t := by
        have h1 : D \ insert v U = (D \ U).erase v := by
          ext z; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
        rw [h1, Finset.card_erase_of_mem hvRest, hrem]; simp
      -- Adding `v` adds at most `k - 1` new vertices to `rightNbrs G B U` since `y0` is already in it!
      have hy0_old : y0 ∈ rightNbrs G B U :=
        Finset.mem_filter.mpr ⟨hy0B, u, huU, huy0⟩
      have hr_sub : rightNbrs G B (insert v U) ⊆ rightNbrs G B U ∪ (nbrsIn G B v).erase y0 := by
        intro y hy
        simp only [rightNbrs, mem_filter, mem_insert] at hy
        obtain ⟨hyB, x, rfl | hxU, hxy⟩ := hy
        · by_cases hyy0 : y = y0
          · exact Finset.mem_union_left _ (hyy0 ▸ hy0_old)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyy0, (mem_nbrsIn G).mpr ⟨hyB, hxy⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyB, x, hxU, hxy⟩)
      have hy0_nbr : y0 ∈ nbrsIn G B v := (mem_nbrsIn G).mpr ⟨hy0B, hvy0⟩
      have hcard_new : (rightNbrs G B (insert v U)).card ≤ (rightNbrs G B U).card + (k - 1) := by
        calc (rightNbrs G B (insert v U)).card
            ≤ (rightNbrs G B U ∪ (nbrsIn G B v).erase y0).card := Finset.card_le_card hr_sub
          _ ≤ (rightNbrs G B U).card + ((nbrsIn G B v).erase y0).card := Finset.card_union_le _ _
          _ = (rightNbrs G B U).card + (k - 1) := by
              rw [Finset.card_erase_of_mem hy0_nbr]; exact congrArg _ (by rw [← hdeg v hvD]; rfl)
      apply ih (insert v U) hU'_sub ⟨v, Finset.mem_insert_self v U⟩ hrem'
      rw [hU'_card, Nat.mul_succ]
      omega
  obtain ⟨c0, hc0⟩ := hDne
  have hinit_r : rightNbrs G B {c0} = nbrsIn G B c0 := by
    ext y; simp [rightNbrs, nbrsIn]
  have hpart1 : (rightNbrs G B D).card ≤ (k - 1) * D.card + 1 :=
    hgrow (D \ {c0}).card {c0} (Finset.singleton_subset_iff.mpr hc0) ⟨c0, Finset.mem_singleton_self c0⟩ rfl
      (by rw [hinit_r, Finset.card_singleton]; have := hdeg c0 hc0; unfold degIn at this; omega)
  refine ⟨hpart1, ?_⟩
  -- Part 2: equality case via counting nonprivate incidences
  intro heq
  set R := rightNbrs G B D
  -- For `y ∈ R`, `nbrsIn G C y = nbrsIn G D y` (by `hDcl`!)
  have hnbr_eq : ∀ y ∈ R, nbrsIn G C y = nbrsIn G D y := by
    intro y hy
    have ⟨hyB, x0, hx0D, hx0y⟩ := Finset.mem_filter.mp hy
    ext z
    simp only [mem_nbrsIn]
    exact ⟨fun ⟨hzC, hyz⟩ => ⟨hDcl x0 hx0D z hzC ⟨y, hyB, hx0y, hyz.symm⟩, hyz⟩,
           fun ⟨hzD, hyz⟩ => ⟨hDC hzD, hyz⟩⟩
  -- Double count incidences between `D` and `R`: `∑_{y ∈ R} deg_D(y) = k * |D|`
  have hinc_sum : ∑ y ∈ R, degIn G D y = k * D.card := by
    have h1 : ∑ y ∈ R, degIn G D y = crossEdges G R D := rfl
    rw [h1, crossEdges_comm]
    unfold crossEdges
    have hdeg_R : ∀ x ∈ D, degIn G R x = k := by
      intro x hx
      have heq_n : nbrsIn G R x = nbrsIn G B x := by
        ext y; simp only [R, rightNbrs, mem_nbrsIn, mem_filter]
        exact ⟨fun ⟨⟨hyB, _⟩, hxy⟩ => ⟨hyB, hxy⟩, fun ⟨hyB, hxy⟩ => ⟨⟨hyB, x, hx, hxy⟩, hxy⟩⟩
      unfold degIn; rw [heq_n]; exact hdeg x hx
    rw [Finset.sum_congr rfl hdeg_R, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Every `y ∈ R` has `degIn G D y ≥ 1`
  have hdegR_pos : ∀ y ∈ R, 1 ≤ degIn G D y := by
    intro y hy
    obtain ⟨_, x, hxD, hxy⟩ := Finset.mem_filter.mp hy
    exact Finset.card_pos.mpr ⟨x, (mem_nbrsIn G).mpr ⟨hxD, hxy.symm⟩⟩
  -- Count nonprivate vertices `R_np := R.filter (fun y => 2 ≤ degIn G D y)`
  set R_np := R.filter (fun y => 2 ≤ degIn G D y)
  have hnp_sum : ∑ y ∈ R_np, degIn G D y ≤ 2 * (D.card - 1) := by
    have hstep1 : ∑ y ∈ R_np, degIn G D y ≤ ∑ y ∈ R_np, 2 * (degIn G D y - 1) :=
      Finset.sum_le_sum (fun y hy => by have := (Finset.mem_filter.mp hy).2; omega)
    have hstep2 : ∑ y ∈ R_np, (degIn G D y - 1) ≤ ∑ y ∈ R, (degIn G D y - 1) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ R)
    have hstep3 : (∑ y ∈ R, (degIn G D y - 1)) + R.card = ∑ y ∈ R, degIn G D y := by
      have : ∑ y ∈ R, ((degIn G D y - 1) + 1) = ∑ y ∈ R, degIn G D y :=
        Finset.sum_congr rfl (fun y hy => Nat.sub_add_cancel (hdegR_pos y hy))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at this
      exact this
    have hstep4 : ∑ y ∈ R_np, 2 * (degIn G D y - 1) = 2 * ∑ y ∈ R_np, (degIn G D y - 1) :=
      (Finset.mul_sum R_np _ 2).symm
    have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨c0, hc0⟩
    have hkmul : (k - 1) * D.card + D.card = k * D.card := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    omega
  -- By double counting, `∑_{x ∈ D} degIn G R_np x = ∑_{y ∈ R_np} degIn G D y ≤ 2 * (D.card - 1) < 2 * D.card`!
  have hD_np_sum : ∑ x ∈ D, degIn G R_np x < 2 * D.card := by
    have hcomm : ∑ x ∈ D, degIn G R_np x = ∑ y ∈ R_np, degIn G D y := crossEdges_comm G D R_np
    have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨c0, hc0⟩
    omega
  -- Therefore some `x ∈ D` has `degIn G R_np x ≤ 1`!
  have hex_x : ∃ x ∈ D, degIn G R_np x ≤ 1 := by
    by_contra hall
    push Not at hall
    have hge : 2 * D.card ≤ ∑ x ∈ D, degIn G R_np x := by
      calc 2 * D.card = ∑ _x ∈ D, 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ D, degIn G R_np x := Finset.sum_le_sum (fun x hx => hall x hx)
    omega
  obtain ⟨x, hxD, hx_np⟩ := hex_x
  refine ⟨x, hxD, ?_⟩
  -- Every neighbor `y ∈ nbrsIn G B x` NOT in `R_np` is a private neighbor of `x`!
  have hsub_priv : nbrsIn G B x \ R_np ⊆ privateNbrs G C B x := by
    intro y hy
    have hy1 := (Finset.mem_sdiff.mp hy).1
    have hy2 := (Finset.mem_sdiff.mp hy).2
    rw [mem_nbrsIn] at hy1
    have hyR : y ∈ R := Finset.mem_filter.mpr ⟨hy1.1, x, hxD, hy1.2⟩
    have hdeg_le1 : degIn G D y ≤ 1 := by
      by_contra hge2
      exact hy2 (Finset.mem_filter.mpr ⟨hyR, by omega⟩)
    have hdeg_pos := hdegR_pos y hyR
    have hcard1 : (nbrsIn G D y).card = 1 := by unfold degIn at hdeg_le1 hdeg_pos; omega
    have hx_in : x ∈ nbrsIn G D y := (mem_nbrsIn G).mpr ⟨hxD, hy1.2.symm⟩
    have hsingleton : nbrsIn G D y = {x} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      rw [hz, Finset.mem_singleton] at hx_in
      rw [hz, hx_in]
    rw [privateNbrs, Finset.mem_filter]
    exact ⟨hy1.1, (hnbr_eq y hyR).trans hsingleton⟩
  have hcard_sdiff : (nbrsIn G B x).card - (nbrsIn G R_np x).card ≤ (nbrsIn G B x \ R_np).card := by
    have hsub_int : nbrsIn G B x ∩ R_np ⊆ nbrsIn G R_np x := by
      intro y hy
      rw [Finset.mem_inter, mem_nbrsIn] at hy
      exact (mem_nbrsIn G).mpr ⟨hy.2, hy.1.2⟩
    have h1 : (nbrsIn G B x \ R_np).card + (nbrsIn G B x ∩ R_np).card = (nbrsIn G B x).card :=
      Finset.card_sdiff_add_card_inter _ _
    have h2 := Finset.card_le_card hsub_int
    omega
  have hdx := hdeg x hxD
  have hle := Finset.card_le_card hsub_priv
  unfold degIn at hdx hx_np
  omega

/-! ### 3. Phase 1: Opening Incidence Trees (`Sections 4.1–4.2`) -/

/-- A recorded group `(Q, backup, center)` created in Case (ii) of opening an incidence tree. -/
structure ShortGroup (N : ℕ) where
  Q : Finset (Fin N)
  backup : Fin N
  center : Fin N

/-- Phase 1 selection state (`Section 4.1`). -/
structure ShortP1State (N : ℕ) where
  F : Finset (Fin N)
  R : Finset (Fin N)
  W : Finset (Fin N)
  P : Finset (Fin N)
  used : List (Finset (Fin N))
  groups : List (ShortGroup N)
  steps : ℕ

/-- Find an open nonadjacent pair inside `Q`, prioritizing pairs meeting `Qstar` (Case (i)),
otherwise any nonadjacent pair in `Q` (Case (ii)). -/
def findNonadjPairIn (Q Qstar : Finset (Fin N)) :
    Option (Fin N × Fin N × Bool) :=
  let ql := Q.sort (· ≤ ·)
  let qsl := Qstar.sort (· ≤ ·)
  -- First try `y ∈ Qstar`, `w ∈ Q \ {y}` with `¬ G.Adj y w`
  let case1 := qsl.findSome? fun y =>
    (ql.find? (fun w => decide (w ≠ y ∧ ¬ G.Adj y w))).map fun w => (y, w, true)
  match case1 with
  | some ans => some ans
  | none =>
    ql.findSome? fun y =>
      (ql.find? (fun w => decide (w ≠ y ∧ ¬ G.Adj y w))).map fun w => (y, w, false)

/-- Take the first `m` elements of a finset `S` in deterministic ascending order. -/
def shortTakeFirst (S : Finset (Fin N)) (m : ℕ) : Finset (Fin N) :=
  ((S.sort (· ≤ ·)).take m).toFinset

lemma shortTakeFirst_subset (S : Finset (Fin N)) (m : ℕ) : shortTakeFirst S m ⊆ S := by
  intro x hx
  unfold shortTakeFirst at hx
  rw [List.mem_toFinset] at hx
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)

lemma shortTakeFirst_card_of_le {S : Finset (Fin N)} {m : ℕ} (hm : m ≤ S.card) :
    (shortTakeFirst S m).card = m := by
  unfold shortTakeFirst
  have hnd : ((S.sort (· ≤ ·)).take m).Nodup := (S.sort_nodup (· ≤ ·)).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
  exact Nat.min_eq_left hm

lemma findNonadjPairIn_spec {Q Qstar : Finset (Fin N)} (hsub : Qstar ⊆ Q)
    (hnotClique : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ y w flag,
      findNonadjPairIn G Q Qstar = some (y, w, flag) ∧
      y ∈ Q ∧ w ∈ Q ∧ y ≠ w ∧ ¬ G.Adj y w ∧
      (flag = true → y ∈ Qstar) ∧
      (flag = false → ∀ a ∈ Qstar, ∀ b ∈ Q, a ≠ b → G.Adj a b) := by
  unfold findNonadjPairIn
  set ql := Q.sort (· ≤ ·)
  set qsl := Qstar.sort (· ≤ ·)
  cases hc1 : qsl.findSome? (fun y =>
      (ql.find? (fun w => decide (w ≠ y ∧ ¬ G.Adj y w))).map fun w => (y, w, true)) with
  | some ans =>
    obtain ⟨y, w, fl⟩ := ans
    obtain ⟨y0, hy0, hmap⟩ := List.exists_of_findSome?_eq_some hc1
    cases hf : ql.find? (fun w => decide (w ≠ y0 ∧ ¬ G.Adj y0 w)) with
    | none => rw [hf] at hmap; simp at hmap
    | some w0 =>
      rw [hf] at hmap
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl, rfl⟩ := hmap
      have hy0_qs : y0 ∈ Qstar := (Finset.mem_sort (· ≤ ·)).mp hy0
      have hw0_q : w0 ∈ Q := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hf)
      have hprop : w0 ≠ y0 ∧ ¬ G.Adj y0 w0 := by simpa using List.find?_some hf
      exact ⟨y0, w0, true, by dsimp only; rw [hc1], hsub hy0_qs, hw0_q, hprop.1.symm, hprop.2,
             fun _ => hy0_qs, fun h => by cases h⟩
  | none =>
    have hall_qs : ∀ a ∈ Qstar, ∀ b ∈ Q, a ≠ b → G.Adj a b := by
      intro a ha b hb hab
      have hnone := List.findSome?_eq_none_iff.mp hc1 a ((Finset.mem_sort (· ≤ ·)).mpr ha)
      cases hf : ql.find? (fun w => decide (w ≠ a ∧ ¬ G.Adj a w)) with
      | some w0 => rw [hf] at hnone; simp at hnone
      | none =>
        have hb_none := List.find?_eq_none.mp hf b ((Finset.mem_sort (· ≤ ·)).mpr hb)
        simp only [decide_eq_true_eq, not_and, not_not] at hb_none
        exact hb_none hab.symm
    obtain ⟨a, haQ, b, hbQ, hab, hnadj⟩ := hnotClique
    have hcase2_some : (ql.findSome? fun y =>
        (ql.find? (fun w => decide (w ≠ y ∧ ¬ G.Adj y w))).map fun w => (y, w, false)).isSome := by
      rw [Option.isSome_iff_exists]
      by_contra hnone
      have hfn : (ql.findSome? fun y =>
          (ql.find? (fun w => decide (w ≠ y ∧ ¬ G.Adj y w))).map fun w => (y, w, false)) = none := by
        cases h : ql.findSome? _ with
        | none => rfl
        | some z => exact absurd ⟨z, h⟩ hnone
      have ha_none := List.findSome?_eq_none_iff.mp hfn a ((Finset.mem_sort (· ≤ ·)).mpr haQ)
      cases hf : ql.find? (fun w => decide (w ≠ a ∧ ¬ G.Adj a w)) with
      | some w0 => rw [hf] at ha_none; simp at ha_none
      | none =>
        have hb_none := List.find?_eq_none.mp hf b ((Finset.mem_sort (· ≤ ·)).mpr hbQ)
        simp only [decide_eq_true_eq, not_and, not_not] at hb_none
        exact hnadj (hb_none hab.symm)
    obtain ⟨⟨y0, w0, fl⟩, hc2⟩ := Option.isSome_iff_exists.mp hcase2_some
    obtain ⟨y1, hy1, hmap⟩ := List.exists_of_findSome?_eq_some hc2
    cases hf : ql.find? (fun w => decide (w ≠ y1 ∧ ¬ G.Adj y1 w)) with
    | none => rw [hf] at hmap; simp at hmap
    | some w1 =>
      rw [hf] at hmap
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl, rfl⟩ := hmap
      have hy1_q : y1 ∈ Q := (Finset.mem_sort (· ≤ ·)).mp hy1
      have hw1_q : w1 ∈ Q := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hf)
      have hprop : w1 ≠ y1 ∧ ¬ G.Adj y1 w1 := by simpa using List.find?_some hf
      exact ⟨y1, w1, false, by dsimp only; rw [hc1]; exact hc2, hy1_q, hw1_q, hprop.1.symm, hprop.2,
             fun h => absurd h Bool.false_ne_true, fun _ => hall_qs⟩

/-- Phase 1 selection loop (`Section 4.1–4.2`), returning `(Z_final, F, R, P, groups, steps)`. -/
def shortPhase1Loop (V A C : Finset (Fin N)) (k s : ℕ) (comps : List (Finset (Fin N))) :
    ℕ → ShortP1State N → Finset (Fin N) × ShortP1State N
  | 0, st => (st.F ∪ st.R ∪ st.W, st)
  | fuel + 1, st =>
    let Z := st.F ∪ st.R ∪ st.W
    if s ≤ Z.card then
      (Z, st)
    else
      let B := V \ A
      let clZ := closedNbrsIn G V Z
      -- Step 1: free vertex in `B \ cl(Z)` of degree ≤ `k - 2`
      match ((B \ clZ).filter (fun y => degIn G V y ≤ k - 2)).sort (· ≤ ·) with
      | y :: _ =>
        shortPhase1Loop V A C k s comps fuel
          { st with W := insert y st.W, steps := st.steps + 1 }
      | [] =>
        -- Step 2: check if `E = P \ cl(Z)` suffices to fill `Z` to size `s`
        let E := st.P \ clZ
        if s ≤ Z.card + E.card then
          let fill := shortTakeFirst E (s - Z.card)
          (Z ∪ fill, { st with steps := st.steps + 1 })
        else
          -- Step 3: find an unused tree component `D` with `N_B(D) ∩ cl(F ∪ W) = ∅`
          let clFW := closedNbrsIn G V (st.F ∪ st.W)
          let candOpt := comps.find? fun D =>
            decide (D ∉ st.used ∧ (rightNbrs G B D).card = (k - 1) * D.card + 1 ∧
                    Disjoint (rightNbrs G B D) clFW)
          match candOpt with
          | none => (Z, st)
          | some D =>
            match (D.sort (· ≤ ·)).find? (fun x => decide (k - 1 ≤ (privateNbrs G C B x).card)) with
            | none => (Z, st)
            | some x =>
              let Q := privateNbrs G C B x
              let Qstar := Q.filter (fun y => degIn G V y = k - 1)
              match findNonadjPairIn G Q Qstar with
              | none => (Z, st)
              | some (y, w, true) =>
                -- Case (i): `y ∈ Qstar`, `w ∈ Q \ Qstar`; add `y` to `F`, `w` to `W`, remove `x` from `R`
                shortPhase1Loop V A C k s comps fuel
                  { F := insert y st.F
                    R := st.R.erase x
                    W := insert w st.W
                    P := st.P
                    used := D :: st.used
                    groups := st.groups
                    steps := st.steps + 1 }
              | some (w1, w2, false) =>
                -- Case (ii): add both `w1, w2` to `W`, remove `x` from `R`
                match Qstar.sort (· ≤ ·) with
                | [] =>
                  shortPhase1Loop V A C k s comps fuel
                    { F := st.F
                      R := st.R.erase x
                      W := insert w1 (insert w2 st.W)
                      P := insert x st.P
                      used := D :: st.used
                      groups := st.groups
                      steps := st.steps + 1 }
                | ybak :: _ =>
                  shortPhase1Loop V A C k s comps fuel
                    { F := st.F
                      R := st.R.erase x
                      W := insert w1 (insert w2 st.W)
                      P := st.P
                      used := D :: st.used
                      groups := ⟨Q, ybak, x⟩ :: st.groups
                      steps := st.steps + 1 }

/-! ### 4. Phase 2: Pool Repair and Group Backup Restoration (`Section 4.3`) -/

/-- Pick one deterministic representative from each nonempty group in `groups`. -/
def groupReps (Z : Finset (Fin N)) (groups : List (ShortGroup N)) : Finset (Fin N) :=
  (groups.filterMap fun g => ((g.Q ∩ Z).sort (· ≤ ·)).head?).toFinset

lemma card_groupReps_le (Z : Finset (Fin N)) (groups : List (ShortGroup N)) :
    (groupReps Z groups).card ≤ groups.length := by
  unfold groupReps
  exact le_trans (List.toFinset_card_le _) (List.length_filterMap_le _ _)

lemma groupReps_mem_of_nonempty {Z : Finset (Fin N)} {groups : List (ShortGroup N)}
    {g : ShortGroup N} (hg : g ∈ groups) (hne : (g.Q ∩ Z).Nonempty) :
    ∃ r ∈ g.Q ∩ Z, r ∈ groupReps Z groups := by
  set L := (g.Q ∩ Z).sort (· ≤ ·)
  cases hL : L with
  | nil =>
    exfalso
    obtain ⟨v, hv⟩ := hne
    have : v ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hv
    simp [hL] at this
  | cons r rest =>
    refine ⟨r, (Finset.mem_sort (· ≤ ·)).mp (by simp [L, hL]), ?_⟩
    unfold groupReps
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨g, hg, by simp [L, hL]⟩

/-- Pick a spare vertex in `Z` outside `F ∪ R ∪ (P ∩ Z) ∪ groupReps Z groups`. -/
def findSpare (Z F R P : Finset (Fin N)) (groups : List (ShortGroup N)) : Option (Fin N) :=
  let prot := F ∪ R ∪ (P ∩ Z) ∪ groupReps Z groups
  ((Z \ prot).sort (· ≤ ·)).head?

lemma findSpare_spec {Z F R P : Finset (Fin N)} {groups : List (ShortGroup N)}
    (hacc : F.card + R.card + P.card + groups.length < Z.card) :
    ∃ u, findSpare Z F R P groups = some u ∧
      u ∈ Z ∧ u ∉ F ∧ u ∉ R ∧ u ∉ P ∧ u ∉ groupReps Z groups := by
  unfold findSpare
  set prot := F ∪ R ∪ (P ∩ Z) ∪ groupReps Z groups
  have hprot_le : prot.card ≤ F.card + R.card + P.card + groups.length := by
    have h1 := Finset.card_union_le (F ∪ R ∪ (P ∩ Z)) (groupReps Z groups)
    change prot.card ≤ (F ∪ R ∪ (P ∩ Z)).card + (groupReps Z groups).card at h1
    have h2 := Finset.card_union_le (F ∪ R) (P ∩ Z)
    have h3 := Finset.card_union_le F R
    have h4 : (P ∩ Z).card ≤ P.card := Finset.card_le_card Finset.inter_subset_left
    have h5 := card_groupReps_le Z groups
    omega
  have hne : (Z \ prot).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Z ⊆ prot := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  cases hL : (Z \ prot).sort (· ≤ ·) with
  | nil =>
    exfalso
    obtain ⟨w, hw⟩ := hne
    have : w ∈ (Z \ prot).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hw
    simp [hL] at this
  | cons u rest =>
    have hu : u ∈ Z \ prot := (Finset.mem_sort (· ≤ ·)).mp (by simp [hL])
    have huZ := (Finset.mem_sdiff.mp hu).1
    have huNot := (Finset.mem_sdiff.mp hu).2
    refine ⟨u, by dsimp only; rw [hL]; rfl, huZ,
      fun h => huNot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))),
      fun h => huNot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))),
      fun h => huNot (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, huZ⟩))),
      fun h => huNot (Finset.mem_union_right _ h)⟩

/-- Phase 2 pool repair loop (`Section 4.3`, Lemma 4.7):
while some `x ∈ P \ Z` has `degIn G Z x ≤ 1`, insert `x` (displacing its unique neighbor or
a spare) and if any group became empty, restore it with its backup displacing a spare. -/
def shortPhase2Loop (F R P : Finset (Fin N)) (groups : List (ShortGroup N)) :
    ℕ → Finset (Fin N) → ℕ → Finset (Fin N) × ℕ
  | 0, Z, st => (Z, st)
  | fuel + 1, Z, st =>
    match ((P \ Z).filter (fun x => degIn G Z x ≤ 1)).sort (· ≤ ·) with
    | [] => (Z, st)
    | x :: _ =>
      let Z1 :=
        match (nbrsIn G Z x).sort (· ≤ ·) with
        | u :: _ => insert x (Z.erase u)
        | [] =>
          match findSpare Z F R P groups with
          | some u => insert x (Z.erase u)
          | none => Z
      -- Check if any group lost its last representative
      match groups.find? (fun g => decide (Disjoint g.Q Z1)) with
      | none => shortPhase2Loop F R P groups fuel Z1 (st + 1)
      | some g =>
        match findSpare Z1 F R P groups with
        | some v => shortPhase2Loop F R P groups fuel (insert g.backup (Z1.erase v)) (st + 2)
        | none => shortPhase2Loop F R P groups fuel Z1 (st + 1)

/-- Full short-stop class construction (`Section 4`): Phase 1 followed by Phase 2. -/
def shortSideClass (V A : Finset (Fin N)) (k s : ℕ) : Finset (Fin N) × ℕ :=
  let L := A.filter (fun x => degIn G V x = k - 1)
  let C := A.filter (fun x => degIn G V x = k)
  let H := A.filter (fun x => k < degIn G V x)
  let B := V \ A
  let comps := incComponents G C B
  let initSt : ShortP1State N :=
    { F := L, R := C, W := ∅, P := H, used := [], groups := [], steps := 0 }
  let (Z1, st1) := shortPhase1Loop G V A C k s comps s initSt
  let (Z2, st2) := shortPhase2Loop G st1.F st1.R st1.P st1.groups st1.P.card Z1 0
  (Z2, st1.steps + st2)

/-! ### 5. Phase 1 & Phase 2 Invariants and Proofs of Propositions 4.5 & 4.8 -/

/-- Phase 1 invariant bundling all properties of `Sections 4.1–4.2`. -/
structure ShortP1Inv (V A C : Finset (Fin N)) (k s : ℕ)
    (comps : List (Finset (Fin N))) (st : ShortP1State N) : Prop where
  Z_sub : st.F ∪ st.R ∪ st.W ⊆ V
  Z_indep : IsIndep G (st.F ∪ st.R ∪ st.W)
  Z_le_s : (st.F ∪ st.R ∪ st.W).card ≤ s
  disj_FR : Disjoint st.F st.R
  disj_FW : Disjoint st.F st.W
  disj_RW : Disjoint st.R st.W
  L_sub_F : A.filter (fun x => degIn G V x = k - 1) ⊆ st.F
  F_deg : ∀ x ∈ st.F, degIn G V x = k - 1
  F_sub_L_or_priv : ∀ x ∈ st.F, x ∈ A ∨ (x ∈ V \ A ∧ ∃ c ∈ C \ st.R, nbrsIn G C x = {c})
  R_sub_C : st.R ⊆ C
  W_sub_B : st.W ⊆ V \ A
  W_deg : ∀ w ∈ st.W, degIn G V w ≤ k - 2
  P_sub_A : st.P ⊆ A
  H_sub_P : A.filter (fun x => k < degIn G V x) ⊆ st.P
  disj_P_FR : Disjoint st.P (st.F ∪ st.R)
  P_no_FR : ∀ x ∈ st.P, ∀ y ∈ st.F ∪ st.R, ¬ G.Adj x y
  account : st.F.card + st.R.card + st.P.card + st.groups.length = A.card
  used_sub : ∀ D ∈ st.used, D ∈ comps
  used_nodup : st.used.Nodup
  used_le_W : st.used.length ≤ st.W.card
  used_removed : ∀ D ∈ st.used, ∃ x ∈ D,
    x ∉ st.R ∧ D.erase x ⊆ st.R ∧ k - 1 ≤ (privateNbrs G C (V \ A) x).card
  unused_retained : ∀ D ∈ comps, D ∉ st.used → D ⊆ st.R
  groups_valid : ∀ g ∈ st.groups,
    g.center ∈ C ∧ g.center ∉ st.R ∧ g.center ∉ st.P ∧
    g.Q = privateNbrs G C (V \ A) g.center ∧
    g.backup ∈ g.Q ∧ degIn G V g.backup = k - 1 ∧
    nbrsIn G V g.backup = insert g.center (g.Q.erase g.backup) ∧
    (g.Q ∩ (st.F ∪ st.R ∪ st.W)).Nonempty ∧
    (∀ y ∈ g.Q, degIn G V y = k - 1 → y = g.backup ∨ G.Adj g.backup y) ∧
    (∀ y ∈ g.Q, y = g.backup ∨ G.Adj g.backup y) ∧
    (∀ y ∈ g.Q, ∀ z ∈ g.Q, degIn G V y = k - 1 → y ≠ z → G.Adj y z) ∧
    (∀ y ∈ g.Q, G.Adj g.center y) ∧
    Disjoint g.Q st.F
  groups_disj : st.groups.Pairwise (fun g₁ g₂ => Disjoint g₁.Q g₂.Q)
  -- Coverage of degree-`(k-1)` vertices in `B`:
  B_km1_cov : ∀ y ∈ V \ A, degIn G V y = k - 1 →
    y ∈ closedNbrsIn G V (st.F ∪ st.R) ∨ ∃ g ∈ st.groups, y ∈ g.Q
  -- Coverage of removed centers in `C \ R`:
  C_rem_cov : ∀ x ∈ C \ st.R,
    x ∈ st.P ∨ x ∈ closedNbrsIn G V st.F ∨ ∃ g ∈ st.groups, g.center = x
  steps_le : st.steps ≤ (st.F ∪ st.R ∪ st.W).card

/-- Key consequence (`eq:coverage`): when Step 1 is unavailable, every uncovered vertex
lies in `P \ cl(Z)`. -/
lemma ShortP1Inv.coverage_outside_pool {V A C : Finset (Fin N)} {k s : ℕ}
    {comps : List (Finset (Fin N))} {st : ShortP1State N}
    (hOre : HasStrictOreOn G V k) (hAV : A ⊆ V)
    (hdA : ∀ x ∈ A, k - 1 ≤ degIn G V x)
    (hdB : ∀ y ∈ V \ A, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2)
    (hC_eq : C = A.filter (fun x => degIn G V x = k))
    (hinv : ShortP1Inv G V A C k s comps st)
    (hnoStep1 : ∀ y ∈ (V \ A) \ closedNbrsIn G V (st.F ∪ st.R ∪ st.W), ¬ degIn G V y ≤ k - 2) :
    V \ closedNbrsIn G V (st.F ∪ st.R ∪ st.W) ⊆ st.P \ closedNbrsIn G V (st.F ∪ st.R ∪ st.W) := by
  set Z := st.F ∪ st.R ∪ st.W
  obtain ⟨hB1, hBk, _⟩ := shortstop_B_degrees G hOre hAV hdA hdB
  intro v hv
  have hvV := (Finset.mem_sdiff.mp hv).1
  have hvNot := (Finset.mem_sdiff.mp hv).2
  refine Finset.mem_sdiff.mpr ⟨?_, hvNot⟩
  by_cases hvA : v ∈ A
  · have hdv := hdA v hvA
    by_cases hL : degIn G V v = k - 1
    · exfalso
      have hvF : v ∈ st.F := hinv.L_sub_F (Finset.mem_filter.mpr ⟨hvA, hL⟩)
      exact hvNot (Finset.mem_filter.mpr ⟨hvV, Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hvF))⟩)
    · by_cases hC : degIn G V v = k
      · have hvC : v ∈ C := by rw [hC_eq]; exact Finset.mem_filter.mpr ⟨hvA, hC⟩
        by_cases hvR : v ∈ st.R
        · exfalso
          exact hvNot (Finset.mem_filter.mpr ⟨hvV, Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hvR))⟩)
        · rcases hinv.C_rem_cov v (Finset.mem_sdiff.mpr ⟨hvC, hvR⟩) with hvP | hvF | ⟨g, hg, hgc⟩
          · exact hvP
          · exfalso
            exact hvNot (closedNbrsIn_mono_right G
              (Subset.trans Finset.subset_union_left Finset.subset_union_left) hvF)
          · exfalso
            obtain ⟨_, _, _, _, _, _, _, hrep, _, _, _, hadj, _⟩ := hinv.groups_valid g hg
            obtain ⟨z, hz⟩ := hrep
            rw [Finset.mem_inter] at hz
            exact hvNot (Finset.mem_filter.mpr ⟨hvV, Or.inr ⟨z, hz.2, (hgc ▸ hadj z hz.1).symm⟩⟩)
      · exact hinv.H_sub_P (Finset.mem_filter.mpr ⟨hvA, by omega⟩)
  · exfalso
    have hvB : v ∈ V \ A := Finset.mem_sdiff.mpr ⟨hvV, hvA⟩
    have hgt : k - 1 ≤ degIn G V v := by
      have := hnoStep1 v (Finset.mem_sdiff.mpr ⟨hvB, hvNot⟩); omega
    have hle := (hB1 v hvB hgt).2
    by_cases hdk : degIn G V v = k
    · obtain ⟨x, hx⟩ := (hB1 v hvB hgt).1
      have hxA : x ∈ A := (mem_nbrsIn G).mp hx |>.1
      have hvx : G.Adj v x := (mem_nbrsIn G).mp hx |>.2
      have hxL : degIn G V x = k - 1 := hBk v hvB hdk x hx
      have hxF : x ∈ st.F := hinv.L_sub_F (Finset.mem_filter.mpr ⟨hxA, hxL⟩)
      exact hvNot (Finset.mem_filter.mpr
        ⟨hvV, Or.inr ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ hxF), hvx.symm⟩⟩)
    · have hkm1 : degIn G V v = k - 1 := by omega
      rcases hinv.B_km1_cov v hvB hkm1 with hFR | ⟨g, hg, hvg⟩
      · exact hvNot (closedNbrsIn_mono_right G Finset.subset_union_left hFR)
      · obtain ⟨_, _, _, _, _, _, _, hrep, _, _, hall, _, _⟩ := hinv.groups_valid g hg
        obtain ⟨z, hz⟩ := hrep
        rw [Finset.mem_inter] at hz
        by_cases hvz : v = z
        · exact hvNot (Finset.mem_filter.mpr ⟨hvV, Or.inl (hvz ▸ hz.2)⟩)
        · exact hvNot (Finset.mem_filter.mpr ⟨hvV, Or.inr ⟨z, hz.2, (hall v hvg z hz.1 hkm1 hvz).symm⟩⟩)

/-- **Lemma 4.3 (`lem:count`)**: When `|Z| < s` and Steps 1 & 2 fail, there exists an unused
tree component `D ∈ comps` with `Disjoint (rightNbrs G B D) (closedNbrsIn G V (F ∪ W))`. -/
lemma ShortP1Inv.exists_untouched_tree {V A C : Finset (Fin N)} {k s : ℕ}
    {comps : List (Finset (Fin N))} {st : ShortP1State N}
    (hk : 2 ≤ k) (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hAV : A ⊆ V) (hindA : IsIndep G A)
    (hdA : ∀ x ∈ A, k - 1 ≤ degIn G V x)
    (hdB : ∀ y ∈ V \ A, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2)
    (hC_eq : C = A.filter (fun x => degIn G V x = k))
    (hcomps_eq : comps = incComponents G C (V \ A))
    (hinv : ShortP1Inv G V A C k s comps st)
    (_hZlt : (st.F ∪ st.R ∪ st.W).card < s)
    (hnoStep1 : ∀ y ∈ (V \ A) \ closedNbrsIn G V (st.F ∪ st.R ∪ st.W), ¬ degIn G V y ≤ k - 2)
    (hnoStep2 : (st.F ∪ st.R ∪ st.W).card + (st.P \ closedNbrsIn G V (st.F ∪ st.R ∪ st.W)).card < s) :
    ∃ D ∈ comps, D ∉ st.used ∧
      (rightNbrs G (V \ A) D).card = (k - 1) * D.card + 1 ∧
      Disjoint (rightNbrs G (V \ A) D) (closedNbrsIn G V (st.F ∪ st.W)) := by
  by_contra hnone
  push Not at hnone
  set B := V \ A
  set Z := st.F ∪ st.R ∪ st.W
  set clFW := closedNbrsIn G V (st.F ∪ st.W)
  have hcspec := incComponents_spec G C B
  rw [← hcomps_eq] at hcspec
  obtain ⟨hcomp_props, hcomp_pw, hcomp_cov⟩ := hcspec
  -- Every `c ∈ C` has `degIn G B c = k` (since `A` is independent)
  have hC_degB : ∀ c ∈ C, degIn G B c = k := by
    intro c hc
    have hcA : c ∈ A := by rw [hC_eq] at hc; exact (Finset.mem_filter.mp hc).1
    have hdc : degIn G V c = k := by rw [hC_eq] at hc; exact (Finset.mem_filter.mp hc).2
    have hsdiff := degIn_sdiff G hAV c
    change degIn G B c + degIn G A c = degIn G V c at hsdiff
    have hz := degIn_eq_zero_of_isIndep G hindA hcA
    omega
  -- Bound `|cl(F ∪ W)| ≤ k * |F| + (k - 1) * |W|`
  have hclFW_le : clFW.card ≤ k * st.F.card + (k - 1) * st.W.card := by
    have hFW_sub : st.F ∪ st.W ⊆ V :=
      Subset.trans (Finset.union_subset Finset.subset_union_left Finset.subset_union_right)
        (by
          have : st.F ∪ st.W ⊆ Z := by intro x hx; simp only [Z, mem_union] at hx ⊢; tauto
          exact Subset.trans this hinv.Z_sub)
    calc clFW.card
        ≤ ∑ x ∈ st.F ∪ st.W, (degIn G V x + 1) := card_closedNbrsIn_le_sum G hFW_sub
      _ = (∑ x ∈ st.F, (degIn G V x + 1)) + ∑ w ∈ st.W, (degIn G V w + 1) :=
          Finset.sum_union hinv.disj_FW
      _ ≤ (∑ _x ∈ st.F, k) + ∑ _w ∈ st.W, (k - 1) :=
          Nat.add_le_add
            (Finset.sum_le_sum (fun x hx => by have := hinv.F_deg x hx; omega))
            (Finset.sum_le_sum (fun w hw => by have := hinv.W_deg w hw; omega))
      _ = k * st.F.card + (k - 1) * st.W.card := by simp [mul_comm]
  -- Now bound `|cl(Z) \ clFW|`: every vertex in `cl(Z) \ clFW` lies in `cl(R) \ clFW`,
  -- which is covered by `⋃_{D ∈ comps} ((D ∩ R) ∪ (rightNbrs G B (D ∩ R) \ clFW))`!
  have hclZ_eq : closedNbrsIn G V Z = clFW ∪ closedNbrsIn G V st.R := by
    have hZ_eq : Z = (st.F ∪ st.W) ∪ st.R := by
      ext z; simp only [Z, mem_union]; tauto
    rw [hZ_eq, closedNbrsIn_union_right]
  have hR_sub_V : st.R ⊆ V :=
    Subset.trans (Subset.trans Finset.subset_union_right Finset.subset_union_left) hinv.Z_sub
  -- For each `D ∈ comps`, bound `((D ∩ R) ∪ (rightNbrs G B (D ∩ R) \ clFW)).card`!
  have hcomp_contrib : ∀ D ∈ comps,
      ((D ∩ st.R) ∪ (rightNbrs G B (D ∩ st.R) \ clFW)).card ≤
        k * (D ∩ st.R).card + (if D ∈ st.used then 1 else 0) := by
    intro D hD
    obtain ⟨hDne, hDC, hDconn, hDcl⟩ := hcomp_props D hD
    have htree := incComponent_tree_bound G hk hDC hDne
      (fun x hx => hC_degB x (hDC hx)) hDconn hDcl
    by_cases hused : D ∈ st.used
    · -- Used component: `D` lost one center `x ∈ D` with `≥ k - 1` private neighbors disjoint from `N_B(D ∩ R)`!
      obtain ⟨x, hxD, hxNotR, hDerase, hpriv⟩ := hinv.used_removed D hused
      have hDR_eq : D ∩ st.R = D.erase x := by
        ext z; simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨hzD, hzR⟩ => ⟨fun h => hxNotR (h ▸ hzR), hzD⟩,
               fun ⟨hne, hzD⟩ => ⟨hzD, hDerase (Finset.mem_erase.mpr ⟨hne, hzD⟩)⟩⟩
      have hDR_card : (D ∩ st.R).card = D.card - 1 := by
        rw [hDR_eq, Finset.card_erase_of_mem hxD]
      -- Private neighbors of `x` lie in `rightNbrs G B D` and NOT in `rightNbrs G B (D ∩ R)`!
      have hpriv_sub : privateNbrs G C B x ⊆ rightNbrs G B D := by
        intro y hy
        have ⟨hyB, hny⟩ := Finset.mem_filter.mp hy
        have hx_in : x ∈ nbrsIn G C y := by rw [hny]; exact Finset.mem_singleton_self x
        exact Finset.mem_filter.mpr ⟨hyB, x, hxD, (mem_nbrsIn G).mp hx_in |>.2.symm⟩
      have hpriv_disj : Disjoint (privateNbrs G C B x) (rightNbrs G B (D ∩ st.R)) := by
        rw [Finset.disjoint_left]
        intro y hyP hyR
        have hny := (Finset.mem_filter.mp hyP).2
        obtain ⟨_, z, hzDR, hzy⟩ := Finset.mem_filter.mp hyR
        have hzC : z ∈ C := hDC (Finset.mem_inter.mp hzDR).1
        have hz_in : z ∈ nbrsIn G C y := (mem_nbrsIn G).mpr ⟨hzC, hzy.symm⟩
        rw [hny, Finset.mem_singleton] at hz_in
        exact hxNotR (hz_in ▸ (Finset.mem_inter.mp hzDR).2)
      have hrDR_sub : rightNbrs G B (D ∩ st.R) ⊆ rightNbrs G B D \ privateNbrs G C B x := by
        intro y hy
        refine Finset.mem_sdiff.mpr ⟨?_, Finset.disjoint_right.mp hpriv_disj hy⟩
        obtain ⟨hyB, z, hzDR, hzy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hyB, z, (Finset.mem_inter.mp hzDR).1, hzy⟩
      have hcard_rDR : (rightNbrs G B (D ∩ st.R) \ clFW).card ≤ (k - 1) * (D.card - 1) + 1 := by
        have h1 : (rightNbrs G B (D ∩ st.R) \ clFW).card ≤ (rightNbrs G B (D ∩ st.R)).card :=
          Finset.card_le_card Finset.sdiff_subset
        have h2 : (rightNbrs G B (D ∩ st.R)).card ≤ (rightNbrs G B D \ privateNbrs G C B x).card :=
          Finset.card_le_card hrDR_sub
        rw [Finset.card_sdiff_of_subset hpriv_sub] at h2
        have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨x, hxD⟩
        have hmul : (k - 1) * (D.card - 1) + (k - 1) = (k - 1) * D.card := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hDpos]
        have htb := htree.1
        change k - 1 ≤ (privateNbrs G C B x).card at hpriv
        change (rightNbrs G B (D ∩ st.R)).card ≤ (rightNbrs G B D).card - (privateNbrs G C B x).card at h2
        omega
      simp only [hused, ↓reduceIte]
      have hunion_le := Finset.card_union_le (D ∩ st.R) (rightNbrs G B (D ∩ st.R) \ clFW)
      have hkmul : (k - 1) * (D.card - 1) + (D.card - 1) = k * (D.card - 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [hDR_card] at hunion_le ⊢
      omega
    · -- Unused component: `D ⊆ R` so `D ∩ R = D`, and by `hnone`, EITHER `|N_B(D)| ≤ (k-1)|D|` OR `N_B(D)` hits `clFW`!
      have hDR : D ∩ st.R = D := Finset.inter_eq_left.mpr (hinv.unused_retained D hD hused)
      rw [hDR]
      simp only [hused, ↓reduceIte, add_zero]
      have hr_le : (rightNbrs G B D \ clFW).card ≤ (k - 1) * D.card := by
        by_cases heq : (rightNbrs G B D).card = (k - 1) * D.card + 1
        · have hnotdisj := hnone D hD hused heq
          rw [Finset.not_disjoint_iff] at hnotdisj
          obtain ⟨y, hy1, hy2⟩ := hnotdisj
          have hsub : rightNbrs G B D \ clFW ⊆ (rightNbrs G B D).erase y := by
            intro z hz
            rw [Finset.mem_sdiff] at hz
            exact Finset.mem_erase.mpr ⟨fun h => hz.2 (h ▸ hy2), hz.1⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hy1, heq] at hcard
          omega
        · have h1 := htree.1
          have h2 : (rightNbrs G B D \ clFW).card ≤ (rightNbrs G B D).card :=
            Finset.card_le_card Finset.sdiff_subset
          omega
      have hunion_le := Finset.card_union_le D (rightNbrs G B D \ clFW)
      have hkmul : (k - 1) * D.card + D.card = k * D.card := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      omega
  -- Sum over `D ∈ comps`! Note `comps.Nodup` follows from `hcomp_pw` + nonemptiness!
  have hcomps_nd : comps.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hcomp_pw
    intro D₁ D₂ hD₁ _ ⟨hdisj, _⟩ heq
    subst heq
    obtain ⟨c, hc⟩ := (hcomp_props D₁ hD₁).1
    exact Finset.disjoint_left.mp hdisj hc hc
  -- `cl(R) \ clFW ⊆ comps.toFinset.biUnion (fun D => (D ∩ R) ∪ (rightNbrs G B (D ∩ R) \ clFW))`
  have hclR_sub : closedNbrsIn G V st.R \ clFW ⊆
      comps.toFinset.biUnion (fun D => (D ∩ st.R) ∪ (rightNbrs G B (D ∩ st.R) \ clFW)) := by
    intro v hv
    have hv1 := (Finset.mem_sdiff.mp hv).1
    have hvNot := (Finset.mem_sdiff.mp hv).2
    have ⟨hvV, hvcl⟩ := Finset.mem_filter.mp hv1
    rw [Finset.mem_biUnion]
    rcases hvcl with hvR | ⟨x, hxR, hxv⟩
    · obtain ⟨D, hD, hvD⟩ := hcomp_cov v (hinv.R_sub_C hvR)
      exact ⟨D, List.mem_toFinset.mpr hD, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvD, hvR⟩)⟩
    · have hxC : x ∈ C := hinv.R_sub_C hxR
      have hxA : x ∈ A := by rw [hC_eq] at hxC; exact (Finset.mem_filter.mp hxC).1
      have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hvV, fun hvA => hindA x hxA v hvA hxv⟩
      obtain ⟨D, hD, hxD⟩ := hcomp_cov x hxC
      refine ⟨D, List.mem_toFinset.mpr hD, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hvNot⟩)⟩
      exact Finset.mem_filter.mpr ⟨hvB, x, Finset.mem_inter.mpr ⟨hxD, hxR⟩, hxv⟩
  -- Sum of `(D ∩ R).card` over `D ∈ comps.toFinset` equals `st.R.card`
  have hsum_R : ∑ D ∈ comps.toFinset, (D ∩ st.R).card = st.R.card := by
    have hpart : comps.toFinset.biUnion (fun D => D ∩ st.R) = st.R := by
      ext z
      simp only [mem_biUnion, List.mem_toFinset, mem_inter]
      constructor
      · rintro ⟨_, _, _, hzR⟩; exact hzR
      · intro hzR
        obtain ⟨D, hD, hzD⟩ := hcomp_cov z (hinv.R_sub_C hzR)
        exact ⟨D, hD, hzD, hzR⟩
    conv_rhs => rw [← hpart]
    exact (Finset.card_biUnion (s := comps.toFinset) (t := fun D => D ∩ st.R) (fun D₁ hD₁ D₂ hD₂ hne => by
      rw [Finset.mem_coe, List.mem_toFinset] at hD₁ hD₂
      have hdisj : Disjoint D₁ D₂ := by
        have hpw_sym : ∀ l : List (Finset (Fin N)),
            l.Pairwise (fun A₁ A₂ => Disjoint A₁ A₂ ∧ Disjoint (rightNbrs G B A₁) (rightNbrs G B A₂)) →
            ∀ A₁ ∈ l, ∀ A₂ ∈ l, A₁ ≠ A₂ → Disjoint A₁ A₂ := by
          intro l
          induction l with
          | nil => intro _ _ h; simp at h
          | cons hd tl ihl =>
            intro hpw A₁ h1 A₂ h2 hne'
            rw [List.pairwise_cons] at hpw
            rcases List.mem_cons.mp h1 with rfl | h1' <;>
              rcases List.mem_cons.mp h2 with rfl | h2'
            · exact absurd rfl hne'
            · exact (hpw.1 A₂ h2').1
            · exact (hpw.1 A₁ h1').1.symm
            · exact ihl hpw.2 A₁ h1' A₂ h2' hne'
        exact hpw_sym comps hcomp_pw D₁ hD₁ D₂ hD₂ hne
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj)).symm
  have hsum_used : ∑ D ∈ comps.toFinset, (if D ∈ st.used then 1 else 0) = st.used.length := by
    rw [← Finset.card_filter]
    have heq_f : comps.toFinset.filter (fun D => D ∈ st.used) = st.used.toFinset := by
      ext D; simp only [mem_filter, List.mem_toFinset]
      exact ⟨And.right, fun h => ⟨hinv.used_sub D h, h⟩⟩
    rw [heq_f, List.toFinset_card_of_nodup hinv.used_nodup]
  have hclR_diff_le : (closedNbrsIn G V st.R \ clFW).card ≤ k * st.R.card + st.used.length := by
    calc (closedNbrsIn G V st.R \ clFW).card
        ≤ (comps.toFinset.biUnion (fun D => (D ∩ st.R) ∪ (rightNbrs G B (D ∩ st.R) \ clFW))).card :=
          Finset.card_le_card hclR_sub
      _ ≤ ∑ D ∈ comps.toFinset, ((D ∩ st.R) ∪ (rightNbrs G B (D ∩ st.R) \ clFW)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ D ∈ comps.toFinset, (k * (D ∩ st.R).card + (if D ∈ st.used then 1 else 0)) :=
          Finset.sum_le_sum (fun D hD => hcomp_contrib D (List.mem_toFinset.mp hD))
      _ = k * (∑ D ∈ comps.toFinset, (D ∩ st.R).card) +
          ∑ D ∈ comps.toFinset, (if D ∈ st.used then 1 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = k * st.R.card + st.used.length := by rw [hsum_R, hsum_used]
  -- Combine: `|cl(Z)| ≤ |clFW| + |cl(R) \ clFW| ≤ k * |F| + (k - 1) * |W| + k * |R| + |used| ≤ k * |Z|`!
  have hZ_card : Z.card = st.F.card + st.R.card + st.W.card := by
    have hFRW : Disjoint (st.F ∪ st.R) st.W := Finset.disjoint_union_left.mpr ⟨hinv.disj_FW, hinv.disj_RW⟩
    rw [show Z = (st.F ∪ st.R) ∪ st.W from rfl, Finset.card_union_of_disjoint hFRW,
        Finset.card_union_of_disjoint hinv.disj_FR]
  have hclZ_le : (closedNbrsIn G V Z).card ≤ k * Z.card := by
    have hu : closedNbrsIn G V Z = clFW ∪ (closedNbrsIn G V st.R \ clFW) := by
      rw [hclZ_eq]; ext z; simp only [mem_union, mem_sdiff]; tauto
    have h1 := Finset.card_union_le clFW (closedNbrsIn G V st.R \ clFW)
    rw [← hu] at h1
    have husedW := hinv.used_le_W
    have hWmul : (k - 1) * st.W.card + st.W.card = k * st.W.card := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hZmul : k * Z.card = k * st.F.card + k * st.R.card + k * st.W.card := by
      rw [hZ_card]; ring
    omega
  -- Final contradiction: `k * s = |V| ≤ |cl(Z)| + |E| ≤ k * |Z| + |E| ≤ k * (|Z| + |E|) < k * s`!
  have hcovE := hinv.coverage_outside_pool G hOre hAV hdA hdB hC_eq hnoStep1
  have hV_split : (closedNbrsIn G V Z).card + (V \ closedNbrsIn G V Z).card = k * s := by
    rw [← hVcard]
    have hsub : closedNbrsIn G V Z ⊆ V := Finset.filter_subset _ V
    have hsd := Finset.card_sdiff_of_subset hsub
    have hle := Finset.card_le_card hsub
    omega
  have hE_ge : (V \ closedNbrsIn G V Z).card ≤ (st.P \ closedNbrsIn G V Z).card :=
    Finset.card_le_card hcovE
  have hE_le_kE : (st.P \ closedNbrsIn G V Z).card ≤ k * (st.P \ closedNbrsIn G V Z).card :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hsum_lt : k * (Z.card + (st.P \ closedNbrsIn G V Z).card) < k * s :=
    Nat.mul_lt_mul_of_pos_left hnoStep2 (by omega)
  rw [Nat.mul_add] at hsum_lt
  omega

/-- Phase 2 invariant and specification (**Lemmas 4.6, 4.7**). -/
lemma shortPhase2Loop_spec {V : Finset (Fin N)} {F R P : Finset (Fin N)}
    {groups : List (ShortGroup N)} {s : ℕ}
    (_hFR_sub : F ∪ R ⊆ V) (hP_sub : P ⊆ V) (hP_ind : IsIndep G P)
    (_hdisj_P : Disjoint P (F ∪ R))
    (hP_no_FR : ∀ x ∈ P, ∀ y ∈ F ∪ R, ¬ G.Adj x y)
    (hacc : F.card + R.card + P.card + groups.length < s)
    (hg_valid : ∀ g ∈ groups,
      g.center ∉ F ∧ g.center ∉ R ∧ g.center ∉ P ∧
      g.Q ⊆ V ∧ g.backup ∈ g.Q ∧
      nbrsIn G V g.backup = insert g.center (g.Q.erase g.backup) ∧
      Disjoint g.Q (F ∪ R ∪ P) ∧
      (∀ g' ∈ groups, g'.center ∉ g.Q))
    (hg_disj : groups.Pairwise (fun g₁ g₂ => Disjoint g₁.Q g₂.Q)) :
    ∀ (fuel : ℕ) (Z : Finset (Fin N)) (st : ℕ),
      (P \ Z).card ≤ fuel →
      Z ⊆ V → IsIndep G Z → Z.card = s →
      F ∪ R ⊆ Z →
      (∀ g ∈ groups, (g.Q ∩ Z).Nonempty) →
      (∀ g ∈ groups, g.center ∉ Z) →
      let (Z', st') := shortPhase2Loop G F R P groups fuel Z st
      Z' ⊆ V ∧ IsIndep G Z' ∧ Z'.card = s ∧
      F ∪ R ⊆ Z' ∧
      (∀ g ∈ groups, (g.Q ∩ Z').Nonempty) ∧
      (∀ x ∈ P \ Z', 2 ≤ degIn G Z' x) ∧
      st' ≤ st + 2 * (P \ Z).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro Z st hfuel hZV hZind hZcard hFRZ hgrep _
    have hPZ_empty : P \ Z = ∅ := Finset.card_eq_zero.mp (by omega)
    dsimp only [shortPhase2Loop]
    refine ⟨hZV, hZind, hZcard, hFRZ, hgrep, fun x hx => by simp [hPZ_empty] at hx, by omega⟩
  | succ fuel ih =>
    intro Z st hfuel hZV hZind hZcard hFRZ hgrep hgc_not
    dsimp only [shortPhase2Loop]
    cases hcand : ((P \ Z).filter (fun x => degIn G Z x ≤ 1)).sort (· ≤ ·) with
    | nil =>
      dsimp only
      refine ⟨hZV, hZind, hZcard, hFRZ, hgrep, ?_, Nat.le_add_right _ _⟩
      intro x hx
      by_contra hle1
      have hmem : x ∈ ((P \ Z).filter (fun x => degIn G Z x ≤ 1)).sort (· ≤ ·) :=
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hx, by omega⟩)
      simp [hcand] at hmem
    | cons x rest =>
      dsimp only
      have hxF : x ∈ (P \ Z).filter (fun x => degIn G Z x ≤ 1) :=
        (Finset.mem_sort (· ≤ ·)).mp (by simp [hcand])
      have hxPZ : x ∈ P \ Z := (Finset.mem_filter.mp hxF).1
      have hxP : x ∈ P := (Finset.mem_sdiff.mp hxPZ).1
      have hxNotZ : x ∉ Z := (Finset.mem_sdiff.mp hxPZ).2
      have hdxZ : degIn G Z x ≤ 1 := (Finset.mem_filter.mp hxF).2
      -- Step 1: obtain the removed vertex `u ∈ Z \ (F ∪ R ∪ P)` such that `Z1 = insert x (Z.erase u)`
      have hstep1 : ∃ u,
          (match (nbrsIn G Z x).sort (· ≤ ·) with
           | u :: _ => insert x (Z.erase u)
           | [] => match findSpare Z F R P groups with
                   | some u => insert x (Z.erase u)
                   | none => Z) = insert x (Z.erase u) ∧
          u ∈ Z ∧ u ∉ F ∧ u ∉ R ∧ u ∉ P ∧
          (∀ z ∈ Z.erase u, ¬ G.Adj x z) := by
        cases hnbr : (nbrsIn G Z x).sort (· ≤ ·) with
        | cons u us =>
          have huN : u ∈ nbrsIn G Z x := (Finset.mem_sort (· ≤ ·)).mp (by simp [hnbr])
          have ⟨huZ, hxu⟩ := (mem_nbrsIn G).mp huN
          have hu_notFR : u ∉ F ∪ R := fun h => hP_no_FR x hxP u h hxu
          have hu_notP : u ∉ P := fun h => hP_ind x hxP u h hxu
          have hno_other : ∀ z ∈ Z.erase u, ¬ G.Adj x z := by
            intro z hz hxz
            have hne : z ≠ u := (Finset.mem_erase.mp hz).1
            have hzN : z ∈ nbrsIn G Z x := (mem_nbrsIn G).mpr ⟨(Finset.mem_erase.mp hz).2, hxz⟩
            have hsub : ({u, z} : Finset (Fin N)) ⊆ nbrsIn G Z x :=
              Finset.insert_subset huN (Finset.singleton_subset_iff.mpr hzN)
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair hne.symm] at hcard
            unfold degIn at hdxZ; omega
          exact ⟨u, rfl, huZ, fun h => hu_notFR (Finset.mem_union_left _ h),
                 fun h => hu_notFR (Finset.mem_union_right _ h), hu_notP, hno_other⟩
        | nil =>
          have hno_nbr : ∀ z ∈ Z, ¬ G.Adj x z := by
            intro z hz hxz
            have : z ∈ (nbrsIn G Z x).sort (· ≤ ·) :=
              (Finset.mem_sort (· ≤ ·)).mpr ((mem_nbrsIn G).mpr ⟨hz, hxz⟩)
            simp [hnbr] at this
          obtain ⟨u, hsp, huZ, huF, huR, huP, _⟩ :=
            findSpare_spec (Z := Z) (F := F) (R := R) (P := P) (groups := groups) (by omega)
          exact ⟨u, by rw [hsp], huZ, huF, huR, huP,
                 fun z hz => hno_nbr z (Finset.mem_of_mem_erase hz)⟩
      obtain ⟨u, hZ1_eq, huZ, huF, huR, huP, hno_x⟩ := hstep1
      change let Z1 := match (nbrsIn G Z x).sort (· ≤ ·) with
        | u :: _ => insert x (Z.erase u)
        | [] => match findSpare Z F R P groups with
                | some u => insert x (Z.erase u)
                | none => Z
        _
      rw [hZ1_eq]
      dsimp only
      set Z1 := insert x (Z.erase u)
      have hx_not_erase : x ∉ Z.erase u := fun h => hxNotZ (Finset.mem_of_mem_erase h)
      have hZ1_sub : Z1 ⊆ V := Finset.insert_subset (hP_sub hxP) (Subset.trans (Finset.erase_subset u Z) hZV)
      have hZ1_card : Z1.card = s := by
        rw [Finset.card_insert_of_notMem hx_not_erase, Finset.card_erase_of_mem huZ, hZcard]
        have : 1 ≤ s := by omega
        omega
      have hZ1_ind : IsIndep G Z1 := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact G.loopless.irrefl _ hab
        · exact hno_x b hb' hab
        · exact hno_x a ha' hab.symm
        · exact hZind a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hab
      have hFR_Z1 : F ∪ R ⊆ Z1 := fun z hz => by
        have hzu : z ≠ u := fun h => by
          rw [h] at hz; rcases Finset.mem_union.mp hz with h1 | h2
          · exact huF h1
          · exact huR h2
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu, hFRZ hz⟩)
      have hgc_not1 : ∀ g ∈ groups, g.center ∉ Z1 := fun g hg hmem => by
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact (hg_valid g hg).2.2.1 (h1 ▸ hxP)
        · exact hgc_not g hg (Finset.mem_of_mem_erase h2)
      have hPZ1_card : (P \ Z1).card + 1 = (P \ Z).card := by
        have heq : P \ Z1 = (P \ Z).erase x := by
          ext z; simp only [Z1, mem_sdiff, mem_erase, mem_insert]
          constructor
          · rintro ⟨hzP, hnot⟩
            refine ⟨fun hzx => hnot (Or.inl hzx), hzP, fun hzZ => ?_⟩
            have hzu : z ≠ u := fun h => huP (h ▸ hzP)
            exact hnot (Or.inr ⟨hzu, hzZ⟩)
          · rintro ⟨hzx, hzP, hzNotZ⟩
            exact ⟨hzP, fun h => h.elim hzx (fun h2 => hzNotZ h2.2)⟩
        rw [heq, Finset.card_erase_of_mem hxPZ]
        have hpos : 1 ≤ (P \ Z).card := Finset.card_pos.mpr ⟨x, hxPZ⟩
        omega
      -- Check if any group became empty
      cases hgf : groups.find? (fun g => decide (Disjoint g.Q Z1)) with
      | none =>
        have hgrep1 : ∀ g ∈ groups, (g.Q ∩ Z1).Nonempty := by
          intro g hg
          have hnd := List.find?_eq_none.mp hgf g hg
          simp only [decide_eq_true_eq, Finset.not_disjoint_iff] at hnd
          obtain ⟨w, hwQ, hwZ1⟩ := hnd
          exact ⟨w, Finset.mem_inter.mpr ⟨hwQ, hwZ1⟩⟩
        have hrec := ih Z1 (st + 1) (by omega) hZ1_sub hZ1_ind hZ1_card hFR_Z1 hgrep1 hgc_not1
        cases hloop : shortPhase2Loop G F R P groups fuel Z1 (st + 1) with
        | mk Z' st' =>
          rw [hloop] at hrec
          dsimp only
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, by omega⟩
      | some g =>
        have hg_mem : g ∈ groups := List.mem_of_find?_eq_some hgf
        have hg_empty : Disjoint g.Q Z1 := by simpa using List.find?_some hgf
        -- Every OTHER group `g' ≠ g` still has a representative in `Z1` (since only `u` left `Z`,
        -- and `u ∈ g.Q`, while groups are pairwise disjoint)!
        have hu_in_gQ : u ∈ g.Q := by
          obtain ⟨w, hw⟩ := hgrep g hg_mem
          rw [Finset.mem_inter] at hw
          by_contra hu_not
          have hwu : w ≠ u := fun h => hu_not (h ▸ hw.1)
          have hwZ1 : w ∈ Z1 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, hw.2⟩)
          exact Finset.disjoint_left.mp hg_empty hw.1 hwZ1
        have hother_rep : ∀ g' ∈ groups, g' ≠ g → (g'.Q ∩ Z1).Nonempty := by
          intro g' hg' hne
          -- Extract `Disjoint g'.Q g.Q` from `hg_disj`
          have hdisj_gg' : Disjoint g.Q g'.Q := by
            have hpw : ∀ l : List (ShortGroup N),
                l.Pairwise (fun a b => Disjoint a.Q b.Q) →
                ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Disjoint a.Q b.Q := by
              intro l
              induction l with
              | nil => intro _ _ h; simp at h
              | cons hd tl ihl =>
                intro hp a ha b hb hab
                rw [List.pairwise_cons] at hp
                rcases List.mem_cons.mp ha with rfl | ha' <;>
                  rcases List.mem_cons.mp hb with rfl | hb'
                · exact absurd rfl hab
                · exact hp.1 b hb'
                · exact (hp.1 a ha').symm
                · exact ihl hp.2 a ha' b hb' hab
            exact hpw groups hg_disj g hg_mem g' hg' hne.symm
          obtain ⟨w, hw⟩ := hgrep g' hg'
          rw [Finset.mem_inter] at hw
          have hwu : w ≠ u := fun h => Finset.disjoint_left.mp hdisj_gg' hu_in_gQ (h ▸ hw.1)
          exact ⟨w, Finset.mem_inter.mpr ⟨hw.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, hw.2⟩)⟩⟩
        obtain ⟨v, hsp2, hvZ1, hvF, hvR, hvP, hvNotRep⟩ :=
          findSpare_spec (Z := Z1) (F := F) (R := R) (P := P) (groups := groups) (by omega)
        rw [hsp2]
        set Z2 := insert g.backup (Z1.erase v)
        obtain ⟨hgcF, hgcR, hgcP, hgQV, hgbQ, hgbN, hgQdisj, hgNoCenters⟩ := hg_valid g hg_mem
        have hgb_notZ1 : g.backup ∉ Z1 := Finset.disjoint_left.mp hg_empty hgbQ
        have hgb_not_erase : g.backup ∉ Z1.erase v := fun h => hgb_notZ1 (Finset.mem_of_mem_erase h)
        have hgb_no_Z1 : ∀ z ∈ Z1, ¬ G.Adj g.backup z := by
          intro z hz hadj
          have hzN : z ∈ nbrsIn G V g.backup := (mem_nbrsIn G).mpr ⟨hZ1_sub hz, hadj⟩
          rw [hgbN] at hzN
          rcases Finset.mem_insert.mp hzN with rfl | hzQ
          · exact hgc_not1 g hg_mem hz
          · exact Finset.disjoint_left.mp hg_empty (Finset.mem_of_mem_erase hzQ) hz
        have hZ2_sub : Z2 ⊆ V :=
          Finset.insert_subset (hgQV hgbQ) (Subset.trans (Finset.erase_subset v Z1) hZ1_sub)
        have hZ2_card : Z2.card = s := by
          rw [Finset.card_insert_of_notMem hgb_not_erase, Finset.card_erase_of_mem hvZ1, hZ1_card]
          omega
        have hZ2_ind : IsIndep G Z2 := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact G.loopless.irrefl _ hab
          · exact hgb_no_Z1 b (Finset.mem_of_mem_erase hb') hab
          · exact hgb_no_Z1 a (Finset.mem_of_mem_erase ha') hab.symm
          · exact hZ1_ind a (Finset.mem_of_mem_erase ha') b (Finset.mem_of_mem_erase hb') hab
        have hFR_Z2 : F ∪ R ⊆ Z2 := fun z hz => by
          have hzv : z ≠ v := fun h => by
            rw [h] at hz; rcases Finset.mem_union.mp hz with h1 | h2
            · exact hvF h1
            · exact hvR h2
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv, hFR_Z1 hz⟩)
        have hgrep2 : ∀ g' ∈ groups, (g'.Q ∩ Z2).Nonempty := by
          intro g' hg'
          by_cases heq : g' = g
          · subst heq
            exact ⟨g'.backup, Finset.mem_inter.mpr ⟨hgbQ, Finset.mem_insert_self _ _⟩⟩
          · obtain ⟨r, hr, hr_rep⟩ := groupReps_mem_of_nonempty hg' (hother_rep g' hg' heq)
            rw [Finset.mem_inter] at hr
            have hrv : r ≠ v := fun h => hvNotRep (h ▸ hr_rep)
            exact ⟨r, Finset.mem_inter.mpr ⟨hr.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrv, hr.2⟩)⟩⟩
        have hgc_not2 : ∀ g' ∈ groups, g'.center ∉ Z2 := fun g' hg' hmem => by
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact hgNoCenters g' hg' (h1 ▸ hgbQ)
          · exact hgc_not1 g' hg' (Finset.mem_of_mem_erase h2)
        have hPZ2_sub : P \ Z2 ⊆ P \ Z1 := by
          intro z hz
          have ⟨hzP, hzNotZ2⟩ := Finset.mem_sdiff.mp hz
          refine Finset.mem_sdiff.mpr ⟨hzP, fun hzZ1 => ?_⟩
          have hzv : z ≠ v := fun h => hvP (h ▸ hzP)
          exact hzNotZ2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv, hzZ1⟩))
        have hPZ2_le : (P \ Z2).card ≤ (P \ Z1).card := Finset.card_le_card hPZ2_sub
        have hrec := ih Z2 (st + 2) (by omega) hZ2_sub hZ2_ind hZ2_card hFR_Z2 hgrep2 hgc_not2
        cases hloop : shortPhase2Loop G F R P groups fuel Z2 (st + 2) with
        | mk Z' st' =>
          rw [hloop] at hrec
          have hloop' : shortPhase2Loop G F R P groups fuel (insert g.backup (Z1.erase v)) (st + 2) = (Z', st') := hloop
          dsimp only
          rw [hloop']
          dsimp only
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, by omega⟩

/-- **Lemma 4.4 (`lem:private`)** + non-clique guarantee (`lem:peel`) for the private neighborhood
`Q = privateNbrs G C B x` of an untouched tree center `x ∈ D`. -/
lemma privateNbrs_opening_props {V A C D : Finset (Fin N)} {k s : ℕ} {x : Fin N}
    {comps : List (Finset (Fin N))} {st : ShortP1State N}
    (hk : 2 ≤ k) (hOre : HasStrictOreOn G V k) (hAV : A ⊆ V)
    (hdA : ∀ a ∈ A, k - 1 ≤ degIn G V a)
    (hdB : ∀ y ∈ V \ A, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2)
    (hnoRule3 : ∀ c ∈ A, degIn G V c = k →
      ∀ y ∈ V \ A, ∀ z ∈ V \ A, y ≠ z → ¬ G.Adj y z →
        degIn G V y = k - 1 → degIn G V z = k - 1 →
        nbrsIn G A y = {c} → nbrsIn G A z = {c} → False)
    (hnoPendant : ∀ Q0 a0, ¬ IsPendantClique G V Q0 a0 k)
    (hC_eq : C = A.filter (fun a => degIn G V a = k))
    (hinv : ShortP1Inv G V A C k s comps st)
    (hDC : D ⊆ C) (hxD : x ∈ D)
    (hdisj_clFW : Disjoint (rightNbrs G (V \ A) D) (closedNbrsIn G V (st.F ∪ st.W)))
    (hQ_ge : k - 1 ≤ (privateNbrs G C (V \ A) x).card) :
    let Q := privateNbrs G C (V \ A) x
    let Qstar := Q.filter (fun y => degIn G V y = k - 1)
    (Q ⊆ V \ A) ∧
    (Q ⊆ rightNbrs G (V \ A) D) ∧
    (∀ y ∈ Q, G.Adj x y) ∧
    (∀ y ∈ Q, degIn G V y ≤ k - 1) ∧
    (∀ y ∈ Q, y ∉ st.F ∪ st.R ∪ st.W) ∧
    (∀ y ∈ Q, ∀ z ∈ st.F ∪ st.R.erase x ∪ st.W, ¬ G.Adj y z) ∧
    (∀ y ∈ Qstar, nbrsIn G A y = {x}) ∧
    (∀ a ∈ Qstar, ∀ b ∈ Qstar, a ≠ b → G.Adj a b) ∧
    (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ ¬ G.Adj a b) := by
  set B := V \ A
  set Q := privateNbrs G C B x
  set Qstar := Q.filter (fun y => degIn G V y = k - 1)
  have hxC : x ∈ C := hDC hxD
  have hxA : x ∈ A := by rw [hC_eq] at hxC; exact (Finset.mem_filter.mp hxC).1
  have hdx : degIn G V x = k := by rw [hC_eq] at hxC; exact (Finset.mem_filter.mp hxC).2
  have hQB : Q ⊆ B := Finset.filter_subset _ B
  have hQ_adj : ∀ y ∈ Q, G.Adj x y := by
    intro y hy
    have hny := (Finset.mem_filter.mp hy).2
    have hx_in : x ∈ nbrsIn G C y := by rw [hny]; exact Finset.mem_singleton_self x
    exact ((mem_nbrsIn G).mp hx_in).2.symm
  have hQ_rD : Q ⊆ rightNbrs G B D := fun y hy =>
    Finset.mem_filter.mpr ⟨hQB hy, x, hxD, hQ_adj y hy⟩
  obtain ⟨hB1, hBk, _⟩ := shortstop_B_degrees G hOre hAV hdA hdB
  have hQ_deg : ∀ y ∈ Q, degIn G V y ≤ k - 1 := by
    intro y hy
    by_contra hgt
    have hyB : y ∈ B := hQB hy
    have hle := (hB1 y hyB (by omega)).2
    have hdy_k : degIn G V y = k := by omega
    have hx_nbr : x ∈ nbrsIn G A y := (mem_nbrsIn G).mpr ⟨hxA, (hQ_adj y hy).symm⟩
    have := hBk y hyB hdy_k x hx_nbr
    omega
  have hQ_notZ : ∀ y ∈ Q, y ∉ st.F ∪ st.R ∪ st.W := by
    intro y hy hmem
    have hyV : y ∈ V := Finset.sdiff_subset (hQB hy)
    rcases Finset.mem_union.mp hmem with hFR | hW
    · rcases Finset.mem_union.mp hFR with hF | hR
      · exact Finset.disjoint_left.mp hdisj_clFW (hQ_rD hy)
          (Finset.mem_filter.mpr ⟨hyV, Or.inl (Finset.mem_union_left _ hF)⟩)
      · have hyC : y ∈ C := hinv.R_sub_C hR
        have hyA : y ∈ A := by rw [hC_eq] at hyC; exact (Finset.mem_filter.mp hyC).1
        exact (Finset.mem_sdiff.mp (hQB hy)).2 hyA
    · exact Finset.disjoint_left.mp hdisj_clFW (hQ_rD hy)
        (Finset.mem_filter.mpr ⟨hyV, Or.inl (Finset.mem_union_right _ hW)⟩)
  have hQ_nadj : ∀ y ∈ Q, ∀ z ∈ st.F ∪ st.R.erase x ∪ st.W, ¬ G.Adj y z := by
    intro y hy z hz hadj
    have hyV : y ∈ V := Finset.sdiff_subset (hQB hy)
    rcases Finset.mem_union.mp hz with hFR | hW
    · rcases Finset.mem_union.mp hFR with hF | hR
      · exact Finset.disjoint_left.mp hdisj_clFW (hQ_rD hy)
          (Finset.mem_filter.mpr ⟨hyV, Or.inr ⟨z, Finset.mem_union_left _ hF, hadj.symm⟩⟩)
      · have hzx : z ≠ x := (Finset.mem_erase.mp hR).1
        have hzC : z ∈ C := hinv.R_sub_C (Finset.mem_erase.mp hR).2
        have hny := (Finset.mem_filter.mp hy).2
        have hz_in : z ∈ nbrsIn G C y := (mem_nbrsIn G).mpr ⟨hzC, hadj⟩
        rw [hny, Finset.mem_singleton] at hz_in
        exact hzx hz_in
    · exact Finset.disjoint_left.mp hdisj_clFW (hQ_rD hy)
        (Finset.mem_filter.mpr ⟨hyV, Or.inr ⟨z, Finset.mem_union_right _ hW, hadj.symm⟩⟩)
  have hQstar_nbrA : ∀ y ∈ Qstar, nbrsIn G A y = {x} := by
    intro y hy
    have hyQ : y ∈ Q := (Finset.mem_filter.mp hy).1
    have hdy : degIn G V y = k - 1 := (Finset.mem_filter.mp hy).2
    have hyV : y ∈ V := Finset.sdiff_subset (hQB hyQ)
    ext a
    simp only [mem_nbrsIn, mem_singleton]
    constructor
    · rintro ⟨haA, hya⟩
      have hda := hdA a haA
      by_cases hL : degIn G V a = k - 1
      · exfalso
        have haF : a ∈ st.F := hinv.L_sub_F (Finset.mem_filter.mpr ⟨haA, hL⟩)
        exact Finset.disjoint_left.mp hdisj_clFW (hQ_rD hyQ)
          (Finset.mem_filter.mpr ⟨hyV, Or.inr ⟨a, Finset.mem_union_left _ haF, hya.symm⟩⟩)
      · by_cases hC : degIn G V a = k
        · have haC : a ∈ C := by rw [hC_eq]; exact Finset.mem_filter.mpr ⟨haA, hC⟩
          have hny := (Finset.mem_filter.mp hyQ).2
          have ha_in : a ∈ nbrsIn G C y := (mem_nbrsIn G).mpr ⟨haC, hya⟩
          rwa [hny, Finset.mem_singleton] at ha_in
        · exfalso
          have hsum := hOre y hyV a (hAV haA) hya
          omega
    · rintro rfl
      exact ⟨hxA, (hQ_adj y hyQ).symm⟩
  have hQstar_clique : ∀ a ∈ Qstar, ∀ b ∈ Qstar, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    by_contra hnadj
    exact hnoRule3 x hxA hdx a (hQB (Finset.mem_filter.mp ha).1) b (hQB (Finset.mem_filter.mp hb).1)
      hab hnadj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (hQstar_nbrA a ha) (hQstar_nbrA b hb)
  have hQ_notClique : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra hcl
    push Not at hcl
    -- If `Q` is a clique, then `insert x Q` is a pendant `K_k` with attachment `x`!
    have hxNotQ : x ∉ Q := fun h => (Finset.mem_sdiff.mp (hQB h)).2 hxA
    have hQ_eq : Q.card = k - 1 ∧ ∀ y ∈ Q, degIn G V y = k - 1 := by
      have hneQ : Q.Nonempty := Finset.card_pos.mp (by omega)
      have hall : ∀ y ∈ Q, Q.card ≤ degIn G V y := by
        intro y hy
        have hsub : insert x (Q.erase y) ⊆ nbrsIn G V y := by
          intro z hz
          rw [mem_nbrsIn]
          rcases Finset.mem_insert.mp hz with rfl | hzQ
          · exact ⟨hAV hxA, (hQ_adj y hy).symm⟩
          · exact ⟨Finset.sdiff_subset (hQB (Finset.mem_of_mem_erase hzQ)),
                   hcl y hy z (Finset.mem_of_mem_erase hzQ) (Ne.symm (Finset.mem_erase.mp hzQ).1)⟩
        have hcard := Finset.card_le_card hsub
        have hxNotE : x ∉ Q.erase y := fun h => hxNotQ (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hxNotE, Finset.card_erase_of_mem hy] at hcard
        unfold degIn; omega
      obtain ⟨y0, hy0⟩ := hneQ
      have h1 := hall y0 hy0
      have h2 := hQ_deg y0 hy0
      exact ⟨by omega, fun y hy => by have := hall y hy; have := hQ_deg y hy; omega⟩
    have hP : IsPendantClique G V (insert x Q) x k := {
      subset := Finset.insert_subset (hAV hxA) (Subset.trans hQB Finset.sdiff_subset)
      card_eq := by rw [Finset.card_insert_of_notMem hxNotQ, hQ_eq.1]; omega
      att_mem := Finset.mem_insert_self x Q
      isClique := fun a ha b hb hab => by
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · exact hQ_adj b hb'
        · exact (hQ_adj a ha').symm
        · exact hcl a ha' b hb' hab
      att_deg := hdx
      other_deg := fun u hu => by
        have huQ : u ∈ Q := by
          have := (Finset.mem_erase.mp hu).2
          rcases Finset.mem_insert.mp this with h1 | h2
          · exact absurd h1 (Finset.mem_erase.mp hu).1
          · exact h2
        exact hQ_eq.2 u huQ }
    exact hnoPendant (insert x Q) x hP
  exact ⟨hQB, hQ_rD, hQ_adj, hQ_deg, hQ_notZ, hQ_nadj, hQstar_nbrA, hQstar_clique, hQ_notClique⟩

/-- Postcondition returned by `shortPhase1Loop`. -/
structure ShortP1Post (V A C : Finset (Fin N)) (k s : ℕ)
    (comps : List (Finset (Fin N))) (res : Finset (Fin N) × ShortP1State N) : Prop where
  inv0 : ShortP1Inv G V A C k s comps { res.2 with steps := 0 }
  Z_sub : res.1 ⊆ V
  Z_indep : IsIndep G res.1
  Z_card : res.1.card = s
  FR_sub_Z : res.2.F ∪ res.2.R ⊆ res.1
  groups_rep : ∀ g ∈ res.2.groups, (g.Q ∩ res.1).Nonempty
  centers_not_Z : ∀ g ∈ res.2.groups, g.center ∉ res.1
  steps_le : res.2.steps ≤ s

/-- Helper: removing `x ∈ D` from `R` in an untouched component `D` preserves `B_km1_cov`
for every `v ∈ B` with `degIn G V v = k - 1` outside `Q = privateNbrs G C B x`. -/
lemma B_km1_cov_outside_Q {V A C D : Finset (Fin N)} {k s : ℕ} {x : Fin N}
    {comps : List (Finset (Fin N))} {st : ShortP1State N}
    (hC_eq : C = A.filter (fun a => degIn G V a = k))
    (hcomps_eq : comps = incComponents G C (V \ A))
    (hinv : ShortP1Inv G V A C k s comps st)
    (hD : D ∈ comps) (hunused : D ∉ st.used) (hxD : x ∈ D)
    {v : Fin N} (hvB : v ∈ V \ A) (hdv : degIn G V v = k - 1)
    (hvNotQ : v ∉ privateNbrs G C (V \ A) x) :
    v ∈ closedNbrsIn G V (st.F ∪ st.R.erase x) ∨ ∃ g ∈ st.groups, v ∈ g.Q := by
  have hcspec := incComponents_spec G C (V \ A)
  rw [← hcomps_eq] at hcspec
  obtain ⟨hcomp_props, _, _⟩ := hcspec
  obtain ⟨_, hDC, _, hDcl⟩ := hcomp_props D hD
  rcases hinv.B_km1_cov v hvB hdv with hFR | hgrp
  · left
    have hvV : v ∈ V := Finset.sdiff_subset hvB
    have ⟨_, hcl⟩ := Finset.mem_filter.mp hFR
    rcases hcl with hvFR | ⟨z, hzFR, hzv⟩
    · rcases Finset.mem_union.mp hvFR with hvF | hvR
      · exact Finset.mem_filter.mpr ⟨hvV, Or.inl (Finset.mem_union_left _ hvF)⟩
      · exfalso
        have hvC : v ∈ C := hinv.R_sub_C hvR
        rw [hC_eq] at hvC
        exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_filter.mp hvC).1
    · rcases Finset.mem_union.mp hzFR with hzF | hzR
      · exact Finset.mem_filter.mpr ⟨hvV, Or.inr ⟨z, Finset.mem_union_left _ hzF, hzv⟩⟩
      · by_cases hzx : z = x
        · rw [hzx] at hzv
          -- `v ∈ B` is adjacent to `x ∈ D`, yet `v ∉ privateNbrs G C B x`, so `v` has another neighbor `x' ∈ C`!
          have hx_in : x ∈ nbrsIn G C v := (mem_nbrsIn G).mpr ⟨hDC hxD, hzv.symm⟩
          have hne_sing : nbrsIn G C v ≠ {x} := fun h => hvNotQ (Finset.mem_filter.mpr ⟨hvB, h⟩)
          have hex : ∃ x' ∈ nbrsIn G C v, x' ≠ x := by
            by_contra hno; push Not at hno
            apply hne_sing; ext w
            simp only [mem_singleton]
            exact ⟨fun hw => hno w hw, fun hw => hw ▸ hx_in⟩
          obtain ⟨x', hx'_in, hx'_ne⟩ := hex
          have ⟨hx'C, hvx'⟩ := (mem_nbrsIn G).mp hx'_in
          have hx'D : x' ∈ D := hDcl x hxD x' hx'C ⟨v, hvB, hzv, hvx'.symm⟩
          have hx'R : x' ∈ st.R.erase x :=
            Finset.mem_erase.mpr ⟨hx'_ne, hinv.unused_retained D hD hunused hx'D⟩
          exact Finset.mem_filter.mpr ⟨hvV, Or.inr ⟨x', Finset.mem_union_right _ hx'R, hvx'.symm⟩⟩
        · exact Finset.mem_filter.mpr ⟨hvV, Or.inr ⟨z, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzx, hzR⟩), hzv⟩⟩
  · exact Or.inr hgrp

/-- Opening an untouched tree `(D, x)` in Step 3 preserves `ShortP1Inv` and increases `|Z|` by `1`. -/
lemma shortPhase1Step_tree_inv {V A C D : Finset (Fin N)} {k s : ℕ} {x : Fin N}
    {comps : List (Finset (Fin N))} {st : ShortP1State N}
    (hk : 2 ≤ k) (hOre : HasStrictOreOn G V k) (hAV : A ⊆ V) (hindA : IsIndep G A)
    (hdA : ∀ a ∈ A, k - 1 ≤ degIn G V a)
    (hdB : ∀ y ∈ V \ A, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2)
    (hnoRule3 : ∀ c ∈ A, degIn G V c = k →
      ∀ y ∈ V \ A, ∀ z ∈ V \ A, y ≠ z → ¬ G.Adj y z →
        degIn G V y = k - 1 → degIn G V z = k - 1 →
        nbrsIn G A y = {c} → nbrsIn G A z = {c} → False)
    (hnoPendant : ∀ Q0 a0, ¬ IsPendantClique G V Q0 a0 k)
    (hC_eq : C = A.filter (fun a => degIn G V a = k))
    (hcomps_eq : comps = incComponents G C (V \ A))
    (hinv : ShortP1Inv G V A C k s comps st)
    (_hZlt : (st.F ∪ st.R ∪ st.W).card < s)
    (hD : D ∈ comps) (hunused : D ∉ st.used)
    (hdisj_clFW : Disjoint (rightNbrs G (V \ A) D) (closedNbrsIn G V (st.F ∪ st.W)))
    (hxD : x ∈ D) (hQ_ge : k - 1 ≤ (privateNbrs G C (V \ A) x).card) :
    let Q := privateNbrs G C (V \ A) x
    let Qstar := Q.filter (fun y => degIn G V y = k - 1)
    ∃ y w flag,
      findNonadjPairIn G Q Qstar = some (y, w, flag) ∧
      (flag = true →
        let st' : ShortP1State N :=
          { F := insert y st.F, R := st.R.erase x, W := insert w st.W, P := st.P
            used := D :: st.used, groups := st.groups, steps := st.steps + 1 }
        ShortP1Inv G V A C k s comps st' ∧
        (st'.F ∪ st'.R ∪ st'.W).card = (st.F ∪ st.R ∪ st.W).card + 1) ∧
      (flag = false →
        match Qstar.sort (· ≤ ·) with
        | [] =>
          let st' : ShortP1State N :=
            { F := st.F, R := st.R.erase x, W := insert y (insert w st.W), P := insert x st.P
              used := D :: st.used, groups := st.groups, steps := st.steps + 1 }
          ShortP1Inv G V A C k s comps st' ∧
          (st'.F ∪ st'.R ∪ st'.W).card = (st.F ∪ st.R ∪ st.W).card + 1
        | ybak :: _ =>
          let st' : ShortP1State N :=
            { F := st.F, R := st.R.erase x, W := insert y (insert w st.W), P := st.P
              used := D :: st.used, groups := ⟨Q, ybak, x⟩ :: st.groups, steps := st.steps + 1 }
          ShortP1Inv G V A C k s comps st' ∧
          (st'.F ∪ st'.R ∪ st'.W).card = (st.F ∪ st.R ∪ st.W).card + 1) := by
  set B := V \ A
  set Q := privateNbrs G C B x
  set Qstar := Q.filter (fun y => degIn G V y = k - 1)
  have hcspec := incComponents_spec G C B
  rw [← hcomps_eq] at hcspec
  obtain ⟨hcomp_props, hcomp_pw, _⟩ := hcspec
  obtain ⟨_, hDC, _, _⟩ := hcomp_props D hD
  have hxC : x ∈ C := hDC hxD
  have hxA : x ∈ A := by rw [hC_eq] at hxC; exact (Finset.mem_filter.mp hxC).1
  have hdx : degIn G V x = k := by rw [hC_eq] at hxC; exact (Finset.mem_filter.mp hxC).2
  have hxR : x ∈ st.R := hinv.unused_retained D hD hunused hxD
  have hDsubR : D ⊆ st.R := hinv.unused_retained D hD hunused
  have hxNotF : x ∉ st.F := Finset.disjoint_right.mp hinv.disj_FR hxR
  have hxNotW : x ∉ st.W := Finset.disjoint_left.mp hinv.disj_RW hxR
  have hxNotP : x ∉ st.P := Finset.disjoint_right.mp hinv.disj_P_FR (Finset.mem_union_right _ hxR)
  obtain ⟨hQB, hQ_rD, hQ_adj, hQ_deg, hQ_notZ, hQ_nadj, hQstar_nbrA, hQstar_clique, hQ_notClique⟩ :=
    privateNbrs_opening_props G hk hOre hAV hdA hdB hnoRule3 hnoPendant hC_eq hinv hDC hxD hdisj_clFW hQ_ge
  obtain ⟨y, w, flag, hfind, hyQ, hwQ, hyw_ne, hyw_nadj, hflT, hflF⟩ :=
    findNonadjPairIn_spec G (Q := Q) (Qstar := Qstar) (Finset.filter_subset _ Q) hQ_notClique
  have hZ_card : (st.F ∪ st.R ∪ st.W).card = st.F.card + st.R.card + st.W.card := by
    have hFRW : Disjoint (st.F ∪ st.R) st.W := Finset.disjoint_union_left.mpr ⟨hinv.disj_FW, hinv.disj_RW⟩
    rw [Finset.card_union_of_disjoint hFRW, Finset.card_union_of_disjoint hinv.disj_FR]
  have hyNotF : y ∉ st.F := fun h => hQ_notZ y hyQ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hyNotR : y ∉ st.R := fun h => hQ_notZ y hyQ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hyNotW : y ∉ st.W := fun h => hQ_notZ y hyQ (Finset.mem_union_right _ h)
  have hwNotF : w ∉ st.F := fun h => hQ_notZ w hwQ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hwNotR : w ∉ st.R := fun h => hQ_notZ w hwQ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hwNotW : w ∉ st.W := fun h => hQ_notZ w hwQ (Finset.mem_union_right _ h)
  have hyV : y ∈ V := Finset.sdiff_subset (hQB hyQ)
  have hwV : w ∈ V := Finset.sdiff_subset (hQB hwQ)
  have hR_pos : 1 ≤ st.R.card := Finset.card_pos.mpr ⟨x, hxR⟩
  -- Shared `used_removed` preservation for any state with `R' = st.R.erase x`, `used' = D :: st.used`
  have hused_rem' : ∀ D' ∈ D :: st.used, ∃ x' ∈ D',
      x' ∉ st.R.erase x ∧ D'.erase x' ⊆ st.R.erase x ∧ k - 1 ≤ (privateNbrs G C B x').card := by
    intro D' hD'
    rcases List.mem_cons.mp hD' with rfl | hD'old
    · exact ⟨x, hxD, Finset.notMem_erase x st.R, Finset.erase_subset_erase x hDsubR, hQ_ge⟩
    · obtain ⟨x', hx'D', hx'NotR, hD'sub, hpriv'⟩ := hinv.used_removed D' hD'old
      have hx'ne : x' ≠ x := fun h => hx'NotR (h ▸ hxR)
      have hxNotD' : x ∉ D' := by
        intro hxD'
        have hD'mem := hinv.used_sub D' hD'old
        have hne_DD' : D ≠ D' := fun h => hunused (h ▸ hD'old)
        -- `D` and `D'` are distinct components in `comps`, so disjoint!
        have hdisj : Disjoint D D' := by
          have hpw : ∀ l : List (Finset (Fin N)),
              l.Pairwise (fun A₁ A₂ => Disjoint A₁ A₂ ∧ Disjoint (rightNbrs G B A₁) (rightNbrs G B A₂)) →
              ∀ A₁ ∈ l, ∀ A₂ ∈ l, A₁ ≠ A₂ → Disjoint A₁ A₂ := by
            intro l; induction l with
            | nil => intro _ _ h; simp at h
            | cons hd tl ihl =>
              intro hp A₁ h1 A₂ h2 hne
              rw [List.pairwise_cons] at hp
              rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
              · exact absurd rfl hne
              · exact (hp.1 A₂ h2').1
              · exact (hp.1 A₁ h1').1.symm
              · exact ihl hp.2 A₁ h1' A₂ h2' hne
          exact hpw comps hcomp_pw D hD D' hD'mem hne_DD'
        exact Finset.disjoint_left.mp hdisj hxD hxD'
      exact ⟨x', hx'D', fun h => hx'NotR (Finset.mem_of_mem_erase h),
             fun z hz => Finset.mem_erase.mpr ⟨fun h => hxNotD' (h ▸ Finset.mem_of_mem_erase hz), hD'sub hz⟩, hpriv'⟩
  have hunused_ret' : ∀ D' ∈ comps, D' ∉ D :: st.used → D' ⊆ st.R.erase x := by
    intro D' hD' hnot
    have hne : D' ≠ D := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot_old : D' ∉ st.used := fun h => hnot (List.mem_cons_of_mem D h)
    have hsubR := hinv.unused_retained D' hD' hnot_old
    have hxNotD' : x ∉ D' := by
      intro hxD'
      have hdisj : Disjoint D D' := by
        have hpw : ∀ l : List (Finset (Fin N)),
            l.Pairwise (fun A₁ A₂ => Disjoint A₁ A₂ ∧ Disjoint (rightNbrs G B A₁) (rightNbrs G B A₂)) →
            ∀ A₁ ∈ l, ∀ A₂ ∈ l, A₁ ≠ A₂ → Disjoint A₁ A₂ := by
          intro l; induction l with
          | nil => intro _ _ h; simp at h
          | cons hd tl ihl =>
            intro hp A₁ h1 A₂ h2 hne'
            rw [List.pairwise_cons] at hp
            rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
            · exact absurd rfl hne'
            · exact (hp.1 A₂ h2').1
            · exact (hp.1 A₁ h1').1.symm
            · exact ihl hp.2 A₁ h1' A₂ h2' hne'
        exact hpw comps hcomp_pw D hD D' hD' hne.symm
      exact Finset.disjoint_left.mp hdisj hxD hxD'
    exact fun z hz => Finset.mem_erase.mpr ⟨fun h => hxNotD' (h ▸ hz), hsubR hz⟩
  refine ⟨y, w, flag, hfind, ?_, ?_⟩
  · -- Case (i): `flag = true`, `y ∈ Qstar`, `w ∈ Q \ Qstar`
    intro hfl
    have hyQs : y ∈ Qstar := hflT hfl
    have hdy : degIn G V y = k - 1 := (Finset.mem_filter.mp hyQs).2
    have hwNotQs : w ∉ Qstar := fun hwQs => hyw_nadj (hQstar_clique y hyQs w hwQs hyw_ne)
    have hdw : degIn G V w ≤ k - 2 := by
      have h1 := hQ_deg w hwQ
      have h2 : degIn G V w ≠ k - 1 := fun h => hwNotQs (Finset.mem_filter.mpr ⟨hwQ, h⟩)
      omega
    set F' := insert y st.F
    set R' := st.R.erase x
    set W' := insert w st.W
    have hdisj_FR' : Disjoint F' R' :=
      Finset.disjoint_insert_left.mpr ⟨fun h => hyNotR (Finset.mem_of_mem_erase h),
        Disjoint.mono_right (Finset.erase_subset x st.R) hinv.disj_FR⟩
    have hdisj_FW' : Disjoint F' W' :=
      Finset.disjoint_insert_left.mpr ⟨fun h => (Finset.mem_insert.mp h).elim hyw_ne hyNotW,
        Finset.disjoint_insert_right.mpr ⟨hwNotF, hinv.disj_FW⟩⟩
    have hdisj_RW' : Disjoint R' W' :=
      Finset.disjoint_insert_right.mpr ⟨fun h => hwNotR (Finset.mem_of_mem_erase h),
        Disjoint.mono_left (Finset.erase_subset x st.R) hinv.disj_RW⟩
    have hZ'_card : (F' ∪ R' ∪ W').card = (st.F ∪ st.R ∪ st.W).card + 1 := by
      have hFRW' : Disjoint (F' ∪ R') W' := Finset.disjoint_union_left.mpr ⟨hdisj_FW', hdisj_RW'⟩
      rw [Finset.card_union_of_disjoint hFRW', Finset.card_union_of_disjoint hdisj_FR',
          Finset.card_insert_of_notMem hyNotF, Finset.card_erase_of_mem hxR,
          Finset.card_insert_of_notMem hwNotW, hZ_card]
      omega
    have hZ'_sub : F' ∪ R' ∪ W' ⊆ V := by
      intro z hz
      rcases Finset.mem_union.mp hz with hFR | hW
      · rcases Finset.mem_union.mp hFR with hF | hR
        · rcases Finset.mem_insert.mp hF with rfl | hF0
          · exact hyV
          · exact hinv.Z_sub (Finset.mem_union_left _ (Finset.mem_union_left _ hF0))
        · exact hinv.Z_sub (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_of_mem_erase hR)))
      · rcases Finset.mem_insert.mp hW with rfl | hW0
        · exact hwV
        · exact hinv.Z_sub (Finset.mem_union_right _ hW0)
    have hZ'_indep : IsIndep G (F' ∪ R' ∪ W') := by
      have hmem_split : ∀ z ∈ F' ∪ R' ∪ W',
          z = y ∨ z = w ∨ z ∈ st.F ∪ st.R.erase x ∪ st.W := by
        intro z hz
        rcases Finset.mem_union.mp hz with hFR | hW
        · rcases Finset.mem_union.mp hFR with hF | hR
          · rcases Finset.mem_insert.mp hF with rfl | hF0
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ hF0)))
          · exact Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hR)))
        · rcases Finset.mem_insert.mp hW with rfl | hW0
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Finset.mem_union_right _ hW0))
      have hsub_Z : st.F ∪ st.R.erase x ∪ st.W ⊆ st.F ∪ st.R ∪ st.W :=
        Finset.union_subset_union_left (Finset.union_subset_union_right (Finset.erase_subset x st.R))
      intro a ha b hb hab
      rcases hmem_split a ha with ha_y | ha_w | ha0 <;> rcases hmem_split b hb with hb_y | hb_w | hb0
      · rw [ha_y, hb_y] at hab; exact G.loopless.irrefl _ hab
      · rw [ha_y, hb_w] at hab; exact hyw_nadj hab
      · rw [ha_y] at hab; exact hQ_nadj y hyQ b hb0 hab
      · rw [ha_w, hb_y] at hab; exact hyw_nadj hab.symm
      · rw [ha_w, hb_w] at hab; exact G.loopless.irrefl _ hab
      · rw [ha_w] at hab; exact hQ_nadj w hwQ b hb0 hab
      · rw [hb_y] at hab; exact hQ_nadj y hyQ a ha0 hab.symm
      · rw [hb_w] at hab; exact hQ_nadj w hwQ a ha0 hab.symm
      · exact hinv.Z_indep a (hsub_Z ha0) b (hsub_Z hb0) hab
    refine ⟨{
      Z_sub := hZ'_sub, Z_indep := hZ'_indep, Z_le_s := by dsimp only; omega
      disj_FR := hdisj_FR', disj_FW := hdisj_FW', disj_RW := hdisj_RW'
      L_sub_F := Subset.trans hinv.L_sub_F (Finset.subset_insert y st.F)
      F_deg := fun z hz => (Finset.mem_insert.mp hz).elim (fun h => h ▸ hdy) (hinv.F_deg z)
      F_sub_L_or_priv := fun z hz => (Finset.mem_insert.mp hz).elim
        (fun h => Or.inr ⟨h ▸ hQB hyQ, x, Finset.mem_sdiff.mpr ⟨hxC, Finset.notMem_erase x st.R⟩,
          h ▸ (Finset.mem_filter.mp hyQ).2⟩)
        (fun hzF => (hinv.F_sub_L_or_priv z hzF).elim Or.inl
          (fun ⟨hzB, c, hc, hnc⟩ => Or.inr ⟨hzB, c, Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hc).1, fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_of_mem_erase h)⟩, hnc⟩))
      R_sub_C := Subset.trans (Finset.erase_subset x st.R) hinv.R_sub_C
      W_sub_B := Finset.insert_subset (hQB hwQ) hinv.W_sub_B
      W_deg := fun z hz => (Finset.mem_insert.mp hz).elim (fun h => h ▸ hdw) (hinv.W_deg z)
      P_sub_A := hinv.P_sub_A, H_sub_P := hinv.H_sub_P
      disj_P_FR := by
        rw [Finset.disjoint_right]
        intro z hz hP
        rcases Finset.mem_union.mp hz with hF | hR
        · rcases Finset.mem_insert.mp hF with rfl | hF0
          · exact (Finset.mem_sdiff.mp (hQB hyQ)).2 (hinv.P_sub_A hP)
          · exact Finset.disjoint_left.mp hinv.disj_P_FR hP (Finset.mem_union_left _ hF0)
        · exact Finset.disjoint_left.mp hinv.disj_P_FR hP (Finset.mem_union_right _ (Finset.mem_of_mem_erase hR))
      P_no_FR := fun p hp z hz hadj => by
        rcases Finset.mem_union.mp hz with hF | hR
        · rcases Finset.mem_insert.mp hF with hzy | hF0
          · rw [hzy] at hadj
            have hp_in : p ∈ nbrsIn G A y := (mem_nbrsIn G).mpr ⟨hinv.P_sub_A hp, hadj.symm⟩
            rw [hQstar_nbrA y hyQs, Finset.mem_singleton] at hp_in
            exact hxNotP (hp_in ▸ hp)
          · exact hinv.P_no_FR p hp z (Finset.mem_union_left _ hF0) hadj
        · exact hinv.P_no_FR p hp z (Finset.mem_union_right _ (Finset.mem_of_mem_erase hR)) hadj
      account := by
        dsimp only
        rw [Finset.card_insert_of_notMem hyNotF, Finset.card_erase_of_mem hxR]
        have := hinv.account; omega
      used_sub := fun D' hD' => (List.mem_cons.mp hD').elim (fun h => h ▸ hD) (hinv.used_sub D')
      used_nodup := List.nodup_cons.mpr ⟨hunused, hinv.used_nodup⟩
      used_le_W := by
        dsimp only
        rw [List.length_cons, Finset.card_insert_of_notMem hwNotW]
        have := hinv.used_le_W; omega
      used_removed := hused_rem'
      unused_retained := hunused_ret'
      groups_valid := fun g hg => by
        obtain ⟨hgcC, hgcR, hgcP, hgQ, hgbQ, hgbdeg, hgbN, hgrep, h1, h2, h3, h4, h5⟩ := hinv.groups_valid g hg
        refine ⟨hgcC, fun h => hgcR (Finset.mem_of_mem_erase h), hgcP, hgQ, hgbQ, hgbdeg, hgbN, ?_, h1, h2, h3, h4, ?_⟩
        · obtain ⟨z, hz⟩ := hgrep
          rw [Finset.mem_inter] at hz
          have hzx : z ≠ x := fun h => by
            have hxQ : x ∈ g.Q := h ▸ hz.1
            rw [hgQ] at hxQ
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxQ).1).2 hxA
          have hzZ' : z ∈ F' ∪ R' ∪ W' := by
            rcases Finset.mem_union.mp hz.2 with hFR | hW
            · rcases Finset.mem_union.mp hFR with hF | hR
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem hF))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzx, hR⟩))
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hW)
          exact ⟨z, Finset.mem_inter.mpr ⟨hz.1, hzZ'⟩⟩
        · refine Finset.disjoint_insert_right.mpr ⟨?_, h5⟩
          intro hy_gQ
          rw [hgQ] at hy_gQ
          have h1' := (Finset.mem_filter.mp hyQ).2
          have h2' := (Finset.mem_filter.mp hy_gQ).2
          have hx_eq : x = g.center := Finset.singleton_injective (h1'.symm.trans h2')
          exact hgcR (hx_eq ▸ hxR)
      groups_disj := hinv.groups_disj
      B_km1_cov := fun v hvB hdv => by
        by_cases hvQ : v ∈ Q
        · left
          have hvQs : v ∈ Qstar := Finset.mem_filter.mpr ⟨hvQ, hdv⟩
          have hvV : v ∈ V := Finset.sdiff_subset hvB
          by_cases hvy : v = y
          · exact Finset.mem_filter.mpr ⟨hvV, Or.inl (Finset.mem_union_left _ (hvy ▸ Finset.mem_insert_self y st.F))⟩
          · exact Finset.mem_filter.mpr ⟨hvV, Or.inr ⟨y, Finset.mem_union_left _ (Finset.mem_insert_self y st.F),
              hQstar_clique y hyQs v hvQs (Ne.symm hvy)⟩⟩
        · rcases B_km1_cov_outside_Q G hC_eq hcomps_eq hinv hD hunused hxD hvB hdv hvQ with hcl | hgrp
          · left; exact closedNbrsIn_mono_right G (Finset.union_subset_union_left (Finset.subset_insert y st.F)) hcl
          · exact Or.inr hgrp
      C_rem_cov := fun c hc => by
        have ⟨hcC, hcNotR'⟩ := Finset.mem_sdiff.mp hc
        by_cases hcx : c = x
        · subst hcx
          exact Or.inr (Or.inl (Finset.mem_filter.mpr
            ⟨hAV hxA, Or.inr ⟨y, Finset.mem_insert_self y st.F, (hQ_adj y hyQ).symm⟩⟩))
        · have hcNotR : c ∉ st.R := fun h => hcNotR' (Finset.mem_erase.mpr ⟨hcx, h⟩)
          rcases hinv.C_rem_cov c (Finset.mem_sdiff.mpr ⟨hcC, hcNotR⟩) with hP | hF | hgrp
          · exact Or.inl hP
          · exact Or.inr (Or.inl (closedNbrsIn_mono_right G (Finset.subset_insert y st.F) hF))
          · exact Or.inr (Or.inr hgrp)
      steps_le := by dsimp only; have := hinv.steps_le; omega }, hZ'_card⟩
  · -- Case (ii): `flag = false`, every `a ∈ Qstar` is adjacent to every other `b ∈ Q`!
    intro hfl
    have hall_qs := hflF hfl
    have hyNotQs : y ∉ Qstar := fun hyQs => hyw_nadj (hall_qs y hyQs w hwQ hyw_ne)
    have hwNotQs : w ∉ Qstar := fun hwQs => hyw_nadj (hall_qs w hwQs y hyQ hyw_ne.symm).symm
    have hdy : degIn G V y ≤ k - 2 := by
      have h1 := hQ_deg y hyQ
      have h2 : degIn G V y ≠ k - 1 := fun h => hyNotQs (Finset.mem_filter.mpr ⟨hyQ, h⟩)
      omega
    have hdw : degIn G V w ≤ k - 2 := by
      have h1 := hQ_deg w hwQ
      have h2 : degIn G V w ≠ k - 1 := fun h => hwNotQs (Finset.mem_filter.mpr ⟨hwQ, h⟩)
      omega
    set R' := st.R.erase x
    set W' := insert y (insert w st.W)
    have hdisj_FR' : Disjoint st.F R' := Disjoint.mono_right (Finset.erase_subset x st.R) hinv.disj_FR
    have hdisj_FW' : Disjoint st.F W' :=
      Finset.disjoint_insert_right.mpr ⟨hyNotF, Finset.disjoint_insert_right.mpr ⟨hwNotF, hinv.disj_FW⟩⟩
    have hdisj_RW' : Disjoint R' W' :=
      Finset.disjoint_insert_right.mpr ⟨fun h => hyNotR (Finset.mem_of_mem_erase h),
        Finset.disjoint_insert_right.mpr ⟨fun h => hwNotR (Finset.mem_of_mem_erase h),
          Disjoint.mono_left (Finset.erase_subset x st.R) hinv.disj_RW⟩⟩
    have hyNot_wW : y ∉ insert w st.W := fun h => (Finset.mem_insert.mp h).elim hyw_ne hyNotW
    have hZ'_card : (st.F ∪ R' ∪ W').card = (st.F ∪ st.R ∪ st.W).card + 1 := by
      have hFRW' : Disjoint (st.F ∪ R') W' := Finset.disjoint_union_left.mpr ⟨hdisj_FW', hdisj_RW'⟩
      rw [Finset.card_union_of_disjoint hFRW', Finset.card_union_of_disjoint hdisj_FR',
          Finset.card_erase_of_mem hxR, Finset.card_insert_of_notMem hyNot_wW,
          Finset.card_insert_of_notMem hwNotW, hZ_card]
      omega
    have hZ'_sub : st.F ∪ R' ∪ W' ⊆ V := by
      intro z hz
      rcases Finset.mem_union.mp hz with hFR | hW
      · rcases Finset.mem_union.mp hFR with hF | hR
        · exact hinv.Z_sub (Finset.mem_union_left _ (Finset.mem_union_left _ hF))
        · exact hinv.Z_sub (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_of_mem_erase hR)))
      · rcases Finset.mem_insert.mp hW with rfl | hW1
        · exact hyV
        · rcases Finset.mem_insert.mp hW1 with rfl | hW0
          · exact hwV
          · exact hinv.Z_sub (Finset.mem_union_right _ hW0)
    have hZ'_indep : IsIndep G (st.F ∪ R' ∪ W') := by
      have hmem_split : ∀ z ∈ st.F ∪ R' ∪ W',
          z = y ∨ z = w ∨ z ∈ st.F ∪ st.R.erase x ∪ st.W := by
        intro z hz
        rcases Finset.mem_union.mp hz with hFR | hW
        · exact Or.inr (Or.inr (Finset.mem_union_left _ hFR))
        · rcases Finset.mem_insert.mp hW with rfl | hW1
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hW1 with rfl | hW0
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Finset.mem_union_right _ hW0))
      have hsub_Z : st.F ∪ st.R.erase x ∪ st.W ⊆ st.F ∪ st.R ∪ st.W :=
        Finset.union_subset_union_left (Finset.union_subset_union_right (Finset.erase_subset x st.R))
      intro a ha b hb hab
      rcases hmem_split a ha with ha_y | ha_w | ha0 <;> rcases hmem_split b hb with hb_y | hb_w | hb0
      · rw [ha_y, hb_y] at hab; exact G.loopless.irrefl _ hab
      · rw [ha_y, hb_w] at hab; exact hyw_nadj hab
      · rw [ha_y] at hab; exact hQ_nadj y hyQ b hb0 hab
      · rw [ha_w, hb_y] at hab; exact hyw_nadj hab.symm
      · rw [ha_w, hb_w] at hab; exact G.loopless.irrefl _ hab
      · rw [ha_w] at hab; exact hQ_nadj w hwQ b hb0 hab
      · rw [hb_y] at hab; exact hQ_nadj y hyQ a ha0 hab.symm
      · rw [hb_w] at hab; exact hQ_nadj w hwQ a ha0 hab.symm
      · exact hinv.Z_indep a (hsub_Z ha0) b (hsub_Z hb0) hab
    have hW'_sub_B : W' ⊆ B := Finset.insert_subset (hQB hyQ) (Finset.insert_subset (hQB hwQ) hinv.W_sub_B)
    have hW'_deg : ∀ z ∈ W', degIn G V z ≤ k - 2 := fun z hz =>
      (Finset.mem_insert.mp hz).elim (fun h => h ▸ hdy)
        (fun h1 => (Finset.mem_insert.mp h1).elim (fun h => h ▸ hdw) (hinv.W_deg z))
    have hused_le_W' : (D :: st.used).length ≤ W'.card := by
      rw [List.length_cons, Finset.card_insert_of_notMem hyNot_wW, Finset.card_insert_of_notMem hwNotW]
      have := hinv.used_le_W; omega
    have hgrep_old : ∀ g ∈ st.groups, (g.Q ∩ (st.F ∪ R' ∪ W')).Nonempty := by
      intro g hg
      obtain ⟨_, _, _, hgQ, _, _, _, hgrep, _, _, _, _, _⟩ := hinv.groups_valid g hg
      obtain ⟨z, hz⟩ := hgrep
      rw [Finset.mem_inter] at hz
      have hzx : z ≠ x := fun h => by
        have hxQ : x ∈ g.Q := h ▸ hz.1
        rw [hgQ] at hxQ
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxQ).1).2 hxA
      have hzZ' : z ∈ st.F ∪ R' ∪ W' := by
        rcases Finset.mem_union.mp hz.2 with hFR | hW
        · rcases Finset.mem_union.mp hFR with hF | hR
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hF)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzx, hR⟩))
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hW))
      exact ⟨z, Finset.mem_inter.mpr ⟨hz.1, hzZ'⟩⟩
    cases hqs_sort : Qstar.sort (· ≤ ·) with
    | nil =>
      -- `Qstar = ∅`: add `x` to `P`!
      have hQstar_empty : Qstar = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have : z ∈ Qstar.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hz
        simp [hqs_sort] at this
      have hx_no_FR' : ∀ z ∈ st.F ∪ R', ¬ G.Adj x z := by
        intro z hz hadj
        rcases Finset.mem_union.mp hz with hF | hR
        · rcases hinv.F_sub_L_or_priv z hF with hzA | ⟨hzB, _⟩
          · exact hindA x hxA z hzA hadj
          · exact Finset.disjoint_left.mp hdisj_clFW
              (Finset.mem_filter.mpr ⟨hzB, x, hxD, hadj⟩)
              (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hzB, Or.inl (Finset.mem_union_left _ hF)⟩)
        · have hzC : z ∈ C := hinv.R_sub_C (Finset.mem_of_mem_erase hR)
          have hzA : z ∈ A := by rw [hC_eq] at hzC; exact (Finset.mem_filter.mp hzC).1
          exact hindA x hxA z hzA hadj
      refine ⟨{
        Z_sub := hZ'_sub, Z_indep := hZ'_indep, Z_le_s := by dsimp only; omega
        disj_FR := hdisj_FR', disj_FW := hdisj_FW', disj_RW := hdisj_RW'
        L_sub_F := hinv.L_sub_F, F_deg := hinv.F_deg
        F_sub_L_or_priv := fun z hzF => (hinv.F_sub_L_or_priv z hzF).elim Or.inl
          (fun ⟨hzB, c, hc, hnc⟩ => Or.inr ⟨hzB, c, Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hc).1, fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_of_mem_erase h)⟩, hnc⟩)
        R_sub_C := Subset.trans (Finset.erase_subset x st.R) hinv.R_sub_C
        W_sub_B := hW'_sub_B, W_deg := hW'_deg
        P_sub_A := Finset.insert_subset hxA hinv.P_sub_A
        H_sub_P := Subset.trans hinv.H_sub_P (Finset.subset_insert x st.P)
        disj_P_FR := Finset.disjoint_insert_left.mpr
          ⟨fun h => (Finset.mem_union.mp h).elim hxNotF (Finset.notMem_erase x st.R),
           Disjoint.mono_right (Finset.union_subset_union_right (Finset.erase_subset x st.R)) hinv.disj_P_FR⟩
        P_no_FR := fun p hp z hz hadj => (Finset.mem_insert.mp hp).elim
          (fun h => hx_no_FR' z hz (h ▸ hadj))
          (fun hp0 => hinv.P_no_FR p hp0 z
            (Finset.union_subset_union_right (Finset.erase_subset x st.R) hz) hadj)
        account := by
          dsimp only
          rw [Finset.card_erase_of_mem hxR, Finset.card_insert_of_notMem hxNotP]
          have := hinv.account; omega
        used_sub := fun D' hD' => (List.mem_cons.mp hD').elim (fun h => h ▸ hD) (hinv.used_sub D')
        used_nodup := List.nodup_cons.mpr ⟨hunused, hinv.used_nodup⟩
        used_le_W := hused_le_W', used_removed := hused_rem', unused_retained := hunused_ret'
        groups_valid := fun g hg => by
          obtain ⟨hgcC, hgcR, hgcP, hgQ, hgbQ, hgbdeg, hgbN, _, h1, h2, h3, h4, h5⟩ := hinv.groups_valid g hg
          have hgc_ne : g.center ≠ x := fun h => hgcR (h ▸ hxR)
          exact ⟨hgcC, fun h => hgcR (Finset.mem_of_mem_erase h),
                 fun h => (Finset.mem_insert.mp h).elim hgc_ne hgcP,
                 hgQ, hgbQ, hgbdeg, hgbN, hgrep_old g hg, h1, h2, h3, h4, h5⟩
        groups_disj := hinv.groups_disj
        B_km1_cov := fun v hvB hdv => by
          have hvNotQ : v ∉ Q := fun hvQ => by
            have : v ∈ Qstar := Finset.mem_filter.mpr ⟨hvQ, hdv⟩
            simp [hQstar_empty] at this
          exact B_km1_cov_outside_Q G hC_eq hcomps_eq hinv hD hunused hxD hvB hdv hvNotQ
        C_rem_cov := fun c hc => by
          have ⟨hcC, hcNotR'⟩ := Finset.mem_sdiff.mp hc
          by_cases hcx : c = x
          · exact Or.inl (hcx ▸ Finset.mem_insert_self x st.P)
          · have hcNotR : c ∉ st.R := fun h => hcNotR' (Finset.mem_erase.mpr ⟨hcx, h⟩)
            rcases hinv.C_rem_cov c (Finset.mem_sdiff.mpr ⟨hcC, hcNotR⟩) with hP | hF | hgrp
            · exact Or.inl (Finset.mem_insert_of_mem hP)
            · exact Or.inr (Or.inl hF)
            · exact Or.inr (Or.inr hgrp)
        steps_le := by dsimp only; have := hinv.steps_le; omega }, hZ'_card⟩
    | cons ybak rest =>
      -- `Qstar ≠ ∅`: record group `⟨Q, ybak, x⟩`!
      have hybak_qs : ybak ∈ Qstar := (Finset.mem_sort (· ≤ ·)).mp (by simp [hqs_sort])
      have hybak_Q : ybak ∈ Q := (Finset.mem_filter.mp hybak_qs).1
      have hybak_deg : degIn G V ybak = k - 1 := (Finset.mem_filter.mp hybak_qs).2
      -- Prove `nbrsIn G V ybak = insert x (Q.erase ybak)` (`eq:backup`)!
      have hbak_N : nbrsIn G V ybak = insert x (Q.erase ybak) := by
        have hxNotQ : x ∉ Q := fun h => (Finset.mem_sdiff.mp (hQB h)).2 hxA
        have hxNotE : x ∉ Q.erase ybak := fun h => hxNotQ (Finset.mem_of_mem_erase h)
        have hsub : insert x (Q.erase ybak) ⊆ nbrsIn G V ybak := by
          intro z hz
          rw [mem_nbrsIn]
          rcases Finset.mem_insert.mp hz with rfl | hzQ
          · exact ⟨hAV hxA, (hQ_adj ybak hybak_Q).symm⟩
          · exact ⟨Finset.sdiff_subset (hQB (Finset.mem_of_mem_erase hzQ)),
                   hall_qs ybak hybak_qs z (Finset.mem_of_mem_erase hzQ) (Ne.symm (Finset.mem_erase.mp hzQ).1)⟩
        have hcard_le : (nbrsIn G V ybak).card ≤ (insert x (Q.erase ybak)).card := by
          rw [Finset.card_insert_of_notMem hxNotE, Finset.card_erase_of_mem hybak_Q]
          change degIn G V ybak ≤ Q.card - 1 + 1
          omega
        exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
      have hgroups_disj' : (⟨Q, ybak, x⟩ :: st.groups).Pairwise (fun g₁ g₂ => Disjoint g₁.Q g₂.Q) := by
        rw [List.pairwise_cons]
        refine ⟨fun g hg => ?_, hinv.groups_disj⟩
        obtain ⟨_, hgcR, _, hgQ, _, _, _, _, _, _, _, _, _⟩ := hinv.groups_valid g hg
        rw [Finset.disjoint_left]
        intro z hzQ hzgQ
        rw [hgQ] at hzgQ
        have h1 := (Finset.mem_filter.mp hzQ).2
        have h2 := (Finset.mem_filter.mp hzgQ).2
        have heq : ({x} : Finset (Fin N)) = {g.center} := h1.symm.trans h2
        have hx_eq : x = g.center := Finset.singleton_injective heq
        exact hgcR (hx_eq ▸ hxR)
      refine ⟨{
        Z_sub := hZ'_sub, Z_indep := hZ'_indep, Z_le_s := by dsimp only; omega
        disj_FR := hdisj_FR', disj_FW := hdisj_FW', disj_RW := hdisj_RW'
        L_sub_F := hinv.L_sub_F, F_deg := hinv.F_deg
        F_sub_L_or_priv := fun z hzF => (hinv.F_sub_L_or_priv z hzF).elim Or.inl
          (fun ⟨hzB, c, hc, hnc⟩ => Or.inr ⟨hzB, c, Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hc).1, fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_of_mem_erase h)⟩, hnc⟩)
        R_sub_C := Subset.trans (Finset.erase_subset x st.R) hinv.R_sub_C
        W_sub_B := hW'_sub_B, W_deg := hW'_deg
        P_sub_A := hinv.P_sub_A, H_sub_P := hinv.H_sub_P
        disj_P_FR := Disjoint.mono_right (Finset.union_subset_union_right (Finset.erase_subset x st.R)) hinv.disj_P_FR
        P_no_FR := fun p hp z hz => hinv.P_no_FR p hp z (Finset.union_subset_union_right (Finset.erase_subset x st.R) hz)
        account := by
          dsimp only
          rw [Finset.card_erase_of_mem hxR, List.length_cons]
          have := hinv.account; omega
        used_sub := fun D' hD' => (List.mem_cons.mp hD').elim (fun h => h ▸ hD) (hinv.used_sub D')
        used_nodup := List.nodup_cons.mpr ⟨hunused, hinv.used_nodup⟩
        used_le_W := hused_le_W', used_removed := hused_rem', unused_retained := hunused_ret'
        groups_valid := fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hgold
          · refine ⟨hxC, Finset.notMem_erase x st.R, hxNotP, rfl, hybak_Q, hybak_deg, hbak_N,
                    ⟨y, Finset.mem_inter.mpr ⟨hyQ, Finset.mem_union_right _ (Finset.mem_insert_self y _)⟩⟩,
                    fun z hz _ => by
                      by_cases hzeq : z = ybak
                      · exact Or.inl hzeq
                      · exact Or.inr (hall_qs ybak hybak_qs z hz (Ne.symm hzeq)),
                    fun z hz => by
                      by_cases hzeq : z = ybak
                      · exact Or.inl hzeq
                      · exact Or.inr (hall_qs ybak hybak_qs z hz (Ne.symm hzeq)),
                    fun z₁ hz₁ z₂ hz₂ hd₁ hne => hall_qs z₁ (Finset.mem_filter.mpr ⟨hz₁, hd₁⟩) z₂ hz₂ hne,
                    hQ_adj,
                    by
                      rw [Finset.disjoint_left]
                      intro z hzQ hzF
                      exact hQ_notZ z hzQ (Finset.mem_union_left _ (Finset.mem_union_left _ hzF))⟩
          · obtain ⟨hgcC, hgcR, hgcP, hgQ, hgbQ, hgbdeg, hgbN, _, h1, h2, h3, h4, h5⟩ := hinv.groups_valid g hgold
            exact ⟨hgcC, fun h => hgcR (Finset.mem_of_mem_erase h), hgcP,
                   hgQ, hgbQ, hgbdeg, hgbN, hgrep_old g hgold, h1, h2, h3, h4, h5⟩
        groups_disj := hgroups_disj'
        B_km1_cov := fun v hvB hdv => by
          by_cases hvQ : v ∈ Q
          · exact Or.inr ⟨⟨Q, ybak, x⟩, List.mem_cons_self, hvQ⟩
          · rcases B_km1_cov_outside_Q G hC_eq hcomps_eq hinv hD hunused hxD hvB hdv hvQ with hcl | ⟨g, hg, hvg⟩
            · exact Or.inl hcl
            · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hvg⟩
        C_rem_cov := fun c hc => by
          have ⟨hcC, hcNotR'⟩ := Finset.mem_sdiff.mp hc
          by_cases hcx : c = x
          · exact Or.inr (Or.inr ⟨⟨Q, ybak, x⟩, List.mem_cons_self, hcx.symm⟩)
          · have hcNotR : c ∉ st.R := fun h => hcNotR' (Finset.mem_erase.mpr ⟨hcx, h⟩)
            rcases hinv.C_rem_cov c (Finset.mem_sdiff.mpr ⟨hcC, hcNotR⟩) with hP | hF | ⟨g, hg, hgc⟩
            · exact Or.inl hP
            · exact Or.inr (Or.inl hF)
            · exact Or.inr (Or.inr ⟨g, List.mem_cons_of_mem _ hg, hgc⟩)
        steps_le := by dsimp only; have := hinv.steps_le; omega }, hZ'_card⟩

/-- Specification of `shortPhase1Loop` (**Proposition 4.5**). -/
lemma shortPhase1Loop_spec {V A C : Finset (Fin N)} {k s : ℕ}
    {comps : List (Finset (Fin N))}
    (hk : 2 ≤ k) (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hAV : A ⊆ V) (hindA : IsIndep G A)
    (hdA : ∀ a ∈ A, k - 1 ≤ degIn G V a)
    (hdB : ∀ y ∈ V \ A, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2)
    (hnoRule3 : ∀ c ∈ A, degIn G V c = k →
      ∀ y ∈ V \ A, ∀ z ∈ V \ A, y ≠ z → ¬ G.Adj y z →
        degIn G V y = k - 1 → degIn G V z = k - 1 →
        nbrsIn G A y = {c} → nbrsIn G A z = {c} → False)
    (hnoPendant : ∀ Q0 a0, ¬ IsPendantClique G V Q0 a0 k)
    (hC_eq : C = A.filter (fun a => degIn G V a = k))
    (hcomps_eq : comps = incComponents G C (V \ A)) :
    ∀ (fuel : ℕ) (st : ShortP1State N),
      ShortP1Inv G V A C k s comps st →
      s - (st.F ∪ st.R ∪ st.W).card ≤ fuel →
      ShortP1Post G V A C k s comps (shortPhase1Loop G V A C k s comps fuel st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hfuel
    dsimp only [shortPhase1Loop]
    have hZeq : (st.F ∪ st.R ∪ st.W).card = s := by have := hinv.Z_le_s; omega
    have hsteps : st.steps ≤ s := by have := hinv.steps_le; omega
    refine {
      inv0 := { hinv with steps_le := Nat.zero_le _ }
      Z_sub := hinv.Z_sub, Z_indep := hinv.Z_indep, Z_card := hZeq
      FR_sub_Z := Finset.subset_union_left
      groups_rep := fun g hg => (hinv.groups_valid g hg).2.2.2.2.2.2.2.1
      centers_not_Z := fun g hg hmem => by
        obtain ⟨hgcC, hgcR, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv.groups_valid g hg
        have hgcA : g.center ∈ A := by rw [hC_eq] at hgcC; exact (Finset.mem_filter.mp hgcC).1
        have hgcdeg : degIn G V g.center = k := by rw [hC_eq] at hgcC; exact (Finset.mem_filter.mp hgcC).2
        rcases Finset.mem_union.mp hmem with hFR | hW
        · rcases Finset.mem_union.mp hFR with hF | hR
          · have := hinv.F_deg g.center hF; omega
          · exact hgcR hR
        · exact (Finset.mem_sdiff.mp (hinv.W_sub_B hW)).2 hgcA
      steps_le := hsteps }
  | succ fuel ih =>
    intro st hinv hfuel
    dsimp only [shortPhase1Loop]
    set Z := st.F ∪ st.R ∪ st.W
    by_cases hZge : s ≤ Z.card
    · simp only [hZge, ↓reduceIte]
      have hZle : Z.card ≤ s := hinv.Z_le_s
      have hZeq : Z.card = s := by omega
      have hstle : st.steps ≤ Z.card := hinv.steps_le
      have hsteps : st.steps ≤ s := by omega
      refine {
        inv0 := { hinv with steps_le := Nat.zero_le _ }
        Z_sub := hinv.Z_sub, Z_indep := hinv.Z_indep, Z_card := hZeq
        FR_sub_Z := Finset.subset_union_left
        groups_rep := fun g hg => (hinv.groups_valid g hg).2.2.2.2.2.2.2.1
        centers_not_Z := fun g hg hmem => by
          obtain ⟨hgcC, hgcR, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv.groups_valid g hg
          have hgcA : g.center ∈ A := by rw [hC_eq] at hgcC; exact (Finset.mem_filter.mp hgcC).1
          have hgcdeg : degIn G V g.center = k := by rw [hC_eq] at hgcC; exact (Finset.mem_filter.mp hgcC).2
          rcases Finset.mem_union.mp hmem with hFR | hW
          · rcases Finset.mem_union.mp hFR with hF | hR
            · have := hinv.F_deg g.center hF; omega
            · exact hgcR hR
          · exact (Finset.mem_sdiff.mp (hinv.W_sub_B hW)).2 hgcA
        steps_le := hsteps }
    · simp only [hZge, ↓reduceIte]
      have hZlt : Z.card < s := by omega
      set B := V \ A
      set clZ := closedNbrsIn G V Z
      -- Step 1: check `B \ clZ` for a vertex of degree ≤ `k - 2`
      cases hst1 : ((B \ clZ).filter (fun y => degIn G V y ≤ k - 2)).sort (· ≤ ·) with
      | cons y rest =>
        have hy_filt : y ∈ (B \ clZ).filter (fun y => degIn G V y ≤ k - 2) :=
          (Finset.mem_sort (· ≤ ·)).mp (by simp [hst1])
        have hy_sd := (Finset.mem_filter.mp hy_filt).1
        have hdy : degIn G V y ≤ k - 2 := (Finset.mem_filter.mp hy_filt).2
        have hyB : y ∈ B := (Finset.mem_sdiff.mp hy_sd).1
        have hyNotCl : y ∉ clZ := (Finset.mem_sdiff.mp hy_sd).2
        have hyV : y ∈ V := Finset.sdiff_subset hyB
        have hyNotZ : y ∉ Z := fun h => hyNotCl (Finset.mem_filter.mpr ⟨hyV, Or.inl h⟩)
        have hyNadj : ∀ z ∈ Z, ¬ G.Adj y z := fun z hz hadj =>
          hyNotCl (Finset.mem_filter.mpr ⟨hyV, Or.inr ⟨z, hz, hadj.symm⟩⟩)
        have hyNotF : y ∉ st.F := fun h => hyNotZ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hyNotR : y ∉ st.R := fun h => hyNotZ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hyNotW : y ∉ st.W := fun h => hyNotZ (Finset.mem_union_right _ h)
        have hZ'_eq : st.F ∪ st.R ∪ insert y st.W = insert y Z := by
          ext z; simp only [Z, mem_union, mem_insert]; tauto
        have hZ'_card : (st.F ∪ st.R ∪ insert y st.W).card = Z.card + 1 := by
          rw [hZ'_eq, Finset.card_insert_of_notMem hyNotZ]
        apply ih
        · refine {
            Z_sub := by rw [hZ'_eq]; exact Finset.insert_subset hyV hinv.Z_sub
            Z_indep := by
              rw [hZ'_eq]
              intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact G.loopless.irrefl _ hab
              · exact hyNadj b hb' hab
              · exact hyNadj a ha' hab.symm
              · exact hinv.Z_indep a ha' b hb' hab
            Z_le_s := by dsimp only; omega
            disj_FR := hinv.disj_FR
            disj_FW := Finset.disjoint_insert_right.mpr ⟨hyNotF, hinv.disj_FW⟩
            disj_RW := Finset.disjoint_insert_right.mpr ⟨hyNotR, hinv.disj_RW⟩
            L_sub_F := hinv.L_sub_F, F_deg := hinv.F_deg, F_sub_L_or_priv := hinv.F_sub_L_or_priv
            R_sub_C := hinv.R_sub_C
            W_sub_B := Finset.insert_subset hyB hinv.W_sub_B
            W_deg := fun z hz => (Finset.mem_insert.mp hz).elim (fun h => h ▸ hdy) (hinv.W_deg z)
            P_sub_A := hinv.P_sub_A, H_sub_P := hinv.H_sub_P
            disj_P_FR := hinv.disj_P_FR, P_no_FR := hinv.P_no_FR
            account := hinv.account
            used_sub := hinv.used_sub, used_nodup := hinv.used_nodup
            used_le_W := by dsimp only; rw [Finset.card_insert_of_notMem hyNotW]; have := hinv.used_le_W; omega
            used_removed := hinv.used_removed, unused_retained := hinv.unused_retained
            groups_valid := fun g hg => by
              obtain ⟨hgcC, hgcR, hgcP, hgQ, hgbQ, hgbdeg, hgbN, hgrep, h1, h2, h3, h4, h5⟩ := hinv.groups_valid g hg
              refine ⟨hgcC, hgcR, hgcP, hgQ, hgbQ, hgbdeg, hgbN, ?_, h1, h2, h3, h4, h5⟩
              obtain ⟨z, hz⟩ := hgrep
              rw [Finset.mem_inter] at hz
              exact ⟨z, Finset.mem_inter.mpr ⟨hz.1, by rw [hZ'_eq]; exact Finset.mem_insert_of_mem hz.2⟩⟩
            groups_disj := hinv.groups_disj
            B_km1_cov := hinv.B_km1_cov, C_rem_cov := hinv.C_rem_cov
            steps_le := by dsimp only; have hstle : st.steps ≤ Z.card := hinv.steps_le; omega }
        · dsimp only; omega
      | nil =>
        -- Step 1 unavailable!
        have hnoStep1 : ∀ y ∈ B \ clZ, ¬ degIn G V y ≤ k - 2 := by
          intro y hy hle
          have : y ∈ ((B \ clZ).filter (fun y => degIn G V y ≤ k - 2)).sort (· ≤ ·) :=
            (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hy, hle⟩)
          simp [hst1] at this
        set E := st.P \ clZ
        by_cases hst2 : s ≤ Z.card + E.card
        · -- Step 2 succeeds: fill `s - Z.card` vertices from `E = P \ clZ`!
          simp only [hst2, ↓reduceIte]
          set fill := shortTakeFirst E (s - Z.card)
          have hfill_sub : fill ⊆ E := shortTakeFirst_subset E (s - Z.card)
          have hfill_card : fill.card = s - Z.card := shortTakeFirst_card_of_le (by omega)
          have hfill_P : fill ⊆ st.P := Subset.trans hfill_sub Finset.sdiff_subset
          have hfill_A : fill ⊆ A := Subset.trans hfill_P hinv.P_sub_A
          have hfill_V : fill ⊆ V := Subset.trans hfill_A hAV
          have hfill_disjZ : Disjoint Z fill := by
            rw [Finset.disjoint_right]
            intro v hv hvZ
            exact (Finset.mem_sdiff.mp (hfill_sub hv)).2 (Finset.mem_filter.mpr ⟨hfill_V hv, Or.inl hvZ⟩)
          have hfill_nadjZ : ∀ u ∈ Z, ∀ v ∈ fill, ¬ G.Adj u v := fun u hu v hv hadj =>
            (Finset.mem_sdiff.mp (hfill_sub hv)).2 (Finset.mem_filter.mpr ⟨hfill_V hv, Or.inr ⟨u, hu, hadj⟩⟩)
          have hZ'_ind : IsIndep G (Z ∪ fill) := by
            intro a ha b hb hab
            rcases Finset.mem_union.mp ha with haZ | haF <;> rcases Finset.mem_union.mp hb with hbZ | hbF
            · exact hinv.Z_indep a haZ b hbZ hab
            · exact hfill_nadjZ a haZ b hbF hab
            · exact hfill_nadjZ b hbZ a haF hab.symm
            · exact hindA a (hfill_A haF) b (hfill_A hbF) hab
          refine {
            inv0 := { hinv with steps_le := Nat.zero_le _ }
            Z_sub := Finset.union_subset hinv.Z_sub hfill_V
            Z_indep := hZ'_ind
            Z_card := by rw [Finset.card_union_of_disjoint hfill_disjZ, hfill_card]; omega
            FR_sub_Z := Subset.trans Finset.subset_union_left Finset.subset_union_left
            groups_rep := fun g hg => by
              obtain ⟨z, hz⟩ := (hinv.groups_valid g hg).2.2.2.2.2.2.2.1
              rw [Finset.mem_inter] at hz
              exact ⟨z, Finset.mem_inter.mpr ⟨hz.1, Finset.mem_union_left _ hz.2⟩⟩
            centers_not_Z := fun g hg hmem => by
              obtain ⟨hgcC, hgcR, hgcP, _, _, _, _, _, _, _, _, _, _⟩ := hinv.groups_valid g hg
              have hgcA : g.center ∈ A := by rw [hC_eq] at hgcC; exact (Finset.mem_filter.mp hgcC).1
              have hgcdeg : degIn G V g.center = k := by rw [hC_eq] at hgcC; exact (Finset.mem_filter.mp hgcC).2
              rcases Finset.mem_union.mp hmem with hZ | hF
              · rcases Finset.mem_union.mp hZ with hFR | hW
                · rcases Finset.mem_union.mp hFR with hF0 | hR0
                  · have := hinv.F_deg g.center hF0; omega
                  · exact hgcR hR0
                · exact (Finset.mem_sdiff.mp (hinv.W_sub_B hW)).2 hgcA
              · exact hgcP (hfill_P hF)
            steps_le := by dsimp only; have hstle : st.steps ≤ Z.card := hinv.steps_le; omega }
        · -- Step 3: Lemma 4.3 guarantees an untouched tree component `D`!
          simp only [hst2, ↓reduceIte]
          have hnoStep2 : Z.card + E.card < s := by omega
          obtain ⟨D0, hD0_mem, hD0_unused, hD0_tree, hD0_disj⟩ :=
            hinv.exists_untouched_tree G hk hVcard hOre hAV hindA hdA hdB hC_eq hcomps_eq
              hZlt hnoStep1 hnoStep2
          set clFW := closedNbrsIn G V (st.F ∪ st.W)
          have hcand_some : (comps.find? fun D =>
              decide (D ∉ st.used ∧ (rightNbrs G B D).card = (k - 1) * D.card + 1 ∧
                      Disjoint (rightNbrs G B D) clFW)).isSome := by
            rw [Option.isSome_iff_exists]
            by_contra hnone
            have hfn : comps.find? (fun D =>
                decide (D ∉ st.used ∧ (rightNbrs G B D).card = (k - 1) * D.card + 1 ∧
                        Disjoint (rightNbrs G B D) clFW)) = none := by
              cases h : comps.find? _ with
              | none => rfl
              | some D1 => exact absurd ⟨D1, h⟩ hnone
            have h0 := List.find?_eq_none.mp hfn D0 hD0_mem
            simp only [decide_eq_true_eq] at h0
            exact h0 ⟨hD0_unused, hD0_tree, hD0_disj⟩
          obtain ⟨D, hcand⟩ := Option.isSome_iff_exists.mp hcand_some
          rw [hcand]
          have hD_mem : D ∈ comps := List.mem_of_find?_eq_some hcand
          have ⟨hD_unused, hD_tree, hD_disj⟩ : D ∉ st.used ∧
              (rightNbrs G B D).card = (k - 1) * D.card + 1 ∧ Disjoint (rightNbrs G B D) clFW := by
            simpa using List.find?_some hcand
          -- Lemma 4.2 guarantees a center `x ∈ D` with `k - 1 ≤ (privateNbrs G C B x).card`!
          have hcspec := incComponents_spec G C B
          rw [← hcomps_eq] at hcspec
          obtain ⟨hDne, hDC, hDconn, hDcl⟩ := hcspec.1 D hD_mem
          have hC_degB : ∀ c ∈ C, degIn G B c = k := by
            intro c hc
            have hcA : c ∈ A := by rw [hC_eq] at hc; exact (Finset.mem_filter.mp hc).1
            have hdc : degIn G V c = k := by rw [hC_eq] at hc; exact (Finset.mem_filter.mp hc).2
            have hsdiff := degIn_sdiff G hAV c
            change degIn G B c + degIn G A c = degIn G V c at hsdiff
            have hz := degIn_eq_zero_of_isIndep G hindA hcA
            omega
          obtain ⟨x0, hx0D, hx0priv⟩ :=
            (incComponent_tree_bound G hk hDC hDne (fun c hc => hC_degB c (hDC hc)) hDconn hDcl).2 hD_tree
          have hx_some : ((D.sort (· ≤ ·)).find? (fun x =>
              decide (k - 1 ≤ (privateNbrs G C B x).card))).isSome := by
            rw [Option.isSome_iff_exists]
            by_contra hnone
            have hfn : (D.sort (· ≤ ·)).find? (fun x =>
                decide (k - 1 ≤ (privateNbrs G C B x).card)) = none := by
              cases h : (D.sort (· ≤ ·)).find? _ with
              | none => rfl
              | some x1 => exact absurd ⟨x1, h⟩ hnone
            have h0 := List.find?_eq_none.mp hfn x0 ((Finset.mem_sort (· ≤ ·)).mpr hx0D)
            simp only [decide_eq_true_eq] at h0
            exact h0 hx0priv
          obtain ⟨x, hxfind⟩ := Option.isSome_iff_exists.mp hx_some
          have hxfind' : (D.sort (· ≤ ·)).find? (fun x =>
              decide (k - 1 ≤ (privateNbrs G C B x).card)) = some x := hxfind
          dsimp only
          rw [hxfind']
          have hxD : x ∈ D := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hxfind)
          have hQ_ge : k - 1 ≤ (privateNbrs G C B x).card := by simpa using List.find?_some hxfind
          obtain ⟨y, w, flag, hpair, hcase1, hcase2⟩ :=
            shortPhase1Step_tree_inv G hk hOre hAV hindA hdA hdB hnoRule3 hnoPendant hC_eq hcomps_eq
              hinv hZlt hD_mem hD_unused hD_disj hxD hQ_ge
          change ShortP1Post G V A C k s comps
            (match findNonadjPairIn G (privateNbrs G C (V \ A) x)
              ((privateNbrs G C (V \ A) x).filter (fun y => degIn G V y = k - 1)) with
            | none => (Z, st)
            | some (y, w, true) =>
              shortPhase1Loop G V A C k s comps fuel
                { F := insert y st.F, R := st.R.erase x, W := insert w st.W, P := st.P,
                  used := D :: st.used, groups := st.groups, steps := st.steps + 1 }
            | some (w1, w2, false) =>
              match ((privateNbrs G C (V \ A) x).filter (fun y => degIn G V y = k - 1)).sort (· ≤ ·) with
              | [] =>
                shortPhase1Loop G V A C k s comps fuel
                  { F := st.F, R := st.R.erase x, W := insert w1 (insert w2 st.W), P := insert x st.P,
                    used := D :: st.used, groups := st.groups, steps := st.steps + 1 }
              | ybak :: _ =>
                shortPhase1Loop G V A C k s comps fuel
                  { F := st.F, R := st.R.erase x, W := insert w1 (insert w2 st.W), P := st.P,
                    used := D :: st.used, groups := ⟨privateNbrs G C (V \ A) x, ybak, x⟩ :: st.groups,
                    steps := st.steps + 1 })
          rw [hpair]
          have hfuel' : s - ((st.F ∪ st.R ∪ st.W).card + 1) ≤ fuel := by
            have h1 : s ≤ fuel + 1 + (st.F ∪ st.R ∪ st.W).card := Nat.le_add_of_sub_le hfuel
            omega
          cases flag with
          | true =>
            obtain ⟨hinv', hcard'⟩ := hcase1 rfl
            exact ih _ hinv' (by rw [hcard']; exact hfuel')
          | false =>
            have hc2 := hcase2 rfl
            cases hqs : ((privateNbrs G C B x).filter (fun y => degIn G V y = k - 1)).sort (· ≤ ·) with
            | nil =>
              rw [hqs] at hc2
              exact ih _ hc2.1 (by rw [hc2.2]; exact hfuel')
            | cons ybak rest =>
              rw [hqs] at hc2
              exact ih _ hc2.1 (by rw [hc2.2]; exact hfuel')

/-- **Proposition 4.8 (`prop:short`)**: At a short stop with no pendant `K_k`, `shortSideClass`
deterministically returns an independent `s`-set `S ⊆ V` whose deletion leaves
`HasStrictOreOn G (V \ S) (k - 1)`, in at most `3 * s` selection steps. -/
theorem shortSideClass_spec {V A : Finset (Fin N)} {k s : ℕ}
    (hk : 2 ≤ k) (hVcard : V.card = k * s) (hOre : HasStrictOreOn G V k)
    (hAV : A ⊆ V) (hAs : A.card < s) (hindA : IsIndep G A)
    (hdA : ∀ a ∈ A, k - 1 ≤ degIn G V a)
    (hdB : ∀ y ∈ V \ A, (degIn G V y : ℤ) - 2 * (degIn G A y : ℤ) ≤ (k : ℤ) - 2)
    (hnoRule3 : ∀ c ∈ A, degIn G V c = k →
      ∀ y ∈ V \ A, ∀ z ∈ V \ A, y ≠ z → ¬ G.Adj y z →
        degIn G V y = k - 1 → degIn G V z = k - 1 →
        nbrsIn G A y = {c} → nbrsIn G A z = {c} → False)
    (hnoPendant : ∀ Q0 a0, ¬ IsPendantClique G V Q0 a0 k) :
    let (S, steps) := shortSideClass G V A k s
    S ⊆ V ∧ IsIndep G S ∧ S.card = s ∧
    HasStrictOreOn G (V \ S) (k - 1) ∧ steps ≤ 3 * s := by
  unfold shortSideClass
  set L := A.filter (fun x => degIn G V x = k - 1)
  set C := A.filter (fun x => degIn G V x = k)
  set H := A.filter (fun x => k < degIn G V x)
  set B := V \ A
  set comps := incComponents G C B
  set initSt : ShortP1State N :=
    { F := L, R := C, W := ∅, P := H, used := [], groups := [], steps := 0 }
  -- Verify `ShortP1Inv` on `initSt`!
  have hdisj_LC : Disjoint L C := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_LH : Disjoint L H := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_CH : Disjoint C H := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hLCH_eq : L ∪ C ∪ H = A := by
    ext z; simp only [L, C, H, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hz
      have hd := hdA z hz
      by_cases h1 : degIn G V z = k - 1
      · exact Or.inl (Or.inl ⟨hz, h1⟩)
      · by_cases h2 : degIn G V z = k
        · exact Or.inl (Or.inr ⟨hz, h2⟩)
        · exact Or.inr ⟨hz, by omega⟩
  have hLC_sub_A : L ∪ C ⊆ A := Finset.union_subset (Finset.filter_subset _ A) (Finset.filter_subset _ A)
  have hdisj_H_LC : Disjoint H (L ∪ C) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_LH.symm, hdisj_CH.symm⟩
  have haccount0 : L.card + C.card + H.card + 0 = A.card := by
    rw [add_zero, ← Finset.card_union_of_disjoint hdisj_LC,
        ← Finset.card_union_of_disjoint hdisj_H_LC.symm, hLCH_eq]
  obtain ⟨hB1, _, hBkm1⟩ := shortstop_B_degrees G hOre hAV hdA hdB
  have hinitInv : ShortP1Inv G V A C k s comps initSt := {
    Z_sub := by dsimp only [initSt]; rw [Finset.union_empty]; exact Subset.trans hLC_sub_A hAV
    Z_indep := by
      dsimp only [initSt]; rw [Finset.union_empty]
      exact fun a ha b hb => hindA a (hLC_sub_A ha) b (hLC_sub_A hb)
    Z_le_s := by
      dsimp only [initSt]; rw [Finset.union_empty]
      exact le_trans (Finset.card_le_card hLC_sub_A) (le_of_lt hAs)
    disj_FR := hdisj_LC, disj_FW := Finset.disjoint_empty_right L
    disj_RW := Finset.disjoint_empty_right C
    L_sub_F := Subset.rfl
    F_deg := fun z hz => (Finset.mem_filter.mp hz).2
    F_sub_L_or_priv := fun z hz => Or.inl (Finset.filter_subset _ A hz)
    R_sub_C := Subset.rfl
    W_sub_B := Finset.empty_subset B, W_deg := fun _ h => by dsimp only [initSt] at h; simp at h
    P_sub_A := Finset.filter_subset _ A, H_sub_P := Subset.rfl
    disj_P_FR := hdisj_H_LC
    P_no_FR := fun p hp z hz => hindA p (Finset.filter_subset _ A hp) z (hLC_sub_A hz)
    account := haccount0
    used_sub := fun _ h => by dsimp only [initSt] at h; simp at h
    used_nodup := List.nodup_nil
    used_le_W := by simp [initSt]
    used_removed := fun _ h => by dsimp only [initSt] at h; simp at h
    unused_retained := fun D hD _ => (incComponents_spec G C B).1 D hD |>.2.1
    groups_valid := fun _ h => by dsimp only [initSt] at h; simp at h
    groups_disj := List.Pairwise.nil
    B_km1_cov := fun y hyB hdy => by
      left
      obtain ⟨x, hx⟩ := (hB1 y hyB (by omega)).1
      have ⟨hxA, hyx⟩ := (mem_nbrsIn G).mp hx
      have hdx_ge := hdA x hxA
      have hdx_le := hBkm1 y hyB hdy x hx
      have hxLC : x ∈ L ∪ C := by
        by_cases h1 : degIn G V x = k - 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, by omega⟩)
      exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset hyB, Or.inr ⟨x, hxLC, hyx.symm⟩⟩
    C_rem_cov := fun x hx => by simp [initSt] at hx
    steps_le := Nat.zero_le _ }
  have hp1 := shortPhase1Loop_spec G hk hVcard hOre hAV hindA hdA hdB hnoRule3 hnoPendant
    rfl rfl s initSt hinitInv (Nat.sub_le s _)
  change let (Z1, st1) := shortPhase1Loop G V A C k s comps s initSt; _
  cases hres1 : shortPhase1Loop G V A C k s comps s initSt with
  | mk Z1 st1 =>
    rw [hres1] at hp1
    dsimp only
    obtain ⟨hinv1, hZ1_sub, hZ1_ind, hZ1_card, hFR_Z1, hgrep1, hgc_not1, hst1_le⟩ := hp1
    -- Apply `shortPhase2Loop_spec`!
    have hFR_sub : st1.F ∪ st1.R ⊆ V :=
      Subset.trans Finset.subset_union_left hinv1.Z_sub
    have hP_sub : st1.P ⊆ V := Subset.trans hinv1.P_sub_A hAV
    have hP_ind : IsIndep G st1.P := fun a ha b hb => hindA a (hinv1.P_sub_A ha) b (hinv1.P_sub_A hb)
    have hacc1 : st1.F.card + st1.R.card + st1.P.card + st1.groups.length < s := by
      have h := hinv1.account; dsimp only at h; omega
    have hg_valid2 : ∀ g ∈ st1.groups,
        g.center ∉ st1.F ∧ g.center ∉ st1.R ∧ g.center ∉ st1.P ∧
        g.Q ⊆ V ∧ g.backup ∈ g.Q ∧
        nbrsIn G V g.backup = insert g.center (g.Q.erase g.backup) ∧
        Disjoint g.Q (st1.F ∪ st1.R ∪ st1.P) ∧
        (∀ g' ∈ st1.groups, g'.center ∉ g.Q) := by
      intro g hg
      obtain ⟨hgcC, hgcR, hgcP, hgQ, hgbQ, _, hgbN, _, _, _, _, _, hgQ_disjF⟩ := hinv1.groups_valid g hg
      have hgcA : g.center ∈ A := (Finset.mem_filter.mp hgcC).1
      have hgcdeg : degIn G V g.center = k := (Finset.mem_filter.mp hgcC).2
      have hgQB : g.Q ⊆ B := by rw [hgQ]; exact Finset.filter_subset _ B
      have hgcNotF : g.center ∉ st1.F := fun h => by have := hinv1.F_deg g.center h; omega
      have hgQ_disj : Disjoint g.Q (st1.F ∪ st1.R ∪ st1.P) := by
        rw [Finset.disjoint_left]
        intro z hzQ hmem
        have hzB : z ∈ B := hgQB hzQ
        rcases Finset.mem_union.mp hmem with hFR | hP
        · rcases Finset.mem_union.mp hFR with hF | hR
          · exact Finset.disjoint_left.mp hgQ_disjF hzQ hF
          · exact (Finset.mem_sdiff.mp hzB).2 (Finset.filter_subset _ A (hinv1.R_sub_C hR))
        · exact (Finset.mem_sdiff.mp hzB).2 (hinv1.P_sub_A hP)
      refine ⟨hgcNotF, hgcR, hgcP, Subset.trans hgQB Finset.sdiff_subset, hgbQ, hgbN, hgQ_disj,
        fun g' hg' hmem => by
          have hg'C := (hinv1.groups_valid g' hg').1
          exact (Finset.mem_sdiff.mp (hgQB hmem)).2 (Finset.filter_subset _ A hg'C)⟩
    have hp2 := shortPhase2Loop_spec G hFR_sub hP_sub hP_ind hinv1.disj_P_FR hinv1.P_no_FR
      hacc1 hg_valid2 hinv1.groups_disj st1.P.card Z1 0
      (Finset.card_le_card Finset.sdiff_subset) hZ1_sub hZ1_ind hZ1_card hFR_Z1 hgrep1 hgc_not1
    change let (Z2, st2) := shortPhase2Loop G st1.F st1.R st1.P st1.groups st1.P.card Z1 0; _
    cases hres2 : shortPhase2Loop G st1.F st1.R st1.P st1.groups st1.P.card Z1 0 with
    | mk Z2 st2 =>
      rw [hres2] at hp2
      dsimp only
      obtain ⟨hZ2_sub, hZ2_ind, hZ2_card, hFR_Z2, hgrep2, hP_cov2, hst2_le⟩ := hp2
      -- Apply Lemma 4.1 (`coverage_criterion`) to `Z2`!
      have hOre2 : HasStrictOreOn G (V \ Z2) (k - 1) := by
        apply coverage_criterion G hk hOre hAV hZ2_sub hdA hdB
        · -- `L ⊆ Z2`
          intro x hxA hdx
          exact hFR_Z2 (Finset.mem_union_left _ (hinv1.L_sub_F (Finset.mem_filter.mpr ⟨hxA, hdx⟩)))
        · -- `B` degree `k - 1` covered by `Z2`
          intro y hyB hdy
          rcases hinv1.B_km1_cov y hyB hdy with hFR | ⟨g, hg, hyg⟩
          · exact closedNbrsIn_mono_right G hFR_Z2 hFR
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, hall, _, _⟩ := hinv1.groups_valid g hg
            obtain ⟨z, hz⟩ := hgrep2 g hg
            rw [Finset.mem_inter] at hz
            by_cases hyz : y = z
            · exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset hyB, Or.inl (hyz ▸ hz.2)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset hyB,
                Or.inr ⟨z, hz.2, (hall y hyg z hz.1 hdy hyz).symm⟩⟩
        · -- `C` not in `Z2` has `≥ 1` neighbor in `Z2`
          intro x hxA hdx hxNotZ2
          have hxC : x ∈ C := Finset.mem_filter.mpr ⟨hxA, hdx⟩
          have hxNotR : x ∉ st1.R := fun h => hxNotZ2 (hFR_Z2 (Finset.mem_union_right _ h))
          rcases hinv1.C_rem_cov x (Finset.mem_sdiff.mpr ⟨hxC, hxNotR⟩) with hxP | hxF | ⟨g, hg, hgc⟩
          · have := hP_cov2 x (Finset.mem_sdiff.mpr ⟨hxP, hxNotZ2⟩); omega
          · have hcl := (Finset.mem_filter.mp hxF).2
            rcases hcl with hxF0 | ⟨z, hzF, hzx⟩
            · exact absurd (hFR_Z2 (Finset.mem_union_left _ hxF0)) hxNotZ2
            · exact Finset.card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hFR_Z2 (Finset.mem_union_left _ hzF), hzx.symm⟩⟩
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hadj, _⟩ := hinv1.groups_valid g hg
            obtain ⟨z, hz⟩ := hgrep2 g hg
            rw [Finset.mem_inter] at hz
            exact Finset.card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hz.2, hgc ▸ hadj z hz.1⟩⟩
        · -- `H` not in `Z2` has `≥ 2` neighbors in `Z2`
          intro x hxA hdx hxNotZ2
          exact hP_cov2 x (Finset.mem_sdiff.mpr ⟨hinv1.H_sub_P (Finset.mem_filter.mpr ⟨hxA, hdx⟩), hxNotZ2⟩)
      have hP_le_s : st1.P.card ≤ s := by have h := hinv1.account; dsimp only at h; omega
      have hsteps_tot : st1.steps + st2 ≤ 3 * s := by
        have h1 : (st1.P \ Z1).card ≤ st1.P.card := Finset.card_le_card Finset.sdiff_subset
        dsimp only at hst1_le
        omega
      exact ⟨hZ2_sub, hZ2_ind, hZ2_card, hOre2, hsteps_tot⟩

end StrictShort

end KKMS
