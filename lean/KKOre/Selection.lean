module

public import KKOre.SelectionCore
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Section 6.2: Removing Exceptional Bicliques (Lemma 6.2 `clean`)

Formalizes Section 6.2 of the paper (`main.tex`, lines 844–975):
- `IsClean`, `IsCleanExchange`, `CleanFamily`, `IsCostFn`, `Phi`, `largePayerCount`, `excBicliqueCount`
- Lexicographic minimizer selection (`exists_lex_minimizer`)
- Multi-step solo swap tracking (`CleanState`), cost nonincrease, large-payer count monotonicity,
  and exclusion of large recipients (`no_large_recipient`)
- Rooted-tree exploration of original payer components (`reqSet`, `Remnant`, `Branch`, finite closed
  tree `T`) yielding the `3 + 2(N - 1) ≤ 1 + 2(N - 1)` contradiction (`clean_of_lex_minimizer`)
- Main theorem `exists_clean_minimizer` (Lemma 6.2 `clean`): the selected coloring has clean `B`
  and no solo at `X` has a large recipient!
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate

namespace KKOre

section CleanDefinitions
open Classical

private noncomputable instance instFintypeConnectedComponent {W : Type*} [Fintype W] (H : SimpleGraph W) :
    Fintype H.ConnectedComponent := Fintype.ofFinite _

private lemma equitablyColorableFin_of_iso_cast {V₁ V₂ : Type*} [Fintype V₁] [inst₂ : Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ} (e : G₁ ≃g G₂)
    {inst₂' : Fintype V₂} (h : @EquitablyColorableFin V₂ inst₂' G₂ k) :
    EquitablyColorableFin G₁ k := by
  have heq : inst₂' = inst₂ := Subsingleton.elim _ _
  subst heq
  exact equitablyColorableFin_of_iso e h

private lemma connected_of_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (hc : H₁.Connected) : H₂.Connected := by
  have : Nonempty W₂ := ⟨e hc.nonempty.some⟩
  refine ⟨fun y₁ y₂ => ?_⟩
  have hr := (hc (e.symm y₁) (e.symm y₂)).map e.toHom
  change H₂.Reachable (e (e.symm y₁)) (e (e.symm y₂)) at hr
  rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hr

/-- A near coloring `(c, iS)` is *clean* if `G[B]` has no exceptional biclique component at palette `b`. -/
def IsClean {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : Prop :=
  ∀ C : (G.induce (Bset G c iS : Set V)).ConnectedComponent,
    ¬ IsExceptionalBicliqueAt (inaccCount G c iS) ((G.induce (Bset G c iS : Set V)).induce C.supp)

/-- Allowed replacement changes from `c` to `c'` in Section 6.2 (`Lemma clean`):
keeps all other accessible classes unchanged, retains every movable member of `X`, and every
newly entered member of `X` came from `B`, is nonlarge, and misses every movable member of `X`
(so any specified payer seeing two — or even one — retained movable members of `X` stays in `B`). -/
def IsCleanExchange {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (iS X : Fin r) (c c' : V → Fin r) : Prop :=
  (∀ Y ∈ (accClasses G c iS).erase X, colorClass c' Y = colorClass c Y) ∧
  (∀ x ∈ colorClass c X, IsMovable G c iS x → x ∈ colorClass c' X) ∧
  (∀ v ∈ colorClass c' X \ colorClass c X,
    v ∈ Bset G c iS ∧ ¬ IsLarge G r v ∧
    (∀ m ∈ colorClass c X, IsMovable G c iS m → ¬ G.Adj v m))

/-- Allowed replacement changes avoiding inserting any neighbor of `v_f` (when `v_f_opt = some v_f`). -/
def IsCleanExchangeAvoid {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (iS X : Fin r) (v_f_opt : Option V) (c c' : V → Fin r) : Prop :=
  IsCleanExchange G iS X c c' ∧
  ∀ v_f, v_f_opt = some v_f → ∀ u ∈ colorClass c' X \ colorClass c X, ¬ G.Adj u v_f

/-- A nonempty family `P` of maximum-access near colorings in which `X` is a target class,
closed under `IsCleanExchange`. -/
structure CleanFamily {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : ℕ) (iS X : Fin r) (P : (V → Fin r) → Fin r → Prop) : Prop where
  nonempty : ∃ c iL, P c iL
  valid : ∀ c iL, P c iL → HasMaxAccess G r s c iS iL ∧ IsTargetClass G c iS X
  closed : ∀ c iL c' iL', P c iL → IsNearColoring G r s c' iS iL' →
    IsCleanExchange G iS X c c' → P c' iL'

/-- A nonempty family `P` of maximum-access near colorings in which `X` is a target class,
closed under `IsCleanExchangeAvoid` (generalizing `CleanFamily` when `v_f_opt = some v_f`). -/
structure CleanFamilyAvoid {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : ℕ) (iS X : Fin r) (v_f_opt : Option V) (P : (V → Fin r) → Fin r → Prop) : Prop where
  nonempty : ∃ c iL, P c iL
  valid : ∀ c iL, P c iL → HasMaxAccess G r s c iS iL ∧ IsTargetClass G c iS X
  closed : ∀ c iL c' iL', P c iL → IsNearColoring G r s c' iS iL' →
    IsCleanExchangeAvoid G iS X v_f_opt c c' → P c' iL'

lemma CleanFamily.toAvoid {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} {iS X : Fin r} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamily G r s iS X P) : CleanFamilyAvoid G r s iS X none P where
  nonempty := hfam.nonempty
  valid := hfam.valid
  closed := fun c iL c' iL' hP hnear hexch => hfam.closed c iL c' iL' hP hnear hexch.1

/-- Admissible vertex cost function `f : V → ℕ → ℚ`: nonnegative, nondecreasing, zero through `b + 1`. -/
def IsCostFn {V : Type*} (b : ℕ) (f : V → ℕ → ℚ) : Prop :=
  (∀ x d, 0 ≤ f x d) ∧
  (∀ x d₁ d₂, d₁ ≤ d₂ → f x d₁ ≤ f x d₂) ∧
  (∀ x d, d ≤ b + 1 → f x d = 0)

/-- Potential `Φ(X, B) = ∑_{x ∈ X} f_x(d_B(x))`. -/
noncomputable def Phi {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (f : V → ℕ → ℚ) (c : V → Fin r) (iS X : Fin r) : ℚ :=
  ∑ x ∈ colorClass c X, f x (degIn G (Bset G c iS) x)

/-- Number of large vertices in `B`. -/
noncomputable def largePayerCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (c : V → Fin r) (iS : Fin r) : ℕ :=
  ((Bset G c iS).filter (IsLarge G r)).card

/-- Number of exceptional biclique components in `G[S]` at palette `b`. -/
noncomputable def excBicliqueCountOf {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) (S : Finset V) : ℕ :=
  letI : Fintype (G.induce (S : Set V)).ConnectedComponent := Fintype.ofFinite _
  (Finset.univ.filter (fun C : (G.induce (S : Set V)).ConnectedComponent =>
    IsExceptionalBicliqueAt b ((G.induce (S : Set V)).induce C.supp))).card

/-- Number of exceptional biclique components in `G[B]`. -/
noncomputable def excBicliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS : Fin r) : ℕ :=
  excBicliqueCountOf G (inaccCount G c iS) (Bset G c iS)

/-- Existence of a lexicographic optimizer `(c, iL)` in a `CleanFamilyAvoid` `P`:
minimizes `Phi`, then maximizes `largePayerCount`, then minimizes `excBicliqueCount`. -/
lemma exists_lex_minimizer_avoid {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r s : ℕ} {iS X : Fin r} {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P)
    (f : V → ℕ → ℚ) :
    ∃ c iL, P c iL ∧
      (∀ c' iL', P c' iL' → Phi G f c iS X ≤ Phi G f c' iS X) ∧
      (∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
        largePayerCount G r c' iS ≤ largePayerCount G r c iS) ∧
      (∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
        largePayerCount G r c' iS = largePayerCount G r c iS →
        excBicliqueCount G c iS ≤ excBicliqueCount G c' iS) := by
  let S₀ : Finset ((V → Fin r) × Fin r) := Finset.univ.filter (fun p => P p.1 p.2)
  have hS₀_ne : S₀.Nonempty := by
    rcases hfam.nonempty with ⟨c₀, iL₀, h0⟩
    exact ⟨(c₀, iL₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨p₁, hp₁_mem, hp₁_min⟩ := Finset.exists_min_image S₀ (fun p => Phi G f p.1 iS X) hS₀_ne
  let S₁ : Finset ((V → Fin r) × Fin r) := S₀.filter (fun p => Phi G f p.1 iS X = Phi G f p₁.1 iS X)
  have hS₁_ne : S₁.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨hp₁_mem, rfl⟩⟩
  obtain ⟨p₂, hp₂_mem, hp₂_max⟩ := Finset.exists_max_image S₁ (fun p => largePayerCount G r p.1 iS) hS₁_ne
  let S₂ : Finset ((V → Fin r) × Fin r) := S₁.filter (fun p => largePayerCount G r p.1 iS = largePayerCount G r p₂.1 iS)
  have hS₂_ne : S₂.Nonempty := ⟨p₂, Finset.mem_filter.mpr ⟨hp₂_mem, rfl⟩⟩
  obtain ⟨p₃, hp₃_mem, hp₃_min⟩ := Finset.exists_min_image S₂ (fun p => excBicliqueCount G p.1 iS) hS₂_ne
  have hp₃_S1 : p₃ ∈ S₁ := (Finset.mem_filter.mp hp₃_mem).1
  have hp₃_S0 : p₃ ∈ S₀ := (Finset.mem_filter.mp hp₃_S1).1
  have hp₃_P : P p₃.1 p₃.2 := (Finset.mem_filter.mp hp₃_S0).2
  have hp₃_phi : Phi G f p₃.1 iS X = Phi G f p₁.1 iS X := (Finset.mem_filter.mp hp₃_S1).2
  have hp₃_lg : largePayerCount G r p₃.1 iS = largePayerCount G r p₂.1 iS := (Finset.mem_filter.mp hp₃_mem).2
  refine ⟨p₃.1, p₃.2, hp₃_P, ?_, ?_, ?_⟩
  · intro c' iL' hP'
    rw [hp₃_phi]
    exact hp₁_min (c', iL') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP'⟩)
  · intro c' iL' hP' hphi'
    rw [hp₃_lg]
    exact hp₂_max (c', iL') (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP'⟩, hphi'.trans hp₃_phi⟩)
  · intro c' iL' hP' hphi' hlg'
    exact hp₃_min (c', iL') (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP'⟩, hphi'.trans hp₃_phi⟩, hlg'.trans hp₃_lg⟩)

/-- Existence of a lexicographic optimizer `(c, iL)` in `P`:
minimizes `Phi`, then maximizes `largePayerCount`, then minimizes `excBicliqueCount`. -/
lemma exists_lex_minimizer {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r s : ℕ} {iS X : Fin r} {P : (V → Fin r) → Fin r → Prop} (hfam : CleanFamily G r s iS X P)
    (f : V → ℕ → ℚ) :
    ∃ c iL, P c iL ∧
      (∀ c' iL', P c' iL' → Phi G f c iS X ≤ Phi G f c' iS X) ∧
      (∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
        largePayerCount G r c' iS ≤ largePayerCount G r c iS) ∧
      (∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
        largePayerCount G r c' iS = largePayerCount G r c iS →
        excBicliqueCount G c iS ≤ excBicliqueCount G c' iS) :=
  exists_lex_minimizer_avoid G hfam.toAvoid f

end CleanDefinitions

section CleanExchangeAndTree
open Classical

/-- Swap-chain state starting from a base coloring `c` with `X₀ = colorClass c X`, `B₀ = Bset G c iS`.
Tracks the replaced original target members `OutX ⊆ X₀` and departed original payers `InX ⊆ B₀`. -/
structure CleanState {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (iS X : Fin r) where
  st : TermState G c iS X
  InX : Finset V
  OutX : Finset V
  hIn_sub : InX ⊆ Bset G c iS
  hOut_sub : OutX ⊆ colorClass c X
  hX_eq : st.Xset = (colorClass c X \ OutX) ∪ InX
  hD_eq : st.D = (Bset G c iS \ InX) ∪ OutX
  hIn_nonlarge : ∀ v ∈ InX, ¬ IsLarge G r v
  hIn_miss_mov : ∀ v ∈ InX, ∀ m ∈ colorClass c X, IsMovable G c iS m → ¬ G.Adj v m
  hOut_immov : ∀ x ∈ OutX, ¬ IsMovable G c iS x
  hdeg_surv : ∀ x ∈ colorClass c X \ OutX, degIn G st.D x = degIn G (Bset G c iS) x

namespace CleanState

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {r s : ℕ} {c : V → Fin r} {iS iL X : Fin r}

lemma disj_X0_B0 (hXacc : X ∈ accClasses G c iS) :
    Disjoint (colorClass c X) (Bset G c iS) := by
  rw [Finset.disjoint_left]; intro u huX huB
  have hc : c u = X := (Finset.mem_filter.mp huX).2
  have hB : c u ∈ inaccClasses G c iS := (Finset.mem_filter.mp huB).2
  exact (Finset.mem_sdiff.mp hB).2 (hc ▸ hXacc)

/-- Initial `CleanState` at `c` itself. -/
noncomputable def ofBase (hnear : IsNearColoring G r s c iS iL)
    (hXacc : X ∈ accClasses G c iS) : CleanState G c iS X where
  st := TermState.ofBase hnear hXacc
  InX := ∅
  OutX := ∅
  hIn_sub := Finset.empty_subset _
  hOut_sub := Finset.empty_subset _
  hX_eq := by simp [TermState.ofBase]
  hD_eq := by simp [TermState.D_ofBase hnear hXacc]
  hIn_nonlarge := by simp
  hIn_miss_mov := by simp
  hOut_immov := by simp
  hdeg_surv := by simp [TermState.D_ofBase hnear hXacc]

/-- Every vertex `v ∈ InX` is nonlarge and meets all `a - 1` other accessible classes, hence has
`degIn G cs.st.D v ≤ b + 1`! -/
lemma degIn_D_le_b_add_one (cs : CleanState G c iS X) (hXacc : X ∈ accClasses G c iS)
    {v : V} (hv : v ∈ cs.InX) :
    degIn G cs.st.D v ≤ inaccCount G c iS + 1 := by
  have hvB : v ∈ Bset G c iS := cs.hIn_sub hv
  have hv_nl : ¬ IsLarge G r v := cs.hIn_nonlarge v hv
  have hdv_le : G.degree v ≤ r := by unfold IsLarge at hv_nl; omega
  have hv_O : accCount G c iS - 1 ≤ degIn G (TermState.otherAcc G c iS X) v := by
    have hbi : N_in G (TermState.otherAcc G c iS X) v =
        ((accClasses G c iS).erase X).biUnion (fun Y => N_in G (colorClass c Y) v) := by
      ext u; simp only [mem_N_in, TermState.otherAcc, Finset.mem_biUnion]; tauto
    have hdisj : Set.PairwiseDisjoint ((accClasses G c iS).erase X : Set (Fin r))
        (fun Y => N_in G (colorClass c Y) v) := by
      intro Y₁ _ Y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro u h1 h2
      exact hne ((Finset.mem_filter.mp (mem_N_in.mp h1).2).2.symm.trans
        (Finset.mem_filter.mp (mem_N_in.mp h2).2).2)
    unfold degIn; rw [hbi, Finset.card_biUnion (fun a ha b' hb' hab => hdisj ha hb' hab)]
    calc accCount G c iS - 1 = ((accClasses G c iS).erase X).card := by
          have := Finset.card_erase_add_one hXacc; unfold accCount; omega
      _ = ∑ _Y ∈ (accClasses G c iS).erase X, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun Y hY =>
          (meets_iff_degIn_pos _ _ _).mp (Bset_meets_acc hvB (Finset.mem_erase.mp hY).2))
  have hdisj_OD : Disjoint (N_in G (TermState.otherAcc G c iS X) v) (N_in G cs.st.D v) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact (Finset.mem_sdiff.mp (mem_N_in.mp h2).2).2 (Finset.mem_union.mpr (Or.inr (mem_N_in.mp h1).2))
  have hsub : N_in G (TermState.otherAcc G c iS X) v ∪ N_in G cs.st.D v ⊆ G.neighborFinset v := by
    intro u hu; rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact (mem_N_in.mp h1).1
    · exact (mem_N_in.mp h2).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj_OD, SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hr := accCount_add_inaccCount G c iS
  have ha := accCount_pos G c iS
  unfold degIn at hv_O ⊢; omega

/-- Potential bound: `∑ x ∈ cs.st.Xset, f x (degIn G cs.st.D x) ≤ Phi G f c iS X`. -/
lemma phi_le (cs : CleanState G c iS X) (hXacc : X ∈ accClasses G c iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c iS) f) :
    ∑ x ∈ cs.st.Xset, f x (degIn G cs.st.D x) ≤ Phi G f c iS X := by
  have hdisj : Disjoint (colorClass c X \ cs.OutX) cs.InX :=
    Disjoint.mono (Finset.sdiff_subset) cs.hIn_sub (disj_X0_B0 hXacc)
  rw [cs.hX_eq, Finset.sum_union hdisj]
  have hIn0 : ∑ v ∈ cs.InX, f v (degIn G cs.st.D v) = 0 :=
    Finset.sum_eq_zero (fun v hv => hf.2.2 v _ (cs.degIn_D_le_b_add_one hXacc hv))
  rw [hIn0, add_zero]
  have hsurv : ∑ x ∈ colorClass c X \ cs.OutX, f x (degIn G cs.st.D x) =
      ∑ x ∈ colorClass c X \ cs.OutX, f x (degIn G (Bset G c iS) x) :=
    Finset.sum_congr rfl (fun x hx => by rw [cs.hdeg_surv x hx])
  rw [hsurv]; unfold Phi
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf.1 x _)

/-- Exact count of large vertices in `cs.st.D`: equals `largePayerCount c + |OutX ∩ Large|`. -/
lemma large_card_eq (cs : CleanState G c iS X) (hXacc : X ∈ accClasses G c iS) :
    (cs.st.D.filter (IsLarge G r)).card =
      largePayerCount G r c iS + (cs.OutX.filter (IsLarge G r)).card := by
  have hdisj : Disjoint (Bset G c iS \ cs.InX) cs.OutX :=
    Disjoint.mono Finset.sdiff_subset cs.hOut_sub (disj_X0_B0 hXacc).symm
  rw [cs.hD_eq, Finset.filter_union, Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
  congr 1
  have hEq : (Bset G c iS \ cs.InX).filter (IsLarge G r) = (Bset G c iS).filter (IsLarge G r) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨hB, _⟩, hL⟩ => ⟨hB, hL⟩, fun ⟨hB, hL⟩ => ⟨⟨hB, fun hIn => cs.hIn_nonlarge v hIn hL⟩, hL⟩⟩
  rw [hEq]; rfl

/-- One solo swap `v ↔ x` from `cs` (`v ∈ cs.st.D ∩ B₀` nonlarge deletable solo at `x ∈ cs.st.Xset ∩ X₀`)
yields a new `CleanState` `cs'` with `InX' = insert v cs.InX` and `OutX' = insert x cs.OutX`! -/
noncomputable def step (cs : CleanState G c iS X)
    (hmin : IsMinCounterexample r s G) (hmax : HasMaxAccess G r s c iS iL)
    (hb2 : 2 ≤ inaccCount G c iS) (htarg : IsTargetClass G c iS X)
    {v x : V} (hv_B0 : v ∈ Bset G c iS) (hv_nl : ¬ IsLarge G r v)
    (hv_del : cs.st.IsDeletable v) (hsolo : cs.st.IsSolo v x) (hx_X0 : x ∈ colorClass c X) :
    CleanState G c iS X :=
  let hdeg := cs.st.degIn_D_le_two_mul_b hmin hmax hb2 htarg hv_del hsolo
  let st' := cs.st.swap hmax hmin.hfail hmin.hadm.1 htarg hv_del hsolo hdeg
  have hXacc := htarg.mem_acc
  have hdisjXB := disj_X0_B0 hXacc
  have hv_notIn : v ∉ cs.InX := fun h =>
    (cs.st.mem_D_iff.mp hv_del.1).1 (cs.hX_eq ▸ Finset.mem_union.mpr (Or.inr h))
  have hx_notOut : x ∉ cs.OutX := fun h => by
    have hxX := hsolo.2.1; rw [cs.hX_eq] at hxX
    rcases Finset.mem_union.mp hxX with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 h
    · exact Finset.disjoint_left.mp hdisjXB hx_X0 (cs.hIn_sub h2)
  have hx_imm : ¬ IsMovable G c iS x := by
    intro hmov
    rcases hmov with ⟨_, Y, hYacc, hYX, hmiss⟩
    have hcx : c x = X := (Finset.mem_filter.mp hx_X0).2
    rw [hcx] at hYX
    have hXS : X ≠ iS := by
      intro h; rcases htarg with ⟨ha1, _⟩ | ⟨_, hterm⟩
      · have h1 := Finset.card_erase_add_one hXacc
        have h2 := Finset.card_pos.mpr ⟨Y, Finset.mem_erase.mpr ⟨hYX, hYacc⟩⟩
        unfold accCount at ha1; omega
      · exact hterm.2.1 h
    exact cs.st.solo_immovable hmax.1 hmin.hfail htarg hv_del hsolo
      ⟨hXS, hsolo.2.1, Y, Finset.mem_erase.mpr ⟨hYX, hYacc⟩, hmiss⟩
  { st := st'
    InX := insert v cs.InX
    OutX := insert x cs.OutX
    hIn_sub := Finset.insert_subset hv_B0 cs.hIn_sub
    hOut_sub := Finset.insert_subset hx_X0 cs.hOut_sub
    hX_eq := by
      ext u
      simp only [st', TermState.swap, cs.hX_eq, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union, Finset.mem_sdiff]
      by_cases huv : u = v
      · subst u; simp
      · by_cases hux : u = x
        · subst u
          have hx_notIn : x ∉ cs.InX := fun h => Finset.disjoint_left.mp hdisjXB hx_X0 (cs.hIn_sub h)
          simp [hx_notIn]
        · simp [huv, hux]
    hD_eq := by
      ext u
      have hD' := cs.st.D_swap hmax hmin.hfail hmin.hadm.1 htarg hv_del hsolo hdeg
      change u ∈ st'.D ↔ _
      rw [hD', cs.hD_eq]
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
      by_cases hux : u = x
      · subst u; simp
      · by_cases huv : u = v
        · subst u
          have hv_notOut : v ∉ cs.OutX := fun h => Finset.disjoint_right.mp hdisjXB hv_B0 (cs.hOut_sub h)
          simp [hv_notOut]
        · simp [hux, huv]
    hIn_nonlarge := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hv_nl
      · exact cs.hIn_nonlarge u hu'
    hIn_miss_mov := fun u hu m hm hmov => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · have hm_notOut : m ∉ cs.OutX := fun h => cs.hOut_immov m h hmov
        have hm_Xset : m ∈ cs.st.Xset := cs.hX_eq ▸ Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hm, hm_notOut⟩))
        have hmx : m ≠ x := fun h => hx_imm (h ▸ hmov)
        exact hsolo.misses_erase m (Finset.mem_erase.mpr ⟨hmx, hm_Xset⟩)
      · exact cs.hIn_miss_mov u hu' m hm hmov
    hOut_immov := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hx_imm
      · exact cs.hOut_immov u hu'
    hdeg_surv := fun y hy => by
      have hyX0 : y ∈ colorClass c X := (Finset.mem_sdiff.mp hy).1
      have hynot : y ∉ insert x cs.OutX := (Finset.mem_sdiff.mp hy).2
      have hyx : y ≠ x := fun h => hynot (Finset.mem_insert.mpr (Or.inl h))
      have hynotOut : y ∉ cs.OutX := fun h => hynot (Finset.mem_insert.mpr (Or.inr h))
      have hy_Xset : y ∈ cs.st.Xset := cs.hX_eq ▸ Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hyX0, hynotOut⟩))
      have hD' := cs.st.D_swap hmax hmin.hfail hmin.hadm.1 htarg hv_del hsolo hdeg
      have hN_eq : N_in G st'.D y = N_in G cs.st.D y := by
        ext u
        rw [hD']; simp only [mem_N_in, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hyu, hux | ⟨_, huD⟩⟩
          · rw [hux] at hyu
            exact False.elim (hmax.1.2.1 y x hyu ((Finset.mem_filter.mp hyX0).2.trans (Finset.mem_filter.mp hx_X0).2.symm))
          · exact ⟨hyu, huD⟩
        · rintro ⟨hyu, huD⟩
          refine ⟨hyu, Or.inr ⟨fun huv => ?_, huD⟩⟩
          subst huv
          exact hsolo.misses_erase y (Finset.mem_erase.mpr ⟨hyx, hy_Xset⟩) hyu.symm
      change (N_in G st'.D y).card = _
      rw [hN_eq]
      exact cs.hdeg_surv y (Finset.mem_sdiff.mpr ⟨hyX0, hynotOut⟩) }

/-- Avoid-variant of `extend_mem_P` for `CleanFamilyAvoid`. -/
lemma extend_mem_P_avoid (cs : CleanState G c iS X)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP : P c iL)
    (hfail : ¬ EquitablyColorableFin G r)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c iS) f)
    (hbal : EquitablyColorableFin (G.induce (cs.st.D : Set V)) (inaccCount G c iS))
    (hIn_avoid : ∀ v_f, v_f_opt = some v_f → ∀ u ∈ cs.InX, ¬ G.Adj u v_f) :
    ∃ c' iL', P c' iL' ∧
      Phi G f c' iS X ≤ Phi G f c iS X ∧
      largePayerCount G r c' iS = largePayerCount G r c iS + (cs.OutX.filter (IsLarge G r)).card ∧
      excBicliqueCount G c' iS = excBicliqueCountOf G (inaccCount G c iS) cs.st.D := by
  have hmax := (hfam.valid c iL hP).1
  have htarg := (hfam.valid c iL hP).2
  have hXacc := htarg.mem_acc
  rcases hbal with ⟨fD, hfD_prop, hfD_eq⟩
  obtain ⟨c', iL', hc'_near, _, hacc_eq, _, hc'_X, hc'_oth, hB'_eq, _⟩ :=
    cs.st.extend_near hmax hfail htarg fD hfD_prop hfD_eq
  have hmem_InX : ∀ v ∈ colorClass c' X \ colorClass c X, v ∈ cs.InX := by
    intro v hv
    rw [hc'_X, cs.hX_eq] at hv
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with h1 | h2
    · exact False.elim ((Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp h1).1)
    · exact h2
  have hexch : IsCleanExchangeAvoid G iS X v_f_opt c c' := by
    refine ⟨⟨hc'_oth, fun m hm hmov => ?_, fun v hv => ?_⟩, fun v_f hvf u hu => hIn_avoid v_f hvf u (hmem_InX u hu)⟩
    · rw [hc'_X, cs.hX_eq]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hm, fun h => cs.hOut_immov m h hmov⟩))
    · have hv_in := hmem_InX v hv
      exact ⟨cs.hIn_sub hv_in, cs.hIn_nonlarge v hv_in, cs.hIn_miss_mov v hv_in⟩
  have hP' : P c' iL' := hfam.closed c iL c' iL' hP hc'_near hexch
  refine ⟨c', iL', hP', ?_, ?_, ?_⟩
  · unfold Phi; rw [hc'_X, hB'_eq]; exact cs.phi_le hXacc hf
  · unfold largePayerCount; rw [hB'_eq]; exact cs.large_card_eq hXacc
  · unfold excBicliqueCount
    have hb_eq : inaccCount G c' iS = inaccCount G c iS := by
      unfold inaccCount inaccClasses; rw [hacc_eq]
    rw [hb_eq, hB'_eq]

/-- If `G[cs.st.D]` balances, then `cs.st.extend_near` yields `(c', iL')` inside `P` (`IsCleanExchange`)
with `Phi c' ≤ Phi c`, `largePayerCount c' = largePayerCount c + |cs.OutX ∩ Large|`, and
`excBicliqueCount c' = excBicliqueCountOf G b cs.st.D`! -/
lemma extend_mem_P (cs : CleanState G c iS X)
    {P : (V → Fin r) → Fin r → Prop} (hfam : CleanFamily G r s iS X P) (hP : P c iL)
    (hfail : ¬ EquitablyColorableFin G r)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c iS) f)
    (hbal : EquitablyColorableFin (G.induce (cs.st.D : Set V)) (inaccCount G c iS)) :
    ∃ c' iL', P c' iL' ∧
      Phi G f c' iS X ≤ Phi G f c iS X ∧
      largePayerCount G r c' iS = largePayerCount G r c iS + (cs.OutX.filter (IsLarge G r)).card ∧
      excBicliqueCount G c' iS = excBicliqueCountOf G (inaccCount G c iS) cs.st.D :=
  cs.extend_mem_P_avoid hfam.toAvoid hP hfail hf hbal (fun _ h => by simp at h)

/-- Avoid-variant of `no_large_recipient` for `CleanFamilyAvoid`. -/
theorem no_large_recipient_avoid (cs : CleanState G c iS X)
    (hmin : IsMinCounterexample r s G)
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P) (hP : P c iL)
    (hb2 : 2 ≤ inaccCount G c iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c iS) f)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c iS X ≤ Phi G f c' iS X)
    (hmax_lg : ∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
      largePayerCount G r c' iS ≤ largePayerCount G r c iS)
    {v x : V} (hv_B0 : v ∈ Bset G c iS) (hv_nl : ¬ IsLarge G r v)
    (hv_del : cs.st.IsDeletable v) (hsolo : cs.st.IsSolo v x) (hx_X0 : x ∈ colorClass c X)
    (hIn_avoid : ∀ v_f, v_f_opt = some v_f → ∀ u ∈ cs.InX, ¬ G.Adj u v_f)
    (hv_avoid : ∀ v_f, v_f_opt = some v_f → ¬ G.Adj v v_f) :
    ¬ IsLarge G r x := by
  intro hx_lg
  have hmax := (hfam.valid c iL hP).1
  have htarg := (hfam.valid c iL hP).2
  have hXacc := htarg.mem_acc
  let cs' := cs.step hmin hmax hb2 htarg hv_B0 hv_nl hv_del hsolo hx_X0
  have hno_hard : ∀ C : (G.induce (cs'.st.D : Set V)).ConnectedComponent,
      ¬ IsHardComp (inaccCount G c iS) ((G.induce (cs'.st.D : Set V)).induce C.supp) := by
    intro C hC
    have hD' : cs'.st.D = insert x (cs.st.D.erase v) :=
      cs.st.D_swap hmax hmin.hfail hmin.hadm.1 htarg hv_del hsolo
        (cs.st.degIn_D_le_two_mul_b hmin hmax hb2 htarg hv_del hsolo)
    have hx_in_D' : x ∈ cs'.st.D := by rw [hD']; exact Finset.mem_insert_self _ _
    have hx_not_Dv : x ∉ cs.st.D.erase v := fun h =>
      (cs.st.mem_D_iff.mp (Finset.mem_erase.mp h).2).1 hsolo.2.1
    let eDel : {u : ↥(cs'.st.D : Set V) | u ≠ ⟨x, hx_in_D'⟩} ≃ ↥(cs.st.D.erase v : Set V) :=
      { toFun := fun u => ⟨u.1.1, by
          let v₀ : V := u.1.1
          have hu : v₀ ∈ cs'.st.D := Finset.mem_coe.mp u.1.2
          rw [hD'] at hu
          exact (Finset.mem_insert.mp hu).resolve_left (fun h => u.2 (Subtype.ext h))⟩
        invFun := fun u => ⟨⟨u.1, by rw [hD']; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp u.2))⟩,
          fun h => by
            have hux : u.1 = x := congrArg Subtype.val h
            exact hx_not_Dv (hux ▸ Finset.mem_coe.mp u.2)⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    have hIsoDel : ((G.induce (cs'.st.D : Set V)).induce {u | u ≠ ⟨x, hx_in_D'⟩}) ≃g
        (G.induce (cs.st.D.erase v : Set V)) :=
      { toEquiv := eDel, map_rel_iff' := Iff.rfl }
    have hdel_x : EquitablyColorableFin ((G.induce (cs'.st.D : Set V)).induce {u | u ≠ ⟨x, hx_in_D'⟩})
        (inaccCount G c iS) :=
      equitablyColorableFin_of_iso hIsoDel hv_del.2
    have hcard_D' : Fintype.card ↥(cs'.st.D : Set V) = inaccCount G c iS * s + 1 := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact cs'.st.card_D hmax.1 hmin.hfail hXacc
    have hx_in_C : (⟨x, hx_in_D'⟩ : ↥(cs'.st.D : Set V)) ∈ C.supp :=
      (hardComp_contains_and_deletable hb2 C hC ⟨x, hx_in_D'⟩ (by convert hdel_x) hcard_D').1
    have hreg := (cs'.st.hardComp_in_D_props hmin.hadm.1 hb2 hXacc C hC hx_in_C).1
    dsimp only at hreg; unfold IsRegular at hreg; unfold IsLarge at hx_lg; omega
  have hbal := cs'.st.balance_D_of_no_hardComp hmin hmax.1 hb2 hXacc hno_hard
  have hIn'_avoid : ∀ v_f, v_f_opt = some v_f → ∀ u ∈ cs'.InX, ¬ G.Adj u v_f := by
    intro v_f hvf u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hv_avoid v_f hvf
    · exact hIn_avoid v_f hvf u hu'
  obtain ⟨c', iL', hP', hphi', hlg', _⟩ := cs'.extend_mem_P_avoid hfam hP hmin.hfail hf hbal hIn'_avoid
  have hphi_eq : Phi G f c' iS X = Phi G f c iS X := le_antisymm hphi' (hmin_phi c' iL' hP')
  have hlg_le := hmax_lg c' iL' hP' hphi_eq
  have hx_mem_lg : x ∈ cs'.OutX.filter (IsLarge G r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hx_lg⟩
  have hpos : 0 < (cs'.OutX.filter (IsLarge G r)).card := Finset.card_pos.mpr ⟨x, hx_mem_lg⟩
  omega

/-- **First key consequence of Lemma 6.2**: Starting from a lex minimizer `(c, iL)`, at ANY
`CleanState` `cs` whose `OutX` contains only nonlarge vertices, NO nonlarge deletable solo
`v ∈ cs.st.D ∩ B₀` can have a LARGE recipient `x ∈ cs.st.Xset ∩ X₀`! -/
theorem no_large_recipient (cs : CleanState G c iS X)
    (hmin : IsMinCounterexample r s G)
    {P : (V → Fin r) → Fin r → Prop} (hfam : CleanFamily G r s iS X P) (hP : P c iL)
    (hb2 : 2 ≤ inaccCount G c iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c iS) f)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c iS X ≤ Phi G f c' iS X)
    (hmax_lg : ∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
      largePayerCount G r c' iS ≤ largePayerCount G r c iS)
    {v x : V} (hv_B0 : v ∈ Bset G c iS) (hv_nl : ¬ IsLarge G r v)
    (hv_del : cs.st.IsDeletable v) (hsolo : cs.st.IsSolo v x) (hx_X0 : x ∈ colorClass c X) :
    ¬ IsLarge G r x :=
  cs.no_large_recipient_avoid hmin hfam.toAvoid hP hb2 hf hmin_phi hmax_lg hv_B0 hv_nl hv_del hsolo hx_X0
    (fun _ h => by simp at h) (fun _ h => by simp at h)

end CleanState

/-- Helper: given an induced subgraph `G[S]` and a connected component `O` of `G[insert p S']`
(`p ∉ S'`), if `O \ {p}` is connected and nonempty, then `O \ {p}` is an EXACT connected
component of `G[S']`! -/
lemma comp_erase_is_exact_comp {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S' : Finset V} {p : V} (hp_not : p ∉ S')
    (O : (G.induce ((insert p S' : Finset V) : Set V)).ConnectedComponent)
    (hpO : (⟨p, Finset.mem_insert_self _ _⟩ : ↥((insert p S' : Finset V) : Set V)) ∈ O.supp)
    (hconn_er : ((G.induce ((insert p S' : Finset V) : Set V)).induce O.supp |>.induce
      {z : O.supp | z ≠ ⟨⟨p, Finset.mem_insert_self _ _⟩, hpO⟩}).Connected) :
    ∃ M : (G.induce (S' : Set V)).ConnectedComponent,
      ∀ u : V, (∃ h : u ∈ S', (⟨u, h⟩ : ↥(S' : Set V)) ∈ M.supp) ↔
        u ≠ p ∧ ∃ h : u ∈ insert p S', (⟨u, h⟩ : ↥((insert p S' : Finset V) : Set V)) ∈ O.supp := by
  obtain ⟨z₀⟩ := hconn_er.nonempty
  have hz₀_ne : z₀.1.1.1 ≠ p := fun h => z₀.2 (Subtype.ext (Subtype.ext h))
  have hz₀_S' : z₀.1.1.1 ∈ S' := (Finset.mem_insert.mp z₀.1.1.2).resolve_left hz₀_ne
  let M : (G.induce (S' : Set V)).ConnectedComponent :=
    (G.induce (S' : Set V)).connectedComponentMk ⟨z₀.1.1.1, hz₀_S'⟩
  refine ⟨M, fun u => ?_⟩
  constructor
  · rintro ⟨huS', huM⟩
    have hup : u ≠ p := fun h => hp_not (h ▸ huS')
    refine ⟨hup, Finset.mem_insert.mpr (Or.inr huS'), ?_⟩
    rw [ConnectedComponent.mem_supp_iff] at huM ⊢
    have hreach : (G.induce (S' : Set V)).Reachable ⟨u, huS'⟩ ⟨z₀.1.1.1, hz₀_S'⟩ :=
      ConnectedComponent.eq.mp huM
    let emb : G.induce (S' : Set V) →g G.induce ((insert p S' : Finset V) : Set V) :=
      { toFun := fun x => ⟨x.1, Finset.mem_insert.mpr (Or.inr x.2)⟩
        map_rel' := id }
    have hreach' := hreach.map emb
    have hz₀O : z₀.1.1 ∈ O.supp := z₀.1.2
    rw [ConnectedComponent.mem_supp_iff] at hz₀O
    exact (ConnectedComponent.eq.mpr hreach').trans hz₀O
  · rintro ⟨hup, huIns, huO⟩
    have huS' : u ∈ S' := (Finset.mem_insert.mp huIns).resolve_left hup
    refine ⟨huS', ?_⟩
    rw [ConnectedComponent.mem_supp_iff]
    apply ConnectedComponent.eq.mpr
    let zu : {z : O.supp | z ≠ ⟨⟨p, Finset.mem_insert_self _ _⟩, hpO⟩} :=
      ⟨⟨⟨u, huIns⟩, huO⟩, fun h => hup (congrArg (fun t => t.1.1) h)⟩
    have hreach := hconn_er zu z₀
    let emb : ((G.induce ((insert p S' : Finset V) : Set V)).induce O.supp |>.induce
        {z : O.supp | z ≠ ⟨⟨p, Finset.mem_insert_self _ _⟩, hpO⟩}) →g G.induce (S' : Set V) :=
      { toFun := fun t => ⟨t.1.1.1, (Finset.mem_insert.mp t.1.1.2).resolve_left
          (fun h => t.2 (Subtype.ext (Subtype.ext h)))⟩
        map_rel' := id }
    exact hreach.map emb

/-- Helper: deleting 1 vertex from the `n`-shore of `K_{m, n}` (`m ≥ 1`, `n ≥ 3`) leaves a CONNECTED
graph `K_{m, n - 1}`! -/
lemma completeBipartiteGraph_delete_inr_connected {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (j₀ : Fin n) :
    ((completeBipartiteGraph (Fin m) (Fin n)).induce {x | x ≠ Sum.inr j₀}).Connected := by
  have : Nonempty {x : Fin m ⊕ Fin n | x ≠ Sum.inr j₀} :=
    ⟨⟨Sum.inl ⟨0, by omega⟩, by simp⟩⟩
  let a₀ : {x : Fin m ⊕ Fin n | x ≠ Sum.inr j₀} := ⟨Sum.inl ⟨0, by omega⟩, by simp⟩
  have hex_b : ∃ j₁ : Fin n, j₁ ≠ j₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = j₀
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hex_b with ⟨j₁, hj₁⟩
  let b₁ : {x : Fin m ⊕ Fin n | x ≠ Sum.inr j₀} := ⟨Sum.inr j₁, fun h => hj₁ (Sum.inr.inj h)⟩
  have ha0b1 : ((completeBipartiteGraph (Fin m) (Fin n)).induce {x | x ≠ Sum.inr j₀}).Adj a₀ b₁ := by
    simp [a₀, b₁]
  have hreach_a0 : ∀ u : {x : Fin m ⊕ Fin n | x ≠ Sum.inr j₀},
      ((completeBipartiteGraph (Fin m) (Fin n)).induce {x | x ≠ Sum.inr j₀}).Reachable a₀ u := by
    rintro ⟨i | j, hu⟩
    · have hadj : ((completeBipartiteGraph (Fin m) (Fin n)).induce {x | x ≠ Sum.inr j₀}).Adj b₁ ⟨.inl i, hu⟩ := by
        simp [b₁]
      exact ha0b1.reachable.trans hadj.reachable
    · have hadj : ((completeBipartiteGraph (Fin m) (Fin n)).induce {x | x ≠ Sum.inr j₀}).Adj a₀ ⟨.inr j, hu⟩ := by
        simp [a₀]
      exact hadj.reachable
  exact ⟨fun u v => (hreach_a0 u).symm.trans (hreach_a0 v)⟩

/-- Helper: an exceptional biclique `H ≃g K_{m, 2b - m}` can always be oriented with `m ≤ b`
(so `2b - m ≥ 3` whenever `b ≥ 2` and `m` is odd!). -/
lemma exceptionalBiclique_orient {b : ℕ} {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hb2 : 2 ≤ b) (h : IsExceptionalBicliqueAt b H) :
    ∃ (m : ℕ), Odd m ∧ 1 ≤ m ∧ m ≤ b ∧ 3 ≤ 2 * b - m ∧
      Nonempty (H ≃g completeBipartiteGraph (Fin m) (Fin (2 * b - m))) := by
  rcases h with ⟨m, hodd, hm1, hm2, ⟨φ⟩⟩
  by_cases hle : m ≤ b
  · refine ⟨m, hodd, hm1, hle, ?_, ⟨φ⟩⟩
    rcases hodd with ⟨k, hk⟩; omega
  · let m' := 2 * b - m
    have hodd' : Odd m' := by rcases hodd with ⟨k, hk⟩; exact ⟨b - k - 1, by omega⟩
    have hm1' : 1 ≤ m' := by omega
    have hle' : m' ≤ b := by omega
    have hn3' : 3 ≤ 2 * b - m' := by rcases hodd' with ⟨k, hk⟩; omega
    have heq : 2 * b - m' = m := by omega
    let sw : completeBipartiteGraph (Fin m) (Fin (2 * b - m)) ≃g
        completeBipartiteGraph (Fin m') (Fin (2 * b - m')) :=
      { toFun := Sum.elim (fun i => .inr (Fin.cast heq.symm i)) (fun j => .inl j)
        invFun := Sum.elim (fun j => .inr j) (fun i => .inl (Fin.cast heq i))
        left_inv := by rintro (i | j) <;> simp
        right_inv := by rintro (j | i) <;> simp
        map_rel_iff' := by rintro (i | j) (i' | j') <;> simp }
    exact ⟨m', hodd', hm1', hle', hn3', ⟨φ.trans sw⟩⟩

/-- **Core Theorem of Section 6.2 (Avoid-generalized)**: At a lexicographic optimizer `(c, iL)` of
`CleanFamilyAvoid G r s iS X v_f_opt P` (where any `v_f` with `v_f_opt = some v_f` lies in `B₀`
with `deg_B(v_f) ≤ 1`, every `B₀`-neighbor `u` of `v_f` has `deg_B(u) < 2b - 1`, and `v_f` misses
every immovable vertex of `X₀`), `B = Bset G c iS` is CLEAN! -/
theorem clean_of_lex_minimizer_avoid {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} (hmin : IsMinCounterexample r s G) {iS X : Fin r}
    {v_f_opt : Option V} {P : (V → Fin r) → Fin r → Prop}
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P)
    {c : V → Fin r} {iL : Fin r} (hP : P c iL)
    (hb2 : 2 ≤ inaccCount G c iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c iS) f)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c iS X ≤ Phi G f c' iS X)
    (hmax_lg : ∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
      largePayerCount G r c' iS ≤ largePayerCount G r c iS)
    (hmin_exc : ∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
      largePayerCount G r c' iS = largePayerCount G r c iS →
      excBicliqueCount G c iS ≤ excBicliqueCount G c' iS)
    (hvf : ∀ v_f, v_f_opt = some v_f →
      v_f ∈ Bset G c iS ∧
      degIn G (Bset G c iS) v_f ≤ 1 ∧
      (∀ u ∈ Bset G c iS, G.Adj u v_f → degIn G (Bset G c iS) u < 2 * inaccCount G c iS - 1) ∧
      (∀ x ∈ colorClass c X, ¬ IsMovable G c iS x → ¬ G.Adj x v_f)) :
    IsClean G c iS := by
  have hmax := (hfam.valid c iL hP).1
  have htarg := (hfam.valid c iL hP).2
  have hnear := hmax.1
  have hXacc := htarg.mem_acc
  have hore := hmin.hadm.1
  let a := accCount G c iS
  let b := inaccCount G c iS
  have hr : a + b = r := accCount_add_inaccCount G c iS
  have hbr : b < r := by have := accCount_pos G c iS; omega
  let X₀ := colorClass c X
  let B₀ := Bset G c iS
  have hdisjXB : Disjoint X₀ B₀ := CleanState.disj_X0_B0 hXacc
  -- Suppose for contradiction there is an exceptional biclique component `Q₀` of `G[B₀]`!
  by_contra hnot_clean
  unfold IsClean at hnot_clean
  push Not at hnot_clean
  rcases hnot_clean with ⟨Q₀, hQ₀_exc⟩
  obtain ⟨m₀, hm₀_odd, hm₀_ge1, hm₀_leb, hn₀_ge3, ⟨φ₀⟩⟩ := exceptionalBiclique_orient hb2 hQ₀_exc
  let Comp := (G.induce (B₀ : Set V)).ConnectedComponent
  let compSet : Comp → Finset V := fun K =>
    Finset.univ.filter (fun u : V => ∃ h : u ∈ B₀, (⟨u, h⟩ : ↥(B₀ : Set V)) ∈ K.supp)
  have hcompSet_sub : ∀ K : Comp, compSet K ⊆ B₀ := fun K u hu => (Finset.mem_filter.mp hu).2.choose
  have hcompSet_disj : ∀ {K₁ K₂ : Comp}, K₁ ≠ K₂ → Disjoint (compSet K₁) (compSet K₂) := by
    intro K₁ K₂ hne; rw [Finset.disjoint_left]; intro u h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨huB, hK1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨_, hK2⟩
    rw [ConnectedComponent.mem_supp_iff] at hK1 hK2
    exact hne (hK1.symm.trans hK2)
  -- `M₀` (`inl` shore of `Q₀`, size `m₀`) and `S₀` (`inr` shore of `Q₀`, size `2b - m₀ ≥ 3`)!
  let M₀ : Finset V := Finset.univ.image (fun i : Fin m₀ => (φ₀.symm (.inl i)).1.1)
  let S₀ : Finset V := Finset.univ.image (fun j : Fin (2 * b - m₀) => (φ₀.symm (.inr j)).1.1)
  have hM₀_sub : M₀ ⊆ compSet Q₀ := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ₀.symm (.inl i)).1.2, (φ₀.symm (.inl i)).2⟩
  have hS₀_sub : S₀ ⊆ compSet Q₀ := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ₀.symm (.inr j)).1.2, (φ₀.symm (.inr j)).2⟩
  have hM₀_card : M₀.card = m₀ := by
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => Sum.inl.inj (φ₀.symm.injective (Subtype.ext (Subtype.ext h)))),
      Finset.card_univ, Fintype.card_fin]
  have hS₀_card : S₀.card = 2 * b - m₀ := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => Sum.inr.inj (φ₀.symm.injective (Subtype.ext (Subtype.ext h)))),
      Finset.card_univ, Fintype.card_fin]
  have hQ₀_part : compSet Q₀ = M₀ ∪ S₀ := by
    ext u; constructor
    · intro hu; rcases (Finset.mem_filter.mp hu).2 with ⟨huB, huQ⟩
      cases hφ : φ₀ ⟨⟨u, huB⟩, huQ⟩ with
      | inl i =>
        refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩))
        have h1 := congrArg (fun z : Q₀.supp => z.1.1) (φ₀.symm_apply_apply ⟨⟨u, huB⟩, huQ⟩)
        rw [hφ] at h1; exact h1
      | inr j =>
        refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩))
        have h1 := congrArg (fun z : Q₀.supp => z.1.1) (φ₀.symm_apply_apply ⟨⟨u, huB⟩, huQ⟩)
        rw [hφ] at h1; exact h1
    · intro hu; rcases Finset.mem_union.mp hu with h | h
      · exact hM₀_sub h
      · exact hS₀_sub h
  have hM₀_disj_S₀ : Disjoint M₀ S₀ := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, hEq⟩
    have := φ₀.symm.injective (Subtype.ext (Subtype.ext hEq))
    exact Sum.inl_ne_inr this.symm
  -- Required neighbor set `reqSet K` depends ONLY on `K : Comp`!
  let reqSet : Comp → Finset V := fun K =>
    if K = Q₀ then M₀ else (compSet K).filter (fun u => degIn G B₀ u + a < G.degree u)
  -- Check `M₀` properties at `Q₀`: every `w ∈ M₀` has `degIn G X₀ w = 1`, `degIn G B₀ w = 2b - m₀`, `degIn G B₀ w + a = G.degree w`!
  have hQ₀_props : ∀ u ∈ compSet Q₀,
      degIn G X₀ u = 1 ∧ degIn G B₀ u + a = G.degree u ∧
      (u ∈ M₀ → degIn G B₀ u = 2 * b - m₀) ∧ (u ∈ S₀ → degIn G B₀ u = m₀ ∧ ¬ IsLarge G r u) := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨huB, huQ⟩
    have hdeg_in_Q : ∀ z : Q₀.supp, degIn G B₀ z.1.1 = ((G.induce (B₀ : Set V)).induce Q₀.supp).degree z := by
      intro z
      let HB := G.induce (B₀ : Set V)
      have h1 : HB.degree z.1 = (HB.induce Q₀.supp).degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij
          (fun y hy => ⟨y, by
            have hadj : HB.Adj z.1 y := (HB.mem_neighborFinset _ _).mp hy
            have hz2 := z.2; rw [ConnectedComponent.mem_supp_iff] at hz2 ⊢
            exact (ConnectedComponent.eq.mpr hadj.reachable).symm.trans hz2⟩)
          (fun y hy => ((HB.induce Q₀.supp).mem_neighborFinset z _).mpr ((HB.mem_neighborFinset _ _).mp hy))
          (fun _ _ _ _ h => congrArg (fun t : Q₀.supp => t.1) h)
          (fun y hy => ⟨y.1, (HB.mem_neighborFinset _ _).mpr (((HB.induce Q₀.supp).mem_neighborFinset z y).mp hy), Subtype.ext rfl⟩)
      have h2 : HB.degree z.1 = degIn G B₀ z.1.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; unfold degIn
        refine Finset.card_bij (fun y _ => y.1)
          (fun y hy => mem_N_in.mpr ⟨(HB.mem_neighborFinset _ _).mp hy, y.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (mem_N_in.mp hy).2⟩, (HB.mem_neighborFinset _ _).mpr (mem_N_in.mp hy).1, rfl⟩)
      rw [← h2, h1]
    have hdu_match : match φ₀ ⟨⟨u, huB⟩, huQ⟩ with | .inl _ => degIn G B₀ u = 2 * b - m₀ | .inr _ => degIn G B₀ u = m₀ := by
      have hdeg := (hdeg_in_Q ⟨⟨u, huB⟩, huQ⟩).trans (φ₀.degree_eq ⟨⟨u, huB⟩, huQ⟩).symm
      cases hφ : φ₀ ⟨⟨u, huB⟩, huQ⟩ with
      | inl i => rw [hφ] at hdeg; exact hdeg.trans (degree_completeBipartiteGraph_inl m₀ (2 * b - m₀) i)
      | inr j => rw [hφ] at hdeg; exact hdeg.trans (degree_completeBipartiteGraph_inr m₀ (2 * b - m₀) j)
    have hex_v : ∃ v : Q₀.supp, G.Adj u v.1.1 ∧ degIn G B₀ u + degIn G B₀ v.1.1 = 2 * b := by
      cases hφ : φ₀ ⟨⟨u, huB⟩, huQ⟩ with
      | inl i =>
        let v := φ₀.symm (.inr ⟨0, by omega⟩)
        have huv : ((G.induce (B₀ : Set V)).induce Q₀.supp).Adj ⟨⟨u, huB⟩, huQ⟩ v :=
          φ₀.map_adj_iff.mp (by rw [hφ, RelIso.apply_symm_apply]; simp)
        have hdv : degIn G B₀ v.1.1 = m₀ := by
          rw [hdeg_in_Q v, ← φ₀.degree_eq v]
          dsimp only [v]
          rw [RelIso.apply_symm_apply]
          exact degree_completeBipartiteGraph_inr m₀ (2 * b - m₀) _
        have hdu : degIn G B₀ u = 2 * b - m₀ := by rw [hφ] at hdu_match; exact hdu_match
        exact ⟨v, huv, by omega⟩
      | inr j =>
        let v := φ₀.symm (.inl ⟨0, by omega⟩)
        have huv : ((G.induce (B₀ : Set V)).induce Q₀.supp).Adj ⟨⟨u, huB⟩, huQ⟩ v :=
          φ₀.map_adj_iff.mp (by rw [hφ, RelIso.apply_symm_apply]; simp)
        have hdv : degIn G B₀ v.1.1 = 2 * b - m₀ := by
          rw [hdeg_in_Q v, ← φ₀.degree_eq v]
          dsimp only [v]
          rw [RelIso.apply_symm_apply]
          exact degree_completeBipartiteGraph_inl m₀ (2 * b - m₀) _
        have hdu : degIn G B₀ u = m₀ := by rw [hφ] at hdu_match; exact hdu_match
        exact ⟨v, huv, by omega⟩
    rcases hex_v with ⟨v, huv, hsum⟩
    have htight := (ore_Bset_tight hore huB v.1.2 huv hsum).1
    have hduA := degIn_Aset_add_degIn_Bset G c iS u
    have hduX1 : degIn G X₀ u = 1 := htight X hXacc
    have hduA_eq : degIn G (Aset G c iS) u = a := by
      have h1 := degIn_Aset_ge_accCount huB
      have h2 := degIn_Aset_ge_accCount v.1.2
      have h3 := degIn_Aset_add_degIn_Bset G c iS v.1.1
      have h4 := hore u v.1.1 huv
      have hr := accCount_add_inaccCount G c iS
      dsimp only [a, b, B₀] at *; omega
    refine ⟨hduX1, by dsimp only [B₀] at hduA ⊢; omega, fun huM => ?_, fun huS => ?_⟩
    · rcases Finset.mem_image.mp huM with ⟨i, _, hi⟩
      have hφ : φ₀ ⟨⟨u, huB⟩, huQ⟩ = .inl i := by
        have : (⟨⟨u, huB⟩, huQ⟩ : Q₀.supp) = φ₀.symm (.inl i) := Subtype.ext (Subtype.ext hi.symm)
        rw [this, RelIso.apply_symm_apply]
      rw [hφ] at hdu_match; exact hdu_match
    · rcases Finset.mem_image.mp huS with ⟨j, _, hj⟩
      have hφ : φ₀ ⟨⟨u, huB⟩, huQ⟩ = .inr j := by
        have : (⟨⟨u, huB⟩, huQ⟩ : Q₀.supp) = φ₀.symm (.inr j) := Subtype.ext (Subtype.ext hj.symm)
        rw [this, RelIso.apply_symm_apply]
      have hdm : degIn G B₀ u = m₀ := by rw [hφ] at hdu_match; exact hdu_match
      have hr := accCount_add_inaccCount G c iS
      exact ⟨hdm, fun hlg => by unfold IsLarge at hlg; dsimp only [a, b, B₀] at *; omega⟩
  -- Define remnant predicate for a visited node `K` sitting inside a current payer set `Dcur`:
  -- Every remnant `Rem` is a nonempty connected subset of `Dcur` which is an exact connected component of
  -- `G[Dcur]`, NOT an exceptional biclique (always contains a deficient vertex!), and is EITHER:
  -- - `hard`: contains a vertex `x_ins ∈ X₀` with `degIn G Rem x_ins + a < G.degree x_ins`, OR
  -- - `bic`: has `|Rem| = 2b - 1`, `reqSet K ⊆ Rem`, `∀ u ∈ reqSet K, degIn G Rem u + a + 1 = G.degree u`,
  --   `∀ u ∈ Rem \ reqSet K, degIn G Rem u + a = G.degree u`, and `(b = 2 → ∃ z ∈ reqSet K, IsLarge G r z)`.
  let IsHardRem : Finset V → Prop := fun Rem =>
    ∃ x_ins ∈ Rem, x_ins ∈ X₀ ∧ degIn G Rem x_ins + a < G.degree x_ins
  let IsBicRem : Comp → Finset V → Prop := fun K Rem =>
    Rem.card = 2 * b - 1 ∧
    (reqSet K).Nonempty ∧ reqSet K ⊆ Rem ∧
    (∀ u ∈ reqSet K, degIn G Rem u + a + 1 = G.degree u) ∧
    (∀ u ∈ Rem \ reqSet K, degIn G Rem u + a = G.degree u) ∧
    (b = 2 → ∃ z ∈ reqSet K, IsLarge G r z)
  -- Structure of a valid exploration branch ending at an active node `K_cur : Comp`!
  -- `visited : Finset Comp` contains all nodes on the branch (`Q₀ ∈ visited`, `K_cur ∈ visited`).
  -- Each earlier node `K ∈ visited.erase K_cur` has an exact component `rem K ⊆ cs.st.D` satisfying `IsHardRem ∨ IsBicRem K`.
  -- The active node `K_cur` has an exact component `actComp ⊆ cs.st.D` (equal to `compSet Q₀` if `K_cur = Q₀`,
  -- or `insert x_last (compSet K_cur)` if `K_cur ≠ Q₀`), plus `trials ⊆ compSet K_cur` of size `≥ 3` (at `Q₀`)
  -- or `≥ 2` (at non-root!), where EVERY `v ∈ trials` is nonlarge, deletable, solo at some `x ∈ X₀ \ cs.OutX`!
  -- And EVERY `K ∉ visited` is completely untouched (`compSet K ⊆ cs.st.D` is an exact component of `G[cs.st.D]`)!
  let IsCompOf : Finset V → Finset V → Prop := fun Dcur Cset =>
    Cset.Nonempty ∧ Cset ⊆ Dcur ∧ (G.induce (Cset : Set V)).Connected ∧
    ∀ u ∈ Cset, ∀ w ∈ Dcur, G.Adj u w → w ∈ Cset
  let ValidBranchAt : Comp → Finset Comp → Prop := fun K_cur visited =>
    ∃ (cs : CleanState G c iS X)
      (rem : Comp → Finset V) (actComp trials : Finset V),
      Q₀ ∈ visited ∧ K_cur ∈ visited ∧
      (∀ u ∈ cs.OutX, ¬ IsLarge G r u) ∧
      -- Exact partition of `cs.st.D`:
      (∀ K ∈ visited.erase K_cur, IsCompOf cs.st.D (rem K) ∧ (IsHardRem (rem K) ∨ IsBicRem K (rem K))) ∧
      IsCompOf cs.st.D actComp ∧
      (∀ K : Comp, K ∉ visited → IsCompOf cs.st.D (compSet K)) ∧
      (∀ u ∈ cs.st.D, u ∈ actComp ∨ (∃ K ∈ visited.erase K_cur, u ∈ rem K) ∨
        (∃ K : Comp, K ∉ visited ∧ u ∈ compSet K)) ∧
      -- Pairwise disjointness between `actComp`, `rem K`, and untouched `compSet K'`:
      (∀ K ∈ visited.erase K_cur, Disjoint actComp (rem K)) ∧
      (∀ K : Comp, K ∉ visited → Disjoint actComp (compSet K)) ∧
      (∀ K₁ ∈ visited.erase K_cur, ∀ K₂ ∈ visited.erase K_cur, K₁ ≠ K₂ → Disjoint (rem K₁) (rem K₂)) ∧
      (∀ K₁ ∈ visited.erase K_cur, ∀ K₂ : Comp, K₂ ∉ visited → Disjoint (rem K₁) (compSet K₂)) ∧
      -- No earlier departure sees any untouched original payer `u ∈ compSet K` (`K ∉ visited`)
      -- nor any `u ∈ compSet K_cur` (actually automatic: `InX ⊆ ⋃_{K ∈ visited} compSet K`!):
      (∀ v ∈ cs.InX, ∃ K ∈ visited, v ∈ compSet K) ∧
      -- Every earlier departure `v ∈ cs.InX` misses every unused `y ∈ X₀ \ cs.OutX`:
      (∀ v ∈ cs.InX, ∀ y ∈ X₀ \ cs.OutX, ¬ G.Adj v y) ∧
      -- Root/non-root active component shape and `v_f_opt` avoidance:
      (K_cur = Q₀ → actComp = compSet Q₀) ∧
      (K_cur ≠ Q₀ → ∃ x_in ∈ actComp, x_in ∈ cs.OutX) ∧
      (∀ v_f, v_f_opt = some v_f → (∀ u ∈ cs.InX, ¬ G.Adj u v_f) ∧ v_f ∉ cs.InX) ∧
      -- Active node data (`trials` & `reqSet K_cur`):
      (reqSet K_cur).Nonempty ∧
      (∀ w ∈ reqSet K_cur, degIn G X₀ w ≤ if K_cur = Q₀ then 1 else 2) ∧
      trials ⊆ compSet K_cur ∧ trials ⊆ actComp ∧
      (if K_cur = Q₀ then 3 else 2) ≤ trials.card ∧
      (∀ v ∈ trials, ¬ IsLarge G r v ∧ cs.st.IsDeletable v ∧
        ∃ x ∈ X₀ \ cs.OutX, cs.st.IsSolo v x ∧
          -- Deleting `v` from `actComp` leaves a remnant `actComp.erase v` which is `IsCompOf (cs.st.D.erase v)`
          -- and satisfies `IsHardRem ∨ IsBicRem K_cur`!
          (IsCompOf (cs.st.D.erase v) (actComp.erase v) ∧
            (IsHardRem (actComp.erase v) ∨ IsBicRem K_cur (actComp.erase v))))
  -- Helper 1: Inside ANY `TermState` `st`, no `IsCompOf st.D Rem` satisfying `IsHardRem Rem ∨ IsBicRem K Rem`
  -- can be an exceptional biclique component of `G[st.D]`!
  have hrem_not_exc : ∀ (st : TermState G c iS X) (Rem : Finset V) (K : Comp),
      IsCompOf st.D Rem → (IsHardRem Rem ∨ IsBicRem K Rem) →
      ∀ (C : (G.induce (st.D : Set V)).ConnectedComponent),
        (∀ u : V, (∃ h : u ∈ st.D, (⟨u, h⟩ : ↥(st.D : Set V)) ∈ C.supp) ↔ u ∈ Rem) →
        ¬ IsExceptionalBicliqueAt b ((G.induce (st.D : Set V)).induce C.supp) := by
    intro st Rem K hcomp hrem C hC_eq hExc
    rcases hrem with ⟨x_ins, hx_Rem, _, hx_def⟩ | ⟨hcard_Rem, _⟩
    · rcases hExc with ⟨m, hodd, hm1, hm2, ⟨φ⟩⟩
      rcases (hC_eq x_ins).mpr hx_Rem with ⟨hxD, hxC⟩
      have hsat := (st.exceptionalBiclique_in_D_props hore hb2 hXacc C hodd hm1 hm2 φ hxC).2.2.1
      have hdeg_eq : degIn G st.D x_ins = degIn G Rem x_ins := by
        unfold degIn; congr 1; ext w
        simp only [mem_N_in]
        exact ⟨fun ⟨hadj, hwD⟩ => ⟨hadj, hcomp.2.2.2 x_ins hx_Rem w hwD hadj⟩,
          fun ⟨hadj, hwR⟩ => ⟨hadj, hcomp.2.1 hwR⟩⟩
      dsimp only at hsat; rw [hdeg_eq] at hsat
      dsimp only [a] at hx_def; omega
    · rcases hExc with ⟨m, _, hm1, hm2, ⟨φ⟩⟩
      have hcardC : Fintype.card C.supp = 2 * b := by
        have hc := Fintype.card_congr φ.toEquiv
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc; omega
      have hbij : Fintype.card C.supp = Rem.card := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun z _ => z.1.1)
          (fun z _ => (hC_eq z.1.1).mp ⟨z.1.2, z.2⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
          (fun y hy => by
            rcases (hC_eq y).mpr hy with ⟨hyD, hyC⟩
            exact ⟨⟨⟨y, hyD⟩, hyC⟩, Finset.mem_univ _, rfl⟩)
      omega
  -- Helper 2: Any two `IsCompOf Dcur` sharing a vertex are EQUAL!
  have hcomp_eq_of_mem : ∀ {Dcur C₁ C₂ : Finset V},
      IsCompOf Dcur C₁ → IsCompOf Dcur C₂ → ∀ u, u ∈ C₁ → u ∈ C₂ → C₁ = C₂ := by
    intro Dcur C₁ C₂ h1 h2 u hu1 hu2
    have hreach_in : ∀ {A B : Finset V}, IsCompOf Dcur A → IsCompOf Dcur B → u ∈ A → u ∈ B → A ⊆ B := by
      intro A B hA hB huA huB x hxA
      obtain ⟨q⟩ := hA.2.2.1 ⟨u, huA⟩ ⟨x, hxA⟩
      have hwalk : ∀ {p₁ p₂ : ↥(A : Set V)}, (G.induce (A : Set V)).Walk p₁ p₂ → p₁.1 ∈ B → p₂.1 ∈ B := by
        intro p₁ p₂ r
        induction r with
        | nil => exact id
        | @cons p₁ p₂ p₃ h12 _ ih =>
          intro hp1B
          exact ih (hB.2.2.2 p₁.1 hp1B p₂.1 (hA.2.1 p₂.2) h12)
      exact hwalk q huB
    exact Finset.Subset.antisymm (hreach_in h1 h2 hu1 hu2) (hreach_in h2 h1 hu2 hu1)
  -- Helper 3: Every `K : Comp` satisfies `IsCompOf B₀ (compSet K)`.
  have hcompSet_isComp : ∀ K : Comp, IsCompOf B₀ (compSet K) := by
    intro K
    obtain ⟨w₀, hw₀⟩ := K.exists_rep
    have hw₀' : (G.induce (B₀ : Set V)).connectedComponentMk w₀ = K := hw₀
    have hw₀_supp : w₀ ∈ K.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hw₀'
    refine ⟨⟨w₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₀.2, hw₀_supp⟩⟩, hcompSet_sub K, ?_, ?_⟩
    · have : Nonempty ↥(compSet K : Set V) :=
        ⟨⟨w₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₀.2, hw₀_supp⟩⟩⟩
      refine ⟨fun x y => ?_⟩
      rcases (Finset.mem_filter.mp x.2).2 with ⟨hxB, hxK⟩
      rcases (Finset.mem_filter.mp y.2).2 with ⟨hyB, hyK⟩
      rw [ConnectedComponent.mem_supp_iff] at hxK hyK
      obtain ⟨q⟩ := ConnectedComponent.eq.mp (hxK.trans hyK.symm)
      have hlift : ∀ {p₁ p₂ : ↥(B₀ : Set V)} (r : (G.induce (B₀ : Set V)).Walk p₁ p₂)
          (hp1 : p₁ ∈ K.supp), (G.induce (compSet K : Set V)).Reachable
            ⟨p₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₁.2, hp1⟩⟩
            ⟨p₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₂.2, by
              rw [ConnectedComponent.mem_supp_iff] at hp1 ⊢; exact (ConnectedComponent.eq.mpr r.reachable).symm.trans hp1⟩⟩ := by
        intro p₁ p₂ r
        induction r with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons p₁ p₂ p₃ h12 r' ih =>
          intro hp1
          have hp2 : p₂ ∈ K.supp := by
            rw [ConnectedComponent.mem_supp_iff] at hp1 ⊢
            exact (ConnectedComponent.eq.mpr h12.reachable).symm.trans hp1
          have hstep : (G.induce (compSet K : Set V)).Adj
              ⟨p₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₁.2, hp1⟩⟩
              ⟨p₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₂.2, hp2⟩⟩ := h12
          exact hstep.reachable.trans (ih hp2)
      have hr := hlift q (by rw [ConnectedComponent.mem_supp_iff]; exact hxK)
      simpa using hr
    · intro u hu w hwB huw
      rcases (Finset.mem_filter.mp hu).2 with ⟨huB, huK⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB, ?_⟩
      rw [ConnectedComponent.mem_supp_iff] at huK ⊢
      have hadj : (G.induce (B₀ : Set V)).Adj ⟨u, huB⟩ ⟨w, hwB⟩ := huw
      exact (ConnectedComponent.eq.mpr hadj.reachable).symm.trans huK
  -- Helper 4: `ValidBranchAt Q₀` holds!
  have hbranch_base : ValidBranchAt Q₀ {Q₀} := by
    let cs₀ := CleanState.ofBase hnear hXacc
    have hD0 : cs₀.st.D = B₀ := TermState.D_ofBase hnear hXacc
    have hX0 : cs₀.st.Xset = X₀ := rfl
    refine ⟨cs₀, fun _ => ∅, compSet Q₀, S₀,
      Finset.mem_singleton_self _, Finset.mem_singleton_self _,
      by simp [cs₀, CleanState.ofBase],
      fun K hK => by simp at hK,
      by rw [hD0]; exact hcompSet_isComp Q₀,
      fun K hK => by rw [hD0]; exact hcompSet_isComp K,
      fun u hu => by
        rw [hD0] at hu
        let K := (G.induce (B₀ : Set V)).connectedComponentMk ⟨u, hu⟩
        have huK : u ∈ compSet K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, by rw [ConnectedComponent.mem_supp_iff]⟩
        by_cases hKQ : K = Q₀
        · exact Or.inl (hKQ ▸ huK)
        · exact Or.inr (Or.inr ⟨K, fun h => hKQ (Finset.mem_singleton.mp h), huK⟩),
      fun K hK => by simp at hK,
      fun K hK => hcompSet_disj (fun h => hK (Finset.mem_singleton.mpr h.symm)),
      fun K₁ hK₁ => by simp at hK₁,
      fun K₁ hK₁ => by simp at hK₁,
      by simp [cs₀, CleanState.ofBase],
      by simp [cs₀, CleanState.ofBase],
      fun _ => rfl,
      fun h => False.elim (h rfl),
      fun _ _ => ⟨by simp [cs₀, CleanState.ofBase], by simp [cs₀, CleanState.ofBase]⟩,
      ?_, ?_, hS₀_sub, hS₀_sub, ?_, ?_⟩
    · simp only [reqSet, ↓reduceIte]
      exact Finset.card_pos.mp (by rw [hM₀_card]; omega)
    · intro w hw; simp only [reqSet, ↓reduceIte] at hw ⊢
      have := (hQ₀_props w (hM₀_sub hw)).1; omega
    · simp only [↓reduceIte, hS₀_card]; omega
    · intro v hvS
      have hvQ : v ∈ compSet Q₀ := hS₀_sub hvS
      have hvB : v ∈ B₀ := hcompSet_sub Q₀ hvQ
      have hvD : v ∈ cs₀.st.D := by rwa [hD0]
      have hvp := hQ₀_props v hvQ
      have hv_nl : ¬ IsLarge G r v := (hvp.2.2.2 hvS).2
      -- `v` is deletable from `B₀` by `balance_delete_from_exceptional`!
      have hv_del : cs₀.st.IsDeletable v := by
        refine ⟨hvD, ?_⟩
        rcases (Finset.mem_filter.mp hvQ).2 with ⟨hvB', hvQ_supp⟩
        have hcolB : (G.induce (B₀ : Set V)).Colorable b := by
          let eB : inaccClasses G c iS ≃ Fin b := Fintype.equivFinOfCardEq (Fintype.card_coe _)
          refine ⟨Coloring.mk (fun z : ↥(B₀ : Set V) => eB ⟨c z.1, (Finset.mem_filter.mp z.2).2⟩) ?_⟩
          intro z₁ z₂ h12 hEq
          have hcv : c z₁.1 = c z₂.1 := congrArg Subtype.val (eB.injective hEq)
          exact hnear.2.1 z₁.1 z₂.1 h12 hcv
        have hcardB : Fintype.card ↥(B₀ : Set V) = b * s + 1 := by
          simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact (card_Aset_and_Bset hnear hmin.hfail).2
        have horeB : HasOreDegreeLe (G.induce (B₀ : Set V)) (2 * b) := by
          have := cs₀.st.ore_D hore hXacc
          have hIso : G.induce (cs₀.st.D : Set V) ≃g G.induce (B₀ : Set V) :=
            { toFun := fun z => ⟨z.1, hD0 ▸ z.2⟩
              invFun := fun z => ⟨z.1, hD0.symm ▸ z.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl
              map_rel_iff' := Iff.rfl }
          intro z₁ z₂ h12
          have h1 := hIso.symm.degree_eq z₁
          have h2 := hIso.symm.degree_eq z₂
          have h3 := this (hIso.symm z₁) (hIso.symm z₂) (hIso.symm.map_adj_iff.mpr h12)
          rw [h1, h2] at h3; exact h3
        have hbal := balance_delete_from_exceptional hmin (G.induce (B₀ : Set V)) hb2 hbr
          hcardB horeB hcolB Q₀ hQ₀_exc hvQ_supp
        let eDel : G.induce (cs₀.st.D.erase v : Set V) ≃g
            ((G.induce (B₀ : Set V)).induce {u : ↥(B₀ : Set V) | u ≠ ⟨v, hvB'⟩}) :=
          { toFun := fun z => ⟨⟨z.1, hD0 ▸ (Finset.mem_erase.mp z.2).2⟩, fun h => (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h)⟩
            invFun := fun z => ⟨z.1.1, Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), hD0.symm ▸ z.1.2⟩⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            map_rel_iff' := Iff.rfl }
        exact equitablyColorableFin_of_iso_cast eDel hbal
      -- `v` is solo at a unique `x ∈ X₀ = X₀ \ ∅`!
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hvp.1
      have hx_mem : x ∈ N_in G X₀ v := by rw [hx_eq]; exact Finset.mem_singleton_self x
      have hx_X0 : x ∈ X₀ := (mem_N_in.mp hx_mem).2
      refine ⟨hv_nl, hv_del, x, by simp [cs₀, CleanState.ofBase, hx_X0], ⟨hvD, hx_X0, hx_eq⟩, ?_, Or.inr ?_⟩
      · -- `IsCompOf (cs₀.st.D.erase v) ((compSet Q₀).erase v)`
        rcases Finset.mem_image.mp hvS with ⟨j₀, _, hvj⟩
        have hconn_er : (G.induce ((compSet Q₀).erase v : Set V)).Connected := by
          have hc := completeBipartiteGraph_delete_inr_connected hm₀_ge1 hn₀_ge3 j₀
          let eQ : (completeBipartiteGraph (Fin m₀) (Fin (2 * b - m₀))).induce {z | z ≠ .inr j₀} ≃g
              G.induce ((compSet Q₀).erase v : Set V) :=
            { toFun := fun z => ⟨(φ₀.symm z.1).1.1, Finset.mem_erase.mpr
                ⟨fun h => z.2 (φ₀.symm.injective (Subtype.ext (Subtype.ext (h.trans hvj.symm)))),
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ₀.symm z.1).1.2, (φ₀.symm z.1).2⟩⟩⟩
              invFun := fun y =>
                let hy := (Finset.mem_filter.mp (Finset.mem_erase.mp y.2).2).2
                ⟨φ₀ ⟨⟨y.1, hy.choose⟩, hy.choose_spec⟩, fun h => (Finset.mem_erase.mp y.2).1 (by
                  have h1 := congrArg (fun t : Q₀.supp => t.1.1) (congrArg φ₀.symm h)
                  simp only [RelIso.symm_apply_apply] at h1; exact h1.trans hvj)⟩
              left_inv := fun z => Subtype.ext (by
                have h1 : (⟨⟨(φ₀.symm z.1).1.1, _⟩, _⟩ : Q₀.supp) = φ₀.symm z.1 := Subtype.ext (Subtype.ext rfl)
                change φ₀ ⟨⟨(φ₀.symm z.1).1.1, _⟩, _⟩ = z.1
                rw [h1, RelIso.apply_symm_apply])
              right_inv := fun y => Subtype.ext (by
                change (φ₀.symm (φ₀ ⟨⟨y.1, _⟩, _⟩)).1.1 = y.1
                rw [RelIso.symm_apply_apply])
              map_rel_iff' := by
                intro a₁ a₂
                change G.Adj (φ₀.symm a₁.1).1.1 (φ₀.symm a₂.1).1.1 ↔ _
                exact φ₀.symm.map_adj_iff }
          exact connected_of_iso eQ hc
        have hne_er : ((compSet Q₀).erase v).Nonempty := by
          obtain ⟨y⟩ := hconn_er.nonempty; exact ⟨y.1, y.2⟩
        refine ⟨hne_er, by rw [hD0]; exact Finset.erase_subset_erase v (hcompSet_sub Q₀), hconn_er, ?_⟩
        intro u hu w hwD huw
        rw [hD0] at hwD
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwD).1,
          (hcompSet_isComp Q₀).2.2.2 u (Finset.mem_erase.mp hu).2 w (Finset.mem_erase.mp hwD).2 huw⟩
      · -- `IsBicRem Q₀ ((compSet Q₀).erase v)`
        have hQ_card : (compSet Q₀).card = 2 * b := by
          rw [hQ₀_part, Finset.card_union_of_disjoint hM₀_disj_S₀, hM₀_card, hS₀_card]; omega
        have hM_sub_er : M₀ ⊆ (compSet Q₀).erase v := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hM₀_disj_S₀ hu (h ▸ hvS), hM₀_sub hu⟩
        rcases Finset.mem_image.mp hvS with ⟨j₀, _, hvj⟩
        refine ⟨by have := Finset.card_erase_add_one hvQ; omega,
          by simp only [reqSet, ↓reduceIte]; exact Finset.card_pos.mp (by rw [hM₀_card]; omega),
          by simp only [reqSet, ↓reduceIte]; exact hM_sub_er, ?_, ?_, ?_⟩
        · intro u hu; simp only [reqSet, ↓reduceIte] at hu
          rcases Finset.mem_image.mp hu with ⟨i, _, hui⟩
          have huv : G.Adj u v := by
            rw [← hui, ← hvj]
            exact φ₀.symm.map_adj_iff.mpr (by simp)
          have hN_er : N_in G ((compSet Q₀).erase v) u = (N_in G B₀ u).erase v := by
            ext w; simp only [mem_N_in, Finset.mem_erase]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, hcompSet_sub Q₀ h3⟩,
              fun ⟨h1, h2, h3⟩ => ⟨h2, h1, (hcompSet_isComp Q₀).2.2.2 u (hM₀_sub hu) w h3 h2⟩⟩
          have hv_memN : v ∈ N_in G B₀ u := mem_N_in.mpr ⟨huv, hvB⟩
          have h1 : degIn G ((compSet Q₀).erase v) u + 1 = degIn G B₀ u := by
            unfold degIn; rw [hN_er]; exact Finset.card_erase_add_one hv_memN
          have h2 := (hQ₀_props u (hM₀_sub hu)).2.1
          omega
        · intro u hu; simp only [reqSet, ↓reduceIte] at hu
          have huQ : u ∈ compSet Q₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).2
          have huS : u ∈ S₀ := by
            rw [hQ₀_part] at huQ; exact (Finset.mem_union.mp huQ).resolve_left (Finset.mem_sdiff.mp hu).2
          rcases Finset.mem_image.mp huS with ⟨j, _, huj⟩
          have huv_nadj : ¬ G.Adj u v := by
            rw [← huj, ← hvj]; intro hadj
            have := φ₀.symm.map_adj_iff.mp hadj; simp at this
          have hN_er : N_in G ((compSet Q₀).erase v) u = N_in G B₀ u := by
            ext w; simp only [mem_N_in, Finset.mem_erase]
            exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, hcompSet_sub Q₀ h3⟩,
              fun ⟨h1, h2⟩ => ⟨h1, fun h => huv_nadj (h ▸ h1), (hcompSet_isComp Q₀).2.2.2 u huQ w h2 h1⟩⟩
          have h1 : degIn G ((compSet Q₀).erase v) u = degIn G B₀ u := by unfold degIn; rw [hN_er]
          rw [h1]; exact (hQ₀_props u huQ).2.1
        · intro hb_eq2
          have hm1 : m₀ = 1 := by rcases hm₀_odd with ⟨k, hk⟩; omega
          obtain ⟨z, hzM⟩ := Finset.card_pos.mp (by rw [hM₀_card]; omega : 0 < M₀.card)
          refine ⟨z, by simp only [reqSet, ↓reduceIte]; exact hzM, ?_⟩
          have h1 := (hQ₀_props z (hM₀_sub hzM)).2.1
          have h2 := (hQ₀_props z (hM₀_sub hzM)).2.2.1 hzM
          unfold IsLarge; omega
  -- Helper 5: **Branch Step Lemma**: from any `ValidBranchAt K_cur` and any `v ∈ trials` (with its
  -- recipient `x ∈ X₀ \ cs.OutX`), swapping `v ↔ x` lands on SOME `K' : Comp` such that:
  --   - Either `K' ∈ visited` (restoration), OR `K' ∉ visited` AND `ValidBranchAt K'` (fresh arrival!),
  --   - `∀ w ∈ reqSet K', G.Adj x w`, AND
  --   - `N_in G B₀ x \ reqSet K' = {v}`!
  have hbranch_step : ∀ (K_cur : Comp)
      (cs : CleanState G c iS X) (visited : Finset Comp)
      (rem : Comp → Finset V) (actComp trials : Finset V),
      Q₀ ∈ visited → K_cur ∈ visited →
      (∀ u ∈ cs.OutX, ¬ IsLarge G r u) →
      (∀ K ∈ visited.erase K_cur, IsCompOf cs.st.D (rem K) ∧ (IsHardRem (rem K) ∨ IsBicRem K (rem K))) →
      IsCompOf cs.st.D actComp →
      (∀ K : Comp, K ∉ visited → IsCompOf cs.st.D (compSet K)) →
      (∀ u ∈ cs.st.D, u ∈ actComp ∨ (∃ K ∈ visited.erase K_cur, u ∈ rem K) ∨
        (∃ K : Comp, K ∉ visited ∧ u ∈ compSet K)) →
      (∀ K ∈ visited.erase K_cur, Disjoint actComp (rem K)) →
      (∀ K : Comp, K ∉ visited → Disjoint actComp (compSet K)) →
      (∀ K₁ ∈ visited.erase K_cur, ∀ K₂ ∈ visited.erase K_cur, K₁ ≠ K₂ → Disjoint (rem K₁) (rem K₂)) →
      (∀ K₁ ∈ visited.erase K_cur, ∀ K₂ : Comp, K₂ ∉ visited → Disjoint (rem K₁) (compSet K₂)) →
      (∀ v ∈ cs.InX, ∃ K ∈ visited, v ∈ compSet K) →
      (∀ v ∈ cs.InX, ∀ y ∈ X₀ \ cs.OutX, ¬ G.Adj v y) →
      (K_cur = Q₀ → actComp = compSet Q₀) →
      (K_cur ≠ Q₀ → ∃ x_in ∈ actComp, x_in ∈ cs.OutX) →
      (∀ v_f, v_f_opt = some v_f → (∀ u ∈ cs.InX, ¬ G.Adj u v_f) ∧ v_f ∉ cs.InX) →
      trials ⊆ compSet K_cur → trials ⊆ actComp →
      ∀ v ∈ trials,
        ¬ IsLarge G r v → cs.st.IsDeletable v →
        ∀ x ∈ X₀ \ cs.OutX, cs.st.IsSolo v x →
        IsCompOf (cs.st.D.erase v) (actComp.erase v) →
        (IsHardRem (actComp.erase v) ∨ IsBicRem K_cur (actComp.erase v)) →
        ∃ K' : Comp,
          (K' ∈ visited ∨ (K' ∉ visited ∧ ValidBranchAt K' (insert K' visited))) ∧
          (∀ w ∈ reqSet K', G.Adj x w) ∧
          N_in G B₀ x \ reqSet K' = {v} := by
    intro K_cur cs visited rem actComp trials hQ_vis hKc_vis hOut_nl hrem_ok hact_ok hunt_ok hcover_D
      hdisj_ar hdisj_au hdisj_rr hdisj_ru hIn_vis hIn_miss hact_root hact_xout hIn_vf htr_sub htr_act
      v hv_tr hv_nl hv_del x hx_free hsolo hact_er_ok hact_er_rem
    have hv_B0 : v ∈ B₀ := hcompSet_sub K_cur (htr_sub hv_tr)
    have hx_X0 : x ∈ X₀ := (Finset.mem_sdiff.mp hx_free).1
    have hx_immov : ¬ IsMovable G c iS x := by
      intro hmov
      rcases hmov with ⟨_, Y, hYacc, hYX, hmiss⟩
      have hcx : c x = X := (Finset.mem_filter.mp hx_X0).2
      rw [hcx] at hYX
      have hXS : X ≠ iS := by
        intro h; rcases htarg with ⟨ha1, _⟩ | ⟨_, hterm⟩
        · have h1 := Finset.card_erase_add_one hXacc
          have h2 := Finset.card_pos.mpr ⟨Y, Finset.mem_erase.mpr ⟨hYX, hYacc⟩⟩
          unfold accCount at ha1; omega
        · exact hterm.2.1 h
      exact cs.st.solo_immovable hnear hmin.hfail htarg hv_del hsolo
        ⟨hXS, hsolo.2.1, Y, Finset.mem_erase.mpr ⟨hYX, hYacc⟩, hmiss⟩
    have hv_ne_vf : ∀ v_f, v_f_opt = some v_f → v ≠ v_f := by
      intro v_f hvf_eq hEq
      have hvx : G.Adj v x := (mem_N_in.mp (by rw [hsolo.2.2]; exact Finset.mem_singleton_self x)).1
      exact (hvf v_f hvf_eq).2.2.2 x hx_X0 hx_immov (hEq ▸ hvx).symm
    have hv_avoid : ∀ v_f, v_f_opt = some v_f → ¬ G.Adj v v_f := by
      intro v_f hvf_eq hadj
      rcases hvf v_f hvf_eq with ⟨hvf_B0, hvf_deg1, hvf_nbr_lt, hvf_miss_immov⟩
      change degIn G B₀ v_f ≤ 1 at hvf_deg1
      have hvf_D : v_f ∈ cs.st.D := by
        rw [cs.hD_eq]; exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hvf_B0, (hIn_vf v_f hvf_eq).2⟩))
      have hvf_act : v_f ∈ actComp := hact_ok.2.2.2 v (htr_act hv_tr) v_f hvf_D hadj
      by_cases hKQ : K_cur = Q₀
      · have hvf_Q0 : v_f ∈ compSet Q₀ := hact_root hKQ ▸ hvf_act
        have hv_Q0 : v ∈ compSet Q₀ := hact_root hKQ ▸ htr_act hv_tr
        have hdv_lt : degIn G B₀ v < 2 * b - 1 := hvf_nbr_lt v hv_B0 hadj
        rcases (Finset.mem_filter.mp hv_Q0).2 with ⟨hvB', hvQ'⟩
        rcases (Finset.mem_filter.mp hvf_Q0).2 with ⟨hvfB', hvfQ'⟩
        have hsum_2b : degIn G B₀ v + degIn G B₀ v_f = 2 * b := by
          have hadj_Q : ((G.induce (B₀ : Set V)).induce Q₀.supp).Adj ⟨⟨v, hvB'⟩, hvQ'⟩ ⟨⟨v_f, hvfB'⟩, hvfQ'⟩ := hadj
          have hmap := φ₀.map_adj_iff.mpr hadj_Q
          cases hv_side : φ₀ ⟨⟨v, hvB'⟩, hvQ'⟩ with
          | inl i =>
            cases hvf_side : φ₀ ⟨⟨v_f, hvfB'⟩, hvfQ'⟩ with
            | inl i' => rw [hv_side, hvf_side] at hmap; simp at hmap
            | inr j' =>
              have hvM : v ∈ M₀ := by
                refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
                have h1 := congrArg (fun z : Q₀.supp => z.1.1) (φ₀.symm_apply_apply ⟨⟨v, hvB'⟩, hvQ'⟩)
                rw [hv_side] at h1; exact h1
              have hvfS : v_f ∈ S₀ := by
                refine Finset.mem_image.mpr ⟨j', Finset.mem_univ _, ?_⟩
                have h1 := congrArg (fun z : Q₀.supp => z.1.1) (φ₀.symm_apply_apply ⟨⟨v_f, hvfB'⟩, hvfQ'⟩)
                rw [hvf_side] at h1; exact h1
              have h1 := (hQ₀_props v hv_Q0).2.2.1 hvM
              have h2 := ((hQ₀_props v_f hvf_Q0).2.2.2 hvfS).1
              rw [h1, h2]
              exact Nat.sub_add_cancel (Nat.le_trans hm₀_leb (Nat.le_mul_of_pos_left b (by decide)))
          | inr j =>
            cases hvf_side : φ₀ ⟨⟨v_f, hvfB'⟩, hvfQ'⟩ with
            | inr j' => rw [hv_side, hvf_side] at hmap; simp at hmap
            | inl i' =>
              have hvS : v ∈ S₀ := by
                refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
                have h1 := congrArg (fun z : Q₀.supp => z.1.1) (φ₀.symm_apply_apply ⟨⟨v, hvB'⟩, hvQ'⟩)
                rw [hv_side] at h1; exact h1
              have hvfM : v_f ∈ M₀ := by
                refine Finset.mem_image.mpr ⟨i', Finset.mem_univ _, ?_⟩
                have h1 := congrArg (fun z : Q₀.supp => z.1.1) (φ₀.symm_apply_apply ⟨⟨v_f, hvfB'⟩, hvfQ'⟩)
                rw [hvf_side] at h1; exact h1
              have h1 := ((hQ₀_props v hv_Q0).2.2.2 hvS).1
              have h2 := (hQ₀_props v_f hvf_Q0).2.2.1 hvfM
              rw [h1, h2, Nat.add_comm]
              exact Nat.sub_add_cancel (Nat.le_trans hm₀_leb (Nat.le_mul_of_pos_left b (by decide)))
        have h2b1 : 1 ≤ 2 * b := Nat.le_trans (by decide : 1 ≤ 2 * 2) (Nat.mul_le_mul_left 2 hb2)
        have hlt : degIn G B₀ v + degIn G B₀ v_f < 2 * b := by
          calc degIn G B₀ v + degIn G B₀ v_f
              < (2 * b - 1) + 1 := Nat.add_lt_add_of_lt_of_le hdv_lt hvf_deg1
            _ = 2 * b := Nat.sub_add_cancel h2b1
        exact Nat.ne_of_lt hlt hsum_2b
      · rcases hact_xout hKQ with ⟨x_in, hx_in_act, hx_in_Out⟩
        have hx_in_ne_v : x_in ≠ v := fun hEq =>
          Finset.disjoint_left.mp hdisjXB (cs.hOut_sub hx_in_Out) (hEq ▸ hv_B0)
        have hvf_ne_v : v_f ≠ v := hadj.ne.symm
        have hvf_ne_xin : v_f ≠ x_in := fun hEq =>
          Finset.disjoint_left.mp hdisjXB (cs.hOut_sub hx_in_Out) (hEq ▸ hvf_B0)
        obtain ⟨q⟩ := hact_er_ok.2.2.1
          ⟨v_f, Finset.mem_erase.mpr ⟨hvf_ne_v, hvf_act⟩⟩
          ⟨x_in, Finset.mem_erase.mpr ⟨hx_in_ne_v, hx_in_act⟩⟩
        cases q with
        | nil => exact hvf_ne_xin rfl
        | @cons _ w _ hadj_w _ =>
          have hw_ne_v : w.1 ≠ v := (Finset.mem_erase.mp w.2).1
          have hw_D : w.1 ∈ cs.st.D := hact_ok.2.1 (Finset.mem_erase.mp w.2).2
          have hw_B0 : w.1 ∈ B₀ := by
            rw [cs.hD_eq] at hw_D
            rcases Finset.mem_union.mp hw_D with h1 | h2
            · exact (Finset.mem_sdiff.mp h1).1
            · exact False.elim (hvf_miss_immov w.1 (cs.hOut_sub h2) (cs.hOut_immov w.1 h2) hadj_w.symm)
          have hsub_pair : ({v, w.1} : Finset V) ⊆ N_in G B₀ v_f :=
            Finset.insert_subset_iff.mpr ⟨mem_N_in.mpr ⟨hadj.symm, hv_B0⟩,
              Finset.singleton_subset_iff.mpr (mem_N_in.mpr ⟨hadj_w, hw_B0⟩)⟩
          have hcard2 : 2 ≤ degIn G B₀ v_f := by
            have := Finset.card_le_card hsub_pair
            rw [Finset.card_pair hw_ne_v.symm] at this; exact this
          exact absurd (Nat.le_trans hcard2 hvf_deg1) (by decide)
    have hx_nl : ¬ IsLarge G r x :=
      cs.no_large_recipient_avoid hmin hfam hP hb2 hf hmin_phi hmax_lg hv_B0 hv_nl hv_del hsolo hx_X0
        (fun v_f hvf_eq => (hIn_vf v_f hvf_eq).1) hv_avoid
    let cs' := cs.step hmin hmax hb2 htarg hv_B0 hv_nl hv_del hsolo hx_X0
    have hIn'_vf : ∀ v_f, v_f_opt = some v_f → (∀ u ∈ cs'.InX, ¬ G.Adj u v_f) ∧ v_f ∉ cs'.InX := by
      intro v_f hvf_eq
      refine ⟨fun u hu => ?_, fun hmem => ?_⟩
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hv_avoid v_f hvf_eq
        · exact (hIn_vf v_f hvf_eq).1 u hu'
      · rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact hv_ne_vf v_f hvf_eq h1.symm
        · exact (hIn_vf v_f hvf_eq).2 h2
    have hD' : cs'.st.D = insert x (cs.st.D.erase v) :=
      cs.st.D_swap hmax hmin.hfail hore htarg hv_del hsolo
        (cs.st.degIn_D_le_two_mul_b hmin hmax hb2 htarg hv_del hsolo)
    have hOut'_nl : ∀ u ∈ cs'.OutX, ¬ IsLarge G r u := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hx_nl
      · exact hOut_nl u hu'
    have hx_not_Dv : x ∉ cs.st.D.erase v := fun h =>
      (cs.st.mem_D_iff.mp (Finset.mem_erase.mp h).2).1 hsolo.2.1
    have hx_in_D' : x ∈ cs'.st.D := by rw [hD']; exact Finset.mem_insert_self _ _
    -- Unified remnants on `visited` inside `cs.st.D.erase v`:
    let rem' : Comp → Finset V := fun K => if K = K_cur then actComp.erase v else rem K
    have hrem'_ok : ∀ K ∈ visited, IsCompOf (cs.st.D.erase v) (rem' K) ∧
        (IsHardRem (rem' K) ∨ IsBicRem K (rem' K)) := by
      intro K hK
      by_cases hKK : K = K_cur
      · subst hKK; simpa [rem'] using ⟨hact_er_ok, hact_er_rem⟩
      · simp only [rem', hKK, ↓reduceIte]
        have hK_er : K ∈ visited.erase K_cur := Finset.mem_erase.mpr ⟨hKK, hK⟩
        have h1 := (hrem_ok K hK_er).1
        refine ⟨⟨h1.1, fun u hu => Finset.mem_erase.mpr ⟨fun huv => Finset.disjoint_left.mp (hdisj_ar K hK_er) (htr_act hv_tr) (huv ▸ hu), h1.2.1 hu⟩,
          h1.2.2.1, fun u hu w hw huw => h1.2.2.2 u hu w (Finset.mem_erase.mp hw).2 huw⟩, (hrem_ok K hK_er).2⟩
    have hunt'_ok : ∀ K : Comp, K ∉ visited → IsCompOf (cs.st.D.erase v) (compSet K) := by
      intro K hK
      have h1 := hunt_ok K hK
      exact ⟨h1.1, fun u hu => Finset.mem_erase.mpr ⟨fun huv => Finset.disjoint_left.mp (hdisj_au K hK) (htr_act hv_tr) (huv ▸ hu), h1.2.1 hu⟩,
        h1.2.2.1, fun u hu w hw huw => h1.2.2.2 u hu w (Finset.mem_erase.mp hw).2 huw⟩
    have hcover_Dv : ∀ u ∈ cs.st.D.erase v, (∃ K ∈ visited, u ∈ rem' K) ∨ (∃ K : Comp, K ∉ visited ∧ u ∈ compSet K) := by
      intro u hu
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      rcases hcover_D u (Finset.mem_erase.mp hu).2 with h1 | ⟨K, hK, huK⟩ | ⟨K, hK, huK⟩
      · exact Or.inl ⟨K_cur, hKc_vis, by simp [rem', huv, h1]⟩
      · exact Or.inl ⟨K, (Finset.mem_erase.mp hK).2, by simp [rem', (Finset.mem_erase.mp hK).1, huK]⟩
      · exact Or.inr ⟨K, hK, huK⟩
    -- Let `O` be the connected component of `x` in `G[cs'.st.D]`!
    let O : (G.induce (cs'.st.D : Set V)).ConnectedComponent :=
      (G.induce (cs'.st.D : Set V)).connectedComponentMk ⟨x, hx_in_D'⟩
    have hxO : (⟨x, hx_in_D'⟩ : ↥(cs'.st.D : Set V)) ∈ O.supp := by rw [ConnectedComponent.mem_supp_iff]
    let Oset : Finset V := Finset.univ.filter (fun u => ∃ h : u ∈ cs'.st.D, (⟨u, h⟩ : ↥(cs'.st.D : Set V)) ∈ O.supp)
    -- Any hard component of `G[cs'.st.D]` MUST be `O` (since `cs'.st.D \ {x} = cs.st.D.erase v` is balanced)!
    have hdel_x : EquitablyColorableFin ((G.induce (cs'.st.D : Set V)).induce {u | u ≠ ⟨x, hx_in_D'⟩}) b := by
      let eDel : {u : ↥(cs'.st.D : Set V) | u ≠ ⟨x, hx_in_D'⟩} ≃ ↥(cs.st.D.erase v : Set V) :=
        { toFun := fun u => ⟨u.1.1, by
            let v₀ : V := u.1.1
            have hu : v₀ ∈ cs'.st.D := Finset.mem_coe.mp u.1.2; rw [hD'] at hu
            exact (Finset.mem_insert.mp hu).resolve_left (fun h => u.2 (Subtype.ext h))⟩
          invFun := fun u => ⟨⟨u.1, by rw [hD']; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_coe.mp u.2))⟩,
            fun h => by
            have hux : u.1 = x := congrArg Subtype.val h
            exact hx_not_Dv (hux ▸ Finset.mem_coe.mp u.2)⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      exact equitablyColorableFin_of_iso { toEquiv := eDel, map_rel_iff' := Iff.rfl } hv_del.2
    have hcard_D' : Fintype.card ↥(cs'.st.D : Set V) = b * s + 1 := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact cs'.st.card_D hnear hmin.hfail hXacc
    have hhard_is_O : ∀ C : (G.induce (cs'.st.D : Set V)).ConnectedComponent,
        IsHardComp b ((G.induce (cs'.st.D : Set V)).induce C.supp) → C = O := by
      intro C hC
      have hxC := (hardComp_contains_and_deletable hb2 C hC ⟨x, hx_in_D'⟩ (by convert hdel_x) hcard_D').1
      rw [ConnectedComponent.mem_supp_iff] at hxC; exact hxC.symm
    -- Step 1: `O` MUST be a hard component OR an exceptional biclique!
    have hO_obs : IsHardComp b ((G.induce (cs'.st.D : Set V)).induce O.supp) ∨
        IsExceptionalBicliqueAt b ((G.induce (cs'.st.D : Set V)).induce O.supp) := by
      by_contra hneither; push Not at hneither
      have hno_hard : ∀ C : (G.induce (cs'.st.D : Set V)).ConnectedComponent,
          ¬ IsHardComp b ((G.induce (cs'.st.D : Set V)).induce C.supp) := fun C hC =>
        hneither.1 (hhard_is_O C hC ▸ hC)
      have hbal := cs'.st.balance_D_of_no_hardComp hmin hnear hb2 hXacc hno_hard
      obtain ⟨c', iL', hP', hphi', hlg', hexc'⟩ :=
        cs'.extend_mem_P_avoid hfam hP hmin.hfail hf hbal (fun v_f hvf_eq => (hIn'_vf v_f hvf_eq).1)
      have hphi_eq : Phi G f c' iS X = Phi G f c iS X := le_antisymm hphi' (hmin_phi c' iL' hP')
      have hOut_lg0 : (cs'.OutX.filter (IsLarge G r)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u hu => hOut'_nl u hu))
      have hlg_eq : largePayerCount G r c' iS = largePayerCount G r c iS := by omega
      have hexc_ge := hmin_exc c' iL' hP' hphi_eq hlg_eq
      rw [hexc'] at hexc_ge
      -- Every exceptional biclique component `C` of `G[cs'.st.D]` differs from `O`, hence avoids `x`,
      -- hence is an exact component of `G[cs.st.D.erase v]` which cannot be any `rem' K` (by `hrem_not_exc`),
      -- so it MUST equal an untouched `compSet K` (`K ∉ visited`, hence `K ≠ Q₀`)!
      let ExcD' := Finset.univ.filter (fun C : (G.induce (cs'.st.D : Set V)).ConnectedComponent =>
        IsExceptionalBicliqueAt b ((G.induce (cs'.st.D : Set V)).induce C.supp))
      let ExcB0 := Finset.univ.filter (fun K : Comp =>
        IsExceptionalBicliqueAt b ((G.induce (B₀ : Set V)).induce K.supp))
      have hC_to_K : ∀ C ∈ ExcD', ∃ K : Comp, K ∉ visited ∧ K ∈ ExcB0 ∧
          ∀ u : V, (∃ h : u ∈ cs'.st.D, (⟨u, h⟩ : ↥(cs'.st.D : Set V)) ∈ C.supp) ↔ u ∈ compSet K := by
        intro C hC
        have hC_exc : IsExceptionalBicliqueAt b ((G.induce (cs'.st.D : Set V)).induce C.supp) :=
          (Finset.mem_filter.mp hC).2
        have hC_ne_O : C ≠ O := fun h => hneither.2 (h ▸ hC_exc)
        obtain ⟨u₀, hu₀⟩ := C.exists_rep
        have hu₀' : (G.induce (cs'.st.D : Set V)).connectedComponentMk u₀ = C := hu₀
        have hu₀_ne_x : u₀.1 ≠ x := fun h => hC_ne_O (by
          rw [← hu₀']; exact congrArg _ (Subtype.ext h))
        have hu₀_Dv : u₀.1 ∈ cs.st.D.erase v := by
          let v₀ : V := u₀.1
          have h1 : v₀ ∈ cs'.st.D := Finset.mem_coe.mp u₀.2; rw [hD'] at h1
          exact (Finset.mem_insert.mp h1).resolve_left hu₀_ne_x
        have hC_as_comp : IsCompOf cs'.st.D
            (Finset.univ.filter (fun u => ∃ h : u ∈ cs'.st.D, (⟨u, h⟩ : ↥(cs'.st.D : Set V)) ∈ C.supp)) := by
          refine ⟨⟨u₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀.2, by rw [ConnectedComponent.mem_supp_iff]; exact hu₀'⟩⟩,
            fun u hu => (Finset.mem_filter.mp hu).2.choose, ?_, ?_⟩
          · have : Nonempty ↥((Finset.univ.filter (fun u => ∃ h : u ∈ cs'.st.D, (⟨u, h⟩ : ↥(cs'.st.D : Set V)) ∈ C.supp)) : Set V) :=
              ⟨⟨u₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀.2, by rw [ConnectedComponent.mem_supp_iff]; exact hu₀'⟩⟩⟩
            refine ⟨fun y₁ y₂ => ?_⟩
            rcases (Finset.mem_filter.mp y₁.2).2 with ⟨h1, h1C⟩
            rcases (Finset.mem_filter.mp y₂.2).2 with ⟨h2, h2C⟩
            rw [ConnectedComponent.mem_supp_iff] at h1C h2C
            obtain ⟨q⟩ := ConnectedComponent.eq.mp (h1C.trans h2C.symm)
            have hlift : ∀ {p₁ p₂ : ↥(cs'.st.D : Set V)} (r : (G.induce (cs'.st.D : Set V)).Walk p₁ p₂)
                (hp1 : p₁ ∈ C.supp), (G.induce ((Finset.univ.filter (fun u => ∃ h : u ∈ cs'.st.D, (⟨u, h⟩ : ↥(cs'.st.D : Set V)) ∈ C.supp)) : Set V)).Reachable
                  ⟨p₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₁.2, hp1⟩⟩
                  ⟨p₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₂.2, by
                    rw [ConnectedComponent.mem_supp_iff] at hp1 ⊢; exact (ConnectedComponent.eq.mpr r.reachable).symm.trans hp1⟩⟩ := by
              intro p₁ p₂ r; induction r with
              | nil => intro _; exact SimpleGraph.Reachable.refl _
              | @cons p₁ p₂ p₃ h12 _ ih =>
                intro hp1
                have hp2 : p₂ ∈ C.supp := by
                  rw [ConnectedComponent.mem_supp_iff] at hp1 ⊢
                  exact (ConnectedComponent.eq.mpr h12.reachable).symm.trans hp1
                exact (show (G.induce ((Finset.univ.filter (fun u => ∃ h : u ∈ cs'.st.D, (⟨u, h⟩ : ↥(cs'.st.D : Set V)) ∈ C.supp)) : Set V)).Adj ⟨p₁.1, _⟩ ⟨p₂.1, _⟩ from h12).reachable.trans (ih hp2)
            simpa using hlift q (by rw [ConnectedComponent.mem_supp_iff]; exact h1C)
          · intro u hu w hwD huw
            rcases (Finset.mem_filter.mp hu).2 with ⟨huD, huC⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwD, ?_⟩
            rw [ConnectedComponent.mem_supp_iff] at huC ⊢
            exact (ConnectedComponent.eq.mpr (show (G.induce (cs'.st.D : Set V)).Adj ⟨u, huD⟩ ⟨w, hwD⟩ from huw).reachable).symm.trans huC
        have hx_not_C : ∀ w, (∃ h : w ∈ cs'.st.D, (⟨w, h⟩ : ↥(cs'.st.D : Set V)) ∈ C.supp) → w ≠ x := by
          rintro w ⟨hwD, hwC⟩ rfl
          rw [ConnectedComponent.mem_supp_iff] at hwC
          exact hC_ne_O hwC.symm
        let Cset := Finset.univ.filter (fun u => ∃ h : u ∈ cs'.st.D, (⟨u, h⟩ : ↥(cs'.st.D : Set V)) ∈ C.supp)
        have hC_comp_Dv : IsCompOf (cs.st.D.erase v) Cset := by
          refine ⟨hC_as_comp.1, fun u hu => ?_, hC_as_comp.2.2.1, fun u hu w hw huw =>
            hC_as_comp.2.2.2 u hu w (by rw [hD']; exact Finset.mem_insert.mpr (Or.inr hw)) huw⟩
          have huD' : u ∈ cs'.st.D := hC_as_comp.2.1 hu
          rw [hD'] at huD'
          exact (Finset.mem_insert.mp huD').resolve_left (hx_not_C u (Finset.mem_filter.mp hu).2)
        rcases hcover_Dv u₀.1 hu₀_Dv with ⟨K, hK, hu₀K⟩ | ⟨K, hK, hu₀K⟩
        · exfalso
          have hEq := hcomp_eq_of_mem hC_comp_Dv (hrem'_ok K hK).1 u₀.1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀.2, by rw [ConnectedComponent.mem_supp_iff]; exact hu₀'⟩) hu₀K
          have hrem_in_D' : IsCompOf cs'.st.D (rem' K) := by rw [← hEq]; exact hC_as_comp
          exact hrem_not_exc cs'.st (rem' K) K hrem_in_D' (hrem'_ok K hK).2 C
            (fun u => by rw [← hEq]; simp [Cset]) hC_exc
        · have hEq := hcomp_eq_of_mem hC_comp_Dv (hunt'_ok K hK) u₀.1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀.2, by rw [ConnectedComponent.mem_supp_iff]; exact hu₀'⟩) hu₀K
          have hbi : ∀ u : V, (∃ h : u ∈ cs'.st.D, (⟨u, h⟩ : ↥(cs'.st.D : Set V)) ∈ C.supp) ↔ u ∈ compSet K :=
            fun u => by rw [← hEq]; simp [Cset]
          -- `G[cs'.st.D].induce C.supp ≃g G[B₀].induce K.supp` → `K ∈ ExcB0`!
          let eCK : ((G.induce (cs'.st.D : Set V)).induce C.supp) ≃g ((G.induce (B₀ : Set V)).induce K.supp) :=
            { toFun := fun z =>
                let hz := (Finset.mem_filter.mp ((hbi z.1.1).mp ⟨z.1.2, z.2⟩)).2
                ⟨⟨z.1.1, hz.choose⟩, hz.choose_spec⟩
              invFun := fun z =>
                let hz := (hbi z.1.1).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.2, z.2⟩)
                ⟨⟨z.1.1, hz.choose⟩, hz.choose_spec⟩
              left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              map_rel_iff' := Iff.rfl }
          have hK_exc : IsExceptionalBicliqueAt b ((G.induce (B₀ : Set V)).induce K.supp) := by
            rcases hC_exc with ⟨m, hodd, hm1, hm2, ⟨φ⟩⟩
            exact ⟨m, hodd, hm1, hm2, ⟨eCK.symm.trans φ⟩⟩
          exact ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_exc⟩, hbi⟩
      -- Map `ExcD' → ExcB0.erase Q₀` injectively → `ExcD'.card ≤ ExcB0.card - 1`, contradicting `hexc_ge`!
      have hcard_lt : ExcD'.card < ExcB0.card := by
        have hQ_mem : Q₀ ∈ ExcB0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ₀_exc⟩
        have hcard_er := Finset.card_erase_add_one hQ_mem
        have hle : ExcD'.card ≤ (ExcB0.erase Q₀).card := by
          refine Finset.card_le_card_of_injOn
            (fun C => if h : C ∈ ExcD' then (hC_to_K C h).choose else Q₀) ?_ ?_
          · intro C hC
            have hC' : C ∈ ExcD' := Finset.mem_coe.mp hC
            simp only [hC', ↓reduceDIte, Finset.mem_coe]
            have hspec := (hC_to_K C hC').choose_spec
            exact Finset.mem_erase.mpr ⟨fun hEq => hspec.1 (hEq.symm ▸ hQ_vis), hspec.2.1⟩
          · intro C₁ hC₁ C₂ hC₂ hEq
            have hC₁' : C₁ ∈ ExcD' := Finset.mem_coe.mp hC₁
            have hC₂' : C₂ ∈ ExcD' := Finset.mem_coe.mp hC₂
            simp only [hC₁', hC₂', ↓reduceDIte] at hEq
            let K₁ := (hC_to_K C₁ hC₁').choose
            let K₂ := (hC_to_K C₂ hC₂').choose
            have hKeq : K₁ = K₂ := hEq
            have hs1 := (hC_to_K C₁ hC₁').choose_spec.2.2
            have hs2 := (hC_to_K C₂ hC₂').choose_spec.2.2
            obtain ⟨z, hz⟩ := C₁.exists_rep
            have hz1 : z ∈ C₁.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hz
            have hzK : z.1 ∈ compSet K₁ := (hs1 z.1).mp ⟨z.2, hz1⟩
            rw [hKeq] at hzK
            rcases (hs2 z.1).mpr hzK with ⟨_, hz2⟩
            rw [ConnectedComponent.mem_supp_iff] at hz1 hz2
            exact hz1.symm.trans hz2
        omega
      have hexc_ge' : ExcB0.card ≤ ExcD'.card := by
        have h1 : ExcB0.card = excBicliqueCountOf G (inaccCount G c iS) B₀ := by
          unfold excBicliqueCountOf ExcB0; congr 1
        have h2 : ExcD'.card = excBicliqueCountOf G (inaccCount G c iS) cs'.st.D := by
          unfold excBicliqueCountOf ExcD'; congr 1
        rw [h1, h2]; exact hexc_ge
      omega
    -- Step 2: `O \ {x}` is CONNECTED, hence `Oset.erase x` is an exact component of `G[cs.st.D.erase v]`!
    -- For exceptional biclique `O`, orient `φ : O ≃g K_{m, 2b - m}` with `m ≤ b`, `3 ≤ 2b - m`, `φ x = .inr j₀`!
    have hO_oriented :
        IsHardComp b ((G.induce (cs'.st.D : Set V)).induce O.supp) ∨
        ∃ (m : ℕ) (hodd : Odd m) (hm1 : 1 ≤ m) (hmb : m ≤ b) (hn3 : 3 ≤ 2 * b - m)
          (φ : ((G.induce (cs'.st.D : Set V)).induce O.supp) ≃g completeBipartiteGraph (Fin m) (Fin (2 * b - m)))
          (j₀ : Fin (2 * b - m)), φ ⟨⟨x, hx_in_D'⟩, hxO⟩ = .inr j₀ := by
      rcases hO_obs with hH | hE
      · exact Or.inl hH
      · right
        obtain ⟨m, hodd, hm1, hmb, hn3, ⟨φ⟩⟩ := exceptionalBiclique_orient hb2 hE
        have hpx := cs'.st.exceptionalBiclique_in_D_props hore hb2 hXacc O hodd hm1 (by omega) φ hxO
        have hdx_le : degIn G cs'.st.D x ≤ b := by
          have h1 := hpx.2.2.1; unfold IsLarge at hx_nl; dsimp only [a, b] at *; omega
        cases hφx : φ ⟨⟨x, hx_in_D'⟩, hxO⟩ with
        | inr j₀ => exact ⟨m, hodd, hm1, hmb, hn3, φ, j₀, hφx⟩
        | inl i₀ =>
          -- `degIn cs'.st.D x = 2b - m ≤ b` and `m ≤ b` → `m = b`! Swap sides!
          have hdm : degIn G cs'.st.D x = 2 * b - m := by rw [hφx] at hpx; exact hpx.2.2.2
          have hm_eq_b : m = b := by omega
          have heq_m : 2 * b - m = m := by omega
          let sw : completeBipartiteGraph (Fin m) (Fin (2 * b - m)) ≃g
              completeBipartiteGraph (Fin m) (Fin (2 * b - m)) :=
            { toFun := Sum.elim (fun i => .inr (Fin.cast heq_m.symm i)) (fun j => .inl (Fin.cast heq_m j))
              invFun := Sum.elim (fun i => .inr (Fin.cast heq_m.symm i)) (fun j => .inl (Fin.cast heq_m j))
              left_inv := by rintro (i | j) <;> simp
              right_inv := by rintro (i | j) <;> simp
              map_rel_iff' := by rintro (i | j) (i' | j') <;> simp }
          refine ⟨m, hodd, hm1, hmb, hn3, φ.trans sw, Fin.cast heq_m.symm i₀, ?_⟩
          change sw (φ ⟨⟨x, hx_in_D'⟩, hxO⟩) = _
          rw [hφx]; simp [sw]
    -- Every vertex of `O` is saturated (`degIn G cs'.st.D u + a = G.degree u` and `degIn G cs'.st.Xset u = 1`)!
    have hO_sat : ∀ u ∈ Oset, degIn G cs'.st.D u + a = G.degree u ∧ degIn G cs'.st.Xset u = 1 := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨huD, huO⟩
      rcases hO_oriented with hH | ⟨m, hodd, hm1, hmb, _, φ, _, _⟩
      · have hp := cs'.st.hardComp_in_D_props hore hb2 hXacc O hH huO
        have hreg := hp.1; unfold IsRegular at hreg; dsimp only [a, b] at *; exact ⟨by omega, hp.2.2.1⟩
      · have hp := cs'.st.exceptionalBiclique_in_D_props hore hb2 hXacc O hodd hm1 (by omega) φ huO
        exact ⟨hp.2.2.1, hp.1⟩
    have hO_conn_er : ((G.induce (cs'.st.D : Set V)).induce O.supp |>.induce
        {z : O.supp | z ≠ ⟨⟨x, hx_in_D'⟩, hxO⟩}).Connected := by
      rcases hO_oriented with hH | ⟨m, _, hm1, _, hn3, φ, j₀, hφx⟩
      · exact (hardComp_delete_connected_and_equitable hH ⟨⟨x, hx_in_D'⟩, hxO⟩).1
      · have hc := completeBipartiteGraph_delete_inr_connected hm1 hn3 j₀
        let eO : ((G.induce (cs'.st.D : Set V)).induce O.supp |>.induce {z : O.supp | z ≠ ⟨⟨x, hx_in_D'⟩, hxO⟩}) ≃g
            ((completeBipartiteGraph (Fin m) (Fin (2 * b - m))).induce {z | z ≠ .inr j₀}) :=
          { toFun := fun z => ⟨φ z.1, fun h => z.2 (φ.injective (h.trans hφx.symm))⟩
            invFun := fun z => ⟨φ.symm z.1, fun h => z.2 (by
              have h1 := congrArg φ h; rw [RelIso.apply_symm_apply, hφx] at h1; exact h1)⟩
            left_inv := fun _ => Subtype.ext (RelIso.symm_apply_apply _ _)
            right_inv := fun _ => Subtype.ext (RelIso.apply_symm_apply _ _)
            map_rel_iff' := fun {_ _} => φ.map_adj_iff }
        exact connected_of_iso eO.symm hc
    -- Transfer `comp_erase_is_exact_comp` across `hD'` → `Oset.erase x` is `IsCompOf (cs.st.D.erase v)`!
    have hO_er_comp : IsCompOf (cs.st.D.erase v) (Oset.erase x) := by
      have hne_er : (Oset.erase x).Nonempty := by
        obtain ⟨z₀⟩ := hO_conn_er.nonempty
        exact ⟨z₀.1.1.1, Finset.mem_erase.mpr ⟨fun h => z₀.2 (Subtype.ext (Subtype.ext h)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀.1.1.2, z₀.1.2⟩⟩⟩
      refine ⟨hne_er, fun u hu => ?_, ?_, ?_⟩
      · have huD' : u ∈ cs'.st.D := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2.choose
        rw [hD'] at huD'
        exact (Finset.mem_insert.mp huD').resolve_left (Finset.mem_erase.mp hu).1
      · let eEr : ((G.induce (cs'.st.D : Set V)).induce O.supp |>.induce {z : O.supp | z ≠ ⟨⟨x, hx_in_D'⟩, hxO⟩}) ≃g
            G.induce (Oset.erase x : Set V) :=
          { toFun := fun z => ⟨z.1.1.1, Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext (Subtype.ext h)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.1.2, z.1.2⟩⟩⟩
            invFun := fun y =>
              let hy := (Finset.mem_filter.mp (Finset.mem_erase.mp y.2).2).2
              ⟨⟨⟨y.1, hy.choose⟩, hy.choose_spec⟩, fun h => (Finset.mem_erase.mp y.2).1 (congrArg (fun t => t.1.1) h)⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
            right_inv := fun _ => Subtype.ext rfl
            map_rel_iff' := Iff.rfl }
        exact connected_of_iso eEr hO_conn_er
      · intro u hu w hwDv huw
        rcases (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2 with ⟨huD', huO⟩
        have hwD' : w ∈ cs'.st.D := by rw [hD']; exact Finset.mem_insert.mpr (Or.inr hwDv)
        have hwx : w ≠ x := fun h => hx_not_Dv (h ▸ hwDv)
        refine Finset.mem_erase.mpr ⟨hwx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwD', ?_⟩⟩
        rw [ConnectedComponent.mem_supp_iff] at huO ⊢
        exact (ConnectedComponent.eq.mpr (show (G.induce (cs'.st.D : Set V)).Adj ⟨u, huD'⟩ ⟨w, hwD'⟩ from huw).reachable).symm.trans huO
    have hO_comp : IsCompOf cs'.st.D Oset := by
      refine ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in_D', hxO⟩⟩,
        fun u hu => (Finset.mem_filter.mp hu).2.choose, ?_, ?_⟩
      · have : Nonempty ↥(Oset : Set V) := ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in_D', hxO⟩⟩⟩
        refine ⟨fun y₁ y₂ => ?_⟩
        rcases (Finset.mem_filter.mp y₁.2).2 with ⟨h1, h1O⟩
        rcases (Finset.mem_filter.mp y₂.2).2 with ⟨h2, h2O⟩
        rw [ConnectedComponent.mem_supp_iff] at h1O h2O
        obtain ⟨q⟩ := ConnectedComponent.eq.mp (h1O.trans h2O.symm)
        have hlift : ∀ {p₁ p₂ : ↥(cs'.st.D : Set V)} (r : (G.induce (cs'.st.D : Set V)).Walk p₁ p₂)
            (hp1 : p₁ ∈ O.supp), (G.induce (Oset : Set V)).Reachable
              ⟨p₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₁.2, hp1⟩⟩
              ⟨p₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₂.2, by
                rw [ConnectedComponent.mem_supp_iff] at hp1 ⊢; exact (ConnectedComponent.eq.mpr r.reachable).symm.trans hp1⟩⟩ := by
          intro p₁ p₂ r; induction r with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons p₁ p₂ p₃ h12 _ ih =>
            intro hp1
            have hp2 : p₂ ∈ O.supp := by
              rw [ConnectedComponent.mem_supp_iff] at hp1 ⊢
              exact (ConnectedComponent.eq.mpr h12.reachable).symm.trans hp1
            exact (show (G.induce (Oset : Set V)).Adj ⟨p₁.1, _⟩ ⟨p₂.1, _⟩ from h12).reachable.trans (ih hp2)
        simpa using hlift q (by rw [ConnectedComponent.mem_supp_iff]; exact h1O)
      · intro u hu w hwD' huw
        rcases (Finset.mem_filter.mp hu).2 with ⟨huD', huO⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwD', ?_⟩
        rw [ConnectedComponent.mem_supp_iff] at huO ⊢
        exact (ConnectedComponent.eq.mpr (show (G.induce (cs'.st.D : Set V)).Adj ⟨u, huD'⟩ ⟨w, hwD'⟩ from huw).reachable).symm.trans huO
    -- Helper: `N_in G B₀ x \ reqSet K' = {v}` follows immediately once we show `N_in G (Oset.erase x) x = reqSet K'`
    -- and `reqSet K' ⊆ B₀`!
    have hN_B0_of_eq : ∀ (K' : Comp), reqSet K' ⊆ B₀ → N_in G (Oset.erase x) x = reqSet K' →
        (∀ w ∈ reqSet K', G.Adj x w) ∧ N_in G B₀ x \ reqSet K' = {v} := by
      intro K' hreq_B0 hN_eq
      refine ⟨fun w hw => (mem_N_in.mp (hN_eq.symm ▸ hw)).1, ?_⟩
      ext u; simp only [Finset.mem_sdiff, mem_N_in, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hxu, huB0⟩, hu_not_req⟩
        by_contra huv
        have hu_not_In : u ∉ cs.InX := fun huIn => hIn_miss u huIn x hx_free hxu.symm
        have huD' : u ∈ cs'.st.D := by
          rw [cs'.hD_eq]
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨huB0, fun h => by
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact huv h1
            · exact hu_not_In h2⟩))
        have huO : u ∈ Oset := hO_comp.2.2.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in_D', hxO⟩) u huD' hxu
        have hu_er : u ∈ Oset.erase x := Finset.mem_erase.mpr ⟨hxu.ne.symm, huO⟩
        exact hu_not_req (hN_eq ▸ mem_N_in.mpr ⟨hxu, hu_er⟩)
      · intro huv; subst u
        refine ⟨⟨hsolo.adj.symm, hv_B0⟩, fun hv_req => ?_⟩
        have hv_er : v ∈ Oset.erase x := (mem_N_in.mp (hN_eq.symm ▸ hv_req)).2
        exact (Finset.mem_erase.mp (hO_er_comp.2.1 hv_er)).1 rfl
    -- Step 3: Match `Oset.erase x` against the components of `G[cs.st.D.erase v]`!
    obtain ⟨u₀, hu₀_er⟩ := hO_er_comp.1
    have hu₀_Dv : u₀ ∈ cs.st.D.erase v := hO_er_comp.2.1 hu₀_er
    rcases hcover_Dv u₀ hu₀_Dv with ⟨K', hK'_vis, hu₀_K'⟩ | ⟨K', hK'_notvis, hu₀_K'⟩
    · -- `Oset.erase x = rem' K'` (`K' ∈ visited`)!
      have hO_eq_rem : Oset.erase x = rem' K' := hcomp_eq_of_mem hO_er_comp (hrem'_ok K' hK'_vis).1 u₀ hu₀_er hu₀_K'
      rcases (hrem'_ok K' hK'_vis).2 with ⟨x_ins, hx_ins_R, hx_ins_X0, hx_ins_def⟩ | hbic
      · -- IMPOSSIBLE: `x_ins ∈ X₀` is nonadjacent to `x ∈ X₀`, so `x_ins` stays deficient in saturated `O`!
        exfalso
        have hx_ins_O : x_ins ∈ Oset := (Finset.mem_erase.mp (hO_eq_rem.symm ▸ hx_ins_R)).2
        have hsat := (hO_sat x_ins hx_ins_O).1
        have hnx : ¬ G.Adj x_ins x := fun hadj =>
          hnear.2.1 x_ins x hadj ((Finset.mem_filter.mp hx_ins_X0).2.trans (Finset.mem_filter.mp hx_X0).2.symm)
        have hdeg_eq : degIn G cs'.st.D x_ins = degIn G (rem' K') x_ins := by
          unfold degIn; congr 1; ext w; simp only [mem_N_in]
          constructor
          · rintro ⟨hadj, hwD'⟩
            have hwO := hO_comp.2.2.2 x_ins hx_ins_O w hwD' hadj
            have hwx : w ≠ x := fun h => hnx (h ▸ hadj)
            exact ⟨hadj, hO_eq_rem ▸ Finset.mem_erase.mpr ⟨hwx, hwO⟩⟩
          · rintro ⟨hadj, hwR⟩
            exact ⟨hadj, hO_comp.2.1 (Finset.mem_erase.mp (hO_eq_rem.symm ▸ hwR)).2⟩
        rw [hdeg_eq] at hsat; dsimp only [a] at hx_ins_def; omega
      · -- RESTORATION of biclique remnant `rem' K'` (`K' ∈ visited`)!
        rcases hbic with ⟨hcard_rem, hreq_ne, hreq_sub, hreq_def, hoth_sat, hlarge_b2⟩
        -- Verify `N_in G (Oset.erase x) x = reqSet K'`!
        have hN_eq : N_in G (Oset.erase x) x = reqSet K' := by
          ext w; rw [hO_eq_rem]; simp only [mem_N_in]
          constructor
          · rintro ⟨hxw, hwR⟩
            by_contra hnot
            have hwO : w ∈ Oset := (Finset.mem_erase.mp (hO_eq_rem.symm ▸ hwR)).2
            have hsat_w := (hO_sat w hwO).1
            have hoth_w := hoth_sat w (Finset.mem_sdiff.mpr ⟨hwR, hnot⟩)
            -- `N_in G cs'.st.D w` contains `insert x (N_in G (rem' K') w)` with `x ∉ rem' K'`!
            have hsub_ins : insert x (N_in G (rem' K') w) ⊆ N_in G cs'.st.D w := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact mem_N_in.mpr ⟨hxw.symm, hx_in_D'⟩
              · exact mem_N_in.mpr ⟨(mem_N_in.mp hz').1, hO_comp.2.1 (Finset.mem_erase.mp (hO_eq_rem.symm ▸ (mem_N_in.mp hz').2)).2⟩
            have hx_not_R : x ∉ rem' K' := fun h => (Finset.mem_erase.mp (hO_eq_rem.symm ▸ h)).1 rfl
            have hc := Finset.card_le_card hsub_ins
            rw [Finset.card_insert_of_notMem (fun h => hx_not_R (mem_N_in.mp h).2)] at hc
            unfold degIn at hsat_w hoth_w; dsimp only [a] at hoth_w; omega
          · intro hw_req
            have hwR : w ∈ rem' K' := hreq_sub hw_req
            refine ⟨?_, hwR⟩
            by_contra hnxw
            have hwO : w ∈ Oset := (Finset.mem_erase.mp (hO_eq_rem.symm ▸ hwR)).2
            have hsat_w := (hO_sat w hwO).1
            have hdef_w := hreq_def w hw_req
            have hdeg_eq : degIn G cs'.st.D w = degIn G (rem' K') w := by
              unfold degIn; congr 1; ext z; simp only [mem_N_in]
              constructor
              · rintro ⟨hwz, hzD'⟩
                have hzO := hO_comp.2.2.2 w hwO z hzD' hwz
                have hzx : z ≠ x := fun h => hnxw (h ▸ hwz).symm
                exact ⟨hwz, hO_eq_rem ▸ Finset.mem_erase.mpr ⟨hzx, hzO⟩⟩
              · rintro ⟨hwz, hzR⟩
                exact ⟨hwz, hO_comp.2.1 (Finset.mem_erase.mp (hO_eq_rem.symm ▸ hzR)).2⟩
            rw [hdeg_eq] at hsat_w; dsimp only [a] at hdef_w; omega
        have hreq_B0 : reqSet K' ⊆ B₀ := by
          dsimp only [reqSet]; split_ifs
          · exact fun u hu => hcompSet_sub Q₀ (hM₀_sub hu)
          · exact fun u hu => hcompSet_sub K' (Finset.mem_filter.mp hu).1
        obtain ⟨h1, h2⟩ := hN_B0_of_eq K' hreq_B0 hN_eq
        exact ⟨K', Or.inl hK'_vis, h1, h2⟩
    · -- FRESH ARRIVAL at `K' ∉ visited` (`Oset.erase x = compSet K'`)!
      have hO_eq_K' : Oset.erase x = compSet K' := hcomp_eq_of_mem hO_er_comp (hunt'_ok K' hK'_notvis) u₀ hu₀_er hu₀_K'
      have hK'_ne_Q0 : K' ≠ Q₀ := fun h => hK'_notvis (h ▸ hQ_vis)
      have hOset_eq : Oset = insert x (compSet K') := by
        rw [← hO_eq_K', Finset.insert_erase (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in_D', hxO⟩)]
      -- Every `u ∈ compSet K'` has `G.Adj x u ↔ u ∈ reqSet K'`!
      have hN_eq : N_in G (Oset.erase x) x = reqSet K' := by
        ext u; rw [hO_eq_K']; simp only [mem_N_in, reqSet, hK'_ne_Q0, ↓reduceIte, Finset.mem_filter]
        constructor
        · rintro ⟨hxu, huK'⟩
          refine ⟨huK', ?_⟩
          have huO : u ∈ Oset := by rw [hOset_eq]; exact Finset.mem_insert.mpr (Or.inr huK')
          have hsat_u := (hO_sat u huO).1
          have hsub_ins : insert x (N_in G B₀ u) ⊆ N_in G cs'.st.D u := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact mem_N_in.mpr ⟨hxu.symm, hx_in_D'⟩
            · have hzK' := (hcompSet_isComp K').2.2.2 u huK' z (mem_N_in.mp hz').2 (mem_N_in.mp hz').1
              exact mem_N_in.mpr ⟨(mem_N_in.mp hz').1, hO_comp.2.1 (by rw [hOset_eq]; exact Finset.mem_insert.mpr (Or.inr hzK'))⟩
          have hx_not_B0 : x ∉ B₀ := Finset.disjoint_left.mp hdisjXB hx_X0
          have hc := Finset.card_le_card hsub_ins
          rw [Finset.card_insert_of_notMem (fun h => hx_not_B0 (mem_N_in.mp h).2)] at hc
          unfold degIn at hsat_u ⊢; dsimp only [a] at *; omega
        · rintro ⟨huK', hdef_u⟩
          refine ⟨?_, huK'⟩
          by_contra hnxu
          have huO : u ∈ Oset := by rw [hOset_eq]; exact Finset.mem_insert.mpr (Or.inr huK')
          have hsat_u := (hO_sat u huO).1
          have hdeg_eq : degIn G cs'.st.D u = degIn G B₀ u := by
            unfold degIn; congr 1; ext z; simp only [mem_N_in]
            constructor
            · rintro ⟨huz, hzD'⟩
              have hzO := hO_comp.2.2.2 u huO z hzD' huz
              rw [hOset_eq] at hzO
              exact ⟨huz, hcompSet_sub K' ((Finset.mem_insert.mp hzO).resolve_left (fun h => hnxu (h ▸ huz).symm))⟩
            · rintro ⟨huz, hzB0⟩
              have hzK' := (hcompSet_isComp K').2.2.2 u huK' z hzB0 huz
              exact ⟨huz, hO_comp.2.1 (by rw [hOset_eq]; exact Finset.mem_insert.mpr (Or.inr hzK'))⟩
          rw [hdeg_eq] at hsat_u; dsimp only [a] at *; omega
      have hreq_B0 : reqSet K' ⊆ B₀ := by
        dsimp only [reqSet]; simp only [hK'_ne_Q0, ↓reduceIte]
        exact fun u hu => hcompSet_sub K' (Finset.mem_filter.mp hu).1
      obtain ⟨hx_adj_req, hN_B0_x⟩ := hN_B0_of_eq K' hreq_B0 hN_eq
      -- Bound `degIn G X₀ w ≤ 2` for every `w ∈ reqSet K'`!
      have hdeg_X0_req : ∀ w ∈ reqSet K', degIn G X₀ w ≤ 2 := by
        intro w hw
        have hwK' : w ∈ compSet K' := by
          dsimp only [reqSet] at hw; simp only [hK'_ne_Q0, ↓reduceIte] at hw; exact (Finset.mem_filter.mp hw).1
        have hwO : w ∈ Oset := by rw [hOset_eq]; exact Finset.mem_insert.mpr (Or.inr hwK')
        have hsub : N_in G X₀ w ⊆ insert x (N_in G cs'.st.Xset w) := by
          intro y hy
          have hwy := (mem_N_in.mp hy).1
          have hyX0 := (mem_N_in.mp hy).2
          by_cases hyx : y = x
          · exact Finset.mem_insert.mpr (Or.inl hyx)
          · refine Finset.mem_insert.mpr (Or.inr (mem_N_in.mpr ⟨hwy, ?_⟩))
            rw [cs'.hX_eq]
            refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hyX0, fun hyOut => ?_⟩))
            -- If `y ∈ cs'.OutX` and `y ≠ x`, then `y ∈ cs'.st.D`, so `G.Adj w y` puts `y ∈ Oset = insert x (compSet K')`,
            -- hence `y ∈ compSet K' ⊆ B₀`, contradicting `y ∈ X₀`!
            have hyD' : y ∈ cs'.st.D := by rw [cs'.hD_eq]; exact Finset.mem_union.mpr (Or.inr hyOut)
            have hyO := hO_comp.2.2.2 w hwO y hyD' hwy
            rw [hOset_eq] at hyO
            have hyK' := (Finset.mem_insert.mp hyO).resolve_left hyx
            exact Finset.disjoint_left.mp hdisjXB hyX0 (hcompSet_sub K' hyK')
        have hc := Finset.card_le_card hsub
        have hle := Finset.card_insert_le x (N_in G cs'.st.Xset w)
        have h1 := (hO_sat w hwO).2
        unfold degIn at h1 ⊢; omega
      -- Build `trials' ⊆ compSet K'` (`|trials'| ≥ 2`) and prove `ValidBranchAt K'`!
      have hex_trials' : ∃ trials' : Finset V,
          (reqSet K').Nonempty ∧
          trials' ⊆ compSet K' ∧ trials' ⊆ Oset ∧ 2 ≤ trials'.card ∧
          ∀ v' ∈ trials', ¬ IsLarge G r v' ∧ cs'.st.IsDeletable v' ∧
            ∃ x' ∈ X₀ \ cs'.OutX, cs'.st.IsSolo v' x' ∧
              IsCompOf (cs'.st.D.erase v') (Oset.erase v') ∧
              (IsHardRem (Oset.erase v') ∨ IsBicRem K' (Oset.erase v')) := by
        -- Helper: for any `v' ∈ compSet K'` that is solo in `cs'.st` at `x' ∈ cs'.st.Xset`, we MUST have `x' ∈ X₀ \ cs'.OutX`!
        have hsolo_in_X0 : ∀ v' ∈ compSet K', ∀ x', cs'.st.IsSolo v' x' → x' ∈ X₀ \ cs'.OutX := by
          intro v' hv'K' x' hsolo'
          have hx'X := hsolo'.2.1; rw [cs'.hX_eq] at hx'X
          rcases Finset.mem_union.mp hx'X with h1 | h2
          · exact h1
          · exfalso
            have hx'_vis : ∃ K_i ∈ visited, x' ∈ compSet K_i := by
              rcases Finset.mem_insert.mp h2 with rfl | h2'
              · exact ⟨K_cur, hKc_vis, htr_sub hv_tr⟩
              · exact hIn_vis x' h2'
            rcases hx'_vis with ⟨K_i, hKi_vis, hx'Ki⟩
            have hK_ne : K' ≠ K_i := fun h => hK'_notvis (h ▸ hKi_vis)
            have hv'Ki := (hcompSet_isComp K_i).2.2.2 x' hx'Ki v' (hcompSet_sub K' hv'K') hsolo'.adj.symm
            exact Finset.disjoint_left.mp (hcompSet_disj hK_ne) hv'K' hv'Ki
        -- Helper: `IsCompOf (cs'.st.D.erase v') (Oset.erase v')` whenever `(G.induce (Oset.erase v' : Set V)).Connected`!
        have hO_er_isComp : ∀ v' ∈ compSet K', (G.induce (Oset.erase v' : Set V)).Connected →
            IsCompOf (cs'.st.D.erase v') (Oset.erase v') := by
          intro v' hv'K' hconn'
          obtain ⟨y₀⟩ := hconn'.nonempty
          refine ⟨⟨y₀.1, y₀.2⟩, Finset.erase_subset_erase v' hO_comp.2.1, hconn', fun u hu w hw huw => ?_⟩
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
            hO_comp.2.2.2 u (Finset.mem_erase.mp hu).2 w (Finset.mem_erase.mp hw).2 huw⟩
        rcases hO_oriented with hH | ⟨m, hodd, hm1, hmb, hn3, φ, j₀, hφx⟩
        · -- Case A: `O` is a HARD component → `trials' = reqSet K'` (size `b ≥ 2`)!
          have hreq_card : (reqSet K').card = b := by
            rw [← hN_eq]
            have hdeg_x := (cs'.st.hardComp_in_D_props hore hb2 hXacc O hH hxO).2.1
            have hNeq : N_in G (Oset.erase x) x = N_in G cs'.st.D x := by
              ext w; simp only [mem_N_in, Finset.mem_erase]
              exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, hO_comp.2.1 h3⟩,
                fun ⟨h1, h2⟩ => ⟨h1, h1.ne.symm, hO_comp.2.2.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in_D', hxO⟩) w h2 h1⟩⟩
            unfold degIn at hdeg_x; rw [hNeq]; exact hdeg_x
          have hreq_sub_K' : reqSet K' ⊆ compSet K' := by
            dsimp only [reqSet]; simp only [hK'_ne_Q0, ↓reduceIte]; exact Finset.filter_subset _ _
          have hreq_sub_O : reqSet K' ⊆ Oset := fun u hu => by rw [hOset_eq]; exact Finset.mem_insert.mpr (Or.inr (hreq_sub_K' hu))
          refine ⟨reqSet K', Finset.card_pos.mp (by omega), hreq_sub_K', hreq_sub_O, by omega, fun v' hv' => ?_⟩
          have hv'O_mem : v' ∈ Oset := hreq_sub_O hv'
          rcases (Finset.mem_filter.mp hv'O_mem).2 with ⟨hv'D', hv'O⟩
          have hp := cs'.st.hardComp_in_D_props hore hb2 hXacc O hH hv'O
          have hv'_nl : ¬ IsLarge G r v' := by have hreg := hp.1; dsimp only at hreg; unfold IsRegular at hreg; unfold IsLarge; omega
          -- Deletability from `hardComp_contains_and_deletable`!
          have hv'_del : cs'.st.IsDeletable v' := by
            refine ⟨hv'D', ?_⟩
            have hbal := (hardComp_contains_and_deletable hb2 O hH ⟨x, hx_in_D'⟩ (by convert hdel_x) hcard_D').2 ⟨v', hv'D'⟩ hv'O
            let eDel : G.induce (cs'.st.D.erase v' : Set V) ≃g
                ((G.induce (cs'.st.D : Set V)).induce {z : ↥(cs'.st.D : Set V) | z ≠ ⟨v', hv'D'⟩}) :=
              { toFun := fun z => ⟨⟨z.1, (Finset.mem_erase.mp z.2).2⟩, fun h => (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h)⟩
                invFun := fun z => ⟨z.1.1, Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), z.1.2⟩⟩
                left_inv := fun _ => Subtype.ext rfl
                right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
                map_rel_iff' := Iff.rfl }
            exact equitablyColorableFin_of_iso_cast eDel hbal
          rcases hp.2.2.2 with ⟨x', _, hsolo'⟩
          have hconn_er : (G.induce (Oset.erase v' : Set V)).Connected := by
            have hc := (hardComp_delete_connected_and_equitable hH ⟨⟨v', hv'D'⟩, hv'O⟩).1
            let eE : ((G.induce (cs'.st.D : Set V)).induce O.supp |>.induce {z : O.supp | z ≠ ⟨⟨v', hv'D'⟩, hv'O⟩}) ≃g
                G.induce (Oset.erase v' : Set V) :=
              { toFun := fun z => ⟨z.1.1.1, Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext (Subtype.ext h)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.1.2, z.1.2⟩⟩⟩
                invFun := fun y =>
                  let hy := (Finset.mem_filter.mp (Finset.mem_erase.mp y.2).2).2
                  ⟨⟨⟨y.1, hy.choose⟩, hy.choose_spec⟩, fun h => (Finset.mem_erase.mp y.2).1 (congrArg (fun t => t.1.1) h)⟩
                left_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
                right_inv := fun _ => Subtype.ext rfl
                map_rel_iff' := Iff.rfl }
            exact connected_of_iso eE hc
          refine ⟨hv'_nl, hv'_del, x', hsolo_in_X0 v' (hreq_sub_K' hv') x' hsolo', hsolo',
            hO_er_isComp v' (hreq_sub_K' hv') hconn_er, Or.inl ?_⟩
          -- `IsHardRem (Oset.erase v')`: witnessed by `x ∈ Oset.erase v'` (lost neighbor `v'`!)
          have hxv' : G.Adj x v' := hx_adj_req v' hv'
          have hx_in_er : x ∈ Oset.erase v' := Finset.mem_erase.mpr ⟨hxv'.ne, by rw [hOset_eq]; exact Finset.mem_insert_self _ _⟩
          have hsat_x := (hO_sat x (by rw [hOset_eq]; exact Finset.mem_insert_self _ _)).1
          have hN_er : N_in G (Oset.erase v') x = (N_in G cs'.st.D x).erase v' := by
            ext w; simp only [mem_N_in, Finset.mem_erase]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, hO_comp.2.1 h3⟩,
              fun ⟨h1, h2, h3⟩ => ⟨h2, h1, hO_comp.2.2.2 x (by rw [hOset_eq]; exact Finset.mem_insert_self _ _) w h3 h2⟩⟩
          have hv'_memN : v' ∈ N_in G cs'.st.D x := mem_N_in.mpr ⟨hxv', hv'D'⟩
          have hdeg_er : degIn G (Oset.erase v') x + 1 = degIn G cs'.st.D x := by
            unfold degIn; rw [hN_er]; exact Finset.card_erase_add_one hv'_memN
          exact ⟨x, hx_in_er, hx_X0, by omega⟩
        · -- Case B: `O` is an EXCEPTIONAL BICLIQUE `φ : O ≃g K_{m, 2b - m}` (`m ≤ b`, `3 ≤ 2b - m`, `φ x = .inr j₀`)!
          -- `reqSet K'` = the `inl`-shore (size `m ≥ 1`), `trials'` = `compSet K' \ reqSet K'` = other `inr`-vertices (size `2b - m - 1 ≥ 2`)!
          have hreq_eq_inl : reqSet K' = Finset.univ.image (fun i : Fin m => (φ.symm (.inl i)).1.1) := by
            rw [← hN_eq]; ext w; simp only [mem_N_in, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hxw, hw_er⟩
              rcases (Finset.mem_filter.mp (Finset.mem_erase.mp hw_er).2).2 with ⟨hwD', hwO⟩
              have hadj : (completeBipartiteGraph (Fin m) (Fin (2 * b - m))).Adj (.inr j₀) (φ ⟨⟨w, hwD'⟩, hwO⟩) := by
                rw [← hφx]; exact φ.map_adj_iff.mpr hxw
              cases hφw : φ ⟨⟨w, hwD'⟩, hwO⟩ with
              | inl i =>
                refine ⟨i, ?_⟩
                have h1 := congrArg (fun t : O.supp => t.1.1) (φ.symm_apply_apply ⟨⟨w, hwD'⟩, hwO⟩)
                rw [hφw] at h1; exact h1
              | inr j => rw [hφw] at hadj; simp at hadj
            · rintro ⟨i, rfl⟩
              have hadj : ((G.induce (cs'.st.D : Set V)).induce O.supp).Adj ⟨⟨x, hx_in_D'⟩, hxO⟩ (φ.symm (.inl i)) :=
                φ.map_adj_iff.mp (by rw [hφx, RelIso.apply_symm_apply]; simp)
              exact ⟨hadj, Finset.mem_erase.mpr ⟨fun h => hadj.ne (Subtype.ext (Subtype.ext h.symm)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ.symm (.inl i)).1.2, (φ.symm (.inl i)).2⟩⟩⟩
          let trials' : Finset V := compSet K' \ reqSet K'
          have htr_eq_inr : trials' = (Finset.univ.erase j₀).image (fun j : Fin (2 * b - m) => (φ.symm (.inr j)).1.1) := by
            ext w; simp only [trials', Finset.mem_sdiff, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨hwK', hw_not_req⟩
              have hwO : w ∈ Oset := by rw [hOset_eq]; exact Finset.mem_insert.mpr (Or.inr hwK')
              rcases (Finset.mem_filter.mp hwO).2 with ⟨hwD', hwO'⟩
              cases hφw : φ ⟨⟨w, hwD'⟩, hwO'⟩ with
              | inl i =>
                exfalso; apply hw_not_req; rw [hreq_eq_inl]
                refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
                have h1 := congrArg (fun t : O.supp => t.1.1) (φ.symm_apply_apply ⟨⟨w, hwD'⟩, hwO'⟩)
                rw [hφw] at h1; exact h1
              | inr j =>
                refine ⟨j, fun hjj => ?_, ?_⟩
                · subst hjj
                  have hwx : w = x := congrArg (fun t : O.supp => t.1.1) (φ.injective (hφw.trans hφx.symm))
                  exact Finset.disjoint_left.mp hdisjXB hx_X0 (hwx ▸ hcompSet_sub K' hwK')
                · have h1 := congrArg (fun t : O.supp => t.1.1) (φ.symm_apply_apply ⟨⟨w, hwD'⟩, hwO'⟩)
                  rw [hφw] at h1; exact h1
            · rintro ⟨j, hj0, rfl⟩
              have hne_x : (φ.symm (.inr j)).1.1 ≠ x := fun h =>
                hj0 (Sum.inr.inj (by
                  have h1 : φ.symm (.inr j) = ⟨⟨x, hx_in_D'⟩, hxO⟩ := Subtype.ext (Subtype.ext h)
                  have h2 := congrArg φ h1; rw [RelIso.apply_symm_apply, hφx] at h2; exact h2))
              have hmemO : (φ.symm (.inr j)).1.1 ∈ Oset :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ.symm (.inr j)).1.2, (φ.symm (.inr j)).2⟩
              refine ⟨hO_eq_K' ▸ Finset.mem_erase.mpr ⟨hne_x, hmemO⟩, fun hreq => ?_⟩
              rw [hreq_eq_inl] at hreq
              rcases Finset.mem_image.mp hreq with ⟨i, _, hi⟩
              exact Sum.inl_ne_inr (φ.symm.injective (Subtype.ext (Subtype.ext hi)))
          have hreq_card : (reqSet K').card = m := by
            rw [hreq_eq_inl, Finset.card_image_of_injective _ (fun i₁ i₂ h => Sum.inl.inj (φ.symm.injective (Subtype.ext (Subtype.ext h)))),
              Finset.card_univ, Fintype.card_fin]
          have htr_card : trials'.card = 2 * b - m - 1 := by
            rw [htr_eq_inr, Finset.card_image_of_injective _ (fun j₁ j₂ h => Sum.inr.inj (φ.symm.injective (Subtype.ext (Subtype.ext h)))),
              Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
          -- `G[cs'.st.D]` has NO hard component (since `O` is an exceptional biclique of size `2b`, NOT a hard component!),
          -- so `G[cs'.st.D]` balances into a `b`-coloring, hence EVERY vertex of `O` is deletable by `balance_delete_from_exceptional`!
          have hO_not_hard : ¬ IsHardComp b ((G.induce (cs'.st.D : Set V)).induce O.supp) := by
            intro hH
            have hcardO : Fintype.card O.supp = 2 * b := by
              have hc := Fintype.card_congr φ.toEquiv; rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc; omega
            rcases hH with ⟨hb2', hoddC⟩ | ⟨hb3, ⟨ψ⟩⟩
            · have := hoddC.2.1; rw [hcardO] at this; rcases this with ⟨t, ht⟩; omega
            · have hc := Fintype.card_congr ψ.toEquiv; rw [Fintype.card_fin] at hc; omega
          have hbal_D' : EquitablyColorableFin (G.induce (cs'.st.D : Set V)) b :=
            cs'.st.balance_D_of_no_hardComp hmin hnear hb2 hXacc (fun C hC => hO_not_hard (hhard_is_O C hC ▸ hC))
          have hcol_D' : (G.induce (cs'.st.D : Set V)).Colorable b := by
            rcases hbal_D' with ⟨fD', hfD'_p, _⟩; exact ⟨Coloring.mk fD' fun h => hfD'_p _ _ h⟩
          have htr_sub_K' : trials' ⊆ compSet K' := Finset.sdiff_subset
          have htr_sub_O : trials' ⊆ Oset := fun u hu => by rw [hOset_eq]; exact Finset.mem_insert.mpr (Or.inr (htr_sub_K' hu))
          refine ⟨trials', Finset.card_pos.mp (by omega), htr_sub_K', htr_sub_O, by omega, fun v' hv' => ?_⟩
          have hv'_inr := Finset.mem_image.mp (htr_eq_inr ▸ hv')
          rcases hv'_inr with ⟨j₁, hj₁_er, hv'j⟩
          have hv'O_mem : v' ∈ Oset := htr_sub_O hv'
          rcases (Finset.mem_filter.mp hv'O_mem).2 with ⟨hv'D', hv'O⟩
          have hp := cs'.st.exceptionalBiclique_in_D_props hore hb2 hXacc O hodd hm1 (by omega) φ hv'O
          have hφv' : φ ⟨⟨v', hv'D'⟩, hv'O⟩ = .inr j₁ := by
            have : (⟨⟨v', hv'D'⟩, hv'O⟩ : O.supp) = φ.symm (.inr j₁) := Subtype.ext (Subtype.ext hv'j.symm)
            rw [this, RelIso.apply_symm_apply]
          have hdv'_m : degIn G cs'.st.D v' = m := by rw [hφv'] at hp; exact hp.2.2.2
          have hv'_nl : ¬ IsLarge G r v' := by have := hp.2.2.1; unfold IsLarge; dsimp only [a, b] at *; omega
          have hv'_del : cs'.st.IsDeletable v' := by
            refine ⟨hv'D', ?_⟩
            have hbal := balance_delete_from_exceptional hmin (G.induce (cs'.st.D : Set V)) hb2 hbr
              hcard_D' (cs'.st.ore_D hore hXacc) hcol_D' O ⟨m, hodd, hm1, by omega, ⟨φ⟩⟩ hv'O
            let eDel : G.induce (cs'.st.D.erase v' : Set V) ≃g
                ((G.induce (cs'.st.D : Set V)).induce {z : ↥(cs'.st.D : Set V) | z ≠ ⟨v', hv'D'⟩}) :=
              { toFun := fun z => ⟨⟨z.1, (Finset.mem_erase.mp z.2).2⟩, fun h => (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h)⟩
                invFun := fun z => ⟨z.1.1, Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), z.1.2⟩⟩
                left_inv := fun _ => Subtype.ext rfl
                right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
                map_rel_iff' := Iff.rfl }
            exact equitablyColorableFin_of_iso_cast eDel hbal
          rcases hp.2.1 with ⟨x', _, hsolo'⟩
          have hconn_er : (G.induce (Oset.erase v' : Set V)).Connected := by
            have hc := completeBipartiteGraph_delete_inr_connected hm1 hn3 j₁
            let eE : ((completeBipartiteGraph (Fin m) (Fin (2 * b - m))).induce {z | z ≠ .inr j₁}) ≃g
                G.induce (Oset.erase v' : Set V) :=
              { toFun := fun z => ⟨(φ.symm z.1).1.1, Finset.mem_erase.mpr
                  ⟨fun h => z.2 (φ.symm.injective (Subtype.ext (Subtype.ext (h.trans hv'j.symm)))),
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ.symm z.1).1.2, (φ.symm z.1).2⟩⟩⟩
                invFun := fun y =>
                  let hy := (Finset.mem_filter.mp (Finset.mem_erase.mp y.2).2).2
                  ⟨φ ⟨⟨y.1, hy.choose⟩, hy.choose_spec⟩, fun h => (Finset.mem_erase.mp y.2).1 (by
                    have h1 := congrArg (fun t : O.supp => t.1.1) (congrArg φ.symm h)
                    simp only [RelIso.symm_apply_apply] at h1; exact h1.trans hv'j)⟩
                left_inv := fun z => Subtype.ext (by
                  have h1 : (⟨⟨(φ.symm z.1).1.1, _⟩, _⟩ : O.supp) = φ.symm z.1 := Subtype.ext (Subtype.ext rfl)
                  change φ ⟨⟨(φ.symm z.1).1.1, _⟩, _⟩ = z.1
                  rw [h1, RelIso.apply_symm_apply])
                right_inv := fun y => Subtype.ext (by
                  change (φ.symm (φ ⟨⟨y.1, _⟩, _⟩)).1.1 = y.1
                  rw [RelIso.symm_apply_apply])
                map_rel_iff' := fun {_ _} => φ.symm.map_adj_iff }
            exact connected_of_iso eE hc
          refine ⟨hv'_nl, hv'_del, x', hsolo_in_X0 v' (htr_sub_K' hv') x' hsolo', hsolo',
            hO_er_isComp v' (htr_sub_K' hv') hconn_er, Or.inr ?_⟩
          -- `IsBicRem K' (Oset.erase v')`!
          have hOset_card : Oset.card = 2 * b := by
            have hbij : Oset.card = Fintype.card O.supp := by
              rw [← Finset.card_univ]
              refine Finset.card_bij
                (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).2.choose⟩, (Finset.mem_filter.mp hu).2.choose_spec⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg (fun t : O.supp => t.1.1) h)
                (fun z _ => ⟨z.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.2, z.2⟩, Subtype.ext (Subtype.ext rfl)⟩)
            have hc := Fintype.card_congr φ.toEquiv; rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
            omega
          have hreq_sub_er : reqSet K' ⊆ Oset.erase v' := fun u hu =>
            Finset.mem_erase.mpr ⟨fun huv => (Finset.mem_sdiff.mp hv').2 (huv ▸ hu),
              by rw [hOset_eq]; exact Finset.mem_insert.mpr (Or.inr (by dsimp only [reqSet] at hu; simp only [hK'_ne_Q0, ↓reduceIte] at hu; exact (Finset.mem_filter.mp hu).1))⟩
          refine ⟨by have := Finset.card_erase_add_one hv'O_mem; omega,
            Finset.card_pos.mp (by omega), hreq_sub_er, ?_, ?_, ?_⟩
          · intro u hu
            rcases Finset.mem_image.mp (hreq_eq_inl ▸ hu) with ⟨i, _, hui⟩
            have huv' : G.Adj u v' := by rw [← hui, ← hv'j]; exact φ.symm.map_adj_iff.mpr (by simp)
            have huO : u ∈ Oset := (Finset.mem_erase.mp (hreq_sub_er hu)).2
            have hsat_u := (hO_sat u huO).1
            have hN_er : N_in G (Oset.erase v') u = (N_in G cs'.st.D u).erase v' := by
              ext w; simp only [mem_N_in, Finset.mem_erase]
              exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, hO_comp.2.1 h3⟩,
                fun ⟨h1, h2, h3⟩ => ⟨h2, h1, hO_comp.2.2.2 u huO w h3 h2⟩⟩
            have hv'_memN : v' ∈ N_in G cs'.st.D u := mem_N_in.mpr ⟨huv', hv'D'⟩
            have h1 : degIn G (Oset.erase v') u + 1 = degIn G cs'.st.D u := by
              unfold degIn; rw [hN_er]; exact Finset.card_erase_add_one hv'_memN
            omega
          · intro u hu
            have huO : u ∈ Oset := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).2
            rcases (Finset.mem_filter.mp huO).2 with ⟨huD', huO'⟩
            have hu_inr : ∃ j, (φ.symm (.inr j)).1.1 = u := by
              cases hφu : φ ⟨⟨u, huD'⟩, huO'⟩ with
              | inl i =>
                exfalso; apply (Finset.mem_sdiff.mp hu).2; rw [hreq_eq_inl]
                refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
                have h1 := congrArg (fun t : O.supp => t.1.1) (φ.symm_apply_apply ⟨⟨u, huD'⟩, huO'⟩)
                rw [hφu] at h1; exact h1
              | inr j =>
                refine ⟨j, ?_⟩
                have h1 := congrArg (fun t : O.supp => t.1.1) (φ.symm_apply_apply ⟨⟨u, huD'⟩, huO'⟩)
                rw [hφu] at h1; exact h1
            rcases hu_inr with ⟨j, huj⟩
            have huv'_nadj : ¬ G.Adj u v' := by
              rw [← huj, ← hv'j]; intro hadj; have := φ.symm.map_adj_iff.mp hadj; simp at this
            have hN_er : N_in G (Oset.erase v') u = N_in G cs'.st.D u := by
              ext w; simp only [mem_N_in, Finset.mem_erase]
              exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, hO_comp.2.1 h3⟩,
                fun ⟨h1, h2⟩ => ⟨h1, fun h => huv'_nadj (h ▸ h1), hO_comp.2.2.2 u huO w h2 h1⟩⟩
            have h1 : degIn G (Oset.erase v') u = degIn G cs'.st.D u := by unfold degIn; rw [hN_er]
            rw [h1]; exact (hO_sat u huO).1
          · intro hb_eq2
            have hm1' : m = 1 := by rcases hodd with ⟨k, hk⟩; omega
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (reqSet K').card)
            refine ⟨z, hz, ?_⟩
            rcases Finset.mem_image.mp (hreq_eq_inl ▸ hz) with ⟨i, _, hzi⟩
            have hzO : z ∈ Oset := (Finset.mem_erase.mp (hreq_sub_er hz)).2
            rcases (Finset.mem_filter.mp hzO).2 with ⟨hzD', hzO'⟩
            have hpz := cs'.st.exceptionalBiclique_in_D_props hore hb2 hXacc O hodd hm1 (by omega) φ hzO'
            have hφz : φ ⟨⟨z, hzD'⟩, hzO'⟩ = .inl i := by
              have : (⟨⟨z, hzD'⟩, hzO'⟩ : O.supp) = φ.symm (.inl i) := Subtype.ext (Subtype.ext hzi.symm)
              rw [this, RelIso.apply_symm_apply]
            have hdz : degIn G cs'.st.D z = 2 * b - m := by rw [hφz] at hpz; exact hpz.2.2.2
            have hsat_z := hpz.2.2.1
            unfold IsLarge; dsimp only [a, b] at *; omega
      rcases hex_trials' with ⟨trials', hreq_ne', htr_sub', htr_O', htr_card', htr_props'⟩
      -- Assemble `ValidBranchAt K'` with `visited' = insert K' visited`, `rem'`, `actComp' = Oset`, `trials'`!
      refine ⟨K', Or.inr ⟨hK'_notvis, ?_⟩, hx_adj_req, hN_B0_x⟩
      refine ⟨cs', rem', Oset, trials',
        Finset.mem_insert.mpr (Or.inr hQ_vis), Finset.mem_insert_self _ _, hOut'_nl,
        ?_, hO_comp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun h => False.elim (hK'_ne_Q0 h),
        fun _ => ⟨x, by rw [hOset_eq]; exact Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩,
        hIn'_vf, hreq_ne',
        fun w hw => by simp only [hK'_ne_Q0, ↓reduceIte]; exact hdeg_X0_req w hw,
        htr_sub', htr_O', by simp only [hK'_ne_Q0, ↓reduceIte]; exact htr_card', htr_props'⟩
      · -- `rem' K` for `K ∈ (insert K' visited).erase K' = visited` is `IsCompOf cs'.st.D`!
        intro K hK
        have hK_vis : K ∈ visited := (Finset.mem_insert.mp (Finset.mem_erase.mp hK).2).resolve_left (Finset.mem_erase.mp hK).1
        have h1 := (hrem'_ok K hK_vis).1
        refine ⟨⟨h1.1, fun u hu => by rw [hD']; exact Finset.mem_insert.mpr (Or.inr (h1.2.1 hu)),
          h1.2.2.1, fun u hu w hwD' huw => ?_⟩, (hrem'_ok K hK_vis).2⟩
        rw [hD'] at hwD'
        rcases Finset.mem_insert.mp hwD' with hwx | hwDv
        · exfalso; rw [hwx] at huw
          have huO := hO_comp.2.2.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in_D', hxO⟩) u
            (by rw [hD']; exact Finset.mem_insert.mpr (Or.inr (h1.2.1 hu))) huw.symm
          have huK' : u ∈ compSet K' := hO_eq_K' ▸ Finset.mem_erase.mpr ⟨fun h => hx_not_Dv (h ▸ h1.2.1 hu), huO⟩
          by_cases hKK : K = K_cur
          · subst hKK; simp only [rem', ↓reduceIte] at hu
            exact Finset.disjoint_left.mp (hdisj_au K' hK'_notvis) (Finset.mem_erase.mp hu).2 huK'
          · simp only [rem', hKK, ↓reduceIte] at hu
            exact Finset.disjoint_left.mp (hdisj_ru K (Finset.mem_erase.mpr ⟨hKK, hK_vis⟩) K' hK'_notvis) hu huK'
        · exact h1.2.2.2 u hu w hwDv huw
      · -- Untouched `K ∉ insert K' visited`: `IsCompOf cs'.st.D (compSet K)`!
        intro K hK
        have hK_ne : K ≠ K' := fun h => hK (Finset.mem_insert.mpr (Or.inl h))
        have hK_nv : K ∉ visited := fun h => hK (Finset.mem_insert.mpr (Or.inr h))
        have h1 := hunt'_ok K hK_nv
        refine ⟨h1.1, fun u hu => by rw [hD']; exact Finset.mem_insert.mpr (Or.inr (h1.2.1 hu)),
          h1.2.2.1, fun u hu w hwD' huw => ?_⟩
        rw [hD'] at hwD'
        rcases Finset.mem_insert.mp hwD' with hwx | hwDv
        · exfalso; rw [hwx] at huw
          have huO := hO_comp.2.2.2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_in_D', hxO⟩) u
            (by rw [hD']; exact Finset.mem_insert.mpr (Or.inr (h1.2.1 hu))) huw.symm
          have huK' : u ∈ compSet K' := hO_eq_K' ▸ Finset.mem_erase.mpr ⟨fun h => hx_not_Dv (h ▸ h1.2.1 hu), huO⟩
          exact Finset.disjoint_left.mp (hcompSet_disj hK_ne) hu huK'
        · exact h1.2.2.2 u hu w hwDv huw
      · -- Cover of `cs'.st.D`
        intro u huD'; rw [hD'] at huD'
        rcases Finset.mem_insert.mp huD' with rfl | huDv
        · exact Or.inl (by rw [hOset_eq]; exact Finset.mem_insert_self _ _)
        · rcases hcover_Dv u huDv with ⟨K, hK_vis, huK⟩ | ⟨K, hK_nv, huK⟩
          · exact Or.inr (Or.inl ⟨K, Finset.mem_erase.mpr ⟨fun h => hK'_notvis (h ▸ hK_vis), Finset.mem_insert.mpr (Or.inr hK_vis)⟩, huK⟩)
          · by_cases hKK' : K = K'
            · exact Or.inl (by rw [hOset_eq, ← hKK']; exact Finset.mem_insert.mpr (Or.inr huK))
            · exact Or.inr (Or.inr ⟨K, fun h => by
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact hKK' h1
                · exact hK_nv h2, huK⟩)
      · -- Disjointness `Oset` vs `rem' K` (`K ∈ visited`)
        intro K hK; rw [Finset.disjoint_left]; intro u huO huR
        have hK_vis : K ∈ visited := (Finset.mem_insert.mp (Finset.mem_erase.mp hK).2).resolve_left (Finset.mem_erase.mp hK).1
        rw [hOset_eq] at huO
        rcases Finset.mem_insert.mp huO with rfl | huK'
        · exact hx_not_Dv ((hrem'_ok K hK_vis).1.2.1 huR)
        · by_cases hKK : K = K_cur
          · subst hKK; simp only [rem', ↓reduceIte] at huR
            exact Finset.disjoint_left.mp (hdisj_au K' hK'_notvis) (Finset.mem_erase.mp huR).2 huK'
          · simp only [rem', hKK, ↓reduceIte] at huR
            exact Finset.disjoint_left.mp (hdisj_ru K (Finset.mem_erase.mpr ⟨hKK, hK_vis⟩) K' hK'_notvis) huR huK'
      · -- Disjointness `Oset` vs `compSet K` (`K ∉ insert K' visited`)
        intro K hK; rw [Finset.disjoint_left]; intro u huO huK
        have hK_ne : K ≠ K' := fun h => hK (Finset.mem_insert.mpr (Or.inl h))
        rw [hOset_eq] at huO
        rcases Finset.mem_insert.mp huO with rfl | huK'
        · exact Finset.disjoint_left.mp hdisjXB hx_X0 (hcompSet_sub K huK)
        · exact Finset.disjoint_left.mp (hcompSet_disj hK_ne) huK huK'
      · -- Disjointness `rem' K₁` vs `rem' K₂` (`K₁ ≠ K₂ ∈ visited`)
        intro K₁ hK₁ K₂ hK₂ hne
        have h1 : K₁ ∈ visited := (Finset.mem_insert.mp (Finset.mem_erase.mp hK₁).2).resolve_left (Finset.mem_erase.mp hK₁).1
        have h2 : K₂ ∈ visited := (Finset.mem_insert.mp (Finset.mem_erase.mp hK₂).2).resolve_left (Finset.mem_erase.mp hK₂).1
        by_cases hk1 : K₁ = K_cur
        · subst hk1; simp only [rem', ↓reduceIte, hne.symm]
          exact Disjoint.mono_left (Finset.erase_subset _ _) (hdisj_ar K₂ (Finset.mem_erase.mpr ⟨hne.symm, h2⟩))
        · by_cases hk2 : K₂ = K_cur
          · subst hk2; simp only [rem', ↓reduceIte, hk1]
            exact (Disjoint.mono_left (Finset.erase_subset _ _) (hdisj_ar K₁ (Finset.mem_erase.mpr ⟨hk1, h1⟩))).symm
          · simp only [rem', hk1, hk2, ↓reduceIte]
            exact hdisj_rr K₁ (Finset.mem_erase.mpr ⟨hk1, h1⟩) K₂ (Finset.mem_erase.mpr ⟨hk2, h2⟩) hne
      · -- Disjointness `rem' K₁` vs `compSet K₂` (`K₁ ∈ visited`, `K₂ ∉ insert K' visited`)
        intro K₁ hK₁ K₂ hK₂
        have h1 : K₁ ∈ visited := (Finset.mem_insert.mp (Finset.mem_erase.mp hK₁).2).resolve_left (Finset.mem_erase.mp hK₁).1
        have h2 : K₂ ∉ visited := fun h => hK₂ (Finset.mem_insert.mpr (Or.inr h))
        by_cases hk1 : K₁ = K_cur
        · subst hk1; simp only [rem', ↓reduceIte]
          exact Disjoint.mono_left (Finset.erase_subset _ _) (hdisj_au K₂ h2)
        · simp only [rem', hk1, ↓reduceIte]
          exact hdisj_ru K₁ (Finset.mem_erase.mpr ⟨hk1, h1⟩) K₂ h2
      · -- `∀ u ∈ cs'.InX, ∃ K ∈ insert K' visited, u ∈ compSet K`
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact ⟨K_cur, Finset.mem_insert.mpr (Or.inr hKc_vis), htr_sub hv_tr⟩
        · rcases hIn_vis u hu' with ⟨K, hK, huK⟩
          exact ⟨K, Finset.mem_insert.mpr (Or.inr hK), huK⟩
      · -- `∀ u ∈ cs'.InX, ∀ y ∈ X₀ \ cs'.OutX, ¬ G.Adj u y`
        intro u hu y hy
        have hy_X0 : y ∈ X₀ := (Finset.mem_sdiff.mp hy).1
        have hy_notOut' : y ∉ insert x cs.OutX := (Finset.mem_sdiff.mp hy).2
        have hyx : y ≠ x := fun h => hy_notOut' (Finset.mem_insert.mpr (Or.inl h))
        have hy_notOut : y ∉ cs.OutX := fun h => hy_notOut' (Finset.mem_insert.mpr (Or.inr h))
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · have hy_Xset : y ∈ cs.st.Xset := by
            rw [cs.hX_eq]; exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hy_X0, hy_notOut⟩))
          exact hsolo.misses_erase y (Finset.mem_erase.mpr ⟨hyx, hy_Xset⟩)
        · exact hIn_miss u hu' y (Finset.mem_sdiff.mpr ⟨hy_X0, hy_notOut⟩)
  -- Helper 6: **Closed Rooted Tree `T : Finset Comp`** (by finite induction on `Fintype.card Comp - T.card`)!
  let GoodTree (T : Finset Comp) : Prop :=
    Q₀ ∈ T ∧ ∀ K ∈ T, ∃ visited : Finset Comp, visited ⊆ T ∧ ValidBranchAt K visited
  let TreeClosed (T : Finset Comp) : Prop :=
    Q₀ ∈ T ∧
    ∀ K ∈ T, ∃ (tr : Finset V),
      tr ⊆ compSet K ∧
      (if K = Q₀ then 3 else 2) ≤ tr.card ∧
      (reqSet K).Nonempty ∧
      (∀ w ∈ reqSet K, degIn G X₀ w ≤ if K = Q₀ then 1 else 2) ∧
      ∀ v ∈ tr, ∃ K' ∈ T, ∃ x ∈ X₀, (∀ w ∈ reqSet K', G.Adj x w) ∧ N_in G B₀ x \ reqSet K' = {v}
  have hbuild_closed : ∀ n : ℕ, ∀ T : Finset Comp, GoodTree T → Fintype.card Comp - T.card ≤ n →
      ∃ T' : Finset Comp, TreeClosed T' := by
    intro n
    induction n with
    | zero =>
      intro T hT hcard0
      have hT_eq : T = Finset.univ := Finset.eq_univ_of_card T (by
        have hle : T.card ≤ Fintype.card Comp := Finset.card_le_univ T; omega)
      refine ⟨T, hT.1, fun K hK => ?_⟩
      rcases hT.2 K hK with ⟨visited, _, cs, rem, actComp, trials, hQ_v, hK_v, hOut_nl, hrem_ok,
        hact_ok, hunt_ok, hcov, hd1, hd2, hd3, hd4, hIn_v, hIn_m, hact_rt, hact_xo, hIn_vf', hreq_ne, hdeg_req,
        htr_sub, htr_act, htr_card, htr_props⟩
      refine ⟨trials, htr_sub, htr_card, hreq_ne, hdeg_req, fun v hv => ?_⟩
      rcases htr_props v hv with ⟨hv_nl, hv_del, x, hx_free, hsolo, hact_er_ok, hact_er_rem⟩
      obtain ⟨K', _, hxw, hN_eq⟩ := hbranch_step K cs visited rem actComp trials
        hQ_v hK_v hOut_nl hrem_ok hact_ok hunt_ok hcov hd1 hd2 hd3 hd4 hIn_v hIn_m hact_rt hact_xo hIn_vf' htr_sub htr_act
        v hv hv_nl hv_del x hx_free hsolo hact_er_ok hact_er_rem
      exact ⟨K', hT_eq ▸ Finset.mem_univ K', x, (Finset.mem_sdiff.mp hx_free).1, hxw, hN_eq⟩
    | succ n ih =>
      intro T hT hle
      by_cases hclosed : TreeClosed T
      · exact ⟨T, hclosed⟩
      · -- Some `K ∈ T` has a trial landing outside `T`; add that fresh `K' ∉ T` and apply `ih`!
        have hex_escape : ∃ K' : Comp, K' ∉ T ∧ ∃ visited' : Finset Comp, visited' ⊆ insert K' T ∧ ValidBranchAt K' visited' := by
          by_contra hno_esc; push Not at hno_esc
          apply hclosed
          refine ⟨hT.1, fun K hK => ?_⟩
          rcases hT.2 K hK with ⟨visited, hvis_sub, cs, rem, actComp, trials, hQ_v, hK_v, hOut_nl, hrem_ok,
            hact_ok, hunt_ok, hcov, hd1, hd2, hd3, hd4, hIn_v, hIn_m, hact_rt, hact_xo, hIn_vf', hreq_ne, hdeg_req,
            htr_sub, htr_act, htr_card, htr_props⟩
          refine ⟨trials, htr_sub, htr_card, hreq_ne, hdeg_req, fun v hv => ?_⟩
          rcases htr_props v hv with ⟨hv_nl, hv_del, x, hx_free, hsolo, hact_er_ok, hact_er_rem⟩
          obtain ⟨K', hK'_or, hxw, hN_eq⟩ := hbranch_step K cs visited rem actComp trials
            hQ_v hK_v hOut_nl hrem_ok hact_ok hunt_ok hcov hd1 hd2 hd3 hd4 hIn_v hIn_m hact_rt hact_xo hIn_vf' htr_sub htr_act
            v hv hv_nl hv_del x hx_free hsolo hact_er_ok hact_er_rem
          have hK'_T : K' ∈ T := by
            by_contra hK'_notT
            rcases hK'_or with hK'_vis | ⟨_, hvb'⟩
            · exact hK'_notT (hvis_sub hK'_vis)
            · exact hno_esc K' hK'_notT (insert K' visited) (Finset.insert_subset_insert K' hvis_sub) hvb'
          exact ⟨K', hK'_T, x, (Finset.mem_sdiff.mp hx_free).1, hxw, hN_eq⟩
        rcases hex_escape with ⟨K', hK'_notT, visited', hvis'_sub, hvb'⟩
        have hT'_good : GoodTree (insert K' T) := by
          refine ⟨Finset.mem_insert.mpr (Or.inr hT.1), fun K hK => ?_⟩
          rcases Finset.mem_insert.mp hK with rfl | hKT
          · exact ⟨visited', hvis'_sub, hvb'⟩
          · rcases hT.2 K hKT with ⟨vis, hvis, hvb⟩
            exact ⟨vis, fun u hu => Finset.mem_insert.mpr (Or.inr (hvis hu)), hvb⟩
        have hcard_ins : (insert K' T).card = T.card + 1 := Finset.card_insert_of_notMem hK'_notT
        have hle_univ : (insert K' T).card ≤ Fintype.card Comp := Finset.card_le_univ _
        exact ih (insert K' T) hT'_good (by omega)
  have hbase_good : GoodTree {Q₀} := by
    refine ⟨Finset.mem_singleton_self _, fun K hK => ?_⟩
    rw [Finset.mem_singleton.mp hK]
    exact ⟨{Q₀}, Finset.Subset.refl _, hbranch_base⟩
  obtain ⟨T, hQ₀_T, hT_node⟩ := hbuild_closed (Fintype.card Comp) {Q₀} hbase_good (Nat.sub_le _ _)
  -- Helper 7: **Counting Contradiction** (`3 + 2(|T|-1) ≤ 1 + 2(|T|-1)`)!
  let trOf : ∀ K : ↥(T : Set Comp), Finset V := fun K => (hT_node K.1 K.2).choose
  have htrOf_spec : ∀ K : ↥(T : Set Comp),
      trOf K ⊆ compSet K.1 ∧
      (if K.1 = Q₀ then 3 else 2) ≤ (trOf K).card ∧
      (reqSet K.1).Nonempty ∧
      (∀ w ∈ reqSet K.1, degIn G X₀ w ≤ if K.1 = Q₀ then 1 else 2) ∧
      ∀ v ∈ trOf K, ∃ K' ∈ T, ∃ x ∈ X₀, (∀ w ∈ reqSet K', G.Adj x w) ∧ N_in G B₀ x \ reqSet K' = {v} :=
    fun K => (hT_node K.1 K.2).choose_spec
  let anchorOf : ↥(T : Set Comp) → V := fun K => (htrOf_spec K).2.2.1.choose
  have hanchor_mem : ∀ K : ↥(T : Set Comp), anchorOf K ∈ reqSet K.1 :=
    fun K => (htrOf_spec K).2.2.1.choose_spec
  -- Map each pair `(K ∈ T, v ∈ trOf K)` injectively into `(K' ∈ T, x ∈ N_in G X₀ (anchorOf K'))`!
  let LHS_set : Finset (Σ K : ↥(T : Set Comp), V) := Finset.univ.sigma (fun K => trOf K)
  let RHS_set : Finset (Σ K' : ↥(T : Set Comp), V) := Finset.univ.sigma (fun K' => N_in G X₀ (anchorOf K'))
  have hcard_le : LHS_set.card ≤ RHS_set.card := by
    refine Finset.card_le_card_of_injOn
      (fun p =>
        if hp : p.2 ∈ trOf p.1 then
          let h := (htrOf_spec p.1).2.2.2.2 p.2 hp
          ⟨⟨h.choose, h.choose_spec.1⟩, h.choose_spec.2.choose⟩
        else ⟨p.1, anchorOf p.1⟩) ?_ ?_
    · intro p hp
      have hp2 : p.2 ∈ trOf p.1 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp)).2
      simp only [hp2, ↓reduceDIte, Finset.mem_coe, RHS_set, Finset.mem_sigma, Finset.mem_univ, true_and]
      let h := (htrOf_spec p.1).2.2.2.2 p.2 hp2
      have hK'_T : h.choose ∈ T := h.choose_spec.1
      have hx_X0 : h.choose_spec.2.choose ∈ X₀ := h.choose_spec.2.choose_spec.1
      have hx_adj : ∀ w ∈ reqSet h.choose, G.Adj h.choose_spec.2.choose w := h.choose_spec.2.choose_spec.2.1
      exact mem_N_in.mpr ⟨(hx_adj (anchorOf ⟨h.choose, hK'_T⟩) (hanchor_mem ⟨h.choose, hK'_T⟩)).symm, hx_X0⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 : p₁.2 ∈ trOf p₁.1 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)).2
      have h2 : p₂.2 ∈ trOf p₂.1 := (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)).2
      simp only [h1, h2, ↓reduceDIte] at hEq
      let e1 := (htrOf_spec p₁.1).2.2.2.2 p₁.2 h1
      let e2 := (htrOf_spec p₂.1).2.2.2.2 p₂.2 h2
      let K₁' : Comp := e1.choose
      let K₂' : Comp := e2.choose
      let x₁ : V := e1.choose_spec.2.choose
      let x₂ : V := e2.choose_spec.2.choose
      have hK'_eq : K₁' = K₂' := congrArg Subtype.val (Sigma.mk.inj hEq).1
      have hx_eq : x₁ = x₂ := eq_of_heq (Sigma.mk.inj hEq).2
      have hN1 : N_in G B₀ x₁ \ reqSet K₁' = {p₁.2} := e1.choose_spec.2.choose_spec.2.2
      have hN2 : N_in G B₀ x₂ \ reqSet K₂' = {p₂.2} := e2.choose_spec.2.choose_spec.2.2
      rw [hK'_eq, hx_eq] at hN1
      have hv_eq : p₁.2 = p₂.2 := Finset.singleton_injective (hN1.symm.trans hN2)
      have hK_eq : p₁.1 = p₂.1 := by
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (hcompSet_disj hne)
          ((htrOf_spec p₁.1).1 h1) (hv_eq ▸ (htrOf_spec p₂.1).1 h2)
      exact Sigma.ext hK_eq (heq_of_eq hv_eq)
  have hLHS_ge : 3 + 2 * (T.card - 1) ≤ LHS_set.card := by
    rw [Finset.card_sigma]
    let Q₀T : ↥(T : Set Comp) := ⟨Q₀, hQ₀_T⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q₀T)]
    have hroot : 3 ≤ (trOf Q₀T).card := by
      have h1 := (htrOf_spec Q₀T).2.1; simp only [Q₀T, ↓reduceIte] at h1; exact h1
    have hrest : 2 * (T.card - 1) ≤ ∑ K ∈ (Finset.univ : Finset ↥(T : Set Comp)).erase Q₀T, (trOf K).card := by
      have hcard_er : ((Finset.univ : Finset ↥(T : Set Comp)).erase Q₀T).card = T.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ Q₀T), Finset.card_univ]
        congr 1; rw [← Finset.card_univ]
        exact Finset.card_bij (fun x _ => x.1) (fun x _ => Finset.mem_coe.mp x.2)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, Finset.mem_coe.mpr hx⟩, Finset.mem_univ _, rfl⟩)
      calc 2 * (T.card - 1) = ∑ _K ∈ (Finset.univ : Finset ↥(T : Set Comp)).erase Q₀T, 2 := by
            rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun K hK => by
            have hne : K.1 ≠ Q₀ := fun h => (Finset.mem_erase.mp hK).1 (Subtype.ext h)
            have h1 := (htrOf_spec K).2.1; simp only [hne, ↓reduceIte] at h1; exact h1)
    omega
  have hRHS_le : RHS_set.card ≤ 1 + 2 * (T.card - 1) := by
    rw [Finset.card_sigma]
    let Q₀T : ↥(T : Set Comp) := ⟨Q₀, hQ₀_T⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q₀T)]
    have hroot : (N_in G X₀ (anchorOf Q₀T)).card ≤ 1 := by
      have h1 := (htrOf_spec Q₀T).2.2.2.1 (anchorOf Q₀T) (hanchor_mem Q₀T)
      simp only [Q₀T, ↓reduceIte] at h1; exact h1
    have hrest : ∑ K ∈ (Finset.univ : Finset ↥(T : Set Comp)).erase Q₀T, (N_in G X₀ (anchorOf K)).card ≤
        2 * (T.card - 1) := by
      have hcard_er : ((Finset.univ : Finset ↥(T : Set Comp)).erase Q₀T).card = T.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ Q₀T), Finset.card_univ]
        congr 1; rw [← Finset.card_univ]
        exact Finset.card_bij (fun x _ => x.1) (fun x _ => Finset.mem_coe.mp x.2)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, Finset.mem_coe.mpr hx⟩, Finset.mem_univ _, rfl⟩)
      calc _ ≤ ∑ _K ∈ (Finset.univ : Finset ↥(T : Set Comp)).erase Q₀T, 2 := Finset.sum_le_sum (fun K hK => by
            have hne : K.1 ≠ Q₀ := fun h => (Finset.mem_erase.mp hK).1 (Subtype.ext h)
            have h1 := (htrOf_spec K).2.2.2.1 (anchorOf K) (hanchor_mem K)
            simp only [hne, ↓reduceIte] at h1; exact h1)
        _ = 2 * (T.card - 1) := by rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_comm]
    omega
  omega

/-- **Core Theorem of Section 6.2**: At a lexicographic optimizer `(c, iL)` of `CleanFamily P`,
`B = Bset G c iS` is CLEAN (contains NO exceptional biclique component)! -/
theorem clean_of_lex_minimizer {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} (hmin : IsMinCounterexample r s G) {iS X : Fin r}
    {P : (V → Fin r) → Fin r → Prop} (hfam : CleanFamily G r s iS X P)
    {c : V → Fin r} {iL : Fin r} (hP : P c iL)
    (hb2 : 2 ≤ inaccCount G c iS)
    {f : V → ℕ → ℚ} (hf : IsCostFn (inaccCount G c iS) f)
    (hmin_phi : ∀ c' iL', P c' iL' → Phi G f c iS X ≤ Phi G f c' iS X)
    (hmax_lg : ∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
      largePayerCount G r c' iS ≤ largePayerCount G r c iS)
    (hmin_exc : ∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
      largePayerCount G r c' iS = largePayerCount G r c iS →
      excBicliqueCount G c iS ≤ excBicliqueCount G c' iS) :
    IsClean G c iS :=
  clean_of_lex_minimizer_avoid hmin hfam.toAvoid hP hb2 hf hmin_phi hmax_lg hmin_exc
    (fun _ h => by simp at h)

/-- **Lemma 6.2 (`clean`, Avoid-generalized)**: Minimizing `(Phi, -largePayerCount, excBicliqueCount)`
over a `CleanFamilyAvoid G r s iS X v_f_opt P` yields a coloring `(c, iL)` in `P` where `B` is CLEAN
and NO solo `v ∈ B` nonadjacent to `v_f` has a large recipient! -/
theorem exists_clean_minimizer_avoid {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} (hmin : IsMinCounterexample r s G) {iS X : Fin r}
    {v_f_opt : Option V} (P : (V → Fin r) → Fin r → Prop)
    (hfam : CleanFamilyAvoid G r s iS X v_f_opt P)
    (hb2 : ∀ c iL, P c iL → 2 ≤ inaccCount G c iS)
    (f : V → ℕ → ℚ) (hf : ∀ c iL, P c iL → IsCostFn (inaccCount G c iS) f)
    (hvf : ∀ c iL, P c iL → ∀ v_f, v_f_opt = some v_f →
      v_f ∈ Bset G c iS ∧
      degIn G (Bset G c iS) v_f ≤ 1 ∧
      (∀ u ∈ Bset G c iS, G.Adj u v_f → degIn G (Bset G c iS) u < 2 * inaccCount G c iS - 1) ∧
      (∀ x ∈ colorClass c X, ¬ IsMovable G c iS x → ¬ G.Adj x v_f)) :
    ∃ c iL, P c iL ∧
      (∀ c' iL', P c' iL' → Phi G f c iS X ≤ Phi G f c' iS X) ∧
      (∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
        largePayerCount G r c' iS ≤ largePayerCount G r c iS) ∧
      (∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
        largePayerCount G r c' iS = largePayerCount G r c iS →
        excBicliqueCount G c iS ≤ excBicliqueCount G c' iS) ∧
      IsClean G c iS ∧
      (∀ v ∈ Bset G c iS, (∀ v_f, v_f_opt = some v_f → ¬ G.Adj v v_f) →
        ∀ x ∈ colorClass c X, N_in G (colorClass c X) v = {x} → ¬ IsLarge G r x) := by
  obtain ⟨c, iL, hP, hmin_phi, hmax_lg, hmin_exc⟩ := exists_lex_minimizer_avoid G hfam f
  have hb2_c := hb2 c iL hP
  have hf_c := hf c iL hP
  have hclean : IsClean G c iS :=
    clean_of_lex_minimizer_avoid hmin hfam hP hb2_c hf_c hmin_phi hmax_lg hmin_exc (hvf c iL hP)
  refine ⟨c, iL, hP, hmin_phi, hmax_lg, hmin_exc, hclean, ?_⟩
  intro v hvB hv_avoid x hxX hsolo hx_lg
  have hmax := (hfam.valid c iL hP).1
  have htarg := (hfam.valid c iL hP).2
  have hXacc := htarg.mem_acc
  have hv_adj_x : G.Adj v x := (mem_N_in.mp (by rw [hsolo]; exact Finset.mem_singleton_self x)).1
  have hv_nl : ¬ IsLarge G r v := by
    have hore := hmin.hadm.1 v x hv_adj_x
    unfold IsLarge at hx_lg ⊢; omega
  let cs₀ := CleanState.ofBase hmax.1 hXacc
  have hD0 : cs₀.st.D = Bset G c iS := TermState.D_ofBase hmax.1 hXacc
  have hv_del : cs₀.st.IsDeletable v := by
    refine ⟨by rwa [hD0], ?_⟩
    let b := inaccCount G c iS
    have hbr : b < r := by have := accCount_pos G c iS; have := accCount_add_inaccCount G c iS; omega
    have hcardB : Fintype.card ↥(Bset G c iS : Set V) = b * s + 1 := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact (card_Aset_and_Bset hmax.1 hmin.hfail).2
    have horeB : HasOreDegreeLe (G.induce (Bset G c iS : Set V)) (2 * b) := by
      have h1 := cs₀.st.ore_D hmin.hadm.1 hXacc
      let eB : G.induce (cs₀.st.D : Set V) ≃g G.induce (Bset G c iS : Set V) :=
        { toFun := fun z => ⟨z.1, hD0 ▸ z.2⟩
          invFun := fun z => ⟨z.1, hD0.symm ▸ z.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      intro z₁ z₂ h12
      have hd1 := eB.symm.degree_eq z₁
      have hd2 := eB.symm.degree_eq z₂
      have h3 := h1 (eB.symm z₁) (eB.symm z₂) (eB.symm.map_adj_iff.mpr h12)
      rw [hd1, hd2] at h3; exact h3
    have hcolB : (G.induce (Bset G c iS : Set V)).Colorable b := by
      let eB : inaccClasses G c iS ≃ Fin b := Fintype.equivFinOfCardEq (Fintype.card_coe _)
      refine ⟨Coloring.mk (fun z : ↥(Bset G c iS : Set V) => eB ⟨c z.1, (Finset.mem_filter.mp z.2).2⟩) ?_⟩
      intro z₁ z₂ h12 hEq
      exact hmax.1.2.1 z₁.1 z₂.1 h12 (congrArg Subtype.val (eB.injective hEq))
    have hbal := balance_delete_from_clean hmin (G.induce (Bset G c iS : Set V)) hb2_c hbr
      hcardB horeB hcolB hclean ⟨v, hvB⟩
    let eDel : G.induce (cs₀.st.D.erase v : Set V) ≃g
        ((G.induce (Bset G c iS : Set V)).induce {u : ↥(Bset G c iS : Set V) | u ≠ ⟨v, hvB⟩}) :=
      { toFun := fun z => ⟨⟨z.1, hD0 ▸ (Finset.mem_erase.mp z.2).2⟩, fun h => (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h)⟩
        invFun := fun z => ⟨z.1.1, Finset.mem_erase.mpr ⟨fun h => z.2 (Subtype.ext h), hD0.symm ▸ z.1.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    exact equitablyColorableFin_of_iso_cast eDel hbal
  exact cs₀.no_large_recipient_avoid hmin hfam hP hb2_c hf_c hmin_phi hmax_lg hvB hv_nl hv_del
    ⟨by rwa [hD0], hxX, hsolo⟩ hxX (fun _ _ u hu => by simp [cs₀, CleanState.ofBase] at hu) hv_avoid hx_lg

/-- **Lemma 6.2 (`clean`)**: Minimizing `Φ(X, B)`, then maximizing `largePayerCount`, then
minimizing `excBicliqueCount` over a `CleanFamily P` yields a coloring `(c, iL)` in `P` where
`B` is CLEAN and NO solo at `X` has a large recipient! -/
theorem exists_clean_minimizer {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} (hmin : IsMinCounterexample r s G) {iS X : Fin r}
    (P : (V → Fin r) → Fin r → Prop) (hfam : CleanFamily G r s iS X P)
    (hb2 : ∀ c iL, P c iL → 2 ≤ inaccCount G c iS)
    (f : V → ℕ → ℚ) (hf : ∀ c iL, P c iL → IsCostFn (inaccCount G c iS) f) :
    ∃ c iL, P c iL ∧
      (∀ c' iL', P c' iL' → Phi G f c iS X ≤ Phi G f c' iS X) ∧
      (∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
        largePayerCount G r c' iS ≤ largePayerCount G r c iS) ∧
      (∀ c' iL', P c' iL' → Phi G f c' iS X = Phi G f c iS X →
        largePayerCount G r c' iS = largePayerCount G r c iS →
        excBicliqueCount G c iS ≤ excBicliqueCount G c' iS) ∧
      IsClean G c iS ∧
      (∀ v ∈ Bset G c iS, ∀ x ∈ colorClass c X, N_in G (colorClass c X) v = {x} → ¬ IsLarge G r x) := by
  obtain ⟨c, iL, hP, h1, h2, h3, hclean, hno⟩ :=
    exists_clean_minimizer_avoid hmin P hfam.toAvoid hb2 f hf (fun _ _ _ _ h => by simp at h)
  exact ⟨c, iL, hP, h1, h2, h3, hclean, fun v hv => hno v hv (fun _ h => by simp at h)⟩

end CleanExchangeAndTree

end KKOre
