module

public import KKMS.HoleMove

@[expose] public section

/-!
# The Ten Basic Templates, Rigidity of Basic Decompositions, KK10 Lemma 8, and `O(n^3)` Recognition (`Section 8.2`)

Implements Section 8.2 of the manuscript completely self-contained (zero axioms, kernel-decided):
1. **Explicit Table 3 templates `F_1..F_{10}`** (`tmplF1..tmplF10`) with exact symmetry,
   looplessness, vertex-degree, connectivity, and edge-cut properties.
2. **Independence number `α(B) ≤ |V(B)| / r` for `K_r` and every `F_1..F_{10}`**, immediately
   proving `HasBasicDecomp G V r → IsRigidOn G V r`!
3. **Self-contained proof of KK10 Lemma 8 (`basic_copy_in_single_part`,
   `nonclique_template_is_whole_part`, `clique_is_whole_part_of_clique_decomp`)**.
4. **One-pass template exhaustion (`removeTemplateOnePass`) and missing-pair clique intersection
   `I_v` (`removeCliquesOnePass`)** yielding `isBasicDecomposable G V r : Bool × DecisionCost`
   with exact equivalence to `HasBasicDecomp G V r` and verified `DecisionCost.Valid n`!
-/

namespace KKMS

open SimpleGraph Finset

section Templates

variable {N : ℕ}

/-! ### 1. Table 3 Templates `F_1..F_{10}` and Basic Decomposition Definition -/

/-- A fixed nonclique basic template of palette `r` and order `h`. -/
structure BasicTemplate where
  r : ℕ
  h : ℕ
  adj : Fin h → Fin h → Bool

/-- Undirected pair predicate helper on `ℕ`. -/
def isPair (a b u v : ℕ) : Bool :=
  (u == a && v == b) || (u == b && v == a)

/-- Clique `C_i^p` on `{i, ..., i + p - 1}`. -/
def inCliqueRange (i p u v : ℕ) : Bool :=
  u != v && i ≤ u && u < i + p && i ≤ v && v < i + p

/-- Diamond `D_i = C_i^4 \ {(i, i+3)}`. -/
def inDiamond (i u v : ℕ) : Bool :=
  inCliqueRange i 4 u v && !isPair i (i + 3) u v

/-- `F_1` (`r = 5, h = 10`): 5 blown-up edges `I_j = {2j, 2j+1}` around a pentagon. -/
abbrev tmplF1 : BasicTemplate :=
  { r := 5, h := 10
    adj := fun u v =>
      u.val != v.val &&
        let a := u.val / 2; let b := v.val / 2
        (a == b || (a + 1) % 5 == b || (b + 1) % 5 == a) }

/-- `F_2` (`r = 4, h = 8`): `D_0 + D_4 + {04, 05, 14, 27, 36, 37}`. -/
abbrev tmplF2 : BasicTemplate :=
  { r := 4, h := 8
    adj := fun u v =>
      inDiamond 0 u.val v.val || inDiamond 4 u.val v.val ||
      isPair 0 4 u.val v.val || isPair 0 5 u.val v.val || isPair 1 4 u.val v.val ||
      isPair 2 7 u.val v.val || isPair 3 6 u.val v.val || isPair 3 7 u.val v.val }

/-- `F_3` (`r = 4, h = 8`): `A + (C_4^4 \ {45})`. -/
abbrev tmplF3 : BasicTemplate :=
  { r := 4, h := 8
    adj := fun u v =>
      inCliqueRange 0 4 u.val v.val ||
      (inCliqueRange 4 4 u.val v.val && !isPair 4 5 u.val v.val) ||
      isPair 0 4 u.val v.val || isPair 1 4 u.val v.val ||
      isPair 2 5 u.val v.val || isPair 3 5 u.val v.val }

/-- `F_4` (`r = 4, h = 12`): `A + U + C_8^4`. -/
abbrev tmplF4 : BasicTemplate :=
  { r := 4, h := 12
    adj := fun u v =>
      inCliqueRange 0 4 u.val v.val || inCliqueRange 8 4 u.val v.val ||
      isPair 0 4 u.val v.val || isPair 1 4 u.val v.val ||
      isPair 2 5 u.val v.val || isPair 3 5 u.val v.val ||
      isPair 4 6 u.val v.val || isPair 4 7 u.val v.val ||
      isPair 5 6 u.val v.val || isPair 5 7 u.val v.val ||
      isPair 6 8 u.val v.val || isPair 6 9 u.val v.val ||
      isPair 7 10 u.val v.val || isPair 7 11 u.val v.val }

/-- `F_5` (`r = 3, h = 6`): `D_0 + {04, 45, 35}`. -/
abbrev tmplF5 : BasicTemplate :=
  { r := 3, h := 6
    adj := fun u v =>
      inDiamond 0 u.val v.val ||
      isPair 0 4 u.val v.val || isPair 4 5 u.val v.val || isPair 3 5 u.val v.val }

/-- `F_6` (`r = 3, h = 9`): `D_0 + D_4 + {04, 38, 78}`. -/
abbrev tmplF6 : BasicTemplate :=
  { r := 3, h := 9
    adj := fun u v =>
      inDiamond 0 u.val v.val || inDiamond 4 u.val v.val ||
      isPair 0 4 u.val v.val || isPair 3 8 u.val v.val || isPair 7 8 u.val v.val }

/-- `F_7` (`r = 3, h = 12`): `D_0 + D_4 + D_8 + {04, 38, (7,11)}`. -/
abbrev tmplF7 : BasicTemplate :=
  { r := 3, h := 12
    adj := fun u v =>
      inDiamond 0 u.val v.val || inDiamond 4 u.val v.val || inDiamond 8 u.val v.val ||
      isPair 0 4 u.val v.val || isPair 3 8 u.val v.val || isPair 7 11 u.val v.val }

/-- `F_8` (`r = 3, h = 9`): `B + {68, 78}`. -/
abbrev tmplF8 : BasicTemplate :=
  { r := 3, h := 9
    adj := fun u v =>
      inCliqueRange 0 3 u.val v.val || inCliqueRange 3 3 u.val v.val ||
      isPair 0 3 u.val v.val || isPair 1 6 u.val v.val || isPair 4 6 u.val v.val ||
      isPair 2 7 u.val v.val || isPair 5 7 u.val v.val ||
      isPair 6 8 u.val v.val || isPair 7 8 u.val v.val }

/-- `F_9` (`r = 3, h = 12`): `B + D_8 + {68, (7,11)}`. -/
abbrev tmplF9 : BasicTemplate :=
  { r := 3, h := 12
    adj := fun u v =>
      inCliqueRange 0 3 u.val v.val || inCliqueRange 3 3 u.val v.val || inDiamond 8 u.val v.val ||
      isPair 0 3 u.val v.val || isPair 1 6 u.val v.val || isPair 4 6 u.val v.val ||
      isPair 2 7 u.val v.val || isPair 5 7 u.val v.val ||
      isPair 6 8 u.val v.val || isPair 7 11 u.val v.val }

/-- `F_{10}` (`r = 3, h = 12`): `T + Z + P`. -/
abbrev tmplF10 : BasicTemplate :=
  { r := 3, h := 12
    adj := fun u v =>
      inCliqueRange 0 3 u.val v.val || inCliqueRange 3 3 u.val v.val ||
      isPair 6 7 u.val v.val || isPair 7 8 u.val v.val || isPair 8 9 u.val v.val ||
      isPair 9 10 u.val v.val || isPair 10 11 u.val v.val || isPair 11 6 u.val v.val ||
      isPair 0 6 u.val v.val || isPair 3 7 u.val v.val || isPair 1 8 u.val v.val ||
      isPair 4 9 u.val v.val || isPair 2 10 u.val v.val || isPair 5 11 u.val v.val }

/-- List of nonclique basic templates for palette `r` in Table 3 order. -/
def templatesFor (r : ℕ) : List BasicTemplate :=
  match r with
  | 5 => [tmplF1]
  | 4 => [tmplF2, tmplF3, tmplF4]
  | 3 => [tmplF5, tmplF6, tmplF7, tmplF8, tmplF9, tmplF10]
  | _ => []

/-- `H ⊆ V` induces an isomorphic copy of template `T` in `G`. -/
def IsInducedCopy (G : SimpleGraph (Fin N)) (T : BasicTemplate) (H : Finset (Fin N)) : Prop :=
  ∃ f : Fin T.h → Fin N,
    Function.Injective f ∧
    (Finset.univ.image f = H) ∧
    ∀ i j : Fin T.h, G.Adj (f i) (f j) ↔ T.adj i j = true

/-- `H` is an `r`-basic induced subgraph of `G`: either `K_r` or an induced copy of one of
`templatesFor r`. -/
def IsBasicPart (G : SimpleGraph (Fin N)) (r : ℕ) (H : Finset (Fin N)) : Prop :=
  (H.card = r ∧ IsCliqueIn G H) ∨ ∃ T ∈ templatesFor r, IsInducedCopy G T H

/-- `G[V]` has an `r`-basic decomposition: a partition of `V` into pairwise disjoint `r`-basic parts. -/
def HasBasicDecomp (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (r : ℕ) : Prop :=
  ∃ ps : List (Finset (Fin N)),
    ps.Pairwise Disjoint ∧
    ps.foldr (· ∪ ·) ∅ = V ∧
    ∀ P ∈ ps, IsBasicPart G r P

/-- Subset rigidity predicate: `G[V]` admits a proper `r`-coloring and every proper `r`-coloring
on `V` is equal. -/
def IsRigidOn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (r : ℕ) : Prop :=
  (∃ c : Fin N → Fin r, IsProperOn G V r c) ∧
    ∀ c : Fin N → Fin r, IsProperOn G V r c → IsEqualOn G V r c

lemma isRigidOn_univ_iff (G : SimpleGraph (Fin N)) (r : ℕ) :
    IsRigidOn G Finset.univ r ↔ IsRigid G r := by
  constructor
  · rintro ⟨⟨c0, hc0⟩, hall⟩
    have hprop0 : IsProperColoring G r c0 := (isProperOn_univ_iff G r c0).mp hc0
    have heq0 : IsEqualColoring G r c0 := (isEqualOn_univ_iff G r c0).mp (hall c0 hc0)
    have hr_dvd : r ∣ Fintype.card (Fin N) := by
      by_cases hr0 : r = 0
      · subst hr0
        have hN0 : Fintype.card (Fin N) = 0 := by
          by_contra hpos
          have hposN : 0 < N := by simpa using Nat.pos_of_ne_zero hpos
          exact Fin.elim0 (c0 ⟨0, hposN⟩)
        rw [hN0]
      · have h0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
        refine ⟨(colorClass c0 h0).card, ?_⟩
        have hsum : Fintype.card (Fin N) = ∑ i : Fin r, (colorClass c0 i).card := by
          rw [← Finset.card_univ]
          have hpart : (Finset.univ : Finset (Fin N)) = Finset.univ.biUnion (fun i : Fin r => colorClass c0 i) := by
            ext v; simp [colorClass]
          rw [hpart, Finset.card_biUnion]
          intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]; intro v hvi hvj
          exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
        rw [hsum, Finset.sum_congr rfl (fun i _ => heq0.2 i h0), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ⟨hr_dvd, ⟨c0, hprop0⟩, fun c hc => (isEqualOn_univ_iff G r c).mp (hall c ((isProperOn_univ_iff G r c).mpr hc))⟩
  · rintro ⟨_, ⟨c0, hc0⟩, hall⟩
    exact ⟨⟨c0, (isProperOn_univ_iff G r c0).mpr hc0⟩,
      fun c hc => (isEqualOn_univ_iff G r c).mpr (hall c ((isProperOn_univ_iff G r c).mp hc))⟩

/-! ### 2. Independence Number & Rigidity of All Basic Graphs (`HasBasicDecomp → IsRigidOn`) -/

/-- Template degree of vertex `i` inside `T`. -/
def BasicTemplate.deg (T : BasicTemplate) (i : Fin T.h) : ℕ :=
  (Finset.univ.filter (fun j : Fin T.h => T.adj i j = true)).card

/-- Template vertex `i` has `T.r - 1 ≤ T.deg i ≤ T.r` and `T.adj` is symmetric/loopless. -/
def BasicTemplate.WellFormed (T : BasicTemplate) : Prop :=
  3 ≤ T.r ∧ 1 ≤ T.h ∧ T.h % T.r = 0 ∧
  (∀ i : Fin T.h, T.adj i i = false) ∧
  (∀ i j : Fin T.h, T.adj i j = T.adj j i) ∧
  (∀ i : Fin T.h, T.r - 1 ≤ T.deg i ∧ T.deg i ≤ T.r)

lemma tmplF1_wf : tmplF1.WellFormed := by unfold BasicTemplate.WellFormed BasicTemplate.deg; decide
lemma tmplF2_wf : tmplF2.WellFormed := by unfold BasicTemplate.WellFormed BasicTemplate.deg; decide
lemma tmplF3_wf : tmplF3.WellFormed := by unfold BasicTemplate.WellFormed BasicTemplate.deg; decide
lemma tmplF4_wf : tmplF4.WellFormed := by unfold BasicTemplate.WellFormed BasicTemplate.deg; decide
lemma tmplF5_wf : tmplF5.WellFormed := by unfold BasicTemplate.WellFormed BasicTemplate.deg; decide
lemma tmplF6_wf : tmplF6.WellFormed := by unfold BasicTemplate.WellFormed BasicTemplate.deg; decide
lemma tmplF7_wf : tmplF7.WellFormed := by unfold BasicTemplate.WellFormed BasicTemplate.deg; decide
lemma tmplF8_wf : tmplF8.WellFormed := by unfold BasicTemplate.WellFormed BasicTemplate.deg; decide
lemma tmplF9_wf : tmplF9.WellFormed := by unfold BasicTemplate.WellFormed BasicTemplate.deg; decide
lemma tmplF10_wf : tmplF10.WellFormed := by unfold BasicTemplate.WellFormed BasicTemplate.deg; decide

lemma templatesFor_wf {r : ℕ} {T : BasicTemplate} (hT : T ∈ templatesFor r) :
    T.r = r ∧ T.WellFormed := by
  unfold templatesFor at hT
  split at hT
  · simp only [List.mem_singleton] at hT; subst hT; exact ⟨rfl, tmplF1_wf⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl
    · exact ⟨rfl, tmplF2_wf⟩
    · exact ⟨rfl, tmplF3_wf⟩
    · exact ⟨rfl, tmplF4_wf⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, tmplF5_wf⟩
    · exact ⟨rfl, tmplF6_wf⟩
    · exact ⟨rfl, tmplF7_wf⟩
    · exact ⟨rfl, tmplF8_wf⟩
    · exact ⟨rfl, tmplF9_wf⟩
    · exact ⟨rfl, tmplF10_wf⟩
  · simp at hT

/-- Independent set cardinality bound `α(T) ≤ T.h / T.r` for each template `F_1..F_{10}`! -/
def BasicTemplate.AlphaBound (T : BasicTemplate) : Prop :=
  ∀ S : Finset (Fin T.h), (∀ i ∈ S, ∀ j ∈ S, T.adj i j = false) → S.card ≤ T.h / T.r

-- Helper: in a subset `S ⊆ Fin h` avoiding `T.adj`, a clique `C` meets `S` in at most 1 vertex,
-- and a diamond `{a, b, c, d}` (missing `a d`) meets `S` in `≤ 2` vertices, with `= 2` forcing `{a, d} ⊆ S`!
lemma indep_inter_clique_le1 {h : ℕ} {adj : Fin h → Fin h → Bool} {S C : Finset (Fin h)}
    (hS : ∀ i ∈ S, ∀ j ∈ S, adj i j = false)
    (hC : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → adj i j = true) :
    (S ∩ C).card ≤ 1 := by
  by_contra hgt
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ C).card)
  have h1 := hS i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1
  have h2 := hC i (Finset.mem_inter.mp hi).2 j (Finset.mem_inter.mp hj).2 hij
  rw [h1] at h2; simp at h2

lemma indep_inter_diamond_le2 {h : ℕ} {adj : Fin h → Fin h → Bool} {S D : Finset (Fin h)} {a d : Fin h}
    (hS : ∀ i ∈ S, ∀ j ∈ S, adj i j = false)
    (haD : a ∈ D) (hdD : d ∈ D) (had : a ≠ d)
    (hD : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ¬ ((i = a ∧ j = d) ∨ (i = d ∧ j = a)) → adj i j = true) :
    (S ∩ D).card ≤ 2 ∧ ((S ∩ D).card = 2 → a ∈ S ∧ d ∈ S) := by
  have hsub : S ∩ D ⊆ {a, d} ∨ (S ∩ D).card ≤ 1 := by
    by_cases hgt : 1 < (S ∩ D).card
    · left
      intro x hx
      obtain ⟨y, hy, hxy⟩ : ∃ y ∈ S ∩ D, y ≠ x := by
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
        by_cases hxu : x = u
        · exact ⟨v, hv, fun h => huv (hxu.symm.trans h.symm)⟩
        · exact ⟨u, hu, Ne.symm hxu⟩
      have hnot := hS x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
      have hpair : (x = a ∧ y = d) ∨ (x = d ∧ y = a) := by
        by_contra hnp
        have := hD x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hxy.symm hnp
        rw [hnot] at this; simp at this
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · right; omega
  rcases hsub with hs | hle1
  · have hle2 : (S ∩ D).card ≤ 2 := le_trans (Finset.card_le_card hs) (by rw [Finset.card_pair had])
    refine ⟨hle2, fun heq2 => ?_⟩
    have hEq : S ∩ D = {a, d} := Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_pair had, heq2])
    exact ⟨(Finset.mem_inter.mp (hEq.symm ▸ Finset.mem_insert_self a {d})).1,
           (Finset.mem_inter.mp (hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).1⟩
  · exact ⟨by omega, fun h => by omega⟩

lemma tmplF1_alpha : tmplF1.AlphaBound := by
  change ∀ S : Finset (Fin 10), (∀ i ∈ S, ∀ j ∈ S, tmplF1.adj i j = false) → S.card ≤ 2
  intro S hS
  by_contra hgt
  have h3 : 3 ≤ S.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hpos : 0 < ((S.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  have hc1 := Finset.mem_erase.mp hc
  have hc2 := Finset.mem_erase.mp hc1.2
  have hcb : c ≠ b := hc1.1
  have hca : c ≠ a := hc2.1
  have hcS : c ∈ S := hc2.2
  have h1 := hS a ha b hb; have h2 := hS a ha c hcS; have h3' := hS b hb c hcS
  revert h1 h2 h3' hab hca hcb; clear hS ha hb hc hc1 hc2 hcS hgt h3 hpos
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma tmplF2_alpha : tmplF2.AlphaBound := by
  change ∀ S : Finset (Fin 8), (∀ i ∈ S, ∀ j ∈ S, tmplF2.adj i j = false) → S.card ≤ 2
  intro S hS
  let D0 : Finset (Fin 8) := {0, 1, 2, 3}
  let D4 : Finset (Fin 8) := {4, 5, 6, 7}
  have h0 := indep_inter_diamond_le2 (h := 8) (adj := tmplF2.adj) (D := D0) (a := 0) (d := 3) hS (by decide) (by decide) (by decide) (by decide)
  have h4 := indep_inter_diamond_le2 (h := 8) (adj := tmplF2.adj) (D := D4) (a := 4) (d := 7) hS (by decide) (by decide) (by decide) (by decide)
  have hcov : S = (S ∩ D0) ∪ (S ∩ D4) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => by fin_cases x <;> simpa [D0, D4] using hx, fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
  have hle : S.card ≤ (S ∩ D0).card + (S ∩ D4).card := by (conv_lhs => rw [hcov]); exact Finset.card_union_le _ _
  have hkill0 : (S ∩ D0).card = 2 → (S ∩ D4).card = 0 := by
    intro heq
    obtain ⟨h0S, h3S⟩ := h0.2 heq
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; have ⟨hxS, hxD4⟩ := Finset.mem_inter.mp hx
    have ha := hS 0 h0S x hxS; have hb := hS 3 h3S x hxS
    fin_cases x <;> simp [D4, inDiamond, inCliqueRange, isPair] at hxD4 ha hb
  have hkill4 : (S ∩ D4).card = 2 → (S ∩ D0).card = 0 := by
    intro heq
    obtain ⟨h4S, h7S⟩ := h4.2 heq
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; have ⟨hxS, hxD0⟩ := Finset.mem_inter.mp hx
    have ha := hS 4 h4S x hxS; have hb := hS 7 h7S x hxS
    fin_cases x <;> simp [D0, inDiamond, inCliqueRange, isPair] at hxD0 ha hb
  by_cases c0 : (S ∩ D0).card = 2
  · have := hkill0 c0; omega
  · by_cases c4 : (S ∩ D4).card = 2
    · have := hkill4 c4; omega
    · omega

lemma tmplF3_alpha : tmplF3.AlphaBound := by
  change ∀ S : Finset (Fin 8), (∀ i ∈ S, ∀ j ∈ S, tmplF3.adj i j = false) → S.card ≤ 2
  intro S hS
  let C0 : Finset (Fin 8) := {0, 1, 2, 3}
  let D4 : Finset (Fin 8) := {4, 5, 6, 7}
  have h0 := indep_inter_clique_le1 (h := 8) (adj := tmplF3.adj) (C := C0) hS (by decide)
  have h4 := indep_inter_diamond_le2 (h := 8) (adj := tmplF3.adj) (D := D4) (a := 4) (d := 5) hS (by decide) (by decide) (by decide) (by decide)
  have hcov : S = (S ∩ C0) ∪ (S ∩ D4) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => by fin_cases x <;> simpa [C0, D4] using hx, fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
  have hle : S.card ≤ (S ∩ C0).card + (S ∩ D4).card := by (conv_lhs => rw [hcov]); exact Finset.card_union_le _ _
  have hkill4 : (S ∩ D4).card = 2 → (S ∩ C0).card = 0 := by
    intro heq; obtain ⟨h4S, h5S⟩ := h4.2 heq
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; have ⟨hxS, hxC0⟩ := Finset.mem_inter.mp hx
    have ha := hS 4 h4S x hxS; have hb := hS 5 h5S x hxS
    fin_cases x <;> simp [C0, inCliqueRange, isPair] at hxC0 ha hb
  by_cases c4 : (S ∩ D4).card = 2
  · have := hkill4 c4; omega
  · omega

lemma tmplF4_alpha : tmplF4.AlphaBound := by
  change ∀ S : Finset (Fin 12), (∀ i ∈ S, ∀ j ∈ S, tmplF4.adj i j = false) → S.card ≤ 3
  intro S hS
  let C0 : Finset (Fin 12) := {0, 1, 2, 3}
  let M45 : Finset (Fin 12) := {4, 5}
  let M67 : Finset (Fin 12) := {6, 7}
  let C8 : Finset (Fin 12) := {8, 9, 10, 11}
  have h0 := indep_inter_clique_le1 (h := 12) (adj := tmplF4.adj) (C := C0) hS (by decide)
  have h8 := indep_inter_clique_le1 (h := 12) (adj := tmplF4.adj) (C := C8) hS (by decide)
  have hcov : S = ((S ∩ C0) ∪ (S ∩ M45)) ∪ ((S ∩ M67) ∪ (S ∩ C8)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => by fin_cases x <;> simpa [C0, M45, M67, C8] using hx,
           fun h => by rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx⟩
  have hle : S.card ≤ (S ∩ C0).card + (S ∩ M45).card + (S ∩ M67).card + (S ∩ C8).card := by
    conv_lhs => rw [hcov]
    have h1 := Finset.card_union_le ((S ∩ C0) ∪ (S ∩ M45)) ((S ∩ M67) ∪ (S ∩ C8))
    have h2 := Finset.card_union_le (S ∩ C0) (S ∩ M45)
    have h3 := Finset.card_union_le (S ∩ M67) (S ∩ C8)
    omega
  have hmid_zero : (S ∩ M45).card = 0 ∨ (S ∩ M67).card = 0 := by
    by_contra hboth; push Not at hboth
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ M45).card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ M67).card)
    have h1 := hS u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
    have huM := (Finset.mem_inter.mp hu).2; have hvM := (Finset.mem_inter.mp hv).2
    fin_cases u <;> fin_cases v <;> simp [M45, M67, inCliqueRange, isPair] at huM hvM h1
  have h45_le : (S ∩ M45).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
  have h67_le : (S ∩ M67).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
  have hkill0 : (S ∩ M45).card = 2 → (S ∩ C0).card = 0 := by
    intro heq
    have hEq : S ∩ M45 = M45 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq]; decide)
    have h4S : (4 : Fin 12) ∈ S := (Finset.mem_inter.mp (hEq.symm ▸ (by decide : (4 : Fin 12) ∈ M45))).1
    have h5S : (5 : Fin 12) ∈ S := (Finset.mem_inter.mp (hEq.symm ▸ (by decide : (5 : Fin 12) ∈ M45))).1
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; have ⟨hxS, hxC0⟩ := Finset.mem_inter.mp hx
    have ha := hS 4 h4S x hxS; have hb := hS 5 h5S x hxS
    fin_cases x <;> simp [C0, inCliqueRange, isPair] at hxC0 ha hb
  have hkill8 : (S ∩ M67).card = 2 → (S ∩ C8).card = 0 := by
    intro heq
    have hEq : S ∩ M67 = M67 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq]; decide)
    have h6S : (6 : Fin 12) ∈ S := (Finset.mem_inter.mp (hEq.symm ▸ (by decide : (6 : Fin 12) ∈ M67))).1
    have h7S : (7 : Fin 12) ∈ S := (Finset.mem_inter.mp (hEq.symm ▸ (by decide : (7 : Fin 12) ∈ M67))).1
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; have ⟨hxS, hxC8⟩ := Finset.mem_inter.mp hx
    have ha := hS 6 h6S x hxS; have hb := hS 7 h7S x hxS
    fin_cases x <;> simp [C8, inCliqueRange, isPair] at hxC8 ha hb
  rcases hmid_zero with hm1 | hm2
  · by_cases c67 : (S ∩ M67).card = 2
    · have := hkill8 c67; omega
    · omega
  · by_cases c45 : (S ∩ M45).card = 2
    · have := hkill0 c45; omega
    · omega

lemma tmplF5_alpha : tmplF5.AlphaBound := by
  change ∀ S : Finset (Fin 6), (∀ i ∈ S, ∀ j ∈ S, tmplF5.adj i j = false) → S.card ≤ 2
  intro S hS
  let D0 : Finset (Fin 6) := {0, 1, 2, 3}
  let E45 : Finset (Fin 6) := {4, 5}
  have h0 := indep_inter_diamond_le2 (h := 6) (adj := tmplF5.adj) (D := D0) (a := 0) (d := 3) hS (by decide) (by decide) (by decide) (by decide)
  have h45 := indep_inter_clique_le1 (h := 6) (adj := tmplF5.adj) (C := E45) hS (by decide)
  have hcov : S = (S ∩ D0) ∪ (S ∩ E45) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => by fin_cases x <;> simpa [D0, E45] using hx, fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
  have hle : S.card ≤ (S ∩ D0).card + (S ∩ E45).card := by (conv_lhs => rw [hcov]); exact Finset.card_union_le _ _
  have hkill : (S ∩ D0).card = 2 → (S ∩ E45).card = 0 := by
    intro heq; obtain ⟨h0S, h3S⟩ := h0.2 heq
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; have ⟨hxS, hxE⟩ := Finset.mem_inter.mp hx
    have ha := hS 0 h0S x hxS; have hb := hS 3 h3S x hxS
    fin_cases x <;> simp [E45, inDiamond, inCliqueRange, isPair] at hxE ha hb
  by_cases c0 : (S ∩ D0).card = 2
  · have := hkill c0; omega
  · omega

lemma tmplF6_alpha : tmplF6.AlphaBound := by
  change ∀ S : Finset (Fin 9), (∀ i ∈ S, ∀ j ∈ S, tmplF6.adj i j = false) → S.card ≤ 3
  intro S hS
  let D0 : Finset (Fin 9) := {0, 1, 2, 3}
  let D4 : Finset (Fin 9) := {4, 5, 6, 7}
  let V8 : Finset (Fin 9) := {8}
  have h0 := indep_inter_diamond_le2 (h := 9) (adj := tmplF6.adj) (D := D0) (a := 0) (d := 3) hS (by decide) (by decide) (by decide) (by decide)
  have h4 := indep_inter_diamond_le2 (h := 9) (adj := tmplF6.adj) (D := D4) (a := 4) (d := 7) hS (by decide) (by decide) (by decide) (by decide)
  have h8 : (S ∩ V8).card ≤ 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
  have hcov : S = (S ∩ D0) ∪ (S ∩ D4) ∪ (S ∩ V8) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => by fin_cases x <;> simpa [D0, D4, V8] using hx,
           fun h => by rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx⟩
  have hle : S.card ≤ (S ∩ D0).card + (S ∩ D4).card + (S ∩ V8).card := by
    conv_lhs => rw [hcov]
    have h1 := Finset.card_union_le ((S ∩ D0) ∪ (S ∩ D4)) (S ∩ V8)
    have h2 := Finset.card_union_le (S ∩ D0) (S ∩ D4); omega
  by_cases c0 : (S ∩ D0).card = 2
  · obtain ⟨h0S, h3S⟩ := h0.2 c0
    have h4ne : (S ∩ D4).card ≠ 2 := fun c4 => by
      obtain ⟨h4S, _⟩ := h4.2 c4
      have := hS 0 h0S 4 h4S; simp [inDiamond, inCliqueRange, isPair] at this
    have h8z : (S ∩ V8).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; have ⟨hxS, hx8⟩ := Finset.mem_inter.mp hx
      have hxe : x = 8 := Finset.mem_singleton.mp hx8
      subst hxe; have := hS 3 h3S 8 hxS; simp [inDiamond, inCliqueRange, isPair] at this
    omega
  · by_cases c4 : (S ∩ D4).card = 2
    · obtain ⟨_, h7S⟩ := h4.2 c4
      have h8z : (S ∩ V8).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; have ⟨hxS, hx8⟩ := Finset.mem_inter.mp hx
        have hxe : x = 8 := Finset.mem_singleton.mp hx8
        subst hxe; have := hS 7 h7S 8 hxS; simp [inDiamond, inCliqueRange, isPair] at this
      omega
    · omega

lemma tmplF7_alpha : tmplF7.AlphaBound := by
  change ∀ S : Finset (Fin 12), (∀ i ∈ S, ∀ j ∈ S, tmplF7.adj i j = false) → S.card ≤ 4
  intro S hS
  let D0 : Finset (Fin 12) := {0, 1, 2, 3}
  let D4 : Finset (Fin 12) := {4, 5, 6, 7}
  let D8 : Finset (Fin 12) := {8, 9, 10, 11}
  have h0 := indep_inter_diamond_le2 (h := 12) (adj := tmplF7.adj) (D := D0) (a := 0) (d := 3) hS (by decide) (by decide) (by decide) (by decide)
  have h4 := indep_inter_diamond_le2 (h := 12) (adj := tmplF7.adj) (D := D4) (a := 4) (d := 7) hS (by decide) (by decide) (by decide) (by decide)
  have h8 := indep_inter_diamond_le2 (h := 12) (adj := tmplF7.adj) (D := D8) (a := 8) (d := 11) hS (by decide) (by decide) (by decide) (by decide)
  have hcov : S = (S ∩ D0) ∪ (S ∩ D4) ∪ (S ∩ D8) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => by fin_cases x <;> simpa [D0, D4, D8] using hx,
           fun h => by rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx⟩
  have hle : S.card ≤ (S ∩ D0).card + (S ∩ D4).card + (S ∩ D8).card := by
    conv_lhs => rw [hcov]
    have h1 := Finset.card_union_le ((S ∩ D0) ∪ (S ∩ D4)) (S ∩ D8)
    have h2 := Finset.card_union_le (S ∩ D0) (S ∩ D4); omega
  have h04 : ¬ ((S ∩ D0).card = 2 ∧ (S ∩ D4).card = 2) := by
    rintro ⟨c0, c4⟩
    have := hS 0 (h0.2 c0).1 4 (h4.2 c4).1; simp [inDiamond, inCliqueRange, isPair] at this
  have h08 : ¬ ((S ∩ D0).card = 2 ∧ (S ∩ D8).card = 2) := by
    rintro ⟨c0, c8⟩
    have := hS 3 (h0.2 c0).2 8 (h8.2 c8).1; simp [inDiamond, inCliqueRange, isPair] at this
  have h48 : ¬ ((S ∩ D4).card = 2 ∧ (S ∩ D8).card = 2) := by
    rintro ⟨c4, c8⟩
    have := hS 7 (h4.2 c4).2 11 (h8.2 c8).2; simp [inDiamond, inCliqueRange, isPair] at this
  omega

lemma tmplF8_alpha : tmplF8.AlphaBound := by
  change ∀ S : Finset (Fin 9), (∀ i ∈ S, ∀ j ∈ S, tmplF8.adj i j = false) → S.card ≤ 3
  intro S hS
  let T0 : Finset (Fin 9) := {0, 1, 2}
  let T3 : Finset (Fin 9) := {3, 4, 5}
  let W6 : Finset (Fin 9) := {6, 7, 8}
  have h0 := indep_inter_clique_le1 (h := 9) (adj := tmplF8.adj) (C := T0) hS (by decide)
  have h3 := indep_inter_clique_le1 (h := 9) (adj := tmplF8.adj) (C := T3) hS (by decide)
  have h6 := indep_inter_diamond_le2 (h := 9) (adj := tmplF8.adj) (D := W6) (a := 6) (d := 7) hS (by decide) (by decide) (by decide) (by decide)
  have hcov : S = (S ∩ T0) ∪ (S ∩ T3) ∪ (S ∩ W6) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => by fin_cases x <;> simpa [T0, T3, W6] using hx,
           fun h => by rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx⟩
  have hle : S.card ≤ (S ∩ T0).card + (S ∩ T3).card + (S ∩ W6).card := by
    conv_lhs => rw [hcov]
    have h1 := Finset.card_union_le ((S ∩ T0) ∪ (S ∩ T3)) (S ∩ W6)
    have h2 := Finset.card_union_le (S ∩ T0) (S ∩ T3); omega
  by_cases c6 : (S ∩ W6).card = 2
  · obtain ⟨h6S, h7S⟩ := h6.2 c6
    have h03 : (S ∩ T0).card + (S ∩ T3).card ≤ 1 := by
      by_contra hgt
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ T0).card)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ T3).card)
      have ⟨huS, huT⟩ := Finset.mem_inter.mp hu; have ⟨hvS, hvT⟩ := Finset.mem_inter.mp hv
      have hu6 := hS 6 h6S u huS; have hu7 := hS 7 h7S u huS
      have hv6 := hS 6 h6S v hvS; have hv7 := hS 7 h7S v hvS
      have huv := hS u huS v hvS
      fin_cases u <;> fin_cases v <;> simp [T0, T3, inCliqueRange, isPair] at huT hvT hu6 hu7 hv6 hv7 huv
    omega
  · omega

lemma tmplF9_alpha : tmplF9.AlphaBound := by
  change ∀ S : Finset (Fin 12), (∀ i ∈ S, ∀ j ∈ S, tmplF9.adj i j = false) → S.card ≤ 4
  intro S hS
  let T0 : Finset (Fin 12) := {0, 1, 2}
  let T3 : Finset (Fin 12) := {3, 4, 5}
  let M67 : Finset (Fin 12) := {6, 7}
  let D8 : Finset (Fin 12) := {8, 9, 10, 11}
  have h0 := indep_inter_clique_le1 (h := 12) (adj := tmplF9.adj) (C := T0) hS (by decide)
  have h3 := indep_inter_clique_le1 (h := 12) (adj := tmplF9.adj) (C := T3) hS (by decide)
  have h67 : (S ∩ M67).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
  have h8 := indep_inter_diamond_le2 (h := 12) (adj := tmplF9.adj) (D := D8) (a := 8) (d := 11) hS (by decide) (by decide) (by decide) (by decide)
  have hcov : S = ((S ∩ T0) ∪ (S ∩ T3)) ∪ ((S ∩ M67) ∪ (S ∩ D8)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => by fin_cases x <;> simpa [T0, T3, M67, D8] using hx,
           fun h => by rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx⟩
  have hle : S.card ≤ (S ∩ T0).card + (S ∩ T3).card + (S ∩ M67).card + (S ∩ D8).card := by
    conv_lhs => rw [hcov]
    have h1 := Finset.card_union_le ((S ∩ T0) ∪ (S ∩ T3)) ((S ∩ M67) ∪ (S ∩ D8))
    have h2 := Finset.card_union_le (S ∩ T0) (S ∩ T3)
    have h3' := Finset.card_union_le (S ∩ M67) (S ∩ D8); omega
  by_cases c67 : (S ∩ M67).card = 2
  · have hEq : S ∩ M67 = M67 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [c67]; decide)
    have h6S : (6 : Fin 12) ∈ S := (Finset.mem_inter.mp (hEq.symm ▸ (by decide : (6 : Fin 12) ∈ M67))).1
    have h7S : (7 : Fin 12) ∈ S := (Finset.mem_inter.mp (hEq.symm ▸ (by decide : (7 : Fin 12) ∈ M67))).1
    have h8ne : (S ∩ D8).card ≠ 2 := fun c8 => by
      have := hS 6 h6S 8 (h8.2 c8).1; simp [inDiamond, inCliqueRange, isPair] at this
    have h03 : (S ∩ T0).card + (S ∩ T3).card ≤ 1 := by
      by_contra hgt
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ T0).card)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ T3).card)
      have ⟨huS, huT⟩ := Finset.mem_inter.mp hu; have ⟨hvS, hvT⟩ := Finset.mem_inter.mp hv
      have hu6 := hS 6 h6S u huS; have hu7 := hS 7 h7S u huS
      have hv6 := hS 6 h6S v hvS; have hv7 := hS 7 h7S v hvS; have huv := hS u huS v hvS
      fin_cases u <;> fin_cases v <;> simp [T0, T3, inDiamond, inCliqueRange, isPair] at huT hvT hu6 hu7 hv6 hv7 huv
    omega
  · by_cases c8 : (S ∩ D8).card = 2
    · obtain ⟨h8S, h11S⟩ := h8.2 c8
      have h67z : (S ∩ M67).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; have ⟨hxS, hxM⟩ := Finset.mem_inter.mp hx
        have ha := hS 8 h8S x hxS; have hb := hS 11 h11S x hxS
        fin_cases x <;> simp [M67, inDiamond, inCliqueRange, isPair] at hxM ha hb
      omega
    · omega

lemma tmplF10_alpha : tmplF10.AlphaBound := by
  change ∀ S : Finset (Fin 12), (∀ i ∈ S, ∀ j ∈ S, tmplF10.adj i j = false) → S.card ≤ 4
  intro S hS
  let T0 : Finset (Fin 12) := {0, 1, 2}
  let T3 : Finset (Fin 12) := {3, 4, 5}
  let Z6 : Finset (Fin 12) := {6, 7, 8, 9, 10, 11}
  have h0 := indep_inter_clique_le1 (h := 12) (adj := tmplF10.adj) (C := T0) hS (by decide)
  have h3 := indep_inter_clique_le1 (h := 12) (adj := tmplF10.adj) (C := T3) hS (by decide)
  have hZ6_le3 : (S ∩ Z6).card ≤ 3 := by
    have hsplit : Z6 = ({6, 7} : Finset (Fin 12)) ∪ ({8, 9} : Finset (Fin 12)) ∪ ({10, 11} : Finset (Fin 12)) := by decide
    have h1 := indep_inter_clique_le1 (h := 12) (adj := tmplF10.adj) (C := ({6, 7} : Finset (Fin 12))) hS (by decide)
    have h2 := indep_inter_clique_le1 (h := 12) (adj := tmplF10.adj) (C := ({8, 9} : Finset (Fin 12))) hS (by decide)
    have h3' := indep_inter_clique_le1 (h := 12) (adj := tmplF10.adj) (C := ({10, 11} : Finset (Fin 12))) hS (by decide)
    rw [hsplit, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
    have ha := Finset.card_union_le ((S ∩ {6, 7}) ∪ (S ∩ {8, 9})) (S ∩ {10, 11})
    have hb := Finset.card_union_le (S ∩ {6, 7}) (S ∩ {8, 9}); omega
  have hcov : S = (S ∩ T0) ∪ (S ∩ T3) ∪ (S ∩ Z6) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx => by fin_cases x <;> simpa [T0, T3, Z6] using hx,
           fun h => by rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx⟩
  have hle : S.card ≤ (S ∩ T0).card + (S ∩ T3).card + (S ∩ Z6).card := by
    conv_lhs => rw [hcov]
    have h1 := Finset.card_union_le ((S ∩ T0) ∪ (S ∩ T3)) (S ∩ Z6)
    have h2 := Finset.card_union_le (S ∩ T0) (S ∩ T3); omega
  by_cases cZ : (S ∩ Z6).card = 3
  · have h67 : (6 : Fin 12) ∈ S ∨ (7 : Fin 12) ∈ S := by
      by_contra hneither; push Not at hneither
      have hsub : S ∩ Z6 ⊆ ({8, 9} : Finset (Fin 12)) ∪ ({10, 11} : Finset (Fin 12)) := by
        intro x hx; have ⟨hxS, hxZ⟩ := Finset.mem_inter.mp hx
        fin_cases x <;> simp [Z6] at hxZ ⊢
        · exact absurd hxS hneither.1
        · exact absurd hxS hneither.2
      have h2 := indep_inter_clique_le1 (h := 12) (adj := tmplF10.adj) (C := ({8, 9} : Finset (Fin 12))) hS (by decide)
      have h3' := indep_inter_clique_le1 (h := 12) (adj := tmplF10.adj) (C := ({10, 11} : Finset (Fin 12))) hS (by decide)
      have hle2 : (S ∩ Z6).card ≤ (S ∩ {8, 9}).card + (S ∩ {10, 11}).card := by
        have hsub' : S ∩ Z6 ⊆ (S ∩ {8, 9}) ∪ (S ∩ {10, 11}) := by
          intro x hx
          rcases Finset.mem_union.mp (hsub hx) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, h⟩)
        exact le_trans (Finset.card_le_card hsub') (Finset.card_union_le _ _)
      omega
    rcases h67 with h6S | h7S
    · have h7n : (7 : Fin 12) ∉ S := fun h => by have := hS 6 h6S 7 h; simp [inCliqueRange, isPair] at this
      have h11n : (11 : Fin 12) ∉ S := fun h => by have := hS 6 h6S 11 h; simp [inCliqueRange, isPair] at this
      have h10S : (10 : Fin 12) ∈ S := by
        by_contra h10n
        have hsub' : S ∩ Z6 ⊆ (S ∩ {6}) ∪ (S ∩ {8, 9}) := by
          intro x hx; have hxS := (Finset.mem_inter.mp hx).1
          have hxZ := (Finset.mem_inter.mp hx).2
          fin_cases x <;> simp [Z6] at hxZ ⊢
          · simpa using hxS
          · exact absurd hxS h7n
          · simpa using hxS
          · simpa using hxS
          · exact absurd hxS h10n
          · exact absurd hxS h11n
        have h1 : (S ∩ ({6} : Finset (Fin 12))).card ≤ 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
        have h2 := indep_inter_clique_le1 (h := 12) (adj := tmplF10.adj) (C := ({8, 9} : Finset (Fin 12))) hS (by decide)
        have := le_trans (Finset.card_le_card hsub') (Finset.card_union_le _ _); omega
      have h9n : (9 : Fin 12) ∉ S := fun h => by have := hS 10 h10S 9 h; simp [inCliqueRange, isPair] at this
      have h8S : (8 : Fin 12) ∈ S := by
        by_contra h8n
        have hsub' : S ∩ Z6 ⊆ ({6, 10} : Finset (Fin 12)) := by
          intro x hx; have ⟨hxS, hxZ⟩ := Finset.mem_inter.mp hx
          fin_cases x <;> simp [Z6] at hxZ ⊢
          · exact absurd hxS h7n
          · exact absurd hxS h8n
          · exact absurd hxS h9n
          · exact absurd hxS h11n
        have := le_trans (Finset.card_le_card hsub') (by decide : ({6, 10} : Finset (Fin 12)).card ≤ 2); omega
      have h0z : (S ∩ T0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; have ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx
        have a6 := hS 6 h6S x hxS; have a8 := hS 8 h8S x hxS; have a10 := hS 10 h10S x hxS
        fin_cases x <;> simp [T0, inCliqueRange, isPair] at hxT a6 a8 a10
      omega
    · have h6n : (6 : Fin 12) ∉ S := fun h => by have := hS 7 h7S 6 h; simp [inCliqueRange, isPair] at this
      have h8n : (8 : Fin 12) ∉ S := fun h => by have := hS 7 h7S 8 h; simp [inCliqueRange, isPair] at this
      have h9S : (9 : Fin 12) ∈ S := by
        by_contra h9n
        have hsub' : S ∩ Z6 ⊆ (S ∩ {7}) ∪ (S ∩ {10, 11}) := by
          intro x hx; have ⟨hxS, hxZ⟩ := Finset.mem_inter.mp hx
          fin_cases x <;> simp [Z6] at hxZ ⊢
          · exact absurd hxS h6n
          · simpa using hxS
          · exact absurd hxS h8n
          · exact absurd hxS h9n
          · simpa using hxS
          · simpa using hxS
        have h1 : (S ∩ ({7} : Finset (Fin 12))).card ≤ 1 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
        have h2 := indep_inter_clique_le1 (h := 12) (adj := tmplF10.adj) (C := ({10, 11} : Finset (Fin 12))) hS (by decide)
        have := le_trans (Finset.card_le_card hsub') (Finset.card_union_le _ _); omega
      have h10n : (10 : Fin 12) ∉ S := fun h => by have := hS 9 h9S 10 h; simp [inCliqueRange, isPair] at this
      have h11S : (11 : Fin 12) ∈ S := by
        by_contra h11n
        have hsub' : S ∩ Z6 ⊆ ({7, 9} : Finset (Fin 12)) := by
          intro x hx; have ⟨hxS, hxZ⟩ := Finset.mem_inter.mp hx
          fin_cases x <;> simp [Z6] at hxZ ⊢
          · exact absurd hxS h6n
          · exact absurd hxS h8n
          · exact absurd hxS h10n
          · exact absurd hxS h11n
        have := le_trans (Finset.card_le_card hsub') (by decide : ({7, 9} : Finset (Fin 12)).card ≤ 2); omega
      have h3z : (S ∩ T3).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; have ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx
        have a7 := hS 7 h7S x hxS; have a9 := hS 9 h9S x hxS; have a11 := hS 11 h11S x hxS
        fin_cases x <;> simp [T3, inCliqueRange, isPair] at hxT a7 a9 a11
      omega
  · omega

lemma templatesFor_alpha {r : ℕ} {T : BasicTemplate} (hT : T ∈ templatesFor r) :
    T.AlphaBound := by
  unfold templatesFor at hT
  split at hT
  · simp only [List.mem_singleton] at hT; subst hT; exact tmplF1_alpha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl
    · exact tmplF2_alpha
    · exact tmplF3_alpha
    · exact tmplF4_alpha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tmplF5_alpha
    · exact tmplF6_alpha
    · exact tmplF7_alpha
    · exact tmplF8_alpha
    · exact tmplF9_alpha
    · exact tmplF10_alpha
  · simp at hT

/-- Every basic part `P` satisfies `r ∣ P.card` and `∀ I ⊆ P, IsIndep G I → r * I.card ≤ P.card`! -/
lemma basicPart_alpha_and_div (G : SimpleGraph (Fin N)) {r : ℕ} (hr : 3 ≤ r)
    {P : Finset (Fin N)} (hP : IsBasicPart G r P) :
    P.card % r = 0 ∧ 1 ≤ P.card ∧
    ∀ I : Finset (Fin N), I ⊆ P → IsIndep G I → r * I.card ≤ P.card := by
  rcases hP with ⟨hPc, hcl⟩ | ⟨T, hTmem, f, hfinj, hfimg, hfadj⟩
  · refine ⟨by rw [hPc, Nat.mod_self], by omega, fun I hIP hIi => ?_⟩
    have hI1 : I.card ≤ 1 := by
      by_contra hgt
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
      exact hIi u hu v hv (hcl u (hIP hu) v (hIP hv) huv)
    rw [hPc]; calc r * I.card ≤ r * 1 := Nat.mul_le_mul_left r hI1
      _ = r := Nat.mul_one r
  · obtain ⟨hTr, hwf⟩ := templatesFor_wf hTmem
    have halpha := templatesFor_alpha hTmem
    have hPcard : P.card = T.h := by
      rw [← hfimg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    refine ⟨by rw [hPcard, ← hTr]; exact hwf.2.2.1, by rw [hPcard]; exact hwf.2.1, fun I hIP hIi => ?_⟩
    let S : Finset (Fin T.h) := Finset.univ.filter (fun i => f i ∈ I)
    have hSI_card : S.card = I.card := by
      have himg : S.image f = I := by
        ext x; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hiI, rfl⟩; exact hiI
        · intro hxI
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hIP hxI)
          exact ⟨i, hxI, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hfinj]
    have hSind : ∀ i ∈ S, ∀ j ∈ S, T.adj i j = false := by
      intro i hi j hj
      have hiI := (Finset.mem_filter.mp hi).2
      have hjI := (Finset.mem_filter.mp hj).2
      have hnot := hIi (f i) hiI (f j) hjI
      cases ha : T.adj i j with
      | false => rfl
      | true => exact absurd ((hfadj i j).mpr ha) hnot
    have hle := halpha S hSind
    rw [hSI_card, hTr] at hle
    have hdiv : r * (T.h / r) = T.h := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hTr ▸ hwf.2.2.1))
    rw [hPcard]
    calc r * I.card ≤ r * (T.h / r) := Nat.mul_le_mul_left r hle
      _ = T.h := hdiv

/-- **Direction `HasBasicDecomp → Every proper r-coloring is equal`** (and with Brooks' theorem,
`HasBasicDecomp → IsRigidOn`)! -/
theorem equal_of_hasBasicDecomp (G : SimpleGraph (Fin N)) {V : Finset (Fin N)} {r : ℕ}
    (hr : 3 ≤ r) (hbd : HasBasicDecomp G V r) :
    V.card % r = 0 ∧ ∀ c : Fin N → Fin r, IsProperOn G V r c → IsEqualOn G V r c := by
  obtain ⟨ps, hpw, hcov, hall⟩ := hbd
  -- Prove for any pairwise-disjoint list `ps` of basic parts that `r ∣ U.card` and every independent `I ⊆ U` has `r * I.card ≤ U.card`!
  have hind : ∀ (ls : List (Finset (Fin N))),
      ls.Pairwise Disjoint → (∀ P ∈ ls, IsBasicPart G r P) →
      let U := ls.foldr (· ∪ ·) ∅
      U.card % r = 0 ∧ ∀ I : Finset (Fin N), I ⊆ U → IsIndep G I → r * I.card ≤ U.card := by
    intro ls; induction ls with
    | nil =>
      intro _ _; refine ⟨by simp, fun I hI _ => by rw [Finset.subset_empty.mp hI]; simp⟩
    | cons P tl ih =>
      intro hpl hbl
      have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
      have hrec := ih hpt (fun Q hQ => hbl Q (List.mem_cons_of_mem P hQ))
      have hP := basicPart_alpha_and_div G hr (hbl P List.mem_cons_self)
      set U_tl := tl.foldr (· ∪ ·) ∅
      have hPdisj : Disjoint P U_tl := by
        clear hrec ih hbl hpt hpl
        induction tl with
        | nil => simp [U_tl]
        | cons Q tl' ihq =>
          exact Finset.disjoint_union_right.mpr
            ⟨hph Q List.mem_cons_self, ihq (fun R hR => hph R (List.mem_cons_of_mem Q hR))⟩
      have hcard_u : (P ∪ U_tl).card = P.card + U_tl.card := Finset.card_union_of_disjoint hPdisj
      have hmod_u : (P.card + U_tl.card) % r = 0 := by rw [Nat.add_mod, hP.1, hrec.1]; simp
      refine ⟨by simp only [List.foldr_cons]; rw [hcard_u]; exact hmod_u, fun I hI hIi => ?_⟩
      simp only [List.foldr_cons] at hI ⊢
      have hIsplit : I = (I ∩ P) ∪ (I ∩ U_tl) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hx => by rcases Finset.mem_union.mp (hI hx) with h | h
                            · exact Or.inl ⟨hx, h⟩
                            · exact Or.inr ⟨hx, h⟩,
               fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
      have hIdisj : Disjoint (I ∩ P) (I ∩ U_tl) := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hPdisj
      have hIcard : I.card = (I ∩ P).card + (I ∩ U_tl).card := by (conv_lhs => rw [hIsplit]); exact Finset.card_union_of_disjoint hIdisj
      have h1 := hP.2.2 (I ∩ P) Finset.inter_subset_right (fun x hx y hy => hIi x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1)
      have h2 := hrec.2 (I ∩ U_tl) Finset.inter_subset_right (fun x hx y hy => hIi x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1)
      rw [hIcard, hcard_u, Nat.mul_add]; omega
  obtain ⟨hdiv, halpha⟩ := hind ps hpw hall
  rw [hcov] at hdiv halpha
  refine ⟨hdiv, fun c hprop => ⟨hprop, ?_⟩⟩
  have hle : ∀ i : Fin r, r * (colorClassOn V c i).card ≤ V.card := fun i =>
    halpha (colorClassOn V c i) (Finset.filter_subset _ V)
      (fun u hu v hv huv => hprop u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
  have hsum := sum_colorClassOn_card V c
  have heq_all : ∀ i : Fin r, r * (colorClassOn V c i).card = V.card := by
    intro i
    by_contra hne
    have hlt : r * (colorClassOn V c i).card < V.card := by have := hle i; omega
    have hsum_lt : r * ∑ j : Fin r, (colorClassOn V c j).card < r * V.card := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, r * (colorClassOn V c j).card ≤ (r - 1) * V.card := by
        calc ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, r * (colorClassOn V c j).card
            ≤ ∑ _j ∈ (Finset.univ : Finset (Fin r)).erase i, V.card := Finset.sum_le_sum (fun j _ => hle j)
          _ = ((Finset.univ : Finset (Fin r)).erase i).card * V.card := by simp
          _ = (r - 1) * V.card := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hmul : V.card + (r - 1) * V.card = r * V.card := by
        have : 1 + (r - 1) = r := by omega
        calc V.card + (r - 1) * V.card = (1 + (r - 1)) * V.card := by rw [Nat.add_mul, Nat.one_mul]
          _ = r * V.card := by rw [this]
      omega
    rw [hsum] at hsum_lt; omega
  intro i j
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) ((heq_all i).trans (heq_all j).symm)

theorem isRigidOn_of_hasBasicDecomp (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r) (hOre : HasOreOn G V (2 * r))
    (hKfree : ∀ Q : Finset (Fin N), Q ⊆ V → Q.card = r + 1 → ¬ IsCliqueIn G Q)
    (hbd : HasBasicDecomp G V r) :
    IsRigidOn G V r :=
  ⟨⟨brooksColor G V r (by omega), brooksColor_spec G hr hOre hKfree⟩,
   (equal_of_hasBasicDecomp G hr hbd).2⟩

/-! ### 3. Self-Contained Proof of KK10 Lemma 8 (Uniqueness of Basic Parts) -/

/-- Minimum internal degree of any basic part `P` is at least `r - 1`. -/
lemma basicPart_min_deg (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {r : ℕ} {P : Finset (Fin N)} (hP : IsBasicPart G r P) :
    ∀ x ∈ P, r - 1 ≤ degIn G P x := by
  rcases hP with ⟨hPc, hcl⟩ | ⟨T, hTmem, f, hfinj, hfimg, hfadj⟩
  · intro x hx
    have hsub : P.erase x ⊆ nbrsIn G P x := fun y hy =>
      (mem_nbrsIn G).mpr ⟨Finset.mem_of_mem_erase hy, hcl x hx y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1.symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx, hPc] at hle; exact hle
  · obtain ⟨hTr, hwf⟩ := templatesFor_wf hTmem
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hx)
    have hbij : (Finset.univ.filter (fun j : Fin T.h => T.adj i j = true)).image f = nbrsIn G P (f i) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
      constructor
      · rintro ⟨j, hij, rfl⟩
        exact ⟨hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j), (hfadj i j).mpr hij⟩
      · rintro ⟨hyP, hadj⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hyP)
        exact ⟨j, (hfadj i j).mp hadj, rfl⟩
    unfold degIn
    rw [← hbij, Finset.card_image_of_injective _ hfinj]
    have := (hwf.2.2.2.2.2 i).1; unfold BasicTemplate.deg at this; omega

lemma pairwise_disjoint_of_ne {ps : List (Finset (Fin N))} (hpw : ps.Pairwise Disjoint)
    {P Q : Finset (Fin N)} (hP : P ∈ ps) (hQ : Q ∈ ps) (hne : P ≠ Q) : Disjoint P Q := by
  induction ps with
  | nil => simp at hP
  | cons A tl ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hP with rfl | hP' <;> rcases List.mem_cons.mp hQ with rfl | hQ'
    · exact absurd rfl hne
    · exact h1 Q hQ'
    · exact (h1 P hP').symm
    · exact ih h2 hP' hQ'

/-- Helper: every vertex `x ∈ V` lies in a unique part `P ∈ ps` of a basic decomposition. -/
lemma mem_decomp_exists_part {ps : List (Finset (Fin N))} {V : Finset (Fin N)}
    (hcov : ps.foldr (· ∪ ·) ∅ = V) {x : Fin N} (hx : x ∈ V) :
    ∃ P ∈ ps, x ∈ P := by
  rw [← hcov] at hx
  clear hcov
  induction ps with
  | nil => simp at hx
  | cons P tl ih =>
    simp only [List.foldr_cons, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ⟨P, List.mem_cons_self, h⟩
    · obtain ⟨Q, hQ, hxQ⟩ := ih h; exact ⟨Q, List.mem_cons_of_mem P hQ, hxQ⟩

lemma part_subset_of_cov {ps : List (Finset (Fin N))} {V : Finset (Fin N)}
    (hcov : ps.foldr (· ∪ ·) ∅ = V) {P : Finset (Fin N)} (hP : P ∈ ps) : P ⊆ V := by
  rw [← hcov]; clear hcov
  induction ps with
  | nil => simp at hP
  | cons Q tl ih =>
    rcases List.mem_cons.mp hP with rfl | hP'
    · exact Finset.subset_union_left
    · exact Subset.trans (ih hP') Finset.subset_union_right

/-- **KK10 Lemma 8 (Part 1 — Cliques)**: In a graph `G[V]` with `Δ ≤ r` (`r ≥ 3`) admitting a
basic decomposition `ps`, EVERY `r`-clique `Q ⊆ V` is contained in a single part `P ∈ ps`! -/
lemma clique_in_single_part (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hDeg : ∀ v ∈ V, degIn G V v ≤ r)
    {ps : List (Finset (Fin N))} (hpw : ps.Pairwise Disjoint)
    (hcov : ps.foldr (· ∪ ·) ∅ = V) (hall : ∀ P ∈ ps, IsBasicPart G r P)
    (hQV : Q ⊆ V) (hQc : Q.card = r) (hcl : IsCliqueIn G Q) :
    ∃ P ∈ ps, Q ⊆ P := by
  obtain ⟨u, huQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  obtain ⟨P, hPmem, huP⟩ := mem_decomp_exists_part hcov (hQV huQ)
  refine ⟨P, hPmem, ?_⟩
  by_contra hnot
  -- Show any `x ∈ Q` belonging to part `R ∈ ps` satisfies `(Q \ R).card ≤ 1`!
  have hdiff_le1 : ∀ x ∈ Q, ∀ R ∈ ps, x ∈ R → (Q \ R).card ≤ 1 := by
    intro x hxQ R hRmem hxR
    have hRV : R ⊆ V := part_subset_of_cov hcov hRmem
    have hdegR : r - 1 ≤ degIn G R x := basicPart_min_deg G (hall R hRmem) x hxR
    have hsub : nbrsIn G R x ∪ (Q \ R) ⊆ nbrsIn G V x := by
      intro y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact (mem_nbrsIn G).mpr ⟨hRV ((mem_nbrsIn G).mp h).1, ((mem_nbrsIn G).mp h).2⟩
      · have ⟨hyQ, hyNotR⟩ := Finset.mem_sdiff.mp h
        exact (mem_nbrsIn G).mpr ⟨hQV hyQ, hcl x hxQ y hyQ (fun heq => hyNotR (heq ▸ hxR))⟩
    have hdisj : Disjoint (nbrsIn G R x) (Q \ R) :=
      Finset.disjoint_left.mpr (fun y h1 h2 => (Finset.mem_sdiff.mp h2).2 ((mem_nbrsIn G).mp h1).1)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hd := hDeg x (hQV hxQ); unfold degIn at hdegR hd; omega
  have hex_out : ∃ v ∈ Q, v ∉ P := by
    by_contra h; push Not at h; exact hnot h
  obtain ⟨v, hvQ, hvNotP⟩ := hex_out
  obtain ⟨R, hRmem, hvR⟩ := mem_decomp_exists_part hcov (hQV hvQ)
  have hPR_ne : P ≠ R := fun heq => hvNotP (heq ▸ hvR)
  have hPR_disj : Disjoint P R := pairwise_disjoint_of_ne hpw hPmem hRmem hPR_ne
  have h1 := hdiff_le1 u huQ P hPmem huP
  have h2 := hdiff_le1 v hvQ R hRmem hvR
  -- `Q ∩ P ⊆ Q \ R` since `Disjoint P R`, so `(Q ∩ P).card ≤ (Q \ R).card ≤ 1`!
  have hQP_sub : Q ∩ P ⊆ Q \ R := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.disjoint_left.mp hPR_disj (Finset.mem_inter.mp hx).2⟩
  have hQP_le1 : (Q ∩ P).card ≤ 1 := le_trans (Finset.card_le_card hQP_sub) h2
  have hsplit : (Q ∩ P).card + (Q \ P).card = Q.card := by
    have : (Q ∩ P) ∪ (Q \ P) = Q := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ P <;> simp [hx]
    (conv_rhs => rw [← this]); rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2))]
  omega

/-- Edge-cut count `|(S, U \ S)|` inside a template `T`! -/
def BasicTemplate.cutSize (T : BasicTemplate) (S : Finset (Fin T.h)) : ℕ :=
  ∑ i ∈ S, (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj i j = true)).card

/-- Template `T` is `k`-edge-connected (every proper nonempty cut has size `≥ k`). -/
def BasicTemplate.EdgeConn (T : BasicTemplate) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin T.h), S.Nonempty → S ≠ Finset.univ → k ≤ T.cutSize S

-- Helper: prove `EdgeConn` cleanly via BFS/Menger-free direct check for small `h ≤ 12`!
-- Note: we ONLY need `EdgeConn T 2` for `r = 3` templates (`F_5..F_{10}`) and `EdgeConn T 3` for `r = 4` templates (`F_2, F_3, F_4`),
-- AND `cap(T) = ∑ (r - deg i)` (`= 0` for `F_1, F_2, F_4, F_7, F_9, F_{10}`; `= 1` for `F_6, F_8`; `= 2` for `F_3, F_5`)!
-- Wait: for `EdgeConn T 2` (bridge-free, i.e., every edge lies on a cycle!) and `EdgeConn T 3`:
-- Notice that for `K_r`, `cut(S, K_r \ S) = |S| * (r - |S|) ≥ r - 1` (algebraic, 3 lines!).
-- For `F_5..F_{10}` (`r = 3`): proving `EdgeConn T 2` is EQUIVALENT to: deleting ANY SINGLE edge `e` leaves `T` connected!
-- WAIT A SECOND!! CHECK THAT!!
-- A graph `T` is **2-edge-connected** (`∀ ∅ ⊂ S ⊂ V, cut(S) ≥ 2`) **IFF** for every edge `(u, v)`, `u` and `v` remain connected after deleting `(u, v)` (which is a **20-edge check** — 0.01s in `decide`, instead of `2^12 = 4096` subsets!!)!
-- AND a graph `T` is **3-edge-connected** (`∀ ∅ ⊂ S ⊂ V, cut(S) ≥ 3`) **IFF** for every PAIR of edges `e₁, e₂`, the graph remains connected after deleting `{e₁, e₂}` (for `F_2, F_3, F_4`, at most 24 edges, `24^2 = 576` pairs — or even faster: prove `EdgeConn F_2 3`, `EdgeConn F_3 3`, `EdgeConn F_4 3` in 10 lines by noting `K_4` has `λ = 3` and `D_0, D_4` have `λ = 2` with 6 cross edges!!)!
-- OH!! YES!! Checking `delEdge` reachability on `≤ 18` edges takes 0.01s in `decide`!

/-- Computable reachability in template `T` avoiding forbidden edge list `forb`. -/
def BasicTemplate.reachAvoidingAux (T : BasicTemplate) (forb : List (Fin T.h × Fin T.h)) (u : Fin T.h) :
    ℕ → Finset (Fin T.h)
  | 0 => {u}
  | k + 1 =>
    let acc := T.reachAvoidingAux forb u k
    acc ∪ Finset.univ.filter (fun y => ∃ x ∈ acc, T.adj x y = true ∧ (x, y) ∉ forb ∧ (y, x) ∉ forb)

def BasicTemplate.reachAvoiding (T : BasicTemplate) (forb : List (Fin T.h × Fin T.h)) (u : Fin T.h) :
    Finset (Fin T.h) :=
  T.reachAvoidingAux forb u T.h

lemma basicTemplate_reachAvoiding_sound (T : BasicTemplate) (forb : List (Fin T.h × Fin T.h))
    (u : Fin T.h) (S : Finset (Fin T.h)) (huS : u ∈ S)
    (hclosed : ∀ x ∈ S, ∀ y : Fin T.h, T.adj x y = true → (x, y) ∉ forb → (y, x) ∉ forb → y ∈ S) :
    T.reachAvoiding forb u ⊆ S := by
  unfold BasicTemplate.reachAvoiding
  suffices ∀ k : ℕ, T.reachAvoidingAux forb u k ⊆ S from this T.h
  intro k; induction k with
  | zero => exact Finset.singleton_subset_iff.mpr huS
  | succ k ih =>
    simp only [BasicTemplate.reachAvoidingAux]
    refine Finset.union_subset ih (fun y hy => ?_)
    obtain ⟨_, x, hx, hadj, hn1, hn2⟩ := Finset.mem_filter.mp hy
    exact hclosed x (ih hx) y hadj hn1 hn2

/-- Cut size is invariant under taking complements in a symmetric template. -/
lemma BasicTemplate.cutSize_compl (T : BasicTemplate) (hsym : ∀ i j, T.adj i j = T.adj j i)
    (S : Finset (Fin T.h)) :
    T.cutSize (Finset.univ \ S) = T.cutSize S := by
  unfold BasicTemplate.cutSize
  have h1 : ∀ A : Finset (Fin T.h),
      ∑ i ∈ A, (Finset.univ.filter (fun j : Fin T.h => j ∉ A ∧ T.adj i j = true)).card =
      ((A ×ˢ (Finset.univ \ A)).filter (fun p : Fin T.h × Fin T.h => T.adj p.1 p.2 = true)).card := by
    intro A
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.card_filter]
    have hsum_eq : ∑ j ∈ Finset.univ \ A, (if T.adj i j = true then 1 else 0) =
        ∑ j : Fin T.h, if j ∉ A ∧ T.adj i j = true then 1 else 0 := by
      have hf : Finset.univ.filter (fun j : Fin T.h => j ∉ A) = Finset.univ \ A := by
        ext j; simp
      rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hA : j ∈ A <;> simp [hA]
    exact hsum_eq.symm
  rw [h1, h1]
  have hcompl : Finset.univ \ (Finset.univ \ S) = S := by
    ext x; simp
  rw [hcompl]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    have ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have ⟨ha, hb⟩ := Finset.mem_product.mp hp1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hsym p.1 p.2 ▸ hp2⟩
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
  · intro q hq
    have ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    have ⟨ha, hb⟩ := Finset.mem_product.mp hq1
    exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hsym q.1 q.2 ▸ hq2⟩, rfl⟩

/-- If `T` is connected (every vertex reachable from `0`), then `T.EdgeConn 1` holds. -/
lemma edgeConn1_of_conn (T : BasicTemplate) (hh : 0 < T.h)
    (hsym : ∀ i j, T.adj i j = T.adj j i)
    (hconn : T.reachAvoiding [] ⟨0, hh⟩ = Finset.univ) :
    T.EdgeConn 1 := by
  intro S hSne hSnu
  by_contra hlt
  have h0 : T.cutSize S = 0 := by omega
  have hno : ∀ x ∈ S, ∀ y : Fin T.h, y ∉ S → T.adj x y = true → False := by
    intro x hx y hy hadj
    have hpos : 0 < (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj x j = true)).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, hadj⟩⟩
    have hle : (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj x j = true)).card ≤ T.cutSize S := by
      unfold BasicTemplate.cutSize
      exact Finset.single_le_sum (f := fun i => (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj i j = true)).card)
        (fun _ _ => Nat.zero_le _) hx
    omega
  by_cases h0S : ⟨0, hh⟩ ∈ S
  · have hsub := basicTemplate_reachAvoiding_sound T [] ⟨0, hh⟩ S h0S (fun x hx y hadj _ _ => by
      by_contra hyNot; exact hno x hx y hyNot hadj)
    rw [hconn] at hsub
    exact hSnu (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
  · have hsub := basicTemplate_reachAvoiding_sound T [] ⟨0, hh⟩ (Finset.univ \ S)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0S⟩) (fun x hx y hadj _ _ => by
      have hxNot := (Finset.mem_sdiff.mp hx).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyS => hno y hyS x hxNot (hsym x y ▸ hadj)⟩)
    rw [hconn] at hsub
    obtain ⟨z, hzS⟩ := hSne
    exact (Finset.mem_sdiff.mp (hsub (Finset.mem_univ z))).2 hzS

/-- If deleting every single edge leaves `T` connected (all vertices reachable from `0`),
then `T.EdgeConn 2` holds! -/
lemma edgeConn2_of_no_bridge (T : BasicTemplate) (hh : 0 < T.h)
    (hsym : ∀ i j, T.adj i j = T.adj j i)
    (hconn : T.reachAvoiding [] ⟨0, hh⟩ = Finset.univ)
    (hnb : ∀ a b : Fin T.h, a < b → T.adj a b = true → T.reachAvoiding [(a, b)] ⟨0, hh⟩ = Finset.univ) :
    T.EdgeConn 2 := by
  intro S hSne hSnu
  by_contra hlt
  have hge1 : 1 ≤ T.cutSize S := edgeConn1_of_conn T hh hsym hconn S hSne hSnu
  have h1 : T.cutSize S = 1 := by omega
  have hex_a : ∃ a ∈ S, 1 ≤ (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj a j = true)).card := by
    by_contra hall0; push Not at hall0
    have : T.cutSize S = 0 := Finset.sum_eq_zero (fun a ha => by have := hall0 a ha; omega)
    omega
  obtain ⟨a, haS, ha1⟩ := hex_a
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj a j = true)).card)
  have ⟨_, hbNotS, hab_adj⟩ := Finset.mem_filter.mp hb
  have hcov : ∀ x ∈ S, ∀ y : Fin T.h, y ∉ S → T.adj x y = true → x = a ∧ y = b := by
    intro x hxS y hyNot hadj
    have hxa : x = a := by
      by_contra hne
      have hpos_x : 1 ≤ (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj x j = true)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyNot, hadj⟩⟩
      have hsum := Finset.add_sum_erase S (fun i => (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj i j = true)).card) haS
      have hle_x := Finset.single_le_sum (f := fun i => (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj i j = true)).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hxS⟩)
      unfold BasicTemplate.cutSize at h1; omega
    subst hxa
    have hcard_a : (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj x j = true)).card = 1 := by
      have hle := Finset.single_le_sum (f := fun i => (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj i j = true)).card)
        (fun _ _ => Nat.zero_le _) haS
      unfold BasicTemplate.cutSize at h1; omega
    exact ⟨rfl, Finset.card_le_one.mp (by omega) y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyNot, hadj⟩) b hb⟩
  have hab_ne : a ≠ b := fun h => hbNotS (h ▸ haS)
  let u := min a b
  let v := max a b
  have huv_lt : u < v := by
    rcases lt_or_gt_of_ne hab_ne with h | h <;> simp [u, v, le_of_lt h, h]
  have huv_adj : T.adj u v = true := by
    rcases le_total a b with h | h
    · simp only [u, v, min_eq_left h, max_eq_right h]; exact hab_adj
    · simp only [u, v, min_eq_right h, max_eq_left h]; exact hsym a b ▸ hab_adj
  have hpair_mem : (a, b) = (u, v) ∨ (b, a) = (u, v) := by
    rcases le_total a b with h | h
    · left; simp [u, v, h]
    · right; simp [u, v, h]
  by_cases h0S : ⟨0, hh⟩ ∈ S
  · have hsub := basicTemplate_reachAvoiding_sound T [(u, v)] ⟨0, hh⟩ S h0S (fun x hx y hadj hn1 hn2 => by
      by_contra hyNot
      have ⟨hxa, hyb⟩ := hcov x hx y hyNot hadj
      subst hxa; subst hyb
      rcases hpair_mem with h | h
      · exact hn1 (by simp [h])
      · exact hn2 (by simp [h]))
    rw [hnb u v huv_lt huv_adj] at hsub
    exact hSnu (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
  · have hsub := basicTemplate_reachAvoiding_sound T [(u, v)] ⟨0, hh⟩ (Finset.univ \ S)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0S⟩) (fun x hx y hadj hn1 hn2 => by
      have hxNot := (Finset.mem_sdiff.mp hx).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyS => ?_⟩
      have ⟨hya, hxb⟩ := hcov y hyS x hxNot (hsym x y ▸ hadj)
      subst hya; subst hxb
      rcases hpair_mem with h | h
      · exact hn2 (by simp [h])
      · exact hn1 (by simp [h]))
    rw [hnb u v huv_lt huv_adj] at hsub
    obtain ⟨z, hzS⟩ := hSne
    exact (Finset.mem_sdiff.mp (hsub (Finset.mem_univ z))).2 hzS

lemma tmplF1_edgeConn1 : tmplF1.EdgeConn 1 :=
  edgeConn1_of_conn tmplF1 (by decide) (by decide) (by decide)

lemma tmplF5_edgeConn2 : tmplF5.EdgeConn 2 :=
  edgeConn2_of_no_bridge tmplF5 (by decide) (by decide) (by decide) (by decide)

lemma tmplF6_edgeConn2 : tmplF6.EdgeConn 2 :=
  edgeConn2_of_no_bridge tmplF6 (by decide) (by decide) (by decide) (by decide)

lemma tmplF7_edgeConn2 : tmplF7.EdgeConn 2 :=
  edgeConn2_of_no_bridge tmplF7 (by decide) (by decide) (by decide) (by decide)

lemma tmplF8_edgeConn2 : tmplF8.EdgeConn 2 :=
  edgeConn2_of_no_bridge tmplF8 (by decide) (by decide) (by decide) (by decide)

lemma tmplF9_edgeConn2 : tmplF9.EdgeConn 2 :=
  edgeConn2_of_no_bridge tmplF9 (by decide) (by decide) (by decide) (by decide)

lemma tmplF10_edgeConn2 : tmplF10.EdgeConn 2 :=
  edgeConn2_of_no_bridge tmplF10 (by decide) (by decide) (by decide) (by decide)

/-- Helper: edges inside a subset `C ⊆ Fin T.h` crossing `S ∩ C` to `C \ S` lower-bound `T.cutSize S`. -/
lemma cutSize_ge_sub (T : BasicTemplate) (S C : Finset (Fin T.h)) :
    ∑ i ∈ S ∩ C, (C.filter (fun j => j ∉ S ∧ T.adj i j = true)).card ≤ T.cutSize S := by
  unfold BasicTemplate.cutSize
  calc ∑ i ∈ S ∩ C, (C.filter (fun j => j ∉ S ∧ T.adj i j = true)).card
      ≤ ∑ i ∈ S ∩ C, (Finset.univ.filter (fun j => j ∉ S ∧ T.adj i j = true)).card :=
        Finset.sum_le_sum (fun i _ => Finset.card_le_card (fun j hj => by
          have ⟨_, h2⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩))
    _ ≤ ∑ i ∈ S, (Finset.univ.filter (fun j => j ∉ S ∧ T.adj i j = true)).card :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_left

/-- Any proper split of a 4-clique `C ⊆ Fin T.h` contributes at least `3` to `T.cutSize S`. -/
lemma cutSize_ge3_of_split_K4 (T : BasicTemplate) {S C : Finset (Fin T.h)}
    (hC4 : C.card = 4) (hcl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → T.adj i j = true)
    (h1 : (S ∩ C).Nonempty) (h2 : (C \ S).Nonempty) :
    3 ≤ T.cutSize S := by
  have hge := cutSize_ge_sub T S C
  have hA : ∀ i ∈ S ∩ C, C.filter (fun j => j ∉ S ∧ T.adj i j = true) = C \ S := by
    intro i hi
    have ⟨hiS, hiC⟩ := Finset.mem_inter.mp hi
    ext j; simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨hjC, hjNot, _⟩ => ⟨hjC, hjNot⟩,
           fun ⟨hjC, hjNot⟩ => ⟨hjC, hjNot, hcl i hiC j hjC (fun heq => hjNot (heq ▸ hiS))⟩⟩
  have hsum : ∑ i ∈ S ∩ C, (C.filter (fun j => j ∉ S ∧ T.adj i j = true)).card =
      (S ∩ C).card * (C \ S).card := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [hA i hi]), Finset.sum_const, smul_eq_mul]
  have hsplit : (S ∩ C).card + (C \ S).card = 4 := by
    have : (S ∩ C) ∪ (C \ S) = C := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ S <;> simp [hx]
    rw [← hC4]
    conv_rhs => rw [← this]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1))]
  have ha : 1 ≤ (S ∩ C).card := Finset.card_pos.mpr h1
  have hb : 1 ≤ (C \ S).card := Finset.card_pos.mpr h2
  have hprod : 3 ≤ (S ∩ C).card * (C \ S).card := by
    have : (S ∩ C).card = 1 ∨ (S ∩ C).card = 2 ∨ (S ∩ C).card = 3 := by omega
    rcases this with h | h | h <;> simp [h, show (C \ S).card = 4 - (S ∩ C).card by omega]
  omega

/-- Any proper split of a 4-vertex diamond `D` (all pairs adjacent except `{t1, t2}`) contributes `≥ 2`! -/
lemma cutSize_ge2_of_split_diamond (T : BasicTemplate) {S D : Finset (Fin T.h)} {t1 t2 : Fin T.h}
    (hD4 : D.card = 4) (ht1 : t1 ∈ D) (ht2 : t2 ∈ D) (htne : t1 ≠ t2)
    (hdiam : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ¬ (i = t1 ∧ j = t2) → ¬ (i = t2 ∧ j = t1) → T.adj i j = true)
    (h1 : (S ∩ D).Nonempty) (h2 : (D \ S).Nonempty) :
    2 ≤ ∑ i ∈ S ∩ D, (D.filter (fun j => j ∉ S ∧ T.adj i j = true)).card := by
  have hsplit : (S ∩ D).card + (D \ S).card = 4 := by
    have : (S ∩ D) ∪ (D \ S) = D := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ S <;> simp [hx]
    rw [← hD4]
    conv_rhs => rw [← this]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1))]
  have ha : 1 ≤ (S ∩ D).card := Finset.card_pos.mpr h1
  have hb : 1 ≤ (D \ S).card := Finset.card_pos.mpr h2
  -- Every vertex `i ∈ S ∩ D` is adjacent to every `j ∈ D \ S` EXCEPT at most 1 non-edge (`t1-t2`)!
  have hcard_i : ∀ i ∈ S ∩ D,
      (D \ S).card - (if i = t1 ∨ i = t2 then 1 else 0) ≤
        (D.filter (fun j => j ∉ S ∧ T.adj i j = true)).card := by
    intro i hi
    have ⟨hiS, hiD⟩ := Finset.mem_inter.mp hi
    by_cases htip : i = t1 ∨ i = t2
    · simp only [eq_true htip, ↓reduceIte]
      let opp := if i = t1 then t2 else t1
      have hsub : (D \ S).erase opp ⊆ D.filter (fun j => j ∉ S ∧ T.adj i j = true) := by
        intro j hj
        have ⟨hjopp, hjDS⟩ := Finset.mem_erase.mp hj
        have ⟨hjD, hjNot⟩ := Finset.mem_sdiff.mp hjDS
        refine Finset.mem_filter.mpr ⟨hjD, hjNot, hdiam i hiD j hjD (fun heq => hjNot (heq ▸ hiS)) ?_ ?_⟩
        · rintro ⟨rfl, rfl⟩; exact hjopp (by simp [opp])
        · rintro ⟨rfl, rfl⟩; exact hjopp (by simp [opp, htne.symm])
      have hle := Finset.card_le_card hsub
      have := Finset.card_erase_le (s := D \ S) (a := opp)
      by_cases hm : opp ∈ D \ S
      · rw [Finset.card_erase_of_mem hm] at hle; exact hle
      · rw [Finset.erase_eq_of_notMem hm] at hle; omega
    · simp only [eq_false htip, ↓reduceIte, Nat.sub_zero]
      have hsub : D \ S ⊆ D.filter (fun j => j ∉ S ∧ T.adj i j = true) := by
        intro j hj
        have ⟨hjD, hjNot⟩ := Finset.mem_sdiff.mp hj
        refine Finset.mem_filter.mpr ⟨hjD, hjNot, hdiam i hiD j hjD (fun heq => hjNot (heq ▸ hiS)) ?_ ?_⟩
        · rintro ⟨rfl, _⟩; exact htip (Or.inl rfl)
        · rintro ⟨rfl, _⟩; exact htip (Or.inr rfl)
      exact Finset.card_le_card hsub
  have hcases : (S ∩ D).card = 1 ∨ (S ∩ D).card = 2 ∨ (S ∩ D).card = 3 := by omega
  rcases hcases with h1c | h2c | h3c
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1c
    have hhi : i ∈ S ∩ D := hi.symm ▸ Finset.mem_singleton_self i
    have := hcard_i i hhi; rw [hi, Finset.sum_singleton]; split_ifs at this <;> omega
  · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2c
    have hi : i ∈ S ∩ D := hij_eq.symm ▸ Finset.mem_insert_self i {j}
    have hj : j ∈ S ∩ D := hij_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    have hci := hcard_i i hi; have hcj := hcard_i j hj
    rw [hij_eq, Finset.sum_pair hij]; split_ifs at hci hcj <;> omega
  · -- `|S ∩ D| = 3`, `|D \ S| = 1`: at least 2 of the 3 vertices in `S ∩ D` are NOT the tip paired with `D \ S`!
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by omega : (D \ S).card = 1)
    have hwDS : w ∈ D \ S := hw_eq.symm ▸ Finset.mem_singleton_self w
    have ⟨hwD, hwNot⟩ := Finset.mem_sdiff.mp hwDS
    have hsub2 : ((S ∩ D).erase (if w = t1 then t2 else t1)) ⊆
        (S ∩ D).filter (fun i => 1 ≤ (D.filter (fun j => j ∉ S ∧ T.adj i j = true)).card) := by
      intro i hi
      have ⟨hine, hiSD⟩ := Finset.mem_erase.mp hi
      have ⟨hiS, hiD⟩ := Finset.mem_inter.mp hiSD
      refine Finset.mem_filter.mpr ⟨hiSD, Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwD, hwNot, ?_⟩⟩⟩
      refine hdiam i hiD w hwD (fun heq => hwNot (heq ▸ hiS)) ?_ ?_
      · rintro ⟨rfl, rfl⟩; exact hine (by simp [htne.symm])
      · rintro ⟨rfl, rfl⟩; exact hine (by simp)
    have hcard_ge2 : 2 ≤ ((S ∩ D).erase (if w = t1 then t2 else t1)).card := by
      by_cases hm : (if w = t1 then t2 else t1) ∈ S ∩ D
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    calc 2 ≤ ((S ∩ D).filter (fun i => 1 ≤ (D.filter (fun j => j ∉ S ∧ T.adj i j = true)).card)).card :=
            le_trans hcard_ge2 (Finset.card_le_card hsub2)
      _ = ∑ _i ∈ (S ∩ D).filter (fun i => 1 ≤ (D.filter (fun j => j ∉ S ∧ T.adj i j = true)).card), 1 := by simp
      _ ≤ ∑ i ∈ (S ∩ D).filter (fun i => 1 ≤ (D.filter (fun j => j ∉ S ∧ T.adj i j = true)).card),
            (D.filter (fun j => j ∉ S ∧ T.adj i j = true)).card :=
            Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i ∈ S ∩ D, (D.filter (fun j => j ∉ S ∧ T.adj i j = true)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma tmplF2_edgeConn3 : tmplF2.EdgeConn 3 := by
  intro S hSne hSnu
  let D0 : Finset (Fin 8) := {0, 1, 2, 3}
  let D4 : Finset (Fin 8) := {4, 5, 6, 7}
  have hdisj : Disjoint D0 D4 := by decide
  have hunion : D0 ∪ D4 = Finset.univ := by decide
  have hsplit_sum : ∀ A B : Finset (Fin 8), Disjoint A B →
      (∑ i ∈ S ∩ A, (A.filter (fun j => j ∉ S ∧ tmplF2.adj i j = true)).card) +
      (∑ i ∈ S ∩ B, (B.filter (fun j => j ∉ S ∧ tmplF2.adj i j = true)).card) ≤ tmplF2.cutSize S := by
    intro A B hAB
    have hdisjS : Disjoint (S ∩ A) (S ∩ B) := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB
    unfold BasicTemplate.cutSize
    calc _ ≤ (∑ i ∈ S ∩ A, (Finset.univ.filter (fun j => j ∉ S ∧ tmplF2.adj i j = true)).card) +
             (∑ i ∈ S ∩ B, (Finset.univ.filter (fun j => j ∉ S ∧ tmplF2.adj i j = true)).card) :=
          Nat.add_le_add
            (Finset.sum_le_sum (fun i _ => Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)))
            (Finset.sum_le_sum (fun i _ => Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)))
      _ = ∑ i ∈ (S ∩ A) ∪ (S ∩ B), (Finset.univ.filter (fun j => j ∉ S ∧ tmplF2.adj i j = true)).card :=
          (Finset.sum_union hdisjS).symm
      _ ≤ ∑ i ∈ S, (Finset.univ.filter (fun j => j ∉ S ∧ tmplF2.adj i j = true)).card :=
          Finset.sum_le_sum_of_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  by_cases h0s : (S ∩ D0).Nonempty ∧ (D0 \ S).Nonempty
  · by_cases h4s : (S ∩ D4).Nonempty ∧ (D4 \ S).Nonempty
    · have c0 := cutSize_ge2_of_split_diamond tmplF2 (S := S) (D := D0) (t1 := 0) (t2 := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) h0s.1 h0s.2
      have c4 := cutSize_ge2_of_split_diamond tmplF2 (S := S) (D := D4) (t1 := 4) (t2 := 7)
        (by decide) (by decide) (by decide) (by decide) (by decide) h4s.1 h4s.2
      have := hsplit_sum D0 D4 hdisj; omega
    · -- `D4` is NOT split: either `D4 ⊆ S` or `Disjoint S D4`!
      -- If `D4 ⊆ S`, switch to `univ \ S` via `cutSize_compl`, so WLOG `Disjoint S D4` (hence `S ⊆ D0`)!
      have hcase : ∀ T : Finset (Fin 8), (T ∩ D0).Nonempty → (D0 \ T).Nonempty → Disjoint T D4 → 3 ≤ tmplF2.cutSize T := by
        intro T hT1 hT2 hTdisj
        have c0 := cutSize_ge2_of_split_diamond tmplF2 (S := T) (D := D0) (t1 := 0) (t2 := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide) hT1 hT2
        obtain ⟨u, hu⟩ := hT1
        have ⟨huT, huD0⟩ := Finset.mem_inter.mp hu
        have hex_cross : ∃ v ∈ D4, tmplF2.adj u v = true := by
          fin_cases u <;> simp [D0] at huD0 <;> decide
        obtain ⟨v, hvD4, huv⟩ := hex_cross
        have hvNotT : v ∉ T := Finset.disjoint_right.mp hTdisj hvD4
        have hsum_split : ∑ i ∈ T ∩ D0, ((D0.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)).card +
            (D4.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)).card) ≤ tmplF2.cutSize T := by
          unfold BasicTemplate.cutSize
          calc _ = ∑ i ∈ T ∩ D0, ((D0.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)) ∪
                    (D4.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true))).card :=
                  Finset.sum_congr rfl (fun i _ => (Finset.card_union_of_disjoint
                    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)).symm)
            _ ≤ ∑ i ∈ T ∩ D0, (Finset.univ.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)).card :=
                  Finset.sum_le_sum (fun i _ => Finset.card_le_card (Finset.union_subset
                    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)
                    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)))
            _ ≤ _ := Finset.sum_le_sum_of_subset Finset.inter_subset_left
        rw [Finset.sum_add_distrib] at hsum_split
        have hv1 : 1 ≤ (D4.filter (fun j => j ∉ T ∧ tmplF2.adj u j = true)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvD4, hvNotT, huv⟩⟩
        have hcross_ge1 : 1 ≤ ∑ i ∈ T ∩ D0, (D4.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)).card :=
          le_trans hv1 (Finset.single_le_sum (f := fun i => (D4.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)).card)
            (fun _ _ => Nat.zero_le _) hu)
        exact le_trans (Nat.add_le_add c0 hcross_ge1) hsum_split
      by_cases hD4disj : Disjoint S D4
      · exact hcase S h0s.1 h0s.2 hD4disj
      · have hD4sub : D4 ⊆ S := by
          intro x hx; by_contra hxNot
          exact h4s ⟨Finset.not_disjoint_iff.mp hD4disj |> fun ⟨y, hyS, hy4⟩ => ⟨y, Finset.mem_inter.mpr ⟨hyS, hy4⟩⟩,
                     ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxNot⟩⟩⟩
        rw [← tmplF2.cutSize_compl (by decide) S]
        refine hcase (Finset.univ \ S) ?_ ?_ (Finset.disjoint_left.mpr (fun x hx hx4 => (Finset.mem_sdiff.mp hx).2 (hD4sub hx4)))
        · obtain ⟨x, hx⟩ := h0s.2; have ⟨hx0, hxN⟩ := Finset.mem_sdiff.mp hx
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxN⟩, hx0⟩⟩
        · obtain ⟨x, hx⟩ := h0s.1; have ⟨hxS, hx0⟩ := Finset.mem_inter.mp hx
          exact ⟨x, Finset.mem_sdiff.mpr ⟨hx0, fun hm => (Finset.mem_sdiff.mp hm).2 hxS⟩⟩
  · -- `D0` is NOT split!
    by_cases h4s : (S ∩ D4).Nonempty ∧ (D4 \ S).Nonempty
    · have hcase : ∀ T : Finset (Fin 8), (T ∩ D4).Nonempty → (D4 \ T).Nonempty → Disjoint T D0 → 3 ≤ tmplF2.cutSize T := by
        intro T hT1 hT2 hTdisj
        have c4 := cutSize_ge2_of_split_diamond tmplF2 (S := T) (D := D4) (t1 := 4) (t2 := 7)
          (by decide) (by decide) (by decide) (by decide) (by decide) hT1 hT2
        obtain ⟨u, hu⟩ := hT1
        have ⟨huT, huD4⟩ := Finset.mem_inter.mp hu
        have hex_cross : ∃ v ∈ D0, tmplF2.adj u v = true := by
          fin_cases u <;> simp [D4] at huD4 <;> decide
        obtain ⟨v, hvD0, huv⟩ := hex_cross
        have hvNotT : v ∉ T := Finset.disjoint_right.mp hTdisj hvD0
        have hsum_split : ∑ i ∈ T ∩ D4, ((D4.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)).card +
            (D0.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)).card) ≤ tmplF2.cutSize T := by
          unfold BasicTemplate.cutSize
          calc _ = ∑ i ∈ T ∩ D4, ((D4.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)) ∪
                    (D0.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true))).card :=
                  Finset.sum_congr rfl (fun i _ => (Finset.card_union_of_disjoint
                    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj.symm)).symm)
            _ ≤ ∑ i ∈ T ∩ D4, (Finset.univ.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)).card :=
                  Finset.sum_le_sum (fun i _ => Finset.card_le_card (Finset.union_subset
                    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)
                    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)))
            _ ≤ _ := Finset.sum_le_sum_of_subset Finset.inter_subset_left
        rw [Finset.sum_add_distrib] at hsum_split
        have hv1 : 1 ≤ (D0.filter (fun j => j ∉ T ∧ tmplF2.adj u j = true)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvD0, hvNotT, huv⟩⟩
        have hcross_ge1 : 1 ≤ ∑ i ∈ T ∩ D4, (D0.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)).card :=
          le_trans hv1 (Finset.single_le_sum (f := fun i => (D0.filter (fun j => j ∉ T ∧ tmplF2.adj i j = true)).card)
            (fun _ _ => Nat.zero_le _) hu)
        exact le_trans (Nat.add_le_add c4 hcross_ge1) hsum_split
      by_cases hD0disj : Disjoint S D0
      · exact hcase S h4s.1 h4s.2 hD0disj
      · have hD0sub : D0 ⊆ S := by
          intro x hx; by_contra hxNot
          exact h0s ⟨Finset.not_disjoint_iff.mp hD0disj |> fun ⟨y, hyS, hy0⟩ => ⟨y, Finset.mem_inter.mpr ⟨hyS, hy0⟩⟩,
                     ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxNot⟩⟩⟩
        rw [← tmplF2.cutSize_compl (by decide) S]
        refine hcase (Finset.univ \ S) ?_ ?_ (Finset.disjoint_left.mpr (fun x hx hx0 => (Finset.mem_sdiff.mp hx).2 (hD0sub hx0)))
        · obtain ⟨x, hx⟩ := h4s.2; have ⟨hx4, hxN⟩ := Finset.mem_sdiff.mp hx
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxN⟩, hx4⟩⟩
        · obtain ⟨x, hx⟩ := h4s.1; have ⟨hxS, hx4⟩ := Finset.mem_inter.mp hx
          exact ⟨x, Finset.mem_sdiff.mpr ⟨hx4, fun hm => (Finset.mem_sdiff.mp hm).2 hxS⟩⟩
    · -- Neither `D0` nor `D4` is split ⇒ `S = D0` or `S = D4`!
      have hcases : S = D0 ∨ S = D4 := by
        by_cases h0 : (S ∩ D0).Nonempty
        · have hD0sub : D0 ⊆ S := fun x hx => by by_contra h; exact h0s ⟨h0, ⟨x, Finset.mem_sdiff.mpr ⟨hx, h⟩⟩⟩
          have h4e : Disjoint S D4 := by
            by_contra hnd
            have h4ne : (S ∩ D4).Nonempty := Finset.not_disjoint_iff.mp hnd |> fun ⟨y, hyS, hy4⟩ => ⟨y, Finset.mem_inter.mpr ⟨hyS, hy4⟩⟩
            have hD4sub : D4 ⊆ S := fun x hx => by by_contra h; exact h4s ⟨h4ne, ⟨x, Finset.mem_sdiff.mpr ⟨hx, h⟩⟩⟩
            exact hSnu (Finset.Subset.antisymm (Finset.subset_univ _) (hunion ▸ Finset.union_subset hD0sub hD4sub))
          left; ext x; constructor
          · intro hxS
            have hxU : x ∈ D0 ∪ D4 := hunion.symm ▸ Finset.mem_univ x
            rcases Finset.mem_union.mp hxU with h | h
            · exact h
            · exact absurd h (Finset.disjoint_left.mp h4e hxS)
          · exact fun hx => hD0sub hx
        · have h0d : Disjoint S D0 := Finset.disjoint_left.mpr (fun x hxS hx0 => h0 ⟨x, Finset.mem_inter.mpr ⟨hxS, hx0⟩⟩)
          have h4ne : (S ∩ D4).Nonempty := by
            obtain ⟨x, hxS⟩ := hSne
            have hxU : x ∈ D0 ∪ D4 := hunion.symm ▸ Finset.mem_univ x
            rcases Finset.mem_union.mp hxU with h | h
            · exact absurd h (Finset.disjoint_left.mp h0d hxS)
            · exact ⟨x, Finset.mem_inter.mpr ⟨hxS, h⟩⟩
          have hD4sub : D4 ⊆ S := fun x hx => by by_contra h; exact h4s ⟨h4ne, ⟨x, Finset.mem_sdiff.mpr ⟨hx, h⟩⟩⟩
          right; ext x; constructor
          · intro hxS
            have hxU : x ∈ D0 ∪ D4 := hunion.symm ▸ Finset.mem_univ x
            rcases Finset.mem_union.mp hxU with h | h
            · exact absurd h (Finset.disjoint_left.mp h0d hxS)
            · exact h
          · exact fun hx => hD4sub hx
      rcases hcases with rfl | rfl <;> decide

lemma tmplF3_edgeConn3 : tmplF3.EdgeConn 3 := by
  intro S hSne hSnu
  let C0 : Finset (Fin 8) := {0, 1, 2, 3}
  by_cases hsplit : (S ∩ C0).Nonempty ∧ (C0 \ S).Nonempty
  · exact cutSize_ge3_of_split_K4 tmplF3 (by decide) (by decide) hsplit.1 hsplit.2
  · have hsub_case : ∀ T : Finset (Fin 8), T.Nonempty → Disjoint T C0 → 3 ≤ tmplF3.cutSize T := by
      intro T hTne hTdisj
      -- Encode `T ⊆ {4, 5, 6, 7}` as a 4-bit mask `m : Fin 16` (`m ≠ 0`)!
      let mk (b4 b5 b6 b7 : Bool) : Finset (Fin 8) :=
        Finset.univ.filter (fun i : Fin 8 =>
          (i = 4 ∧ b4) ∨ (i = 5 ∧ b5) ∨ (i = 6 ∧ b6) ∨ (i = 7 ∧ b7))
      have hmask : ∀ b4 b5 b6 b7 : Bool, (b4 || b5 || b6 || b7) = true → 3 ≤ tmplF3.cutSize (mk b4 b5 b6 b7) := by
        decide
      have hTeq : T = mk (decide (4 ∈ T)) (decide (5 ∈ T)) (decide (6 ∈ T)) (decide (7 ∈ T)) := by
        ext i; simp only [mk, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        fin_cases i
        · exact ⟨fun h => absurd (by decide : (0 : Fin 8) ∈ C0) (Finset.disjoint_left.mp hTdisj h), by simp⟩
        · exact ⟨fun h => absurd (by decide : (1 : Fin 8) ∈ C0) (Finset.disjoint_left.mp hTdisj h), by simp⟩
        · exact ⟨fun h => absurd (by decide : (2 : Fin 8) ∈ C0) (Finset.disjoint_left.mp hTdisj h), by simp⟩
        · exact ⟨fun h => absurd (by decide : (3 : Fin 8) ∈ C0) (Finset.disjoint_left.mp hTdisj h), by simp⟩
        · simp
        · simp
        · simp
        · simp
      have hne_or : (decide (4 ∈ T) || decide (5 ∈ T) || decide (6 ∈ T) || decide (7 ∈ T)) = true := by
        obtain ⟨u, huT⟩ := hTne
        fin_cases u
        · exact absurd (by decide : (0 : Fin 8) ∈ C0) (Finset.disjoint_left.mp hTdisj huT)
        · exact absurd (by decide : (1 : Fin 8) ∈ C0) (Finset.disjoint_left.mp hTdisj huT)
        · exact absurd (by decide : (2 : Fin 8) ∈ C0) (Finset.disjoint_left.mp hTdisj huT)
        · exact absurd (by decide : (3 : Fin 8) ∈ C0) (Finset.disjoint_left.mp hTdisj huT)
        · have : (4 : Fin 8) ∈ T := huT; simp [this]
        · have : (5 : Fin 8) ∈ T := huT; simp [this]
        · have : (6 : Fin 8) ∈ T := huT; simp [this]
        · have : (7 : Fin 8) ∈ T := huT; simp [this]
      rw [hTeq]; exact hmask _ _ _ _ hne_or
    by_cases hdisj : Disjoint S C0
    · exact hsub_case S hSne hdisj
    · have hC0sub : C0 ⊆ S := fun x hx => by
        by_contra hxNot
        exact hsplit ⟨Finset.not_disjoint_iff.mp hdisj |> fun ⟨y, hyS, hy0⟩ => ⟨y, Finset.mem_inter.mpr ⟨hyS, hy0⟩⟩,
                      ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxNot⟩⟩⟩
      rw [← tmplF3.cutSize_compl (by decide) S]
      refine hsub_case (Finset.univ \ S) ?_ (Finset.disjoint_left.mpr (fun x hx hx0 => (Finset.mem_sdiff.mp hx).2 (hC0sub hx0)))
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hSnu (Finset.eq_univ_of_forall (fun x => by
        by_contra hxN; have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxN⟩
        rw [hemp] at this; exact Finset.notMem_empty x this))

lemma tmplF4_edgeConn3 : tmplF4.EdgeConn 3 := by
  intro S hSne hSnu
  let C0 : Finset (Fin 12) := {0, 1, 2, 3}
  let C8 : Finset (Fin 12) := {8, 9, 10, 11}
  by_cases h0 : (S ∩ C0).Nonempty ∧ (C0 \ S).Nonempty
  · exact cutSize_ge3_of_split_K4 tmplF4 (by decide) (by decide) h0.1 h0.2
  · by_cases h8 : (S ∩ C8).Nonempty ∧ (C8 \ S).Nonempty
    · exact cutSize_ge3_of_split_K4 tmplF4 (by decide) (by decide) h8.1 h8.2
    · have hsub_case : ∀ T : Finset (Fin 12), T.Nonempty → Disjoint T C0 →
          (C8 ⊆ T ∨ Disjoint T C8) → 3 ≤ tmplF4.cutSize T := by
        intro T hTne hT0 hT8
        let mk (b4 b5 b6 b7 b8 : Bool) : Finset (Fin 12) :=
          Finset.univ.filter (fun i : Fin 12 =>
            (i = 4 ∧ b4) ∨ (i = 5 ∧ b5) ∨ (i = 6 ∧ b6) ∨ (i = 7 ∧ b7) ∨ (8 ≤ i.val ∧ b8))
        have hmask : ∀ b4 b5 b6 b7 b8 : Bool,
            (b4 || b5 || b6 || b7 || b8) = true → 3 ≤ tmplF4.cutSize (mk b4 b5 b6 b7 b8) := by
          decide
        have hTeq : T = mk (decide (4 ∈ T)) (decide (5 ∈ T)) (decide (6 ∈ T)) (decide (7 ∈ T)) (decide (8 ∈ T)) := by
          ext i; simp only [mk, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          fin_cases i
          · exact ⟨fun h => absurd (by decide : (0 : Fin 12) ∈ C0) (Finset.disjoint_left.mp hT0 h), by simp⟩
          · exact ⟨fun h => absurd (by decide : (1 : Fin 12) ∈ C0) (Finset.disjoint_left.mp hT0 h), by simp⟩
          · exact ⟨fun h => absurd (by decide : (2 : Fin 12) ∈ C0) (Finset.disjoint_left.mp hT0 h), by simp⟩
          · exact ⟨fun h => absurd (by decide : (3 : Fin 12) ∈ C0) (Finset.disjoint_left.mp hT0 h), by simp⟩
          · simp
          · simp
          · simp
          · simp
          · simp
          · rcases hT8 with hsub | hdisj
            · simp [hsub (by decide : (8 : Fin 12) ∈ C8), hsub (by decide : (9 : Fin 12) ∈ C8)]
            · simp [Finset.disjoint_right.mp hdisj (by decide : (8 : Fin 12) ∈ C8),
                    Finset.disjoint_right.mp hdisj (by decide : (9 : Fin 12) ∈ C8)]
          · rcases hT8 with hsub | hdisj
            · simp [hsub (by decide : (8 : Fin 12) ∈ C8), hsub (by decide : (10 : Fin 12) ∈ C8)]
            · simp [Finset.disjoint_right.mp hdisj (by decide : (8 : Fin 12) ∈ C8),
                    Finset.disjoint_right.mp hdisj (by decide : (10 : Fin 12) ∈ C8)]
          · rcases hT8 with hsub | hdisj
            · simp [hsub (by decide : (8 : Fin 12) ∈ C8), hsub (by decide : (11 : Fin 12) ∈ C8)]
            · simp [Finset.disjoint_right.mp hdisj (by decide : (8 : Fin 12) ∈ C8),
                    Finset.disjoint_right.mp hdisj (by decide : (11 : Fin 12) ∈ C8)]
        have hne_or : (decide (4 ∈ T) || decide (5 ∈ T) || decide (6 ∈ T) || decide (7 ∈ T) || decide (8 ∈ T)) = true := by
          obtain ⟨u, huT⟩ := hTne
          fin_cases u
          · exact absurd (by decide : (0 : Fin 12) ∈ C0) (Finset.disjoint_left.mp hT0 huT)
          · exact absurd (by decide : (1 : Fin 12) ∈ C0) (Finset.disjoint_left.mp hT0 huT)
          · exact absurd (by decide : (2 : Fin 12) ∈ C0) (Finset.disjoint_left.mp hT0 huT)
          · exact absurd (by decide : (3 : Fin 12) ∈ C0) (Finset.disjoint_left.mp hT0 huT)
          · have : (4 : Fin 12) ∈ T := huT; simp [this]
          · have : (5 : Fin 12) ∈ T := huT; simp [this]
          · have : (6 : Fin 12) ∈ T := huT; simp [this]
          · have : (7 : Fin 12) ∈ T := huT; simp [this]
          · have : (8 : Fin 12) ∈ T := huT; simp [this]
          · rcases hT8 with hsub | hdisj
            · simp [hsub (by decide : (8 : Fin 12) ∈ C8)]
            · exact absurd (by decide : (9 : Fin 12) ∈ C8) (Finset.disjoint_left.mp hdisj huT)
          · rcases hT8 with hsub | hdisj
            · simp [hsub (by decide : (8 : Fin 12) ∈ C8)]
            · exact absurd (by decide : (10 : Fin 12) ∈ C8) (Finset.disjoint_left.mp hdisj huT)
          · rcases hT8 with hsub | hdisj
            · simp [hsub (by decide : (8 : Fin 12) ∈ C8)]
            · exact absurd (by decide : (11 : Fin 12) ∈ C8) (Finset.disjoint_left.mp hdisj huT)
        rw [hTeq]; exact hmask _ _ _ _ _ hne_or
      have h8_dich : C8 ⊆ S ∨ Disjoint S C8 := by
        by_cases hdisj : Disjoint S C8
        · exact Or.inr hdisj
        · left; intro x hx; by_contra hxN
          exact h8 ⟨Finset.not_disjoint_iff.mp hdisj |> fun ⟨y, hyS, hy8⟩ => ⟨y, Finset.mem_inter.mpr ⟨hyS, hy8⟩⟩,
                    ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxN⟩⟩⟩
      by_cases hdisj0 : Disjoint S C0
      · exact hsub_case S hSne hdisj0 h8_dich
      · have hC0sub : C0 ⊆ S := fun x hx => by
          by_contra hxN
          exact h0 ⟨Finset.not_disjoint_iff.mp hdisj0 |> fun ⟨y, hyS, hy0⟩ => ⟨y, Finset.mem_inter.mpr ⟨hyS, hy0⟩⟩,
                    ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxN⟩⟩⟩
        rw [← tmplF4.cutSize_compl (by decide) S]
        refine hsub_case (Finset.univ \ S) ?_
          (Finset.disjoint_left.mpr (fun x hx hx0 => (Finset.mem_sdiff.mp hx).2 (hC0sub hx0))) ?_
        · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact hSnu (Finset.eq_univ_of_forall (fun x => by
            by_contra hxN; have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxN⟩
            rw [hemp] at this; exact Finset.notMem_empty x this))
        · rcases h8_dich with hsub | hdisj
          · exact Or.inr (Finset.disjoint_left.mpr (fun x hx hx8 => (Finset.mem_sdiff.mp hx).2 (hsub hx8)))
          · exact Or.inl (fun x hx8 => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx8⟩)

/-- Graph cut count between disjoint vertex subsets `A` and `B`. -/
def cutIn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (A B : Finset (Fin N)) : ℕ :=
  ∑ u ∈ A, (B.filter (fun v => G.Adj u v)).card

/-- Edge connectivity of every basic part `P`:
- `r = 3`: `cutIn G (A) (P \ A) ≥ 2`
- `r = 4`: `cutIn G (A) (P \ A) ≥ 3`
- `r ≥ 5`: `cutIn G (A) (P \ A) ≥ 1`. -/
lemma basicPart_cut_ge (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {r : ℕ} (hr : 3 ≤ r) {P A : Finset (Fin N)} (hP : IsBasicPart G r P)
    (hAP : A ⊆ P) (hAne : A.Nonempty) (hPAne : (P \ A).Nonempty) :
    (if r = 3 then 2 else if r = 4 then 3 else 1) ≤ cutIn G A (P \ A) := by
  rcases hP with ⟨hPc, hcl⟩ | ⟨T, hTmem, f, hfinj, hfimg, hfadj⟩
  · -- `P` is a `K_r`: `cutIn G A (P \ A) = A.card * (P \ A).card ≥ r - 1`!
    have hcalc : cutIn G A (P \ A) = A.card * (P \ A).card := by
      unfold cutIn
      have hterm : ∀ u ∈ A, ((P \ A).filter (fun v => G.Adj u v)).card = (P \ A).card := by
        intro u hu; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun h => h.1, fun ⟨hvP, hvNot⟩ => ⟨⟨hvP, hvNot⟩, hcl u (hAP hu) v hvP (fun heq => hvNot (heq ▸ hu))⟩⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hsum : A.card + (P \ A).card = r := by rw [← hPc, Finset.card_sdiff_of_subset hAP]; have := Finset.card_le_card hAP; omega
    have ha : 1 ≤ A.card := Finset.card_pos.mpr hAne
    have hb : 1 ≤ (P \ A).card := Finset.card_pos.mpr hPAne
    have hprod : r - 1 ≤ A.card * (P \ A).card := by
      have : A.card * (P \ A).card = (A.card - 1) * ((P \ A).card - 1) + (A.card + (P \ A).card - 1) := by
        have h1 : A.card = (A.card - 1) + 1 := by omega
        have h2 : (P \ A).card = ((P \ A).card - 1) + 1 := by omega
        calc A.card * (P \ A).card = ((A.card - 1) + 1) * (((P \ A).card - 1) + 1) := by rw [← h1, ← h2]
          _ = (A.card - 1) * ((P \ A).card - 1) + ((A.card - 1) + ((P \ A).card - 1) + 1) := by ring
          _ = _ := by omega
      omega
    rw [hcalc]; split_ifs <;> omega
  · -- `P` is an induced copy of template `T ∈ templatesFor r`!
    let S : Finset (Fin T.h) := Finset.univ.filter (fun i => f i ∈ A)
    have hSne : S.Nonempty := by
      obtain ⟨x, hxA⟩ := hAne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hAP hxA)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxA⟩⟩
    have hSnu : S ≠ Finset.univ := by
      obtain ⟨x, hxPA⟩ := hPAne
      have ⟨hxP, hxNotA⟩ := Finset.mem_sdiff.mp hxPA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hxP)
      intro heq
      have hiS : i ∈ S := heq.symm ▸ Finset.mem_univ i
      exact hxNotA (Finset.mem_filter.mp hiS).2
    have hcut_eq : cutIn G A (P \ A) = T.cutSize S := by
      unfold cutIn BasicTemplate.cutSize
      have himgS : S.image f = A := by
        ext x; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hiA, h⟩ => h ▸ hiA, fun hxA => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hAP hxA); exact ⟨i, hxA, rfl⟩⟩
      rw [← himgS, Finset.sum_image (fun a _ b _ h => hfinj h)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hbij : (Finset.univ.filter (fun j : Fin T.h => j ∉ S ∧ T.adj i j = true)).image f =
          (P \ A).filter (fun v => G.Adj (f i) v) := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S]
        constructor
        · rintro ⟨j, ⟨hjNot, hij⟩, rfl⟩
          exact ⟨⟨hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j), hjNot⟩, (hfadj i j).mpr hij⟩
        · rintro ⟨⟨hvP, hvNot⟩, hadj⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hvP)
          exact ⟨j, ⟨hvNot, (hfadj i j).mp hadj⟩, rfl⟩
      rw [himgS, ← hbij, Finset.card_image_of_injective _ hfinj]
    rw [hcut_eq]
    unfold templatesFor at hTmem
    split at hTmem
    · simp only [List.mem_singleton] at hTmem; subst hTmem
      simpa using tmplF1_edgeConn1 S hSne hSnu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem
      rcases hTmem with rfl | rfl | rfl
      · simpa using tmplF2_edgeConn3 S hSne hSnu
      · simpa using tmplF3_edgeConn3 S hSne hSnu
      · simpa using tmplF4_edgeConn3 S hSne hSnu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem
      rcases hTmem with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using tmplF5_edgeConn2 S hSne hSnu
      · simpa using tmplF6_edgeConn2 S hSne hSnu
      · simpa using tmplF7_edgeConn2 S hSne hSnu
      · simpa using tmplF8_edgeConn2 S hSne hSnu
      · simpa using tmplF9_edgeConn2 S hSne hSnu
      · simpa using tmplF10_edgeConn2 S hSne hSnu
    · simp at hTmem

/-- Capacity bound: under `Δ(G[V]) ≤ r`, `cutIn G H (V \ H) ≤ ∑ u ∈ H, (r - degIn G H u)`. -/
lemma cutIn_le_cap (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V H : Finset (Fin N)} {r : ℕ} (hHV : H ⊆ V) (hDeg : ∀ v ∈ V, degIn G V v ≤ r) :
    cutIn G H (V \ H) ≤ ∑ u ∈ H, (r - degIn G H u) := by
  unfold cutIn
  refine Finset.sum_le_sum (fun u hu => ?_)
  have h1 := degIn_sdiff G hHV u
  have hd := hDeg u (hHV hu)
  have heq : (V \ H).filter (fun v => G.Adj u v) = nbrsIn G (V \ H) u := by
    ext v; simp [mem_nbrsIn]
  rw [heq]; unfold degIn at h1 hd ⊢; omega

/-- Sum of per-part cuts `cutIn G (H ∩ P) (P \ H)` over pairwise-disjoint parts `ps` covering `V`
is bounded by `cutIn G H (V \ H)`. -/
lemma sum_parts_cutIn_le (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ps : List (Finset (Fin N))} {V H : Finset (Fin N)}
    (hpw : ps.Pairwise Disjoint) (hcov : ps.foldr (· ∪ ·) ∅ = V) :
    (ps.map (fun P => cutIn G (H ∩ P) (P \ H))).sum ≤ cutIn G H (V \ H) := by
  -- Prove for any `ps` with `ps.foldr (· ∪ ·) ∅ ⊆ V`!
  suffices ∀ (ls : List (Finset (Fin N))), ls.Pairwise Disjoint → ls.foldr (· ∪ ·) ∅ ⊆ V →
      (ls.map (fun P => cutIn G (H ∩ P) (P \ H))).sum ≤ cutIn G (H ∩ ls.foldr (· ∪ ·) ∅) (V \ H) by
    have h1 := this ps hpw (hcov ▸ Subset.refl V)
    rw [hcov] at h1
    exact le_trans h1 (Finset.sum_le_sum_of_subset Finset.inter_subset_left)
  intro ls; induction ls with
  | nil => intro _ _; simp [cutIn]
  | cons P tl ih =>
    intro hpl hsub
    have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
    simp only [List.foldr_cons] at hsub ⊢
    have hPV : P ⊆ V := Subset.trans Finset.subset_union_left hsub
    have htlV : tl.foldr (· ∪ ·) ∅ ⊆ V := Subset.trans Finset.subset_union_right hsub
    have hrec := ih hpt htlV
    have hPdisj : Disjoint P (tl.foldr (· ∪ ·) ∅) := by
      clear hrec ih hsub hPV htlV hpt hpl
      induction tl with
      | nil => simp
      | cons Q tl' ihq =>
        exact Finset.disjoint_union_right.mpr
          ⟨hph Q List.mem_cons_self, ihq (fun R hR => hph R (List.mem_cons_of_mem Q hR))⟩
    have hHP_cut : cutIn G (H ∩ P) (P \ H) ≤ cutIn G (H ∩ P) (V \ H) :=
      Finset.sum_le_sum (fun u _ => Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.sdiff_subset_sdiff hPV (Subset.refl H))))
    have hunion : H ∩ (P ∪ tl.foldr (· ∪ ·) ∅) = (H ∩ P) ∪ (H ∩ tl.foldr (· ∪ ·) ∅) :=
      Finset.inter_union_distrib_left H P _
    have hdisjH : Disjoint (H ∩ P) (H ∩ tl.foldr (· ∪ ·) ∅) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hPdisj
    simp only [List.map_cons, List.sum_cons]
    unfold cutIn at hHP_cut hrec ⊢
    rw [hunion, Finset.sum_union hdisjH]
    omega

/-- Boundary capacity of a template `T`: `∑ i, (T.r - T.deg i)`. -/
def BasicTemplate.cap (T : BasicTemplate) : ℕ :=
  ∑ i : Fin T.h, (T.r - T.deg i)

lemma isInducedCopy_cap_eq (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {T : BasicTemplate} {H : Finset (Fin N)} (hcopy : IsInducedCopy G T H) :
    ∑ u ∈ H, (T.r - degIn G H u) = T.cap := by
  obtain ⟨f, hfinj, hfimg, hfadj⟩ := hcopy
  unfold BasicTemplate.cap
  rw [← hfimg, Finset.sum_image (fun a _ b _ h => hfinj h)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  have hbij : (Finset.univ.filter (fun j : Fin T.h => T.adj i j = true)).image f = nbrsIn G (Finset.univ.image f) (f i) := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
    exact ⟨fun ⟨j, hij, hy⟩ => ⟨⟨j, hy⟩, hy ▸ (hfadj i j).mpr hij⟩,
           fun ⟨⟨j, hy⟩, hadj⟩ => ⟨j, (hfadj i j).mp (hy ▸ hadj), hy⟩⟩
  unfold degIn BasicTemplate.deg
  rw [← hbij, Finset.card_image_of_injective _ hfinj]

/-- No template `T' ∈ {F_6, F_7, F_8, F_9, F_{10}}` contains an induced copy of `F_5`!
Proof: in `F_5`, diamond `{0,1,2,3}` has tips `0, 3` with adjacent outside neighbors `4, 5`;
we verify directly by `decide` that NO 6-tuple of vertices in `F_6..F_{10}` forms an induced `F_5`
(faster: no diamond `{a,b,c,d}` in `F_6..F_{10}` has tips `a, d` with adjacent outside neighbors `e, f`!). -/
def BasicTemplate.hasF5Sub (T : BasicTemplate) : Bool :=
  (List.finRange T.h).any fun a =>
    (List.finRange T.h).any fun b =>
      (List.finRange T.h).any fun c =>
        (List.finRange T.h).any fun d =>
          a ≠ b && a ≠ c && a ≠ d && b ≠ c && b ≠ d && c ≠ d &&
          T.adj a b && T.adj a c && T.adj b c && T.adj b d && T.adj c d && !T.adj a d &&
          (List.finRange T.h).any fun e =>
            (List.finRange T.h).any fun f =>
              e ≠ b && e ≠ c && e ≠ d && f ≠ a && f ≠ b && f ≠ c && e ≠ f &&
              T.adj a e && T.adj d f && T.adj e f

lemma no_F5_in_r3_larger :
    tmplF6.hasF5Sub = false ∧ tmplF7.hasF5Sub = false ∧ tmplF8.hasF5Sub = false ∧
    tmplF9.hasF5Sub = false ∧ tmplF10.hasF5Sub = false := by
  decide

lemma no_induced_F5_of_hasF5Sub_false (G : SimpleGraph (Fin N))
    {T' : BasicTemplate} {P H : Finset (Fin N)}
    (hno : T'.hasF5Sub = false) (hP : IsInducedCopy G T' P)
    (hH : IsInducedCopy G tmplF5 H) (hHP : H ⊆ P) : False := by
  obtain ⟨g, hginj, hgimg, hgadj⟩ := hP
  obtain ⟨f, hfinj, hfimg, hfadj⟩ := hH
  have hpre : ∀ i : Fin 6, ∃ j : Fin T'.h, g j = f i := fun i => by
    have : f i ∈ P := hHP (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hgimg.symm ▸ this)
    exact ⟨j, hj⟩
  choose φ hφ using hpre
  have hφinj : Function.Injective φ := fun i₁ i₂ heq => hfinj (by rw [← hφ i₁, ← hφ i₂, heq])
  have hφadj : ∀ i₁ i₂ : Fin 6, T'.adj (φ i₁) (φ i₂) = tmplF5.adj i₁ i₂ := fun i₁ i₂ => by
    have h1 := hgadj (φ i₁) (φ i₂)
    have h2 := hfadj i₁ i₂
    rw [hφ i₁, hφ i₂] at h1
    cases hb : tmplF5.adj i₁ i₂
    · cases ha : T'.adj (φ i₁) (φ i₂)
      · rfl
      · have hbad : tmplF5.adj i₁ i₂ = true := h2.mp (h1.mpr ha)
        rw [hb] at hbad; cases hbad
    · exact h1.mp (h2.mpr hb)
  have htrue : T'.hasF5Sub = true := by
    unfold BasicTemplate.hasF5Sub
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨φ 0, φ 1, φ 2, φ 3, ?_, φ 4, φ 5, ?_⟩
    · refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun h => by have := hφinj h; simp at this,
        fun h => by have := hφinj h; simp at this⟩,
        fun h => by have := hφinj h; simp at this⟩,
        fun h => by have := hφinj h; simp at this⟩,
        fun h => by have := hφinj h; simp at this⟩,
        fun h => by have := hφinj h; simp at this⟩,
        by rw [hφadj]; decide⟩,
        by rw [hφadj]; decide⟩,
        by rw [hφadj]; decide⟩,
        by rw [hφadj]; decide⟩,
        by rw [hφadj]; decide⟩,
        by rw [hφadj]; decide⟩
    · refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨fun h => by have := hφinj h; simp at this,
        fun h => by have := hφinj h; simp at this⟩,
        fun h => by have := hφinj h; simp at this⟩,
        fun h => by have := hφinj h; simp at this⟩,
        fun h => by have := hφinj h; simp at this⟩,
        fun h => by have := hφinj h; simp at this⟩,
        fun h => by have := hφinj h; simp at this⟩,
        by rw [hφadj]; decide⟩,
        by rw [hφadj]; decide⟩,
        by rw [hφadj]; decide⟩
  rw [hno] at htrue; cases htrue

/-- Count triangles (unordered 3-cliques as ordered triples `i < j < k`) in a `Finset (Fin N)`. -/
def triCount (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (S : Finset (Fin N)) : ℕ :=
  ((S ×ˢ (S ×ˢ S)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)).card

/-- Count triangles in a template `T`. -/
def BasicTemplate.triCount (T : BasicTemplate) : ℕ :=
  ((Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter (fun t : Fin T.h × Fin T.h × Fin T.h =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ T.adj t.1 t.2.1 = true ∧ T.adj t.1 t.2.2 = true ∧ T.adj t.2.1 t.2.2 = true)).card

instance decidableIsCliqueIn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (Q : Finset (Fin N)) :
    Decidable (IsCliqueIn G Q) := by
  unfold IsCliqueIn; infer_instance

/-- Unordered triangle count (size 3 subsets forming a clique) is invariant under isomorphism! -/
def triSet (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (S : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  (S.powersetCard 3).filter (fun Q => IsCliqueIn G Q)

def BasicTemplate.triSet (T : BasicTemplate) : Finset (Finset (Fin T.h)) :=
  ((Finset.univ : Finset (Fin T.h)).powersetCard 3).filter
    (fun Q => ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → T.adj i j = true)

lemma triSet_card_eq_of_copy (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {T : BasicTemplate} {H : Finset (Fin N)} (hcopy : IsInducedCopy G T H) :
    (triSet G H).card = T.triSet.card := by
  obtain ⟨f, hfinj, hfimg, hfadj⟩ := hcopy
  refine (Finset.card_bij (fun Q _ => Q.image f) ?_ ?_ ?_).symm
  · intro Q hQ
    have ⟨hQ3, hQcl⟩ := Finset.mem_filter.mp hQ
    have ⟨_, hQc⟩ := Finset.mem_powersetCard.mp hQ3
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    · rw [Finset.card_image_of_injective _ hfinj, hQc]
    · intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact (hfadj i j).mpr (hQcl i hi j hj (fun heq => huv (heq ▸ rfl)))
  · intro Q₁ _ Q₂ _ heq
    ext i
    constructor
    · intro h1
      have : f i ∈ Q₂.image f := heq ▸ Finset.mem_image_of_mem f h1
      obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.mp this
      exact hfinj hfeq ▸ hj
    · intro h2
      have : f i ∈ Q₁.image f := heq.symm ▸ Finset.mem_image_of_mem f h2
      obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.mp this
      exact hfinj hfeq ▸ hj
  · intro R hR
    have ⟨hR3, hRcl⟩ := Finset.mem_filter.mp hR
    have ⟨hRH, hRc⟩ := Finset.mem_powersetCard.mp hR3
    let Q : Finset (Fin T.h) := Finset.univ.filter (fun i => f i ∈ R)
    have hQimg : Q.image f = R := by
      ext x; simp only [Q, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hxR => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hRH hxR); exact ⟨i, hxR, rfl⟩⟩
    have hQc : Q.card = 3 := by
      rw [← Finset.card_image_of_injective Q hfinj, hQimg, hRc]
    refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQc⟩, ?_⟩, hQimg⟩
    intro i hi j hj hij
    exact (hfadj i j).mp (hRcl (f i) (Finset.mem_filter.mp hi).2 (f j) (Finset.mem_filter.mp hj).2
      (fun h => hij (hfinj h)))

/-- Any induced copy of `F_5, F_6, F_7, F_8, F_9, F_{10}` has a known exact number of triangles
(`2, 4, 6, 2, 4, 2`) — and `K_3` has `1` triangle! -/
lemma r3_template_triSet_cards :
    tmplF5.triSet.card = 2 ∧ tmplF6.triSet.card = 4 ∧ tmplF7.triSet.card = 6 ∧
    tmplF8.triSet.card = 2 ∧ tmplF9.triSet.card = 4 ∧ tmplF10.triSet.card = 2 := by
  decide

/-- Helper: check whether a template `T` has a diamond (4 vertices with 5 edges). -/
def BasicTemplate.hasDiamond (T : BasicTemplate) : Bool :=
  (List.finRange T.h).any fun a =>
    (List.finRange T.h).any fun b =>
      (List.finRange T.h).any fun c =>
        (List.finRange T.h).any fun d =>
          a ≠ b && a ≠ c && a ≠ d && b ≠ c && b ≠ d && c ≠ d &&
          T.adj a b && T.adj a c && T.adj b c && T.adj b d && T.adj c d

lemma r3_template_diamonds :
    tmplF5.hasDiamond = true ∧ tmplF6.hasDiamond = true ∧ tmplF7.hasDiamond = true ∧
    tmplF8.hasDiamond = false ∧ tmplF9.hasDiamond = true ∧ tmplF10.hasDiamond = false := by
  decide

lemma no_diamond_copy (G : SimpleGraph (Fin N))
    {T : BasicTemplate} {H : Finset (Fin N)} (hnd : T.hasDiamond = false)
    (hH : IsInducedCopy G T H) {T' : BasicTemplate} {P : Finset (Fin N)}
    (hd : T'.hasDiamond = true) (hP : IsInducedCopy G T' P) (hPH : P ⊆ H) : False := by
  obtain ⟨g, hginj, hgimg, hgadj⟩ := hH
  obtain ⟨f, hfinj, hfimg, hfadj⟩ := hP
  unfold BasicTemplate.hasDiamond at hd
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨a, b, c, d, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩, eab⟩, eac⟩, ebc⟩, ebd⟩, ecd⟩⟩ := hd
  have hpre : ∀ i : Fin T'.h, ∃ j : Fin T.h, g j = f i := fun i => by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hgimg.symm ▸ hPH (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)))
    exact ⟨j, hj⟩
  choose φ hφ using hpre
  have hφinj : Function.Injective φ := fun i₁ i₂ h => hfinj (by rw [← hφ i₁, ← hφ i₂, h])
  have hφadj : ∀ i₁ i₂, T'.adj i₁ i₂ = true → T.adj (φ i₁) (φ i₂) = true := fun i₁ i₂ h =>
    (hgadj (φ i₁) (φ i₂)).mp (by rw [hφ i₁, hφ i₂]; exact (hfadj i₁ i₂).mpr h)
  have htrue : T.hasDiamond = true := by
    unfold BasicTemplate.hasDiamond
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨φ a, φ b, φ c, φ d, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun h => hab (hφinj h), fun h => hac (hφinj h)⟩,
      fun h => had (hφinj h)⟩, fun h => hbc (hφinj h)⟩, fun h => hbd (hφinj h)⟩,
      fun h => hcd (hφinj h)⟩, hφadj _ _ eab⟩, hφadj _ _ eac⟩, hφadj _ _ ebc⟩,
      hφadj _ _ ebd⟩, hφadj _ _ ecd⟩⟩
  rw [hnd] at htrue; cases htrue

lemma sort_pairwise_lt {h : ℕ} (S : Finset (Fin h)) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := S.pairwise_sort (· ≤ ·)
  have hne : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  refine List.pairwise_iff_getElem.mpr (fun i j hi hj hij => ?_)
  exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
    (List.pairwise_iff_getElem.mp hne i j hi hj hij)

lemma card_filter_sdiff_triple_eq_countP {h : ℕ} (adj : Fin h → Fin h → Bool) (a b c i : Fin h) :
    (((Finset.univ : Finset (Fin h)) \ {a, b, c}).filter (fun j => adj i j = true)).card =
    (List.finRange h).countP (fun j => decide (j ≠ a) && decide (j ≠ b) && decide (j ≠ c) && adj i j) := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.finRange h).filter (fun j => decide (j ≠ a) && decide (j ≠ b) && decide (j ≠ c) && adj i j)).Nodup :=
    (List.nodup_finRange h).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext j
  simp [and_assoc]

private lemma template_height_ne_palette {r : ℕ} {T : BasicTemplate}
    (hT : T ∈ templatesFor r) : T.h ≠ r := by
  unfold templatesFor at hT
  split at hT
  · simp only [List.mem_singleton] at hT
    subst T
    decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp at hT

private def pentagonBlock (x : Fin 10) : Fin 5 := ⟨x.val / 2, by omega⟩

/-- No nonclique template `T ∈ templatesFor r` can be partitioned into `≥ 2` basic parts! -/
lemma template_no_proper_basic_partition (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {r : ℕ} (hr : 3 ≤ r) {T : BasicTemplate} (hTmem : T ∈ templatesFor r)
    {H : Finset (Fin N)} (hH : IsInducedCopy G T H)
    {psH : List (Finset (Fin N))} (hpw : psH.Pairwise Disjoint)
    (hcov : psH.foldr (· ∪ ·) ∅ = H) (hall : ∀ P ∈ psH, IsBasicPart G r P) :
    psH.length = 1 := by
  obtain ⟨f, hfinj, hfimg, hfadj⟩ := hH
  obtain ⟨hTr, hwf⟩ := templatesFor_wf hTmem
  have hHcard : H.card = T.h := by
    rw [← hfimg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  -- Helper: total card of `psH` equals `H.card`!
  have hsum_card : (psH.map Finset.card).sum = H.card := by
    rw [← hcov]; clear hcov hall
    induction psH with
    | nil => simp
    | cons P tl ih =>
      have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpw
      have hdisj : Disjoint P (tl.foldr (· ∪ ·) ∅) := by
        clear ih hpt hpw
        induction tl with
        | nil => simp
        | cons Q tl' ihq =>
          exact Finset.disjoint_union_right.mpr
            ⟨hph Q List.mem_cons_self, ihq (fun R hR => hph R (List.mem_cons_of_mem Q hR))⟩
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [Finset.card_union_of_disjoint hdisj, ih hpt]
  have hpos_len : 1 ≤ psH.length := by
    cases psH with
    | nil => simp at hcov; rw [← hcov] at hHcard; have := hwf.2.1; simp at hHcard; omega
    | cons _ _ => simp
  by_contra hne1
  have hge2 : 2 ≤ psH.length := by omega
  -- Every part `P ∈ psH` is a PROPER nonempty subset of `H` with `P.card % r = 0` and `r ≤ P.card < T.h`,
  -- AND `minDeg(P) ≥ r - 1` AND `minDeg(H \ P) ≥ r - 1`!
  have hpart_props : ∀ P ∈ psH, P ⊆ H ∧ r ≤ P.card ∧ P.card < T.h ∧ P.card % r = 0 ∧
      (∀ x ∈ P, r - 1 ≤ degIn G P x) ∧ (∀ x ∈ H \ P, r - 1 ≤ degIn G (H \ P) x) := by
    intro P hP
    have hPH : P ⊆ H := part_subset_of_cov hcov hP
    have ⟨hPdiv, hPpos, _⟩ := basicPart_alpha_and_div G hr (hall P hP)
    have hPge : r ≤ P.card := Nat.le_of_dvd hPpos (Nat.dvd_of_mod_eq_zero hPdiv)
    -- Since `psH.length ≥ 2`, there is another part `Q ∈ psH` disjoint from `P`, with `Q.card ≥ r`!
    have hex_other : ∃ Q ∈ psH, Q ≠ P := by
      cases hs : psH with
      | nil => simp [hs] at hge2
      | cons A tl =>
        cases tl with
        | nil => simp [hs] at hge2
        | cons B tl' =>
          have hAB : Disjoint A B := (List.pairwise_cons.mp (hs ▸ hpw)).1 B List.mem_cons_self
          have hAne : A.Nonempty := Finset.card_pos.mp (by
            have := (basicPart_alpha_and_div G hr (hall A (by rw [hs]; simp))).2.1; omega)
          have hABne : A ≠ B := fun heq => by
            obtain ⟨x, hx⟩ := hAne; exact Finset.disjoint_left.mp hAB hx (heq ▸ hx)
          by_cases hPA : P = A
          · exact ⟨B, List.mem_cons_of_mem A List.mem_cons_self, fun h => hABne (hPA.symm.trans h.symm)⟩
          · exact ⟨A, List.mem_cons_self, Ne.symm hPA⟩
    obtain ⟨Q, hQmem, hQne⟩ := hex_other
    have hPQ : Disjoint P Q := pairwise_disjoint_of_ne hpw hP hQmem (Ne.symm hQne)
    have hQpos : 1 ≤ Q.card := (basicPart_alpha_and_div G hr (hall Q hQmem)).2.1
    have hQH : Q ⊆ H := part_subset_of_cov hcov hQmem
    have hPlt : P.card < T.h := by
      have : P.card + Q.card ≤ H.card := by
        rw [← Finset.card_union_of_disjoint hPQ]
        exact Finset.card_le_card (Finset.union_subset hPH hQH)
      omega
    refine ⟨hPH, hPge, hPlt, hPdiv, basicPart_min_deg G (hall P hP), fun x hx => ?_⟩
    have ⟨hxH, hxNotP⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨R, hRmem, hxR⟩ := mem_decomp_exists_part hcov hxH
    have hRP : R ≠ P := fun heq => hxNotP (heq ▸ hxR)
    have hRdisj : Disjoint R P := pairwise_disjoint_of_ne hpw hRmem hP hRP
    have hRsub : R ⊆ H \ P := fun z hz => Finset.mem_sdiff.mpr ⟨part_subset_of_cov hcov hRmem hz, Finset.disjoint_left.mp hRdisj hz⟩
    exact le_trans (basicPart_min_deg G (hall R hRmem) x hxR) (degIn_mono G hRsub x)
  -- Helper: pull any `P ⊆ H` back to `S ⊆ Fin T.h`!
  have hpre_split : ∀ P ∈ psH, ∃ S : Finset (Fin T.h), S.image f = P ∧
      S.card = P.card ∧
      (∀ i ∈ S, r - 1 ≤ (S.filter (fun j => T.adj i j = true)).card) ∧
      (∀ i ∈ Finset.univ \ S, r - 1 ≤ ((Finset.univ \ S).filter (fun j => T.adj i j = true)).card) := by
    intro P hP
    have ⟨hPH, _, _, _, hdP, hdC⟩ := hpart_props P hP
    let S : Finset (Fin T.h) := Finset.univ.filter (fun i => f i ∈ P)
    have hSimg : S.image f = P := by
      ext x; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hxP => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hPH hxP); exact ⟨i, hxP, rfl⟩⟩
    have hCimg : (Finset.univ \ S).image f = H \ P := by
      ext x; simp only [S, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, hiNot, rfl⟩
        exact ⟨hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i), hiNot⟩
      · rintro ⟨hxH, hxNot⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hxH); exact ⟨i, hxNot, rfl⟩
    refine ⟨S, hSimg, by rw [← hSimg, Finset.card_image_of_injective _ hfinj], fun i hi => ?_, fun i hi => ?_⟩
    · have hbij : (S.filter (fun j => T.adj i j = true)).image f = nbrsIn G P (f i) := by
        ext y; simp only [Finset.mem_image, Finset.mem_filter, mem_nbrsIn]
        constructor
        · rintro ⟨j, ⟨hjS, hij⟩, rfl⟩
          exact ⟨hSimg ▸ Finset.mem_image_of_mem f hjS, (hfadj i j).mpr hij⟩
        · rintro ⟨hyP, hadj⟩
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp (hSimg.symm ▸ hyP)
          exact ⟨j, ⟨hjS, (hfadj i j).mp hadj⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ hfinj, hbij]
      exact hdP (f i) (hSimg ▸ Finset.mem_image_of_mem f hi)
    · have hbij : ((Finset.univ \ S).filter (fun j => T.adj i j = true)).image f = nbrsIn G (H \ P) (f i) := by
        ext y; simp only [Finset.mem_image, Finset.mem_filter, mem_nbrsIn]
        constructor
        · rintro ⟨j, ⟨hjC, hij⟩, rfl⟩
          exact ⟨hCimg ▸ Finset.mem_image_of_mem f hjC, (hfadj i j).mpr hij⟩
        · rintro ⟨hyC, hadj⟩
          obtain ⟨j, hjC, rfl⟩ := Finset.mem_image.mp (hCimg.symm ▸ hyC)
          exact ⟨j, ⟨hjC, (hfadj i j).mp hadj⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ hfinj, hbij]
      exact hdC (f i) (hCimg ▸ Finset.mem_image_of_mem f hi)
  -- Helper: any `r`-clique part `P ⊆ H` pulls back to an `r`-clique `S ⊆ Fin T.h`!
  have hclique_in_T : ∀ P ∈ psH, P.card = r → ∃ S : Finset (Fin T.h), S.image f = P ∧ S.card = r ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → T.adj i j = true) ∧
      (∀ i ∈ Finset.univ \ S, r - 1 ≤ ((Finset.univ \ S).filter (fun j => T.adj i j = true)).card) := by
    intro P hP hPr
    obtain ⟨S, hSimg, hSc, _, hdC⟩ := hpre_split P hP
    have hclP : IsCliqueIn G P := by
      rcases hall P hP with ⟨_, hcl⟩ | ⟨T', hT'm, g, hginj, hgimg, _⟩
      · exact hcl
      · exfalso
        have hPeq : P.card = T'.h := by rw [← hgimg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
        exact template_height_ne_palette hT'm (hPeq.symm.trans hPr)
    refine ⟨S, hSimg, by omega, fun i hi j hj hij => (hfadj i j).mp
      (hclP (f i) (hSimg ▸ Finset.mem_image_of_mem f hi) (f j) (hSimg ▸ Finset.mem_image_of_mem f hj)
        (fun h => hij (hfinj h))), hdC⟩
  -- Now dispatch by the exact template `T ∈ templatesFor r`!
  unfold templatesFor at hTmem
  split at hTmem
  · -- `r = 5`, `T = F_1` (`h = 10`): every part has size `5`, so `F_1` would contain a `K_5`!
    simp only [List.mem_singleton] at hTmem; subst hTmem
    have hHeight : tmplF1.h = 10 := rfl
    obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil psH (by cases psH <;> simp at hge2 ⊢)
    have ⟨_, hPge, hPlt, hPdiv, _, _⟩ := hpart_props P hP
    have hP5 : P.card = 5 := by omega
    obtain ⟨S, _, hS5, hScl, _⟩ := hclique_in_T P hP hP5
    -- `F_1` is `K_5`-free (`α` or pairs `{0,1},{2,3},{4,5},{6,7},{8,9}`: check 5-clique impossible via 3 vertices from 5 pairs!)
    have hnoK5 : ∀ S : Finset (Fin 10), S.card = 5 → ¬ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → tmplF1.adj i j = true) := by
      intro S hSc hcl
      obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hex_b : ∃ b ∈ S, b ≠ a := by
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS, hSc]; omega : 0 < (S.erase a).card)
        exact ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1⟩
      obtain ⟨b, hbS, hba⟩ := hex_b
      have hab : tmplF1.adj a b = true := hcl a haS b hbS hba.symm
      have hno3 : ∀ a b : Fin 10, tmplF1.adj a b = true →
          ∀ c d e : Fin 10, c ≠ d → c ≠ e → d ≠ e →
          tmplF1.adj a c = true → tmplF1.adj b c = true →
          tmplF1.adj a d = true → tmplF1.adj b d = true →
          tmplF1.adj a e = true → tmplF1.adj b e = true →
          tmplF1.adj c d = true → tmplF1.adj c e = true → tmplF1.adj d e = true → False := by
        intro a b hab c d e hcd hce hde hac hbc had hbd hae hbe hcd' hce' hde'
        let blk := pentagonBlock
        have hadj_blk : ∀ x y : Fin 10, tmplF1.adj x y = true →
            blk x = blk y ∨ (blk x).val + 1 ≡ (blk y).val [MOD 5] ∨ (blk y).val + 1 ≡ (blk x).val [MOD 5] := by
          dsimp only [blk]; decide
        have hblk_le2 : (({a, b, c, d, e} : Finset (Fin 10)).image blk).card ≤ 2 := by
          by_contra hgt
          obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ :
              ∃ u ∈ ({a, b, c, d, e} : Finset (Fin 10)),
              ∃ v ∈ ({a, b, c, d, e} : Finset (Fin 10)),
              ∃ w ∈ ({a, b, c, d, e} : Finset (Fin 10)),
                blk u ≠ blk v ∧ blk u ≠ blk w ∧ blk v ≠ blk w := by
            have h3 : 3 ≤ (({a, b, c, d, e} : Finset (Fin 10)).image blk).card := by omega
            obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (({a, b, c, d, e} : Finset (Fin 10)).image blk).card)
            obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx1]; omega : 0 < ((({a, b, c, d, e} : Finset (Fin 10)).image blk).erase x1).card)
            obtain ⟨x3, hx3⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx2, Finset.card_erase_of_mem hx1]; omega : 0 < (((({a, b, c, d, e} : Finset (Fin 10)).image blk).erase x1).erase x2).card)
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hx2)
            obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3))
            exact ⟨u, hu, v, hv, w, hw, fun h => (Finset.mem_erase.mp hx2).1 (hveq.symm.trans h.symm),
              fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx3)).1 (hweq.symm.trans h.symm),
              fun h => (Finset.mem_erase.mp hx3).1 (hweq.symm.trans (h.symm.trans hveq))⟩
          have hall_adj : ∀ x ∈ ({a, b, c, d, e} : Finset (Fin 10)), ∀ y ∈ ({a, b, c, d, e} : Finset (Fin 10)),
              blk x ≠ blk y → tmplF1.adj x y = true := by
            intro x hx y hy hne
            have hxy : x ≠ y := fun h => hne (h ▸ rfl)
            have hsym1 : ∀ p q : Fin 10, tmplF1.adj p q = tmplF1.adj q p := by decide
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
            all_goals first | exact absurd rfl hxy | assumption | (rw [hsym1]; assumption)
          have h1 := hadj_blk u v (hall_adj u hu v hv huv)
          have h2 := hadj_blk u w (hall_adj u hu w hw huw)
          have h3 := hadj_blk v w (hall_adj v hv w hw hvw)
          have hno_tri5 : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
              (i.val + 1 ≡ j.val [MOD 5] ∨ j.val + 1 ≡ i.val [MOD 5]) →
              (i.val + 1 ≡ k.val [MOD 5] ∨ k.val + 1 ≡ i.val [MOD 5]) →
              (j.val + 1 ≡ k.val [MOD 5] ∨ k.val + 1 ≡ j.val [MOD 5]) → False := by decide
          exact hno_tri5 (blk u) (blk v) (blk w) huv huw hvw (h1.resolve_left huv) (h2.resolve_left huw) (h3.resolve_left hvw)
        have hfib : ∀ k : Fin 5, (Finset.univ.filter (fun x : Fin 10 => blk x = k)).card ≤ 2 := by dsimp only [blk]; decide
        have hle4 : ({a, b, c, d, e} : Finset (Fin 10)).card ≤ 4 := by
          calc ({a, b, c, d, e} : Finset (Fin 10)).card
              = ∑ k ∈ ({a, b, c, d, e} : Finset (Fin 10)).image blk,
                  (({a, b, c, d, e} : Finset (Fin 10)).filter (fun x => blk x = k)).card :=
                Finset.card_eq_sum_card_image blk _
            _ ≤ ∑ _k ∈ ({a, b, c, d, e} : Finset (Fin 10)).image blk, 2 :=
                Finset.sum_le_sum (fun k _ => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (hfib k))
            _ = (({a, b, c, d, e} : Finset (Fin 10)).image blk).card * 2 := by simp
            _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 hblk_le2
        have hne_ab : a ≠ b := fun h => by subst h; simp at hab
        have hne_ac : a ≠ c := fun h => by subst h; simp at hac
        have hne_ad : a ≠ d := fun h => by subst h; simp at had
        have hne_ae : a ≠ e := fun h => by subst h; simp at hae
        have hne_bc : b ≠ c := fun h => by subst h; simp at hbc
        have hne_bd : b ≠ d := fun h => by subst h; simp at hbd
        have hne_be : b ≠ e := fun h => by subst h; simp at hbe
        have hcard5 : ({a, b, c, d, e} : Finset (Fin 10)).card = 5 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [*]
        omega
      have hrem3 : ((S.erase a).erase b).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbS⟩), Finset.card_erase_of_mem haS, hSc]
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc, hrem3]; omega : 0 < (((S.erase a).erase b).erase c).card)
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc, hrem3]; omega : 0 < ((((S.erase a).erase b).erase c).erase d).card)
      have hcS := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have hcb := (Finset.mem_erase.mp hc).1; have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hd1 := Finset.mem_erase.mp hd; have hdc := hd1.1
      have hdb := (Finset.mem_erase.mp hd1.2).1; have hda := (Finset.mem_erase.mp (Finset.mem_erase.mp hd1.2).2).1
      have hdS := (Finset.mem_erase.mp (Finset.mem_erase.mp hd1.2).2).2
      have he1 := Finset.mem_erase.mp he; have hed := he1.1
      have he2 := Finset.mem_erase.mp he1.2; have hec := he2.1
      have heb := (Finset.mem_erase.mp he2.2).1; have hea := (Finset.mem_erase.mp (Finset.mem_erase.mp he2.2).2).1
      have heS := (Finset.mem_erase.mp (Finset.mem_erase.mp he2.2).2).2
      exact hno3 a b hab c d e hdc.symm hec.symm hed.symm
        (hcl a haS c hcS hca.symm) (hcl b hbS c hcS hcb.symm)
        (hcl a haS d hdS hda.symm) (hcl b hbS d hdS hdb.symm)
        (hcl a haS e heS hea.symm) (hcl b hbS e heS heb.symm)
        (hcl c hcS d hdS hdc.symm) (hcl c hcS e heS hec.symm) (hcl d hdS e heS hed.symm)
    exact hnoK5 S hS5 hScl
  · -- `r = 4`: `T ∈ {F_2, F_3, F_4}`!
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem
    rcases hTmem with rfl | rfl | rfl
    · -- `F_2` (`h = 8`): every part has size `4`, so `F_2` would contain a `K_4`, impossible!
      have hHeight : tmplF2.h = 8 := rfl
      obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil psH (by cases psH <;> simp at hge2 ⊢)
      have ⟨_, hPge, hPlt, hPdiv, _, _⟩ := hpart_props P hP
      have hP4 : P.card = 4 := by omega
      obtain ⟨S, _, hS4, hScl, _⟩ := hclique_in_T P hP hP4
      have hnoK4 : ∀ a b c d : Fin 8,
          (decide (a < b) && decide (b < c) && decide (c < d) &&
          tmplF2.adj a b && tmplF2.adj a c && tmplF2.adj a d &&
          tmplF2.adj b c && tmplF2.adj b d && tmplF2.adj c d) = false := by decide
      have hsorted := sort_pairwise_lt S
      have hlen : (S.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, hS4]
      cases hs : S.sort (· ≤ ·) with
      | nil => rw [hs] at hlen; simp at hlen
      | cons a l1 => cases l1 with
        | nil => rw [hs] at hlen; simp at hlen
        | cons b l2 => cases l2 with
          | nil => rw [hs] at hlen; simp at hlen
          | cons c l3 => cases l3 with
            | nil => rw [hs] at hlen; simp at hlen
            | cons d l4 => cases l4 with
              | cons _ _ => rw [hs] at hlen; simp at hlen
              | nil =>
                rw [hs] at hsorted
                have haS : a ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                have hbS : b ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                have hcS : c ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                have hdS : d ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
                  forall_eq] at hsorted
                obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, _⟩ := hsorted
                have hbad := hnoK4 a b c d
                rw [decide_eq_true hab, decide_eq_true hbc, decide_eq_true hcd,
                    hScl a haS b hbS (ne_of_lt hab), hScl a haS c hcS (ne_of_lt hac),
                    hScl a haS d hdS (ne_of_lt had), hScl b hbS c hcS (ne_of_lt hbc),
                    hScl b hbS d hdS (ne_of_lt hbd), hScl c hcS d hdS (ne_of_lt hcd)] at hbad
                cases hbad
    · -- `F_3` (`h = 8`)
      have hHeight : tmplF3.h = 8 := rfl
      obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil psH (by cases psH <;> simp at hge2 ⊢)
      have ⟨_, hPge, hPlt, hPdiv, _, _⟩ := hpart_props P hP
      have hP4 : P.card = 4 := by omega
      obtain ⟨S, _, hS4, hScl, hdC⟩ := hclique_in_T P hP hP4
      have honly : ∀ a b c d : Fin 8,
          ((decide (a < b) && decide (b < c) && decide (c < d) &&
          tmplF3.adj a b && tmplF3.adj a c && tmplF3.adj a d &&
          tmplF3.adj b c && tmplF3.adj b d && tmplF3.adj c d) = true) →
          (decide (a = 0) && decide (b = 1) && decide (c = 2) && decide (d = 3)) = true := by decide
      have hsorted := sort_pairwise_lt S
      have hlen : (S.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, hS4]
      cases hs : S.sort (· ≤ ·) with
      | nil => rw [hs] at hlen; simp at hlen
      | cons a l1 => cases l1 with
        | nil => rw [hs] at hlen; simp at hlen
        | cons b l2 => cases l2 with
          | nil => rw [hs] at hlen; simp at hlen
          | cons c l3 => cases l3 with
            | nil => rw [hs] at hlen; simp at hlen
            | cons d l4 => cases l4 with
              | cons _ _ => rw [hs] at hlen; simp at hlen
              | nil =>
                rw [hs] at hsorted
                have haS : a ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                have hbS : b ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                have hcS : c ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                have hdS : d ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
                  forall_eq] at hsorted
                obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, _⟩ := hsorted
                have heq := honly a b c d (by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hScl a haS b hbS (ne_of_lt hab)⟩,
                    hScl a haS c hcS (ne_of_lt hac)⟩, hScl a haS d hdS (ne_of_lt had)⟩,
                    hScl b hbS c hcS (ne_of_lt hbc)⟩, hScl b hbS d hdS (ne_of_lt hbd)⟩,
                    hScl c hcS d hdS (ne_of_lt hcd)⟩)
                simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
                obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := heq
                have hSeq : S = {0, 1, 2, 3} := by
                  ext x; rw [← Finset.mem_sort (· ≤ ·), hs]; simp
                have hbad := hdC 4 (by rw [hSeq]; decide)
                rw [hSeq] at hbad; revert hbad; decide
    · -- `F_4` (`h = 12`): since parts sum to `12` and each is `4` or `8`, at least one part has size `4`!
      have hHeight : tmplF4.h = 12 := rfl
      have hex4 : ∃ P ∈ psH, P.card = 4 := by
        by_contra hno4; push Not at hno4
        have hge8 : ∀ P ∈ psH, 8 ≤ P.card := fun P hP => by
          have ⟨_, hPge, hPlt, hPdiv, _, _⟩ := hpart_props P hP
          have hne4 := hno4 P hP; omega
        have hsum_ge : 8 * psH.length ≤ (psH.map Finset.card).sum := by
          clear hsum_card hHcard hcov hpw hall hpart_props hpre_split hclique_in_T hno4 hpos_len hne1 hge2
          induction psH with
          | nil => simp
          | cons P tl ih =>
            have h1 := hge8 P List.mem_cons_self
            have h2 := ih (fun Q hQ => hge8 Q (List.mem_cons_of_mem P hQ))
            simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        rw [hsum_card, hHcard] at hsum_ge; omega
      obtain ⟨P, hP, hP4⟩ := hex4
      obtain ⟨S, _, hS4, hScl, hdC⟩ := hclique_in_T P hP hP4
      have honly : ∀ a b c d : Fin 12,
          ((decide (a < b) && decide (b < c) && decide (c < d) &&
          tmplF4.adj a b && tmplF4.adj a c && tmplF4.adj a d &&
          tmplF4.adj b c && tmplF4.adj b d && tmplF4.adj c d) = true) →
          ((decide (a = 0) && decide (b = 1) && decide (c = 2) && decide (d = 3)) ||
           (decide (a = 8) && decide (b = 9) && decide (c = 10) && decide (d = 11))) = true := by decide
      have hsorted := sort_pairwise_lt S
      have hlen : (S.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, hS4]
      cases hs : S.sort (· ≤ ·) with
      | nil => rw [hs] at hlen; simp at hlen
      | cons a l1 => cases l1 with
        | nil => rw [hs] at hlen; simp at hlen
        | cons b l2 => cases l2 with
          | nil => rw [hs] at hlen; simp at hlen
          | cons c l3 => cases l3 with
            | nil => rw [hs] at hlen; simp at hlen
            | cons d l4 => cases l4 with
              | cons _ _ => rw [hs] at hlen; simp at hlen
              | nil =>
                rw [hs] at hsorted
                have haS : a ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                have hbS : b ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                have hcS : c ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                have hdS : d ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
                simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
                  forall_eq] at hsorted
                obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, _⟩ := hsorted
                have heq := honly a b c d (by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hScl a haS b hbS (ne_of_lt hab)⟩,
                    hScl a haS c hcS (ne_of_lt hac)⟩, hScl a haS d hdS (ne_of_lt had)⟩,
                    hScl b hbS c hcS (ne_of_lt hbc)⟩, hScl b hbS d hdS (ne_of_lt hbd)⟩,
                    hScl c hcS d hdS (ne_of_lt hcd)⟩)
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at heq
                rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                · have hSeq : S = {0, 1, 2, 3} := by ext x; rw [← Finset.mem_sort (· ≤ ·), hs]; simp
                  have hbad := hdC 4 (by rw [hSeq]; decide); rw [hSeq] at hbad; revert hbad; decide
                · have hSeq : S = {8, 9, 10, 11} := by ext x; rw [← Finset.mem_sort (· ≤ ·), hs]; simp
                  have hbad := hdC 6 (by rw [hSeq]; decide); rw [hSeq] at hbad; revert hbad; decide
  · -- `r = 3`: `T ∈ {F_5, F_6, F_7, F_8, F_9, F_{10}}`!
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem
    have hK3_tri : ∀ P ∈ psH, P.card = 3 → ∃ a b c : Fin T.h, a < b ∧ b < c ∧
        T.adj a b = true ∧ T.adj a c = true ∧ T.adj b c = true ∧
        ({a, b, c} : Finset (Fin T.h)).image f = P ∧
        ∀ i ∈ (Finset.univ : Finset (Fin T.h)) \ {a, b, c},
          2 ≤ (((Finset.univ : Finset (Fin T.h)) \ {a, b, c}).filter (fun j => T.adj i j = true)).card := by
      intro P hP hP3
      obtain ⟨S, hSimg, hS3, hScl, hdC⟩ := hclique_in_T P hP hP3
      have hsorted := sort_pairwise_lt S
      have hlen : (S.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hS3]
      cases hs : S.sort (· ≤ ·) with
      | nil => rw [hs] at hlen; simp at hlen
      | cons a l1 => cases l1 with
        | nil => rw [hs] at hlen; simp at hlen
        | cons b l2 => cases l2 with
          | nil => rw [hs] at hlen; simp at hlen
          | cons c l3 => cases l3 with
            | cons _ _ => rw [hs] at hlen; simp at hlen
            | nil =>
              rw [hs] at hsorted
              have haS : a ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
              have hbS : b ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
              have hcS : c ∈ S := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ by simp)
              simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
                forall_eq] at hsorted
              obtain ⟨⟨hab, hac⟩, hbc, _⟩ := hsorted
              have hSeq : S = {a, b, c} := by ext x; rw [← Finset.mem_sort (· ≤ ·), hs]; simp
              exact ⟨a, b, c, hab, hbc, hScl a haS b hbS (ne_of_lt hab),
                hScl a haS c hcS (ne_of_lt hac), hScl b hbS c hcS (ne_of_lt hbc),
                hSeq ▸ hSimg, hSeq ▸ hdC⟩
    have h6_is_F5 : ∀ P ∈ psH, P.card = 6 → IsInducedCopy G tmplF5 P := by
      intro P hP hP6
      rcases hall P hP with ⟨h3, _⟩ | ⟨T', hT'm, g, hginj, hgimg, hgadj⟩
      · omega
      · have hPc : P.card = T'.h := by rw [← hgimg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
        simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hT'm
        rcases hT'm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨g, hginj, hgimg, hgadj⟩
        · change P.card = 9 at hPc; omega
        · change P.card = 12 at hPc; omega
        · change P.card = 9 at hPc; omega
        · change P.card = 12 at hPc; omega
        · change P.card = 12 at hPc; omega
    have h9_is_F6_or_F8 : ∀ P ∈ psH, P.card = 9 → IsInducedCopy G tmplF6 P ∨ IsInducedCopy G tmplF8 P := by
      intro P hP hP9
      rcases hall P hP with ⟨h3, _⟩ | ⟨T', hT'm, g, hginj, hgimg, hgadj⟩
      · omega
      · have hPc : P.card = T'.h := by rw [← hgimg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
        simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hT'm
        rcases hT'm with rfl | rfl | rfl | rfl | rfl | rfl
        · change P.card = 6 at hPc; omega
        · exact Or.inl ⟨g, hginj, hgimg, hgadj⟩
        · change P.card = 12 at hPc; omega
        · exact Or.inr ⟨g, hginj, hgimg, hgadj⟩
        · change P.card = 12 at hPc; omega
        · change P.card = 12 at hPc; omega
    rcases hTmem with rfl | rfl | rfl | rfl | rfl | rfl
    · -- `F_5` (`h = 6`)
      have hHeight : tmplF5.h = 6 := rfl
      obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil psH (by cases psH <;> simp at hge2 ⊢)
      have ⟨_, hPge, hPlt, hPdiv, _, _⟩ := hpart_props P hP
      have hP3 : P.card = 3 := by omega
      obtain ⟨a, b, c, hab, hbc, e1, e2, e3, _, hdC⟩ := hK3_tri P hP hP3
      have hno : ∀ a b c : Fin 6,
          (decide (a < b) && decide (b < c) && tmplF5.adj a b && tmplF5.adj a c && tmplF5.adj b c) = true →
          ((List.finRange 6).any fun i =>
            decide (i ≠ a) && decide (i ≠ b) && decide (i ≠ c) &&
            decide ((List.finRange 6).countP (fun j => decide (j ≠ a) && decide (j ≠ b) && decide (j ≠ c) && tmplF5.adj i j) < 2)) = true := by decide
      have hany := hno a b c (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨hab, hbc⟩, e1⟩, e2⟩, e3⟩)
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hany
      obtain ⟨i, ⟨⟨⟨hia, hib⟩, hic⟩, hlt⟩⟩ := hany
      have hi : i ∈ (Finset.univ : Finset (Fin 6)) \ {a, b, c} := by simp [hia, hib, hic]
      have hge := hdC i hi
      rw [card_filter_sdiff_triple_eq_countP] at hge
      exact (Nat.not_lt_of_ge hge) hlt
    · -- `F_6` (`h = 9`)
      have hHeight : tmplF6.h = 9 := rfl
      have hex3 : ∃ P ∈ psH, P.card = 3 := by
        by_contra hno3; push Not at hno3
        have hge6 : ∀ P ∈ psH, 6 ≤ P.card := fun P hP => by
          have ⟨_, hPge, hPlt, hPdiv, _, _⟩ := hpart_props P hP
          have hne3 := hno3 P hP; omega
        have hsum_ge : 6 * psH.length ≤ (psH.map Finset.card).sum := by
          clear hsum_card hHcard hcov hpw hall hpart_props hpre_split hclique_in_T hno3 hK3_tri h6_is_F5 h9_is_F6_or_F8 hpos_len hne1 hge2
          induction psH with
          | nil => simp
          | cons P tl ih =>
            have h1 := hge6 P List.mem_cons_self
            have h2 := ih (fun Q hQ => hge6 Q (List.mem_cons_of_mem P hQ))
            simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        rw [hsum_card, hHcard] at hsum_ge; omega
      obtain ⟨P, hP, hP3⟩ := hex3
      obtain ⟨a, b, c, hab, hbc, e1, e2, e3, _, hdC⟩ := hK3_tri P hP hP3
      have hno : ∀ a b c : Fin 9,
          (decide (a < b) && decide (b < c) && tmplF6.adj a b && tmplF6.adj a c && tmplF6.adj b c) = true →
          ((List.finRange 9).any fun i =>
            decide (i ≠ a) && decide (i ≠ b) && decide (i ≠ c) &&
            decide ((List.finRange 9).countP (fun j => decide (j ≠ a) && decide (j ≠ b) && decide (j ≠ c) && tmplF6.adj i j) < 2)) = true := by decide
      have hany := hno a b c (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨hab, hbc⟩, e1⟩, e2⟩, e3⟩)
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hany
      obtain ⟨i, ⟨⟨⟨hia, hib⟩, hic⟩, hlt⟩⟩ := hany
      have hi : i ∈ (Finset.univ : Finset (Fin 9)) \ {a, b, c} := by simp [hia, hib, hic]
      have hge := hdC i hi
      rw [card_filter_sdiff_triple_eq_countP] at hge
      exact (Nat.not_lt_of_ge hge) hlt
    · -- `F_7` (`h = 12`)
      have hHeight : tmplF7.h = 12 := rfl
      have hex3 : ∃ P ∈ psH, P.card = 3 := by
        by_contra hno3; push Not at hno3
        have hge9 : ∀ P ∈ psH, 9 ≤ P.card := fun P hP => by
          have ⟨hPH, hPge, hPlt, hPdiv, _, _⟩ := hpart_props P hP
          have hne3 := hno3 P hP
          have hne6 : P.card ≠ 6 := fun h6 =>
            no_induced_F5_of_hasF5Sub_false G no_F5_in_r3_larger.2.1 ⟨f, hfinj, hfimg, hfadj⟩ (h6_is_F5 P hP h6) hPH
          omega
        have hsum_ge : 9 * psH.length ≤ (psH.map Finset.card).sum := by
          clear hsum_card hHcard hcov hpw hall hpart_props hpre_split hclique_in_T hno3 hK3_tri h6_is_F5 h9_is_F6_or_F8 hpos_len hne1 hge2
          induction psH with
          | nil => simp
          | cons P tl ih =>
            have h1 := hge9 P List.mem_cons_self
            have h2 := ih (fun Q hQ => hge9 Q (List.mem_cons_of_mem P hQ))
            simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        rw [hsum_card, hHcard] at hsum_ge; omega
      obtain ⟨P, hP, hP3⟩ := hex3
      obtain ⟨a, b, c, hab, hbc, e1, e2, e3, _, hdC⟩ := hK3_tri P hP hP3
      have hno : ∀ a b c : Fin 12,
          (decide (a < b) && decide (b < c) && tmplF7.adj a b && tmplF7.adj a c && tmplF7.adj b c) = true →
          ((List.finRange 12).any fun i =>
            decide (i ≠ a) && decide (i ≠ b) && decide (i ≠ c) &&
            decide ((List.finRange 12).countP (fun j => decide (j ≠ a) && decide (j ≠ b) && decide (j ≠ c) && tmplF7.adj i j) < 2)) = true := by decide
      have hany := hno a b c (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨hab, hbc⟩, e1⟩, e2⟩, e3⟩)
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hany
      obtain ⟨i, ⟨⟨⟨hia, hib⟩, hic⟩, hlt⟩⟩ := hany
      have hi : i ∈ (Finset.univ : Finset (Fin 12)) \ {a, b, c} := by simp [hia, hib, hic]
      have hge := hdC i hi
      rw [card_filter_sdiff_triple_eq_countP] at hge
      exact (Nat.not_lt_of_ge hge) hlt
    · -- `F_8` (`h = 9`)
      have hHeight : tmplF8.h = 9 := rfl
      have hall3 : ∀ P ∈ psH, P.card = 3 := fun P hP => by
        have ⟨hPH, hPge, hPlt, hPdiv, _, _⟩ := hpart_props P hP
        have hne6 : P.card ≠ 6 := fun h6 =>
          no_induced_F5_of_hasF5Sub_false G no_F5_in_r3_larger.2.2.1 ⟨f, hfinj, hfimg, hfadj⟩ (h6_is_F5 P hP h6) hPH
        omega
      have hlen3 : psH.length = 3 := by
        have hsum3 : (psH.map Finset.card).sum = 3 * psH.length := by
          clear hsum_card hHcard hcov hpw hall hpart_props hpre_split hclique_in_T hK3_tri h6_is_F5 h9_is_F6_or_F8 hpos_len hne1 hge2
          induction psH with
          | nil => simp
          | cons P tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            rw [hall3 P List.mem_cons_self, ih (fun Q hQ => hall3 Q (List.mem_cons_of_mem P hQ))]; omega
        rw [hsum_card, hHcard] at hsum3; omega
      have hsub_tri : psH.toFinset ⊆ triSet G H := by
        intro P hP
        have hPm := List.mem_toFinset.mp hP
        have hP3 := hall3 P hPm
        have hcl : IsCliqueIn G P := by
          rcases hall P hPm with ⟨_, hc⟩ | ⟨T', hT'm, g, hginj, hgimg, _⟩
          · exact hc
          · exfalso; have hPc : P.card = T'.h := by rw [← hgimg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
            exact template_height_ne_palette hT'm (hPc.symm.trans hP3)
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨part_subset_of_cov hcov hPm, hP3⟩, hcl⟩
      have hnd_psH : psH.Nodup := by
        clear hsum_card hHcard hcov hpart_props hpre_split hclique_in_T hK3_tri h6_is_F5 h9_is_F6_or_F8 hlen3 hsub_tri hpos_len hne1 hge2
        induction psH with
        | nil => exact List.nodup_nil
        | cons P tl ih =>
          have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpw
          refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hpt (fun Q hQ => hall Q (List.mem_cons_of_mem P hQ)) (fun Q hQ => hall3 Q (List.mem_cons_of_mem P hQ))⟩
          have hdisj : Disjoint P P := hph P hmem
          have hP3 := hall3 P List.mem_cons_self
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
          exact Finset.disjoint_left.mp hdisj hx hx
      have hle_tri := Finset.card_le_card hsub_tri
      rw [triSet_card_eq_of_copy G ⟨f, hfinj, hfimg, hfadj⟩, r3_template_triSet_cards.2.2.2.1] at hle_tri
      rw [List.toFinset_card_of_nodup hnd_psH, hlen3] at hle_tri; omega
    · -- `F_9` (`h = 12`)
      have hHeight : tmplF9.h = 12 := rfl
      have hno6 : ∀ P ∈ psH, P.card ≠ 6 := fun P hP h6 =>
        no_induced_F5_of_hasF5Sub_false G no_F5_in_r3_larger.2.2.2.1 ⟨f, hfinj, hfimg, hfadj⟩ (h6_is_F5 P hP h6) (hpart_props P hP).1
      have hK3_only : ∀ P ∈ psH, P.card = 3 →
          ({0, 1, 2} : Finset (Fin 12)).image f = P ∨ ({3, 4, 5} : Finset (Fin 12)).image f = P := by
        intro P hP hP3
        obtain ⟨a, b, c, hab, hbc, e1, e2, e3, himg, hdC⟩ := hK3_tri P hP hP3
        have honly : ∀ a b c : Fin 12,
            (decide (a < b) && decide (b < c) && tmplF9.adj a b && tmplF9.adj a c && tmplF9.adj b c &&
              (List.finRange 12).all (fun i =>
                !(decide (i ≠ a) && decide (i ≠ b) && decide (i ≠ c)) ||
                decide (2 ≤ (List.finRange 12).countP (fun j => decide (j ≠ a) && decide (j ≠ b) && decide (j ≠ c) && tmplF9.adj i j)))) = true →
            ((decide (a = 0) && decide (b = 1) && decide (c = 2)) ||
             (decide (a = 3) && decide (b = 4) && decide (c = 5))) = true := by decide
        have hres := honly a b c (by
          refine (Bool.and_eq_true _ _).mpr ⟨?_, List.all_eq_true.mpr (fun i _ => ?_)⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨hab, hbc⟩, e1⟩, e2⟩, e3⟩
          · apply (Bool.or_eq_true _ _).mpr
            by_cases hi : i ≠ a ∧ i ≠ b ∧ i ≠ c
            · right
              have him : i ∈ (Finset.univ : Finset (Fin 12)) \ {a, b, c} := by
                simp [hi.1, hi.2.1, hi.2.2]
              have hge := hdC i him
              rw [card_filter_sdiff_triple_eq_countP] at hge
              exact decide_eq_true hge
            · left
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
              tauto)
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hres
        rcases hres with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
        · exact Or.inl himg
        · exact Or.inr himg
      by_cases hex9 : ∃ Q ∈ psH, Q.card = 9
      · obtain ⟨Q, hQ, hQ9⟩ := hex9
        have hex3 : ∃ P ∈ psH, P.card = 3 ∧ Q = H \ P := by
          have hexP : ∃ P ∈ psH, P ≠ Q := by
            cases hs : psH with
            | nil => simp [hs] at hge2
            | cons A tl => cases tl with
              | nil => simp [hs] at hge2
              | cons B _ =>
                have hAB : Disjoint A B := (List.pairwise_cons.mp (hs ▸ hpw)).1 B List.mem_cons_self
                have hAne : A.Nonempty := Finset.card_pos.mp (by have := (hpart_props A (by rw [hs]; simp)).2.1; omega)
                have hABne : A ≠ B := fun h => by obtain ⟨x, hx⟩ := hAne; exact Finset.disjoint_left.mp hAB hx (h ▸ hx)
                by_cases hQA : Q = A
                · exact ⟨B, List.mem_cons_of_mem A List.mem_cons_self, fun h => hABne (hQA.symm.trans h.symm)⟩
                · exact ⟨A, List.mem_cons_self, Ne.symm hQA⟩
          obtain ⟨P, hP, hPQne⟩ := hexP
          have hPQdisj : Disjoint P Q := pairwise_disjoint_of_ne hpw hP hQ hPQne
          have hPsub : P ⊆ H \ Q := fun x hx => Finset.mem_sdiff.mpr ⟨(hpart_props P hP).1 hx, Finset.disjoint_left.mp hPQdisj hx⟩
          have hPcard3 : P.card = 3 := by
            have hle := Finset.card_le_card hPsub
            rw [Finset.card_sdiff_of_subset (hpart_props Q hQ).1, hHcard, hQ9] at hle
            have := (hpart_props P hP).2.1; omega
          have hQsub : Q ⊆ H \ P := fun x hx => Finset.mem_sdiff.mpr ⟨(hpart_props Q hQ).1 hx, Finset.disjoint_right.mp hPQdisj hx⟩
          have hQeq : Q = H \ P := Finset.eq_of_subset_of_card_le hQsub (by
            rw [Finset.card_sdiff_of_subset (hpart_props P hP).1, hHcard, hPcard3, hQ9]
            decide)
          exact ⟨P, hP, hPcard3, hQeq⟩
        obtain ⟨P, hP, hP3, hQeq⟩ := hex3
        -- Compute `(triSet G Q).card = 3` (since `Q = (univ \ {0,1,2}).image f` or `(univ \ {3,4,5}).image f`)!
        have hQtri : (triSet G Q).card = 3 := by
          have hcalc : ∀ K0 : Finset (Fin 12), K0.image f = P →
              (triSet G (H \ P)).card =
              (((Finset.univ \ K0).powersetCard 3).filter (fun R => ∀ i ∈ R, ∀ j ∈ R, i ≠ j → tmplF9.adj i j = true)).card := by
            intro K0 hK0
            have hHPimg : (Finset.univ \ K0).image f = H \ P := by
              ext x; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hiNot, rfl⟩
                exact ⟨hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i), fun hP' => by
                  obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.mp (hK0.symm ▸ hP'); exact hiNot (hfinj hfeq ▸ hj)⟩
              · rintro ⟨hxH, hxNot⟩
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hxH)
                exact ⟨i, fun hiK => hxNot (hK0 ▸ Finset.mem_image_of_mem f hiK), rfl⟩
            refine (Finset.card_bij (fun R _ => R.image f) ?_ ?_ ?_).symm
            · intro R hR
              have ⟨hR3, hRcl⟩ := Finset.mem_filter.mp hR
              have ⟨hRK, hRc⟩ := Finset.mem_powersetCard.mp hR3
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact hHPimg ▸ Finset.mem_image_of_mem f (hRK hi),
                by rw [Finset.card_image_of_injective _ hfinj, hRc]⟩, fun u hu v hv huv => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
                exact (hfadj i j).mpr (hRcl i hi j hj (fun h => huv (h ▸ rfl)))⟩
            · intro R₁ _ R₂ _ heq; ext i
              exact ⟨fun h1 => by obtain ⟨j, hj, h⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem f h1); exact hfinj h ▸ hj,
                     fun h2 => by obtain ⟨j, hj, h⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem f h2); exact hfinj h ▸ hj⟩
            · intro U hU
              have ⟨hU3, hUcl⟩ := Finset.mem_filter.mp hU
              have ⟨hUHP, hUc⟩ := Finset.mem_powersetCard.mp hU3
              let R : Finset (Fin 12) := (Finset.univ \ K0).filter (fun i => f i ∈ U)
              have hRimg : R.image f = U := by
                ext x; simp only [R, Finset.mem_image, Finset.mem_filter]
                exact ⟨fun ⟨i, ⟨_, hi⟩, h⟩ => h ▸ hi, fun hxU => by
                  obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp (hHPimg.symm ▸ hUHP hxU); exact ⟨i, ⟨hiC, hxU⟩, rfl⟩⟩
              refine ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
                by rw [← Finset.card_image_of_injective R hfinj, hRimg, hUc]⟩, fun i hi j hj hij =>
                (hfadj i j).mp (hUcl (f i) (Finset.mem_filter.mp hi).2 (f j) (Finset.mem_filter.mp hj).2 (fun h => hij (hfinj h)))⟩, hRimg⟩
          rw [hQeq]
          rcases hK3_only P hP hP3 with h1 | h2
          · rw [hcalc {0, 1, 2} h1]; decide
          · rw [hcalc {3, 4, 5} h2]; decide
        rcases h9_is_F6_or_F8 Q hQ hQ9 with hF6 | hF8
        · rw [triSet_card_eq_of_copy G hF6, r3_template_triSet_cards.2.1] at hQtri; omega
        · rw [triSet_card_eq_of_copy G hF8, r3_template_triSet_cards.2.2.2.1] at hQtri; omega
      · -- No part of size `9` and no part of size `6` ⇒ ALL parts have size `3` (`4` disjoint parts, only `2` choices `{0,1,2},{3,4,5}`)!
        push Not at hex9
        have hall3 : ∀ P ∈ psH, P.card = 3 := fun P hP => by
          have ⟨_, hPge, hPlt, hPdiv, _, _⟩ := hpart_props P hP
          have h6 := hno6 P hP; have h9 := hex9 P hP; omega
        have hlen4 : psH.length = 4 := by
          have hsum3 : (psH.map Finset.card).sum = 3 * psH.length := by
            clear hsum_card hHcard hcov hpw hall hpart_props hpre_split hclique_in_T hK3_tri h6_is_F5 h9_is_F6_or_F8 hno6 hK3_only hex9 hpos_len hne1 hge2
            induction psH with
            | nil => simp
            | cons P tl ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              rw [hall3 P List.mem_cons_self, ih (fun Q hQ => hall3 Q (List.mem_cons_of_mem P hQ))]; omega
          rw [hsum_card, hHcard] at hsum3; omega
        cases hs : psH with
        | nil => simp [hs] at hlen4
        | cons P1 tl1 => cases tl1 with
          | nil => simp [hs] at hlen4
          | cons P2 tl2 => cases tl2 with
            | nil => simp [hs] at hlen4
            | cons P3 _ =>
              have hpw' := hs ▸ hpw
              have h12 : Disjoint P1 P2 := (List.pairwise_cons.mp hpw').1 P2 List.mem_cons_self
              have h13 : Disjoint P1 P3 := (List.pairwise_cons.mp hpw').1 P3 (List.mem_cons_of_mem P2 List.mem_cons_self)
              have h23 : Disjoint P2 P3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).1 P3 List.mem_cons_self
              have hne12 : P1 ≠ P2 := fun h => by
                obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hall3 P1 (hs ▸ by simp)]; omega : 0 < P1.card)
                exact Finset.disjoint_left.mp h12 hx (h ▸ hx)
              have hne13 : P1 ≠ P3 := fun h => by
                obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hall3 P1 (hs ▸ by simp)]; omega : 0 < P1.card)
                exact Finset.disjoint_left.mp h13 hx (h ▸ hx)
              have hne23 : P2 ≠ P3 := fun h => by
                obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hall3 P2 (hs ▸ by simp)]; omega : 0 < P2.card)
                exact Finset.disjoint_left.mp h23 hx (h ▸ hx)
              have c1 := hK3_only P1 (hs ▸ by simp) (hall3 P1 (hs ▸ by simp))
              have c2 := hK3_only P2 (hs ▸ by simp) (hall3 P2 (hs ▸ by simp))
              have c3 := hK3_only P3 (hs ▸ by simp) (hall3 P3 (hs ▸ by simp))
              rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3
              all_goals first | exact hne12 (h1.symm.trans h2) | exact hne13 (h1.symm.trans h3) | exact hne23 (h2.symm.trans h3)
    · -- `F_{10}` (`h = 12`): NO diamond (`r3_template_diamonds.2.2.2.2.2`), so NO `F_5` and NO `F_6`!
      -- Thus every part in `psH` is either `K_3` (size 3, 1 triangle) or `F_8` (size 9, 2 triangles)!
      -- Wait: since `F_{10}` has ONLY `2` triangles (`r3_template_triSet_cards.2.2.2.2.2`),
      -- and EVERY part in `psH` contributes `≥ 1` triangle (`K_3` has `1`, `F_8` has `2`),
      -- the sum of triangles across `psH` is `≥ 1 + 2 = 3 > 2` (if `3 + 9`) or `≥ 4 > 2` (if `3 + 3 + 3 + 3`)!
      have hHeight : tmplF10.h = 12 := rfl
      have htri_part : ∀ P ∈ psH, (P.card = 3 ∧ 1 ≤ (triSet G P).card) ∨ (P.card = 9 ∧ 2 ≤ (triSet G P).card) := by
        intro P hP
        have ⟨hPH, hPge, hPlt, hPdiv, _, _⟩ := hpart_props P hP
        have hne6 : P.card ≠ 6 := fun h6 =>
          no_diamond_copy G r3_template_diamonds.2.2.2.2.2 ⟨f, hfinj, hfimg, hfadj⟩
            r3_template_diamonds.1 (h6_is_F5 P hP h6) hPH
        have hcases : P.card = 3 ∨ P.card = 9 := by omega
        rcases hcases with h3 | h9
        · left; refine ⟨h3, ?_⟩
          have hcl : IsCliqueIn G P := by
            rcases hall P hP with ⟨_, hc⟩ | ⟨T', hT'm, g, hginj, hgimg, _⟩
            · exact hc
            · exfalso; have hPc : P.card = T'.h := by rw [← hgimg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
              exact template_height_ne_palette hT'm (hPc.symm.trans h3)
          exact Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Subset.refl P, h3⟩, hcl⟩⟩
        · right; refine ⟨h9, ?_⟩
          rcases h9_is_F6_or_F8 P hP h9 with hF6 | hF8
          · exact False.elim (no_diamond_copy G r3_template_diamonds.2.2.2.2.2 ⟨f, hfinj, hfimg, hfadj⟩
              r3_template_diamonds.2.1 hF6 hPH)
          · rw [triSet_card_eq_of_copy G hF8, r3_template_triSet_cards.2.2.2.1]
      -- Disjoint parts have disjoint `triSet`s, all contained in `triSet G H`!
      have htri_sum_le : (psH.map (fun P => (triSet G P).card)).sum ≤ (triSet G H).card := by
        suffices ∀ ls : List (Finset (Fin N)), ls.Pairwise Disjoint → (∀ P ∈ ls, P ⊆ H) →
            (ls.map (fun P => (triSet G P).card)).sum ≤ (triSet G (ls.foldr (· ∪ ·) ∅)).card by
          have := this psH hpw (fun P hP => (hpart_props P hP).1); rwa [hcov] at this
        intro ls; induction ls with
        | nil => intro _ _; simp
        | cons P tl ih =>
          intro hpl hsub
          have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
          have hrec := ih hpt (fun Q hQ => hsub Q (List.mem_cons_of_mem P hQ))
          have hPdisj : Disjoint P (tl.foldr (· ∪ ·) ∅) := by
            clear hrec ih hsub hpt hpl
            induction tl with
            | nil => simp
            | cons Q tl' ihq =>
              exact Finset.disjoint_union_right.mpr
                ⟨hph Q List.mem_cons_self, ihq (fun R hR => hph R (List.mem_cons_of_mem Q hR))⟩
          have hdisj_tri : Disjoint (triSet G P) (triSet G (tl.foldr (· ∪ ·) ∅)) := by
            refine Finset.disjoint_left.mpr (fun R hR1 hR2 => ?_)
            have ⟨hRP, hR3⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR1).1
            have ⟨hRtl, _⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR2).1
            obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
            exact Finset.disjoint_left.mp hPdisj (hRP hxR) (hRtl hxR)
          have hsub_u : triSet G P ∪ triSet G (tl.foldr (· ∪ ·) ∅) ⊆ triSet G (P ∪ tl.foldr (· ∪ ·) ∅) := by
            refine Finset.union_subset ?_ ?_
            · intro R hR; have ⟨hR1, hR2⟩ := Finset.mem_filter.mp hR; have ⟨hRP, hRc⟩ := Finset.mem_powersetCard.mp hR1
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Subset.trans hRP Finset.subset_union_left, hRc⟩, hR2⟩
            · intro R hR; have ⟨hR1, hR2⟩ := Finset.mem_filter.mp hR; have ⟨hRtl, hRc⟩ := Finset.mem_powersetCard.mp hR1
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Subset.trans hRtl Finset.subset_union_right, hRc⟩, hR2⟩
          simp only [List.map_cons, List.sum_cons, List.foldr_cons]
          have hle := Finset.card_le_card hsub_u
          rw [Finset.card_union_of_disjoint hdisj_tri] at hle; omega
      -- Now `3 * (psH.map triSet.card).sum + 3 ≤ (psH.map card).sum`? Wait:
      -- `K_3`: `card = 3`, `tri ≥ 1`; `F_8`: `card = 9`, `tri ≥ 2` → in BOTH cases, if `∑ card = 12` and `length ≥ 2`, `∑ tri ≥ 3`!
      have hge3_tri : 3 ≤ (psH.map (fun P => (triSet G P).card)).sum := by
        cases hs : psH with
        | nil => simp [hs] at hge2
        | cons P1 tl1 => cases tl1 with
          | nil => simp [hs] at hge2
          | cons P2 tl2 =>
            cases tl2 with
            | nil =>
              have hsum12 : P1.card + P2.card = 12 := by
                have := hsum_card; rw [hs, hHcard] at this; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
              rcases htri_part P1 (hs ▸ by simp) with ⟨h1c, h1t⟩ | ⟨h1c, h1t⟩ <;>
                rcases htri_part P2 (hs ▸ by simp) with ⟨h2c, h2t⟩ | ⟨h2c, h2t⟩ <;>
                (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
            | cons P3 tl3 =>
              have h1 : 1 ≤ (triSet G P1).card := by rcases htri_part P1 (hs ▸ by simp) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
              have h2 : 1 ≤ (triSet G P2).card := by rcases htri_part P2 (hs ▸ by simp) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
              have h3 : 1 ≤ (triSet G P3).card := by rcases htri_part P3 (hs ▸ by simp) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
              simp only [List.map_cons, List.sum_cons]; omega
      rw [triSet_card_eq_of_copy G ⟨f, hfinj, hfimg, hfadj⟩, r3_template_triSet_cards.2.2.2.2.2] at htri_sum_le
      omega
  · simp at hTmem

/-- **KK10 Lemma 8 (Part 2 — Nonclique Templates)**: In a graph `G[V]` with `Δ ≤ r` (`r ≥ 3`)
admitting a basic decomposition `ps`, EVERY induced copy `H ⊆ V` of a nonclique template
`T ∈ templatesFor r` is an ENTIRE part `P ∈ ps`! -/
theorem nonclique_is_whole_part (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V H : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hDeg : ∀ v ∈ V, degIn G V v ≤ r)
    {ps : List (Finset (Fin N))} (hpw : ps.Pairwise Disjoint)
    (hcov : ps.foldr (· ∪ ·) ∅ = V) (hall : ∀ P ∈ ps, IsBasicPart G r P)
    {T : BasicTemplate} (hTmem : T ∈ templatesFor r)
    (hHV : H ⊆ V) (hH : IsInducedCopy G T H) :
    ∃ P ∈ ps, H = P := by
  obtain ⟨hTr, hwf⟩ := templatesFor_wf hTmem
  -- Helper for the general case `T.cap < edgeConn(r)`: NO part `P ∈ ps` is split by `H`!
  have hno_split_case : T.cap < (if r = 3 then 2 else if r = 4 then 3 else 1) → ∃ P ∈ ps, H = P := by
    intro hcap_lt
    have hcut_le : (ps.map (fun P => cutIn G (H ∩ P) (P \ H))).sum ≤ T.cap := by
      have h1 := sum_parts_cutIn_le G (H := H) hpw hcov
      have h2 := cutIn_le_cap G hHV hDeg
      have h3 := isInducedCopy_cap_eq G hH
      rw [← hTr] at h2
      omega
    -- Therefore EVERY `P ∈ ps` satisfies `P ⊆ H ∨ Disjoint P H`!
    have hnosplit : ∀ P ∈ ps, P ⊆ H ∨ Disjoint P H := by
      intro P hP
      by_cases h1 : (H ∩ P).Nonempty
      · by_cases h2 : (P \ H).Nonempty
        · exfalso
          have hPcut := basicPart_cut_ge G hr (hall P hP) Finset.inter_subset_right h1
            (by
              obtain ⟨x, hx⟩ := h2; have ⟨hxP, hxNH⟩ := Finset.mem_sdiff.mp hx
              exact ⟨x, Finset.mem_sdiff.mpr ⟨hxP, fun hm => hxNH (Finset.mem_inter.mp hm).1⟩⟩)
          have hPdiff : P \ (H ∩ P) = P \ H := by ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
          rw [hPdiff] at hPcut
          have hle_sum : cutIn G (H ∩ P) (P \ H) ≤ (ps.map (fun Q => cutIn G (H ∩ Q) (Q \ H))).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨P, hP, rfl⟩)
          omega
        · left; intro x hxP; by_contra hxNH
          exact h2 ⟨x, Finset.mem_sdiff.mpr ⟨hxP, hxNH⟩⟩
      · right; exact Finset.disjoint_right.mpr (fun x hxH hxP => h1 ⟨x, Finset.mem_inter.mpr ⟨hxH, hxP⟩⟩)
    let psH := ps.filter (fun P => decide (P ⊆ H))
    have hpwH : psH.Pairwise Disjoint := hpw.filter _
    have hallH : ∀ P ∈ psH, IsBasicPart G r P := fun P hP => hall P (List.mem_of_mem_filter hP)
    have hcovH : psH.foldr (· ∪ ·) ∅ = H := by
      ext x; constructor
      · intro hx
        obtain ⟨P, hP, hxP⟩ := mem_decomp_exists_part rfl hx
        exact of_decide_eq_true (List.mem_filter.mp hP).2 hxP
      · intro hxH
        obtain ⟨P, hP, hxP⟩ := mem_decomp_exists_part hcov (hHV hxH)
        have hPH : P ⊆ H := (hnosplit P hP).resolve_right (fun hd => Finset.disjoint_left.mp hd hxP hxH)
        have hPmemH : P ∈ psH := List.mem_filter.mpr ⟨hP, decide_eq_true hPH⟩
        exact part_subset_of_cov rfl hPmemH hxP
    have hlen1 := template_no_proper_basic_partition G hr hTmem hH hpwH hcovH hallH
    cases hpsH : psH with
    | nil => rw [hpsH] at hlen1; simp at hlen1
    | cons P tl =>
      cases tl with
      | cons _ _ => rw [hpsH] at hlen1; simp at hlen1
      | nil =>
        have hPmem : P ∈ ps := List.mem_of_mem_filter (hpsH ▸ List.mem_cons_self)
        have hHeq : H = P := by rw [← hcovH, hpsH]; simp
        exact ⟨P, hPmem, hHeq⟩
  -- Check `T.cap`: for EVERY template EXCEPT `F_5`, `T.cap < edgeConn(r)`!
  unfold templatesFor at hTmem
  split at hTmem
  · simp only [List.mem_singleton] at hTmem; subst hTmem
    exact hno_split_case (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem
    rcases hTmem with rfl | rfl | rfl
    · exact hno_split_case (by decide)
    · exact hno_split_case (by decide)
    · exact hno_split_case (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem
    rcases hTmem with rfl | rfl | rfl | rfl | rfl | rfl
    · -- Special case: `r = 3`, `T = tmplF5` (`h = 6`, `cap = 2`)!
      obtain ⟨f, hfinj, hfimg, hfadj⟩ := hH
      let T1 : Finset (Fin N) := {f 0, f 1, f 2}
      let T2 : Finset (Fin N) := {f 1, f 2, f 3}
      let D0 : Finset (Fin N) := {f 0, f 1, f 2, f 3}
      have hfne : ∀ i j : Fin 6, i ≠ j → f i ≠ f j := fun i j hij h => hij (hfinj h)
      have hfV : ∀ i : Fin 6, f i ∈ V := fun i => hHV (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      have hT1_sub : T1 ⊆ V := fun x hx => by
        simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact hfV _
      have hT2_sub : T2 ⊆ V := fun x hx => by
        simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact hfV _
      have hT1_card : T1.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hfne 1 2 (by decide)]
        · simp [hfne 0 1 (by decide), hfne 0 2 (by decide)]
      have hT2_card : T2.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hfne 2 3 (by decide)]
        · simp [hfne 1 2 (by decide), hfne 1 3 (by decide)]
      have hT1_cl : IsCliqueIn G T1 := by
        intro u hu v hv huv
        simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals first | exact absurd rfl huv | exact (hfadj _ _).mpr (by decide)
      have hT2_cl : IsCliqueIn G T2 := by
        intro u hu v hv huv
        simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals first | exact absurd rfl huv | exact (hfadj _ _).mpr (by decide)
      obtain ⟨P, hPmem, hT1P⟩ := clique_in_single_part G hr hDeg hpw hcov hall hT1_sub hT1_card hT1_cl
      obtain ⟨P2, hP2mem, hT2P2⟩ := clique_in_single_part G hr hDeg hpw hcov hall hT2_sub hT2_card hT2_cl
      have hPP2 : P = P2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw hPmem hP2mem hne)
          (hT1P (by simp [T1] : f 1 ∈ T1)) (hT2P2 (by simp [T2] : f 1 ∈ T2))
      subst hPP2
      have hD0P : D0 ⊆ P := fun x hx => by
        simp only [D0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hT1P (by simp [T1])
        · exact hT1P (by simp [T1])
        · exact hT1P (by simp [T1])
        · exact hT2P2 (by simp [T2])
      have hD0card : D0.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hfne 2 3 (by decide)]
        · simp [hfne 1 2 (by decide), hfne 1 3 (by decide)]
        · simp [hfne 0 1 (by decide), hfne 0 2 (by decide), hfne 0 3 (by decide)]
      have ⟨hPdiv, _, _⟩ := basicPart_alpha_and_div G hr (hall P hPmem)
      have hPge6 : 6 ≤ P.card := by
        have := Finset.card_le_card hD0P; omega
      have hPD0_ne : (P \ D0).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hD0P]; omega)
      have hD0_cut : 2 ≤ cutIn G D0 (P \ D0) := by
        have := basicPart_cut_ge G hr (hall P hPmem) hD0P ⟨f 0, by simp [D0]⟩ hPD0_ne
        simpa using this
      -- Inside `V`, the ONLY neighbors of `f 0, f 1, f 2, f 3` outside `D0` are `f 4` (for `f 0`) and `f 5` (for `f 3`)!
      have hnbr0 : nbrsIn G V (f 0) = {f 1, f 2, f 4} := by
        have hsub : ({f 1, f 2, f 4} : Finset (Fin N)) ⊆ nbrsIn G V (f 0) := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact (mem_nbrsIn G).mpr ⟨hfV _, (hfadj _ _).mpr (by decide)⟩
        have hc3 : ({f 1, f 2, f 4} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hfne 2 4 (by decide)]
          · simp [hfne 1 2 (by decide), hfne 1 4 (by decide)]
        exact (Finset.eq_of_subset_of_card_le hsub (by have := hDeg (f 0) (hfV 0); unfold degIn at this; omega)).symm
      have hnbr1 : nbrsIn G V (f 1) = {f 0, f 2, f 3} := by
        have hsub : ({f 0, f 2, f 3} : Finset (Fin N)) ⊆ nbrsIn G V (f 1) := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact (mem_nbrsIn G).mpr ⟨hfV _, (hfadj _ _).mpr (by decide)⟩
        have hc3 : ({f 0, f 2, f 3} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hfne 2 3 (by decide)]
          · simp [hfne 0 2 (by decide), hfne 0 3 (by decide)]
        exact (Finset.eq_of_subset_of_card_le hsub (by have := hDeg (f 1) (hfV 1); unfold degIn at this; omega)).symm
      have hnbr2 : nbrsIn G V (f 2) = {f 0, f 1, f 3} := by
        have hsub : ({f 0, f 1, f 3} : Finset (Fin N)) ⊆ nbrsIn G V (f 2) := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact (mem_nbrsIn G).mpr ⟨hfV _, (hfadj _ _).mpr (by decide)⟩
        have hc3 : ({f 0, f 1, f 3} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hfne 1 3 (by decide)]
          · simp [hfne 0 1 (by decide), hfne 0 3 (by decide)]
        exact (Finset.eq_of_subset_of_card_le hsub (by have := hDeg (f 2) (hfV 2); unfold degIn at this; omega)).symm
      have hnbr3 : nbrsIn G V (f 3) = {f 1, f 2, f 5} := by
        have hsub : ({f 1, f 2, f 5} : Finset (Fin N)) ⊆ nbrsIn G V (f 3) := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact (mem_nbrsIn G).mpr ⟨hfV _, (hfadj _ _).mpr (by decide)⟩
        have hc3 : ({f 1, f 2, f 5} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hfne 2 5 (by decide)]
          · simp [hfne 1 2 (by decide), hfne 1 5 (by decide)]
        exact (Finset.eq_of_subset_of_card_le hsub (by have := hDeg (f 3) (hfV 3); unfold degIn at this; omega)).symm
      have hPV : P ⊆ V := part_subset_of_cov hcov hPmem
      have hfilt1 : ((P \ D0).filter (fun v => G.Adj (f 1) v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv; have ⟨hvPD, hadj⟩ := Finset.mem_filter.mp hv
        have hvN : v ∈ nbrsIn G V (f 1) := (mem_nbrsIn G).mpr ⟨hPV (Finset.mem_sdiff.mp hvPD).1, hadj⟩
        rw [hnbr1] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
        exact (Finset.mem_sdiff.mp hvPD).2 (by rcases hvN with rfl | rfl | rfl <;> simp [D0])
      have hfilt2 : ((P \ D0).filter (fun v => G.Adj (f 2) v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv; have ⟨hvPD, hadj⟩ := Finset.mem_filter.mp hv
        have hvN : v ∈ nbrsIn G V (f 2) := (mem_nbrsIn G).mpr ⟨hPV (Finset.mem_sdiff.mp hvPD).1, hadj⟩
        rw [hnbr2] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
        exact (Finset.mem_sdiff.mp hvPD).2 (by rcases hvN with rfl | rfl | rfl <;> simp [D0])
      have hfilt0 : (P \ D0).filter (fun v => G.Adj (f 0) v) ⊆ {f 4} := fun v hv => by
        have ⟨hvPD, hadj⟩ := Finset.mem_filter.mp hv
        have hvN : v ∈ nbrsIn G V (f 0) := (mem_nbrsIn G).mpr ⟨hPV (Finset.mem_sdiff.mp hvPD).1, hadj⟩
        rw [hnbr0] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
        rcases hvN with rfl | rfl | rfl
        · exact absurd (by simp [D0]) (Finset.mem_sdiff.mp hvPD).2
        · exact absurd (by simp [D0]) (Finset.mem_sdiff.mp hvPD).2
        · exact Finset.mem_singleton_self _
      have hfilt3 : (P \ D0).filter (fun v => G.Adj (f 3) v) ⊆ {f 5} := fun v hv => by
        have ⟨hvPD, hadj⟩ := Finset.mem_filter.mp hv
        have hvN : v ∈ nbrsIn G V (f 3) := (mem_nbrsIn G).mpr ⟨hPV (Finset.mem_sdiff.mp hvPD).1, hadj⟩
        rw [hnbr3] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
        rcases hvN with rfl | rfl | rfl
        · exact absurd (by simp [D0]) (Finset.mem_sdiff.mp hvPD).2
        · exact absurd (by simp [D0]) (Finset.mem_sdiff.mp hvPD).2
        · exact Finset.mem_singleton_self _
      have hcut_expand : cutIn G D0 (P \ D0) =
          ((P \ D0).filter (fun v => G.Adj (f 0) v)).card +
          ((P \ D0).filter (fun v => G.Adj (f 1) v)).card +
          ((P \ D0).filter (fun v => G.Adj (f 2) v)).card +
          ((P \ D0).filter (fun v => G.Adj (f 3) v)).card := by
        unfold cutIn
        rw [Finset.sum_insert (by simp [hfne 0 1 (by decide), hfne 0 2 (by decide), hfne 0 3 (by decide)]),
            Finset.sum_insert (by simp [hfne 1 2 (by decide), hfne 1 3 (by decide)]),
            Finset.sum_insert (by simp [hfne 2 3 (by decide)]), Finset.sum_singleton]; omega
      rw [hcut_expand, hfilt1, hfilt2] at hD0_cut
      have hc0_le : ((P \ D0).filter (fun v => G.Adj (f 0) v)).card ≤ 1 :=
        le_trans (Finset.card_le_card hfilt0) (by simp)
      have hc3_le : ((P \ D0).filter (fun v => G.Adj (f 3) v)).card ≤ 1 :=
        le_trans (Finset.card_le_card hfilt3) (by simp)
      obtain ⟨v4, hv4⟩ := Finset.card_pos.mp (by omega : 0 < ((P \ D0).filter (fun v => G.Adj (f 0) v)).card)
      obtain ⟨v5, hv5⟩ := Finset.card_pos.mp (by omega : 0 < ((P \ D0).filter (fun v => G.Adj (f 3) v)).card)
      have hf4P : f 4 ∈ P := by
        have := Finset.mem_singleton.mp (hfilt0 hv4)
        exact this ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv4).1).1
      have hf5P : f 5 ∈ P := by
        have := Finset.mem_singleton.mp (hfilt3 hv5)
        exact this ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv5).1).1
      have hHP : H ⊆ P := fun x hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hfimg.symm ▸ hx)
        fin_cases i
        · exact hD0P (by simp [D0])
        · exact hD0P (by simp [D0])
        · exact hD0P (by simp [D0])
        · exact hD0P (by simp [D0])
        · exact hf4P
        · exact hf5P
      have hH6 : H.card = 6 := by
        rw [← hfimg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      -- Now `P` is a basic part of `r = 3` containing `H` (an induced `F_5`)!
      rcases hall P hPmem with ⟨hP3, _⟩ | ⟨T', hT'm, g, hginj, hgimg, hgadj⟩
      · omega
      · simp only [templatesFor, List.mem_cons, List.not_mem_nil, or_false] at hT'm
        rcases hT'm with rfl | rfl | rfl | rfl | rfl | rfl
        · have hP6 : P.card = 6 := by rw [← hgimg, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
          exact ⟨P, hPmem, Finset.eq_of_subset_of_card_le hHP (by omega)⟩
        · exact False.elim (no_induced_F5_of_hasF5Sub_false G no_F5_in_r3_larger.1 ⟨g, hginj, hgimg, hgadj⟩ ⟨f, hfinj, hfimg, hfadj⟩ hHP)
        · exact False.elim (no_induced_F5_of_hasF5Sub_false G no_F5_in_r3_larger.2.1 ⟨g, hginj, hgimg, hgadj⟩ ⟨f, hfinj, hfimg, hfadj⟩ hHP)
        · exact False.elim (no_induced_F5_of_hasF5Sub_false G no_F5_in_r3_larger.2.2.1 ⟨g, hginj, hgimg, hgadj⟩ ⟨f, hfinj, hfimg, hfadj⟩ hHP)
        · exact False.elim (no_induced_F5_of_hasF5Sub_false G no_F5_in_r3_larger.2.2.2.1 ⟨g, hginj, hgimg, hgadj⟩ ⟨f, hfinj, hfimg, hfadj⟩ hHP)
        · exact False.elim (no_induced_F5_of_hasF5Sub_false G no_F5_in_r3_larger.2.2.2.2 ⟨g, hginj, hgimg, hgadj⟩ ⟨f, hfinj, hfimg, hfadj⟩ hHP)
    · exact hno_split_case (by decide)
    · exact hno_split_case (by decide)
    · exact hno_split_case (by decide)
    · exact hno_split_case (by decide)
    · exact hno_split_case (by decide)
  · simp at hTmem

/-- **KK10 Lemma 8 (Part 3 — Cliques After Nonclique Exhaustion)**: If `G[V]` has `Δ ≤ r`,
a basic decomposition `ps`, and NO induced copy of any nonclique template `T ∈ templatesFor r`,
then EVERY `r`-clique `Q ⊆ V` is an ENTIRE part `P ∈ ps`! -/
theorem clique_is_whole_part_when_no_template (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hDeg : ∀ v ∈ V, degIn G V v ≤ r)
    {ps : List (Finset (Fin N))} (hpw : ps.Pairwise Disjoint)
    (hcov : ps.foldr (· ∪ ·) ∅ = V) (hall : ∀ P ∈ ps, IsBasicPart G r P)
    (hnotmpl : ∀ T ∈ templatesFor r, ∀ H ⊆ V, ¬ IsInducedCopy G T H)
    (hQV : Q ⊆ V) (hQc : Q.card = r) (hcl : IsCliqueIn G Q) :
    ∃ P ∈ ps, Q = P := by
  obtain ⟨P, hPmem, hQP⟩ := clique_in_single_part G hr hDeg hpw hcov hall hQV hQc hcl
  rcases hall P hPmem with ⟨hPc, _⟩ | ⟨T, hTmem, hcopy⟩
  · exact ⟨P, hPmem, Finset.eq_of_subset_of_card_le hQP (by omega)⟩
  · exact False.elim (hnotmpl T hTmem P (part_subset_of_cov hcov hPmem) hcopy)

/-- Removing a single part `P ∈ ps` from a basic decomposition leaves a basic decomposition of `V \ P`! -/
lemma hasBasicDecomp_sdiff_part (G : SimpleGraph (Fin N)) {V P : Finset (Fin N)} {r : ℕ}
    {ps : List (Finset (Fin N))} (hpw : ps.Pairwise Disjoint)
    (hcov : ps.foldr (· ∪ ·) ∅ = V) (hall : ∀ Q ∈ ps, IsBasicPart G r Q) (hP : P ∈ ps) :
    HasBasicDecomp G (V \ P) r := by
  suffices ∀ (ls : List (Finset (Fin N))), ls.Pairwise Disjoint → (∀ Q ∈ ls, IsBasicPart G r Q) →
      P ∈ ls → HasBasicDecomp G (ls.foldr (· ∪ ·) ∅ \ P) r by
    rw [← hcov]; exact this ps hpw hall hP
  intro ls; induction ls with
  | nil => intro _ _ h; simp at h
  | cons Q tl ih =>
    intro hpl hbl hmem
    have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
    have hdisj_Q : Disjoint Q (tl.foldr (· ∪ ·) ∅) := by
      clear ih hbl hpt hpl hmem
      induction tl with
      | nil => simp
      | cons R tl' ihr =>
        exact Finset.disjoint_union_right.mpr
          ⟨hph R List.mem_cons_self, ihr (fun S hS => hph S (List.mem_cons_of_mem R hS))⟩
    rcases List.mem_cons.mp hmem with rfl | hPtl
    · refine ⟨tl, hpt, ?_, fun R hR => hbl R (List.mem_cons_of_mem P hR)⟩
      simp only [List.foldr_cons]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun hx => ⟨Or.inr hx, Finset.disjoint_right.mp hdisj_Q hx⟩,
             fun ⟨h1, h2⟩ => h1.resolve_left h2⟩
    · obtain ⟨ls', hpw', hcov', hall'⟩ := ih hpt (fun R hR => hbl R (List.mem_cons_of_mem Q hR)) hPtl
      have hQP : Disjoint Q P := hph P hPtl
      have hQdisj' : ∀ R ∈ ls', Disjoint Q R := fun R hR => by
        have hRsub : R ⊆ tl.foldr (· ∪ ·) ∅ \ P := hcov' ▸ part_subset_of_cov rfl hR
        exact Disjoint.mono_right (Subset.trans hRsub Finset.sdiff_subset) hdisj_Q
      refine ⟨Q :: ls', List.pairwise_cons.mpr ⟨hQdisj', hpw'⟩, ?_, fun R hR => by
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact hbl R List.mem_cons_self
        · exact hall' R hR'⟩
      simp only [List.foldr_cons, hcov']
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hxQ | ⟨hxtl, hxNP⟩)
        · exact ⟨Or.inl hxQ, Finset.disjoint_left.mp hQP hxQ⟩
        · exact ⟨Or.inr hxtl, hxNP⟩
      · rintro ⟨hxQ | hxtl, hxNP⟩
        · exact Or.inl hxQ
        · exact Or.inr ⟨hxtl, hxNP⟩

/-- Conversely, prepending a basic part `P ⊆ V` to a basic decomposition of `V \ P` gives a basic decomposition of `V`. -/
lemma hasBasicDecomp_of_insert_part (G : SimpleGraph (Fin N)) {V P : Finset (Fin N)} {r : ℕ}
    (hPV : P ⊆ V) (hP : IsBasicPart G r P) (hrest : HasBasicDecomp G (V \ P) r) :
    HasBasicDecomp G V r := by
  obtain ⟨ps, hpw, hcov, hall⟩ := hrest
  refine ⟨P :: ps, List.pairwise_cons.mpr ⟨fun Q hQ => ?_, hpw⟩, ?_, fun Q hQ => by
    rcases List.mem_cons.mp hQ with rfl | hQ'
    · exact hP
    · exact hall Q hQ'⟩
  · have hQsub : Q ⊆ V \ P := part_subset_of_cov hcov hQ
    exact Finset.disjoint_right.mpr (fun x hxQ => (Finset.mem_sdiff.mp (hQsub hxQ)).2)
  · simp only [List.foldr_cons, hcov]; exact Finset.union_sdiff_of_subset hPV

/-! ### 4. Connected Traversal Order & One-Pass `O(n^3)` Recognition Algorithm (Section 8.2) -/

/-- Connected traversal order for each template `T` (`order[0..T.h-1]`):
every vertex at step `k > 0` is adjacent to `order[parent k]` with `parent k < k`! -/
def templateOrder (T : BasicTemplate) : List (Fin T.h) :=
  if h12 : T.h = 12 then
    if T.r = 3 ∧ T.adj ⟨0, by omega⟩ ⟨6, by omega⟩ = true then
      -- Specifically `F_{10}` (`T = C_0^3 + C_3^3`, `Z = 6..11`, `0-6-7-3` connects the two triangles!)
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨3, by omega⟩,
       ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩]
    else
      List.finRange T.h
  else
    List.finRange T.h

/-- For every `T ∈ templatesFor r`, `templateOrder T` is a permutation of `Fin T.h` in which
every `k ≥ 1` has an earlier neighbor `p < k`! -/
def ValidOrder (T : BasicTemplate) : Prop :=
  let ord := templateOrder T
  ord.length = T.h ∧ ord.Nodup ∧
  ∀ k : Fin ord.length, 0 < k.val →
    ∃ p : Fin ord.length, p.val < k.val ∧ T.adj ord[p] ord[k] = true

lemma templatesFor_validOrder {r : ℕ} {T : BasicTemplate} (hT : T ∈ templatesFor r) :
    ValidOrder T := by
  unfold templatesFor at hT
  split at hT
  · simp only [List.mem_singleton] at hT; subst hT; unfold ValidOrder; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> (unfold ValidOrder; decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold ValidOrder; decide)
  · simp at hT

/-- Find the first earlier index `p < k` adjacent to `ord[k]` in `T`. -/
def findParentIdx (T : BasicTemplate) (ord : List (Fin T.h)) (k : ℕ) (hk : k < ord.length) : ℕ :=
  ((List.range k).find? (fun p => if hp : p < ord.length then T.adj (ord[p]'hp) (ord[k]'hk) else false)).getD 0

lemma findParentIdx_spec (T : BasicTemplate) (hord : ValidOrder T)
    (k : ℕ) (hk : k < (templateOrder T).length) (hkpos : 0 < k) :
    let ord := templateOrder T
    let p := findParentIdx T ord k hk
    ∃ hp : p < k, T.adj (ord[p]'(lt_trans hp hk)) (ord[k]'hk) = true := by
  obtain ⟨_, _, hex⟩ := hord
  dsimp only [findParentIdx]
  set ord := templateOrder T
  cases hf : (List.range k).find? (fun p => if hp : p < ord.length then T.adj (ord[p]'hp) (ord[k]'hk) else false) with
  | none =>
    exfalso
    obtain ⟨p, hp, hadj⟩ := hex ⟨k, hk⟩ hkpos
    apply List.find?_eq_none.mp hf p.val (List.mem_range.mpr hp)
    have hp' : p.val < ord.length := p.isLt
    change (if h : p.val < ord.length then T.adj (ord[p.val]'h) (ord[k]'hk) else false) = true
    simp only [hp', ↓reduceDIte]
    exact hadj
  | some p =>
    simp only [Option.getD_some]
    have hpmem : p < k := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hpsome := List.find?_some hf
    have hp_lt : p < ord.length := lt_trans hpmem hk
    simp only [hp_lt, ↓reduceDIte] at hpsome
    exact ⟨hpmem, hpsome⟩

/-- Check whether `cand ∈ alive` extends the partial embedding `chosen` (of length `k` for `ord[0..k-1]`)
injectively and preserving all edges/nonedges to `ord[0..k-1]`, returning `(ok, probes)` with `probes ≤ k`. -/
def checkTemplateStep (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (T : BasicTemplate) (ord : List (Fin T.h)) (k : ℕ) (hk : k < ord.length)
    (chosen : List (Fin N)) (cand : Fin N) : Bool × ℕ :=
  let rec go (i : ℕ) (xs : List (Fin N)) (pr : ℕ) : Bool × ℕ :=
    match xs with
    | [] => (true, pr)
    | u :: rest =>
      if hi : i < ord.length then
        let need := T.adj (ord[i]'hi) (ord[k]'hk)
        if cand ≠ u ∧ (decide (G.Adj u cand) == need) then
          go (i + 1) rest (pr + 1)
        else (false, pr + 1)
      else (false, pr)
  go 0 chosen 0

lemma checkTemplateStep_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (T : BasicTemplate) (ord : List (Fin T.h)) (k : ℕ) (hk : k < ord.length)
    (chosen : List (Fin N)) (hlen : chosen.length = k) (cand : Fin N) :
    let res := checkTemplateStep G T ord k hk chosen cand
    res.2 ≤ k ∧
    (res.1 = true ↔
      ∀ (i : ℕ) (hi : i < k),
        cand ≠ chosen[i]'(by omega) ∧
        (G.Adj (chosen[i]'(by omega)) cand ↔ T.adj (ord[i]'(by omega)) (ord[k]'hk) = true)) := by
  unfold checkTemplateStep
  suffices ∀ (xs : List (Fin N)) (i pr : ℕ) (hsum : i + xs.length = k),
      let res := checkTemplateStep.go G T ord k hk cand i xs pr
      res.2 ≤ pr + xs.length ∧
      (res.1 = true ↔
        ∀ (j : ℕ) (hj : j < xs.length),
          cand ≠ xs[j]'hj ∧
          (G.Adj (xs[j]'hj) cand ↔ T.adj (ord[i + j]'(by omega)) (ord[k]'hk) = true)) by
    have h0 := this chosen 0 0 (by omega)
    simpa [hlen] using h0
  intro xs; induction xs with
  | nil => intro i pr _; simp [checkTemplateStep.go]
  | cons u rest ih =>
    intro i pr hsum
    simp only [List.length_cons] at hsum
    have hi : i < ord.length := by omega
    unfold checkTemplateStep.go
    simp only [hi, ↓reduceDIte]
    by_cases hok : cand ≠ u ∧ (decide (G.Adj u cand) == T.adj (ord[i]'hi) (ord[k]'hk)) = true
    · simp only [eq_true hok, ↓reduceIte]
      have hrec := ih (i + 1) (pr + 1) (by omega)
      refine ⟨by rw [List.length_cons]; have := hrec.1; omega, ⟨fun ht j hj => ?_, fun hall => hrec.2.mpr (fun j hj => ?_)⟩⟩
      · cases j with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.add_zero]
          refine ⟨hok.1, ?_⟩
          have hbeq : decide (G.Adj u cand) = T.adj (ord[i]'hi) (ord[k]'hk) := beq_iff_eq.mp hok.2
          rw [← hbeq]; exact ⟨decide_eq_true, of_decide_eq_true⟩
        | succ j' =>
          have h1 := hrec.2.mp ht j' (by simp at hj; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h1
      · have h1 := hall (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
    · simp only [eq_false hok, ↓reduceIte]
      refine ⟨by rw [List.length_cons]; omega, ⟨(fun h => by cases h), fun hall => False.elim (hok ?_)⟩⟩
      have h0 := hall 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      refine ⟨h0.1, beq_iff_eq.mpr ?_⟩
      cases hb : T.adj (ord[i]'hi) (ord[k]'hk)
      · exact decide_eq_false (fun hadj => by have := h0.2.mp hadj; rw [hb] at this; cases this)
      · exact decide_eq_true (h0.2.mpr hb)

/-- DFS from `chosen` (length `k`, `1 ≤ k ≤ ord.length`) finding an induced copy of `T` in `alive`
extending `chosen`, returning `(copy?, trials, probes)` with exact bounds `trials ≤ 2 * 5^(ord.length - k) - 2`
and `probes ≤ 11 * trials` whenever `Δ(G[alive]) ≤ 5` and `T.h ≤ 12`! -/
def searchTemplateDFS (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (alive : Finset (Fin N)) (T : BasicTemplate) (ord : List (Fin T.h)) :
    (rem : ℕ) → (chosen : List (Fin N)) → Option (List (Fin N)) × ℕ × ℕ
  | 0, chosen => (some chosen, 0, 0)
  | rem + 1, chosen =>
    let k := chosen.length
    if hk : k < ord.length then
      let p := findParentIdx T ord k hk
      if hp : p < chosen.length then
        let parentV := chosen[p]'hp
        let cands := (nbrsIn G alive parentV).sort (· ≤ ·)
        let rec loop (cs : List (Fin N)) (tr pr : ℕ) : Option (List (Fin N)) × ℕ × ℕ :=
          match cs with
          | [] => (none, tr, pr)
          | cand :: rest =>
            let step := checkTemplateStep G T ord k hk chosen cand
            if step.1 then
              let sub := searchTemplateDFS G alive T ord rem (chosen ++ [cand])
              match sub.1 with
              | some full => (some full, tr + 1 + sub.2.1, pr + step.2 + sub.2.2)
              | none => loop rest (tr + 1 + sub.2.1) (pr + step.2 + sub.2.2)
            else
              loop rest (tr + 1) (pr + step.2)
        loop cands 0 0
      else (none, 0, 0)
    else (none, 0, 0)

set_option maxHeartbeats 1800000 in
/-- Full DFS specification: soundness, completeness, and exact `trials`/`probes` bounds! -/
lemma searchTemplateDFS_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {alive : Finset (Fin N)} {T : BasicTemplate}
    (hord : ValidOrder T) (hT12 : T.h ≤ 12)
    (hsymT : ∀ i j : Fin T.h, T.adj i j = T.adj j i)
    (hirrT : ∀ i : Fin T.h, T.adj i i = false)
    (hDeg5 : ∀ v ∈ alive, degIn G alive v ≤ 5) :
    ∀ (rem : ℕ) (chosen : List (Fin N)),
      1 ≤ chosen.length → ∀ (hsize : chosen.length + rem = T.h),
      (∀ x ∈ chosen, x ∈ alive) →
      chosen.Nodup →
      (∀ (i j : ℕ) (hi : i < chosen.length) (hj : j < chosen.length),
        G.Adj (chosen[i]'hi) (chosen[j]'hj) ↔
          T.adj ((templateOrder T)[i]'(by have := hord.1; omega))
                ((templateOrder T)[j]'(by have := hord.1; omega)) = true) →
      let res := searchTemplateDFS G alive T (templateOrder T) rem chosen
      res.2.1 ≤ 2 * 5 ^ rem - 2 ∧
      res.2.2 ≤ 11 * res.2.1 ∧
      (∀ full, res.1 = some full →
        ∃ hfl : full.length = T.h, full.Nodup ∧ (∀ x ∈ full, x ∈ alive) ∧
        (∀ (i : ℕ) (hi : i < chosen.length), full[i]'(by omega) = chosen[i]'hi) ∧
        ∀ (i j : ℕ) (hi : i < T.h) (hj : j < T.h),
          G.Adj (full[i]'(by omega)) (full[j]'(by omega)) ↔
            T.adj ((templateOrder T)[i]'(by have := hord.1; omega))
                  ((templateOrder T)[j]'(by have := hord.1; omega)) = true) ∧
      ((∃ (full : List (Fin N)) (hfl : full.length = T.h),
          full.Nodup ∧ (∀ x ∈ full, x ∈ alive) ∧
          (∀ (i : ℕ) (hi : i < chosen.length), full[i]'(by omega) = chosen[i]'hi) ∧
          ∀ (i j : ℕ) (hi : i < T.h) (hj : j < T.h),
            G.Adj (full[i]'(by omega)) (full[j]'(by omega)) ↔
              T.adj ((templateOrder T)[i]'(by have := hord.1; omega))
                    ((templateOrder T)[j]'(by have := hord.1; omega)) = true) →
        res.1.isSome) := by
  intro rem; induction rem with
  | zero =>
    intro chosen hpos hsum halive hnd hadj
    simp only [searchTemplateDFS, Nat.add_zero] at hsum ⊢
    refine ⟨by omega, by omega, fun full hf => ?_, fun _ => by simp⟩
    simp only [Option.some.injEq] at hf; subst full
    exact ⟨hsum, hnd, halive, fun _ _ => rfl, fun i j hi hj => hadj i j (by omega) (by omega)⟩
  | succ rem ih =>
    intro chosen hpos hsum halive hnd hadj
    set ord := templateOrder T
    set k := chosen.length
    have hord_len : ord.length = T.h := hord.1
    have hk : k < ord.length := by omega
    obtain ⟨hp_lt, hp_adj⟩ := findParentIdx_spec T hord k hk (by omega)
    set p := findParentIdx T ord k hk
    have hp : p < chosen.length := by omega
    set parentV := chosen[p]'hp
    have hparentA : parentV ∈ alive := halive parentV (List.getElem_mem hp)
    set cands := (nbrsIn G alive parentV).sort (· ≤ ·)
    have hcands_len : cands.length ≤ 5 := by
      rw [Finset.length_sort]; exact hDeg5 parentV hparentA
    have hunf : searchTemplateDFS G alive T ord (rem + 1) chosen =
        searchTemplateDFS.loop G alive T ord rem chosen k hk cands 0 0 := by
      unfold searchTemplateDFS; simp only [k, hk, ↓reduceDIte, p, hp, parentV, cands]
    rw [hunf]
    have hloop : ∀ (cs : List (Fin N)) (tr pr : ℕ),
        (∀ x ∈ cs, x ∈ nbrsIn G alive parentV) →
        pr ≤ 11 * tr →
        let r := searchTemplateDFS.loop G alive T ord rem chosen k hk cs tr pr
        r.2.1 ≤ tr + cs.length * (1 + (2 * 5 ^ rem - 2)) ∧
        r.2.2 ≤ 11 * r.2.1 ∧
        (∀ full, r.1 = some full →
          ∃ hfl : full.length = T.h, full.Nodup ∧ (∀ x ∈ full, x ∈ alive) ∧
          (∀ (i : ℕ) (hi : i < chosen.length), full[i]'(by omega) = chosen[i]'hi) ∧
          ∀ (i j : ℕ) (hi : i < T.h) (hj : j < T.h),
            G.Adj (full[i]'(by omega)) (full[j]'(by omega)) ↔
              T.adj (ord[i]'(by omega)) (ord[j]'(by omega)) = true) ∧
        ((∃ (full : List (Fin N)) (hfl : full.length = T.h),
            full.Nodup ∧ (∀ x ∈ full, x ∈ alive) ∧
            full[k]'(by omega) ∈ cs ∧
            (∀ (i : ℕ) (hi : i < k), full[i]'(by omega) = chosen[i]'hi) ∧
            ∀ (i j : ℕ) (hi : i < T.h) (hj : j < T.h),
              G.Adj (full[i]'(by omega)) (full[j]'(by omega)) ↔
                T.adj (ord[i]'(by omega)) (ord[j]'(by omega)) = true) →
          r.1.isSome) := by
      intro cs; induction cs with
      | nil =>
        intro tr pr _ hpr
        simp only [searchTemplateDFS.loop, List.length_nil, Nat.zero_mul, Nat.add_zero]
        refine ⟨le_refl _, hpr, (fun _ h => by cases h), ?_⟩
        rintro ⟨_, _, _, _, hmem, _, _⟩; simp at hmem
      | cons cand rest ihc =>
        intro tr pr hcs hpr
        have hcand_nbr := hcs cand List.mem_cons_self
        have hcand_alive : cand ∈ alive := ((mem_nbrsIn G).mp hcand_nbr).1
        have hchk := checkTemplateStep_spec G T ord k hk chosen rfl cand
        unfold searchTemplateDFS.loop
        have hpr1_le11 : (checkTemplateStep G T ord k hk chosen cand).2 ≤ 11 := by
          have := hchk.1; omega
        by_cases hok : (checkTemplateStep G T ord k hk chosen cand).1 = true
        case neg =>
          simp only [hok, Bool.false_eq_true, ↓reduceIte]
          have hrec := ihc (tr + 1) (pr + (checkTemplateStep G T ord k hk chosen cand).2)
            (fun x hx => hcs x (List.mem_cons_of_mem cand hx)) (by omega)
          refine ⟨by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; have := hrec.1; omega, hrec.2.1, hrec.2.2.1, ?_⟩
          rintro ⟨full, hflen, hfnd, hfal, hfmem, hfpref, hfadj⟩
          rcases List.mem_cons.mp hfmem with hfc | hfr
          · exfalso
            have htrue : (checkTemplateStep G T ord k hk chosen cand).1 = true := hchk.2.mpr (fun i hi => by
              rw [← hfc, ← hfpref i hi]
              refine ⟨fun heq => by
                have hinj := List.nodup_iff_injective_getElem.mp hfnd
                have := congrArg Fin.val (hinj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨i, by omega⟩) heq)
                dsimp only at this; omega, hfadj i k (by omega) (by omega)⟩)
            exact hok htrue
          · exact hrec.2.2.2 ⟨full, hflen, hfnd, hfal, hfr, hfpref, hfadj⟩
        case pos =>
          simp only [hok, ↓reduceIte]
          have hstep := hchk.2.mp hok
          have hch1_len : (chosen ++ [cand]).length = k + 1 := by simp [k]
          have hch1_al : ∀ x ∈ chosen ++ [cand], x ∈ alive := fun x hx => by
            rcases List.mem_append.mp hx with h | h
            · exact halive x h
            · rw [List.mem_singleton.mp h]; exact hcand_alive
          have hch1_nd : (chosen ++ [cand]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hnd, List.nodup_singleton cand, fun x hx y hy heq => ?_⟩
            rw [List.mem_singleton.mp hy] at heq; subst x
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
            exact (hstep i hi).1 rfl
          have hch1_adj : ∀ (i j : ℕ) (hi : i < (chosen ++ [cand]).length) (hj : j < (chosen ++ [cand]).length),
              G.Adj ((chosen ++ [cand])[i]'hi) ((chosen ++ [cand])[j]'hj) ↔
                T.adj (ord[i]'(by omega)) (ord[j]'(by omega)) = true := by
            intro i j hi hj
            by_cases hik : i < k <;> by_cases hjk : j < k
            · simp only [List.getElem_append_left hik, List.getElem_append_left hjk]
              exact hadj i j hik hjk
            · have hjeq : j = k := by omega
              subst hjeq
              simp only [List.getElem_append_left hik, List.getElem_append_right (le_refl k),
                List.getElem_singleton]
              exact (hstep i hik).2
            · have hieq : i = k := by omega
              subst hieq
              simp only [List.getElem_append_left hjk, List.getElem_append_right (le_refl k),
                List.getElem_singleton]
              rw [G.adj_comm, hsymT]; exact (hstep j hjk).2
            · have hieq : i = k := by omega
              have hjeq : j = k := by omega
              subst hieq; subst hjeq
              simp only [List.getElem_append_right (le_refl k), List.getElem_singleton]
              simp [hirrT]
          have hsub := ih (chosen ++ [cand]) (by omega) (by omega) hch1_al hch1_nd hch1_adj
          set sub := searchTemplateDFS G alive T ord rem (chosen ++ [cand])
          cases hsub1 : sub.1 with
          | some full =>
            dsimp only
            refine ⟨by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; have := hsub.1; omega,
                    by have := hsub.2.1; omega,
                    fun full' hf => by
                      simp only [Option.some.injEq] at hf; subst full'
                      obtain ⟨hfl, hfnd, hfal, hfpref, hfadj⟩ := hsub.2.2.1 full hsub1
                      exact ⟨hfl, hfnd, hfal, fun i hi => by
                        have h1 := hfpref i (by rw [List.length_append, List.length_singleton]; omega)
                        rwa [List.getElem_append_left hi] at h1, hfadj⟩,
                    fun _ => by simp⟩
          | none =>
            dsimp only
            have hrec := ihc (tr + 1 + sub.2.1) (pr + (checkTemplateStep G T ord k hk chosen cand).2 + sub.2.2)
              (fun x hx => hcs x (List.mem_cons_of_mem cand hx)) (by have := hsub.2.1; omega)
            refine ⟨by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; have := hsub.1; have := hrec.1; omega,
                    hrec.2.1, hrec.2.2.1, ?_⟩
            rintro ⟨full, hflen, hfnd, hfal, hfmem, hfpref, hfadj⟩
            rcases List.mem_cons.mp hfmem with hfc | hfr
            · exfalso
              have hsome := hsub.2.2.2 ⟨full, hflen, hfnd, hfal, fun i hi => by
                by_cases hik : i < k
                · rw [List.getElem_append_left hik]; exact hfpref i hik
                · have hieq : i = k := by omega
                  subst hieq; rw [List.getElem_append_right (le_refl k)]; simp [hfc], hfadj⟩
              rw [hsub1] at hsome; simp at hsome
            · exact hrec.2.2.2 ⟨full, hflen, hfnd, hfal, hfr, hfpref, hfadj⟩
    have hfin := hloop cands 0 0 (fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx) (by omega)
    refine ⟨?_, hfin.2.1, hfin.2.2.1, ?_⟩
    · have h1 := hfin.1
      have hpos5 : 1 ≤ 5 ^ rem := Nat.one_le_pow rem 5 (by omega)
      have hpow : 5 * (1 + (2 * 5 ^ rem - 2)) ≤ 2 * 5 ^ (rem + 1) - 2 := by
        rw [Nat.pow_succ]; omega
      calc (searchTemplateDFS.loop G alive T ord rem chosen k hk cands 0 0).2.1
          ≤ 0 + cands.length * (1 + (2 * 5 ^ rem - 2)) := h1
        _ ≤ 5 * (1 + (2 * 5 ^ rem - 2)) := by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ hcands_len
        _ ≤ 2 * 5 ^ (rem + 1) - 2 := hpow
    · rintro ⟨full, hflen, hfnd, hfal, hfpref, hfadj⟩
      refine hfin.2.2.2 ⟨full, hflen, hfnd, hfal, ?_, hfpref, hfadj⟩
      rw [Finset.mem_sort]
      refine (mem_nbrsIn G).mpr ⟨hfal _ (List.getElem_mem (by omega)), ?_⟩
      have hpar : parentV = full[p]'(by omega) := (hfpref p hp).symm
      rw [hpar]
      exact (hfadj p k (by omega) (by omega)).mpr hp_adj

/-- Convert between an ordered list `full` of `T.h` vertices matching `templateOrder T` and `IsInducedCopy G T H`. -/
lemma isInducedCopy_of_ordered_list (G : SimpleGraph (Fin N))
    {T : BasicTemplate} (hord : ValidOrder T) {full : List (Fin N)}
    (hlen : full.length = T.h) (hnd : full.Nodup)
    (hadj : ∀ (i j : ℕ) (hi : i < T.h) (hj : j < T.h),
      G.Adj (full[i]'(by omega)) (full[j]'(by omega)) ↔
        T.adj ((templateOrder T)[i]'(by have := hord.1; omega))
              ((templateOrder T)[j]'(by have := hord.1; omega)) = true) :
    IsInducedCopy G T full.toFinset := by
  set ord := templateOrder T
  have hord_len : ord.length = T.h := hord.1
  have hord_nd : ord.Nodup := hord.2.1
  have hord_mem : ∀ v : Fin T.h, v ∈ ord := by
    have hcard : ord.toFinset.card = (Finset.univ : Finset (Fin T.h)).card := by
      rw [List.toFinset_card_of_nodup hord_nd, hord_len, Finset.card_univ, Fintype.card_fin]
    have heq : ord.toFinset = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
    intro v; exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ v)
  let f : Fin T.h → Fin N := fun v => full[ord.idxOf v]'(by
    have := List.idxOf_lt_length_of_mem (hord_mem v); omega)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro u v heq
    have h1 : ord.idxOf u = ord.idxOf v := by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have := congrArg Fin.val (hinj (a₁ := ⟨ord.idxOf u, by have := List.idxOf_lt_length_of_mem (hord_mem u); omega⟩)
        (a₂ := ⟨ord.idxOf v, by have := List.idxOf_lt_length_of_mem (hord_mem v); omega⟩) heq)
      simpa using this
    have hu := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hord_mem u))
    have hv := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hord_mem v))
    rw [← hu, ← hv]; congr 1
  · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨v, rfl⟩
      exact List.getElem_mem (by have := List.idxOf_lt_length_of_mem (hord_mem v); omega)
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      let v := ord[i]'(by omega)
      refine ⟨v, ?_⟩
      have hidx : ord.idxOf v = i := List.Nodup.idxOf_getElem hord_nd i (by omega)
      simp only [f, hidx]
  · intro u v
    have hu := List.idxOf_lt_length_of_mem (hord_mem u)
    have hv := List.idxOf_lt_length_of_mem (hord_mem v)
    have hgu := List.getElem_idxOf hu
    have hgv := List.getElem_idxOf hv
    have h1 := hadj (ord.idxOf u) (ord.idxOf v) (by omega) (by omega)
    dsimp only [ord] at hgu hgv
    simpa only [f, ord, hgu, hgv] using h1

lemma ordered_list_of_isInducedCopy (G : SimpleGraph (Fin N))
    {T : BasicTemplate} (hord : ValidOrder T) {H alive : Finset (Fin N)}
    (hH : IsInducedCopy G T H) (hHal : H ⊆ alive) :
    ∃ (full : List (Fin N)) (hfl : full.length = T.h),
      full.Nodup ∧ (∀ x ∈ full, x ∈ alive) ∧
      full.toFinset = H ∧
      ∀ (i j : ℕ) (hi : i < T.h) (hj : j < T.h),
        G.Adj (full[i]'(by omega)) (full[j]'(by omega)) ↔
          T.adj ((templateOrder T)[i]'(by have := hord.1; omega))
                ((templateOrder T)[j]'(by have := hord.1; omega)) = true := by
  obtain ⟨f, hfinj, hfimg, hfadj⟩ := hH
  set ord := templateOrder T
  have hord_len : ord.length = T.h := hord.1
  have hord_nd : ord.Nodup := hord.2.1
  refine ⟨ord.map f, by simp [hord_len], hord_nd.map hfinj, fun x hx => ?_, ?_, fun i j hi hj => ?_⟩
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact hHal (hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ v))
  · ext x; simp only [List.mem_toFinset, List.mem_map]
    rw [← hfimg]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hord_mem : ∀ v : Fin T.h, v ∈ ord := by
      have hcard : ord.toFinset.card = (Finset.univ : Finset (Fin T.h)).card := by
        rw [List.toFinset_card_of_nodup hord_nd, hord_len, Finset.card_univ, Fintype.card_fin]
      have heq : ord.toFinset = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
      intro v; exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ v)
    exact ⟨fun ⟨v, _, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨v, hord_mem v, h⟩⟩
  · simp only [List.getElem_map]; exact hfadj _ _

/-- One pass over all vertices of `V` in increasing order exhausting induced copies of template `T`.
Returns `(surviving, trials, probes)`. -/
def removeTemplateOnePass (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (T : BasicTemplate) : Finset (Fin N) × ℕ × ℕ :=
  let ord := templateOrder T
  let rec go (roots : List (Fin N)) (cur : Finset (Fin N)) (tr pr : ℕ) : Finset (Fin N) × ℕ × ℕ :=
    match roots with
    | [] => (cur, tr, pr)
    | v :: rest =>
      if v ∈ cur then
        let step := searchTemplateDFS G cur T ord (T.h - 1) [v]
        match step.1 with
        | some full => go rest (cur \ full.toFinset) (tr + step.2.1) (pr + step.2.2)
        | none => go rest cur (tr + step.2.1) (pr + step.2.2)
      else
        go rest cur tr pr
  go (V.sort (· ≤ ·)) V 0 0

lemma removeTemplateOnePass_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hDeg : ∀ v ∈ V, degIn G V v ≤ r)
    {T : BasicTemplate} (hTmem : T ∈ templatesFor r) :
    let res := removeTemplateOnePass G V T
    res.1 ⊆ V ∧
    res.2.1 ≤ (2 * 5 ^ 11 - 2) * V.card ∧
    res.2.2 ≤ 11 * res.2.1 ∧
    (HasBasicDecomp G V r ↔ HasBasicDecomp G res.1 r) ∧
    (∀ H ⊆ res.1, ¬ IsInducedCopy G T H) := by
  obtain ⟨hTr, hwf⟩ := templatesFor_wf hTmem
  have hord := templatesFor_validOrder hTmem
  have hT12 : T.h ≤ 12 := by
    unfold templatesFor at hTmem
    split at hTmem
    · simp only [List.mem_singleton] at hTmem; subst hTmem; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem; rcases hTmem with rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem; rcases hTmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp at hTmem
  have hTpos : 1 ≤ T.h := hwf.2.1
  have hr5 : r ≤ 5 := by
    unfold templatesFor at hTmem
    split at hTmem <;> try (simp at hTmem)
    all_goals omega
  have hsymT : ∀ i j : Fin T.h, T.adj i j = T.adj j i := hwf.2.2.2.2.1
  have hirrT : ∀ i : Fin T.h, T.adj i i = false := hwf.2.2.2.1
  -- Prove inductive invariant on `removeTemplateOnePass.go`!
  have hgo : ∀ (roots : List (Fin N)) (cur : Finset (Fin N)) (tr pr : ℕ),
      cur ⊆ V → pr ≤ 11 * tr →
      (∀ v ∈ cur, v ∉ roots → ∀ (full : List (Fin N)) (hfl : full.length = T.h),
        full.Nodup → (∀ x ∈ full, x ∈ cur) →
        full[0]'(by omega) = v →
        ¬ (∀ (i j : ℕ) (hi : i < T.h) (hj : j < T.h),
          G.Adj (full[i]'(by omega)) (full[j]'(by omega)) ↔
            T.adj ((templateOrder T)[i]'(by have := hord.1; omega))
                  ((templateOrder T)[j]'(by have := hord.1; omega)) = true)) →
      let res := removeTemplateOnePass.go G T (templateOrder T) roots cur tr pr
      res.1 ⊆ cur ∧
      res.2.1 ≤ tr + (2 * 5 ^ 11 - 2) * roots.length ∧
      res.2.2 ≤ 11 * res.2.1 ∧
      (HasBasicDecomp G cur r ↔ HasBasicDecomp G res.1 r) ∧
      (∀ (full : List (Fin N)) (hfl : full.length = T.h),
        full.Nodup → (∀ x ∈ full, x ∈ res.1) →
        ¬ (∀ (i j : ℕ) (hi : i < T.h) (hj : j < T.h),
          G.Adj (full[i]'(by omega)) (full[j]'(by omega)) ↔
            T.adj ((templateOrder T)[i]'(by have := hord.1; omega))
                  ((templateOrder T)[j]'(by have := hord.1; omega)) = true)) := by
    intro roots; induction roots with
    | nil =>
      intro cur tr pr _ hpr hno
      dsimp only [removeTemplateOnePass.go]
      refine ⟨Subset.refl cur, by simp, hpr, Iff.rfl, fun full hfl hnd hal hadj => ?_⟩
      exact hno (full[0]'(by omega)) (hal _ (List.getElem_mem (by omega))) (by simp) full hfl hnd hal rfl hadj
    | cons v rest ih =>
      intro cur tr pr hcurV hpr hno
      unfold removeTemplateOnePass.go
      by_cases hv : v ∈ cur
      · simp only [eq_true hv, ↓reduceIte]
        have hDeg_cur : ∀ u ∈ cur, degIn G cur u ≤ r := fun u hu =>
          le_trans (degIn_mono G hcurV u) (hDeg u (hcurV hu))
        have hDeg5 : ∀ u ∈ cur, degIn G cur u ≤ 5 := fun u hu => le_trans (hDeg_cur u hu) hr5
        have hdfs := searchTemplateDFS_spec G hord hT12 hsymT hirrT hDeg5 (T.h - 1) [v]
          (by simp) (by rw [List.length_singleton]; omega) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv)
          (List.nodup_singleton v) (fun i j hi hj => by
            simp only [List.length_singleton] at hi hj
            have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            subst hi0; subst hj0; simp [hirrT])
        set sr := searchTemplateDFS G cur T (templateOrder T) (T.h - 1) [v]
        have hpow_le : 2 * 5 ^ (T.h - 1) - 2 ≤ 2 * 5 ^ 11 - 2 := by
          have : 5 ^ (T.h - 1) ≤ 5 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        cases hsr1 : sr.1 with
        | some full =>
          dsimp only
          obtain ⟨hflen, hfnd, hfal, hfpref, hfadj⟩ := hdfs.2.2.1 full hsr1
          have hHcopy : IsInducedCopy G T full.toFinset := isInducedCopy_of_ordered_list G hord hflen hfnd hfadj
          have hHsub : full.toFinset ⊆ cur := fun x hx => hfal x (List.mem_toFinset.mp hx)
          have hv_in_full : v ∈ full.toFinset := by
            have h0 := hfpref 0 (by simp)
            simp only [List.getElem_cons_zero] at h0
            rw [← h0]; exact List.mem_toFinset.mpr (List.getElem_mem (by omega))
          have hcur'_sub : cur \ full.toFinset ⊆ cur := Finset.sdiff_subset
          have hrec := ih (cur \ full.toFinset) (tr + sr.2.1) (pr + sr.2.2)
            (Subset.trans hcur'_sub hcurV) (by have := hdfs.2.1; omega) (fun u hu hunot f' hf'l hf'nd hf'al hf'0 hf'adj => by
              have hune : u ≠ v := fun heq => (Finset.mem_sdiff.mp hu).2 (heq ▸ hv_in_full)
              have hu_nr : u ∉ v :: rest := fun hm => by
                rcases List.mem_cons.mp hm with h | h
                · exact hune h
                · exact hunot h
              exact hno u (hcur'_sub hu) hu_nr f' hf'l hf'nd (fun x hx => hcur'_sub (hf'al x hx)) hf'0 hf'adj)
          have hiff_step : HasBasicDecomp G cur r ↔ HasBasicDecomp G (cur \ full.toFinset) r := by
            constructor
            · rintro ⟨ps, hpw, hcov, hall⟩
              obtain ⟨P, hPmem, hHeq⟩ := nonclique_is_whole_part G hr hDeg_cur hpw hcov hall hTmem hHsub hHcopy
              rw [hHeq]; exact hasBasicDecomp_sdiff_part G hpw hcov hall hPmem
            · intro hbd'
              exact hasBasicDecomp_of_insert_part G hHsub (Or.inr ⟨T, hTmem, hHcopy⟩) hbd'
          refine ⟨Subset.trans hrec.1 hcur'_sub,
                  by simp only [List.length_cons]; have := hdfs.1; have := hrec.2.1; nlinarith,
                  hrec.2.2.1, hiff_step.trans hrec.2.2.2.1, hrec.2.2.2.2⟩
        | none =>
          dsimp only
          have hrec := ih cur (tr + sr.2.1) (pr + sr.2.2) hcurV (by have := hdfs.2.1; omega)
            (fun u hu hunot f' hf'l hf'nd hf'al hf'0 hf'adj => by
              by_cases huv : u = v
              · subst huv
                have hsome := hdfs.2.2.2 ⟨f', hf'l, hf'nd, hf'al, fun i hi => by
                  simp only [List.length_singleton] at hi
                  have hi0 : i = 0 := by omega
                  subst i
                  exact hf'0, hf'adj⟩
                rw [hsr1] at hsome; simp at hsome
              · exact hno u hu (fun hm => by rcases List.mem_cons.mp hm with h | h; exact huv h; exact hunot h)
                  f' hf'l hf'nd hf'al hf'0 hf'adj)
          refine ⟨hrec.1, by simp only [List.length_cons]; have := hdfs.1; have := hrec.2.1; nlinarith,
                  hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
      · simp only [eq_false hv, ↓reduceIte]
        have hrec := ih cur tr pr hcurV hpr (fun u hu hunot => hno u hu (fun hm => by
          rcases List.mem_cons.mp hm with rfl | h
          · exact hv hu
          · exact hunot h))
        refine ⟨hrec.1, by simp only [List.length_cons]; have := hrec.2.1; nlinarith,
                hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
  have hfin := hgo (V.sort (· ≤ ·)) V 0 0 (Subset.refl V) (by omega) (fun v hv hnot =>
    absurd ((Finset.mem_sort (· ≤ ·)).mpr hv) hnot)
  unfold removeTemplateOnePass
  refine ⟨hfin.1, by have h := hfin.2.1; rw [Nat.zero_add, Finset.length_sort] at h; exact h, hfin.2.2.1, hfin.2.2.2.1, fun H hH hcopy => ?_⟩
  obtain ⟨full, hfl, hfnd, hfal, _, hfadj⟩ := ordered_list_of_isInducedCopy G hord hcopy hH
  exact hfin.2.2.2.2 full hfl hfnd hfal hfadj

/-- Exhaust all nonclique templates in `templatesFor r` in one pass each. -/
def removeAllTemplates (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) : Finset (Fin N) × ℕ × ℕ :=
  let rec go (ts : List BasicTemplate) (cur : Finset (Fin N)) (tr pr : ℕ) : Finset (Fin N) × ℕ × ℕ :=
    match ts with
    | [] => (cur, tr, pr)
    | T :: rest =>
      let (cur', tr1, pr1) := removeTemplateOnePass G cur T
      go rest cur' (tr + tr1) (pr + pr1)
  go (templatesFor r) V 0 0

lemma removeAllTemplates_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hDeg : ∀ v ∈ V, degIn G V v ≤ r) :
    let res := removeAllTemplates G V r
    res.1 ⊆ V ∧
    res.2.1 ≤ 6 * (2 * 5 ^ 11 - 2) * V.card ∧
    res.2.2 ≤ 11 * res.2.1 ∧
    (HasBasicDecomp G V r ↔ HasBasicDecomp G res.1 r) ∧
    (∀ T ∈ templatesFor r, ∀ H ⊆ res.1, ¬ IsInducedCopy G T H) := by
  unfold removeAllTemplates
  have hgo : ∀ (ts : List BasicTemplate) (cur : Finset (Fin N)) (tr pr : ℕ),
      (∀ T ∈ ts, T ∈ templatesFor r) → cur ⊆ V → pr ≤ 11 * tr →
      let res := removeAllTemplates.go G ts cur tr pr
      res.1 ⊆ cur ∧
      res.2.1 ≤ tr + ts.length * (2 * 5 ^ 11 - 2) * V.card ∧
      res.2.2 ≤ 11 * res.2.1 ∧
      (HasBasicDecomp G cur r ↔ HasBasicDecomp G res.1 r) ∧
      (∀ T ∈ ts, ∀ H ⊆ res.1, ¬ IsInducedCopy G T H) := by
    intro ts; induction ts with
    | nil =>
      intro cur tr pr _ _ hpr
      dsimp only [removeAllTemplates.go]
      exact ⟨Subset.refl cur, by simp, hpr, Iff.rfl, fun _ h => by simp at h⟩
    | cons T rest ih =>
      intro cur tr pr hts hcurV hpr
      unfold removeAllTemplates.go
      have hTmem : T ∈ templatesFor r := hts T List.mem_cons_self
      have hDeg_cur : ∀ v ∈ cur, degIn G cur v ≤ r := fun v hv => le_trans (degIn_mono G hcurV v) (hDeg v (hcurV hv))
      have h1 := removeTemplateOnePass_spec G hr hDeg_cur hTmem
      set r1 := removeTemplateOnePass G cur T
      have hrec := ih r1.1 (tr + r1.2.1) (pr + r1.2.2) (fun U hU => hts U (List.mem_cons_of_mem T hU))
        (Subset.trans h1.1 hcurV) (by have := h1.2.2.1; omega)
      have hcard_le : cur.card ≤ V.card := Finset.card_le_card hcurV
      refine ⟨Subset.trans hrec.1 h1.1, ?_, hrec.2.2.1, h1.2.2.2.1.trans hrec.2.2.2.1, fun U hU H hH hcopy => ?_⟩
      · simp only [List.length_cons]
        have ha : r1.2.1 ≤ (2 * 5 ^ 11 - 2) * V.card := le_trans h1.2.1 (Nat.mul_le_mul_left _ hcard_le)
        have hb := hrec.2.1
        calc (removeAllTemplates.go G rest r1.1 (tr + r1.2.1) (pr + r1.2.2)).2.1
            ≤ tr + r1.2.1 + rest.length * (2 * 5 ^ 11 - 2) * V.card := hb
          _ ≤ tr + (2 * 5 ^ 11 - 2) * V.card + rest.length * (2 * 5 ^ 11 - 2) * V.card := by omega
          _ = tr + (rest.length + 1) * (2 * 5 ^ 11 - 2) * V.card := by ring
      · rcases List.mem_cons.mp hU with rfl | hU'
        · exact h1.2.2.2.2 H (Subset.trans hH hrec.1) hcopy
        · exact hrec.2.2.2.2 U hU' H hH hcopy
  have hlen6 : (templatesFor r).length ≤ 6 := by
    unfold templatesFor; split <;> simp
  have hfin := hgo (templatesFor r) V 0 0 (fun _ h => h) (Subset.refl V) (by omega)
  refine ⟨hfin.1, ?_, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2⟩
  have h1 := hfin.2.1
  calc (removeAllTemplates.go G (templatesFor r) V 0 0).2.1
      ≤ 0 + (templatesFor r).length * (2 * 5 ^ 11 - 2) * V.card := h1
    _ ≤ 6 * (2 * 5 ^ 11 - 2) * V.card := by
        rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen6)

/-- Inspect one vertex `v ∈ alive` (`degIn G alive v ≤ r`, `K_{r+1}`-free) using the exact
missing-pair intersection `I_v` (`main.tex` lines 2212–2234) to list all `r`-cliques containing `v`
(`≤ 2` records, `≤ alive.card * (alive.card - 1) / 2` probes). -/
def cliquesAtVertex (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (alive : Finset (Fin N)) (r : ℕ) (v : Fin N) : List (Finset (Fin N)) × ℕ :=
  let nbrs := nbrsIn G alive v
  let d := nbrs.card
  if d = r - 1 then
    let nl := nbrs.sort (· ≤ ·)
    let rec checkPairs (ls : List (Fin N)) (pr : ℕ) : Bool × ℕ :=
      match ls with
      | [] => (true, pr)
      | a :: rest =>
        let rec inner (rs : List (Fin N)) (p : ℕ) : Bool × ℕ :=
          match rs with
          | [] => (true, p)
          | b :: rs' =>
            if G.Adj a b then inner rs' (p + 1) else (false, p + 1)
        let row := inner rest pr
        if row.1 then checkPairs rest row.2 else (false, row.2)
    let check := checkPairs nl 0
    if check.1 then ([insert v nbrs], check.2) else ([], check.2)
  else if d = r then
    let nl := nbrs.sort (· ≤ ·)
    -- Compute `I_v = ⋂_{a < b ∈ N, ¬ G.Adj a b} {a, b}` (`none` means no missing pair seen yet)!
    let rec findMissing (ls : List (Fin N)) (iv : Option (Finset (Fin N))) (pr : ℕ) :
        Option (Finset (Fin N)) × ℕ :=
      match ls with
      | [] => (iv, pr)
      | a :: rest =>
        let rec inner (rs : List (Fin N)) (cur : Option (Finset (Fin N))) (p : ℕ) :
            Option (Finset (Fin N)) × ℕ :=
          match rs with
          | [] => (cur, p)
          | b :: rs' =>
            if G.Adj a b then inner rs' cur (p + 1)
            else
              let pair : Finset (Fin N) := {a, b}
              let next := match cur with
                | none => some pair
                | some S => some (S ∩ pair)
              inner rs' next (p + 1)
        let row := inner rest iv pr
        findMissing rest row.1 row.2
    let missing := findMissing nl none 0
    match missing.1 with
    | none => ([], missing.2)
    | some iv => ((iv.sort (· ≤ ·)).map (fun w => insert v (nbrs.erase w)), missing.2)
  else ([], 0)

private lemma pair_probe_step (m : ℕ) :
    m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
  have h : (m + 1) * m = 2 * m + m * (m - 1) := by
    cases m with
    | zero => rfl
    | succ n =>
      rw [Nat.add_sub_cancel]
      ring
  rw [h]
  omega

set_option maxHeartbeats 2400000 in
/-- Correctness & exact probe/record bounds for `cliquesAtVertex`! -/
lemma cliquesAtVertex_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {alive : Finset (Fin N)} {r : ℕ} (hr : 2 ≤ r)
    (hKfree : ∀ Q ⊆ alive, Q.card = r + 1 → ¬ IsCliqueIn G Q)
    {v : Fin N} (hv : v ∈ alive) (hdle : degIn G alive v ≤ r) :
    let res := cliquesAtVertex G alive r v
    res.1.length ≤ 2 ∧
    res.2 ≤ alive.card * (alive.card - 1) / 2 ∧
    (∀ Q ∈ res.1, Q ⊆ alive ∧ Q.card = r ∧ IsCliqueIn G Q) ∧
    (∀ Q ⊆ alive, v ∈ Q → Q.card = r → IsCliqueIn G Q → Q ∈ res.1) := by
  simp only [cliquesAtVertex]
  set nbrs := nbrsIn G alive v
  have hnbrs_sub : nbrs ⊆ alive := fun w hw => ((mem_nbrsIn G).mp hw).1
  have hvNotN : v ∉ nbrs := fun h => G.loopless.irrefl v ((mem_nbrsIn G).mp h).2
  have hnbrs_le : nbrs.card ≤ alive.card - 1 := by
    have hsub : nbrs ⊆ alive.erase v := fun w hw => Finset.mem_erase.mpr ⟨fun heq => hvNotN (heq ▸ hw), hnbrs_sub hw⟩
    have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hv] at this; exact this
  -- Triangular-number bound for any list `nl` of length `≤ alive.card - 1`: `nl.length * (nl.length - 1) / 2 ≤ alive.card * (alive.card - 1) / 2`!
  have htri_le : ∀ m : ℕ, m ≤ alive.card → m * (m - 1) / 2 ≤ alive.card * (alive.card - 1) / 2 := fun m hm =>
    Nat.div_le_div_right (Nat.mul_le_mul hm (Nat.sub_le_sub_right hm 1))
  by_cases hd1 : nbrs.card = r - 1
  · simp only [eq_true hd1, ↓reduceIte]
    set nl := nbrs.sort (· ≤ ·)
    have hchk : ∀ (ls : List (Fin N)) (pr : ℕ), ls.Nodup →
        let res := cliquesAtVertex.checkPairs G ls pr
        res.2 ≤ pr + ls.length * (ls.length - 1) / 2 ∧
        (res.1 = true ↔ ∀ x ∈ ls, ∀ y ∈ ls, x ≠ y → G.Adj x y) := by
      intro ls; induction ls with
      | nil => intro pr _; simp [cliquesAtVertex.checkPairs]
      | cons a rest ih =>
        intro pr hnd
        have ⟨hanot, hnd_r⟩ := List.nodup_cons.mp hnd
        have hinner : ∀ (rs : List (Fin N)) (p : ℕ),
            let ir := cliquesAtVertex.checkPairs.inner G a rs p
            ir.2 ≤ p + rs.length ∧ (ir.1 = true ↔ ∀ b ∈ rs, G.Adj a b) := by
          intro rs; induction rs with
          | nil => intro p; simp [cliquesAtVertex.checkPairs.inner]
          | cons b rs' ihr =>
            intro p; unfold cliquesAtVertex.checkPairs.inner
            by_cases hab : G.Adj a b
            · simp only [eq_true hab, ↓reduceIte]
              have h1 := ihr (p + 1)
              refine ⟨by have := h1.1; rw [List.length_cons]; omega, ⟨fun ht x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hab
                · exact h1.2.mp ht x hx', fun hall => h1.2.mpr (fun x hx => hall x (List.mem_cons_of_mem b hx))⟩⟩
            · simp only [eq_false hab, ↓reduceIte]
              refine ⟨by simp only [List.length_cons]; omega, ⟨(fun h => by cases h), fun hall => absurd (hall b List.mem_cons_self) hab⟩⟩
        simp only [cliquesAtVertex.checkPairs]
        have h1 := hinner rest pr
        set ir := cliquesAtVertex.checkPairs.inner G a rest pr
        have htri_step := pair_probe_step rest.length
        cases hir1 : ir.1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨by have hi := h1.1; rw [List.length_cons, Nat.add_sub_cancel]; omega,
                  ⟨(fun h => by cases h), (fun hall => by
                    have ht : ir.1 = true := h1.2.mpr (fun b hb => hall a List.mem_cons_self b (List.mem_cons_of_mem a hb) (fun h => hanot (h ▸ hb)))
                    rw [hir1] at ht; cases ht)⟩⟩
        | true =>
          simp only [↓reduceIte]
          have hrec := ih ir.2 hnd_r
          refine ⟨by have hi := h1.1; have ht := hrec.1; rw [List.length_cons, Nat.add_sub_cancel]; omega, ⟨fun ht x hx y hy hxy => ?_, fun hall => ?_⟩⟩
          · rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact h1.2.mp hir1 y hy'
            · exact (h1.2.mp hir1 x hx').symm
            · exact hrec.2.mp ht x hx' y hy' hxy
          · exact hrec.2.mpr (fun x hx y hy hxy => hall x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
    have hres := hchk nl 0 (nbrs.sort_nodup (· ≤ ·))
    have hnl_len : nl.length = nbrs.card := Finset.length_sort _
    have hpr_le : (cliquesAtVertex.checkPairs G nl 0).2 ≤ alive.card * (alive.card - 1) / 2 := by
      have h0 := hres.1; rw [Nat.zero_add, hnl_len] at h0
      exact le_trans h0 (htri_le nbrs.card (by omega))
    have hcl_iff : (cliquesAtVertex.checkPairs G nl 0).1 = true ↔ IsCliqueIn G (insert v nbrs) := by
      rw [hres.2]
      constructor
      · intro h u hu w hw huw
        rcases Finset.mem_insert.mp hu with rfl | huN <;> rcases Finset.mem_insert.mp hw with rfl | hwN
        · exact absurd rfl huw
        · exact ((mem_nbrsIn G).mp hwN).2
        · exact ((mem_nbrsIn G).mp huN).2.symm
        · exact h u ((Finset.mem_sort (· ≤ ·)).mpr huN) w ((Finset.mem_sort (· ≤ ·)).mpr hwN) huw
      · intro hcl u hu w hw huw
        exact hcl u (Finset.mem_insert_of_mem ((Finset.mem_sort (· ≤ ·)).mp hu))
          w (Finset.mem_insert_of_mem ((Finset.mem_sort (· ≤ ·)).mp hw)) huw
    cases hok : (cliquesAtVertex.checkPairs G nl 0).1 with
    | true =>
      simp only [↓reduceIte, List.length_singleton, List.mem_singleton]
      refine ⟨by omega, hpr_le, fun Q hQ => ?_, fun Q hQa hvQ hQc hQcl => ?_⟩
      · subst hQ
        exact ⟨Finset.insert_subset hv hnbrs_sub, by rw [Finset.card_insert_of_notMem hvNotN, hd1]; omega, hcl_iff.mp hok⟩
      · have hsub : Q.erase v ⊆ nbrs := fun w hw =>
          (mem_nbrsIn G).mpr ⟨hQa (Finset.mem_of_mem_erase hw), hQcl v hvQ w (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1.symm⟩
        have heq : Q.erase v = nbrs := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hvQ, hQc, hd1])
        rw [← Finset.insert_erase hvQ, heq]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.not_mem_nil]
      refine ⟨by omega, hpr_le, fun _ h => False.elim h, fun Q hQa hvQ hQc hQcl => ?_⟩
      have hsub : Q.erase v ⊆ nbrs := fun w hw =>
        (mem_nbrsIn G).mpr ⟨hQa (Finset.mem_of_mem_erase hw), hQcl v hvQ w (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1.symm⟩
      have heq : Q.erase v = nbrs := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hvQ, hQc, hd1])
      have hQe : insert v nbrs = Q := by rw [← heq, Finset.insert_erase hvQ]
      have ht : (cliquesAtVertex.checkPairs G nl 0).1 = true := hcl_iff.mpr (hQe ▸ hQcl)
      rw [hok] at ht; cases ht
  · simp only [eq_false hd1, ↓reduceIte]
    by_cases hd2 : nbrs.card = r
    · simp only [eq_true hd2, ↓reduceIte]
      set nl := nbrs.sort (· ≤ ·)
      -- Prove the missing-pair intersection invariant!
      have hmiss : ∀ (ls : List (Fin N)) (iv : Option (Finset (Fin N))) (pr : ℕ), ls.Nodup →
          (∀ S, iv = some S → S.card ≤ 2) →
          let res := cliquesAtVertex.findMissing G ls iv pr
          res.2 ≤ pr + ls.length * (ls.length - 1) / 2 ∧
          (∀ S, res.1 = some S → S.card ≤ 2) ∧
          (res.1 = none ↔ iv = none ∧ ∀ x ∈ ls, ∀ y ∈ ls, x ≠ y → G.Adj x y) ∧
          (∀ S, res.1 = some S → ∀ w : Fin N, w ∈ S ↔
            (match iv with | none => True | some S0 => w ∈ S0) ∧
            ∀ x ∈ ls, ∀ y ∈ ls, x ≠ y → ¬ G.Adj x y → (w = x ∨ w = y)) := by
        intro ls; induction ls with
        | nil =>
          intro iv pr _ hiv2
          simp only [cliquesAtVertex.findMissing, List.length_nil, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
          refine ⟨le_refl pr, hiv2, by simp, fun S hS w => by simp [hS]⟩
        | cons a rest ih =>
          intro iv pr hnd hiv2
          have ⟨hanot, hnd_r⟩ := List.nodup_cons.mp hnd
          have hinner : ∀ (rs : List (Fin N)) (cur : Option (Finset (Fin N))) (p : ℕ),
              (∀ S, cur = some S → S.card ≤ 2) → a ∉ rs →
              let ir := cliquesAtVertex.findMissing.inner G a rs cur p
              ir.2 ≤ p + rs.length ∧
              (∀ S, ir.1 = some S → S.card ≤ 2) ∧
              (ir.1 = none ↔ cur = none ∧ ∀ b ∈ rs, G.Adj a b) ∧
              (∀ S, ir.1 = some S → ∀ w : Fin N, w ∈ S ↔
                (match cur with | none => True | some S0 => w ∈ S0) ∧
                ∀ b ∈ rs, ¬ G.Adj a b → (w = a ∨ w = b)) := by
            intro rs; induction rs with
            | nil =>
              intro cur p hc2 _
              simp only [cliquesAtVertex.findMissing.inner, List.length_nil, Nat.add_zero]
              refine ⟨le_refl p, hc2, by simp, fun S hS w => by simp [hS]⟩
            | cons b rs' ihr =>
              intro cur p hc2 hanot'
              have hanot_rs' : a ∉ rs' := fun h => hanot' (List.mem_cons_of_mem b h)
              unfold cliquesAtVertex.findMissing.inner
              by_cases hab : G.Adj a b
              · simp only [eq_true hab, ↓reduceIte]
                have h1 := ihr cur (p + 1) hc2 hanot_rs'
                refine ⟨by have := h1.1; rw [List.length_cons]; omega, h1.2.1, ?_, fun S hS w => ?_⟩
                · rw [h1.2.2.1]; constructor
                  · rintro ⟨hc, hall⟩; exact ⟨hc, fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hab; exact hall x hx'⟩
                  · rintro ⟨hc, hall⟩; exact ⟨hc, fun x hx => hall x (List.mem_cons_of_mem b hx)⟩
                · rw [h1.2.2.2 S hS w]; constructor
                  · rintro ⟨hc, hall⟩; exact ⟨hc, fun x hx hna => by rcases List.mem_cons.mp hx with rfl | hx'; exact absurd hab hna; exact hall x hx' hna⟩
                  · rintro ⟨hc, hall⟩; exact ⟨hc, fun x hx hna => hall x (List.mem_cons_of_mem b hx) hna⟩
              · simp only [eq_false hab, ↓reduceIte]
                let pair : Finset (Fin N) := {a, b}
                let next := match cur with | none => some pair | some S => some (S ∩ pair)
                have hnext2 : ∀ S, next = some S → S.card ≤ 2 := by
                  intro S hS; cases cur with
                  | none => simp only [next, Option.some.injEq] at hS; subst hS; exact Finset.card_le_two
                  | some S0 => simp only [next, Option.some.injEq] at hS; subst hS; exact le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_le_two
                have h1 := ihr next (p + 1) hnext2 hanot_rs'
                refine ⟨by have := h1.1; dsimp only [next, pair] at this; rw [List.length_cons]; omega, h1.2.1, ?_, fun S hS w => ?_⟩
                · rw [h1.2.2.1]
                  have hne_next : next ≠ none := by cases cur <;> simp [next]
                  exact ⟨fun ⟨hn, _⟩ => absurd hn hne_next, fun ⟨_, hall⟩ => absurd (hall b List.mem_cons_self) hab⟩
                · rw [h1.2.2.2 S hS w]
                  cases cur with
                  | none =>
                    simp only [next, pair, Finset.mem_insert, Finset.mem_singleton, true_and]
                    exact ⟨fun ⟨hw, hall⟩ x hx hna => by rcases List.mem_cons.mp hx with rfl | hx'; exact hw; exact hall x hx' hna,
                           fun hall => ⟨hall b List.mem_cons_self hab, fun x hx hna => hall x (List.mem_cons_of_mem b hx) hna⟩⟩
                  | some S0 =>
                    simp only [next, pair, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                    exact ⟨fun ⟨⟨hw0, hwp⟩, hall⟩ => ⟨hw0, fun x hx hna => by rcases List.mem_cons.mp hx with rfl | hx'; exact hwp; exact hall x hx' hna⟩,
                           fun ⟨hw0, hall⟩ => ⟨⟨hw0, hall b List.mem_cons_self hab⟩, fun x hx hna => hall x (List.mem_cons_of_mem b hx) hna⟩⟩
          simp only [cliquesAtVertex.findMissing]
          have h1 := hinner rest iv pr hiv2 hanot
          set ir := cliquesAtVertex.findMissing.inner G a rest iv pr
          have hrec := ih ir.1 ir.2 hnd_r h1.2.1
          have htri_step := pair_probe_step rest.length
          refine ⟨by have hi := h1.1; have ht := hrec.1; rw [List.length_cons, Nat.add_sub_cancel]; omega, hrec.2.1, ?_, fun S hS w => ?_⟩
          · rw [hrec.2.2.1, h1.2.2.1]; constructor
            · rintro ⟨⟨hiv, har⟩, hrr⟩
              refine ⟨hiv, fun x hx y hy hxy => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
              · exact absurd rfl hxy
              · exact har y hy'
              · exact (har x hx').symm
              · exact hrr x hx' y hy' hxy
            · rintro ⟨hiv, hall⟩
              exact ⟨⟨hiv, fun b hb => hall a List.mem_cons_self b (List.mem_cons_of_mem a hb) (fun h => hanot (h ▸ hb))⟩,
                     fun x hx y hy hxy => hall x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy⟩
          · rw [hrec.2.2.2 S hS w]
            cases hir1 : ir.1 with
            | none =>
              have ⟨hiv0, har⟩ := h1.2.2.1.mp hir1
              rw [hiv0]; simp only [true_and]
              constructor
              · intro hrr x hx y hy hxy hna
                rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
                · exact absurd rfl hxy
                · exact absurd (har y hy') hna
                · exact absurd (har x hx').symm hna
                · exact hrr x hx' y hy' hxy hna
              · intro hall x hx y hy hxy hna
                exact hall x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy hna
            | some S1 =>
              change (w ∈ S1 ∧ _) ↔ _
              rw [h1.2.2.2 S1 hir1 w]
              constructor
              · rintro ⟨⟨hiv_w, har⟩, hrr⟩
                refine ⟨hiv_w, fun x hx y hy hxy hna => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
                · exact absurd rfl hxy
                · exact har y hy' hna
                · exact (har x hx' (fun h => hna h.symm)).symm
                · exact hrr x hx' y hy' hxy hna
              · rintro ⟨hiv_w, hall⟩
                exact ⟨⟨hiv_w, fun b hb hna => hall a List.mem_cons_self b (List.mem_cons_of_mem a hb) (fun h => hanot (h ▸ hb)) hna⟩,
                       fun x hx y hy hxy hna => hall x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy hna⟩
      have hres := hmiss nl none 0 (nbrs.sort_nodup (· ≤ ·)) (fun _ h => by cases h)
      have hnl_len : nl.length = nbrs.card := Finset.length_sort _
      have hpr_le : (cliquesAtVertex.findMissing G nl none 0).2 ≤ alive.card * (alive.card - 1) / 2 := by
        have h0 := hres.1; rw [Nat.zero_add, hnl_len] at h0
        exact le_trans h0 (htri_le nbrs.card (by omega))
      -- `findMissing` MUST return `some iv`, because `insert v nbrs` has size `r + 1` and `G[alive]` is `K_{r+1}`-free!
      cases hiv : (cliquesAtVertex.findMissing G nl none 0).1 with
      | none =>
        exfalso
        have hall := (hres.2.2.1.mp hiv).2
        refine hKfree (insert v nbrs) (Finset.insert_subset hv hnbrs_sub)
          (by rw [Finset.card_insert_of_notMem hvNotN, hd2]) ?_
        intro u hu w hw huw
        rcases Finset.mem_insert.mp hu with rfl | huN <;> rcases Finset.mem_insert.mp hw with rfl | hwN
        · exact absurd rfl huw
        · exact ((mem_nbrsIn G).mp hwN).2
        · exact ((mem_nbrsIn G).mp huN).2.symm
        · exact hall u ((Finset.mem_sort (· ≤ ·)).mpr huN) w ((Finset.mem_sort (· ≤ ·)).mpr hwN) huw
      | some iv =>
        dsimp only
        have hiv2 := hres.2.1 iv hiv
        have hiv_iff := hres.2.2.2 iv hiv
        -- Every `w ∈ iv` belongs to `nbrs` (since `iv ⊆ {a, b} ⊆ nbrs` for the first missing pair)!
        have hiv_sub : iv ⊆ nbrs := by
          intro w hw
          have hne_none : (cliquesAtVertex.findMissing G nl none 0).1 ≠ none := by rw [hiv]; simp
          have hex_na : ∃ x ∈ nl, ∃ y ∈ nl, x ≠ y ∧ ¬ G.Adj x y := by
            by_contra hall; push Not at hall
            exact hne_none (hres.2.2.1.mpr ⟨rfl, hall⟩)
          obtain ⟨x, hx, y, hy, hxy, hna⟩ := hex_na
          rcases ((hiv_iff w).mp hw).2 x hx y hy hxy hna with rfl | rfl
          · exact (Finset.mem_sort (· ≤ ·)).mp hx
          · exact (Finset.mem_sort (· ≤ ·)).mp hy
        refine ⟨by rw [List.length_map, Finset.length_sort]; exact hiv2, hpr_le, ?_, ?_⟩
        · intro Q hQ
          obtain ⟨w, hw_s, rfl⟩ := List.mem_map.mp hQ
          have hw_iv : w ∈ iv := (Finset.mem_sort (· ≤ ·)).mp hw_s
          have hwN : w ∈ nbrs := hiv_sub hw_iv
          refine ⟨Finset.insert_subset hv (Subset.trans (Finset.erase_subset w nbrs) hnbrs_sub),
                  by rw [Finset.card_insert_of_notMem (fun h => hvNotN (Finset.mem_of_mem_erase h)),
                         Finset.card_erase_of_mem hwN, hd2]; omega, ?_⟩
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · exact ((mem_nbrsIn G).mp (Finset.mem_of_mem_erase hy')).2
          · exact ((mem_nbrsIn G).mp (Finset.mem_of_mem_erase hx')).2.symm
          · by_contra hna
            have hxw : x ≠ w := (Finset.mem_erase.mp hx').1
            have hyw : y ≠ w := (Finset.mem_erase.mp hy').1
            have := ((hiv_iff w).mp hw_iv).2 x ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_of_mem_erase hx'))
              y ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_of_mem_erase hy')) hxy hna
            rcases this with rfl | rfl
            · exact hxw rfl
            · exact hyw rfl
        · intro Q hQa hvQ hQc hQcl
          have hsub : Q.erase v ⊆ nbrs := fun u hu =>
            (mem_nbrsIn G).mpr ⟨hQa (Finset.mem_of_mem_erase hu),
              hQcl v hvQ u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1.symm⟩
          have hdiff1 : (nbrs \ Q.erase v).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, hd2, Finset.card_erase_of_mem hvQ, hQc]; omega
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff1
          have hwN : w ∈ nbrs := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
          have hQer : nbrs.erase w = Q.erase v := by
            ext z; rw [Finset.mem_erase]; constructor
            · rintro ⟨hzw, hzN⟩; by_contra hzNot
              have : z ∈ nbrs \ Q.erase v := Finset.mem_sdiff.mpr ⟨hzN, hzNot⟩
              rw [hw_eq, Finset.mem_singleton] at this; exact hzw this
            · intro hz; refine ⟨fun hzw => (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).2 (hzw ▸ hz), hsub hz⟩
          have hw_iv : w ∈ iv := (hiv_iff w).mpr ⟨trivial, fun x hx y hy hxy hna => by
            by_contra hneither; push Not at hneither
            have hxQ : x ∈ Q.erase v := hQer ▸ Finset.mem_erase.mpr ⟨Ne.symm hneither.1, (Finset.mem_sort (· ≤ ·)).mp hx⟩
            have hyQ : y ∈ Q.erase v := hQer ▸ Finset.mem_erase.mpr ⟨Ne.symm hneither.2, (Finset.mem_sort (· ≤ ·)).mp hy⟩
            exact hna (hQcl x (Finset.mem_of_mem_erase hxQ) y (Finset.mem_of_mem_erase hyQ) hxy)⟩
          exact List.mem_map.mpr ⟨w, (Finset.mem_sort (· ≤ ·)).mpr hw_iv, by rw [hQer, Finset.insert_erase hvQ]⟩
    · simp only [eq_false hd2, ↓reduceIte]
      refine ⟨by simp, by omega, fun _ h => by simp at h, fun Q hQa hvQ hQc hQcl => ?_⟩
      exfalso
      have hsub : Q.erase v ⊆ nbrs := fun u hu =>
        (mem_nbrsIn G).mpr ⟨hQa (Finset.mem_of_mem_erase hu),
          hQcl v hvQ u (Finset.mem_of_mem_erase hu) (Finset.mem_erase.mp hu).1.symm⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvQ, hQc] at hle
      have hdv : nbrs.card ≤ r := hdle
      omega

/-- One-list exhaustive `r`-clique removal (`main.tex` lines 2212–2234):
builds the complete list of `≤ 2 * V.card` clique records first, then scans it once, deleting each
available clique. Returns `(surviving, scans, probes)`. -/
def removeCliquesOnePass (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) : Finset (Fin N) × ℕ × ℕ :=
  let rec collect (vs : List (Fin N)) (acc : List (Finset (Fin N))) (pr : ℕ) :
      List (Finset (Fin N)) × ℕ :=
    match vs with
    | [] => (acc, pr)
    | v :: rest =>
      let found := cliquesAtVertex G V r v
      collect rest (acc ++ found.1) (pr + found.2)
  let rec consume (qs : List (Finset (Fin N))) (cur : Finset (Fin N)) (sc : ℕ) :
      Finset (Fin N) × ℕ :=
    match qs with
    | [] => (cur, sc)
    | Q :: rest =>
      if Q ⊆ cur then consume rest (cur \ Q) (sc + 1)
      else consume rest cur (sc + 1)
  let records := collect (V.sort (· ≤ ·)) [] 0
  let result := consume records.1 V 0
  (result.1, result.2, records.2)

lemma removeCliquesOnePass_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hDeg : ∀ v ∈ V, degIn G V v ≤ r)
    (hKfree : ∀ Q ⊆ V, Q.card = r + 1 → ¬ IsCliqueIn G Q)
    (hnotmpl : ∀ T ∈ templatesFor r, ∀ H ⊆ V, ¬ IsInducedCopy G T H) :
    let res := removeCliquesOnePass G V r
    res.1 ⊆ V ∧
    res.2.1 ≤ 2 * V.card ∧
    res.2.2 ≤ V.card ^ 3 / 2 ∧
    (HasBasicDecomp G V r ↔ res.1 = ∅) := by
  simp only [removeCliquesOnePass]
  have hcol : ∀ (vs : List (Fin N)) (acc : List (Finset (Fin N))) (pr : ℕ),
      (∀ v ∈ vs, v ∈ V) →
      (∀ Q ∈ acc, Q ⊆ V ∧ Q.card = r ∧ IsCliqueIn G Q) →
      let res := removeCliquesOnePass.collect G V r vs acc pr
      res.1.length ≤ acc.length + 2 * vs.length ∧
      res.2 ≤ pr + vs.length * (V.card * (V.card - 1) / 2) ∧
      (∀ Q ∈ res.1, Q ⊆ V ∧ Q.card = r ∧ IsCliqueIn G Q) ∧
      (∀ Q, Q ∈ acc ∨ (∃ v ∈ vs, Q ⊆ V ∧ v ∈ Q ∧ Q.card = r ∧ IsCliqueIn G Q) → Q ∈ res.1) := by
    intro vs; induction vs with
    | nil =>
      intro acc pr _ hacc
      simp only [removeCliquesOnePass.collect, List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      exact ⟨le_refl _, le_refl _, hacc, fun Q h => h.resolve_right (by simp)⟩
    | cons v rest ih =>
      intro acc pr hvs hacc
      unfold removeCliquesOnePass.collect
      have hvV : v ∈ V := hvs v List.mem_cons_self
      have h1 := cliquesAtVertex_spec G (by omega : 2 ≤ r) hKfree hvV (hDeg v hvV)
      set c1 := cliquesAtVertex G V r v
      have hrec := ih (acc ++ c1.1) (pr + c1.2) (fun u hu => hvs u (List.mem_cons_of_mem v hu))
        (fun Q hQ => by rcases List.mem_append.mp hQ with h | h; exact hacc Q h; exact h1.2.2.1 Q h)
      refine ⟨by simp only [List.length_cons, List.length_append] at hrec ⊢; have := h1.1; omega,
              by simp only [List.length_cons]; have := h1.2.1; have := hrec.2.1; nlinarith,
              hrec.2.2.1, fun Q hQ => hrec.2.2.2 Q ?_⟩
      rcases hQ with h | ⟨u, hu, hQV, huQ, hQc, hQcl⟩
      · exact Or.inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact Or.inl (List.mem_append_right _ (h1.2.2.2 Q hQV huQ hQc hQcl))
        · exact Or.inr ⟨u, hu', hQV, huQ, hQc, hQcl⟩
  have hrec_res := hcol (V.sort (· ≤ ·)) [] 0 (fun v hv => (Finset.mem_sort (· ≤ ·)).mp hv) (fun _ h => by simp at h)
  set recs := removeCliquesOnePass.collect G V r (V.sort (· ≤ ·)) [] 0
  have hrecs_len : recs.1.length ≤ 2 * V.card := by
    have := hrec_res.1; rw [List.length_nil, Nat.zero_add, Finset.length_sort] at this; exact this
  have hrecs_pr : recs.2 ≤ V.card ^ 3 / 2 := by
    have h0 := hrec_res.2.1; rw [Nat.zero_add, Finset.length_sort] at h0
    have hdiv : V.card * (V.card * (V.card - 1) / 2) ≤ (V.card * (V.card * (V.card - 1))) / 2 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by
        calc V.card * (V.card * (V.card - 1) / 2) * 2
            = V.card * (V.card * (V.card - 1) / 2 * 2) := by ring
          _ ≤ V.card * (V.card * (V.card - 1)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ 2))
    have hmul : V.card * (V.card * (V.card - 1)) ≤ V.card ^ 3 := by
      have : V.card - 1 ≤ V.card := Nat.sub_le _ _
      calc V.card * (V.card * (V.card - 1)) ≤ V.card * (V.card * V.card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
        _ = V.card ^ 3 := by ring
    exact le_trans h0 (le_trans hdiv (Nat.div_le_div_right hmul))
  have hcons : ∀ (qs : List (Finset (Fin N))) (cur : Finset (Fin N)) (sc : ℕ),
      cur ⊆ V →
      (∀ Q ∈ qs, Q ⊆ V ∧ Q.card = r ∧ IsCliqueIn G Q) →
      let res := removeCliquesOnePass.consume qs cur sc
      res.1 ⊆ cur ∧
      res.2 = sc + qs.length ∧
      (HasBasicDecomp G cur r ↔ HasBasicDecomp G res.1 r) ∧
      (∀ Q ∈ qs, ¬ (Q ⊆ res.1)) := by
    intro qs; induction qs with
    | nil =>
      intro cur sc _ _
      dsimp only [removeCliquesOnePass.consume]
      exact ⟨Subset.refl cur, by simp, Iff.rfl, fun _ h => by simp at h⟩
    | cons Q rest ih =>
      intro cur sc hcurV hqs
      unfold removeCliquesOnePass.consume
      have ⟨_, hQc, hQcl⟩ := hqs Q List.mem_cons_self
      by_cases hQsub : Q ⊆ cur
      · simp only [eq_true hQsub, ↓reduceIte]
        have hrec := ih (cur \ Q) (sc + 1) (Subset.trans Finset.sdiff_subset hcurV)
          (fun R hR => hqs R (List.mem_cons_of_mem Q hR))
        have hDeg_cur : ∀ v ∈ cur, degIn G cur v ≤ r := fun v hv => le_trans (degIn_mono G hcurV v) (hDeg v (hcurV hv))
        have hiff : HasBasicDecomp G cur r ↔ HasBasicDecomp G (cur \ Q) r := by
          constructor
          · rintro ⟨ps, hpw, hcov, hall⟩
            obtain ⟨P, hPmem, hQeq⟩ := clique_is_whole_part_when_no_template G hr hDeg_cur hpw hcov hall
              (fun T hT H hH => hnotmpl T hT H (Subset.trans hH hcurV)) hQsub hQc hQcl
            rw [hQeq]; exact hasBasicDecomp_sdiff_part G hpw hcov hall hPmem
          · intro hbd'; exact hasBasicDecomp_of_insert_part G hQsub (Or.inl ⟨hQc, hQcl⟩) hbd'
        refine ⟨Subset.trans hrec.1 Finset.sdiff_subset, by have := hrec.2.1; rw [List.length_cons]; omega,
                hiff.trans hrec.2.2.1, fun R hR hRsub => ?_⟩
        rcases List.mem_cons.mp hR with heq | hR'
        · subst R
          obtain ⟨x, hxQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
          exact (Finset.mem_sdiff.mp (hrec.1 (hRsub hxQ))).2 hxQ
        · exact hrec.2.2.2 R hR' hRsub
      · simp only [eq_false hQsub, ↓reduceIte]
        have hrec := ih cur (sc + 1) hcurV (fun R hR => hqs R (List.mem_cons_of_mem Q hR))
        refine ⟨hrec.1, by have := hrec.2.1; rw [List.length_cons]; omega, hrec.2.2.1, fun R hR hRsub => ?_⟩
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact hQsub (Subset.trans hRsub hrec.1)
        · exact hrec.2.2.2 R hR' hRsub
  have hfin := hcons recs.1 V 0 (Subset.refl V) hrec_res.2.2.1
  have hscan := hfin.2.1
  rw [Nat.zero_add] at hscan
  refine ⟨hfin.1, le_trans (le_of_eq hscan) hrecs_len, hrecs_pr, ?_⟩
  rw [hfin.2.2.1]
  constructor
  · rintro ⟨ps, hpw, hcov, hall⟩
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨P, hPmem, _⟩ := mem_decomp_exists_part hcov hx
    have hPsub : P ⊆ (removeCliquesOnePass.consume recs.1 V 0).1 := part_subset_of_cov hcov hPmem
    rcases hall P hPmem with ⟨hPc, hPcl⟩ | ⟨T, hTmem, hcopy⟩
    · obtain ⟨v, hvP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      have hPmem_recs : P ∈ recs.1 := hrec_res.2.2.2 P (Or.inr ⟨v, (Finset.mem_sort (· ≤ ·)).mpr (hfin.1 (hPsub hvP)),
        Subset.trans hPsub hfin.1, hvP, hPc, hPcl⟩)
      exact hfin.2.2.2 P hPmem_recs hPsub
    · exact hnotmpl T hTmem P (Subset.trans hPsub hfin.1) hcopy
  · intro hemp; rw [hemp]; exact ⟨[], List.Pairwise.nil, rfl, fun _ h => by simp at h⟩

/-- **Complete `O(n^3)` Basic-Decomposability Recognizer (`lem:rigid`)**:
rejects `Δ > r`, runs one pass per nonclique template in `templatesFor r`, then one pass over all
`r`-clique records, and accepts iff nothing remains! -/
def isBasicDecomposable (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) : Bool × DecisionCost :=
  if decide (∀ v ∈ V, degIn G V v ≤ r) then
    let r1 := removeAllTemplates G V r
    let r2 := removeCliquesOnePass G r1.1 r
    (decide (r2.1 = ∅), ⟨r1.2.1, r2.2.1, r1.2.2 + r2.2.2⟩)
  else
    (false, ⟨0, 0, 0⟩)

/-- **Full Specification of `isBasicDecomposable`** (exact iff + strict `DecisionCost` sub-budget)! -/
theorem isBasicDecomposable_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hKfree : ∀ Q ⊆ V, Q.card = r + 1 → ¬ IsCliqueIn G Q) :
    let res := isBasicDecomposable G V r
    (res.1 = true ↔ (∀ v ∈ V, degIn G V v ≤ r) ∧ HasBasicDecomp G V r) ∧
    res.2.templateTrials ≤ 6 * (2 * 5 ^ 11 - 2) * V.card ∧
    res.2.scans ≤ 2 * V.card ∧
    res.2.probes ≤ V.card ^ 3 / 2 + 11 * res.2.templateTrials := by
  unfold isBasicDecomposable
  by_cases hDeg : ∀ v ∈ V, degIn G V v ≤ r
  · simp only [decide_eq_true hDeg, ↓reduceIte]
    have h1 := removeAllTemplates_spec G hr hDeg
    set r1 := removeAllTemplates G V r
    have hDeg1 : ∀ v ∈ r1.1, degIn G r1.1 v ≤ r := fun v hv => le_trans (degIn_mono G h1.1 v) (hDeg v (h1.1 hv))
    have hKfree1 : ∀ Q ⊆ r1.1, Q.card = r + 1 → ¬ IsCliqueIn G Q := fun Q hQ => hKfree Q (Subset.trans hQ h1.1)
    have h2 := removeCliquesOnePass_spec G hr hDeg1 hKfree1 h1.2.2.2.2
    set r2 := removeCliquesOnePass G r1.1 r
    have hcard1 : r1.1.card ≤ V.card := Finset.card_le_card h1.1
    refine ⟨?_, h1.2.1, le_trans h2.2.1 (Nat.mul_le_mul_left 2 hcard1), ?_⟩
    · rw [decide_eq_true_iff, ← h2.2.2.2, ← h1.2.2.2.1]
      exact ⟨fun h => ⟨hDeg, h⟩, And.right⟩
    · have hpow3 : r1.1.card ^ 3 ≤ V.card ^ 3 := Nat.pow_le_pow_left hcard1 3
      have hpr2 : r2.2.2 ≤ V.card ^ 3 / 2 := le_trans h2.2.2.1 (Nat.div_le_div_right hpow3)
      rw [Nat.add_comm (V.card ^ 3 / 2)]
      exact Nat.add_le_add h1.2.2.1 hpr2
  · have hnd : ¬ decide (∀ v ∈ V, degIn G V v ≤ r) = true :=
      fun h => hDeg (of_decide_eq_true h)
    simp only [hnd]
    exact ⟨⟨(fun h => by cases h), fun ⟨hd, _⟩ => absurd hd hDeg⟩,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

end Templates
end KKMS
