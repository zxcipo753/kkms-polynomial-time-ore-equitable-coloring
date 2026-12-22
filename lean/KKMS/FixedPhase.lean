module

public import KKMS.FixedSchedule
public import KKMS.TwoColorOrient

@[expose] public section

/-! A phase starts from a near coloring. Run the move-path test before
constructing a smaller palette. Its failure supplies the payer set,
the capacity inequality and the smaller maximum degree. -/

namespace KKMS.FixedPhase

open Finset SimpleGraph

variable {n r s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {c : Fin n → Fin r} {S L : Fin r}

def payers (V : Finset (Fin n)) (c : Fin n → Fin r) (S : Fin r) :=
  V.filter fun x => c x ∉ accessibleClasses G V r c S

def colors (V : Finset (Fin n)) (c : Fin n → Fin r) (S : Fin r) :=
  univ \ accessibleClasses G V r c S

def shift (V : Finset (Fin n)) (c : Fin n → Fin r) (S L : Fin r) :
    Option (Fin n → Fin r) :=
  if L ∈ accessibleClasses G V r c S then
    (findMovePath G V r c L S).map (applyMovePath G V c)
  else none

structure Near (V : Finset (Fin n)) (c : Fin n → Fin r) (s : ℕ) (S L : Fin r) : Prop where
  proper : IsProperOn G V r c
  ne : S ≠ L
  short : (colorClassOn V c S).card + 1 = s
  long : (colorClassOn V c L).card = s + 1
  full : ∀ j, j ≠ S → j ≠ L → (colorClassOn V c j).card = s

theorem shift_spec (h : Near G V c s S L) :
    (shift G V c S L = none ↔ L ∉ accessibleClasses G V r c S) ∧
      ∀ g, shift G V c S L = some g → IsEqualOn G V r g := by
  unfold shift
  by_cases ha : L ∈ accessibleClasses G V r c S
  · obtain ⟨p, hp, hmp_p, hp1, hp0, hplast⟩ := (accessibleClasses_spec G V r c S).2.2 L ha
    rw [ite_eq_left ha, hp, Option.map_some]
    refine ⟨iff_of_false (Option.some_ne_none _) (fun hn => hn ha), ?_⟩
    intro g hg
    cases hg
    obtain ⟨hprop, hSL_ne, hS0c, hL0c, hrest0⟩ := h
    have hp2 : 2 ≤ p.length := by
      by_contra hlt; have h1 : p.length = 1 := by omega
      have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
      rw [hp0, hplast] at this; exact hSL_ne this.symm
    obtain ⟨hprop', _, hchg⟩ := applyMovePath_spec G hprop hmp_p hp1
    obtain ⟨_, hLdec, hSinc, hrest_eq⟩ := hchg hp2
    rw [hp0] at hLdec hrest_eq; rw [hplast] at hSinc hrest_eq
    have hcards : ∀ j : Fin r, (colorClassOn V (applyMovePath G V c p) j).card = s := fun j => by
      by_cases hjS : j = S
      · subst hjS; omega
      · by_cases hjL : j = L
        · subst hjL; omega
        · rw [hrest_eq j hjL hjS]; exact hrest0 j hjS hjL
    exact ⟨hprop', fun i j => by rw [hcards i, hcards j]⟩
  rw [ite_eq_right ha]
  exact ⟨iff_of_true rfl ha, fun _ e => by cases e⟩

theorem contacts {x} (hx : x ∈ payers G V c S) {i} (hi : i ∈ accessibleClasses G V r c S) :
    ∃ y ∈ colorClassOn V c i, G.Adj x y := by
  obtain ⟨hxV, hm⟩ := mem_filter.mp hx
  exact (accessibleClasses_spec G V r c S).2.1 (c x) hm i hi x (mem_filter.mpr ⟨hxV, rfl⟩)

theorem size (h : Near G V c s S L) (hn : shift G V c S L = none) :
    (payers G V c S).card = (colors G V c S).card * s + 1 := by
  let I := colors G V c S
  have hl : L ∈ I := mem_sdiff.mpr ⟨mem_univ _, (shift_spec G h).1.mp hn⟩
  have hs : S ∉ I := fun hm => (mem_sdiff.mp hm).2 (accessibleClasses_spec G V r c S).1
  have heq : payers G V c S = V.filter (fun x => c x ∈ I) := by
    ext x
    simp [payers, I, colors]
  have hsum : (∑ i ∈ I, (colorClassOn V c i).card) = (payers G V c S).card := by
    rw [heq]
    exact sum_card_fiberwise_eq_card_filter (s := V) (t := I) (g := c)
  have hfix : (∑ i ∈ I.erase L, (colorClassOn V c i).card) = (I.erase L).card * s := by
    calc _ = ∑ _i ∈ I.erase L, s := by
            apply sum_congr rfl
            intro i hi
            obtain ⟨hil, him⟩ := mem_erase.mp hi
            exact h.full i (fun e => hs (e ▸ him)) hil
         _ = _ := by simp
  rw [← hsum, ← add_sum_erase _ _ hl, h.long, hfix]
  change s + 1 + _ = I.card * s + 1
  have hcard : I.card = (I.erase L).card + 1 := by
    rw [card_erase_of_mem hl, Nat.sub_add_cancel (card_pos.mpr ⟨L, hl⟩)]
  rw [hcard, Nat.succ_mul]
  omega

theorem capacity (h : Near G V c s S L) (hn : shift G V c S L = none)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) :
    (colors G V c S).card * s + 1 ≤ r * (s - 1) := by
  let P := payers G V c S
  let C := colorClassOn V c S
  have hp : P ⊆ V := filter_subset _ _
  have hs : C.card = s - 1 := by have : C.card + 1 = s := h.short; omega
  rw [← size G h hn]
  calc P.card = ∑ _x ∈ P, (1 : ℕ) := by simp
       _ ≤ crossEdges G P C := by
         apply sum_le_sum
         intro x hx
         obtain ⟨y, hy, he⟩ := contacts G hx (accessibleClasses_spec G V r c S).1
         exact card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨hy, he⟩⟩
       _ = crossEdges G C P := crossEdges_comm G P C
       _ ≤ ∑ _y ∈ C, r := by
         apply sum_le_sum
         intro y hy
         exact (degIn_mono G hp y).trans (hd y (mem_filter.mp hy).1)
       _ = r * (s - 1) := by rw [sum_const, smul_eq_mul, hs, mul_comm]

theorem induced_degree (hd : ∀ x ∈ V, degIn G V x ≤ r) {x}
    (hx : x ∈ payers G V c S) :
    degIn G (payers G V c S) x ≤ (colors G V c S).card := by
  let P := payers G V c S
  have hp : P ⊆ V := filter_subset _ _
  have hs : accessibleClasses G V r c S ⊆ (nbrsIn G (V \ P) x).image c := by
    intro i hi
    obtain ⟨y, hy, hxy⟩ := contacts G hx hi
    obtain ⟨hyV, hyi⟩ := mem_filter.mp hy
    have hyn : y ∉ P := fun hm => (mem_filter.mp hm).2 (hyi.symm ▸ hi)
    exact mem_image.mpr ⟨y, (mem_nbrsIn G).mpr ⟨mem_sdiff.mpr ⟨hyV, hyn⟩, hxy⟩, hyi⟩
  have h1 : (accessibleClasses G V r c S).card ≤ degIn G (V \ P) x :=
    (card_le_card hs).trans card_image_le
  have h2 := degIn_sdiff G hp x
  have h3 := hd x (hp hx)
  change degIn G P x ≤ (colors G V c S).card
  rw [colors, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

/-- A phase computes its own short and long labels. -/
def route (V : Finset (Fin n)) (s : ℕ) (c : Fin n → Fin r) : Option (Fin n → Fin r) :=
  let cols := List.finRange r
  match cols.find? (fun i => decide ((colorClassOn V c i).card + 1 = s)),
      cols.find? (fun i => decide ((colorClassOn V c i).card = s + 1)) with
  | some i, some j => shift G V c i j
  | _, _ => none

omit [DecidableRel G.Adj] in
theorem labels {iS0 iL0 : Fin r} (h : Near G V c s iS0 iL0) :
    (List.finRange r).find? (fun i => decide ((colorClassOn V c i).card + 1 = s)) = some iS0 ∧
    (List.finRange r).find? (fun i => decide ((colorClassOn V c i).card = s + 1)) = some iL0 := by
  obtain ⟨_, _, hS0c, hL0c, hrest0⟩ := h
  set cols : List (Fin r) := List.finRange r
  have hfindS : cols.find? (fun i => decide ((colorClassOn V c i).card + 1 = s)) = some iS0 := by
    cases hf : cols.find? (fun i => decide ((colorClassOn V c i).card + 1 = s)) with
    | none =>
      exact False.elim (List.find?_eq_none.mp hf iS0 (List.mem_finRange iS0) (decide_eq_true hS0c))
    | some j =>
      have hj := List.find?_some hf; simp only [decide_eq_true_eq] at hj
      congr 1; by_contra hne
      by_cases hjl : j = iL0
      · subst hjl; omega
      · have := hrest0 j hne hjl; omega
  have hfindL : cols.find? (fun i => decide ((colorClassOn V c i).card = s + 1)) = some iL0 := by
    cases hf : cols.find? (fun i => decide ((colorClassOn V c i).card = s + 1)) with
    | none =>
      exact False.elim (List.find?_eq_none.mp hf iL0 (List.mem_finRange iL0) (decide_eq_true hL0c))
    | some j =>
      have hj := List.find?_some hf; simp only [decide_eq_true_eq] at hj
      congr 1; by_contra hne
      by_cases hjs : j = iS0
      · subst hjs; omega
      · have := hrest0 j hjs hne; omega
  exact ⟨hfindS, hfindL⟩

theorem route_eq (h : Near G V c s S L) : route G V s c = shift G V c S L := by
  obtain ⟨hs, hl⟩ := labels G h
  unfold route
  dsimp only
  rw [hs, hl]

theorem route_spec (hr : 3 ≤ r) (hc : V.card = r * s) (hn : IsNearOn G V r c) :
    (∀ g, route G V s c = some g → IsEqualOn G V r g) ∧
    (route G V s c = none → ∃ S L, Near G V c s S L ∧ shift G V c S L = none) := by
  obtain ⟨iS0, iL0, hSL_ne, hS0c, hL0c, hrest0⟩ := nearOn_base_card (by omega) hc hn
  have h : Near G V c s iS0 iL0 := ⟨hn.1, hSL_ne, hS0c, hL0c, hrest0⟩
  obtain ⟨hfindS, hfindL⟩ := labels G h
  unfold route
  dsimp only
  rw [hfindS, hfindL]
  exact ⟨(shift_spec G h).2, fun he => ⟨iS0, iL0, h, he⟩⟩

theorem stalled (hr : 3 ≤ r) (hc : V.card = r * s) (hn : IsNearOn G V r c)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hm : route G V s c = none) :
    ∃ S L, Near G V c s S L ∧
      let b := (colors G V c S).card
      let P := payers G V c S
      1 ≤ b ∧ b < r ∧ P.card = b * s + 1 ∧ b * s + 1 ≤ r * (s - 1) ∧
      (∀ x ∈ P, degIn G P x ≤ b) ∧
      ∀ x ∈ P, ∀ i ∈ accessibleClasses G V r c S, ∃ y ∈ colorClassOn V c i, G.Adj x y := by
  obtain ⟨S, L, h, he⟩ := (route_spec G hr hc hn).2 hm
  have hl : L ∈ colors G V c S := mem_sdiff.mpr ⟨mem_univ _, (shift_spec G h).1.mp he⟩
  have hpos := card_pos.mpr (show (accessibleClasses G V r c S).Nonempty from
    ⟨S, (accessibleClasses_spec G V r c S).1⟩)
  have hlt : (colors G V c S).card < r := by
    rw [colors, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  exact ⟨S, L, h, card_pos.mpr ⟨L, hl⟩, hlt, size G h he, capacity G h he hd,
    fun _ hx => induced_degree G hd hx, fun _ hx _ hi => contacts G hx hi⟩

end KKMS.FixedPhase
