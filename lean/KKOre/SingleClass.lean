module

public import KKOre.Basic
public import KKOre.AccessDom
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# One inaccessible class

We use the surplus name itself for the inaccessible side. A path is recorded
by its two vertex sets, its ends and a minimality property for closed subsets.
This representation also lets us compare paths in different colorings.
-/

@[expose] public section

open scoped Finset
open SimpleGraph
open KKOre.SpecGate

namespace KKOre
namespace SingleClass
open Classical
noncomputable section

set_option maxHeartbeats 800000

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {r s : ℕ} {c c' : V → Fin r} {S B X H P : Fin r} {v w x y : V}
  {A D E T : Finset V} {F O : Finset (Fin r)}

local notation "C" => colorClass
local notation "d" => degIn
local notation "N" => N_in

@[local simp] lemma memC : v ∈ C c X ↔ c v = X := by simp [colorClass]

@[local simp] lemma memN : w ∈ N G A v ↔ G.Adj v w ∧ w ∈ A := by
  simp [N_in]

lemma insert_sub {α : Type} [DecidableEq α] {i : α} {U W : Finset α}
    (hi : i ∈ W) (h : U ⊆ W) : insert i U ⊆ W := by
  intro j hj
  rcases Finset.mem_insert.mp hj with he | hj
  · exact he.symm ▸ hi
  exact h hj

lemma left_or {p q : Prop} (h : ¬ q → p) : p ∨ q := by
  by_cases hq : q
  · exact Or.inr hq
  exact Or.inl (h hq)

lemma subset_eq {α : Type} {U W : Finset α} (h : U = W) : U ⊆ W := by
  subst W
  exact Finset.Subset.refl _

lemma disjC (h : X ≠ H) : Disjoint (C c X) (C c H) := by
  rw [Finset.disjoint_left]
  simp only [memC]
  exact @fun _ a b => h (a.symm.trans b)

lemma subdeg (h : A ⊆ D) : d G A v ≤ d G D v :=
  Finset.card_le_card @fun _ hu => memN.mpr ⟨(memN.mp hu).1, h (memN.mp hu).2⟩

lemma le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    d G A v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma deg_pos (hw : w ∈ A) (e : G.Adj v w) : 1 ≤ d G A v :=
  Finset.card_pos.mpr ⟨w, memN.mpr ⟨e, hw⟩⟩

lemma unique (h : d G A v ≤ 1) (hx : x ∈ A) (ex : G.Adj v x)
    (hy : y ∈ A) (ey : G.Adj v y) : x = y :=
  Finset.card_le_one.mp h x (memN.mpr ⟨ex, hx⟩) y (memN.mpr ⟨ey, hy⟩)

lemma next_neighbor (h : 2 ≤ d G A v) (x : V) :
    ∃ y ∈ A, G.Adj v y ∧ y ≠ x := by
  by_contra hn
  have hl : d G A v ≤ 1 := by
    apply Finset.card_le_one.mpr
    have he : ∀ y ∈ N G A v, y = x := by
      intro y hy
      exact byContradiction fun h' => hn ⟨y, (memN.mp hy).2, (memN.mp hy).1, h'⟩
    exact @fun _ ha _ hb => (he _ ha).trans (he _ hb).symm
  omega

lemma two_cover (h : d G A v ≤ 2) (hx : x ∈ A) (ex : G.Adj v x)
    (hy : y ∈ A) (ey : G.Adj v y) (hne : x ≠ y) :
    ∀ u ∈ A, G.Adj v u → u = x ∨ u = y := by
  have he : N G A v = {x, y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact insert_sub (memN.mpr ⟨ex,hx⟩) (Finset.singleton_subset_iff.mpr (memN.mpr ⟨ey,hy⟩))
    · rw [Finset.card_insert_of_notMem (show x ∉ ({y} : Finset V) by simp [hne]),
        Finset.card_singleton]
      exact h
  intro u hu eu
  have hm := memN.mpr ⟨eu, hu⟩
  rw [he] at hm
  simpa using hm

lemma tight (ha : A ⊆ G.neighborFinset v) (hc : G.degree v ≤ A.card) :
    G.neighborFinset v = A :=
  (Finset.eq_of_subset_of_card_le ha (by rwa [card_neighborFinset_eq_degree])).symm

lemma sum_lower {α : Type} {U : Finset α} {a b : α → ℕ}
    (h : ∀ i ∈ U, a i ≤ b i) {i : α} (hi : i ∈ U) :
    (∑ j ∈ U, a j) + b i ≤ (∑ j ∈ U, b j) + a i := by
  have hl := Finset.sum_le_sum (s := U.erase i)
    (fun j hj => h j (Finset.mem_erase.mp hj).2)
  rw [← Finset.add_sum_erase _ a hi, ← Finset.add_sum_erase _ b hi]
  omega

/-- One contact with every name other than the source and a distinguished name. -/
lemma contacts (c : V → Fin r) (hne : X ≠ B)
    (hall : ∀ i, i ≠ X → i ≠ B → 1 ≤ d G (C c i) v) :
    r + d G (C c B) v ≤ G.degree v + 2 ∧
    (∀ i, i ≠ X → i ≠ B →
      r + d G (C c B) v + d G (C c i) v ≤ G.degree v + 3) := by
  let U := ((Finset.univ : Finset (Fin r)).erase X).erase B
  have hb : B ∈ (Finset.univ : Finset (Fin r)).erase X := by simp [hne.symm]
  have hs := sum_degIn_colorClass G c v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ X),
    ← Finset.add_sum_erase _ _ hb] at hs
  have hc : U.card + 2 = r := by
    have h₁ := Finset.card_erase_add_one hb
    have h₂ := Finset.card_erase_add_one (Finset.mem_univ X)
    rw [Finset.card_univ, Fintype.card_fin] at h₂
    unfold U
    omega
  have h : ∀ i ∈ U, 1 ≤ d G (C c i) v := fun i hi =>
    hall i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  have hl := Finset.sum_le_sum h
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hl
  have hl' : U.card ≤ ∑ j ∈ ((Finset.univ : Finset (Fin r)).erase X).erase B, d G (C c j) v := hl
  refine ⟨by omega, fun i hi hj => ?_⟩
  have hi' := sum_lower h (show i ∈ U by simp [U, hi, hj])
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hi'
  have hi'' : U.card + d G (C c i) v ≤
      (∑ j ∈ ((Finset.univ : Finset (Fin r)).erase X).erase B, d G (C c j) v) + 1 := hi'
  omega

structure Obstruction (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Prop where
  hr : 3 ≤ r
  ore : HasOreDegreeLe G (2 * r)
  fail : ¬ EquitablyColorableFin G r

/-- All names other than the surplus reach the vacancy. -/
structure One (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (c : V → Fin r) (S B : Fin r) : Prop extends Obstruction G r where
  near : IsNearColoring G r s c S B
  acc : ∀ i : Fin r, i ≠ B → i ∈ accClasses G c S

lemma of_count (g : Obstruction G r) (h : IsNearColoring G r s c S B)
    (hc : inaccCount G c S = 1) : One G s c S B := by
  refine ⟨g, h, fun i hi => ?_⟩
  by_contra hn
  exact hi (Finset.card_le_one.mp hc.le i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hn⟩)
    B (surplus_mem_inaccClasses h g.fail))

lemma One.neB (a : One G s c S B) {i : Fin r} (hi : i ∈ accClasses G c S) : i ≠ B :=
  fun he => (Finset.mem_sdiff.mp (surplus_mem_inaccClasses a.near a.fail)).2 (he ▸ hi)

lemma One.names (a : One G s c S B) : accClasses G c S = Finset.univ.erase B := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨a.neB, a.acc i⟩

lemma One.side (a : One G s c S B) : Bset G c S = C c B := by
  ext u
  simp [Bset, inaccClasses, a.names]

lemma One.contact (a : One G s c S B) (hv : v ∈ C c B) (hi : X ≠ B) :
    1 ≤ d G (C c X) v :=
  (meets_iff_degIn_pos ..).mp (Bset_meets_acc (show v ∈ Bset G c S by rw [a.side]; exact hv) (a.acc X hi))

lemma One.bound (a : One G s c S B) (hv : v ∈ C c B) (hi : X ≠ B) :
    r + d G (C c X) v ≤ G.degree v + 2 ∧
    (∀ i, i ≠ B → i ≠ X → r + d G (C c X) v + d G (C c i) v ≤ G.degree v + 3) :=
  contacts c hi.symm (fun _ hj _ => a.contact hv hj)

lemma One.low (a : One G s c S B) (hv : v ∈ C c B) : r ≤ G.degree v + 1 := by
  have := (a.bound hv a.near.1).1
  have := a.contact hv a.near.1
  omega

lemma One.forced (a : One G s c S B) (hx : x ∈ C c X) (hX : X ≠ B)
    (hm : ¬ IsMovable G c S x) :
    r + d G (C c B) x ≤ G.degree x + 2 ∧
    (∀ i, i ≠ X → i ≠ B → r + d G (C c B) x + d G (C c i) x ≤ G.degree x + 3) := by
  apply contacts c hX
  intro i hi hj
  by_contra hn
  have he := memC.mp hx
  exact hm ⟨he.symm ▸ a.acc X hX, i, a.acc i hj, by rwa [he],
    (misses_iff_degIn_zero ..).mpr (by omega)⟩

lemma transfer {R : Finset (Fin r)} {i j : Fin r} (h : ReachesIn G c R i j)
    (he : ∀ k ∈ R, C c' k = C c k) : ReachesIn G c' R i j := by
  obtain ⟨hi, hr⟩ := h
  refine ⟨hi, ?_⟩
  induction hr with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨hu, hv, z, hn, hz, hm⟩ := hstep
    exact .tail ih ⟨hu, hv, z, hn, memC.mp (by rw [he _ hu, memC]; exact hz),
      by rw [he _ hv]; exact hm⟩

lemma into {i j : Fin r} (hi : i ∈ F) (ha : MoveArc G c i j)
    (h : ReachesIn G c F j S) : ReachesIn G c F i S :=
  reachesIn_trans (reachesIn_step hi h.1 ha) h

lemma leaf (hs : S ∈ F) (ha : ∀ i ∈ F, ReachesIn G c F i S) :
    ∃ H ∈ F, ∀ i ∈ F, i ≠ H → ReachesIn G c (F.erase H) i S := by
  by_cases ht : 2 ≤ F.card
  · obtain ⟨p, l, h₀, hp⟩ := exists_inTree hs ha
    obtain ⟨i, hi, _, hn⟩ := exists_leaf_of_inTree (par := p) (dist := l) ht hs
      (fun j hj ne => ⟨(hp j hj ne).1, (hp j hj ne).2.2⟩)
    exact ⟨i, hi, reachesIn_erase_leaf_of_inTree h₀ hp hn⟩
  · have h : F.card ≤ 1 := by omega
    exact ⟨S, hs, fun i hi hn => (hn (Finset.card_le_one.mp h i hi S hs)).elim⟩

lemma vacancy (hn : IsNearColoring G r s c S B) (hX : X ≠ B)
    (h : ReachesIn G c F X S) :
    ∃ c', IsNearColoring G r s c' X B ∧ C c' X ⊆ C c X ∧
      ∀ i ∉ F, C c' i = C c i := by
  obtain ⟨p, hnd, hp, hh, hl, hc⟩ := exists_simple_path_of_reachesIn h
  obtain ⟨c', h', hs, he, _⟩ := shift_nearColoring hn hX hnd hh hl hc
  exact ⟨c', h', hs, fun i hi => he i (fun hmem => hi (hp i hmem))⟩

lemma slide (hn : IsNearColoring G r s c S B) (hX : X ≠ B)
    (hv : v ∈ C c X) (hm : Misses G (C c S) v) :
    IsNearColoring G r s (shiftOne c S v) X B := by
  have hv' := memC.mp hv
  by_cases he : X = S
  · rw [he] at hv' ⊢
    have eq : shiftOne c S v = c := by
      funext u
      by_cases hu : u = v
      · subst u; simp [shiftOne, hv']
      simp [shiftOne, hu]
    rw [eq]; exact hn
  have hs := hn.1
  refine ⟨hX, shiftOne_proper hn.2.1 ⟨he, hv', hm⟩, ?_, ?_, ?_⟩
  · rw [shiftOne_colorClass_source c he, Finset.card_erase_add_one hv]
    exact hn.2.2.2.2 X he hX
  · rw [shiftOne_colorClass_other c hv' hX.symm hs.symm]
    exact hn.2.2.2.1
  · intro i hi hb
    by_cases his : i = S
    · subst i
      rw [shiftOne_colorClass_target, Finset.card_insert_of_notMem (show v ∉ C c S by simp [hv', he])]
      exact hn.2.2.1
    rw [shiftOne_colorClass_other c hv' hi his]
    exact hn.2.2.2.2 i his hb

lemma no_fill (g : Obstruction G r) (hn : IsNearColoring G r s c S B)
    (hv : v ∈ C c B) (hm : Misses G (C c S) v) : False :=
  g.fail (equalColoring_of_reaches_surplus hn
    (reachesIn_step (Finset.mem_univ _) (Finset.mem_univ _) ⟨v, hn.1.symm, memC.mp hv, hm⟩))

/-- Replace two independent parts simultaneously. -/
structure Trade (c c' : V → Fin r) (B X : Fin r) (A T : Finset V) : Prop where
  left : C c' B = (C c B \ A) ∪ T
  right : C c' X = (C c X \ T) ∪ A
  other : ∀ i, i ≠ B → i ≠ X → C c' i = C c i

omit [DecidableRel G.Adj] in
lemma trade (hp : IsProper G c) (ne : B ≠ X) (ha : A ⊆ C c B) (ht : T ⊆ C c X)
    (h₁ : ∀ u ∈ A, ∀ z ∈ C c X, G.Adj u z → z ∈ T)
    (h₂ : ∀ z ∈ T, ∀ u ∈ C c B, G.Adj z u → u ∈ A) :
    ∃ c', IsProper G c' ∧ Trade c c' B X A T := by
  let f : V → Fin r := fun z => if z ∈ A then X else if z ∈ T then B else c z
  have fa : ∀ u ∈ A, c u = B := fun _ hu => memC.mp (ha hu)
  have ft : ∀ u ∈ T, c u = X := fun _ hu => memC.mp (ht hu)
  have cases' : ∀ u, (u ∈ A ∧ u ∉ T ∧ c u = B ∧ f u = X) ∨
      (u ∈ T ∧ u ∉ A ∧ c u = X ∧ f u = B) ∨ (u ∉ A ∧ u ∉ T ∧ f u = c u) := by
    intro u
    by_cases ua : u ∈ A
    · exact Or.inl ⟨ua,fun ut => ne ((fa _ ua).symm.trans (ft _ ut)),fa u ua,by simp only [f, ua, ↓reduceIte]⟩
    by_cases ut : u ∈ T
    · exact Or.inr (Or.inl ⟨ut,ua,ft _ ut,by simp [f,ua,ut]⟩)
    exact Or.inr (Or.inr ⟨ua,ut,by simp [f,ua,ut]⟩)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro u z e
    have h := hp u z e
    have h₁u : u ∈ A → c z = X → z ∈ T := fun m hz => h₁ u m z (memC.mpr hz) e
    have h₁z : z ∈ A → c u = X → u ∈ T := fun m hu => h₁ z m u (memC.mpr hu) e.symm
    have h₂u : u ∈ T → c z = B → z ∈ A := fun m hz => h₂ u m z (memC.mpr hz) e
    have h₂z : z ∈ T → c u = B → u ∈ A := fun m hu => h₂ z m u (memC.mpr hu) e.symm
    have cu := cases' u
    have cz := cases' z
    grind
  · ext z
    have cz := cases' z
    simp only [memC, Finset.mem_union, Finset.mem_sdiff]
    grind
  · ext z
    have cz := cases' z
    simp only [memC, Finset.mem_union, Finset.mem_sdiff]
    grind
  · intro i hi hj
    ext z
    have cz := cases' z
    simp only [memC]
    grind

lemma trade_size (he : C c' B = (C c B \ A) ∪ T)
    (ne : B ≠ X) (ha : A ⊆ C c B) (ht : T ⊆ C c X) :
    (C c' B).card + A.card = (C c B).card + T.card := by
  have hd : Disjoint (C c B \ A) T := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact Finset.disjoint_left.mp (disjC ne) (Finset.mem_sdiff.mp hi).1 (ht hj)
  rw [he, Finset.card_union_of_disjoint hd]
  have := Finset.card_sdiff_add_card_eq_card ha
  omega

omit [DecidableRel G.Adj] in
lemma balanced (hn : IsNearColoring G r s c S B) (hp : IsProper G c')
    (ne : B ≠ X) (ha : A ⊆ C c B) (ht : T ⊆ C c X) (eq : A.card = T.card)
    (h : Trade c c' B X A T) : IsNearColoring G r s c' S B := by
  have he : ∀ i, (C c' i).card = (C c i).card := by
    intro i
    by_cases hi : i = B
    · subst i
      have := trade_size h.left ne ha ht
      omega
    by_cases hj : i = X
    · subst i
      have := trade_size h.right ne.symm ht ha
      omega
    rw [h.other _ hi hj]
  exact ⟨hn.1, hp, by rw [he]; exact hn.2.2.1, by rw [he]; exact hn.2.2.2.1,
    fun i hi hj => (he i).trans (hn.2.2.2.2 i hi hj)⟩

lemma no_deficit (g : Obstruction G r) (hn : IsNearColoring G r s c S B)
    (ha : A ⊆ C c B) (ht : T ⊆ C c S) (eq : A.card = T.card + 1)
    (h₁ : ∀ u ∈ A, ∀ z ∈ C c S, G.Adj u z → z ∈ T)
    (h₂ : ∀ z ∈ T, ∀ u ∈ C c B, G.Adj z u → u ∈ A) : False := by
  obtain ⟨f, hp, he⟩ := trade hn.2.1 hn.1.symm ha ht h₁ h₂
  apply g.fail
  refine IsEqualColoring.equitablyColorableFin (s := s) (c := f) ⟨hp, fun i => ?_⟩
  by_cases hi : i = B
  · subst i
    have h := trade_size he.left hn.1.symm ha ht
    have := hn.2.2.2.1
    omega
  by_cases hj : i = S
  · subst i
    have h := trade_size he.right hn.1 ht ha
    have := hn.2.2.1
    omega
  rw [he.other _ hi hj]
  exact hn.2.2.2.2 _ hj hi

omit [DecidableRel G.Adj] in
lemma swap (hn : IsNearColoring G r s c S B) (ne : X ≠ H)
    (hx : x ∈ C c X) (hw : w ∈ C c H)
    (ex : ∀ u ∈ C c H, G.Adj x u → u = w)
    (ew : ∀ u ∈ C c X, G.Adj w u → u = x) :
    ∃ f, IsNearColoring G r s f S B ∧ Trade c f X H {x} {w} := by
  have ha := Finset.singleton_subset_iff.mpr hx
  have ht := Finset.singleton_subset_iff.mpr hw
  obtain ⟨f, hp, he⟩ := trade hn.2.1 ne ha ht
    (by simpa using ex)
    (by simpa using ew)
  have hs : ∀ i, (C f i).card = (C c i).card := by
    intro i
    by_cases hi : i = X
    · subst i
      simpa using trade_size he.left ne ha ht
    by_cases hj : i = H
    · subst i
      simpa using trade_size he.right ne.symm ht ha
    rw [he.other _ hi hj]
  exact ⟨f, ⟨hn.1, hp, by rw [hs]; exact hn.2.2.1, by rw [hs]; exact hn.2.2.2.1,
    fun i hi hj => (hs i).trans (hn.2.2.2.2 i hi hj)⟩, he⟩

/-- After removing the centre of a three-star from its class, the two
vacancies can be filled independently from the surplus. -/
lemma star_finish (g : Obstruction G r) (hn : IsNearColoring G r s c X B)
    (hx : x ∈ C c X) (hw : w ∈ C c H) (hh : H ≠ B) (he : H ≠ X)
    (ex : ∀ u ∈ C c H, G.Adj x u → u = w)
    (hs : 3 ≤ d G (C c B) x)
    (hu : ∀ u ∈ C c B, G.Adj x u → ∀ z ∈ C c X, G.Adj u z → z = x)
    (hd : d G (C c B) w + d G (C c X) w ≤ 2) (ew : G.Adj x w) : False := by
  have hw' := memC.mp hw
  by_cases ht : d G (C c X) w ≤ 1
  · obtain ⟨f, hf, htr⟩ := swap hn he.symm hx hw ex
      (fun z hz ez => unique ht hz ez hx ew.symm)
    have hsub : ¬ N G (C c B) x ⊆ N G (C c B) w := fun h => by
      have hle : d G (C c B) x ≤ d G (C c B) w := Finset.card_le_card h
      omega
    obtain ⟨u, hux, huw⟩ : ∃ u ∈ N G (C c B) x, u ∉ N G (C c B) w := by
      by_contra hn
      exact hsub (@fun i hi => byContradiction fun nh => hn ⟨i,hi,nh⟩)
    obtain ⟨e, hb⟩ := memN.mp hux
    apply no_fill g hf (show u ∈ C f B by rw [htr.other B hn.1.symm hh.symm]; exact hb)
    intro z hz ez
    rw [htr.left, Finset.mem_union] at hz
    rcases hz with h | h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton.mpr
        (hu u hb e _ (Finset.mem_sdiff.mp h).1 ez))
    · rw [Finset.mem_singleton.mp h] at ez
      exact huw (memN.mpr ⟨ez.symm, hb⟩)
  have hw0 : Misses G (C c B) w := (misses_iff_degIn_zero ..).mpr (by omega)
  obtain ⟨u, hub, eu, _⟩ := next_neighbor (show 2 ≤ d G (C c B) x by omega) x
  obtain ⟨z, hzb, ez, hzu⟩ := next_neighbor (show 2 ≤ d G (C c B) x by omega) u
  let f := shiftOne c B w
  let k := shiftOne f H x
  have fp : IsProper G f := shiftOne_proper hn.2.1 ⟨hh, hw', hw0⟩
  have fX : C f X = C c X := shiftOne_colorClass_other c hw' he.symm hn.1
  have fx : f x = X := memC.mp (by rw [fX]; exact hx)
  have fm : Misses G (C f H) x := by
    rw [shiftOne_colorClass_source c hh]
    exact fun i hi ei => (Finset.mem_erase.mp hi).1 (ex i (Finset.mem_erase.mp hi).2 ei)
  have kp : IsProper G k := shiftOne_proper fp ⟨he.symm, fx, fm⟩
  have kX : C k X = (C c X).erase x := by rw [shiftOne_colorClass_source f he.symm, fX]
  have kB : C k B = insert w (C c B) := by
    rw [shiftOne_colorClass_other f fx hn.1.symm hh.symm, shiftOne_colorClass_target]
  have ks : ∀ i, i ≠ X → i ≠ B → (C k i).card = s := by
    intro i hi hj
    by_cases hiH : i = H
    · subst i
      have nx : x ∉ C f H := by simp [fx, he.symm]
      rw [shiftOne_colorClass_target, Finset.card_insert_of_notMem nx,
        shiftOne_colorClass_source c hh, Finset.card_erase_add_one hw]
      exact hn.2.2.2.2 _ he hh
    rw [shiftOne_colorClass_other f fx hi hiH, shiftOne_colorClass_other c hw' hiH hj]
    exact hn.2.2.2.2 _ hi hj
  have km : ∀ i ∈ C c B, G.Adj x i → Misses G (C k X) i := by
    intro i hi ei j hj ej
    rw [kX] at hj
    exact (Finset.mem_erase.mp hj).1 (hu i hi ei j (Finset.mem_erase.mp hj).2 ej)
  have sub : C c B ⊆ C k B := by rw [kB]; exact Finset.subset_insert _ _
  have ku := memC.mp (sub hub)
  have ln : IsNearColoring G r s (shiftOne k X u) X B := by
    refine ⟨hn.1, shiftOne_proper kp ⟨hn.1.symm, ku, km u hub eu⟩, ?_, ?_, ?_⟩
    · rw [shiftOne_colorClass_target, Finset.card_insert_of_notMem (show u ∉ C k X by simp [ku, hn.1.symm]),
        kX, Finset.card_erase_add_one hx]
      exact hn.2.2.1
    · rw [shiftOne_colorClass_source k hn.1.symm, Finset.card_erase_of_mem (sub hub),
        kB, Finset.card_insert_of_notMem (show w ∉ C c B by simp [hw', hh]), hn.2.2.2.1]
      omega
    · intro i hi hj
      rw [shiftOne_colorClass_other k ku hj hi]
      exact ks i hi hj
  apply no_fill g ln (show z ∈ C (shiftOne k X u) B by
    rw [shiftOne_colorClass_source k hn.1.symm]; exact Finset.mem_erase.mpr ⟨hzu, sub hzb⟩)
  rw [shiftOne_colorClass_target]
  intro i hi ei
  rcases Finset.mem_insert.mp hi with h | h
  · subst i
    exact hn.2.1 z u ei ((memC.mp hzb).trans (memC.mp hub).symm)
  · exact km z hzb ez i h ei

/-- Protect a sole neighbour in the leaf while moving the vacancy.
A move by this neighbour would already complete the coloring. -/
lemma star_leaf {u : V} (a : One G s c S B) (hX : X ≠ B)
    (hS : S ∈ O) (ho : ∀ i ∈ O, ReachesIn G c O i S)
    (incl : O ⊆ (accClasses G c S).erase X) (hH : H ∈ O)
    (leafH : ∀ i ∈ O, i ≠ H → ReachesIn G c (O.erase H) i S)
    (hx : x ∈ C c X) (hw : w ∈ C c H) (hu : u ∈ C c B)
    (solo : ∀ z ∈ C c X, G.Adj u z → z = x)
    (sole : ∀ z ∈ C c H, G.Adj x z → z = w) :
    (∀ i ∈ O, i ≠ H → 1 ≤ d G (C c i) w) ∧
    ∀ i ∈ O, ∃ f, IsNearColoring G r s f i B ∧ C f i ⊆ C c i ∧
      w ∈ C f H ∧ C f H ⊆ C c H ∧ C f X = C c X ∧ C f B = C c B := by
  have hne := (Finset.mem_erase.mp (incl hH)).1
  have hb := a.neB (Finset.mem_erase.mp (incl hH)).2
  have nB : B ∉ O := fun hi => a.neB (Finset.mem_erase.mp (incl hi)).2 rfl
  have nX : X ∉ O := fun hi => (Finset.mem_erase.mp (incl hi)).1 rfl
  have rest : ∀ i ∈ O, i ≠ H → ∃ f, IsNearColoring G r s f i B ∧
      C f i ⊆ C c i ∧ C f H = C c H ∧ C f X = C c X ∧ C f B = C c B := by
    intro i hi hiH
    obtain ⟨f, hf, sub, out⟩ := vacancy a.near (a.neB (Finset.mem_erase.mp (incl hi)).2)
      (leafH i hi hiH)
    exact ⟨f, hf, sub, out H (by simp),
      out _ (fun hj => nX (Finset.mem_erase.mp hj).2),
      out _ (fun hj => nB (Finset.mem_erase.mp hj).2)⟩
  have locked : ∀ i ∈ O, i ≠ H → 1 ≤ d G (C c i) w := by
    intro i hi hiH
    by_contra hn
    have mw : Misses G (C c i) w := (misses_iff_degIn_zero ..).mpr (by omega)
    have hiX := (Finset.mem_erase.mp (incl hi)).1
    have hiB := a.neB (Finset.mem_erase.mp (incl hi)).2
    obtain ⟨f, hf, sub, eh, eX, eB⟩ := rest i hi hiH
    have fw : w ∈ C f H := by rwa [eh]
    have fn := slide hf hb fw (fun _ hz => mw _ (sub hz))
    have gx : C (shiftOne f i w) X = C c X := by
      rw [shiftOne_colorClass_other f (memC.mp fw) hne.symm hiX.symm, eX]
    have gb : C (shiftOne f i w) B = C c B := by
      rw [shiftOne_colorClass_other f (memC.mp fw) hb.symm hiB.symm, eB]
    have gx' : x ∈ C (shiftOne f i w) X := by rwa [gx]
    have gn := slide fn hX gx' (by
      rw [shiftOne_colorClass_source f hiH.symm, eh]
      exact fun z hz ez => (Finset.mem_erase.mp hz).1 (sole z (Finset.mem_erase.mp hz).2 ez))
    apply no_fill a.toObstruction gn (v := u)
    · rw [shiftOne_colorClass_other _ (memC.mp gx') hX.symm hb.symm, gb]; exact hu
    · rw [shiftOne_colorClass_source _ hne.symm, gx]
      exact fun z hz ez => (Finset.mem_erase.mp hz).1 (solo z (Finset.mem_erase.mp hz).2 ez)
  refine ⟨locked,?_⟩
  intro i iz
  by_cases ei : i = H
  · subst i
    by_cases es : H = S
    · subst H; exact ⟨c, a.near, Finset.Subset.refl _, hw, Finset.Subset.refl _, rfl, rfl⟩
    obtain ⟨p, l, -, tree⟩ := exists_inTree hS ho
    obtain ⟨hj, ⟨q, neq, hq, mq⟩, -⟩ := tree H hH es
    have qw : w ≠ q := by
      intro eq
      subst q
      have := locked _ hj neq.symm
      have := (misses_iff_degIn_zero ..).mp mq
      omega
    obtain ⟨f, hf, sub, eh, eX, eB⟩ := rest _ hj neq.symm
    have fq : q ∈ C f H := by rw [eh, memC]; exact hq
    have fh : C (shiftOne f (p H) q) H = (C c H).erase q := by
      rw [shiftOne_colorClass_source f neq, eh]
    refine ⟨_, slide hf hb fq (fun _ hu' => mq _ (sub hu')), ?_, ?_, ?_, ?_, ?_⟩
    · rw [fh]; exact Finset.erase_subset ..
    · rw [fh]; exact Finset.mem_erase.mpr ⟨qw, hw⟩
    · rw [fh]; exact Finset.erase_subset ..
    · rw [shiftOne_colorClass_other f (memC.mp fq) hne.symm (Finset.mem_erase.mp (incl hj)).1.symm, eX]
    · rw [shiftOne_colorClass_other f (memC.mp fq) hb.symm
        (a.neB (Finset.mem_erase.mp (incl hj)).2).symm, eB]
  obtain ⟨f, hf, sub, eh, eX, eB⟩ := rest i iz ei
  exact ⟨f, hf, sub, by rwa [eh], subset_eq eh, eX, eB⟩

/-- A terminal vertex with three surplus neighbours must be movable. -/
lemma miss_source (a : One G s c S B) (h : IsTerminal G c S X)
    (hx : x ∈ C c X) (hs : 3 ≤ d G (C c B) x) (hm : ¬ IsMovable G c S x) :
    False := by
  let O := (accClasses G c S).erase X
  have hX := a.neB h.1
  have hS : S ∈ O := Finset.mem_erase.mpr ⟨h.2.1.symm, mem_accClasses_self ..⟩
  have ho : ∀ i ∈ O, ReachesIn G c O i S := fun i hi =>
    h.2.2 i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1
  obtain ⟨H, hH, leafH⟩ := leaf hS ho
  have hne := (Finset.mem_erase.mp hH).1
  have ha := (Finset.mem_erase.mp hH).2
  have hb := a.neB ha
  have fx := a.forced hx hX hm
  have dx : r + 1 ≤ G.degree x := by have := fx.1; omega
  have solo : ∀ u ∈ C c B, G.Adj x u → ∀ z ∈ C c X, G.Adj u z → z = x := by
    intro u hu eu z hz ez
    have := a.ore _ _ eu
    have := (a.bound hu hX).1
    exact unique (by omega) hz ez hx eu.symm
  obtain ⟨u, hu, eu, -⟩ := next_neighbor (show 2 ≤ d G (C c B) x by omega) x
  have dh : d G (C c H) x ≤ 1 := by
    have := a.low hu
    have := a.ore _ _ eu
    have := fx.2 H hne hb
    omega
  have mx : Meets G (C c H) x := by
    by_contra hn
    have he := memC.mp hx
    exact hm ⟨by rw [he]; exact h.1, H, ha, by rwa [he], (not_meets_iff_misses ..).mp hn⟩
  obtain ⟨w, hw, ew⟩ := mx
  have sole : ∀ z ∈ C c H, G.Adj x z → z = w := fun _ hz ez => unique dh hz ez hw ew
  obtain ⟨locked,prep⟩ := star_leaf a hX hS ho (Finset.Subset.refl _) hH leafH
    hx hw hu (solo u hu eu) sole
  have small : d G (C c B) w + d G (C c X) w ≤ 2 := by
    have hh := contacts (v := w) (G := G) c hb (by
      intro i hi hj
      by_cases he : i = X
      · subst i; exact deg_pos hx ew.symm
      exact locked i (Finset.mem_erase.mpr ⟨he, a.acc i hj⟩) hi)
    have := hh.2 X hne.symm hX
    have := a.ore _ _ ew
    omega
  obtain ⟨z, hz, -, i, hi, hiz, mz⟩ := exists_movable_of_acc_ne h.1 h.2.1
  rw [memC.mp hz] at hiz
  have iz : i ∈ O := Finset.mem_erase.mpr ⟨hiz, hi⟩
  obtain ⟨f, hf, sub, fw, sh, eX, eB⟩ := prep i iz
  have fz : z ∈ C f X := by rwa [eX]
  have gn := slide hf hX fz (fun _ hj => mz _ (sub hj))
  have gx : C (shiftOne f i z) X = (C c X).erase z := by
    rw [shiftOne_colorClass_source f hiz.symm, eX]
  have gb : C (shiftOne f i z) B = C c B := by
    rw [shiftOne_colorClass_other f (memC.mp fz) hX.symm (a.neB hi).symm, eB]
  have xz : x ≠ z := fun eq => hm ⟨by rw [eq, memC.mp hz]; exact h.1,
    i, hi, by rw [eq, memC.mp hz]; exact hiz, by rwa [eq]⟩
  have wh : w ∈ C (shiftOne f i z) H := by
    by_cases he : H = i
    · subst i; rw [shiftOne_colorClass_target]; exact Finset.mem_insert_of_mem fw
    rw [shiftOne_colorClass_other f (memC.mp fz) hne he]; exact fw
  refine star_finish a.toObstruction gn (x := x) (by rw [gx]; exact Finset.mem_erase.mpr ⟨xz, hx⟩)
    wh hb hne ?_ (by rwa [gb]) ?_ ?_ ew
  · intro j hj ej
    by_cases he : H = i
    · subst i; rw [shiftOne_colorClass_target] at hj
      rcases Finset.mem_insert.mp hj with hj | hj
      · subst j; exact (a.near.2.1 x z ej ((memC.mp hx).trans (memC.mp hz).symm)).elim
      exact sole _ (sh hj) ej
    rw [shiftOne_colorClass_other f (memC.mp fz) hne he] at hj
    exact sole _ (sh hj) ej
  · rw [gb, gx]
    exact fun u' hu' eu' j hj => solo _ hu' eu' _ (Finset.mem_erase.mp hj).2
  · rw [gb, gx]
    exact le_trans (Nat.add_le_add le_rfl (subdeg (Finset.erase_subset _ _))) small

/-- A pair of sides is connected if every edge-invariant predicate is
constant on it. The anchor belongs to the first side. -/
def Linked (G : SimpleGraph V) (v : V) (A T : Finset V) : Prop :=
  ∀ p q : V → Prop, p v →
    (∀ u ∈ A, ∀ z ∈ T, G.Adj u z → (p u ↔ q z)) →
      (∀ u ∈ A, p u) ∧ ∀ z ∈ T, q z

omit [Fintype V] [DecidableRel G.Adj] in
lemma forall_ins {α : Type*} {s : Finset α} {a : α} {p : α → Prop}
    (h : p a ∧ ∀ x ∈ s, p x) : ∀ x ∈ insert a s, p x :=
  fun _ hx => (Finset.mem_insert.mp hx).elim (fun e => e ▸ h.1) (h.2 _)

omit [Fintype V] [DecidableRel G.Adj] in
lemma Linked.add (l : Linked G v A T) {u : V} (hu : u ∈ A) (e : G.Adj u x) :
    Linked G v A (insert x T) := by
  intro p q hv h
  obtain ⟨pa, qt⟩ := l p q hv (fun i hi j hj => h i hi j (Finset.mem_insert_of_mem hj))
  exact ⟨pa, forall_ins
    ⟨(h u hu x (Finset.mem_insert_self ..) e).mp (pa u hu), qt⟩⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Linked.extend (l : Linked G v A T) (hx : x ∈ T) (e : G.Adj y x) :
    Linked G v (insert y A) T := by
  intro p q hv h
  obtain ⟨pa, qt⟩ := l p q hv (fun i hi => h i (Finset.mem_insert_of_mem hi))
  exact ⟨forall_ins
    ⟨(h y (Finset.mem_insert_self ..) x hx e).mpr (qt x hx), pa⟩, qt⟩

structure Path (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (S B X : Fin r) (v w : V) (A T : Finset V) : Prop where
  left : A ⊆ C c B
  right : T ⊆ C c X
  start : v ∈ A
  finish : w ∈ T
  first : d G (C c X) v = 1
  last : d G (C c B) w = 1
  size : A.card = T.card
  link : Linked G v A T
  out : ∀ u ∈ A, ∀ z ∈ C c X, G.Adj u z → z ∈ T
  back : ∀ z ∈ T, ∀ u ∈ C c B, G.Adj z u → u ∈ A
  fixed : ∀ z ∈ T, ¬ IsMovable G c S z
  inner : ∀ u ∈ A, u ≠ v → d G (C c X) u = 2 ∧ G.degree u = r
  twice : ∀ z ∈ T, z ≠ w → d G (C c B) z = 2

/-- A segment with one extra vertex on the surplus side. -/
structure Segment (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (S B X : Fin r) (v : V) (A T : Finset V) : Prop where
  left : A ⊆ C c B
  right : T ⊆ C c X
  start : v ∈ A
  size : A.card = T.card + 1
  link : Linked G v A T
  back : ∀ z ∈ T, ∀ u ∈ C c B, G.Adj z u → u ∈ A
  fixed : ∀ z ∈ T, ¬ IsMovable G c S z
  inner : ∀ u ∈ A, u ≠ v → d G (C c X) u = 2 ∧ G.degree u = r
  twice : ∀ z ∈ T, d G (C c B) z = 2
  frontier : ∀ u ∈ A, ∀ z ∈ C c X, G.Adj u z → z ∉ T →
    ∀ u' ∈ A, ∀ z' ∈ C c X, G.Adj u' z' → z' ∉ T → u' = u ∧ z' = z

lemma Segment.escape (a : One G s c S B) (h : IsTerminal G c S X)
    (p : Segment G c S B X v A T) (x : V)
    (only : ∀ u ∈ A, ∀ z ∈ C c X, G.Adj u z → z ∉ T → z = x)
    (hx : x ∈ C c X) (hm : IsMovable G c S x) : False := by
  obtain ⟨f, hf, eq, fixB, -⟩ := export_movable a.near a.fail h (memC.mp hx) hm
  have eb := fixB B (surplus_mem_inaccClasses a.near a.fail)
  refine no_deficit a.toObstruction hf (A := A) (T := T) (by rw [eb]; exact p.left)
    ?_ p.size ?_ (by rw [eb]; exact p.back)
  · rw [eq]
    exact @fun z hz => Finset.mem_erase.mpr ⟨fun hz' => p.fixed z hz (hz'.symm ▸ hm), p.right hz⟩
  · rw [eq]
    intro u hu z hz ez
    exact byContradiction fun hn =>
      (Finset.mem_erase.mp hz).1 (only u hu z (Finset.mem_erase.mp hz).2 ez hn)

lemma Segment.tip (a : One G s c S B) (h : IsTerminal G c S X)
    (p : Segment G c S B X v A T) :
    ∃ u ∈ A, ∃ z ∈ C c X, G.Adj u z ∧ z ∉ T := by
  by_contra hn
  obtain ⟨z, hz, hm⟩ := exists_movable_of_acc_ne h.1 h.2.1
  exact p.escape a h z (fun i hi j hj e nj => (hn ⟨i, hi, j, hj, e, nj⟩).elim) hz hm

lemma Segment.grow (a : One G s c S B) (h : IsTerminal G c S X)
    (p : Segment G c S B X v A T) {u : V}
    (hu : u ∈ A) (hx : x ∈ C c X) (e : G.Adj u x) (nx : x ∉ T)
    (hy : y ∈ C c B) (ey : G.Adj x y) (ny : y ∉ A) :
    Segment G c S B X v (insert y A) (insert x T) := by
  have old := fun i hi j hj ej nj => (p.frontier u hu x hx e nx i hi j hj ej nj).2
  have locked := p.escape a h x old hx
  have dyx : y ≠ u := fun h' => ny (h'.symm ▸ hu)
  have thick : d G (C c B) x = 2 := by
    have lo : ¬ d G (C c B) x ≤ 1 :=
      fun le => dyx (unique le hy ey (p.left hu) e.symm)
    have hi : ¬ 3 ≤ d G (C c B) x := fun hs => miss_source a h hx hs locked
    omega
  have hydeg : G.degree y ≤ r := by
    have := (a.forced hx (a.neB h.1) locked).1
    have := a.ore _ _ ey
    omega
  have bdy := (a.bound hy (a.neB h.1)).1
  have two : 2 ≤ d G (C c X) y := by
    by_contra hn
    obtain ⟨z, hz, hm⟩ := exists_movable_of_acc_ne h.1 h.2.1
    obtain ⟨f, hf, eq, fixB, -⟩ := export_movable a.near a.fail h (memC.mp hz) hm
    have eb := fixB B (surplus_mem_inaccClasses a.near a.fail)
    have ins : insert x T ⊆ C f X := by
      rw [eq]
      intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j; exact Finset.mem_erase.mpr ⟨fun he => locked (he.symm ▸ hm), hx⟩
      exact Finset.mem_erase.mpr ⟨fun he => p.fixed j hj (he.symm ▸ hm), p.right hj⟩
    refine no_deficit a.toObstruction hf (A := insert y A) (T := insert x T)
      (by rw [eb]; exact insert_sub hy p.left) ins ?_ ?_ ?_
    · rw [Finset.card_insert_of_notMem ny, Finset.card_insert_of_notMem nx, p.size]
    · rw [eq]
      intro i hi j hj ej
      have hj' := (Finset.mem_erase.mp hj).2
      rcases Finset.mem_insert.mp hi with hi | hi
      · subst i
        exact Finset.mem_insert.mpr (Or.inl (unique (by omega) hj' ej hx ey.symm))
      exact Finset.mem_insert.mpr (left_or (old i hi j hj' ej))
    · rw [eb]
      intro j hj i hi ej
      rcases Finset.mem_insert.mp hj with hj | hj
      · subst j
        rcases two_cover thick.le hy ey (p.left hu) e.symm dyx i hi ej with hi | hi
        · exact Finset.mem_insert.mpr (Or.inl hi)
        · exact Finset.mem_insert_of_mem (hi.symm ▸ hu)
      exact Finset.mem_insert_of_mem (p.back j hj i hi ej)
  have eqy : d G (C c X) y = 2 := by omega
  refine ⟨insert_sub hy p.left, insert_sub hx p.right,
    Finset.mem_insert_of_mem p.start, ?_, (p.link.add hu e).extend (Finset.mem_insert_self ..) ey.symm,
    ?_, forall_ins ⟨locked, p.fixed⟩, ?_,
    forall_ins ⟨thick, p.twice⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem ny, Finset.card_insert_of_notMem nx, p.size]
  · intro j hj i hi ej
    rcases Finset.mem_insert.mp hj with hj | hj
    · subst j
      rcases two_cover thick.le hy ey (p.left hu) e.symm dyx i hi ej with hi | hi
      · exact Finset.mem_insert.mpr (Or.inl hi)
      · exact Finset.mem_insert_of_mem (hi.symm ▸ hu)
    exact Finset.mem_insert_of_mem (p.back j hj i hi ej)
  · exact forall_ins ⟨fun _ => ⟨eqy, by omega⟩, p.inner⟩
  · have head : ∀ i ∈ insert y A, ∀ j ∈ C c X, G.Adj i j → j ∉ insert x T → i = y := by
      intro i hi j hj ej nj
      rcases Finset.mem_insert.mp hi with hi | hi
      · exact hi
      exact (nj (Finset.mem_insert.mpr (left_or (old i hi j hj ej)))).elim
    intro i hi j hj ej nj k hk l hl el nl
    refine ⟨(head k hk l hl el nl).trans (head i hi j hj ej nj).symm, ?_⟩
    rw [head i hi j hj ej nj] at ej
    rw [head k hk l hl el nl] at el
    exact (two_cover eqy.le hx ey.symm hj ej
      (fun h' => nj (Finset.mem_insert.mpr (Or.inl h'.symm))) l hl el).resolve_left
        (fun he => nl (Finset.mem_insert.mpr (Or.inl he)))

/-- Lemma 3.2. A longest segment must end in the full class. -/
theorem path (a : One G s c S B) (h : IsTerminal G c S X)
    (hv : v ∈ C c B) (hd : d G (C c X) v = 1) :
    ∃ w A T, Path G c S B X v w A T := by
  let ok : ℕ → Prop := fun n => ∃ A T, Segment G c S B X v A T ∧ (C c B).card - A.card = n
  have start : Segment G c S B X v {v} ∅ := by
    refine ⟨Finset.singleton_subset_iff.mpr hv, by simp, by simp, by simp, ?_, by simp, by simp, by simp, by simp, ?_⟩
    · intro p q hp _
      simp [hp]
    · intro i hi j hj e _ k hk l hl e' _
      have iv := Finset.mem_singleton.mp hi
      have kv := Finset.mem_singleton.mp hk
      subst i; subst k
      exact ⟨rfl,unique hd.le hl e' hj e⟩
  have ex : ∃ n, ok n := ⟨_, _, _, start, rfl⟩
  obtain ⟨A, T, p, he⟩ := Nat.find_spec ex
  obtain ⟨u, hu, z, hz, ez, nz⟩ := p.tip a h
  have old := fun i hi j hj ej nj => (p.frontier u hu z hz ez nz i hi j hj ej nj).2
  have locked := p.escape a h z old hz
  have back : ∀ y ∈ C c B, G.Adj z y → y ∈ A := by
    intro y hy ey
    by_contra ny
    have q := p.grow a h hu hz ez nz hy ey ny
    have hl := Finset.card_le_card q.left
    rw [Finset.card_insert_of_notMem ny] at hl
    exact Nat.find_min ex (show (C c B).card - (insert y A).card < Nat.find ex by
      rw [Finset.card_insert_of_notMem ny]; omega) ⟨_, _, q, rfl⟩
  have eq : d G (C c B) z = 1 := by
    have lo := deg_pos (p.left hu) ez.symm
    by_contra hn
    obtain ⟨y, hy, ey, ne⟩ := next_neighbor (show 2 ≤ d G (C c B) z by omega) u
    exact ne (p.frontier u hu z hz ez nz y (back y hy ey) z hz ey.symm nz).1
  refine ⟨z, A, insert z T, p.left, insert_sub hz p.right, p.start,
    Finset.mem_insert_self .., hd, eq, ?_, p.link.add hu ez, ?_, ?_, ?_, p.inner, ?_⟩
  · rw [Finset.card_insert_of_notMem nz, p.size]
  · exact fun i hi j hj ej => Finset.mem_insert.mpr (left_or (old i hi j hj ej))
  · exact forall_ins ⟨back, p.back⟩
  · exact forall_ins ⟨locked, p.fixed⟩
  · intro j hj ne
    exact p.twice j ((Finset.mem_insert.mp hj).resolve_left ne)

lemma Path.inside {f : V → Fin r} {u z : V} (p : Path G c S B H v w A T)
    (q : Path G f S B H u z D E) (ha : A ⊆ C f B) (ht : T ⊆ C f H)
    (hv : v ∈ D) : A ⊆ D ∧ T ⊆ E := by
  have hl := p.link (· ∈ D) (· ∈ E) hv (fun i hi j hj e =>
    ⟨fun hid => q.out _ hid _ (ht hj) e, fun hje => q.back _ hje _ (ha hi) e.symm⟩)
  exact ⟨@fun i hi => hl.1 i hi, @fun i hi => hl.2 i hi⟩

lemma Path.separate {u z : V} (p : Path G c S B H v w A T)
    (q : Path G c S B H u z D E) (ne : v ≠ u) : Disjoint A D ∧ Disjoint T E := by
  have nv : v ∉ D := by
    intro hv
    have h₁ := p.first
    have h₂ := (q.inner v hv ne).1
    omega
  have hl := p.link (· ∉ D) (· ∉ E) nv (fun i hi j hj e =>
    not_congr ⟨fun hid => q.out _ hid _ (p.right hj) e,
      fun hje => q.back _ hje _ (p.left hi) e.symm⟩)
  exact ⟨Finset.disjoint_left.mpr @fun i hi => hl.1 i hi, Finset.disjoint_left.mpr @fun i hi => hl.2 i hi⟩

lemma Path.switch (a : One G s c S B) (h : IsTerminal G c S H)
    (p : Path G c S B H v w A T) :
    ∃ f, One G s f S B ∧ Trade c f B H A T := by
  have hb := a.neB h.1
  obtain ⟨f, hp, tr⟩ := trade a.near.2.1 hb.symm p.left p.right p.out p.back
  have hn := balanced a.near hp hb.symm p.left p.right p.size tr
  have old : ∀ i, i ≠ B → i ≠ H → Reaches G f i S := by
    intro i hi hj
    apply reachesIn_mono (Finset.subset_univ _)
    apply transfer (h.2.2 i (a.acc i hi) hj)
    exact fun _ hk => tr.other _ (a.neB (Finset.mem_erase.mp hk).2) (Finset.mem_erase.mp hk).1
  refine ⟨f, ⟨a.toObstruction, hn, fun i hi => (mem_accClasses_iff ..).mpr ?_⟩, tr⟩
  by_cases hj : i = H
  · subst i
    obtain ⟨u, hu, hm⟩ := exists_movable_of_acc_ne h.1 h.2.1
    have fu : u ∈ C f H := by
      rw [tr.right]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, fun h' => p.fixed u h' hm⟩)
    obtain ⟨-, j, hj, hne, miss⟩ := hm
    rw [memC.mp hu] at hne
    exact into (Finset.mem_univ _) ⟨u, hne.symm, memC.mp fu,
      by rw [tr.other _ (a.neB hj) hne]; exact miss⟩ (old j (a.neB hj) hne)
  exact old i hi hj

def large (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) (B : Fin r) :=
  (C c B).filter (IsLarge G r)

/-- Selection minimizes the number of large vertices in the unique surplus class. -/
structure IsSelected (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (c : V → Fin r) (S B : Fin r) : Prop extends One G s c S B where
  least : ∀ (f : V → Fin r) i j, One G s f i j → (large G c B).card ≤ (large G f j).card

lemma select (a : One G s c S B) : ∃ (f : V → Fin r) (i j : Fin r), IsSelected G s f i j := by
  let ok : ℕ → Prop := fun n => ∃ (f : V → Fin r) (i j : Fin r), One G s f i j ∧ (large G f j).card = n
  have ex : ∃ n, ok n := ⟨_, c, S, B, a, rfl⟩
  obtain ⟨f,i,j,h,e⟩ := Nat.find_spec ex
  exact ⟨f, i, j, h, fun k l m hk => e.le.trans (Nat.find_min' ex ⟨k,l,m,hk,rfl⟩)⟩

lemma IsSelected.keep (a : IsSelected G s c S B) (b : One G s c' H B)
    (le : large G c' B ⊆ large G c B) : IsSelected G s c' H B :=
  ⟨b, fun _ _ _ h => (Finset.card_le_card le).trans (a.least _ _ _ h)⟩

lemma IsSelected.same_surplus (a : IsSelected G s c S B) (b : One G s c' H B)
    (eq : C c' B = C c B) : IsSelected G s c' H B := by
  apply a.keep b
  exact subset_eq (by unfold large; rw [eq])

lemma Path.light (a : One G s c S B) (p : Path G c S B H v w A T)
    (hv : r ≤ G.degree v) (hx : x ∈ T) : G.degree x ≤ r := by
  have hpos : 1 ≤ d G (C c B) x := by
    by_cases he : x = w
    · rw [he, p.last]
    rw [p.twice _ hx he]; omega
  obtain ⟨u, hu, eu⟩ := (meets_iff_degIn_pos ..).mpr hpos
  have he := a.ore _ _ eu
  by_cases eq : u = v
  · subst u; omega
  have := (p.inner _ (p.back x hx u hu eu) eq).2
  omega

lemma IsSelected.double (a : IsSelected G s c S B) (h : IsTerminal G c S H)
    (hv : v ∈ C c B) (hl : r < G.degree v) : 2 ≤ d G (C c H) v := by
  by_contra hn
  have := a.contact hv (a.neB h.1)
  obtain ⟨w, A, T, p⟩ := path a.toOne h hv (by omega)
  obtain ⟨f, b, tr⟩ := p.switch a.toOne h
  have sub : large G f B ⊆ (large G c B).erase v := by
    intro u hu
    obtain ⟨hu, hlarge⟩ := Finset.mem_filter.mp hu
    rw [tr.left] at hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨hB, ha⟩ := Finset.mem_sdiff.mp hu
      exact Finset.mem_erase.mpr ⟨fun eq => ha (eq.symm ▸ p.start), Finset.mem_filter.mpr ⟨hB,hlarge⟩⟩
    exact (Nat.not_lt.mpr (p.light a.toOne hl.le hu) hlarge).elim
  have h₁ := Finset.card_le_card sub
  have h₂ := a.least f S B b
  have h₃ := Finset.card_erase_add_one (show v ∈ large G c B from Finset.mem_filter.mpr ⟨hv, hl⟩)
  omega

def heavy (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) (B X : Fin r) :=
  (C c B).filter fun u => 2 ≤ d G (C c X) u

/-- Removing entire end components preserves the strict surplus. -/
lemma deficient (a : One G s c S B) (h : IsTerminal G c S X) :
    ∃ D E, D ⊆ heavy G c B X ∧ E ⊆ C c X ∧ E.card < D.card ∧
      ∀ i ∈ D, ∀ j ∈ C c X, G.Adj i j → j ∈ E := by
  let ok : ℕ → Prop := fun n => ∃ D E, D ⊆ C c B ∧ E ⊆ C c X ∧ E.card < D.card ∧
    (∀ i ∈ C c B, ∀ j ∈ C c X, G.Adj i j → (i ∈ D ↔ j ∈ E)) ∧ D.card = n
  have ex : ∃ n, ok n := by
    refine ⟨_, C c B, C c X, Finset.Subset.refl _, Finset.Subset.refl _, ?_,
      fun _ hi _ hj _ => iff_of_true hi hj, rfl⟩
    rw [a.near.2.2.2.1, a.near.2.2.2.2 X h.2.1 (a.neB h.1)]
    omega
  obtain ⟨D, E, ha, ht, lt, cl, eq⟩ := Nat.find_spec ex
  refine ⟨D,E,?_,ht,lt,fun i hi j hj e => (cl i (ha hi) j hj e).mp hi⟩
  intro u hu
  refine Finset.mem_filter.mpr ⟨ha hu, ?_⟩
  by_contra hn
  have := a.contact (ha hu) (a.neB h.1)
  obtain ⟨w,A,T,p⟩ := path a h (ha hu) (by omega)
  have l := p.link (· ∈ D) (· ∈ E) hu (fun i hi j hj => cl i (p.left hi) j (p.right hj))
  have h₁ := Finset.card_sdiff_add_card_eq_card (show A ⊆ D from @fun i hi => l.1 i hi)
  have h₂ := Finset.card_sdiff_add_card_eq_card (show T ⊆ E from @fun i hi => l.2 i hi)
  have h₃ := p.size
  have h₄ := Finset.card_pos.mpr (show A.Nonempty from ⟨u, p.start⟩)
  refine Nat.find_min ex (show (D \ A).card < Nat.find ex by omega)
    ⟨D \ A,E \ T,@fun _ hi => ha (Finset.mem_sdiff.mp hi).1,
      @fun _ hj => ht (Finset.mem_sdiff.mp hj).1, by omega, ?_, rfl⟩
  intro i hi j hj e
  rw [Finset.mem_sdiff, Finset.mem_sdiff, cl i hi j hj e]
  exact and_congr_right fun _ => not_congr
    ⟨fun h' => p.out i h' j hj e, fun h' => p.back j h' i hi e.symm⟩

lemma reg_contact (a : One G s c S B) (hx : X ≠ B)
    (hv : v ∈ heavy G c B X) (hr : G.degree v ≤ r) :
    G.degree v = r ∧ d G (C c X) v = 2 ∧
      ∀ H, H ≠ B → H ≠ X → d G (C c H) v = 1 := by
  obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hv
  have he := a.bound hb hx
  have := he.1
  refine ⟨by omega, by omega, fun i hi hj => ?_⟩
  have := he.2 i hi hj
  have := a.contact hb hi
  omega

/-- Move a regular vertex which doubles in the target through a helper. -/
structure Rotation (G : SimpleGraph V) [DecidableRel G.Adj]
    (c f : V → Fin r) (S B X H : Fin r) (v w : V) (A T : Finset V) : Prop where
  diff : H ≠ X
  heavyStart : v ∈ heavy G c B X
  reg : G.degree v = r
  path : Path G c S B H v w A T
  trade : Trade c f B H A T

lemma rotate (a : IsSelected G s c S B) (h : IsTerminal G c S H) (ne : H ≠ X)
    (hv : v ∈ heavy G c B X) (hr : G.degree v = r) (p : Path G c S B H v w A T) :
    ∃ f, IsSelected G s f S B ∧ Rotation G c f S B X H v w A T := by
  obtain ⟨f, b, tr⟩ := p.switch a.toOne h
  refine ⟨f, a.keep b ?_, ne, hv, hr, p, tr⟩
  intro u hu
  obtain ⟨hu, hl⟩ := Finset.mem_filter.mp hu
  rw [tr.left] at hu
  rcases Finset.mem_union.mp hu with hu | hu
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hl⟩
  exact (Nat.not_lt.mpr (p.light a.toOne hr.ge hu) hl).elim

lemma Rotation.fixedX (q : Rotation G c c' S B X H v w A T) (h : X ≠ B) :
    C c' X = C c X := q.trade.other X h q.diff.symm

lemma Rotation.keepLarge (q : Rotation G c c' S B X H v w A T)
    (hu : x ∈ C c B) (hl : r < G.degree x) : x ∈ C c' B := by
  rw [q.trade.left]
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, fun hx => ?_⟩)
  by_cases he : x = v
  · rw [he, q.reg] at hl; omega
  exact (ne_of_gt hl) (q.path.inner _ hx he).2

lemma Rotation.kept (a : One G s c S B) (q : Rotation G c c' S B X H v w A T)
    (hh : H ≠ B) (hx : x ∈ heavy G c B X) (hne : x ≠ v) : x ∉ A := by
  intro h
  obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨ht, hr⟩ := q.path.inner _ h hne
  have ne : X ≠ B := by
    intro he
    have eq := degIn_self_eq_zero a.near.2.1 x
    rw [memC.mp hb, ← he] at eq
    omega
  have := (a.bound hb hh).2 _ ne q.diff.symm
  omega

lemma Rotation.before (a : One G s c S B) (b : One G s c' S B)
    (q : Rotation G c c' S B X H v w A T) (hh : H ≠ B) (hx : X ≠ B)
    (hu : x ∈ T) (hne : x ≠ w) :
    x ∈ heavy G c' B H ∧ G.degree x = r ∧ d G (C c' X) x = 1 := by
  have ht := q.path.twice _ hu hne
  have hsub : N G (C c B) x ⊆ N G (C c' H) x := by
    intro y hy
    obtain ⟨e, hy⟩ := memN.mp hy
    rw [memN, q.trade.right]
    exact ⟨e, Finset.mem_union_right _ (q.path.back _ hu _ hy e)⟩
  have hv : x ∈ heavy G c' B H := by
    refine Finset.mem_filter.mpr ⟨?_, ht.ge.trans (Finset.card_le_card hsub)⟩
    rw [q.trade.left]
    exact Finset.mem_union_right _ hu
  have h := reg_contact b hh hv (q.path.light a q.reg.ge hu)
  exact ⟨hv, h.1, h.2.2 X hx q.diff.symm⟩

lemma Rotation.sides (a : One G s c S B) (b : One G s c' S B)
    (q : Rotation G c c' S B X H v w A T) (hh : H ≠ B) (hx : X ≠ B) :
    heavy G c B X \ {v} ⊆ heavy G c' B X ∧
    heavy G c' B X ⊆ insert w (heavy G c B X \ {v}) ∧ w ∉ heavy G c B X := by
  have hw : w ∉ C c B := Finset.disjoint_left.mp (disjC hh) (q.path.right q.path.finish)
  have nv : v ∉ C c' B := by
    rw [q.trade.left]
    intro hv
    rcases Finset.mem_union.mp hv with h | h
    · exact (Finset.mem_sdiff.mp h).2 q.path.start
    exact Finset.disjoint_left.mp (disjC hh) (q.path.right h) (q.path.left q.path.start)
  refine ⟨?_, ?_, fun h => hw (Finset.mem_filter.mp h).1⟩
  · intro i hi
    have ho := (Finset.mem_sdiff.mp hi).1
    have ne : i ≠ v := by simpa using (Finset.mem_sdiff.mp hi).2
    have h := Finset.mem_filter.mp ho
    refine Finset.mem_filter.mpr ⟨?_, by rw [q.fixedX hx]; exact h.2⟩
    rw [q.trade.left]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h.1, q.kept a hh ho ne⟩)
  · intro i hi
    by_cases he : i = w
    · exact Finset.mem_insert.mpr (Or.inl he)
    obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hi
    have ne : i ≠ v := fun eq => nv (eq ▸ hb)
    rw [q.trade.left] at hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, by rwa [q.fixedX hx] at hd⟩,
          by simpa using ne⟩)
    have := (q.before a b hh hx hb he).2.2
    omega

lemma Path.retained {K : Fin r} {u z : V} (a : One G s c S B)
    (hb : H ≠ B) (hk : K ≠ B) (hx : X ≠ B) (hh : H ≠ X)
    (hv : v ∈ heavy G c B X) (p : Path G c S B H v w A T)
    (q : Rotation G c c' S B X K u z D E) (hu : u ≠ v) :
    A ⊆ C c' B ∧ T ⊆ C c' H := by
  by_cases he : K = H
  · subst K
    have hd := p.separate q.path hu.symm
    constructor
    · rw [q.trade.left]
      exact @fun _ hi => Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨p.left hi, Finset.disjoint_left.mp hd.1 hi⟩)
    rw [q.trade.right]
    exact @fun _ hi => Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨p.right hi, Finset.disjoint_left.mp hd.2 hi⟩)
  rw [q.trade.other H hb (Ne.symm he), q.trade.left]
  refine ⟨@fun i hi => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨p.left hi, ?_⟩), p.right⟩
  intro hd
  by_cases ei : i = v
  · subst i; exact q.kept a hk hv hu.symm hd
  have hh' := p.inner i hi ei
  by_cases eu : i = u
  · subst i
    have := (reg_contact a hx q.heavyStart q.reg.le).2.2 H hb hh
    exact absurd hh'.1 (by omega)
  have := (a.bound (p.left hi) hb).2 K hk he
  have := (q.path.inner i hd eu).1
  have := hh'.1
  have := hh'.2
  omega

/-- A second helper cannot change the component of an unexposed start.
Incoming vertices have degree one towards this helper. -/
lemma persistence {K : Fin r} {u z : V} (a : One G s c S B) (b : One G s c' S B)
    (h : IsTerminal G c' S H) (hk : K ≠ B) (hx : X ≠ B) (hh : H ≠ X)
    (hv : v ∈ heavy G c B X) (hr : G.degree v = r)
    (p : Path G c S B H v w A T)
    (q : Rotation G c c' S B X K u z D E) (hu : u ≠ v)
    (hz : z ∈ heavy G c' B X) :
    Path G c' S B H v w A T := by
  have hb := b.neB h.1
  have va : v ∈ heavy G c' B X :=
    (q.sides a b hk hx).1 (Finset.mem_sdiff.mpr ⟨hv, by simp [hu.symm]⟩)
  have keep := p.retained a hb hk hx hh hv q hu
  obtain ⟨w', A', T', p'⟩ := path b h (Finset.mem_filter.mp va).1
    ((reg_contact b hx va hr.le).2.2 H hb hh)
  obtain ⟨subA, subT⟩ := p.inside p' keep.1 keep.2 p'.start
  have old : A' ⊆ C c B ∧ T' ⊆ C c H := by
    by_cases he : K = H
    · subst K
      have hf : ∀ i ∈ A, ∀ j ∈ T', G.Adj i j → j ∈ T := by
        intro i hi j hj e
        have hj' := p'.right hj
        rw [q.trade.right] at hj'
        rcases Finset.mem_union.mp hj' with h' | h'
        · exact p.out i hi j (Finset.mem_sdiff.mp h').1 e
        exact (a.near.2.1 i j e ((memC.mp (p.left hi)).trans (memC.mp (q.path.left h')).symm)).elim
      have hback : ∀ j ∈ T, ∀ i ∈ A', G.Adj i j → i ∈ A := by
        intro j hj i hi e
        have hi' := p'.left hi
        rw [q.trade.left] at hi'
        rcases Finset.mem_union.mp hi' with h' | h'
        · exact p.back j hj i (Finset.mem_sdiff.mp h').1 e.symm
        exact (a.near.2.1 i j e ((memC.mp (q.path.right h')).trans (memC.mp (p.right hj)).symm)).elim
      obtain ⟨sa, st⟩ := p'.link (· ∈ A) (· ∈ T) p.start (fun i hi j hj e =>
        ⟨fun h' => hf _ h' _ hj e, fun h' => hback _ h' _ hi e⟩)
      exact ⟨@fun _ hi => p.left (sa _ hi), @fun _ hj => p.right (st _ hj)⟩
    refine ⟨?_, by rw [← q.trade.other H hb (Ne.symm he)]; exact p'.right⟩
    intro i hi
    have h' := p'.left hi
    rw [q.trade.left] at h'
    rcases Finset.mem_union.mp h' with h' | h'
    · exact (Finset.mem_sdiff.mp h').1
    have ne : i ≠ v := fun eq => Finset.disjoint_left.mp (disjC hk) (q.path.right h')
      (eq.symm ▸ p.left p.start)
    have two := (p'.inner _ hi ne).1
    by_cases iz : i = z
    · subst i
      have := (reg_contact b hx hz (q.path.light a q.reg.ge h')).2.2 H hb hh
      omega
    have hp := q.before a b hk hx h' iz
    have := (reg_contact b hk hp.1 hp.2.1.le).2.2 H hb (Ne.symm he)
    omega
  obtain ⟨sa, st⟩ := p'.inside p old.1 old.2 p.start
  have eA : A' = A := Finset.ext fun _ => ⟨fun h' => sa h',fun h' => subA h'⟩
  have eT : T' = T := Finset.ext fun _ => ⟨fun h' => st h',fun h' => subT h'⟩
  subst A'; subst T'
  have ew : w' = w := by
    by_contra hn
    have hle : d G (C c B) w' ≤ d G (C c' B) w' := by
      apply Finset.card_le_card
      intro i hi
      have e := memN.mp hi
      exact memN.mpr ⟨e.1, keep.1 (p.back w' p'.finish i e.2 e.1)⟩
    rw [p.twice _ p'.finish hn, p'.last] at hle
    omega
  exact ew ▸ p'

section Matching

variable {L : (V → Fin r) → Prop} {M : Finset V} {m m₀ : V → V} {f c₀ : V → Fin r}

structure Family (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (S B X : Fin r) (F : Finset (Fin r)) (L : (V → Fin r) → Prop) : Prop where
  start : ∃ c, L c
  target : X ∈ F
  sel : ∀ {c}, L c → IsSelected G s c S B
  term : ∀ {c}, L c → ∀ H ∈ F, IsTerminal G c S H
  close : ∀ {c f H v w A T}, L c → H ∈ F → IsSelected G s f S B →
    Rotation G c f S B X H v w A T → L f

structure Matching (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (B X : Fin r) (M : Finset V) (m : V → V) : Prop where
  sub : M ⊆ C c X
  mate : ∀ i ∈ M, m i ∈ heavy G c B X
  edge : ∀ i ∈ M, G.Adj (m i) i
  inj : Set.InjOn m ↑M

lemma Matching.bound (h : Matching G c B X M m) : M.card ≤ (heavy G c B X).card := by
  rw [← Finset.card_image_of_injOn h.inj]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr h.mate)

def Free (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (B X : Fin r) (M : Finset V) (m : V → V) (v : V) : Prop :=
  v ∈ heavy G c B X ∧ v ∉ M.image m

lemma exposed (a : One G s c S B) (ht : IsTerminal G c S X) (h : Matching G c B X M m) :
    ∃ v, Free G c B X M m v := by
  obtain ⟨D,E,hd,_,lt,cl⟩ := deficient a ht
  by_contra hn
  have sub : D ⊆ E.image m := by
    intro i hi
    have hm : i ∈ M.image m := byContradiction (fun he => hn ⟨i, hd hi, he⟩)
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp hm
    subst i
    exact Finset.mem_image.mpr ⟨j, cl _ hi _ (h.sub hj) (h.edge _ hj), rfl⟩
  exact (not_lt_of_ge ((Finset.card_le_card sub).trans Finset.card_image_le)) lt

structure Optimal (G : SimpleGraph V) [DecidableRel G.Adj] (L : (V → Fin r) → Prop)
    (c : V → Fin r) (B X : Fin r) (M : Finset V) (m : V → V) : Prop where
  good : L c
  valid : Matching G c B X M m
  least : ∀ {f D n}, L f → Matching G f B X D n →
    (heavy G c B X).card - M.card ≤ (heavy G f B X).card - D.card

lemma optimum (b : Family G s S B X F L) :
    ∃ c M m, Optimal G L c B X M m := by
  obtain ⟨c, hc⟩ := b.start
  let ok : ℕ → Prop := fun k => ∃ f D n, L f ∧ Matching G f B X D n ∧
    (heavy G f B X).card - D.card = k
  have ex : ∃ k, ok k := ⟨_, c, ∅, id, hc, ⟨by simp, by simp, by simp, by intro i _ j _ h; exact h⟩, rfl⟩
  obtain ⟨f, D, n, hf, h, eq⟩ := Nat.find_spec ex
  exact ⟨f,D,n,hf,h,fun {g A l} hg hl => eq.le.trans (Nat.find_min' ex ⟨g,A,l,hg,hl,rfl⟩)⟩

lemma rematch (o : Optimal G L c B X M m) (hv : Free G c B X M m v)
    (hx : x ∈ C c X) (e : G.Adj v x) :
    x ∈ M ∧ Optimal G L c B X M (Function.update m x v) ∧
      Free G c B X M (Function.update m x v) (m x) := by
  have h := o.valid
  have ne : ∀ i ∈ M, m i ≠ v := fun i hi eq => hv.2 (Finset.mem_image.mpr ⟨i,hi,eq⟩)
  have h' : Matching G c B X (insert x M) (Function.update m x v) := by
    refine ⟨insert_sub hx h.sub, ?_, ?_, ?_⟩
    · intro i hi
      by_cases he : i = x
      · subst i; rw [Function.update_self]; exact hv.1
      rw [Function.update_of_ne he]
      exact h.mate _ ((Finset.mem_insert.mp hi).resolve_left he)
    · intro i hi
      by_cases he : i = x
      · subst i; rw [Function.update_self]; exact e
      rw [Function.update_of_ne he]
      exact h.edge _ ((Finset.mem_insert.mp hi).resolve_left he)
    · intro i hi j hj hij
      have mi := Finset.mem_insert.mp (show i ∈ insert x M from hi)
      have mj := Finset.mem_insert.mp (show j ∈ insert x M from hj)
      by_cases ix : i = x
      · by_cases jx : j = x
        · exact ix.trans jx.symm
        subst i
        rw [Function.update_self, Function.update_of_ne jx] at hij
        exact (ne _ (mj.resolve_left jx) hij.symm).elim
      rw [Function.update_of_ne ix] at hij
      by_cases jx : j = x
      · subst j
        rw [Function.update_self] at hij
        exact (ne _ (mi.resolve_left ix) hij).elim
      rw [Function.update_of_ne jx] at hij
      exact h.inj (mi.resolve_left ix) (mj.resolve_left jx) hij
  have hm : x ∈ M := by
    by_contra hn
    have le := o.least o.good h'
    have hle := h'.bound
    rw [Finset.card_insert_of_notMem hn] at le hle
    omega
  rw [Finset.insert_eq_of_mem hm] at h'
  refine ⟨hm, ⟨o.good, h', o.least⟩, h.mate _ hm, ?_⟩
  intro hx'
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hx'
  by_cases eq : i = x
  · subst i; rw [Function.update_self] at he; exact ne _ hm he.symm
  rw [Function.update_of_ne eq] at he
  exact eq (h.inj hi hm he)

lemma run_switch (b : Family G s S B X F L) (o : Optimal G L c B X M m)
    (hv : Free G c B X M m v) (hr : G.degree v = r) (hh : H ∈ F) (ne : H ≠ X)
    (p : Path G c S B H v w A T) :
    ∃ f, Rotation G c f S B X H v w A T ∧ Optimal G L f B X M m ∧ Free G f B X M m w := by
  have a := b.sel o.good
  have ht := b.term o.good H hh
  have hb := a.neB ht.1
  have hx := a.neB (b.term o.good X b.target).1
  obtain ⟨f, af, q⟩ := rotate a ht ne hv.1 hr p
  have lf := b.close o.good hh af q
  obtain ⟨sub, up, nw⟩ := q.sides a.toOne af.toOne hb hx
  have hf : Matching G f B X M m := by
    refine ⟨by rw [q.fixedX hx]; exact o.valid.sub, ?_, o.valid.edge, o.valid.inj⟩
    intro i hi
    exact sub (Finset.mem_sdiff.mpr ⟨o.valid.mate _ hi, fun he =>
      hv.2 (Finset.mem_image.mpr ⟨i,hi,Finset.mem_singleton.mp he⟩)⟩)
  have he : (heavy G c B X \ {v}).card + 1 = (heavy G c B X).card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hv.1)
    rwa [Finset.card_singleton] at h
  have eq : heavy G f B X = insert w (heavy G c B X \ {v}) := by
    apply Finset.eq_of_subset_of_card_le up
    rw [Finset.card_insert_of_notMem (show w ∉ heavy G c B X \ {v} from
      fun h => nw (Finset.mem_sdiff.mp h).1), he]
    have := o.least lf hf
    have := hf.bound
    omega
  have hc : (heavy G f B X).card = (heavy G c B X).card := by
    rw [eq, Finset.card_insert_of_notMem (show w ∉ heavy G c B X \ {v} from
      fun h => nw (Finset.mem_sdiff.mp h).1), he]
  refine ⟨f, q, ⟨lf, hf, ?_⟩, by rw [eq]; exact Finset.mem_insert_self .., ?_⟩
  · rw [hc]; exact o.least
  · exact fun hw => nw (Finset.image_subset_iff.mpr o.valid.mate hw)

/-- A run retains the domain of the matching. -/
inductive Run (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (S B X : Fin r) (F : Finset (Fin r)) (L : (V → Fin r) → Prop)
    (M : Finset V) (c₀ : V → Fin r) (m₀ : V → V) : (V → Fin r) → (V → V) → Prop
  | start (o : Optimal G L c₀ B X M m₀) : Run G s S B X F L M c₀ m₀ c₀ m₀
  | assign {c₁ m x₁ v₁} (prev : Run G s S B X F L M c₀ m₀ c₁ m)
      (hx : x₁ ∈ M) (o : Optimal G L c₁ B X M (Function.update m x₁ v₁))
      (e : Free G c₁ B X M (Function.update m x₁ v₁) (m x₁)) :
      Run G s S B X F L M c₀ m₀ c₁ (Function.update m x₁ v₁)
  | turn {c₁ m f₁ H₁ v₁ w₁ A₁ T₁} (prev : Run G s S B X F L M c₀ m₀ c₁ m)
      (hh : H₁ ∈ F) (q : Rotation G c₁ f₁ S B X H₁ v₁ w₁ A₁ T₁)
      (e : Free G c₁ B X M m v₁) (o : Optimal G L f₁ B X M m) (e' : Free G f₁ B X M m w₁) :
      Run G s S B X F L M c₀ m₀ f₁ m

lemma Run.opt (p : Run G s S B X F L M c₀ m₀ c m) : Optimal G L c B X M m := by
  cases p with
  | start o => exact o
  | assign _ _ o _ => exact o
  | turn _ _ _ _ o _ => exact o

lemma Run.same (b : Family G s S B X F L) (p : Run G s S B X F L M c₀ m₀ c m) :
    C c X = C c₀ X := by
  induction p with
  | start => rfl
  | assign _ _ _ _ ih => exact ih
  | turn _ _ q _ o _ ih =>
    exact (q.fixedX ((b.sel o.good).neB (b.term o.good _ b.target).1)).trans ih

def Uset (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (S B X : Fin r) (F : Finset (Fin r)) (L : (V → Fin r) → Prop)
    (M : Finset V) (c₀ : V → Fin r) (m₀ : V → V) :=
  Finset.univ.filter fun v => ∃ c m, Run G s S B X F L M c₀ m₀ c m ∧ Free G c B X M m v

local notation "U₀" => Uset G s S B X F L M c₀ m₀

lemma Run.mem (p : Run G s S B X F L M c₀ m₀ c m) (hv : Free G c B X M m v) :
    v ∈ U₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, m, p, hv⟩

lemma Run.original (p : Run G s S B X F L M c₀ m₀ c m) (i : V) :
    m₀ i ∈ U₀ ∨ m i = m₀ i := by
  induction p with
  | start => exact Or.inr rfl
  | @assign c m x v prev hx o e ih =>
    rcases ih with h | h
    · exact Or.inl h
    by_cases hi : i = x
    · subst i
      exact Or.inl (h ▸ (prev.assign hx o e).mem e)
    exact Or.inr ((Function.update_of_ne hi _ _).trans h)
  | turn _ _ _ _ _ _ ih => exact ih

/-- First exposure can be taken before the original helper path changes. -/
lemma first_exposure (b : Family G s S B X F L) (o : Optimal G L c₀ B X M m₀)
    (hu : v ∈ U₀) (hv : v ∈ heavy G c₀ B X) (hr : G.degree v = r)
    (hh : H ∈ F) (ne : H ≠ X) (p : Path G c₀ S B H v w A T) : w ∈ U₀ := by
  by_contra hn
  have stay : ∀ {c m}, Run G s S B X F L M c₀ m₀ c m →
      v ∈ heavy G c B X ∧ Path G c S B H v w A T ∧ v ∈ M.image m := by
    intro c m r₀
    have step : ∀ {f n}, Run G s S B X F L M c₀ m₀ f n →
        v ∈ heavy G f B X → Path G f S B H v w A T → v ∈ M.image n := by
      intro f n r' hv' p'
      by_contra h'
      have free : Free G f B X M n v := ⟨hv', h'⟩
      obtain ⟨k,q,ok,ek⟩ := run_switch b r'.opt free hr hh ne p'
      exact hn ((r'.turn hh q free ok ek).mem ek)
    induction r₀ with
    | start _ => exact ⟨hv,p,step (.start o) hv p⟩
    | assign prev hi on ew ih =>
      exact ⟨ih.1, ih.2.1, step (prev.assign hi on ew) ih.1 ih.2.1⟩
    | @turn c m f K u z D E prev hk q eu of' ez ih =>
      have a := (b.sel prev.opt.good).toOne
      have a' := (b.sel of'.good).toOne
      have hne : u ≠ v := fun eq => eu.2 (eq.symm ▸ ih.2.2)
      have hk' := a.neB (b.term prev.opt.good K hk).1
      have hx := a.neB (b.term prev.opt.good X b.target).1
      exact ⟨(q.sides a a' hk' hx).1 (Finset.mem_sdiff.mpr ⟨ih.1, by simp [hne.symm]⟩),
        persistence a a' (b.term of'.good H hh) hk' hx ne ih.1 hr ih.2.1 q hne ez.1, ih.2.2⟩
  obtain ⟨f,n,rn,ef⟩ := (Finset.mem_filter.mp hu).2
  exact ef.2 (stay rn).2.2

lemma Optimal.maximum (o : Optimal G L c B X M m) (h : Matching G c B X D m₀) :
    D.card ≤ M.card := by
  have := o.least o.good h
  have := h.bound
  omega

/-- All the initially free vertices count, in addition to the original
mates of the contact set. The difference in the second inequality is δ. -/
lemma deficiency (b : Family G s S B X F L) (o : Optimal G L c₀ B X M m₀) :
    ∃ E ⊆ C c₀ X, 1 ≤ (heavy G c₀ B X).card - M.card ∧
      E.card + ((heavy G c₀ B X).card - M.card) ≤ (U₀ ∩ C c₀ B).card ∧
      (∀ v ∈ U₀, 2 ≤ d G E v) ∧ ∀ v ∈ U₀, N G (C c₀ X) v = N G E v := by
  let E := (C c₀ X).filter fun i => ∃ u ∈ U₀, G.Adj u i
  have mate : ∀ i ∈ E, i ∈ M ∧ m₀ i ∈ U₀ := by
    intro i hi
    obtain ⟨xi,u,hu,e⟩ := Finset.mem_filter.mp hi
    obtain ⟨c,m,p,ev⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨im,on,em⟩ := rematch p.opt ev (by rw [p.same b]; exact xi) e
    refine ⟨im, ?_⟩
    rcases p.original i with h | h
    · exact h
    rw [← h]
    exact (p.assign im on em).mem em
  obtain ⟨v,ev⟩ := exposed (b.sel o.good).toOne (b.term o.good X b.target) o.valid
  have sub : E ⊆ M := @fun _ hi => (mate _ hi).1
  let Z := heavy G c₀ B X \ M.image m₀
  have count : Z.card + M.card = (heavy G c₀ B X).card := by
    have incl : M.image m₀ ⊆ heavy G c₀ B X := Finset.image_subset_iff.mpr o.valid.mate
    have h := Finset.card_sdiff_add_card_eq_card incl
    rw [Finset.card_image_of_injOn o.valid.inj] at h
    exact h
  have nz : 0 < Z.card := Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ev⟩
  have hsub : E.image m₀ ∪ Z ⊆ U₀ ∩ C c₀ B := by
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_inter.mpr ⟨(mate i hi).2, (Finset.mem_filter.mp (o.valid.mate i (sub hi))).1⟩
    have eu : Free G c₀ B X M m₀ u := Finset.mem_sdiff.mp h
    exact Finset.mem_inter.mpr ⟨(Run.start (s := s) (S := S) (F := F) o).mem eu,
      (Finset.mem_filter.mp eu.1).1⟩
  have disj : Disjoint (E.image m₀) Z := by
    rw [Finset.disjoint_left]
    intro u hu hz
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨i,sub hi,eq⟩)
  have all : ∀ v ∈ U₀, N G (C c₀ X) v = N G E v := by
    intro u hu
    ext i
    rw [memN,memN]
    exact ⟨fun h => ⟨h.1, Finset.mem_filter.mpr ⟨h.2,u,hu,h.1⟩⟩,
      fun h => ⟨h.1,(Finset.mem_filter.mp h.2).1⟩⟩
  refine ⟨E, Finset.filter_subset _ _, by omega, ?_, ?_, all⟩
  · have hl := Finset.card_le_card hsub
    have inj : Set.InjOn m₀ ↑E := by
      intro i hi j hj eq
      exact o.valid.inj (sub hi) (sub hj) eq
    rw [Finset.card_union_of_disjoint disj,Finset.card_image_of_injOn inj] at hl
    omega
  · intro u hu
    obtain ⟨c,m,p,ev'⟩ := (Finset.mem_filter.mp hu).2
    have h := (Finset.mem_filter.mp ev'.1).2
    rw [p.same b,degIn,all _ hu] at h
    exact h

lemma sum_fibers (f : V → Fin r) (A : Finset V) :
    ∑ i : Fin r, (A ∩ C f i).card = A.card := by
  have he : ∀ i, A ∩ C f i = A.filter (fun v => f v = i) := by
    intro i; ext v; simp
  simp_rw [he]
  exact (Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (s := A) (fun _ _ => Finset.mem_univ _)).symm

/-- Large contributors stay in the surplus. Each regular contributor can
be put there with the target and all the large contributors fixed. -/
structure Budget (G : SimpleGraph V) [DecidableRel G.Adj] (L : (V → Fin r) → Prop)
    (c : V → Fin r) (S B X : Fin r) (t : ℕ) (A T E : Finset V) : Prop where
  big : ∀ u ∈ A, u ∈ C c B ∧ r < G.degree u
  reg : ∀ u ∈ T, G.degree u = r ∧ ∃ f, L f ∧ C f X = C c X ∧ u ∈ C f B ∧ A ⊆ C f B
  sub : E ⊆ C c X
  edges : ∀ u ∈ A ∪ T, 2 ≤ d G E u
  allEdges : ∀ u ∈ A ∪ T, N G (C c X) u = N G E u
  origin : ∀ u ∈ T, u ∈ C c B ∨ ∃ f H v D Z, L f ∧ Rotation G c f S B X H v u D Z
  total : t * (E.card + 1) ≤ t * A.card + T.card

lemma path_copies {R : Finset V}
    (paths : ∀ u ∈ R, ∃ w A' T', Path G c S B H u w A' T')
    (send : ∀ u ∈ R, ∀ w D Z, Path G c S B H u w D Z → w ∈ E) : R.card ≤ E.card := by
  let w : V → V := fun u => if hu : u ∈ R then Classical.choose (paths u hu) else u
  have cert : ∀ u ∈ R, ∃ D Z, Path G c S B H u (w u) D Z := by
    intro u hu
    simpa [w,hu] using Classical.choose_spec (paths u hu)
  have inj : Set.InjOn w (R : Set V) := by
    intro u hu v hv eq
    obtain ⟨_,_,p⟩ := cert u hu
    obtain ⟨_,_,q⟩ := cert v hv
    by_contra hn
    exact Finset.disjoint_left.mp (p.separate q hn).2 p.finish (eq.symm ▸ q.finish)
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  refine Finset.image_subset_iff.mpr ?_
  intro u hu
  obtain ⟨D,Z,p⟩ := cert u hu
  exact send u hu _ D Z p

lemma count_copies {R : Finset V} (hb : ∀ i ∈ F, i ≠ B)
    (copies : ∀ H ∈ F, R.card ≤ (T ∩ C c (if H = X then B else H)).card) :
    F.card * R.card ≤ T.card := by
  let j : Fin r → Fin r := fun i => if i = X then B else i
  have inj : Set.InjOn j ↑F := by
    intro i hi k hk eq
    unfold j at eq
    by_cases ei : i = X
    · simp only [ei, ↓reduceIte] at eq
      by_cases ek : k = X
      · exact ei.trans ek.symm
      simp only [ek, ↓reduceIte] at eq
      exact (hb k hk eq.symm).elim
    simp only [ei, ↓reduceIte] at eq
    by_cases ek : k = X
    · simp only [ek, ↓reduceIte] at eq
      exact (hb i hi eq).elim
    simp only [ek, ↓reduceIte] at eq; exact eq
  calc
    F.card * R.card = ∑ _i ∈ F, R.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ F, (T ∩ C c (j i)).card := Finset.sum_le_sum copies
    _ = ∑ i ∈ F.image j, (T ∩ C c i).card := by rw [Finset.sum_image inj]
    _ ≤ ∑ i : Fin r, (T ∩ C c i).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = T.card := sum_fibers c T

lemma budget (b : Family G s S B X F L) :
    ∃ c A T E, L c ∧ Budget G L c S B X F.card A T E := by
  obtain ⟨c₀,M,m₀,o⟩ := optimum b
  let U := Uset G s S B X F L M c₀ m₀
  obtain ⟨E, sub, pos, lower, edges, allEdges⟩ := deficiency b o
  have lt : E.card < (U ∩ C c₀ B).card := by
    unfold U
    omega
  let A := (U ∩ C c₀ B).filter (fun u => r < G.degree u)
  let R := (U ∩ C c₀ B).filter (fun u => ¬ r < G.degree u)
  let T := U.filter (fun u => (G.degree u = r ∧
    ∃ f, L f ∧ C f X = C c₀ X ∧ u ∈ C f B ∧ A ⊆ C f B) ∧
    (u ∈ C c₀ B ∨ ∃ f H v D Z, L f ∧ Rotation G c₀ f S B X H v u D Z))
  have big : ∀ u ∈ A, u ∈ C c₀ B ∧ r < G.degree u := by
    intro u hu
    exact ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).2, (Finset.mem_filter.mp hu).2⟩
  have a := b.sel o.good
  have hx := a.neB (b.term o.good X b.target).1
  have reg : ∀ u ∈ R, u ∈ heavy G c₀ B X ∧ G.degree u = r := by
    intro u hu
    obtain ⟨hu, hl⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu,hb⟩ := Finset.mem_inter.mp hu
    have hh : u ∈ heavy G c₀ B X :=
      Finset.mem_filter.mpr ⟨hb,(edges _ hu).trans (subdeg sub)⟩
    exact ⟨hh, (reg_contact a.toOne hx hh (not_lt.mp hl)).1⟩
  have copies : ∀ H ∈ F, R.card ≤ (T ∩ C c₀ (if H = X then B else H)).card := by
    intro H hh
    by_cases he : H = X
    · simp only [he, ↓reduceIte]
      apply Finset.card_le_card
      intro u hu
      obtain ⟨hu', hb⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp hu).1
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨hu', ⟨(reg u hu).2,c₀,o.good,rfl,hb,@fun _ hi => (big _ hi).1⟩, Or.inl hb⟩, hb⟩
    simp only [he, ↓reduceIte]
    have ht := b.term o.good H hh
    have paths : ∀ u ∈ R, ∃ w A' T', Path G c₀ S B H u w A' T' := by
      intro u hu
      obtain ⟨hv,hr⟩ := reg u hu
      exact path a.toOne ht (Finset.mem_filter.mp hv).1
        ((reg_contact a.toOne hx hv hr.le).2.2 H (a.neB ht.1) he)
    refine path_copies paths ?_
    intro u hu w D Z p
    obtain ⟨hv,hr⟩ := reg u hu
    have hw := first_exposure b o (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1
      hv hr hh he p
    obtain ⟨f,hf,q⟩ := rotate a ht he hv hr p
    have wb : w ∈ C f B := by
      rw [q.trade.left]; exact Finset.mem_union_right _ p.finish
    have wh : w ∈ heavy G f B X := Finset.mem_filter.mpr ⟨wb,
      by rw [q.fixedX hx]; exact (edges _ hw).trans (subdeg sub)⟩
    have wl := p.light a.toOne hr.ge p.finish
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨hw, ⟨(reg_contact hf.toOne hx wh wl).1,f,b.close o.good hh hf q,q.fixedX hx,wb,
        @fun _ hi => q.keepLarge (big _ hi).1 (big _ hi).2⟩,
        Or.inr ⟨f,H,u,D,Z,b.close o.good hh hf q,q⟩⟩, p.right p.finish⟩
  have num := count_copies (fun i hi => a.neB (b.term o.good i hi).1) copies
  have su : A ∪ T ⊆ U := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).1
    exact (Finset.mem_filter.mp hi).1
  refine ⟨c₀,A,T,E,o.good,big,fun _ hu => (Finset.mem_filter.mp hu).2.1, sub,
    fun _ hi => edges _ (su hi),fun _ hi => allEdges _ (su hi),
    fun _ hi => (Finset.mem_filter.mp hi).2.2, ?_⟩
  · have he : A.card + R.card = (U ∩ C c₀ B).card :=
      Finset.card_filter_add_card_filter_not ..
    have hl : E.card + 1 ≤ A.card + R.card := by rw [he]; exact lt
    have := Nat.mul_le_mul_left F.card hl
    rw [Nat.mul_add F.card A.card R.card] at this
    omega

end Matching

lemma count_edges (G : SimpleGraph V) [DecidableRel G.Adj] (A E : Finset V) :
    (∑ x ∈ E, d G A x) = ∑ u ∈ A, d G E u := by
  have count : ∀ U : Finset V, ∀ i, d G U i = ∑ j ∈ U, if G.Adj i j then 1 else 0 := by
    intro U i
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have eq : N G U i = U.filter (G.Adj i) := by ext j; simp [and_comm]
    rw [degIn,eq]
  simp_rw [count]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : G.Adj i u
  · simp only [h, h.symm, ↓reduceIte]
  simp only [h, show ¬ G.Adj u i from fun e => h e.symm, ↓reduceIte]

lemma edges_lower (h : ∀ u ∈ A, 2 ≤ d G E u) :
    2 * A.card ≤ ∑ x ∈ E, d G A x := by
  rw [count_edges]
  have := Finset.sum_le_sum h
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at this
  exact this

omit [Fintype V] in
/-- At least two entries exceed the baseline. If all such entries belong
to a prescribed pair, both attain the upper bound. -/
lemma surplus {t : ℕ} (ht : 0 < t) (W : V → ℕ)
    (hs : 2 * t * (E.card + 1) ≤ ∑ x ∈ E, W x)
    (hb : ∀ x ∈ E, W x ≤ 3 * t) :
    let R := E.filter (fun x => 2 * t < W x)
    2 ≤ R.card ∧ (R.card ≤ 2 → ∀ x ∈ R, W x = 3 * t) := by
  let R := E.filter (fun x => 2 * t < W x)
  have sub : R ⊆ E := Finset.filter_subset _ _
  have h₁ : (∑ x ∈ R, W x) ≤ R.card * (3 * t) := by
    have le := Finset.sum_le_sum (s := R) (fun _ hx => hb _ (sub hx))
    rwa [Finset.sum_const, smul_eq_mul] at le
  have h₂ : (∑ x ∈ E \ R, W x) ≤ (E \ R).card * (2 * t) := by
    have bound : ∀ x ∈ E \ R, W x ≤ 2 * t := fun _ hx => le_of_not_gt fun h =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h⟩)
    have le := Finset.sum_le_sum bound
    rwa [Finset.sum_const, smul_eq_mul] at le
  rw [← Finset.sum_sdiff sub, ← Finset.card_sdiff_add_card_eq_card sub,
    Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm (2*t) (E \ R).card] at hs
  have hl : 2 ≤ R.card := by
    by_contra hn
    have he : R.card = 0 ∨ R.card = 1 := by omega
    rcases he with he | he <;> rw [he] at hs h₁ <;> omega
  refine ⟨hl, fun h => ?_⟩
  have eq : (∑ x ∈ R, W x) = ∑ _x ∈ R, 3 * t := by
    have he : R.card = 2 := le_antisymm h hl
    rw [Finset.sum_const, smul_eq_mul, he]
    rw [he] at hs h₁
    omega
  exact (Finset.sum_eq_sum_iff_of_le (fun _ hx => hb _ (sub hx))).mp eq

lemma rich (a : IsSelected G s c S B) (ht : ∀ i ∈ F, IsTerminal G c S i)
    (hv : v ∈ C c B) (hl : r < G.degree v) :
    r + F.card ≤ G.degree v + 1 ∧
      (G.degree v + 1 = r + F.card →
        ∀ i, i ≠ B → d G (C c i) v = if i ∈ F then 2 else 1) := by
  let U := (Finset.univ : Finset (Fin r)).erase B
  have sub : F ⊆ U := @fun _ hi => Finset.mem_erase.mpr ⟨a.neB (ht _ hi).1, Finset.mem_univ _⟩
  have card : U.card + 1 = r := by
    rw [Finset.card_erase_add_one (Finset.mem_univ B), Finset.card_univ, Fintype.card_fin]
  have hs := sum_degIn_colorClass G c v
  have hz := degIn_self_eq_zero a.near.2.1 v
  rw [memC.mp hv] at hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ B), hz, zero_add] at hs
  have le : ∀ i ∈ U, (if i ∈ F then 2 else 1) ≤ d G (C c i) v := by
    intro i hi
    split
    · rename_i h; exact a.double (ht i h) hv hl
    · exact a.contact hv (Finset.mem_erase.mp hi).1
  have count : (∑ i ∈ U, if i ∈ F then 2 else 1 : ℕ) = U.card + F.card := by
    rw [← Finset.sum_sdiff sub]
    have l : (∑ i ∈ U \ F, if i ∈ F then 2 else 1 : ℕ) = ∑ _i ∈ U \ F, 1 :=
      Finset.sum_congr rfl fun _ hi => by simp only [(Finset.mem_sdiff.mp hi).2, ↓reduceIte]
    have m : (∑ i ∈ F, if i ∈ F then 2 else 1 : ℕ) = ∑ _i ∈ F, 2 :=
      Finset.sum_congr rfl fun _ hi => by simp only [hi, ↓reduceIte]
    rw [l,m,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
    have := Finset.card_sdiff_add_card_eq_card sub
    omega
  have h := Finset.sum_le_sum le
  rw [count, hs] at h
  refine ⟨by omega, fun he i hi => ?_⟩
  have sumEq : (∑ j ∈ U, if j ∈ F then 2 else 1 : ℕ) = ∑ j ∈ U, d G (C c j) v := by
    rw [count, hs]; omega
  exact ((Finset.sum_eq_sum_iff_of_le le).mp sumEq i
    (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)).symm

section Weights
variable {L : (V → Fin r) → Prop}

/-- We count in units of 1/(2t). On a large contributor we can charge
t units to each incident edge. This upper envelope agrees with the
equal split at every centre of positive excess. -/
def load (G : SimpleGraph V) [DecidableRel G.Adj] (A T : Finset V) (t : ℕ) (x : V) :=
  t * d G A x + d G T x

structure External (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (S B X : Fin r) (F : Finset (Fin r)) (L : (V → Fin r) → Prop) (D : Finset V) : Prop
    extends Family G s S B X F L where
  many : 2 ≤ F.card
  incl : ∀ {c}, L c → C c B ⊆ D
  bound : ∀ {c}, L c → ∀ x ∈ C c X, d G D x + r ≤ G.degree x + F.card + 2

lemma Budget.regular_two (p : Budget G L c S B X F.card A T E)
    (b : Family G s S B X F L) (hu : v ∈ T) : d G (C c X) v = 2 := by
  obtain ⟨hr,f,hf,eq,hv,-⟩ := p.reg v hu
  have a := (b.sel hf).toOne
  have hh : v ∈ heavy G f B X := by
    refine Finset.mem_filter.mpr ⟨hv,?_⟩
    rw [eq]
    exact (p.edges v (Finset.mem_union_right _ hu)).trans (subdeg p.sub)
  rw [← eq]
  exact (reg_contact a (a.neB (b.term hf X b.target).1) hh hr.le).2.1

/-- Total received at a target vertex. Each of the two sums runs over
incident edges, and their contributor sets are disjoint by degree. -/
def weight (G : SimpleGraph V) [DecidableRel G.Adj] (Y A T : Finset V) (t : ℕ) (x : V) : ℚ :=
  (∑ u ∈ N G A x, (1 : ℚ) / (d G Y u : ℚ)) + ∑ _u ∈ N G T x, (1 : ℚ) / (2 * (t : ℚ))

lemma incidence (G : SimpleGraph V) [DecidableRel G.Adj] (A E : Finset V) (w : V → ℚ) :
    (∑ x ∈ E, ∑ u ∈ N G A x, w u) = ∑ u ∈ A, (d G E u : ℚ) * w u := by
  have expand : ∀ (U : Finset V) (i : V) (k : V → ℚ),
      (∑ j ∈ N G U i, k j) = ∑ j ∈ U, if G.Adj i j then k j else 0 := by
    intro U i k
    have eq : N G U i = U.filter (G.Adj i) := by ext j; simp [and_comm]
    rw [eq,Finset.sum_filter]
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have e := expand E u (fun _ => w u)
  rw [Finset.sum_const,nsmul_eq_mul] at e
  rw [degIn,e]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : G.Adj i u
  · simp only [h, h.symm, ↓reduceIte]
  simp only [h, show ¬ G.Adj u i from fun a => h a.symm, ↓reduceIte]

lemma twice_pos {t : ℕ} (ht : 2 ≤ t) : (0 : ℚ) < 2 * (t : ℚ) := by
  have h : (0 : ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  exact mul_pos (by norm_num) h

/-- Summing first over contributors recovers one unit per large vertex
and one unit for each group of t regular contributors. -/
lemma Budget.total_weight (p : Budget G L c S B X F.card A T E)
    (b : External G s S B X F L D) :
    (E.card : ℚ) + 1 ≤ ∑ x ∈ E, weight G (C c X) A T F.card x := by
  have largeSum : ∀ u ∈ A, (d G E u : ℚ) * (1 / (d G (C c X) u : ℚ)) = 1 := by
    intro u hu
    have hm : u ∈ A ∪ T := Finset.mem_union_left _ hu
    have hn : (d G E u : ℚ) ≠ 0 := by
      exact_mod_cast (show d G E u ≠ 0 by have := p.edges u hm; omega)
    have he : d G (C c X) u = d G E u := congrArg Finset.card (p.allEdges u hm)
    rw [he,← mul_div_assoc,mul_one,div_self hn]
  have regSum : ∀ u ∈ T, (d G E u : ℚ) * (1 / (2 * (F.card : ℚ))) =
      2 * (1 / (2 * (F.card : ℚ))) := by
    intro u hu
    have he : d G (C c X) u = d G E u :=
      congrArg Finset.card (p.allEdges u (Finset.mem_union_right _ hu))
    norm_num [← he,p.regular_two b.toFamily hu]
  have h : (F.card : ℚ) * (E.card + (1 : ℚ)) ≤
      (F.card : ℚ) * A.card + T.card := by exact_mod_cast p.total
  unfold weight
  rw [Finset.sum_add_distrib,incidence,incidence,Finset.sum_congr rfl largeSum,
    Finset.sum_congr rfl regSum,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,← mul_assoc,← mul_div_assoc,mul_one,add_comm (A.card : ℚ),
    ← sub_le_iff_le_add,le_div_iff₀ (twice_pos b.many)]
  calc
    _ = ((F.card : ℚ) * (E.card + (1 : ℚ)) - (F.card : ℚ) * A.card) * 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr
      (by rw [add_comm (T.card : ℚ)]; exact h)) (by norm_num)

lemma load_arith {t i j : ℕ} (ht : 2 ≤ t)
    (h₁ : i = 0 → 0 < j → j ≤ t + 2) (h₂ : 0 < i → i + j ≤ 3) :
    t*i+j ≤ 3*t ∧ (2*t < t*i+j → 2 ≤ i ∧ i+j = 3) ∧ (t*i+j = 3*t → i = 3) := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · rw [hi,hj]; omega
    have := h₁ hi (by omega)
    rw [hi]; omega
  have bound := h₂ (by omega)
  have h : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with h | h | h <;> subst i <;> omega

lemma Budget.point (b : External G s S B X F L D) (hc : L c)
    (p : Budget G L c S B X F.card A T E) (hx : x ∈ E) :
    load G A T F.card x ≤ 3 * F.card ∧
    (2 * F.card < load G A T F.card x →
      2 ≤ d G A x ∧ d G A x + d G T x = 3 ∧ d G D x = 3 ∧
      G.degree x + F.card = r + 1 ∧
      (∀ u ∈ A, G.Adj x u → G.degree u + 1 = r + F.card)) ∧
    (load G A T F.card x = 3 * F.card → d G A x = 3) := by
  have a := b.sel hc
  have hbound := b.bound hc x (p.sub hx)
  have hsub : A ∪ T ⊆ D := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact b.incl hc (p.big i hi).1
    obtain ⟨-, f, hf, -, h, -⟩ := p.reg i hi
    exact b.incl hf h
  have hd : Disjoint A T := Finset.disjoint_left.mpr @fun i hi hj =>
    (ne_of_gt (p.big i hi).2) (p.reg i hj).1
  have le := subdeg (G := G) (v := x) hsub
  rw [degIn_union_disjoint G hd] at le
  have top : ∀ u ∈ A, G.Adj x u → r + F.card ≤ G.degree u + 1 ∧ G.degree x + F.card ≤ r + 1 := by
    intro u hu e
    have h := (rich a (b.term hc) (p.big u hu).1 (p.big u hu).2).1
    have := a.ore x u e
    exact ⟨h, by omega⟩
  have big : 0 < d G A x → G.degree x + F.card ≤ r + 1 := by
    intro h
    obtain ⟨u, hu,e⟩ := (meets_iff_degIn_pos ..).mpr h
    exact (top _ hu e).2
  have reg : 0 < d G T x → G.degree x ≤ r := by
    intro h
    obtain ⟨i,hi,e⟩ := (meets_iff_degIn_pos ..).mpr h
    have := a.ore _ _ e
    have := (p.reg i hi).1
    omega
  obtain ⟨up, pos, eq⟩ := load_arith (i := d G A x) (j := d G T x)
    b.many (fun _ hj => by have := reg hj; omega) (fun hi => by have := big hi; omega)
  refine ⟨up, fun h => ?_, eq⟩
  obtain ⟨h₁,h₂⟩ := pos h
  have := big (by omega)
  refine ⟨h₁,h₂,by omega,by omega,fun u hu e => ?_⟩
  have := (top u hu e).1
  have := a.ore _ _ e
  omega

lemma Budget.weight_bound (p : Budget G L c S B X F.card A T E)
    (b : External G s S B X F L D) (hc : L c) (hx : x ∈ E) :
    weight G (C c X) A T F.card x ≤ (load G A T F.card x : ℚ) / (2 * (F.card : ℚ)) ∧
    (2 * F.card < load G A T F.card x →
      weight G (C c X) A T F.card x = (load G A T F.card x : ℚ) / (2 * (F.card : ℚ))) := by
  have hp := twice_pos b.many
  have formula : (d G A x : ℚ) * (1 / 2) + (d G T x : ℚ) * (1 / (2 * (F.card : ℚ))) =
      (load G A T F.card x : ℚ) / (2 * (F.card : ℚ)) := by
    apply (eq_div_iff hp.ne').mpr
    rw [add_mul,mul_assoc (d G T x : ℚ),div_mul_cancel₀ _ hp.ne']
    simp only [load,Nat.cast_add,Nat.cast_mul]
    ring
  have half : (∑ _u ∈ N G A x, (1 : ℚ) / 2) = (d G A x : ℚ) * (1 / 2) := by
    rw [degIn,Finset.sum_const,nsmul_eq_mul]
  unfold weight
  rw [Finset.sum_const,nsmul_eq_mul,← formula,← half]
  constructor
  · refine add_le_add (Finset.sum_le_sum ?_) le_rfl
    intro u hu
    have h := (p.edges u (Finset.mem_union_left _ (memN.mp hu).2)).trans (subdeg p.sub)
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  intro high
  obtain ⟨-,-,-,-,eq⟩ := (p.point b hc hx).2.1 high
  refine congrArg (fun z : ℚ => z + (d G T x : ℚ) * (1 / (2 * (F.card : ℚ))))
    (Finset.sum_congr rfl ?_)
  intro u hu
  obtain ⟨e,m⟩ := memN.mp hu
  obtain ⟨ub,hl⟩ := p.big u m
  have he := (rich (b.sel hc) (b.term hc) ub hl).2 (eq u m e) X
    ((b.sel hc).neB (b.term hc X b.target).1)
  simp only [b.target, ↓reduceIte] at he
  norm_num [he]

lemma Budget.positive_iff (p : Budget G L c S B X F.card A T E)
    (b : External G s S B X F L D) (hc : L c) (hx : x ∈ E) :
    1 < weight G (C c X) A T F.card x ↔ 2 * F.card < load G A T F.card x := by
  have h := p.weight_bound b hc hx
  have iff' : (1 : ℚ) < (load G A T F.card x : ℚ) / (2 * (F.card : ℚ)) ↔
      2 * F.card < load G A T F.card x := by
    rw [lt_div_iff₀ (twice_pos b.many),one_mul]
    norm_cast
  exact ⟨fun hw => iff'.mp (hw.trans_le h.1),fun hl => by rw [h.2 hl]; exact iff'.mpr hl⟩

lemma Budget.total_load (p : Budget G L c S B X F.card A T E)
    (b : External G s S B X F L D) (hc : L c) :
    2 * F.card * (E.card + 1) ≤ ∑ x ∈ E, load G A T F.card x := by
  have upper : ∀ x ∈ E, weight G (C c X) A T F.card x * (2 * (F.card : ℚ)) ≤
      (load G A T F.card x : ℚ) :=
    fun _ hx => (le_div_iff₀ (twice_pos b.many)).mp (p.weight_bound b hc hx).1
  have hl := mul_le_mul_of_nonneg_right (p.total_weight b) (twice_pos b.many).le
  have hu := Finset.sum_le_sum upper
  rw [← Finset.sum_mul] at hu
  have h := hl.trans hu
  rw [mul_comm] at h
  exact_mod_cast h

def Center (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (B X : Fin r) (x : V) : Prop :=
  x ∈ C c X ∧ d G (C c B) x = 3 ∧
    ∀ u ∈ C c B, G.Adj x u → u ∈ heavy G c B X

/-- A positive centre can be read with all three contributors in the surplus. -/
lemma prepare (b : External G s S B X F L D) (hc : L c)
    (p : Budget G L c S B X F.card A T E) (hx : x ∈ E)
    (hp : 2 * F.card < load G A T F.card x) :
    ∃ f y, L f ∧ Center G f B X x ∧ G.degree x + F.card = r + 1 ∧
      y ∈ C f B ∧ G.Adj x y ∧ r < G.degree y ∧ G.degree y + 1 = r + F.card ∧
      (load G A T F.card x = 3 * F.card → ∀ u, G.Adj x u → u ∈ D → r < G.degree u) := by
  obtain ⟨-, pos, eq⟩ := p.point b hc hx
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := pos hp
  obtain ⟨y,hy,e,-⟩ := next_neighbor h₁ x
  have hd : Disjoint A T := Finset.disjoint_left.mpr @fun i hi hj =>
    (ne_of_gt (p.big i hi).2) (p.reg i hj).1
  have ex : ∃ f, L f ∧ C f X = C c X ∧ A ⊆ C f B ∧ N G T x ⊆ C f B := by
    by_cases ht : 0 < d G T x
    · obtain ⟨z,hz,ez⟩ := (meets_iff_degIn_pos ..).mpr ht
      obtain ⟨-, f, hf, hfX, fz, fa⟩ := p.reg z hz
      refine ⟨f,hf,hfX,fa,@fun u hu => ?_⟩
      have he := memN.mp hu
      rw [unique (show d G T x ≤ 1 by omega) he.2 he.1 hz ez]
      exact fz
    exact ⟨c,hc,rfl,@fun _ hi => (p.big _ hi).1,@fun _ hi =>
      (ht (Finset.card_pos.mpr ⟨_,hi⟩)).elim⟩
  obtain ⟨f,hf,hfx,fa,ft⟩ := ex
  have sub : N G (A ∪ T) x ⊆ N G (C f B) x := by
    intro u hu
    obtain ⟨eu,hu⟩ := memN.mp hu
    exact memN.mpr ⟨eu, (Finset.mem_union.mp hu).elim (fun h => fa h)
      (fun h => ft (memN.mpr ⟨eu,h⟩))⟩
  have le : d G (C f B) x ≤ 3 := (subdeg (b.incl hf)).trans h₃.le
  rw [← degIn_union_disjoint G hd] at h₂
  have heq := Finset.eq_of_subset_of_card_le sub (le.trans h₂.ge)
  refine ⟨f,y,hf,⟨by rw [hfx]; exact p.sub hx, by unfold degIn; rw [← heq]; exact h₂,
    fun u hu eu => ?_⟩,h₄,fa hy,e,(p.big y hy).2,h₅ y hy e,fun h u eu du => ?_⟩
  · have hm : u ∈ A ∪ T := (memN.mp (show u ∈ N G (A ∪ T) x by
      rw [heq]; exact memN.mpr ⟨eu,hu⟩)).2
    exact Finset.mem_filter.mpr ⟨hu, by rw [hfx]; exact (p.edges u hm).trans (subdeg p.sub)⟩
  · have eq' : N G A x = N G D x := Finset.eq_of_subset_of_card_le
      (@fun _ hi => memN.mpr ⟨(memN.mp hi).1,b.incl hf (fa (memN.mp hi).2)⟩)
      (h₃.le.trans (eq h).ge)
    exact (p.big u (memN.mp (show u ∈ N G A x by rw [eq']; exact memN.mpr ⟨eu,du⟩)).2).2

lemma positive (b : External G s S B X F L D) :
    ∃ f x y, L f ∧ Center G f B X x ∧ G.degree x + F.card = r + 1 ∧
      y ∈ C f B ∧ G.Adj x y ∧ r < G.degree y ∧ G.degree y + 1 = r + F.card := by
  obtain ⟨c,A,T,E,hc,p⟩ := budget b.toFamily
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (E.filter
    (fun i => 2 * F.card < load G A T F.card i)).card from
      lt_of_lt_of_le (by decide : 0 < 2)
        (surplus (by have := b.many; omega) _ (p.total_load b hc) (fun _ h => (p.point b hc h).1)).1)
  have h := Finset.mem_filter.mp hx
  obtain ⟨f,y,hf,z,k,i,e,l,m,-⟩ := prepare b hc p h.1 h.2
  exact ⟨f,x,y,hf,z,k,i,e,l,m⟩

end Weights

def full (S B : Fin r) := (Finset.univ.erase B).erase S

@[local simp] lemma mem_full : X ∈ full S B ↔ X ≠ S ∧ X ≠ B := by simp [full]

lemma full_size (h : S ≠ B) : (full S B).card + 2 = r := by
  have h₁ := Finset.card_erase_add_one (show S ∈ Finset.univ.erase B by simp [h])
  have h₂ := Finset.card_erase_add_one (Finset.mem_univ B)
  rw [Finset.card_univ, Fintype.card_fin] at h₂
  unfold full
  omega

lemma pair_of_card {α : Type} {U : Finset α} (h : 2 ≤ U.card) :
    ∃ i ∈ U, ∃ j ∈ U, i ≠ j := by
  by_contra hn
  have : U.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    exact byContradiction fun ne => hn ⟨i,hi,j,hj,ne⟩
  omega

lemma follow {R : Finset (Fin r)} {i j : Fin r} (h : ReachesIn G c R i j)
    (ha : ∀ i ∈ R, ∀ j ∈ R, MoveArc G c i j → MoveArc G c' i j) :
    ReachesIn G c' R i j := by
  obtain ⟨hi, h⟩ := h
  refine ⟨hi,?_⟩
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    exact .tail ih ⟨step.1,step.2.1,ha _ step.1 _ step.2.1 step.2.2⟩

def Pure (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r) (B : Fin r) (x : V) :=
  G.neighborFinset x ⊆ C c B

lemma Pure.miss (p : Pure G c B x) (hi : X ≠ B) : Misses G (C c X) x :=
  fun _ hu e => Finset.disjoint_left.mp (disjC hi) hu (p ((G.mem_neighborFinset ..).mpr e))

lemma pure_of_degree (h : G.degree x ≤ d G (C c B) x) : Pure G c B x := by
  have he : G.neighborFinset x = N G (C c B) x := tight (Finset.filter_subset _ _) h
  intro i hi
  rw [he] at hi
  exact (memN.mp hi).2

lemma pure_swap (a : One G s c S B)
    (hx : x ∈ C c X) (hw : w ∈ C c H) (nx : X ≠ B) (nh : H ≠ B) (ne : X ≠ H)
    (px : Pure G c B x) (pw : Pure G c B w) :
    ∃ f, One G s f S B ∧ Trade c f X H {x} {w} ∧ C f B = C c B ∧
      ∀ i, IsTerminal G c S i → IsTerminal G f S i := by
  obtain ⟨f,hf,tr⟩ := swap a.near ne hx hw
    (fun _ hu e => (px.miss nh _ hu e).elim) (fun _ hu e => (pw.miss nx _ hu e).elim)
  have eb := tr.other B nx.symm nh.symm
  have fw : w ∈ C f X := by rw [tr.left]; simp
  have fx : x ∈ C f H := by rw [tr.right]; simp
  have arc : ∀ i ∈ accClasses G c S, ∀ j ∈ accClasses G c S, MoveArc G c i j → MoveArc G f i j := by
    rintro i hi j hj ⟨z,nij,hz,mz⟩
    have miss : ∀ u, Pure G c B u → Misses G (C f j) u := by
      intro u hu
      refine Pure.miss ?_ (a.neB hj)
      unfold Pure; rw [eb]; exact hu
    by_cases ix : i = X
    · rw [ix]; exact ⟨w, ix ▸ nij, memC.mp fw, miss _ pw⟩
    by_cases ih : i = H
    · rw [ih]; exact ⟨x, ih ▸ nij, memC.mp fx, miss _ px⟩
    refine ⟨z,nij,memC.mp (by rw [tr.other i ix ih]; exact memC.mpr hz),fun u hu e => ?_⟩
    by_cases jx : j = X
    · subst j; rw [tr.left] at hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact mz _ (Finset.mem_sdiff.mp hu).1 e
      rw [Finset.mem_singleton.mp hu] at e
      exact pw.miss (a.neB hi) z (memC.mpr hz) e.symm
    by_cases jh : j = H
    · subst j; rw [tr.right] at hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact mz _ (Finset.mem_sdiff.mp hu).1 e
      rw [Finset.mem_singleton.mp hu] at e
      exact px.miss (a.neB hi) z (memC.mpr hz) e.symm
    rw [tr.other j jx jh] at hu
    exact mz _ hu e
  have b : One G s f S B := by
    refine ⟨a.toObstruction,hf,fun i hi => (mem_accClasses_iff ..).mpr ?_⟩
    have hr := reaches_iff_reachesIn_accClasses.mp ((mem_accClasses_iff ..).mp (a.acc i hi))
    exact reachesIn_mono (Finset.subset_univ _) (follow hr arc)
  refine ⟨f,b,tr,eb,fun i hi => ⟨b.acc i (a.neB hi.1),hi.2.1,?_⟩⟩
  rw [b.names, ← a.names]
  exact fun u hu ne' => follow (hi.2.2 u hu ne')
    (fun _ h₁ _ h₂ => arc _ (Finset.mem_erase.mp h₁).2 _ (Finset.mem_erase.mp h₂).2)

lemma finish_biclique {I : Finset V} (hc : I.card = 3) (_hy : y ∈ I)
    (dy : G.degree y = 2*r-3)
    (h : ∀ z, G.Adj y z → ∀ u ∈ I, G.Adj z u) :
    ∃ f : completeBipartiteGraph (Fin 3) (Fin (2*r-3)) →g G, Function.Injective f := by
  let l : Fin 3 ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc])).symm
  let t : Fin (2*r-3) ≃ G.neighborFinset y :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_neighborFinset_eq_degree, dy])).symm
  have e : ∀ i j, G.Adj (t j).1 (l i).1 :=
    fun i j => h _ ((G.mem_neighborFinset ..).mp (t j).2) _ (l i).2
  let f : completeBipartiteGraph (Fin 3) (Fin (2*r-3)) →g G :=
    { toFun := Sum.elim (fun i => (l i).1) (fun j => (t j).1)
      map_rel' := by
        rintro (i | i) (j | j) he
        · simp at he
        · exact (e i j).symm
        · exact e j i
        · simp at he }
  refine ⟨f, ?_⟩
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (l.injective (Subtype.ext he))
  · exact ((e i j).ne.symm he).elim
  · exact ((e j i).ne he).elim
  · exact congrArg Sum.inr (t.injective (Subtype.ext he))

abbrev Biclique (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ f : completeBipartiteGraph (Fin 3) (Fin (2*r-3)) →g G, Function.Injective f

/-! ### Three colors -/

lemma prune (a : One G s c S B) (h : IsTerminal G c S X) :
    ∃ D E, D ⊆ heavy G c B X ∧ E ⊆ C c X ∧ E.card < D.card ∧
      (∀ i ∈ D, ∀ j ∈ C c X, G.Adj i j → j ∈ E) ∧ ∀ j ∈ E, 2 ≤ d G D j := by
  let ok : ℕ → Prop := fun k => ∃ D E, D ⊆ heavy G c B X ∧ E ⊆ C c X ∧ E.card < D.card ∧
    (∀ i ∈ D, ∀ j ∈ C c X, G.Adj i j → j ∈ E) ∧ E.card = k
  obtain ⟨U,W,hu,hw,lt,cl⟩ := deficient a h
  have ex : ∃ k, ok k := ⟨_,U,W,hu,hw,lt,cl,rfl⟩
  obtain ⟨D,E,hd,he,lt',cl',eq⟩ := Nat.find_spec ex
  refine ⟨D,E,hd,he,lt',cl',fun j hj => ?_⟩
  by_contra hn
  have sub : N G D j ⊆ D := @fun _ h' => (memN.mp h').2
  have card := Finset.card_sdiff_add_card_eq_card sub
  have ce := Finset.card_erase_add_one hj
  unfold degIn at hn
  refine Nat.find_min ex (show (E.erase j).card < Nat.find ex by omega)
    ⟨D \ N G D j, E.erase j, @fun _ hi => hd (Finset.mem_sdiff.mp hi).1,
      @fun _ hi => he (Finset.mem_erase.mp hi).2, by omega, ?_, rfl⟩
  intro i hi z hz e
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_erase.mpr ⟨fun h' => hn (memN.mpr ⟨h' ▸ e.symm,hi⟩),cl' _ hi _ hz e⟩

lemma triple_vertices (a : One G s c S B) (h : IsTerminal G c S X) (hr : r = 3) :
    ∃ D E, D ⊆ heavy G c B X ∧ E ⊆ C c X ∧
      (∀ i ∈ D, ∀ j ∈ C c X, G.Adj i j → j ∈ E) ∧ (∀ j ∈ E, 2 ≤ d G D j) ∧
      2 ≤ (E.filter (fun x => d G D x = 3 ∧ G.degree x = 3)).card := by
  obtain ⟨D,E,hd,he,lt,cl,lo⟩ := prune a h
  have ge : ∀ i ∈ D, 2 ≤ d G E i := by
    intro i hi
    refine (Finset.mem_filter.mp (hd hi)).2.trans (Finset.card_le_card ?_)
    intro j hj
    exact memN.mpr ⟨(memN.mp hj).1,cl _ hi _ (memN.mp hj).2 (memN.mp hj).1⟩
  have hi : ∀ x ∈ E, G.degree x ≤ 3 := by
    intro x hx
    obtain ⟨i,hi,e,-⟩ := next_neighbor (lo x hx) x
    obtain ⟨hb,dbl⟩ := Finset.mem_filter.mp (hd hi)
    have := (a.bound hb (a.neB h.1)).1
    have := a.ore _ _ e
    omega
  have h₁ := edges_lower ge
  have h₂ : 2*1*(E.card+1) ≤ ∑ x ∈ E, d G D x := by omega
  have h₃ := (surplus (by decide : 0 < 1) (d G D) h₂
    (fun i hx => (le_degree G D i).trans (hi i hx))).1
  refine ⟨D,E,hd,he,cl,lo,h₃.trans (Finset.card_le_card ?_)⟩
  intro i hi'
  obtain ⟨hi',ht⟩ := Finset.mem_filter.mp hi'
  have := hi i hi'
  have := le_degree G D i
  exact Finset.mem_filter.mpr ⟨hi',by omega,by omega⟩

lemma terminal_pair (a : One G s c S B) (hr : r = 3) (hX : X ∈ full S B) :
    IsTerminal G c S X := by
  obtain ⟨ne,hb⟩ := mem_full.mp hX
  refine ⟨a.acc _ hb,ne,fun i hi ni => ?_⟩
  have eq : i = S := by
    by_contra hn
    have := full_size a.near.1
    exact ni (Finset.card_le_one.mp (show (full S B).card ≤ 1 by omega)
      i (mem_full.mpr ⟨hn,a.neB hi⟩) X hX)
  subst i
  exact reachesIn_refl (Finset.mem_erase.mpr ⟨ni,hi⟩)

lemma three_exchange (a : One G s c S B) (hr : r = 3) (h : IsTerminal G c S X)
    (hd : D ⊆ heavy G c B X) (cl : ∀ i ∈ D, ∀ j ∈ C c X, G.Adj i j → j ∈ E)
    (lo : ∀ j ∈ E, 2 ≤ d G D j) (hx : x ∈ C c X) (dx : d G D x = 3)
    (gx : G.degree x = 3) (hw : w ∈ C c S) (dw : d G (C c B) w = 3)
    (gw : G.degree w = 3) : G.neighborFinset x = G.neighborFinset w := by
  have sub : D ⊆ C c B := @fun _ hi => (Finset.mem_filter.mp (hd hi)).1
  have px : Pure G c B x := pure_of_degree
    (by rw [gx, ← dx]; exact subdeg sub)
  obtain ⟨f,b,tr,eb,term⟩ := pure_swap a hx hw (a.neB h.1) a.near.1 h.2.1 px
    (pure_of_degree (by omega))
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    have eu := (G.mem_neighborFinset ..).mp hu
    have ud : u ∈ D := by
      have eq : G.neighborFinset x = N G D x :=
        tight (Finset.filter_subset _ _) (show G.degree x ≤ d G D x by omega)
      rw [eq] at hu; exact (memN.mp hu).2
    by_contra hn
    have nw := mt (G.mem_neighborFinset w u).mpr hn
    have two := (Finset.mem_filter.mp (hd ud)).2
    have deg : d G (C c X) u ≤ 2 := by
      have := a.ore _ _ eu
      have := (a.bound (sub ud) (a.neB h.1)).1
      omega
    obtain ⟨z,hz,ez,nz⟩ := next_neighbor two x
    have endu : d G (C f X) u = 1 := by
      have ub : u ∈ C f B := by rw [eb]; exact sub ud
      have hle : N G (C f X) u ⊆ {z} := by
        intro j hj
        obtain ⟨e,hj⟩ := memN.mp hj
        rw [tr.left] at hj
        rcases Finset.mem_union.mp hj with hj | hj
        · exact Finset.mem_singleton.mpr ((two_cover deg hx eu.symm hz ez nz.symm _
            (Finset.mem_sdiff.mp hj).1 e).resolve_left
              (fun he => (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr he)))
        rw [Finset.mem_singleton.mp hj] at e
        exact (nw e.symm).elim
      exact le_antisymm ((Finset.card_le_card hle).trans (by simp)) (b.contact ub (a.neB h.1))
    obtain ⟨z',U,W,p⟩ := path b (term X h) (show u ∈ C f B by rw [eb]; exact sub ud) endu
    have l := p.link (· ∈ D) (· ∈ E) ud
    have hz' : z' ∈ E := by
      refine (l ?_).2 _ p.finish
      intro i hi j hj e
      have ub : d G (C c B) j ≤ 2 := by
        rw [← eb]
        by_cases eq : j = z'
        · rw [eq,p.last]; omega
        rw [p.twice _ hj eq]
      constructor
      · intro id
        have fj := p.right hj
        rw [tr.left] at fj
        rcases Finset.mem_union.mp fj with fj | fj
        · exact cl i id j (Finset.mem_sdiff.mp fj).1 e
        rw [Finset.mem_singleton.mp fj, dw] at ub
        omega
      · intro je
        have eq : N G D j = N G (C c B) j := Finset.eq_of_subset_of_card_le
          (@fun _ hu' => memN.mpr ⟨(memN.mp hu').1, sub (memN.mp hu').2⟩)
          (ub.trans (lo j je))
        have ib := p.left hi
        rw [eb] at ib
        exact (memN.mp (show i ∈ N G D j by rw [eq]; exact memN.mpr ⟨e.symm,ib⟩)).2
    have le := (lo z' hz').trans (subdeg sub)
    rw [← eb, p.last] at le
    omega
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,gx,gw]

lemma three (a : One G s c S B) (hr : r = 3) : Biclique G r := by
  have hc := full_size a.near.1
  obtain ⟨X,hx⟩ := Finset.card_pos.mp (show 0 < (full S B).card by omega)
  have h := terminal_pair a hr hx
  have hb := a.neB h.1
  obtain ⟨D,E,hd,he,cl,lo,eq⟩ := triple_vertices a h hr
  obtain ⟨x,ex,y,ey,nxy⟩ := pair_of_card eq
  obtain ⟨ex,dx,gx⟩ := Finset.mem_filter.mp ex
  obtain ⟨ey,dy,gy⟩ := Finset.mem_filter.mp ey
  have sub : D ⊆ C c B := @fun _ hi => (Finset.mem_filter.mp (hd hi)).1
  have px : Pure G c B x := pure_of_degree (by rw [gx, ← dx]; exact subdeg sub)
  let f := shiftOne c S x
  have hn := slide a.near hb (he ex) (px.miss a.near.1)
  have fs : C f S = insert x (C c S) := shiftOne_colorClass_target _
  have fb : C f B = C c B := shiftOne_colorClass_other c (memC.mp (he ex)) hb.symm a.near.1.symm
  have fx : C f X = (C c X).erase x := shiftOne_colorClass_source c h.2.1
  have b : One G s f X B := by
    refine ⟨a.toObstruction,hn,fun i hi => (mem_accClasses_iff ..).mpr ?_⟩
    by_cases ei : i = X
    · subst i; exact reachesIn_refl (Finset.mem_univ _)
    have eqi : i = S := Finset.card_le_one.mp (show (full X B).card ≤ 1 by
      have := full_size hb; omega) i (mem_full.mpr ⟨ei,hi⟩) S (mem_full.mpr ⟨h.2.1.symm,a.near.1⟩)
    subst i
    refine reachesIn_step (Finset.mem_univ _) (Finset.mem_univ _)
      ⟨x,h.2.1.symm,memC.mp (by rw [fs]; simp),?_⟩
    rw [fx]
    exact fun _ hu => px.miss hb _ (Finset.mem_erase.mp hu).2
  obtain ⟨D',E',hd',he',-, -,n⟩ := triple_vertices b
    (terminal_pair b hr (mem_full.mpr ⟨h.2.1.symm,a.near.1⟩)) hr
  obtain ⟨w,hw,nw⟩ : ∃ w ∈ E'.filter (fun w => d G D' w = 3 ∧ G.degree w = 3), w ≠ x := by
    obtain ⟨i,hi,j,hj,ne⟩ := pair_of_card n
    by_cases ei : i = x
    · exact ⟨j,hj,fun ej => ne (ei.trans ej.symm)⟩
    exact ⟨i,hi,ei⟩
  obtain ⟨hw,dw,gw⟩ := Finset.mem_filter.mp hw
  have ws := he' hw
  rw [fs] at ws
  have ws' := (Finset.mem_insert.mp ws).resolve_left nw
  have wb : d G (C c B) w = 3 := by
    have sub' : D' ⊆ C f B := @fun _ hi => (Finset.mem_filter.mp (hd' hi)).1
    rw [fb] at sub'
    exact le_antisymm ((le_degree G _ w).trans gw.le) (dw.ge.trans (subdeg sub'))
  have eqx := three_exchange a hr h hd cl lo (he ex) dx gx ws' wb gw
  have eqy := three_exchange a hr h hd cl lo (he ey) dy gy ws' wb gw
  have nxw : x ≠ w := fun eq => Finset.disjoint_left.mp (disjC h.2.1) (he ex) (eq.symm ▸ ws')
  have nyw : y ≠ w := fun eq => Finset.disjoint_left.mp (disjC h.2.1) (he ey) (eq.symm ▸ ws')
  refine finish_biclique (I := {x,y,w}) (y := x) (by simp [nxy,nxw,nyw]) (by simp)
    (by omega) ?_
  intro z ez i hi
  have hz := (G.mem_neighborFinset ..).mpr ez
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact ez.symm
  · rw [eqx, ← eqy] at hz; exact ((G.mem_neighborFinset ..).mp hz).symm
  · rw [eqx] at hz; exact ((G.mem_neighborFinset ..).mp hz).symm

/-! ### Changing the target -/

structure Flat (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (c : V → Fin r) (S B : Fin r) : Prop extends IsSelected G s c S B where
  all : ∀ X ∈ full S B, IsTerminal G c S X

def Stable (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (S B : Fin r) : Prop :=
  ∀ {c f : V → Fin r} {X H v w A T}, Flat G s c S B → X ∈ full S B → H ∈ full S B →
    IsSelected G s f S B → Rotation G c f S B X H v w A T → Flat G s f S B

lemma Flat.thick (a : Flat G s c S B) (hv : v ∈ C c B) (hl : r < G.degree v)
    (e : G.Adj x v) (dx : G.degree x = 3) :
    G.degree v = 2*r-3 ∧ d G (C c S) v = 1 ∧
      ∀ H ∈ full S B, d G (C c H) v = 2 := by
  obtain ⟨ge,eq⟩ := rich a.toIsSelected a.all hv hl
  have := full_size a.near.1
  have := a.ore _ _ e
  have h := eq (by omega)
  exact ⟨by omega, by rw [h S a.near.1]; simp only [show S ∉ full S B by simp, ↓reduceIte],
    fun i hi => by rw [h _ (mem_full.mp hi).2]; simp only [hi, ↓reduceIte]⟩

lemma Flat.exchange (a : Flat G s c S B) (hx : X ∈ full S B) (hh : H ∈ full S B)
    (ne : X ≠ H) (px : Pure G c B x) (pw : Pure G c B w)
    (xx : x ∈ C c X) (wh : w ∈ C c H) (dx : G.degree x = 3)
    (hv : v ∈ C c B) (hl : r < G.degree v) (e : G.Adj x v) : G.Adj w v := by
  by_contra hn
  obtain ⟨f,b,tr,eb,ht⟩ := pure_swap a.toOne xx wh (mem_full.mp hx).2 (mem_full.mp hh).2 ne px pw
  have sel := a.same_surplus b eb
  have le := sel.double (ht X (a.all X hx)) (show v ∈ C f B by rwa [eb]) hl
  have two := (a.thick hv hl e dx).2.2 X hx
  have sub : N G (C f X) v ⊆ (N G (C c X) v).erase x := by
    intro i hi
    obtain ⟨ei,hi⟩ := memN.mp hi
    rw [tr.left] at hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨hi,ni⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_erase.mpr ⟨by simpa using ni, memN.mpr ⟨ei,hi⟩⟩
    rw [Finset.mem_singleton.mp hi] at ei; exact (hn ei.symm).elim
  have := Finset.card_le_card sub
  have := Finset.card_erase_add_one (memN.mpr ⟨e.symm,xx⟩)
  unfold degIn at le two
  omega

structure Anchor (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (B X : Fin r) (x : V) : Prop where
  center : Center G c B X x
  deg : G.degree x = 3
  big : ∃ y ∈ C c B, G.Adj x y ∧ r < G.degree y

lemma Anchor.pure (z : Anchor G c B X x) : Pure G c B x :=
  pure_of_degree (z.deg.le.trans z.center.2.1.ge)

lemma Rotation.pins (a : One G s c S B)
    (q : Rotation G c c' S B X H v w A T)
    (hy : y ∈ C c B) (hl : r < G.degree y) (e : G.Adj y x) : c' x = c x := by
  have ne := (memC.mp hy).symm
  have nx : c x ≠ B := fun he => a.near.2.1 _ _ e (ne.symm.trans he.symm)
  apply memC.mp
  by_cases he : c x = H
  · rw [he,q.trade.right]
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨memC.mpr he,fun xt => ?_⟩)
    have ya := q.path.back x xt y hy e.symm
    by_cases yv : y = v
    · rw [yv,q.reg] at hl; omega
    exact (ne_of_gt hl) (q.path.inner _ ya yv).2
  rw [q.trade.other _ nx he]; simp

lemma anchor_stays {K : Fin r} (a : Flat G s c S B) (b : Flat G s c' S B)
    (hk : K ∈ full S B) (hh : H ∈ full S B) (hx : X ∈ full S B)
    (ne : X ≠ K) (z : Anchor G c B K x)
    (q : Rotation G c c' S B X H v w A T) : Anchor G c' B K x := by
  have xk := z.center.1
  have kb := (mem_full.mp hk).2
  have hb := (mem_full.mp hh).2
  have xb := (mem_full.mp hx).2
  have mov : IsMovable G c S x := by
    rw [IsMovable,memC.mp xk]
    exact ⟨a.acc K kb,S,mem_accClasses_self ..,(mem_full.mp hk).1.symm,z.pure.miss a.near.1⟩
  have fixed : ∀ u ∈ C c K, u ∉ T → u ∈ C c' K := by
    intro u hu nu
    by_cases he : K = H
    · subst K; rw [q.trade.right]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,nu⟩)
    rw [q.trade.other K kb he]; exact hu
  have keep : ∀ u, G.Adj x u → u ∈ C c' B ∧ 2 ≤ d G (C c' K) u := by
    intro u eu
    have hu := z.pure ((G.mem_neighborFinset ..).mpr eu)
    have yi := z.center.2.2 _ hu eu
    by_cases hl : r < G.degree u
    · have ub := q.keepLarge hu hl
      exact ⟨ub,b.double (b.all _ hk) ub hl⟩
    have reg := reg_contact a.toOne kb yi (not_lt.mp hl)
    have nu : u ∉ A := by
      intro ua
      by_cases uv : u = v
      · subst u
        have := (reg_contact a.toOne xb q.heavyStart q.reg.le).2.2 K kb ne.symm
        have := reg.2.1
        omega
      have eK : K = H := by
        by_contra hn
        have := reg.2.2 H hb (Ne.symm hn)
        have := (q.path.inner _ ua uv).1
        omega
      subst K
      exact q.path.fixed x (q.path.out u ua x xk eu.symm) mov
    have ub : u ∈ C c' B := by
      rw [q.trade.left]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,nu⟩)
    refine ⟨ub,reg.2.1.ge.trans (Finset.card_le_card ?_)⟩
    intro i hi
    obtain ⟨ei,hi⟩ := memN.mp hi
    exact memN.mpr ⟨ei,fixed i hi (fun h' => nu (q.path.back i h' u hu ei.symm))⟩
  obtain ⟨y,_,ey,ly⟩ := z.big
  have eq : N G (C c' B) x = G.neighborFinset x := by
    ext i
    rw [memN,mem_neighborFinset]
    exact ⟨And.left, fun e => ⟨e,(keep i e).1⟩⟩
  refine ⟨⟨fixed _ xk (fun h => q.path.fixed _ h mov), ?_,
    fun u hu e => Finset.mem_filter.mpr ⟨hu,(keep u e).2⟩⟩, z.deg,y,(keep y ey).1,ey,ly⟩
  rw [degIn,eq,card_neighborFinset_eq_degree,z.deg]

lemma flat_family {L : (V → Fin r) → Prop} (hs : Stable G s S B)
    (hr : 4 ≤ r) (hx : X ∈ full S B) (hc : L c) (sel : ∀ {c}, L c → Flat G s c S B)
    (close : ∀ {c f H v w A T}, L c → H ∈ full S B → Flat G s f S B →
      Rotation G c f S B X H v w A T → L f) :
    External G s S B X (full S B) L Finset.univ := by
  have he := full_size (sel hc).near.1
  exact ⟨⟨⟨c,hc⟩,hx,fun h => (sel h).toIsSelected,fun h => (sel h).all,
    fun h hh af q => close h hh (hs (sel h) hx hh af q) q⟩, by omega,
    fun _ => Finset.subset_univ _, fun _ i _ => by have := le_degree G Finset.univ i; omega⟩

lemma first_anchor (hs : Stable G s S B) (hr : 4 ≤ r) (a : Flat G s c S B)
    (hx : X ∈ full S B) : ∃ f x, Flat G s f S B ∧ Anchor G f B X x := by
  have b := flat_family (L := fun f => Flat G s f S B) hs hr hx a (fun h => h)
    (fun _ _ h _ => h)
  obtain ⟨f,x,y,hf,h,dx,hy,e,hl,-⟩ := positive b
  have := full_size a.near.1
  exact ⟨f,x,hf,h,by omega,y,hy,e,hl⟩

/-- Reapply the count with the first centre fixed. Swapping two pure
centres forces each large neighbour of either one to see the other. -/
lemma force_pair (hs : Stable G s S B) (hr : 4 ≤ r) (a : Flat G s c S B)
    (hx : X ∈ full S B) (hh : H ∈ full S B) (ne : H ≠ X) (z : Anchor G c B X x) :
    ∃ u, Anchor G c B H u ∧ G.neighborFinset u = G.neighborFinset x ∧
      (∀ y, G.Adj x y → r < G.degree y) ∧
      ∀ i ∈ C c H, ∀ y, G.Adj x y → G.Adj y i → G.neighborFinset i = G.neighborFinset x := by
  obtain ⟨y,yb,ey,ly⟩ := z.big
  let L : (V → Fin r) → Prop := fun f =>
    Flat G s f S B ∧ Anchor G f B X x ∧ y ∈ C f B ∧ ∀ i, G.Adj y i → f i = c i
  have start : L c := ⟨a,z,yb,fun _ _ => rfl⟩
  have b : External G s S B H (full S B) L Finset.univ := by
    refine flat_family hs hr hh start (fun h => h.1) ?_
    intro f k K v w A T h hk ak q
    exact ⟨ak,anchor_stays h.1 ak hx hk hh ne h.2.1 q,q.keepLarge h.2.2.1 ly,
      fun _ e => (q.pins h.1.toOne h.2.2.1 ly e).trans (h.2.2.2 _ e)⟩
  obtain ⟨f,A,T,E,hf,p⟩ := budget b.toFamily
  let W := load G A T (full S B).card
  let R := E.filter (fun i => 2 * (full S B).card < W i)
  have card := full_size a.near.1
  have hl := surplus (show 0 < (full S B).card by omega) W (p.total_load b hf) (fun _ h => (p.point b hf h).1)
  have mem : ∀ i ∈ R, i ∈ C c H ∧ G.Adj y i := by
    intro i hi
    obtain ⟨hi,hpos⟩ := Finset.mem_filter.mp hi
    obtain ⟨g,_,hg,cg,di,-⟩ := prepare b hf p hi hpos
    have pg : Pure G g B i := pure_of_degree (by rw [cg.2.1]; omega)
    have e := hg.1.exchange hx hh ne.symm hg.2.1.pure pg hg.2.1.center.1 cg.1 z.deg hg.2.2.1 ly ey
    exact ⟨memC.mpr ((hg.2.2.2 _ e.symm).symm.trans (memC.mp cg.1)), e.symm⟩
  have two := (a.thick yb ly ey z.deg).2.2 H hh
  have eq : R = N G (C c H) y := Finset.eq_of_subset_of_card_le
    (@fun _ hi => memN.mpr ⟨(mem _ hi).2,(mem _ hi).1⟩) (two.le.trans hl.1)
  have same : ∀ i ∈ R, G.neighborFinset i = G.neighborFinset x ∧
      ∀ j, G.Adj x j → r < G.degree j := by
    intro i hi
    have high := hl.2 (show R.card ≤ 2 by rw [eq]; exact two.le) i hi
    obtain ⟨hi,hpos⟩ := Finset.mem_filter.mp hi
    obtain ⟨g,_,hg,cg,di,_,_,_,_,allBig⟩ := prepare b hf p hi hpos
    have pg : Pure G g B i := pure_of_degree (by rw [cg.2.1]; omega)
    have hi3 : G.degree i = 3 := by omega
    have same' : G.neighborFinset i = G.neighborFinset x := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        have e := (G.mem_neighborFinset ..).mp hj
        exact (G.mem_neighborFinset ..).mpr (hg.1.exchange hh hx ne pg hg.2.1.pure
          cg.1 hg.2.1.center.1 hi3 (pg hj) (allBig high j e (Finset.mem_univ _)) e)
      rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,z.deg,hi3]
    refine ⟨same',fun j e => allBig high j ?_ (Finset.mem_univ _)⟩
    rw [← mem_neighborFinset, same', mem_neighborFinset]; exact e
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < R.card from lt_of_lt_of_le (by decide : 0 < 2) hl.1)
  have allBig := (same u hu).2
  have pin : ∀ i ∈ C c H, ∀ j, G.Adj x j → G.Adj j i → G.neighborFinset i = G.neighborFinset x := by
    intro i hi j ej e
    have jb := z.pure ((G.mem_neighborFinset ..).mpr ej)
    have he : R = N G (C c H) j := by
      refine Finset.eq_of_subset_of_card_le (@fun k hk => memN.mpr ⟨?_,(mem _ hk).1⟩)
        (((a.thick jb (allBig j ej) ej z.deg).2.2 H hh).le.trans hl.1)
      exact ((G.mem_neighborFinset ..).mp (by rw [(same k hk).1,mem_neighborFinset]; exact ej)).symm
    exact (same i (by rw [he]; exact memN.mpr ⟨e,hi⟩)).1
  have eu := (same u hu).1
  have adj : ∀ j, G.Adj u j ↔ G.Adj x j := fun j => by
    rw [← mem_neighborFinset, eu,mem_neighborFinset]
  have du : G.degree u = 3 := by
    rw [← card_neighborFinset_eq_degree,eu,card_neighborFinset_eq_degree,z.deg]
  have count : d G (C c B) u = 3 := by rw [degIn,N_in,eu]; exact z.center.2.1
  refine ⟨u,⟨⟨(mem u hu).1,count,fun j jb e => Finset.mem_filter.mpr
    ⟨jb,a.double (a.all H hh) jb (allBig j ((adj j).mp e))⟩⟩,du,y,yb,(adj y).mpr ey,ly⟩,
    eu,allBig,pin⟩

lemma pair_fill (g : Obstruction G r) (hn : IsNearColoring G r s c S B)
    (hx : X ∈ full S B) (hw : w ∈ C c S) (hu : v ∈ C c B) (nh : ¬ G.Adj v w)
    (ht : T ⊆ C c X) (nt : T.card = 2)
    (ew : ∀ i ∈ C c X, G.Adj w i → i ∈ T)
    (et : ∀ i ∈ T, ∀ j ∈ C c S, G.Adj i j → j = w)
    (eu : ∀ i ∈ C c X, G.Adj v i → i ∈ T) : False := by
  obtain ⟨xs,xb⟩ := mem_full.mp hx
  have ha := Finset.singleton_subset_iff.mpr hw
  obtain ⟨f,hf,tr⟩ := trade hn.2.1 xs.symm ha ht
    (by simpa using ew) (by simpa using et)
  have lf : IsNearColoring G r s f X B := by
    have sc := trade_size tr.left xs.symm ha ht
    have xc := trade_size tr.right xs ht ha
    rw [Finset.card_singleton, nt] at sc xc
    have := hn.2.2.1
    have := hn.2.2.2.2 X xs xb
    refine ⟨xb,hf,by omega,by rw [tr.other _ hn.1.symm xb.symm]; exact hn.2.2.2.1,?_⟩
    intro i hi hb
    by_cases eq : i = S
    · subst i; omega
    rw [tr.other _ eq hi]
    exact hn.2.2.2.2 i eq hb
  refine no_fill g lf (v := v) (by rw [tr.other _ hn.1.symm xb.symm]; exact hu) ?_
  rw [tr.right]
  intro i hi ei
  rcases Finset.mem_union.mp hi with hi | hi
  · exact (Finset.mem_sdiff.mp hi).2 (eu _ (Finset.mem_sdiff.mp hi).1 ei)
  rw [Finset.mem_singleton.mp hi] at ei; exact nh ei

lemma last_neighbor (hr : 4 ≤ r) (a : Flat G s c S B)
    (hy : y ∈ C c B) (dy : G.degree y = 2*r-3) (sy : d G (C c S) y = 1)
    (hv : v ∈ C c B) (hw : w ∈ C c S) (ey : G.Adj y w)
    (pairs : ∀ X ∈ full S B, d G (C c X) y = 2 ∧
      N G (C c X) v = N G (C c X) y ∧
      ∀ i ∈ N G (C c X) y, Pure G c B i) : G.Adj w v := by
  by_contra hn
  have low : G.degree w ≤ 3 := by have := a.ore _ _ ey; omega
  have size := full_size a.near.1
  by_cases ex : ∃ X ∈ full S B, Misses G (C c X) w
  · obtain ⟨X,hx,miss⟩ := ex
    obtain ⟨n,eq,pu⟩ := pairs _ hx
    refine pair_fill a.toObstruction a.near hx hw hv (fun e => hn e.symm)
      (T := N G (C c X) y) (@fun _ h => (memN.mp h).2) n
      (fun _ hi e => (miss _ hi e).elim) (fun i hi j hj e =>
        ((pu i hi).miss a.near.1 j hj e).elim) ?_
    rw [← eq]; exact fun _ hi e => memN.mpr ⟨e,hi⟩
  have one : d G (C c B) w ≤ 1 := by
    have h := contacts (G := G) (v := w) c a.near.1 (by
      intro i hi hj
      by_contra hz
      exact ex ⟨i,mem_full.mpr ⟨hi,hj⟩,(misses_iff_degIn_zero ..).mpr (by omega)⟩)
    have := h.1
    omega
  obtain ⟨f,hf,tr⟩ := swap a.near a.near.1 hw hy
    (fun _ hi e => unique one hi e hy ey.symm) (fun _ hi e => unique sy.le hi e hw ey)
  obtain ⟨X,hx⟩ := Finset.card_pos.mp (show 0 < (full S B).card by omega)
  have tx := tr.other _ (mem_full.mp hx).1 (mem_full.mp hx).2
  obtain ⟨n,eq,pu⟩ := pairs _ hx
  have yS : y ∈ C f S := by rw [tr.left]; simp
  have vb : v ∈ C f B := by
    rw [tr.right]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,
      fun he => hn ((Finset.mem_singleton.mp he).symm ▸ ey.symm)⟩)
  refine pair_fill a.toObstruction hf hx yS vb
    (fun e => a.near.2.1 v y e ((memC.mp hv).trans (memC.mp hy).symm))
    (T := N G (C c X) y) (by rw [tx]; exact @fun _ h => (memN.mp h).2) n
    (by rw [tx]; exact fun _ hi e => memN.mpr ⟨e,hi⟩) ?_ ?_
  · rw [tr.left]
    intro i hi j hj e
    rcases Finset.mem_union.mp hj with hj | hj
    · exact ((pu i hi).miss a.near.1 j (Finset.mem_sdiff.mp hj).1 e).elim
    exact Finset.mem_singleton.mp hj
  rw [tx,← eq]; exact fun _ hi e => memN.mpr ⟨e,hi⟩

/-- The outside-name case is ruled out before constructing the triple.
Here the parent is the vacancy. The target and helper may exchange their
pure centres, which gives the two assignments in either direction. -/
structure Triple (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (S B : Fin r) (I : Finset V) : Prop where
  size : I.card = 3
  big : ∀ u ∈ I, u ∈ C c B ∧ r < G.degree u ∧ G.degree u = 2*r-3
  single : ∀ u ∈ I, d G (C c S) u = 1
  pairs : ∀ K ∈ full S B, ∀ u ∈ I, d G (C c K) u = 2 ∧
    ∀ i ∈ N G (C c K) u, G.neighborFinset i = I

/-- Common triple, obtained by fixing the first centre, changing the
target and then reversing the roles of the two classes. -/
lemma triple (hs : Stable G s S B) (hr : 4 ≤ r) (a : Flat G s c S B) :
    ∃ f I, Flat G s f S B ∧ Triple G f S B I := by
  have := full_size a.near.1
  obtain ⟨X,hx,H,hh,ne⟩ := pair_of_card (show 2 ≤ (full S B).card by omega)
  obtain ⟨f,x,b,z⟩ := first_anchor hs hr a hx
  obtain ⟨u,zu,eu,allBig,-⟩ := force_pair hs hr b hx hh ne.symm z
  have same : ∀ K ∈ full S B, ∀ i ∈ C f K, ∀ y, G.Adj x y → G.Adj y i →
      G.neighborFinset i = G.neighborFinset x := by
    intro K hk i hi y e ei
    by_cases he : K = X
    · subst K
      have e' : G.Adj u y := by rw [← mem_neighborFinset, eu,mem_neighborFinset]; exact e
      obtain ⟨_,_,_,_,p⟩ := force_pair hs hr b hh hx ne zu
      exact (p i hi y e' ei).trans eu
    obtain ⟨_,_,_,_,p⟩ := force_pair hs hr b hx hk he z
    exact p i hi y e ei
  have thick : ∀ y ∈ G.neighborFinset x, G.degree y = 2*r-3 ∧
      d G (C f S) y = 1 ∧ ∀ K ∈ full S B, d G (C f K) y = 2 := by
    intro y hy
    have e := (G.mem_neighborFinset ..).mp hy
    exact b.thick (z.pure hy) (allBig y e) e z.deg
  refine ⟨f,G.neighborFinset x,b,by rw [card_neighborFinset_eq_degree,z.deg],
    fun y hy => ⟨z.pure hy,allBig y ((G.mem_neighborFinset ..).mp hy),(thick y hy).1⟩,
    fun y hy => (thick y hy).2.1,fun K hk y hy => ⟨(thick y hy).2.2 K hk,?_⟩⟩
  intro i hi
  exact same K hk i (memN.mp hi).2 y ((G.mem_neighborFinset ..).mp hy) (memN.mp hi).1

variable {I : Finset V}

lemma Triple.pure (t : Triple G c S B I) (hx : X ∈ full S B) (hy : y ∈ I)
    (hi : x ∈ N G (C c X) y) : Pure G c B x := by
  unfold Pure
  rw [(t.pairs X hx y hy).2 _ hi]
  exact @fun _ hu => (t.big _ hu).1

/-- The same pair works for each vertex of the triple. -/
lemma Triple.common (t : Triple G c S B I) (hx : X ∈ full S B) (hy : y ∈ I)
    (hv : v ∈ I) : N G (C c X) v = N G (C c X) y := by
  refine Finset.eq_of_subset_of_card_le ?_
    ((t.pairs X hx y hy).1.le.trans (t.pairs X hx v hv).1.ge)
  intro i hi
  have e : y ∈ G.neighborFinset i := by rw [(t.pairs X hx v hv).2 i hi]; exact hy
  exact memN.mpr ⟨((G.mem_neighborFinset ..).mp e).symm,(memN.mp hi).2⟩

/-- Assignment to a helper and the parent. Interchanging the arguments
X and H gives the reverse assignment in the very same coloring. -/
lemma Triple.assign (t : Triple G c S B I) (hx : X ∈ full S B) (hh : H ∈ full S B)
    (hs : S ≠ B) (hy : y ∈ I) :
    ∃ i ∈ N G (C c X) y, ∃ j ∈ N G (C c X) y, i ≠ j ∧
      Misses G (C c H) i ∧ Misses G (C c S) j := by
  obtain ⟨i,hi,j,hj,ne⟩ := pair_of_card (U := N G (C c X) y) (t.pairs X hx y hy).1.ge
  exact ⟨i,hi,j,hj,ne,(t.pure hx hy hi).miss (mem_full.mp hh).2,(t.pure hx hy hj).miss hs⟩

lemma Triple.last (t : Triple G c S B I) (hr : 4 ≤ r) (a : Flat G s c S B)
    (hy : y ∈ I) : ∃ w ∈ C c S, (∀ v ∈ I, G.Adj w v) ∧
      ∀ u ∈ C c S, G.Adj y u → u = w := by
  have sy := t.single y hy
  obtain ⟨w,hw,e⟩ := (meets_iff_degIn_pos ..).mpr (show 0 < d G (C c S) y by omega)
  refine ⟨w,hw,fun v hv => ?_,fun _ hu eu => unique sy.le hu eu hw e⟩
  exact last_neighbor hr a (t.big y hy).1 (t.big y hy).2.2 sy (t.big v hv).1 hw e
    (fun K hk => ⟨(t.pairs K hk y hy).1,t.common hk hy hv,fun _ hi => t.pure hk hy hi⟩)

lemma flat_case (hs : Stable G s S B) (hr : 4 ≤ r) (a : Flat G s c S B) :
    Biclique G r := by
  obtain ⟨f,I,b,t⟩ := triple hs hr a
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < I.card by rw [t.size]; decide)
  obtain ⟨w,-,last,only⟩ := t.last hr b hy
  refine finish_biclique t.size hy (t.big y hy).2.2 ?_
  intro u e v hv
  have nb : f u ≠ B := fun he =>
    b.near.2.1 y u e ((memC.mp (t.big y hy).1).trans he.symm)
  by_cases eq : f u = S
  · rw [only u (memC.mpr eq) e]
    exact last v hv
  have m : u ∈ N G (C f (f u)) y := memN.mpr ⟨e,memC.mpr rfl⟩
  rw [← mem_neighborFinset,(t.pairs _ (mem_full.mpr ⟨eq,nb⟩) _ hy).2 u m]
  exact hv

/-! ### A minimum bottom group -/

def Floor (G : SimpleGraph V) [DecidableRel G.Adj] (r s k : ℕ) :=
  ∀ {c : V → Fin r} {S B P}, IsSelected G s c S B → IsBottomParent G c S P →
    k ≤ (domChildren G c S P).card

lemma minimum_parent (a : IsSelected G s c S B) :
    ∃ (f : V → Fin r) (i j P : Fin r), IsSelected G s f i j ∧ IsBottomParent G f i P ∧
      Floor G r s (domChildren G f i P).card := by
  have := full_size a.near.1
  have := a.hr
  obtain ⟨X,hx⟩ := Finset.card_pos.mp (show 0 < (full S B).card by omega)
  have ax := a.acc X (mem_full.mp hx).2
  have hX : X ∈ domDescendants G c S S :=
    Finset.mem_filter.mpr ⟨ax,strictlyDominates_root ax (mem_full.mp hx).1⟩
  obtain ⟨P,-,h,-⟩ := exists_bottomParent_in_subtree (mem_accClasses_self G c S) ⟨X,hX⟩
  let ok : ℕ → Prop := fun k => ∃ (f : V → Fin r) (i j p : Fin r), IsSelected G s f i j ∧
    IsBottomParent G f i p ∧ (domChildren G f i p).card = k
  have ex : ∃ k, ok k := ⟨_,c,S,B,P,a,h,rfl⟩
  obtain ⟨f,i,j,p,hf,hp,he⟩ := Nat.find_spec ex
  exact ⟨f,i,j,p,hf,hp,fun {g x y z} hg hz => he.le.trans (Nat.find_min' ex ⟨g,x,y,z,hg,hz,rfl⟩)⟩

lemma floor_term (a : IsSelected G s c S B) (low : Floor G r s F.card)
    (sub : F ⊆ full S B)
    (out : ∀ i ∈ accClasses G c S \ F, ReachesIn G c (accClasses G c S \ F) i S) :
    ∀ i ∈ F, IsTerminal G c S i := by
  intro i hi
  obtain ⟨is',ib⟩ := mem_full.mp (sub hi)
  have ai := a.acc i ib
  rw [isTerminal_iff_domDescendants_empty ai is']
  by_contra hn
  obtain ⟨P,-,hp,hp'⟩ := exists_bottomParent_in_subtree ai (Finset.nonempty_iff_ne_empty.mpr hn)
  have hsub : domChildren G c S P ⊆ F.erase i := by
    intro j hj
    have h := (Finset.mem_filter.mp (hp' hj)).2
    refine Finset.mem_erase.mpr ⟨h.2.2.1.symm,?_⟩
    by_contra he
    have su : accClasses G c S \ F ⊆ (accClasses G c S).erase i := by
      intro k hk
      obtain ⟨hk, nk⟩ := Finset.mem_sdiff.mp hk
      exact Finset.mem_erase.mpr ⟨fun eq => nk (eq.symm ▸ hi),hk⟩
    exact h.2.2.2 (reachesIn_mono su (out j (Finset.mem_sdiff.mpr ⟨h.2.1,he⟩)))
  have := low a hp
  have := Finset.card_le_card hsub
  have := Finset.card_erase_add_one hi
  omega

lemma first_step (h : ReachesIn G c F X S) (ne : X ≠ S) :
    ∃ i ∈ F, i ≠ X ∧ MoveArc G c X i := by
  obtain ⟨p,-,mem,head,last,chain⟩ := exists_simple_path_of_reachesIn h
  cases p with
  | nil => simp at head
  | cons i t =>
    have ei : i = X := Option.some.inj head
    subst i
    cases t with
    | nil => exact (ne (Option.some.inj last)).elim
    | cons j rest =>
      obtain ⟨v,n,hv⟩ := (List.isChain_cons_cons.mp chain).1
      exact ⟨j,mem j (by simp),n.symm,v,n,hv⟩

lemma floor_flat (a : IsSelected G s c S B) (low : Floor G r s (full S B).card) :
    Flat G s c S B := by
  refine ⟨a,floor_term a low (Finset.Subset.refl _) ?_⟩
  intro i hi
  have eq : i = S := by
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hi
    exact byContradiction fun h => hn (mem_full.mpr ⟨h,a.neB ha⟩)
  subst i
  exact reachesIn_refl hi

lemma direct_flat (a : IsSelected G s c S B)
    (go : ∀ i ∈ full S B, MoveArc G c i S) : Flat G s c S B := by
  refine ⟨a,fun i hi => ⟨a.acc i (mem_full.mp hi).2,(mem_full.mp hi).1,?_⟩⟩
  intro j hj ne
  have mj := Finset.mem_erase.mpr ⟨ne,hj⟩
  by_cases js : j = S
  · subst j; exact reachesIn_refl mj
  exact reachesIn_step mj (Finset.mem_erase.mpr ⟨(mem_full.mp hi).1.symm,
    mem_accClasses_self ..⟩) (go j (mem_full.mpr ⟨js,a.neB hj⟩))

lemma stable_four (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (hr : r = 4) (S B : Fin r) : Stable G s S B := by
  intro c f X H v w A T a hx hh b q
  have card : (full S B).card = 2 := by have := full_size a.near.1; omega
  have direct : ∀ i ∈ full S B, MoveArc G c i S := by
    intro i hi
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < ((full S B).erase i).card by
      have := Finset.card_erase_add_one hi; omega)
    obtain ⟨ne,jf⟩ := Finset.mem_erase.mp hj
    obtain ⟨k,hk,ki,arc⟩ := first_step ((a.all _ jf).2.2 i
      (a.acc _ (mem_full.mp hi).2) ne.symm) (mem_full.mp hi).1
    have ks : k = S := by
      by_contra hn
      have he := Finset.card_erase_add_one hi
      have kf := mem_full.mpr ⟨hn,a.neB (Finset.mem_erase.mp hk).2⟩
      exact (Finset.mem_erase.mp hk).1 (Finset.card_le_one.mp
        (show ((full S B).erase i).card ≤ 1 by omega)
        k (Finset.mem_erase.mpr ⟨ki,kf⟩) j hj)
    rwa [ks] at arc
  apply direct_flat b
  intro i hi
  obtain ⟨z,ns,hz,mz⟩ := direct i hi
  have se := q.trade.other S a.near.1 (mem_full.mp hh).1.symm
  refine ⟨z,ns,memC.mp ?_,by rwa [se]⟩
  by_cases ih : i = H
  · rw [ih, q.trade.right]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨memC.mpr (hz.trans ih), fun h =>
      q.path.fixed z h ⟨by rw [hz, ih]; exact (a.all H hh).1, S, mem_accClasses_self ..,
        by rw [hz]; exact ns.symm, mz⟩⟩)
  rw [q.trade.other i (mem_full.mp hi).2 ih]; exact memC.mpr hz

/-- The outside names other than the parent still reach the vacancy after
deleting the parent and all its children. -/
structure Outside (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin r)
    (S B P : Fin r) (F O : Finset (Fin r)) : Prop where
  sub : F ⊆ full S B
  pb : P ≠ B
  ps : P ≠ S
  np : P ∉ F
  names : ∀ i, i ∈ O ↔ i ≠ B ∧ i ∉ F ∧ i ≠ P
  root : S ∈ O
  routes : ∀ i ∈ O, ReachesIn G c O i S
  exitP : ∃ i ∈ O, MoveArc G c P i
  confined : ∀ i ∈ F, ∀ j, j ≠ B → MoveArc G c i j → j ∈ F ∨ j = P

lemma outside (a : One G s c S B) (h : IsBottomParent G c S P) (ne : P ≠ S) :
    ∃ O, Outside G c S B P (domChildren G c S P) O := by
  let F := domChildren G c S P
  let R := (accClasses G c S).erase P
  let O := R \ F
  have sub : F ⊆ full S B := @fun i hi => mem_full.mpr
    ⟨(h.2.2 i hi).2.1,a.neB (h.2.2 i hi).1⟩
  have par : ∀ i ∈ F, StrictlyDominates G c S P i := by
    intro i hi
    rw [← (Finset.mem_filter.mp hi).2]
    exact (domParent_spec (h.2.2 i hi).1 (h.2.2 i hi).2.1).1
  have np : P ∉ F := fun he => strictlyDominates_irrefl (par _ he)
  have names : ∀ i, i ∈ O ↔ i ≠ B ∧ i ∉ F ∧ i ≠ P := by
    intro i
    constructor
    · intro hi
      obtain ⟨h',nf⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨np',ai⟩ := Finset.mem_erase.mp h'
      exact ⟨a.neB ai,nf,np'⟩
    rintro ⟨ib,nf,ip⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ip,a.acc i ib⟩,nf⟩
  have routes : ∀ i ∈ O, ReachesIn G c O i S := by
    intro i hi
    obtain ⟨ha,hf⟩ := Finset.mem_sdiff.mp hi
    have ai := (Finset.mem_erase.mp ha).2
    have hr : ReachesIn G c R i S := by
      by_contra hn
      obtain ⟨j,hj,hij⟩ := exists_domChild_of_strictlyDominates (show StrictlyDominates G c S P i from
        ⟨h.1,ai,(Finset.mem_erase.mp ha).1.symm,hn⟩)
      rcases hij with he | hd
      · exact hf (he ▸ hj)
      exact hd.2.2.2 ((h.2.2 j hj).2.2 _ ai hd.2.2.1.symm)
    obtain ⟨p,-,mem,head,last,chain⟩ := exists_simple_path_of_reachesIn hr
    refine reachesIn_of_chain ?_ head last chain
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨mem j hj,fun jf => ?_⟩
    obtain ⟨l,k,eq⟩ := List.append_of_mem hj
    rw [eq, List.isChain_append] at chain
    rw [eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at last
    exact (par j jf).2.2.2 (reachesIn_of_chain
      (fun u hu => mem u (by rw [eq]; exact List.mem_append_right _ hu)) rfl last chain.2.1)
  have pr := bottomParent_outside_reaches h (Finset.mem_sdiff.mpr ⟨h.1,np⟩)
  obtain ⟨i,hi,ni,arc⟩ := first_step pr ne
  refine ⟨O,sub,a.neB h.1,ne,np,names,(names S).mpr
    ⟨a.near.1,fun hs => (mem_full.mp (sub hs)).1 rfl,ne.symm⟩,routes,
    ⟨i,(names i).mpr ⟨a.neB (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2,ni⟩,arc⟩,
    fun _ hi _ hj => bottomParent_child_arc_mem h hi (a.acc _ hj)⟩

lemma Outside.size (o : Outside G c S B P F O) :
    O.card + F.card + 2 = r := by
  have sub : F ⊆ (Finset.univ : Finset (Fin r)).erase B :=
    @fun _ hi => Finset.mem_erase.mpr ⟨(mem_full.mp (o.sub hi)).2,Finset.mem_univ _⟩
  have hp : P ∈ Finset.univ.erase B \ F :=
    Finset.mem_sdiff.mpr ⟨by simp [o.pb],o.np⟩
  have eq : O = (Finset.univ.erase B \ F).erase P := by
    ext i
    rw [o.names,Finset.mem_erase,Finset.mem_sdiff,Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.2,⟨h.1,Finset.mem_univ _⟩,h.2.1⟩,
      fun h => ⟨h.2.1.1,h.2.2,h.1⟩⟩
  have := Finset.card_erase_add_one hp
  have := Finset.card_sdiff_add_card_eq_card sub
  have h := Finset.card_erase_add_one (Finset.mem_univ B)
  rw [Finset.card_univ,Fintype.card_fin] at h
  rw [eq]; omega

lemma Outside.oneArc (o : Outside G c S B P {X} O) (a : One G s c S B) :
    MoveArc G c X P := by
  obtain ⟨xs,xb⟩ := mem_full.mp (o.sub (Finset.mem_singleton_self X))
  obtain ⟨i,hi,ne,arc⟩ := first_step
    (reaches_iff_reachesIn_accClasses.mp ((mem_accClasses_iff ..).mp (a.acc X xb))) xs
  have eq := (o.confined X (Finset.mem_singleton_self _) i (a.neB hi) arc).resolve_left
    (fun h => ne (Finset.mem_singleton.mp h))
  rwa [eq] at arc

/-- Either a second leaf is available, or all outer routes can end with
the same arc. In the latter case we move that witness to the vacancy. -/
lemma outer_split (o : Outside G c S B P F O) (h : 2 ≤ O.card) :
    (∃ J ∈ O, J ≠ S ∧ (∀ i ∈ O.erase J, ReachesIn G c (O.erase J) i S) ∧
      ∃ i ∈ O.erase J, MoveArc G c P i) ∨
    (∃ Q ∈ O.erase S, MoveArc G c Q S ∧
      (∀ i ∈ O.erase S, ReachesIn G c (O.erase S) i Q) ∧
      ∃ i ∈ O.erase S, MoveArc G c P i) := by
  obtain ⟨j,hj,arc⟩ := o.exitP
  obtain ⟨p,l,hl,hp⟩ := exists_inTree o.root o.routes
  have cut : ∀ J ∈ O, J ≠ S → J ≠ j → (∀ i ∈ O, i ≠ S → p i ≠ J) →
      ∃ J ∈ O, J ≠ S ∧ (∀ i ∈ O.erase J, ReachesIn G c (O.erase J) i S) ∧
      ∃ i ∈ O.erase J, MoveArc G c P i := by
    intro J hJ ns nj leaf'
    exact ⟨J,hJ,ns,fun i hi => reachesIn_erase_leaf_of_inTree hl hp leaf' i
      (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1,
      j,Finset.mem_erase.mpr ⟨nj.symm,hj⟩,arc⟩
  by_cases js : j = S
  · obtain ⟨J,hJ,ne,leaf'⟩ := exists_leaf_of_inTree (par := p) (dist := l) h o.root
      (fun i hi ni => ⟨(hp _ hi ni).1,(hp _ hi ni).2.2⟩)
    exact Or.inl (cut J hJ ne (by rwa [js]) leaf')
  let tag := fun i => (p^[l i - 1]) i
  have step : ∀ i ∈ O, i ≠ S → p i ≠ S → tag i = tag (p i) := by
    intro i hi ns pn
    obtain ⟨m,_,de⟩ := hp i hi ns
    have := (hp _ m pn).2.2
    unfold tag
    rw [show l i - 1 = (l (p i) - 1) + 1 by omega, Function.iterate_succ_apply]
  have last : ∀ n, ∀ i ∈ O.erase S, l i = n →
      tag i ∈ O.erase S ∧ MoveArc G c (tag i) S ∧ ReachesIn G c (O.erase S) i (tag i) := by
    intro n
    induction n with
    | zero =>
      intro i hi he
      have := (hp i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1).2.2
      omega
    | succ n ih =>
      intro i hi he
      obtain ⟨ns,mi⟩ := Finset.mem_erase.mp hi
      obtain ⟨m,ar,de⟩ := hp i mi ns
      by_cases es : p i = S
      · rw [es,hl] at de
        have t : tag i = i := by simp [tag,← de]
        rw [t]
        exact ⟨hi,by rwa [es] at ar,reachesIn_refl hi⟩
      rw [step i mi ns es]
      obtain ⟨hq,aq,rq⟩ := ih _ (Finset.mem_erase.mpr ⟨es,m⟩) (by omega)
      exact ⟨hq,aq,into hi ar rq⟩
  have mj := Finset.mem_erase.mpr ⟨js,hj⟩
  let q := tag j
  obtain ⟨hq,aq,_⟩ := last _ j mj rfl
  by_cases all : ∀ i ∈ O.erase S, ReachesIn G c (O.erase S) i q
  · exact Or.inr ⟨q,hq,aq,all,j,mj,arc⟩
  let bad := (O.erase S).filter (fun i => tag i ≠ q)
  have nb : bad.Nonempty := by
    push Not at all
    obtain ⟨i,hi,hn⟩ := all
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,fun eq => hn (eq ▸ (last _ i hi rfl).2.2)⟩⟩
  obtain ⟨J,hJ,max⟩ := Finset.exists_max_image bad l nb
  obtain ⟨mJ,nJ⟩ := Finset.mem_filter.mp hJ
  refine Or.inl (cut J (Finset.mem_erase.mp mJ).2 (Finset.mem_erase.mp mJ).1
    (fun eq => nJ (congrArg tag eq)) ?_)
  intro i hi ns he
  have de := (hp i hi ns).2.2
  have eq := step i hi ns (by rw [he]; exact (Finset.mem_erase.mp mJ).1)
  rw [he] at de eq
  have := max i (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ns,hi⟩,fun e => nJ (eq.symm.trans e)⟩)
  omega

lemma routes_to {R U : Finset (Fin r)} (root : P ∈ U)
    (routes : ∀ i ∈ R, ReachesIn G c R i S)
    (keep : ∀ i ∈ R, i ∈ U → i ≠ P → i ≠ S)
    (arc : ∀ i ∈ R, i ∈ U → i ≠ P → ∀ j ∈ R, MoveArc G c i j →
      j ∈ U ∧ MoveArc G c' i j) :
    ∀ i ∈ R, i ∈ U → ReachesIn G c' U i P := by
  by_cases hR : ¬ R.Nonempty
  · exact fun i hi => (hR ⟨i,hi⟩).elim
  obtain ⟨i₀,hi₀⟩ := not_not.mp hR
  have hs : S ∈ R := reachesIn_end_mem (routes i₀ hi₀)
  obtain ⟨p,l,-,hp⟩ := exists_inTree hs routes
  suffices ∀ n, ∀ i ∈ R, l i = n → i ∈ U → ReachesIn G c' U i P from
    fun i hi => this _ i hi rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi he mi
    by_cases eq : i = P
    · subst i; exact reachesIn_refl root
    obtain ⟨hj,e,de⟩ := hp i hi (keep i hi mi eq)
    obtain ⟨mj,ej⟩ := arc i hi mi eq _ hj e
    exact into mi ej (ih _ (show l (p i) < n by omega) _ hj rfl mj)

lemma Outside.inside (a : One G s c S B) (o : Outside G c S B P F O) :
    ∀ i ∈ F, ReachesIn G c (insert P F) i P := by
  have rs : ∀ i ∈ accClasses G c S, ReachesIn G c (accClasses G c S) i S :=
    fun _ hi => reaches_iff_reachesIn_accClasses.mp ((mem_accClasses_iff ..).mp hi)
  have r' : ∀ i ∈ accClasses G c S, i ∈ insert P F → ReachesIn G c (insert P F) i P := by
    refine routes_to (Finset.mem_insert_self ..) rs ?_ ?_
    · intro i _ hi ne
      exact (mem_full.mp (o.sub ((Finset.mem_insert.mp hi).resolve_left ne))).1
    intro i _ hi ne j hj e
    exact ⟨Finset.mem_insert.mpr (o.confined i ((Finset.mem_insert.mp hi).resolve_left ne)
      j (a.neB hj) e).symm,e⟩
  exact fun i hi => r' i (a.acc i (mem_full.mp (o.sub hi)).2) (Finset.mem_insert_of_mem hi)

lemma shift_routes {Q : Fin r} {z : V} (qs : Q ≠ S) (q : z ∈ C c Q)
    (hq : Q ∈ F) (ns : S ∉ F) (h : ∀ i ∈ F, ReachesIn G c F i Q) :
    ∀ i ∈ F, ReachesIn G (shiftOne c S z) F i Q := by
  suffices ∀ i ∈ F, i ∈ F → ReachesIn G (shiftOne c S z) F i Q from fun i hi => this i hi hi
  refine routes_to hq h (fun _ _ _ hn => hn) ?_
  rintro i hi _ ne j hj ⟨u,n,hu,m⟩
  have is' : i ≠ S := fun e => ns (e ▸ hi)
  have js : j ≠ S := fun e => ns (e ▸ hj)
  refine ⟨hj,u,n,memC.mp (by rw [shiftOne_colorClass_other c (memC.mp q) ne is']; exact memC.mpr hu),?_⟩
  by_cases eq : j = Q
  · subst j; rw [shiftOne_colorClass_source c qs]
    exact fun _ hm => m _ (Finset.mem_erase.mp hm).2
  rw [shiftOne_colorClass_other c (memC.mp q) eq js]; exact m

lemma split_reach {R : Finset (Fin r)} (h : ReachesIn G c R X S) (ne : X ≠ S) :
    ∃ i ∈ R.erase X, MoveArc G c X i ∧ ReachesIn G c (R.erase X) i S := by
  obtain ⟨p,nd,m,head,last,chain⟩ := exists_simple_path_of_reachesIn h
  cases p with
  | nil => simp at head
  | cons a p =>
    have eq : a = X := Option.some.inj head
    subst a
    cases p with
    | nil => exact (ne (Option.some.inj last)).elim
    | cons i t =>
      have ns := (List.nodup_cons.mp nd).1
      have mem : ∀ j ∈ i :: t, j ∈ R.erase X := fun j hj =>
        Finset.mem_erase.mpr ⟨fun e => ns (e ▸ hj),m _ (List.mem_cons_of_mem X hj)⟩
      obtain ⟨arc,rest⟩ := List.isChain_cons_cons.mp chain
      exact ⟨i,mem _ (by simp),arc,reachesIn_of_chain mem rfl
        (by simpa [List.getLast?_cons_cons] using last) rest⟩

variable {J Q : Fin r} {f : V → Fin r}

structure Fork (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Fin r)
    (P J Q : Fin r) (O : Finset (Fin r)) : Prop where
  leaf : J ∈ O
  root : Q ∈ O.erase J
  inner : ∀ i ∈ O.erase J, ReachesIn G f (O.erase J) i Q
  par : ∃ i ∈ O.erase J, MoveArc G f P i
  arc : ∃ i ∈ O.erase J, MoveArc G f J i

lemma Fork.access (o : Outside G c S B P F O) (k : Fork G f P J Q O)
    (h : ∀ i ∈ F, ReachesIn G f (insert P F) i P)
    {R : Finset (Fin r)} (sub : O.erase J ⊆ R) (i : Fin r) (hi : i ≠ B) (mi : i ∈ R)
    (useF : i ∈ F → insert P F ⊆ R) :
    ReachesIn G f R i Q := by
  have hr := fun j hj => reachesIn_mono sub (k.inner j hj)
  have reachP : P ∈ R → ReachesIn G f R P Q := by
    intro mp
    obtain ⟨j,hj,e⟩ := k.par
    exact into mp e (hr j hj)
  by_cases ei : i = P
  · subst i; exact reachP mi
  by_cases fi : i ∈ F
  · exact reachesIn_trans (reachesIn_mono (useF fi) (h _ fi))
      (reachP (useF fi (Finset.mem_insert_self ..)))
  by_cases ij : i = J
  · subst i
    obtain ⟨j,hj,e⟩ := k.arc
    exact into mi e (hr j hj)
  exact hr i (Finset.mem_erase.mpr ⟨ij,(o.names i).mpr ⟨hi,fi,ei⟩⟩)

lemma Fork.selected (a : IsSelected G s c S B) (o : Outside G c S B P F O)
    (k : Fork G f P J Q O) (hn : IsNearColoring G r s f Q B)
    (eb : C f B = C c B) (h : ∀ i ∈ F, ReachesIn G f (insert P F) i P) :
    IsSelected G s f Q B := by
  refine a.same_surplus ⟨a.toObstruction,hn,fun i hi => (mem_accClasses_iff ..).mpr ?_⟩ eb
  exact k.access o h (Finset.subset_univ _) i hi (Finset.mem_univ _) (fun _ => Finset.subset_univ _)

lemma Fork.term (o : Outside G c S B P F O) (k : Fork G f P J Q O)
    (a : One G s f Q B) (h : ∀ i ∈ F, ReachesIn G f (insert P F) i P) :
    IsTerminal G f Q J := by
  obtain ⟨jb,jf,jp⟩ := (o.names J).mp k.leaf
  refine ⟨a.acc _ jb,(Finset.mem_erase.mp k.root).1.symm,fun i hi ne => ?_⟩
  have sub : O.erase J ⊆ (accClasses G f Q).erase J := by
    intro u hu
    obtain ⟨n,m⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_erase.mpr ⟨n,a.acc _ ((o.names _).mp m).1⟩
  refine k.access o h sub i (a.neB hi) (Finset.mem_erase.mpr ⟨ne,hi⟩) ?_
  intro _ u hu
  rcases Finset.mem_insert.mp hu with he | hm
  · subst u; exact Finset.mem_erase.mpr ⟨jp.symm,a.acc _ o.pb⟩
  exact Finset.mem_erase.mpr ⟨fun he => jf (he ▸ hm),a.acc _ (mem_full.mp (o.sub hm)).2⟩

lemma Fork.termX (o : Outside G c S B P {X} O) (k : Fork G f P J Q O)
    (a : One G s f Q B) (h : MoveArc G f X P) :
    IsTerminal G f Q X := by
  have xf := Finset.mem_singleton_self X
  have nX : X ∉ O := fun h' => ((o.names X).mp h').2.1 xf
  have inside : ∀ i ∈ ({X} : Finset (Fin r)), ReachesIn G f (insert P {X}) i P := by
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact reachesIn_step (by simp) (by simp) h
  refine ⟨a.acc _ (mem_full.mp (o.sub xf)).2,
    fun eq => nX (eq.symm ▸ (Finset.mem_erase.mp k.root).2),fun i hi ne => ?_⟩
  have sub : O.erase J ⊆ (accClasses G f Q).erase X := by
    intro u hu
    have m := (Finset.mem_erase.mp hu).2
    exact Finset.mem_erase.mpr ⟨fun eq => nX (eq ▸ m),a.acc _ ((o.names _).mp m).1⟩
  exact k.access o inside sub i (a.neB hi) (Finset.mem_erase.mpr ⟨ne,hi⟩)
    (fun hi' => (ne (Finset.mem_singleton.mp hi')).elim)

lemma Outside.fixed (o : Outside G c S B P F O)
    (eq : ∀ i ∉ O, C f i = C c i) (a : One G s c S B) :
    ∀ i ∈ F, ReachesIn G f (insert P F) i P := by
  intro i hi
  apply transfer (o.inside a _ hi)
  intro j hj
  apply eq
  intro m
  obtain ⟨-,nf,np⟩ := (o.names _).mp m
  exact (Finset.mem_insert.mp hj).elim np nf

lemma reverse_witness (hp : IsProper G c) (ne : Q ≠ S) (hz : x ∈ C c Q) :
    IsWitness G (shiftOne c S x) S Q x := by
  refine ⟨ne.symm,by simp [shiftOne],?_⟩
  rw [shiftOne_colorClass_source c ne]
  exact fun _ hi e => hp _ _ e ((memC.mp hz).trans
    (memC.mp (Finset.mem_erase.mp hi).2).symm)

lemma move_smaller (arc : MoveArc G c P X) (eq : C f P = C c P)
    (sub : C f X ⊆ C c X) : MoveArc G f P X := by
  obtain ⟨z,n,hz,mz⟩ := arc
  exact ⟨z,n,memC.mp (by rw [eq]; exact memC.mpr hz), fun _ hi => mz _ (sub hi)⟩

lemma open_fork (o : Outside G c S B P F O) (a : IsSelected G s c S B)
    (n : 2 ≤ O.card) :
    ∃ f J Q, Fork G f P J Q O ∧ IsSelected G s f Q B ∧
      (∀ i ∉ O, C f i = C c i) ∧
      ((f = c ∧ Q = S) ∨
        (J = S ∧ ∃ z, IsWitness G c Q S z ∧ f = shiftOne c S z ∧
          (∀ i ∈ O.erase S, ReachesIn G c (O.erase S) i Q) ∧
          ∃ i ∈ O.erase S, MoveArc G c P i)) := by
  rcases outer_split o n with ⟨J,hj,ns,routes,par⟩ | ⟨Q,hq,⟨z,nq,hz,mz⟩,routes,i,hi,par⟩
  · obtain ⟨i,hi,e,-⟩ := split_reach (o.routes _ hj) ns
    exact ⟨c,J,S,⟨hj,Finset.mem_erase.mpr ⟨ns.symm,o.root⟩,routes,par,i,hi,e⟩,
      a,fun _ _ => rfl,Or.inl ⟨rfl,rfl⟩⟩
  let f := shiftOne c S z
  have qO := (Finset.mem_erase.mp hq).2
  have qb := ((o.names _).mp qO).1
  have eq : ∀ j ∉ O, C f j = C c j := fun _ h =>
    shiftOne_colorClass_other c hz (fun he => h (he.symm ▸ qO)) (fun he => h (he.symm ▸ o.root))
  have ep := eq P (fun h => ((o.names _).mp h).2.2 rfl)
  have eb := eq B (fun h => ((o.names _).mp h).1 rfl)
  have sub : C f i ⊆ C c i := by
    by_cases ei : i = Q
    · subst i; rw [shiftOne_colorClass_source c nq]; exact Finset.erase_subset ..
    rw [shiftOne_colorClass_other c hz ei (Finset.mem_erase.mp hi).1]
  have k : Fork G f P S Q O :=
    ⟨o.root,hq,shift_routes nq (memC.mpr hz) hq (by simp) routes,
      ⟨i,hi,move_smaller par ep sub⟩,Q,hq,z,reverse_witness a.near.2.1 nq (memC.mpr hz)⟩
  exact ⟨f,S,Q,k,k.selected a o (slide a.near qb (memC.mpr hz) mz) eb
    (o.fixed eq a.toOne),eq,Or.inr ⟨rfl,z,⟨nq,hz,mz⟩,rfl,routes,i,hi,par⟩⟩

lemma shift_single (o : Outside G c S B P F O) (a : IsSelected G s c S B)
    (one : O.card ≤ 1) :
    ∃ f z, IsSelected G s f P B ∧ IsTerminal G f P S ∧
      IsWitness G c P S z ∧ f = shiftOne c S z ∧
      ∀ i ∈ F, ReachesIn G f (insert P F) i P := by
  have eq : ∀ i ∈ O, i = S := fun i hi => Finset.card_le_one.mp one i hi S o.root
  obtain ⟨i,hi,arc⟩ := o.exitP
  rw [eq i hi] at arc
  obtain ⟨z,ps,hz,mz⟩ := arc
  let f := shiftOne c S z
  let U := insert P F
  have ns : S ∉ U := by
    intro m
    exact (Finset.mem_insert.mp m).elim ps.symm ((o.names _).mp o.root).2.1
  have all : ∀ i, i ≠ B → i ≠ S → i ∈ U := by
    intro i ib is'
    by_contra hn
    simp only [U,Finset.mem_insert,not_or] at hn
    exact is' (eq i ((o.names _).mpr ⟨ib,hn.2,hn.1⟩))
  have old : ∀ i ∈ U, ReachesIn G c U i P := by
    intro i h
    rcases Finset.mem_insert.mp h with he | h'
    · subst i; exact reachesIn_refl (Finset.mem_insert_self ..)
    exact o.inside a.toOne i h'
  have np : P ∈ U := Finset.mem_insert_self ..
  have r' := shift_routes ps (memC.mpr hz) np ns old
  have b : One G s f P B := by
    refine ⟨a.toObstruction,slide a.near o.pb (memC.mpr hz) mz,
      fun i ib => (mem_accClasses_iff ..).mpr ?_⟩
    by_cases is' : i = S
    · subst i; exact reachesIn_step (Finset.mem_univ _) (Finset.mem_univ _)
        ⟨z,reverse_witness a.near.2.1 ps (memC.mpr hz)⟩
    exact reachesIn_mono (Finset.subset_univ _) (r' i (all i ib is'))
  have sel := a.same_surplus b (shiftOne_colorClass_other c hz o.pb.symm a.near.1.symm)
  have sub : U ⊆ (accClasses G f P).erase S := by
    intro i m
    refine Finset.mem_erase.mpr ⟨fun he => ns (he ▸ m),b.acc _ ?_⟩
    rcases Finset.mem_insert.mp m with he | hi
    · rw [he]; exact o.pb
    exact (mem_full.mp (o.sub hi)).2
  exact ⟨f,z,sel,⟨b.acc _ a.near.1,ps.symm,fun i hi ni =>
    reachesIn_mono sub (r' i (all i (b.neB hi) ni))⟩,⟨ps,hz,mz⟩,rfl,
    fun i hi => r' i (Finset.mem_insert_of_mem hi)⟩

/-- A tight large contributor would have only one contact with each
outer name. A leaf or the reversal of the last arc rules this out. -/
lemma extra_contact (o : Outside G c S B P F O) (a : IsSelected G s c S B)
    (hy : y ∈ C c B) (hl : r < G.degree y)
    (one : ∀ i, i ≠ B → i ∉ F → d G (C c i) y = 1) : False := by
  have ns : S ∉ F := ((o.names _).mp o.root).2.1
  have shifted : ∀ {Q z}, IsWitness G c Q S z → Q ≠ B → Q ∉ F →
      IsSelected G s (shiftOne c S z) Q B → IsTerminal G (shiftOne c S z) Q S → False := by
    rintro Q z ⟨qs,hz,-⟩ qb qf b ht
    have yb : y ∈ C (shiftOne c S z) B := by
      rw [shiftOne_colorClass_other c hz qb.symm a.near.1.symm]; exact hy
    have ny : ¬ G.Adj y z := by
      intro e
      apply no_fill a.toObstruction b.near yb
      rw [shiftOne_colorClass_source c qs]
      intro u hu eu
      exact (Finset.mem_erase.mp hu).1 (unique (one _ qb qf).le
        (Finset.mem_erase.mp hu).2 eu (memC.mpr hz) e)
    have sub : N G (C (shiftOne c S z) S) y ⊆ N G (C c S) y := by
      rw [shiftOne_colorClass_target]
      intro u hu
      obtain ⟨e,hu⟩ := memN.mp hu
      exact memN.mpr ⟨e,(Finset.mem_insert.mp hu).resolve_left (fun he => ny (he ▸ e))⟩
    have le : 2 ≤ d G (C c S) y := (b.double ht yb hl).trans (Finset.card_le_card sub)
    rw [one _ a.near.1 ns] at le
    omega
  by_cases n : 2 ≤ O.card
  · obtain ⟨f,J,Q,k,b,eq,alt⟩ := open_fork o a n
    have ht := k.term o b.toOne (o.fixed eq a.toOne)
    rcases alt with ⟨ef,eq'⟩ | ⟨ej,z,hw,ef,-⟩
    · subst f; subst Q
      have := a.double ht hy hl
      have := one J ((o.names _).mp k.leaf).1 ((o.names _).mp k.leaf).2.1
      omega
    subst J; subst f
    have q := (o.names Q).mp (Finset.mem_erase.mp k.root).2
    exact shifted hw q.1 q.2.1 b ht
  obtain ⟨f,z,b,ht,hw,eq,-⟩ := shift_single o a (by omega)
  subst f
  exact shifted hw o.pb o.np b ht

lemma exclude_names (h : ∀ i ∈ O, Meets G (C c i) x)
    (out : ∀ u ∈ D, c u ∉ O) : d G D x + O.card ≤ G.degree x := by
  let U := G.neighborFinset x \ N G D x
  have sub : O ⊆ U.image c := by
    intro i hi
    obtain ⟨u,hu,e⟩ := h i hi
    have eq := memC.mp hu
    exact Finset.mem_image.mpr ⟨u,Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr e,
      fun hm => out u (memN.mp hm).2 (eq.symm ▸ hi)⟩,eq⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  have eq : U.card + d G D x = G.degree x := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

lemma Outside.meets (o : Outside G c S B P F O) (hx : X ∈ F) (h : x ∈ C c X) :
    ∀ j ∈ O, Meets G (C c j) x := by
  intro j hj
  obtain ⟨jb,jf,jp⟩ := (o.names _).mp hj
  by_contra hn
  exact (o.confined _ hx _ jb ⟨x,fun he => jf (he ▸ hx),memC.mp h,
    (not_meets_iff_misses ..).mp hn⟩).elim jf jp

lemma Outside.term (a : IsSelected G s c S B) (o : Outside G c S B P F O)
    (lo : Floor G r s F.card) : ∀ i ∈ F, IsTerminal G c S i := by
  apply floor_term a lo o.sub
  have incl : O ⊆ accClasses G c S \ F := @fun i hi =>
    Finset.mem_sdiff.mpr ⟨a.acc _ ((o.names i).mp hi).1,((o.names i).mp hi).2.1⟩
  intro i hi
  by_cases ip : i = P
  · subst i
    obtain ⟨j,hj,e⟩ := o.exitP
    exact into hi e (reachesIn_mono incl (o.routes j hj))
  obtain ⟨ai,nf⟩ := Finset.mem_sdiff.mp hi
  exact reachesIn_mono incl (o.routes i ((o.names i).mpr ⟨a.neB ai,nf,ip⟩))

lemma Outside.preserve (a : One G s c S B) (o : Outside G c S B P F O)
    (hh : H ∈ F) (q : Rotation G c f S B X H v w A T) :
    Outside G f S B P F O := by
  have fixed : ∀ i ∈ O, C f i = C c i := fun i hi =>
    q.trade.other _ ((o.names _).mp hi).1 (fun he => ((o.names _).mp hi).2.1 (he.symm ▸ hh))
  obtain ⟨j,hj,e⟩ := o.exitP
  have pe := q.trade.other P o.pb (fun he => o.np (he.symm ▸ hh))
  refine ⟨o.sub,o.pb,o.ps,o.np,o.names,o.root,fun _ hi => transfer (o.routes _ hi) fixed,
    ⟨j,hj,move_smaller e pe (subset_eq (fixed _ hj))⟩,?_⟩
  rintro i hi k kb ⟨u,n,hu,m⟩
  by_contra hn
  have ko := (o.names k).mpr ⟨kb,fun kf => hn (Or.inl kf),fun kp => hn (Or.inr kp)⟩
  rw [fixed _ ko] at m
  have iu := memC.mpr hu
  by_cases eq : i = H
  · rw [eq, q.trade.right] at iu
    rcases Finset.mem_union.mp iu with iu | iu
    · exact hn (o.confined _ hh _ kb ⟨u, eq ▸ n, memC.mp (Finset.mem_sdiff.mp iu).1, m⟩)
    have := a.contact (q.path.left iu) kb
    have := (misses_iff_degIn_zero ..).mp m
    omega
  rw [q.trade.other _ (mem_full.mp (o.sub hi)).2 eq] at iu
  exact hn (o.confined _ hi _ kb ⟨u,n,memC.mp iu,m⟩)

lemma no_many (a : IsSelected G s c S B) (o : Outside G c S B P F O)
    (lo : Floor G r s F.card) (many : 2 ≤ F.card) : False := by
  obtain ⟨X,hx⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  let L := fun f => IsSelected G s f S B ∧ Outside G f S B P F O ∧
    ∀ i ∈ O, C f i = C c i
  let D := Finset.univ.filter (fun u => c u ∉ O)
  have b : External G s S B X F L D := by
    refine ⟨⟨⟨c,a,o,fun _ _ => rfl⟩,hx,fun h => h.1,fun h => h.2.1.term h.1 lo,?_⟩,
      many,?_,?_⟩
    · intro g k H v w A T h hh ak q
      refine ⟨ak,h.2.1.preserve h.1.toOne hh q,fun i hi => ?_⟩
      have oo := (o.names _).mp hi
      rw [q.trade.other i oo.1 (fun he => oo.2.1 (he.symm ▸ hh)),h.2.2 _ hi]
    · intro g h u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun m => ?_⟩
      have eq : g u = c u := memC.mp (by rw [h.2.2 _ m]; simp)
      exact ((o.names _).mp m).1 (eq.symm.trans (memC.mp hu))
    · intro g h x xi
      have hm : ∀ i ∈ O, Meets G (C c i) x := fun i hi => by
        rw [← h.2.2 _ hi]; exact h.2.1.meets hx xi _ hi
      have := exclude_names (D := D) hm (fun _ hi => (Finset.mem_filter.mp hi).2)
      have := o.size
      omega
  obtain ⟨f,_,y,hf,_,_,hy,_,hl,dy⟩ := positive b
  have eq := (rich hf.1 (b.term hf) hy hl).2 dy
  exact extra_contact hf.2.1 hf.1 hy hl (fun i ib ni => by rw [eq _ ib]; simp only [ni, ↓reduceIte])

/-- The singleton bottom group uses a second leaf as helper. -/
lemma Fork.preserve (o : Outside G c S B P F O) (a : One G s f Q B)
    (k : Fork G f P J Q O) (q : Rotation G f c' Q B X J v w A T) :
    Fork G c' P J Q O := by
  have fixed : ∀ i ∈ O.erase J, C c' i = C f i := fun _ hi =>
    q.trade.other _ ((o.names _).mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  obtain ⟨i,hi,e⟩ := k.par
  obtain ⟨j,hj,z,ne,hz,mz⟩ := k.arc
  have jp := ((o.names J).mp k.leaf).2.2
  refine ⟨k.leaf,k.root,fun _ h => transfer (k.inner _ h) fixed,
    ⟨i,hi,move_smaller e (q.trade.other P o.pb jp.symm) (subset_eq (fixed i hi))⟩,
    j,hj,z,ne,memC.mp ?_,by rw [fixed j hj]; exact mz⟩
  rw [q.trade.right]
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨memC.mpr hz,fun h => ?_⟩)
  exact q.path.fixed z h ⟨by rw [hz]; exact a.acc _ ((o.names _).mp k.leaf).1,
    j,a.acc _ ((o.names _).mp (Finset.mem_erase.mp hj).2).1,by rw [hz]; exact ne.symm,mz⟩

lemma no_parent (o : Outside G c S B P {X} O) (a : IsSelected G s f S B)
    (routes : ∀ i ∈ O, ReachesIn G f O i S) (hj : J ∈ O)
    (miss : MoveArc G f X J) (hy : y ∈ C f B) (hl : r < G.degree y)
    (one : d G (C f P) y = 1) : False := by
  have sub : O ⊆ (accClasses G f S).erase P := @fun i hi =>
    Finset.mem_erase.mpr ⟨((o.names _).mp hi).2.2,a.acc i ((o.names _).mp hi).1⟩
  have term : IsTerminal G f S P := by
    refine ⟨a.acc P o.pb,o.ps,fun i hi ne => ?_⟩
    by_cases ix : i = X
    · subst i
      exact into (Finset.mem_erase.mpr ⟨ne,hi⟩) miss (reachesIn_mono sub (routes _ hj))
    exact reachesIn_mono sub (routes i ((o.names _).mpr ⟨a.neB hi,by simpa using ix,ne⟩))
  have := a.double term hy hl
  omega

lemma restore (hp : IsProper G c) (o : Outside G c S B P {X} O) (a : IsSelected G s f Q B)
    {z : V} (hq : Q ∈ O.erase S) (zq : c z = Q) (zs : f z = S)
    (fixed : ∀ i, i ≠ B → i ≠ S → C f i = C (shiftOne c S z) i)
    (routes : ∀ i ∈ O.erase S, ReachesIn G c (O.erase S) i Q)
    (par : ∃ i ∈ O.erase S, MoveArc G c P i)
    (miss : MoveArc G f X S ∨ ∃ u ∈ C f X, Misses G ((C f S).erase z) u)
    (hy : y ∈ C f B) (hl : r < G.degree y) (one : d G (C f P) y = 1) : False := by
  let g := shiftOne f Q z
  obtain ⟨qs,mq⟩ := Finset.mem_erase.mp hq
  obtain ⟨qb,qx,qp⟩ := (o.names _).mp mq
  have sb := ((o.names _).mp o.root).1
  have xs := (mem_full.mp (o.sub (Finset.mem_singleton_self X))).1
  have xb := (mem_full.mp (o.sub (Finset.mem_singleton_self X))).2
  have xq : X ≠ Q := fun he => qx (Finset.mem_singleton.mpr he.symm)
  have fq : C f Q = (C c Q).erase z := by
    rw [fixed Q qb qs,shiftOne_colorClass_source c qs]
  have mz : Misses G (C f Q) z := by
    rw [fq]
    intro i hi e
    exact hp z i e (zq.trans (memC.mp (Finset.mem_erase.mp hi).2).symm)
  have gn := slide a.near sb (memC.mpr zs) mz
  have gb : C g B = C f B := shiftOne_colorClass_other f zs sb.symm qb.symm
  have gx : C g X = C f X := shiftOne_colorClass_other f zs xs xq
  have gp : C g P = C f P := shiftOne_colorClass_other f zs o.ps qp.symm
  have gs : C g S = (C f S).erase z := shiftOne_colorClass_source f qs.symm
  have same : ∀ i, i ≠ B → i ≠ S → C g i = C c i := by
    intro i ib is'
    by_cases eq : i = Q
    · subst i
      rw [shiftOne_colorClass_target,fq,Finset.insert_erase (memC.mpr zq)]
    rw [shiftOne_colorClass_other f zs is' eq,fixed i ib is',
      shiftOne_colorClass_other c zq eq is']
  have rev : MoveArc G g Q S := ⟨z,reverse_witness a.near.2.1 qs.symm (memC.mpr zs)⟩
  have rout : ∀ i ∈ O, ReachesIn G g O i S := by
    intro i hi
    by_cases is' : i = S
    · subst i; exact reachesIn_refl hi
    have r' : ReachesIn G g (O.erase S) i Q := transfer
      (routes i (Finset.mem_erase.mpr ⟨is',hi⟩))
      (fun _ hj => same _ ((o.names _).mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1)
    exact reachesIn_trans (reachesIn_mono (Finset.erase_subset ..) r') (reachesIn_step mq o.root rev)
  have xm : MoveArc G g X S := by
    rcases miss with h | ⟨u,hu,mu⟩
    · exact move_smaller h gx (by rw [gs]; exact Finset.erase_subset ..)
    exact ⟨u,xs,memC.mp (by rwa [gx]),by rwa [gs]⟩
  have b : One G s g S B := by
    refine ⟨a.toObstruction,gn,fun i hi => (mem_accClasses_iff ..).mpr ?_⟩
    by_cases ix : i = X
    · subst i; exact reachesIn_step (Finset.mem_univ _) (Finset.mem_univ _) xm
    by_cases ip : i = P
    · subst i
      obtain ⟨j,hj,e⟩ := par
      obtain ⟨js,mj⟩ := Finset.mem_erase.mp hj
      have arc := move_smaller e (same P o.pb o.ps) (subset_eq (same j ((o.names _).mp mj).1 js))
      exact into (Finset.mem_univ _) arc (reachesIn_mono (Finset.subset_univ _) (rout _ mj))
    exact reachesIn_mono (Finset.subset_univ _) (rout i ((o.names _).mpr
      ⟨hi,by simpa using ix,ip⟩))
  exact no_parent o (a.same_surplus b gb) rout o.root xm
    (by rwa [gb]) hl (by rwa [gp])

/-- The possibly excluded witness stays in the helper and remains
movable. D is taken before the last arc is shifted. -/
def LeafFamily (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ)
    (Q B P J : Fin r) (O : Finset (Fin r)) (D : Finset V) (f g : V → Fin r) : Prop :=
  IsSelected G s g Q B ∧ Fork G g P J Q O ∧
    (∀ i, i ≠ B → i ≠ J → C g i = C f i) ∧ C g B ⊆ D ∧
    (∀ u ∈ C g J, u ∉ D → IsMovable G g Q u) ∧
    C g J ⊆ C f J ∪ D ∧ (∀ u ∈ C f J, u ∉ D → u ∈ C g J)

lemma LeafFamily.close {g g' : V → Fin r} (o : Outside G c S B P {X} O)
    (hg : LeafFamily G s Q B P J O D f g) (sel : IsSelected G s g' Q B)
    (q : Rotation G g g' Q B X J v w A T) : LeafFamily G s Q B P J O D f g' := by
  have jb := ((o.names J).mp hg.2.1.leaf).1
  obtain ⟨ag,kg,fixg,bg,mg,subg,stay⟩ := hg
  have kg' := kg.preserve o ag.toOne q
  have hold : ∀ u ∈ C g J, u ∉ D → u ∈ C g' J := by
    intro u hu nd
    rw [q.trade.right]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,fun ht =>
      q.path.fixed u ht (mg _ hu nd)⟩)
  refine ⟨sel,kg',fun i ib ij => (q.trade.other i ib ij).trans (fixg i ib ij),?_,?_,?_,
    fun u hu nd => hold _ (stay u hu nd) nd⟩
  · rw [q.trade.left]
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact bg (Finset.mem_sdiff.mp hu).1
    exact byContradiction fun nd => q.path.fixed u hu (mg _ (q.path.right hu) nd)
  · intro u hu nd
    have hu' : u ∈ C g J := by
      have h' := hu
      rw [q.trade.right] at h'
      rcases Finset.mem_union.mp h' with h' | h'
      · exact (Finset.mem_sdiff.mp h').1
      exact (nd (bg (q.path.left h'))).elim
    obtain ⟨-,i,hi,ne,miss⟩ := mg u hu' nd
    rw [memC.mp hu'] at ne
    rw [IsMovable,memC.mp hu]
    exact ⟨sel.acc _ jb,i,sel.acc _ (ag.neB hi),ne,
      by rw [q.trade.other _ (ag.neB hi) ne]; exact miss⟩
  · rw [q.trade.right]
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact subg (Finset.mem_sdiff.mp hu).1
    exact Finset.mem_union_right _ (bg (q.path.left hu))

lemma leaf_external (o : Outside G c S B P {X} O) (a : IsSelected G s c S B)
    (k : Fork G f P J Q O) (eq : ∀ i ∉ O, C f i = C c i)
    (start : LeafFamily G s Q B P J O (C c B ∪ C c J) f f) :
    External G s Q B X {X,J} (LeafFamily G s Q B P J O (C c B ∪ C c J) f) (C c B ∪ C c J) := by
  have xo : X ∉ O := fun m => ((o.names _).mp m).2.1 (Finset.mem_singleton_self _)
  have po : P ∉ O := fun m => ((o.names _).mp m).2.2 rfl
  have xb := (mem_full.mp (o.sub (Finset.mem_singleton_self X))).2
  obtain ⟨-,jf,jp⟩ := (o.names J).mp k.leaf
  have jx : J ≠ X := fun he => jf (Finset.mem_singleton.mpr he)
  let D := C c B ∪ C c J
  let L := LeafFamily G s Q B P J O D f
  have fix : ∀ {g}, L g → C g X = C c X ∧ C g P = C c P := by
    intro g hg
    exact ⟨(hg.2.2.1 X xb jx.symm).trans (eq _ xo),
      (hg.2.2.1 P o.pb jp.symm).trans (eq _ po)⟩
  have term : ∀ {g}, L g → ∀ i ∈ ({X,J} : Finset (Fin r)), IsTerminal G g Q i := by
    intro g hg i hi
    have arc := move_smaller (o.oneArc a.toOne) (fix hg).1 (subset_eq (fix hg).2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with he | he
    · subst i; exact hg.2.1.termX o hg.1.toOne arc
    subst i
    exact hg.2.1.term o hg.1.toOne (by
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact reachesIn_step (by simp) (by simp) arc)
  have extraBound : ∀ {g}, L g → ∀ u ∈ C g X, d G D u + r ≤ G.degree u + 2 + 2 := by
    intro g hg u hu
    rw [(fix hg).1] at hu
    have hm := o.meets (Finset.mem_singleton_self _) hu
    have bound := exclude_names (D := D) (O := O.erase J)
      (fun i hi => hm i (Finset.mem_erase.mp hi).2) (by
        intro z hz hj
        obtain ⟨ne,mj⟩ := Finset.mem_erase.mp hj
        rcases Finset.mem_union.mp hz with hz | hz
        · exact ((o.names _).mp mj).1 (memC.mp hz)
        exact ne (memC.mp hz))
    have := Finset.card_erase_add_one k.leaf
    have size := o.size
    rw [Finset.card_singleton] at size
    omega
  have two : ({X,J} : Finset (Fin r)).card = 2 := by simp [jx.symm]
  refine ⟨⟨⟨f,start⟩,by simp,fun h => h.1,term,?_⟩,two.ge,fun h => h.2.2.2.1,?_⟩
  · intro g g' H v w A T hg hh sel q
    have he : H = J := Finset.mem_singleton.mp ((Finset.mem_insert.mp hh).resolve_left q.diff)
    subst H
    exact LeafFamily.close o hg sel q
  · rw [two]; exact extraBound

lemma no_single (o : Outside G c S B P {X} O) (a : IsSelected G s c S B)
    (n : 2 ≤ O.card) : False := by
  obtain ⟨f,J,Q,k,b,eq,alt⟩ := open_fork o a n
  obtain ⟨jb,jf,jp⟩ := (o.names J).mp k.leaf
  have jx : J ≠ X := fun he => jf (Finset.mem_singleton.mpr he)
  have px : P ≠ X := fun he => o.np (Finset.mem_singleton.mpr he)
  let D := C c B ∪ C c J
  let L := LeafFamily G s Q B P J O D f
  have start : L f := by
    have eb := eq B (fun h => ((o.names _).mp h).1 rfl)
    refine ⟨b,k,fun _ _ _ => rfl,by rw [eb]; exact Finset.subset_union_left,
      ?_,Finset.subset_union_left,fun _ h _ => h⟩
    intro u hu nd
    rcases alt with ⟨ef,-⟩ | ⟨ej,z,hw,ef,-⟩
    · rw [ef] at hu; exact (nd (Finset.mem_union_right _ hu)).elim
    subst J; subst f
    rw [shiftOne_colorClass_target] at hu
    rcases Finset.mem_insert.mp hu with he | hu
    · subst u
      have rev := reverse_witness a.near.2.1 hw.1 (memC.mpr hw.2.1)
      rw [IsMovable,rev.2.1]
      exact ⟨b.acc _ jb,Q,mem_accClasses_self ..,hw.1,rev.2.2⟩
    exact (nd (Finset.mem_union_right _ hu)).elim
  have family := leaf_external o a k eq start
  obtain ⟨g,x,y,hg,hx,dx,hy,_,hl,dy⟩ := positive family
  have eqy := (rich hg.1 (family.term hg) hy hl).2 dy
  have np : P ∉ ({X,J} : Finset (Fin r)) := by simp [px,jp.symm]
  have one : d G (C g P) y = 1 := by rw [eqy _ o.pb]; simp only [np, ↓reduceIte]
  have bound := family.bound hg x hx.1
  have eqD : N G (C g B) x = N G D x := by
    have le : d G D x ≤ d G (C g B) x := by
      have hD : d G D x = d G (C c B ∪ C c J) x := rfl
      rw [hx.2.1, hD]; omega
    exact Finset.eq_of_subset_of_card_le
      (@fun _ hi => memN.mpr ⟨(memN.mp hi).1,family.incl hg (memN.mp hi).2⟩) le
  have miss : ∀ u ∈ C g J, G.Adj x u → u ∉ D := by
    intro u hu e du
    have m := memN.mpr ⟨e,du⟩
    rw [← eqD] at m
    exact Finset.disjoint_left.mp (disjC jb) hu (memN.mp m).2
  obtain ⟨ag,kg,fixg,_,_,subg,stay⟩ := hg
  rcases alt with ⟨ef,eqQ⟩ | ⟨ej,z,hw,ef,routes,par⟩
  · subst f; subst Q
    have all : ∀ i ∈ O, ReachesIn G g O i S := by
      intro i hi
      by_cases ij : i = J
      · subst i
        obtain ⟨j,hj,e⟩ := kg.arc
        exact into hi e (reachesIn_mono (Finset.erase_subset ..) (kg.inner _ hj))
      exact reachesIn_mono (Finset.erase_subset ..) (kg.inner _ (Finset.mem_erase.mpr ⟨ij,hi⟩))
    refine no_parent o ag all k.leaf ⟨x,jx.symm,memC.mp hx.1,fun u hu e => ?_⟩ hy hl one
    exact miss u hu e ((Finset.mem_union.mp (subg hu)).elim (Finset.mem_union_right _) id)
  subst J; subst f
  have nz : z ∉ D := by
    have qb := ((o.names _).mp (Finset.mem_erase.mp k.root).2).1
    simp [D,hw.2.1,hw.1,qb]
  have zs := stay z (by rw [shiftOne_colorClass_target]; simp) nz
  refine restore a.near.2.1 o ag k.root hw.2.1 (memC.mp zs) fixg routes par
    (Or.inr ⟨x,hx.1,?_⟩) hy hl one
  intro u hu e
  obtain ⟨ne,hu⟩ := Finset.mem_erase.mp hu
  apply miss u hu e
  rcases Finset.mem_union.mp (subg hu) with hu | hu
  · rw [shiftOne_colorClass_target] at hu
    exact Finset.mem_union_right _ ((Finset.mem_insert.mp hu).resolve_left ne)
  exact hu

lemma one_outer (o : Outside G c S B P {X} O) (a : IsSelected G s c S B)
    (hr : 4 ≤ r) (n : O.card ≤ 1) : Biclique G r := by
  have sz := o.size
  rw [Finset.card_singleton] at sz
  have four : r = 4 := by omega
  obtain ⟨f,z,b,ht,hw,ef,-⟩ := shift_single o a n
  have xp : X ≠ P := fun he => o.np (Finset.mem_singleton.mpr he.symm)
  have xb := (mem_full.mp (o.sub (Finset.mem_singleton_self X))).2
  have xs := (mem_full.mp (o.sub (Finset.mem_singleton_self X))).1
  have cov : full P B = {X,S} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact insert_sub (mem_full.mpr ⟨xp,xb⟩)
        (Finset.singleton_subset_iff.mpr (mem_full.mpr ⟨o.ps.symm,a.near.1⟩))
    have := full_size o.pb
    rw [Finset.card_insert_of_notMem (show X ∉ ({S} : Finset (Fin r)) by simp [xs]),Finset.card_singleton]
    omega
  refine flat_case (stable_four G s four P B) hr ⟨b,?_⟩
  intro i hi
  rw [cov] at hi
  rcases Finset.mem_insert.mp hi with he | he
  · subst i; refine ⟨b.acc X xb,xp,fun j hj ne => ?_⟩
    have jm := Finset.mem_erase.mpr ⟨ne,hj⟩
    by_cases jp : j = P
    · subst j; exact reachesIn_refl jm
    have jf := mem_full.mpr ⟨jp,b.neB hj⟩
    rw [cov] at jf
    have js := Finset.mem_singleton.mp ((Finset.mem_insert.mp jf).resolve_left ne)
    have rev : MoveArc G f S P := by
      rw [ef]
      exact ⟨z,reverse_witness a.near.2.1 hw.1 (memC.mpr hw.2.1)⟩
    subst j
    exact reachesIn_step jm (Finset.mem_erase.mpr ⟨xp.symm,mem_accClasses_self ..⟩) rev
  rw [Finset.mem_singleton.mp he]
  exact ht

lemma solve (a : One G s c S B) : Biclique G r := by
  by_cases hr : r = 3
  · exact three a hr
  have ge : 4 ≤ r := by have := a.hr; omega
  obtain ⟨c',i,j,sel⟩ := select a
  obtain ⟨f,Q,L,P,b,h,lo⟩ := minimum_parent sel
  by_cases ps : P = Q
  · subst P
    have eq : domChildren G f Q Q = full Q L := by
      ext i
      constructor
      · intro hi
        have t := h.2.2 i hi
        exact mem_full.mpr ⟨t.2.1,b.neB t.1⟩
      intro hi
      obtain ⟨is',ib⟩ := mem_full.mp hi
      obtain ⟨k,hk,alt⟩ := exists_domChild_of_strictlyDominates
        (strictlyDominates_root (b.acc _ ib) is')
      rcases alt with he | he
      · exact he ▸ hk
      exact (he.2.2.2 ((h.2.2 k hk).2.2 i he.2.1 he.2.2.1.symm)).elim
    rw [eq] at lo
    exact flat_case (fun _ _ _ h' _ => floor_flat h' lo) ge (floor_flat b lo)
  obtain ⟨O,o⟩ := outside b.toOne h ps
  by_cases m : 2 ≤ (domChildren G f Q P).card
  · exact (no_many b o lo m).elim
  obtain ⟨X,hx⟩ := h.2.1
  have eq : domChildren G f Q P = {X} := by
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
      (by rw [Finset.card_singleton]; omega)
  rw [eq] at o
  by_cases n : 2 ≤ O.card
  · exact (no_single o b n).elim
  exact one_outer o b ge (by omega)

end
end SingleClass

/-- Proposition 3.1. A single inaccessible name forces the exceptional
biclique with a three-vertex shore. -/
theorem proposition_one {r s : ℕ} {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hr : 3 ≤ r)
    (hore : HasOreDegreeLe G (2 * r)) (hfail : ¬ EquitablyColorableFin G r)
    {c : V → Fin r} {iS iL : Fin r} (hnear : IsNearColoring G r s c iS iL)
    (hc : inaccCount G c iS = 1) :
    ∃ f : completeBipartiteGraph (Fin 3) (Fin (2 * r - 3)) →g G, Function.Injective f :=
  SingleClass.solve (SingleClass.of_count ⟨hr,hore,hfail⟩ hnear hc)

/-- Proposition 3.1 ('one') applied to a minimal counterexample:
a near coloring cannot have only one inaccessible class ('b = 1'). -/
theorem inaccCount_ge_two {r s : ℕ} {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample r s G)
    {c : V → Fin r} {iS iL : Fin r} (hnear : IsNearColoring G r s c iS iL) :
    2 ≤ inaccCount G c iS := by
  have hr := hmin.hr
  have hp := inaccCount_pos hnear hmin.hfail
  by_contra hn
  obtain ⟨f,hf⟩ := proposition_one hr hmin.hadm.1 hmin.hfail hnear (by omega)
  exact IsAdmissible.no_exceptional_subgraph (m := 3) (by omega) hmin.hadm ⟨1,rfl⟩
    (by decide) (by omega) f hf

end KKOre
