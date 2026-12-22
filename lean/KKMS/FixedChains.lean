module

public import KKMS.FixedBalance

@[expose] public section

/-! Section 9.3 (continued): Partial-partition phase state, color merging, terminal export,
Lemma 9.3 (`lem:exchange`, solo exchange), and Lemma 9.4 (`lem:chain`, cleaning chains and
clean-start chains for `b ≥ 3`). -/

namespace KKMS.FixedChains

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance

variable {n r s b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-! ### 1. Phase state, degree bounds, and color merging -/

/-- Partial coloring during a fixed-palette phase: `V \ D` is properly colored by the
accessible colors `A` (with `S ∈ A` of size `s - 1` and all other `k ∈ A` of size `s`),
while `D` has size `b * s + 1` (`|A| + b = r`, `b ≥ 2`) and every vertex of `D` meets
every accessible class `k ∈ A`. -/
structure PhaseState (V : Finset (Fin n)) (A : Finset (Fin r)) (S : Fin r)
    (b s : ℕ) (c : Fin n → Fin r) (D : Finset (Fin n)) : Prop where
  sub : D ⊆ V
  dcard : D.card = b * s + 1
  hSA : S ∈ A
  hAb : A.card + b = r
  hb : 2 ≤ b
  colA : ∀ x ∈ V \ D, c x ∈ A
  proper : IsProperOn G (V \ D) r c
  short : (colorClassOn (V \ D) c S).card + 1 = s
  full : ∀ k ∈ A.erase S, (colorClassOn (V \ D) c k).card = s
  contacts : ∀ y ∈ D, ∀ k ∈ A, ∃ x ∈ colorClassOn (V \ D) c k, G.Adj y x

/-- A phase return: either an equal `r`-coloring of `V`, or a near coloring with strictly
more accessible colors (strictly fewer inaccessible colors `b' < b`). -/
inductive PhaseExit (n r : ℕ) where
  | equal (f : Fin n → Fin r)
  | wider (f : Fin n → Fin r) (S' L' : Fin r)

def PhaseExit.Valid (V : Finset (Fin n)) (A : Finset (Fin r)) (s : ℕ) : PhaseExit n r → Prop
  | .equal f => IsEqualOn G V r f
  | .wider f S' L' => Near G V f s S' L' ∧ A.card < (accessibleClasses G V r f S').card

/-- Under `Δ(V) ≤ r`, every payer in `D` has internal degree `≤ b`. -/
lemma PhaseState.deg_in_D {V : Finset (Fin n)} {A : Finset (Fin r)} {S : Fin r}
    {c : Fin n → Fin r} {D : Finset (Fin n)}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r) :
    ∀ y ∈ D, degIn G D y ≤ b := by
  intro y hy
  have hsub : A ⊆ (nbrsIn G (V \ D) y).image c := by
    intro k hk
    obtain ⟨x, hx, hyx⟩ := st.contacts y hy k hk
    obtain ⟨hxVD, hcx⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x, (mem_nbrsIn G).mpr ⟨hxVD, hyx⟩, hcx⟩
  have h1 : A.card ≤ degIn G (V \ D) y := (card_le_card hsub).trans card_image_le
  have h2 := degIn_sdiff G st.sub y
  have h3 := hd y (st.sub hy)
  have hAb := st.hAb
  omega

/-- Every immovable vertex `p ∈ colorClassOn (V \ D) c H \ movable G (V \ D) c A H` sees all
`A.erase H`, leaving `degIn G D p ≤ b + 1`. -/
lemma PhaseState.immov_deg_in_D {V : Finset (Fin n)} {A : Finset (Fin r)} {S H : Fin r}
    {c : Fin n → Fin r} {D : Finset (Fin n)}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r) (hHA : H ∈ A)
    {p : Fin n} (hpH : p ∈ colorClassOn (V \ D) c H) (hpimmov : p ∉ movable G (V \ D) c A H) :
    degIn G D p ≤ b + 1 := by
  have hpV : p ∈ V := sdiff_subset (mem_filter.mp hpH).1
  have hsub : A.erase H ⊆ (nbrsIn G (V \ D) p).image c := by
    intro k hk
    obtain ⟨hkH, hkA⟩ := mem_erase.mp hk
    have hex : ∃ x ∈ colorClassOn (V \ D) c k, G.Adj p x := by
      by_contra hno; push Not at hno
      exact hpimmov (mem_filter.mpr ⟨hpH, k, hkA, hkH, hno⟩)
    obtain ⟨x, hx, hpx⟩ := hex
    exact mem_image.mpr ⟨x, (mem_nbrsIn G).mpr ⟨(mem_filter.mp hx).1, hpx⟩, (mem_filter.mp hx).2⟩
  have h1 : (A.erase H).card ≤ degIn G (V \ D) p := (card_le_card hsub).trans card_image_le
  have h2 := degIn_sdiff G st.sub p
  have h3 := hd p hpV
  have hAc : (A.erase H).card = A.card - 1 := card_erase_of_mem hHA
  have hApos : 1 ≤ A.card := card_pos.mpr ⟨H, hHA⟩
  have hAb := st.hAb
  omega

/-- Convert a near coloring with `shift = none` and `b ≥ 2` inaccessible colors into a `PhaseState`. -/
lemma nearToPhaseState {V : Finset (Fin n)} {c : Fin n → Fin r} {S L : Fin r}
    (hnear : Near G V c s S L) (hsh : shift G V c S L = none)
    (hb : 2 ≤ (FixedPhase.colors G V c S).card) :
    PhaseState G V (accessibleClasses G V r c S) S (FixedPhase.colors G V c S).card s c
      (FixedPhase.payers G V c S) := by
  set A := accessibleClasses G V r c S
  set B := FixedPhase.colors G V c S
  set D := FixedPhase.payers G V c S
  have hacc := accessibleClasses_spec G V r c S
  have hLnotA : L ∉ A := (shift_spec G hnear).1.mp hsh
  have hDsub : D ⊆ V := filter_subset _ _
  have hAb : A.card + B.card = r := by
    have h1 : B = univ \ A := rfl
    rw [h1, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
    have hle : A.card ≤ r := by simpa using card_le_univ A
    omega
  have hVD_eq : V \ D = V.filter (fun x => c x ∈ A) := by
    ext x; simp [D, FixedPhase.payers]; tauto
  have hclass_eq : ∀ k ∈ A, colorClassOn (V \ D) c k = colorClassOn V c k := by
    intro k hk; ext x; simp only [colorClassOn, mem_filter, hVD_eq]
    exact ⟨fun ⟨⟨hxV, _⟩, hcx⟩ => ⟨hxV, hcx⟩, fun ⟨hxV, hcx⟩ => ⟨⟨hxV, hcx ▸ hk⟩, hcx⟩⟩
  refine ⟨hDsub, FixedPhase.size G hnear hsh, hacc.1, hAb, hb,
    fun x hx => (mem_filter.mp (show x ∈ V.filter (fun y => c y ∈ A) by rwa [← hVD_eq])).2,
    fun u hu v hv huv => hnear.proper u (sdiff_subset hu) v (sdiff_subset hv) huv,
    by rw [hclass_eq S hacc.1]; exact hnear.short,
    fun k hk => by
      obtain ⟨hkS, hkA⟩ := mem_erase.mp hk
      rw [hclass_eq k hkA]
      exact hnear.full k hkS (fun e => hLnotA (e ▸ hkA)),
    fun y hy k hk => by
      obtain ⟨x, hx, hyx⟩ := FixedPhase.contacts G hy hk
      exact ⟨x, hclass_eq k hk ▸ hx, hyx⟩⟩

/-- Canonical embedding of `Fin b` onto the inaccessible colors `univ \ A`. -/
def inaccEmb (A : Finset (Fin r)) (hB : (univ \ A).card = b) : Fin b ↪ Fin r :=
  ((univ \ A).orderEmbOfFin hB).toEmbedding

lemma inaccEmb_not_mem (A : Finset (Fin r)) (hB : (univ \ A).card = b) (j : Fin b) :
    inaccEmb A hB j ∉ A :=
  (mem_sdiff.mp ((univ \ A).orderEmbOfFin_mem hB j)).2

lemma inaccEmb_surj (A : Finset (Fin r)) (hB : (univ \ A).card = b) {k : Fin r} (hk : k ∉ A) :
    ∃ j : Fin b, inaccEmb A hB j = k := by
  have hkB : k ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ k, hk⟩
  have hrg := (univ \ A).range_orderEmbOfFin hB
  have : k ∈ Set.range ((univ \ A).orderEmbOfFin hB) := by rw [hrg]; exact hkB
  exact this

/-- Merge an accessible coloring `c` on `V \ U` with a `b`-coloring `g` on `U` using `inaccEmb`. -/
def mergeColor (U : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (c : Fin n → Fin r) (g : Fin n → Fin b) : Fin n → Fin r :=
  fun x => if x ∈ U then inaccEmb A hB (g x) else c x

omit [DecidableRel G.Adj] in
lemma mergeColor_spec {V U : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {c : Fin n → Fin r} {g : Fin n → Fin b}
    (hUV : U ⊆ V) (hcolA : ∀ x ∈ V \ U, c x ∈ A)
    (hpropA : IsProperOn G (V \ U) r c) (hpropB : IsProperOn G U b g) :
    let f := mergeColor U A hB c g
    IsProperOn G V r f ∧
    (∀ k ∈ A, colorClassOn V f k = colorClassOn (V \ U) c k) ∧
    (∀ j : Fin b, colorClassOn V f (inaccEmb A hB j) = colorClassOn U g j) := by
  set f := mergeColor U A hB c g
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv huv
    by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
    · simp only [f, mergeColor, ite_eq_left huU, ite_eq_left hvU]
      exact fun e => hpropB u huU v hvU huv ((inaccEmb A hB).injective e)
    · simp only [f, mergeColor, ite_eq_left huU, ite_eq_right hvU]
      intro e; exact inaccEmb_not_mem A hB (g u) (e ▸ hcolA v (mem_sdiff.mpr ⟨hv, hvU⟩))
    · simp only [f, mergeColor, ite_eq_right huU, ite_eq_left hvU]
      intro e; exact inaccEmb_not_mem A hB (g v) (e.symm ▸ hcolA u (mem_sdiff.mpr ⟨hu, huU⟩))
    · simp only [f, mergeColor, ite_eq_right huU, ite_eq_right hvU]
      exact hpropA u (mem_sdiff.mpr ⟨hu, huU⟩) v (mem_sdiff.mpr ⟨hv, hvU⟩) huv
  · intro k hk
    ext x; simp only [colorClassOn, mem_filter, mem_sdiff, f, mergeColor]
    by_cases hxU : x ∈ U
    · rw [ite_eq_left hxU]
      exact iff_of_false (fun h => inaccEmb_not_mem A hB (g x) (h.2 ▸ hk)) (fun h => h.1.2 hxU)
    · rw [ite_eq_right hxU]; simp [hxU]
  · intro j
    ext x; simp only [colorClassOn, mem_filter, f, mergeColor]
    by_cases hxU : x ∈ U
    · rw [ite_eq_left hxU]
      exact ⟨fun h => ⟨hxU, (inaccEmb A hB).injective h.2⟩,
        fun h => ⟨hUV hxU, congrArg (inaccEmb A hB) h.2⟩⟩
    · rw [ite_eq_right hxU]
      exact iff_of_false (fun ⟨hxV, hcx⟩ => inaccEmb_not_mem A hB j (hcx ▸ hcolA x (mem_sdiff.mpr ⟨hxV, hxU⟩)))
        (fun h => hxU h.1)

omit [DecidableRel G.Adj] in
/-- Helper: every equal `b`-coloring of `U` with `U.card = b * q` gives exact class size `q`. -/
lemma equal_class_card {U : Finset (Fin n)} {g : Fin n → Fin b} {q : ℕ}
    (hb : 1 ≤ b) (hcard : U.card = b * q) (heq : IsEqualOn G U b g) :
    ∀ j : Fin b, (colorClassOn U g j).card = q := by
  have hsum : ∑ j : Fin b, (colorClassOn U g j).card = U.card :=
    (sum_card_fiberwise_eq_card_filter (s := U) (t := univ) (g := g)).trans (by simp)
  intro j
  have hall : ∑ k : Fin b, (colorClassOn U g k).card = b * (colorClassOn U g j).card := by
    calc _ = ∑ _k : Fin b, (colorClassOn U g j).card := sum_congr rfl fun k _ => heq.2 k j
         _ = _ := by simp
  rw [hall, hcard] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum

/-! ### 2. Exporting a movable witness from a terminal leaf `H` in `PhaseState` -/

/-- Export a movable vertex `m ∈ movable G (V \ D) c A H` along `treePath S t`:
returns a new coloring `c1` on `V \ D` where `H` loses `m` (size `s - 1`) and every other
class in `A` (including `S`) has size `s`. -/
def exportFromTerminal (U : Finset (Fin n)) (c : Fin n → Fin r) (A : Finset (Fin r))
    (S : Fin r) (t : Tree r) (H : Fin r) (m : Fin n) : Option (Fin n → Fin r) :=
  match (A.sort (· ≤ ·)).find? (fun j => decide (j ≠ H ∧ ∀ y ∈ colorClassOn U c j, ¬ G.Adj m y)) with
  | none => none
  | some j =>
    let p := treePath S t (t.rank j) j
    let c1 := applyMovePath G U c p
    some (Function.update c1 m j)

set_option maxHeartbeats 1200000 in
theorem exportFromTerminal_spec {V D : Finset (Fin n)} {A : Finset (Fin r)} {S H : Fin r}
    {c : Fin n → Fin r} {t : Tree r} {m : Fin n}
    (st : PhaseState G V A S b s c D)
    (ht : Valid A S (AccessTree.edge G (V \ D) c) t)
    (hH : H ∈ A.erase S) (hHleaf : H ∉ internal A S t)
    (hm : m ∈ movable G (V \ D) c A H) :
    ∃ c1, exportFromTerminal G (V \ D) c A S t H m = some c1 ∧
      IsProperOn G (V \ D) r c1 ∧
      (∀ x ∈ V \ D, c1 x ∈ A) ∧
      colorClassOn (V \ D) c1 H = (colorClassOn (V \ D) c H).erase m ∧
      (colorClassOn (V \ D) c1 H).card + 1 = s ∧
      ∀ k ∈ A.erase H, (colorClassOn (V \ D) c1 k).card = s := by
  set U := V \ D
  obtain ⟨hmH, j0, hj0A, hj0ne, hj0miss⟩ := mem_filter.mp hm
  have hmU : m ∈ U := (mem_filter.mp hmH).1
  have hmc : c m = H := (mem_filter.mp hmH).2
  have hHS : H ≠ S := (mem_erase.mp hH).1
  have hfind : ∃ j, (A.sort (· ≤ ·)).find? (fun j =>
      decide (j ≠ H ∧ ∀ y ∈ colorClassOn U c j, ¬ G.Adj m y)) = some j := by
    cases hf : (A.sort (· ≤ ·)).find? (fun j =>
        decide (j ≠ H ∧ ∀ y ∈ colorClassOn U c j, ¬ G.Adj m y)) with
    | some j => exact ⟨j, rfl⟩
    | none =>
      exfalso
      exact List.find?_eq_none.mp hf j0 ((mem_sort _).mpr hj0A) (decide_eq_true ⟨hj0ne, hj0miss⟩)
  obtain ⟨j, hjfind⟩ := hfind
  have hjA : j ∈ A := (mem_sort _).mp (List.mem_of_find?_eq_some hjfind)
  obtain ⟨hjH, hjmiss⟩ := of_decide_eq_true (by simpa using List.find?_some hjfind)
  set p := treePath S t (t.rank j) j
  obtain ⟨hpnd, ⟨hplen, hp0, hplast⟩, hpmp, hpA, hpint⟩ := treePath_spec G ht (t.rank j) j hjA le_rfl
  have hHnotp : H ∉ p := fun hmem => (hpint H hmem).elim (fun e => hjH e.symm) hHleaf
  set c0 := applyMovePath G U c p
  obtain ⟨hc0prop, hc0same, hc0chg⟩ := applyMovePath_spec G st.proper hpmp hplen
  have hwit : ∀ (q : List (Fin r)), ∀ a ∈ movePathWitnesses G U c q, c a.1 ∈ q ∧ a.2 ∈ q.tail := by
    intro q; induction q with
    | nil => intro a ha; cases ha
    | cons u tl ih =>
      cases tl with
      | nil => intro a ha; cases ha
      | cons v vs =>
        intro a ha; unfold movePathWitnesses at ha
        cases hf : findMoveWitness G U c u v with
        | none => rw [hf] at ha; cases ha
        | some w =>
          rw [hf] at ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · have hws := findMoveWitness_spec G U c u v; rw [hf] at hws
            exact ⟨(mem_filter.mp hws.2.1).2 ▸ List.mem_cons_self, List.mem_cons_self⟩
          · obtain ⟨h1, h2⟩ := ih a ha'
            exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem v h2⟩
  have hupd : ∀ (ws : List (Fin n × Fin r)) (x : Fin n),
      applyUpdates c ws x ≠ c x → ∃ a ∈ ws, a.1 = x ∧ applyUpdates c ws x = a.2 := by
    intro ws x; induction ws with
    | nil => intro h; exact (h rfl).elim
    | cons a as ih =>
      intro hne; unfold applyUpdates at hne ⊢
      by_cases hxa : x = a.1
      · subst x; rw [Function.update_self]; exact ⟨a, List.mem_cons_self, rfl, rfl⟩
      · rw [Function.update_of_ne hxa] at hne ⊢
        obtain ⟨y, hy, hy1, hy2⟩ := ih hne
        exact ⟨y, List.mem_cons_of_mem a hy, hy1, hy2⟩
  have hc0A : ∀ x ∈ U, c0 x ∈ A := fun x hx => by
    by_cases h1 : c0 x = c x
    · exact h1 ▸ st.colA x hx
    · obtain ⟨a, ha, _, ha2⟩ := hupd (movePathWitnesses G U c p) x h1
      rw [show c0 x = a.2 from ha2]
      exact hpA a.2 (List.mem_of_mem_tail (hwit p a ha).2)
  have hHsame : colorClassOn U c0 H = colorClassOn U c H := by
    ext x; simp only [colorClassOn, mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h1 : c0 x = c x
    · rw [h1]
    · obtain ⟨a, ha, rfl, ha2⟩ := hupd (movePathWitnesses G U c p) x h1
      have hcxH : c a.1 ≠ H := fun e => hHnotp (e ▸ (hwit p a ha).1)
      have hc0H : c0 a.1 ≠ H := fun e => hHnotp ((ha2.symm.trans e) ▸ List.mem_of_mem_tail (hwit p a ha).2)
      exact iff_of_false hc0H hcxH
  have hjsub : colorClassOn U c0 j ⊆ colorClassOn U c j := by
    intro x hx; obtain ⟨hxU, hc0j⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxU, ?_⟩
    by_cases h1 : c0 x = c x
    · exact h1.symm.trans hc0j
    · exfalso
      obtain ⟨a, ha, _, ha2⟩ := hupd (movePathWitnesses G U c p) x h1
      have hmt : j ∈ p.tail := (ha2.symm.trans hc0j) ▸ (hwit p a ha).2
      have hplen' : 1 ≤ p.length := hplen
      have hp0' : p[0]'(by omega) = j := hp0
      have hpnd' : p.Nodup := hpnd
      have hpne : p ≠ [] := by intro h; rw [h] at hplen'; simp at hplen'
      obtain ⟨u, us, hpeq⟩ := List.exists_cons_of_ne_nil hpne
      have hu : u = j := (show (u :: us)[0] = p[0]'(by omega) by simp [hpeq]).trans hp0'
      rw [hpeq, hu] at hpnd' hmt
      exact (List.nodup_cons.mp hpnd').1 hmt
  have hc0m : c0 m = H := (mem_filter.mp (show m ∈ colorClassOn U c0 H by rwa [hHsame])).2
  set c1 := Function.update c0 m j
  have hHeq : colorClassOn U c1 H = (colorClassOn U c H).erase m := by
    rw [← hHsame]; ext x; simp only [colorClassOn, mem_filter, mem_erase, c1]
    by_cases hxm : x = m
    · subst x; simp [hjH]
    · simp [hxm]
  refine ⟨c1, by unfold exportFromTerminal; rw [hjfind], ?_, ?_, hHeq, ?_, ?_⟩
  · intro u hu v hv huv; unfold c1
    by_cases hum : u = m
    · subst u; have hvm : v ≠ m := (G.ne_of_adj huv).symm
      rw [Function.update_self, Function.update_of_ne hvm]
      intro e; exact hjmiss v (hjsub (mem_filter.mpr ⟨hv, e.symm⟩)) huv
    · by_cases hvm : v = m
      · subst v; rw [Function.update_of_ne hum, Function.update_self]
        intro e; exact hjmiss u (hjsub (mem_filter.mpr ⟨hu, e⟩)) huv.symm
      · rw [Function.update_of_ne hum, Function.update_of_ne hvm]
        exact hc0prop u hu v hv huv
  · intro x hx; unfold c1
    by_cases hxm : x = m
    · subst x; rw [Function.update_self]; exact hjA
    · rw [Function.update_of_ne hxm]; exact hc0A x hx
  · rw [hHeq, card_erase_of_mem hmH, st.full H hH]
    have hpos : 1 ≤ (colorClassOn U c H).card := card_pos.mpr ⟨m, hmH⟩
    have hfullH : (colorClassOn U c H).card = s := st.full H hH; omega
  · intro k hk
    obtain ⟨hkH, hkA⟩ := mem_erase.mp hk
    have hk_eq : colorClassOn U c1 k = if k = j then insert m (colorClassOn U c0 j) else colorClassOn U c0 k := by
      ext x; by_cases hkj : k = j
      · subst k; rw [ite_eq_left rfl]; simp only [colorClassOn, mem_filter, mem_insert, c1]
        by_cases hxm : x = m
        · subst x; simp [hmU]
        · simp [hxm]
      · rw [ite_eq_right hkj]; simp only [colorClassOn, mem_filter, c1]
        by_cases hxm : x = m
        · subst x; simp [Function.update_self, Ne.symm hkj, hc0m, Ne.symm hkH]
        · simp [Function.update_of_ne hxm]
    rw [hk_eq]
    have hplen' : 1 ≤ p.length := hplen
    have hp0' : p[0]'(by omega) = j := hp0
    have hplast' : p[p.length - 1]'(by omega) = S := hplast
    by_cases hp2 : 2 ≤ p.length
    · obtain ⟨_, hdec, hinc, hrest⟩ := hc0chg hp2
      change (colorClassOn U c0 (p[0]'(by omega))).card + 1 = (colorClassOn U c (p[0]'(by omega))).card at hdec
      change (colorClassOn U c0 (p[p.length - 1]'(by omega))).card = (colorClassOn U c (p[p.length - 1]'(by omega))).card + 1 at hinc
      change ∀ k', k' ≠ p[0]'(by omega) → k' ≠ p[p.length - 1]'(by omega) →
        (colorClassOn U c0 k').card = (colorClassOn U c k').card at hrest
      rw [hp0'] at hdec hrest; rw [hplast'] at hinc hrest
      by_cases hkj : k = j
      · subst k; rw [ite_eq_left rfl]
        have hmnotj : m ∉ colorClassOn U c0 j := fun h => Ne.symm hjH (hc0m.symm.trans (mem_filter.mp h).2)
        rw [card_insert_of_notMem hmnotj]
        have hjS : j ≠ S := by
          intro rfl
          have h1 : p.length = 1 := by unfold p treePath; cases t.rank j <;> simp
          omega
        have hfj : (colorClassOn U c j).card = s := st.full j (mem_erase.mpr ⟨hjS, hjA⟩); omega
      · rw [ite_eq_right hkj]
        by_cases hkS : k = S
        · subst k; have hsS : (colorClassOn U c S).card + 1 = s := st.short; omega
        · rw [hrest k hkj hkS]; exact st.full k (mem_erase.mpr ⟨hkS, hkA⟩)
    · have hp1 : p.length = 1 := by omega
      have hjS : j = S := by
        have e : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
        rw [hp0', hplast'] at e; exact e
      have hc0eq : c0 = c := hc0same hp1
      rw [hc0eq]
      by_cases hkj : k = j
      · subst k; rw [ite_eq_left rfl]
        have hmnotj : m ∉ colorClassOn U c j := fun h => Ne.symm hjH (hmc.symm.trans (mem_filter.mp h).2)
        rw [card_insert_of_notMem hmnotj, hjS]; exact st.short
      · rw [ite_eq_right hkj]
        exact st.full k (mem_erase.mpr ⟨fun e => hkj (e.trans hjS.symm), hkA⟩)

/-! ### 3. Lemma 9.3 (`lem:exchange`): Solo exchange -/

/-- Test Lemma 9.3 exits for a deletable solo `v ∈ D` with unique `H`-neighbor `p`:
1. If `p` is movable in `H`, export `p`, put `v` in `H`, and balance `D.erase v` → `.equal`.
2. If another solo `w ∈ D.erase v` at `p` misses `v`, balance `D.erase v`, put `v` in `H`:
   - If `p` misses some balanced class `j`, put `p` in `j` → `.wider`.
   - Else swap `p` with `w` and put `{v, w}` in `H` (exporting a witness of `H` if `H ≠ S`) → `.equal`.
3. Otherwise return `none` (`bal` is NEVER called!). -/
def soloExchange (V D : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S H : Fin r) (t : Tree r) (c : Fin n → Fin r) (v p : Fin n)
    (bal : Unit → (Fin n → Fin b) × Option FixedSchedule.CallTree) :
    Option (PhaseExit n r × Option FixedSchedule.CallTree) :=
  let U := V \ D
  if p ∈ movable G U c A H then
    match exportFromTerminal G U c A S t H p with
    | none => none
    | some c1 =>
      let res := bal ()
      let c2 := Function.update c1 v H
      some (.equal (mergeColor (D.erase v) A hB c2 res.1), res.2)
  else
    let TH := colorClassOn U c H
    match ((D.erase v).sort (· ≤ ·)).find? (fun w =>
        decide (nbrsIn G TH w = {p} ∧ ¬ G.Adj v w)) with
    | none => none
    | some w =>
      let res := bal ()
      let g := res.1
      match (List.finRange b).find? (fun j =>
          decide (∀ x ∈ colorClassOn (D.erase v) g j, ¬ G.Adj p x)) with
      | some j =>
        let c2 := Function.update c v H
        let f0 := mergeColor (D.erase v) A hB c2 g
        let f := Function.update f0 p (inaccEmb A hB j)
        some (.wider f S (inaccEmb A hB j), res.2)
      | none =>
        let g' := Function.update g p (g w)
        if H = S then
          let c2 := Function.update (Function.update c v H) w H
          some (.equal (mergeColor (insert p ((D.erase v).erase w)) A hB c2 g'), res.2)
        else
          match ((movable G U c A H).sort (· ≤ ·)).head? with
          | none => none
          | some mH =>
            match exportFromTerminal G U c A S t H mH with
            | none => none
            | some c1 =>
              let c2 := Function.update (Function.update c1 v H) w H
              some (.equal (mergeColor (insert p ((D.erase v).erase w)) A hB c2 g'), res.2)

/-- Helper: valid access tree `t` on `A` rooted at `S` in `V` implies `A ⊆ accessibleClasses`. -/
lemma acc_subset_of_valid_tree {V : Finset (Fin n)} {A : Finset (Fin r)} {S : Fin r}
    {f : Fin n → Fin r} {t : Tree r} (ht : Valid A S (AccessTree.edge G V f) t) :
    A ⊆ accessibleClasses G V r f S := by
  have hacc := accessibleClasses_spec G V r f S
  suffices ∀ m k, k ∈ A → t.rank k ≤ m → k ∈ accessibleClasses G V r f S from
    fun k hk => this (t.rank k) k hk le_rfl
  intro m; induction m with
  | zero =>
    intro k hk hrk
    by_cases hkS : k = S
    · exact hkS ▸ hacc.1
    · have := (ht.2 k (mem_erase.mpr ⟨hkS, hk⟩)).2.2; omega
  | succ m ih =>
    intro k hk hrk
    by_cases hkS : k = S
    · exact hkS ▸ hacc.1
    · obtain ⟨hpA, hpedge, hprk⟩ := ht.2 k (mem_erase.mpr ⟨hkS, hk⟩)
      have hpAcc := ih (t.parent k) hpA (by omega)
      by_contra hkNot
      obtain ⟨u, _, hu, hmiss⟩ := (AccessTree.edge_iff G V f k (t.parent k)).mp hpedge
      obtain ⟨w, hw, huw⟩ := hacc.2.1 k hkNot (t.parent k) hpAcc u hu
      exact hmiss w hw huw

set_option maxHeartbeats 2400000 in
/-- Full specification of Lemma 9.3 (`lem:exchange`). -/
theorem soloExchange_spec {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S H : Fin r} {t : Tree r} {c : Fin n → Fin r} {v p : Fin n}
    {bal : Unit → (Fin n → Fin b) × Option FixedSchedule.CallTree}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hTerm : (A = {S} ∧ H = S) ∨ (H ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D) c) t ∧ H ∉ internal A S t))
    (hvD : v ∈ D) (hpH : p ∈ colorClassOn (V \ D) c H)
    (hsolo : nbrsIn G (colorClassOn (V \ D) c H) v = {p})
    (hbal : IsEqualOn G (D.erase v) b (bal ()).1 ∧ OracleTreeOk b D.card s (bal ()).2) :
    (∀ ex ot, soloExchange G V D A hB S H t c v p bal = some (ex, ot) →
      ex.Valid G V A s ∧ OracleTreeOk b D.card s ot) ∧
    (soloExchange G V D A hB S H t c v p bal = none →
      p ∉ movable G (V \ D) c A H ∧
      (∀ w ∈ D.erase v, nbrsIn G (colorClassOn (V \ D) c H) w = {p} → G.Adj v w) ∧
      let D' := insert p (D.erase v)
      let c' := Function.update c v H
      PhaseState G V A S b s c' D' ∧
      (∀ k ∈ A.erase H, colorClassOn (V \ D') c' k = colorClassOn (V \ D) c k) ∧
      colorClassOn (V \ D') c' H = insert v ((colorClassOn (V \ D) c H).erase p) ∧
      (∀ m ∈ movable G (V \ D) c A H, m ∈ movable G (V \ D') c' A H) ∧
      (H ∈ A.erase S → Valid A S (AccessTree.edge G (V \ D) c) t → H ∉ internal A S t →
        Valid A S (AccessTree.edge G (V \ D') c') t)) := by
  set U := V \ D
  have hHA : H ∈ A := hTerm.elim (fun ⟨h1, h2⟩ => by rw [h1, h2]; exact mem_singleton_self S)
    (fun h => (mem_erase.mp h.1).2)
  have hpU : p ∈ U := (mem_filter.mp hpH).1
  have hpV : p ∈ V := sdiff_subset hpU
  have hpnotD : p ∉ D := (mem_sdiff.mp hpU).2
  have hpc : c p = H := (mem_filter.mp hpH).2
  have hvV : v ∈ V := st.sub hvD
  have hvp_adj : G.Adj v p := ((mem_nbrsIn G).mp (hsolo.symm ▸ mem_singleton_self p)).2
  have hvp_ne : v ≠ p := G.ne_of_adj hvp_adj
  have hvmissH : ∀ x ∈ (colorClassOn U c H).erase p, ¬ G.Adj v x := by
    intro x hx hvx
    obtain ⟨hxp, hxH⟩ := mem_erase.mp hx
    have : x ∈ nbrsIn G (colorClassOn U c H) v := (mem_nbrsIn G).mpr ⟨hxH, hvx⟩
    rw [hsolo] at this; exact hxp (mem_singleton.mp this)
  have hDercard : (D.erase v).card = b * s := by rw [card_erase_of_mem hvD, st.dcard]; omega
  have hbal_card : ∀ j : Fin b, (colorClassOn (D.erase v) (bal ()).1 j).card = s :=
    equal_class_card G (by have := st.hb; omega) hDercard hbal.1
  have hDsub : D.erase v ⊆ V := Subset.trans (erase_subset v D) st.sub
  have hVD_er : V \ D.erase v = insert v U := by
    ext x; simp only [mem_sdiff, mem_erase, mem_insert, U]
    by_cases hxv : x = v
    · subst x; simp [hvV]
    · simp [hxv]
  -- Helper for coloring classes after placing `v` into `H` in any `c1` whose `H`-class is `TH.erase p`
  unfold soloExchange
  dsimp only
  by_cases hpmov : p ∈ movable G U c A H
  · rw [ite_eq_left hpmov]
    -- Since p is movable, A cannot be {S}
    have hHterm : H ∈ A.erase S ∧ Valid A S (AccessTree.edge G U c) t ∧ H ∉ internal A S t := by
      rcases hTerm with ⟨hAS, hHS⟩ | h2
      · exfalso
        obtain ⟨_, k, hkA, hkH, _⟩ := mem_filter.mp hpmov
        rw [hAS] at hkA; exact hkH ((mem_singleton.mp hkA).trans hHS.symm)
      · exact h2
    obtain ⟨c1, hc1eq, hc1prop, hc1A, hc1H, hc1Hcard, hc1rest⟩ :=
      exportFromTerminal_spec G st hHterm.2.1 hHterm.1 hHterm.2.2 hpmov
    rw [hc1eq]; dsimp only
    refine ⟨fun ex calls hex => ?_, fun h => by cases h⟩
    cases hex
    refine ⟨?_, hbal.2⟩
    set c2 := Function.update c1 v H
    have hc2A : ∀ x ∈ V \ D.erase v, c2 x ∈ A := by
      intro x hx; rw [hVD_er] at hx
      by_cases hxv : x = v
      · subst x; simp [c2, hHA]
      · simp only [c2, Function.update_of_ne hxv]; exact hc1A x ((mem_insert.mp hx).resolve_left hxv)
    have hc2prop : IsProperOn G (V \ D.erase v) r c2 := by
      intro x hx y hy hxy
      rw [hVD_er] at hx hy
      by_cases hxv : x = v
      · subst x
        have hyv : y ≠ v := (G.ne_of_adj hxy).symm
        have hyU : y ∈ U := (mem_insert.mp hy).resolve_left hyv
        simp only [c2, Function.update_self, Function.update_of_ne hyv]
        intro e
        have hyH : y ∈ (colorClassOn U c H).erase p := hc1H ▸ mem_filter.mpr ⟨hyU, e.symm⟩
        exact hvmissH y hyH hxy
      · by_cases hyv : y = v
        · subst y
          have hxU : x ∈ U := (mem_insert.mp hx).resolve_left hxv
          simp only [c2, Function.update_of_ne hxv, Function.update_self]
          intro e
          have hxH : x ∈ (colorClassOn U c H).erase p := hc1H ▸ mem_filter.mpr ⟨hxU, e⟩
          exact hvmissH x hxH hxy.symm
        · simp only [c2, Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc1prop x ((mem_insert.mp hx).resolve_left hxv) y ((mem_insert.mp hy).resolve_left hyv) hxy
    have hm := mergeColor_spec G (hB := hB) hDsub hc2A hc2prop hbal.1.1
    refine ⟨hm.1, ?_⟩
    have hcard_all : ∀ k : Fin r, (colorClassOn V (mergeColor (D.erase v) A hB c2 (bal ()).1) k).card = s := by
      intro k
      by_cases hkA : k ∈ A
      · rw [hm.2.1 k hkA, hVD_er]
        by_cases hkH : k = H
        · subst k
          have heq : colorClassOn (insert v U) c2 H = insert v (colorClassOn U c1 H) := by
            ext x; simp only [colorClassOn, mem_filter, mem_insert, c2]
            by_cases hxv : x = v
            · subst x; simp
            · simp [hxv]
          have hvnotU : v ∉ colorClassOn U c1 H := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hvD
          rw [heq, card_insert_of_notMem hvnotU, hc1Hcard]
        · have heq : colorClassOn (insert v U) c2 k = colorClassOn U c1 k := by
            ext x; simp only [colorClassOn, mem_filter, mem_insert, c2]
            by_cases hxv : x = v
            · subst x; simp [Function.update_self, Ne.symm hkH, show v ∉ U from fun h => (mem_sdiff.mp h).2 hvD]
            · simp [hxv]
          rw [heq]; exact hc1rest k (mem_erase.mpr ⟨hkH, hkA⟩)
      · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB hkA
        rw [hm.2.2 j, hbal_card j]
    intro i j; rw [hcard_all i, hcard_all j]
  · rw [ite_eq_right hpmov]
    cases hwfind : ((D.erase v).sort (· ≤ ·)).find? (fun w =>
        decide (nbrsIn G (colorClassOn U c H) w = {p} ∧ ¬ G.Adj v w)) with
    | none =>
      dsimp only
      refine ⟨(fun _ _ h => by cases h), fun _ => ?_⟩
      have hnow : ∀ w ∈ D.erase v, nbrsIn G (colorClassOn U c H) w = {p} → G.Adj v w := by
        intro w hw hws
        by_contra hno
        exact List.find?_eq_none.mp hwfind w ((mem_sort _).mpr hw) (decide_eq_true ⟨hws, hno⟩)
      set D' := insert p (D.erase v)
      set c' := Function.update c v H
      have hVD' : V \ D' = insert v (U.erase p) := by
        ext x; simp only [mem_sdiff, D', mem_insert, mem_erase, U]
        by_cases hxv : x = v
        · subst x; simp [hvV, hvp_ne]
        · by_cases hxp : x = p
          · subst x; simp [hvp_ne.symm]
          · simp [hxv, hxp]
      have hclass_other : ∀ k ∈ A.erase H, colorClassOn (V \ D') c' k = colorClassOn U c k := by
        intro k hk
        obtain ⟨hkH, _⟩ := mem_erase.mp hk
        rw [hVD']; ext x; simp only [colorClassOn, mem_filter, mem_insert, mem_erase, c']
        by_cases hxv : x = v
        · subst x; simp [Function.update_self, Ne.symm hkH, show v ∉ U from fun h => (mem_sdiff.mp h).2 hvD]
        · by_cases hxp : x = p
          · subst x; simp [Function.update_of_ne hxv, hpc, Ne.symm hkH]
          · simp [hxv, hxp]
      have hclass_H : colorClassOn (V \ D') c' H = insert v ((colorClassOn U c H).erase p) := by
        rw [hVD']; ext x; simp only [colorClassOn, mem_filter, mem_insert, mem_erase, c']
        by_cases hxv : x = v
        · subst x; simp
        · by_cases hxp : x = p
          · subst x; simp [hxv]
          · simp [hxv, hxp]
      have hHcard' : (colorClassOn (V \ D') c' H).card = (colorClassOn U c H).card := by
        have hvnotEr : v ∉ (colorClassOn U c H).erase p := fun h => (mem_sdiff.mp (mem_filter.mp (mem_of_mem_erase h)).1).2 hvD
        rw [hclass_H, card_insert_of_notMem hvnotEr, card_erase_of_mem hpH]
        have hpos : 1 ≤ (colorClassOn U c H).card := card_pos.mpr ⟨p, hpH⟩
        omega
      have hst' : PhaseState G V A S b s c' D' := by
        refine ⟨insert_subset hpV hDsub, ?_, st.hSA, st.hAb, st.hb, ?_, ?_, ?_, ?_, ?_⟩
        · have hpnotEr : p ∉ D.erase v := fun h => hpnotD (mem_of_mem_erase h)
          rw [card_insert_of_notMem hpnotEr, hDercard]
        · intro x hx; rw [hVD'] at hx
          by_cases hxv : x = v
          · subst x; simp [c', hHA]
          · simp only [c', Function.update_of_ne hxv]
            exact st.colA x (mem_of_mem_erase ((mem_insert.mp hx).resolve_left hxv))
        · intro x hx y hy hxy; rw [hVD'] at hx hy
          by_cases hxv : x = v
          · subst x; have hyv : y ≠ v := (G.ne_of_adj hxy).symm
            have hyUer : y ∈ U.erase p := (mem_insert.mp hy).resolve_left hyv
            simp only [c', Function.update_self, Function.update_of_ne hyv]
            intro e
            exact hvmissH y (mem_erase.mpr ⟨(mem_erase.mp hyUer).1, mem_filter.mpr ⟨(mem_erase.mp hyUer).2, e.symm⟩⟩) hxy
          · by_cases hyv : y = v
            · subst y; have hxUer : x ∈ U.erase p := (mem_insert.mp hx).resolve_left hxv
              simp only [c', Function.update_of_ne hxv, Function.update_self]
              intro e
              exact hvmissH x (mem_erase.mpr ⟨(mem_erase.mp hxUer).1, mem_filter.mpr ⟨(mem_erase.mp hxUer).2, e⟩⟩) hxy.symm
            · simp only [c', Function.update_of_ne hxv, Function.update_of_ne hyv]
              exact st.proper x (mem_of_mem_erase ((mem_insert.mp hx).resolve_left hxv))
                y (mem_of_mem_erase ((mem_insert.mp hy).resolve_left hyv)) hxy
        · by_cases hHS : H = S
          · subst hHS; rw [hHcard']; exact st.short
          · rw [hclass_other S (mem_erase.mpr ⟨Ne.symm hHS, st.hSA⟩)]; exact st.short
        · intro k hk
          by_cases hkH : k = H
          · subst k; rw [hHcard']; exact st.full H hk
          · rw [hclass_other k (mem_erase.mpr ⟨hkH, (mem_erase.mp hk).2⟩)]; exact st.full k hk
        · intro y hy k hk
          rcases mem_insert.mp hy with rfl | hyDer
          · -- y = p: meets v ∈ H' AND meets every other k ∈ A.erase H since p was immovable!
            by_cases hkH : k = H
            · subst k
              exact ⟨v, hclass_H ▸ mem_insert_self v _, hvp_adj.symm⟩
            · rw [hclass_other k (mem_erase.mpr ⟨hkH, hk⟩)]
              by_contra hno; push Not at hno
              exact hpmov (mem_filter.mpr ⟨hpH, k, hk, hkH, hno⟩)
          · -- y ∈ D.erase v: meets all other k ∈ A.erase H as before; for H, either saw x ≠ p or was solo at p ⇒ sees v!
            by_cases hkH : k = H
            · subst k
              by_cases hexOther : ∃ x ∈ (colorClassOn U c H).erase p, G.Adj y x
              · obtain ⟨x, hx, hyx⟩ := hexOther
                exact ⟨x, hclass_H ▸ mem_insert_of_mem hx, hyx⟩
              · push Not at hexOther
                have hysolo : nbrsIn G (colorClassOn U c H) y = {p} := by
                  obtain ⟨x0, hx0, hyx0⟩ := st.contacts y (mem_of_mem_erase hyDer) H hHA
                  have hx0p : x0 = p := by
                    by_contra hne; exact hexOther x0 (mem_erase.mpr ⟨hne, hx0⟩) hyx0
                  ext z; simp only [mem_nbrsIn, mem_singleton]
                  exact ⟨fun ⟨hzH, hyz⟩ => by by_contra hzp; exact hexOther z (mem_erase.mpr ⟨hzp, hzH⟩) hyz,
                    fun e => e ▸ ⟨hx0p ▸ hx0, hx0p ▸ hyx0⟩⟩
                exact ⟨v, hclass_H ▸ mem_insert_self v _, (hnow y hyDer hysolo).symm⟩
            · rw [hclass_other k (mem_erase.mpr ⟨hkH, hk⟩)]
              exact st.contacts y (mem_of_mem_erase hyDer) k hk
      refine ⟨hpmov, hnow, hst', hclass_other, hclass_H, ?_, ?_⟩
      · intro m hm
        obtain ⟨hmH, k, hkA, hkH, hmiss⟩ := mem_filter.mp hm
        have hmp : m ≠ p := fun e => hpmov (e ▸ hm)
        exact mem_filter.mpr ⟨hclass_H ▸ mem_insert_of_mem (mem_erase.mpr ⟨hmp, hmH⟩),
          k, hkA, hkH, fun y hy => hmiss y (hclass_other k (mem_erase.mpr ⟨hkH, hkA⟩) ▸ hy)⟩
      · intro _ ht hHleaf
        refine ⟨ht.1, fun z hz => ?_⟩
        obtain ⟨hpA, hpedge, hprk⟩ := ht.2 z hz
        have hpneH : t.parent z ≠ H := fun e => hHleaf (mem_image.mpr ⟨z, hz, e⟩)
        refine ⟨hpA, ?_, hprk⟩
        apply (AccessTree.edge_iff G (V \ D') c' z (t.parent z)).mpr
        obtain ⟨u, hne, huz, humiss⟩ := (AccessTree.edge_iff G U c z (t.parent z)).mp hpedge
        have huz' : u ∈ colorClassOn (V \ D') c' z := by
          by_cases hzH : z = H
          · subst z
            have humov : u ∈ movable G U c A H := mem_filter.mpr ⟨huz, t.parent H, hpA, hne.symm, humiss⟩
            exact hclass_H ▸ mem_insert_of_mem (mem_erase.mpr ⟨fun e => hpmov (e ▸ humov), huz⟩)
          · rw [hclass_other z (mem_erase.mpr ⟨hzH, (mem_erase.mp hz).2⟩)]; exact huz
        exact ⟨u, hne, huz', fun y hy => humiss y (hclass_other (t.parent z) (mem_erase.mpr ⟨hpneH, hpA⟩) ▸ hy)⟩
    | some w =>
      dsimp only
      have hwDer : w ∈ D.erase v := (mem_sort _).mp (List.mem_of_find?_eq_some hwfind)
      obtain ⟨hwsolo, hvw_no⟩ := of_decide_eq_true (by simpa using List.find?_some hwfind)
      have hwD : w ∈ D := mem_of_mem_erase hwDer
      have hwV : w ∈ V := st.sub hwD
      have hwp_adj : G.Adj w p := ((mem_nbrsIn G).mp (hwsolo.symm ▸ mem_singleton_self p)).2
      have hwmissH : ∀ x ∈ (colorClassOn U c H).erase p, ¬ G.Adj w x := by
        intro x hx hwx
        obtain ⟨hxp, hxH⟩ := mem_erase.mp hx
        have : x ∈ nbrsIn G (colorClassOn U c H) w := (mem_nbrsIn G).mpr ⟨hxH, hwx⟩
        rw [hwsolo] at this; exact hxp (mem_singleton.mp this)
      set g := (bal ()).1
      cases hjfind : (List.finRange b).find? (fun j =>
          decide (∀ x ∈ colorClassOn (D.erase v) g j, ¬ G.Adj p x)) with
      | some j =>
        dsimp only
        refine ⟨fun ex calls hex => ?_, fun h => by cases h⟩
        cases hex
        refine ⟨?_, hbal.2⟩
        have hjmiss : ∀ x ∈ colorClassOn (D.erase v) g j, ¬ G.Adj p x :=
          of_decide_eq_true (by simpa using List.find?_some hjfind)
        set L' := inaccEmb A hB j
        set D' := insert p (D.erase v)
        set c2 := Function.update c v H
        set f0 := mergeColor (D.erase v) A hB c2 g
        set f := Function.update f0 p L'
        have hVD' : V \ D' = insert v (U.erase p) := by
          ext x; simp only [mem_sdiff, D', mem_insert, mem_erase, U]
          by_cases hxv : x = v; subst x; simp [hvV, hvp_ne]
          by_cases hxp : x = p; subst x; simp [hvp_ne.symm]
          simp [hxv, hxp]
        have hf_eq : ∀ x, f x = if x ∈ D.erase v then inaccEmb A hB (g x)
            else if x = p then L' else c2 x := by
          intro x; simp only [f, f0]
          by_cases hxp : x = p
          · subst x
            have hpnotDer : p ∉ D.erase v := fun h => hpnotD (mem_of_mem_erase h)
            simp [hpnotDer]
          · rw [Function.update_of_ne hxp]
            by_cases hxDer : x ∈ D.erase v <;> simp [mergeColor, hxDer, hxp]
        -- Classes of f
        have hclass_other : ∀ k ∈ A.erase H, colorClassOn V f k = colorClassOn U c k := by
          intro k hk; obtain ⟨hkH, hkA⟩ := mem_erase.mp hk
          ext x; simp only [colorClassOn, mem_filter, hf_eq]
          by_cases hxDer : x ∈ D.erase v
          · rw [ite_eq_left hxDer]
            exact iff_of_false (fun h => inaccEmb_not_mem A hB (g x) (h.2 ▸ hkA))
              (fun h => (mem_sdiff.mp h.1).2 (mem_of_mem_erase hxDer))
          · rw [ite_eq_right hxDer]
            by_cases hxp : x = p
            · subst x; rw [ite_eq_left rfl]
              exact iff_of_false (fun h => inaccEmb_not_mem A hB j (show L' ∈ A from h.2 ▸ hkA))
                (fun h => hkH (hpc.symm.trans h.2).symm)
            · rw [ite_eq_right hxp]
              by_cases hxv : x = v
              · subst x; simp [c2, Ne.symm hkH, show v ∉ U from fun h => (mem_sdiff.mp h).2 hvD]
              · have hxnotD : x ∉ D := fun h => hxDer (mem_erase.mpr ⟨hxv, h⟩)
                simp [c2, U, hxnotD, hxv]
        have hclass_H : colorClassOn V f H = insert v ((colorClassOn U c H).erase p) := by
          ext x; simp only [colorClassOn, mem_filter, hf_eq]
          by_cases hxDer : x ∈ D.erase v
          · rw [ite_eq_left hxDer]; simp only [mem_insert, mem_erase, mem_filter]
            exact iff_of_false (fun h => inaccEmb_not_mem A hB (g x) (h.2 ▸ hHA))
              (by rintro (rfl | ⟨_, h⟩); exact (mem_erase.mp hxDer).1 rfl; exact (mem_sdiff.mp h.1).2 (mem_of_mem_erase hxDer))
          · rw [ite_eq_right hxDer]
            by_cases hxp : x = p
            · subst x; rw [ite_eq_left rfl]; simp only [mem_insert, mem_erase, mem_filter]
              exact iff_of_false (fun h => inaccEmb_not_mem A hB j (show L' ∈ A from h.2 ▸ hHA))
                (by rintro (h | ⟨h, _⟩); exact hvp_ne.symm h; exact h rfl)
            · rw [ite_eq_right hxp]; simp only [mem_insert, mem_erase, mem_filter]
              by_cases hxv : x = v
              · subst x; simp [c2, hvV]
              · have hxnotD : x ∉ D := fun h => hxDer (mem_erase.mpr ⟨hxv, h⟩)
                simp [c2, U, hxnotD, hxv, hxp]
        have hclass_B : ∀ j' : Fin b, colorClassOn V f (inaccEmb A hB j') =
            if j' = j then insert p (colorClassOn (D.erase v) g j) else colorClassOn (D.erase v) g j' := by
          intro j'
          ext x; simp only [colorClassOn, mem_filter, hf_eq]
          by_cases hxDer : x ∈ D.erase v
          · rw [ite_eq_left hxDer]
            by_cases hjj : j' = j
            · subst hjj; rw [ite_eq_left rfl]; simp only [mem_insert, mem_filter]
              exact ⟨fun ⟨_, h⟩ => Or.inr ⟨hxDer, (inaccEmb A hB).injective h⟩,
                fun h => h.elim (fun e => (hpnotD (mem_of_mem_erase (e ▸ hxDer))).elim)
                  (fun ⟨_, hg⟩ => ⟨hDsub hxDer, congrArg (inaccEmb A hB) hg⟩)⟩
            · rw [ite_eq_right hjj]; simp only [mem_filter]
              exact ⟨fun ⟨_, h⟩ => ⟨hxDer, (inaccEmb A hB).injective h⟩,
                fun ⟨_, hg⟩ => ⟨hDsub hxDer, congrArg (inaccEmb A hB) hg⟩⟩
          · rw [ite_eq_right hxDer]
            by_cases hxp : x = p
            · subst x; rw [ite_eq_left rfl]
              by_cases hjj : j' = j
              · subst hjj; rw [ite_eq_left rfl]; simp [hpV, L']
              · rw [ite_eq_right hjj]; simp [L', (inaccEmb A hB).injective.eq_iff, Ne.symm hjj,
                  show p ∉ D.erase v from fun h => hpnotD (mem_of_mem_erase h)]
            · rw [ite_eq_right hxp]
              have hnotB : ∀ xV : x ∈ V, c2 x ≠ inaccEmb A hB j' := fun xV e => by
                have hc2xA : c2 x ∈ A := by
                  by_cases hxv : x = v; subst x; simpa [c2] using hHA
                  simp only [c2, Function.update_of_ne hxv]
                  exact st.colA x (mem_sdiff.mpr ⟨xV, fun h => hxDer (mem_erase.mpr ⟨hxv, h⟩)⟩)
                exact inaccEmb_not_mem A hB j' (e ▸ hc2xA)
              by_cases hjj : j' = j
              · subst hjj; rw [ite_eq_left rfl]; simp only [mem_insert, mem_filter]
                exact iff_of_false (fun ⟨xV, h⟩ => hnotB xV h)
                  (by rintro (h | ⟨h, _⟩); exact hxp h; exact hxDer h)
              · rw [ite_eq_right hjj]; simp only [mem_filter]
                exact iff_of_false (fun ⟨xV, h⟩ => hnotB xV h) (fun ⟨h, _⟩ => hxDer h)
        -- Properness of f
        have hfprop : IsProperOn G V r f := by
          intro x hx y hy hxy
          have hmem : ∀ u ∈ V, u ∈ colorClassOn V f (f u) := fun u hu => mem_filter.mpr ⟨hu, rfl⟩
          intro heq
          have hxcol : x ∈ colorClassOn V f (f x) := hmem x hx
          have hycol : y ∈ colorClassOn V f (f x) := heq ▸ hmem y hy
          by_cases hfxA : f x ∈ A
          · by_cases hfxH : f x = H
            · rw [hfxH, hclass_H] at hxcol hycol
              rcases mem_insert.mp hxcol with rfl | hxEr <;> rcases mem_insert.mp hycol with rfl | hyEr
              · exact G.loopless.irrefl _ hxy
              · exact hvmissH y hyEr hxy
              · exact hvmissH x hxEr hxy.symm
              · exact st.proper x (mem_filter.mp (mem_of_mem_erase hxEr)).1
                  y (mem_filter.mp (mem_of_mem_erase hyEr)).1 hxy
                  ((mem_filter.mp (mem_of_mem_erase hxEr)).2.trans (mem_filter.mp (mem_of_mem_erase hyEr)).2.symm)
            · rw [hclass_other (f x) (mem_erase.mpr ⟨hfxH, hfxA⟩)] at hxcol hycol
              exact st.proper x (mem_filter.mp hxcol).1 y (mem_filter.mp hycol).1 hxy
                ((mem_filter.mp hxcol).2.trans (mem_filter.mp hycol).2.symm)
          · obtain ⟨j', hj'⟩ := inaccEmb_surj A hB hfxA
            rw [← hj', hclass_B j'] at hxcol hycol
            by_cases hjj : j' = j
            · subst hjj; rw [ite_eq_left rfl] at hxcol hycol
              rcases mem_insert.mp hxcol with rfl | hxG <;> rcases mem_insert.mp hycol with rfl | hyG
              · exact G.loopless.irrefl _ hxy
              · exact hjmiss y hyG hxy
              · exact hjmiss x hxG hxy.symm
              · exact hbal.1.1 x (mem_filter.mp hxG).1 y (mem_filter.mp hyG).1 hxy
                  ((mem_filter.mp hxG).2.trans (mem_filter.mp hyG).2.symm)
            · rw [ite_eq_right hjj] at hxcol hycol
              exact hbal.1.1 x (mem_filter.mp hxcol).1 y (mem_filter.mp hycol).1 hxy
                ((mem_filter.mp hxcol).2.trans (mem_filter.mp hycol).2.symm)
        have hHcard' : (colorClassOn V f H).card = (colorClassOn U c H).card := by
          have hvnotEr : v ∉ (colorClassOn U c H).erase p := fun h => (mem_sdiff.mp (mem_filter.mp (mem_of_mem_erase h)).1).2 hvD
          rw [hclass_H, card_insert_of_notMem hvnotEr, card_erase_of_mem hpH]
          have hpos : 1 ≤ (colorClassOn U c H).card := card_pos.mpr ⟨p, hpH⟩
          omega
        have hSL' : S ≠ L' := fun e => inaccEmb_not_mem A hB j (show L' ∈ A from e ▸ st.hSA)
        have hnear' : Near G V f s S L' := by
          refine ⟨hfprop, hSL', ?_, ?_, ?_⟩
          · by_cases hHS : H = S
            · subst hHS; rw [hHcard']; exact st.short
            · rw [hclass_other S (mem_erase.mpr ⟨Ne.symm hHS, st.hSA⟩)]; exact st.short
          · rw [show L' = inaccEmb A hB j from rfl, hclass_B j, ite_eq_left rfl]
            have hpnotG : p ∉ colorClassOn (D.erase v) g j := fun h => hpnotD (mem_of_mem_erase (mem_filter.mp h).1)
            rw [card_insert_of_notMem hpnotG, hbal_card j]
          · intro k hkS hkL'
            by_cases hkA : k ∈ A
            · by_cases hkH : k = H
              · subst k; rw [hHcard']; exact st.full H (mem_erase.mpr ⟨hkS, hHA⟩)
              · rw [hclass_other k (mem_erase.mpr ⟨hkH, hkA⟩)]; exact st.full k (mem_erase.mpr ⟨hkS, hkA⟩)
            · obtain ⟨j', rfl⟩ := inaccEmb_surj A hB hkA
              have hjj : j' ≠ j := fun e => hkL' (e ▸ rfl)
              rw [hclass_B j', ite_eq_right hjj, hbal_card j']
        -- Show A ⊆ accessibleClasses G V r f S AND inaccEmb A hB (g w) ∈ accessibleClasses G V r f S!
        have hAsubAcc : A ⊆ accessibleClasses G V r f S := by
          rcases hTerm with ⟨hAS, _⟩ | ⟨_, ht, hHleaf⟩
          · rw [hAS]; exact singleton_subset_iff.mpr (accessibleClasses_spec G V r f S).1
          · apply acc_subset_of_valid_tree G (t := t)
            refine ⟨ht.1, fun z hz => ?_⟩
            obtain ⟨hpA, hpedge, hprk⟩ := ht.2 z hz
            have hpneH : t.parent z ≠ H := fun e => hHleaf (mem_image.mpr ⟨z, hz, e⟩)
            refine ⟨hpA, ?_, hprk⟩
            apply (AccessTree.edge_iff G V f z (t.parent z)).mpr
            obtain ⟨u, hne, huz, humiss⟩ := (AccessTree.edge_iff G U c z (t.parent z)).mp hpedge
            have huz' : u ∈ colorClassOn V f z := by
              by_cases hzH : z = H
              · subst z
                have humov : u ∈ movable G U c A H := mem_filter.mpr ⟨huz, t.parent H, hpA, hne.symm, humiss⟩
                exact hclass_H ▸ mem_insert_of_mem (mem_erase.mpr ⟨fun e => hpmov (e ▸ humov), huz⟩)
              · rw [hclass_other z (mem_erase.mpr ⟨hzH, (mem_erase.mp hz).2⟩)]; exact huz
            exact ⟨u, hne, huz', fun y hy => humiss y (hclass_other (t.parent z) (mem_erase.mpr ⟨hpneH, hpA⟩) ▸ hy)⟩
        have hgwAcc : inaccEmb A hB (g w) ∈ accessibleClasses G V r f S := by
          by_contra hnot
          have hwcol : w ∈ colorClassOn V f (inaccEmb A hB (g w)) := by
            rw [hclass_B (g w)]
            by_cases hjj : g w = j
            · rw [ite_eq_left hjj]; exact mem_insert_of_mem (mem_filter.mpr ⟨hwDer, hjj⟩)
            · rw [ite_eq_right hjj]; exact mem_filter.mpr ⟨hwDer, rfl⟩
          obtain ⟨x, hx, hwx⟩ := (accessibleClasses_spec G V r f S).2.1 _ hnot H (hAsubAcc hHA) w hwcol
          rw [hclass_H] at hx
          rcases mem_insert.mp hx with rfl | hxEr
          · exact hvw_no hwx.symm
          · exact hwmissH x hxEr hwx
        have hlt : A.card < (accessibleClasses G V r f S).card := by
          have hsub : insert (inaccEmb A hB (g w)) A ⊆ accessibleClasses G V r f S :=
            insert_subset hgwAcc hAsubAcc
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (inaccEmb_not_mem A hB (g w))] at hc
          omega
        exact ⟨hnear', hlt⟩
      | none =>
        -- p meets EVERY class j : Fin b of g on D.erase v! Since degIn D p ≤ b + 1 and G.Adj p v,
        -- p sees each class of g EXACTLY ONCE, so w is p's unique neighbor in colorClassOn (D.erase v) g (g w)!
        have hp_meets_all : ∀ j : Fin b, ∃ x ∈ colorClassOn (D.erase v) g j, G.Adj p x := by
          intro j
          by_contra hno; push Not at hno
          exact List.find?_eq_none.mp hjfind j (List.mem_finRange j) (decide_eq_true hno)
        have hp_deg_er : degIn G (D.erase v) p ≤ b := by
          have h1 := st.immov_deg_in_D G hd hHA hpH hpmov
          have hvN : v ∈ nbrsIn G D p := (mem_nbrsIn G).mpr ⟨hvD, hvp_adj.symm⟩
          have heq : nbrsIn G (D.erase v) p = (nbrsIn G D p).erase v := by
            ext x; simp [mem_nbrsIn]; tauto
          unfold degIn at h1 ⊢; rw [heq, card_erase_of_mem hvN]; omega
        have hp_uniq_w : ∀ x ∈ (colorClassOn (D.erase v) g (g w)).erase w, ¬ G.Adj p x := by
          intro x hx hpx
          obtain ⟨hxw, hxG⟩ := mem_erase.mp hx
          have hsub : (univ : Finset (Fin b)).erase (g w) ⊆
              (nbrsIn G ((D.erase v) \ colorClassOn (D.erase v) g (g w)) p).image g := by
            intro j hj
            have hjne : j ≠ g w := (mem_erase.mp hj).1
            obtain ⟨y, hy, hpy⟩ := hp_meets_all j
            obtain ⟨hyDer, hyg⟩ := mem_filter.mp hy
            have hynot : y ∉ colorClassOn (D.erase v) g (g w) := fun h => hjne (hyg.symm.trans (mem_filter.mp h).2)
            exact mem_image.mpr ⟨y, (mem_nbrsIn G).mpr ⟨mem_sdiff.mpr ⟨hyDer, hynot⟩, hpy⟩, hyg⟩
          have h1 : b - 1 ≤ degIn G ((D.erase v) \ colorClassOn (D.erase v) g (g w)) p := by
            have := (card_le_card hsub).trans card_image_le
            rw [card_erase_of_mem (mem_univ (g w)), card_univ, Fintype.card_fin] at this
            exact this
          have h2 : 2 ≤ degIn G (colorClassOn (D.erase v) g (g w)) p := by
            have hpair : ({w, x} : Finset (Fin n)) ⊆ nbrsIn G (colorClassOn (D.erase v) g (g w)) p :=
              insert_subset ((mem_nbrsIn G).mpr ⟨mem_filter.mpr ⟨hwDer, rfl⟩, hwp_adj.symm⟩)
                (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hxG, hpx⟩))
            have := card_le_card hpair; rwa [card_pair hxw.symm] at this
          have h3 := degIn_sdiff G (show colorClassOn (D.erase v) g (g w) ⊆ D.erase v from filter_subset _ _) p
          have hb2 := st.hb
          omega
        set g' := Function.update g p (g w)
        set D'' := insert p ((D.erase v).erase w)
        have hD''sub : D'' ⊆ V := insert_subset hpV (Subset.trans (erase_subset w _) hDsub)
        have hg'eq : IsEqualOn G D'' b g' := by
          have hg'prop : IsProperOn G D'' b g' := by
            intro x hx y hy hxy
            by_cases hxp : x = p
            · subst x
              have hyp : y ≠ p := (G.ne_of_adj hxy).symm
              have hyEr : y ∈ (D.erase v).erase w := (mem_insert.mp hy).resolve_left hyp
              simp only [g', Function.update_self, Function.update_of_ne hyp]
              intro e
              exact hp_uniq_w y (mem_erase.mpr ⟨(mem_erase.mp hyEr).1, mem_filter.mpr ⟨(mem_erase.mp hyEr).2, e.symm⟩⟩) hxy
            · by_cases hyp : y = p
              · subst y
                have hxEr : x ∈ (D.erase v).erase w := (mem_insert.mp hx).resolve_left hxp
                simp only [g', Function.update_of_ne hxp, Function.update_self]
                intro e
                exact hp_uniq_w x (mem_erase.mpr ⟨(mem_erase.mp hxEr).1, mem_filter.mpr ⟨(mem_erase.mp hxEr).2, e⟩⟩) hxy.symm
              · simp only [g', Function.update_of_ne hxp, Function.update_of_ne hyp]
                exact hbal.1.1 x (mem_of_mem_erase ((mem_insert.mp hx).resolve_left hxp))
                  y (mem_of_mem_erase ((mem_insert.mp hy).resolve_left hyp)) hxy
          have hg'card : ∀ j : Fin b, (colorClassOn D'' g' j).card = s := by
            intro j
            by_cases hj : j = g w
            · subst j
              have heq : colorClassOn D'' g' (g w) = insert p ((colorClassOn (D.erase v) g (g w)).erase w) := by
                ext x; simp only [colorClassOn, mem_filter, D'', mem_insert, mem_erase, g']
                by_cases hxp : x = p
                · subst x; simp
                · simp [hxp]; tauto
              have hpnot : p ∉ (colorClassOn (D.erase v) g (g w)).erase w := fun h => hpnotD (mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase h)).1)
              have hwmem : w ∈ colorClassOn (D.erase v) g (g w) := mem_filter.mpr ⟨hwDer, rfl⟩
              rw [heq, card_insert_of_notMem hpnot, card_erase_of_mem hwmem, hbal_card (g w)]
              have hpos : 1 ≤ (colorClassOn (D.erase v) g (g w)).card := card_pos.mpr ⟨w, hwmem⟩
              have := hbal_card (g w); omega
            · have heq : colorClassOn D'' g' j = colorClassOn (D.erase v) g j := by
                ext x; simp only [colorClassOn, mem_filter, D'', mem_insert, mem_erase, g']
                by_cases hxp : x = p
                · subst x; simp [Function.update_self, Ne.symm hj, hpnotD]
                · by_cases hxw : x = w
                  · subst x; simp [hxp, Ne.symm hj]
                  · simp [hxp, hxw]
              rw [heq, hbal_card j]
          exact ⟨hg'prop, fun i j => by rw [hg'card i, hg'card j]⟩
        have hVD'' : V \ D'' = insert w (insert v (U.erase p)) := by
          ext x; simp only [mem_sdiff, D'', mem_insert, mem_erase, U]
          have hwp : w ≠ p := G.ne_of_adj hwp_adj
          have hwv : w ≠ v := (mem_erase.mp hwDer).1
          by_cases hxw : x = w
          · subst x; simp [hwV, hwp, hwv]
          · by_cases hxv : x = v
            · subst x; simp [hvV, hvp_ne, hwv.symm]
            · by_cases hxp : x = p
              · subst x; simp [hvp_ne.symm, hwp.symm]
              · simp [hxw, hxv, hxp]
        have hfinish : ∀ (c1 : Fin n → Fin r),
            IsProperOn G U r c1 → (∀ x ∈ U, c1 x ∈ A) →
            colorClassOn U c1 H ⊆ colorClassOn U c H →
            (colorClassOn U c1 H).card + 1 = s →
            p ∈ colorClassOn U c1 H →
            (∀ k ∈ A.erase H, (colorClassOn U c1 k).card = s) →
            IsEqualOn G V r (mergeColor D'' A hB (Function.update (Function.update c1 v H) w H) g') := by
          intro c1 hc1p hc1A hc1Hsub hc1Hc hpc1 hc1r
          set c2 := Function.update (Function.update c1 v H) w H
          have hvw_ne : v ≠ w := (mem_erase.mp hwDer).1.symm
          have hHsub_er : colorClassOn (U.erase p) c1 H ⊆ (colorClassOn U c H).erase p := fun x hx =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).1, hc1Hsub (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)⟩
          have hc2A : ∀ x ∈ V \ D'', c2 x ∈ A := fun x hx => by
            rw [hVD''] at hx
            by_cases hxw : x = w; subst x; simp [c2, hHA]
            by_cases hxv : x = v; subst x; simp [c2, Function.update_of_ne hvw_ne, hHA]
            simp only [c2, Function.update_of_ne hxw, Function.update_of_ne hxv]
            exact hc1A x (mem_of_mem_erase ((mem_insert.mp ((mem_insert.mp hx).resolve_left hxw)).resolve_left hxv))
          have hc2prop : IsProperOn G (V \ D'') r c2 := by
            intro x hx y hy hxy
            rw [hVD''] at hx hy
            have hv_no : ∀ z ∈ U.erase p, c1 z = H → ¬ G.Adj v z := fun z hz hcz =>
              hvmissH z (hHsub_er (mem_filter.mpr ⟨hz, hcz⟩))
            have hw_no : ∀ z ∈ U.erase p, c1 z = H → ¬ G.Adj w z := fun z hz hcz =>
              hwmissH z (hHsub_er (mem_filter.mpr ⟨hz, hcz⟩))
            by_cases hxw : x = w
            · subst x; have hyw : y ≠ w := (G.ne_of_adj hxy).symm
              by_cases hyv : y = v
              · subst y; exact (hvw_no hxy.symm).elim
              · simp only [c2, Function.update_self, Function.update_of_ne hyw, Function.update_of_ne hyv]
                intro e; exact hw_no y ((mem_insert.mp ((mem_insert.mp hy).resolve_left hyw)).resolve_left hyv) e.symm hxy
            · by_cases hyw : y = w
              · subst y
                by_cases hxv : x = v
                · subst x; exact (hvw_no hxy).elim
                · simp only [c2, Function.update_of_ne hxw, Function.update_of_ne hxv, Function.update_self]
                  intro e; exact hw_no x ((mem_insert.mp ((mem_insert.mp hx).resolve_left hxw)).resolve_left hxv) e hxy.symm
              · by_cases hxv : x = v
                · subst x; have hyv : y ≠ v := (G.ne_of_adj hxy).symm
                  simp only [c2, Function.update_of_ne hxw, Function.update_of_ne hyw, Function.update_self, Function.update_of_ne hyv]
                  intro e; exact hv_no y ((mem_insert.mp ((mem_insert.mp hy).resolve_left hyw)).resolve_left hyv) e.symm hxy
                · by_cases hyv : y = v
                  · subst y
                    simp only [c2, Function.update_of_ne hxw, Function.update_of_ne hyw, Function.update_of_ne hxv, Function.update_self]
                    intro e; exact hv_no x ((mem_insert.mp ((mem_insert.mp hx).resolve_left hxw)).resolve_left hxv) e hxy.symm
                  · simp only [c2, Function.update_of_ne hxw, Function.update_of_ne hyw, Function.update_of_ne hxv, Function.update_of_ne hyv]
                    exact hc1p x (mem_of_mem_erase ((mem_insert.mp ((mem_insert.mp hx).resolve_left hxw)).resolve_left hxv))
                      y (mem_of_mem_erase ((mem_insert.mp ((mem_insert.mp hy).resolve_left hyw)).resolve_left hyv)) hxy
          have hm := mergeColor_spec G (hB := hB) hD''sub hc2A hc2prop hg'eq.1
          have hg'c : ∀ j : Fin b, (colorClassOn D'' g' j).card = s :=
            equal_class_card G (by have := st.hb; omega) (by
              have hpnot : p ∉ (D.erase v).erase w := fun h => hpnotD (mem_of_mem_erase (mem_of_mem_erase h))
              rw [card_insert_of_notMem hpnot, card_erase_of_mem hwDer, hDercard]
              have hpos : 1 ≤ (D.erase v).card := card_pos.mpr ⟨w, hwDer⟩
              omega) hg'eq
          refine ⟨hm.1, ?_⟩
          have hcard_all : ∀ k : Fin r, (colorClassOn V (mergeColor D'' A hB c2 g') k).card = s := by
            intro k
            by_cases hkA : k ∈ A
            · rw [hm.2.1 k hkA, hVD'']
              by_cases hkH : k = H
              · subst k
                have heq : colorClassOn (insert w (insert v (U.erase p))) c2 H =
                    insert w (insert v ((colorClassOn U c1 H).erase p)) := by
                  ext x; simp only [colorClassOn, mem_filter, mem_insert, mem_erase, c2]
                  by_cases hxw : x = w; subst x; simp
                  by_cases hxv : x = v; subst x; simp [Function.update_of_ne hxw]
                  by_cases hxp : x = p; subst x; simp [hxw, hxv]
                  simp [hxw, hxv, hxp]
                have hvnot : v ∉ (colorClassOn U c1 H).erase p := fun h => (mem_sdiff.mp (mem_filter.mp (mem_of_mem_erase h)).1).2 hvD
                have hwnot : w ∉ insert v ((colorClassOn U c1 H).erase p) := by
                  intro h; rcases mem_insert.mp h with h1 | h2
                  · exact hvw_ne h1.symm
                  · exact (mem_sdiff.mp (mem_filter.mp (mem_of_mem_erase h2)).1).2 hwD
                rw [heq, card_insert_of_notMem hwnot, card_insert_of_notMem hvnot, card_erase_of_mem hpc1]
                have hpos : 1 ≤ (colorClassOn U c1 H).card := card_pos.mpr ⟨p, hpc1⟩
                omega
              · have heq : colorClassOn (insert w (insert v (U.erase p))) c2 k = colorClassOn U c1 k := by
                  ext x; simp only [colorClassOn, mem_filter, mem_insert, mem_erase, c2]
                  by_cases hxw : x = w
                  · subst x; simp [Function.update_self, Ne.symm hkH, show w ∉ U from fun h => (mem_sdiff.mp h).2 hwD]
                  · by_cases hxv : x = v
                    · subst x; simp [Function.update_of_ne hxw, Function.update_self, Ne.symm hkH,
                        show v ∉ U from fun h => (mem_sdiff.mp h).2 hvD]
                    · by_cases hxp : x = p
                      · subst x; simp [Function.update_of_ne hxw, Function.update_of_ne hxv,
                          (mem_filter.mp hpc1).2, Ne.symm hkH]
                      · simp [hxw, hxv, hxp]
                rw [heq]; exact hc1r k (mem_erase.mpr ⟨hkH, hkA⟩)
            · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB hkA
              rw [hm.2.2 j, hg'c j]
          intro i j; rw [hcard_all i, hcard_all j]
        by_cases hHS : H = S
        · rw [ite_eq_left hHS]
          refine ⟨fun ex calls hex => ?_, fun h => by cases h⟩
          cases hex
          exact ⟨hfinish c st.proper st.colA Subset.rfl (hHS ▸ st.short) hpH
            (fun k hk => st.full k (hHS ▸ hk)), hbal.2⟩
        · rw [ite_eq_right hHS]
          have hHterm : H ∈ A.erase S ∧ Valid A S (AccessTree.edge G U c) t ∧ H ∉ internal A S t :=
            hTerm.resolve_left fun ⟨_, h2⟩ => hHS h2
          have hmovNe : (movable G U c A H).Nonempty := movable_nonempty_of_valid G hHterm.2.1 hHterm.1
          have hlistNe : (movable G U c A H).sort (· ≤ ·) ≠ [] := by
            intro h; obtain ⟨x, hx⟩ := hmovNe
            have : x ∈ (movable G U c A H).sort (· ≤ ·) := (mem_sort _).mpr hx
            rw [h] at this; cases this
          obtain ⟨mH, tl, hhd⟩ := List.exists_cons_of_ne_nil hlistNe
          rw [hhd]; dsimp only [List.head?]
          have hmH : mH ∈ movable G U c A H := (mem_sort _).mp (hhd ▸ List.mem_cons_self)
          have hmp : mH ≠ p := fun e => hpmov (e ▸ hmH)
          obtain ⟨c1, hc1eq, hc1p, hc1A, hc1H, hc1Hc, hc1r⟩ :=
            exportFromTerminal_spec G st hHterm.2.1 hHterm.1 hHterm.2.2 hmH
          rw [hc1eq]; dsimp only
          refine ⟨fun ex calls hex => ?_, fun h => by cases h⟩
          cases hex
          have hpc1 : p ∈ colorClassOn U c1 H := hc1H ▸ mem_erase.mpr ⟨hmp.symm, hpH⟩
          exact ⟨hfinish c1 hc1p hc1A (hc1H ▸ erase_subset mH _) hc1Hc hpc1 hc1r, hbal.2⟩

end KKMS.FixedChains
