module

public import KKMS.FourOreClean

@[expose] public section

/-!
# Section 8.8 (Part 2): `b = 2` Payer-Graph Cleaning at Four Colors (`KKMS/FourOreCleanTwo.lean`)

Implements and proves completely (self-contained) Lemma 8.7 (`lem:depart`) and
Lemma 8.8 (`lem:epoch`) for `(r, a, b) = (4, 2, 2)` under `Θ ≤ 8, Δ ≤ 5, K_4`-free:
- `TwoAccState4`: `S` (`s - 1`), `X` (`s`) disjoint independent, `X` has a mark missing `S`,
  every payer `u ∈ D = V \ (S ∪ X)` meets both `S` and `X`.
- `star3Comps` (bad `K_{1,3}` components) and odd-cycle hard components in `D`.
- `lem_depart_two_clean`, `lem_depart_two_star`, `lem_depart_two_oddCycle`.
- `markedExitFourA2` and `soloExitFourA2` (including Case 3 for large `c` of degree 5).
- `cleanEpochFourA2` and `cleanAllFourA2`: produces either an equal 4-coloring, a near
  4-coloring with `≥ 3` accessible classes, or a bipartite `D'` with `Δ(D') ≤ 2`.
-/

namespace KKMS.FourOreCleanTwo

open SimpleGraph Finset RepairFour FixedBalance FourOreClean

variable {N : ℕ}

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Two-accessible-class cleaning state for `r = 4, a = 2, b = 2`. -/
def TwoAccState4 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (S X : Finset (Fin N)) : Prop :=
  S ⊆ V ∧ X ⊆ V ∧ Disjoint S X ∧ S.card + 1 = s ∧ X.card = s ∧
  IsIndep G S ∧ IsIndep G X ∧
  (∃ m ∈ X, degIn G S m = 0) ∧
  ∀ u ∈ V \ (S ∪ X), 1 ≤ degIn G S u ∧ 1 ≤ degIn G X u

lemma degIn_split_two (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X : Finset (Fin N)} (hSV : S ⊆ V) (hXV : X ⊆ V) (hDisj : Disjoint S X) (u : Fin N) :
    degIn G V u = degIn G S u + degIn G X u + degIn G (V \ (S ∪ X)) u := by
  have h1 := degIn_split_sdiff G (union_subset hSV hXV) u
  have h2 := degIn_split_union G hDisj u
  omega

lemma isBipartiteOn_subset (G : SimpleGraph (Fin N)) {A B : Finset (Fin N)}
    (hAB : A ⊆ B) (hB : IsBipartiteOn G B) : IsBipartiteOn G A := by
  obtain ⟨P, hPB, hPi, hQi⟩ := hB
  refine ⟨A ∩ P, inter_subset_left,
    fun x hx y hy => hPi x (mem_inter.mp hx).2 y (mem_inter.mp hy).2,
    fun x hx y hy => hQi x (mem_sdiff.mpr ⟨hAB (mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)⟩)
      y (mem_sdiff.mpr ⟨hAB (mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨(mem_sdiff.mp hy).1, h⟩)⟩)⟩

lemma isBipartiteOn_insert_le_one (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {S : Finset (Fin N)} {x : Fin N}
    (hSbip : IsBipartiteOn G S) (hxDeg : degIn G S x ≤ 1) :
    IsBipartiteOn G (insert x S) := by
  obtain ⟨P, hPS, hPi, hQi⟩ := hSbip
  by_cases hxS : x ∈ S
  · rw [insert_eq_of_mem hxS]; exact ⟨P, hPS, hPi, hQi⟩
  · by_cases hNoP : ∀ y ∈ P, ¬ G.Adj x y
    · refine ⟨insert x P, insert_subset_insert x hPS, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
      · rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact G.loopless.irrefl _ hab
        · exact hNoP b hb' hab
        · exact hNoP a ha' hab.symm
        · exact hPi a ha' b hb' hab
      · have haS : a ∈ S \ P := by
          obtain ⟨ha1, ha2⟩ := mem_sdiff.mp ha
          exact mem_sdiff.mpr ⟨(mem_insert.mp ha1).resolve_left (fun e => ha2 (e ▸ mem_insert_self _ _)), fun h => ha2 (mem_insert_of_mem h)⟩
        have hbS : b ∈ S \ P := by
          obtain ⟨hb1, hb2⟩ := mem_sdiff.mp hb
          exact mem_sdiff.mpr ⟨(mem_insert.mp hb1).resolve_left (fun e => hb2 (e ▸ mem_insert_self _ _)), fun h => hb2 (mem_insert_of_mem h)⟩
        exact hQi a haS b hbS hab
    · push Not at hNoP
      obtain ⟨y0, hy0P, hxy0⟩ := hNoP
      have hNoQ : ∀ y ∈ S \ P, ¬ G.Adj x y := fun y hy hxy => by
        have h1 : y0 ∈ nbrsIn G S x := (mem_nbrsIn G).mpr ⟨hPS hy0P, hxy0⟩
        have h2 : y ∈ nbrsIn G S x := (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hy).1, hxy⟩
        exact (mem_sdiff.mp hy).2 ((card_le_one.mp hxDeg y h2 y0 h1) ▸ hy0P)
      refine ⟨P, Subset.trans hPS (subset_insert x S), hPi, fun a ha b hb hab => ?_⟩
      have hEq : insert x S \ P = insert x (S \ P) := by
        ext z; simp only [mem_sdiff, mem_insert]
        by_cases hzx : z = x
        · subst z; have hxNP : x ∉ P := fun h => hxS (hPS h); simp [hxNP]
        · simp [hzx]
      rw [hEq] at ha hb
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact G.loopless.irrefl _ hab
      · exact hNoQ b hb' hab
      · exact hNoQ a ha' hab.symm
      · exact hQi a ha' b hb' hab

/-- Every `u ∈ D = V \ (S ∪ X)` has `degIn G D u ≤ 3`, and `degIn G D u = 3` forces
`degIn G V u = 5`, `degIn G S u = 1`, `degIn G X u = 1`, and every `l ∈ nbrsIn G D u` has
`degIn G V l = 3, degIn G D l = 1, degIn G S l = 1, degIn G X l = 1` (`K_{1,3}` component!). -/
lemma twoAcc_degD_le3 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X : Finset (Fin N)} {s : ℕ}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt : TwoAccState4 G V s S X) :
    let D := V \ (S ∪ X)
    (∀ u ∈ D, degIn G D u ≤ 3) ∧
    (∀ u ∈ D, degIn G D u = 3 →
      degIn G V u = 5 ∧ degIn G S u = 1 ∧ degIn G X u = 1 ∧
      ∀ l ∈ nbrsIn G D u,
        degIn G V l = 3 ∧ degIn G D l = 1 ∧ degIn G S l = 1 ∧ degIn G X l = 1 ∧
        nbrsIn G D l = {u}) := by
  set D := V \ (S ∪ X)
  have hDle3 : ∀ u ∈ D, degIn G D u ≤ 3 := fun u hu => by
    have hsp : degIn G V u = degIn G S u + degIn G X u + degIn G D u := degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 u
    have h1 := hSt.2.2.2.2.2.2.2.2 u hu
    have h5 := hDeg5 u (mem_sdiff.mp hu).1; omega
  refine ⟨hDle3, fun u hu hd3 => ?_⟩
  have hsp : degIn G V u = degIn G S u + degIn G X u + degIn G D u := degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 u
  have h1 := hSt.2.2.2.2.2.2.2.2 u hu
  have h5 := hDeg5 u (mem_sdiff.mp hu).1
  have hu5 : degIn G V u = 5 := by omega
  refine ⟨hu5, by omega, by omega, fun l hl => ?_⟩
  obtain ⟨hlD, hul⟩ := (mem_nbrsIn G).mp hl
  have hlOre := hOre u (mem_sdiff.mp hu).1 l (mem_sdiff.mp hlD).1 hul
  have hlSp : degIn G V l = degIn G S l + degIn G X l + degIn G D l := degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 l
  have hl1 := hSt.2.2.2.2.2.2.2.2 l hlD
  have huInL : u ∈ nbrsIn G D l := (mem_nbrsIn G).mpr ⟨hu, hul.symm⟩
  have hlDge1 : 1 ≤ degIn G D l := card_pos.mpr ⟨u, huInL⟩
  have hlD1 : degIn G D l = 1 := by omega
  have hlNbr : nbrsIn G D l = {u} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr huInL) (by rw [card_singleton]; unfold degIn at hlD1; omega)).symm
  exact ⟨by omega, hlD1, by omega, by omega, hlNbr⟩

/-- A `K_{1,3}` component `Q ⊆ D`: 4 vertices with a unique center `z` of degree 3 in `Q`
and 3 independent leaves of degree 1 in `Q`. -/
def IsStar3 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (Q : Finset (Fin N)) : Prop :=
  Q.card = 4 ∧ ∃ z ∈ Q, degIn G Q z = 3 ∧ IsIndep G (Q.erase z) ∧ ∀ l ∈ Q.erase z, nbrsIn G Q l = {z}

lemma star3_unique_center (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {Q : Finset (Fin N)} {z1 z2 : Fin N}
    (h1 : z1 ∈ Q ∧ degIn G Q z1 = 3 ∧ ∀ l ∈ Q.erase z1, nbrsIn G Q l = {z1})
    (h2 : z2 ∈ Q ∧ degIn G Q z2 = 3) : z1 = z2 := by
  by_contra hne
  have := h1.2.2 z2 (mem_erase.mpr ⟨Ne.symm hne, h2.1⟩)
  have h21 : degIn G Q z2 = 1 := by unfold degIn; rw [this, card_singleton]
  omega

/-- Decidable check whether a component `Q` is `K_{1,3}`. -/
def isStar3Bool (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (Q : Finset (Fin N)) : Bool :=
  decide (Q.card = 4 ∧ ∃ z ∈ Q, degIn G Q z = 3 ∧
    (∀ x ∈ Q.erase z, ∀ y ∈ Q.erase z, ¬ G.Adj x y) ∧
    (∀ l ∈ Q.erase z, nbrsIn G Q l = {z}))

lemma isStar3Bool_true_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (Q : Finset (Fin N)) :
    isStar3Bool G Q = true ↔ IsStar3 G Q := by
  simp [isStar3Bool, IsStar3, IsIndep]

/-- List of `K_{1,3}` components of `G[D]`. -/
def star3Comps (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : Finset (Fin N)) :
    List (Finset (Fin N)) :=
  (componentsOf G D).filter (isStar3Bool G)

lemma star3Comps_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X : Finset (Fin N)} {s : ℕ}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt : TwoAccState4 G V s S X) :
    let D := V \ (S ∪ X)
    (∀ Q ∈ star3Comps G D, Q ∈ componentsOf G D ∧ Q ⊆ D ∧ IsStar3 G Q ∧
      ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q) ∧
    (∀ u ∈ D, degIn G D u = 3 → insert u (nbrsIn G D u) ∈ star3Comps G D) ∧
    (star3Comps G D = [] ↔ ∀ u ∈ D, degIn G D u ≤ 2) ∧
    (star3Comps G D).Pairwise Disjoint ∧
    (star3Comps G D).Nodup := by
  set D := V \ (S ∪ X)
  obtain ⟨hDle3, hD3⟩ := twoAcc_degD_le3 G hOre hDeg5 hSt
  obtain ⟨hprops, hpw, _⟩ := componentsOf_spec G D
  have h1 : ∀ Q ∈ star3Comps G D, Q ∈ componentsOf G D ∧ Q ⊆ D ∧ IsStar3 G Q ∧
      ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q := fun Q hQ => by
    have ⟨hQm, hQb⟩ := List.mem_filter.mp hQ
    obtain ⟨hQD, _, hQcl, _⟩ := hprops Q hQm
    exact ⟨hQm, hQD, (isStar3Bool_true_iff G Q).mp hQb, hQcl⟩
  have h2 : ∀ u ∈ D, degIn G D u = 3 → insert u (nbrsIn G D u) ∈ star3Comps G D := fun u hu hd3 => by
    obtain ⟨_, _, _, hlSpec⟩ := hD3 u hu hd3
    set Q := insert u (nbrsIn G D u)
    have huNotN : u ∉ nbrsIn G D u := fun h => G.loopless.irrefl u ((mem_nbrsIn G).mp h).2
    have hQsub : Q ⊆ D := insert_subset hu fun l hl => ((mem_nbrsIn G).mp hl).1
    have hQcard : Q.card = 4 := by rw [card_insert_of_notMem huNotN]; unfold degIn at hd3; omega
    have hQcl : ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q := fun x hx y hy hxy => by
      rcases mem_insert.mp hx with rfl | hxN
      · exact mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨hy, hxy⟩)
      · have hyEq : y = u := mem_singleton.mp ((hlSpec x hxN).2.2.2.2 ▸ (mem_nbrsIn G).mpr ⟨hy, hxy⟩)
        exact hyEq ▸ mem_insert_self u _
    have hQconn : ∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y := fun x hx y hy => by
      have hto : ∀ z ∈ Q, ReachIn G Q u z := fun z hz => by
        rcases mem_insert.mp hz with hzu | hzN
        · rw [hzu]; exact ReachIn.refl (mem_insert_self u _)
        · exact ReachIn.step (ReachIn.refl (mem_insert_self u _)) hz ((mem_nbrsIn G).mp hzN).2
      exact reachIn_trans (reachIn_symm (hto x hx)) (hto y hy)
    have hQm : Q ∈ componentsOf G D := mem_componentsOf_of_closed_conn' G hQsub ⟨u, mem_insert_self u _⟩ hQcl hQconn
    have hQer : Q.erase u = nbrsIn G D u := erase_insert huNotN
    have hQstar : IsStar3 G Q := by
      refine ⟨hQcard, u, mem_insert_self u _, ?_, ?_, ?_⟩
      · have : nbrsIn G Q u = nbrsIn G D u := by
          ext z; simp only [mem_nbrsIn]
          exact ⟨fun ⟨hzQ, huz⟩ => ⟨hQsub hzQ, huz⟩, fun ⟨hzD, huz⟩ => ⟨mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨hzD, huz⟩), huz⟩⟩
        unfold degIn; rw [this]; exact hd3
      · rw [hQer]; intro l1 hl1 l2 hl2 h12
        have hEq : l2 = u := mem_singleton.mp ((hlSpec l1 hl1).2.2.2.2 ▸ (mem_nbrsIn G).mpr ⟨((mem_nbrsIn G).mp hl2).1, h12⟩)
        exact huNotN (hEq ▸ hl2)
      · rw [hQer]; intro l hl
        ext z; simp only [mem_nbrsIn, mem_singleton]
        constructor
        · rintro ⟨hzQ, hlz⟩; exact mem_singleton.mp ((hlSpec l hl).2.2.2.2 ▸ (mem_nbrsIn G).mpr ⟨hQsub hzQ, hlz⟩)
        · rintro hzu; rw [hzu]; exact ⟨mem_insert_self u _, ((mem_nbrsIn G).mp hl).2.symm⟩
    exact List.mem_filter.mpr ⟨hQm, (isStar3Bool_true_iff G Q).mpr hQstar⟩
  have h3 : star3Comps G D = [] ↔ ∀ u ∈ D, degIn G D u ≤ 2 := by
    constructor
    · intro hNil u hu
      have h3le : degIn G D u ≤ 3 := hDle3 u hu
      by_contra hgt; have hd3 : degIn G D u = 3 := by omega
      have hm := h2 u hu hd3; rw [hNil] at hm; cases hm
    · intro hle2
      cases h : star3Comps G D with
      | nil => rfl
      | cons Q tl =>
        exfalso
        obtain ⟨_, hQD, ⟨_, z, hzQ, hz3, _, _⟩, _⟩ := h1 Q (h ▸ List.mem_cons_self)
        have hle := (degIn_mono G hQD z).trans (hle2 z (hQD hzQ)); omega
  have hnd : (star3Comps G D).Nodup := by
    have hne_all : ∀ Q ∈ star3Comps G D, Q.Nonempty := fun Q hQ => (hprops Q (List.mem_filter.mp hQ).1).2.1
    have hpw' : (star3Comps G D).Pairwise Disjoint := hpw.filter (isStar3Bool G)
    revert hne_all hpw'
    induction (star3Comps G D) with
    | nil => intro _ _; exact List.nodup_nil
    | cons Q tl ih =>
      intro hne_all hpw'
      have ⟨h1', h2'⟩ := List.pairwise_cons.mp hpw'
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih (fun X hX => hne_all X (List.mem_cons_of_mem Q hX)) h2'⟩
      obtain ⟨x, hx⟩ := hne_all Q List.mem_cons_self
      exact Finset.disjoint_left.mp (h1' Q hm) hx hx
  exact ⟨h1, h2, h3, hpw.filter _, hnd⟩

/-- Large payers in `D = V \ (S ∪ X)` (`deg_V = 5`). -/
def largePayersA2 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X : Finset (Fin N)) : Finset (Fin N) :=
  (V \ (S ∪ X)).filter (fun u => degIn G V u = 5)

/-- Cleaning potential `2(N - #large) + #K_{1,3}` for `(r, a, b) = (4, 2, 2)`. -/
def cleanPotA2 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X : Finset (Fin N)) : ℕ :=
  2 * (V.card - (largePayersA2 G V S X).card) + (star3Comps G (V \ (S ∪ X))).length

/-- Computable universal equal-2-coloring completeness: whenever `G[U]` (`|U| = 2q`) admits ANY
equal 2-coloring, `FixedBalance.balanceTwo G U q` computes an equal 2-coloring in polynomial time. -/
lemma balanceTwo_of_exists_equalTwo (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {U : Finset (Fin N)} {q : ℕ} (hcard : U.card = 2 * q)
    (hex : ∃ f : Fin N → Fin 2, IsEqualOn G U 2 f) :
    IsEqualOn G U 2 (balanceTwo G U q) := by
  unfold balanceTwo
  have hspec := orientTwoColor_spec G U q
  cases ho : orientTwoColor G U q with
  | none =>
      rw [ho] at hspec
      obtain ⟨f, hf⟩ := hex
      have h0c : (colorClassOn U f 0).card = q := equalOn_class_card (by decide) hcard hf 0
      exfalso
      refine hspec ⟨colorClassOn U f 0, filter_subset _ _, h0c, ?_, ?_⟩
      · intro x hx y hy hxy
        exact hf.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
          ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      · intro x hx y hy hxy
        have hfx : f x = 1 := (fin2_cases (f x)).resolve_left fun h =>
          (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
        have hfy : f y = 1 := (fin2_cases (f y)).resolve_left fun h =>
          (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, h⟩)
        exact hf.1 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy (hfx.trans hfy.symm)
  | some P =>
      rw [ho] at hspec
      obtain ⟨hPU, hPc, hPi, hPci⟩ := hspec
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        by_cases huP : u ∈ P <;> by_cases hvP : v ∈ P
        · exact (hPi u huP v hvP huv).elim
        · simp [huP, hvP]
        · simp [huP, hvP]
        · exact (hPci u (mem_sdiff.mpr ⟨hu, huP⟩) v (mem_sdiff.mpr ⟨hv, hvP⟩) huv).elim
      · have h0 : colorClassOn U (fun x => if x ∈ P then (0 : Fin 2) else (1 : Fin 2)) 0 = P := by
          ext x; simp only [colorClassOn, mem_filter]
          by_cases hxP : x ∈ P
          · simp [hxP, hPU hxP]
          · simp [hxP]
        have h1 : colorClassOn U (fun x => if x ∈ P then (0 : Fin 2) else (1 : Fin 2)) 1 = U \ P := by
          ext x; simp only [colorClassOn, mem_filter, mem_sdiff]
          by_cases hxP : x ∈ P <;> simp [hxP]
        have h1c : (U \ P).card = q := by rw [card_sdiff_of_subset hPU, hcard, hPc]; omega
        intro i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, hPc, h1c]

/-- Computable `O(|D|^2)` bipartiteness test via componentwise `bipartiteShores`. -/
def isBipartiteBool (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : Finset (Fin N)) : Bool :=
  (componentsOf G D).all (fun C => (bipartiteShores G C).isSome)

lemma isBipartiteBool_eq_true_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : Finset (Fin N)) :
    isBipartiteBool G D = true ↔ IsBipartiteOn G D := by
  have hsp := componentsOf_spec G D
  constructor
  · intro hall
    have hcompSh : ∀ C ∈ componentsOf G D, ∃ A B : Finset (Fin N),
        bipartiteShores G C = some (A, B) ∧
        Disjoint A B ∧ A ∪ B = C ∧ IsIndep G A ∧ IsIndep G B := by
      intro C hCm
      have hsome : (bipartiteShores G C).isSome = true := List.all_eq_true.mp hall C hCm
      have hbs := bipartiteShores_spec G (hsp.1 C hCm).2.2.2
      cases hsh : bipartiteShores G C with
      | none => rw [hsh] at hsome; cases hsome
      | some AB => rw [hsh] at hbs; exact ⟨AB.1, AB.2, rfl, hbs.1, hbs.2.1, hbs.2.2.1, hbs.2.2.2.1⟩
    set comps := componentsOf G D
    set P : Finset (Fin N) := comps.foldr (fun C acc =>
      match bipartiteShores G C with | some (A, _) => A ∪ acc | none => acc) ∅
    have hfold : ∀ (ls : List (Finset (Fin N))), (∀ C ∈ ls, C ∈ comps) →
        ∀ x : Fin N, x ∈ ls.foldr (fun C acc =>
          match bipartiteShores G C with | some (A, _) => A ∪ acc | none => acc) ∅ ↔
          ∃ C ∈ ls, ∃ A B, bipartiteShores G C = some (A, B) ∧ x ∈ A := by
      intro ls; induction ls with
      | nil => intro _ x; simp
      | cons C rest ih =>
          intro hsub x
          obtain ⟨A, B, hsh, _, _, _, _⟩ := hcompSh C (hsub C List.mem_cons_self)
          simp only [List.foldr_cons, hsh, mem_union, ih (fun K hK => hsub K (List.mem_cons_of_mem C hK)) x]
          constructor
          · rintro (hxA | ⟨K, hKr, AK, BK, hshK, hxAK⟩)
            · exact ⟨C, List.mem_cons_self, A, B, hsh, hxA⟩
            · exact ⟨K, List.mem_cons_of_mem C hKr, AK, BK, hshK, hxAK⟩
          · rintro ⟨K, hKm, AK, BK, hshK, hxAK⟩
            rcases List.mem_cons.mp hKm with rfl | hKr
            · rw [hsh] at hshK; cases hshK; exact Or.inl hxAK
            · exact Or.inr ⟨K, hKr, AK, BK, hshK, hxAK⟩
    have hmemP := hfold comps (fun _ h => h)
    have hPD : P ⊆ D := by
      intro x hx
      obtain ⟨C, hCm, A, B, hsh, hxA⟩ := (hmemP x).mp hx
      obtain ⟨A', B', hsh', _, hAB', _, _⟩ := hcompSh C hCm
      rw [hsh] at hsh'; cases hsh'
      exact (hsp.1 C hCm).1 (hAB' ▸ mem_union_left B hxA)
    have hdisjC : ∀ C1 ∈ comps, ∀ C2 ∈ comps, C1 ≠ C2 → Disjoint C1 C2 := fun C1 h1 C2 h2 hne => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
      obtain ⟨j, hj, hC2⟩ := List.getElem_of_mem h2
      have hij : i ≠ j := fun e => by subst e; exact hne hC2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hC2 ▸ List.pairwise_iff_getElem.mp hsp.2.1 i j hi hj hlt
      · exact (hC2 ▸ List.pairwise_iff_getElem.mp hsp.2.1 j i hj hi hgt).symm
    have hPi : IsIndep G P := by
      intro x hx y hy hxy
      obtain ⟨Cx, hCxm, Ax, Bx, hshx, hxAx⟩ := (hmemP x).mp hx
      obtain ⟨Cy, hCym, Ay, By, hshy, hyAy⟩ := (hmemP y).mp hy
      obtain ⟨Ax', Bx', hshx', _, hABx, hAxi, _⟩ := hcompSh Cx hCxm
      rw [hshx] at hshx'; cases hshx'
      obtain ⟨Ay', By', hshy', _, hABy, _, _⟩ := hcompSh Cy hCym
      rw [hshy] at hshy'; cases hshy'
      have hxCx : x ∈ Cx := hABx ▸ mem_union_left Bx hxAx
      have hyCx : y ∈ Cx := (hsp.1 Cx hCxm).2.2.1 x hxCx y (hPD hy) hxy
      have hyCy : y ∈ Cy := hABy ▸ mem_union_left By hyAy
      have hCxCy : Cx = Cy := by
        by_contra hne; exact Finset.disjoint_left.mp (hdisjC Cx hCxm Cy hCym hne) hyCx hyCy
      subst hCxCy; rw [hshx] at hshy; cases hshy
      exact hAxi x hxAx y hyAy hxy
    have hQi : IsIndep G (D \ P) := by
      intro x hx y hy hxy
      obtain ⟨hxD, hxNP⟩ := mem_sdiff.mp hx
      obtain ⟨hyD, hyNP⟩ := mem_sdiff.mp hy
      have hcov : ∀ u ∈ D, ∃ C ∈ comps, u ∈ C := fun u hu => by
        have hm : u ∈ comps.foldr (· ∪ ·) ∅ := hsp.2.2.symm ▸ hu
        have hfoldU : ∀ (ls : List (Finset (Fin N))), u ∈ ls.foldr (· ∪ ·) ∅ → ∃ C ∈ ls, u ∈ C := by
          intro ls; induction ls with
          | nil => intro h; exact (notMem_empty _ h).elim
          | cons C rest ih =>
              intro h; rcases mem_union.mp h with h1 | h2
              · exact ⟨C, List.mem_cons_self, h1⟩
              · obtain ⟨K, hK, huK⟩ := ih h2; exact ⟨K, List.mem_cons_of_mem C hK, huK⟩
        exact hfoldU comps hm
      obtain ⟨Cx, hCxm, hxCx⟩ := hcov x hxD
      have hyCx : y ∈ Cx := (hsp.1 Cx hCxm).2.2.1 x hxCx y hyD hxy
      obtain ⟨A, B, hsh, _, hAB, _, hBi⟩ := hcompSh Cx hCxm
      have hxB : x ∈ B := (mem_union.mp (hAB.symm ▸ hxCx)).resolve_left fun hxA =>
        hxNP ((hmemP x).mpr ⟨Cx, hCxm, A, B, hsh, hxA⟩)
      have hyB : y ∈ B := (mem_union.mp (hAB.symm ▸ hyCx)).resolve_left fun hyA =>
        hyNP ((hmemP y).mpr ⟨Cx, hCxm, A, B, hsh, hyA⟩)
      exact hBi x hxB y hyB hxy
    exact ⟨P, hPD, hPi, hQi⟩
  · rintro ⟨P0, hP0D, hP0i, hQ0i⟩
    rw [isBipartiteBool, List.all_eq_true]
    intro C hCm
    obtain ⟨hCD, _, _, hCconn⟩ := hsp.1 C hCm
    have hbs := bipartiteShores_spec G hCconn
    cases hsh : bipartiteShores G C with
    | some _ => rfl
    | none =>
        rw [hsh] at hbs
        exfalso
        refine hbs ⟨C ∩ P0, C \ P0, Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2,
          ?_, fun x hx y hy => hP0i x (mem_inter.mp hx).2 y (mem_inter.mp hy).2,
          fun x hx y hy => hQ0i x (mem_sdiff.mpr ⟨hCD (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)
            y (mem_sdiff.mpr ⟨hCD (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩)⟩
        ext x; simp only [mem_union, mem_inter, mem_sdiff]; by_cases hxP : x ∈ P0 <;> simp [hxP]

/-! ### Lemma 8.7 (`lem:depart`) for `b = 2` -/

/-- Helper: build `IsEqualOn G U 2 f` from an independent set `P ⊆ U` of size `q` (`U.card = 2 * q`)
whose complement `U \ P` is also independent. -/
lemma equalTwo_of_bipartite_half (G : SimpleGraph (Fin N))
    {U P : Finset (Fin N)} {q : ℕ} (hcard : U.card = 2 * q)
    (hPU : P ⊆ U) (hPcard : P.card = q) (hPi : IsIndep G P) (hQi : IsIndep G (U \ P)) :
    ∃ f : Fin N → Fin 2, IsEqualOn G U 2 f := by
  classical
  let f : Fin N → Fin 2 := fun u => if u ∈ P then 0 else 1
  have hcl0 : colorClassOn U f 0 = P := by
    ext u; simp only [colorClassOn, mem_filter, f]
    by_cases hu : u ∈ P
    · simp [hu, hPU hu]
    · simp [hu]
  have hcl1 : colorClassOn U f 1 = U \ P := by
    ext u; simp only [colorClassOn, mem_filter, mem_sdiff, f]
    by_cases hu : u ∈ P
    · simp [hu]
    · simp [hu]
  have hprop : IsProperOn G U 2 f := proper_of_indep_classes' G U f fun col => by
    fin_cases col
    · change IsIndep G (colorClassOn U f 0); rw [hcl0]; exact hPi
    · change IsIndep G (colorClassOn U f 1); rw [hcl1]; exact hQi
  have hcards : ∀ col : Fin 2, (colorClassOn U f col).card = q := fun col => by
    fin_cases col
    · change (colorClassOn U f 0).card = q; rw [hcl0]; exact hPcard
    · change (colorClassOn U f 1).card = q; rw [hcl1, card_sdiff_of_subset hPU, hcard, hPcard]; omega
  exact ⟨f, hprop, fun i j => by rw [hcards i, hcards j]⟩

/-- Helper: given a list of pairwise disjoint `K_{1,3}` components `ls` closed in `U`,
orient pairs of them oppositely (`(1, 3)` and `(3, 1)`):
- if `ls.length` is even, obtain `P ⊆ ⋃ ls` with `P.card = 2 * ls.length` (`(2t, 2t)` balanced!);
- if `ls.length` is odd, obtain `P ⊆ ⋃ ls` with `P.card = 2 * ls.length - 1` (`(2t - 1, 2t + 1)` diff `-2`)! -/
lemma orient_star3_list (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {U : Finset (Fin N)} (ls : List (Finset (Fin N)))
    (hsub : ∀ Q ∈ ls, Q ⊆ U ∧ IsStar3 G Q ∧ ∀ x ∈ Q, ∀ y ∈ U, G.Adj x y → y ∈ Q)
    (hpw : ls.Pairwise Disjoint) :
    let W := ls.foldr (· ∪ ·) ∅
    W ⊆ U ∧ W.card = 4 * ls.length ∧
    (∀ x ∈ W, ∀ y ∈ U, G.Adj x y → y ∈ W) ∧
    ∃ P : Finset (Fin N), P ⊆ W ∧ IsIndep G P ∧ IsIndep G (W \ P) ∧
      (Even ls.length → P.card = 2 * ls.length) ∧
      (Odd ls.length → P.card + 1 = 2 * ls.length) := by
  induction ls with
  | nil =>
    exact ⟨empty_subset _, by simp, fun _ h => (notMem_empty _ h).elim, ∅, empty_subset _,
      fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim, fun _ => rfl, fun ⟨k, hk⟩ => by simp at hk⟩
  | cons Q tl ih =>
    have ⟨hQdisj, hpwTl⟩ := List.pairwise_cons.mp hpw
    have ⟨hQU, hQstar, hQcl⟩ := hsub Q List.mem_cons_self
    obtain ⟨hWtlU, hWtlCard, hWtlCl, Ptl, hPtlW, hPtlI, hPtlCI, hEvenTl, hOddTl⟩ :=
      ih (fun X hX => hsub X (List.mem_cons_of_mem Q hX)) hpwTl
    set Wtl := tl.foldr (· ∪ ·) ∅
    have hDisjQW : Disjoint Q Wtl := Finset.disjoint_right.mpr fun x hxW hxQ => by
      obtain ⟨X, hXm, hxX⟩ := (mem_componentsOf_foldr tl x).mp hxW
      exact Finset.disjoint_left.mp (hQdisj X hXm) hxQ hxX
    have hWU : Q ∪ Wtl ⊆ U := union_subset hQU hWtlU
    have hWcard : (Q ∪ Wtl).card = 4 * (tl.length + 1) := by
      rw [card_union_of_disjoint hDisjQW, hQstar.1, hWtlCard]; ring
    have hWcl : ∀ x ∈ Q ∪ Wtl, ∀ y ∈ U, G.Adj x y → y ∈ Q ∪ Wtl := fun x hx y hy hxy => by
      rcases mem_union.mp hx with hxQ | hxW
      · exact mem_union_left _ (hQcl x hxQ y hy hxy)
      · exact mem_union_right _ (hWtlCl x hxW y hy hxy)
    have ⟨hQ4, z, hzQ, _, hLeavesI, _⟩ := hQstar
    have hQleavesCard : (Q.erase z).card = 3 := by rw [card_erase_of_mem hzQ, hQ4]
    have hNoEdge : ∀ x ∈ Q, ∀ y ∈ Wtl, ¬ G.Adj x y := fun x hx y hy hxy =>
      Finset.disjoint_left.mp hDisjQW (hQcl x hx y (hWtlU hy) hxy) hy
    -- If `tl.length` is even (so `Q :: tl` has odd length): put `{z}` in `P` (`+1`) → `P.card = 2*tl + 1 = 2*(tl+1) - 1`!
    -- If `tl.length` is odd (so `Q :: tl` has even length): put `Q.erase z` in `P` (`+3`) → `P.card = (2*tl - 1) + 3 = 2*(tl+1)`!
    refine ⟨hWU, hWcard, hWcl, ?_⟩
    by_cases hEv : Even tl.length
    · refine ⟨insert z Ptl, insert_subset (mem_union_left _ hzQ) (Subset.trans hPtlW subset_union_right),
        fun x hx y hy hxy => by
          rcases mem_insert.mp hx with hxz | hx' <;> rcases mem_insert.mp hy with hyz | hy'
          · rw [hxz, hyz] at hxy; exact G.loopless.irrefl _ hxy
          · rw [hxz] at hxy; exact hNoEdge z hzQ y (hPtlW hy') hxy
          · rw [hyz] at hxy; exact hNoEdge z hzQ x (hPtlW hx') hxy.symm
          · exact hPtlI x hx' y hy' hxy,
        fun x hx y hy hxy => by
          have hx' : x ∈ Q.erase z ∪ (Wtl \ Ptl) := by
            obtain ⟨hxU, hxNP⟩ := mem_sdiff.mp hx
            rcases mem_union.mp hxU with hxQ | hxW
            · exact mem_union_left _ (mem_erase.mpr ⟨fun e => hxNP (e ▸ mem_insert_self _ _), hxQ⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hxW, fun h => hxNP (mem_insert_of_mem h)⟩)
          have hy' : y ∈ Q.erase z ∪ (Wtl \ Ptl) := by
            obtain ⟨hyU, hyNP⟩ := mem_sdiff.mp hy
            rcases mem_union.mp hyU with hyQ | hyW
            · exact mem_union_left _ (mem_erase.mpr ⟨fun e => hyNP (e ▸ mem_insert_self _ _), hyQ⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hyW, fun h => hyNP (mem_insert_of_mem h)⟩)
          rcases mem_union.mp hx' with hxL | hxC <;> rcases mem_union.mp hy' with hyL | hyC
          · exact hLeavesI x hxL y hyL hxy
          · exact hNoEdge x (mem_of_mem_erase hxL) y (sdiff_subset hyC) hxy
          · exact hNoEdge y (mem_of_mem_erase hyL) x (sdiff_subset hxC) hxy.symm
          · exact hPtlCI x hxC y hyC hxy,
        fun hEv' => by exfalso; obtain ⟨k1, hk1⟩ := hEv; obtain ⟨k2, hk2⟩ := hEv'; simp only [List.length_cons] at hk2; omega,
        fun _ => by
          have hzNP : z ∉ Ptl := fun h => Finset.disjoint_left.mp hDisjQW hzQ (hPtlW h)
          rw [card_insert_of_notMem hzNP, hEvenTl hEv]; simp only [List.length_cons]; omega⟩
    · have hOdd : Odd tl.length := Nat.not_even_iff_odd.mp hEv
      refine ⟨Q.erase z ∪ Ptl, union_subset (Subset.trans (erase_subset _ _) subset_union_left) (Subset.trans hPtlW subset_union_right),
        fun x hx y hy hxy => by
          rcases mem_union.mp hx with hxL | hxP <;> rcases mem_union.mp hy with hyL | hyP
          · exact hLeavesI x hxL y hyL hxy
          · exact hNoEdge x (mem_of_mem_erase hxL) y (hPtlW hyP) hxy
          · exact hNoEdge y (mem_of_mem_erase hyL) x (hPtlW hxP) hxy.symm
          · exact hPtlI x hxP y hyP hxy,
        fun x hx y hy hxy => by
          have hx' : x ∈ insert z (Wtl \ Ptl) := by
            obtain ⟨hxU, hxNP⟩ := mem_sdiff.mp hx
            rcases mem_union.mp hxU with hxQ | hxW
            · by_cases hxz : x = z
              · exact hxz ▸ mem_insert_self _ _
              · exact (hxNP (mem_union_left _ (mem_erase.mpr ⟨hxz, hxQ⟩))).elim
            · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxW, fun h => hxNP (mem_union_right _ h)⟩)
          have hy' : y ∈ insert z (Wtl \ Ptl) := by
            obtain ⟨hyU, hyNP⟩ := mem_sdiff.mp hy
            rcases mem_union.mp hyU with hyQ | hyW
            · by_cases hyz : y = z
              · exact hyz ▸ mem_insert_self _ _
              · exact (hyNP (mem_union_left _ (mem_erase.mpr ⟨hyz, hyQ⟩))).elim
            · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyW, fun h => hyNP (mem_union_right _ h)⟩)
          rcases mem_insert.mp hx' with hxz | hxC <;> rcases mem_insert.mp hy' with hyz | hyC
          · rw [hxz, hyz] at hxy; exact G.loopless.irrefl _ hxy
          · rw [hxz] at hxy; exact hNoEdge z hzQ y (sdiff_subset hyC) hxy
          · rw [hyz] at hxy; exact hNoEdge z hzQ x (sdiff_subset hxC) hxy.symm
          · exact hPtlCI x hxC y hyC hxy,
        fun _ => by
          rw [card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hPtlW hDisjQW), hQleavesCard]
          have := hOddTl hOdd; simp only [List.length_cons]; omega,
        fun hOdd' => by exfalso; obtain ⟨k1, hk1⟩ := hOdd; obtain ⟨k2, hk2⟩ := hOdd'; simp only [List.length_cons] at hk2; omega⟩

/-- **Lemma 8.7 (`lem:depart`) for `b = 2` (clean OR `K_{1,3}` deletion)**:
If `D = V \ (S ∪ X)` (`|D| = 2s + 1`) is bipartite, and either `star3Comps G D = []` OR
`v ∈ Q` for some `Q ∈ star3Comps G D`, then `D.erase v` admits an equal 2-coloring! -/
theorem lem_depart_two_bip (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X : Finset (Fin N)} {s : ℕ} {v : Fin N}
    (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt : TwoAccState4 G V s S X) (hbip : IsBipartiteOn G (V \ (S ∪ X)))
    (hvD : v ∈ V \ (S ∪ X))
    (hdel : star3Comps G (V \ (S ∪ X)) = [] ∨ ∃ Q ∈ star3Comps G (V \ (S ∪ X)), v ∈ Q) :
    ∃ f : Fin N → Fin 2, IsEqualOn G ((V \ (S ∪ X)).erase v) 2 f := by
  set D := V \ (S ∪ X)
  set U := D.erase v
  have hDcard : D.card = 2 * s + 1 := by
    rw [card_sdiff_of_subset (union_subset hSt.1 hSt.2.1), card_union_of_disjoint hSt.2.2.1,
      hcard, hSt.2.2.2.2.1]; have := hSt.2.2.2.1; omega
  have hUcard : U.card = 2 * s := by rw [card_erase_of_mem hvD, hDcard]; omega
  have hUbip : IsBipartiteOn G U := isBipartiteOn_subset G (erase_subset v D) hbip
  have hss := star3Comps_spec G hOre hDeg5 hSt
  rcases hdel with hEmpty | ⟨Q0, hQ0mem, hvQ0⟩
  · have hdeg2 : ∀ u ∈ U, degIn G U u ≤ 2 := fun u hu =>
      (degIn_mono G (erase_subset v D) u).trans (hss.2.2.1.mp hEmpty u (mem_of_mem_erase hu))
    obtain ⟨P, hPU, hPc, hPi, hQi⟩ := deg2_bipartite_balanced G hUcard hUbip hdeg2
    exact equalTwo_of_bipartite_half G hUcard hPU hPc hPi hQi
  · -- Extract all OTHER `K_{1,3}` components `ls := (star3Comps G D).erase Q0`!
    classical
    obtain ⟨_, hQ0D, hQ0star, hQ0cl⟩ := hss.1 Q0 hQ0mem
    let ls := (star3Comps G D).filter (fun K => decide (K ≠ Q0))
    have hlsSub : ∀ K ∈ ls, K ⊆ U ∧ IsStar3 G K ∧ ∀ x ∈ K, ∀ y ∈ U, G.Adj x y → y ∈ K := by
      intro K hK
      have ⟨hKm, hKne⟩ := List.mem_filter.mp hK
      have hKne' : K ≠ Q0 := of_decide_eq_true hKne
      obtain ⟨_, hKD, hKstar, hKcl⟩ := hss.1 K hKm
      have hDisjKQ : Disjoint K Q0 := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hKm
        obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hQ0mem
        have hij : i ≠ j := fun e => hKne' (by subst e; exact hQj)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hQj ▸ List.pairwise_iff_getElem.mp hss.2.2.2.1 i j hi hj hlt
        · exact (hQj ▸ List.pairwise_iff_getElem.mp hss.2.2.2.1 j i hj hi hgt).symm
      have hvNotK : v ∉ K := fun hm => Finset.disjoint_left.mp hDisjKQ hm hvQ0
      exact ⟨fun x hx => mem_erase.mpr ⟨fun e => hvNotK (e ▸ hx), hKD hx⟩, hKstar,
        fun x hx y hy hxy => hKcl x hx y (mem_of_mem_erase hy) hxy⟩
    have hpwLs : ls.Pairwise Disjoint := hss.2.2.2.1.filter _
    obtain ⟨hWU, hWcard, hWcl, PW, hPWW, hPWi, hPWci, hEvenW, hOddW⟩ := orient_star3_list G ls hlsSub hpwLs
    set W := ls.foldr (· ∪ ·) ∅
    set R := U \ W
    have hRcard : R.card = 2 * s - 4 * ls.length := by
      rw [card_sdiff_of_subset hWU, hUcard, hWcard]
    have hRbip : IsBipartiteOn G R := isBipartiteOn_subset G sdiff_subset hUbip
    have hRdeg2 : ∀ u ∈ R, degIn G R u ≤ 2 := fun u hu => by
      obtain ⟨huU, huNW⟩ := mem_sdiff.mp hu
      have huD := mem_of_mem_erase huU
      have hle3 : degIn G D u ≤ 3 := (twoAcc_degD_le3 G hOre hDeg5 hSt).1 u huD
      by_contra hgt
      have hd3 : degIn G D u = 3 := by
        have hmono : degIn G R u ≤ degIn G D u := degIn_mono G (Subset.trans sdiff_subset (erase_subset v D)) u
        omega
      have hQm := hss.2.1 u huD hd3
      set Q := insert u (nbrsIn G D u)
      by_cases hEq0 : Q = Q0
      · -- `u` is the center of `Q0` and `v ∈ Q0`, so `v ∈ nbrsIn G D u`, hence `degIn G U u ≤ 2`!
        have hvNeU : v ≠ u := (mem_erase.mp huU).1.symm
        have hvQ : v ∈ Q := hEq0.symm ▸ hvQ0
        have hvN : v ∈ nbrsIn G D u := (mem_insert.mp hvQ).resolve_left hvNeU
        have hsub : nbrsIn G R u ⊆ (nbrsIn G D u).erase v := fun z hz => by
          obtain ⟨hzR, huz⟩ := (mem_nbrsIn G).mp hz
          have hzU := sdiff_subset hzR
          exact mem_erase.mpr ⟨(mem_erase.mp hzU).1, (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hzU, huz⟩⟩
        have hle := card_le_card hsub; rw [card_erase_of_mem hvN] at hle; unfold degIn at hd3 hgt; omega
      · -- `Q ∈ ls`, so `u ∈ W`, contradicting `huNW`!
        exact huNW ((mem_componentsOf_foldr ls u).mpr ⟨Q, List.mem_filter.mpr ⟨hQm, decide_eq_true hEq0⟩, mem_insert_self u _⟩)
    have hNoEdgeWR : ∀ x ∈ W, ∀ y ∈ R, ¬ G.Adj x y := fun x hx y hy hxy =>
      (mem_sdiff.mp hy).2 (hWcl x hx y (sdiff_subset hy) hxy)
    have hWleU : 4 * ls.length ≤ 2 * s := by rw [← hWcard, ← hUcard]; exact card_le_card hWU
    -- Combine `PW ⊆ W` with an appropriate `PR ⊆ R` depending on parity of `ls.length`!
    have hCombine : ∀ PR : Finset (Fin N), PR ⊆ R → IsIndep G PR → IsIndep G (R \ PR) →
        PW.card + PR.card = s → ∃ f : Fin N → Fin 2, IsEqualOn G U 2 f := by
      intro PR hPRR hPRi hPRci hSum
      have hDisjWR : Disjoint W R := disjoint_sdiff_self_right
      have hDisjP : Disjoint PW PR := Disjoint.mono hPWW hPRR hDisjWR
      refine equalTwo_of_bipartite_half G hUcard (union_subset (Subset.trans hPWW hWU) (Subset.trans hPRR sdiff_subset))
        (by rw [card_union_of_disjoint hDisjP, hSum]) ?_ ?_
      · intro x hx y hy hxy
        rcases mem_union.mp hx with hxW | hxR <;> rcases mem_union.mp hy with hyW | hyR
        · exact hPWi x hxW y hyW hxy
        · exact hNoEdgeWR x (hPWW hxW) y (hPRR hyR) hxy
        · exact hNoEdgeWR y (hPWW hyW) x (hPRR hxR) hxy.symm
        · exact hPRi x hxR y hyR hxy
      · have hCompEq : U \ (PW ∪ PR) = (W \ PW) ∪ (R \ PR) := by
          ext x; simp only [R, mem_sdiff, mem_union]
          by_cases hxW : x ∈ W
          · have hxNP : x ∉ PR := fun h => (mem_sdiff.mp (hPRR h)).2 hxW
            simp [hxW, hWU hxW, hxNP]
          · have hxNP : x ∉ PW := fun h => hxW (hPWW h)
            simp [hxW, hxNP]
        rw [hCompEq]; intro x hx y hy hxy
        rcases mem_union.mp hx with hxW | hxR <;> rcases mem_union.mp hy with hyW | hyR
        · exact hPWci x hxW y hyW hxy
        · exact hNoEdgeWR x (sdiff_subset hxW) y (sdiff_subset hyR) hxy
        · exact hNoEdgeWR y (sdiff_subset hyW) x (sdiff_subset hxR) hxy.symm
        · exact hPRci x hxR y hyR hxy
    by_cases hEv : Even ls.length
    · obtain ⟨PR, hPRR, hPRc, hPRi, hPRci⟩ := deg2_bipartite_balanced G (s := s - 2 * ls.length) (by omega) hRbip hRdeg2
      exact hCombine PR hPRR hPRi hPRci (by rw [hEvenW hEv, hPRc]; omega)
    · have hOdd : Odd ls.length := Nat.not_even_iff_odd.mp hEv
      -- We need `PR ⊆ R` with `PR.card = (s - 2 * ls.length) + 1` (since `PW.card = 2 * ls.length - 1`)!
      have hQ0erR : Q0.erase v ⊆ R := fun x hx => by
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, hQ0D (mem_erase.mp hx).2⟩, fun hxW => ?_⟩
        obtain ⟨K, hKm, hxK⟩ := (mem_componentsOf_foldr ls x).mp hxW
        have ⟨hKm', hKne⟩ := List.mem_filter.mp hKm
        have hKne' : K ≠ Q0 := of_decide_eq_true hKne
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hKm'
        obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hQ0mem
        have hij : i ≠ j := fun e => hKne' (by subst e; exact hQj)
        have hDisj : Disjoint (star3Comps G D)[i] Q0 := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hQj ▸ List.pairwise_iff_getElem.mp hss.2.2.2.1 i j hi hj hlt
          · exact (hQj ▸ List.pairwise_iff_getElem.mp hss.2.2.2.1 j i hj hi hgt).symm
        exact Finset.disjoint_left.mp hDisj hxK (mem_of_mem_erase hx)
      have hQ0erCl : ∀ x ∈ Q0.erase v, ∀ y ∈ R, G.Adj x y → y ∈ Q0.erase v := fun x hx y hy hxy =>
        mem_erase.mpr ⟨(mem_erase.mp (sdiff_subset hy)).1, hQ0cl x (mem_of_mem_erase hx) y (mem_of_mem_erase (sdiff_subset hy)) hxy⟩
      obtain ⟨hQ0c4, z0, hz0Q0, _, hQ0leavesI, hQ0leavesNbr⟩ := hQ0star
      by_cases hvz0 : v = z0
      · -- `Q0.erase z0` consists of 3 isolated vertices in `R`! Pick 2 of them (`a, b`) into `PR` and balance `R \ {a, b}`!
        subst hvz0
        have h3 : (Q0.erase v).card = 3 := by rw [card_erase_of_mem hz0Q0, hQ0c4]
        obtain ⟨ab, habSub, habCard⟩ := exists_subset_card_eq (by omega : 2 ≤ (Q0.erase v).card)
        have hNoEdgeAb : ∀ x ∈ ab, ∀ y ∈ R \ ab, ¬ G.Adj x y := fun x hx y hy hxy => by
          have hyQ := hQ0erCl x (habSub hx) y (sdiff_subset hy) hxy
          exact hQ0leavesI x (habSub hx) y hyQ hxy
        have hRestCard : (R \ ab).card = 2 * (s - 2 * ls.length - 1) := by
          have : 3 ≤ R.card := h3 ▸ card_le_card hQ0erR
          rw [card_sdiff_of_subset (Subset.trans habSub hQ0erR), habCard, hRcard]; omega
        obtain ⟨PR0, hPR0sub, hPR0c, hPR0i, hPR0ci⟩ := deg2_bipartite_balanced G hRestCard
          (isBipartiteOn_subset G sdiff_subset hRbip)
          (fun x hx => (degIn_mono G sdiff_subset x).trans (hRdeg2 x (sdiff_subset hx)))
        refine hCombine (ab ∪ PR0) (union_subset (Subset.trans habSub hQ0erR) (Subset.trans hPR0sub sdiff_subset)) ?_ ?_ ?_
        · intro x hx y hy hxy
          rcases mem_union.mp hx with hxA | hxP <;> rcases mem_union.mp hy with hyA | hyP
          · exact hQ0leavesI x (habSub hxA) y (habSub hyA) hxy
          · exact hNoEdgeAb x hxA y (hPR0sub hyP) hxy
          · exact hNoEdgeAb y hyA x (hPR0sub hxP) hxy.symm
          · exact hPR0i x hxP y hyP hxy
        · have hEq : R \ (ab ∪ PR0) = (R \ ab) \ PR0 := by ext x; simp only [mem_sdiff, mem_union]; tauto
          rw [hEq]; exact hPR0ci
        · rw [card_union_of_disjoint (Disjoint.mono_right hPR0sub disjoint_sdiff_self_right), habCard, hPR0c]
          have := hOddW hOdd; have : 3 ≤ R.card := h3 ▸ card_le_card hQ0erR; omega
      · -- `v` is a leaf of `Q0`: `Q0.erase v` is `K_{1,2}` (2 leaves + center `z0`), and `R \ (Q0.erase v)` has ODD order!
        set Qer := Q0.erase v
        have hQerCard : Qer.card = 3 := by rw [card_erase_of_mem hvQ0, hQ0c4]
        have hRrestOdd : Odd (R \ Qer).card := by
          have h3 : 3 ≤ R.card := hQerCard ▸ card_le_card hQ0erR
          rw [card_sdiff_of_subset hQ0erR, hQerCard, hRcard]
          exact ⟨s - 2 * ls.length - 2, by omega⟩
        -- Since `(R \ Qer).card` is odd, some component `K ∈ componentsOf G (R \ Qer)` has odd cardinality!
        obtain ⟨hpropsR, hpwR, hcovR⟩ := componentsOf_spec G (R \ Qer)
        have hexOddK : ∃ K ∈ componentsOf G (R \ Qer), Odd K.card := by
          by_contra hall; push Not at hall
          have hEvList : ∀ ls' : List (Finset (Fin N)), ls'.Pairwise Disjoint →
              (∀ K ∈ ls', Even K.card) → Even (ls'.foldr (· ∪ ·) ∅).card := by
            intro ls'; induction ls' with
            | nil => intro _ _; exact ⟨0, rfl⟩
            | cons C tl' ih' =>
              intro hpw' hev'
              have ⟨hCd, hpw''⟩ := List.pairwise_cons.mp hpw'
              have hDisjC : Disjoint C (tl'.foldr (· ∪ ·) ∅) := Finset.disjoint_right.mpr fun x hxW hxC => by
                obtain ⟨X, hXm, hxX⟩ := (mem_componentsOf_foldr tl' x).mp hxW
                exact Finset.disjoint_left.mp (hCd X hXm) hxC hxX
              rw [List.foldr_cons, card_union_of_disjoint hDisjC]
              exact (hev' C List.mem_cons_self).add (ih' hpw'' fun X hX => hev' X (List.mem_cons_of_mem C hX))
          have hEv := hEvList (componentsOf G (R \ Qer)) hpwR (fun K hK => Nat.not_odd_iff_even.mp (hall K hK))
          rw [hcovR] at hEv
          obtain ⟨a, ha⟩ := hEv; obtain ⟨b, hb⟩ := hRrestOdd; omega
        obtain ⟨K, hKm, hKodd⟩ := hexOddK
        obtain ⟨hKsub, hKne, hKcl, hKconn⟩ := hpropsR K hKm
        have ⟨B0, hB0R, hB0i, hB0ci⟩ := hRbip
        have hKsplit : (K ∩ B0) ∪ (K \ B0) = K := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        have hKbal := deg2_bipartite_comp_balance G (A := K ∩ B0) (B := K \ B0)
          (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2)
          (fun x hx y hy => hB0i x (mem_inter.mp hx).2 y (mem_inter.mp hy).2)
          (fun x hx y hy => hB0ci x (mem_sdiff.mpr ⟨sdiff_subset (hKsub (mem_sdiff.mp hx).1), (mem_sdiff.mp hx).2⟩)
            y (mem_sdiff.mpr ⟨sdiff_subset (hKsub (mem_sdiff.mp hy).1), (mem_sdiff.mp hy).2⟩))
          (hKsplit.symm ▸ hKne) (hKsplit.symm ▸ hKconn)
          (fun x hx => hKsplit.symm ▸ (degIn_mono G (Subset.trans hKsub sdiff_subset) x).trans (hRdeg2 x (sdiff_subset (hKsub (hKsplit ▸ hx)))))
        -- Pick the LARGER shore `PK` of `K` (`2 * PK.card = K.card + 1`)!
        obtain ⟨PK, hPKsub, hPKi, hPKci, hPKcard⟩ :
            ∃ PK : Finset (Fin N), PK ⊆ K ∧ IsIndep G PK ∧ IsIndep G (K \ PK) ∧ 2 * PK.card = K.card + 1 := by
          have hSumK : (K ∩ B0).card + (K \ B0).card = K.card := by
            rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2), hKsplit]
          obtain ⟨m, hm⟩ := hKodd
          by_cases hgt : (K \ B0).card ≤ (K ∩ B0).card
          · refine ⟨K ∩ B0, inter_subset_left, fun x hx y hy => hB0i x (mem_inter.mp hx).2 y (mem_inter.mp hy).2,
              fun x hx y hy => hB0ci x (mem_sdiff.mpr ⟨sdiff_subset (hKsub (mem_sdiff.mp hx).1), fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)⟩)
                y (mem_sdiff.mpr ⟨sdiff_subset (hKsub (mem_sdiff.mp hy).1), fun h => (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨(mem_sdiff.mp hy).1, h⟩)⟩), by omega⟩
          · refine ⟨K \ B0, sdiff_subset,
              fun x hx y hy => hB0ci x (mem_sdiff.mpr ⟨sdiff_subset (hKsub (mem_sdiff.mp hx).1), (mem_sdiff.mp hx).2⟩)
                y (mem_sdiff.mpr ⟨sdiff_subset (hKsub (mem_sdiff.mp hy).1), (mem_sdiff.mp hy).2⟩),
              fun x hx y hy => by
                have hxB : x ∈ B0 := by by_contra h; exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
                have hyB : y ∈ B0 := by by_contra h; exact (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, h⟩)
                exact hB0i x hxB y hyB, by omega⟩
        -- Balance `R' := (R \ Qer) \ K` (even cardinality!)!
        set R' := (R \ Qer) \ K
        have hR'even : Even R'.card := by
          have hKR : K.card ≤ (R \ Qer).card := card_le_card hKsub
          rw [card_sdiff_of_subset hKsub]
          obtain ⟨m1, hm1⟩ := hRrestOdd; obtain ⟨m2, hm2⟩ := hKodd
          exact ⟨m1 - m2, by omega⟩
        obtain ⟨q', hR'card⟩ := hR'even
        have hR'card' : R'.card = 2 * q' := by omega
        obtain ⟨PR', hPR'sub, hPR'c, hPR'i, hPR'ci⟩ := deg2_bipartite_balanced G hR'card'
          (isBipartiteOn_subset G (Subset.trans sdiff_subset sdiff_subset) hRbip)
          (fun x hx => (degIn_mono G (Subset.trans sdiff_subset sdiff_subset) x).trans (hRdeg2 x (sdiff_subset (sdiff_subset hx))))
        -- Combine `Qer.erase z0` (2 leaves!), `PK` (`(|K|+1)/2`), and `PR'` (`q'`)!
        set PQ := Qer.erase z0
        have hz0Qer : z0 ∈ Qer := mem_erase.mpr ⟨Ne.symm hvz0, hz0Q0⟩
        have hPQcard : PQ.card = 2 := by rw [card_erase_of_mem hz0Qer, hQerCard]
        have hNoEdgeQ : ∀ x ∈ Qer, ∀ y ∈ R \ Qer, ¬ G.Adj x y := fun x hx y hy hxy =>
          (mem_sdiff.mp hy).2 (hQ0erCl x hx y (sdiff_subset hy) hxy)
        have hNoEdgeK : ∀ x ∈ K, ∀ y ∈ R', ¬ G.Adj x y := fun x hx y hy hxy =>
          (mem_sdiff.mp hy).2 (hKcl x hx y (sdiff_subset hy) hxy)
        have hDisjQK : Disjoint Qer K := Disjoint.mono_right hKsub disjoint_sdiff_self_right
        have hDisjQR' : Disjoint Qer R' := Disjoint.mono_right (Subset.trans sdiff_subset Subset.rfl) disjoint_sdiff_self_right
        have hDisjKR' : Disjoint K R' := disjoint_sdiff_self_right
        have hPRsub : PQ ∪ PK ∪ PR' ⊆ R :=
          union_subset (union_subset (Subset.trans (erase_subset _ _) hQ0erR) (Subset.trans hPKsub (Subset.trans hKsub sdiff_subset)))
            (Subset.trans hPR'sub (Subset.trans sdiff_subset sdiff_subset))
        refine hCombine (PQ ∪ PK ∪ PR') hPRsub ?_ ?_ ?_
        · intro x hx y hy hxy
          rcases mem_union.mp hx with hx1 | hxR' <;> rcases mem_union.mp hy with hy1 | hyR'
          · rcases mem_union.mp hx1 with hxQ | hxK <;> rcases mem_union.mp hy1 with hyQ | hyK
            · exact hQ0leavesI x (mem_erase.mpr ⟨(mem_erase.mp hxQ).1, mem_of_mem_erase (mem_erase.mp hxQ).2⟩)
                y (mem_erase.mpr ⟨(mem_erase.mp hyQ).1, mem_of_mem_erase (mem_erase.mp hyQ).2⟩) hxy
            · exact hNoEdgeQ x (mem_of_mem_erase hxQ) y (hKsub (hPKsub hyK)) hxy
            · exact hNoEdgeQ y (mem_of_mem_erase hyQ) x (hKsub (hPKsub hxK)) hxy.symm
            · exact hPKi x hxK y hyK hxy
          · rcases mem_union.mp hx1 with hxQ | hxK
            · exact hNoEdgeQ x (mem_of_mem_erase hxQ) y (sdiff_subset (hPR'sub hyR')) hxy
            · exact hNoEdgeK x (hPKsub hxK) y (hPR'sub hyR') hxy
          · rcases mem_union.mp hy1 with hyQ | hyK
            · exact hNoEdgeQ y (mem_of_mem_erase hyQ) x (sdiff_subset (hPR'sub hxR')) hxy.symm
            · exact hNoEdgeK y (hPKsub hyK) x (hPR'sub hxR') hxy.symm
          · exact hPR'i x hxR' y hyR' hxy
        · have hCompEq : R \ (PQ ∪ PK ∪ PR') = ({z0} ∪ (K \ PK)) ∪ (R' \ PR') := by
            ext x; simp only [R', PQ, mem_sdiff, mem_union, mem_singleton, mem_erase]
            by_cases hxQ : x ∈ Qer
            · have hxNK : x ∉ K := Finset.disjoint_left.mp hDisjQK hxQ
              have hxNPK : x ∉ PK := fun h => hxNK (hPKsub h)
              have hxNPR : x ∉ PR' := fun h => (mem_sdiff.mp (sdiff_subset (hPR'sub h))).2 hxQ
              by_cases hxz : x = z0
              · subst x; simp [hxQ, hQ0erR hxQ, hxNPK, hxNPR]
              · simp [hxQ, hxz, hxNK]
            · by_cases hxK : x ∈ K
              · have hxz : x ≠ z0 := fun e => hxQ (e ▸ hz0Qer)
                have hxNPR : x ∉ PR' := fun h => (mem_sdiff.mp (hPR'sub h)).2 hxK
                simp [hxQ, hxK, hxz, sdiff_subset (hKsub hxK), hxNPR]
              · have hxz : x ≠ z0 := fun e => hxQ (e ▸ hz0Qer)
                have hxNPK : x ∉ PK := fun h => hxK (hPKsub h)
                simp [hxQ, hxK, hxz, hxNPK]
          rw [hCompEq]; intro x hx y hy hxy
          rcases mem_union.mp hx with hx1 | hxR' <;> rcases mem_union.mp hy with hy1 | hyR'
          · rcases mem_union.mp hx1 with hxZ | hxK <;> rcases mem_union.mp hy1 with hyZ | hyK
            · rw [mem_singleton.mp hxZ, mem_singleton.mp hyZ] at hxy; exact G.loopless.irrefl _ hxy
            · exact hNoEdgeQ z0 hz0Qer y (hKsub (sdiff_subset hyK)) ((mem_singleton.mp hxZ) ▸ hxy)
            · exact hNoEdgeQ z0 hz0Qer x (hKsub (sdiff_subset hxK)) ((mem_singleton.mp hyZ) ▸ hxy.symm)
            · exact hPKci x hxK y hyK hxy
          · rcases mem_union.mp hx1 with hxZ | hxK
            · exact hNoEdgeQ z0 hz0Qer y (sdiff_subset (sdiff_subset hyR')) ((mem_singleton.mp hxZ) ▸ hxy)
            · exact hNoEdgeK x (sdiff_subset hxK) y (sdiff_subset hyR') hxy
          · rcases mem_union.mp hy1 with hyZ | hyK
            · exact hNoEdgeQ z0 hz0Qer x (sdiff_subset (sdiff_subset hxR')) ((mem_singleton.mp hyZ) ▸ hxy.symm)
            · exact hNoEdgeK y (sdiff_subset hyK) x (sdiff_subset hxR') hxy.symm
          · exact hPR'ci x hxR' y hyR' hxy
        · rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                rcases mem_union.mp hx1 with hxQ | hxK
                · exact Finset.disjoint_left.mp hDisjQR' (mem_of_mem_erase hxQ) (hPR'sub hx2)
                · exact Finset.disjoint_left.mp hDisjKR' (hPKsub hxK) (hPR'sub hx2)),
            card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hPKsub hDisjQK), hPQcard, hPR'c]
          have hSumR : Qer.card + K.card + R'.card = R.card := by
            have h1 := card_sdiff_of_subset hQ0erR
            have h2 : R'.card = (R \ Qer).card - K.card := card_sdiff_of_subset hKsub
            have h3 : Qer.card ≤ R.card := card_le_card hQ0erR
            have h4 : K.card ≤ (R \ Qer).card := card_le_card hKsub
            omega
          have := hOddW hOdd; omega

/-- Helper: deleting any vertex `v` from an odd-cycle component `Q = insert p K` (`K` even-order
bipartite connected, `degIn G Q x = 2` for all `x ∈ Q`) leaves a bipartite graph `Q.erase v`! -/
lemma oddCycle_erase_bipartite (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {Q : Finset (Fin N)} (hQdeg : ∀ x ∈ Q, degIn G Q x = 2)
    (hQconn : ∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y)
    {p v : Fin N} (_hpQ : p ∈ Q) (hvQ : v ∈ Q) (hBipP : IsBipartiteOn G (Q.erase p)) :
    IsBipartiteOn G (Q.erase v) := by
  by_cases hvp : v = p
  · exact hvp ▸ hBipP
  · -- Since `Q.erase p` is bipartite of max degree `≤ 2`, connected (a path!), removing `v ≠ p` splits
    -- `Q.erase p` into two components `C1, C2` (Wait: `p` connects the two ends of `Q.erase p`, which are in
    -- OPPOSITE shores of `Q.erase p` since `Q` is an odd cycle? Wait: `Q.erase p` has EVEN order! Wait: a path
    -- of EVEN order has its two ends in OPPOSITE shores! And in `Q`, `p` joins BOTH ends of `Q.erase p`, so if
    -- we flip the 2-coloring on ONE of the two pieces of `(Q.erase p).erase v`, then the two ends of `Q.erase p`
    -- get the SAME color, allowing `p` to take the OTHER color → proper 2-coloring of `Q.erase v`!!).
    -- Even better: `Q.erase v` has `|Q| - 1` vertices and every vertex has `deg ≤ 2`, with the 2 neighbors of `v`
    -- having `deg = 1` in `Q.erase v`! Prove by strong induction on `|S|` that any `S ⊆ Q.erase v` with
    -- `∀ x ∈ S, degIn G S x ≤ 2` and `∃ x ∈ S, degIn G S x ≤ 1` in EVERY component is bipartite!
    have hNo2Reg : ∀ C : Finset (Fin N), C ⊆ Q.erase v → C.Nonempty → ∃ x ∈ C, degIn G C x ≤ 1 := by
      intro C hCsub hCne
      by_contra hall; push Not at hall
      have hCcl : ∀ x ∈ C, ∀ y ∈ Q, G.Adj x y → y ∈ C := fun x hx y hy hxy => by
        have hsub : nbrsIn G C x ⊆ nbrsIn G Q x := fun z hz =>
          (mem_nbrsIn G).mpr ⟨erase_subset v Q (hCsub ((mem_nbrsIn G).mp hz).1), ((mem_nbrsIn G).mp hz).2⟩
        have heq := eq_of_subset_of_card_le hsub (by have := hQdeg x (erase_subset v Q (hCsub hx)); have := hall x hx; unfold degIn at *; omega)
        exact ((mem_nbrsIn G).mp (heq.symm ▸ (mem_nbrsIn G).mpr ⟨hy, hxy⟩)).1
      obtain ⟨x0, hx0⟩ := hCne
      have hvInC : v ∈ C := by
        have hstay : ∀ {u w}, ReachIn G Q u w → u ∈ C → w ∈ C := by
          intro u w hr; induction hr with | refl => exact id | step _ hw hadj ih => intro hu; exact hCcl _ (ih hu) _ hw hadj
        exact hstay (hQconn x0 (erase_subset v Q (hCsub hx0)) v hvQ) hx0
      exact (mem_erase.mp (hCsub hvInC)).1 rfl
    -- Any subgraph `S` whose every nonempty subset has a vertex of degree `≤ 1` is bipartite (forest = 2-degenerate → 1-degenerate)!
    suffices hForest : ∀ m : ℕ, ∀ S : Finset (Fin N), S.card ≤ m →
        (∀ C ⊆ S, C.Nonempty → ∃ x ∈ C, degIn G C x ≤ 1) → IsBipartiteOn G S by
      exact hForest (Q.erase v).card (Q.erase v) le_rfl (fun C hC hne => hNo2Reg C hC hne)
    intro m
    induction m with
    | zero =>
      intro S hSc _
      have hS0 : S = ∅ := card_eq_zero.mp (by omega)
      subst hS0; exact ⟨∅, empty_subset _, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
    | succ m ih =>
      intro S hSc hDeg1
      by_cases hEmpty : S = ∅
      · subst hEmpty; exact ⟨∅, empty_subset _, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
      · obtain ⟨x, hxS, hxd1⟩ := hDeg1 S Subset.rfl (nonempty_iff_ne_empty.mpr hEmpty)
        have hErBip := ih (S.erase x) (by rw [card_erase_of_mem hxS]; have := card_pos.mpr ⟨x, hxS⟩; omega)
          (fun C hC hne => hDeg1 C (Subset.trans hC (erase_subset x S)) hne)
        have hErDeg1 : degIn G (S.erase x) x ≤ 1 := (degIn_mono G (erase_subset x S) x).trans hxd1
        rw [← insert_erase hxS]
        exact isBipartiteOn_insert_le_one G hErBip hErDeg1

/-- **Lemma 8.7 (`lem:depart`) for `b = 2` (odd-cycle hard component)**:
If `D = insert p D0`, `D0` admits an equal 2-coloring (`|D0| = 2s`), and `Q` is a closed
2-regular connected component of `D` containing `p` of ODD order such that `Q.erase p` is
bipartite, then for EVERY `v ∈ Q`, `D.erase v` admits an equal 2-coloring! -/
theorem lem_depart_two_oddCycle (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {D0 Q : Finset (Fin N)} {s : ℕ} {p v : Fin N}
    (hpNotD0 : p ∉ D0) (hD0card : D0.card = 2 * s)
    (hD0eq : ∃ f0 : Fin N → Fin 2, IsEqualOn G D0 2 f0)
    (hQsub : Q ⊆ insert p D0) (hpQ : p ∈ Q) (hQodd : Odd Q.card)
    (hQdeg : ∀ x ∈ Q, degIn G Q x = 2)
    (hQcl : ∀ x ∈ Q, ∀ y ∈ insert p D0, G.Adj x y → y ∈ Q)
    (hQconn : ∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y)
    (hBipP : IsBipartiteOn G (Q.erase p)) (hvQ : v ∈ Q) :
    ∃ f : Fin N → Fin 2, IsEqualOn G ((insert p D0).erase v) 2 f := by
  set D := insert p D0
  set K := Q.erase p
  have hKsubD0 : K ⊆ D0 := fun x hx => (mem_insert.mp (hQsub (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
  obtain ⟨k, hQk⟩ := hQodd
  have hKcard : K.card = 2 * k := by rw [card_erase_of_mem hpQ, hQk]; omega
  obtain ⟨f0, hf0⟩ := hD0eq
  have hf0c : ∀ i : Fin 2, (colorClassOn D0 f0 i).card = s := equalOn_class_card (by decide) hD0card hf0
  -- On `K` (connected bipartite, `Δ ≤ 2`, even order `2k`), `f0` MUST give equal shore sizes `(k, k)`!
  have hKconn : ∀ x ∈ K, ∀ y ∈ K, ReachIn G K x y := by
    -- Removing `p` from a 2-regular connected graph leaves a connected graph!
    -- Wait: if `K` had 2 components `C1, C2`, `p` has only 2 neighbors in `K` (one in each of `C1, C2`?
    -- Then `C1` has a single vertex of degree 1 in `C1` and all others degree 2 — IMPOSSIBLE by handshaking,
    -- sum of degrees in `C1` would be odd!!).
    intro x hx y hy
    by_contra hnot
    -- Let `C` be the component of `x` in `K`: `C ⊂ K`, `C` closed in `K`, every `z ∈ C` has `degIn G C z = degIn G Q z - (if G.Adj z p then 1 else 0)`!
    -- Since `p` has 2 neighbors in `K`: if BOTH neighbors of `p` lie in `C`, then `C ∪ {p}` is closed in `Q`,
    -- contradicting `hQconn` since `y ∈ K \ C`! If `0` neighbors of `p` lie in `C`, `C` is closed in `Q`, contradicting `hQconn`!
    -- If `1` neighbor of `p` lies in `C`, then `∑_{z ∈ C} degIn G C z = 2 * C.card - 1` (ODD!), impossible by handshaking!
    classical
    set C := K.filter (fun z => ReachIn G K x z)
    have hxC : x ∈ C := mem_filter.mpr ⟨hx, ReachIn.refl hx⟩
    have hyNC : y ∉ C := fun h => hnot (mem_filter.mp h).2
    have hCK : C ⊆ K := filter_subset _ _
    have hCclK : ∀ u ∈ C, ∀ w ∈ K, G.Adj u w → w ∈ C := fun u hu w hw huw =>
      mem_filter.mpr ⟨hw, ReachIn.step (mem_filter.mp hu).2 hw huw⟩
    have hp2 : (nbrsIn G K p).card = 2 := by
      have heq : nbrsIn G K p = nbrsIn G Q p := by
        ext z; simp only [K, mem_nbrsIn, mem_erase]
        exact ⟨fun ⟨⟨_, hzQ⟩, hpz⟩ => ⟨hzQ, hpz⟩, fun ⟨hzQ, hpz⟩ => ⟨⟨G.ne_of_adj hpz.symm, hzQ⟩, hpz⟩⟩
      rw [heq]; exact hQdeg p hpQ
    have hInterCard := card_le_card (inter_subset_left : (nbrsIn G K p) ∩ C ⊆ nbrsIn G K p)
    have hCdeg : ∀ u ∈ C, degIn G C u = if G.Adj u p then 1 else 2 := fun u hu => by
      have huQ : u ∈ Q := mem_of_mem_erase (hCK hu)
      have h2 := hQdeg u huQ
      have hnbr : nbrsIn G C u = (nbrsIn G Q u).erase p := by
        ext z; simp only [mem_nbrsIn, mem_erase]
        constructor
        · rintro ⟨hzC, huz⟩; exact ⟨(mem_erase.mp (hCK hzC)).1, mem_of_mem_erase (hCK hzC), huz⟩
        · rintro ⟨hzp, hzQ, huz⟩; exact ⟨hCclK u hu z (mem_erase.mpr ⟨hzp, hzQ⟩) huz, huz⟩
      unfold degIn; rw [hnbr]
      by_cases hup : G.Adj u p
      · rw [ite_eq_left hup, card_erase_of_mem ((mem_nbrsIn G).mpr ⟨hpQ, hup⟩)]; unfold degIn at h2; omega
      · rw [ite_eq_right hup, erase_eq_of_notMem (fun h => hup ((mem_nbrsIn G).mp h).2)]; exact h2
    -- Split on `(nbrsIn G K p ∩ C).card ∈ {0, 1, 2}`!
    by_cases h0 : (nbrsIn G K p ∩ C).card = 0
    · -- `C` is closed in `Q`, contradicting `hQconn x y`!
      have hCclQ : ∀ u ∈ C, ∀ w ∈ Q, G.Adj u w → w ∈ C := fun u hu w hw huw => by
        by_cases hwp : w = p
        · subst w
          have : u ∈ nbrsIn G K p ∩ C := mem_inter.mpr ⟨(mem_nbrsIn G).mpr ⟨hCK hu, huw.symm⟩, hu⟩
          have := card_pos.mpr ⟨u, this⟩; omega
        · exact hCclK u hu w (mem_erase.mpr ⟨hwp, hw⟩) huw
      have hstay : ∀ {u w}, ReachIn G Q u w → u ∈ C → w ∈ C := by
        intro u w hr; induction hr with | refl => exact id | step _ hw hadj ih => intro hu; exact hCclQ _ (ih hu) _ hw hadj
      exact hyNC (hstay (hQconn x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) hxC)
    · by_cases h2 : (nbrsIn G K p ∩ C).card = 2
      · -- `insert p C` is closed in `Q`, contradicting `hQconn x y`!
        have hpNbrC : nbrsIn G K p ⊆ C := by
          have := eq_of_subset_of_card_le (inter_subset_left : nbrsIn G K p ∩ C ⊆ nbrsIn G K p) (by omega)
          intro z hz; exact (mem_inter.mp (this ▸ hz)).2
        have hClQ : ∀ u ∈ insert p C, ∀ w ∈ Q, G.Adj u w → w ∈ insert p C := fun u hu w hw huw => by
          rcases mem_insert.mp hu with rfl | huC
          · exact mem_insert_of_mem (hpNbrC ((mem_nbrsIn G).mpr ⟨mem_erase.mpr ⟨G.ne_of_adj huw.symm, hw⟩, huw⟩))
          · by_cases hwp : w = p
            · exact hwp ▸ mem_insert_self _ _
            · exact mem_insert_of_mem (hCclK u huC w (mem_erase.mpr ⟨hwp, hw⟩) huw)
        have hstay : ∀ {u w}, ReachIn G Q u w → u ∈ insert p C → w ∈ insert p C := by
          intro u w hr; induction hr with | refl => exact id | step _ hw hadj ih => intro hu; exact hClQ _ (ih hu) _ hw hadj
        have hyIn := hstay (hQconn x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) (mem_insert_of_mem hxC)
        exact hyNC ((mem_insert.mp hyIn).resolve_left (mem_erase.mp hy).1)
      · -- `(nbrsIn G K p ∩ C).card = 1`: handshaking parity contradiction!
        have h1 : (nbrsIn G K p ∩ C).card = 1 := by omega
        obtain ⟨u0, hu0eq⟩ := card_eq_one.mp h1
        have hu0m : u0 ∈ nbrsIn G K p ∩ C := hu0eq ▸ mem_singleton_self u0
        have hu0C : u0 ∈ C := (mem_inter.mp hu0m).2
        have hu0p : G.Adj u0 p := ((mem_nbrsIn G).mp (mem_inter.mp hu0m).1).2.symm
        have hsumOdd : ∑ u ∈ C, degIn G C u = 2 * C.card - 1 := by
          rw [← add_sum_erase C _ hu0C, hCdeg u0 hu0C, ite_eq_left hu0p]
          have hrest : ∑ u ∈ C.erase u0, degIn G C u = ∑ _u ∈ C.erase u0, 2 :=
            sum_congr rfl fun u hu => by
              have hnotup : ¬ G.Adj u p := fun hup => by
                have hm : u ∈ nbrsIn G K p ∩ C := mem_inter.mpr ⟨(mem_nbrsIn G).mpr ⟨hCK (mem_of_mem_erase hu), hup.symm⟩, mem_of_mem_erase hu⟩
                exact (mem_erase.mp hu).1 (mem_singleton.mp (hu0eq ▸ hm))
              rw [hCdeg u (mem_of_mem_erase hu), ite_eq_right hnotup]
          rw [hrest, sum_const, smul_eq_mul, card_erase_of_mem hu0C]
          have hpos : 1 ≤ C.card := card_pos.mpr ⟨u0, hu0C⟩; omega
        -- On the other hand, `∑ u ∈ C, degIn G C u` is EVEN (handshaking on the bipartite set `C ⊆ K`!)!
        obtain ⟨B0, hB0K, hB0i, hB0ci⟩ := hBipP
        have hCsplit : (C ∩ B0) ∪ (C \ B0) = C := by ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        have hCdisj : Disjoint (C ∩ B0) (C \ B0) := Finset.disjoint_left.mpr fun z h1' h2' => (mem_sdiff.mp h2').2 (mem_inter.mp h1').2
        have hCbi := sum_degIn_bipartite_eq G hCdisj (fun a ha b hb => hB0i a (mem_inter.mp ha).2 b (mem_inter.mp hb).2)
          (fun a ha b hb => hB0ci a (mem_sdiff.mpr ⟨hCK (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩)
            b (mem_sdiff.mpr ⟨hCK (mem_sdiff.mp hb).1, (mem_sdiff.mp hb).2⟩))
        have hsumEven : ∑ u ∈ C, degIn G C u = 2 * ∑ a ∈ C ∩ B0, degIn G C a := by
          have := sum_union hCdisj (f := fun u => degIn G C u)
          rw [hCsplit] at this hCbi; omega
        have hpos : 1 ≤ C.card := card_pos.mpr ⟨u0, hu0C⟩
        omega
  -- Now `f0` splits `K` into `(K0, K1)` of equal size `(k, k)`!
  set K0 := colorClassOn K f0 0
  set K1 := colorClassOn K f0 1
  have hK01disj : Disjoint K0 K1 := Finset.disjoint_left.mpr fun z h1 h2 => by
    have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; exact absurd this (by decide)
  have hK01eq : K0 ∪ K1 = K := by
    ext z; simp only [K0, K1, colorClassOn, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hz
      rcases fin2_cases (f0 z) with hf | hf
      · exact Or.inl ⟨hz, hf⟩
      · exact Or.inr ⟨hz, hf⟩
  have hKne : K.Nonempty := by
    obtain ⟨u, hu⟩ := card_pos.mp (by have := hQdeg p hpQ; unfold degIn at this; omega : 0 < (nbrsIn G Q p).card)
    exact ⟨u, mem_erase.mpr ⟨G.ne_of_adj ((mem_nbrsIn G).mp hu).2.symm, ((mem_nbrsIn G).mp hu).1⟩⟩
  have hK01bal := deg2_bipartite_comp_balance G hK01disj
    (fun a ha b hb hab => hf0.1 a (hKsubD0 (mem_filter.mp ha).1) b (hKsubD0 (mem_filter.mp hb).1) hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    (fun a ha b hb hab => hf0.1 a (hKsubD0 (mem_filter.mp ha).1) b (hKsubD0 (mem_filter.mp hb).1) hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    (hK01eq.symm ▸ hKne)
    (hK01eq.symm ▸ hKconn)
    (fun x hx => hK01eq.symm ▸ (degIn_mono G (erase_subset p Q) x).trans (hQdeg x (mem_of_mem_erase (hK01eq ▸ hx))).le)
  have hK0card : K0.card = k := by
    have := card_union_of_disjoint hK01disj; rw [hK01eq, hKcard] at this; omega
  -- Balance `Q.erase v` (order `2k`, bipartite, `Δ ≤ 2`)!
  have hQvBip := oddCycle_erase_bipartite G hQdeg hQconn hpQ hvQ hBipP
  have hQvCard : (Q.erase v).card = 2 * k := by rw [card_erase_of_mem hvQ, hQk]; omega
  obtain ⟨PQ, hPQsub, hPQc, hPQi, hPQci⟩ := deg2_bipartite_balanced G hQvCard hQvBip
    (fun x hx => (degIn_mono G (erase_subset v Q) x).trans (hQdeg x (mem_of_mem_erase hx)).le)
  -- Combine `colorClassOn (D0 \ K) f0 0` (size `s - k`) with `PQ` (size `k`)!
  set Rest := D0 \ K
  have hUeq : D.erase v = Rest ∪ Q.erase v := by
    ext x; simp only [D, Rest, K, mem_erase, mem_insert, mem_union, mem_sdiff]
    by_cases hxv : x = v
    · subst x
      by_cases hvp : v = p
      · subst v; simp [hpNotD0]
      · simp [hvp, hvQ]
    · by_cases hxp : x = p
      · subst x; simp [hxv, hpNotD0, hpQ]
      · by_cases hxQ : x ∈ Q
        · simp [hxv, hxp, hxQ, hKsubD0 (mem_erase.mpr ⟨hxp, hxQ⟩)]
        · simp [hxv, hxp, hxQ]
  have hDisjRQ : Disjoint Rest (Q.erase v) := Finset.disjoint_left.mpr fun x hxR hxQ => by
    obtain ⟨hxD0, hxNK⟩ := mem_sdiff.mp hxR
    have hxp : x ≠ p := fun e => hpNotD0 (e ▸ hxD0)
    exact hxNK (mem_erase.mpr ⟨hxp, mem_of_mem_erase hxQ⟩)
  have hNoEdgeRQ : ∀ x ∈ Q.erase v, ∀ y ∈ Rest, ¬ G.Adj x y := fun x hx y hy hxy => by
    have hyQ : y ∈ Q := hQcl x (mem_of_mem_erase hx) y (mem_insert_of_mem (sdiff_subset hy)) hxy
    have hyp : y ≠ p := fun e => hpNotD0 (e ▸ sdiff_subset hy)
    exact (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨hyp, hyQ⟩)
  have hRest0c : (colorClassOn Rest f0 0).card = s - k := by
    have hsplit : colorClassOn Rest f0 0 ∪ K0 = colorClassOn D0 f0 0 := by
      ext x; simp only [Rest, K0, colorClassOn, mem_union, mem_filter, mem_sdiff]
      by_cases hxK : x ∈ K
      · simp [hxK, hKsubD0 hxK]
      · simp [hxK]
    have hdisj : Disjoint (colorClassOn Rest f0 0) K0 :=
      Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
    have := card_union_of_disjoint hdisj; rw [hsplit, hf0c 0, hK0card] at this; omega
  have hUcard : (D.erase v).card = 2 * s := by
    rw [card_erase_of_mem (hQsub hvQ), card_insert_of_notMem hpNotD0, hD0card]; omega
  have hkLeS : k ≤ s := by have := card_le_card hKsubD0; rw [hKcard, hD0card] at this; omega
  have hSubU : colorClassOn Rest f0 0 ∪ PQ ⊆ D.erase v := by
    rw [hUeq]; exact union_subset (Subset.trans (filter_subset _ _) subset_union_left) (Subset.trans hPQsub subset_union_right)
  refine equalTwo_of_bipartite_half G hUcard hSubU
    (by
      have hdisj : Disjoint (colorClassOn Rest f0 0) PQ := Disjoint.mono (filter_subset _ _) hPQsub hDisjRQ
      rw [card_union_of_disjoint hdisj, hRest0c, hPQc]; omega) ?_ ?_
  · intro x hx y hy hxy
    rcases mem_union.mp hx with hxR | hxQ <;> rcases mem_union.mp hy with hyR | hyQ
    · exact hf0.1 x (sdiff_subset (mem_filter.mp hxR).1) y (sdiff_subset (mem_filter.mp hyR).1) hxy
        ((mem_filter.mp hxR).2.trans (mem_filter.mp hyR).2.symm)
    · exact hNoEdgeRQ y (hPQsub hyQ) x (mem_filter.mp hxR).1 hxy.symm
    · exact hNoEdgeRQ x (hPQsub hxQ) y (mem_filter.mp hyR).1 hxy
    · exact hPQi x hxQ y hyQ hxy
  · have hCompEq : D.erase v \ (colorClassOn Rest f0 0 ∪ PQ) = colorClassOn Rest f0 1 ∪ (Q.erase v \ PQ) := by
      rw [hUeq]; ext x; simp only [colorClassOn, mem_sdiff, mem_union, mem_filter]
      by_cases hxR : x ∈ Rest
      · have hxNQ : x ∉ Q.erase v := Finset.disjoint_left.mp hDisjRQ hxR
        have hxNPQ : x ∉ PQ := fun h => hxNQ (hPQsub h)
        rcases fin2_cases (f0 x) with hf | hf <;> simp [hxR, hxNQ, hxNPQ, hf]
      · simp [hxR]
    rw [hCompEq]; intro x hx y hy hxy
    rcases mem_union.mp hx with hxR | hxQ <;> rcases mem_union.mp hy with hyR | hyQ
    · exact hf0.1 x (sdiff_subset (mem_filter.mp hxR).1) y (sdiff_subset (mem_filter.mp hyR).1) hxy
        ((mem_filter.mp hxR).2.trans (mem_filter.mp hyR).2.symm)
    · exact hNoEdgeRQ y (sdiff_subset hyQ) x (mem_filter.mp hxR).1 hxy.symm
    · exact hNoEdgeRQ x (sdiff_subset hxQ) y (mem_filter.mp hyR).1 hxy
    · exact hPQci x hxQ y hyQ hxy

/-! ### Marked Exit and 3-Case Solo Exit for `(r, a, b) = (4, 2, 2)` -/

/-- Computable selector for a color distinct from `iS`. -/
def other1_fn (iS : Fin 4) : Fin 4 :=
  if iS = 0 then 1 else 0

lemma other1_fn_ne (iS : Fin 4) : iS ≠ other1_fn iS := by
  fin_cases iS <;> decide

/-- Computable selector for two distinct colors missing `{iS, iX}`. -/
def other2_fn (iS iX : Fin 4) : Fin 4 × Fin 4 :=
  match iS.val, iX.val with
  | 0, 1 => (2, 3) | 0, 2 => (1, 3) | 0, 3 => (1, 2)
  | 1, 0 => (2, 3) | 1, 2 => (0, 3) | 1, 3 => (0, 2)
  | 2, 0 => (1, 3) | 2, 1 => (0, 3) | 2, 3 => (0, 1)
  | 3, 0 => (1, 2) | 3, 1 => (0, 2) | 3, 2 => (0, 1)
  | _, _ => (0, 1)

lemma other2_fn_spec (iS iX : Fin 4) (hne : iS ≠ iX) :
    let (c0, c1) := other2_fn iS iX
    c0 ≠ iS ∧ c0 ≠ iX ∧ c1 ≠ iS ∧ c1 ≠ iX ∧ c0 ≠ c1 ∧
      ∀ k : Fin 4, k = iS ∨ k = iX ∨ k = c0 ∨ k = c1 := by
  fin_cases iS <;> fin_cases iX <;> try exact (hne rfl).elim
  all_goals exact ⟨by decide, by decide, by decide, by decide, by decide, fun k => by fin_cases k <;> decide⟩

/-- Pick two distinct colors `other2 iS iX : Fin 2 → Fin 4` missing `{iS, iX}` (`iS ≠ iX`). -/
lemma exists_other2 (iS iX : Fin 4) (hne : iS ≠ iX) :
    ∃ (c0 c1 : Fin 4), c0 ≠ iS ∧ c0 ≠ iX ∧ c1 ≠ iS ∧ c1 ≠ iX ∧ c0 ≠ c1 ∧
      ∀ k : Fin 4, k = iS ∨ k = iX ∨ k = c0 ∨ k = c1 :=
  ⟨(other2_fn iS iX).1, (other2_fn iS iX).2, other2_fn_spec iS iX hne⟩

/-- Computable assembly of a 4-coloring from 4 sets and 4 color labels. -/
def coloring_of_four_parts_fn (C0 C1 C2 _C3 : Finset (Fin N)) (i0 i1 i2 i3 : Fin 4) :
    Fin N → Fin 4 :=
  fun u => if u ∈ C0 then i0 else if u ∈ C1 then i1 else if u ∈ C2 then i2 else i3

lemma coloring_of_four_parts_fn_spec (G : SimpleGraph (Fin N))
    {V C0 C1 C2 C3 : Finset (Fin N)} {i0 i1 i2 i3 : Fin 4}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (hSub : C0 ⊆ V ∧ C1 ⊆ V ∧ C2 ⊆ V ∧ C3 ⊆ V)
    (hCov : ∀ u ∈ V, u ∈ C0 ∨ u ∈ C1 ∨ u ∈ C2 ∨ u ∈ C3)
    (hDisj : Disjoint C0 C1 ∧ Disjoint C0 C2 ∧ Disjoint C0 C3 ∧ Disjoint C1 C2 ∧ Disjoint C1 C3 ∧ Disjoint C2 C3)
    (hInd : IsIndep G C0 ∧ IsIndep G C1 ∧ IsIndep G C2 ∧ IsIndep G C3) :
    let g := coloring_of_four_parts_fn C0 C1 C2 C3 i0 i1 i2 i3
    IsProperOn G V 4 g ∧
      colorClassOn V g i0 = C0 ∧ colorClassOn V g i1 = C1 ∧
      colorClassOn V g i2 = C2 ∧ colorClassOn V g i3 = C3 := by
  let g := coloring_of_four_parts_fn C0 C1 C2 C3 i0 i1 i2 i3
  have hcl0 : colorClassOn V g i0 = C0 := by
    ext u; simp only [colorClassOn, mem_filter, g, coloring_of_four_parts_fn]
    by_cases h0 : u ∈ C0
    · simp [h0, hSub.1 h0]
    · by_cases h1 : u ∈ C1
      · simp [h0, h1, h01.symm]
      · by_cases h2 : u ∈ C2
        · simp [h0, h1, h2, h02.symm]
        · simp [h0, h1, h2, h03.symm]
  have hcl1 : colorClassOn V g i1 = C1 := by
    ext u; simp only [colorClassOn, mem_filter, g, coloring_of_four_parts_fn]
    by_cases h0 : u ∈ C0
    · simp [h0, h01, Finset.disjoint_left.mp hDisj.1 h0]
    · by_cases h1 : u ∈ C1
      · simp [h0, h1, hSub.2.1 h1]
      · by_cases h2 : u ∈ C2
        · simp [h0, h1, h2, h12.symm]
        · simp [h0, h1, h2, h13.symm]
  have hcl2 : colorClassOn V g i2 = C2 := by
    ext u; simp only [colorClassOn, mem_filter, g, coloring_of_four_parts_fn]
    by_cases h0 : u ∈ C0
    · simp [h0, h02, Finset.disjoint_left.mp hDisj.2.1 h0]
    · by_cases h1 : u ∈ C1
      · simp [h0, h1, h12, Finset.disjoint_left.mp hDisj.2.2.2.1 h1]
      · by_cases h2 : u ∈ C2
        · simp [h0, h1, h2, hSub.2.2.1 h2]
        · simp [h0, h1, h2, h23.symm]
  have hcl3 : colorClassOn V g i3 = C3 := by
    ext u; simp only [colorClassOn, mem_filter, g, coloring_of_four_parts_fn]
    by_cases h0 : u ∈ C0
    · simp [h0, h03, Finset.disjoint_left.mp hDisj.2.2.1 h0]
    · by_cases h1 : u ∈ C1
      · simp [h0, h1, h13, Finset.disjoint_left.mp hDisj.2.2.2.2.1 h1]
      · by_cases h2 : u ∈ C2
        · simp [h0, h1, h2, h23, Finset.disjoint_left.mp hDisj.2.2.2.2.2 h2]
        · constructor
          · rintro ⟨huV, _⟩
            rcases hCov u huV with h | h | h | h
            · exact (h0 h).elim
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact h
          · intro hu3; exact ⟨hSub.2.2.2 hu3, by simp [h0, h1, h2]⟩
  have hprop : IsProperOn G V 4 g := proper_of_indep_classes' G V g fun col => by
    have hall : ∀ k : Fin 4, k = i0 ∨ k = i1 ∨ k = i2 ∨ k = i3 := by
      fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;>
        first | exact (h01 rfl).elim | exact (h02 rfl).elim | exact (h03 rfl).elim |
                exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim |
                (intro k; fin_cases k <;> decide)
    rcases hall col with rfl | rfl | rfl | rfl
    · rw [hcl0]; exact hInd.1
    · rw [hcl1]; exact hInd.2.1
    · rw [hcl2]; exact hInd.2.2.1
    · rw [hcl3]; exact hInd.2.2.2
  exact ⟨hprop, hcl0, hcl1, hcl2, hcl3⟩

/-- Assemble a 4-coloring from 4 pairwise disjoint independent sets covering `V`. -/
lemma coloring_of_four_parts (G : SimpleGraph (Fin N))
    {V C0 C1 C2 C3 : Finset (Fin N)} {i0 i1 i2 i3 : Fin 4}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (hSub : C0 ⊆ V ∧ C1 ⊆ V ∧ C2 ⊆ V ∧ C3 ⊆ V)
    (hCov : ∀ u ∈ V, u ∈ C0 ∨ u ∈ C1 ∨ u ∈ C2 ∨ u ∈ C3)
    (hDisj : Disjoint C0 C1 ∧ Disjoint C0 C2 ∧ Disjoint C0 C3 ∧ Disjoint C1 C2 ∧ Disjoint C1 C3 ∧ Disjoint C2 C3)
    (hInd : IsIndep G C0 ∧ IsIndep G C1 ∧ IsIndep G C2 ∧ IsIndep G C3) :
    ∃ g : Fin N → Fin 4, IsProperOn G V 4 g ∧
      colorClassOn V g i0 = C0 ∧ colorClassOn V g i1 = C1 ∧
      colorClassOn V g i2 = C2 ∧ colorClassOn V g i3 = C3 :=
  ⟨_, coloring_of_four_parts_fn_spec G h01 h02 h03 h12 h13 h23 hSub hCov hDisj hInd⟩

/-- Computable marked exit for `(r, a, b) = (4, 2, 2)`. -/
def markedExitFourA2_fn (S X D' : Finset (Fin N)) (v c : Fin N) (f : Fin N → Fin 2) :
    Fin N → Fin 4 :=
  coloring_of_four_parts_fn (insert c S) (insert v (X.erase c))
    (colorClassOn D' f 0) (colorClassOn D' f 1) 0 1 2 3

theorem markedExitFourA2_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X : Finset (Fin N)} {s : ℕ} {v c : Fin N} {f : Fin N → Fin 2}
    (hSt : TwoAccState4 G V s S X) (hvD : v ∈ V \ (S ∪ X))
    (hvsol : IsSoloAt G X v c) (hcMark : degIn G S c = 0)
    (hsize : ((V \ (S ∪ X)).erase v).card = 2 * s)
    (hf : IsEqualOn G ((V \ (S ∪ X)).erase v) 2 f) :
    IsEqualOn G V 4 (markedExitFourA2_fn S X ((V \ (S ∪ X)).erase v) v c f) := by
  set D := V \ (S ∪ X)
  set D' := D.erase v
  have hf_c : ∀ j : Fin 2, (colorClassOn D' f j).card = s := equalOn_class_card (by decide) hsize hf
  set S' := insert c S
  set X' := insert v (X.erase c)
  set P0 := colorClassOn D' f 0
  set P1 := colorClassOn D' f 1
  have hcX : c ∈ X := hvsol.1
  have hcNotS : c ∉ S := Finset.disjoint_right.mp hSt.2.2.1 hcX
  have hvNotX : v ∉ X := fun h => (mem_sdiff.mp hvD).2 (mem_union_right _ h)
  have hvNotS : v ∉ S := fun h => (mem_sdiff.mp hvD).2 (mem_union_left _ h)
  have hS'ind : IsIndep G S' := fun x hx y hy hxy => by
    rcases mem_insert.mp hx with hxc | hx' <;> rcases mem_insert.mp hy with hyc | hy'
    · rw [hxc, hyc] at hxy; exact G.loopless.irrefl _ hxy
    · rw [hxc] at hxy; have : y ∈ nbrsIn G S c := (mem_nbrsIn G).mpr ⟨hy', hxy⟩
      have := card_pos.mpr ⟨y, this⟩; unfold degIn at hcMark; omega
    · rw [hyc] at hxy; have : x ∈ nbrsIn G S c := (mem_nbrsIn G).mpr ⟨hx', hxy.symm⟩
      have := card_pos.mpr ⟨x, this⟩; unfold degIn at hcMark; omega
    · exact hSt.2.2.2.2.2.1 x hx' y hy' hxy
  have hX'ind : IsIndep G X' := fun x hx y hy hxy => by
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact G.loopless.irrefl _ hxy
    · exact (mem_erase.mp hy').1 (isSoloAt_unique G hvsol (mem_erase.mp hy').2 hxy)
    · exact (mem_erase.mp hx').1 (isSoloAt_unique G hvsol (mem_erase.mp hx').2 hxy.symm)
    · exact hSt.2.2.2.2.2.2.1 x (mem_erase.mp hx').2 y (mem_erase.mp hy').2 hxy
  have hP0i : IsIndep G P0 := fun x hx y hy hxy =>
    hf.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hP1i : IsIndep G P1 := fun x hx y hy hxy =>
    hf.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hD'subV : D' ⊆ V := Subset.trans (erase_subset _ _) sdiff_subset
  have ⟨hprop, h0, h1, h2, h3⟩ := coloring_of_four_parts_fn_spec G (C0 := S') (C1 := X') (C2 := P0) (C3 := P1)
    (i0 := 0) (i1 := 1) (i2 := 2) (i3 := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨insert_subset (hSt.2.1 hcX) hSt.1, insert_subset (mem_sdiff.mp hvD).1 (Subset.trans (erase_subset _ _) hSt.2.1),
      Subset.trans (filter_subset _ _) hD'subV, Subset.trans (filter_subset _ _) hD'subV⟩
    (fun u huV => by
      by_cases huc : u = c; · subst huc; exact Or.inl (mem_insert_self _ _)
      by_cases huS : u ∈ S; · exact Or.inl (mem_insert_of_mem huS)
      by_cases huX : u ∈ X; · exact Or.inr (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨huc, huX⟩)))
      by_cases huv : u = v; · subst huv; exact Or.inr (Or.inl (mem_insert_self _ _))
      have huD' : u ∈ D' := mem_erase.mpr ⟨huv, mem_sdiff.mpr ⟨huV, by simp [huS, huX]⟩⟩
      match hfu : f u with
      | ⟨0, _⟩ => exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨huD', hfu⟩)))
      | ⟨1, _⟩ => exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨huD', hfu⟩))))
    ⟨Finset.disjoint_left.mpr fun u h1 h2 => by
        rcases mem_insert.mp h1 with rfl | huS <;> rcases mem_insert.mp h2 with h2' | huX
        · exact hvNotX (h2' ▸ hcX)
        · exact (mem_erase.mp huX).1 rfl
        · exact hvNotS (h2' ▸ huS)
        · exact Finset.disjoint_left.mp hSt.2.2.1 huS (mem_erase.mp huX).2,
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have huD := mem_of_mem_erase (mem_filter.mp h2).1
        rcases mem_insert.mp h1 with rfl | huS
        · exact (mem_sdiff.mp huD).2 (mem_union_right _ hcX)
        · exact (mem_sdiff.mp huD).2 (mem_union_left _ huS),
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have huD := mem_of_mem_erase (mem_filter.mp h2).1
        rcases mem_insert.mp h1 with rfl | huS
        · exact (mem_sdiff.mp huD).2 (mem_union_right _ hcX)
        · exact (mem_sdiff.mp huD).2 (mem_union_left _ huS),
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have huD' := (mem_filter.mp h2).1
        rcases mem_insert.mp h1 with rfl | huX
        · exact (mem_erase.mp huD').1 rfl
        · exact (mem_sdiff.mp (mem_of_mem_erase huD')).2 (mem_union_right _ (mem_erase.mp huX).2),
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have huD' := (mem_filter.mp h2).1
        rcases mem_insert.mp h1 with rfl | huX
        · exact (mem_erase.mp huD').1 rfl
        · exact (mem_sdiff.mp (mem_of_mem_erase huD')).2 (mem_union_right _ (mem_erase.mp huX).2),
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; exact absurd this (by decide)⟩
    ⟨hS'ind, hX'ind, hP0i, hP1i⟩
  unfold markedExitFourA2_fn
  set g := coloring_of_four_parts_fn S' X' P0 P1 0 1 2 3
  have hcards : ∀ col : Fin 4, (colorClassOn V g col).card = s := fun col => by
    fin_cases col
    · change (colorClassOn V g 0).card = s; rw [h0, card_insert_of_notMem hcNotS]; exact hSt.2.2.2.1
    · change (colorClassOn V g 1).card = s
      rw [h1, card_insert_of_notMem (fun h => hvNotX (mem_erase.mp h).2), card_erase_of_mem hcX,
        Nat.sub_add_cancel (card_pos.mpr ⟨c, hcX⟩)]; exact hSt.2.2.2.2.1
    · change (colorClassOn V g 2).card = s; rw [h2]; exact hf_c 0
    · change (colorClassOn V g 3).card = s; rw [h3]; exact hf_c 1
  exact ⟨hprop, fun i j => by rw [hcards i, hcards j]⟩

/-- **Marked exit for `(r, a, b) = (4, 2, 2)`**:
If `v ∈ D` is solo at a marked vertex `c ∈ X` (`degIn G S c = 0`), and `D.erase v` admits an equal
2-coloring `f`, then moving `c` to `S` and `v` to `X` gives an **EQUAL 4-coloring** of `G[V]`! -/
theorem markedExitFourA2 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X : Finset (Fin N)} {s : ℕ} {v c : Fin N} {f : Fin N → Fin 2}
    (hSt : TwoAccState4 G V s S X) (hvD : v ∈ V \ (S ∪ X))
    (hvsol : IsSoloAt G X v c) (hcMark : degIn G S c = 0)
    (hsize : ((V \ (S ∪ X)).erase v).card = 2 * s)
    (hf : IsEqualOn G ((V \ (S ∪ X)).erase v) 2 f) :
    ∃ g : Fin N → Fin 4, IsEqualOn G V 4 g :=
  ⟨_, markedExitFourA2_fn_spec G hSt hvD hvsol hcMark hsize hf⟩

/-- Computable three-case solo exit for `(r, a, b) = (4, 2, 2)` under `Θ ≤ 8, Δ ≤ 5`. -/
def soloExitFourA2_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X : Finset (Fin N)) (iS : Fin 4) (v w c : Fin N) (f : Fin N → Fin 2) :
    Fin N → Fin 4 :=
  let D' := (V \ (S ∪ X)).erase v
  let X' := insert v (X.erase c)
  let iX := other1_fn iS
  let (c0, c1) := other2_fn iS iX
  let m := ((List.finRange N).find? (fun x => decide (x ∈ X ∧ degIn G S x = 0))).getD c
  if ∀ u ∈ colorClassOn D' f 0, ¬ G.Adj c u then
    coloring_of_four_parts_fn S X' (insert c (colorClassOn D' f 0)) (colorClassOn D' f 1) iS iX c0 c1
  else if ∀ u ∈ colorClassOn D' f 1, ¬ G.Adj c u then
    coloring_of_four_parts_fn S X' (insert c (colorClassOn D' f 1)) (colorClassOn D' f 0) iS iX c0 c1
  else
    let j : Fin 2 := if (nbrsIn G (colorClassOn D' f (f w)) c).card = 1 then f w else if f w = 0 then 1 else 0
    let j' : Fin 2 := if j = 0 then 1 else 0
    let u := ((List.finRange N).find? (fun x => decide (x ∈ nbrsIn G (colorClassOn D' f j) c))).getD w
    if ∀ z ∈ X'.erase m, ¬ G.Adj u z then
      coloring_of_four_parts_fn (insert m S) (insert u (X'.erase m))
        (insert c ((colorClassOn D' f j).erase u)) (colorClassOn D' f j') 0 1 2 3
    else
      coloring_of_four_parts_fn (insert m S) (insert w (X'.erase m))
        (insert c ((colorClassOn D' f j).erase u)) (insert u ((colorClassOn D' f j').erase w)) 0 1 2 3

theorem soloExitFourA2_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X : Finset (Fin N)} {s : ℕ} {iS : Fin 4} {v w c : Fin N} {f : Fin N → Fin 2}
    (hs : 1 ≤ s) (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt : TwoAccState4 G V s S X)
    (hvD : v ∈ V \ (S ∪ X)) (hwD : w ∈ V \ (S ∪ X)) (hvw : v ≠ w) (hna : ¬ G.Adj v w)
    (hvsol : IsSoloAt G X v c) (hwsol : IsSoloAt G X w c)
    (hcUnmark : 1 ≤ degIn G S c)
    (hsize : ((V \ (S ∪ X)).erase v).card = 2 * s)
    (hf : IsEqualOn G ((V \ (S ∪ X)).erase v) 2 f) :
    let g := soloExitFourA2_fn G V S X iS v w c f
    IsEqualOn G V 4 g ∨
      ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card := by
  unfold soloExitFourA2_fn
  set D := V \ (S ∪ X)
  set D' := D.erase v
  have hf_c : ∀ j : Fin 2, (colorClassOn D' f j).card = s := equalOn_class_card (by decide) hsize hf
  set X' := insert v (X.erase c)
  have hcX : c ∈ X := hvsol.1
  have hvNotX : v ∉ X := fun h => (mem_sdiff.mp hvD).2 (mem_union_right _ h)
  have hvNotS : v ∉ S := fun h => (mem_sdiff.mp hvD).2 (mem_union_left _ h)
  have hwD' : w ∈ D' := mem_erase.mpr ⟨hvw.symm, hwD⟩
  have hD'subV : D' ⊆ V := Subset.trans (erase_subset _ _) sdiff_subset
  have hX'subV : X' ⊆ V := insert_subset (mem_sdiff.mp hvD).1 (Subset.trans (erase_subset _ _) hSt.2.1)
  have hX'card : X'.card = s := by
    rw [card_insert_of_notMem (fun h => hvNotX (mem_erase.mp h).2), card_erase_of_mem hcX,
      Nat.sub_add_cancel (card_pos.mpr ⟨c, hcX⟩)]; exact hSt.2.2.2.2.1
  have hX'ind : IsIndep G X' := fun x hx y hy hxy => by
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact G.loopless.irrefl _ hxy
    · exact (mem_erase.mp hy').1 (isSoloAt_unique G hvsol (mem_erase.mp hy').2 hxy)
    · exact (mem_erase.mp hx').1 (isSoloAt_unique G hvsol (mem_erase.mp hx').2 hxy.symm)
    · exact hSt.2.2.2.2.2.2.1 x (mem_erase.mp hx').2 y (mem_erase.mp hy').2 hxy
  set m := ((List.finRange N).find? (fun x => decide (x ∈ X ∧ degIn G S x = 0))).getD c
  have hmSpec : m ∈ X ∧ degIn G S m = 0 := by
    obtain ⟨m0, hm0X, hm0S⟩ := hSt.2.2.2.2.2.2.2.1
    cases hmf : (List.finRange N).find? (fun x => decide (x ∈ X ∧ degIn G S x = 0)) with
    | none =>
        have hb := List.find?_eq_none.mp hmf m0 (List.mem_finRange m0)
        simp [hm0X, hm0S] at hb
    | some m1 =>
        have hmEq : m = m1 := by dsimp only [m]; rw [hmf]; rfl
        have hs1 := List.find?_some hmf
        rw [hmEq]; simpa using hs1
  obtain ⟨hmX, hmS0⟩ := hmSpec
  have hmc : m ≠ c := fun e => by rw [e] at hmS0; omega
  have hmX' : m ∈ X' := mem_insert_of_mem (mem_erase.mpr ⟨hmc, hmX⟩)
  have hmNoS : ∀ z ∈ S, ¬ G.Adj m z := fun z hz hmz => by
    have := card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hz, hmz⟩⟩; unfold degIn at hmS0; omega
  have hwNoX' : ∀ z ∈ X', ¬ G.Adj w z := fun z hz hwz => by
    rcases mem_insert.mp hz with rfl | hz'
    · exact hna hwz.symm
    · exact (mem_erase.mp hz').1 (isSoloAt_unique G hwsol (mem_erase.mp hz').2 hwz)
  have hDisjSX' : Disjoint S X' := Finset.disjoint_right.mpr fun u hu => by
    rcases mem_insert.mp hu with rfl | hu'; exact hvNotS; exact Finset.disjoint_right.mp hSt.2.2.1 (mem_erase.mp hu').2
  have hDisjSD' : Disjoint S D' := Finset.disjoint_right.mpr fun u hu => (mem_sdiff.mp (mem_of_mem_erase hu)).2 ∘ mem_union_left _
  have hDisjX'D' : Disjoint X' D' := Finset.disjoint_left.mpr fun u hu1 hu2 => by
    rcases mem_insert.mp hu1 with rfl | hu'
    · exact (mem_erase.mp hu2).1 rfl
    · exact (mem_sdiff.mp (mem_of_mem_erase hu2)).2 (mem_union_right _ (mem_erase.mp hu').2)
  have hcNotS : c ∉ S := Finset.disjoint_right.mp hSt.2.2.1 hcX
  have hcNotX' : c ∉ X' := fun h => by
    rcases mem_insert.mp h with h1 | h2; exact hvNotX (h1 ▸ hcX); exact (mem_erase.mp h2).1 rfl
  have hcNotD' : c ∉ D' := fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 (mem_union_right _ hcX)
  set iX := other1_fn iS
  have hiXS : iS ≠ iX := other1_fn_ne iS
  set c0 := (other2_fn iS iX).1
  set c1 := (other2_fn iS iX).2
  have ⟨hc0S, hc0X, hc1S, hc1X, hc01, hall4⟩ := other2_fn_spec iS iX hiXS
  -- Helper for Case 1 (missing balanced class `j`):
  have hCase1 : ∀ (j j' : Fin 2), j ≠ j' → (∀ u ∈ colorClassOn D' f j, ¬ G.Adj c u) →
      let g := coloring_of_four_parts_fn S X' (insert c (colorClassOn D' f j)) (colorClassOn D' f j') iS iX c0 c1
      IsEqualOn G V 4 g ∨ ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card := by
    intro j j' hjj' hj
    have hD'split : ∀ u ∈ D', u ∈ colorClassOn D' f j ∨ u ∈ colorClassOn D' f j' := fun u hu => by
      fin_cases j <;> fin_cases j' <;> try exact (hjj' rfl).elim
      · match hfu : f u with
        | ⟨0, _⟩ => exact Or.inl (mem_filter.mpr ⟨hu, hfu⟩)
        | ⟨1, _⟩ => exact Or.inr (mem_filter.mpr ⟨hu, hfu⟩)
      · match hfu : f u with
        | ⟨0, _⟩ => exact Or.inr (mem_filter.mpr ⟨hu, hfu⟩)
        | ⟨1, _⟩ => exact Or.inl (mem_filter.mpr ⟨hu, hfu⟩)
    set Cj := insert c (colorClassOn D' f j)
    set Cj' := colorClassOn D' f j'
    have ⟨hprop, hScl, hXcl, hJcl, hJ'cl⟩ := coloring_of_four_parts_fn_spec G (C0 := S) (C1 := X') (C2 := Cj) (C3 := Cj')
      (i0 := iS) (i1 := iX) (i2 := c0) (i3 := c1) hiXS hc0S.symm hc1S.symm hc0X.symm hc1X.symm hc01
      ⟨hSt.1, hX'subV, insert_subset (hSt.2.1 hcX) (Subset.trans (filter_subset _ _) hD'subV),
        Subset.trans (filter_subset _ _) hD'subV⟩
      (fun u huV => by
        by_cases huc : u = c; · exact Or.inr (Or.inr (Or.inl (huc ▸ mem_insert_self _ _)))
        by_cases huS : u ∈ S; · exact Or.inl huS
        by_cases huX : u ∈ X; · exact Or.inr (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨huc, huX⟩)))
        by_cases huv : u = v; · exact Or.inr (Or.inl (huv ▸ mem_insert_self _ _))
        rcases hD'split u (mem_erase.mpr ⟨huv, mem_sdiff.mpr ⟨huV, by simp [huS, huX]⟩⟩) with h1 | h2
        · exact Or.inr (Or.inr (Or.inl (mem_insert_of_mem h1)))
        · exact Or.inr (Or.inr (Or.inr h2)))
      ⟨hDisjSX',
        Finset.disjoint_right.mpr fun u hu => by
          rcases mem_insert.mp hu with rfl | hu'; exact hcNotS; exact Finset.disjoint_right.mp hDisjSD' (mem_filter.mp hu').1,
        Disjoint.mono_right (filter_subset _ _) hDisjSD',
        Finset.disjoint_right.mpr fun u hu => by
          rcases mem_insert.mp hu with rfl | hu'; exact hcNotX'; exact Finset.disjoint_right.mp hDisjX'D' (mem_filter.mp hu').1,
        Disjoint.mono_right (filter_subset _ _) hDisjX'D',
        Finset.disjoint_left.mpr fun u h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hu'
          · exact hcNotD' (mem_filter.mp h2).1
          · exact hjj' ((mem_filter.mp hu').2.symm.trans (mem_filter.mp h2).2)⟩
      ⟨hSt.2.2.2.2.2.1, hX'ind,
        fun x hx y hy hxy => by
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact G.loopless.irrefl _ hxy
          · exact hj y hy' hxy
          · exact hj x hx' hxy.symm
          · exact hf.1 x (mem_filter.mp hx').1 y (mem_filter.mp hy').1 hxy ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm),
        fun x hx y hy hxy => hf.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)⟩
    set g := coloring_of_four_parts_fn S X' Cj Cj' iS iX c0 c1
    have hacc := accessibleClasses_spec G V 4 g iS
    have hiXacc : iX ∈ accessibleClasses G V 4 g iS := by
      by_contra hnot
      obtain ⟨z, hzS, hmz⟩ := hacc.2.1 iX hnot iS hacc.1 m (hXcl.symm ▸ hmX')
      exact hmNoS z (hScl ▸ hzS) hmz
    have hgwAcc : g w ∈ accessibleClasses G V 4 g iS := by
      by_contra hnot
      obtain ⟨z, hzX, hwz⟩ := hacc.2.1 (g w) hnot iX hiXacc w (mem_filter.mpr ⟨hD'subV hwD', rfl⟩)
      exact hwNoX' z (hXcl ▸ hzX) hwz
    have hgwNeS : g w ≠ iS := fun e => Finset.disjoint_left.mp hDisjSD' (hScl ▸ mem_filter.mpr ⟨hD'subV hwD', e⟩) hwD'
    have hgwNeX : g w ≠ iX := fun e => Finset.disjoint_left.mp hDisjX'D' (hXcl ▸ mem_filter.mpr ⟨hD'subV hwD', e⟩) hwD'
    have hsub3 : ({iS, iX, g w} : Finset (Fin 4)) ⊆ accessibleClasses G V 4 g iS :=
      insert_subset hacc.1 (insert_subset hiXacc (singleton_subset_iff.mpr hgwAcc))
    have hcard3 : ({iS, iX, g w} : Finset (Fin 4)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hiXS, hgwNeS.symm]), card_pair hgwNeX.symm]
    refine Or.inr ⟨c0, ⟨hprop, hc0S.symm, hScl.symm ▸ hSt.2.2.2.1, ?_, fun k hk1 hk2 => ?_⟩, hcard3 ▸ card_le_card hsub3⟩
    · rw [hJcl]; simp only [Cj]
      have hnc : c ∉ colorClassOn D' f j := fun h => hcNotD' (mem_filter.mp h).1
      rw [card_insert_of_notMem hnc, hf_c j]
    · rcases hall4 k with rfl | rfl | rfl | rfl
      · exact (hk1 rfl).elim
      · rw [hXcl]; exact hX'card
      · exact (hk2 rfl).elim
      · change (colorClassOn V g c1).card = s; rw [hJ'cl]; exact hf_c j'
  dsimp only
  by_cases hMiss0 : ∀ u ∈ colorClassOn D' f 0, ¬ G.Adj c u
  · rw [ite_eq_left hMiss0]; exact hCase1 0 1 (by decide) hMiss0
  rw [ite_eq_right hMiss0]
  by_cases hMiss1 : ∀ u ∈ colorClassOn D' f 1, ¬ G.Adj c u
  · rw [ite_eq_left hMiss1]; exact hCase1 1 0 (by decide) hMiss1
  rw [ite_eq_right hMiss1]
  have hMiss : ∀ j : Fin 2, ∃ u ∈ colorClassOn D' f j, G.Adj c u := fun j => by
    fin_cases j
    · push Not at hMiss0; exact hMiss0
    · push Not at hMiss1; exact hMiss1
  have hcDegD' : degIn G D' c ≤ 3 := by
    obtain ⟨s0, hs0⟩ := card_pos.mp hcUnmark
    have ⟨hs0S, hcs0⟩ := (mem_nbrsIn G).mp hs0
    have hvs0 : v ≠ s0 := fun e => hvNotS (e ▸ hs0S)
    have hsub : ({v, s0} : Finset (Fin N)) ∪ nbrsIn G D' c ⊆ nbrsIn G V c := by
      intro x hx; rcases mem_union.mp hx with h1 | h2
      · rcases mem_insert.mp h1 with rfl | h1'
        · exact (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hvD).1, hvsol.2.1.symm⟩
        · have hxEq : x = s0 := mem_singleton.mp h1'; subst hxEq; exact (mem_nbrsIn G).mpr ⟨hSt.1 hs0S, hcs0⟩
      · exact (mem_nbrsIn G).mpr ⟨hD'subV ((mem_nbrsIn G).mp h2).1, ((mem_nbrsIn G).mp h2).2⟩
    have hdisj : Disjoint ({v, s0} : Finset (Fin N)) (nbrsIn G D' c) := Finset.disjoint_left.mpr fun x h1 h2 => by
      have hxD' := ((mem_nbrsIn G).mp h2).1
      rcases mem_insert.mp h1 with rfl | h1'
      · exact (mem_erase.mp hxD').1 rfl
      · exact Finset.disjoint_left.mp hDisjSD' ((mem_singleton.mp h1') ▸ hs0S) hxD'
    have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_pair hvs0] at hle
    have h5 := hDeg5 c (hSt.2.1 hcX); unfold degIn at h5 ⊢; omega
  have hsumC : (nbrsIn G (colorClassOn D' f 0) c).card + (nbrsIn G (colorClassOn D' f 1) c).card = degIn G D' c := by
    have hunion : nbrsIn G (colorClassOn D' f 0) c ∪ nbrsIn G (colorClassOn D' f 1) c = nbrsIn G D' c := by
      ext u; simp only [mem_union, mem_nbrsIn, colorClassOn, mem_filter]
      constructor
      · rintro (⟨⟨hu, _⟩, h⟩ | ⟨⟨hu, _⟩, h⟩) <;> exact ⟨hu, h⟩
      · rintro ⟨hu, h⟩
        rcases fin2_cases (f u) with hf' | hf'
        · exact Or.inl ⟨⟨hu, hf'⟩, h⟩
        · exact Or.inr ⟨⟨hu, hf'⟩, h⟩
    have hdisj : Disjoint (nbrsIn G (colorClassOn D' f 0) c) (nbrsIn G (colorClassOn D' f 1) c) :=
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have := (mem_filter.mp ((mem_nbrsIn G).mp h1).1).2.symm.trans (mem_filter.mp ((mem_nbrsIn G).mp h2).1).2
        exact absurd this (by decide)
    unfold degIn; rw [← hunion, card_union_of_disjoint hdisj]
  have hge1 : ∀ j : Fin 2, 1 ≤ (nbrsIn G (colorClassOn D' f j) c).card := fun j => by
    obtain ⟨u, hu, hcu⟩ := hMiss j; exact card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨hu, hcu⟩⟩
  set j : Fin 2 := if (nbrsIn G (colorClassOn D' f (f w)) c).card = 1 then f w else if f w = 0 then 1 else 0
  set j' : Fin 2 := if j = 0 then 1 else 0
  have hjj' : j ≠ j' := by rcases fin2_cases j with h | h <;> simp [j', h]
  have hj1 : (nbrsIn G (colorClassOn D' f j) c).card = 1 := by
    by_cases hw1 : (nbrsIn G (colorClassOn D' f (f w)) c).card = 1
    · have hje : j = f w := by dsimp only [j]; rw [ite_eq_left hw1]
      rw [hje]; exact hw1
    · have hfw2 : 2 ≤ (nbrsIn G (colorClassOn D' f (f w)) c).card := by have := hge1 (f w); omega
      have h0 := hge1 0; have h1 := hge1 1
      rcases fin2_cases (f w) with hf' | hf'
      · have hje : j = 1 := by dsimp only [j]; rw [ite_eq_right hw1, ite_eq_left hf']
        rw [hf'] at hfw2; rw [hje]; omega
      · have hje : j = 0 := by dsimp only [j]; rw [ite_eq_right hw1, ite_eq_right (by rw [hf']; decide)]
        rw [hf'] at hfw2; rw [hje]; omega
  have hPref : j ≠ f w → j' = f w ∧ 2 ≤ (nbrsIn G (colorClassOn D' f (f w)) c).card := fun hjne => by
    have hw1 : (nbrsIn G (colorClassOn D' f (f w)) c).card ≠ 1 := fun h => hjne (by dsimp only [j]; rw [ite_eq_left h])
    refine ⟨?_, by have := hge1 (f w); omega⟩
    rcases fin2_cases (f w) with hf' | hf'
    · have hje : j = 1 := by dsimp only [j]; rw [ite_eq_right hw1, ite_eq_left hf']
      dsimp only [j']; rw [hje, ite_eq_right (by decide), hf']
    · have hje : j = 0 := by dsimp only [j]; rw [ite_eq_right hw1, ite_eq_right (by rw [hf']; decide)]
      dsimp only [j']; rw [hje, ite_eq_left rfl, hf']
  set u := ((List.finRange N).find? (fun x => decide (x ∈ nbrsIn G (colorClassOn D' f j) c))).getD w
  have huNbr : nbrsIn G (colorClassOn D' f j) c = {u} := by
    obtain ⟨u0, hu0⟩ := card_eq_one.mp hj1
    cases huf : (List.finRange N).find? (fun x => decide (x ∈ nbrsIn G (colorClassOn D' f j) c)) with
    | none =>
        have hb := List.find?_eq_none.mp huf u0 (List.mem_finRange u0)
        simp [hu0] at hb
    | some u1 =>
        have hu1m : u1 ∈ nbrsIn G (colorClassOn D' f j) c := by have := List.find?_some huf; simpa using this
        have huEq : u = u1 := by simp [u, huf]
        rw [hu0] at hu1m ⊢; rw [huEq, mem_singleton.mp hu1m]
  have ⟨huCl, hcu⟩ := (mem_nbrsIn G).mp (huNbr ▸ mem_singleton_self u)
  have ⟨huD', hfu⟩ := mem_filter.mp huCl
  have hcu_only : ∀ x ∈ (colorClassOn D' f j).erase u, ¬ G.Adj c x := fun x hx hcx =>
    (mem_erase.mp hx).1 (mem_singleton.mp (huNbr ▸ (mem_nbrsIn G).mpr ⟨(mem_erase.mp hx).2, hcx⟩))
  have hD'split : ∀ x ∈ D', x ∈ colorClassOn D' f j ∨ x ∈ colorClassOn D' f j' := fun x hx => by
    by_cases hfx : f x = j
    · exact Or.inl (mem_filter.mpr ⟨hx, hfx⟩)
    · refine Or.inr (mem_filter.mpr ⟨hx, ?_⟩)
      rcases fin2_cases (f x) with h1 | h1 <;> rcases fin2_cases j with h2 | h2 <;>
        rcases fin2_cases j' with h3 | h3 <;> simp_all
  by_cases huNoX' : ∀ z ∈ X'.erase m, ¬ G.Adj u z
  · rw [ite_eq_left huNoX']
    set S'' := insert m S
    set X'' := insert u (X'.erase m)
    set Cj := insert c ((colorClassOn D' f j).erase u)
    set Cj' := colorClassOn D' f j'
    have hmNotS : m ∉ S := Finset.disjoint_right.mp hSt.2.2.1 hmX
    have huNotX' : u ∉ X' := Finset.disjoint_right.mp hDisjX'D' huD'
    have huNotS : u ∉ S := Finset.disjoint_right.mp hDisjSD' huD'
    have hS''i : IsIndep G S'' := fun x hx y hy hxy => by
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact G.loopless.irrefl _ hxy
      · exact hmNoS y hy' hxy
      · exact hmNoS x hx' hxy.symm
      · exact hSt.2.2.2.2.2.1 x hx' y hy' hxy
    have hX''i : IsIndep G X'' := fun x hx y hy hxy => by
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact G.loopless.irrefl _ hxy
      · exact huNoX' y hy' hxy
      · exact huNoX' x hx' hxy.symm
      · exact hX'ind x (mem_of_mem_erase hx') y (mem_of_mem_erase hy') hxy
    have hCji : IsIndep G Cj := fun x hx y hy hxy => by
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact G.loopless.irrefl _ hxy
      · exact hcu_only y hy' hxy
      · exact hcu_only x hx' hxy.symm
      · exact hf.1 x (mem_filter.mp (mem_of_mem_erase hx')).1 y (mem_filter.mp (mem_of_mem_erase hy')).1 hxy
          ((mem_filter.mp (mem_of_mem_erase hx')).2.trans (mem_filter.mp (mem_of_mem_erase hy')).2.symm)
    have hCj'i : IsIndep G Cj' := fun x hx y hy hxy =>
      hf.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have ⟨hprop, h0, h1, h2, h3⟩ := coloring_of_four_parts_fn_spec G (C0 := S'') (C1 := X'') (C2 := Cj) (C3 := Cj')
      (i0 := 0) (i1 := 1) (i2 := 2) (i3 := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨insert_subset (hSt.2.1 hmX) hSt.1, insert_subset (hD'subV huD') (Subset.trans (erase_subset _ _) hX'subV),
        insert_subset (hSt.2.1 hcX) (Subset.trans (erase_subset _ _) (Subset.trans (filter_subset _ _) hD'subV)),
        Subset.trans (filter_subset _ _) hD'subV⟩
      (fun x hxV => by
        by_cases hxm : x = m; · exact Or.inl (hxm ▸ mem_insert_self _ _)
        by_cases hxS : x ∈ S; · exact Or.inl (mem_insert_of_mem hxS)
        by_cases hxc : x = c; · exact Or.inr (Or.inr (Or.inl (hxc ▸ mem_insert_self _ _)))
        by_cases hxX : x ∈ X; · exact Or.inr (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨hxm, mem_insert_of_mem (mem_erase.mpr ⟨hxc, hxX⟩)⟩)))
        by_cases hxv : x = v; · exact Or.inr (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨hxm, hxv ▸ mem_insert_self _ _⟩)))
        by_cases hxu : x = u; · exact Or.inr (Or.inl (hxu ▸ mem_insert_self _ _))
        rcases hD'split x (mem_erase.mpr ⟨hxv, mem_sdiff.mpr ⟨hxV, by simp [hxS, hxX]⟩⟩) with h1 | h2
        · exact Or.inr (Or.inr (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨hxu, h1⟩))))
        · exact Or.inr (Or.inr (Or.inr h2)))
      ⟨Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hxS <;> rcases mem_insert.mp h2 with h2' | hxX
          · exact huNotX' (h2'.symm ▸ hmX')
          · exact (mem_erase.mp hxX).1 rfl
          · exact huNotS (h2' ▸ hxS)
          · exact Finset.disjoint_left.mp hDisjSX' hxS (mem_of_mem_erase hxX),
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hxS <;> rcases mem_insert.mp h2 with h2' | hxD
          · exact hmc h2'
          · exact Finset.disjoint_left.mp hDisjX'D' hmX' (mem_filter.mp (mem_of_mem_erase hxD)).1
          · exact hcNotS (h2' ▸ hxS)
          · exact Finset.disjoint_left.mp hDisjSD' hxS (mem_filter.mp (mem_of_mem_erase hxD)).1,
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hxS
          · exact Finset.disjoint_left.mp hDisjX'D' hmX' (mem_filter.mp h2).1
          · exact Finset.disjoint_left.mp hDisjSD' hxS (mem_filter.mp h2).1,
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hxX <;> rcases mem_insert.mp h2 with h2' | hxD
          · exact hcNotD' (h2' ▸ huD')
          · exact (mem_erase.mp hxD).1 rfl
          · exact hcNotX' (h2' ▸ mem_of_mem_erase hxX)
          · exact Finset.disjoint_left.mp hDisjX'D' (mem_of_mem_erase hxX) (mem_filter.mp (mem_of_mem_erase hxD)).1,
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hxX
          · exact hjj' (hfu.symm.trans (mem_filter.mp h2).2)
          · exact Finset.disjoint_left.mp hDisjX'D' (mem_of_mem_erase hxX) (mem_filter.mp h2).1,
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | hxD
          · exact hcNotD' (mem_filter.mp h2).1
          · exact hjj' ((mem_filter.mp (mem_of_mem_erase hxD)).2.symm.trans (mem_filter.mp h2).2)⟩
      ⟨hS''i, hX''i, hCji, hCj'i⟩
    set g := coloring_of_four_parts_fn S'' X'' Cj Cj' 0 1 2 3
    have hcards : ∀ col : Fin 4, (colorClassOn V g col).card = s := fun col => by
      fin_cases col
      · change (colorClassOn V g 0).card = s; rw [h0, card_insert_of_notMem hmNotS]; exact hSt.2.2.2.1
      · change (colorClassOn V g 1).card = s
        rw [h1, card_insert_of_notMem (fun h => huNotX' (mem_of_mem_erase h)), card_erase_of_mem hmX',
          hX'card, Nat.sub_add_cancel hs]
      · change (colorClassOn V g 2).card = s
        rw [h2]; simp only [Cj]
        have hnc : c ∉ (colorClassOn D' f j).erase u := fun h => hcNotD' (mem_filter.mp (mem_of_mem_erase h)).1
        rw [card_insert_of_notMem hnc, card_erase_of_mem huCl, hf_c j, Nat.sub_add_cancel hs]
      · change (colorClassOn V g 3).card = s; rw [h3]; exact hf_c j'
    exact Or.inl ⟨hprop, fun i1 i2 => by rw [hcards i1, hcards i2]⟩
  rw [ite_eq_right huNoX']
  push Not at huNoX'
  obtain ⟨zX, hzX, huzX⟩ := huNoX'
  have huNeW : u ≠ w := fun e => hwNoX' zX (mem_of_mem_erase hzX) (e ▸ huzX)
  have hjNeW : j ≠ f w := fun e => by
    have hwIn : w ∈ nbrsIn G (colorClassOn D' f j) c := (mem_nbrsIn G).mpr ⟨mem_filter.mpr ⟨hwD', e.symm⟩, hwsol.2.1.symm⟩
    exact huNeW (mem_singleton.mp (huNbr ▸ hwIn)).symm
  obtain ⟨hj'Eq, hfwGe2⟩ := hPref hjNeW
  have hcDeg5 : degIn G V c = 5 := by
    have h3 : 3 ≤ degIn G D' c := by
      have h0 := hge1 0; have h1 := hge1 1
      rcases fin2_cases (f w) with hf' | hf' <;> rw [hf'] at hfwGe2 <;> omega
    have hsub : ({v} : Finset (Fin N)) ∪ nbrsIn G S c ∪ nbrsIn G D' c ⊆ nbrsIn G V c := by
      intro x hx; rcases mem_union.mp hx with h1 | h3'
      · rcases mem_union.mp h1 with h1a | h1b
        · have hxEq : x = v := mem_singleton.mp h1a; subst hxEq
          exact (mem_nbrsIn G).mpr ⟨(mem_sdiff.mp hvD).1, hvsol.2.1.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨hSt.1 ((mem_nbrsIn G).mp h1b).1, ((mem_nbrsIn G).mp h1b).2⟩
      · exact (mem_nbrsIn G).mpr ⟨hD'subV ((mem_nbrsIn G).mp h3').1, ((mem_nbrsIn G).mp h3').2⟩
    have hd1 : Disjoint ({v} : Finset (Fin N)) (nbrsIn G S c) :=
      Finset.disjoint_left.mpr fun x h1 h2 => hvNotS ((mem_singleton.mp h1) ▸ ((mem_nbrsIn G).mp h2).1)
    have hd2 : Disjoint (({v} : Finset (Fin N)) ∪ nbrsIn G S c) (nbrsIn G D' c) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_union.mp h1 with h1a | h1b
        · exact (mem_erase.mp ((mem_nbrsIn G).mp h2).1).1 (mem_singleton.mp h1a)
        · exact Finset.disjoint_left.mp hDisjSD' ((mem_nbrsIn G).mp h1b).1 ((mem_nbrsIn G).mp h2).1
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton] at hle
    have h5 := hDeg5 c (hSt.2.1 hcX); unfold degIn at hcUnmark h3 h5 ⊢; omega
  have huDeg3 : degIn G V u ≤ 3 := by have := hOre c (hSt.2.1 hcX) u (hD'subV huD') hcu; omega
  have huNoD' : ∀ x ∈ D', ¬ G.Adj u x := fun x hx hux => by
    obtain ⟨zS, hzS⟩ := card_pos.mp (hSt.2.2.2.2.2.2.2.2 u (mem_of_mem_erase huD')).1
    have ⟨hzSS, huzS⟩ := (mem_nbrsIn G).mp hzS
    have h4 : ({c, zX, zS, x} : Finset (Fin N)) ⊆ nbrsIn G V u :=
      insert_subset ((mem_nbrsIn G).mpr ⟨hSt.2.1 hcX, hcu.symm⟩)
        (insert_subset ((mem_nbrsIn G).mpr ⟨hX'subV (mem_of_mem_erase hzX), huzX⟩)
          (insert_subset ((mem_nbrsIn G).mpr ⟨hSt.1 hzSS, huzS⟩)
            (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hD'subV hx, hux⟩))))
    have hne1 : c ≠ zX := fun e => hcNotX' (e ▸ mem_of_mem_erase hzX)
    have hne2 : c ≠ zS := fun e => hcNotS (e ▸ hzSS)
    have hne3 : c ≠ x := fun e => hcNotD' (e ▸ hx)
    have hne4 : zX ≠ zS := fun e => Finset.disjoint_left.mp hDisjSX' (e ▸ hzSS) (mem_of_mem_erase hzX)
    have hne5 : zX ≠ x := fun e => Finset.disjoint_left.mp hDisjX'D' (mem_of_mem_erase hzX) (e ▸ hx)
    have hne6 : zS ≠ x := fun e => Finset.disjoint_left.mp hDisjSD' hzSS (e ▸ hx)
    have hcard4 : ({c, zX, zS, x} : Finset (Fin N)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hne1, hne2, hne3]), card_insert_of_notMem (by simp [hne4, hne5]), card_pair hne6]
    have := card_le_card h4; rw [hcard4] at this; unfold degIn at huDeg3; omega
  set S'' := insert m S
  set X'' := insert w (X'.erase m)
  set Cj := insert c ((colorClassOn D' f j).erase u)
  set Cj' := insert u ((colorClassOn D' f j').erase w)
  have hmNotS : m ∉ S := Finset.disjoint_right.mp hSt.2.2.1 hmX
  have hwNotX' : w ∉ X' := Finset.disjoint_right.mp hDisjX'D' hwD'
  have hwNotS : w ∉ S := Finset.disjoint_right.mp hDisjSD' hwD'
  have hwCl : w ∈ colorClassOn D' f j' := mem_filter.mpr ⟨hwD', hj'Eq.symm⟩
  have ⟨hprop, h0, h1, h2, h3⟩ := coloring_of_four_parts_fn_spec G (C0 := S'') (C1 := X'') (C2 := Cj) (C3 := Cj')
    (i0 := 0) (i1 := 1) (i2 := 2) (i3 := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨insert_subset (hSt.2.1 hmX) hSt.1, insert_subset (hD'subV hwD') (Subset.trans (erase_subset _ _) hX'subV),
      insert_subset (hSt.2.1 hcX) (Subset.trans (erase_subset _ _) (Subset.trans (filter_subset _ _) hD'subV)),
      insert_subset (hD'subV huD') (Subset.trans (erase_subset _ _) (Subset.trans (filter_subset _ _) hD'subV))⟩
    (fun x hxV => by
      by_cases hxm : x = m; · exact Or.inl (hxm ▸ mem_insert_self _ _)
      by_cases hxS : x ∈ S; · exact Or.inl (mem_insert_of_mem hxS)
      by_cases hxc : x = c; · exact Or.inr (Or.inr (Or.inl (hxc ▸ mem_insert_self _ _)))
      by_cases hxX : x ∈ X; · exact Or.inr (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨hxm, mem_insert_of_mem (mem_erase.mpr ⟨hxc, hxX⟩)⟩)))
      by_cases hxv : x = v; · exact Or.inr (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨hxm, hxv ▸ mem_insert_self _ _⟩)))
      by_cases hxw : x = w; · exact Or.inr (Or.inl (hxw ▸ mem_insert_self _ _))
      by_cases hxu : x = u; · exact Or.inr (Or.inr (Or.inr (hxu ▸ mem_insert_self _ _)))
      rcases hD'split x (mem_erase.mpr ⟨hxv, mem_sdiff.mpr ⟨hxV, by simp [hxS, hxX]⟩⟩) with h1 | h2
      · exact Or.inr (Or.inr (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨hxu, h1⟩))))
      · exact Or.inr (Or.inr (Or.inr (mem_insert_of_mem (mem_erase.mpr ⟨hxw, h2⟩)))))
    ⟨Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | hxS <;> rcases mem_insert.mp h2 with h2' | hxX
        · exact hwNotX' (h2'.symm ▸ hmX')
        · exact (mem_erase.mp hxX).1 rfl
        · exact hwNotS (h2' ▸ hxS)
        · exact Finset.disjoint_left.mp hDisjSX' hxS (mem_of_mem_erase hxX),
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | hxS <;> rcases mem_insert.mp h2 with h2' | hxD
        · exact hmc h2'
        · exact Finset.disjoint_left.mp hDisjX'D' hmX' (mem_filter.mp (mem_of_mem_erase hxD)).1
        · exact hcNotS (h2' ▸ hxS)
        · exact Finset.disjoint_left.mp hDisjSD' hxS (mem_filter.mp (mem_of_mem_erase hxD)).1,
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | hxS <;> rcases mem_insert.mp h2 with h2' | hxD
        · exact Finset.disjoint_left.mp hDisjX'D' hmX' (h2' ▸ huD')
        · exact Finset.disjoint_left.mp hDisjX'D' hmX' (mem_filter.mp (mem_of_mem_erase hxD)).1
        · exact Finset.disjoint_left.mp hDisjSD' hxS (h2' ▸ huD')
        · exact Finset.disjoint_left.mp hDisjSD' hxS (mem_filter.mp (mem_of_mem_erase hxD)).1,
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | hxX <;> rcases mem_insert.mp h2 with h2' | hxD
        · exact hcNotD' (h2' ▸ hwD')
        · exact hjj' ((mem_filter.mp (mem_of_mem_erase hxD)).2.symm.trans hj'Eq.symm)
        · exact hcNotX' (h2' ▸ mem_of_mem_erase hxX)
        · exact Finset.disjoint_left.mp hDisjX'D' (mem_of_mem_erase hxX) (mem_filter.mp (mem_of_mem_erase hxD)).1,
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | hxX <;> rcases mem_insert.mp h2 with h2' | hxD
        · exact huNeW h2'.symm
        · exact (mem_erase.mp hxD).1 rfl
        · exact Finset.disjoint_left.mp hDisjX'D' (mem_of_mem_erase hxX) (h2' ▸ huD')
        · exact Finset.disjoint_left.mp hDisjX'D' (mem_of_mem_erase hxX) (mem_filter.mp (mem_of_mem_erase hxD)).1,
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | hxD <;> rcases mem_insert.mp h2 with h2' | hxD'
        · exact hcNotD' (h2' ▸ huD')
        · exact hcNotD' (mem_filter.mp (mem_of_mem_erase hxD')).1
        · exact (mem_erase.mp hxD).1 h2'
        · exact hjj' ((mem_filter.mp (mem_of_mem_erase hxD)).2.symm.trans (mem_filter.mp (mem_of_mem_erase hxD')).2)⟩
    ⟨fun x hx y hy hxy => by
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact G.loopless.irrefl _ hxy
        · exact hmNoS y hy' hxy
        · exact hmNoS x hx' hxy.symm
        · exact hSt.2.2.2.2.2.1 x hx' y hy' hxy,
      fun x hx y hy hxy => by
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact G.loopless.irrefl _ hxy
        · exact hwNoX' y (mem_of_mem_erase hy') hxy
        · exact hwNoX' x (mem_of_mem_erase hx') hxy.symm
        · exact hX'ind x (mem_of_mem_erase hx') y (mem_of_mem_erase hy') hxy,
      fun x hx y hy hxy => by
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact G.loopless.irrefl _ hxy
        · exact hcu_only y hy' hxy
        · exact hcu_only x hx' hxy.symm
        · exact hf.1 x (mem_filter.mp (mem_of_mem_erase hx')).1 y (mem_filter.mp (mem_of_mem_erase hy')).1 hxy
            ((mem_filter.mp (mem_of_mem_erase hx')).2.trans (mem_filter.mp (mem_of_mem_erase hy')).2.symm),
      fun x hx y hy hxy => by
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact G.loopless.irrefl _ hxy
        · exact huNoD' y (mem_filter.mp (mem_of_mem_erase hy')).1 hxy
        · exact huNoD' x (mem_filter.mp (mem_of_mem_erase hx')).1 hxy.symm
        · exact hf.1 x (mem_filter.mp (mem_of_mem_erase hx')).1 y (mem_filter.mp (mem_of_mem_erase hy')).1 hxy
            ((mem_filter.mp (mem_of_mem_erase hx')).2.trans (mem_filter.mp (mem_of_mem_erase hy')).2.symm)⟩
  set g := coloring_of_four_parts_fn S'' X'' Cj Cj' 0 1 2 3
  have hcards : ∀ col : Fin 4, (colorClassOn V g col).card = s := fun col => by
    fin_cases col
    · change (colorClassOn V g 0).card = s; rw [h0, card_insert_of_notMem hmNotS]; exact hSt.2.2.2.1
    · change (colorClassOn V g 1).card = s
      rw [h1, card_insert_of_notMem (fun h => hwNotX' (mem_of_mem_erase h)), card_erase_of_mem hmX',
        hX'card, Nat.sub_add_cancel hs]
    · change (colorClassOn V g 2).card = s
      have hnc : c ∉ (colorClassOn D' f j).erase u := fun h => hcNotD' (mem_filter.mp (mem_of_mem_erase h)).1
      rw [h2]; simp only [Cj]; rw [card_insert_of_notMem hnc, card_erase_of_mem huCl, hf_c j, Nat.sub_add_cancel hs]
    · change (colorClassOn V g 3).card = s
      have hnu : u ∉ (colorClassOn D' f j').erase w := fun h => hjj' (hfu.symm.trans (mem_filter.mp (mem_of_mem_erase h)).2)
      rw [h3]; simp only [Cj']; rw [card_insert_of_notMem hnu, card_erase_of_mem hwCl, hf_c j', Nat.sub_add_cancel hs]
  exact Or.inl ⟨hprop, fun i1 i2 => by rw [hcards i1, hcards i2]⟩

/-- **Three-case solo exit for `(r, a, b) = (4, 2, 2)` under `Θ ≤ 8, Δ ≤ 5`**:
Given unmarked `c ∈ X` (`1 ≤ degIn G S c`), nonadjacent solos `v, w ∈ D` at `c`, and an equal
2-coloring `f` of `D.erase v`, produces either an equal 4-coloring OR a near 4-coloring with
`≥ 3` accessible classes (via Case 1, Case 2, or Case 3 giving an immediate equal 4-coloring!). -/
theorem soloExitFourA2 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X : Finset (Fin N)} {s : ℕ} {iS : Fin 4} {v w c : Fin N} {f : Fin N → Fin 2}
    (hs : 1 ≤ s) (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt : TwoAccState4 G V s S X)
    (hvD : v ∈ V \ (S ∪ X)) (hwD : w ∈ V \ (S ∪ X)) (hvw : v ≠ w) (hna : ¬ G.Adj v w)
    (hvsol : IsSoloAt G X v c) (hwsol : IsSoloAt G X w c)
    (hcUnmark : 1 ≤ degIn G S c)
    (hsize : ((V \ (S ∪ X)).erase v).card = 2 * s)
    (hf : IsEqualOn G ((V \ (S ∪ X)).erase v) 2 f) :
    ∃ g : Fin N → Fin 4, IsEqualOn G V 4 g ∨
      ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card :=
  ⟨_, soloExitFourA2_fn_spec G hs hOre hDeg5 hSt hvD hwD hvw hna hvsol hwsol hcUnmark hsize hf⟩

/-- Basic state preservation under a single solo swap `(v, c)` at unmarked `c ∈ X` with no
nonadjacent solo partner `w ∈ D`. -/
lemma cleanSwapA2_state (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X : Finset (Fin N)} {s : ℕ} {v c : Fin N}
    (hSt : TwoAccState4 G V s S X) (hvD : v ∈ V \ (S ∪ X)) (hvsol : IsSoloAt G X v c)
    (hcUnmark : 1 ≤ degIn G S c)
    (hNoPartner : ∀ w ∈ (V \ (S ∪ X)).erase v, ¬ G.Adj v w → ¬ IsSoloAt G X w c) :
    let X' := insert v (X.erase c)
    TwoAccState4 G V s S X' ∧ V \ (S ∪ X') = insert c ((V \ (S ∪ X)).erase v) := by
  have hcX : c ∈ X := hvsol.1
  have hvNotX : v ∉ X := fun h => (mem_sdiff.mp hvD).2 (mem_union_right _ h)
  have hvNotS : v ∉ S := fun h => (mem_sdiff.mp hvD).2 (mem_union_left _ h)
  set X' := insert v (X.erase c)
  have hX'sub : X' ⊆ V := insert_subset (mem_sdiff.mp hvD).1 (Subset.trans (erase_subset _ _) hSt.2.1)
  have hDisj : Disjoint S X' := Finset.disjoint_right.mpr fun u hu => by
    rcases mem_insert.mp hu with rfl | hu'; exact hvNotS; exact Finset.disjoint_right.mp hSt.2.2.1 (mem_erase.mp hu').2
  have hX'card : X'.card = s := by
    rw [card_insert_of_notMem (fun h => hvNotX (mem_erase.mp h).2), card_erase_of_mem hcX,
      Nat.sub_add_cancel (card_pos.mpr ⟨c, hcX⟩)]; exact hSt.2.2.2.2.1
  have hX'ind : IsIndep G X' := fun x hx y hy hxy => by
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact G.loopless.irrefl _ hxy
    · exact (mem_erase.mp hy').1 (isSoloAt_unique G hvsol (mem_erase.mp hy').2 hxy)
    · exact (mem_erase.mp hx').1 (isSoloAt_unique G hvsol (mem_erase.mp hx').2 hxy.symm)
    · exact hSt.2.2.2.2.2.2.1 x (mem_erase.mp hx').2 y (mem_erase.mp hy').2 hxy
  have hMark : ∃ m ∈ X', degIn G S m = 0 := by
    obtain ⟨m, hmX, hm0⟩ := hSt.2.2.2.2.2.2.2.1
    exact ⟨m, mem_insert_of_mem (mem_erase.mpr ⟨fun e => by rw [e] at hm0; omega, hmX⟩), hm0⟩
  have hD'eq : V \ (S ∪ X') = insert c ((V \ (S ∪ X)).erase v) := by
    ext x; simp only [X', mem_sdiff, mem_union, mem_insert, mem_erase]
    by_cases hxc : x = c
    · subst x; simp [hSt.2.1 hcX, Finset.disjoint_right.mp hSt.2.2.1 hcX, show c ≠ v from fun h => hvNotX (h ▸ hcX)]
    · by_cases hxv : x = v
      · subst x; simp [hxc]
      · simp [hxc, hxv]
  have hDom : ∀ u ∈ V \ (S ∪ X'), 1 ≤ degIn G S u ∧ 1 ≤ degIn G X' u := fun u hu => by
    rw [hD'eq] at hu
    rcases mem_insert.mp hu with rfl | huD'
    · exact ⟨hcUnmark, card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨mem_insert_self v _, hvsol.2.1.symm⟩⟩⟩
    · have ⟨_, huD⟩ := mem_erase.mp huD'
      refine ⟨(hSt.2.2.2.2.2.2.2.2 u huD).1, ?_⟩
      by_cases huc : G.Adj u c
      · by_cases hdeg1 : degIn G X u = 1
        · have hvu : G.Adj v u := by by_contra hna; exact hNoPartner u huD' hna ⟨hcX, huc, hdeg1⟩
          exact card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨mem_insert_self v _, hvu.symm⟩⟩
        · have hge2 : 2 ≤ (nbrsIn G X u).card := by have := (hSt.2.2.2.2.2.2.2.2 u huD).2; unfold degIn at *; omega
          obtain ⟨z, hz, hzc⟩ := exists_mem_ne (by omega : 1 < (nbrsIn G X u).card) c
          exact card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hzc, ((mem_nbrsIn G).mp hz).1⟩), ((mem_nbrsIn G).mp hz).2⟩⟩
      · obtain ⟨z, hz⟩ := card_pos.mp (hSt.2.2.2.2.2.2.2.2 u huD).2
        have ⟨hzX, huz⟩ := (mem_nbrsIn G).mp hz
        exact card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun e => huc (e ▸ huz), hzX⟩), huz⟩⟩
  exact ⟨⟨hSt.1, hX'sub, hDisj, hSt.2.2.2.1, hX'card, hSt.2.2.2.2.2.1, hX'ind, hMark, hDom⟩, hD'eq⟩

/-! ### Bipartite-or-Odd-Cycle Dichotomy for `TwoAccState4` -/

/-- Helper: given a connected component `C` of a bipartite graph `D0` with shores `A, B`, and two
vertices `e1 ∈ A, e2 ∈ B` in opposite shores, there exists a simple path `P ⊆ C` from `e1` to `e2`
of even cardinality (`P.card ≥ 2`, `e1 ∈ P`, `e2 ∈ P`, `degIn G P e1 = 1`, `degIn G P e2 = 1`,
every internal vertex has `degIn G P z = 2`, and `P` is connected). -/
lemma exists_odd_len_path_between_shores (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C A : Finset (Fin N)} (hAC : A ⊆ C) (hAi : IsIndep G A) (hBi : IsIndep G (C \ A))
    (hCconn : ∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y)
    {e1 e2 : Fin N} (he1A : e1 ∈ A) (he2B : e2 ∈ C \ A) :
    ∃ P : Finset (Fin N), P ⊆ C ∧ e1 ∈ P ∧ e2 ∈ P ∧ Even P.card ∧
      degIn G P e1 = 1 ∧ degIn G P e2 = 1 ∧
      (∀ z ∈ P, z ≠ e1 → z ≠ e2 → degIn G P z = 2) ∧
      (∀ x ∈ P, ∀ y ∈ P, ReachIn G P x y) := by
  classical
  -- Inductively extract a list path from `ReachIn G C e1 e2`, then take a shortest such list!
  have hExList : ∃ L : List (Fin N), L.Nodup ∧ 2 ≤ L.length ∧
      L.head? = some e1 ∧ L.getLast? = some e2 ∧
      (∀ x ∈ L, x ∈ C) ∧
      ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1] := by
    have hWalk : ∀ {u v : Fin N}, ReachIn G C u v →
        ∃ L : List (Fin N), L ≠ [] ∧ L.head? = some u ∧ L.getLast? = some v ∧
          (∀ x ∈ L, x ∈ C) ∧ ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1] := by
      intro u v hr; induction hr with
      | refl hu => exact ⟨[u], by simp, rfl, rfl, fun x hx => (List.mem_singleton.mp hx) ▸ hu, fun i hi => by simp at hi⟩
      | @step w z _ hz hwz ih =>
        obtain ⟨L, hne, hh, hl, hsub, hadj⟩ := ih
        refine ⟨L ++ [z], by simp, by cases L with | nil => exact (hne rfl).elim | cons a tl => simpa using hh,
          by simp, fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2; exact hsub x h1; exact (List.mem_singleton.mp h2) ▸ hz,
          fun i hi => ?_⟩
        by_cases hlt : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hadj i hlt
        · have hieq : i + 1 = L.length := by simp at hi; omega
          have hiL : i < L.length := by omega
          rw [List.getElem_append_left hiL]
          have hget2 : (L ++ [z])[i + 1]'(by simp; omega) = z := by simp [hieq]
          rw [hget2]
          have hLw : L[i]'hiL = w := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : L.length - 1 < L.length)] at hl
            have h1 := Option.some.inj hl
            have hEq : i = L.length - 1 := by omega
            subst hEq; exact h1
          rwa [hLw]
    -- Shorten any walk to a Nodup walk of minimal length!
    have hMin : ∀ m : ℕ, ∀ L : List (Fin N), L.length ≤ m → L ≠ [] → L.head? = some e1 → L.getLast? = some e2 →
        (∀ x ∈ L, x ∈ C) → (∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) →
        ∃ L' : List (Fin N), L'.Nodup ∧ L' ≠ [] ∧ L'.head? = some e1 ∧ L'.getLast? = some e2 ∧
          (∀ x ∈ L', x ∈ C) ∧ ∀ (i : ℕ) (hi : i + 1 < L'.length), G.Adj L'[i] L'[i + 1] := by
      intro m; induction m with
      | zero => intro L hle hne; cases L with | nil => exact (hne rfl).elim | cons _ _ => simp at hle
      | succ m ih =>
        intro L hle hne hh hl hsub hadj
        by_cases hnd : L.Nodup
        · exact ⟨L, hnd, hne, hh, hl, hsub, hadj⟩
        · -- Find `i < j < L.length` with `L[i] = L[j]` and splice out `(i, j]`!
          have hexDup : ∃ i j : ℕ, ∃ (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = L[j] := by
            by_contra hno; push Not at hno
            apply hnd; rw [List.nodup_iff_injective_getElem]
            intro a b hab
            apply Fin.ext
            rcases lt_trichotomy a.val b.val with hlt | heq | hgt
            · exact (hno a.val b.val a.isLt b.isLt hlt hab).elim
            · exact heq
            · exact (hno b.val a.val b.isLt a.isLt hgt hab.symm).elim
          obtain ⟨i, j, hi, hj, hij, hEqij⟩ := hexDup
          let L' := L.take i ++ L.drop j
          have hlen' : L'.length = i + (L.length - j) := by
            have hmin : min i L.length = i := Nat.min_eq_left (le_of_lt hi)
            simp [L', List.length_take, List.length_drop, hmin]
          have hne' : L' ≠ [] := by intro h; have := congrArg List.length h; simp [hlen'] at this; omega
          have hh' : L'.head? = some e1 := by
            cases i with
            | zero =>
              have h0 : L[0]'(by omega) = e1 := by
                cases L with | nil => exact (hne rfl).elim | cons a tl => simpa using hh
              have hjL : L[j]'hj = e1 := hEqij.symm.trans h0
              simp only [L', List.take_zero, List.nil_append]
              rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hj, hjL]
            | succ i' =>
              have hti : (L.take (i' + 1)).head? = some e1 := by
                cases L with | nil => exact (hne rfl).elim | cons a tl => simpa using hh
              cases htk : L.take (i' + 1) with
              | nil => rw [htk] at hti; cases hti
              | cons a tl => simp only [L', htk, List.cons_append, List.head?_cons]; rw [htk] at hti; exact hti
          have hl' : L'.getLast? = some e2 := by
            have hdne : L.drop j ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
            rw [List.getLast?_append_of_ne_nil _ hdne]
            rw [List.getLast?_eq_getElem?, List.getElem?_drop, List.length_drop]
            rw [List.getLast?_eq_getElem?] at hl
            have : j + (L.length - j - 1) = L.length - 1 := by omega
            rwa [this]
          have hsub' : ∀ x ∈ L', x ∈ C := fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hsub x (List.mem_of_mem_take h1)
            · exact hsub x (List.mem_of_mem_drop h2)
          have hadj' : ∀ (t : ℕ) (ht : t + 1 < L'.length), G.Adj L'[t] L'[t + 1] := fun t ht => by
            by_cases ht1 : t + 1 < i
            · have h1 : L'[t] = L[t]'(by omega) := by
                simp only [L']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
              have h2 : L'[t + 1] = L[t + 1]'(by omega) := by
                simp only [L']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
              rw [h1, h2]; exact hadj t (by omega)
            · by_cases ht2 : t < i
              · have hteq : t + 1 = i := by omega
                have h1 : L'[t] = L[t]'(by omega) := by
                  simp only [L']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
                have h2 : L'[t + 1] = L[j]'hj := by
                  simp only [L']
                  rw [List.getElem_append_right (by simp [Nat.min_eq_left (le_of_lt hi)]; omega), List.getElem_drop]
                  congr 1; simp [Nat.min_eq_left (le_of_lt hi)]; omega
                rw [h1, h2, ← hEqij]; have := hadj t (by omega); simpa [hteq] using this
              · have hmin : min i L.length = i := Nat.min_eq_left (le_of_lt hi)
                have h1 : L'[t] = L[j + (t - i)]'(by omega) := by
                  simp only [L']
                  rw [List.getElem_append_right (by simp [hmin]; omega), List.getElem_drop]
                  congr 1; simp [hmin]
                have h2 : L'[t + 1] = L[j + (t - i) + 1]'(by omega) := by
                  simp only [L']
                  rw [List.getElem_append_right (by simp [hmin]; omega), List.getElem_drop]
                  congr 1; simp [hmin]; omega
                rw [h1, h2]; exact hadj (j + (t - i)) (by omega)
          exact ih L' (by omega) hne' hh' hl' hsub' hadj'
    obtain ⟨L0, hne0, hh0, hl0, hsub0, hadj0⟩ := hWalk (hCconn e1 (hAC he1A) e2 (sdiff_subset he2B))
    obtain ⟨L, hnd, hne, hh, hl, hsub, hadj⟩ := hMin L0.length L0 le_rfl hne0 hh0 hl0 hsub0 hadj0
    have hge2 : 2 ≤ L.length := by
      cases L with
      | nil => exact (hne rfl).elim
      | cons a tl =>
        cases tl with
        | nil =>
          simp at hh hl; exfalso; exact (mem_sdiff.mp he2B).2 (hl ▸ hh ▸ he1A)
        | cons _ _ => simp
    exact ⟨L, hnd, hge2, hh, hl, hsub, hadj⟩
  -- Take a MINIMUM-LENGTH Nodup path `L` from `e1` to `e2` in `C` (so `L` is CHORDLESS, hence induced path!)!
  let GoodLen (k : ℕ) : Prop := ∃ L : List (Fin N), L.length = k ∧ L.Nodup ∧ 2 ≤ L.length ∧
    L.head? = some e1 ∧ L.getLast? = some e2 ∧ (∀ x ∈ L, x ∈ C) ∧
    ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]
  have hExK : ∃ k, GoodLen k := by
    obtain ⟨L, h1, h2, h3, h4, h5, h6⟩ := hExList; exact ⟨L.length, L, rfl, h1, h2, h3, h4, h5, h6⟩
  let kMin := Nat.find hExK
  obtain ⟨L, hLlen, hnd, hge2, hh, hl, hsub, hadj⟩ := Nat.find_spec hExK
  -- Chordlessness: if `i + 1 < j < L.length`, then `¬ G.Adj L[i] L[j]` (else shortcut yields strictly shorter `GoodLen`)!
  have hNoChord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬ G.Adj L[i] L[j] := by
    intro i j hi hj hij hAdjIJ
    let L' := L.take (i + 1) ++ L.drop j
    have hmin1 : min (i + 1) L.length = i + 1 := Nat.min_eq_left (by omega)
    have hlen' : L'.length = i + 1 + (L.length - j) := by
      simp [L', List.length_take, List.length_drop, hmin1]
    have hltMin : L'.length < kMin := by omega
    apply Nat.find_min hExK hltMin
    refine ⟨L', rfl, ?_, by omega, ?_, ?_, fun x hx => ?_, fun t ht => ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd.take, hnd.drop, fun a ha b hb hab => ?_⟩
      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j1, hj1, hEqb⟩ := List.getElem_of_mem hb
      rw [List.getElem_take] at hab; rw [List.getElem_drop] at hEqb
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have h1 : (⟨i1, by simp only [List.length_take, hmin1] at hi1; omega⟩ : Fin L.length) = ⟨j + j1, by simp only [List.length_drop] at hj1; omega⟩ :=
        hinj (by simpa [hEqb] using hab)
      have hval : i1 = j + j1 := congrArg Fin.val h1
      have hi1lt : i1 < i + 1 := by simpa [List.length_take, hmin1] using hi1
      omega
    · have hti : (L.take (i + 1)).head? = some e1 := by
        cases L with | nil => simp at hge2 | cons a tl => simpa using hh
      cases htk : L.take (i + 1) with
      | nil => rw [htk] at hti; cases hti
      | cons a tl => simp only [L', htk, List.cons_append, List.head?_cons]; rw [htk] at hti; exact hti
    · have hdne : L.drop j ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      rw [List.getLast?_append_of_ne_nil _ hdne, List.getLast?_eq_getElem?, List.getElem?_drop, List.length_drop]
      rw [List.getLast?_eq_getElem?] at hl
      have : j + (L.length - j - 1) = L.length - 1 := by omega
      rwa [this]
    · rcases List.mem_append.mp hx with h1 | h2
      · exact hsub x (List.mem_of_mem_take h1)
      · exact hsub x (List.mem_of_mem_drop h2)
    · by_cases ht1 : t < i
      · have h1 : L'[t] = L[t]'(by omega) := by simp only [L']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        have h2 : L'[t + 1] = L[t + 1]'(by omega) := by simp only [L']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        rw [h1, h2]; exact hadj t (by omega)
      · by_cases ht2 : t = i
        · have h1 : L'[t] = L[i]'hi := by
            simp only [L']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]; congr 1
          have h2 : L'[t + 1] = L[j]'hj := by
            simp only [L']
            rw [List.getElem_append_right (by simp [Nat.min_eq_left (by omega : i + 1 ≤ L.length)]; omega), List.getElem_drop]
            congr 1; simp [Nat.min_eq_left (by omega : i + 1 ≤ L.length)]; omega
          rw [h1, h2]; exact hAdjIJ
        · have h1 : L'[t] = L[j + (t - (i + 1))]'(by omega) := by
            simp only [L']
            rw [List.getElem_append_right (by simp [hmin1]; omega), List.getElem_drop]
            congr 1; simp [hmin1]
          have h2 : L'[t + 1] = L[j + (t - (i + 1)) + 1]'(by omega) := by
            simp only [L']
            rw [List.getElem_append_right (by simp [hmin1]; omega), List.getElem_drop]
            congr 1; simp [hmin1]; omega
          rw [h1, h2]; exact hadj (j + (t - (i + 1))) (by omega)
  -- Check alternating shores along `L`: `Even i ↔ L[i] ∈ A`! Hence `L.length - 1` is ODD, so `Even L.length`!
  have hAlt : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ A ↔ Even i := by
    intro i; induction i with
    | zero =>
      intro hi; have h0 : L[0]'hi = e1 := by cases L with | nil => simp at hi | cons a tl => simpa using hh
      rw [h0]; exact iff_of_true he1A ⟨0, rfl⟩
    | succ i ih =>
      intro hi
      have hPrev := ih (by omega)
      have hAdj := hadj i hi
      constructor
      · intro hA
        have hNotPrev : L[i]'(by omega) ∉ A := fun h => hAi _ h _ hA hAdj
        have hOdd : Odd i := Nat.not_even_iff_odd.mp (fun h => hNotPrev (hPrev.mpr h))
        obtain ⟨m, hm⟩ := hOdd; exact ⟨m + 1, by omega⟩
      · intro hEv
        have hOdd : Odd i := by obtain ⟨m, hm⟩ := hEv; exact ⟨m - 1, by omega⟩
        have hNotPrev : L[i]'(by omega) ∉ A := fun h => by
          obtain ⟨m1, hm1⟩ := hPrev.mp h; obtain ⟨m2, hm2⟩ := hOdd; omega
        by_contra hNotA
        exact hBi _ (mem_sdiff.mpr ⟨hsub _ (List.getElem_mem (by omega)), hNotPrev⟩)
          _ (mem_sdiff.mpr ⟨hsub _ (List.getElem_mem hi), hNotA⟩) hAdj
  have hLastEq : L[L.length - 1]'(by omega) = e2 := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl; exact Option.some.inj hl
  have hHeadEq : L[0]'(by omega) = e1 := by cases L with | nil => simp at hge2 | cons a tl => simpa using hh
  have hEvenLen : Even L.length := by
    have hOddLast : Odd (L.length - 1) := Nat.not_even_iff_odd.mp fun hEv =>
      (mem_sdiff.mp he2B).2 (hLastEq ▸ (hAlt (L.length - 1) (by omega)).mpr hEv)
    obtain ⟨m, hm⟩ := hOddLast; exact ⟨m + 1, by omega⟩
  set P := L.toFinset
  have hPcard : P.card = L.length := List.toFinset_card_of_nodup hnd
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hNbrAt : ∀ (i : ℕ) (hi : i < L.length), ∀ z ∈ P, G.Adj L[i] z ↔
      (∃ h : 0 < i, z = L[i - 1]'(by omega)) ∨ (∃ h : i + 1 < L.length, z = L[i + 1]'h) := by
    intro i hi z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hz)
    constructor
    · intro hadjIJ
      by_cases hlt : j < i
      · by_cases h1 : j + 1 = i
        · left; refine ⟨by omega, ?_⟩; congr 1; omega
        · exact (hNoChord j i hj hi (by omega) hadjIJ.symm).elim
      · by_cases heq : j = i
        · subst heq; exact (G.loopless.irrefl _ hadjIJ).elim
        · by_cases h1 : i + 1 = j
          · right; refine ⟨by omega, ?_⟩; congr 1; omega
          · exact (hNoChord i j hi hj (by omega) hadjIJ).elim
    · rintro (⟨hpos, heq⟩ | ⟨hlt, heq⟩)
      · rw [heq]; have := hadj (i - 1) (by omega); simpa [Nat.sub_add_cancel hpos] using this.symm
      · rw [heq]; exact hadj i hlt
  refine ⟨P, fun x hx => hsub x (List.mem_toFinset.mp hx), List.mem_toFinset.mpr (hHeadEq ▸ List.getElem_mem (by omega)),
    List.mem_toFinset.mpr (hLastEq ▸ List.getElem_mem (by omega)), hPcard ▸ hEvenLen, ?_, ?_, ?_, ?_⟩
  · have hnbr : nbrsIn G P e1 = {L[1]'(by omega)} := by
      ext z; simp only [mem_nbrsIn, mem_singleton, ← hHeadEq]
      constructor
      · rintro ⟨hzP, h1z⟩; rcases (hNbrAt 0 (by omega) z hzP).mp h1z with ⟨h0, _⟩ | ⟨_, hEq⟩; omega; exact hEq
      · rintro rfl; exact ⟨List.mem_toFinset.mpr (List.getElem_mem (by omega)), hadj 0 (by omega)⟩
    unfold degIn; rw [hnbr, card_singleton]
  · have hnbr : nbrsIn G P e2 = {L[L.length - 2]'(by omega)} := by
      ext z; simp only [mem_nbrsIn, mem_singleton, ← hLastEq]
      constructor
      · rintro ⟨hzP, h2z⟩
        rcases (hNbrAt (L.length - 1) (by omega) z hzP).mp h2z with ⟨_, hEq⟩ | ⟨hgt, _⟩
        · simpa [show L.length - 1 - 1 = L.length - 2 by omega] using hEq
        · omega
      · rintro rfl
        refine ⟨List.mem_toFinset.mpr (List.getElem_mem (by omega)), ?_⟩
        have := hadj (L.length - 2) (by omega); simpa [show L.length - 2 + 1 = L.length - 1 by omega] using this.symm
    unfold degIn; rw [hnbr, card_singleton]
  · intro z hz hze1 hze2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hz)
    have hiPos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0; exact hze1 hHeadEq
    have hiLt : i + 1 < L.length := by
      by_contra hlast
      have hi1 : i = L.length - 1 := by omega
      subst hi1; exact hze2 hLastEq
    have hnbr : nbrsIn G P L[i] = {L[i - 1]'(by omega), L[i + 1]'hiLt} := by
      ext w; simp only [mem_nbrsIn, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hwP, hiw⟩; rcases (hNbrAt i hi w hwP).mp hiw with ⟨_, h1⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
      · rintro (rfl | rfl)
        · refine ⟨List.mem_toFinset.mpr (List.getElem_mem (by omega)), ?_⟩
          have := hadj (i - 1) (by omega); simpa [Nat.sub_add_cancel hiPos] using this.symm
        · exact ⟨List.mem_toFinset.mpr (List.getElem_mem hiLt), hadj i hiLt⟩
    have hne : L[i - 1]'(by omega) ≠ L[i + 1]'hiLt := fun e => by
      have := congrArg Fin.val (hinj (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, hiLt⟩) e); dsimp only at this; omega
    unfold degIn; rw [hnbr, card_pair hne]
  · intro x hx y hy
    obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
    have hFrom0 : ∀ (t : ℕ) (ht : t < L.length), ReachIn G P (L[0]'(by omega)) (L[t]'ht) := by
      intro t; induction t with
      | zero => intro _; exact ReachIn.refl (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
      | succ t iht =>
        intro ht
        exact ReachIn.step (iht (by omega)) (List.mem_toFinset.mpr (List.getElem_mem ht)) (hadj t ht)
    exact reachIn_trans (reachIn_symm (hFrom0 ix hix)) (hFrom0 iy hiy)

/-- **Bipartite-or-Odd-Cycle Dichotomy for `TwoAccState4` (`Θ ≤ 8, Δ ≤ 5`)**:
If `D = V \ (S ∪ X) = insert p D0` (`p ∉ D0`, `IsBipartiteOn G D0`), then EITHER `IsBipartiteOn G D`,
OR `degIn G V p = 4` AND there is an odd-cycle component `Q = insert p K` closed in `D` whose
vertices ALL have `deg_V = 4, deg_Q = 2, deg_D = 2, deg_S = 1, deg_X = 1`, where `K = Q.erase p`
is an even-order path component of `D0` (`2 ≤ K.card`) with two ends `e1 ≠ e2` (`nbrsIn G K p = {e1, e2}`)! -/
theorem bipartite_or_oddCycle_twoAcc (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X D0 : Finset (Fin N)} {s : ℕ} {p : Fin N}
    (hOre : HasOreOn G V 8) (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt : TwoAccState4 G V s S X) (hDeq : V \ (S ∪ X) = insert p D0)
    (hpNotD0 : p ∉ D0) (hbip0 : IsBipartiteOn G D0) :
    IsBipartiteOn G (V \ (S ∪ X)) ∨
    (degIn G V p = 4 ∧
     ∃ K : Finset (Fin N), K ⊆ D0 ∧ K.Nonempty ∧ Even K.card ∧
       IsBipartiteOn G K ∧
       (∀ x ∈ K, ∀ y ∈ D0, G.Adj x y → y ∈ K) ∧
       (∀ x ∈ insert p K, degIn G V x = 4 ∧ degIn G (insert p K) x = 2 ∧ degIn G (V \ (S ∪ X)) x = 2 ∧
         degIn G S x = 1 ∧ degIn G X x = 1) ∧
       (∀ x ∈ insert p K, ∀ y ∈ V \ (S ∪ X), G.Adj x y → y ∈ insert p K) ∧
       (∀ x ∈ insert p K, ∀ y ∈ insert p K, ReachIn G (insert p K) x y) ∧
       ∃ e1 e2 : Fin N, e1 ∈ K ∧ e2 ∈ K ∧ e1 ≠ e2 ∧ nbrsIn G K p = {e1, e2} ∧
         degIn G K e1 = 1 ∧ degIn G K e2 = 1 ∧ ∀ z ∈ K, z ≠ e1 → z ≠ e2 → degIn G K z = 2) := by
  set D := V \ (S ∪ X)
  have hpD : p ∈ D := hDeq ▸ mem_insert_self p D0
  -- Case 1: `degIn G D0 p ≤ 1` → bipartite immediately!
  by_cases hle1 : degIn G D0 p ≤ 1
  · left; rw [hDeq]; exact isBipartiteOn_insert_le_one G hbip0 hle1
  -- Case 2: `degIn G V p = 5` → every neighbor of `p` in `D0` has `deg_V ≤ 3`, hence `deg_D = 1` (isolated in `D0`!), so bipartite!
  by_cases hp5 : degIn G V p = 5
  · left
    obtain ⟨A0, hA0, hA0i, hB0i⟩ := hbip0
    have hNbrIso : ∀ u ∈ nbrsIn G D0 p, ∀ z ∈ D0, ¬ G.Adj u z := fun u hu z hz huz => by
      have ⟨huD0, hpu⟩ := (mem_nbrsIn G).mp hu
      have huD : u ∈ D := hDeq ▸ mem_insert_of_mem huD0
      have ho := hOre p (mem_sdiff.mp hpD).1 u (mem_sdiff.mp huD).1 hpu
      have hsp : degIn G V u = degIn G S u + degIn G X u + degIn G D u := degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 u
      have h1 := hSt.2.2.2.2.2.2.2.2 u huD
      have hzp : z ≠ p := fun e => hpNotD0 (e ▸ hz)
      have h2 : ({p, z} : Finset (Fin N)) ⊆ nbrsIn G D u :=
        insert_subset ((mem_nbrsIn G).mpr ⟨hpD, hpu.symm⟩) (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hDeq ▸ mem_insert_of_mem hz, huz⟩))
      have hcard2 : 2 ≤ degIn G D u := by
        have := card_le_card h2; rw [card_pair hzp.symm] at this; exact this
      omega
    -- Put `insert p (A0 \ nbrsIn G D0 p)` as shore 0!
    set A1 := insert p (A0 \ nbrsIn G D0 p)
    refine ⟨A1, hDeq ▸ insert_subset_insert p (Subset.trans sdiff_subset hA0), fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
    · rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact G.loopless.irrefl _ hxy
      · exact (mem_sdiff.mp hy').2 ((mem_nbrsIn G).mpr ⟨hA0 (mem_sdiff.mp hy').1, hxy⟩)
      · exact (mem_sdiff.mp hx').2 ((mem_nbrsIn G).mpr ⟨hA0 (mem_sdiff.mp hx').1, hxy.symm⟩)
      · exact hA0i x (mem_sdiff.mp hx').1 y (mem_sdiff.mp hy').1 hxy
    · have hxD0 : x ∈ D0 := (mem_insert.mp (hDeq ▸ (mem_sdiff.mp hx).1)).resolve_left fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_self _ _)
      have hyD0 : y ∈ D0 := (mem_insert.mp (hDeq ▸ (mem_sdiff.mp hy).1)).resolve_left fun e => (mem_sdiff.mp hy).2 (e ▸ mem_insert_self _ _)
      by_cases hxN : x ∈ nbrsIn G D0 p
      · exact hNbrIso x hxN y hyD0 hxy
      · by_cases hyN : y ∈ nbrsIn G D0 p
        · exact hNbrIso y hyN x hxD0 hxy.symm
        · have hxNA : x ∉ A0 := fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_sdiff.mpr ⟨h, hxN⟩))
          have hyNA : y ∉ A0 := fun h => (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_sdiff.mpr ⟨h, hyN⟩))
          exact hB0i x (mem_sdiff.mpr ⟨hxD0, hxNA⟩) y (mem_sdiff.mpr ⟨hyD0, hyNA⟩) hxy
  -- Now `degIn G V p ≤ 4` and `degIn G D0 p ≥ 2`, so `degIn G V p = 4` and `degIn G D0 p = 2`!
  have hp4 : degIn G V p = 4 ∧ degIn G D0 p = 2 := by
    have hsp : degIn G V p = degIn G S p + degIn G X p + degIn G D p := degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 p
    have h1 := hSt.2.2.2.2.2.2.2.2 p hpD
    have h5 := hDeg5 p (mem_sdiff.mp hpD).1
    have hD0eq : nbrsIn G D0 p = nbrsIn G D p := by
      ext z; simp only [mem_nbrsIn, hDeq, mem_insert]
      exact ⟨fun ⟨h, a⟩ => ⟨Or.inr h, a⟩, fun ⟨h, a⟩ => ⟨h.resolve_left (fun e => G.loopless.irrefl p (e ▸ a)), a⟩⟩
    have hdegEq : degIn G D0 p = degIn G D p := by unfold degIn; rw [hD0eq]
    omega
  obtain ⟨e1, e2, he12, hpNbr⟩ := card_eq_two.mp hp4.2
  have ⟨he1D0, hpe1⟩ := (mem_nbrsIn G).mp (hpNbr ▸ mem_insert_self e1 {e2})
  have ⟨he2D0, hpe2⟩ := (mem_nbrsIn G).mp (hpNbr ▸ mem_insert_of_mem (mem_singleton_self e2))
  -- Inspect the connected component `C1` of `e1` in `D0`!
  obtain ⟨hprops0, _, hcov0⟩ := componentsOf_spec G D0
  obtain ⟨C1, hC1m, he1C1⟩ := (mem_componentsOf_foldr _ e1).mp (hcov0.symm ▸ he1D0)
  obtain ⟨hC1sub, _, hC1cl, hC1conn⟩ := hprops0 C1 hC1m
  obtain ⟨A0, hA0, hA0i, hB0i⟩ := hbip0
  -- Helper: flipping `C1`'s shores in `A0` still gives a valid bipartition of `D0`!
  have hFlip : ∀ A' : Finset (Fin N), A' ⊆ D0 → IsIndep G A' → IsIndep G (D0 \ A') →
      (e1 ∈ A' ∧ e2 ∈ A') ∨ (e1 ∉ A' ∧ e2 ∉ A') → IsBipartiteOn G D := by
    intro A' hA' hA'i hB'i hSame
    rcases hSame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨A', hDeq ▸ Subset.trans hA' (subset_insert p D0), hA'i, fun x hx y hy hxy => ?_⟩
      have hx' := hDeq ▸ (mem_sdiff.mp hx).1; have hy' := hDeq ▸ (mem_sdiff.mp hy).1
      rcases mem_insert.mp hx' with rfl | hxD0 <;> rcases mem_insert.mp hy' with rfl | hyD0
      · exact G.loopless.irrefl _ hxy
      · rcases mem_insert.mp (hpNbr ▸ (mem_nbrsIn G).mpr ⟨hyD0, hxy⟩) with rfl | h2'
        · exact (mem_sdiff.mp hy).2 h1
        · exact (mem_sdiff.mp hy).2 ((mem_singleton.mp h2') ▸ h2)
      · rcases mem_insert.mp (hpNbr ▸ (mem_nbrsIn G).mpr ⟨hxD0, hxy.symm⟩) with rfl | h2'
        · exact (mem_sdiff.mp hx).2 h1
        · exact (mem_sdiff.mp hx).2 ((mem_singleton.mp h2') ▸ h2)
      · exact hB'i x (mem_sdiff.mpr ⟨hxD0, (mem_sdiff.mp hx).2⟩) y (mem_sdiff.mpr ⟨hyD0, (mem_sdiff.mp hy).2⟩) hxy
    · refine ⟨insert p A', hDeq ▸ insert_subset_insert p hA', fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
      · rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact G.loopless.irrefl _ hxy
        · rcases mem_insert.mp (hpNbr ▸ (mem_nbrsIn G).mpr ⟨hA' hy', hxy⟩) with rfl | h2'
          · exact h1 hy'
          · exact h2 ((mem_singleton.mp h2') ▸ hy')
        · rcases mem_insert.mp (hpNbr ▸ (mem_nbrsIn G).mpr ⟨hA' hx', hxy.symm⟩) with rfl | h2'
          · exact h1 hx'
          · exact h2 ((mem_singleton.mp h2') ▸ hx')
        · exact hA'i x hx' y hy' hxy
      · have hx1 : x ∈ insert p D0 := hDeq ▸ (mem_sdiff.mp hx).1
        have hy1 : y ∈ insert p D0 := hDeq ▸ (mem_sdiff.mp hy).1
        have hxD0 : x ∈ D0 := (mem_insert.mp hx1).resolve_left fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_self _ _)
        have hyD0 : y ∈ D0 := (mem_insert.mp hy1).resolve_left fun e => (mem_sdiff.mp hy).2 (e ▸ mem_insert_self _ _)
        exact hB'i x (mem_sdiff.mpr ⟨hxD0, fun h => (mem_sdiff.mp hx).2 (mem_insert_of_mem h)⟩)
          y (mem_sdiff.mpr ⟨hyD0, fun h => (mem_sdiff.mp hy).2 (mem_insert_of_mem h)⟩) hxy
  -- If `e2 ∉ C1`, flip `C1` if `e1, e2` are on opposite sides → bipartite!
  by_cases he2C1 : e2 ∈ C1
  · -- Both `e1, e2 ∈ C1`! If they are in the same shore of `A0`, bipartite!
    by_cases hSame : (e1 ∈ A0 ∧ e2 ∈ A0) ∨ (e1 ∉ A0 ∧ e2 ∉ A0)
    · exact Or.inl (hFlip A0 hA0 hA0i hB0i hSame)
    · -- Opposite shores in `C1`! Extract induced even-order path `K ⊆ C1` from `e1` to `e2`!
      right
      obtain ⟨K, hKC1, he1K, he2K, hKeven, hd1, hd2, hdInt, hKconn⟩ :
          ∃ K : Finset (Fin N), K ⊆ C1 ∧ e1 ∈ K ∧ e2 ∈ K ∧ Even K.card ∧
            degIn G K e1 = 1 ∧ degIn G K e2 = 1 ∧
            (∀ z ∈ K, z ≠ e1 → z ≠ e2 → degIn G K z = 2) ∧
            (∀ x ∈ K, ∀ y ∈ K, ReachIn G K x y) := by
        by_cases he1A : e1 ∈ A0
        · have he2NA : e2 ∉ A0 := fun h => hSame (Or.inl ⟨he1A, h⟩)
          exact exists_odd_len_path_between_shores G (A := C1 ∩ A0) inter_subset_left
            (fun a ha b hb => hA0i a (mem_inter.mp ha).2 b (mem_inter.mp hb).2)
            (fun a ha b hb => hB0i a (mem_sdiff.mpr ⟨hC1sub (mem_sdiff.mp ha).1, fun h => (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)⟩)
              b (mem_sdiff.mpr ⟨hC1sub (mem_sdiff.mp hb).1, fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)⟩))
            hC1conn (mem_inter.mpr ⟨he1C1, he1A⟩) (mem_sdiff.mpr ⟨he2C1, fun h => he2NA (mem_inter.mp h).2⟩)
        · have he2A : e2 ∈ A0 := by by_contra h; exact hSame (Or.inr ⟨he1A, h⟩)
          obtain ⟨K, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            exists_odd_len_path_between_shores G (A := C1 ∩ A0) inter_subset_left
              (fun a ha b hb => hA0i a (mem_inter.mp ha).2 b (mem_inter.mp hb).2)
              (fun a ha b hb => hB0i a (mem_sdiff.mpr ⟨hC1sub (mem_sdiff.mp ha).1, fun h => (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)⟩)
                b (mem_sdiff.mpr ⟨hC1sub (mem_sdiff.mp hb).1, fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)⟩))
              hC1conn (mem_inter.mpr ⟨he2C1, he2A⟩) (mem_sdiff.mpr ⟨he1C1, fun h => he1A (mem_inter.mp h).2⟩)
          exact ⟨K, h1, h3, h2, h4, h6, h5, fun z hz h1' h2' => h7 z hz h2' h1', h8⟩
      set Q := insert p K
      have hKsubD0 : K ⊆ D0 := Subset.trans hKC1 hC1sub
      have hQsubD : Q ⊆ D := hDeq ▸ insert_subset_insert p hKsubD0
      have hpNbrK : nbrsIn G K p = {e1, e2} := by
        ext z; simp only [mem_nbrsIn, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hzK, hpz⟩; exact mem_insert.mp (hpNbr ▸ (mem_nbrsIn G).mpr ⟨hKsubD0 hzK, hpz⟩) |> fun h => by rcases h with rfl | h2; exact Or.inl rfl; exact Or.inr (mem_singleton.mp h2)
        · rintro (rfl | rfl); exact ⟨he1K, hpe1⟩; exact ⟨he2K, hpe2⟩
      -- Every `x ∈ Q` has `degIn G Q x ≥ 2`, hence `degIn G V x ≥ 4`; by `Θ ≤ 8` and connectivity, EVERY `x ∈ Q` has `degIn G V x = 4`!
      have hQdegGe2 : ∀ x ∈ Q, 2 ≤ degIn G Q x := fun x hx => by
        rcases mem_insert.mp hx with hxp | hxK
        · rw [hxp]
          have heq : nbrsIn G Q p = nbrsIn G K p := by
            ext z; simp only [Q, mem_nbrsIn, mem_insert]
            exact ⟨fun ⟨h, a⟩ => ⟨h.resolve_left (fun e => G.loopless.irrefl p (e ▸ a)), a⟩, fun ⟨h, a⟩ => ⟨Or.inr h, a⟩⟩
          unfold degIn; rw [heq, hpNbrK, card_pair he12]
        · by_cases h1 : x = e1
          · subst x
            have hpNotK : p ∉ nbrsIn G K e1 := fun h => hpNotD0 (hKsubD0 ((mem_nbrsIn G).mp h).1)
            have hsub : insert p (nbrsIn G K e1) ⊆ nbrsIn G Q e1 :=
              insert_subset ((mem_nbrsIn G).mpr ⟨mem_insert_self p K, hpe1.symm⟩)
                (fun z hz => (mem_nbrsIn G).mpr ⟨mem_insert_of_mem ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
            have := card_le_card hsub; rw [card_insert_of_notMem hpNotK] at this; unfold degIn at hd1 ⊢; omega
          · by_cases h2 : x = e2
            · subst x
              have hpNotK : p ∉ nbrsIn G K e2 := fun h => hpNotD0 (hKsubD0 ((mem_nbrsIn G).mp h).1)
              have hsub : insert p (nbrsIn G K e2) ⊆ nbrsIn G Q e2 :=
                insert_subset ((mem_nbrsIn G).mpr ⟨mem_insert_self p K, hpe2.symm⟩)
                  (fun z hz => (mem_nbrsIn G).mpr ⟨mem_insert_of_mem ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩)
              have := card_le_card hsub; rw [card_insert_of_notMem hpNotK] at this; unfold degIn at hd2 ⊢; omega
            · have hm : degIn G K x ≤ degIn G Q x := degIn_mono G (subset_insert p K) x
              have := hdInt x hxK h1 h2; omega
      have hQdegV4 : ∀ x ∈ Q, degIn G V x = 4 ∧ degIn G Q x = 2 ∧ degIn G D x = 2 ∧ degIn G S x = 1 ∧ degIn G X x = 1 := by
        have hGe4 : ∀ x ∈ Q, 4 ≤ degIn G V x := fun x hx => by
          have hsp : degIn G V x = degIn G S x + degIn G X x + degIn G D x := degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 x
          have h1 := hSt.2.2.2.2.2.2.2.2 x (hQsubD hx)
          have h2 := (hQdegGe2 x hx).trans (degIn_mono G hQsubD x); omega
        intro x hx
        obtain ⟨y, hy⟩ := card_pos.mp (by have := hQdegGe2 x hx; unfold degIn at this; omega : 0 < (nbrsIn G Q x).card)
        have ⟨hyQ, hxy⟩ := (mem_nbrsIn G).mp hy
        have ho := hOre x (mem_sdiff.mp (hQsubD hx)).1 y (mem_sdiff.mp (hQsubD hyQ)).1 hxy
        have hx4 := hGe4 x hx; have hy4 := hGe4 y hyQ
        have hsp : degIn G V x = degIn G S x + degIn G X x + degIn G D x := degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 x
        have h1 := hSt.2.2.2.2.2.2.2.2 x (hQsubD hx)
        have h2 := hQdegGe2 x hx; have hm := degIn_mono G hQsubD x
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      have hQcl : ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q := fun x hx y hy hxy => by
        have hsub : nbrsIn G Q x ⊆ nbrsIn G D x := fun z hz => (mem_nbrsIn G).mpr ⟨hQsubD ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩
        have hEq := eq_of_subset_of_card_le hsub (by have := (hQdegV4 x hx).2; unfold degIn at this; omega)
        exact ((mem_nbrsIn G).mp (hEq.symm ▸ (mem_nbrsIn G).mpr ⟨hy, hxy⟩)).1
      have hKclD0 : ∀ x ∈ K, ∀ y ∈ D0, G.Adj x y → y ∈ K := fun x hx y hy hxy =>
        (mem_insert.mp (hQcl x (mem_insert_of_mem hx) y (hDeq ▸ mem_insert_of_mem hy) hxy)).resolve_left (fun e => hpNotD0 (e ▸ hy))
      have hQconn : ∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y := fun x hx y hy => by
        have hto : ∀ z ∈ Q, ReachIn G Q p z := fun z hz => by
          rcases mem_insert.mp hz with hzp | hzK
          · rw [hzp]; exact ReachIn.refl (mem_insert_self p K)
          · have hReach1 : ReachIn G Q e1 z := by
              have hLift : ∀ {u w}, ReachIn G K u w → ReachIn G Q u w := fun hr => by
                induction hr with
                | refl hu => exact ReachIn.refl (mem_insert_of_mem hu)
                | step _ hw h ih => exact ReachIn.step ih (mem_insert_of_mem hw) h
              exact hLift (hKconn e1 he1K z hzK)
            exact reachIn_trans (ReachIn.step (ReachIn.refl (mem_insert_self p K)) (mem_insert_of_mem he1K) hpe1) hReach1
        exact reachIn_trans (reachIn_symm (hto x hx)) (hto y hy)
      exact ⟨hp4.1, K, hKsubD0, ⟨e1, he1K⟩, hKeven, isBipartiteOn_subset G hKsubD0 ⟨A0, hA0, hA0i, hB0i⟩,
        hKclD0, hQdegV4, hQcl, hQconn, e1, e2, he1K, he2K, he12, hpNbrK, hd1, hd2, hdInt⟩
  · -- `e2 ∉ C1`: flip `C1` if `e1, e2` are in opposite shores!
    left
    by_cases hSame : (e1 ∈ A0 ∧ e2 ∈ A0) ∨ (e1 ∉ A0 ∧ e2 ∉ A0)
    · exact hFlip A0 hA0 hA0i hB0i hSame
    · -- Flip `A0` on `C1`: `A1 := (A0 \ C1) ∪ (C1 \ A0)`!
      set A1 := (A0 \ C1) ∪ (C1 \ A0)
      have hA1sub : A1 ⊆ D0 := union_subset (Subset.trans sdiff_subset hA0) (Subset.trans sdiff_subset hC1sub)
      have hNoEdge : ∀ x ∈ C1, ∀ y ∈ D0 \ C1, ¬ G.Adj x y := fun x hx y hy hxy => (mem_sdiff.mp hy).2 (hC1cl x hx y (sdiff_subset hy) hxy)
      have hA1i : IsIndep G A1 := fun x hx y hy hxy => by
        rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hy with hy1 | hy2
        · exact hA0i x (mem_sdiff.mp hx1).1 y (mem_sdiff.mp hy1).1 hxy
        · exact hNoEdge y (mem_sdiff.mp hy2).1 x (mem_sdiff.mpr ⟨hA0 (mem_sdiff.mp hx1).1, (mem_sdiff.mp hx1).2⟩) hxy.symm
        · exact hNoEdge x (mem_sdiff.mp hx2).1 y (mem_sdiff.mpr ⟨hA0 (mem_sdiff.mp hy1).1, (mem_sdiff.mp hy1).2⟩) hxy
        · exact hB0i x (mem_sdiff.mpr ⟨hC1sub (mem_sdiff.mp hx2).1, (mem_sdiff.mp hx2).2⟩)
            y (mem_sdiff.mpr ⟨hC1sub (mem_sdiff.mp hy2).1, (mem_sdiff.mp hy2).2⟩) hxy
      have hB1eq : D0 \ A1 = ((D0 \ C1) \ A0) ∪ (C1 ∩ A0) := by
        ext x; simp only [A1, mem_sdiff, mem_union, mem_inter]
        by_cases hxC : x ∈ C1
        · by_cases hxA : x ∈ A0 <;> simp [hxC, hxA, hC1sub hxC]
        · by_cases hxA : x ∈ A0 <;> simp [hxC, hxA]
      have hB1i : IsIndep G (D0 \ A1) := by
        rw [hB1eq]; intro x hx y hy hxy
        rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hy with hy1 | hy2
        · exact hB0i x (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hx1).1).1, (mem_sdiff.mp hx1).2⟩)
            y (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hy1).1).1, (mem_sdiff.mp hy1).2⟩) hxy
        · exact hNoEdge y (mem_inter.mp hy2).1 x (mem_sdiff.mp hx1).1 hxy.symm
        · exact hNoEdge x (mem_inter.mp hx2).1 y (mem_sdiff.mp hy1).1 hxy
        · exact hA0i x (mem_inter.mp hx2).2 y (mem_inter.mp hy2).2 hxy
      apply hFlip A1 hA1sub hA1i hB1i
      by_cases he1A : e1 ∈ A0
      · have he2NA : e2 ∉ A0 := fun h => hSame (Or.inl ⟨he1A, h⟩)
        right; exact ⟨by simp [A1, he1C1, he1A], by simp [A1, he2C1, he2NA]⟩
      · have he2A : e2 ∈ A0 := by by_contra h; exact hSame (Or.inr ⟨he1A, h⟩)
        left; exact ⟨by simp [A1, he1C1, he1A], by simp [A1, he2C1, he2A]⟩

/-- Handshake lemma on any finite induced vertex subset `U`: `∑ u ∈ U, degIn G U u` is even. -/
lemma sum_degIn_even (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (U : Finset (Fin N)) :
    Even (∑ u ∈ U, degIn G U u) := by
  set E := (U ×ˢ U).filter (fun e => G.Adj e.1 e.2)
  have hsum : ∑ u ∈ U, degIn G U u = E.card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold degIn nbrsIn; rw [Finset.card_filter]
  set Elt := E.filter (fun e => e.1 < e.2)
  set Egt := E.filter (fun e => e.2 < e.1)
  have hpart : E = Elt ∪ Egt := by
    ext ⟨a, b⟩; simp only [Elt, Egt, E, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      have hne : a ≠ b := G.ne_of_adj hab
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨⟨ha, hb⟩, hab⟩, h⟩
      · exact Or.inr ⟨⟨⟨ha, hb⟩, hab⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint Elt Egt :=
    Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hcardEq : Elt.card = Egt.card :=
    Finset.card_bij (fun e _ => (e.2, e.1))
      (fun e he => by
        obtain ⟨⟨⟨h1, h2⟩, hadj⟩, hlt⟩ := by simpa [Elt, E] using he
        simpa [Egt, E] using ⟨⟨⟨h2, h1⟩, hadj.symm⟩, hlt⟩)
      (fun a _ b _ h => by cases a; cases b; simp at h; exact Prod.ext h.2 h.1)
      (fun e he => by
        obtain ⟨⟨⟨h1, h2⟩, hadj⟩, hgt⟩ := by simpa [Egt, E] using he
        exact ⟨(e.2, e.1), by simpa [Elt, E] using ⟨⟨⟨h2, h1⟩, hadj.symm⟩, hgt⟩, by cases e; rfl⟩)
  exact ⟨Elt.card, by rw [hsum, hpart, card_union_of_disjoint hdisj, ← hcardEq]⟩

/-- Removing one vertex `v` from a connected 2-regular subset `Q` leaves a connected subset `Q.erase v`. -/
lemma cycle_erase_connected (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {Q : Finset (Fin N)} {v : Fin N}
    (hvQ : v ∈ Q) (hdeg2 : ∀ x ∈ Q, degIn G Q x = 2)
    (hconn : ∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y) :
    ∀ x ∈ Q.erase v, ∀ y ∈ Q.erase v, ReachIn G (Q.erase v) x y := by
  classical
  obtain ⟨p, hpN⟩ := card_pos.mp (by have := hdeg2 v hvQ; unfold degIn at this; omega : 0 < (nbrsIn G Q v).card)
  have ⟨hpQ, hvp⟩ := (mem_nbrsIn G).mp hpN
  have hpEr : p ∈ Q.erase v := mem_erase.mpr ⟨fun e => G.loopless.irrefl v (e ▸ hvp), hpQ⟩
  set C := (Q.erase v).filter (fun x => ReachIn G (Q.erase v) p x)
  set U := (Q.erase v) \ C
  have hpC : p ∈ C := mem_filter.mpr ⟨hpEr, ReachIn.refl hpEr⟩
  have hNoEdgeUC : ∀ u ∈ U, ∀ c ∈ C, ¬ G.Adj u c := fun u hu c hc huc =>
    (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, ReachIn.step (mem_filter.mp hc).2 (mem_sdiff.mp hu).1 huc.symm⟩)
  have hDegU : ∀ u ∈ U, degIn G U u = if G.Adj v u then 1 else 2 := fun u hu => by
    have huQ : u ∈ Q := mem_of_mem_erase (mem_sdiff.mp hu).1
    have h2 := hdeg2 u huQ
    by_cases hvu : G.Adj v u
    · have hEq : nbrsIn G Q u = insert v (nbrsIn G U u) := by
        ext z; simp only [mem_nbrsIn, mem_insert]
        constructor
        · rintro ⟨hzQ, huz⟩
          by_cases hzv : z = v
          · exact Or.inl hzv
          · right; refine ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv, hzQ⟩, fun hzC => hNoEdgeUC u hu z hzC huz⟩, huz⟩
        · rintro (rfl | ⟨hzU, huz⟩); exact ⟨hvQ, hvu.symm⟩; exact ⟨mem_of_mem_erase (mem_sdiff.mp hzU).1, huz⟩
      have hvNotU : v ∉ nbrsIn G U u := fun h => (mem_erase.mp (mem_sdiff.mp ((mem_nbrsIn G).mp h).1).1).1 rfl
      rw [ite_eq_left hvu]; unfold degIn at h2 ⊢; rw [hEq, card_insert_of_notMem hvNotU] at h2; omega
    · have hEq : nbrsIn G Q u = nbrsIn G U u := by
        ext z; simp only [mem_nbrsIn]
        constructor
        · rintro ⟨hzQ, huz⟩
          have hzv : z ≠ v := fun e => hvu (e ▸ huz.symm)
          exact ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzv, hzQ⟩, fun hzC => hNoEdgeUC u hu z hzC huz⟩, huz⟩
        · rintro ⟨hzU, huz⟩; exact ⟨mem_of_mem_erase (mem_sdiff.mp hzU).1, huz⟩
      rw [ite_eq_right hvu]; unfold degIn at h2 ⊢; rw [← hEq]; exact h2
  have hVnbrU : (nbrsIn G U v).card ≤ 1 := by
    have hsub : nbrsIn G U v ⊆ (nbrsIn G Q v).erase p := fun z hz => by
      obtain ⟨hzU, hvz⟩ := (mem_nbrsIn G).mp hz
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hzU).2 (e ▸ hpC), (mem_nbrsIn G).mpr ⟨mem_of_mem_erase (mem_sdiff.mp hzU).1, hvz⟩⟩
    have := card_le_card hsub; rw [card_erase_of_mem hpN] at this
    have := hdeg2 v hvQ; unfold degIn at this; omega
  have hNoEdgeVU : ∀ u ∈ U, ¬ G.Adj v u := by
    by_contra hEx; push Not at hEx
    obtain ⟨u0, hu0U, hvu0⟩ := hEx
    have hEq1 : nbrsIn G U v = {u0} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hu0U, hvu0⟩)) (by rw [card_singleton]; exact hVnbrU)).symm
    have hsumOdd : ∑ u ∈ U, degIn G U u = 1 + 2 * (U.card - 1) := by
      rw [← add_sum_erase U _ hu0U, hDegU u0 hu0U, ite_eq_left hvu0]
      have hrest : ∑ u ∈ U.erase u0, degIn G U u = ∑ _u ∈ U.erase u0, 2 :=
        sum_congr rfl fun u hu => by
          have hvu : ¬ G.Adj v u := fun h => (mem_erase.mp hu).1 (mem_singleton.mp (hEq1 ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hu, h⟩))
          rw [hDegU u (mem_of_mem_erase hu), ite_eq_right hvu]
      rw [hrest, sum_const, smul_eq_mul, card_erase_of_mem hu0U, Nat.mul_comm]
    obtain ⟨k, hk⟩ := sum_degIn_even G U; omega
  have hUempty : U = ∅ := by
    by_contra hne
    obtain ⟨u0, hu0U⟩ := nonempty_iff_ne_empty.mpr hne
    have hstay : ∀ {a b}, ReachIn G Q a b → a ∈ U → b ∈ U := by
      intro a b hr; induction hr with
      | refl => exact id
      | @step c d _ hd hcd ih =>
        intro haU
        have hcU := ih haU
        have hdv : d ≠ v := fun e => hNoEdgeVU c hcU (e ▸ hcd.symm)
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hdv, hd⟩, fun hdC => hNoEdgeUC c hcU d hdC hcd⟩
    exact (mem_sdiff.mp (hstay (hconn u0 (mem_of_mem_erase (mem_sdiff.mp hu0U).1) p hpQ) hu0U)).2 hpC
  intro x hx y hy
  have hxC : x ∈ C := by by_contra h; exact notMem_empty x (hUempty ▸ mem_sdiff.mpr ⟨hx, h⟩)
  have hyC : y ∈ C := by by_contra h; exact notMem_empty y (hUempty ▸ mem_sdiff.mpr ⟨hy, h⟩)
  exact reachIn_trans (reachIn_symm (mem_filter.mp hxC).2) (mem_filter.mp hyC).2

/-! ### Lemma 8.8 (`lem:epoch`) & Full `b = 2` Cleaning (`cleanAllFourA2`) -/

/-- Unified propagation vertex set for `b = 2` cleaning:
- For a `K_{1,3}` (`Q0`) or `K_{1,2}` (`P'`), the vertices of degree `< 5` (i.e. non-center leaves).
- For an even-path component (`P'`), the two endpoints (`deg_{D0} = 1`). -/
def propVertsA2 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V D0 P : Finset (Fin N)) : Finset (Fin N) :=
  let f5 := P.filter (fun x => degIn G V x = 5)
  if f5.Nonempty then P \ f5
  else P.filter (fun x => degIn G D0 x = 1)

/-- Computable per-vertex expansion inside the `b = 2` cleaning BFS epoch. -/
def cleanEpochA2_tryVerts (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X0 X : Finset (Fin N)) (s : ℕ) (iS : Fin 4) :
    List (Fin N) → Finset (Finset (Fin N)) → List (Finset (Fin N) × Finset (Fin N)) →
    ((Fin N → Fin 4) ⊕ Finset (Fin N)) ⊕
      (Finset (Finset (Fin N)) × List (Finset (Fin N) × Finset (Fin N)))
  | [], seen, acc => Sum.inr (seen, acc)
  | v :: rest, seen, acc =>
      let D := V \ (S ∪ X)
      let Dv := D.erase v
      let f := balanceTwo G Dv s
      match (List.finRange N).find? (fun c => decide (c ∈ X ∧ G.Adj v c)) with
      | none => cleanEpochA2_tryVerts G V S X0 X s iS rest seen acc
      | some c =>
          if degIn G S c = 0 then
            Sum.inl (Sum.inl (markedExitFourA2_fn S X Dv v c f))
          else
            match (List.finRange N).find? (fun w =>
              decide (w ∈ Dv ∧ ¬ G.Adj v w ∧ c ∈ X ∧ G.Adj w c ∧ degIn G X w = 1)) with
            | some w =>
                Sum.inl (Sum.inl (soloExitFourA2_fn G V S X iS v w c f))
            | none =>
                let X' := insert v (X.erase c)
                let D' := V \ (S ∪ X')
                if isBipartiteBool G D' && decide (cleanPotA2 G V S X' < cleanPotA2 G V S X0) then
                  Sum.inl (Sum.inr X')
                else
                  match (componentsOf G D').find? (fun K => decide (c ∈ K)) with
                  | none => cleanEpochA2_tryVerts G V S X0 X s iS rest seen acc
                  | some Q' =>
                      let P' := Q'.erase c
                      if P' ∈ componentsOf G (V \ (S ∪ X0)) ∧ P' ∉ seen then
                        cleanEpochA2_tryVerts G V S X0 X s iS rest (insert P' seen) ((X', P') :: acc)
                      else
                        cleanEpochA2_tryVerts G V S X0 X s iS rest seen acc

/-- Computable BFS worklist for `b = 2` cleaning epoch (`≤ N + 1` iterations). -/
def cleanEpochA2_bfs (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X0 : Finset (Fin N)) (s : ℕ) (iS : Fin 4) :
    ℕ → Finset (Finset (Fin N)) → List (Finset (Fin N) × Finset (Fin N)) →
    Option ((Fin N → Fin 4) ⊕ Finset (Fin N))
  | 0, _, _ => none
  | fuel + 1, seen, queue =>
      match queue with
      | [] => none
      | (X, Pcur) :: qrest =>
          let vs := (List.finRange N).filter (fun v => decide (v ∈ propVertsA2 G V (V \ (S ∪ X0)) Pcur))
          match cleanEpochA2_tryVerts G V S X0 X s iS vs seen [] with
          | Sum.inl res => some res
          | Sum.inr (seen', newItems) =>
              cleanEpochA2_bfs G V S X0 s iS fuel seen' (qrest ++ newItems)

/-- Computable polynomial-time `b = 2` cleaning epoch (`Lemma 8.8` at `(4, 2, 2)`). -/
def cleanEpochFourA2_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X0 : Finset (Fin N)) (s : ℕ) (iS : Fin 4) :
    (Fin N → Fin 4) ⊕ Finset (Fin N) :=
  match star3Comps G (V \ (S ∪ X0)) with
  | [] => Sum.inr X0
  | Q0 :: _ =>
      match cleanEpochA2_bfs G V S X0 s iS (N + 1) {Q0} [(X0, Q0)] with
      | some res => res
      | none => Sum.inr X0

set_option maxHeartbeats 8000000 in
theorem cleanEpochFourA2_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X0 : Finset (Fin N)} {s : ℕ} {iS : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt0 : TwoAccState4 G V s S X0) (hbip0 : IsBipartiteOn G (V \ (S ∪ X0)))
    (hNe0 : star3Comps G (V \ (S ∪ X0)) ≠ []) :
    match cleanEpochFourA2_fn G V S X0 s iS with
    | Sum.inl g => IsEqualOn G V 4 g ∨
        ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card
    | Sum.inr X' => TwoAccState4 G V s S X' ∧ IsBipartiteOn G (V \ (S ∪ X')) ∧
        cleanPotA2 G V S X' < cleanPotA2 G V S X0 := by
  classical
  set D0 := V \ (S ∪ X0)
  have hss0 := star3Comps_spec G hOre hDeg5 hSt0
  cases hS0list : star3Comps G D0 with
  | nil => exact (hNe0 hS0list).elim
  | cons Q0 restQ0 =>
  have hQ0mem : Q0 ∈ star3Comps G D0 := hS0list ▸ List.mem_cons_self
  obtain ⟨hQ0comp, hQ0D, hQ0star, hQ0cl⟩ := hss0.1 Q0 hQ0mem
  obtain ⟨hQ0c4, z0, hz0Q0, hz0d3, hQ0li, hQ0lnbr⟩ := hQ0star
  have hz0spec := (twoAcc_degD_le3 G hOre hDeg5 hSt0).2 z0 (hQ0D hz0Q0) (by
    have hsub : nbrsIn G Q0 z0 ⊆ nbrsIn G D0 z0 := fun y hy => (mem_nbrsIn G).mpr ⟨hQ0D ((mem_nbrsIn G).mp hy).1, ((mem_nbrsIn G).mp hy).2⟩
    have h1 : degIn G Q0 z0 ≤ degIn G D0 z0 := card_le_card hsub
    have h2 : degIn G D0 z0 ≤ 3 := (twoAcc_degD_le3 G hOre hDeg5 hSt0).1 z0 (hQ0D hz0Q0)
    change degIn G D0 z0 = 3; omega)
  -- Two kinds of old remnants in `D = V \ (S ∪ X)`:
  -- 1. Damaged `K_{1,3}` (from `Q0` or a `K_{1,2}` piece `P` with deg-5 center `z`):
  --    closed `R ⊆ D` of size 3 with unique deg-5 vertex `z ∈ P ∩ R`, 2 deg-3 leaves in `R`, `degIn G D z = 2`.
  -- 2. Damaged odd cycle (from an even-path piece `P`):
  --    closed `R ⊆ D` with EVERY `x ∈ R` having `degIn G V x = 4`, connected, and containing some `q ∈ ins ⊆ X0` with `degIn G D q = 1`!
  let OldRemStar (X P R : Finset (Fin N)) : Prop :=
    ∃ z : Fin N, z ∈ P ∧ z ∈ R ∧ R.card = 3 ∧ R ⊆ V \ (S ∪ X) ∧
      degIn G V z = 5 ∧ degIn G R z = 2 ∧
      (∀ l ∈ R.erase z, degIn G V l = 3 ∧ nbrsIn G R l = {z}) ∧
      (∀ x ∈ R, ∀ y ∈ V \ (S ∪ X), G.Adj x y → y ∈ R) ∧
      (P = Q0 → z = z0) ∧
      (P ≠ Q0 → P.card = 3 ∧ P.filter (fun x => degIn G V x = 5) = {z} ∧ degIn G X0 z = 2)
  let OldRemOdd (X ins P R : Finset (Fin N)) : Prop :=
    R ⊆ V \ (S ∪ X) ∧ R.Nonempty ∧
    (∀ x ∈ R, degIn G V x = 4) ∧
    (∀ x ∈ R, ∀ y ∈ V \ (S ∪ X), G.Adj x y → y ∈ R) ∧
    (∀ x ∈ R, ∀ y ∈ R, ReachIn G R x y) ∧
    (∃ q ∈ ins, q ∈ R ∧ degIn G (V \ (S ∪ X)) q = 1) ∧
    (∃ u ∈ P, u ∈ R) ∧ Even P.card
  -- Branch invariant `BranchInv X Qcur isHard Pcur propCur visited ins dep`:
  let BranchInv : Finset (Fin N) → Finset (Fin N) → Bool → Finset (Fin N) → Finset (Fin N) →
      Finset (Finset (Fin N)) → Finset (Fin N) → Finset (Fin N) → Prop :=
    fun X Qcur isHard Pcur propCur visited ins dep =>
      TwoAccState4 G V s S X ∧
      Pcur ∈ visited ∧
      (∀ P ∈ visited, P ∈ componentsOf G D0) ∧
      ins ⊆ X0 ∧ dep ⊆ D0 ∧
      (∀ x ∈ ins, degIn G V x ≤ 4) ∧ (∀ x ∈ dep, degIn G V x ≤ 4) ∧
      X = (X0 \ ins) ∪ dep ∧
      -- Every `K ∈ star3Comps G (V \ (S ∪ X))` is either `Qcur` (when `isHard = false`) or an untouched `K ∈ star3Comps G D0` (`K ≠ Q0, K ∉ visited`)!
      (∀ K ∈ star3Comps G (V \ (S ∪ X)),
        (isHard = false ∧ K = Qcur) ∨ (K ∈ star3Comps G D0 ∧ K ≠ Q0 ∧ K ∉ visited)) ∧
      -- Old remnants for EVERY `Po ∈ visited.erase Pcur`:
      (∀ Po ∈ visited, Po ≠ Pcur → ∃ R, OldRemStar X Po R ∨ OldRemOdd X ins Po R) ∧
      -- Coverage of `ins` and neighbors of `dep`:
      (∀ q ∈ ins, q ∈ Qcur ∨ ∃ Po ∈ visited, Po ≠ Pcur ∧ ∃ R, (OldRemStar X Po R ∨ OldRemOdd X ins Po R) ∧ q ∈ R) ∧
      (∀ d ∈ dep, ∀ z ∈ V \ (S ∪ X), G.Adj d z →
        z ∈ Qcur ∨ ∃ Po ∈ visited, Po ≠ Pcur ∧ ∃ R, (OldRemStar X Po R ∨ OldRemOdd X ins Po R) ∧ z ∈ R) ∧
      -- Current piece `Qcur` (either root `Q0`, non-root `K_{1,3}`, or odd cycle!):
      ((isHard = false ∧ Pcur = Q0 ∧ X = X0 ∧ Qcur = Q0 ∧ propCur = Q0.erase z0 ∧
          visited = {Q0} ∧ ins = ∅ ∧ dep = ∅) ∨
       (isHard = false ∧ Pcur ≠ Q0 ∧ IsBipartiteOn G (V \ (S ∪ X)) ∧ Qcur ∈ star3Comps G (V \ (S ∪ X)) ∧
          ∃ p ∈ ins, ∃ z ∈ Pcur, Qcur = insert p Pcur ∧ Pcur.card = 3 ∧ Pcur ⊆ V \ (S ∪ X) ∧ Disjoint Pcur dep ∧
          degIn G V z = 5 ∧ degIn G X0 z = 2 ∧ Pcur.filter (fun x => degIn G V x = 5) = {z} ∧
          propCur = Pcur.erase z ∧ propCur.card = 2 ∧
          (∀ l ∈ propCur, degIn G V l = 3 ∧ G.Adj z l ∧ nbrsIn G Pcur l = {z}) ∧ G.Adj p z) ∨
       (isHard = true ∧ Pcur ≠ Q0 ∧
          ∃ p ∈ ins, Qcur = insert p Pcur ∧ Pcur ⊆ V \ (S ∪ X) ∧ Disjoint Pcur dep ∧
          p ∉ (V \ (S ∪ X)).erase p ∧ IsBipartiteOn G ((V \ (S ∪ X)).erase p) ∧
          (∃ f0 : Fin N → Fin 2, IsEqualOn G ((V \ (S ∪ X)).erase p) 2 f0) ∧
          Odd Qcur.card ∧ Even Pcur.card ∧ Pcur.Nonempty ∧
          (∀ x ∈ Qcur, degIn G V x = 4 ∧ degIn G Qcur x = 2 ∧ degIn G (V \ (S ∪ X)) x = 2 ∧
            degIn G S x = 1 ∧ degIn G X x = 1) ∧
          (∀ x ∈ Qcur, ∀ y ∈ V \ (S ∪ X), G.Adj x y → y ∈ Qcur) ∧
          (∀ x ∈ Qcur, ∀ y ∈ Qcur, ReachIn G Qcur x y) ∧
          IsBipartiteOn G Pcur ∧
          (∃ e1 e2 : Fin N, e1 ∈ Pcur ∧ e2 ∈ Pcur ∧ e1 ≠ e2 ∧ propCur = {e1, e2} ∧
            nbrsIn G Pcur p = {e1, e2} ∧ degIn G D0 e1 = 1 ∧ degIn G D0 e2 = 1 ∧
            degIn G X0 e1 = 2 ∧ degIn G X0 e2 = 2 ∧
            Pcur.filter (fun x => degIn G D0 x = 1) = {e1, e2})))
  -- Count helper: along ANY `BranchInv`, `#largePayers` equals initial AND `#star3Comps` ≤ initial (strictly `<` if `isHard = true`)!
  have hInvCounts : ∀ {X Qcur isHard Pcur propCur visited ins dep},
      BranchInv X Qcur isHard Pcur propCur visited ins dep →
      largePayersA2 G V S X = largePayersA2 G V S X0 ∧
      (star3Comps G (V \ (S ∪ X))).length + (if isHard then 1 else 0) ≤ (star3Comps G D0).length := by
    intro X Qcur isHard Pcur propCur visited ins dep ⟨hSt, _, _, hIns, hDep, hIns4, hDep4, hXeq, hScls, _, _, _, hCur⟩
    have hD_eq : V \ (S ∪ X) = (D0 \ dep) ∪ ins := by
      ext x; simp only [D0, mem_sdiff, mem_union, hXeq]
      by_cases hxV : x ∈ V
      · by_cases hxS : x ∈ S
        · have hxni : x ∉ ins := fun h => Finset.disjoint_left.mp hSt0.2.2.1 hxS (hIns h)
          have hxnd : x ∉ dep := fun h => (mem_sdiff.mp (hDep h)).2 (mem_union_left _ hxS)
          simp [hxV, hxS, hxni, hxnd]
        · by_cases hxX0 : x ∈ X0
          · have hxnd : x ∉ dep := fun h => (mem_sdiff.mp (hDep h)).2 (mem_union_right _ hxX0)
            by_cases hxi : x ∈ ins <;> simp [hxV, hxS, hxX0, hxnd, hxi]
          · have hxni : x ∉ ins := fun h => hxX0 (hIns h)
            by_cases hxd : x ∈ dep <;> simp [hxV, hxS, hxX0, hxni, hxd]
      · have hxnx : x ∉ X0 := fun h => hxV (hSt0.2.1 h)
        have hxni : x ∉ ins := fun h => hxnx (hIns h)
        have hxnd : x ∉ dep := fun h => hxV (mem_sdiff.mp (hDep h)).1
        simp [hxV, hxni, hxnd]
    have hL : largePayersA2 G V S X = largePayersA2 G V S X0 := by
      ext x; simp only [largePayersA2, mem_filter]
      rw [hD_eq]
      change (x ∈ (D0 \ dep) ∪ ins ∧ degIn G V x = 5) ↔ (x ∈ D0 ∧ degIn G V x = 5)
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro ⟨(⟨hxD, _⟩ | hxi), hd5⟩
        · exact ⟨hxD, hd5⟩
        · have := hIns4 x hxi; omega
      · rintro ⟨hxD, hd5⟩
        have hxnd : x ∉ dep := fun h => by have := hDep4 x h; omega
        exact ⟨Or.inl ⟨hxD, hxnd⟩, hd5⟩
    have hss := star3Comps_spec G hOre hDeg5 hSt
    have hndX : (star3Comps G (V \ (S ∪ X))).Nodup := hss.2.2.2.2
    have hnd0 : (star3Comps G D0).Nodup := hss0.2.2.2.2
    refine ⟨hL, ?_⟩
    cases isHard with
    | true =>
      have hsub : (star3Comps G (V \ (S ∪ X))).toFinset ⊆ (star3Comps G D0).toFinset.erase Q0 := fun K hK => by
        rcases hScls K (List.mem_toFinset.mp hK) with ⟨hF, _⟩ | ⟨hK0, hKne, _⟩
        · cases hF
        · exact mem_erase.mpr ⟨hKne, List.mem_toFinset.mpr hK0⟩
      have hle := card_le_card hsub
      rw [List.toFinset_card_of_nodup hndX, card_erase_of_mem (List.mem_toFinset.mpr hQ0mem),
        List.toFinset_card_of_nodup hnd0] at hle
      have hpos0 : 1 ≤ (star3Comps G D0).length := List.length_pos_of_mem hQ0mem
      change (star3Comps G (V \ (S ∪ X))).length + 1 ≤ (star3Comps G D0).length
      omega
    | false =>
      have hQcurMem : Qcur ∈ star3Comps G (V \ (S ∪ X)) := by
        rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨hF, _⟩
        · rw [hX0, hQ0]; exact hQ0mem
        · exact hQm
        · cases hF
      have hsub : (star3Comps G (V \ (S ∪ X))).toFinset.erase Qcur ⊆ (star3Comps G D0).toFinset.erase Q0 := fun K hK => by
        have ⟨hKne, hKm⟩ := mem_erase.mp hK
        rcases hScls K (List.mem_toFinset.mp hKm) with ⟨_, rfl⟩ | ⟨hK0, hK0ne, _⟩
        · exact (hKne rfl).elim
        · exact mem_erase.mpr ⟨hK0ne, List.mem_toFinset.mpr hK0⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem (List.mem_toFinset.mpr hQcurMem), card_erase_of_mem (List.mem_toFinset.mpr hQ0mem),
        List.toFinset_card_of_nodup hndX, List.toFinset_card_of_nodup hnd0] at hle
      have hpos1 : 1 ≤ (star3Comps G (V \ (S ∪ X))).length := List.length_pos_of_mem hQcurMem
      have hpos0 : 1 ≤ (star3Comps G D0).length := List.length_pos_of_mem hQ0mem
      change (star3Comps G (V \ (S ∪ X))).length + 0 ≤ (star3Comps G D0).length
      omega
  -- Canonical required contacts `canonReq P'` inside `D0`:
  -- - if `P' = Q0`: `{z0}`
  -- - if `P' ≠ Q0` and `P'.card = 3` (`K_{1,2}` with deg-5 center): `P'.filter (deg_V = 5)` (singleton `{z}`!)
  -- - otherwise (`P_{2m}` even path of deg-4 vertices): `P'.filter (deg_{D0} = 1)` (pair `{e1, e2}`!)
  let canonReq (P' : Finset (Fin N)) : Finset (Fin N) :=
    if P' = Q0 then {z0}
    else if (P'.filter (fun x => degIn G V x = 5)).Nonempty then P'.filter (fun x => degIn G V x = 5)
    else P'.filter (fun x => degIn G D0 x = 1)
  -- Helper: `propVertsA2 G V D0 Pcur = propCur` for EVERY `BranchInv` state!
  have hPropVertsEq : ∀ {X Qcur isHard Pcur propCur visited ins dep},
      BranchInv X Qcur isHard Pcur propCur visited ins dep →
      propVertsA2 G V D0 Pcur = propCur := by
    intro X Qcur isHard Pcur propCur visited ins dep hInv
    rcases hInv.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, hP0, _, _, hPr0, _⟩ |
      ⟨_, _, _, _, _, _, z, hzP, _, _, _, _, _, _, hzFilt, hPr1, _⟩ |
      ⟨_, _, _, _, hQe, _, _, _, _, _, _, _, _, hQdeg, _, _, _, e1, e2, _, _, _, hPr2, _, _, _, _, _, hFilt1⟩
    · subst Pcur; rw [hPr0]
      have hF5 : Q0.filter (fun x => degIn G V x = 5) = {z0} := by
        ext x; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hxQ, hx5⟩
          by_contra hne
          have hvN : x ∈ nbrsIn G D0 z0 := by
            have := hQ0lnbr x (mem_erase.mpr ⟨hne, hxQ⟩)
            exact (mem_nbrsIn G).mpr ⟨hQ0D hxQ, ((mem_nbrsIn G).mp (this.symm ▸ mem_singleton_self z0)).2.symm⟩
          have := (hz0spec.2.2.2 x hvN).1; omega
        · rintro rfl; exact ⟨hz0Q0, hz0spec.1⟩
      unfold propVertsA2; rw [hF5, ite_eq_left ⟨z0, mem_singleton_self z0⟩]; ext x; simp [mem_sdiff, mem_erase]; tauto
    · rw [hPr1]; unfold propVertsA2; rw [hzFilt, ite_eq_left ⟨z, mem_singleton_self z⟩]; ext x; simp [mem_sdiff, mem_erase]; tauto
    · rw [hPr2]
      have hF5 : Pcur.filter (fun x => degIn G V x = 5) = ∅ := by
        ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hxP; have := (hQdeg x (hQe ▸ mem_insert_of_mem hxP)).1; omega
      unfold propVertsA2; rw [hF5, ite_eq_right Finset.not_nonempty_empty, hFilt1]
  -- Helper: extract properties of any `v ∈ propCur`!
  have hvFacts_of_inv : ∀ {X Qcur isHard Pcur propCur visited ins dep v},
      BranchInv X Qcur isHard Pcur propCur visited ins dep → v ∈ propCur →
      let D := V \ (S ∪ X)
      v ∈ D ∧ v ∈ Qcur ∧ v ∈ Pcur ∧ v ∈ D0 ∧ degIn G V v ≤ 4 ∧ degIn G X v = 1 ∧
        (D.erase v).card = 2 * s ∧
        (∃ f : Fin N → Fin 2, IsEqualOn G (D.erase v) 2 f) ∧ IsBipartiteOn G (D.erase v) := by
    intro X Qcur isHard Pcur propCur visited ins dep v hInv hvProp
    have ⟨hSt, hPvis, hVisComp, hIns, hDep, _, _, hXeq, _, _, _, _, hCur⟩ := hInv
    set D := V \ (S ∪ X)
    have hDcard : D.card = 2 * s + 1 := by
      rw [card_sdiff_of_subset (union_subset hSt.1 hSt.2.1), card_union_of_disjoint hSt.2.2.1,
        hcard, hSt.2.2.2.2.1]; have := hSt.2.2.2.1; omega
    have hvBase : v ∈ D ∧ v ∈ Qcur ∧ v ∈ Pcur ∧ v ∈ D0 ∧ degIn G V v ≤ 4 ∧ degIn G X v = 1 ∧
        (∃ f : Fin N → Fin 2, IsEqualOn G (D.erase v) 2 f) ∧ IsBipartiteOn G (D.erase v) := by
      rcases hCur with ⟨_, hP0, hX0, hQ0, hPr0, _, _, _⟩ |
        ⟨_, hPne, hbipD, hQm, p, _, z, hzP, hQeq, _, hPsubD, _, hz5, _, _, hpeq, _, hlSpec, _⟩ |
        ⟨_, hPne, p, hpIns, hQeq, hPsubD, _, hpNotEr, hbipEr, hf0, hQodd, _, _, hQdeg, hQcl, hQconn, hPbip, e1, e2, he1P, he2P, _, hpeq, _, _, _, _, _, _⟩
      · have hvPr0 : v ∈ Q0.erase z0 := hPr0 ▸ hvProp
        have hvQ : v ∈ Q0 := mem_of_mem_erase hvPr0
        have hvD0 : v ∈ D0 := hQ0D hvQ
        have hvD : v ∈ D := by change v ∈ V \ (S ∪ X); rw [hX0]; exact hvD0
        have hvN : v ∈ nbrsIn G D0 z0 := by
          have := hQ0lnbr v hvPr0; exact (mem_nbrsIn G).mpr ⟨hvD0, ((mem_nbrsIn G).mp (this.symm ▸ mem_singleton_self z0)).2.symm⟩
        have hvl := hz0spec.2.2.2 v hvN
        obtain ⟨f, hf⟩ := lem_depart_two_bip G hcard hOre hDeg5 hSt0 hbip0 hvD0 (Or.inr ⟨Q0, hQ0mem, hvQ⟩)
        have hDeq0 : D = D0 := by change V \ (S ∪ X) = V \ (S ∪ X0); rw [hX0]
        refine ⟨hvD, hQ0.symm ▸ hvQ, hP0.symm ▸ hvQ, hvD0, by omega, hX0.symm ▸ hvl.2.2.2.1,
          ⟨f, hDeq0.symm ▸ hf⟩, hDeq0.symm ▸ isBipartiteOn_subset G (erase_subset _ _) hbip0⟩
      · have hvP : v ∈ Pcur := mem_of_mem_erase (hpeq ▸ hvProp)
        have hvQ : v ∈ Qcur := hQeq ▸ mem_insert_of_mem hvP
        have hvD : v ∈ D := hPsubD hvP
        have hvD0 : v ∈ D0 := ((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).1 hvP
        have hvl := hlSpec v (hpeq ▸ hvProp)
        have hvX1 : degIn G X v = 1 := by
          have hsp : degIn G V v = degIn G S v + degIn G X v + degIn G D v := degIn_split_two G hSt.1 hSt.2.1 hSt.2.2.1 v
          have h1 := hSt.2.2.2.2.2.2.2.2 v hvD
          have hD1 : 1 ≤ degIn G D v := card_pos.mpr ⟨z, (mem_nbrsIn G).mpr ⟨hPsubD hzP, hvl.2.1.symm⟩⟩
          omega
        obtain ⟨f, hf⟩ := lem_depart_two_bip G hcard hOre hDeg5 hSt hbipD hvD (Or.inr ⟨Qcur, hQm, hvQ⟩)
        exact ⟨hvD, hvQ, hvP, hvD0, by omega, hvX1, ⟨f, hf⟩, isBipartiteOn_subset G (erase_subset _ _) hbipD⟩
      · have hvP : v ∈ Pcur := by
          rw [hpeq] at hvProp; rcases mem_insert.mp hvProp with rfl | h'; exact he1P; exact (mem_singleton.mp h') ▸ he2P
        have hvQ : v ∈ Qcur := hQeq ▸ mem_insert_of_mem hvP
        have hvD : v ∈ D := hPsubD hvP
        have hvD0 : v ∈ D0 := ((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).1 hvP
        have hpD : p ∈ D := by
          have : p ∈ X0 := hIns hpIns
          have hpNotS : p ∉ S := Finset.disjoint_right.mp hSt0.2.2.1 this
          have hpNotX : p ∉ X := fun hx => by
            rw [hXeq] at hx; rcases mem_union.mp hx with h1 | h2
            · exact (mem_sdiff.mp h1).2 hpIns
            · exact (mem_sdiff.mp (hDep h2)).2 (mem_union_right _ this)
          exact mem_sdiff.mpr ⟨hSt0.2.1 this, by simp [hpNotS, hpNotX]⟩
        have hDeq : D = insert p (D.erase p) := (insert_erase hpD).symm
        have hErCard : (D.erase p).card = 2 * s := by rw [card_erase_of_mem hpD, hDcard]; omega
        have hpNotP : p ∉ Pcur := fun hm => (mem_sdiff.mp (((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).1 hm)).2 (mem_union_right _ (hIns hpIns))
        have hQerP : Qcur.erase p = Pcur := by rw [hQeq, erase_insert hpNotP]
        have hQsubD : Qcur ⊆ D := hQeq ▸ insert_subset hpD hPsubD
        obtain ⟨f, hf⟩ := lem_depart_two_oddCycle G (D0 := D.erase p) (p := p) (v := v)
          (notMem_erase p D) hErCard hf0 (hDeq ▸ hQsubD) (hQeq ▸ mem_insert_self p Pcur) hQodd
          (fun x hx => (hQdeg x hx).2.1) (fun x hx y hy => hQcl x hx y (hDeq.symm ▸ hy)) hQconn
          (hQerP ▸ hPbip) hvQ
        have hDeqEr : (insert p (D.erase p)).erase v = D.erase v := by rw [← hDeq]
        have hBipDv : IsBipartiteOn G (D.erase v) := by
          have hf' : IsEqualOn G (D.erase v) 2 f := hDeqEr ▸ hf
          refine ⟨colorClassOn (D.erase v) f 0, filter_subset _ _,
            fun x hx y hy hxy => hf'.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm),
            fun x hx y hy hxy => by
              have hfx : f x = 1 := (fin2_cases (f x)).resolve_left fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
              have hfy : f y = 1 := (fin2_cases (f y)).resolve_left fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, h⟩)
              exact hf'.1 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy (hfx.trans hfy.symm)⟩
        exact ⟨hvD, hvQ, hvP, hvD0, by have := (hQdeg v hvQ).1; omega, (hQdeg v hvQ).2.2.2.2, ⟨f, hDeqEr ▸ hf⟩, hBipDv⟩
    exact ⟨hvBase.1, hvBase.2.1, hvBase.2.2.1, hvBase.2.2.2.1, hvBase.2.2.2.2.1, hvBase.2.2.2.2.2.1,
      by rw [card_erase_of_mem hvBase.1, hDcard]; omega, hvBase.2.2.2.2.2.2.1, hvBase.2.2.2.2.2.2.2⟩
  -- Key step lemma (parameterized by explicit non-exit / non-drop hypotheses)!
  have hStep : ∀ {X Qcur isHard Pcur propCur visited ins dep v c},
      BranchInv X Qcur isHard Pcur propCur visited ins dep → v ∈ propCur →
      c ∈ X → G.Adj v c →
      1 ≤ degIn G S c →
      (∀ w ∈ (V \ (S ∪ X)).erase v, ¬ G.Adj v w → ¬ IsSoloAt G X w c) →
      ¬ (IsBipartiteOn G (V \ (S ∪ insert v (X.erase c))) ∧
          cleanPotA2 G V S (insert v (X.erase c)) < cleanPotA2 G V S X0) →
      let X' := insert v (X.erase c)
      ∃ Q' ∈ componentsOf G (V \ (S ∪ X')), c ∈ Q' ∧ c ∈ X0 ∧
        ∃ P_tgt ∈ componentsOf G D0,
          ((P_tgt ∈ visited ∧ (Q'.erase c ∈ visited ∨ Q'.erase c ∉ componentsOf G D0)) ∨
            (P_tgt = Q'.erase c ∧ ∃ isH' prop', P_tgt ∉ visited ∧
              BranchInv X' Q' isH' P_tgt prop'
                (insert P_tgt visited) (insert c ins) (insert v dep))) ∧
          nbrsIn G D0 c = insert v (canonReq P_tgt) ∧ v ∉ canonReq P_tgt ∧
          (canonReq P_tgt).Nonempty ∧
          (P_tgt = Q0 → ∀ u ∈ canonReq P_tgt, degIn G X0 u = 1) ∧
          (P_tgt ≠ Q0 → ∀ u ∈ canonReq P_tgt, degIn G X0 u = 2) := by
    intro X Qcur isHard Pcur propCur visited ins dep v c hInv hvProp hcX hvc hcUnmark hNoPartner hNoDrop
    have ⟨hSt, hPvis, hVisComp, hIns, hDep, hIns4, hDep4, hXeq, hScls, hOldRem, hInsCov, hDepNbr, hCur⟩ := hInv
    have ⟨hLargeEq, hSlenLe⟩ := hInvCounts hInv
    set D := V \ (S ∪ X)
    have hss := star3Comps_spec G hOre hDeg5 hSt
    obtain ⟨hvD, hvQ, hvP, hvD0, hvDeg4, hvX1, hD'size, ⟨fDel, hfDel⟩, hBipDv⟩ := hvFacts_of_inv hInv hvProp
    have hvsol : IsSoloAt G X v c := ⟨hcX, hvc, hvX1⟩
    have hcX0 : c ∈ X0 := by
      rw [hXeq] at hcX
      rcases mem_union.mp hcX with hc1 | hcDep
      · exact (mem_sdiff.mp hc1).1
      · exfalso
        rcases hCur with ⟨_, _, _, _, _, _, _, hDepE⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hDisjPD, _⟩ | ⟨_, _, _, _, _, _, hDisjPD, _⟩
        · rw [hDepE] at hcDep; exact notMem_empty c hcDep
        · have hcP := ((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).2.2.1 v hvP c (hDep hcDep) hvc
          exact Finset.disjoint_left.mp hDisjPD hcP hcDep
        · have hcP := ((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).2.2.1 v hvP c (hDep hcDep) hvc
          exact Finset.disjoint_left.mp hDisjPD hcP hcDep
    have ⟨hSt', hD'eq⟩ := cleanSwapA2_state G hSt hvD hvsol hcUnmark hNoPartner
    have hCompD0Disj : ∀ A ∈ componentsOf G D0, ∀ B ∈ componentsOf G D0, A ≠ B → Disjoint A B := fun A hA B hB hne => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
      obtain ⟨j, hj, hBj⟩ := List.getElem_of_mem hB
      have hij : i ≠ j := fun e => by subst e; exact hne hBj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hBj ▸ List.pairwise_iff_getElem.mp (componentsOf_spec G D0).2.1 i j hi hj hlt
      · exact (hBj ▸ List.pairwise_iff_getElem.mp (componentsOf_spec G D0).2.1 j i hj hi hgt).symm
    set X' := insert v (X.erase c)
    set D' := V \ (S ∪ X')
    have hss' := star3Comps_spec G hOre hDeg5 hSt'
    have hcNotDv : c ∉ D.erase v := fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 (mem_union_right _ hcX)
    -- Helper: every `K ∈ star3Comps G D'` NOT containing `c` is in `star3Comps G D` and (if `isHard = false`) `K ≠ Qcur`!
    have hOldStar : ∀ K ∈ star3Comps G D', c ∉ K → K ∈ star3Comps G D ∧ (isHard = false → K ≠ Qcur) := fun K hK hcNotK => by
      obtain ⟨_, hKD', ⟨hKc4, z, hzK, hz3, _, _⟩, _⟩ := hss'.1 K hK
      have hKsubD : K ⊆ D := fun x hx => by
        have hx1 : x ∈ insert c (D.erase v) := hD'eq ▸ hKD' hx
        exact mem_of_mem_erase ((mem_insert.mp hx1).resolve_left fun e => hcNotK (e ▸ hx))
      have hzD3 : degIn G D z = 3 := by
        have h1 : degIn G K z ≤ degIn G D z := degIn_mono G hKsubD z
        have h2 : degIn G D z ≤ 3 := (twoAcc_degD_le3 G hOre hDeg5 hSt).1 z (hKsubD hzK)
        omega
      have hQm := hss.2.1 z (hKsubD hzK) hzD3
      have hKeq : K = insert z (nbrsIn G D z) := by
        have hsub : nbrsIn G K z ⊆ nbrsIn G D z := fun y hy => (mem_nbrsIn G).mpr ⟨hKsubD ((mem_nbrsIn G).mp hy).1, ((mem_nbrsIn G).mp hy).2⟩
        have hEqN := eq_of_subset_of_card_le hsub (by unfold degIn at hz3 hzD3; omega)
        have hsub2 : insert z (nbrsIn G K z) ⊆ K := insert_subset hzK fun y hy => ((mem_nbrsIn G).mp hy).1
        have hzNotN : z ∉ nbrsIn G K z := fun h => G.loopless.irrefl z ((mem_nbrsIn G).mp h).2
        rw [← hEqN]
        exact (eq_of_subset_of_card_le hsub2 (by rw [card_insert_of_notMem hzNotN]; unfold degIn at hz3; omega)).symm
      refine ⟨hKeq ▸ hQm, fun _ hEqQ => ?_⟩
      have hv1 : v ∈ insert c (D.erase v) := hD'eq ▸ hKD' (hEqQ ▸ hvQ)
      rcases mem_insert.mp hv1 with hvcEq | hvE
      · exact (mem_sdiff.mp hvD).2 (mem_union_right _ (hvcEq ▸ hcX))
      · exact (mem_erase.mp hvE).1 rfl
    -- Case 1: `degIn G V c = 5` (large insertion) → `D'` is bipartite (by `bipartite_or_oddCycle_twoAcc`),
    -- `#largePayers` increases by 1, `#star3Comps` increases by at most 1 (at most `1` star containing `c`),
    -- so `cleanPotA2 G V S X' < cleanPotA2 G V S X0`, contradicting `hNoDec`!!
    have hcNotLarge : degIn G V c ≠ 5 := fun hc5 => by
      have hBip' : IsBipartiteOn G D' := by
        rcases bipartite_or_oddCycle_twoAcc G hOre hDeg5 hSt' hD'eq hcNotDv hBipDv with h | ⟨h4, _⟩
        · exact h
        · omega
      have hLargeInc : largePayersA2 G V S X' = insert c (largePayersA2 G V S X) := by
        ext x; simp only [largePayersA2, mem_filter, mem_insert]
        rw [show V \ (S ∪ X') = insert c (D.erase v) from hD'eq]
        change (x ∈ insert c (D.erase v) ∧ degIn G V x = 5) ↔ (x = c ∨ x ∈ D ∧ degIn G V x = 5)
        simp only [mem_insert, mem_erase]
        by_cases hxc : x = c
        · subst x; simp [hc5]
        · by_cases hxv : x = v
          · subst x; simp [hxc, show degIn G V v ≠ 5 by omega]
          · simp [hxc, hxv]
      have hcNotL : c ∉ largePayersA2 G V S X := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_union_right _ hcX)
      have hLleV : (largePayersA2 G V S X').card ≤ V.card := card_le_card (Subset.trans (filter_subset _ _) sdiff_subset)
      -- At most ONE `K ∈ star3Comps G D'` contains `c` (by pairwise disjointness!)!
      have hSlen' : (star3Comps G D').length ≤ (star3Comps G D0).length + 1 := by
        have hnd' : (star3Comps G D').Nodup := hss'.2.2.2.2
        have hnd : (star3Comps G D).Nodup := hss.2.2.2.2
        by_cases hexC : ∃ K0 ∈ star3Comps G D', c ∈ K0
        · obtain ⟨K0, hK0m, hcK0⟩ := hexC
          have hsub : (star3Comps G D').toFinset.erase K0 ⊆ (star3Comps G D).toFinset := fun K hK => by
            have ⟨hKne, hKm⟩ := mem_erase.mp hK
            have hcNK : c ∉ K := fun hcK => by
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hKm)
              obtain ⟨j, hj, hK0j⟩ := List.getElem_of_mem hK0m
              have hij : i ≠ j := fun e => hKne (by subst e; exact hK0j)
              have hdisj : Disjoint (star3Comps G D')[i] K0 := by
                rcases lt_or_gt_of_ne hij with hlt | hgt
                · exact hK0j ▸ List.pairwise_iff_getElem.mp hss'.2.2.2.1 i j hi hj hlt
                · exact (hK0j ▸ List.pairwise_iff_getElem.mp hss'.2.2.2.1 j i hj hi hgt).symm
              exact Finset.disjoint_left.mp hdisj hcK hcK0
            exact List.mem_toFinset.mpr (hOldStar K (List.mem_toFinset.mp hKm) hcNK).1
          have hle := card_le_card hsub
          rw [card_erase_of_mem (List.mem_toFinset.mpr hK0m), List.toFinset_card_of_nodup hnd',
            List.toFinset_card_of_nodup hnd] at hle
          have hpos : 1 ≤ (star3Comps G D').length := List.length_pos_of_mem hK0m
          have hLeD0 : (star3Comps G D).length ≤ (star3Comps G D0).length := by
            change (star3Comps G D).length + (if isHard then 1 else 0) ≤ (star3Comps G D0).length at hSlenLe
            split_ifs at hSlenLe <;> omega
          omega
        · push Not at hexC
          have hsub : (star3Comps G D').toFinset ⊆ (star3Comps G D).toFinset := fun K hK =>
            List.mem_toFinset.mpr (hOldStar K (List.mem_toFinset.mp hK) (hexC K (List.mem_toFinset.mp hK))).1
          have hle := card_le_card hsub
          rw [List.toFinset_card_of_nodup hnd', List.toFinset_card_of_nodup hnd] at hle
          have hLeD0 : (star3Comps G D).length ≤ (star3Comps G D0).length := by
            change (star3Comps G D).length + (if isHard then 1 else 0) ≤ (star3Comps G D0).length at hSlenLe
            split_ifs at hSlenLe <;> omega
          omega
      have hPotLt : cleanPotA2 G V S X' < cleanPotA2 G V S X0 := by
        unfold cleanPotA2
        change 2 * (V.card - (largePayersA2 G V S X').card) + (star3Comps G D').length <
          2 * (V.card - (largePayersA2 G V S X0).card) + (star3Comps G D0).length
        rw [hLargeInc, card_insert_of_notMem hcNotL, hLargeEq] at hLleV ⊢; omega
      exact absurd ⟨hBip', hPotLt⟩ hNoDrop
    have hcDeg4 : degIn G V c ≤ 4 := by have := hDeg5 c (hSt.2.1 hcX); omega
    have hLargeEq' : largePayersA2 G V S X' = largePayersA2 G V S X0 := by
      rw [← hLargeEq]; ext x; simp only [largePayersA2, mem_filter]
      rw [show V \ (S ∪ X') = insert c (D.erase v) from hD'eq]
      change (x ∈ insert c (D.erase v) ∧ degIn G V x = 5) ↔ (x ∈ D ∧ degIn G V x = 5)
      simp only [mem_insert, mem_erase]
      by_cases hxc : x = c
      · subst x; simp [hcNotLarge]
      · by_cases hxv : x = v
        · subst x; simp [show degIn G V v ≠ 5 by omega]
        · simp [hxc, hxv]
    -- Helper: `S'` (`X'`) equals `(X0 \ insert c ins) ∪ insert v dep`!
    have hX'eq : X' = (X0 \ insert c ins) ∪ insert v dep := by
      ext x; simp only [X', hXeq, mem_insert, mem_erase, mem_union, mem_sdiff]
      by_cases hxv : x = v
      · subst x; simp
      · by_cases hxc : x = c
        · subst x; have hcNotDep : c ∉ dep := fun h => (mem_sdiff.mp (hDep h)).2 (mem_union_right _ hcX0); simp [hxv, hcNotDep]
        · simp [hxv, hxc]
    -- Helper: `Qcur.erase v` becomes either `OldRemStar X' Pcur (Qcur.erase v)` (if `isHard = false`)
    -- OR `OldRemOdd X' (insert c ins) (Qcur.erase v)` (if `isHard = true`), PROVIDED `Qcur.erase v` has no neighbor `c`?
    -- Wait: check if `c` is adjacent to `Qcur.erase v` ONLY inside the two obstruction cases below!
    -- Split by `bipartite_or_oddCycle_twoAcc` on `D' = insert c (D.erase v)`!
    rcases bipartite_or_oddCycle_twoAcc G hOre hDeg5 hSt' hD'eq hcNotDv hBipDv with hBip' |
        ⟨hcEq4, K, hKsubDv, hKne, hKeven, hKbip, hKclDv, hQ'deg, hQ'cl, hQ'conn, e1, e2, he1K, he2K, he12, hcNbrK, he1d1, he2d1, hKint⟩
    · -- ==================== SUBCASE 1: `D'` IS BIPARTITE → `c` MUST FORM A `K_{1,3}` `Q'`! ====================
      have hexStar' : ∃ Q' ∈ star3Comps G D', c ∈ Q' := by
        by_contra hNoS; push Not at hNoS
        have hSlen' : (star3Comps G D').length < (star3Comps G D0).length := by
          have hnd' : (star3Comps G D').Nodup := hss'.2.2.2.2
          have hnd : (star3Comps G D).Nodup := hss.2.2.2.2
          cases isHard with
          | true =>
            have hsub : (star3Comps G D').toFinset ⊆ (star3Comps G D).toFinset := fun K hK =>
              List.mem_toFinset.mpr (hOldStar K (List.mem_toFinset.mp hK) (hNoS K (List.mem_toFinset.mp hK))).1
            have hle := card_le_card hsub
            rw [List.toFinset_card_of_nodup hnd', List.toFinset_card_of_nodup hnd] at hle
            change (star3Comps G D).length + 1 ≤ (star3Comps G D0).length at hSlenLe; omega
          | false =>
            have hQcurM : Qcur ∈ star3Comps G D := by
              rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨hF, _⟩
              · rw [hQ0]; change Q0 ∈ star3Comps G (V \ (S ∪ X)); rw [hX0]; exact hQ0mem
              · exact hQm
              · cases hF
            have hsub : (star3Comps G D').toFinset ⊆ (star3Comps G D).toFinset.erase Qcur := fun K hK => by
              have h1 := hOldStar K (List.mem_toFinset.mp hK) (hNoS K (List.mem_toFinset.mp hK))
              exact mem_erase.mpr ⟨h1.2 rfl, List.mem_toFinset.mpr h1.1⟩
            have hle := card_le_card hsub
            rw [List.toFinset_card_of_nodup hnd', card_erase_of_mem (List.mem_toFinset.mpr hQcurM),
              List.toFinset_card_of_nodup hnd] at hle
            have hpos : 1 ≤ (star3Comps G D).length := List.length_pos_of_mem hQcurM
            change (star3Comps G D).length + 0 ≤ (star3Comps G D0).length at hSlenLe; omega
        have hPotLt : cleanPotA2 G V S X' < cleanPotA2 G V S X0 := by
          unfold cleanPotA2
          change 2 * (V.card - (largePayersA2 G V S X').card) + (star3Comps G D').length <
            2 * (V.card - (largePayersA2 G V S X0).card) + (star3Comps G D0).length
          rw [hLargeEq']; omega
        exact absurd ⟨hBip', hPotLt⟩ hNoDrop
      obtain ⟨Q', hQ'm, hcQ'⟩ := hexStar'
      obtain ⟨_, hQ'D', ⟨hQ'c4, z', hz'Q', hz'3, hQ'li, hQ'lnbr⟩, hQ'cl⟩ := hss'.1 Q' hQ'm
      have hz'D3 : degIn G D' z' = 3 := by
        have h1 : degIn G Q' z' ≤ degIn G D' z' := degIn_mono G hQ'D' z'
        have h2 : degIn G D' z' ≤ 3 := (twoAcc_degD_le3 G hOre hDeg5 hSt').1 z' (hQ'D' hz'Q')
        omega
      have hz'spec := (twoAcc_degD_le3 G hOre hDeg5 hSt').2 z' (hQ'D' hz'Q') hz'D3
      have hcNeZ' : c ≠ z' := fun e => hcNotLarge (e ▸ hz'spec.1)
      have hcInN : c ∈ nbrsIn G D' z' := by
        have := hQ'lnbr c (mem_erase.mpr ⟨hcNeZ', hcQ'⟩)
        exact (mem_nbrsIn G).mpr ⟨hQ'D' hcQ', ((mem_nbrsIn G).mp (this.symm ▸ mem_singleton_self z')).2.symm⟩
      have hcSpec := hz'spec.2.2.2 c hcInN
      set P' := Q'.erase c
      have hP'subDv : P' ⊆ D.erase v := fun x hx =>
        (mem_insert.mp (hD'eq ▸ hQ'D' (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
      have hP'card3 : P'.card = 3 := by rw [card_erase_of_mem hcQ', hQ'c4]
      have hz'P' : z' ∈ P' := mem_erase.mpr ⟨hcNeZ'.symm, hz'Q'⟩
      have hvNotP' : v ∉ P' := fun hm => (mem_erase.mp (hP'subDv hm)).1 rfl
      have hvNeZ' : v ≠ z' := fun e => hvNotP' (e ▸ hz'P')
      -- `nbrsIn G D0 c = {v, z'}`! (Wait: `deg_V(c) = 3`, `deg_S(c) = 1`, `c ~ v` (`v ∈ D0`), `c ~ z'` (`z' ∈ D0`, since `deg_V(z') = 5` so `z' ∉ ins`!)!)
      have hz'D0 : z' ∈ D0 := by
        have hz'D : z' ∈ D := mem_of_mem_erase (hP'subDv hz'P')
        by_cases hz'X0 : z' ∈ X0
        · exfalso
          have hz'Ins : z' ∈ ins := by
            by_contra hni; exact (mem_sdiff.mp hz'D).2 (mem_union_right _ (hXeq ▸ mem_union_left _ (mem_sdiff.mpr ⟨hz'X0, hni⟩)))
          have := hIns4 z' hz'Ins; omega
        · have hz'NS : z' ∉ S := fun h => (mem_sdiff.mp hz'D).2 (mem_union_left _ h)
          exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz'D).1, by simp [hz'NS, hz'X0]⟩
      have hcNbrD0 : nbrsIn G D0 c = {v, z'} := by
        have hsub : ({v, z'} : Finset (Fin N)) ⊆ nbrsIn G D0 c :=
          insert_subset ((mem_nbrsIn G).mpr ⟨hvD0, hvc.symm⟩) (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hz'D0, ((mem_nbrsIn G).mp hcInN).2.symm⟩))
        have hcD0le2 : degIn G D0 c ≤ 2 := by
          have hsp := degIn_split_two G hSt0.1 hSt0.2.1 hSt0.2.2.1 c
          have h1 := hcSpec.1; have hS1 := hcSpec.2.2.1; unfold D0; omega
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair hvNeZ']; unfold degIn at hcD0le2; omega)).symm
      have hP'clDv : ∀ x ∈ P', ∀ y ∈ D.erase v, G.Adj x y → y ∈ P' := fun x hx y hy hxy =>
        mem_erase.mpr ⟨fun e => hcNotDv (e ▸ hy), hQ'cl x (mem_of_mem_erase hx) y (by change y ∈ D'; rw [hD'eq]; exact mem_insert_of_mem hy) hxy⟩
      have hP'conn : ∀ x ∈ P', ∀ y ∈ P', ReachIn G P' x y := fun x hx y hy => by
        have hto : ∀ u ∈ P', ReachIn G P' z' u := fun u hu => by
          by_cases huz : u = z'
          · subst huz; exact ReachIn.refl hz'P'
          · have := hQ'lnbr u (mem_erase.mpr ⟨huz, mem_of_mem_erase hu⟩)
            exact ReachIn.step (ReachIn.refl hz'P') hu ((mem_nbrsIn G).mp (this.symm ▸ mem_singleton_self z')).2.symm
        exact reachIn_trans (reachIn_symm (hto x hx)) (hto y hy)
      -- Check if `z' ∈ Qcur.erase v` (Case 1A: restoration of `Pcur`!) or `z' ∈ R` for an old `OldRemStar` (Case 1B!) or brand-new `K_{1,2}` (Case 1C!)!
      -- Notice: `z'` has `degIn G V z' = 5`, so `z'` can NEVER lie in any `OldRemOdd` (all `deg_V = 4`) OR in an odd-cycle `Qcur` (all `deg_V = 4`)!
      by_cases hZcur : z' ∈ Qcur.erase v
      · -- Case 1A: `isHard = false` (`z'` has `deg_V = 5`!) and `z'` is the center of `Pcur`!
        rcases hCur with ⟨_, hP0, hX0, hQ0, _, _, _, _⟩ |
          ⟨_, hPne, _, _, p, hpI, z, hzP, hQeq, hPc3, _, _, hz5, hzX2, hzFilt, hpeq, _, hlSpec, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hQdeg, _⟩
        · have hz'Q0 : z' ∈ Q0 := hQ0 ▸ mem_of_mem_erase hZcur
          have hz'eq0 : z' = z0 := by
            by_contra hne
            have hN : z' ∈ nbrsIn G D0 z0 := by
              have := hQ0lnbr z' (mem_erase.mpr ⟨hne, hz'Q0⟩)
              exact (mem_nbrsIn G).mpr ⟨hQ0D hz'Q0, ((mem_nbrsIn G).mp (this.symm ▸ mem_singleton_self z0)).2.symm⟩
            have := (hz0spec.2.2.2 z' hN).1; omega
          have hReq0 : canonReq Q0 = {z0} := by simp [canonReq]
          refine ⟨Q', (hss'.1 Q' hQ'm).1, hcQ', hcX0, Q0, hQ0comp,
            Or.inl ⟨hP0 ▸ hPvis, Or.inr fun hP'c => by
              have hne : P' ≠ Q0 := fun e => by rw [e] at hP'card3; omega
              exact Finset.disjoint_left.mp (hCompD0Disj P' hP'c Q0 hQ0comp hne) hz'P' (hz'eq0 ▸ hz0Q0)⟩,
            ?_, ?_, hReq0 ▸ ⟨z0, mem_singleton_self z0⟩,
            fun _ u hu => by rw [hReq0, mem_singleton] at hu; rw [hu]; exact hz0spec.2.2.1,
            fun h => (h rfl).elim⟩
          · rw [hcNbrD0, hReq0, hz'eq0]
          · rw [hReq0, mem_singleton]; exact hz'eq0 ▸ hvNeZ'
        · have hz'eq : z' = z := by
            by_contra hne
            rcases mem_insert.mp (hQeq ▸ mem_of_mem_erase hZcur) with rfl | hz'P
            · have := hIns4 z' hpI; omega
            · have := (hlSpec z' (hpeq.symm ▸ mem_erase.mpr ⟨hne, hz'P⟩)).1; omega
          have hReqEq : canonReq Pcur = {z} := by
            unfold canonReq; rw [ite_eq_right hPne, ite_eq_left ⟨z, hzFilt.symm ▸ mem_singleton_self z⟩, hzFilt]
          refine ⟨Q', (hss'.1 Q' hQ'm).1, hcQ', hcX0, Pcur, hVisComp Pcur hPvis,
            Or.inl ⟨hPvis, by
              by_cases heq : P' = Pcur
              · exact Or.inl (by change P' ∈ visited; rw [heq]; exact hPvis)
              · exact Or.inr fun hP'c => Finset.disjoint_left.mp (hCompD0Disj P' hP'c Pcur (hVisComp Pcur hPvis) heq) hz'P' (hz'eq ▸ hzP)⟩,
            ?_, ?_, hReqEq ▸ ⟨z, mem_singleton_self z⟩,
            fun h => (hPne h).elim, fun _ u hu => by rw [hReqEq, mem_singleton] at hu; exact hu ▸ hzX2⟩
          · rw [hcNbrD0, hReqEq, hz'eq]
          · rw [hReqEq, mem_singleton]; exact hz'eq ▸ hvNeZ'
        · exfalso; have := (hQdeg z' (mem_of_mem_erase hZcur)).1; omega
      · by_cases hZold : ∃ Po ∈ visited, Po ≠ Pcur ∧ ∃ R, OldRemStar X Po R ∧ z' ∈ R
        · -- Case 1B: restoration of old damaged `K_{1,3}` `Po ∈ visited`!
          obtain ⟨Po, hPoV, _, R, ⟨zo, hzoP, hzoR, _, _, hzo5, _, hRleaves, _, hO0, hOne⟩, hz'R⟩ := hZold
          have hz'eq : z' = zo := by
            by_contra hne; have := (hRleaves z' (mem_erase.mpr ⟨hne, hz'R⟩)).1; omega
          have hReqEq : canonReq Po = {zo} := by
            by_cases h0 : Po = Q0
            · unfold canonReq; rw [ite_eq_left h0, hO0 h0]
            · obtain ⟨_, hFilt, _⟩ := hOne h0
              unfold canonReq; rw [ite_eq_right h0, ite_eq_left ⟨zo, hFilt.symm ▸ mem_singleton_self zo⟩, hFilt]
          refine ⟨Q', (hss'.1 Q' hQ'm).1, hcQ', hcX0, Po, hVisComp Po hPoV,
            Or.inl ⟨hPoV, by
              by_cases heq : P' = Po
              · exact Or.inl (by change P' ∈ visited; rw [heq]; exact hPoV)
              · exact Or.inr fun hP'c => Finset.disjoint_left.mp (hCompD0Disj P' hP'c Po (hVisComp Po hPoV) heq) hz'P' (hz'eq ▸ hzoP)⟩,
            ?_, ?_, hReqEq ▸ ⟨zo, mem_singleton_self zo⟩,
            fun h0 u hu => by rw [hReqEq, mem_singleton] at hu; rw [hu, hO0 h0]; exact hz0spec.2.2.1,
            fun hNe u hu => by rw [hReqEq, mem_singleton] at hu; rw [hu]; exact (hOne hNe).2.2⟩
          · rw [hcNbrD0, hReqEq, hz'eq]
          · rw [hReqEq, mem_singleton]; exact hz'eq ▸ hvNeZ'
        · -- Case 1C: brand-new original `K_{1,2}` piece `P' ∉ visited`!
          -- First note `P'` is disjoint from `Qcur.erase v` AND from ALL old remnants `R` (star or odd)!
          have hP'disjCur : Disjoint P' (Qcur.erase v) := Finset.disjoint_left.mpr fun x hxP' hxQ => by
            -- `Qcur.erase v` is closed in `D.erase v`, so since `P'` is connected in `D.erase v`, `z' ∈ Qcur.erase v`!
            have hQcl' : ∀ a ∈ Qcur.erase v, ∀ b ∈ D.erase v, G.Adj a b → b ∈ Qcur.erase v := fun a ha b hb hab => by
              rcases hCur with ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hQcl, _⟩
              · exact mem_erase.mpr ⟨(mem_erase.mp hb).1, hQ0cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab⟩
              · exact mem_erase.mpr ⟨(mem_erase.mp hb).1, (hss.1 Qcur hQm).2.2.2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab⟩
              · exact mem_erase.mpr ⟨(mem_erase.mp hb).1, hQcl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab⟩
            have hstay : ∀ {u w}, ReachIn G P' u w → u ∈ Qcur.erase v → w ∈ Qcur.erase v := by
              intro u w hr; induction hr with | refl => exact id | step _ hw hadj ih => intro hu; exact hQcl' _ (ih hu) _ (hP'subDv hw) hadj
            exact hZcur (hstay (hP'conn x hxP' z' hz'P') hxQ)
          have hP'disjOld : ∀ Po ∈ visited, Po ≠ Pcur → ∀ R, (OldRemStar X Po R ∨ OldRemOdd X ins Po R) → Disjoint P' R := by
            intro Po hPoV hPoNe R hOR
            refine Finset.disjoint_left.mpr fun x hxP' hxR => ?_
            have hRcl : ∀ a ∈ R, ∀ b ∈ D, G.Adj a b → b ∈ R := by
              rcases hOR with hS | hO; exact hS.choose_spec.2.2.2.2.2.2.2.1; exact hO.2.2.2.1
            have hstay : ∀ {u w}, ReachIn G P' u w → u ∈ R → w ∈ R := by
              intro u w hr; induction hr with | refl => exact id | step _ hw hadj ih => intro hu; exact hRcl _ (ih hu) _ (mem_of_mem_erase (hP'subDv hw)) hadj
            have hz'R : z' ∈ R := hstay (hP'conn x hxP' z' hz'P') hxR
            rcases hOR with hS | hO
            · exact hZold ⟨Po, hPoV, hPoNe, R, hS, hz'R⟩
            · have := hO.2.2.1 z' hz'R; omega
          -- Hence `P' ⊆ D0`, `Disjoint P' dep`, `P'` closed in `D0`, `P' ∈ componentsOf G D0`, `P' ∉ visited`!
          have hP'subD0 : P' ⊆ D0 := fun x hx => by
            have hxD := mem_of_mem_erase (hP'subDv hx)
            by_cases hxX0 : x ∈ X0
            · exfalso
              have hxIns : x ∈ ins := by
                by_contra hni; exact (mem_sdiff.mp hxD).2 (mem_union_right _ (hXeq ▸ mem_union_left _ (mem_sdiff.mpr ⟨hxX0, hni⟩)))
              rcases hInsCov x hxIns with hxQ | ⟨Po, hPoV, hPoNe, R, hOR, hxR⟩
              · exact Finset.disjoint_left.mp hP'disjCur hx (mem_erase.mpr ⟨(mem_erase.mp (hP'subDv hx)).1, hxQ⟩)
              · exact Finset.disjoint_left.mp (hP'disjOld Po hPoV hPoNe R hOR) hx hxR
            · have hxNS : x ∉ S := fun h => (mem_sdiff.mp hxD).2 (mem_union_left _ h)
              exact mem_sdiff.mpr ⟨(mem_sdiff.mp hxD).1, by simp [hxNS, hxX0]⟩
          have hP'disjDep : Disjoint P' dep := Finset.disjoint_left.mpr fun x hxP' hxDep =>
            (mem_sdiff.mp (mem_of_mem_erase (hP'subDv hxP'))).2 (mem_union_right _ (hXeq ▸ mem_union_right _ hxDep))
          have hP'clD0 : ∀ x ∈ P', ∀ y ∈ D0, G.Adj x y → y ∈ P' := fun x hx y hy hxy => by
            by_cases hyDep : y ∈ dep
            · exfalso
              rcases hDepNbr y hyDep x (mem_of_mem_erase (hP'subDv hx)) hxy.symm with hxQ | ⟨Po, hPoV, hPoNe, R, hOR, hxR⟩
              · exact Finset.disjoint_left.mp hP'disjCur hx (mem_erase.mpr ⟨(mem_erase.mp (hP'subDv hx)).1, hxQ⟩)
              · exact Finset.disjoint_left.mp (hP'disjOld Po hPoV hPoNe R hOR) hx hxR
            · by_cases hyv : y = v
              · exfalso; subst y
                have hQcl : ∀ a ∈ Qcur, ∀ b ∈ D, G.Adj a b → b ∈ Qcur := by
                  rcases hCur with ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hQc, _⟩
                  · exact hQ0cl
                  · exact (hss.1 Qcur hQm).2.2.2
                  · exact hQc
                exact Finset.disjoint_left.mp hP'disjCur hx (mem_erase.mpr ⟨(mem_erase.mp (hP'subDv hx)).1, hQcl v hvQ x (mem_of_mem_erase (hP'subDv hx)) hxy.symm⟩)
              · have hyDv : y ∈ D.erase v := mem_erase.mpr ⟨hyv, mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun hySX => by
                  rcases mem_union.mp hySX with hyS | hyX
                  · exact (mem_sdiff.mp hy).2 (mem_union_left _ hyS)
                  · rw [hXeq] at hyX; rcases mem_union.mp hyX with h1 | h2
                    · exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp h1).1)
                    · exact hyDep h2⟩⟩
                exact hP'clDv x hx y hyDv hxy
          have hP'comp : P' ∈ componentsOf G D0 := mem_componentsOf_of_closed_conn' G hP'subD0 ⟨z', hz'P'⟩ hP'clD0 hP'conn
          have hP'neQ0 : P' ≠ Q0 := fun e => by rw [e, hQ0c4] at hP'card3; omega
          have hP'notVis : P' ∉ visited := fun hP'vis => by
            by_cases hEqCur : P' = Pcur
            · exact hZcur (by
                rcases hCur with ⟨_, h0, _⟩ | ⟨_, _, _, _, _, _, _, _, hQeq, _⟩ | ⟨_, _, _, _, hQeq, _⟩
                · exact (hP'neQ0 (hEqCur.trans h0)).elim
                · exact mem_erase.mpr ⟨hvNeZ'.symm, hQeq ▸ mem_insert_of_mem (hEqCur ▸ hz'P')⟩
                · exact mem_erase.mpr ⟨hvNeZ'.symm, hQeq ▸ mem_insert_of_mem (hEqCur ▸ hz'P')⟩)
            · obtain ⟨R, hOR⟩ := hOldRem P' hP'vis hEqCur
              rcases hOR with hS | hO
              · have ⟨zo, hzoP, hzoR, _⟩ := hS
                exact Finset.disjoint_left.mp (hP'disjOld P' hP'vis hEqCur R (Or.inl hS)) hzoP hzoR
              · obtain ⟨_, _, _, _, _, _, _, hEvenP'⟩ := hO
                obtain ⟨k, hk⟩ := hEvenP'; omega
          -- `degIn G X0 z' = 2`, `P'.filter (deg_V = 5) = {z'}`, leaves of `P'` have `deg_V = 3` and `nbrsIn G P' l = {z'}`!
          have hP'leaves : ∀ l ∈ P'.erase z', degIn G V l = 3 ∧ G.Adj z' l ∧ nbrsIn G P' l = {z'} := fun l hl => by
            have hlQ' : l ∈ Q'.erase z' := mem_erase.mpr ⟨(mem_erase.mp hl).1, mem_of_mem_erase (mem_of_mem_erase hl)⟩
            have hlnbr := hQ'lnbr l hlQ'
            have hzl : G.Adj z' l := ((mem_nbrsIn G).mp (hlnbr.symm ▸ mem_singleton_self z')).2.symm
            have hlN : l ∈ nbrsIn G D' z' := (mem_nbrsIn G).mpr ⟨hQ'D' (mem_of_mem_erase hlQ'), hzl⟩
            have hsub : nbrsIn G P' l = {z'} := by
              ext w; simp only [mem_nbrsIn, mem_singleton]
              constructor
              · rintro ⟨hwP', hlw⟩
                exact mem_singleton.mp (hlnbr ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hwP', hlw⟩)
              · rintro rfl; exact ⟨hz'P', hzl.symm⟩
            exact ⟨(hz'spec.2.2.2 l hlN).1, hzl, hsub⟩
          have hz'Filt : P'.filter (fun x => degIn G V x = 5) = {z'} := by
            ext x; simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨hxP', hx5⟩
              by_contra hne; have := (hP'leaves x (mem_erase.mpr ⟨hne, hxP'⟩)).1; omega
            · rintro rfl; exact ⟨hz'P', hz'spec.1⟩
          have hz'X02 : degIn G X0 z' = 2 := by
            have hsp := degIn_split_two G hSt0.1 hSt0.2.1 hSt0.2.2.1 z'
            have hD0eq : nbrsIn G D0 z' = P'.erase z' := by
              ext w; simp only [mem_nbrsIn, mem_erase]
              constructor
              · rintro ⟨hwD0, hzw⟩
                exact ⟨fun e => G.loopless.irrefl z' (e ▸ hzw), hP'clD0 z' hz'P' w hwD0 hzw⟩
              · rintro ⟨hwz, hwP'⟩; exact ⟨hP'subD0 hwP', (hP'leaves w (mem_erase.mpr ⟨hwz, hwP'⟩)).2.1⟩
            have hD02 : degIn G D0 z' = 2 := by unfold degIn; rw [hD0eq, card_erase_of_mem hz'P', hP'card3]
            have hS1 : degIn G S z' = 1 := hz'spec.2.1
            unfold D0 at hD02; omega
          -- Lift `OldRemStar` / `OldRemOdd` from `(X, ins)` to `(X', insert c ins)` (since `c` only touches `z' ∈ P'`, disjoint from all old remnants & `Qcur.erase v`!)
          have hNoAdjCR : ∀ R, R ⊆ D.erase v → Disjoint P' R → ∀ x ∈ R, ¬ G.Adj c x := fun R hRsub hRdisj x hx hcx => by
            have hxQ' := hQ'cl c hcQ' x (by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hRsub hx)) hcx
            have hxc : x ≠ c := fun e => G.loopless.irrefl c (e ▸ hcx)
            exact Finset.disjoint_left.mp hRdisj (mem_erase.mpr ⟨hxc, hxQ'⟩) hx
          have hOldLift : ∀ Po ∈ visited, Po ≠ Pcur → ∀ R,
              (OldRemStar X Po R ∨ OldRemOdd X ins Po R) →
              (OldRemStar X' Po R ∨ OldRemOdd X' (insert c ins) Po R) := by
            intro Po hPoV hPoNe R hOR
            have hDisjPR := hP'disjOld Po hPoV hPoNe R hOR
            have hvNotR : v ∉ R := fun hvR => by
              have hRcl : ∀ a ∈ R, ∀ b ∈ D, G.Adj a b → b ∈ R := by
                rcases hOR with hS | hO; exact hS.choose_spec.2.2.2.2.2.2.2.1; exact hO.2.2.2.1
              -- `Qcur` is connected and contains `v`, so `Qcur ⊆ R`!
              have hQsubR : Qcur ⊆ R := fun y hy => by
                have hQconn : ∀ a ∈ Qcur, ∀ b ∈ Qcur, ReachIn G Qcur a b := by
                  rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hQc, _⟩
                  · rw [hQ0]; exact ((componentsOf_spec G D0).1 Q0 hQ0comp).2.2.2
                  · exact ((componentsOf_spec G D).1 Qcur (hss.1 Qcur hQm).1).2.2.2
                  · exact hQc
                have hQD : Qcur ⊆ D := by
                  rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, p, hpI, hQe, hPs, _, _, _, _, _, _, _, _, _, _, _⟩
                  · rw [hQ0]; change Q0 ⊆ V \ (S ∪ X); rw [hX0]; exact hQ0D
                  · exact (hss.1 Qcur hQm).2.1
                  · exact hQe ▸ insert_subset (by
                      have hpX0 := hIns hpI
                      have hpNotDep : p ∉ dep := fun h => (mem_sdiff.mp (hDep h)).2 (mem_union_right _ hpX0)
                      exact mem_sdiff.mpr ⟨hSt0.2.1 hpX0, by
                        simp [Finset.disjoint_right.mp hSt0.2.2.1 hpX0, hXeq, hpI, hpNotDep]⟩) hPs
                have hstay : ∀ {a b}, ReachIn G Qcur a b → a ∈ R → b ∈ R := by
                  intro a b hr; induction hr with | refl => exact id | step _ hb hab ih => intro ha; exact hRcl _ (ih ha) _ (hQD hb) hab
                exact hstay (hQconn v hvQ y hy) hvR
              have hOR' := hOR
              rcases hOR' with ⟨zo, _, hzoR, hRc3, _, hzo5, _, _, _, _, _⟩ | ⟨hRsubD0, _, hR4, _, hRconn0, ⟨q, _, hqR, hqd1⟩, _, _⟩
              · rcases hCur with ⟨_, _, _, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hQdeg, _⟩
                · have := card_le_card hQsubR; rw [hQ0, hQ0c4] at this; omega
                · have := card_le_card hQsubR; have := (hss.1 Qcur hQm).2.2.1.1; omega
                · have hv2 := (hQdeg v hvQ).2.1
                  have hQge3 : 3 ≤ Qcur.card := by
                    have hsub : insert v (nbrsIn G Qcur v) ⊆ Qcur := insert_subset hvQ fun w hw => ((mem_nbrsIn G).mp hw).1
                    have hvN : v ∉ nbrsIn G Qcur v := fun h => G.loopless.irrefl v ((mem_nbrsIn G).mp h).2
                    have := card_le_card hsub; rw [card_insert_of_notMem hvN] at this; unfold degIn at hv2; omega
                  have hEqQR : Qcur = R := eq_of_subset_of_card_le hQsubR (by omega)
                  have := (hQdeg zo (hEqQR.symm ▸ hzoR)).1; omega
              · rcases hCur with ⟨_, _, _, hQ0, _⟩ | ⟨_, _, _, _, _, _, z, hzP, hQe, _, _, _, hz5, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hQdeg, hQcl, _, _⟩
                · have := hR4 z0 (hQsubR (hQ0 ▸ hz0Q0)); omega
                · have := hR4 z (hQsubR (hQe ▸ mem_insert_of_mem hzP)); omega
                · have hqQ : q ∈ Qcur := by
                    have hstay : ∀ {a b}, ReachIn G R a b → a ∈ Qcur → b ∈ Qcur := by
                      intro a b hr; induction hr with
                      | refl => exact id
                      | step _ hb hab ih => intro ha; exact hQcl _ (ih ha) _ (hRsubD0 hb) hab
                    exact hstay (hRconn0 v hvR q hqR) hvQ
                  have hq2 : degIn G (V \ (S ∪ X)) q = 2 := (hQdeg q hqQ).2.2.1
                  have hq1 : degIn G (V \ (S ∪ X)) q = 1 := hqd1
                  exact absurd (hq2.symm.trans hq1) (by decide)
            rcases hOR with ⟨zo, hzoP, hzoR, hRc3, hRsubD, hzo5, hzo2, hRlv, hRcl, hO0, hOne⟩ |
                ⟨hRsubD, hRne, hR4, hRcl, hRconn, ⟨q, hqIns, hqR, hqd1⟩, huPR, hEvenPo⟩
            · have hRsubDv : R ⊆ D.erase v := fun x hx => mem_erase.mpr ⟨fun e => hvNotR (e ▸ hx), hRsubD hx⟩
              left
              exact ⟨zo, hzoP, hzoR, hRc3, fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hRsubDv hx), hzo5, hzo2, hRlv,
                fun x hx y hy hxy => by
                  have hy1 : y ∈ insert c (D.erase v) := hD'eq ▸ hy
                  rcases mem_insert.mp hy1 with hyc | hyDv
                  · rw [hyc] at hxy; exact (hNoAdjCR R hRsubDv hDisjPR x hx hxy.symm).elim
                  · exact hRcl x hx y (mem_of_mem_erase hyDv) hxy, hO0, hOne⟩
            · have hRsubDv : R ⊆ D.erase v := fun x hx => mem_erase.mpr ⟨fun e => hvNotR (e ▸ hx), hRsubD hx⟩
              right
              have hqd1' : degIn G D' q = 1 := by
                have hEq : nbrsIn G D' q = nbrsIn G D q := by
                  ext w; simp only [mem_nbrsIn]
                  constructor
                  · rintro ⟨hwD', hqw⟩
                    have hw1 : w ∈ insert c (D.erase v) := hD'eq ▸ hwD'
                    rcases mem_insert.mp hw1 with hwc | hwDv
                    · rw [hwc] at hqw; exact (hNoAdjCR R hRsubDv hDisjPR q hqR hqw.symm).elim
                    · exact ⟨mem_of_mem_erase hwDv, hqw⟩
                  · rintro ⟨hwD, hqw⟩
                    exact ⟨by rw [hD'eq]; exact mem_insert_of_mem (hRsubDv (hRcl q hqR w hwD hqw)), hqw⟩
                unfold degIn at hqd1 ⊢; rw [hEq]; exact hqd1
              exact ⟨fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hRsubDv hx), hRne, hR4,
                fun x hx y hy hxy => by
                  have hy1 : y ∈ insert c (D.erase v) := hD'eq ▸ hy
                  rcases mem_insert.mp hy1 with hyc | hyDv
                  · rw [hyc] at hxy; exact (hNoAdjCR R hRsubDv hDisjPR x hx hxy.symm).elim
                  · exact hRcl x hx y (mem_of_mem_erase hyDv) hxy,
                hRconn, ⟨q, mem_insert_of_mem hqIns, hqR, hqd1'⟩, huPR, hEvenPo⟩
          -- Retire `Qcur.erase v` as `OldRemStar X' Pcur (Qcur.erase v)` (if `isHard = false`) or `OldRemOdd X' (insert c ins) Pcur (Qcur.erase v)` (if `isHard = true`)!
          have hCurRem : OldRemStar X' Pcur (Qcur.erase v) ∨ OldRemOdd X' (insert c ins) Pcur (Qcur.erase v) := by
            have hQerSubDv : Qcur.erase v ⊆ D.erase v := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, by
              rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, p, hpI, hQe, hPs, _⟩
              · change x ∈ V \ (S ∪ X); rw [hX0]; exact hQ0D (hQ0 ▸ mem_of_mem_erase hx)
              · exact (hss.1 Qcur hQm).2.1 (mem_of_mem_erase hx)
              · rcases mem_insert.mp (hQe ▸ mem_of_mem_erase hx) with hxp | hxP
                · rw [hxp]; have hpX0 := hIns hpI
                  have hpNotDep : p ∉ dep := fun h => (mem_sdiff.mp (hDep h)).2 (mem_union_right _ hpX0)
                  exact mem_sdiff.mpr ⟨hSt0.2.1 hpX0, by simp [Finset.disjoint_right.mp hSt0.2.2.1 hpX0, hXeq, hpI, hpNotDep]⟩
                · exact hPs hxP⟩
            have hNoC := hNoAdjCR (Qcur.erase v) hQerSubDv hP'disjCur
            rcases hCur with ⟨_, hP0, hX0, hQ0, hPr0, _, _, _⟩ |
              ⟨_, hPne, _, hQm, p, hpI, z, hzP, hQeq, hPc3, hPsubD, _, hz5, hzX2, hzFilt, hpeq, _, hlSpec, hpz⟩ |
              ⟨_, hPne, p, hpI, hQeq, hPsubD, _, _, _, _, _, hPeven, _, hQdeg, hQcl, hQconn, _, e1, e2, he1P, he2P, he12, hpeq, hpNbrP, _⟩
            · left
              rw [hP0, hQ0]
              have hvPr0 : v ∈ Q0.erase z0 := hPr0 ▸ hvProp
              have hvNe0 : v ≠ z0 := (mem_erase.mp hvPr0).1
              have hz0Er : z0 ∈ Q0.erase v := mem_erase.mpr ⟨hvNe0.symm, hz0Q0⟩
              have hz0d2 : degIn G (Q0.erase v) z0 = 2 := by
                have hEq : nbrsIn G (Q0.erase v) z0 = (nbrsIn G Q0 z0).erase v := by
                  ext w; simp only [mem_nbrsIn, mem_erase]; tauto
                have hvNz0 : v ∈ nbrsIn G Q0 z0 := (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hvPr0,
                  ((mem_nbrsIn G).mp ((hQ0lnbr v hvPr0).symm ▸ mem_singleton_self z0)).2.symm⟩
                unfold degIn at hz0d3 ⊢; rw [hEq, card_erase_of_mem hvNz0]; omega
              refine ⟨z0, hz0Q0, hz0Er, by rw [card_erase_of_mem (mem_of_mem_erase hvPr0), hQ0c4],
                fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hQerSubDv (hQ0.symm ▸ hx)), hz0spec.1, hz0d2, fun l hl => ?_,
                fun x hx y hy hxy => ?_, fun _ => rfl, fun h => (h rfl).elim⟩
              · have hlQ0 : l ∈ Q0.erase z0 := mem_erase.mpr ⟨(mem_erase.mp hl).1, mem_of_mem_erase (mem_of_mem_erase hl)⟩
                have hln := hQ0lnbr l hlQ0
                have hzl : G.Adj z0 l := ((mem_nbrsIn G).mp (hln.symm ▸ mem_singleton_self z0)).2.symm
                have hlN : l ∈ nbrsIn G D0 z0 := (mem_nbrsIn G).mpr ⟨hQ0D (mem_of_mem_erase hlQ0), hzl⟩
                refine ⟨(hz0spec.2.2.2 l hlN).1, ?_⟩
                ext w; simp only [mem_nbrsIn, mem_singleton]
                exact ⟨fun ⟨hwE, hlw⟩ => mem_singleton.mp (hln ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hwE, hlw⟩),
                  fun e => e ▸ ⟨hz0Er, hzl.symm⟩⟩
              · have hy1 : y ∈ insert c (D.erase v) := hD'eq ▸ hy
                rcases mem_insert.mp hy1 with hyc | hyDv
                · rw [hyc] at hxy; exact (hNoC x (hQ0.symm ▸ hx) hxy.symm).elim
                · have hyD0 : y ∈ D0 := by change y ∈ V \ (S ∪ X0); rw [← hX0]; exact mem_of_mem_erase hyDv
                  exact mem_erase.mpr ⟨(mem_erase.mp hyDv).1, hQ0cl x (mem_of_mem_erase hx) y hyD0 hxy⟩
            · left
              have hvNeZ : v ≠ z := (mem_erase.mp (hpeq ▸ hvProp)).1
              have hzQ : z ∈ Qcur := hQeq ▸ mem_insert_of_mem hzP
              have hzEr : z ∈ Qcur.erase v := mem_erase.mpr ⟨hvNeZ.symm, hzQ⟩
              obtain ⟨_, _, ⟨hQc4, z1, hz1Q, hz1d3, _, hQlnbr⟩, hQcl⟩ := hss.1 Qcur hQm
              have hz1spec := (twoAcc_degD_le3 G hOre hDeg5 hSt).2 z1 ((hss.1 Qcur hQm).2.1 hz1Q) (by
                have h1 : degIn G Qcur z1 ≤ degIn G D z1 := degIn_mono G (hss.1 Qcur hQm).2.1 z1
                have h2 : degIn G D z1 ≤ 3 := (twoAcc_degD_le3 G hOre hDeg5 hSt).1 z1 ((hss.1 Qcur hQm).2.1 hz1Q)
                change degIn G D z1 = 3; omega)
              have hz1eq : z1 = z := by
                by_contra hne
                rcases mem_insert.mp (hQeq ▸ hz1Q) with rfl | hz1P
                · have := hIns4 z1 hpI; omega
                · have := (hlSpec z1 (hpeq.symm ▸ mem_erase.mpr ⟨hne, hz1P⟩)).1; omega
              subst z1
              have hzd2 : degIn G (Qcur.erase v) z = 2 := by
                have hEq : nbrsIn G (Qcur.erase v) z = (nbrsIn G Qcur z).erase v := by
                  ext w; simp only [mem_nbrsIn, mem_erase]; tauto
                have hvNz : v ∈ nbrsIn G Qcur z := (mem_nbrsIn G).mpr ⟨hvQ, (hlSpec v (hpeq ▸ hvProp)).2.1⟩
                unfold degIn at hz1d3 ⊢; rw [hEq, card_erase_of_mem hvNz]; omega
              refine ⟨z, hzP, hzEr, by rw [card_erase_of_mem hvQ, hQc4],
                fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hQerSubDv hx), hz5, hzd2, fun l hl => ?_,
                fun x hx y hy hxy => ?_, fun h => (hPne h).elim, fun _ => ⟨hPc3, hzFilt, hzX2⟩⟩
              · have hlQ : l ∈ Qcur.erase z := mem_erase.mpr ⟨(mem_erase.mp hl).1, mem_of_mem_erase (mem_of_mem_erase hl)⟩
                have hln := hQlnbr l hlQ
                have hzl : G.Adj z l := ((mem_nbrsIn G).mp (hln.symm ▸ mem_singleton_self z)).2.symm
                have hlN : l ∈ nbrsIn G D z := (mem_nbrsIn G).mpr ⟨(hss.1 Qcur hQm).2.1 (mem_of_mem_erase hlQ), hzl⟩
                refine ⟨(hz1spec.2.2.2 l hlN).1, ?_⟩
                ext w; simp only [mem_nbrsIn, mem_singleton]
                exact ⟨fun ⟨hwE, hlw⟩ => mem_singleton.mp (hln ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hwE, hlw⟩),
                  fun e => e ▸ ⟨hzEr, hzl.symm⟩⟩
              · have hy1 : y ∈ insert c (D.erase v) := hD'eq ▸ hy
                rcases mem_insert.mp hy1 with hyc | hyDv
                · rw [hyc] at hxy; exact (hNoC x hx hxy.symm).elim
                · exact mem_erase.mpr ⟨(mem_erase.mp hyDv).1, hQcl x (mem_of_mem_erase hx) y (mem_of_mem_erase hyDv) hxy⟩
            · right
              have hpNotP : p ∉ Pcur := fun h => (mem_sdiff.mp (((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).1 h)).2 (mem_union_right _ (hIns hpI))
              have hpNeV : p ≠ v := fun e => hpNotP (e ▸ hvP)
              have hpEr : p ∈ Qcur.erase v := mem_erase.mpr ⟨hpNeV, hQeq ▸ mem_insert_self p Pcur⟩
              have hOtherP : ∃ u ∈ Pcur, u ∈ Qcur.erase v := by
                rw [hpeq] at hvProp
                rcases mem_insert.mp hvProp with h1 | h2
                · exact ⟨e2, he2P, mem_erase.mpr ⟨h1 ▸ he12.symm, hQeq ▸ mem_insert_of_mem he2P⟩⟩
                · exact ⟨e1, he1P, mem_erase.mpr ⟨(mem_singleton.mp h2) ▸ he12, hQeq ▸ mem_insert_of_mem he1P⟩⟩
              have hpd1 : degIn G D' p = 1 := by
                have hEq : nbrsIn G D' p = (nbrsIn G Qcur p).erase v := by
                  ext w; simp only [mem_nbrsIn, mem_erase]
                  constructor
                  · rintro ⟨hwD', hpw⟩
                    have hw1 : w ∈ insert c (D.erase v) := hD'eq ▸ hwD'
                    rcases mem_insert.mp hw1 with hwc | hwDv
                    · rw [hwc] at hpw; exact (hNoC p hpEr hpw.symm).elim
                    · exact ⟨(mem_erase.mp hwDv).1, hQcl p (hQeq ▸ mem_insert_self p Pcur) w (mem_of_mem_erase hwDv) hpw, hpw⟩
                  · rintro ⟨hwv, hwQ, hpw⟩
                    exact ⟨by rw [hD'eq]; exact mem_insert_of_mem (hQerSubDv (mem_erase.mpr ⟨hwv, hwQ⟩)), hpw⟩
                have hvNp : v ∈ nbrsIn G Qcur p := (mem_nbrsIn G).mpr ⟨hvQ, by
                  rw [hpeq] at hvProp
                  rcases mem_insert.mp hvProp with h1 | h2
                  · rw [h1]; exact ((mem_nbrsIn G).mp (hpNbrP ▸ mem_insert_self e1 {e2})).2
                  · rw [mem_singleton.mp h2]; exact ((mem_nbrsIn G).mp (hpNbrP ▸ mem_insert_of_mem (mem_singleton_self e2))).2⟩
                have hp2 := (hQdeg p (hQeq ▸ mem_insert_self p Pcur)).2.1
                unfold degIn at hp2 ⊢; rw [hEq, card_erase_of_mem hvNp]; omega
              exact ⟨fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hQerSubDv hx), ⟨p, hpEr⟩,
                fun x hx => (hQdeg x (mem_of_mem_erase hx)).1,
                fun x hx y hy hxy => by
                  have hy1 : y ∈ insert c (D.erase v) := hD'eq ▸ hy
                  rcases mem_insert.mp hy1 with hyc | hyDv
                  · rw [hyc] at hxy; exact (hNoC x hx hxy.symm).elim
                  · exact mem_erase.mpr ⟨(mem_erase.mp hyDv).1, hQcl x (mem_of_mem_erase hx) y (mem_of_mem_erase hyDv) hxy⟩,
                cycle_erase_connected G hvQ (fun x hx => (hQdeg x hx).2.1) hQconn,
                ⟨p, mem_insert_of_mem hpI, hpEr, hpd1⟩, hOtherP, hPeven⟩
          -- Assemble `BranchInv` for `(X', Q', false, P', P'.erase z', insert P' visited, insert c ins, insert v dep)`!
          have hInv' : BranchInv X' Q' false P' (P'.erase z') (insert P' visited) (insert c ins) (insert v dep) := by
            refine ⟨hSt', mem_insert_self P' visited, fun Po hPo => ?_, insert_subset hcX0 hIns, insert_subset hvD0 hDep,
              fun x hx => by rcases mem_insert.mp hx with rfl | h; exact hcDeg4; exact hIns4 x h,
              fun x hx => by rcases mem_insert.mp hx with rfl | h; exact hvDeg4; exact hDep4 x h,
              hX'eq, fun K hK => ?_, fun Po hPo hPoNe => ?_, fun q hq => ?_, fun d hd z hz hdz => ?_, ?_⟩
            · rcases mem_insert.mp hPo with rfl | h'; exact hP'comp; exact hVisComp Po h'
            · by_cases hcK : c ∈ K
              · left; refine ⟨rfl, ?_⟩
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hK
                obtain ⟨j, hj, hQ'j⟩ := List.getElem_of_mem hQ'm
                by_contra hne
                have hij : i ≠ j := fun e => hne (by subst e; exact hQ'j)
                have hdisj : Disjoint (star3Comps G D')[i] Q' := by
                  rcases lt_or_gt_of_ne hij with hlt | hgt
                  · exact hQ'j ▸ List.pairwise_iff_getElem.mp hss'.2.2.2.1 i j hi hj hlt
                  · exact (hQ'j ▸ List.pairwise_iff_getElem.mp hss'.2.2.2.1 j i hj hi hgt).symm
                exact Finset.disjoint_left.mp hdisj hcK hcQ'
              · right
                have ⟨hKD, hKneQ⟩ := hOldStar K hK hcK
                rcases hScls K hKD with ⟨hF, hEqQ⟩ | ⟨hK0, hKne0, hKnv⟩
                · exact (hKneQ hF hEqQ).elim
                · refine ⟨hK0, hKne0, fun hm => ?_⟩
                  rcases mem_insert.mp hm with hEqP' | hV
                  · have h4 := (hss'.1 K hK).2.2.1.1; rw [hEqP'] at h4; omega
                  · exact hKnv hV
            · have hPoV : Po ∈ visited := (mem_insert.mp hPo).resolve_left hPoNe
              by_cases hEqCur : Po = Pcur
              · exact ⟨Qcur.erase v, hEqCur ▸ hCurRem⟩
              · obtain ⟨R, hOR⟩ := hOldRem Po hPoV hEqCur
                exact ⟨R, hOldLift Po hPoV hEqCur R hOR⟩
            · rcases mem_insert.mp hq with rfl | hqOld
              · exact Or.inl hcQ'
              · rcases hInsCov q hqOld with hqQ | ⟨Po, hPoV, hPoNe, R, hOR, hqR⟩
                · right; refine ⟨Pcur, mem_insert_of_mem hPvis, fun e => hP'notVis (e ▸ hPvis), Qcur.erase v, hCurRem,
                    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hvD0).2 (mem_union_right _ (e ▸ hIns hqOld)), hqQ⟩⟩
                · right; refine ⟨Po, mem_insert_of_mem hPoV, fun e => hP'notVis (e ▸ hPoV), R, hOldLift Po hPoV hPoNe R hOR, hqR⟩
            · have hz1 : z ∈ insert c (D.erase v) := hD'eq ▸ hz
              rcases mem_insert.mp hz1 with hzc | hzDv
              · exact Or.inl (hzc ▸ hcQ')
              · rcases mem_insert.mp hd with hdv | hdOld
                · right
                  have hQcl : ∀ a ∈ Qcur, ∀ b ∈ D, G.Adj a b → b ∈ Qcur := by
                    rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hQc, _⟩
                    · rw [hQ0]; intro a ha b hb hab; exact hQ0cl a ha b (by change b ∈ V \ (S ∪ X) at hb; rw [hX0] at hb; exact hb) hab
                    · exact (hss.1 Qcur hQm).2.2.2
                    · exact hQc
                  exact ⟨Pcur, mem_insert_of_mem hPvis, fun e => hP'notVis (e ▸ hPvis), Qcur.erase v, hCurRem,
                    mem_erase.mpr ⟨(mem_erase.mp hzDv).1, hQcl v hvQ z (mem_of_mem_erase hzDv) (hdv ▸ hdz)⟩⟩
                · rcases hDepNbr d hdOld z (mem_of_mem_erase hzDv) hdz with hzQ | ⟨Po, hPoV, hPoNe, R, hOR, hzR⟩
                  · right; exact ⟨Pcur, mem_insert_of_mem hPvis, fun e => hP'notVis (e ▸ hPvis), Qcur.erase v, hCurRem,
                      mem_erase.mpr ⟨(mem_erase.mp hzDv).1, hzQ⟩⟩
                  · right; exact ⟨Po, mem_insert_of_mem hPoV, fun e => hP'notVis (e ▸ hPoV), R, hOldLift Po hPoV hPoNe R hOR, hzR⟩
            · right; left
              refine ⟨rfl, hP'neQ0, hBip', hQ'm, c, mem_insert_self c ins, z', hz'P',
                (insert_erase hcQ').symm, hP'card3, fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hP'subDv hx),
                Finset.disjoint_right.mpr fun x hx => by
                  rcases mem_insert.mp hx with rfl | hx'; exact hvNotP'; exact Finset.disjoint_right.mp hP'disjDep hx',
                hz'spec.1, hz'X02, hz'Filt, rfl, by rw [card_erase_of_mem hz'P', hP'card3],
                hP'leaves, ((mem_nbrsIn G).mp hcInN).2.symm⟩
          have hReqEq : canonReq P' = {z'} := by
            unfold canonReq; rw [ite_eq_right hP'neQ0, ite_eq_left ⟨z', hz'Filt.symm ▸ mem_singleton_self z'⟩, hz'Filt]
          refine ⟨Q', (hss'.1 Q' hQ'm).1, hcQ', hcX0, P', hP'comp,
            Or.inr ⟨rfl, false, P'.erase z', hP'notVis, hInv'⟩, ?_, ?_,
            hReqEq ▸ ⟨z', mem_singleton_self z'⟩, fun h => (hP'neQ0 h).elim,
            fun _ u hu => by rw [hReqEq, mem_singleton] at hu; exact hu ▸ hz'X02⟩
          · rw [hcNbrD0, hReqEq]
          · rw [hReqEq, mem_singleton]; exact hvNeZ'
    · -- ==================== SUBCASE 2: `D'` HAS ODD CYCLE `Q' = insert c K`! ====================
      set Q' := insert c K
      have hKconn : ∀ x ∈ K, ∀ y ∈ K, ReachIn G K x y := by
        have hEq : Q'.erase c = K := erase_insert (fun h => hcNotDv (hKsubDv h))
        rw [← hEq]
        exact cycle_erase_connected G (mem_insert_self c K) (fun x hx => (hQ'deg x hx).2.1) hQ'conn
      -- Prove `K` is disjoint from `Qcur.erase v` AND from ALL old remnants `R`!
      have hKdisjCur : Disjoint K (Qcur.erase v) := Finset.disjoint_left.mpr fun x hxK hxQ => by
        have hQerSubDv : Qcur.erase v ⊆ D.erase v := fun u hu => mem_erase.mpr ⟨(mem_erase.mp hu).1, by
          rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, p, hpI, hQe, hPs, _⟩
          · change u ∈ V \ (S ∪ X); rw [hX0]; exact hQ0D (hQ0 ▸ mem_of_mem_erase hu)
          · exact (hss.1 Qcur hQm).2.1 (mem_of_mem_erase hu)
          · rcases mem_insert.mp (hQe ▸ mem_of_mem_erase hu) with hup | huP
            · rw [hup]; have hpX0 := hIns hpI
              exact mem_sdiff.mpr ⟨hSt0.2.1 hpX0, fun hpSX => by
                rcases mem_union.mp hpSX with hpS | hpX
                · exact Finset.disjoint_right.mp hSt0.2.2.1 hpX0 hpS
                · rw [hXeq] at hpX; rcases mem_union.mp hpX with h1 | h2
                  · exact (mem_sdiff.mp h1).2 hpI
                  · exact (mem_sdiff.mp (hDep h2)).2 (mem_union_right _ hpX0)⟩
            · exact hPs huP⟩
        have hstay : ∀ {a b}, ReachIn G (Qcur.erase v) a b → a ∈ K → b ∈ K := by
          intro a b hr; induction hr with | refl => exact id | step _ hb hab ih => intro ha; exact hKclDv _ (ih ha) _ (hQerSubDv hb) hab
        rcases hCur with ⟨_, _, hX0, hQ0, hPr0, _, _, _⟩ |
          ⟨_, _, _, hQm, p, hpI, z, hzP, hQeq, _, _, _, hz5, _, _, hpeq, _, hlSpec, _⟩ |
          ⟨_, _, p, hpI, hQeq, _, _, _, _, _, _, _, _, hQdeg, hQcl, hQconn, _, e1', e2', he1'P, he2'P, _, hpeq, hpNbrP, _⟩
        · have hvPr0 : v ∈ Q0.erase z0 := hPr0 ▸ hvProp
          have hvNe0 : v ≠ z0 := (mem_erase.mp hvPr0).1
          have hz0Er : z0 ∈ Qcur.erase v := mem_erase.mpr ⟨hvNe0.symm, hQ0.symm ▸ hz0Q0⟩
          have hReach : ReachIn G (Qcur.erase v) x z0 := by
            by_cases hx0 : x = z0
            · exact hx0.symm ▸ ReachIn.refl hz0Er
            · have hln := hQ0lnbr x (mem_erase.mpr ⟨hx0, hQ0 ▸ mem_of_mem_erase hxQ⟩)
              exact ReachIn.step (ReachIn.refl hxQ) hz0Er ((mem_nbrsIn G).mp (hln.symm ▸ mem_singleton_self z0)).2
          have := (hQ'deg z0 (mem_insert_of_mem (hstay hReach hxK))).1; omega
        · have hvNeZ : v ≠ z := (mem_erase.mp (hpeq ▸ hvProp)).1
          have hzEr : z ∈ Qcur.erase v := mem_erase.mpr ⟨hvNeZ.symm, hQeq ▸ mem_insert_of_mem hzP⟩
          obtain ⟨_, _, ⟨_, z1, hz1Q, hz1d3, _, hQlnbr⟩, _⟩ := hss.1 Qcur hQm
          have hz1spec := (twoAcc_degD_le3 G hOre hDeg5 hSt).2 z1 ((hss.1 Qcur hQm).2.1 hz1Q) (by
            have h1 := degIn_mono G (hss.1 Qcur hQm).2.1 z1
            have h2 := (twoAcc_degD_le3 G hOre hDeg5 hSt).1 z1 ((hss.1 Qcur hQm).2.1 hz1Q)
            omega)
          have hReach : ReachIn G (Qcur.erase v) x z := by
            have hz1eq : z1 = z := by
              by_contra hne
              rcases mem_insert.mp (hQeq ▸ hz1Q) with hz1p | hz1P
              · have := hIns4 z1 (hz1p ▸ hpI); omega
              · have := (hlSpec z1 (hpeq.symm ▸ mem_erase.mpr ⟨hne, hz1P⟩)).1; omega
            by_cases hxz : x = z
            · exact hxz.symm ▸ ReachIn.refl hzEr
            · have hln := hQlnbr x (mem_erase.mpr ⟨hz1eq.symm ▸ hxz, mem_of_mem_erase hxQ⟩)
              exact ReachIn.step (ReachIn.refl hxQ) hzEr (hz1eq ▸ ((mem_nbrsIn G).mp (hln.symm ▸ mem_singleton_self z1)).2)
          have := (hQ'deg z (mem_insert_of_mem (hstay hReach hxK))).1; omega
        · have hpNotP : p ∉ Pcur := fun h => (mem_sdiff.mp (((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).1 h)).2 (mem_union_right _ (hIns hpI))
          have hpEr : p ∈ Qcur.erase v := mem_erase.mpr ⟨fun e => hpNotP (e ▸ hvP), hQeq ▸ mem_insert_self p Pcur⟩
          have hpK : p ∈ K := hstay (cycle_erase_connected G hvQ (fun u hu => (hQdeg u hu).2.1) hQconn x hxQ p hpEr) hxK
          have hpDv1 : degIn G (D.erase v) p = 1 := by
            have hEq : nbrsIn G (D.erase v) p = (nbrsIn G Qcur p).erase v := by
              ext w; simp only [mem_nbrsIn, mem_erase]
              constructor
              · rintro ⟨⟨hwv, hwD⟩, hpw⟩; exact ⟨hwv, hQcl p (hQeq ▸ mem_insert_self p Pcur) w hwD hpw, hpw⟩
              · rintro ⟨hwv, hwQ, hpw⟩; exact ⟨mem_erase.mp (hQerSubDv (mem_erase.mpr ⟨hwv, hwQ⟩)), hpw⟩
            have hvNp : v ∈ nbrsIn G Qcur p := (mem_nbrsIn G).mpr ⟨hvQ, by
              rw [hpeq] at hvProp
              rcases mem_insert.mp hvProp with h1 | h2
              · rw [h1]; exact ((mem_nbrsIn G).mp (hpNbrP ▸ mem_insert_self e1' {e2'})).2
              · rw [mem_singleton.mp h2]; exact ((mem_nbrsIn G).mp (hpNbrP ▸ mem_insert_of_mem (mem_singleton_self e2'))).2⟩
            have hp2 := (hQdeg p (hQeq ▸ mem_insert_self p Pcur)).2.1
            unfold degIn at hp2 ⊢; rw [hEq, card_erase_of_mem hvNp]; omega
          have hcp : G.Adj c p := by
            by_contra hnc
            have hsub : nbrsIn G Q' p ⊆ nbrsIn G (D.erase v) p := fun w hw => by
              obtain ⟨hwQ', hpw⟩ := (mem_nbrsIn G).mp hw
              rcases mem_insert.mp hwQ' with rfl | hwK
              · exact (hnc hpw.symm).elim
              · exact (mem_nbrsIn G).mpr ⟨hKsubDv hwK, hpw⟩
            have := card_le_card hsub; have hp2' := (hQ'deg p (mem_insert_of_mem hpK)).2.1; unfold degIn at hpDv1 hp2'; omega
          exact hSt0.2.2.2.2.2.2.1 c hcX0 p (hIns hpI) hcp
      have hKdisjOld : ∀ Po ∈ visited, Po ≠ Pcur → ∀ R, (OldRemStar X Po R ∨ OldRemOdd X ins Po R) → Disjoint K R := by
        intro Po hPoV hPoNe R hOR
        refine Finset.disjoint_left.mpr fun x hxK hxR => ?_
        have hvNotR : v ∉ R := fun hvR => by
          have hRcl : ∀ a ∈ R, ∀ b ∈ D, G.Adj a b → b ∈ R := by
            rcases hOR with hS | hO; exact hS.choose_spec.2.2.2.2.2.2.2.1; exact hO.2.2.2.1
          have hQconn : ∀ a ∈ Qcur, ∀ b ∈ Qcur, ReachIn G Qcur a b := by
            rcases hCur with ⟨_, _, _, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hQc, _⟩
            · rw [hQ0]; exact ((componentsOf_spec G D0).1 Q0 hQ0comp).2.2.2
            · exact ((componentsOf_spec G D).1 Qcur (hss.1 Qcur hQm).1).2.2.2
            · exact hQc
          have hQD : Qcur ⊆ D := by
            rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, p, hpI, hQe, hPs, _⟩
            · change Qcur ⊆ V \ (S ∪ X); rw [hX0, hQ0]; exact hQ0D
            · exact (hss.1 Qcur hQm).2.1
            · exact hQe ▸ insert_subset (by
                have hpX0 := hIns hpI
                exact mem_sdiff.mpr ⟨hSt0.2.1 hpX0, fun hpSX => by
                  rcases mem_union.mp hpSX with hpS | hpX
                  · exact Finset.disjoint_right.mp hSt0.2.2.1 hpX0 hpS
                  · rw [hXeq] at hpX; rcases mem_union.mp hpX with h1 | h2
                    · exact (mem_sdiff.mp h1).2 hpI
                    · exact (mem_sdiff.mp (hDep h2)).2 (mem_union_right _ hpX0)⟩) hPs
          have hQsubR : Qcur ⊆ R := fun y hy => by
            have hstay : ∀ {a b}, ReachIn G Qcur a b → a ∈ R → b ∈ R := by
              intro a b hr; induction hr with | refl => exact id | step _ hb hab ih => intro ha; exact hRcl _ (ih ha) _ (hQD hb) hab
            exact hstay (hQconn v hvQ y hy) hvR
          rcases hOR with ⟨zo, _, hzoR, hRc3, _, hzo5, _, _, _, _, _⟩ | ⟨hRsubD, _, hR4, _, hRconn, ⟨q, _, hqR, hqd1⟩, _, _⟩
          · rcases hCur with ⟨_, _, _, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hQdeg, _⟩
            · have := card_le_card hQsubR; rw [hQ0] at this; omega
            · have := card_le_card hQsubR; have := (hss.1 Qcur hQm).2.2.1.1; omega
            · have hv2 := (hQdeg v hvQ).2.1
              have : 3 ≤ Qcur.card := by
                have hsub : insert v (nbrsIn G Qcur v) ⊆ Qcur := insert_subset hvQ fun w hw => ((mem_nbrsIn G).mp hw).1
                have hvN : v ∉ nbrsIn G Qcur v := fun h => G.loopless.irrefl v ((mem_nbrsIn G).mp h).2
                have := card_le_card hsub; rw [card_insert_of_notMem hvN] at this; unfold degIn at hv2; omega
              have hEqQR : Qcur = R := eq_of_subset_of_card_le hQsubR (by omega)
              have := (hQdeg zo (hEqQR.symm ▸ hzoR)).1; omega
          · rcases hCur with ⟨_, _, _, hQ0, _⟩ | ⟨_, _, _, _, _, _, z, hzP, hQe, _, _, _, hz5, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hQdeg, hQcl, _, _⟩
            · have := hR4 z0 (hQsubR (hQ0.symm ▸ hz0Q0)); omega
            · have := hR4 z (hQsubR (hQe ▸ mem_insert_of_mem hzP)); omega
            · have hqQ : q ∈ Qcur := by
                have hstay : ∀ {a b}, ReachIn G R a b → a ∈ Qcur → b ∈ Qcur := by
                  intro a b hr; induction hr with | refl => exact id | step _ hb hab ih => intro ha; exact hQcl _ (ih ha) _ (hRsubD hb) hab
                exact hstay (hRconn v hvR q hqR) hvQ
              have hq2 : degIn G (V \ (S ∪ X)) q = 2 := (hQdeg q hqQ).2.2.1
              have hq1 : degIn G (V \ (S ∪ X)) q = 1 := hqd1
              exact absurd (hq2.symm.trans hq1) (by decide)
        rcases hOR with ⟨zo, _, hzoR, _, hRsubD, hzo5, _, hRlv, _, _, _⟩ | ⟨hRsubD, _, _, _, hRconn, ⟨q, hqI, hqR, hqd1⟩, _, _⟩
        · have hRsubDv : R ⊆ D.erase v := fun u hu => mem_erase.mpr ⟨fun e => hvNotR (e ▸ hu), hRsubD hu⟩
          have hzoK : zo ∈ K := by
            by_cases hxz : x = zo
            · exact hxz ▸ hxK
            · have hln := (hRlv x (mem_erase.mpr ⟨hxz, hxR⟩)).2
              exact hKclDv x hxK zo (hRsubDv hzoR) ((mem_nbrsIn G).mp (hln.symm ▸ mem_singleton_self zo)).2
          have := (hQ'deg zo (mem_insert_of_mem hzoK)).1; omega
        · have hRsubDv : R ⊆ D.erase v := fun u hu => mem_erase.mpr ⟨fun e => hvNotR (e ▸ hu), hRsubD hu⟩
          have hqK : q ∈ K := by
            have hstay : ∀ {a b}, ReachIn G R a b → a ∈ K → b ∈ K := by
              intro a b hr; induction hr with | refl => exact id | step _ hb hab ih => intro ha; exact hKclDv _ (ih ha) _ (hRsubDv hb) hab
            exact hstay (hRconn x hxR q hqR) hxK
          have hcq : G.Adj c q := by
            by_contra hnc
            have hsub : nbrsIn G Q' q ⊆ nbrsIn G D q := fun w hw => by
              obtain ⟨hwQ', hqw⟩ := (mem_nbrsIn G).mp hw
              rcases mem_insert.mp hwQ' with rfl | hwK
              · exact (hnc hqw.symm).elim
              · exact (mem_nbrsIn G).mpr ⟨mem_of_mem_erase (hKsubDv hwK), hqw⟩
            have hle := card_le_card hsub; have hq2 := (hQ'deg q (mem_insert_of_mem hqK)).2.1
            have hqd1' : (nbrsIn G D q).card = 1 := hqd1
            unfold degIn at hq2; omega
          exact hSt0.2.2.2.2.2.2.1 c hcX0 q (hIns hqI) hcq
      have hKsubD0 : K ⊆ D0 := fun x hx => by
        have hxD := mem_of_mem_erase (hKsubDv hx)
        by_cases hxX0 : x ∈ X0
        · exfalso
          have hxIns : x ∈ ins := by
            by_contra hni; exact (mem_sdiff.mp hxD).2 (mem_union_right _ (hXeq ▸ mem_union_left _ (mem_sdiff.mpr ⟨hxX0, hni⟩)))
          rcases hInsCov x hxIns with hxQ | ⟨Po, hPoV, hPoNe, R, hOR, hxR⟩
          · exact Finset.disjoint_left.mp hKdisjCur hx (mem_erase.mpr ⟨(mem_erase.mp (hKsubDv hx)).1, hxQ⟩)
          · exact Finset.disjoint_left.mp (hKdisjOld Po hPoV hPoNe R hOR) hx hxR
        · exact mem_sdiff.mpr ⟨(mem_sdiff.mp hxD).1, fun h => by
            rcases mem_union.mp h with hS | hX0'
            · exact (mem_sdiff.mp hxD).2 (mem_union_left _ hS)
            · exact hxX0 hX0'⟩
      have hKdisjDep : Disjoint K dep := Finset.disjoint_left.mpr fun x hxK hxDep =>
        (mem_sdiff.mp (mem_of_mem_erase (hKsubDv hxK))).2 (mem_union_right _ (hXeq ▸ mem_union_right _ hxDep))
      have hKclD0 : ∀ x ∈ K, ∀ y ∈ D0, G.Adj x y → y ∈ K := fun x hx y hy hxy => by
        by_cases hyDep : y ∈ dep
        · exfalso
          rcases hDepNbr y hyDep x (mem_of_mem_erase (hKsubDv hx)) hxy.symm with hxQ | ⟨Po, hPoV, hPoNe, R, hOR, hxR⟩
          · exact Finset.disjoint_left.mp hKdisjCur hx (mem_erase.mpr ⟨(mem_erase.mp (hKsubDv hx)).1, hxQ⟩)
          · exact Finset.disjoint_left.mp (hKdisjOld Po hPoV hPoNe R hOR) hx hxR
        · by_cases hyv : y = v
          · exfalso; subst y
            have hQcl : ∀ a ∈ Qcur, ∀ b ∈ D, G.Adj a b → b ∈ Qcur := by
              rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hQc, _⟩
              · rw [hQ0]; intro a ha b hb hab; exact hQ0cl a ha b (by change b ∈ V \ (S ∪ X) at hb; rw [hX0] at hb; exact hb) hab
              · exact (hss.1 Qcur hQm).2.2.2
              · exact hQc
            exact Finset.disjoint_left.mp hKdisjCur hx (mem_erase.mpr ⟨(mem_erase.mp (hKsubDv hx)).1, hQcl v hvQ x (mem_of_mem_erase (hKsubDv hx)) hxy.symm⟩)
          · have hyDv : y ∈ D.erase v := mem_erase.mpr ⟨hyv, mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun hySX => by
              rcases mem_union.mp hySX with hyS | hyX
              · exact (mem_sdiff.mp hy).2 (mem_union_left _ hyS)
              · rw [hXeq] at hyX; rcases mem_union.mp hyX with h1 | h2
                · exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp h1).1)
                · exact hyDep h2⟩⟩
            exact hKclDv x hx y hyDv hxy
      have hKcomp : K ∈ componentsOf G D0 := mem_componentsOf_of_closed_conn' G hKsubD0 hKne hKclD0 hKconn
      have hKneQ0 : K ≠ Q0 := fun e => by have := (hQ'deg z0 (mem_insert_of_mem (e.symm ▸ hz0Q0))).1; omega
      have hKnotVis : K ∉ visited := fun hKvis => by
        by_cases hEqCur : K = Pcur
        · rcases hCur with ⟨_, h0, _⟩ | ⟨_, _, _, _, _, _, z, hzP, hQe, _, _, _, hz5, _⟩ | ⟨_, _, _, _, hQe, _, _, _, _, _, _, _, _, _, _, _, _, e1', e2', he1'P, he2'P, he12', hpeq, _⟩
          · exact hKneQ0 (hEqCur.trans h0)
          · have := (hQ'deg z (mem_insert_of_mem (hEqCur ▸ hzP))).1; omega
          · rw [hpeq] at hvProp
            rcases mem_insert.mp hvProp with h1 | h2
            · exact Finset.disjoint_left.mp hKdisjCur (hEqCur ▸ he2'P) (mem_erase.mpr ⟨h1 ▸ he12'.symm, hQe ▸ mem_insert_of_mem he2'P⟩)
            · exact Finset.disjoint_left.mp hKdisjCur (hEqCur ▸ he1'P) (mem_erase.mpr ⟨(mem_singleton.mp h2) ▸ he12', hQe ▸ mem_insert_of_mem he1'P⟩)
        · obtain ⟨R, hOR⟩ := hOldRem K hKvis hEqCur
          have hOR' := hOR
          rcases hOR' with ⟨zo, hzoK, hzoR, _⟩ | ⟨_, _, _, _, _, _, ⟨u, huK, huR⟩, _⟩
          · exact Finset.disjoint_left.mp (hKdisjOld K hKvis hEqCur R hOR) hzoK hzoR
          · exact Finset.disjoint_left.mp (hKdisjOld K hKvis hEqCur R hOR) huK huR
      have hvNotK : v ∉ K := fun h => (mem_erase.mp (hKsubDv h)).1 rfl
      have hve1 : v ≠ e1 := fun e => hvNotK (e ▸ he1K)
      have hve2 : v ≠ e2 := fun e => hvNotK (e ▸ he2K)
      have hcNbrD0 : nbrsIn G D0 c = insert v {e1, e2} := by
        have hce1 : G.Adj c e1 := ((mem_nbrsIn G).mp (hcNbrK ▸ mem_insert_self e1 {e2})).2
        have hce2 : G.Adj c e2 := ((mem_nbrsIn G).mp (hcNbrK ▸ mem_insert_of_mem (mem_singleton_self e2))).2
        have hsub : insert v ({e1, e2} : Finset (Fin N)) ⊆ nbrsIn G D0 c :=
          insert_subset ((mem_nbrsIn G).mpr ⟨hvD0, hvc.symm⟩)
            (insert_subset ((mem_nbrsIn G).mpr ⟨hKsubD0 he1K, hce1⟩)
              (singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hKsubD0 he2K, hce2⟩)))
        have h3 : (insert v ({e1, e2} : Finset (Fin N))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hve1, hve2]), card_pair he12]
        have hcD0le3 : degIn G D0 c ≤ 3 := by
          have hsp := degIn_split_two G hSt0.1 hSt0.2.1 hSt0.2.2.1 c
          have hS1 := (hQ'deg c (mem_insert_self c K)).2.2.2.1
          unfold D0; omega
        exact (eq_of_subset_of_card_le hsub (by rw [h3]; unfold degIn at hcD0le3; omega)).symm
      have hKD0deg : ∀ x ∈ K, degIn G D0 x = degIn G K x := fun x hx => by
        have hEq : nbrsIn G D0 x = nbrsIn G K x := by
          ext w; simp only [mem_nbrsIn]
          exact ⟨fun ⟨hw, h⟩ => ⟨hKclD0 x hx w hw h, h⟩, fun ⟨hw, h⟩ => ⟨hKsubD0 hw, h⟩⟩
        unfold degIn; rw [hEq]
      have hKfilt1 : K.filter (fun x => degIn G D0 x = 1) = {e1, e2} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxK, hx1⟩
          rw [hKD0deg x hxK] at hx1
          by_contra hne; push Not at hne
          have := hKint x hxK hne.1 hne.2; omega
        · rintro (hx1 | hx2)
          · rw [hx1]; exact ⟨he1K, (hKD0deg e1 he1K).trans he1d1⟩
          · rw [hx2]; exact ⟨he2K, (hKD0deg e2 he2K).trans he2d1⟩
      have hKfilt5 : K.filter (fun x => degIn G V x = 5) = ∅ := by
        ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hxK; have := (hQ'deg x (mem_insert_of_mem hxK)).1; omega
      have hReqEq : canonReq K = {e1, e2} := by
        unfold canonReq; rw [ite_eq_right hKneQ0, ite_eq_right (by rw [hKfilt5]; exact not_nonempty_empty), hKfilt1]
      have he1X02 : degIn G X0 e1 = 2 := by
        have hsp := degIn_split_two G hSt0.1 hSt0.2.1 hSt0.2.2.1 e1
        have h4 := (hQ'deg e1 (mem_insert_of_mem he1K)).1
        have hS1 := (hQ'deg e1 (mem_insert_of_mem he1K)).2.2.2.1
        have hD1 := (hKD0deg e1 he1K).trans he1d1; unfold D0 at hD1; omega
      have he2X02 : degIn G X0 e2 = 2 := by
        have hsp := degIn_split_two G hSt0.1 hSt0.2.1 hSt0.2.2.1 e2
        have h4 := (hQ'deg e2 (mem_insert_of_mem he2K)).1
        have hS1 := (hQ'deg e2 (mem_insert_of_mem he2K)).2.2.2.1
        have hD1 := (hKD0deg e2 he2K).trans he2d1; unfold D0 at hD1; omega
      have hNoAdjCR : ∀ R, R ⊆ D.erase v → Disjoint K R → ∀ x ∈ R, ¬ G.Adj c x := fun R hRsub hRdisj x hx hcx => by
        have hxQ' := hQ'cl c (mem_insert_self c K) x (by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hRsub hx)) hcx
        have hxc : x ≠ c := fun e => G.loopless.irrefl c (e ▸ hcx)
        exact Finset.disjoint_left.mp hRdisj ((mem_insert.mp hxQ').resolve_left hxc) hx
      have hOldLift : ∀ Po ∈ visited, Po ≠ Pcur → ∀ R,
          (OldRemStar X Po R ∨ OldRemOdd X ins Po R) →
          (OldRemStar X' Po R ∨ OldRemOdd X' (insert c ins) Po R) := by
        intro Po hPoV hPoNe R hOR
        have hDisjKR := hKdisjOld Po hPoV hPoNe R hOR
        have hvNotR : v ∉ R := fun hvR => by
          have hRcl : ∀ a ∈ R, ∀ b ∈ D, G.Adj a b → b ∈ R := by
            rcases hOR with hS | hO; exact hS.choose_spec.2.2.2.2.2.2.2.1; exact hO.2.2.2.1
          have hQconn : ∀ a ∈ Qcur, ∀ b ∈ Qcur, ReachIn G Qcur a b := by
            rcases hCur with ⟨_, _, _, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hQc, _⟩
            · rw [hQ0]; exact ((componentsOf_spec G D0).1 Q0 hQ0comp).2.2.2
            · exact ((componentsOf_spec G D).1 Qcur (hss.1 Qcur hQm).1).2.2.2
            · exact hQc
          have hQD : Qcur ⊆ D := by
            rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, p, hpI, hQe, hPs, _⟩
            · change Qcur ⊆ V \ (S ∪ X); rw [hX0, hQ0]; exact hQ0D
            · exact (hss.1 Qcur hQm).2.1
            · exact hQe ▸ insert_subset (by
                have hpX0 := hIns hpI
                exact mem_sdiff.mpr ⟨hSt0.2.1 hpX0, fun hpSX => by
                  rcases mem_union.mp hpSX with hpS | hpX
                  · exact Finset.disjoint_right.mp hSt0.2.2.1 hpX0 hpS
                  · rw [hXeq] at hpX; rcases mem_union.mp hpX with h1 | h2
                    · exact (mem_sdiff.mp h1).2 hpI
                    · exact (mem_sdiff.mp (hDep h2)).2 (mem_union_right _ hpX0)⟩) hPs
          have hQsubR : Qcur ⊆ R := fun y hy => by
            have hstay : ∀ {a b}, ReachIn G Qcur a b → a ∈ R → b ∈ R := by
              intro a b hr; induction hr with | refl => exact id | step _ hb hab ih => intro ha; exact hRcl _ (ih ha) _ (hQD hb) hab
            exact hstay (hQconn v hvQ y hy) hvR
          rcases hOR with ⟨zo, _, hzoR, hRc3, _, hzo5, _, _, _, _, _⟩ | ⟨hRsubD, _, hR4, _, hRconn, ⟨q, _, hqR, hqd1⟩, _, _⟩
          · rcases hCur with ⟨_, _, _, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hQdeg, _⟩
            · have := card_le_card hQsubR; rw [hQ0] at this; omega
            · have := card_le_card hQsubR; have := (hss.1 Qcur hQm).2.2.1.1; omega
            · have hv2 := (hQdeg v hvQ).2.1
              have : 3 ≤ Qcur.card := by
                have hsub : insert v (nbrsIn G Qcur v) ⊆ Qcur := insert_subset hvQ fun w hw => ((mem_nbrsIn G).mp hw).1
                have hvN : v ∉ nbrsIn G Qcur v := fun h => G.loopless.irrefl v ((mem_nbrsIn G).mp h).2
                have := card_le_card hsub; rw [card_insert_of_notMem hvN] at this; unfold degIn at hv2; omega
              have hEqQR : Qcur = R := eq_of_subset_of_card_le hQsubR (by omega)
              have := (hQdeg zo (hEqQR.symm ▸ hzoR)).1; omega
          · rcases hCur with ⟨_, _, _, hQ0, _⟩ | ⟨_, _, _, _, _, _, z, hzP, hQe, _, _, _, hz5, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hQdeg, hQcl, _, _⟩
            · have := hR4 z0 (hQsubR (hQ0.symm ▸ hz0Q0)); omega
            · have := hR4 z (hQsubR (hQe ▸ mem_insert_of_mem hzP)); omega
            · have hqQ : q ∈ Qcur := by
                have hstay : ∀ {a b}, ReachIn G R a b → a ∈ Qcur → b ∈ Qcur := by
                  intro a b hr; induction hr with | refl => exact id | step _ hb hab ih => intro ha; exact hQcl _ (ih ha) _ (hRsubD hb) hab
                exact hstay (hRconn v hvR q hqR) hvQ
              have hq2 : degIn G (V \ (S ∪ X)) q = 2 := (hQdeg q hqQ).2.2.1
              have hq1 : degIn G (V \ (S ∪ X)) q = 1 := hqd1
              exact absurd (hq2.symm.trans hq1) (by decide)
        rcases hOR with ⟨zo, hzoP, hzoR, hRc3, hRsubD, hzo5, hzo2, hRlv, hRcl, hO0, hOne⟩ |
            ⟨hRsubD, hRne, hR4, hRcl, hRconn, ⟨q, hqIns, hqR, hqd1⟩, huPR, hEvenPo⟩
        · have hRsubDv : R ⊆ D.erase v := fun x hx => mem_erase.mpr ⟨fun e => hvNotR (e ▸ hx), hRsubD hx⟩
          left
          exact ⟨zo, hzoP, hzoR, hRc3, fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hRsubDv hx), hzo5, hzo2, hRlv,
            fun x hx y hy hxy => by
              have hy1 : y ∈ insert c (D.erase v) := hD'eq ▸ hy
              rcases mem_insert.mp hy1 with hyc | hyDv
              · rw [hyc] at hxy; exact (hNoAdjCR R hRsubDv hDisjKR x hx hxy.symm).elim
              · exact hRcl x hx y (mem_of_mem_erase hyDv) hxy, hO0, hOne⟩
        · have hRsubDv : R ⊆ D.erase v := fun x hx => mem_erase.mpr ⟨fun e => hvNotR (e ▸ hx), hRsubD hx⟩
          right
          have hqd1' : degIn G D' q = 1 := by
            have hEq : nbrsIn G D' q = nbrsIn G D q := by
              ext w; simp only [mem_nbrsIn]
              constructor
              · rintro ⟨hwD', hqw⟩
                have hw1 : w ∈ insert c (D.erase v) := hD'eq ▸ hwD'
                rcases mem_insert.mp hw1 with hwc | hwDv
                · rw [hwc] at hqw; exact (hNoAdjCR R hRsubDv hDisjKR q hqR hqw.symm).elim
                · exact ⟨mem_of_mem_erase hwDv, hqw⟩
              · rintro ⟨hwD, hqw⟩
                exact ⟨by rw [hD'eq]; exact mem_insert_of_mem (hRsubDv (hRcl q hqR w hwD hqw)), hqw⟩
            unfold degIn at hqd1 ⊢; rw [hEq]; exact hqd1
          exact ⟨fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hRsubDv hx), hRne, hR4,
            fun x hx y hy hxy => by
              have hy1 : y ∈ insert c (D.erase v) := hD'eq ▸ hy
              rcases mem_insert.mp hy1 with hyc | hyDv
              · rw [hyc] at hxy; exact (hNoAdjCR R hRsubDv hDisjKR x hx hxy.symm).elim
              · exact hRcl x hx y (mem_of_mem_erase hyDv) hxy,
            hRconn, ⟨q, mem_insert_of_mem hqIns, hqR, hqd1'⟩, huPR, hEvenPo⟩
      have hCurRem : OldRemStar X' Pcur (Qcur.erase v) ∨ OldRemOdd X' (insert c ins) Pcur (Qcur.erase v) := by
        have hQerSubDv : Qcur.erase v ⊆ D.erase v := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, by
          rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, p, hpI, hQe, hPs, _⟩
          · change x ∈ V \ (S ∪ X); rw [hX0]; exact hQ0D (hQ0 ▸ mem_of_mem_erase hx)
          · exact (hss.1 Qcur hQm).2.1 (mem_of_mem_erase hx)
          · rcases mem_insert.mp (hQe ▸ mem_of_mem_erase hx) with hxp | hxP
            · rw [hxp]; have hpX0 := hIns hpI
              exact mem_sdiff.mpr ⟨hSt0.2.1 hpX0, fun hpSX => by
                rcases mem_union.mp hpSX with hpS | hpX
                · exact Finset.disjoint_right.mp hSt0.2.2.1 hpX0 hpS
                · rw [hXeq] at hpX; rcases mem_union.mp hpX with h1 | h2
                  · exact (mem_sdiff.mp h1).2 hpI
                  · exact (mem_sdiff.mp (hDep h2)).2 (mem_union_right _ hpX0)⟩
            · exact hPs hxP⟩
        have hNoC := hNoAdjCR (Qcur.erase v) hQerSubDv hKdisjCur
        rcases hCur with ⟨_, hP0, hX0, hQ0, hPr0, _, _, _⟩ |
          ⟨_, hPne, _, hQm, p, hpI, z, hzP, hQeq, hPc3, hPsubD, _, hz5, hzX2, hzFilt, hpeq, _, hlSpec, hpz⟩ |
          ⟨_, hPne, p, hpI, hQeq, hPsubD, _, _, _, _, _, hPeven, _, hQdeg, hQcl, hQconn, _, e1', e2', he1'P, he2'P, he12', hpeq, hpNbrP, _⟩
        · left
          rw [hP0, hQ0]
          have hvPr0 : v ∈ Q0.erase z0 := hPr0 ▸ hvProp
          have hvNe0 : v ≠ z0 := (mem_erase.mp hvPr0).1
          have hz0Er : z0 ∈ Q0.erase v := mem_erase.mpr ⟨hvNe0.symm, hz0Q0⟩
          have hz0d2 : degIn G (Q0.erase v) z0 = 2 := by
            have hEq : nbrsIn G (Q0.erase v) z0 = (nbrsIn G Q0 z0).erase v := by
              ext w; simp only [mem_nbrsIn, mem_erase]; tauto
            have hvNz0 : v ∈ nbrsIn G Q0 z0 := (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hvPr0,
              ((mem_nbrsIn G).mp ((hQ0lnbr v hvPr0).symm ▸ mem_singleton_self z0)).2.symm⟩
            unfold degIn at hz0d3 ⊢; rw [hEq, card_erase_of_mem hvNz0]; omega
          refine ⟨z0, hz0Q0, hz0Er, by rw [card_erase_of_mem (mem_of_mem_erase hvPr0), hQ0c4],
            fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hQerSubDv (hQ0.symm ▸ hx)), hz0spec.1, hz0d2, fun l hl => ?_,
            fun x hx y hy hxy => ?_, fun _ => rfl, fun h => (h rfl).elim⟩
          · have hlQ0 : l ∈ Q0.erase z0 := mem_erase.mpr ⟨(mem_erase.mp hl).1, mem_of_mem_erase (mem_of_mem_erase hl)⟩
            have hln := hQ0lnbr l hlQ0
            have hzl : G.Adj z0 l := ((mem_nbrsIn G).mp (hln.symm ▸ mem_singleton_self z0)).2.symm
            have hlN : l ∈ nbrsIn G D0 z0 := (mem_nbrsIn G).mpr ⟨hQ0D (mem_of_mem_erase hlQ0), hzl⟩
            refine ⟨(hz0spec.2.2.2 l hlN).1, ?_⟩
            ext w; simp only [mem_nbrsIn, mem_singleton]
            exact ⟨fun ⟨hwE, hlw⟩ => mem_singleton.mp (hln ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hwE, hlw⟩),
              fun e => e ▸ ⟨hz0Er, hzl.symm⟩⟩
          · have hy1 : y ∈ insert c (D.erase v) := hD'eq ▸ hy
            rcases mem_insert.mp hy1 with hyc | hyDv
            · rw [hyc] at hxy; exact (hNoC x (hQ0.symm ▸ hx) hxy.symm).elim
            · have hyD : y ∈ V \ (S ∪ X) := mem_of_mem_erase hyDv
              rw [hX0] at hyD
              exact mem_erase.mpr ⟨(mem_erase.mp hyDv).1, hQ0cl x (mem_of_mem_erase hx) y hyD hxy⟩
        · left
          have hvNeZ : v ≠ z := (mem_erase.mp (hpeq ▸ hvProp)).1
          have hzEr : z ∈ Qcur.erase v := mem_erase.mpr ⟨hvNeZ.symm, hQeq ▸ mem_insert_of_mem hzP⟩
          obtain ⟨_, _, ⟨hQc4, z1, hz1Q, hz1d3, _, hQlnbr⟩, hQcl⟩ := hss.1 Qcur hQm
          have hz1spec := (twoAcc_degD_le3 G hOre hDeg5 hSt).2 z1 ((hss.1 Qcur hQm).2.1 hz1Q) (by
            have h1 := degIn_mono G (hss.1 Qcur hQm).2.1 z1; have h2 := (twoAcc_degD_le3 G hOre hDeg5 hSt).1 z1 ((hss.1 Qcur hQm).2.1 hz1Q); omega)
          have hz1eq : z1 = z := by
            by_contra hne
            rcases mem_insert.mp (hQeq ▸ hz1Q) with hz1p | hz1P
            · have := hIns4 z1 (hz1p ▸ hpI); omega
            · have := (hlSpec z1 (hpeq.symm ▸ mem_erase.mpr ⟨hne, hz1P⟩)).1; omega
          subst z1
          have hzd2 : degIn G (Qcur.erase v) z = 2 := by
            have hEq : nbrsIn G (Qcur.erase v) z = (nbrsIn G Qcur z).erase v := by
              ext w; simp only [mem_nbrsIn, mem_erase]; tauto
            have hvNz : v ∈ nbrsIn G Qcur z := (mem_nbrsIn G).mpr ⟨hvQ, (hlSpec v (hpeq ▸ hvProp)).2.1⟩
            unfold degIn at hz1d3 ⊢; rw [hEq, card_erase_of_mem hvNz]; omega
          refine ⟨z, hzP, hzEr, by rw [card_erase_of_mem hvQ, hQc4],
            fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hQerSubDv hx), hz5, hzd2, fun l hl => ?_,
            fun x hx y hy hxy => ?_, fun h => (hPne h).elim, fun _ => ⟨hPc3, hzFilt, hzX2⟩⟩
          · have hlQ : l ∈ Qcur.erase z := mem_erase.mpr ⟨(mem_erase.mp hl).1, mem_of_mem_erase (mem_of_mem_erase hl)⟩
            have hln := hQlnbr l hlQ
            have hzl : G.Adj z l := ((mem_nbrsIn G).mp (hln.symm ▸ mem_singleton_self z)).2.symm
            have hlN : l ∈ nbrsIn G D z := (mem_nbrsIn G).mpr ⟨(hss.1 Qcur hQm).2.1 (mem_of_mem_erase hlQ), hzl⟩
            refine ⟨(hz1spec.2.2.2 l hlN).1, ?_⟩
            ext w; simp only [mem_nbrsIn, mem_singleton]
            exact ⟨fun ⟨hwE, hlw⟩ => mem_singleton.mp (hln ▸ (mem_nbrsIn G).mpr ⟨mem_of_mem_erase hwE, hlw⟩),
              fun e => e ▸ ⟨hzEr, hzl.symm⟩⟩
          · have hy1 : y ∈ insert c (D.erase v) := hD'eq ▸ hy
            rcases mem_insert.mp hy1 with hyc | hyDv
            · rw [hyc] at hxy; exact (hNoC x hx hxy.symm).elim
            · exact mem_erase.mpr ⟨(mem_erase.mp hyDv).1, hQcl x (mem_of_mem_erase hx) y (mem_of_mem_erase hyDv) hxy⟩
        · right
          have hpNotP : p ∉ Pcur := fun h => (mem_sdiff.mp (((componentsOf_spec G D0).1 Pcur (hVisComp Pcur hPvis)).1 h)).2 (mem_union_right _ (hIns hpI))
          have hpEr : p ∈ Qcur.erase v := mem_erase.mpr ⟨fun e => hpNotP (e ▸ hvP), hQeq ▸ mem_insert_self p Pcur⟩
          have hOtherP : ∃ u ∈ Pcur, u ∈ Qcur.erase v := by
            rw [hpeq] at hvProp
            rcases mem_insert.mp hvProp with h1 | h2
            · exact ⟨e2', he2'P, mem_erase.mpr ⟨h1 ▸ he12'.symm, hQeq ▸ mem_insert_of_mem he2'P⟩⟩
            · exact ⟨e1', he1'P, mem_erase.mpr ⟨(mem_singleton.mp h2) ▸ he12', hQeq ▸ mem_insert_of_mem he1'P⟩⟩
          have hpd1 : degIn G D' p = 1 := by
            have hEq : nbrsIn G D' p = (nbrsIn G Qcur p).erase v := by
              ext w; simp only [mem_nbrsIn, mem_erase]
              constructor
              · rintro ⟨hwD', hpw⟩
                have hw1 : w ∈ insert c (D.erase v) := hD'eq ▸ hwD'
                rcases mem_insert.mp hw1 with hwc | hwDv
                · rw [hwc] at hpw; exact (hNoC p hpEr hpw.symm).elim
                · exact ⟨(mem_erase.mp hwDv).1, hQcl p (hQeq ▸ mem_insert_self p Pcur) w (mem_of_mem_erase hwDv) hpw, hpw⟩
              · rintro ⟨hwv, hwQ, hpw⟩
                exact ⟨by rw [hD'eq]; exact mem_insert_of_mem (hQerSubDv (mem_erase.mpr ⟨hwv, hwQ⟩)), hpw⟩
            have hvNp : v ∈ nbrsIn G Qcur p := (mem_nbrsIn G).mpr ⟨hvQ, by
              rw [hpeq] at hvProp
              rcases mem_insert.mp hvProp with h1 | h2
              · rw [h1]; exact ((mem_nbrsIn G).mp (hpNbrP ▸ mem_insert_self e1' {e2'})).2
              · rw [mem_singleton.mp h2]; exact ((mem_nbrsIn G).mp (hpNbrP ▸ mem_insert_of_mem (mem_singleton_self e2'))).2⟩
            have hp2 := (hQdeg p (hQeq ▸ mem_insert_self p Pcur)).2.1
            unfold degIn at hp2 ⊢; rw [hEq, card_erase_of_mem hvNp]; omega
          exact ⟨fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hQerSubDv hx), ⟨p, hpEr⟩,
            fun x hx => (hQdeg x (mem_of_mem_erase hx)).1,
            fun x hx y hy hxy => by
              have hy1 : y ∈ insert c (D.erase v) := hD'eq ▸ hy
              rcases mem_insert.mp hy1 with hyc | hyDv
              · rw [hyc] at hxy; exact (hNoC x hx hxy.symm).elim
              · exact mem_erase.mpr ⟨(mem_erase.mp hyDv).1, hQcl x (mem_of_mem_erase hx) y (mem_of_mem_erase hyDv) hxy⟩,
            cycle_erase_connected G hvQ (fun x hx => (hQdeg x hx).2.1) hQconn,
            ⟨p, mem_insert_of_mem hpI, hpEr, hpd1⟩, hOtherP, hPeven⟩
      have hD'erEq : D'.erase c = D.erase v := by rw [hD'eq, erase_insert hcNotDv]
      have hQ'odd : Odd Q'.card := by
        rw [card_insert_of_notMem (fun h => hcNotDv (hKsubDv h))]
        obtain ⟨m, hm⟩ := hKeven; exact ⟨m, by omega⟩
      have hInv' : BranchInv X' Q' true K {e1, e2} (insert K visited) (insert c ins) (insert v dep) := by
        refine ⟨hSt', mem_insert_self K visited, fun Po hPo => ?_, insert_subset hcX0 hIns, insert_subset hvD0 hDep,
          fun x hx => by rcases mem_insert.mp hx with rfl | h; exact hcDeg4; exact hIns4 x h,
          fun x hx => by rcases mem_insert.mp hx with rfl | h; exact hvDeg4; exact hDep4 x h,
          hX'eq, fun M hM => ?_, fun Po hPo hPoNe => ?_, fun q hq => ?_, fun d hd z hz hdz => ?_, ?_⟩
        · rcases mem_insert.mp hPo with rfl | h'; exact hKcomp; exact hVisComp Po h'
        · right
          have hcNotM : c ∉ M := fun hcM => by
            obtain ⟨_, hMD', ⟨_, zM, hzMM, hzMd3, _, hMln⟩, _⟩ := hss'.1 M hM
            have hzMspec := (twoAcc_degD_le3 G hOre hDeg5 hSt').2 zM (hMD' hzMM) (by
              have h1 := degIn_mono G hMD' zM; have h2 := (twoAcc_degD_le3 G hOre hDeg5 hSt').1 zM (hMD' hzMM); omega)
            have hczM : c ≠ zM := fun e => by rw [e] at hcEq4; omega
            have hAdj := ((mem_nbrsIn G).mp ((hMln c (mem_erase.mpr ⟨hczM, hcM⟩)).symm ▸ mem_singleton_self zM)).2
            have hzMQ' := hQ'cl c (mem_insert_self c K) zM (hMD' hzMM) hAdj
            have := (hQ'deg zM hzMQ').1; omega
          have ⟨hMD, hMneQ⟩ := hOldStar M hM hcNotM
          rcases hScls M hMD with ⟨hF, hEqQ⟩ | ⟨hM0, hMne0, hMnv⟩
          · exact (hMneQ hF hEqQ).elim
          · refine ⟨hM0, hMne0, fun hm => ?_⟩
            rcases mem_insert.mp hm with hEqK | hV
            · obtain ⟨_, hMD', ⟨_, zM, hzMM, hzMd3, _, _⟩, _⟩ := hss'.1 M hM
              have hzMspec := (twoAcc_degD_le3 G hOre hDeg5 hSt').2 zM (hMD' hzMM) (by
                have h1 := degIn_mono G hMD' zM; have h2 := (twoAcc_degD_le3 G hOre hDeg5 hSt').1 zM (hMD' hzMM); omega)
              have := (hQ'deg zM (mem_insert_of_mem (hEqK ▸ hzMM))).1; omega
            · exact hMnv hV
        · have hPoV : Po ∈ visited := (mem_insert.mp hPo).resolve_left hPoNe
          by_cases hEqCur : Po = Pcur
          · exact ⟨Qcur.erase v, hEqCur ▸ hCurRem⟩
          · obtain ⟨R, hOR⟩ := hOldRem Po hPoV hEqCur
            exact ⟨R, hOldLift Po hPoV hEqCur R hOR⟩
        · rcases mem_insert.mp hq with hqc | hqOld
          · exact Or.inl (hqc ▸ mem_insert_self c K)
          · rcases hInsCov q hqOld with hqQ | ⟨Po, hPoV, hPoNe, R, hOR, hqR⟩
            · right; refine ⟨Pcur, mem_insert_of_mem hPvis, fun e => hKnotVis (e ▸ hPvis), Qcur.erase v, hCurRem,
                mem_erase.mpr ⟨fun e => (mem_sdiff.mp hvD0).2 (mem_union_right _ (e ▸ hIns hqOld)), hqQ⟩⟩
            · right; refine ⟨Po, mem_insert_of_mem hPoV, fun e => hKnotVis (e ▸ hPoV), R, hOldLift Po hPoV hPoNe R hOR, hqR⟩
        · have hz1 : z ∈ insert c (D.erase v) := hD'eq ▸ hz
          rcases mem_insert.mp hz1 with hzc | hzDv
          · exact Or.inl (hzc ▸ mem_insert_self c K)
          · rcases mem_insert.mp hd with hdv | hdOld
            · right
              have hQcl : ∀ a ∈ Qcur, ∀ b ∈ D, G.Adj a b → b ∈ Qcur := by
                rcases hCur with ⟨_, _, hX0, hQ0, _⟩ | ⟨_, _, _, hQm, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hQc, _⟩
                · rw [hQ0]; intro a ha b hb hab; exact hQ0cl a ha b (by change b ∈ V \ (S ∪ X) at hb; rw [hX0] at hb; exact hb) hab
                · exact (hss.1 Qcur hQm).2.2.2
                · exact hQc
              exact ⟨Pcur, mem_insert_of_mem hPvis, fun e => hKnotVis (e ▸ hPvis), Qcur.erase v, hCurRem,
                mem_erase.mpr ⟨(mem_erase.mp hzDv).1, hQcl v hvQ z (mem_of_mem_erase hzDv) (hdv ▸ hdz)⟩⟩
            · rcases hDepNbr d hdOld z (mem_of_mem_erase hzDv) hdz with hzQ | ⟨Po, hPoV, hPoNe, R, hOR, hzR⟩
              · right; exact ⟨Pcur, mem_insert_of_mem hPvis, fun e => hKnotVis (e ▸ hPvis), Qcur.erase v, hCurRem,
                  mem_erase.mpr ⟨(mem_erase.mp hzDv).1, hzQ⟩⟩
              · right; exact ⟨Po, mem_insert_of_mem hPoV, fun e => hKnotVis (e ▸ hPoV), R, hOldLift Po hPoV hPoNe R hOR, hzR⟩
        · right; right
          refine ⟨rfl, hKneQ0, c, mem_insert_self c ins, rfl, fun x hx => by change x ∈ D'; rw [hD'eq]; exact mem_insert_of_mem (hKsubDv hx),
            Finset.disjoint_right.mpr fun x hx => by
              rcases mem_insert.mp hx with rfl | hx'; exact hvNotK; exact Finset.disjoint_right.mp hKdisjDep hx',
            notMem_erase c D', hD'erEq ▸ hBipDv, ⟨fDel, hD'erEq ▸ hfDel⟩, hQ'odd, hKeven, hKne,
            hQ'deg, hQ'cl, hQ'conn, hKbip, e1, e2, he1K, he2K, he12, rfl, hcNbrK,
            (hKD0deg e1 he1K).trans he1d1, (hKD0deg e2 he2K).trans he2d1, he1X02, he2X02, hKfilt1⟩
      have hQ'compD' : Q' ∈ componentsOf G D' :=
        mem_componentsOf_of_closed_conn' G
          (insert_subset (by rw [hD'eq]; exact mem_insert_self _ _)
            (fun x hx => by rw [hD'eq]; exact mem_insert_of_mem (hKsubDv hx)))
          ⟨c, mem_insert_self c K⟩ hQ'cl hQ'conn
      have hQ'erEqK : Q'.erase c = K := erase_insert (fun h => hcNotDv (hKsubDv h))
      refine ⟨Q', hQ'compD', mem_insert_self c K, hcX0, K, hKcomp,
        Or.inr ⟨hQ'erEqK.symm, true, {e1, e2}, hKnotVis, hInv'⟩, ?_, ?_,
        hReqEq ▸ ⟨e1, mem_insert_self e1 {e2}⟩, fun h => (hKneQ0 h).elim, fun _ u hu => ?_⟩
      · rw [hcNbrD0, hReqEq]
      · rw [hReqEq]; simp [hve1, hve2]
      · rw [hReqEq] at hu; rcases mem_insert.mp hu with rfl | h2; exact he1X02; exact (mem_singleton.mp h2) ▸ he2X02
  -- ==================== COUNTING CONTRADICTION OVER ANY CLOSED SET `R` ====================
  have hClosedContra : ∀ R ⊆ (componentsOf G D0).toFinset, Q0 ∈ R →
      (∀ P ∈ R, ∃ X Qcur isHard propCur visited ins dep,
        BranchInv X Qcur isHard P propCur visited ins dep ∧
        ∀ v ∈ propCur, ∃ c ∈ X0, ∃ P' ∈ R,
          nbrsIn G D0 c = insert v (canonReq P') ∧ v ∉ canonReq P' ∧
          (canonReq P').Nonempty ∧
          (P' = Q0 → ∀ u ∈ canonReq P', degIn G X0 u = 1) ∧
          (P' ≠ Q0 → ∀ u ∈ canonReq P', degIn G X0 u = 2)) →
      False := by
    intro R hRsub hQ0R hRwit
    let propDeps (P : Finset (Fin N)) : Finset (Fin N) :=
      if hP : P ∈ R then (hRwit P hP).choose_spec.choose_spec.choose_spec.choose else ∅
    have hPropSpec : ∀ P ∈ R, propDeps P ⊆ P ∧ (if P = Q0 then (propDeps P).card = 3 else (propDeps P).card = 2) ∧
        ∀ v ∈ propDeps P, ∃ c ∈ X0, ∃ P' ∈ R,
          nbrsIn G D0 c = insert v (canonReq P') ∧ v ∉ canonReq P' ∧
          (canonReq P').Nonempty ∧
          (P' = Q0 → ∀ u ∈ canonReq P', degIn G X0 u = 1) ∧
          (P' ≠ Q0 → ∀ u ∈ canonReq P', degIn G X0 u = 2) := by
      intro P hP
      have hSpec := (hRwit P hP).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      set X := (hRwit P hP).choose
      set Qcur := (hRwit P hP).choose_spec.choose
      set isHard := (hRwit P hP).choose_spec.choose_spec.choose
      set propCur := (hRwit P hP).choose_spec.choose_spec.choose_spec.choose
      set visited := (hRwit P hP).choose_spec.choose_spec.choose_spec.choose_spec.choose
      set ins := (hRwit P hP).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
      set dep := (hRwit P hP).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
      have hInv : BranchInv X Qcur isHard P propCur visited ins dep := hSpec.1
      have hpdEq : propDeps P = propCur := dite_eq_left hP
      refine ⟨?_, ?_, fun v hv => hSpec.2 v (by change v ∈ propCur; rw [← hpdEq]; exact hv)⟩
      · rw [hpdEq]
        rcases hInv.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, hP0, _, _, hPr0, _⟩ |
          ⟨_, _, _, _, _, _, z, _, _, _, _, _, _, _, _, hPr1, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, he1P, he2P, _, hPr2, _⟩
        · rw [hP0, hPr0]; exact erase_subset z0 Q0
        · rw [hPr1]; exact erase_subset z P
        · rw [hPr2]; exact insert_subset he1P (singleton_subset_iff.mpr he2P)
      · rw [hpdEq]
        rcases hInv.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, hP0, _, _, hPr0, _⟩ |
          ⟨_, hPne, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpc2, _⟩ |
          ⟨_, hPne, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, _, _, he12, hPr2, _⟩
        · rw [hP0, hPr0]; simp [card_erase_of_mem hz0Q0, hQ0c4]
        · simp [hPne, hpc2]
        · rw [hPr2]; simp [hPne, card_pair he12]
    have hDisjR : Set.PairwiseDisjoint (↑R : Set (Finset (Fin N))) propDeps := by
      intro P1 hP1 P2 hP2 hne
      have hpw := (componentsOf_spec G D0).2.1
      obtain ⟨i, hi, hPi⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hRsub hP1))
      obtain ⟨j, hj, hPj⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hRsub hP2))
      have hij : i ≠ j := fun e => hne (by subst e; exact hPi.symm.trans hPj)
      have hDisjP : Disjoint P1 P2 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hPi ▸ hPj ▸ List.pairwise_iff_getElem.mp hpw i j hi hj hlt
        · exact (hPi ▸ hPj ▸ List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
      exact Disjoint.mono (hPropSpec P1 hP1).1 (hPropSpec P2 hP2).1 hDisjP
    set Dom := R.biUnion propDeps
    have hDomCard : Dom.card = 3 + 2 * (R.card - 1) := by
      rw [card_biUnion hDisjR, ← add_sum_erase R _ hQ0R]
      have h1 : (propDeps Q0).card = 3 := by simpa using (hPropSpec Q0 hQ0R).2.1
      have h2 : ∑ P ∈ R.erase Q0, (propDeps P).card = ∑ _P ∈ R.erase Q0, 2 :=
        sum_congr rfl fun P hP => by have := (hPropSpec P (mem_of_mem_erase hP)).2.1; simpa [(mem_erase.mp hP).1] using this
      rw [h1, h2, sum_const, smul_eq_mul, card_erase_of_mem hQ0R, Nat.mul_comm]
    let allowedC (P' : Finset (Fin N)) : Finset (Fin N) :=
      X0.filter (fun c => ∀ a ∈ canonReq P', G.Adj c a)
    let Tgt : Finset (Finset (Fin N) × Fin N) :=
      R.biUnion (fun P' => (allowedC P').image (fun c => (P', c)))
    have hTgtCard : Tgt.card ≤ 1 + 2 * (R.card - 1) := by
      have hle1 : Tgt.card ≤ ∑ P' ∈ R, ((allowedC P').image (fun c => (P', c))).card := card_biUnion_le
      have hle2 : ∑ P' ∈ R, ((allowedC P').image (fun c => (P', c))).card ≤ ∑ P' ∈ R, (allowedC P').card :=
        sum_le_sum fun _ _ => card_image_le
      have hQ0bnd : (allowedC Q0).card ≤ 1 := by
        have hsub : allowedC Q0 ⊆ nbrsIn G X0 z0 := fun c hc => by
          obtain ⟨hcX0, hall⟩ := mem_filter.mp hc
          exact (mem_nbrsIn G).mpr ⟨hcX0, (hall z0 (by simp [canonReq])).symm⟩
        have hz0X1 := hz0spec.2.2.1
        exact (card_le_card hsub).trans (by unfold degIn at hz0X1; omega)
      have hOtherBnd : ∀ P' ∈ R.erase Q0, (allowedC P').card ≤ 2 := fun P' hP' => by
        have hP'R := mem_of_mem_erase hP'
        have hP'ne := (mem_erase.mp hP').1
        obtain ⟨X1, Q1, isH1, pr1, v1, i1, d1, hI1, _⟩ := hRwit P' hP'R
        rcases hI1.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, h0, _⟩ |
          ⟨_, _, _, _, _, _, z, _, _, _, _, _, _, hzX2, hzFilt, _⟩ |
          ⟨_, _, _, _, hQe, _, _, _, _, _, _, _, _, hQdeg, _, _, _, e1, e2, he1P, _, _, _, _, _, _, he1X2, _, hFilt1⟩
        · exact (hP'ne h0).elim
        · have hReq : canonReq P' = {z} := by
            unfold canonReq; rw [ite_eq_right hP'ne, ite_eq_left ⟨z, hzFilt.symm ▸ mem_singleton_self z⟩, hzFilt]
          have hsub : allowedC P' ⊆ nbrsIn G X0 z := fun c hc => by
            obtain ⟨hcX0, hall⟩ := mem_filter.mp hc
            exact (mem_nbrsIn G).mpr ⟨hcX0, (hall z (hReq ▸ mem_singleton_self z)).symm⟩
          exact (card_le_card hsub).trans (by unfold degIn at hzX2; omega)
        · have hF5 : P'.filter (fun x => degIn G V x = 5) = ∅ := by
            ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro hxP; have := (hQdeg x (hQe ▸ mem_insert_of_mem hxP)).1; omega
          have hReq : canonReq P' = {e1, e2} := by
            unfold canonReq; rw [ite_eq_right hP'ne, ite_eq_right (by rw [hF5]; exact not_nonempty_empty), hFilt1]
          have hsub : allowedC P' ⊆ nbrsIn G X0 e1 := fun c hc => by
            obtain ⟨hcX0, hall⟩ := mem_filter.mp hc
            exact (mem_nbrsIn G).mpr ⟨hcX0, (hall e1 (hReq ▸ mem_insert_self e1 {e2})).symm⟩
          exact (card_le_card hsub).trans (by unfold degIn at he1X2; omega)
      have hsumBnd : ∑ P' ∈ R, (allowedC P').card ≤ 1 + 2 * (R.card - 1) := by
        rw [← add_sum_erase R _ hQ0R]
        have hrest : ∑ P' ∈ R.erase Q0, (allowedC P').card ≤ ∑ _P' ∈ R.erase Q0, 2 :=
          sum_le_sum hOtherBnd
        rw [sum_const, smul_eq_mul, card_erase_of_mem hQ0R, Nat.mul_comm] at hrest
        omega
      exact (hle1.trans hle2).trans hsumBnd
    have hMapEx : ∀ v ∈ Dom, ∃ P' ∈ R, ∃ c ∈ X0,
        nbrsIn G D0 c = insert v (canonReq P') ∧ v ∉ canonReq P' ∧
        ∀ a ∈ canonReq P', G.Adj c a := by
      intro v hv
      obtain ⟨P, hPR, hvP⟩ := mem_biUnion.mp hv
      obtain ⟨c, hcX0, P', hP'R, hNbr, hvNot, _, _, _⟩ := (hPropSpec P hPR).2.2 v hvP
      exact ⟨P', hP'R, c, hcX0, hNbr, hvNot, fun a ha => ((mem_nbrsIn G).mp (hNbr ▸ mem_insert_of_mem ha)).2⟩
    let f : Fin N → Finset (Fin N) × Fin N := fun v =>
      if hv : v ∈ Dom then ((hMapEx v hv).choose, (hMapEx v hv).choose_spec.2.choose) else (∅, v)
    have hMapsTo : ∀ v ∈ Dom, f v ∈ Tgt := fun v hv => by
      have h1 := (hMapEx v hv).choose_spec
      have h2 := h1.2.choose_spec
      simp only [f, dite_eq_left hv]
      exact mem_biUnion.mpr ⟨_, h1.1, mem_image.mpr ⟨_, mem_filter.mpr ⟨h2.1, h2.2.2.2⟩, rfl⟩⟩
    have hInj : Set.InjOn f (↑Dom : Set (Fin N)) := by
      intro v1 hv1 v2 hv2 heq
      have hv1' : v1 ∈ Dom := Finset.mem_coe.mp hv1
      have hv2' : v2 ∈ Dom := Finset.mem_coe.mp hv2
      dsimp only [f] at heq
      rw [dite_eq_left hv1', dite_eq_left hv2', Prod.mk.injEq] at heq
      have h1 := (hMapEx v1 hv1').choose_spec.2.choose_spec
      have h2 := (hMapEx v2 hv2').choose_spec.2.choose_spec
      have hEqSet : insert v1 (canonReq (hMapEx v1 hv1').choose) = insert v2 (canonReq (hMapEx v1 hv1').choose) := by
        rw [← h1.2.1, heq.2, h2.2.1, heq.1]
      have hv1mem : v1 ∈ insert v2 (canonReq (hMapEx v1 hv1').choose) := hEqSet ▸ mem_insert_self v1 _
      exact (mem_insert.mp hv1mem).resolve_right h1.2.2.1
    have hCardLe : Dom.card ≤ Tgt.card := card_le_card_of_injOn f hMapsTo hInj
    omega
  -- ==================== VERIFY COMPUTABLE BFS `cleanEpochA2_bfs` ====================
  let ResOk : (Fin N → Fin 4) ⊕ Finset (Fin N) → Prop := fun res =>
    match res with
    | Sum.inl g => IsEqualOn G V 4 g ∨
        ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card
    | Sum.inr X' => TwoAccState4 G V s S X' ∧ IsBipartiteOn G (V \ (S ∪ X')) ∧
        cleanPotA2 G V S X' < cleanPotA2 G V S X0
  let NodeOk (seen : Finset (Finset (Fin N))) (it : Finset (Fin N) × Finset (Fin N)) : Prop :=
    it.2 ∈ seen ∧ ∃ Qcur isHard propCur visited ins dep,
      BranchInv it.1 Qcur isHard it.2 propCur visited ins dep ∧ visited ⊆ seen
  let DoneOk (seen : Finset (Finset (Fin N))) (P : Finset (Fin N)) : Prop :=
    ∃ X Qcur isHard propCur visited ins dep,
      BranchInv X Qcur isHard P propCur visited ins dep ∧
      ∀ v ∈ propCur, ∃ c ∈ X0, ∃ P' ∈ seen,
        nbrsIn G D0 c = insert v (canonReq P') ∧ v ∉ canonReq P' ∧
        (canonReq P').Nonempty ∧
        (P' = Q0 → ∀ u ∈ canonReq P', degIn G X0 u = 1) ∧
        (P' ≠ Q0 → ∀ u ∈ canonReq P', degIn G X0 u = 2)
  have hTrySpec : ∀ {X Qcur isHard Pcur propCur visited ins dep},
      BranchInv X Qcur isHard Pcur propCur visited ins dep →
      ∀ (vs : List (Fin N)) (seen : Finset (Finset (Fin N))) (acc : List (Finset (Fin N) × Finset (Fin N))),
        (∀ v ∈ vs, v ∈ propCur) →
        seen ⊆ (componentsOf G D0).toFinset →
        visited ⊆ seen →
        (∀ it ∈ acc, NodeOk seen it) →
        (acc.map (fun it => it.2)).Nodup →
        match cleanEpochA2_tryVerts G V S X0 X s iS vs seen acc with
        | Sum.inl res => ResOk res
        | Sum.inr (seen', acc') =>
            seen ⊆ seen' ∧ seen' ⊆ (componentsOf G D0).toFinset ∧
            (∀ it ∈ acc, it ∈ acc') ∧
            (∀ it ∈ acc', NodeOk seen' it) ∧
            (acc'.map (fun it => it.2)).Nodup ∧
            (∀ it ∈ acc', it ∈ acc ∨ it.2 ∈ seen' \ seen) ∧
            (∀ P ∈ seen' \ seen, ∃ it ∈ acc', it.2 = P) ∧
            ∀ v ∈ vs, ∃ c ∈ X0, ∃ P' ∈ seen',
              nbrsIn G D0 c = insert v (canonReq P') ∧ v ∉ canonReq P' ∧
              (canonReq P').Nonempty ∧
              (P' = Q0 → ∀ u ∈ canonReq P', degIn G X0 u = 1) ∧
              (P' ≠ Q0 → ∀ u ∈ canonReq P', degIn G X0 u = 2) := by
    intro X Qcur isHard Pcur propCur visited ins dep hInv vs
    induction vs with
    | nil =>
        intro seen acc _ hseenSub _ haccOk haccNd
        exact ⟨Subset.refl _, hseenSub, fun _ h => h, haccOk, haccNd, fun _ h => Or.inl h,
          fun _ h => by simp at h, fun _ h => by cases h⟩
    | cons v rest ih =>
        intro seen acc hvs hseenSub hvisSub haccOk haccNd
        dsimp only [cleanEpochA2_tryVerts]
        have hvProp : v ∈ propCur := hvs v List.mem_cons_self
        obtain ⟨hvD, hvQ, hvP, hvD0, hvDeg4, hvX1, hD'size, hexF, hBipDv⟩ := hvFacts_of_inv hInv hvProp
        have hfb : IsEqualOn G ((V \ (S ∪ X)).erase v) 2 (balanceTwo G ((V \ (S ∪ X)).erase v) s) :=
          balanceTwo_of_exists_equalTwo G hD'size hexF
        cases hcf : (List.finRange N).find? (fun c => decide (c ∈ X ∧ G.Adj v c)) with
        | none =>
            exfalso
            obtain ⟨c0, hc0⟩ := card_pos.mp (by unfold degIn at hvX1; omega : 0 < (nbrsIn G X v).card)
            have ⟨hc0X, hvc0⟩ := (mem_nbrsIn G).mp hc0
            have hb := List.find?_eq_none.mp hcf c0 (List.mem_finRange c0)
            simp [hc0X, hvc0] at hb
        | some c =>
            dsimp only
            have hcSpec : c ∈ X ∧ G.Adj v c := by have := List.find?_some hcf; simpa using this
            obtain ⟨hcX, hvc⟩ := hcSpec
            have hvsol : IsSoloAt G X v c := ⟨hcX, hvc, hvX1⟩
            by_cases hcMark : degIn G S c = 0
            · rw [ite_eq_left hcMark]
              dsimp only [ResOk]
              exact Or.inl (markedExitFourA2_fn_spec G hInv.1 hvD hvsol hcMark hD'size hfb)
            · rw [ite_eq_right hcMark]
              have hcUnmark : 1 ≤ degIn G S c := by omega
              cases hwf : (List.finRange N).find? (fun w =>
                  decide (w ∈ (V \ (S ∪ X)).erase v ∧ ¬ G.Adj v w ∧ c ∈ X ∧ G.Adj w c ∧ degIn G X w = 1)) with
              | some w =>
                  dsimp only [ResOk]
                  have hwSpec : w ∈ (V \ (S ∪ X)).erase v ∧ ¬ G.Adj v w ∧ c ∈ X ∧ G.Adj w c ∧ degIn G X w = 1 := by
                    have := List.find?_some hwf; simpa using this
                  exact soloExitFourA2_fn_spec G hs hOre hDeg5 hInv.1 hvD (mem_of_mem_erase hwSpec.1)
                    (mem_erase.mp hwSpec.1).1.symm hwSpec.2.1 hvsol ⟨hwSpec.2.2.1, hwSpec.2.2.2.1, hwSpec.2.2.2.2⟩
                    hcUnmark hD'size hfb
              | none =>
                  dsimp only
                  have hNoPartner : ∀ w ∈ (V \ (S ∪ X)).erase v, ¬ G.Adj v w → ¬ IsSoloAt G X w c := fun w hw hna hwsol => by
                    have hb := List.find?_eq_none.mp hwf w (List.mem_finRange w)
                    simp [hw, hna, hwsol.1, hwsol.2.1, hwsol.2.2] at hb
                  set X' := insert v (X.erase c)
                  set D' := V \ (S ∪ X')
                  by_cases hdrop : isBipartiteBool G D' = true ∧ cleanPotA2 G V S X' < cleanPotA2 G V S X0
                  · have hbEq : (isBipartiteBool G D' && decide (cleanPotA2 G V S X' < cleanPotA2 G V S X0)) = true := by
                      simp [hdrop.1, hdrop.2]
                    simp only [hbEq, ↓reduceIte, ResOk]
                    exact ⟨(cleanSwapA2_state G hInv.1 hvD hvsol hcUnmark hNoPartner).1,
                      (isBipartiteBool_eq_true_iff G D').mp hdrop.1, hdrop.2⟩
                  · have hbEq : (isBipartiteBool G D' && decide (cleanPotA2 G V S X' < cleanPotA2 G V S X0)) = false := by
                      by_cases h1 : isBipartiteBool G D' = true
                      · have h2 : ¬ cleanPotA2 G V S X' < cleanPotA2 G V S X0 := fun h => hdrop ⟨h1, h⟩
                        simp [h1, h2]
                      · have h1f : isBipartiteBool G D' = false := Bool.eq_false_iff.mpr h1
                        simp [h1f]
                    rw [hbEq]; simp only [Bool.false_eq_true, ↓reduceIte]
                    have hNoDrop : ¬ (IsBipartiteOn G D' ∧ cleanPotA2 G V S X' < cleanPotA2 G V S X0) := fun ⟨hb, hp⟩ =>
                      hdrop ⟨(isBipartiteBool_eq_true_iff G D').mpr hb, hp⟩
                    obtain ⟨Q', hQ'comp, hcQ', hcX0, P_tgt, hPtComp, hBr, hNbr, hvNot, hNe, h0, hNe2⟩ :=
                      hStep hInv hvProp hcX hvc hcUnmark hNoPartner hNoDrop
                    cases hQf : (componentsOf G D').find? (fun K => decide (c ∈ K)) with
                    | none =>
                        exfalso
                        have hb := List.find?_eq_none.mp hQf Q' hQ'comp
                        simp [hcQ'] at hb
                    | some Q'f =>
                        dsimp only
                        have hQ'fMem : Q'f ∈ componentsOf G D' := List.mem_of_find?_eq_some hQf
                        have hcQ'f : c ∈ Q'f := by have := List.find?_some hQf; simpa using this
                        have hQ'eq : Q'f = Q' := by
                          by_contra hne
                          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hQ'fMem
                          obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hQ'comp
                          have hij : i ≠ j := fun e => by subst e; exact hne hQj
                          have hdisj : Disjoint (componentsOf G D')[i] Q' := by
                            rcases lt_or_gt_of_ne hij with hlt | hgt
                            · exact hQj ▸ List.pairwise_iff_getElem.mp (componentsOf_spec G D').2.1 i j hi hj hlt
                            · exact (hQj ▸ List.pairwise_iff_getElem.mp (componentsOf_spec G D').2.1 j i hj hi hgt).symm
                          exact Finset.disjoint_left.mp hdisj hcQ'f hcQ'
                        subst Q'f
                        set P' := Q'.erase c
                        by_cases hNew : P' ∈ componentsOf G D0 ∧ P' ∉ seen
                        · rw [ite_eq_left (show Q'.erase c ∈ componentsOf G (V \ (S ∪ X0)) ∧ Q'.erase c ∉ seen from hNew)]
                          have hBrNew : P_tgt = P' ∧ ∃ isH' prop', P' ∉ visited ∧
                              BranchInv X' Q' isH' P' prop' (insert P' visited) (insert c ins) (insert v dep) := by
                            rcases hBr with ⟨_, hskip⟩ | h2
                            · exfalso; rcases hskip with h1 | h2
                              · exact hNew.2 (hvisSub h1)
                              · exact h2 hNew.1
                            · exact ⟨h2.1, h2.1 ▸ h2.2⟩
                          obtain ⟨hPtEq, isH', prop', _, hInv'⟩ := hBrNew
                          set seen1 := insert P' seen
                          have hNodeNew : NodeOk seen1 (X', P') :=
                            ⟨mem_insert_self P' seen, Q', isH', prop', insert P' visited, insert c ins, insert v dep,
                             hInv', insert_subset_insert P' hvisSub⟩
                          have hAcc1Ok : ∀ it ∈ (X', P') :: acc, NodeOk seen1 it := by
                            intro it hit
                            rcases List.mem_cons.mp hit with rfl | hitA
                            · exact hNodeNew
                            · obtain ⟨hm, Q1, isH1, pr1, vis1, ins1, dep1, hI1, hvis1⟩ := haccOk it hitA
                              exact ⟨mem_insert_of_mem hm, Q1, isH1, pr1, vis1, ins1, dep1, hI1, Subset.trans hvis1 (subset_insert P' seen)⟩
                          have hAcc1Nd : (((X', P') :: acc).map (fun it => it.2)).Nodup := by
                            rw [List.map_cons, List.nodup_cons]
                            refine ⟨fun hm => ?_, haccNd⟩
                            obtain ⟨it, hitA, hEqP⟩ := List.mem_map.mp hm
                            dsimp only at hEqP
                            exact hNew.2 (hEqP ▸ (haccOk it hitA).1)
                          have hih := ih seen1 ((X', P') :: acc)
                            (fun u hu => hvs u (List.mem_cons_of_mem v hu))
                            (insert_subset (List.mem_toFinset.mpr hNew.1) hseenSub)
                            (Subset.trans hvisSub (subset_insert P' seen)) hAcc1Ok hAcc1Nd
                          cases hrec : cleanEpochA2_tryVerts G V S X0 X s iS rest seen1 ((X', P') :: acc) with
                          | inl res => rw [hrec] at hih; exact hih
                          | inr p =>
                              rw [hrec] at hih
                              obtain ⟨hsub1, hsubD0, haccSub, hok', hnd', hsrc, hcov, hallR⟩ := hih
                              refine ⟨Subset.trans (subset_insert P' seen) hsub1, hsubD0,
                                fun it hit => haccSub it (List.mem_cons_of_mem _ hit),
                                hok', hnd', fun it hit => ?_, fun Po hPo => ?_, fun u hu => ?_⟩
                              · rcases hsrc it hit with hitC | hnew
                                · rcases List.mem_cons.mp hitC with rfl | hitA
                                  · exact Or.inr (mem_sdiff.mpr ⟨hsub1 (mem_insert_self P' seen), hNew.2⟩)
                                  · exact Or.inl hitA
                                · exact Or.inr (mem_sdiff.mpr ⟨(mem_sdiff.mp hnew).1, fun hm => (mem_sdiff.mp hnew).2 (mem_insert_of_mem hm)⟩)
                              · by_cases hEqP : Po = P'
                                · subst Po; exact ⟨(X', P'), haccSub _ List.mem_cons_self, rfl⟩
                                · exact hcov Po (mem_sdiff.mpr ⟨(mem_sdiff.mp hPo).1, fun hm => by
                                    rcases mem_insert.mp hm with rfl | hmS; exact hEqP rfl; exact (mem_sdiff.mp hPo).2 hmS⟩)
                              · rcases List.mem_cons.mp hu with rfl | huR
                                · exact ⟨c, hcX0, P_tgt, hPtEq ▸ hsub1 (mem_insert_self P' seen), hNbr, hvNot, hNe, h0, hNe2⟩
                                · exact hallR u huR
                        · rw [ite_eq_right (show ¬(Q'.erase c ∈ componentsOf G (V \ (S ∪ X0)) ∧ Q'.erase c ∉ seen) from hNew)]
                          have hPtSeen : P_tgt ∈ seen := by
                            rcases hBr with ⟨hPtVis, _⟩ | ⟨hPtEq, _⟩
                            · exact hvisSub hPtVis
                            · rw [hPtEq] at hPtComp ⊢; by_contra hnot; exact hNew ⟨hPtComp, hnot⟩
                          have hih := ih seen acc (fun u hu => hvs u (List.mem_cons_of_mem v hu))
                            hseenSub hvisSub haccOk haccNd
                          cases hrec : cleanEpochA2_tryVerts G V S X0 X s iS rest seen acc with
                          | inl res => rw [hrec] at hih; exact hih
                          | inr p =>
                              rw [hrec] at hih
                              obtain ⟨hsub1, hsubD0, haccSub, hok', hnd', hsrc, hcov, hallR⟩ := hih
                              refine ⟨hsub1, hsubD0, haccSub, hok', hnd', hsrc, hcov, fun u hu => ?_⟩
                              rcases List.mem_cons.mp hu with rfl | huR
                              · exact ⟨c, hcX0, P_tgt, hsub1 hPtSeen, hNbr, hvNot, hNe, h0, hNe2⟩
                              · exact hallR u huR
  have hCompLenLeN : (componentsOf G D0).length ≤ N := by
    have hsp := componentsOf_spec G D0
    have hpw := hsp.2.1
    have hsum : (componentsOf G D0).length ≤ D0.card := by
      have hne : ∀ C ∈ componentsOf G D0, 1 ≤ C.card := fun C hC => card_pos.mpr (hsp.1 C hC).2.1
      have hfold : ∀ (ls : List (Finset (Fin N))), ls.Pairwise Disjoint →
          (∀ C ∈ ls, 1 ≤ C.card) → ls.length ≤ (ls.foldr (· ∪ ·) ∅).card := by
        intro ls; induction ls with
        | nil => intros; simp
        | cons C rest ih =>
            intro hp h1
            obtain ⟨hdC, hpR⟩ := List.pairwise_cons.mp hp
            have hdisj : Disjoint C (rest.foldr (· ∪ ·) ∅) := by
              refine Finset.disjoint_left.mpr fun x hxC hxU => ?_
              have hmem : ∀ (l : List (Finset (Fin N))), x ∈ l.foldr (· ∪ ·) ∅ → ∃ K ∈ l, x ∈ K := by
                intro l; induction l with
                | nil => intro h; exact (notMem_empty _ h).elim
                | cons A bs ihb =>
                    intro h; rcases mem_union.mp h with hA | hB
                    · exact ⟨A, List.mem_cons_self, hA⟩
                    · obtain ⟨K, hK, hxK⟩ := ihb hB; exact ⟨K, List.mem_cons_of_mem A hK, hxK⟩
              obtain ⟨K, hK, hxK⟩ := hmem rest hxU
              exact Finset.disjoint_left.mp (hdC K hK) hxC hxK
            simp only [List.length_cons, List.foldr_cons, card_union_of_disjoint hdisj]
            have hC1 := h1 C List.mem_cons_self
            have hR := ih hpR (fun K hK => h1 K (List.mem_cons_of_mem C hK))
            omega
      have h1 := hfold (componentsOf G D0) hpw hne
      rw [hsp.2.2] at h1; exact h1
    exact hsum.trans (card_le_univ D0 |>.trans (by simp))
  have hBfsSpec : ∀ (fuel : ℕ) (seen done : Finset (Finset (Fin N))) (queue : List (Finset (Fin N) × Finset (Fin N))),
      seen ⊆ (componentsOf G D0).toFinset →
      Q0 ∈ seen →
      done ⊆ seen →
      (∀ P ∈ done, DoneOk seen P) →
      (∀ it ∈ queue, NodeOk seen it ∧ it.2 ∉ done) →
      (∀ P ∈ seen \ done, ∃ it ∈ queue, it.2 = P) →
      (queue.map (fun it => it.2)).Nodup →
      (componentsOf G D0).length + 1 - done.card ≤ fuel →
      match cleanEpochA2_bfs G V S X0 s iS fuel seen queue with
      | some res => ResOk res
      | none => False := by
    intro fuel; induction fuel with
    | zero =>
        intro seen done _ hseenSub _ hdoneSub _ _ _ _ hfuel
        have hle : done.card ≤ (componentsOf G D0).length :=
          (card_le_card (Subset.trans hdoneSub hseenSub)).trans (List.toFinset_card_le _)
        omega
    | succ fuel ih =>
        intro seen done queue hseenSub hQ0seen hdoneSub hdoneOk hqOk hqCov hqNd hfuel
        cases queue with
        | nil =>
            dsimp only [cleanEpochA2_bfs]
            have hEq : done = seen := by
              refine Subset.antisymm hdoneSub fun P hP => ?_
              by_contra hn
              obtain ⟨it, hit, _⟩ := hqCov P (mem_sdiff.mpr ⟨hP, hn⟩)
              cases hit
            subst hEq
            exact hClosedContra done hseenSub hQ0seen hdoneOk
        | cons item qrest =>
            rcases item with ⟨X, Pcur⟩
            dsimp only [cleanEpochA2_bfs]
            have ⟨⟨hPcurSeen, Qcur, isHard, propCur, visited, ins, dep, hInv, hvisSub⟩, hPcurNotDone⟩ :=
              hqOk (X, Pcur) List.mem_cons_self
            dsimp only at hPcurSeen hInv hvisSub hPcurNotDone
            have hPrEq : propVertsA2 G V D0 Pcur = propCur := hPropVertsEq hInv
            set vs := (List.finRange N).filter (fun v => decide (v ∈ propVertsA2 G V D0 Pcur))
            have hvsSpec : ∀ v ∈ vs, v ∈ propCur := fun v hv => by
              have hvD : v ∈ propVertsA2 G V D0 Pcur := by have := (List.mem_filter.mp hv).2; simpa using this
              exact hPrEq ▸ hvD
            have htry := hTrySpec hInv vs seen [] hvsSpec hseenSub hvisSub (fun _ h => by cases h) (by simp)
            cases ht : cleanEpochA2_tryVerts G V S X0 X s iS vs seen [] with
            | inl res => rw [ht] at htry; exact htry
            | inr p =>
                rcases p with ⟨seen', newItems⟩
                rw [ht] at htry
                obtain ⟨hseenSub', hseen'D0, _, hnewOk, hnewNd, hnewSrc, hnewCov, hallVs⟩ := htry
                set done' := insert Pcur done
                have hdone'Sub : done' ⊆ seen' := insert_subset (hseenSub' hPcurSeen) (Subset.trans hdoneSub hseenSub')
                have hdone'Card : done'.card = done.card + 1 := card_insert_of_notMem hPcurNotDone
                have hdone'Ok : ∀ P ∈ done', DoneOk seen' P := fun P hP => by
                  rcases mem_insert.mp hP with rfl | hPd
                  · refine ⟨X, Qcur, isHard, propCur, visited, ins, dep, hInv, fun v hv => ?_⟩
                    apply hallVs v
                    refine List.mem_filter.mpr ⟨List.mem_finRange v, ?_⟩
                    simp only [decide_eq_true_eq]; exact hPrEq.symm ▸ hv
                  · obtain ⟨X1, Q1, isH1, pr1, v1, i1, d1, hI1, htr1⟩ := hdoneOk P hPd
                    exact ⟨X1, Q1, isH1, pr1, v1, i1, d1, hI1, fun v hv =>
                      let ⟨c, hc, P', hP', hrest⟩ := htr1 v hv; ⟨c, hc, P', hseenSub' hP', hrest⟩⟩
                have hqrestNd : (qrest.map (fun it => it.2)).Nodup := (List.nodup_cons.mp hqNd).2
                have hPcurNotQrest : Pcur ∉ qrest.map (fun it => it.2) := (List.nodup_cons.mp hqNd).1
                have hq'Ok : ∀ it ∈ qrest ++ newItems, NodeOk seen' it ∧ it.2 ∉ done' := by
                  intro it hit
                  rcases List.mem_append.mp hit with hitR | hitN
                  · obtain ⟨⟨hm, Q1, isH1, pr1, v1, i1, d1, hI1, hvis1⟩, hnd⟩ := hqOk it (List.mem_cons_of_mem _ hitR)
                    refine ⟨⟨hseenSub' hm, Q1, isH1, pr1, v1, i1, d1, hI1, Subset.trans hvis1 hseenSub'⟩, fun hmD => ?_⟩
                    rcases mem_insert.mp hmD with hEq | hOld
                    · exact hPcurNotQrest (List.mem_map.mpr ⟨it, hitR, hEq⟩)
                    · exact hnd hOld
                  · refine ⟨hnewOk it hitN, fun hmD => ?_⟩
                    have hNotSeen : it.2 ∉ seen := by
                      rcases hnewSrc it hitN with h1 | h2; cases h1; exact (mem_sdiff.mp h2).2
                    rcases mem_insert.mp hmD with hEq | hOld
                    · exact hNotSeen (hEq ▸ hPcurSeen)
                    · exact hNotSeen (hdoneSub hOld)
                have hq'Cov : ∀ P ∈ seen' \ done', ∃ it ∈ qrest ++ newItems, it.2 = P := by
                  intro P hP
                  obtain ⟨hPs', hPnD'⟩ := mem_sdiff.mp hP
                  have hPneCur : P ≠ Pcur := fun e => hPnD' (e ▸ mem_insert_self Pcur done)
                  have hPnD : P ∉ done := fun hm => hPnD' (mem_insert_of_mem hm)
                  by_cases hPs : P ∈ seen
                  · obtain ⟨it, hit, hEq⟩ := hqCov P (mem_sdiff.mpr ⟨hPs, hPnD⟩)
                    rcases List.mem_cons.mp hit with rfl | hitR
                    · exact (hPneCur hEq.symm).elim
                    · exact ⟨it, List.mem_append_left _ hitR, hEq⟩
                  · obtain ⟨it, hitN, hEq⟩ := hnewCov P (mem_sdiff.mpr ⟨hPs', hPs⟩)
                    exact ⟨it, List.mem_append_right _ hitN, hEq⟩
                have hq'Nd : ((qrest ++ newItems).map (fun it => it.2)).Nodup := by
                  rw [List.map_append, List.nodup_append]
                  refine ⟨hqrestNd, hnewNd, fun P1 hPR P2 hPN hPeq => ?_⟩
                  obtain ⟨itR, hitR, rfl⟩ := List.mem_map.mp hPR
                  obtain ⟨itN, hitN, hEq⟩ := List.mem_map.mp hPN
                  have hInSeen : itR.2 ∈ seen := (hqOk itR (List.mem_cons_of_mem _ hitR)).1.1
                  rcases hnewSrc itN hitN with h1 | h2
                  · cases h1
                  · exact (mem_sdiff.mp h2).2 (hEq ▸ hPeq ▸ hInSeen)
                exact ih seen' done' (qrest ++ newItems) hseen'D0 (hseenSub' hQ0seen) hdone'Sub
                  hdone'Ok hq'Ok hq'Cov hq'Nd (by omega)
  have hBaseInv : BranchInv X0 Q0 false Q0 (Q0.erase z0) {Q0} ∅ ∅ := by
    refine ⟨hSt0, mem_singleton_self Q0, fun P hP => (mem_singleton.mp hP) ▸ hQ0comp,
      empty_subset _, empty_subset _, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim,
      by simp, fun K hK => by by_cases h : K = Q0; exact Or.inl ⟨rfl, h⟩; exact Or.inr ⟨hK, h, by simp [h]⟩,
      fun P hP hne => (hne (mem_singleton.mp hP)).elim,
      fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim,
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hFinal := hBfsSpec (N + 1) {Q0} ∅ [(X0, Q0)]
    (singleton_subset_iff.mpr (List.mem_toFinset.mpr hQ0comp)) (mem_singleton_self Q0)
    (empty_subset _) (fun _ h => by cases h)
    (fun it hit => by
      rcases List.mem_cons.mp hit with rfl | h'
      · exact ⟨⟨mem_singleton_self Q0, Q0, false, Q0.erase z0, {Q0}, ∅, ∅, hBaseInv, Subset.refl _⟩, notMem_empty _⟩
      · cases h')
    (fun P hP => ⟨(X0, Q0), List.mem_cons_self, (mem_singleton.mp (mem_sdiff.mp hP).1).symm⟩)
    (by simp) (by simp; omega)
  unfold cleanEpochFourA2_fn
  change match match star3Comps G D0 with
      | [] => Sum.inr X0
      | Q0' :: _ => match cleanEpochA2_bfs G V S X0 s iS (N + 1) {Q0'} [(X0, Q0')] with
        | some res => res | none => Sum.inr X0 with
    | Sum.inl g => _ | Sum.inr X' => _
  rw [hS0list]; dsimp only
  cases hres : cleanEpochA2_bfs G V S X0 s iS (N + 1) {Q0} [(X0, Q0)] with
  | none => rw [hres] at hFinal; exact hFinal.elim
  | some res =>
      rw [hres] at hFinal; dsimp only [ResOk] at hFinal
      cases res with
      | inl g => exact hFinal
      | inr X' => exact hFinal

/-- **Lemma 8.8 (`lem:epoch`) for `(r, a, b) = (4, 2, 2)` under `Θ ≤ 8, Δ ≤ 5`**:
Starting from a bipartite `D0 = V \ (S ∪ X0)` with a `K_{1,3}` component, either produces an equal
4-coloring, a near 4-coloring with `≥ 3` accessible classes, OR a new `X'` with bipartite `D'` and
strictly smaller `cleanPotA2 G V S X' < cleanPotA2 G V S X0`! -/
theorem cleanEpochFourA2 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X0 : Finset (Fin N)} {s : ℕ} {iS : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt0 : TwoAccState4 G V s S X0) (hbip0 : IsBipartiteOn G (V \ (S ∪ X0)))
    (hNe0 : star3Comps G (V \ (S ∪ X0)) ≠ []) :
    (∃ g : Fin N → Fin 4, IsEqualOn G V 4 g ∨
      ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card) ∨
    (∃ X' : Finset (Fin N), TwoAccState4 G V s S X' ∧ IsBipartiteOn G (V \ (S ∪ X')) ∧
      cleanPotA2 G V S X' < cleanPotA2 G V S X0) := by
  have h := cleanEpochFourA2_fn_spec G (iS := iS) hs hcard hOre hDeg5 hSt0 hbip0 hNe0
  cases hfn : cleanEpochFourA2_fn G V S X0 s iS with
  | inl g => rw [hfn] at h; exact Or.inl ⟨g, h⟩
  | inr X' => rw [hfn] at h; exact Or.inr ⟨X', h⟩

/-- Computable loop iterating `cleanEpochFourA2_fn` by fuel `cleanPotA2 G V S X`. -/
def cleanAllFourA2_loop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) (s : ℕ) (iS : Fin 4) :
    ℕ → Finset (Fin N) → (Fin N → Fin 4) ⊕ Finset (Fin N)
  | 0, X => Sum.inr X
  | k + 1, X =>
      if (star3Comps G (V \ (S ∪ X))).isEmpty then Sum.inr X
      else
        match cleanEpochFourA2_fn G V S X s iS with
        | Sum.inl g => Sum.inl g
        | Sum.inr X' => cleanAllFourA2_loop G V S s iS k X'

/-- Computable full `b = 2` payer-graph cleaning at four colors. -/
def cleanAllFourA2_fn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S X0 : Finset (Fin N)) (s : ℕ) (iS : Fin 4) :
    (Fin N → Fin 4) ⊕ Finset (Fin N) :=
  cleanAllFourA2_loop G V S s iS (cleanPotA2 G V S X0) X0

theorem cleanAllFourA2_fn_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X0 : Finset (Fin N)} {s : ℕ} {iS : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt0 : TwoAccState4 G V s S X0) (hbip0 : IsBipartiteOn G (V \ (S ∪ X0))) :
    match cleanAllFourA2_fn G V S X0 s iS with
    | Sum.inl g => IsEqualOn G V 4 g ∨
        ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card
    | Sum.inr X' => TwoAccState4 G V s S X' ∧ IsBipartiteOn G (V \ (S ∪ X')) ∧
        ∀ u ∈ V \ (S ∪ X'), degIn G (V \ (S ∪ X')) u ≤ 2 := by
  suffices h : ∀ k : ℕ, ∀ X : Finset (Fin N),
      cleanPotA2 G V S X ≤ k → TwoAccState4 G V s S X → IsBipartiteOn G (V \ (S ∪ X)) →
      match cleanAllFourA2_loop G V S s iS k X with
      | Sum.inl g => IsEqualOn G V 4 g ∨
          ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card
      | Sum.inr X' => TwoAccState4 G V s S X' ∧ IsBipartiteOn G (V \ (S ∪ X')) ∧
          ∀ u ∈ V \ (S ∪ X'), degIn G (V \ (S ∪ X')) u ≤ 2 by
    exact h (cleanPotA2 G V S X0) X0 (le_refl _) hSt0 hbip0
  intro k
  induction k with
  | zero =>
      intro X hk hSt hbip
      dsimp only [cleanAllFourA2_loop]
      have hNil : star3Comps G (V \ (S ∪ X)) = [] := by
        unfold cleanPotA2 at hk
        exact List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨hSt, hbip, fun u hu => ?_⟩
      have hle3 := (twoAcc_degD_le3 G hOre hDeg5 hSt).1 u hu
      by_contra hgt; push Not at hgt
      have h3 : degIn G (V \ (S ∪ X)) u = 3 := by omega
      have hmem := (star3Comps_spec G hOre hDeg5 hSt).2.1 u hu h3
      rw [hNil] at hmem; exact List.not_mem_nil hmem
  | succ k ih =>
      intro X hk hSt hbip
      dsimp only [cleanAllFourA2_loop]
      by_cases hNil : star3Comps G (V \ (S ∪ X)) = []
      · have hemp : (star3Comps G (V \ (S ∪ X))).isEmpty = true := by simp [hNil]
        simp only [hemp, ↓reduceIte]
        refine ⟨hSt, hbip, fun u hu => ?_⟩
        have hle3 := (twoAcc_degD_le3 G hOre hDeg5 hSt).1 u hu
        by_contra hgt; push Not at hgt
        have h3 : degIn G (V \ (S ∪ X)) u = 3 := by omega
        have hmem := (star3Comps_spec G hOre hDeg5 hSt).2.1 u hu h3
        rw [hNil] at hmem; exact List.not_mem_nil hmem
      · have hemp : (star3Comps G (V \ (S ∪ X))).isEmpty = false := by
          cases h : star3Comps G (V \ (S ∪ X)) with | nil => exact (hNil h).elim | cons _ _ => rfl
        simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        have hep := cleanEpochFourA2_fn_spec G (iS := iS) hs hcard hOre hDeg5 hSt hbip hNil
        cases hfn : cleanEpochFourA2_fn G V S X s iS with
        | inl g => rw [hfn] at hep; exact hep
        | inr X' => rw [hfn] at hep; exact ih X' (by omega) hep.1 hep.2.1

/-- **Full `b = 2` Payer-Graph Cleaning at Four Colors (`cleanAllFourA2`)**:
Iterates `cleanEpochFourA2` by strong induction on `cleanPotA2 G V S X`, terminating in at most
`2 * V.card + V.card` epochs with either:
1. an equal 4-coloring of `V`,
2. a near 4-coloring with `≥ 3` accessible classes, OR
3. a `TwoAccState4` with bipartite `D = V \ (S ∪ X)` and `Δ(D) ≤ 2` (`star3Comps G D = []`)! -/
theorem cleanAllFourA2 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X0 : Finset (Fin N)} {s : ℕ} {iS : Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s) (hOre : HasOreOn G V 8)
    (hDeg5 : ∀ x ∈ V, degIn G V x ≤ 5)
    (hSt0 : TwoAccState4 G V s S X0) (hbip0 : IsBipartiteOn G (V \ (S ∪ X0))) :
    (∃ g : Fin N → Fin 4, IsEqualOn G V 4 g ∨
      ∃ iL : Fin 4, FixedPhase.Near G V g s iS iL ∧ 3 ≤ (accessibleClasses G V 4 g iS).card) ∨
    (∃ X' : Finset (Fin N), TwoAccState4 G V s S X' ∧ IsBipartiteOn G (V \ (S ∪ X')) ∧
      ∀ u ∈ V \ (S ∪ X'), degIn G (V \ (S ∪ X')) u ≤ 2) := by
  have h := cleanAllFourA2_fn_spec G (iS := iS) hs hcard hOre hDeg5 hSt0 hbip0
  cases hfn : cleanAllFourA2_fn G V S X0 s iS with
  | inl g => rw [hfn] at h; exact Or.inl ⟨g, h⟩
  | inr X' => rw [hfn] at h; exact Or.inr ⟨X', h⟩

end KKMS.FourOreCleanTwo
