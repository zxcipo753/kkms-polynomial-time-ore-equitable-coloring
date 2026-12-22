module

public import KKMS.FixedLocalTest

@[expose] public section

/-! Section 9.5 (`sec:fdbound`): The boundary with `a = b + 1` (`r = 2 * b + 1`).
Under `NoBiclique G V r` and leaf pressure (`eq:pressure`) on every full accessible class,
`solveBoundary_fn` is a 100% computable solver returning a valid `PhaseExit` together with its
optional executed `FixedSchedule.CallTree` (`OracleTreeOk b D.card s`). -/

namespace KKMS.FixedBoundary

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance
  FixedChains FixedChainLoop FixedLocalEngine FixedLocalTest

variable {n r s b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-! ### 1. Computable subset slicing and reserve distribution -/

/-- Deterministically take the first `k` elements of `S` in sorted order. -/
def takeSubset (S : Finset (Fin n)) (k : ℕ) : Finset (Fin n) :=
  ((S.sort (· ≤ ·)).take k).toFinset

lemma takeSubset_subset (S : Finset (Fin n)) (k : ℕ) : takeSubset S k ⊆ S := by
  intro x hx
  rw [takeSubset, List.mem_toFinset] at hx
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)

lemma takeSubset_card {S : Finset (Fin n)} {k : ℕ} (hk : k ≤ S.card) :
    (takeSubset S k).card = k := by
  unfold takeSubset
  have hnd : ((S.sort (· ≤ ·)).take k).Nodup := (S.sort_nodup (· ≤ ·)).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
  omega

/-- Computable list loop for distributing `W'` into classes indexed by `as` with demands `d`. -/
def distributeReserves_loop (d : Fin r → ℕ) (d0 : Fin r) :
    List (Fin r) → Finset (Fin n) → Fin n → Fin r
  | [], _, _ => d0
  | a :: tl, W', w =>
    let Sa := takeSubset W' (d a)
    if w ∈ Sa then a else distributeReserves_loop d d0 tl (W' \ Sa) w

/-- Computable reserve distributor partitioning `W'` across `A'` with exact cardinalities `d k`. -/
def distributeReserves_fn (W' : Finset (Fin n)) (A' : Finset (Fin r)) (d : Fin r → ℕ)
    (d0 : Fin r) : Fin n → Fin r :=
  distributeReserves_loop d d0 (A'.sort (· ≤ ·)) W'

lemma distributeReserves_loop_spec (d : Fin r → ℕ) (d0 : Fin r) :
    ∀ (as : List (Fin r)) (W' : Finset (Fin n)),
      as.Nodup →
      (∑ k ∈ as.toFinset, d k = W'.card) →
      (∀ w ∈ W', distributeReserves_loop d d0 as W' w ∈ as.toFinset) ∧
      ∀ k ∈ as.toFinset, (W'.filter (fun w => distributeReserves_loop d d0 as W' w = k)).card = d k := by
  intro as
  induction as with
  | nil =>
    intro W' _ hsum
    have hW0 : W' = ∅ := card_eq_zero.mp (by simpa using hsum.symm)
    subst hW0
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons a tl ih =>
    intro W' hnd hsum
    obtain ⟨haNot, htlNd⟩ := List.nodup_cons.mp hnd
    have haNotF : a ∉ tl.toFinset := by simpa using haNot
    rw [List.toFinset_cons, sum_insert haNotF] at hsum
    set Sa := takeSubset W' (d a)
    have hSaSub : Sa ⊆ W' := takeSubset_subset W' (d a)
    have hSaCard : Sa.card = d a := takeSubset_card (by omega)
    have hrem : ∑ k ∈ tl.toFinset, d k = (W' \ Sa).card := by
      rw [card_sdiff_of_subset hSaSub, hSaCard]; omega
    obtain ⟨hφ'A, hφ'Card⟩ := ih (W' \ Sa) htlNd hrem
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [List.toFinset_cons]
      unfold distributeReserves_loop
      dsimp only
      by_cases hwS : w ∈ Sa
      · rw [ite_eq_left hwS]; exact mem_insert_self a _
      · rw [ite_eq_right hwS]; exact mem_insert_of_mem (hφ'A w (mem_sdiff.mpr ⟨hw, hwS⟩))
    · intro k hk
      rw [List.toFinset_cons] at hk
      rcases mem_insert.mp hk with hka | hks
      · subst k
        have heq : W'.filter (fun w => distributeReserves_loop d d0 (a :: tl) W' w = a) = Sa := by
          ext w; simp only [mem_filter]
          unfold distributeReserves_loop
          dsimp only
          by_cases hwS : w ∈ takeSubset W' (d a)
          · have hwS' : w ∈ Sa := hwS
            rw [ite_eq_left hwS]; simp [hwS', hSaSub hwS']
          · have hwS' : w ∉ Sa := hwS
            rw [ite_eq_right hwS]
            exact iff_of_false (fun h => haNotF (h.2 ▸ hφ'A w (mem_sdiff.mpr ⟨h.1, hwS'⟩))) hwS'
        rw [heq, hSaCard]
      · have hka : k ≠ a := fun e => haNotF (e ▸ hks)
        have heq : W'.filter (fun w => distributeReserves_loop d d0 (a :: tl) W' w = k) =
            (W' \ Sa).filter (fun w => distributeReserves_loop d d0 tl (W' \ Sa) w = k) := by
          ext w; simp only [mem_filter, mem_sdiff]
          conv_lhs => unfold distributeReserves_loop; dsimp only
          by_cases hwS : w ∈ takeSubset W' (d a)
          · have hwS' : w ∈ Sa := hwS
            rw [ite_eq_left hwS]; exact iff_of_false (fun h => hka h.2.symm) (fun h => h.1.2 hwS')
          · have hwS' : w ∉ Sa := hwS
            rw [ite_eq_right hwS]
            exact ⟨fun ⟨hw, h⟩ => ⟨⟨hw, hwS'⟩, h⟩, fun ⟨⟨hw, _⟩, h⟩ => ⟨hw, h⟩⟩
        rw [heq, hφ'Card k hks]

lemma distributeReserves_fn_spec {W' : Finset (Fin n)} {A' : Finset (Fin r)} {d : Fin r → ℕ}
    (d0 : Fin r) (hsum : ∑ k ∈ A', d k = W'.card) :
    let φ := distributeReserves_fn W' A' d d0
    (∀ w ∈ W', φ w ∈ A') ∧
    ∀ k ∈ A', (W'.filter (fun w => φ w = k)).card = d k := by
  have hto : (A'.sort (· ≤ ·)).toFinset = A' := by
    ext x; simp
  have hsp := distributeReserves_loop_spec d d0 (A'.sort (· ≤ ·)) W' (A'.sort_nodup (· ≤ ·)) (hto.symm ▸ hsum)
  rw [hto] at hsp
  exact hsp

/-! ### 2. Computable reserve-backed equality lifter (`finishEqualReserve_fn`) -/

def finishEqualReserve_fn (V D W : Finset (Fin n)) (A : Finset (Fin r))
    (i0 : Fin r) (b : ℕ) (c : Fin n → Fin r)
    (recs : List (DelRec n)) (fRed : Fin n → Fin r) : Fin n → Fin r :=
  let U := V \ D
  let C0 := (colorClassOn U c i0) \ W
  let Lset := insert i0 (univ \ A)
  let f0 := liftChain_fn W b Lset recs fRed
  let Dom := D ∪ C0 ∪ W
  fun z => if z ∈ Dom then f0 z else c z

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 900000 in
lemma finishEqualReserve_fn_spec {V D Dcur Ccur W I : Finset (Fin n)} {A : Finset (Fin r)}
    {hB : (univ \ A).card = b} {S i0 : Fin r} {c : Fin n → Fin r}
    {Gcur : SimpleGraph (Fin n)} {q : ℕ} {recs : List (DelRec n)}
    (st : PhaseState G V A S b s c D)
    (hi0A : i0 ∈ A) (hWsub : W ⊆ V \ D)
    (hchain : DelChainValid W I b G Gcur D Dcur ((colorClassOn (V \ D) c i0) \ W) Ccur recs)
    (hq : q + recs.length = s)
    (fRed : Fin n → Fin r)
    (hfRedp : IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r fRed)
    (hfRedL : ∀ α ∈ insert i0 (univ \ A), (colorClassOn (Dcur ∪ Ccur ∪ W) fRed α).card = q)
    (hfRedOther : ∀ j ∈ A.erase i0,
      (colorClassOn (Dcur ∪ Ccur ∪ W) fRed j).card + ((colorClassOn (V \ D) c j) \ W).card = s ∧
      ∀ x ∈ colorClassOn (Dcur ∪ Ccur ∪ W) fRed j, ∀ y ∈ (colorClassOn (V \ D) c j) \ W, ¬ G.Adj x y) :
    IsEqualOn G V r (finishEqualReserve_fn V D W A i0 b c recs fRed) := by
  set U := V \ D
  set C0 := (colorClassOn U c i0) \ W
  set Lset := insert i0 (univ \ A)
  have hi0notB : i0 ∉ univ \ A := fun h => (mem_sdiff.mp h).2 hi0A
  have hLcard : Lset.card = b + 1 := by rw [card_insert_of_notMem hi0notB, hB]
  obtain ⟨_, hf0prop, hf0L, hf0notL⟩ := liftChain_fn_spec st.hb hLcard hchain fRed hfRedp
  set f0 := liftChain_fn W b Lset recs fRed
  set Dom := D ∪ C0 ∪ W
  unfold finishEqualReserve_fn
  dsimp only
  have hDomSubV : Dom ⊆ V := union_subset (union_subset st.sub (Subset.trans sdiff_subset (Subset.trans (filter_subset _ _) sdiff_subset)))
    (Subset.trans hWsub sdiff_subset)
  have hVdiffDom : V \ Dom = (U \ W) \ colorClassOn U c i0 := by
    ext x; simp only [Dom, U, C0, mem_sdiff, mem_union, colorClassOn, mem_filter]
    constructor
    · rintro ⟨hxV, hnot⟩
      have hxD : x ∉ D := fun h => hnot (Or.inl (Or.inl h))
      have hxW : x ∉ W := fun h => hnot (Or.inr h)
      refine ⟨⟨⟨hxV, hxD⟩, hxW⟩, fun h => hnot (Or.inl (Or.inr ⟨h, hxW⟩))⟩
    · rintro ⟨⟨⟨hxV, hxD⟩, hxW⟩, hnotC0⟩
      refine ⟨hxV, ?_⟩
      rintro ((h | ⟨h, _⟩) | h)
      · exact hxD h
      · exact hnotC0 h
      · exact hxW h
  have hcOutA : ∀ z ∈ V \ Dom, c z ∈ A.erase i0 := fun z hz => by
    rw [hVdiffDom] at hz
    obtain ⟨hzUW, hzNotC0⟩ := mem_sdiff.mp hz
    have hzU : z ∈ U := (mem_sdiff.mp hzUW).1
    exact mem_erase.mpr ⟨fun e => hzNotC0 (mem_filter.mpr ⟨hzU, e⟩), st.colA z hzU⟩
  have hcOutNotL : ∀ z ∈ V \ Dom, c z ∉ Lset := fun z hz hL => by
    have h1 := hcOutA z hz
    rcases mem_insert.mp hL with h2 | h2
    · exact (mem_erase.mp h1).1 h2
    · exact (mem_sdiff.mp h2).2 (mem_of_mem_erase h1)
  set F : Fin n → Fin r := fun z => if z ∈ Dom then f0 z else c z
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxD : x ∈ Dom <;> by_cases hyD : y ∈ Dom
    · simp only [F, ite_eq_left hxD, ite_eq_left hyD]; exact hf0prop x hxD y hyD hxy
    · simp only [F, ite_eq_left hxD, ite_eq_right hyD]
      intro e
      have hyOut : y ∈ V \ Dom := mem_sdiff.mpr ⟨hy, hyD⟩
      have hcyA : c y ∈ A.erase i0 := hcOutA y hyOut
      have hcyNotL : c y ∉ Lset := hcOutNotL y hyOut
      have hxIn : x ∈ colorClassOn (Dcur ∪ Ccur ∪ W) fRed (c y) := by
        rw [← hf0notL (c y) hcyNotL]; exact mem_filter.mpr ⟨hxD, e⟩
      rw [hVdiffDom] at hyOut
      have hyCore : y ∈ (colorClassOn U c (c y)) \ W :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hyOut).1).1, rfl⟩, (mem_sdiff.mp (mem_sdiff.mp hyOut).1).2⟩
      exact (hfRedOther (c y) hcyA).2 x hxIn y hyCore hxy
    · simp only [F, ite_eq_right hxD, ite_eq_left hyD]
      intro e
      have hxOut : x ∈ V \ Dom := mem_sdiff.mpr ⟨hx, hxD⟩
      have hcxA : c x ∈ A.erase i0 := hcOutA x hxOut
      have hcxNotL : c x ∉ Lset := hcOutNotL x hxOut
      have hyIn : y ∈ colorClassOn (Dcur ∪ Ccur ∪ W) fRed (c x) := by
        rw [← hf0notL (c x) hcxNotL]; exact mem_filter.mpr ⟨hyD, e.symm⟩
      rw [hVdiffDom] at hxOut
      have hxCore : x ∈ (colorClassOn U c (c x)) \ W :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hxOut).1).1, rfl⟩, (mem_sdiff.mp (mem_sdiff.mp hxOut).1).2⟩
      exact (hfRedOther (c x) hcxA).2 y hyIn x hxCore hxy.symm
    · simp only [F, ite_eq_right hxD, ite_eq_right hyD]
      have hxOut : x ∈ V \ Dom := mem_sdiff.mpr ⟨hx, hxD⟩
      have hyOut : y ∈ V \ Dom := mem_sdiff.mpr ⟨hy, hyD⟩
      rw [hVdiffDom] at hxOut hyOut
      exact st.proper x (mem_sdiff.mp (mem_sdiff.mp hxOut).1).1 y (mem_sdiff.mp (mem_sdiff.mp hyOut).1).1 hxy
  · have hcard : ∀ k : Fin r, (colorClassOn V F k).card = s := fun k => by
      by_cases hkL : k ∈ Lset
      · have heq : colorClassOn V F k = colorClassOn Dom f0 k := by
          ext z; simp only [colorClassOn, mem_filter, F]
          by_cases hzD : z ∈ Dom
          · simp [hzD, hDomSubV hzD]
          · rw [ite_eq_right hzD]; simp only [hzD, false_and, iff_false]
            rintro ⟨hzV, hcz⟩; exact hcOutNotL z (mem_sdiff.mpr ⟨hzV, hzD⟩) (hcz ▸ hkL)
        rw [heq, hf0L k hkL, hfRedL k hkL, hq]
      · have hkA : k ∈ A.erase i0 := mem_erase.mpr
          ⟨fun e => hkL (e ▸ mem_insert_self i0 _), by
            by_contra hnotA; exact hkL (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ k, hnotA⟩))⟩
        have heq : colorClassOn V F k = colorClassOn Dom f0 k ∪ ((colorClassOn U c k) \ W) := by
          ext z; simp only [colorClassOn, mem_filter, mem_union, mem_sdiff, F]
          by_cases hzD : z ∈ Dom
          · rw [ite_eq_left hzD]
            have hnotCore : ¬ ((z ∈ U ∧ c z = k) ∧ z ∉ W) := by
              rintro ⟨⟨hzU, hcz⟩, hzW⟩
              rcases mem_union.mp hzD with hzDC | hzW'
              · rcases mem_union.mp hzDC with hzD' | hzC0
                · exact (mem_sdiff.mp hzU).2 hzD'
                · exact (mem_erase.mp hkA).1 (hcz.symm.trans (mem_filter.mp (mem_sdiff.mp hzC0).1).2)
              · exact hzW hzW'
            exact ⟨fun ⟨_, hfz⟩ => Or.inl ⟨hzD, hfz⟩, fun h => h.elim (fun ⟨_, hfz⟩ => ⟨hDomSubV hzD, hfz⟩) (fun h => (hnotCore h).elim)⟩
          · rw [ite_eq_right hzD]
            constructor
            · rintro ⟨hzV, hcz⟩
              have hzOut : z ∈ V \ Dom := mem_sdiff.mpr ⟨hzV, hzD⟩
              rw [hVdiffDom] at hzOut
              exact Or.inr ⟨⟨(mem_sdiff.mp (mem_sdiff.mp hzOut).1).1, hcz⟩, (mem_sdiff.mp (mem_sdiff.mp hzOut).1).2⟩
            · rintro (⟨h, _⟩ | ⟨⟨hzU, hcz⟩, _⟩)
              · exact (hzD h).elim
              · exact ⟨sdiff_subset hzU, hcz⟩
        have hdisj : Disjoint (colorClassOn Dom f0 k) ((colorClassOn U c k) \ W) := by
          refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
          have hzD : z ∈ Dom := (mem_filter.mp hz1).1
          obtain ⟨hzCk, hzNotW⟩ := mem_sdiff.mp hz2
          rcases mem_union.mp hzD with hDC | hW
          · rcases mem_union.mp hDC with h | h
            · exact (mem_sdiff.mp (mem_filter.mp hzCk).1).2 h
            · exact (mem_erase.mp hkA).1 ((mem_filter.mp hzCk).2.symm.trans (mem_filter.mp (mem_sdiff.mp h).1).2)
          · exact hzNotW hW
        rw [heq, card_union_of_disjoint hdisj, hf0notL k hkL]
        exact (hfRedOther k hkA).1
    intro i j; rw [hcard i, hcard j]

/-! ### 3. Computable Section 9.5 Main Solver (`solveBoundary_fn`) -/

def findIexit (I W : Finset (Fin n)) (A : Finset (Fin r))
    (core : Fin r → Finset (Fin n)) (p : Fin r → ℕ) : Option (Fin n × Fin r) :=
  (I.sort (· ≤ ·)).findSome? fun y =>
    (A.sort (· ≤ ·)).findSome? fun i =>
      if (∀ u ∈ core i, ¬ G.Adj y u) ∧ p i - 1 ≤ (W.filter (fun w => ¬ G.Adj y w)).card then
        some (y, i)
      else none

lemma findIexit_spec (I W : Finset (Fin n)) (A : Finset (Fin r))
    (core : Fin r → Finset (Fin n)) (p : Fin r → ℕ) :
    match findIexit G I W A core p with
    | some (y, i) =>
      y ∈ I ∧ i ∈ A ∧ (∀ u ∈ core i, ¬ G.Adj y u) ∧
      p i - 1 ≤ (W.filter (fun w => ¬ G.Adj y w)).card
    | none =>
      ∀ y ∈ I, ∀ i ∈ A, (∀ u ∈ core i, ¬ G.Adj y u) →
        (W.filter (fun w => ¬ G.Adj y w)).card < p i - 1 := by
  unfold findIexit
  cases h : (I.sort (· ≤ ·)).findSome? fun y =>
      (A.sort (· ≤ ·)).findSome? fun i =>
        if (∀ u ∈ core i, ¬ G.Adj y u) ∧ p i - 1 ≤ (W.filter (fun w => ¬ G.Adj y w)).card then
          some (y, i)
        else none with
  | some yi =>
    rcases yi with ⟨y, i⟩
    obtain ⟨y', hy'Mem, hy'Res⟩ := List.exists_of_findSome?_eq_some h
    have hy'I : y' ∈ I := (Finset.mem_sort (· ≤ ·)).mp hy'Mem
    obtain ⟨i', hi'Mem, hi'Res⟩ := List.exists_of_findSome?_eq_some hy'Res
    have hi'A : i' ∈ A := (Finset.mem_sort (· ≤ ·)).mp hi'Mem
    split_ifs at hi'Res with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hi'Res
    obtain ⟨rfl, rfl⟩ := hi'Res
    exact ⟨hy'I, hi'A, hcond.1, hcond.2⟩
  | none =>
    intro y hyI i hiA hymiss
    by_contra hge
    have hge' : p i - 1 ≤ (W.filter (fun w => ¬ G.Adj y w)).card := by omega
    have h1 := List.findSome?_eq_none_iff.mp h y ((Finset.mem_sort (· ≤ ·)).mpr hyI)
    have h2 := List.findSome?_eq_none_iff.mp h1 i ((Finset.mem_sort (· ≤ ·)).mpr hiA)
    rw [ite_eq_left ⟨hymiss, hge'⟩] at h2
    cases h2

/-- Computable Section 9.5 (`sec:fdbound`) solver: returns `(ex, ot)` where `ex.Valid G V A s`
and `OracleTreeOk b D.card s ot`. -/
def solveBoundary_fn (V D : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S : Fin r) (c : Fin n → Fin r) (hb : 2 ≤ b)
    (oracle : 3 ≤ b → DivOracle n b) :
    PhaseExit n r × Option FixedSchedule.CallTree :=
  let U := V \ D
  let W := U.filter (fun x => degIn G D x = r)
  if (W ∩ colorClassOn U c S).card = 0 then
    match ((A.erase S).sort (· ≤ ·)).head? with
    | none => (PhaseExit.equal c, none)
    | some k0 =>
      match ((W ∩ colorClassOn U c k0).sort (· ≤ ·)).head? with
      | none => (PhaseExit.equal c, none)
      | some w0 =>
        let c' : Fin n → Fin r := Function.update c w0 S
        match CompUtil.findFinset D (fun y => ∀ u ∈ colorClassOn U c' k0, ¬ G.Adj y u) with
        | some y =>
          let bal := balanceDel_of_local_fn G D b s hb y oracle
          let c2 : Fin n → Fin r := Function.update c' y k0
          (PhaseExit.equal (mergeColor (D.erase y) A hB c2 bal.1), bal.2)
        | none =>
          let t' : Tree r := ⟨fun _ => k0, fun k => if k = k0 then 0 else 1⟩
          match localTestOnTerminal_fn G (s := s) V D A hB k0 S t' c' hb oracle with
          | some res => res
          | none => (PhaseExit.equal c, none)
  else
    let core : Fin r → Finset (Fin n) := fun k => (colorClassOn U c k) \ W
    let p : Fin r → ℕ := fun k => s - (core k).card
    let I := D.filter (fun y => ∃ i ∈ A, ∀ u ∈ core i, ¬ G.Adj y u)
    match findIexit G I W A core p with
    | some (y, i) =>
      let Wi := takeSubset (W.filter (fun w => ¬ G.Adj y w)) (p i - 1)
      let φ := distributeReserves_fn (W \ Wi) (A.erase i) p S
      let bal := balanceDel_of_local_fn G D b s hb y oracle
      let fRed : Fin n → Fin r := fun z =>
        if z ∈ D.erase y then inaccEmb A hB (bal.1 z)
        else if z ∈ W \ Wi then φ z
        else i
      (PhaseExit.equal (finishEqualReserve_fn V D W A i b c [] fRed), bal.2)
    | none =>
      let C0 := core S
      let M := C0.filter (fun x => b + 2 ≤ degIn G D x)
      match runLocalEngine_fn G D C0 M W I b s hb oracle with
      | .miss Gcur decCur Dcur _ _ recs v g ot =>
        letI : DecidableRel Gcur.Adj := decCur
        let W0 := takeSubset (W.filter (fun w => ¬ Gcur.Adj v w)) (p S - 1)
        let φ := distributeReserves_fn (W \ W0) (A.erase S) p S
        let fRed : Fin n → Fin r := fun z =>
          if z ∈ Dcur.erase v then inaccEmb A hB (g z)
          else if z ∈ W \ W0 then φ z
          else S
        (PhaseExit.equal (finishEqualReserve_fn V D W A S b c recs fRed), ot)
      | .markSolo Gcur decCur Dcur _ _ recs v m g ot =>
        letI : DecidableRel Gcur.Adj := decCur
        match CompUtil.findFinset (A.erase S) (fun j0 => ∀ u ∈ core j0, ¬ G.Adj m u) with
        | none => (PhaseExit.equal c, none)
        | some j0 =>
          let W0 := takeSubset (W.filter (fun w => ¬ Gcur.Adj v w)) (p S)
          let d' : Fin r → ℕ := fun k => if k = j0 then p k - 1 else p k
          let φ := distributeReserves_fn (W \ W0) (A.erase S) d' S
          let fRed : Fin n → Fin r := fun z =>
            if z = m then j0
            else if z ∈ Dcur.erase v then inaccEmb A hB (g z)
            else if z ∈ W \ W0 then φ z
            else S
          (PhaseExit.equal (finishEqualReserve_fn V D W A S b c recs fRed), ot)
      | .twoSoloReplace Gcur decCur Dcur _ _ recs v w c0 g' ot =>
        letI : DecidableRel Gcur.Adj := decCur
        let D'' := insert c0 ((Dcur.erase v).erase w)
        let W0 := takeSubset (W.filter (fun u => ¬ Gcur.Adj v u ∧ ¬ Gcur.Adj w u)) (p S - 1)
        let φ := distributeReserves_fn (W \ W0) (A.erase S) p S
        let fRed : Fin n → Fin r := fun z =>
          if z ∈ D'' then inaccEmb A hB (g' z)
          else if z ∈ W \ W0 then φ z
          else S
        (PhaseExit.equal (finishEqualReserve_fn V D W A S b c recs fRed), ot)
      | .twoSoloSame Gcur decCur Dcur _ _ recs v w c0 g j ot =>
        letI : DecidableRel Gcur.Adj := decCur
        match ((A.erase S).sort (· ≤ ·)).head? with
        | none => (PhaseExit.equal c, none)
        | some j0 =>
          let W0 := takeSubset (W.filter (fun u => ¬ Gcur.Adj v u)) (p S)
          let d' : Fin r → ℕ := fun k => if k = j0 then p k - 1 else p k
          let φ := distributeReserves_fn (W \ W0) (A.erase S) d' S
          let L' := inaccEmb A hB j
          let Lset := insert S (univ \ A)
          let f1 : Fin n → Fin r := fun z =>
            if z = c0 then L'
            else if z ∈ Dcur.erase v then inaccEmb A hB (g z)
            else if z ∈ W \ W0 then φ z
            else S
          let f2 : Fin n → Fin r := Function.update f1 w S
          let f1₀ := (commonLiftChain_fn W b Lset w recs f1 f2).1
          let Dom := D ∪ C0 ∪ W
          let F1 : Fin n → Fin r := fun z => if z ∈ Dom then f1₀ z else c z
          (PhaseExit.wider F1 j0 L', ot)
      | .exhausted _ _ _ _ _ _ => (PhaseExit.equal c, none)

set_option maxHeartbeats 3200000 in
/-- Specification of `solveBoundary_fn` (Section 9.5 `sec:fdbound`):
always returns `(ex, ot)` with `ex.Valid G V A s` and `OracleTreeOk b D.card s ot`. -/
theorem solveBoundary_fn_spec {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S : Fin r} {c : Fin n → Fin r}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (hAeq : A.card = b + 1) (hNoBic : NoBiclique G V r)
    (hFullPress : ∀ X ∈ A.erase S,
      2 * b * (movable G (V \ D) c A X).card + 2 ≤ ∑ x ∈ movable G (V \ D) c A X, degIn G D x)
    (oracle : 3 ≤ b → DivOracle n b) :
    let res := solveBoundary_fn G (s := s) V D A hB S c st.hb oracle
    res.1.Valid G V A s ∧ OracleTreeOk b D.card s res.2 := by
  set U := V \ D
  have hr : r = 2 * b + 1 := by have := st.hAb; omega
  set W := U.filter (fun x => degIn G D x = r)
  have hWsub : W ⊆ U := filter_subset _ _
  have hWzero : ∀ w ∈ W, ∀ u ∈ U, ¬ G.Adj w u := fun w hw u hu hwu => by
    have hdw : degIn G D w = r := (mem_filter.mp hw).2
    have hsp : degIn G U w + degIn G D w = degIn G V w := degIn_sdiff G st.sub w
    have hdv : degIn G V w ≤ r := hd w (sdiff_subset (hWsub hw))
    have hpos : 1 ≤ degIn G U w := card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨hu, hwu⟩⟩
    omega
  have hWind : IsIndep G W := fun x hx y hy => hWzero x hx y (hWsub hy)
  -- Every full class `X ∈ A.erase S` has at least 2 reserves in `W`!
  have hFullW : ∀ X ∈ A.erase S, 2 ≤ (W ∩ colorClassOn U c X).card := fun X hX => by
    have hP := hFullPress X hX
    set M := movable G U c A X
    have hsplit : ∑ x ∈ M, degIn G D x ≤ 2 * b * M.card + (M ∩ W).card := by
      have h1 : ∑ x ∈ M, degIn G D x ≤ ∑ x ∈ M, (2 * b + if x ∈ W then 1 else 0) :=
        sum_le_sum fun x hx => by
          have hxU : x ∈ U := (mem_filter.mp (mem_filter.mp hx).1).1
          have hdx : degIn G D x ≤ r := (degIn_mono G st.sub x).trans (hd x (sdiff_subset hxU))
          by_cases hxW : x ∈ W
          · rw [ite_eq_left hxW]; omega
          · rw [ite_eq_right hxW]
            have hne : degIn G D x ≠ r := fun e => hxW (mem_filter.mpr ⟨hxU, e⟩)
            omega
      rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole] at h1
      have heq : M.filter (· ∈ W) = M ∩ W := by ext x; simp [mem_inter]
      rw [heq, Nat.mul_comm M.card (2 * b)] at h1; exact h1
    have hsub : M ∩ W ⊆ W ∩ colorClassOn U c X := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).1⟩
    have := card_le_card hsub; omega
  unfold solveBoundary_fn
  dsimp only
  -- Case 1: `(W ∩ colorClassOn U c S).card = 0` — move one reserve from some `k0 ∈ A.erase S` into `S`!
  by_cases hWS0 : (W ∩ colorClassOn U c S).card = 0
  · rw [ite_eq_left hWS0]
    have hErNe : (A.erase S).Nonempty := card_pos.mp (by rw [card_erase_of_mem st.hSA]; have := st.hb; omega)
    cases hk0hd : ((A.erase S).sort (· ≤ ·)).head? with
    | none =>
      exfalso
      obtain ⟨k1, hk1⟩ := hErNe
      cases hls : (A.erase S).sort (· ≤ ·) with
      | nil => have := (Finset.mem_sort (· ≤ ·)).mpr hk1; rw [hls] at this; simp at this
      | cons _ _ => rw [hls] at hk0hd; simp at hk0hd
    | some k0 =>
      dsimp only
      have hk0 : k0 ∈ A.erase S := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_head? hk0hd)
      cases hw0hd : ((W ∩ colorClassOn U c k0).sort (· ≤ ·)).head? with
      | none =>
        exfalso
        obtain ⟨w1, hw1⟩ := card_pos.mp (show 0 < (W ∩ colorClassOn U c k0).card by have := hFullW k0 hk0; omega)
        cases hls : (W ∩ colorClassOn U c k0).sort (· ≤ ·) with
        | nil => have := (Finset.mem_sort (· ≤ ·)).mpr hw1; rw [hls] at this; simp at this
        | cons _ _ => rw [hls] at hw0hd; simp at hw0hd
      | some w0 =>
        dsimp only
        have hw0 : w0 ∈ W ∩ colorClassOn U c k0 := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_head? hw0hd)
        have hw0W : w0 ∈ W := (mem_inter.mp hw0).1
        have hw0k0 : w0 ∈ colorClassOn U c k0 := (mem_inter.mp hw0).2
        have hw0U : w0 ∈ U := hWsub hw0W
        have hk0NeS : k0 ≠ S := (mem_erase.mp hk0).1
        have hk0A : k0 ∈ A := mem_of_mem_erase hk0
        let c' : Fin n → Fin r := Function.update c w0 S
        have hc'prop : IsProperOn G U r c' := by
          intro x hx y hy hxy
          by_cases hx0 : x = w0
          · subst x; exact (hWzero w0 hw0W y hy hxy).elim
          · by_cases hy0 : y = w0
            · subst y; exact (hWzero w0 hw0W x hx hxy.symm).elim
            · simp only [c', Function.update_of_ne hx0, Function.update_of_ne hy0]
              exact st.proper x hx y hy hxy
        have hc'A : ∀ x ∈ U, c' x ∈ A := fun x hx => by
          by_cases hx0 : x = w0
          · subst x; simp [c', st.hSA]
          · simp [c', Function.update_of_ne hx0, st.colA x hx]
        have hc'S : colorClassOn U c' S = insert w0 (colorClassOn U c S) := by
          ext x; simp only [colorClassOn, mem_filter, mem_insert, c']
          by_cases hx0 : x = w0
          · subst x; simp [hw0U]
          · rw [Function.update_of_ne hx0]; simp [hx0]
        have hc'k0 : colorClassOn U c' k0 = (colorClassOn U c k0).erase w0 := by
          ext x; simp only [colorClassOn, mem_filter, mem_erase, c']
          by_cases hx0 : x = w0
          · subst x; simp [hk0NeS.symm]
          · rw [Function.update_of_ne hx0]; simp [hx0]
        have hc'other : ∀ k ∈ A, k ≠ S → k ≠ k0 → colorClassOn U c' k = colorClassOn U c k := fun k _ hkS hkk0 => by
          ext x; simp only [colorClassOn, mem_filter, c']
          by_cases hx0 : x = w0
          · subst x; simp [hkS.symm, (mem_filter.mp hw0k0).2, hkk0.symm]
          · rw [Function.update_of_ne hx0]
        have hw0NotS : w0 ∉ colorClassOn U c S := fun h => hk0NeS ((mem_filter.mp hw0k0).2.symm.trans (mem_filter.mp h).2)
        have hc'Scard : (colorClassOn U c' S).card = s := by
          rw [hc'S, card_insert_of_notMem hw0NotS]; have := st.short; omega
        have hc'k0card : (colorClassOn U c' k0).card + 1 = s := by
          rw [hc'k0, card_erase_of_mem hw0k0]
          have h1 : (colorClassOn U c k0).card = s := st.full k0 hk0
          have hpos : 1 ≤ (colorClassOn U c k0).card := card_pos.mpr ⟨w0, hw0k0⟩; omega
        cases hmiss : CompUtil.findFinset D (fun y => ∀ u ∈ colorClassOn U c' k0, ¬ G.Adj y u) with
        | some y =>
          dsimp only
          obtain ⟨hyD, hymiss⟩ := CompUtil.findFinset_some hmiss
          have hbal := balanceDel_of_local_fn_spec G st.hb st.dcard
            (fun z hz => st.deg_in_D G hd z hz) hStruct hyD oracle
          set bal := balanceDel_of_local_fn G D b s st.hb y oracle
          have hg : IsEqualOn G (D.erase y) b bal.1 := hbal.1
          set g := bal.1
          let c2 : Fin n → Fin r := Function.update c' y k0
          have hyNotU : y ∉ U := fun h => (mem_sdiff.mp h).2 hyD
          have hVdiff : V \ (D.erase y) = insert y U := by
            ext z; simp only [U, mem_sdiff, mem_insert, mem_erase]
            by_cases hzy : z = y
            · subst z; simp [st.sub hyD]
            · simp [hzy]
          have hc2prop : IsProperOn G (V \ (D.erase y)) r c2 := by
            rw [hVdiff]; intro x hx z hz hxz
            rcases mem_insert.mp hx with hxy' | hxU <;> rcases mem_insert.mp hz with hzy' | hzU
            · subst x; subst z; exact (G.loopless.irrefl _ hxz).elim
            · subst x; have hzy : z ≠ y := (G.ne_of_adj hxz).symm
              simp only [c2, Function.update_self, Function.update_of_ne hzy]
              exact fun e => hymiss z (mem_filter.mpr ⟨hzU, e.symm⟩) hxz
            · subst z; have hxy : x ≠ y := G.ne_of_adj hxz
              simp only [c2, Function.update_of_ne hxy, Function.update_self]
              exact fun e => hymiss x (mem_filter.mpr ⟨hxU, e⟩) hxz.symm
            · have hxy : x ≠ y := fun e => hyNotU (e ▸ hxU)
              have hzy : z ≠ y := fun e => hyNotU (e ▸ hzU)
              simp only [c2, Function.update_of_ne hxy, Function.update_of_ne hzy]
              exact hc'prop x hxU z hzU hxz
          have hc2A : ∀ z ∈ V \ (D.erase y), c2 z ∈ A := fun z hz => by
            rw [hVdiff] at hz
            rcases mem_insert.mp hz with rfl | hzU
            · simp [c2, hk0A]
            · have hzy : z ≠ y := fun e => hyNotU (e ▸ hzU)
              simp [c2, Function.update_of_ne hzy, hc'A z hzU]
          obtain ⟨hFp, hFA, hFB⟩ := mergeColor_spec G (Subset.trans (erase_subset _ _) st.sub) hc2A hc2prop hg.1
          have hDerc : (D.erase y).card = b * s := by rw [card_erase_of_mem hyD, st.dcard]; omega
          have hgCard : ∀ j : Fin b, (colorClassOn (D.erase y) g j).card = s :=
            equal_class_card G (by have := st.hb; omega) hDerc hg
          refine ⟨⟨hFp, ?_⟩, hbal.2⟩
          have hcard : ∀ k : Fin r, (colorClassOn V (mergeColor (D.erase y) A hB c2 g) k).card = s := fun k => by
            by_cases hkA : k ∈ A
            · rw [hFA k hkA, hVdiff]
              by_cases hkk0 : k = k0
              · subst k
                have heq : colorClassOn (insert y U) c2 k0 = insert y (colorClassOn U c' k0) := by
                  ext z; simp only [colorClassOn, mem_filter, mem_insert, c2]
                  by_cases hzy : z = y
                  · subst z; simp
                  · rw [Function.update_of_ne hzy]; simp [hzy]
                have hynot' : y ∉ colorClassOn U c' k0 := fun h => hyNotU (mem_filter.mp h).1
                rw [heq, card_insert_of_notMem hynot']; omega
              · have heq : colorClassOn (insert y U) c2 k = colorClassOn U c' k := by
                  ext z; simp only [colorClassOn, mem_filter, mem_insert, c2]
                  by_cases hzy : z = y
                  · subst z; simp [Ne.symm hkk0, hyNotU]
                  · rw [Function.update_of_ne hzy]; simp [hzy]
                rw [heq]
                by_cases hkS : k = S
                · subst k; exact hc'Scard
                · rw [hc'other k hkA hkS hkk0]; exact st.full k (mem_erase.mpr ⟨hkS, hkA⟩)
            · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB hkA
              rw [hFB j, hgCard j]
          intro i j; rw [hcard i, hcard j]
        | none =>
          dsimp only
          have hmiss' : ∀ y ∈ D, ∃ u ∈ colorClassOn U c' k0, G.Adj y u := fun y hy => by
            have hno := CompUtil.findFinset_none hmiss y hy; push Not at hno; exact hno
          have st' : PhaseState G V A k0 b s c' D := by
            refine ⟨st.sub, st.dcard, hk0A, st.hAb, st.hb, hc'A, hc'prop, hc'k0card, ?_, ?_⟩
            · intro k hk
              obtain ⟨hkk0, hkA⟩ := mem_erase.mp hk
              by_cases hkS : k = S
              · subst k; exact hc'Scard
              · rw [hc'other k hkA hkS hkk0]; exact st.full k (mem_erase.mpr ⟨hkS, hkA⟩)
            · intro y hyD k hkA
              by_cases hkk0 : k = k0
              · subst k; exact hmiss' y hyD
              · by_cases hkS : k = S
                · subst k; obtain ⟨x, hx, hyx⟩ := st.contacts y hyD S st.hSA
                  exact ⟨x, hc'S ▸ mem_insert_of_mem hx, hyx⟩
                · obtain ⟨x, hx, hyx⟩ := st.contacts y hyD k hkA
                  exact ⟨x, (hc'other k hkA hkS hkk0).symm ▸ hx, hyx⟩
          let t' : Tree r := ⟨fun _ => k0, fun k => if k = k0 then 0 else 1⟩
          have ht' : Valid A k0 (AccessTree.edge G U c') t' := by
            refine ⟨hk0A, fun k hk => ⟨hk0A, ?_, ?_⟩⟩
            · obtain ⟨hkk0, hkA⟩ := mem_erase.mp hk
              apply (AccessTree.edge_iff G U c' k k0).mpr
              by_cases hkS : k = S
              · subst k
                exact ⟨w0, hk0NeS.symm, hc'S ▸ mem_insert_self w0 _, fun u hu => hWzero w0 hw0W u (mem_filter.mp hu).1⟩
              · obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (W ∩ colorClassOn U c k).card by
                  have := hFullW k (mem_erase.mpr ⟨hkS, hkA⟩); omega)
                exact ⟨w, hkk0, (hc'other k hkA hkS hkk0).symm ▸ (mem_inter.mp hw).2,
                  fun u hu => hWzero w (mem_inter.mp hw).1 u (mem_filter.mp hu).1⟩
            · simp [t', (mem_erase.mp hk).1]
          have hSnotInt : S ∉ internal A k0 t' := by
            intro h; obtain ⟨z, _, hz⟩ := mem_image.mp h; exact hk0NeS hz
          have hAS : A ≠ {k0} := fun e => by have := st.hSA; rw [e] at this; exact hk0NeS (mem_singleton.mp this).symm
          have hlocS := localTestOnTerminal_fn_spec G (hB := hB) st' hd hStruct
            (Or.inr ⟨mem_erase.mpr ⟨hk0NeS.symm, st.hSA⟩, ht', hSnotInt⟩) oracle
          cases hlt : localTestOnTerminal_fn G (s := s) V D A hB k0 S t' c' st.hb oracle with
          | some res => rw [hlt] at hlocS; exact hlocS
          | none =>
            exfalso
            rw [hlt] at hlocS
            obtain ⟨hexh⟩ := hlocS
            rw [ite_eq_right hAS] at hexh
            have hP := (pressure_of_exhaust G st' hd (mem_erase.mpr ⟨hk0NeS.symm, st.hSA⟩) hexh).1
            set M' := movable G U c' A S
            have hsplit : ∑ x ∈ M', degIn G D x ≤ 2 * b * M'.card + (M' ∩ W).card := by
              have h1 : ∑ x ∈ M', degIn G D x ≤ ∑ x ∈ M', (2 * b + if x ∈ W then 1 else 0) :=
                sum_le_sum fun x hx => by
                  have hxU : x ∈ U := (mem_filter.mp (mem_filter.mp hx).1).1
                  have hdx : degIn G D x ≤ r := (degIn_mono G st.sub x).trans (hd x (sdiff_subset hxU))
                  by_cases hxW : x ∈ W
                  · rw [ite_eq_left hxW]; omega
                  · rw [ite_eq_right hxW]
                    have hne' : degIn G D x ≠ r := fun e => hxW (mem_filter.mpr ⟨hxU, e⟩)
                    omega
              rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole] at h1
              have heq : M'.filter (· ∈ W) = M' ∩ W := by ext x; simp [mem_inter]
              rw [heq, Nat.mul_comm M'.card (2 * b)] at h1; exact h1
            have hsub : M' ∩ W ⊆ {w0} := by
              intro x hx
              have hxS : x ∈ insert w0 (colorClassOn U c S) := hc'S ▸ (mem_filter.mp (mem_inter.mp hx).1).1
              rcases mem_insert.mp hxS with rfl | hxSold
              · exact mem_singleton_self x
              · have hmem : x ∈ W ∩ colorClassOn U c S := mem_inter.mpr ⟨(mem_inter.mp hx).2, hxSold⟩
                have h0 : W ∩ colorClassOn U c S = ∅ := card_eq_zero.mp hWS0
                rw [h0] at hmem; simp at hmem
            have hle1 : (M' ∩ W).card ≤ 1 := (card_le_card hsub).trans (by simp)
            omega
  · rw [ite_eq_right hWS0]
    -- Case 2: `1 ≤ (W ∩ colorClassOn U c S).card`, so EVERY class `k ∈ A` has demand `p k ≥ 2`!
    have hWSpos : 1 ≤ (W ∩ colorClassOn U c S).card := by omega
    let core : Fin r → Finset (Fin n) := fun k => (colorClassOn U c k) \ W
    let p : Fin r → ℕ := fun k => s - (core k).card
    have hcore_card : ∀ k ∈ A, (core k).card + (W ∩ colorClassOn U c k).card = (colorClassOn U c k).card := fun k _ => by
      have heq : W ∩ colorClassOn U c k = (colorClassOn U c k) ∩ W := inter_comm _ _
      rw [heq]; exact card_sdiff_add_card_inter _ _
    have hp_val : ∀ k ∈ A, p k = (W ∩ colorClassOn U c k).card + if k = S then 1 else 0 := fun k hkA => by
      change s - (core k).card = _
      have hc := hcore_card k hkA
      by_cases hkS : k = S
      · subst k; rw [ite_eq_left rfl]; have h1 : (colorClassOn U c S).card + 1 = s := st.short; omega
      · rw [ite_eq_right hkS, add_zero]; have h1 : (colorClassOn U c k).card = s := st.full k (mem_erase.mpr ⟨hkS, hkA⟩); omega
    have hp_ge2 : ∀ k ∈ A, 2 ≤ p k := fun k hkA => by
      rw [hp_val k hkA]
      by_cases hkS : k = S
      · subst k; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right hkS, add_zero]; exact hFullW k (mem_erase.mpr ⟨hkS, hkA⟩)
    have hp_add_core : ∀ k ∈ A, p k + (core k).card = s := fun k hkA => by
      change s - (core k).card + (core k).card = s
      have hc := hcore_card k hkA
      by_cases hkS : k = S
      · subst k; have h1 : (colorClassOn U c S).card + 1 = s := st.short; omega
      · have h1 : (colorClassOn U c k).card = s := st.full k (mem_erase.mpr ⟨hkS, hkA⟩); omega
    have hWsum : ∑ k ∈ A, p k = W.card + 1 := by
      have hfib : ∑ k ∈ A, (W ∩ colorClassOn U c k).card = W.card := by
        calc ∑ k ∈ A, (W ∩ colorClassOn U c k).card
            = ∑ k ∈ A, (W.filter (fun w => c w = k)).card := sum_congr rfl fun k _ => by
                congr 1; ext w; simp only [mem_inter, colorClassOn, mem_filter]
                exact ⟨fun ⟨hw, ⟨_, hcw⟩⟩ => ⟨hw, hcw⟩, fun ⟨hw, hcw⟩ => ⟨hw, ⟨hWsub hw, hcw⟩⟩⟩
          _ = (W.filter (fun w => c w ∈ A)).card := sum_card_fiberwise_eq_card_filter W A c
          _ = W.card := by
                congr 1; ext w; simp only [mem_filter]
                exact ⟨fun h => h.1, fun h => ⟨h, st.colA w (hWsub h)⟩⟩
      rw [sum_congr rfl fun k hk => hp_val k hk, sum_add_distrib, hfib,
        Finset.sum_ite_eq' A S (fun _ => 1), ite_eq_left st.hSA]
    -- Test payers `y ∈ D` missing some core `core i`!
    set I := D.filter (fun y => ∃ i ∈ A, ∀ u ∈ core i, ¬ G.Adj y u)
    have hfI := findIexit_spec G I W A core p
    cases hIe : findIexit G I W A core p with
    | some yi =>
      rcases yi with ⟨y, i⟩
      dsimp only; rw [hIe] at hfI
      obtain ⟨hyI, hiA, hymiss, hnonW⟩ := hfI
      have hyD : y ∈ D := (mem_filter.mp hyI).1
      set Wi := takeSubset (W.filter (fun w => ¬ G.Adj y w)) (p i - 1)
      have hWiSub : Wi ⊆ W.filter (fun w => ¬ G.Adj y w) := takeSubset_subset _ _
      have hWiCard : Wi.card = p i - 1 := takeSubset_card hnonW
      have hWiW : Wi ⊆ W := Subset.trans hWiSub (filter_subset _ _)
      have hsumRest : ∑ k ∈ A.erase i, p k = (W \ Wi).card := by
        have hsp := add_sum_erase A p hiA
        rw [card_sdiff_of_subset hWiW, hWiCard]; have := hp_ge2 i hiA; omega
      obtain ⟨hφA, hφCard⟩ := distributeReserves_fn_spec S hsumRest
      set φ := distributeReserves_fn (W \ Wi) (A.erase i) p S
      have hbal := balanceDel_of_local_fn_spec G st.hb st.dcard
        (fun z hz => st.deg_in_D G hd z hz) hStruct hyD oracle
      set bal := balanceDel_of_local_fn G D b s st.hb y oracle
      have hg : IsEqualOn G (D.erase y) b bal.1 := hbal.1
      set g := bal.1
      set fRed : Fin n → Fin r := fun z =>
        if z ∈ D.erase y then inaccEmb A hB (g z)
        else if z ∈ W \ Wi then φ z
        else i
      have hDerc : (D.erase y).card = b * s := by rw [card_erase_of_mem hyD, st.dcard]; omega
      have hgCard : ∀ j : Fin b, (colorClassOn (D.erase y) g j).card = s :=
        equal_class_card G (by have := st.hb; omega) hDerc hg
      have hDisjDW : Disjoint D W := Finset.disjoint_left.mpr fun z hzD hzW => (mem_sdiff.mp (hWsub hzW)).2 hzD
      have hDisjDC0 : Disjoint D (core i) := Finset.disjoint_left.mpr fun z hzD hzC =>
        (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hzC).1).1).2 hzD
      have hDisjC0W : Disjoint (core i) W := disjoint_sdiff_self_left
      have hCoreInd : IsIndep G (core i) := fun x hx z hz hxz =>
        st.proper x (mem_filter.mp (mem_sdiff.mp hx).1).1 z (mem_filter.mp (mem_sdiff.mp hz).1).1 hxz
          ((mem_filter.mp (mem_sdiff.mp hx).1).2.trans (mem_filter.mp (mem_sdiff.mp hz).1).2.symm)
      have hφNotL : ∀ z ∈ W \ Wi, φ z ∉ insert i (univ \ A) := fun z hz hL => by
        have h1 := hφA z hz
        rcases mem_insert.mp hL with h2 | h2
        · exact (mem_erase.mp h1).1 h2
        · exact (mem_sdiff.mp h2).2 (mem_of_mem_erase h1)
      have hfRedp : IsProperOn G (D ∪ core i ∪ W) r fRed := by
        intro x hx z hz hxz
        by_cases hxEr : x ∈ D.erase y <;> by_cases hzEr : z ∈ D.erase y
        · simp only [fRed, ite_eq_left hxEr, ite_eq_left hzEr]
          exact fun e => hg.1 x hxEr z hzEr hxz ((inaccEmb A hB).injective e)
        · simp only [fRed, ite_eq_left hxEr, ite_eq_right hzEr]
          by_cases hzW : z ∈ W \ Wi
          · rw [ite_eq_left hzW]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ mem_of_mem_erase (hφA z hzW))
          · rw [ite_eq_right hzW]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ hiA)
        · simp only [fRed, ite_eq_right hxEr, ite_eq_left hzEr]
          by_cases hxW : x ∈ W \ Wi
          · rw [ite_eq_left hxW]; exact fun e => inaccEmb_not_mem A hB (g z) (e.symm ▸ mem_of_mem_erase (hφA x hxW))
          · rw [ite_eq_right hxW]; exact fun e => inaccEmb_not_mem A hB (g z) (e.symm ▸ hiA)
        · simp only [fRed, ite_eq_right hxEr, ite_eq_right hzEr]
          by_cases hxW : x ∈ W \ Wi <;> by_cases hzW : z ∈ W \ Wi
          · exact (hWind x (sdiff_subset hxW) z (sdiff_subset hzW) hxz).elim
          · rw [ite_eq_left hxW, ite_eq_right hzW]; exact (mem_erase.mp (hφA x hxW)).1
          · rw [ite_eq_right hxW, ite_eq_left hzW]; exact (mem_erase.mp (hφA z hzW)).1.symm
          · rw [ite_eq_right hxW, ite_eq_right hzW]
            have hxIn : x = y ∨ x ∈ core i ∨ x ∈ Wi := by
              rcases mem_union.mp hx with hU12 | h
              · rcases mem_union.mp hU12 with h | h
                · left; by_contra hne; exact hxEr (mem_erase.mpr ⟨hne, h⟩)
                · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by by_contra hnot; exact hxW (mem_sdiff.mpr ⟨h, hnot⟩)))
            have hzIn : z = y ∨ z ∈ core i ∨ z ∈ Wi := by
              rcases mem_union.mp hz with hU12 | h
              · rcases mem_union.mp hU12 with h | h
                · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, h⟩)
                · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by by_contra hnot; exact hzW (mem_sdiff.mpr ⟨h, hnot⟩)))
            rcases hxIn with rfl | hxC | hxWi <;> rcases hzIn with rfl | hzC | hzWi
            · exact (G.loopless.irrefl _ hxz).elim
            · exact (hymiss z hzC hxz).elim
            · exact ((mem_filter.mp (hWiSub hzWi)).2 hxz).elim
            · exact (hymiss x hxC hxz.symm).elim
            · exact (hCoreInd x hxC z hzC hxz).elim
            · exact (hWzero z (hWiW hzWi) x (mem_filter.mp (mem_sdiff.mp hxC).1).1 hxz.symm).elim
            · exact ((mem_filter.mp (hWiSub hxWi)).2 hxz.symm).elim
            · exact (hWzero x (hWiW hxWi) z (mem_filter.mp (mem_sdiff.mp hzC).1).1 hxz).elim
            · exact (hWind x (hWiW hxWi) z (hWiW hzWi) hxz).elim
      have hnil : DelChainValid W I b G G D D (core i) (core i) [] := ⟨rfl, rfl, rfl⟩
      refine ⟨?_, hbal.2⟩
      refine finishEqualReserve_fn_spec G (hB := hB) st hiA hWsub (q := s) hnil (by simp) fRed hfRedp ?_ ?_
      · intro α hα
        rcases mem_insert.mp hα with hαi | hαB
        · subst α
          have heq : colorClassOn (D ∪ core i ∪ W) fRed i = insert y (core i ∪ Wi) := by
            ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, fRed]
            by_cases hzEr : z ∈ D.erase y
            · rw [ite_eq_left hzEr]
              refine iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ hiA)) ?_
              rintro (rfl | hzC | hzWi)
              · exact (mem_erase.mp hzEr).1 rfl
              · exact Finset.disjoint_left.mp hDisjDC0 (mem_of_mem_erase hzEr) hzC
              · exact Finset.disjoint_left.mp hDisjDW (mem_of_mem_erase hzEr) (hWiW hzWi)
            · rw [ite_eq_right hzEr]
              by_cases hzW : z ∈ W \ Wi
              · rw [ite_eq_left hzW]
                refine iff_of_false (fun h => (mem_erase.mp (hφA z hzW)).1 h.2) ?_
                rintro (rfl | hzC | hzWi)
                · exact Finset.disjoint_left.mp hDisjDW hyD (sdiff_subset hzW)
                · exact Finset.disjoint_left.mp hDisjC0W hzC (sdiff_subset hzW)
                · exact (mem_sdiff.mp hzW).2 hzWi
              · rw [ite_eq_right hzW]; simp only [and_true]
                constructor
                · rintro ((hzD | hzC) | hzW')
                  · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, hzD⟩)
                  · exact Or.inr (Or.inl hzC)
                  · exact Or.inr (Or.inr (by by_contra hnot; exact hzW (mem_sdiff.mpr ⟨hzW', hnot⟩)))
                · rintro (rfl | hzC | hzWi)
                  · exact Or.inl (Or.inl hyD)
                  · exact Or.inl (Or.inr hzC)
                  · exact Or.inr (hWiW hzWi)
          have hynot : y ∉ core i ∪ Wi := fun h => (mem_union.mp h).elim
            (Finset.disjoint_left.mp hDisjDC0 hyD) (fun hw => Finset.disjoint_left.mp hDisjDW hyD (hWiW hw))
          rw [heq, card_insert_of_notMem hynot, card_union_of_disjoint (Disjoint.mono_right hWiW hDisjC0W), hWiCard]
          have hpc := hp_add_core i hiA
          have := hp_ge2 i hiA; omega
        · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB (mem_sdiff.mp hαB).2
          have heq : colorClassOn (D ∪ core i ∪ W) fRed (inaccEmb A hB j) = colorClassOn (D.erase y) g j := by
            ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
            by_cases hzEr : z ∈ D.erase y
            · rw [ite_eq_left hzEr]
              exact ⟨fun h => ⟨hzEr, (inaccEmb A hB).injective h.2⟩,
                fun h => ⟨Or.inl (Or.inl (mem_of_mem_erase hzEr)), congrArg (inaccEmb A hB) h.2⟩⟩
            · rw [ite_eq_right hzEr]
              by_cases hzW : z ∈ W \ Wi
              · rw [ite_eq_left hzW]
                exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ mem_of_mem_erase (hφA z hzW)))
                  (fun h => hzEr h.1)
              · rw [ite_eq_right hzW]
                exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ hiA)) (fun h => hzEr h.1)
          rw [heq, hgCard j]
      · intro j hj
        have hEqClass : colorClassOn (D ∪ core i ∪ W) fRed j = (W \ Wi).filter (fun w => φ w = j) := by
          ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
          by_cases hzEr : z ∈ D.erase y
          · rw [ite_eq_left hzEr]
            exact iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ mem_of_mem_erase hj))
              (fun h => Finset.disjoint_left.mp hDisjDW (mem_of_mem_erase hzEr) (sdiff_subset h.1))
          · rw [ite_eq_right hzEr]
            by_cases hzW : z ∈ W \ Wi
            · rw [ite_eq_left hzW]; exact ⟨fun h => ⟨hzW, h.2⟩, fun h => ⟨Or.inr (sdiff_subset hzW), h.2⟩⟩
            · rw [ite_eq_right hzW]
              exact iff_of_false (fun h => (mem_erase.mp hj).1 h.2.symm) (fun h => hzW h.1)
        refine ⟨?_, fun x hx z hz => hWzero x (sdiff_subset (mem_filter.mp (hEqClass ▸ hx)).1)
          z (mem_filter.mp (mem_sdiff.mp hz).1).1⟩
        rw [hEqClass, hφCard j hj]
        exact hp_add_core j (mem_of_mem_erase hj)
    | none =>
      dsimp only; rw [hIe] at hfI
      have hIexit : ∀ y ∈ I, ∀ i ∈ A, (∀ u ∈ core i, ¬ G.Adj y u) → ¬ p i - 1 ≤ (W.filter (fun w => ¬ G.Adj y w)).card :=
        fun y hy i hi hm => Nat.not_le.mpr (hfI y hy i hi hm)
      have hIprops : ∀ y ∈ I, degIn G D y = 0 ∧ (∀ k ∈ A, ∀ u ∈ core k, ¬ G.Adj y u) ∧ (∀ k ∈ A, p k = 2) ∧ W.card = r ∧
          (∀ w ∈ W, G.Adj y w) := fun y hyI => by
        obtain ⟨hyD, i, hiA, hymiss⟩ := mem_filter.mp hyI
        have hnonW : (W.filter (fun w => ¬ G.Adj y w)).card ≤ p i - 2 := by
          have := hIexit y hyI i hiA hymiss; have := hp_ge2 i hiA; omega
        have hdegW_ge : 1 + ∑ k ∈ A.erase i, p k ≤ degIn G W y := by
          have hsp : (W.filter (G.Adj y)).card + (W.filter (fun w => ¬ G.Adj y w)).card = W.card :=
            card_filter_add_card_filter_not _
          have h1 := add_sum_erase A p hiA
          have hdegW_eq : degIn G W y = (W.filter (G.Adj y)).card := rfl
          have := hp_ge2 i hiA; omega
        have hsum_ge : 2 * b ≤ ∑ k ∈ A.erase i, p k := by
          calc 2 * b = (A.erase i).card * 2 := by rw [card_erase_of_mem hiA, hAeq]; omega
            _ = ∑ _k ∈ A.erase i, 2 := by simp
            _ ≤ ∑ k ∈ A.erase i, p k := sum_le_sum fun k hk => hp_ge2 k (mem_of_mem_erase hk)
        have hdegV : degIn G V y ≤ r := hd y (st.sub hyD)
        have hdegU : degIn G U y + degIn G D y = degIn G V y := degIn_sdiff G st.sub y
        have hdegWle : degIn G W y ≤ degIn G U y := degIn_mono G hWsub y
        have hdegD0 : degIn G D y = 0 := by omega
        have hdegWeq : degIn G W y = r := by omega
        have hUeqW : degIn G U y = degIn G W y := by omega
        -- `y` has 0 neighbors in `U \ W`, so `y` misses ALL cores `core k`!
        have hymissAll : ∀ k ∈ A, ∀ u ∈ core k, ¬ G.Adj y u := fun k _ u hu hyu => by
          have hsp : degIn G (U \ W) y + degIn G W y = degIn G U y := degIn_sdiff G hWsub y
          have hpos : 1 ≤ degIn G (U \ W) y := card_pos.mpr ⟨u, (mem_nbrsIn G).mpr
            ⟨mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hu).1).1, (mem_sdiff.mp hu).2⟩, hyu⟩⟩
          omega
        have hpRest2 : ∀ k ∈ A.erase i, p k = 2 := fun k hk => by
          by_contra hne
          have hge3 : 3 ≤ p k := by have := hp_ge2 k (mem_of_mem_erase hk); omega
          have hgt : 2 * b + 1 ≤ ∑ j ∈ A.erase i, p j := by
            rw [← add_sum_erase (A.erase i) p hk]
            have hrest : 2 * (b - 1) ≤ ∑ j ∈ (A.erase i).erase k, p j := by
              calc 2 * (b - 1) = ((A.erase i).erase k).card * 2 := by
                    rw [card_erase_of_mem hk, card_erase_of_mem hiA, hAeq]; omega
                _ = ∑ _j ∈ (A.erase i).erase k, 2 := by simp
                _ ≤ ∑ j ∈ (A.erase i).erase k, p j :=
                    sum_le_sum fun j hj => hp_ge2 j (mem_of_mem_erase (mem_of_mem_erase hj))
            have := st.hb; omega
          omega
        -- Pick another `i' ∈ A.erase i` to get `p i = 2` as well!
        have hErNe : (A.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hiA, hAeq]; have := st.hb; omega)
        obtain ⟨i', hi'⟩ := hErNe
        have hnonW' : (W.filter (fun w => ¬ G.Adj y w)).card ≤ p i' - 2 := by
          have := hIexit y hyI i' (mem_of_mem_erase hi') (hymissAll i' (mem_of_mem_erase hi'))
          have := hp_ge2 i' (mem_of_mem_erase hi'); omega
        have hp_i' : p i' = 2 := hpRest2 i' hi'
        have hW0non : (W.filter (fun w => ¬ G.Adj y w)).card = 0 := by omega
        have hWcard : W.card = r := by
          have hsp := card_filter_add_card_filter_not (s := W) (p := G.Adj y)
          have hdegW_eq : degIn G W y = (W.filter (G.Adj y)).card := rfl
          omega
        have hpAll2 : ∀ k ∈ A, p k = 2 := fun k hk => by
          by_cases hki : k = i
          · subst k
            have h1 := add_sum_erase A p hiA
            have hsumEq : ∑ j ∈ A.erase i, p j = 2 * b := by
              calc ∑ j ∈ A.erase i, p j = ∑ _j ∈ A.erase i, 2 := sum_congr rfl fun j hj => hpRest2 j hj
                _ = (A.erase i).card * 2 := by simp
                _ = 2 * b := by rw [card_erase_of_mem hiA, hAeq]; omega
            omega
          · exact hpRest2 k (mem_erase.mpr ⟨hki, hk⟩)
        have hWall : ∀ w ∈ W, G.Adj y w := fun w hw => by
          by_contra hno
          have hpos : 0 < (W.filter (fun u => ¬ G.Adj y u)).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hno⟩⟩
          omega
        exact ⟨hdegD0, hymissAll, hpAll2, hWcard, hWall⟩
      -- Now run `runLocalEngine_exists` on `C0 := core S`, `M := C0.filter (b + 2 ≤ degIn G D ·)`!
      set C0 := core S
      set M := C0.filter (fun x => b + 2 ≤ degIn G D x)
      have hDisjDW : Disjoint D W := Finset.disjoint_left.mpr fun z hzD hzW => (mem_sdiff.mp (hWsub hzW)).2 hzD
      have hDisjDC0 : Disjoint D C0 := Finset.disjoint_left.mpr fun z hzD hzC =>
        (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hzC).1).1).2 hzD
      have hDisjC0W : Disjoint C0 W := disjoint_sdiff_self_left
      have hC0ind : IsIndep G C0 := fun x hx y hy hxy =>
        st.proper x (mem_filter.mp (mem_sdiff.mp hx).1).1 y (mem_filter.mp (mem_sdiff.mp hy).1).1 hxy
          ((mem_filter.mp (mem_sdiff.mp hx).1).2.trans (mem_filter.mp (mem_sdiff.mp hy).1).2.symm)
      have hCWno : ∀ x ∈ C0, ∀ w ∈ W, ¬ G.Adj x w := fun x hx w hw hxw =>
        hWzero w hw x (mem_filter.mp (mem_sdiff.mp hx).1).1 hxw.symm
      have hTot : ∀ y ∈ D \ I, degIn G D y + degIn G C0 y + degIn G W y ≤ b + 1 := fun y hy => by
        obtain ⟨hyD, hyNotI⟩ := mem_sdiff.mp hy
        have hhit : ∀ k ∈ A.erase S, ∃ u ∈ core k, G.Adj y u := fun k hk => by
          by_contra hno; push Not at hno
          exact hyNotI (mem_filter.mpr ⟨hyD, k, mem_of_mem_erase hk, hno⟩)
        have hrest : b ≤ ∑ k ∈ A.erase S, degIn G (core k) y := by
          calc b = (A.erase S).card := by rw [card_erase_of_mem st.hSA, hAeq]; omega
            _ = ∑ _k ∈ A.erase S, 1 := by simp
            _ ≤ ∑ k ∈ A.erase S, degIn G (core k) y := sum_le_sum fun k hk => by
                obtain ⟨u, hu, hyu⟩ := hhit k hk
                exact card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨hu, hyu⟩⟩
        have hUsplit : degIn G (U \ W) y + degIn G W y = degIn G U y := degIn_sdiff G hWsub y
        have hfib : degIn G (U \ W) y = ∑ k ∈ A, degIn G (core k) y := by
          unfold degIn
          have heq : nbrsIn G (U \ W) y = (nbrsIn G (U \ W) y).filter (fun u => c u ∈ A) := by
            ext u; simp only [mem_filter, mem_nbrsIn]
            exact ⟨fun h => ⟨h, st.colA u (sdiff_subset h.1)⟩, fun h => h.1⟩
          rw [heq, ← sum_card_fiberwise_eq_card_filter (s := nbrsIn G (U \ W) y) (t := A) (g := c)]
          refine sum_congr rfl fun k _ => ?_
          congr 1; ext u; simp [core, colorClassOn, mem_nbrsIn, mem_sdiff]; tauto
        have hspA : degIn G C0 y + ∑ k ∈ A.erase S, degIn G (core k) y = ∑ k ∈ A, degIn G (core k) y :=
          add_sum_erase A (fun k => degIn G (core k) y) st.hSA
        have hVsp : degIn G U y + degIn G D y = degIn G V y := degIn_sdiff G st.sub y
        have hdv := hd y (st.sub hyD)
        omega
      have hloc : LocalState G D C0 M W I b s :=
        ⟨st.hb, hDisjDC0, hDisjDW, hDisjC0W, filter_subset _ _, filter_subset _ _,
         fun y hy => ⟨card_eq_zero.mp (hIprops y hy).1, by
           rw [eq_empty_iff_forall_notMem]; intro u hu
           obtain ⟨huC0, hyu⟩ := (mem_nbrsIn G).mp hu
           exact (hIprops y hy).2.1 S st.hSA u huC0 hyu⟩,
         st.dcard, fun y hy => st.deg_in_D G hd y hy,
         fun x hx => by
           have h1 := (mem_sdiff.mp hx).2; simp only [M, mem_filter] at h1
           have h2 : ¬ (b + 2 ≤ degIn G D x) := fun h => h1 ⟨(mem_sdiff.mp hx).1, h⟩; omega,
         hTot, hC0ind, hWind, hCWno, hStruct⟩
      have hC0card_eq : C0.card + p S = s := by
        change (core S).card + (s - (core S).card) = s
        have hc := hcore_card S st.hSA; have hsh : (colorClassOn U c S).card + 1 = s := st.short; omega
      have hWge : p S + 2 * b - 1 ≤ W.card := by
        have h1 := add_sum_erase A p st.hSA
        have hrest : 2 * b ≤ ∑ k ∈ A.erase S, p k := by
          calc 2 * b = (A.erase S).card * 2 := by rw [card_erase_of_mem st.hSA, hAeq]; omega
            _ = ∑ _k ∈ A.erase S, 2 := by simp
            _ ≤ ∑ k ∈ A.erase S, p k := sum_le_sum fun k hk => hp_ge2 k (mem_of_mem_erase hk)
        have := hp_ge2 S st.hSA; omega
      have hout := runLocalEngine_fn_spec G hloc oracle
      cases hrun : runLocalEngine_fn G D C0 M W I b s st.hb oracle with
      | miss Gcur decCur Dcur Ccur q recs v g ot =>
        rw [hrun] at hout; dsimp only
        let : DecidableRel Gcur.Adj := decCur
        obtain ⟨hchain, hq, hDcard, hCcard, _, _, hvD, hvmiss, _, hCWcur, hCind, hWind', hvWle, hg, hot⟩ := hout
        have hvDcur : v ∈ Dcur := (mem_sdiff.mp hvD).1
        have hSub := delChain_subsets hchain
        have hDisjDC : Disjoint Dcur Ccur := Disjoint.mono hSub.1 hSub.2 hDisjDC0
        have hDisjDW' : Disjoint Dcur W := Disjoint.mono_left hSub.1 hDisjDW
        have hDisjCW' : Disjoint Ccur W := Disjoint.mono_left hSub.2 hDisjC0W
        have hDerc : (Dcur.erase v).card = b * q := by rw [card_erase_of_mem hvDcur, hDcard]; omega
        have hgCard : ∀ j : Fin b, (colorClassOn (Dcur.erase v) g j).card = q :=
          equal_class_card Gcur (by have := st.hb; omega) hDerc hg
        have hvW : (W.filter (Gcur.Adj v)).card ≤ b + 1 := hvWle v hvD hvmiss
        have hnonW : p S - 1 ≤ (W.filter (fun w => ¬ Gcur.Adj v w)).card := by
          have hsp := card_filter_add_card_filter_not (s := W) (p := Gcur.Adj v)
          have := st.hb; have := hp_ge2 S st.hSA; omega
        set W0 := takeSubset (W.filter (fun w => ¬ Gcur.Adj v w)) (p S - 1)
        have hW0sub : W0 ⊆ W.filter (fun w => ¬ Gcur.Adj v w) := takeSubset_subset _ _
        have hW0card : W0.card = p S - 1 := takeSubset_card hnonW
        have hW0W : W0 ⊆ W := Subset.trans hW0sub (filter_subset _ _)
        have hsumRest : ∑ k ∈ A.erase S, p k = (W \ W0).card := by
          have h1 := add_sum_erase A p st.hSA
          rw [card_sdiff_of_subset hW0W, hW0card]; have := hp_ge2 S st.hSA; omega
        obtain ⟨hφA, hφCard⟩ := distributeReserves_fn_spec S hsumRest
        set φ := distributeReserves_fn (W \ W0) (A.erase S) p S
        set fRed : Fin n → Fin r := fun z =>
          if z ∈ Dcur.erase v then inaccEmb A hB (g z)
          else if z ∈ W \ W0 then φ z
          else S
        have hfRedp : IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r fRed := by
          intro x hx z hz hxz
          by_cases hxEr : x ∈ Dcur.erase v <;> by_cases hzEr : z ∈ Dcur.erase v
          · simp only [fRed, ite_eq_left hxEr, ite_eq_left hzEr]
            exact fun e => hg.1 x hxEr z hzEr hxz ((inaccEmb A hB).injective e)
          · simp only [fRed, ite_eq_left hxEr, ite_eq_right hzEr]
            by_cases hzW : z ∈ W \ W0
            · rw [ite_eq_left hzW]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ mem_of_mem_erase (hφA z hzW))
            · rw [ite_eq_right hzW]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ st.hSA)
          · simp only [fRed, ite_eq_right hxEr, ite_eq_left hzEr]
            by_cases hxW : x ∈ W \ W0
            · rw [ite_eq_left hxW]; exact fun e => inaccEmb_not_mem A hB (g z) (e.symm ▸ mem_of_mem_erase (hφA x hxW))
            · rw [ite_eq_right hxW]; exact fun e => inaccEmb_not_mem A hB (g z) (e.symm ▸ st.hSA)
          · simp only [fRed, ite_eq_right hxEr, ite_eq_right hzEr]
            by_cases hxW : x ∈ W \ W0 <;> by_cases hzW : z ∈ W \ W0
            · exact (hWind' x (sdiff_subset hxW) z (sdiff_subset hzW) hxz).elim
            · rw [ite_eq_left hxW, ite_eq_right hzW]; exact (mem_erase.mp (hφA x hxW)).1
            · rw [ite_eq_right hxW, ite_eq_left hzW]; exact (mem_erase.mp (hφA z hzW)).1.symm
            · rw [ite_eq_right hxW, ite_eq_right hzW]
              have hxIn : x = v ∨ x ∈ Ccur ∨ x ∈ W0 := by
                rcases mem_union.mp hx with hU12 | h
                · rcases mem_union.mp hU12 with h | h
                  · left; by_contra hne; exact hxEr (mem_erase.mpr ⟨hne, h⟩)
                  · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (by by_contra hnot; exact hxW (mem_sdiff.mpr ⟨h, hnot⟩)))
              have hzIn : z = v ∨ z ∈ Ccur ∨ z ∈ W0 := by
                rcases mem_union.mp hz with hU12 | h
                · rcases mem_union.mp hU12 with h | h
                  · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, h⟩)
                  · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (by by_contra hnot; exact hzW (mem_sdiff.mpr ⟨h, hnot⟩)))
              rcases hxIn with rfl | hxC | hxW0 <;> rcases hzIn with rfl | hzC | hzW0
              · exact (Gcur.loopless.irrefl _ hxz).elim
              · exact (hvmiss z hzC hxz).elim
              · exact ((mem_filter.mp (hW0sub hzW0)).2 hxz).elim
              · exact (hvmiss x hxC hxz.symm).elim
              · exact (hCind x hxC z hzC hxz).elim
              · exact (hCWcur z (hW0W hzW0) x hxC hxz.symm).elim
              · exact ((mem_filter.mp (hW0sub hxW0)).2 hxz.symm).elim
              · exact (hCWcur x (hW0W hxW0) z hzC hxz).elim
              · exact (hWind' x (hW0W hxW0) z (hW0W hzW0) hxz).elim
        refine ⟨?_, hot⟩
        refine finishEqualReserve_fn_spec G (hB := hB) st st.hSA hWsub hchain hq fRed hfRedp ?_ ?_
        · intro α hα
          rcases mem_insert.mp hα with hαS | hαB
          · subst α
            have heq : colorClassOn (Dcur ∪ Ccur ∪ W) fRed S = insert v (Ccur ∪ W0) := by
              ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, fRed]
              by_cases hzEr : z ∈ Dcur.erase v
              · rw [ite_eq_left hzEr]
                refine iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ st.hSA)) ?_
                rintro (rfl | hzC | hzW0)
                · exact (mem_erase.mp hzEr).1 rfl
                · exact Finset.disjoint_left.mp hDisjDC (mem_of_mem_erase hzEr) hzC
                · exact Finset.disjoint_left.mp hDisjDW' (mem_of_mem_erase hzEr) (hW0W hzW0)
              · rw [ite_eq_right hzEr]
                by_cases hzW : z ∈ W \ W0
                · rw [ite_eq_left hzW]
                  refine iff_of_false (fun h => (mem_erase.mp (hφA z hzW)).1 h.2) ?_
                  rintro (rfl | hzC | hzW0)
                  · exact Finset.disjoint_left.mp hDisjDW' hvDcur (sdiff_subset hzW)
                  · exact Finset.disjoint_left.mp hDisjCW' hzC (sdiff_subset hzW)
                  · exact (mem_sdiff.mp hzW).2 hzW0
                · rw [ite_eq_right hzW]; simp only [and_true]
                  constructor
                  · rintro ((hzD | hzC) | hzW')
                    · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, hzD⟩)
                    · exact Or.inr (Or.inl hzC)
                    · exact Or.inr (Or.inr (by by_contra hnot; exact hzW (mem_sdiff.mpr ⟨hzW', hnot⟩)))
                  · rintro (rfl | hzC | hzW0)
                    · exact Or.inl (Or.inl hvDcur)
                    · exact Or.inl (Or.inr hzC)
                    · exact Or.inr (hW0W hzW0)
            have hvnot : v ∉ Ccur ∪ W0 := fun h => (mem_union.mp h).elim
              (Finset.disjoint_left.mp hDisjDC hvDcur) (fun hw => Finset.disjoint_left.mp hDisjDW' hvDcur (hW0W hw))
            rw [heq, card_insert_of_notMem hvnot, card_union_of_disjoint (Disjoint.mono_right hW0W hDisjCW'), hW0card]
            have := hp_ge2 S st.hSA; omega
          · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB (mem_sdiff.mp hαB).2
            have heq : colorClassOn (Dcur ∪ Ccur ∪ W) fRed (inaccEmb A hB j) = colorClassOn (Dcur.erase v) g j := by
              ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
              by_cases hzEr : z ∈ Dcur.erase v
              · rw [ite_eq_left hzEr]
                exact ⟨fun h => ⟨hzEr, (inaccEmb A hB).injective h.2⟩,
                  fun h => ⟨Or.inl (Or.inl (mem_of_mem_erase hzEr)), congrArg (inaccEmb A hB) h.2⟩⟩
              · rw [ite_eq_right hzEr]
                by_cases hzW : z ∈ W \ W0
                · rw [ite_eq_left hzW]
                  exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ mem_of_mem_erase (hφA z hzW)))
                    (fun h => hzEr h.1)
                · rw [ite_eq_right hzW]
                  exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ st.hSA)) (fun h => hzEr h.1)
            rw [heq, hgCard j]
        · intro j hj
          have hEqClass : colorClassOn (Dcur ∪ Ccur ∪ W) fRed j = (W \ W0).filter (fun w => φ w = j) := by
            ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
            by_cases hzEr : z ∈ Dcur.erase v
            · rw [ite_eq_left hzEr]
              exact iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ mem_of_mem_erase hj))
                (fun h => Finset.disjoint_left.mp hDisjDW' (mem_of_mem_erase hzEr) (sdiff_subset h.1))
            · rw [ite_eq_right hzEr]
              by_cases hzW : z ∈ W \ W0
              · rw [ite_eq_left hzW]; exact ⟨fun h => ⟨hzW, h.2⟩, fun h => ⟨Or.inr (sdiff_subset hzW), h.2⟩⟩
              · rw [ite_eq_right hzW]
                exact iff_of_false (fun h => (mem_erase.mp hj).1 h.2.symm) (fun h => hzW h.1)
          refine ⟨?_, fun x hx z hz => hWzero x (sdiff_subset (mem_filter.mp (hEqClass ▸ hx)).1)
            z (mem_filter.mp (mem_sdiff.mp hz).1).1⟩
          rw [hEqClass, hφCard j hj]
          exact hp_add_core j (mem_of_mem_erase hj)
      | markSolo Gcur decCur Dcur Ccur q recs v m g ot =>
        rw [hrun] at hout; dsimp only
        let : DecidableRel Gcur.Adj := decCur
        obtain ⟨hchain, hq, hDcard, hCcard, hMsub, _, hvD, hmM, _, hvonly, hCWcur, hCind, hWind', hvWle, hg, hot⟩ := hout
        have hvDcur : v ∈ Dcur := (mem_sdiff.mp hvD).1
        have hmCcur : m ∈ Ccur := hMsub hmM
        have hmC0 : m ∈ C0 := (mem_filter.mp hmM).1
        have hmDegD : b + 2 ≤ degIn G D m := (mem_filter.mp hmM).2
        have hSub := delChain_subsets hchain
        have hDisjDC : Disjoint Dcur Ccur := Disjoint.mono hSub.1 hSub.2 hDisjDC0
        have hDisjDW' : Disjoint Dcur W := Disjoint.mono_left hSub.1 hDisjDW
        have hDisjCW' : Disjoint Ccur W := Disjoint.mono_left hSub.2 hDisjC0W
        have hDerc : (Dcur.erase v).card = b * q := by rw [card_erase_of_mem hvDcur, hDcard]; omega
        have hgCard : ∀ j : Fin b, (colorClassOn (Dcur.erase v) g j).card = q :=
          equal_class_card Gcur (by have := st.hb; omega) hDerc hg
        -- `m` has `degIn G U m ≤ r - (b + 2) = b - 1 < |A.erase S|`, so `m` misses some core `core j0` (`j0 ∈ A.erase S`)!
        have hexJ0 : ∃ j0 ∈ A.erase S, ∀ u ∈ core j0, ¬ G.Adj m u := by
          by_contra hno; push Not at hno
          have hsub : A.erase S ⊆ (nbrsIn G U m).image c := by
            intro k hk; obtain ⟨u, hu, hmu⟩ := hno k hk
            exact mem_image.mpr ⟨u, (mem_nbrsIn G).mpr ⟨(mem_filter.mp (mem_sdiff.mp hu).1).1, hmu⟩,
              (mem_filter.mp (mem_sdiff.mp hu).1).2⟩
          have h1 : (A.erase S).card ≤ degIn G U m := (card_le_card hsub).trans card_image_le
          have hsp : degIn G U m + degIn G D m = degIn G V m := degIn_sdiff G st.sub m
          have hdv := hd m (sdiff_subset (mem_filter.mp (mem_sdiff.mp hmC0).1).1)
          rw [card_erase_of_mem st.hSA, hAeq] at h1; omega
        cases hj0f : CompUtil.findFinset (A.erase S) (fun j0 => ∀ u ∈ core j0, ¬ G.Adj m u) with
        | none =>
          exfalso
          obtain ⟨j1, hj1, hmj1⟩ := hexJ0
          exact CompUtil.findFinset_none hj0f j1 hj1 hmj1
        | some j0 =>
          dsimp only
          obtain ⟨hj0, hmj0miss⟩ := CompUtil.findFinset_some hj0f
          have hnonW : p S ≤ (W.filter (fun w => ¬ Gcur.Adj v w)).card := by
            have hsp := card_filter_add_card_filter_not (s := W) (p := Gcur.Adj v)
            have := st.hb; omega
          set W0 := takeSubset (W.filter (fun w => ¬ Gcur.Adj v w)) (p S)
          have hW0sub : W0 ⊆ W.filter (fun w => ¬ Gcur.Adj v w) := takeSubset_subset _ _
          have hW0card : W0.card = p S := takeSubset_card hnonW
          have hW0W : W0 ⊆ W := Subset.trans hW0sub (filter_subset _ _)
          set d' : Fin r → ℕ := fun k => if k = j0 then p k - 1 else p k
          have hsumRest : ∑ k ∈ A.erase S, d' k = (W \ W0).card := by
            have h1 := add_sum_erase A p st.hSA
            rw [← add_sum_erase (A.erase S) d' hj0, ← add_sum_erase (A.erase S) p hj0] at *
            have hcongr : ∑ k ∈ (A.erase S).erase j0, d' k = ∑ k ∈ (A.erase S).erase j0, p k :=
              sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1
            rw [hcongr]; simp only [d', ite_eq_left rfl, card_sdiff_of_subset hW0W, hW0card]
            have := hp_ge2 j0 (mem_of_mem_erase hj0); omega
          obtain ⟨hφA, hφCard⟩ := distributeReserves_fn_spec S hsumRest
          set φ := distributeReserves_fn (W \ W0) (A.erase S) d' S
          set fRed : Fin n → Fin r := fun z =>
            if z = m then j0
            else if z ∈ Dcur.erase v then inaccEmb A hB (g z)
            else if z ∈ W \ W0 then φ z
            else S
          have hfRedp : IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r fRed := by
            intro x hx z hz hxz
            by_cases hxm : x = m
            · subst x; have hzm : z ≠ m := (Gcur.ne_of_adj hxz).symm
              simp only [fRed, ite_eq_left rfl, ite_eq_right hzm]
              by_cases hzEr : z ∈ Dcur.erase v
              · rw [ite_eq_left hzEr]; exact fun e => inaccEmb_not_mem A hB (g z) (e.symm ▸ mem_of_mem_erase hj0)
              · rw [ite_eq_right hzEr]
                by_cases hzW : z ∈ W \ W0
                · exact (hCWcur z (sdiff_subset hzW) m hmCcur hxz.symm).elim
                · rw [ite_eq_right hzW]; exact (mem_erase.mp hj0).1
            · by_cases hzm : z = m
              · subst z; simp only [fRed, ite_eq_right hxm, ite_eq_left rfl]
                by_cases hxEr : x ∈ Dcur.erase v
                · rw [ite_eq_left hxEr]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ mem_of_mem_erase hj0)
                · rw [ite_eq_right hxEr]
                  by_cases hxW : x ∈ W \ W0
                  · exact (hCWcur x (sdiff_subset hxW) m hmCcur hxz).elim
                  · rw [ite_eq_right hxW]; exact (mem_erase.mp hj0).1.symm
              · simp only [fRed, ite_eq_right hxm, ite_eq_right hzm]
                by_cases hxEr : x ∈ Dcur.erase v <;> by_cases hzEr : z ∈ Dcur.erase v
                · simp only [ite_eq_left hxEr, ite_eq_left hzEr]
                  exact fun e => hg.1 x hxEr z hzEr hxz ((inaccEmb A hB).injective e)
                · simp only [ite_eq_left hxEr, ite_eq_right hzEr]
                  by_cases hzW : z ∈ W \ W0
                  · rw [ite_eq_left hzW]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ mem_of_mem_erase (hφA z hzW))
                  · rw [ite_eq_right hzW]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ st.hSA)
                · simp only [ite_eq_right hxEr, ite_eq_left hzEr]
                  by_cases hxW : x ∈ W \ W0
                  · rw [ite_eq_left hxW]; exact fun e => inaccEmb_not_mem A hB (g z) (e.symm ▸ mem_of_mem_erase (hφA x hxW))
                  · rw [ite_eq_right hxW]; exact fun e => inaccEmb_not_mem A hB (g z) (e.symm ▸ st.hSA)
                · simp only [ite_eq_right hxEr, ite_eq_right hzEr]
                  by_cases hxW : x ∈ W \ W0 <;> by_cases hzW : z ∈ W \ W0
                  · exact (hWind' x (sdiff_subset hxW) z (sdiff_subset hzW) hxz).elim
                  · rw [ite_eq_left hxW, ite_eq_right hzW]; exact (mem_erase.mp (hφA x hxW)).1
                  · rw [ite_eq_right hxW, ite_eq_left hzW]; exact (mem_erase.mp (hφA z hzW)).1.symm
                  · rw [ite_eq_right hxW, ite_eq_right hzW]
                    have hxIn : x = v ∨ x ∈ Ccur.erase m ∨ x ∈ W0 := by
                      rcases mem_union.mp hx with hU12 | h
                      · rcases mem_union.mp hU12 with h | h
                        · left; by_contra hne; exact hxEr (mem_erase.mpr ⟨hne, h⟩)
                        · exact Or.inr (Or.inl (mem_erase.mpr ⟨hxm, h⟩))
                      · exact Or.inr (Or.inr (by by_contra hnot; exact hxW (mem_sdiff.mpr ⟨h, hnot⟩)))
                    have hzIn : z = v ∨ z ∈ Ccur.erase m ∨ z ∈ W0 := by
                      rcases mem_union.mp hz with hU12 | h
                      · rcases mem_union.mp hU12 with h | h
                        · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, h⟩)
                        · exact Or.inr (Or.inl (mem_erase.mpr ⟨hzm, h⟩))
                      · exact Or.inr (Or.inr (by by_contra hnot; exact hzW (mem_sdiff.mpr ⟨h, hnot⟩)))
                    rcases hxIn with rfl | hxC | hxW0 <;> rcases hzIn with rfl | hzC | hzW0
                    · exact (Gcur.loopless.irrefl _ hxz).elim
                    · exact (hvonly z hzC hxz).elim
                    · exact ((mem_filter.mp (hW0sub hzW0)).2 hxz).elim
                    · exact (hvonly x hxC hxz.symm).elim
                    · exact (hCind x (mem_of_mem_erase hxC) z (mem_of_mem_erase hzC) hxz).elim
                    · exact (hCWcur z (hW0W hzW0) x (mem_of_mem_erase hxC) hxz.symm).elim
                    · exact ((mem_filter.mp (hW0sub hxW0)).2 hxz.symm).elim
                    · exact (hCWcur x (hW0W hxW0) z (mem_of_mem_erase hzC) hxz).elim
                    · exact (hWind' x (hW0W hxW0) z (hW0W hzW0) hxz).elim
          refine ⟨?_, hot⟩
          refine finishEqualReserve_fn_spec G (hB := hB) st st.hSA hWsub hchain hq fRed hfRedp ?_ ?_
          · intro α hα
            rcases mem_insert.mp hα with hαS | hαB
            · subst α
              have heq : colorClassOn (Dcur ∪ Ccur ∪ W) fRed S = insert v ((Ccur.erase m) ∪ W0) := by
                ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, fRed]
                by_cases hzm : z = m
                · subst z; rw [ite_eq_left rfl]
                  exact iff_of_false (fun h => (mem_erase.mp hj0).1 h.2)
                    (by rintro (h | h | h)
                        · exact Finset.disjoint_right.mp hDisjDC hmCcur (h ▸ hvDcur)
                        · exact (mem_erase.mp h).1 rfl
                        · exact Finset.disjoint_left.mp hDisjCW' hmCcur (hW0W h))
                · rw [ite_eq_right hzm]
                  by_cases hzEr : z ∈ Dcur.erase v
                  · rw [ite_eq_left hzEr]
                    refine iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ st.hSA)) ?_
                    rintro (rfl | hzC | hzW0)
                    · exact (mem_erase.mp hzEr).1 rfl
                    · exact Finset.disjoint_left.mp hDisjDC (mem_of_mem_erase hzEr) (mem_of_mem_erase hzC)
                    · exact Finset.disjoint_left.mp hDisjDW' (mem_of_mem_erase hzEr) (hW0W hzW0)
                  · rw [ite_eq_right hzEr]
                    by_cases hzW : z ∈ W \ W0
                    · rw [ite_eq_left hzW]
                      refine iff_of_false (fun h => (mem_erase.mp (hφA z hzW)).1 h.2) ?_
                      rintro (rfl | hzC | hzW0)
                      · exact Finset.disjoint_left.mp hDisjDW' hvDcur (sdiff_subset hzW)
                      · exact Finset.disjoint_left.mp hDisjCW' (mem_of_mem_erase hzC) (sdiff_subset hzW)
                      · exact (mem_sdiff.mp hzW).2 hzW0
                    · rw [ite_eq_right hzW]; simp only [and_true, mem_erase]
                      constructor
                      · rintro ((hzD | hzC) | hzW')
                        · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, hzD⟩)
                        · exact Or.inr (Or.inl ⟨hzm, hzC⟩)
                        · exact Or.inr (Or.inr (by by_contra hnot; exact hzW (mem_sdiff.mpr ⟨hzW', hnot⟩)))
                      · rintro (rfl | ⟨_, hzC⟩ | hzW0)
                        · exact Or.inl (Or.inl hvDcur)
                        · exact Or.inl (Or.inr hzC)
                        · exact Or.inr (hW0W hzW0)
              have hvnot : v ∉ (Ccur.erase m) ∪ W0 := fun h => (mem_union.mp h).elim
                (fun hc => Finset.disjoint_left.mp hDisjDC hvDcur (mem_of_mem_erase hc))
                (fun hw => Finset.disjoint_left.mp hDisjDW' hvDcur (hW0W hw))
              rw [heq, card_insert_of_notMem hvnot,
                card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hW0W hDisjCW'),
                card_erase_of_mem hmCcur, hW0card]
              have hpos : 1 ≤ Ccur.card := card_pos.mpr ⟨m, hmCcur⟩; omega
            · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB (mem_sdiff.mp hαB).2
              have heq : colorClassOn (Dcur ∪ Ccur ∪ W) fRed (inaccEmb A hB j) = colorClassOn (Dcur.erase v) g j := by
                ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
                by_cases hzm : z = m
                · subst z; rw [ite_eq_left rfl]
                  exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ mem_of_mem_erase hj0))
                    (fun h => Finset.disjoint_right.mp hDisjDC hmCcur (mem_of_mem_erase h.1))
                · rw [ite_eq_right hzm]
                  by_cases hzEr : z ∈ Dcur.erase v
                  · rw [ite_eq_left hzEr]
                    exact ⟨fun h => ⟨hzEr, (inaccEmb A hB).injective h.2⟩,
                      fun h => ⟨Or.inl (Or.inl (mem_of_mem_erase hzEr)), congrArg (inaccEmb A hB) h.2⟩⟩
                  · rw [ite_eq_right hzEr]
                    by_cases hzW : z ∈ W \ W0
                    · rw [ite_eq_left hzW]
                      exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ mem_of_mem_erase (hφA z hzW)))
                        (fun h => hzEr h.1)
                    · rw [ite_eq_right hzW]
                      exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ st.hSA)) (fun h => hzEr h.1)
              rw [heq, hgCard j]
          · intro j hj
            have hEqClass : colorClassOn (Dcur ∪ Ccur ∪ W) fRed j =
                if j = j0 then insert m ((W \ W0).filter (fun w => φ w = j)) else (W \ W0).filter (fun w => φ w = j) := by
              ext z; simp only [colorClassOn, fRed]
              rw [mem_filter]
              by_cases hzm : z = m
              · subst z; rw [ite_eq_left rfl]
                by_cases hjj0 : j = j0
                · subst j; rw [ite_eq_left rfl]; simp [hmCcur]
                · rw [ite_eq_right hjj0]; simp [Ne.symm hjj0,
                    show m ∉ W \ W0 from fun h => Finset.disjoint_left.mp hDisjCW' hmCcur (sdiff_subset h)]
              · rw [ite_eq_right hzm]
                have hnotm : ∀ S' : Finset (Fin n), (z ∈ if j = j0 then insert m S' else S') ↔ z ∈ S' := fun S' => by
                  by_cases hjj0 : j = j0
                  · rw [ite_eq_left hjj0, mem_insert]; simp [hzm]
                  · rw [ite_eq_right hjj0]
                rw [hnotm, mem_filter]
                by_cases hzEr : z ∈ Dcur.erase v
                · rw [ite_eq_left hzEr]
                  exact iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ mem_of_mem_erase hj))
                    (fun h => Finset.disjoint_left.mp hDisjDW' (mem_of_mem_erase hzEr) (sdiff_subset h.1))
                · rw [ite_eq_right hzEr]
                  by_cases hzW : z ∈ W \ W0
                  · rw [ite_eq_left hzW]; exact ⟨fun h => ⟨hzW, h.2⟩, fun h => ⟨mem_union_right _ (sdiff_subset hzW), h.2⟩⟩
                  · rw [ite_eq_right hzW]
                    exact iff_of_false (fun h => (mem_erase.mp hj).1 h.2.symm) (fun h => hzW h.1)
            rw [hEqClass]
            by_cases hjj0 : j = j0
            · subst j; rw [ite_eq_left rfl]
              refine ⟨?_, ?_⟩
              · have hmnot : m ∉ (W \ W0).filter (fun w => φ w = j0) := fun h =>
                  Finset.disjoint_left.mp hDisjCW' hmCcur (sdiff_subset (mem_filter.mp h).1)
                rw [card_insert_of_notMem hmnot, hφCard j0 hj0]
                simp only [d', ite_eq_left rfl]
                have hpc : p j0 + (core j0).card = s := hp_add_core j0 (mem_of_mem_erase hj0)
                have := hp_ge2 j0 (mem_of_mem_erase hj0); change p j0 - 1 + 1 + (core j0).card = s; omega
              · intro x hx z hz
                rcases mem_insert.mp hx with rfl | hxW
                · exact hmj0miss z hz
                · exact hWzero x (sdiff_subset (mem_filter.mp hxW).1) z (mem_filter.mp (mem_sdiff.mp hz).1).1
            · rw [ite_eq_right hjj0]
              refine ⟨?_, fun x hx z hz => hWzero x (sdiff_subset (mem_filter.mp hx).1) z (mem_filter.mp (mem_sdiff.mp hz).1).1⟩
              rw [hφCard j hj]; simp only [d', ite_eq_right hjj0]
              exact hp_add_core j (mem_of_mem_erase hj)
      | twoSoloReplace Gcur decCur Dcur Ccur q recs v w c0 g' ot =>
        rw [hrun] at hout; dsimp only
        let : DecidableRel Gcur.Adj := decCur
        obtain ⟨hchain, hq, hDcard, hCcard, _, _, hvD, hwD, hc0CM, hvwne, hvwno, _, hvonly, _, hwonly,
          hvwWle, hCWcur, hCind, hWind', hg', hot⟩ := hout
        have hvDcur : v ∈ Dcur := (mem_sdiff.mp hvD).1
        have hwDcur : w ∈ Dcur := (mem_sdiff.mp hwD).1
        have hc0Ccur : c0 ∈ Ccur := (mem_sdiff.mp hc0CM).1
        have hSub := delChain_subsets hchain
        have hDisjDC : Disjoint Dcur Ccur := Disjoint.mono hSub.1 hSub.2 hDisjDC0
        have hDisjDW' : Disjoint Dcur W := Disjoint.mono_left hSub.1 hDisjDW
        have hDisjCW' : Disjoint Ccur W := Disjoint.mono_left hSub.2 hDisjC0W
        set D'' := insert c0 ((Dcur.erase v).erase w)
        have hD''card : D''.card = b * q := by
          have hq1 : 1 ≤ q := by
            have h2 : 2 ≤ Dcur.card := by
              have := card_le_card (insert_subset hvDcur (singleton_subset_iff.mpr hwDcur))
              rwa [card_pair hvwne] at this
            have hbq : 1 ≤ b * q := by omega
            by_contra hq0; push Not at hq0
            have hqeq : q = 0 := by omega
            rw [hqeq, Nat.mul_zero] at hbq; omega
          have hbq2 : 2 ≤ b * q := calc 2 ≤ b * 1 := by have := st.hb; omega
            _ ≤ b * q := Nat.mul_le_mul_left b hq1
          rw [card_insert_of_notMem (fun h => Finset.disjoint_right.mp hDisjDC hc0Ccur (mem_of_mem_erase (mem_of_mem_erase h))),
            card_erase_of_mem (mem_erase.mpr ⟨hvwne.symm, hwDcur⟩), card_erase_of_mem hvDcur, hDcard]; omega
        have hg'Card : ∀ j : Fin b, (colorClassOn D'' g' j).card = q :=
          equal_class_card Gcur (by have := st.hb; omega) hD''card hg'
        have hnonW : p S - 1 ≤ (W.filter (fun u => ¬ Gcur.Adj v u ∧ ¬ Gcur.Adj w u)).card := by
          have hbadSub : W \ W.filter (fun u => ¬ Gcur.Adj v u ∧ ¬ Gcur.Adj w u) ⊆
              W.filter (Gcur.Adj v) ∪ W.filter (Gcur.Adj w) := by
            intro u hu; obtain ⟨huW, hnot⟩ := mem_sdiff.mp hu
            simp only [mem_filter] at hnot
            by_cases h1 : Gcur.Adj v u
            · exact mem_union_left _ (mem_filter.mpr ⟨huW, h1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨huW, by by_contra h2; exact hnot ⟨huW, h1, h2⟩⟩)
          have h1 := (card_le_card hbadSub).trans (card_union_le _ _)
          rw [card_sdiff_of_subset (filter_subset _ _)] at h1
          have := hp_ge2 S st.hSA; omega
        set W0 := takeSubset (W.filter (fun u => ¬ Gcur.Adj v u ∧ ¬ Gcur.Adj w u)) (p S - 1)
        have hW0sub : W0 ⊆ W.filter (fun u => ¬ Gcur.Adj v u ∧ ¬ Gcur.Adj w u) := takeSubset_subset _ _
        have hW0card : W0.card = p S - 1 := takeSubset_card hnonW
        have hW0W : W0 ⊆ W := Subset.trans hW0sub (filter_subset _ _)
        have hsumRest : ∑ k ∈ A.erase S, p k = (W \ W0).card := by
          have h1 := add_sum_erase A p st.hSA
          rw [card_sdiff_of_subset hW0W, hW0card]; have := hp_ge2 S st.hSA; omega
        obtain ⟨hφA, hφCard⟩ := distributeReserves_fn_spec S hsumRest
        set φ := distributeReserves_fn (W \ W0) (A.erase S) p S
        set fRed : Fin n → Fin r := fun z =>
          if z ∈ D'' then inaccEmb A hB (g' z)
          else if z ∈ W \ W0 then φ z
          else S
        have hfRedp : IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r fRed := by
          intro x hx z hz hxz
          by_cases hxD : x ∈ D'' <;> by_cases hzD : z ∈ D''
          · simp only [fRed, ite_eq_left hxD, ite_eq_left hzD]
            exact fun e => hg'.1 x hxD z hzD hxz ((inaccEmb A hB).injective e)
          · simp only [fRed, ite_eq_left hxD, ite_eq_right hzD]
            by_cases hzW : z ∈ W \ W0
            · rw [ite_eq_left hzW]; exact fun e => inaccEmb_not_mem A hB (g' x) (e ▸ mem_of_mem_erase (hφA z hzW))
            · rw [ite_eq_right hzW]; exact fun e => inaccEmb_not_mem A hB (g' x) (e ▸ st.hSA)
          · simp only [fRed, ite_eq_right hxD, ite_eq_left hzD]
            by_cases hxW : x ∈ W \ W0
            · rw [ite_eq_left hxW]; exact fun e => inaccEmb_not_mem A hB (g' z) (e.symm ▸ mem_of_mem_erase (hφA x hxW))
            · rw [ite_eq_right hxW]; exact fun e => inaccEmb_not_mem A hB (g' z) (e.symm ▸ st.hSA)
          · simp only [fRed, ite_eq_right hxD, ite_eq_right hzD]
            by_cases hxW : x ∈ W \ W0 <;> by_cases hzW : z ∈ W \ W0
            · exact (hWind' x (sdiff_subset hxW) z (sdiff_subset hzW) hxz).elim
            · rw [ite_eq_left hxW, ite_eq_right hzW]; exact (mem_erase.mp (hφA x hxW)).1
            · rw [ite_eq_right hxW, ite_eq_left hzW]; exact (mem_erase.mp (hφA z hzW)).1.symm
            · rw [ite_eq_right hxW, ite_eq_right hzW]
              have hxIn : x = v ∨ x = w ∨ x ∈ Ccur.erase c0 ∨ x ∈ W0 := by
                rcases mem_union.mp hx with hU12 | h
                · rcases mem_union.mp hU12 with h | h
                  · by_cases h1 : x = v; exact Or.inl h1
                    by_cases h2 : x = w; exact Or.inr (Or.inl h2)
                    exact (hxD (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h⟩⟩))).elim
                  · exact Or.inr (Or.inr (Or.inl (mem_erase.mpr ⟨fun e => hxD (e ▸ mem_insert_self c0 _), h⟩)))
                · exact Or.inr (Or.inr (Or.inr (by by_contra hnot; exact hxW (mem_sdiff.mpr ⟨h, hnot⟩))))
              have hzIn : z = v ∨ z = w ∨ z ∈ Ccur.erase c0 ∨ z ∈ W0 := by
                rcases mem_union.mp hz with hU12 | h
                · rcases mem_union.mp hU12 with h | h
                  · by_cases h1 : z = v; exact Or.inl h1
                    by_cases h2 : z = w; exact Or.inr (Or.inl h2)
                    exact (hzD (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h⟩⟩))).elim
                  · exact Or.inr (Or.inr (Or.inl (mem_erase.mpr ⟨fun e => hzD (e ▸ mem_insert_self c0 _), h⟩)))
                · exact Or.inr (Or.inr (Or.inr (by by_contra hnot; exact hzW (mem_sdiff.mpr ⟨h, hnot⟩))))
              rcases hxIn with rfl | rfl | hxC | hxW0 <;> rcases hzIn with rfl | rfl | hzC | hzW0
              · exact (Gcur.loopless.irrefl _ hxz).elim
              · exact (hvwno hxz).elim
              · exact (hvonly z hzC hxz).elim
              · exact ((mem_filter.mp (hW0sub hzW0)).2.1 hxz).elim
              · exact (hvwno hxz.symm).elim
              · exact (Gcur.loopless.irrefl _ hxz).elim
              · exact (hwonly z hzC hxz).elim
              · exact ((mem_filter.mp (hW0sub hzW0)).2.2 hxz).elim
              · exact (hvonly x hxC hxz.symm).elim
              · exact (hwonly x hxC hxz.symm).elim
              · exact (hCind x (mem_of_mem_erase hxC) z (mem_of_mem_erase hzC) hxz).elim
              · exact (hCWcur z (hW0W hzW0) x (mem_of_mem_erase hxC) hxz.symm).elim
              · exact ((mem_filter.mp (hW0sub hxW0)).2.1 hxz.symm).elim
              · exact ((mem_filter.mp (hW0sub hxW0)).2.2 hxz.symm).elim
              · exact (hCWcur x (hW0W hxW0) z (mem_of_mem_erase hzC) hxz).elim
              · exact (hWind' x (hW0W hxW0) z (hW0W hzW0) hxz).elim
        refine ⟨?_, hot⟩
        refine finishEqualReserve_fn_spec G (hB := hB) st st.hSA hWsub hchain hq fRed hfRedp ?_ ?_
        · intro α hα
          rcases mem_insert.mp hα with hαS | hαB
          · subst α
            have heq : colorClassOn (Dcur ∪ Ccur ∪ W) fRed S = insert v (insert w ((Ccur.erase c0) ∪ W0)) := by
              ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, fRed]
              by_cases hzD : z ∈ D''
              · rw [ite_eq_left hzD]
                refine iff_of_false (fun h => inaccEmb_not_mem A hB (g' z) (h.2 ▸ st.hSA)) ?_
                rintro (rfl | rfl | hzC | hzW0)
                · rcases mem_insert.mp hzD with h1 | h2
                  · exact Finset.disjoint_left.mp hDisjDC hvDcur (h1 ▸ hc0Ccur)
                  · exact (mem_erase.mp (mem_erase.mp h2).2).1 rfl
                · rcases mem_insert.mp hzD with h1 | h2
                  · exact Finset.disjoint_left.mp hDisjDC hwDcur (h1 ▸ hc0Ccur)
                  · exact (mem_erase.mp h2).1 rfl
                · rcases mem_insert.mp hzD with h1 | h2
                  · exact (mem_erase.mp hzC).1 h1
                  · exact Finset.disjoint_right.mp hDisjDC (mem_of_mem_erase hzC) (mem_of_mem_erase (mem_of_mem_erase h2))
                · rcases mem_insert.mp hzD with h1 | h2
                  · exact Finset.disjoint_left.mp hDisjCW' (h1 ▸ hc0Ccur) (hW0W hzW0)
                  · exact Finset.disjoint_left.mp hDisjDW' (mem_of_mem_erase (mem_of_mem_erase h2)) (hW0W hzW0)
              · rw [ite_eq_right hzD]
                by_cases hzW : z ∈ W \ W0
                · rw [ite_eq_left hzW]
                  refine iff_of_false (fun h => (mem_erase.mp (hφA z hzW)).1 h.2) ?_
                  rintro (rfl | rfl | hzC | hzW0)
                  · exact Finset.disjoint_left.mp hDisjDW' hvDcur (sdiff_subset hzW)
                  · exact Finset.disjoint_left.mp hDisjDW' hwDcur (sdiff_subset hzW)
                  · exact Finset.disjoint_left.mp hDisjCW' (mem_of_mem_erase hzC) (sdiff_subset hzW)
                  · exact (mem_sdiff.mp hzW).2 hzW0
                · rw [ite_eq_right hzW]; simp only [and_true, mem_erase]
                  constructor
                  · rintro ((hzD' | hzC) | hzW')
                    · by_cases h1 : z = v; exact Or.inl h1
                      by_cases h2 : z = w; exact Or.inr (Or.inl h2)
                      exact (hzD (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hzD'⟩⟩))).elim
                    · exact Or.inr (Or.inr (Or.inl ⟨fun e => hzD (e ▸ mem_insert_self c0 _), hzC⟩))
                    · exact Or.inr (Or.inr (Or.inr (by by_contra hnot; exact hzW (mem_sdiff.mpr ⟨hzW', hnot⟩))))
                  · rintro (rfl | rfl | ⟨_, hzC⟩ | hzW0)
                    · exact Or.inl (Or.inl hvDcur)
                    · exact Or.inl (Or.inl hwDcur)
                    · exact Or.inl (Or.inr hzC)
                    · exact Or.inr (hW0W hzW0)
            have hwnot : w ∉ (Ccur.erase c0) ∪ W0 := fun h => (mem_union.mp h).elim
              (fun hc => Finset.disjoint_left.mp hDisjDC hwDcur (mem_of_mem_erase hc))
              (fun hw => Finset.disjoint_left.mp hDisjDW' hwDcur (hW0W hw))
            have hvnot : v ∉ insert w ((Ccur.erase c0) ∪ W0) := fun h => (mem_insert.mp h).elim
              hvwne fun h2 => (mem_union.mp h2).elim
                (fun hc => Finset.disjoint_left.mp hDisjDC hvDcur (mem_of_mem_erase hc))
                (fun hw => Finset.disjoint_left.mp hDisjDW' hvDcur (hW0W hw))
            rw [heq, card_insert_of_notMem hvnot, card_insert_of_notMem hwnot,
              card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hW0W hDisjCW'),
              card_erase_of_mem hc0Ccur, hW0card]
            have hpos : 1 ≤ Ccur.card := card_pos.mpr ⟨c0, hc0Ccur⟩
            have := hp_ge2 S st.hSA; omega
          · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB (mem_sdiff.mp hαB).2
            have heq : colorClassOn (Dcur ∪ Ccur ∪ W) fRed (inaccEmb A hB j) = colorClassOn D'' g' j := by
              ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
              by_cases hzD : z ∈ D''
              · rw [ite_eq_left hzD]
                have hzIn : z ∈ Dcur ∪ Ccur := by
                  rcases mem_insert.mp hzD with rfl | h2
                  · exact mem_union_right _ hc0Ccur
                  · exact mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase h2))
                exact ⟨fun h => ⟨hzD, (inaccEmb A hB).injective h.2⟩,
                  fun h => ⟨Or.inl (mem_union.mp hzIn), congrArg (inaccEmb A hB) h.2⟩⟩
              · rw [ite_eq_right hzD]
                by_cases hzW : z ∈ W \ W0
                · rw [ite_eq_left hzW]
                  exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ mem_of_mem_erase (hφA z hzW)))
                    (fun h => hzD h.1)
                · rw [ite_eq_right hzW]
                  exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ st.hSA)) (fun h => hzD h.1)
            rw [heq, hg'Card j]
        · intro j hj
          have hEqClass : colorClassOn (Dcur ∪ Ccur ∪ W) fRed j = (W \ W0).filter (fun w => φ w = j) := by
            ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
            by_cases hzD : z ∈ D''
            · rw [ite_eq_left hzD]
              refine iff_of_false (fun h => inaccEmb_not_mem A hB (g' z) (h.2 ▸ mem_of_mem_erase hj)) fun h => ?_
              rcases mem_insert.mp hzD with rfl | h2
              · exact Finset.disjoint_left.mp hDisjCW' hc0Ccur (sdiff_subset h.1)
              · exact Finset.disjoint_left.mp hDisjDW' (mem_of_mem_erase (mem_of_mem_erase h2)) (sdiff_subset h.1)
            · rw [ite_eq_right hzD]
              by_cases hzW : z ∈ W \ W0
              · rw [ite_eq_left hzW]; exact ⟨fun h => ⟨hzW, h.2⟩, fun h => ⟨Or.inr (sdiff_subset hzW), h.2⟩⟩
              · rw [ite_eq_right hzW]
                exact iff_of_false (fun h => (mem_erase.mp hj).1 h.2.symm) (fun h => hzW h.1)
          refine ⟨?_, fun x hx z hz => hWzero x (sdiff_subset (mem_filter.mp (hEqClass ▸ hx)).1)
            z (mem_filter.mp (mem_sdiff.mp hz).1).1⟩
          rw [hEqClass, hφCard j hj]
          exact hp_add_core j (mem_of_mem_erase hj)
      | twoSoloSame Gcur decCur Dcur Ccur q recs v w c0 g j ot =>
        rw [hrun] at hout; dsimp only
        let : DecidableRel Gcur.Adj := decCur
        obtain ⟨hb3, hchain, hq, hDcard, hCcard, _, _, hvD, hwD, hc0CM, hvwne, hvwno, _, hvonly,
          hwc0, hwonly, hwDeg, hwWmiss, hvWle, hCWcur, hCind, hWind', hg, hjmiss, hot⟩ := hout
        have hvDcur : v ∈ Dcur := (mem_sdiff.mp hvD).1
        have hwDcur : w ∈ Dcur := (mem_sdiff.mp hwD).1
        have hc0Ccur : c0 ∈ Ccur := (mem_sdiff.mp hc0CM).1
        have hSub := delChain_subsets hchain
        have hDisjDC : Disjoint Dcur Ccur := Disjoint.mono hSub.1 hSub.2 hDisjDC0
        have hDisjDW' : Disjoint Dcur W := Disjoint.mono_left hSub.1 hDisjDW
        have hDisjCW' : Disjoint Ccur W := Disjoint.mono_left hSub.2 hDisjC0W
        have hDerc : (Dcur.erase v).card = b * q := by rw [card_erase_of_mem hvDcur, hDcard]; omega
        have hgCard : ∀ j' : Fin b, (colorClassOn (Dcur.erase v) g j').card = q :=
          equal_class_card Gcur (by omega) hDerc hg
        -- Pick any `j0 ∈ A.erase S` as the new short class `S' = j0`!
        have hErNe : (A.erase S).Nonempty := card_pos.mp (by rw [card_erase_of_mem st.hSA, hAeq]; omega)
        cases hj0hd : ((A.erase S).sort (· ≤ ·)).head? with
        | none =>
          exfalso
          obtain ⟨j1, hj1⟩ := hErNe
          cases hls : (A.erase S).sort (· ≤ ·) with
          | nil => have := (Finset.mem_sort (· ≤ ·)).mpr hj1; rw [hls] at this; simp at this
          | cons _ _ => rw [hls] at hj0hd; simp at hj0hd
        | some j0 =>
          dsimp only
          have hj0 : j0 ∈ A.erase S := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_head? hj0hd)
          have hnonW : p S ≤ (W.filter (fun u => ¬ Gcur.Adj v u)).card := by
            have hsp := card_filter_add_card_filter_not (s := W) (p := Gcur.Adj v)
            omega
          set W0 := takeSubset (W.filter (fun u => ¬ Gcur.Adj v u)) (p S)
          have hW0sub : W0 ⊆ W.filter (fun u => ¬ Gcur.Adj v u) := takeSubset_subset _ _
          have hW0card : W0.card = p S := takeSubset_card hnonW
          have hW0W : W0 ⊆ W := Subset.trans hW0sub (filter_subset _ _)
          set d' : Fin r → ℕ := fun k => if k = j0 then p k - 1 else p k
          have hsumRest : ∑ k ∈ A.erase S, d' k = (W \ W0).card := by
            have h1 := add_sum_erase A p st.hSA
            rw [← add_sum_erase (A.erase S) d' hj0, ← add_sum_erase (A.erase S) p hj0] at *
            have hcongr : ∑ k ∈ (A.erase S).erase j0, d' k = ∑ k ∈ (A.erase S).erase j0, p k :=
              sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1
            rw [hcongr]; simp only [d', ite_eq_left rfl, card_sdiff_of_subset hW0W, hW0card]
            have := hp_ge2 j0 (mem_of_mem_erase hj0); omega
          obtain ⟨hφA, hφCard⟩ := distributeReserves_fn_spec S hsumRest
          set φ := distributeReserves_fn (W \ W0) (A.erase S) d' S
          let L' := inaccEmb A hB j
          set Lset := insert S (univ \ A)
          have hSnotB : S ∉ univ \ A := fun h => (mem_sdiff.mp h).2 st.hSA
          have hLcard : Lset.card = b + 1 := by rw [card_insert_of_notMem hSnotB, hB]
          let f1 : Fin n → Fin r := fun z =>
            if z = c0 then L'
            else if z ∈ Dcur.erase v then inaccEmb A hB (g z)
            else if z ∈ W \ W0 then φ z
            else S
          let f2 : Fin n → Fin r := Function.update f1 w S
          have hf1prop : IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r f1 := by
            intro x hx z hz hxz
            by_cases hxc : x = c0
            · subst x; have hzc : z ≠ c0 := (Gcur.ne_of_adj hxz).symm
              simp only [f1, ite_eq_left rfl, ite_eq_right hzc]
              by_cases hzEr : z ∈ Dcur.erase v
              · rw [ite_eq_left hzEr]; intro e
                exact hjmiss z (mem_filter.mpr ⟨hzEr, ((inaccEmb A hB).injective e).symm⟩) hxz
              · rw [ite_eq_right hzEr]
                by_cases hzW : z ∈ W \ W0
                · rw [ite_eq_left hzW]; exact fun e => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = φ z from e) ▸ mem_of_mem_erase (hφA z hzW))
                · rw [ite_eq_right hzW]; exact fun e => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = S from e) ▸ st.hSA)
            · by_cases hzc : z = c0
              · subst z; simp only [f1, ite_eq_right hxc, ite_eq_left rfl]
                by_cases hxEr : x ∈ Dcur.erase v
                · rw [ite_eq_left hxEr]; intro e
                  exact hjmiss x (mem_filter.mpr ⟨hxEr, (inaccEmb A hB).injective e⟩) hxz.symm
                · rw [ite_eq_right hxEr]
                  by_cases hxW : x ∈ W \ W0
                  · rw [ite_eq_left hxW]; exact fun e => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = φ x from e.symm) ▸ mem_of_mem_erase (hφA x hxW))
                  · rw [ite_eq_right hxW]; exact fun e => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = S from e.symm) ▸ st.hSA)
              · simp only [f1, ite_eq_right hxc, ite_eq_right hzc]
                by_cases hxEr : x ∈ Dcur.erase v <;> by_cases hzEr : z ∈ Dcur.erase v
                · simp only [ite_eq_left hxEr, ite_eq_left hzEr]
                  exact fun e => hg.1 x hxEr z hzEr hxz ((inaccEmb A hB).injective e)
                · simp only [ite_eq_left hxEr, ite_eq_right hzEr]
                  by_cases hzW : z ∈ W \ W0
                  · rw [ite_eq_left hzW]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ mem_of_mem_erase (hφA z hzW))
                  · rw [ite_eq_right hzW]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ st.hSA)
                · simp only [ite_eq_right hxEr, ite_eq_left hzEr]
                  by_cases hxW : x ∈ W \ W0
                  · rw [ite_eq_left hxW]; exact fun e => inaccEmb_not_mem A hB (g z) (e.symm ▸ mem_of_mem_erase (hφA x hxW))
                  · rw [ite_eq_right hxW]; exact fun e => inaccEmb_not_mem A hB (g z) (e.symm ▸ st.hSA)
                · simp only [ite_eq_right hxEr, ite_eq_right hzEr]
                  by_cases hxW : x ∈ W \ W0 <;> by_cases hzW : z ∈ W \ W0
                  · exact (hWind' x (sdiff_subset hxW) z (sdiff_subset hzW) hxz).elim
                  · rw [ite_eq_left hxW, ite_eq_right hzW]; exact (mem_erase.mp (hφA x hxW)).1
                  · rw [ite_eq_right hxW, ite_eq_left hzW]; exact (mem_erase.mp (hφA z hzW)).1.symm
                  · rw [ite_eq_right hxW, ite_eq_right hzW]
                    have hxIn : x = v ∨ x ∈ Ccur.erase c0 ∨ x ∈ W0 := by
                      rcases mem_union.mp hx with hU12 | h
                      · rcases mem_union.mp hU12 with h | h
                        · left; by_contra hne; exact hxEr (mem_erase.mpr ⟨hne, h⟩)
                        · exact Or.inr (Or.inl (mem_erase.mpr ⟨hxc, h⟩))
                      · exact Or.inr (Or.inr (by by_contra hnot; exact hxW (mem_sdiff.mpr ⟨h, hnot⟩)))
                    have hzIn : z = v ∨ z ∈ Ccur.erase c0 ∨ z ∈ W0 := by
                      rcases mem_union.mp hz with hU12 | h
                      · rcases mem_union.mp hU12 with h | h
                        · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, h⟩)
                        · exact Or.inr (Or.inl (mem_erase.mpr ⟨hzc, h⟩))
                      · exact Or.inr (Or.inr (by by_contra hnot; exact hzW (mem_sdiff.mpr ⟨h, hnot⟩)))
                    rcases hxIn with rfl | hxC | hxW0 <;> rcases hzIn with rfl | hzC | hzW0
                    · exact (Gcur.loopless.irrefl _ hxz).elim
                    · exact (hvonly z hzC hxz).elim
                    · exact ((mem_filter.mp (hW0sub hzW0)).2 hxz).elim
                    · exact (hvonly x hxC hxz.symm).elim
                    · exact (hCind x (mem_of_mem_erase hxC) z (mem_of_mem_erase hzC) hxz).elim
                    · exact (hCWcur z (hW0W hzW0) x (mem_of_mem_erase hxC) hxz.symm).elim
                    · exact ((mem_filter.mp (hW0sub hxW0)).2 hxz.symm).elim
                    · exact (hCWcur x (hW0W hxW0) z (mem_of_mem_erase hzC) hxz).elim
                    · exact (hWind' x (hW0W hxW0) z (hW0W hzW0) hxz).elim
          have hf2prop : IsProperOn Gcur (Dcur ∪ Ccur ∪ W) r f2 := by
            intro x hx z hz hxz
            have hmissS : ∀ u ∈ Dcur ∪ Ccur ∪ W, Gcur.Adj w u → f1 u ≠ S := fun u hu hwu => by
              by_cases huc : u = c0
              · subst u; simp only [f1, ite_eq_left rfl]; exact fun e => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = S from e) ▸ st.hSA)
              · simp only [f1, ite_eq_right huc]
                by_cases huEr : u ∈ Dcur.erase v
                · rw [ite_eq_left huEr]; exact fun e => inaccEmb_not_mem A hB (g u) (e ▸ st.hSA)
                · rw [ite_eq_right huEr]
                  by_cases huW : u ∈ W \ W0
                  · rw [ite_eq_left huW]; exact (mem_erase.mp (hφA u huW)).1
                  · exfalso
                    rcases mem_union.mp hu with hU12 | huW'
                    · rcases mem_union.mp hU12 with huD | huC
                      · have huv : u = v := by by_contra hne; exact huEr (mem_erase.mpr ⟨hne, huD⟩)
                        exact hvwno (huv ▸ hwu.symm)
                      · exact hwonly u (mem_erase.mpr ⟨huc, huC⟩) hwu
                    · exact hwWmiss u huW' hwu
            by_cases hxw : x = w
            · subst x; have hzw : z ≠ w := (Gcur.ne_of_adj hxz).symm
              simp only [f2, Function.update_self, Function.update_of_ne hzw]; exact (hmissS z hz hxz).symm
            · by_cases hzw : z = w
              · subst z; simp only [f2, Function.update_of_ne hxw, Function.update_self]; exact hmissS x hx hxz.symm
              · simp only [f2, Function.update_of_ne hxw, Function.update_of_ne hzw]; exact hf1prop x hx z hz hxz
          obtain ⟨hagr0, hsame0, hf1₀p, hf2₀p, hf1₀L, hf1₀notL⟩ :=
            commonLiftChain_fn_spec hb3 hLcard hchain hwDcur hwDeg ⟨c0, hc0Ccur, hwc0⟩ f1 f2 hf1prop hf2prop
              (fun z hzw => by simp [f2, Function.update_of_ne hzw])
          set clRes := commonLiftChain_fn W b Lset w recs f1 f2
          set f1₀ := clRes.1
          set f2₀ := clRes.2
          set Dom := D ∪ C0 ∪ W
          have hDomSubV : Dom ⊆ V := union_subset (union_subset st.sub (Subset.trans sdiff_subset (Subset.trans (filter_subset _ _) sdiff_subset)))
            (Subset.trans hWsub sdiff_subset)
          have hVdiffDom : V \ Dom = (U \ W) \ colorClassOn U c S := by
            ext x; simp only [Dom, U, C0, core, mem_sdiff, mem_union, colorClassOn, mem_filter]
            constructor
            · rintro ⟨hxV, hnot⟩
              have hxD : x ∉ D := fun h => hnot (Or.inl (Or.inl h))
              have hxW : x ∉ W := fun h => hnot (Or.inr h)
              exact ⟨⟨⟨hxV, hxD⟩, hxW⟩, fun h => hnot (Or.inl (Or.inr ⟨h, hxW⟩))⟩
            · rintro ⟨⟨⟨hxV, hxD⟩, hxW⟩, hnotC0⟩
              refine ⟨hxV, ?_⟩
              rintro ((h | ⟨h, _⟩) | h)
              · exact hxD h
              · exact hnotC0 h
              · exact hxW h
          have hcOutA : ∀ z ∈ V \ Dom, c z ∈ A.erase S := fun z hz => by
            rw [hVdiffDom] at hz
            obtain ⟨hzUW, hzNotC0⟩ := mem_sdiff.mp hz
            have hzU : z ∈ U := (mem_sdiff.mp hzUW).1
            exact mem_erase.mpr ⟨fun e => hzNotC0 (mem_filter.mpr ⟨hzU, e⟩), st.colA z hzU⟩
          have hcOutNotL : ∀ z ∈ V \ Dom, c z ∉ Lset := fun z hz hL => by
            have h1 := hcOutA z hz
            rcases mem_insert.mp hL with h2 | h2
            · exact (mem_erase.mp h1).1 h2
            · exact (mem_sdiff.mp h2).2 (mem_of_mem_erase h1)
          have hf1_other : ∀ k ∈ A.erase S, colorClassOn (Dcur ∪ Ccur ∪ W) f1 k = (W \ W0).filter (fun u => φ u = k) := fun k hk => by
            ext z; simp only [colorClassOn, mem_filter, mem_union, f1]
            by_cases hzc : z = c0
            · subst z; rw [ite_eq_left rfl]
              exact iff_of_false (fun h => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = k from h.2) ▸ mem_of_mem_erase hk))
                (fun h => Finset.disjoint_left.mp hDisjCW' hc0Ccur (sdiff_subset h.1))
            · rw [ite_eq_right hzc]
              by_cases hzEr : z ∈ Dcur.erase v
              · rw [ite_eq_left hzEr]
                exact iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ mem_of_mem_erase hk))
                  (fun h => Finset.disjoint_left.mp hDisjDW' (mem_of_mem_erase hzEr) (sdiff_subset h.1))
              · rw [ite_eq_right hzEr]
                by_cases hzW : z ∈ W \ W0
                · rw [ite_eq_left hzW]; exact ⟨fun h => ⟨hzW, h.2⟩, fun h => ⟨Or.inr (sdiff_subset hzW), h.2⟩⟩
                · rw [ite_eq_right hzW]
                  exact iff_of_false (fun h => (mem_erase.mp hk).1 h.2.symm) (fun h => hzW h.1)
          have hf1_S : colorClassOn (Dcur ∪ Ccur ∪ W) f1 S = insert v ((Ccur.erase c0) ∪ W0) := by
            ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, f1]
            by_cases hzc : z = c0
            · subst z; rw [ite_eq_left rfl]
              exact iff_of_false (fun h => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = S from h.2) ▸ st.hSA))
                (by rintro (h | h | h)
                    · exact Finset.disjoint_right.mp hDisjDC hc0Ccur (h ▸ hvDcur)
                    · exact (mem_erase.mp h).1 rfl
                    · exact Finset.disjoint_left.mp hDisjCW' hc0Ccur (hW0W h))
            · rw [ite_eq_right hzc]
              by_cases hzEr : z ∈ Dcur.erase v
              · rw [ite_eq_left hzEr]
                refine iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ st.hSA)) ?_
                rintro (rfl | hzC | hzW0)
                · exact (mem_erase.mp hzEr).1 rfl
                · exact Finset.disjoint_left.mp hDisjDC (mem_of_mem_erase hzEr) (mem_of_mem_erase hzC)
                · exact Finset.disjoint_left.mp hDisjDW' (mem_of_mem_erase hzEr) (hW0W hzW0)
              · rw [ite_eq_right hzEr]
                by_cases hzW : z ∈ W \ W0
                · rw [ite_eq_left hzW]
                  refine iff_of_false (fun h => (mem_erase.mp (hφA z hzW)).1 h.2) ?_
                  rintro (rfl | hzC | hzW0)
                  · exact Finset.disjoint_left.mp hDisjDW' hvDcur (sdiff_subset hzW)
                  · exact Finset.disjoint_left.mp hDisjCW' (mem_of_mem_erase hzC) (sdiff_subset hzW)
                  · exact (mem_sdiff.mp hzW).2 hzW0
                · rw [ite_eq_right hzW]; simp only [and_true, mem_erase]
                  constructor
                  · rintro ((hzD | hzC) | hzW')
                    · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, hzD⟩)
                    · exact Or.inr (Or.inl ⟨hzc, hzC⟩)
                    · exact Or.inr (Or.inr (by by_contra hnot; exact hzW (mem_sdiff.mpr ⟨hzW', hnot⟩)))
                  · rintro (rfl | ⟨_, hzC⟩ | hzW0)
                    · exact Or.inl (Or.inl hvDcur)
                    · exact Or.inl (Or.inr hzC)
                    · exact Or.inr (hW0W hzW0)
          have hf1_Scard : (colorClassOn (Dcur ∪ Ccur ∪ W) f1 S).card = q := by
            have hvnot : v ∉ (Ccur.erase c0) ∪ W0 := fun h => (mem_union.mp h).elim
              (fun hc => Finset.disjoint_left.mp hDisjDC hvDcur (mem_of_mem_erase hc))
              (fun hw => Finset.disjoint_left.mp hDisjDW' hvDcur (hW0W hw))
            rw [hf1_S, card_insert_of_notMem hvnot,
              card_union_of_disjoint (Disjoint.mono (erase_subset _ _) hW0W hDisjCW'),
              card_erase_of_mem hc0Ccur, hW0card]
            have hpos : 1 ≤ Ccur.card := card_pos.mpr ⟨c0, hc0Ccur⟩; omega
          have hf1_B : ∀ j' : Fin b, (colorClassOn (Dcur ∪ Ccur ∪ W) f1 (inaccEmb A hB j')).card =
              q + if j' = j then 1 else 0 := fun j' => by
            have heq : colorClassOn (Dcur ∪ Ccur ∪ W) f1 (inaccEmb A hB j') =
                if j' = j then insert c0 (colorClassOn (Dcur.erase v) g j) else colorClassOn (Dcur.erase v) g j' := by
              ext z; simp only [colorClassOn, mem_filter, mem_union, f1]
              by_cases hzc : z = c0
              · subst z; rw [ite_eq_left rfl]
                by_cases hjj : j' = j
                · subst j'; rw [ite_eq_left rfl]; simp [hc0Ccur, L']
                · rw [ite_eq_right hjj]; simp [L', (inaccEmb A hB).injective.eq_iff, Ne.symm hjj,
                    show c0 ∉ Dcur.erase v from fun h => Finset.disjoint_right.mp hDisjDC hc0Ccur (mem_of_mem_erase h)]
              · rw [ite_eq_right hzc]
                by_cases hzEr : z ∈ Dcur.erase v
                · rw [ite_eq_left hzEr]
                  by_cases hjj : j' = j
                  · subst j'; rw [ite_eq_left rfl]; simp only [mem_insert, mem_filter]
                    exact ⟨fun h => Or.inr ⟨hzEr, (inaccEmb A hB).injective h.2⟩,
                      fun h => h.elim (fun e => (hzc e).elim) (fun ⟨_, h2⟩ => ⟨Or.inl (Or.inl (mem_of_mem_erase hzEr)), congrArg (inaccEmb A hB) h2⟩)⟩
                  · rw [ite_eq_right hjj]; simp only [mem_filter]
                    exact ⟨fun h => ⟨hzEr, (inaccEmb A hB).injective h.2⟩,
                      fun ⟨_, h2⟩ => ⟨Or.inl (Or.inl (mem_of_mem_erase hzEr)), congrArg (inaccEmb A hB) h2⟩⟩
                · rw [ite_eq_right hzEr]
                  by_cases hzW : z ∈ W \ W0
                  · rw [ite_eq_left hzW]
                    by_cases hjj : j' = j
                    · subst j'; rw [ite_eq_left rfl]; simp only [mem_insert, mem_filter]
                      exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ mem_of_mem_erase (hφA z hzW)))
                        (by rintro (h | ⟨h, _⟩); exact hzc h; exact hzEr h)
                    · rw [ite_eq_right hjj]; simp only [mem_filter]
                      exact iff_of_false (fun h => inaccEmb_not_mem A hB j' (h.2.symm ▸ mem_of_mem_erase (hφA z hzW))) (fun h => hzEr h.1)
                  · rw [ite_eq_right hzW]
                    by_cases hjj : j' = j
                    · subst j'; rw [ite_eq_left rfl]; simp only [mem_insert, mem_filter]
                      exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ st.hSA))
                        (by rintro (h | ⟨h, _⟩); exact hzc h; exact hzEr h)
                    · rw [ite_eq_right hjj]; simp only [mem_filter]
                      exact iff_of_false (fun h => inaccEmb_not_mem A hB j' (h.2.symm ▸ st.hSA)) (fun h => hzEr h.1)
            rw [heq]
            by_cases hjj : j' = j
            · subst j'; rw [ite_eq_left rfl, ite_eq_left rfl]
              have hc0not : c0 ∉ colorClassOn (Dcur.erase v) g j := fun h =>
                Finset.disjoint_right.mp hDisjDC hc0Ccur (mem_of_mem_erase (mem_filter.mp h).1)
              rw [card_insert_of_notMem hc0not, hgCard j]
            · rw [ite_eq_right hjj, ite_eq_right hjj, hgCard j', add_zero]
          let F1 : Fin n → Fin r := fun z => if z ∈ Dom then f1₀ z else c z
          have hF1prop : IsProperOn G V r F1 := by
            intro x hx z hz hxz
            by_cases hxD : x ∈ Dom <;> by_cases hzD : z ∈ Dom
            · simp only [F1, ite_eq_left hxD, ite_eq_left hzD]; exact hf1₀p x hxD z hzD hxz
            · simp only [F1, ite_eq_left hxD, ite_eq_right hzD]
              intro e
              have hzOut : z ∈ V \ Dom := mem_sdiff.mpr ⟨hz, hzD⟩
              have hczA : c z ∈ A.erase S := hcOutA z hzOut
              have hxIn : x ∈ colorClassOn (Dcur ∪ Ccur ∪ W) f1 (c z) := by
                rw [← hf1₀notL (c z) (hcOutNotL z hzOut)]; exact mem_filter.mpr ⟨hxD, e⟩
              rw [hf1_other (c z) hczA] at hxIn
              rw [hVdiffDom] at hzOut
              exact hWzero x (sdiff_subset (mem_filter.mp hxIn).1) z (mem_sdiff.mp (mem_sdiff.mp hzOut).1).1 hxz
            · simp only [F1, ite_eq_right hxD, ite_eq_left hzD]
              intro e
              have hxOut : x ∈ V \ Dom := mem_sdiff.mpr ⟨hx, hxD⟩
              have hcxA : c x ∈ A.erase S := hcOutA x hxOut
              have hzIn : z ∈ colorClassOn (Dcur ∪ Ccur ∪ W) f1 (c x) := by
                rw [← hf1₀notL (c x) (hcOutNotL x hxOut)]; exact mem_filter.mpr ⟨hzD, e.symm⟩
              rw [hf1_other (c x) hcxA] at hzIn
              rw [hVdiffDom] at hxOut
              exact hWzero z (sdiff_subset (mem_filter.mp hzIn).1) x (mem_sdiff.mp (mem_sdiff.mp hxOut).1).1 hxz.symm
            · simp only [F1, ite_eq_right hxD, ite_eq_right hzD]
              have hxOut : x ∈ V \ Dom := mem_sdiff.mpr ⟨hx, hxD⟩
              have hzOut : z ∈ V \ Dom := mem_sdiff.mpr ⟨hz, hzD⟩
              rw [hVdiffDom] at hxOut hzOut
              exact st.proper x (mem_sdiff.mp (mem_sdiff.mp hxOut).1).1 z (mem_sdiff.mp (mem_sdiff.mp hzOut).1).1 hxz
          have hF1classL : ∀ α ∈ Lset, colorClassOn V F1 α = colorClassOn Dom f1₀ α := fun α hα => by
            ext z; simp only [colorClassOn, mem_filter, F1]
            by_cases hzD : z ∈ Dom
            · simp [hzD, hDomSubV hzD]
            · rw [ite_eq_right hzD]; simp only [hzD, false_and, iff_false]
              rintro ⟨hzV, hcz⟩; exact hcOutNotL z (mem_sdiff.mpr ⟨hzV, hzD⟩) (hcz ▸ hα)
          have hF1classOther : ∀ k ∈ A.erase S,
              colorClassOn V F1 k = (W \ W0).filter (fun u => φ u = k) ∪ core k := fun k hk => by
            have hkNotL : k ∉ Lset := fun h => by
              rcases mem_insert.mp h with h1 | h2
              · exact (mem_erase.mp hk).1 h1
              · exact (mem_sdiff.mp h2).2 (mem_of_mem_erase hk)
            ext z; simp only [colorClassOn, mem_union, F1]
            rw [mem_filter]
            by_cases hzD : z ∈ Dom
            · rw [ite_eq_left hzD]
              have h1 : f1₀ z = k ↔ z ∈ (W \ W0).filter (fun u => φ u = k) := by
                rw [← hf1_other k hk, ← hf1₀notL k hkNotL]; simp [colorClassOn, hzD]
              have hnotCore : z ∉ core k := fun h => by
                obtain ⟨hzCk, hzNotW⟩ := mem_sdiff.mp h
                rcases mem_union.mp hzD with hDC | hW
                · rcases mem_union.mp hDC with hD | hC0
                  · exact (mem_sdiff.mp (mem_filter.mp hzCk).1).2 hD
                  · exact (mem_erase.mp hk).1 ((mem_filter.mp hzCk).2.symm.trans (mem_filter.mp (mem_sdiff.mp hC0).1).2)
                · exact hzNotW hW
              rw [h1]; exact ⟨fun ⟨_, h⟩ => Or.inl h, fun h => h.elim (fun h' => ⟨hDomSubV hzD, h'⟩) (fun h' => (hnotCore h').elim)⟩
            · rw [ite_eq_right hzD]
              have hnotW : z ∉ (W \ W0).filter (fun u => φ u = k) := fun h =>
                hzD (mem_union_right _ (sdiff_subset (mem_filter.mp h).1))
              constructor
              · rintro ⟨hzV, hcz⟩
                have hzOut : z ∈ V \ Dom := mem_sdiff.mpr ⟨hzV, hzD⟩
                rw [hVdiffDom] at hzOut
                exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hzOut).1).1, hcz⟩,
                  (mem_sdiff.mp (mem_sdiff.mp hzOut).1).2⟩)
              · rintro (h | h)
                · exact (hnotW h).elim
                · exact ⟨sdiff_subset (mem_filter.mp (mem_sdiff.mp h).1).1, (mem_filter.mp (mem_sdiff.mp h).1).2⟩
          have hj0L' : j0 ≠ L' := fun e => inaccEmb_not_mem A hB j (show L' ∈ A from e ▸ mem_of_mem_erase hj0)
          have hF1near : Near G V F1 s j0 L' := by
            refine ⟨hF1prop, hj0L', ?_, ?_, ?_⟩
            · rw [hF1classOther j0 hj0, card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
                (mem_sdiff.mp h2).2 (sdiff_subset (mem_filter.mp h1).1)), hφCard j0 hj0]
              simp only [d', ite_eq_left rfl]
              change (p j0 - 1) + (core j0).card + 1 = s
              have hc := hcore_card j0 (mem_of_mem_erase hj0)
              have hfull : (colorClassOn U c j0).card = s := st.full j0 hj0
              have hpj0 : p j0 = s - (core j0).card := rfl
              have := hp_ge2 j0 (mem_of_mem_erase hj0); omega
            · rw [hF1classL L' (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB j⟩)),
                hf1₀L L' (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB j⟩)),
                hf1_B j, ite_eq_left rfl]; omega
            · intro k hkj0 hkL'
              by_cases hkA : k ∈ A
              · by_cases hkS : k = S
                · subst k; rw [hF1classL S (mem_insert_self S _), hf1₀L S (mem_insert_self S _), hf1_Scard, hq]
                · rw [hF1classOther k (mem_erase.mpr ⟨hkS, hkA⟩),
                    card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
                      (mem_sdiff.mp h2).2 (sdiff_subset (mem_filter.mp h1).1)),
                    hφCard k (mem_erase.mpr ⟨hkS, hkA⟩)]
                  simp only [d', ite_eq_right hkj0]
                  change p k + (core k).card = s
                  have hc := hcore_card k hkA
                  have hfull : (colorClassOn U c k).card = s := st.full k (mem_erase.mpr ⟨hkS, hkA⟩)
                  have hpk : p k = s - (core k).card := rfl; omega
              · obtain ⟨j', rfl⟩ := inaccEmb_surj A hB hkA
                have hjj : j' ≠ j := fun e => hkL' (e ▸ rfl)
                rw [hF1classL (inaccEmb A hB j') (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB j'⟩)),
                  hf1₀L (inaccEmb A hB j') (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB j'⟩)),
                  hf1_B j', ite_eq_right hjj]; omega
          -- Every `k ∈ A.erase j0` has a reserve in `W` colored `k` in `F1`, and `colorClassOn V F1 j0 ⊆ U`, so `A ⊆ Acc(F1, j0)`!
          have hj0SubU : colorClassOn V F1 j0 ⊆ U := by
            rw [hF1classOther j0 hj0]
            exact union_subset (Subset.trans (filter_subset _ _) (Subset.trans sdiff_subset hWsub))
              (Subset.trans sdiff_subset (filter_subset _ _))
          have hAsubAcc : A ⊆ accessibleClasses G V r F1 j0 := by
            intro k hkA
            by_cases hkj0 : k = j0
            · subst k; exact (accessibleClasses_spec G V r F1 j0).1
            · by_contra hnotAcc
              have hexRes : ∃ u ∈ W, u ∈ colorClassOn V F1 k := by
                by_cases hkS : k = S
                · subst k
                  obtain ⟨u, huW0⟩ := card_pos.mp (show 0 < W0.card by rw [hW0card]; have := hp_ge2 S st.hSA; omega)
                  refine ⟨u, hW0W huW0, mem_filter.mpr ⟨hDomSubV (mem_union_right _ (hW0W huW0)), ?_⟩⟩
                  have huNotC0 : u ≠ c0 := fun e => Finset.disjoint_left.mp hDisjCW' hc0Ccur (e ▸ hW0W huW0)
                  have huNotEr : u ∉ Dcur.erase v := fun h => Finset.disjoint_left.mp hDisjDW' (mem_of_mem_erase h) (hW0W huW0)
                  have huNotDiff : u ∉ W \ W0 := fun h => (mem_sdiff.mp h).2 huW0
                  have huDom : u ∈ Dom := mem_union_right (D ∪ C0) (hW0W huW0)
                  simp only [F1, ite_eq_left huDom,
                    (hagr0 u (mem_union_right (Dcur ∪ Ccur) (hW0W huW0))).1,
                    f1, ite_eq_right huNotC0, ite_eq_right huNotEr, ite_eq_right huNotDiff]
                · have hkEr : k ∈ A.erase S := mem_erase.mpr ⟨hkS, hkA⟩
                  have hpos : 0 < ((W \ W0).filter (fun u => φ u = k)).card := by
                    rw [hφCard k hkEr]; simp only [d', ite_eq_right hkj0]; have := hp_ge2 k hkA; omega
                  obtain ⟨u, hu⟩ := card_pos.mp hpos
                  exact ⟨u, sdiff_subset (mem_filter.mp hu).1, (hF1classOther k hkEr).symm ▸ mem_union_left _ hu⟩
              obtain ⟨u, huW, huCol⟩ := hexRes
              obtain ⟨z, hz, huz⟩ := (accessibleClasses_spec G V r F1 j0).2.1 k hnotAcc j0
                (accessibleClasses_spec G V r F1 j0).1 u huCol
              exact hWzero u huW z (hj0SubU hz) huz
          -- `inaccEmb A hB (g w)` reaches `S ∈ Acc(F1, j0)` via `f2₀` properness!
          have hgwAcc : inaccEmb A hB (g w) ∈ accessibleClasses G V r F1 j0 := by
            have hwNotC0 : w ≠ c0 := fun e => Finset.disjoint_left.mp hDisjDC hwDcur (e ▸ hc0Ccur)
            have hwEr : w ∈ Dcur.erase v := mem_erase.mpr ⟨hvwne.symm, hwDcur⟩
            have hwDom : w ∈ Dom := mem_union_left _ (mem_union_left _ (hSub.1 hwDcur))
            have hwCol : w ∈ colorClassOn V F1 (inaccEmb A hB (g w)) := by
              refine mem_filter.mpr ⟨hDomSubV hwDom, ?_⟩
              simp only [F1, ite_eq_left hwDom, (hagr0 w (mem_union_left _ (mem_union_left _ hwDcur))).1,
                f1, ite_eq_right hwNotC0, ite_eq_left hwEr]
            by_contra hnot
            obtain ⟨u, hu, hwu⟩ := (accessibleClasses_spec G V r F1 j0).2.1 _ hnot S (hAsubAcc st.hSA) w hwCol
            rw [hF1classL S (mem_insert_self S _)] at hu
            obtain ⟨huDom, hfu⟩ := mem_filter.mp hu
            have huw : u ≠ w := (G.ne_of_adj hwu).symm
            have hf2w : f2₀ w = S := (hagr0 w (mem_union_left _ (mem_union_left _ hwDcur))).2.trans (Function.update_self w S f1)
            have hf2u : f2₀ u = S := (hsame0 u huw).symm.trans hfu
            exact hf2₀p w hwDom u huDom hwu (hf2w.trans hf2u.symm)
          have hlt : A.card < (accessibleClasses G V r F1 j0).card := by
            have h1 := card_le_card (insert_subset hgwAcc hAsubAcc)
            rw [card_insert_of_notMem (inaccEmb_not_mem A hB (g w))] at h1; omega
          exact ⟨⟨hF1near, hlt⟩, hot⟩
      | exhausted Gcur decCur Dcur Ccur q recs =>
        rw [hrun] at hout
        let : DecidableRel Gcur.Adj := decCur
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCert⟩ := hout
        exfalso
        -- Every `x ∈ M ⊆ C0` has `x ∉ W`, so `(D.filter (G.Adj x)).card ≤ r - 1 = 2 * b`!
        have hMsum : ∑ x ∈ M, (D.filter (G.Adj x)).card ≤ 2 * b * M.card := by
          calc ∑ x ∈ M, (D.filter (G.Adj x)).card ≤ ∑ _x ∈ M, 2 * b := sum_le_sum fun x hx => by
                have hxC0 : x ∈ C0 := (mem_filter.mp hx).1
                have hxU : x ∈ U := (mem_filter.mp (mem_sdiff.mp hxC0).1).1
                have hxNotW : x ∉ W := (mem_sdiff.mp hxC0).2
                have hdx : degIn G D x ≤ r := (degIn_mono G st.sub x).trans (hd x (sdiff_subset hxU))
                have hne : degIn G D x ≠ r := fun e => hxNotW (mem_filter.mpr ⟨hxU, e⟩)
                have : (D.filter (G.Adj x)).card = degIn G D x := rfl; omega
            _ = M.card * (2 * b) := by simp
            _ = 2 * b * M.card := Nat.mul_comm _ _
        have hMleC0 : M.card ≤ C0.card := card_le_card (filter_subset _ _)
        have hmul1 : 2 * b * (C0.card - M.card) + 2 * b * M.card = 2 * b * C0.card := by
          rw [← Nat.mul_add]; congr 1; omega
        have hIleD : I.card ≤ D.card := card_le_card (filter_subset _ _)
        have hpS2 : 2 ≤ p S := hp_ge2 S st.hSA
        have h2bC0 : 2 * b * C0.card + 4 * b ≤ 2 * b * s := by
          calc 2 * b * C0.card + 4 * b = 2 * b * (C0.card + 2) := by ring
            _ ≤ 2 * b * s := Nat.mul_le_mul_left (2 * b) (by omega)
        have h2D : 2 * (D.card - I.card) + 2 * I.card = 2 * b * s + 2 := by
          have hd0 := st.dcard
          have h2mul : 2 * (b * s + 1) = 2 * b * s + 2 := by ring
          omega
        have hIge : r ≤ I.card := by omega
        obtain ⟨I', hI'sub, hI'card⟩ := exists_subset_card_eq hIge
        obtain ⟨y0, hy0⟩ := card_pos.mp (show 0 < I'.card by omega)
        have hWcard : W.card = r := (hIprops y0 (hI'sub hy0)).2.2.2.1
        have hI'ind : IsIndep G I' := fun x hx y hy hxy => by
          have h0 : degIn G D x = 0 := (hIprops x (hI'sub hx)).1
          have hpos : 1 ≤ degIn G D x := card_pos.mpr ⟨y, (mem_nbrsIn G).mpr ⟨(mem_filter.mp (hI'sub hy)).1, hxy⟩⟩
          omega
        have hDisjWI' : Disjoint W I' := Disjoint.mono_right (Subset.trans hI'sub (filter_subset _ _)) hDisjDW.symm
        have hComp : IsBicliqueComp G V (W ∪ I') r :=
          ⟨union_subset (Subset.trans hWsub sdiff_subset) (Subset.trans hI'sub (Subset.trans (filter_subset _ _) st.sub)),
           W, I', hDisjWI', rfl, hWcard, hI'card, hWind, hI'ind,
           fun w hw y hy => ((hIprops y (hI'sub hy)).2.2.2.2 w hw).symm⟩
        exact hNoBic (W ∪ I') hComp

/-- Legacy wrapper for `solveBoundary` derived directly from `solveBoundary_fn_spec`. -/
theorem solveBoundary {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S : Fin r} {c : Fin n → Fin r}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (hAeq : A.card = b + 1) (hNoBic : NoBiclique G V r)
    (hFullPress : ∀ X ∈ A.erase S,
      2 * b * (movable G (V \ D) c A X).card + 2 ≤ ∑ x ∈ movable G (V \ D) c A X, degIn G D x)
    (oracle : 3 ≤ b → DivOracle n b) :
    ∃ (ex : PhaseExit n r) (calls : ℕ), ex.Valid G V A s ∧ calls ≤ 1 := by
  have h := solveBoundary_fn_spec G (hB := hB) st hd hStruct hAeq hNoBic hFullPress oracle
  exact ⟨(solveBoundary_fn G (s := s) V D A hB S c st.hb oracle).1, 1, h.1, le_rfl⟩

end KKMS.FixedBoundary
