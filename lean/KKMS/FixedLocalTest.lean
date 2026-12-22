module

public import KKMS.FixedLocalEngine

@[expose] public section

/-! Section 9.4 (`sec:fdlocal`) unmodified phase-state wrapper:
- `phaseToLocalState`: builds `LocalState G D (colorClassOn U c X) M ∅ ∅ b s` from `PhaseState`.
- `localTestOnTerminal`: runs `runLocalEngine_exists` on a terminal class `X` (or root `S` alone
  when `A = {S}`), converting all 4 non-exhausted exits via `liftChain` / `commonLiftChain` into
  a valid `PhaseExit` with `calls ≤ 1`, or returning the full exhaustion certificate (`eq:pressure`).
- `solveOneAcc`: unconditional closure of `a = 1` (`A = {S}`) with `calls ≤ 1`.
- `testAllLeavesLocal`: leaf sweep proving `a ≥ b + 1` and `≥ b` leaves unless a `PhaseExit` returns. -/

namespace KKMS.FixedLocalTest

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc FixedBalance
  FixedChains FixedChainLoop FixedLocalEngine

variable {n r s b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-! ### 1. Basic helpers & `LocalState` construction -/

lemma delChain_subsets {W I : Finset (Fin n)} {G0 Gcur : SimpleGraph (Fin n)}
    {D0 Dcur C0 Ccur : Finset (Fin n)} {recs : List (DelRec n)}
    (h : DelChainValid W I b G0 Gcur D0 Dcur C0 Ccur recs) :
    Dcur ⊆ D0 ∧ Ccur ⊆ C0 := by
  induction recs generalizing Gcur Dcur Ccur with
  | nil => obtain ⟨_, rfl, rfl⟩ := h; exact ⟨Subset.rfl, Subset.rfl⟩
  | cons dr tl ih =>
    obtain ⟨_, _, rfl, rfl, htl⟩ := h
    obtain ⟨hD, hC⟩ := ih htl
    exact ⟨Subset.trans sdiff_subset hD, Subset.trans (erase_subset _ _) hC⟩

lemma phaseToLocalState {V D : Finset (Fin n)} {A : Finset (Fin r)} {S X : Fin r}
    {c : Fin n → Fin r} (st : PhaseState G V A S b s c D)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hXA : X ∈ A)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b)) :
    let U := V \ D
    let C0 := colorClassOn U c X
    let M := if A = {S} then ∅ else movable G U c A X
    LocalState G D C0 M ∅ ∅ b s := by
  set U := V \ D
  set C0 := colorClassOn U c X
  set M := if A = {S} then ∅ else movable G U c A X
  have hDC : Disjoint D C0 := Finset.disjoint_left.mpr fun x hxD hxC =>
    (mem_sdiff.mp (mem_filter.mp hxC).1).2 hxD
  have hMC : M ⊆ C0 := by
    by_cases hAS : A = {S}
    · simp [M, hAS]
    · simp only [M, ite_eq_right hAS]; exact filter_subset _ _
  have hCdeg : ∀ x ∈ C0 \ M, degIn G D x ≤ b + 1 := by
    intro x hx
    obtain ⟨hxC0, hxNotM⟩ := mem_sdiff.mp hx
    by_cases hAS : A = {S}
    · have hA1 : A.card = 1 := by rw [hAS, card_singleton]
      have hxV : x ∈ V := sdiff_subset (mem_filter.mp hxC0).1
      have h1 : degIn G D x ≤ degIn G V x := degIn_mono G st.sub x
      have h2 := hd x hxV
      have hAb := st.hAb; omega
    · simp only [M, ite_eq_right hAS] at hxNotM
      exact st.immov_deg_in_D G hd hXA hxC0 hxNotM
  have hTot : ∀ y ∈ D \ ∅, degIn G D y + degIn G C0 y + degIn G ∅ y ≤ b + 1 := by
    intro y hy
    have hyD : y ∈ D := (mem_sdiff.mp hy).1
    have hsum : degIn G V y = degIn G D y + ∑ k ∈ A, degIn G (colorClassOn U c k) y := by
      have hsplit : degIn G U y + degIn G D y = degIn G V y := degIn_sdiff G st.sub y
      have hfib : degIn G U y = ∑ k ∈ A, degIn G (colorClassOn U c k) y := by
        unfold degIn
        have heq : nbrsIn G U y = (nbrsIn G U y).filter (fun w => c w ∈ A) := by
          ext w; simp only [mem_filter, mem_nbrsIn]
          exact ⟨fun h => ⟨h, st.colA w h.1⟩, fun h => h.1⟩
        rw [heq, ← sum_card_fiberwise_eq_card_filter (s := nbrsIn G U y) (t := A) (g := c)]
        refine sum_congr rfl fun k _ => ?_
        congr 1; ext w; simp [colorClassOn, mem_nbrsIn]; tauto
      omega
    have hrest : A.card - 1 ≤ ∑ k ∈ A.erase X, degIn G (colorClassOn U c k) y := by
      calc A.card - 1 = (A.erase X).card := (card_erase_of_mem hXA).symm
        _ = ∑ _k ∈ A.erase X, 1 := by simp
        _ ≤ ∑ k ∈ A.erase X, degIn G (colorClassOn U c k) y := sum_le_sum fun k hk => by
          obtain ⟨w, hw, hyw⟩ := st.contacts y hyD k (mem_of_mem_erase hk)
          exact card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, hyw⟩⟩
    have hsp : ∑ k ∈ A, degIn G (colorClassOn U c k) y =
        degIn G C0 y + ∑ k ∈ A.erase X, degIn G (colorClassOn U c k) y :=
      (add_sum_erase A _ hXA).symm
    have hdv := hd y (st.sub hyD)
    have hAb := st.hAb
    have hApos : 1 ≤ A.card := card_pos.mpr ⟨X, hXA⟩
    have h0 : degIn G ∅ y = 0 := by simp [degIn, nbrsIn]
    omega
  refine ⟨st.hb, hDC, disjoint_empty_right D, disjoint_empty_right C0, hMC, empty_subset D,
    fun _ h => by simp at h, st.dcard, fun y hy => st.deg_in_D G hd y hy, hCdeg, hTot,
    fun x hx y hy hxy => st.proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm),
    fun _ h => by simp at h, fun _ _ _ h => by simp at h, hStruct⟩

/-! ### 2. Computable unified equality exit lifter (`finishEqualUnmodified_fn`) -/

/-- Computable equality exit lifter from a reduced coloring `(c1, fRed)` via `liftChain_fn`. -/
def finishEqualUnmodified_fn (D C0 : Finset (Fin n)) (A : Finset (Fin r))
    (S X : Fin r) (b : ℕ) (recs : List (DelRec n))
    (c1 fRed : Fin n → Fin r) : Fin n → Fin r :=
  let Lset := insert X (univ \ A)
  let f0 := liftChain_fn ∅ b Lset recs fRed
  if A = {S} then f0 else fun z => if z ∈ D ∪ C0 then f0 z else c1 z

omit [DecidableRel G.Adj] in
set_option maxHeartbeats 900000 in
lemma finishEqualUnmodified_fn_spec_eq {V D Dcur Ccur : Finset (Fin n)} {A : Finset (Fin r)}
    {hB : (univ \ A).card = b} {S X : Fin r} {c : Fin n → Fin r}
    {Gcur : SimpleGraph (Fin n)} {q : ℕ} {recs : List (DelRec n)} {c1 fRed : Fin n → Fin r}
    (st : PhaseState G V A S b s c D)
    (hAS : A = {S}) (hXA : X ∈ A)
    (hchain : DelChainValid ∅ ∅ b G Gcur D Dcur (colorClassOn (V \ D) c X) Ccur recs)
    (hq : q + recs.length = s)
    (hfRedp : IsProperOn Gcur (Dcur ∪ Ccur) r fRed)
    (hfRedCard : ∀ α ∈ insert X (univ \ A), (colorClassOn (Dcur ∪ Ccur) fRed α).card = q) :
    IsEqualOn G V r (finishEqualUnmodified_fn D (colorClassOn (V \ D) c X) A S X b recs c1 fRed) := by
  set U := V \ D
  set C0 := colorClassOn U c X
  set Lset := insert X (univ \ A)
  have hXnotB : X ∉ univ \ A := fun h => (mem_sdiff.mp h).2 hXA
  have hLcard : Lset.card = b + 1 := by rw [card_insert_of_notMem hXnotB, hB]
  have hfRedp' : IsProperOn Gcur (Dcur ∪ Ccur ∪ ∅) r fRed := by simpa using hfRedp
  obtain ⟨_, hf0prop, hf0L, _⟩ := liftChain_fn_spec st.hb hLcard hchain fRed hfRedp'
  set f0 := liftChain_fn ∅ b Lset recs fRed
  have hVeq : V = D ∪ C0 := by
    ext x; simp only [mem_union, C0, colorClassOn, mem_filter, U, mem_sdiff]
    constructor
    · intro hxV
      by_cases hxD : x ∈ D; exact Or.inl hxD
      have hcx : c x = X := by
        have h1 := st.colA x (mem_sdiff.mpr ⟨hxV, hxD⟩)
        rw [hAS] at h1
        have hXS : X = S := by rw [hAS] at hXA; exact mem_singleton.mp hXA
        exact (mem_singleton.mp h1).trans hXS.symm
      exact Or.inr ⟨⟨hxV, hxD⟩, hcx⟩
    · rintro (hxD | ⟨⟨hxV, _⟩, _⟩); exact st.sub hxD; exact hxV
  unfold finishEqualUnmodified_fn
  rw [ite_eq_left hAS]
  refine ⟨?_, ?_⟩
  · rw [hVeq]; simpa using hf0prop
  · have hallL : ∀ k : Fin r, k ∈ Lset := fun k => by
      by_cases hkA : k ∈ A
      · rw [hAS] at hkA hXA
        have hkX : k = X := (mem_singleton.mp hkA).trans (mem_singleton.mp hXA).symm
        exact hkX ▸ mem_insert_self X _
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ k, hkA⟩)
    have hcard : ∀ k : Fin r, (colorClassOn V f0 k).card = s := fun k => by
      rw [hVeq]
      have h1 := hf0L k (hallL k)
      simp only [union_empty] at h1
      rw [h1, hfRedCard k (hallL k), hq]
    intro i j; rw [hcard i, hcard j]

set_option maxHeartbeats 900000 in
lemma finishEqualUnmodified_fn_spec_ne {V D Dcur Ccur : Finset (Fin n)} {A : Finset (Fin r)}
    {hB : (univ \ A).card = b} {S X : Fin r} {c : Fin n → Fin r}
    {Gcur : SimpleGraph (Fin n)} {q : ℕ} {recs : List (DelRec n)} {m : Fin n}
    {c1 fRed : Fin n → Fin r}
    (st : PhaseState G V A S b s c D)
    (hAS : A ≠ {S}) (hXA : X ∈ A)
    (hchain : DelChainValid ∅ ∅ b G Gcur D Dcur (colorClassOn (V \ D) c X) Ccur recs)
    (hq : q + recs.length = s)
    (hmMov : m ∈ movable G (V \ D) c A X)
    (hmCcur : m ∈ Ccur)
    (hc1p : IsProperOn G (V \ D) r c1) (hc1A : ∀ z ∈ V \ D, c1 z ∈ A)
    (hc1X : colorClassOn (V \ D) c1 X = (colorClassOn (V \ D) c X).erase m)
    (hc1rest : ∀ k ∈ A.erase X, (colorClassOn (V \ D) c1 k).card = s)
    (hfRedp : IsProperOn Gcur (Dcur ∪ Ccur) r fRed)
    (hfRedm : fRed m = c1 m)
    (hfRedL : ∀ z ∈ (Dcur ∪ Ccur).erase m, fRed z ∈ insert X (univ \ A))
    (hfRedCard : ∀ α ∈ insert X (univ \ A), (colorClassOn (Dcur ∪ Ccur) fRed α).card = q) :
    IsEqualOn G V r (finishEqualUnmodified_fn D (colorClassOn (V \ D) c X) A S X b recs c1 fRed) := by
  set U := V \ D
  set C0 := colorClassOn U c X
  set Lset := insert X (univ \ A)
  have hXnotB : X ∉ univ \ A := fun h => (mem_sdiff.mp h).2 hXA
  have hLcard : Lset.card = b + 1 := by rw [card_insert_of_notMem hXnotB, hB]
  have hDC0subV : D ∪ C0 ⊆ V := union_subset st.sub (Subset.trans (filter_subset _ _) sdiff_subset)
  have hUrestEq : V \ (D ∪ C0) = U \ C0 := by
    ext x; simp only [U, mem_sdiff, mem_union]; tauto
  have hmC0 : m ∈ C0 := (mem_filter.mp hmMov).1
  have hmU : m ∈ U := (mem_filter.mp hmC0).1
  have hc1mNeX : c1 m ≠ X := fun e => by
    have hmX : m ∈ colorClassOn U c1 X := mem_filter.mpr ⟨hmU, e⟩
    rw [hc1X] at hmX; exact (mem_erase.mp hmX).1 rfl
  have hfRedp' : IsProperOn Gcur (Dcur ∪ Ccur ∪ ∅) r fRed := by simpa using hfRedp
  obtain ⟨_, hf0prop, hf0L, hf0notL⟩ := liftChain_fn_spec st.hb hLcard hchain fRed hfRedp'
  set f0 := liftChain_fn ∅ b Lset recs fRed
  simp only [union_empty] at hf0prop hf0L hf0notL
  unfold finishEqualUnmodified_fn
  rw [ite_eq_right hAS]
  set F : Fin n → Fin r := fun z => if z ∈ D ∪ C0 then f0 z else c1 z
  have hnotL_class : ∀ k, k ∉ Lset → colorClassOn (D ∪ C0) f0 k = if k = c1 m then {m} else ∅ := fun k hk => by
    rw [hf0notL k hk]
    ext z; simp only [colorClassOn, mem_filter]
    by_cases hkm : k = c1 m
    · subst k; rw [ite_eq_left rfl]; simp only [mem_singleton]
      constructor
      · rintro ⟨hz, hfz⟩
        by_contra hzm
        exact hk (hfz ▸ hfRedL z (mem_erase.mpr ⟨hzm, hz⟩))
      · rintro rfl; exact ⟨mem_union_right _ hmCcur, hfRedm⟩
    · rw [ite_eq_right hkm]; simp only [notMem_empty, iff_false]
      rintro ⟨hz, hfz⟩
      by_cases hzm : z = m
      · subst z; exact hkm (hfz.symm.trans hfRedm)
      · exact hk (hfz ▸ hfRedL z (mem_erase.mpr ⟨hzm, hz⟩))
  have hc1_out_notL : ∀ z ∈ U \ C0, c1 z ∉ Lset := fun z hz hL => by
    have hzU : z ∈ U := (mem_sdiff.mp hz).1
    have hzNotC0 : z ∉ C0 := (mem_sdiff.mp hz).2
    rcases mem_insert.mp hL with h1 | h2
    · have : z ∈ colorClassOn U c1 X := mem_filter.mpr ⟨hzU, h1⟩
      rw [hc1X] at this; exact hzNotC0 (mem_of_mem_erase this)
    · exact (mem_sdiff.mp h2).2 (hc1A z hzU)
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxDC : x ∈ D ∪ C0 <;> by_cases hyDC : y ∈ D ∪ C0
    · simp only [F, ite_eq_left hxDC, ite_eq_left hyDC]; exact hf0prop x hxDC y hyDC hxy
    · simp only [F, ite_eq_left hxDC, ite_eq_right hyDC]
      have hyUrest : y ∈ U \ C0 := hUrestEq ▸ mem_sdiff.mpr ⟨hy, hyDC⟩
      intro e
      have hxIn : x ∈ colorClassOn (D ∪ C0) f0 (c1 y) := mem_filter.mpr ⟨hxDC, e⟩
      rw [hnotL_class (c1 y) (hc1_out_notL y hyUrest)] at hxIn
      by_cases hcm : c1 y = c1 m
      · rw [ite_eq_left hcm] at hxIn
        have hxm : x = m := mem_singleton.mp hxIn
        subst x; exact hc1p m hmU y (mem_sdiff.mp hyUrest).1 hxy hcm.symm
      · rw [ite_eq_right hcm] at hxIn; simp at hxIn
    · simp only [F, ite_eq_right hxDC, ite_eq_left hyDC]
      have hxUrest : x ∈ U \ C0 := hUrestEq ▸ mem_sdiff.mpr ⟨hx, hxDC⟩
      intro e
      have hyIn : y ∈ colorClassOn (D ∪ C0) f0 (c1 x) := mem_filter.mpr ⟨hyDC, e.symm⟩
      rw [hnotL_class (c1 x) (hc1_out_notL x hxUrest)] at hyIn
      by_cases hcm : c1 x = c1 m
      · rw [ite_eq_left hcm] at hyIn
        have hym : y = m := mem_singleton.mp hyIn
        subst y; exact hc1p x (mem_sdiff.mp hxUrest).1 m hmU hxy hcm
      · rw [ite_eq_right hcm] at hyIn; simp at hyIn
    · simp only [F, ite_eq_right hxDC, ite_eq_right hyDC]
      exact hc1p x (mem_sdiff.mp (hUrestEq ▸ mem_sdiff.mpr ⟨hx, hxDC⟩)).1
        y (mem_sdiff.mp (hUrestEq ▸ mem_sdiff.mpr ⟨hy, hyDC⟩)).1 hxy
  · have hcard : ∀ k : Fin r, (colorClassOn V F k).card = s := fun k => by
      by_cases hkL : k ∈ Lset
      · have heq : colorClassOn V F k = colorClassOn (D ∪ C0) f0 k := by
          ext z; simp only [colorClassOn, mem_filter, F]
          by_cases hzDC : z ∈ D ∪ C0
          · simp [hzDC, hDC0subV hzDC]
          · rw [ite_eq_right hzDC]; simp only [hzDC, false_and, iff_false]
            intro ⟨hzV, hcz⟩
            exact hc1_out_notL z (hUrestEq ▸ mem_sdiff.mpr ⟨hzV, hzDC⟩) (hcz ▸ hkL)
        rw [heq, hf0L k hkL, hfRedCard k hkL, hq]
      · have hkA : k ∈ A.erase X := mem_erase.mpr
          ⟨fun e => hkL (e ▸ mem_insert_self X _), by
            by_contra hnotA; exact hkL (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ k, hnotA⟩))⟩
        have heq : colorClassOn V F k = colorClassOn U c1 k := by
          ext z; simp only [colorClassOn, mem_filter, F]
          by_cases hzDC : z ∈ D ∪ C0
          · rw [ite_eq_left hzDC]
            have h1 : f0 z = k ↔ z ∈ colorClassOn (D ∪ C0) f0 k := by simp [colorClassOn, hzDC]
            rw [h1, hnotL_class k hkL]
            by_cases hkm : k = c1 m
            · subst k; rw [ite_eq_left rfl, mem_singleton]
              constructor
              · rintro ⟨_, rfl⟩; exact ⟨hmU, rfl⟩
              · rintro ⟨hzU, hcz⟩
                refine ⟨hDC0subV hzDC, ?_⟩
                have hzC0 : z ∈ C0 := (mem_union.mp hzDC).resolve_left (mem_sdiff.mp hzU).2
                by_contra hzm
                have hzX : z ∈ colorClassOn U c1 X := hc1X ▸ mem_erase.mpr ⟨hzm, hzC0⟩
                exact hc1mNeX (hcz.symm.trans (mem_filter.mp hzX).2)
            · rw [ite_eq_right hkm]; simp only [notMem_empty, and_false, false_iff]
              rintro ⟨hzU, hcz⟩
              have hzC0 : z ∈ C0 := (mem_union.mp hzDC).resolve_left (mem_sdiff.mp hzU).2
              by_cases hzm : z = m
              · subst z; exact hkm hcz.symm
              · have hzX : z ∈ colorClassOn U c1 X := hc1X ▸ mem_erase.mpr ⟨hzm, hzC0⟩
                exact (mem_erase.mp hkA).1 (hcz.symm.trans (mem_filter.mp hzX).2)
          · rw [ite_eq_right hzDC]
            exact and_congr_left fun _ => ⟨fun hzV => (mem_sdiff.mp (hUrestEq ▸ mem_sdiff.mpr ⟨hzV, hzDC⟩)).1,
              fun hzU => sdiff_subset hzU⟩
        rw [heq]; exact hc1rest k hkA
    intro i j; rw [hcard i, hcard j]

/-! ### 3. Computable modular exit handlers for the 4 non-exhausted `LocalOut` branches -/

def localExit_miss_fn (V D Dcur : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S X : Fin r) (t : Tree r) (c : Fin n → Fin r)
    (recs : List (DelRec n)) (v : Fin n) (g : Fin n → Fin b) : PhaseExit n r :=
  let U := V \ D
  let C0 := colorClassOn U c X
  if A = {S} then
    let fRed : Fin n → Fin r := fun z => if z ∈ Dcur.erase v then inaccEmb A hB (g z) else X
    PhaseExit.equal (finishEqualUnmodified_fn D C0 A S X b recs c fRed)
  else
    match ((movable G U c A X).sort (· ≤ ·)).head? with
    | none => PhaseExit.equal c
    | some m =>
      let c1 := (exportFromTerminal G U c A S t X m).getD c
      let fRed : Fin n → Fin r := fun z =>
        if z = m then c1 m else if z ∈ Dcur.erase v then inaccEmb A hB (g z) else X
      PhaseExit.equal (finishEqualUnmodified_fn D C0 A S X b recs c1 fRed)

set_option maxHeartbeats 900000 in
lemma localExit_miss_fn_spec {V D Dcur Ccur : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S X : Fin r} {t : Tree r} {c : Fin n → Fin r} {Gcur : SimpleGraph (Fin n)} {q : ℕ}
    {recs : List (DelRec n)} {v : Fin n} {g : Fin n → Fin b}
    (st : PhaseState G V A S b s c D)
    (hTerm : (A = {S} ∧ X = S) ∨ (X ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D) c) t ∧ X ∉ internal A S t))
    (hchain : DelChainValid ∅ ∅ b G Gcur D Dcur (colorClassOn (V \ D) c X) Ccur recs)
    (hq : q + recs.length = s) (hDcard : Dcur.card = b * q + 1)
    (hCcard : Ccur.card + recs.length = (colorClassOn (V \ D) c X).card)
    (hMsub : (if A = {S} then ∅ else movable G (V \ D) c A X) ⊆ Ccur)
    (hvDcur : v ∈ Dcur) (hvmiss : ∀ c' ∈ Ccur, ¬ Gcur.Adj v c')
    (hCind : IsIndep Gcur Ccur) (hg : IsEqualOn Gcur (Dcur.erase v) b g) :
    (localExit_miss_fn G V D Dcur A hB S X t c recs v g).Valid G V A s := by
  set U := V \ D
  set C0 := colorClassOn U c X
  have hXA : X ∈ A := hTerm.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ mem_singleton_self S) (fun h => mem_of_mem_erase h.1)
  have hDercard : (Dcur.erase v).card = b * q := by rw [card_erase_of_mem hvDcur, hDcard]; omega
  have hgCard : ∀ j : Fin b, (colorClassOn (Dcur.erase v) g j).card = q :=
    equal_class_card Gcur (by have := st.hb; omega) hDercard hg
  have hSub := delChain_subsets hchain
  have hDisjDC : Disjoint Dcur Ccur :=
    Disjoint.mono hSub.1 hSub.2 (Finset.disjoint_left.mpr fun x hxD hxC =>
      (mem_sdiff.mp (mem_filter.mp hxC).1).2 hxD)
  unfold localExit_miss_fn
  by_cases hAS : A = {S}
  · rw [ite_eq_left hAS]
    have hXS : X = S := by rw [hAS] at hXA; exact mem_singleton.mp hXA
    have hC0c : C0.card + 1 = s := by
      change (colorClassOn U c X).card + 1 = s; rw [hXS]; exact st.short
    have hCc : Ccur.card + 1 = q := by omega
    let fRed : Fin n → Fin r := fun z => if z ∈ Dcur.erase v then inaccEmb A hB (g z) else X
    refine finishEqualUnmodified_fn_spec_eq G (hB := hB) st hAS hXA hchain hq ?_ ?_
    · intro x hx y hy hxy
      by_cases hxEr : x ∈ Dcur.erase v <;> by_cases hyEr : y ∈ Dcur.erase v
      · simp only [ite_eq_left hxEr, ite_eq_left hyEr]
        exact fun e => hg.1 x hxEr y hyEr hxy ((inaccEmb A hB).injective e)
      · simp only [ite_eq_left hxEr, ite_eq_right hyEr]
        exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ hXA)
      · simp only [ite_eq_right hxEr, ite_eq_left hyEr]
        exact fun e => inaccEmb_not_mem A hB (g y) (e.symm ▸ hXA)
      · simp only [ite_eq_right hxEr, ite_eq_right hyEr]
        have hxIn : x = v ∨ x ∈ Ccur := by
          rcases mem_union.mp hx with h | h
          · left; by_contra hne; exact hxEr (mem_erase.mpr ⟨hne, h⟩)
          · exact Or.inr h
        have hyIn : y = v ∨ y ∈ Ccur := by
          rcases mem_union.mp hy with h | h
          · left; by_contra hne; exact hyEr (mem_erase.mpr ⟨hne, h⟩)
          · exact Or.inr h
        rcases hxIn with rfl | hxC <;> rcases hyIn with rfl | hyC
        · exact (Gcur.loopless.irrefl _ hxy).elim
        · exact (hvmiss y hyC hxy).elim
        · exact (hvmiss x hxC hxy.symm).elim
        · exact (hCind x hxC y hyC hxy).elim
    · intro α hα
      rcases mem_insert.mp hα with hαX | hαB
      · subst α
        have heq : colorClassOn (Dcur ∪ Ccur) fRed X = insert v Ccur := by
          ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, fRed]
          by_cases hzEr : z ∈ Dcur.erase v
          · rw [ite_eq_left hzEr]
            exact iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ hXA))
              (by rintro (rfl | hzC); exact (mem_erase.mp hzEr).1 rfl
                  exact Finset.disjoint_left.mp hDisjDC (mem_of_mem_erase hzEr) hzC)
          · rw [ite_eq_right hzEr]; simp only [and_true]
            constructor
            · rintro (hzD | hzC)
              · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, hzD⟩)
              · exact Or.inr hzC
            · rintro (rfl | hzC); exact Or.inl hvDcur; exact Or.inr hzC
        rw [heq, card_insert_of_notMem (Finset.disjoint_left.mp hDisjDC hvDcur), hCc]
      · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB (mem_sdiff.mp hαB).2
        have heq : colorClassOn (Dcur ∪ Ccur) fRed (inaccEmb A hB j) = colorClassOn (Dcur.erase v) g j := by
          ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
          by_cases hzEr : z ∈ Dcur.erase v
          · rw [ite_eq_left hzEr]
            exact ⟨fun h => ⟨hzEr, (inaccEmb A hB).injective h.2⟩,
              fun h => ⟨Or.inl (mem_of_mem_erase hzEr), congrArg (inaccEmb A hB) h.2⟩⟩
          · rw [ite_eq_right hzEr]
            exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ hXA)) (fun h => hzEr h.1)
        rw [heq, hgCard j]
  · rw [ite_eq_right hAS]
    have hT := hTerm.resolve_left fun ⟨h1, _⟩ => hAS h1
    cases hhd : ((movable G U c A X).sort (· ≤ ·)).head? with
    | none =>
      exfalso
      obtain ⟨m0, hm0⟩ := movable_nonempty_of_valid G hT.2.1 hT.1
      have hne : (movable G U c A X).sort (· ≤ ·) ≠ [] := by
        intro hnil
        have := (Finset.mem_sort (· ≤ ·)).mpr hm0
        rw [hnil] at this; simp at this
      cases hls : (movable G U c A X).sort (· ≤ ·) with
      | nil => exact hne hls
      | cons _ _ => rw [hls] at hhd; simp at hhd
    | some m =>
      dsimp only
      have hmMov : m ∈ movable G U c A X :=
        (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_head? hhd)
      have hmCcur : m ∈ Ccur := by have h1 := hMsub; rw [ite_eq_right hAS] at h1; exact h1 hmMov
      obtain ⟨c1, hc1eq, hc1p, hc1A, hc1X, _, hc1rest⟩ := exportFromTerminal_spec G st hT.2.1 hT.1 hT.2.2 hmMov
      rw [hc1eq]; dsimp only [Option.getD_some]
      have hC0c : C0.card = s := st.full X hT.1
      have hCc : Ccur.card = q := by omega
      have hc1mNeX : c1 m ≠ X := fun e => by
        have hmX : m ∈ colorClassOn U c1 X := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hmMov).1).1, e⟩
        rw [hc1X] at hmX; exact (mem_erase.mp hmX).1 rfl
      have hc1mA : c1 m ∈ A := hc1A m (mem_filter.mp (mem_filter.mp hmMov).1).1
      let fRed : Fin n → Fin r := fun z =>
        if z = m then c1 m else if z ∈ Dcur.erase v then inaccEmb A hB (g z) else X
      refine finishEqualUnmodified_fn_spec_ne G (hB := hB) st hAS hXA hchain hq hmMov hmCcur
        hc1p hc1A hc1X hc1rest ?_ (by simp) ?_ ?_
      · intro x hx y hy hxy
        by_cases hxm : x = m
        · subst x; have hym : y ≠ m := (Gcur.ne_of_adj hxy).symm
          simp only [ite_true, ite_eq_right hym]
          by_cases hyEr : y ∈ Dcur.erase v
          · rw [ite_eq_left hyEr]; exact fun e => inaccEmb_not_mem A hB (g y) (e.symm ▸ hc1mA)
          · rw [ite_eq_right hyEr]; exact hc1mNeX
        · by_cases hym : y = m
          · subst y; simp only [ite_eq_right hxm, ite_true]
            by_cases hxEr : x ∈ Dcur.erase v
            · rw [ite_eq_left hxEr]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ hc1mA)
            · rw [ite_eq_right hxEr]; exact hc1mNeX.symm
          · simp only [ite_eq_right hxm, ite_eq_right hym]
            by_cases hxEr : x ∈ Dcur.erase v <;> by_cases hyEr : y ∈ Dcur.erase v
            · simp only [ite_eq_left hxEr, ite_eq_left hyEr]
              exact fun e => hg.1 x hxEr y hyEr hxy ((inaccEmb A hB).injective e)
            · simp only [ite_eq_left hxEr, ite_eq_right hyEr]
              exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ hXA)
            · simp only [ite_eq_right hxEr, ite_eq_left hyEr]
              exact fun e => inaccEmb_not_mem A hB (g y) (e.symm ▸ hXA)
            · simp only [ite_eq_right hxEr, ite_eq_right hyEr]
              have hxIn : x = v ∨ x ∈ Ccur := by
                rcases mem_union.mp hx with h | h
                · left; by_contra hne; exact hxEr (mem_erase.mpr ⟨hne, h⟩)
                · exact Or.inr h
              have hyIn : y = v ∨ y ∈ Ccur := by
                rcases mem_union.mp hy with h | h
                · left; by_contra hne; exact hyEr (mem_erase.mpr ⟨hne, h⟩)
                · exact Or.inr h
              rcases hxIn with rfl | hxC <;> rcases hyIn with rfl | hyC
              · exact (Gcur.loopless.irrefl _ hxy).elim
              · exact (hvmiss y hyC hxy).elim
              · exact (hvmiss x hxC hxy.symm).elim
              · exact (hCind x hxC y hyC hxy).elim
      · intro z hz; obtain ⟨hzm, _⟩ := mem_erase.mp hz
        simp only [ite_eq_right hzm]
        by_cases hzEr : z ∈ Dcur.erase v
        · rw [ite_eq_left hzEr]; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB (g z)⟩)
        · rw [ite_eq_right hzEr]; exact mem_insert_self X _
      · intro α hα
        rcases mem_insert.mp hα with hαX | hαB
        · subst α
          have heq : colorClassOn (Dcur ∪ Ccur) fRed X = insert v (Ccur.erase m) := by
            ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, fRed]
            by_cases hzm : z = m
            · subst z; rw [ite_eq_left rfl]
              exact iff_of_false (fun h => hc1mNeX h.2)
                (by rintro (h | h); exact Finset.disjoint_right.mp hDisjDC hmCcur (h ▸ hvDcur)
                    exact (mem_erase.mp h).1 rfl)
            · rw [ite_eq_right hzm]
              by_cases hzEr : z ∈ Dcur.erase v
              · rw [ite_eq_left hzEr]
                exact iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ hXA))
                  (by rintro (rfl | hzC); exact (mem_erase.mp hzEr).1 rfl
                      exact Finset.disjoint_left.mp hDisjDC (mem_of_mem_erase hzEr) (mem_of_mem_erase hzC))
              · rw [ite_eq_right hzEr]; simp only [and_true, mem_erase]
                constructor
                · rintro (hzD | hzC)
                  · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, hzD⟩)
                  · exact Or.inr ⟨hzm, hzC⟩
                · rintro (rfl | ⟨_, hzC⟩); exact Or.inl hvDcur; exact Or.inr hzC
          have hvnot : v ∉ Ccur.erase m := fun h => Finset.disjoint_left.mp hDisjDC hvDcur (mem_of_mem_erase h)
          rw [heq, card_insert_of_notMem hvnot, card_erase_of_mem hmCcur, hCc]
          have hpos : 1 ≤ Ccur.card := card_pos.mpr ⟨m, hmCcur⟩; omega
        · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB (mem_sdiff.mp hαB).2
          have heq : colorClassOn (Dcur ∪ Ccur) fRed (inaccEmb A hB j) = colorClassOn (Dcur.erase v) g j := by
            ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
            by_cases hzm : z = m
            · subst z; rw [ite_eq_left rfl]
              exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2 ▸ hc1mA))
                (fun h => Finset.disjoint_left.mp hDisjDC (mem_of_mem_erase h.1) hmCcur)
            · rw [ite_eq_right hzm]
              by_cases hzEr : z ∈ Dcur.erase v
              · rw [ite_eq_left hzEr]
                exact ⟨fun h => ⟨hzEr, (inaccEmb A hB).injective h.2⟩,
                  fun h => ⟨Or.inl (mem_of_mem_erase hzEr), congrArg (inaccEmb A hB) h.2⟩⟩
              · rw [ite_eq_right hzEr]
                exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ hXA)) (fun h => hzEr h.1)
          rw [heq, hgCard j]

def localExit_markSolo_fn (V D Dcur : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S X : Fin r) (t : Tree r) (c : Fin n → Fin r)
    (recs : List (DelRec n)) (v m : Fin n) (g : Fin n → Fin b) : PhaseExit n r :=
  let U := V \ D
  let C0 := colorClassOn U c X
  let c1 := (exportFromTerminal G U c A S t X m).getD c
  let fRed : Fin n → Fin r := fun z =>
    if z = m then c1 m else if z ∈ Dcur.erase v then inaccEmb A hB (g z) else X
  PhaseExit.equal (finishEqualUnmodified_fn D C0 A S X b recs c1 fRed)

set_option maxHeartbeats 800000 in
lemma localExit_markSolo_fn_spec {V D Dcur Ccur : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S X : Fin r} {t : Tree r} {c : Fin n → Fin r} {Gcur : SimpleGraph (Fin n)} {q : ℕ}
    {recs : List (DelRec n)} {v m : Fin n} {g : Fin n → Fin b}
    (st : PhaseState G V A S b s c D)
    (hTerm : (A = {S} ∧ X = S) ∨ (X ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D) c) t ∧ X ∉ internal A S t))
    (hchain : DelChainValid ∅ ∅ b G Gcur D Dcur (colorClassOn (V \ D) c X) Ccur recs)
    (hq : q + recs.length = s) (hDcard : Dcur.card = b * q + 1)
    (hCcard : Ccur.card + recs.length = (colorClassOn (V \ D) c X).card)
    (hMsub : (if A = {S} then ∅ else movable G (V \ D) c A X) ⊆ Ccur)
    (hvDcur : v ∈ Dcur) (hmM : m ∈ if A = {S} then ∅ else movable G (V \ D) c A X)
    (hvonly : ∀ c' ∈ Ccur.erase m, ¬ Gcur.Adj v c')
    (hCind : IsIndep Gcur Ccur) (hg : IsEqualOn Gcur (Dcur.erase v) b g) :
    (localExit_markSolo_fn G V D Dcur A hB S X t c recs v m g).Valid G V A s := by
  set U := V \ D
  set C0 := colorClassOn U c X
  have hXA : X ∈ A := hTerm.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ mem_singleton_self S) (fun h => mem_of_mem_erase h.1)
  have hAS : A ≠ {S} := fun e => by simp [e] at hmM
  have hmMov : m ∈ movable G U c A X := by simpa [hAS] using hmM
  have hT := hTerm.resolve_left fun ⟨h1, _⟩ => hAS h1
  have hDercard : (Dcur.erase v).card = b * q := by rw [card_erase_of_mem hvDcur, hDcard]; omega
  have hgCard : ∀ j : Fin b, (colorClassOn (Dcur.erase v) g j).card = q :=
    equal_class_card Gcur (by have := st.hb; omega) hDercard hg
  have hSub := delChain_subsets hchain
  have hDisjDC : Disjoint Dcur Ccur :=
    Disjoint.mono hSub.1 hSub.2 (Finset.disjoint_left.mpr fun x hxD hxC =>
      (mem_sdiff.mp (mem_filter.mp hxC).1).2 hxD)
  have hmCcur : m ∈ Ccur := hMsub hmM
  obtain ⟨c1, hc1eq, hc1p, hc1A, hc1X, _, hc1rest⟩ := exportFromTerminal_spec G st hT.2.1 hT.1 hT.2.2 hmMov
  unfold localExit_markSolo_fn
  dsimp only
  rw [hc1eq]; dsimp only [Option.getD_some]
  have hC0c : C0.card = s := st.full X hT.1
  have hCc : Ccur.card = q := by omega
  have hc1mNeX : c1 m ≠ X := fun e => by
    have hmX : m ∈ colorClassOn U c1 X := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hmMov).1).1, e⟩
    rw [hc1X] at hmX; exact (mem_erase.mp hmX).1 rfl
  have hc1mA : c1 m ∈ A := hc1A m (mem_filter.mp (mem_filter.mp hmMov).1).1
  let fRed : Fin n → Fin r := fun z =>
    if z = m then c1 m else if z ∈ Dcur.erase v then inaccEmb A hB (g z) else X
  refine finishEqualUnmodified_fn_spec_ne G (hB := hB) st hAS hXA hchain hq hmMov hmCcur
    hc1p hc1A hc1X hc1rest ?_ (by simp) ?_ ?_
  · intro x hx y hy hxy
    by_cases hxm : x = m
    · subst x; have hym : y ≠ m := (Gcur.ne_of_adj hxy).symm
      simp only [ite_true, ite_eq_right hym]
      by_cases hyEr : y ∈ Dcur.erase v
      · rw [ite_eq_left hyEr]; exact fun e => inaccEmb_not_mem A hB (g y) (e.symm ▸ hc1mA)
      · rw [ite_eq_right hyEr]; exact hc1mNeX
    · by_cases hym : y = m
      · subst y; simp only [ite_eq_right hxm, ite_true]
        by_cases hxEr : x ∈ Dcur.erase v
        · rw [ite_eq_left hxEr]; exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ hc1mA)
        · rw [ite_eq_right hxEr]; exact hc1mNeX.symm
      · simp only [ite_eq_right hxm, ite_eq_right hym]
        by_cases hxEr : x ∈ Dcur.erase v <;> by_cases hyEr : y ∈ Dcur.erase v
        · simp only [ite_eq_left hxEr, ite_eq_left hyEr]
          exact fun e => hg.1 x hxEr y hyEr hxy ((inaccEmb A hB).injective e)
        · simp only [ite_eq_left hxEr, ite_eq_right hyEr]
          exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ hXA)
        · simp only [ite_eq_right hxEr, ite_eq_left hyEr]
          exact fun e => inaccEmb_not_mem A hB (g y) (e.symm ▸ hXA)
        · simp only [ite_eq_right hxEr, ite_eq_right hyEr]
          have hxIn : x = v ∨ x ∈ Ccur.erase m := by
            rcases mem_union.mp hx with h | h
            · left; by_contra hne; exact hxEr (mem_erase.mpr ⟨hne, h⟩)
            · exact Or.inr (mem_erase.mpr ⟨hxm, h⟩)
          have hyIn : y = v ∨ y ∈ Ccur.erase m := by
            rcases mem_union.mp hy with h | h
            · left; by_contra hne; exact hyEr (mem_erase.mpr ⟨hne, h⟩)
            · exact Or.inr (mem_erase.mpr ⟨hym, h⟩)
          rcases hxIn with rfl | hxC <;> rcases hyIn with rfl | hyC
          · exact (Gcur.loopless.irrefl _ hxy).elim
          · exact (hvonly y hyC hxy).elim
          · exact (hvonly x hxC hxy.symm).elim
          · exact (hCind x (mem_of_mem_erase hxC) y (mem_of_mem_erase hyC) hxy).elim
  · intro z hz; obtain ⟨hzm, _⟩ := mem_erase.mp hz
    simp only [ite_eq_right hzm]
    by_cases hzEr : z ∈ Dcur.erase v
    · rw [ite_eq_left hzEr]; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB (g z)⟩)
    · rw [ite_eq_right hzEr]; exact mem_insert_self X _
  · intro α hα
    rcases mem_insert.mp hα with hαX | hαB
    · subst α
      have heq : colorClassOn (Dcur ∪ Ccur) fRed X = insert v (Ccur.erase m) := by
        ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, fRed]
        by_cases hzm : z = m
        · subst z; rw [ite_eq_left rfl]
          exact iff_of_false (fun h => hc1mNeX h.2)
            (by rintro (h | h); exact Finset.disjoint_right.mp hDisjDC hmCcur (h ▸ hvDcur)
                exact (mem_erase.mp h).1 rfl)
        · rw [ite_eq_right hzm]
          by_cases hzEr : z ∈ Dcur.erase v
          · rw [ite_eq_left hzEr]
            exact iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ hXA))
              (by rintro (rfl | hzC); exact (mem_erase.mp hzEr).1 rfl
                  exact Finset.disjoint_left.mp hDisjDC (mem_of_mem_erase hzEr) (mem_of_mem_erase hzC))
          · rw [ite_eq_right hzEr]; simp only [and_true, mem_erase]
            constructor
            · rintro (hzD | hzC)
              · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, hzD⟩)
              · exact Or.inr ⟨hzm, hzC⟩
            · rintro (rfl | ⟨_, hzC⟩); exact Or.inl hvDcur; exact Or.inr hzC
      have hvnot : v ∉ Ccur.erase m := fun h => Finset.disjoint_left.mp hDisjDC hvDcur (mem_of_mem_erase h)
      rw [heq, card_insert_of_notMem hvnot, card_erase_of_mem hmCcur, hCc]
      have hpos : 1 ≤ Ccur.card := card_pos.mpr ⟨m, hmCcur⟩; omega
    · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB (mem_sdiff.mp hαB).2
      have heq : colorClassOn (Dcur ∪ Ccur) fRed (inaccEmb A hB j) = colorClassOn (Dcur.erase v) g j := by
        ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
        by_cases hzm : z = m
        · subst z; rw [ite_eq_left rfl]
          exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2 ▸ hc1mA))
            (fun h => Finset.disjoint_left.mp hDisjDC (mem_of_mem_erase h.1) hmCcur)
        · rw [ite_eq_right hzm]
          by_cases hzEr : z ∈ Dcur.erase v
          · rw [ite_eq_left hzEr]
            exact ⟨fun h => ⟨hzEr, (inaccEmb A hB).injective h.2⟩,
              fun h => ⟨Or.inl (mem_of_mem_erase hzEr), congrArg (inaccEmb A hB) h.2⟩⟩
          · rw [ite_eq_right hzEr]
            exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ hXA)) (fun h => hzEr h.1)
      rw [heq, hgCard j]

def localExit_twoSoloReplace_fn (V D Dcur : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S X : Fin r) (t : Tree r) (c : Fin n → Fin r)
    (recs : List (DelRec n)) (v w c0 : Fin n) (g' : Fin n → Fin b) : PhaseExit n r :=
  let U := V \ D
  let C0 := colorClassOn U c X
  let D'' := insert c0 ((Dcur.erase v).erase w)
  if A = {S} then
    let fRed : Fin n → Fin r := fun z => if z ∈ D'' then inaccEmb A hB (g' z) else X
    PhaseExit.equal (finishEqualUnmodified_fn D C0 A S X b recs c fRed)
  else
    match ((movable G U c A X).sort (· ≤ ·)).head? with
    | none => PhaseExit.equal c
    | some m =>
      let c1 := (exportFromTerminal G U c A S t X m).getD c
      let fRed : Fin n → Fin r := fun z =>
        if z = m then c1 m else if z ∈ D'' then inaccEmb A hB (g' z) else X
      PhaseExit.equal (finishEqualUnmodified_fn D C0 A S X b recs c1 fRed)

set_option maxHeartbeats 900000 in
lemma localExit_twoSoloReplace_fn_spec {V D Dcur Ccur : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S X : Fin r} {t : Tree r} {c : Fin n → Fin r} {Gcur : SimpleGraph (Fin n)} {q : ℕ}
    {recs : List (DelRec n)} {v w c0 : Fin n} {g' : Fin n → Fin b}
    (st : PhaseState G V A S b s c D)
    (hTerm : (A = {S} ∧ X = S) ∨ (X ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D) c) t ∧ X ∉ internal A S t))
    (hchain : DelChainValid ∅ ∅ b G Gcur D Dcur (colorClassOn (V \ D) c X) Ccur recs)
    (hq : q + recs.length = s) (hDcard : Dcur.card = b * q + 1)
    (hCcard : Ccur.card + recs.length = (colorClassOn (V \ D) c X).card)
    (hMsub : (if A = {S} then ∅ else movable G (V \ D) c A X) ⊆ Ccur)
    (hvDcur : v ∈ Dcur) (hwDcur : w ∈ Dcur)
    (hc0CM : c0 ∈ Ccur \ if A = {S} then ∅ else movable G (V \ D) c A X)
    (hvwne : v ≠ w) (hvwno : ¬ Gcur.Adj v w)
    (hvonly : ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj v c')
    (hwonly : ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj w c')
    (hCind : IsIndep Gcur Ccur) (hg' : IsEqualOn Gcur (insert c0 ((Dcur.erase v).erase w)) b g') :
    (localExit_twoSoloReplace_fn G V D Dcur A hB S X t c recs v w c0 g').Valid G V A s := by
  set U := V \ D
  set C0 := colorClassOn U c X
  set M := if A = {S} then ∅ else movable G U c A X
  have hXA : X ∈ A := hTerm.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ mem_singleton_self S) (fun h => mem_of_mem_erase h.1)
  have hc0Ccur : c0 ∈ Ccur := (mem_sdiff.mp hc0CM).1
  have hc0NotM : c0 ∉ M := (mem_sdiff.mp hc0CM).2
  have hSub := delChain_subsets hchain
  have hDisjDC : Disjoint Dcur Ccur :=
    Disjoint.mono hSub.1 hSub.2 (Finset.disjoint_left.mpr fun x hxD hxC =>
      (mem_sdiff.mp (mem_filter.mp hxC).1).2 hxD)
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
    have hbq2 : 2 ≤ b * q := by
      calc 2 ≤ b * 1 := by have := st.hb; omega
        _ ≤ b * q := Nat.mul_le_mul_left b hq1
    rw [card_insert_of_notMem (fun h => Finset.disjoint_right.mp hDisjDC hc0Ccur (mem_of_mem_erase (mem_of_mem_erase h))),
      card_erase_of_mem (mem_erase.mpr ⟨hvwne.symm, hwDcur⟩), card_erase_of_mem hvDcur, hDcard]; omega
  have hg'Card : ∀ j : Fin b, (colorClassOn D'' g' j).card = q :=
    equal_class_card Gcur (by have := st.hb; omega) hD''card hg'
  unfold localExit_twoSoloReplace_fn
  by_cases hAS : A = {S}
  · rw [ite_eq_left hAS]
    have hXS : X = S := by rw [hAS] at hXA; exact mem_singleton.mp hXA
    have hC0c : C0.card + 1 = s := by
      change (colorClassOn U c X).card + 1 = s; rw [hXS]; exact st.short
    have hCc : Ccur.card + 1 = q := by omega
    let fRed : Fin n → Fin r := fun z => if z ∈ D'' then inaccEmb A hB (g' z) else X
    refine finishEqualUnmodified_fn_spec_eq G (hB := hB) st hAS hXA hchain hq ?_ ?_
    · change IsProperOn Gcur (Dcur ∪ Ccur) r fRed
      intro x hx y hy hxy
      by_cases hxD'' : x ∈ D'' <;> by_cases hyD'' : y ∈ D''
      · simp only [fRed, ite_eq_left hxD'', ite_eq_left hyD'']
        exact fun e => hg'.1 x hxD'' y hyD'' hxy ((inaccEmb A hB).injective e)
      · simp only [fRed, ite_eq_left hxD'', ite_eq_right hyD'']
        exact fun e => inaccEmb_not_mem A hB (g' x) (e ▸ hXA)
      · simp only [fRed, ite_eq_right hxD'', ite_eq_left hyD'']
        exact fun e => inaccEmb_not_mem A hB (g' y) (e.symm ▸ hXA)
      · simp only [fRed, ite_eq_right hxD'', ite_eq_right hyD'']
        have hxIn : x = v ∨ x = w ∨ x ∈ Ccur.erase c0 := by
          rcases mem_union.mp hx with h | h
          · by_cases h1 : x = v; exact Or.inl h1
            by_cases h2 : x = w; exact Or.inr (Or.inl h2)
            exact (hxD'' (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h⟩⟩))).elim
          · exact Or.inr (Or.inr (mem_erase.mpr ⟨fun e => hxD'' (e ▸ mem_insert_self c0 _), h⟩))
        have hyIn : y = v ∨ y = w ∨ y ∈ Ccur.erase c0 := by
          rcases mem_union.mp hy with h | h
          · by_cases h1 : y = v; exact Or.inl h1
            by_cases h2 : y = w; exact Or.inr (Or.inl h2)
            exact (hyD'' (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h⟩⟩))).elim
          · exact Or.inr (Or.inr (mem_erase.mpr ⟨fun e => hyD'' (e ▸ mem_insert_self c0 _), h⟩))
        rcases hxIn with rfl | rfl | hxC <;> rcases hyIn with rfl | rfl | hyC
        · exact (Gcur.loopless.irrefl _ hxy).elim
        · exact (hvwno hxy).elim
        · exact (hvonly y hyC hxy).elim
        · exact (hvwno hxy.symm).elim
        · exact (Gcur.loopless.irrefl _ hxy).elim
        · exact (hwonly y hyC hxy).elim
        · exact (hvonly x hxC hxy.symm).elim
        · exact (hwonly x hxC hxy.symm).elim
        · exact (hCind x (mem_of_mem_erase hxC) y (mem_of_mem_erase hyC) hxy).elim
    · intro α hα
      rcases mem_insert.mp hα with hαX | hαB
      · subst α
        have heq : colorClassOn (Dcur ∪ Ccur) fRed X = insert v (insert w (Ccur.erase c0)) := by
          ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, mem_erase, fRed]
          by_cases hzD'' : z ∈ D''
          · rw [ite_eq_left hzD'']
            refine iff_of_false (fun h => inaccEmb_not_mem A hB (g' z) (h.2 ▸ hXA)) ?_
            rintro (rfl | rfl | ⟨hzc, hzC⟩)
            · rcases mem_insert.mp hzD'' with h1 | h2
              · exact Finset.disjoint_left.mp hDisjDC hvDcur (h1 ▸ hc0Ccur)
              · exact (mem_erase.mp (mem_erase.mp h2).2).1 rfl
            · rcases mem_insert.mp hzD'' with h1 | h2
              · exact Finset.disjoint_left.mp hDisjDC hwDcur (h1 ▸ hc0Ccur)
              · exact (mem_erase.mp h2).1 rfl
            · rcases mem_insert.mp hzD'' with h1 | h2
              · exact hzc h1
              · exact Finset.disjoint_right.mp hDisjDC hzC (mem_of_mem_erase (mem_of_mem_erase h2))
          · rw [ite_eq_right hzD'']; simp only [and_true]
            constructor
            · rintro (hzD | hzC)
              · by_cases h1 : z = v; exact Or.inl h1
                by_cases h2 : z = w; exact Or.inr (Or.inl h2)
                exact (hzD'' (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hzD⟩⟩))).elim
              · exact Or.inr (Or.inr ⟨fun e => hzD'' (e ▸ mem_insert_self c0 _), hzC⟩)
            · rintro (rfl | rfl | ⟨_, hzC⟩); exact Or.inl hvDcur; exact Or.inl hwDcur; exact Or.inr hzC
        have hwnot : w ∉ Ccur.erase c0 := fun h => Finset.disjoint_left.mp hDisjDC hwDcur (mem_of_mem_erase h)
        have hvnot : v ∉ insert w (Ccur.erase c0) := by
          intro h; rcases mem_insert.mp h with h1 | h2
          · exact hvwne h1
          · exact Finset.disjoint_left.mp hDisjDC hvDcur (mem_of_mem_erase h2)
        rw [heq, card_insert_of_notMem hvnot, card_insert_of_notMem hwnot, card_erase_of_mem hc0Ccur]
        have hpos : 1 ≤ Ccur.card := card_pos.mpr ⟨c0, hc0Ccur⟩; omega
      · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB (mem_sdiff.mp hαB).2
        have heq : colorClassOn (Dcur ∪ Ccur) fRed (inaccEmb A hB j) = colorClassOn D'' g' j := by
          ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
          by_cases hzD'' : z ∈ D''
          · rw [ite_eq_left hzD'']
            have hzIn : z ∈ Dcur ∪ Ccur := by
              rcases mem_insert.mp hzD'' with rfl | h2
              · exact mem_union_right _ hc0Ccur
              · exact mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase h2))
            exact ⟨fun h => ⟨hzD'', (inaccEmb A hB).injective h.2⟩,
              fun h => ⟨mem_union.mp hzIn, congrArg (inaccEmb A hB) h.2⟩⟩
          · rw [ite_eq_right hzD'']
            exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ hXA)) (fun h => hzD'' h.1)
        rw [heq, hg'Card j]
  · rw [ite_eq_right hAS]
    have hT := hTerm.resolve_left fun ⟨h1, _⟩ => hAS h1
    cases hhd : ((movable G U c A X).sort (· ≤ ·)).head? with
    | none =>
      exfalso
      obtain ⟨m0, hm0⟩ := movable_nonempty_of_valid G hT.2.1 hT.1
      have hne : (movable G U c A X).sort (· ≤ ·) ≠ [] := by
        intro hnil
        have := (Finset.mem_sort (· ≤ ·)).mpr hm0
        rw [hnil] at this; simp at this
      cases hls : (movable G U c A X).sort (· ≤ ·) with
      | nil => exact hne hls
      | cons _ _ => rw [hls] at hhd; simp at hhd
    | some m =>
      dsimp only
      have hmMov : m ∈ movable G U c A X :=
        (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_head? hhd)
      have hmM : m ∈ M := by simpa [M, hAS] using hmMov
      have hmCcur : m ∈ Ccur := hMsub hmM
      have hmc0 : m ≠ c0 := fun e => hc0NotM (e ▸ hmM)
      obtain ⟨c1, hc1eq, hc1p, hc1A, hc1X, _, hc1rest⟩ := exportFromTerminal_spec G st hT.2.1 hT.1 hT.2.2 hmMov
      rw [hc1eq]; dsimp only [Option.getD_some]
      have hC0c : C0.card = s := st.full X hT.1
      have hCc : Ccur.card = q := by omega
      have hc1mNeX : c1 m ≠ X := fun e => by
        have hmX : m ∈ colorClassOn U c1 X := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hmMov).1).1, e⟩
        rw [hc1X] at hmX; exact (mem_erase.mp hmX).1 rfl
      have hc1mA : c1 m ∈ A := hc1A m (mem_filter.mp (mem_filter.mp hmMov).1).1
      let fRed : Fin n → Fin r := fun z =>
        if z = m then c1 m else if z ∈ D'' then inaccEmb A hB (g' z) else X
      have hmNotD'' : m ∉ D'' := by
        intro h; rcases mem_insert.mp h with h1 | h2
        · exact hmc0 h1
        · exact Finset.disjoint_right.mp hDisjDC hmCcur (mem_of_mem_erase (mem_of_mem_erase h2))
      refine finishEqualUnmodified_fn_spec_ne G (hB := hB) st hAS hXA hchain hq hmMov hmCcur
        hc1p hc1A hc1X hc1rest ?_ (by simp) ?_ ?_
      · change IsProperOn Gcur (Dcur ∪ Ccur) r fRed
        intro x hx y hy hxy
        by_cases hxm : x = m
        · subst x; have hym : y ≠ m := (Gcur.ne_of_adj hxy).symm
          simp only [fRed, ite_true, ite_eq_right hym]
          by_cases hyD'' : y ∈ D''
          · rw [ite_eq_left hyD'']; exact fun e => inaccEmb_not_mem A hB (g' y) (e.symm ▸ hc1mA)
          · rw [ite_eq_right hyD'']; exact hc1mNeX
        · by_cases hym : y = m
          · subst y; simp only [fRed, ite_eq_right hxm, ite_true]
            by_cases hxD'' : x ∈ D''
            · rw [ite_eq_left hxD'']; exact fun e => inaccEmb_not_mem A hB (g' x) (e ▸ hc1mA)
            · rw [ite_eq_right hxD'']; exact hc1mNeX.symm
          · simp only [fRed, ite_eq_right hxm, ite_eq_right hym]
            by_cases hxD'' : x ∈ D'' <;> by_cases hyD'' : y ∈ D''
            · simp only [ite_eq_left hxD'', ite_eq_left hyD'']
              exact fun e => hg'.1 x hxD'' y hyD'' hxy ((inaccEmb A hB).injective e)
            · simp only [ite_eq_left hxD'', ite_eq_right hyD'']
              exact fun e => inaccEmb_not_mem A hB (g' x) (e ▸ hXA)
            · simp only [ite_eq_right hxD'', ite_eq_left hyD'']
              exact fun e => inaccEmb_not_mem A hB (g' y) (e.symm ▸ hXA)
            · simp only [ite_eq_right hxD'', ite_eq_right hyD'']
              have hxIn : x = v ∨ x = w ∨ x ∈ Ccur.erase c0 := by
                rcases mem_union.mp hx with h | h
                · by_cases h1 : x = v; exact Or.inl h1
                  by_cases h2 : x = w; exact Or.inr (Or.inl h2)
                  exact (hxD'' (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h⟩⟩))).elim
                · exact Or.inr (Or.inr (mem_erase.mpr ⟨fun e => hxD'' (e ▸ mem_insert_self c0 _), h⟩))
              have hyIn : y = v ∨ y = w ∨ y ∈ Ccur.erase c0 := by
                rcases mem_union.mp hy with h | h
                · by_cases h1 : y = v; exact Or.inl h1
                  by_cases h2 : y = w; exact Or.inr (Or.inl h2)
                  exact (hyD'' (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h⟩⟩))).elim
                · exact Or.inr (Or.inr (mem_erase.mpr ⟨fun e => hyD'' (e ▸ mem_insert_self c0 _), h⟩))
              rcases hxIn with rfl | rfl | hxC <;> rcases hyIn with rfl | rfl | hyC
              · exact (Gcur.loopless.irrefl _ hxy).elim
              · exact (hvwno hxy).elim
              · exact (hvonly y hyC hxy).elim
              · exact (hvwno hxy.symm).elim
              · exact (Gcur.loopless.irrefl _ hxy).elim
              · exact (hwonly y hyC hxy).elim
              · exact (hvonly x hxC hxy.symm).elim
              · exact (hwonly x hxC hxy.symm).elim
              · exact (hCind x (mem_of_mem_erase hxC) y (mem_of_mem_erase hyC) hxy).elim
      · intro z hz; obtain ⟨hzm, _⟩ := mem_erase.mp hz
        simp only [ite_eq_right hzm]
        by_cases hzD'' : z ∈ D''
        · rw [ite_eq_left hzD'']; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB (g' z)⟩)
        · rw [ite_eq_right hzD'']; exact mem_insert_self X _
      · intro α hα
        rcases mem_insert.mp hα with hαX | hαB
        · subst α
          have heq : colorClassOn (Dcur ∪ Ccur) fRed X = insert v (insert w ((Ccur.erase c0).erase m)) := by
            ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, mem_erase, fRed]
            by_cases hzm : z = m
            · subst z; rw [ite_eq_left rfl]
              exact iff_of_false (fun h => hc1mNeX h.2)
                (by rintro (h | h | ⟨h, _⟩)
                    · exact Finset.disjoint_right.mp hDisjDC hmCcur (h ▸ hvDcur)
                    · exact Finset.disjoint_right.mp hDisjDC hmCcur (h ▸ hwDcur)
                    · exact h rfl)
            · rw [ite_eq_right hzm]
              by_cases hzD'' : z ∈ D''
              · rw [ite_eq_left hzD'']
                refine iff_of_false (fun h => inaccEmb_not_mem A hB (g' z) (h.2 ▸ hXA)) ?_
                rintro (rfl | rfl | ⟨_, hzc, hzC⟩)
                · rcases mem_insert.mp hzD'' with h1 | h2
                  · exact Finset.disjoint_left.mp hDisjDC hvDcur (h1 ▸ hc0Ccur)
                  · exact (mem_erase.mp (mem_erase.mp h2).2).1 rfl
                · rcases mem_insert.mp hzD'' with h1 | h2
                  · exact Finset.disjoint_left.mp hDisjDC hwDcur (h1 ▸ hc0Ccur)
                  · exact (mem_erase.mp h2).1 rfl
                · rcases mem_insert.mp hzD'' with h1 | h2
                  · exact hzc h1
                  · exact Finset.disjoint_right.mp hDisjDC hzC (mem_of_mem_erase (mem_of_mem_erase h2))
              · rw [ite_eq_right hzD'']; simp only [and_true]
                constructor
                · rintro (hzD | hzC)
                  · by_cases h1 : z = v; exact Or.inl h1
                    by_cases h2 : z = w; exact Or.inr (Or.inl h2)
                    exact (hzD'' (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hzD⟩⟩))).elim
                  · exact Or.inr (Or.inr ⟨hzm, fun e => hzD'' (e ▸ mem_insert_self c0 _), hzC⟩)
                · rintro (rfl | rfl | ⟨_, _, hzC⟩); exact Or.inl hvDcur; exact Or.inl hwDcur; exact Or.inr hzC
          have hwnot : w ∉ (Ccur.erase c0).erase m := fun h =>
            Finset.disjoint_left.mp hDisjDC hwDcur (mem_of_mem_erase (mem_of_mem_erase h))
          have hvnot : v ∉ insert w ((Ccur.erase c0).erase m) := by
            intro h; rcases mem_insert.mp h with h1 | h2
            · exact hvwne h1
            · exact Finset.disjoint_left.mp hDisjDC hvDcur (mem_of_mem_erase (mem_of_mem_erase h2))
          have h2le : 2 ≤ Ccur.card := by
            have := card_le_card (insert_subset hmCcur (singleton_subset_iff.mpr hc0Ccur))
            rwa [card_pair hmc0] at this
          rw [heq, card_insert_of_notMem hvnot, card_insert_of_notMem hwnot,
            card_erase_of_mem (mem_erase.mpr ⟨hmc0, hmCcur⟩), card_erase_of_mem hc0Ccur, hCc]
          omega
        · obtain ⟨j, rfl⟩ := inaccEmb_surj A hB (mem_sdiff.mp hαB).2
          have heq : colorClassOn (Dcur ∪ Ccur) fRed (inaccEmb A hB j) = colorClassOn D'' g' j := by
            ext z; simp only [colorClassOn, mem_filter, mem_union, fRed]
            by_cases hzm : z = m
            · subst z; rw [ite_eq_left rfl]
              exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2 ▸ hc1mA)) (fun h => hmNotD'' h.1)
            · rw [ite_eq_right hzm]
              by_cases hzD'' : z ∈ D''
              · rw [ite_eq_left hzD'']
                have hzIn : z ∈ Dcur ∪ Ccur := by
                  rcases mem_insert.mp hzD'' with rfl | h2
                  · exact mem_union_right _ hc0Ccur
                  · exact mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase h2))
                exact ⟨fun h => ⟨hzD'', (inaccEmb A hB).injective h.2⟩,
                  fun h => ⟨mem_union.mp hzIn, congrArg (inaccEmb A hB) h.2⟩⟩
              · rw [ite_eq_right hzD'']
                exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ hXA)) (fun h => hzD'' h.1)
          rw [heq, hg'Card j]

def localExit_twoSoloSame_fn (V D Dcur : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S X : Fin r) (c : Fin n → Fin r)
    (recs : List (DelRec n)) (v w c0 : Fin n) (g : Fin n → Fin b) (j : Fin b) : PhaseExit n r :=
  let U := V \ D
  let C0 := colorClassOn U c X
  let Lset := insert X (univ \ A)
  let L' := inaccEmb A hB j
  let f1 : Fin n → Fin r := fun z =>
    if z = c0 then L' else if z ∈ Dcur.erase v then inaccEmb A hB (g z) else X
  let f2 : Fin n → Fin r := Function.update f1 w X
  let f1₀ := (commonLiftChain_fn ∅ b Lset w recs f1 f2).1
  let F1 : Fin n → Fin r := fun z => if z ∈ D ∪ C0 then f1₀ z else c z
  PhaseExit.wider F1 S L'

set_option maxHeartbeats 900000 in
lemma localExit_twoSoloSame_fn_spec {V D Dcur Ccur : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S X : Fin r} {t : Tree r} {c : Fin n → Fin r} {Gcur : SimpleGraph (Fin n)} {q : ℕ}
    {recs : List (DelRec n)} {v w c0 : Fin n} {g : Fin n → Fin b} {j : Fin b}
    (st : PhaseState G V A S b s c D)
    (hTerm : (A = {S} ∧ X = S) ∨ (X ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D) c) t ∧ X ∉ internal A S t))
    (hb3 : 3 ≤ b)
    (hchain : DelChainValid ∅ ∅ b G Gcur D Dcur (colorClassOn (V \ D) c X) Ccur recs)
    (hq : q + recs.length = s) (hDcard : Dcur.card = b * q + 1)
    (hCcard : Ccur.card + recs.length = (colorClassOn (V \ D) c X).card)
    (hMsub : (if A = {S} then ∅ else movable G (V \ D) c A X) ⊆ Ccur)
    (hvDcur : v ∈ Dcur) (hwDcur : w ∈ Dcur)
    (hc0CM : c0 ∈ Ccur \ if A = {S} then ∅ else movable G (V \ D) c A X)
    (hvwne : v ≠ w) (hvwno : ¬ Gcur.Adj v w)
    (hvonly : ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj v c')
    (hwc0 : Gcur.Adj w c0) (hwonly : ∀ c' ∈ Ccur.erase c0, ¬ Gcur.Adj w c')
    (hwDeg : ∃ S' : Finset (Fin n), S' ⊆ Dcur ∧ S'.card = b ∧ ∀ y ∈ S', Gcur.Adj w y)
    (hCind : IsIndep Gcur Ccur) (hg : IsEqualOn Gcur (Dcur.erase v) b g)
    (hjmiss : ∀ x ∈ colorClassOn (Dcur.erase v) g j, ¬ Gcur.Adj c0 x) :
    (localExit_twoSoloSame_fn V D Dcur A hB S X c recs v w c0 g j).Valid G V A s := by
  set U := V \ D
  set C0 := colorClassOn U c X
  set M := if A = {S} then ∅ else movable G U c A X
  set Lset := insert X (univ \ A)
  have hXA : X ∈ A := hTerm.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ mem_singleton_self S) (fun h => mem_of_mem_erase h.1)
  have hXnotB : X ∉ univ \ A := fun h => (mem_sdiff.mp h).2 hXA
  have hLcard : Lset.card = b + 1 := by rw [card_insert_of_notMem hXnotB, hB]
  have hc0Ccur : c0 ∈ Ccur := (mem_sdiff.mp hc0CM).1
  have hc0NotM : c0 ∉ M := (mem_sdiff.mp hc0CM).2
  have hDercard : (Dcur.erase v).card = b * q := by rw [card_erase_of_mem hvDcur, hDcard]; omega
  have hgCard : ∀ j' : Fin b, (colorClassOn (Dcur.erase v) g j').card = q :=
    equal_class_card Gcur (by omega) hDercard hg
  have hSub := delChain_subsets hchain
  have hDisjDC : Disjoint Dcur Ccur :=
    Disjoint.mono hSub.1 hSub.2 (Finset.disjoint_left.mpr fun x hxD hxC =>
      (mem_sdiff.mp (mem_filter.mp hxC).1).2 hxD)
  set L' := inaccEmb A hB j
  set f1 : Fin n → Fin r := fun z =>
    if z = c0 then L' else if z ∈ Dcur.erase v then inaccEmb A hB (g z) else X
  set f2 : Fin n → Fin r := Function.update f1 w X
  have hf1prop : IsProperOn Gcur (Dcur ∪ Ccur ∪ ∅) r f1 := by
    rw [union_empty]; intro x hx y hy hxy
    by_cases hxc : x = c0
    · subst x; have hyc : y ≠ c0 := (Gcur.ne_of_adj hxy).symm
      simp only [f1, ite_eq_left rfl, ite_eq_right hyc]
      by_cases hyEr : y ∈ Dcur.erase v
      · rw [ite_eq_left hyEr]; intro e
        exact hjmiss y (mem_filter.mpr ⟨hyEr, ((inaccEmb A hB).injective e).symm⟩) hxy
      · rw [ite_eq_right hyEr]; exact fun e => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = X from e) ▸ hXA)
    · by_cases hyc : y = c0
      · subst y; simp only [f1, ite_eq_right hxc, ite_eq_left rfl]
        by_cases hxEr : x ∈ Dcur.erase v
        · rw [ite_eq_left hxEr]; intro e
          exact hjmiss x (mem_filter.mpr ⟨hxEr, (inaccEmb A hB).injective e⟩) hxy.symm
        · rw [ite_eq_right hxEr]; exact fun e => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = X from e.symm) ▸ hXA)
      · simp only [f1, ite_eq_right hxc, ite_eq_right hyc]
        by_cases hxEr : x ∈ Dcur.erase v <;> by_cases hyEr : y ∈ Dcur.erase v
        · simp only [ite_eq_left hxEr, ite_eq_left hyEr]
          exact fun e => hg.1 x hxEr y hyEr hxy ((inaccEmb A hB).injective e)
        · simp only [ite_eq_left hxEr, ite_eq_right hyEr]
          exact fun e => inaccEmb_not_mem A hB (g x) (e ▸ hXA)
        · simp only [ite_eq_right hxEr, ite_eq_left hyEr]
          exact fun e => inaccEmb_not_mem A hB (g y) (e.symm ▸ hXA)
        · simp only [ite_eq_right hxEr, ite_eq_right hyEr]
          have hxIn : x = v ∨ x ∈ Ccur.erase c0 := by
            rcases mem_union.mp hx with h | h
            · left; by_contra hne; exact hxEr (mem_erase.mpr ⟨hne, h⟩)
            · exact Or.inr (mem_erase.mpr ⟨hxc, h⟩)
          have hyIn : y = v ∨ y ∈ Ccur.erase c0 := by
            rcases mem_union.mp hy with h | h
            · left; by_contra hne; exact hyEr (mem_erase.mpr ⟨hne, h⟩)
            · exact Or.inr (mem_erase.mpr ⟨hyc, h⟩)
          rcases hxIn with rfl | hxC <;> rcases hyIn with rfl | hyC
          · exact (Gcur.loopless.irrefl _ hxy).elim
          · exact (hvonly y hyC hxy).elim
          · exact (hvonly x hxC hxy.symm).elim
          · exact (hCind x (mem_of_mem_erase hxC) y (mem_of_mem_erase hyC) hxy).elim
  have hf2prop : IsProperOn Gcur (Dcur ∪ Ccur ∪ ∅) r f2 := by
    rw [union_empty]; intro x hx y hy hxy
    have hmissX : ∀ z ∈ Dcur ∪ Ccur, Gcur.Adj w z → f1 z ≠ X := fun z hz hwz => by
      by_cases hzc : z = c0
      · subst z; simp only [f1, ite_eq_left rfl]; exact fun e => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = X from e) ▸ hXA)
      · simp only [f1, ite_eq_right hzc]
        by_cases hzEr : z ∈ Dcur.erase v
        · rw [ite_eq_left hzEr]; exact fun e => inaccEmb_not_mem A hB (g z) (e ▸ hXA)
        · exfalso
          rcases mem_union.mp hz with hzD | hzC
          · have hzv : z = v := by by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, hzD⟩)
            exact hvwno (hzv ▸ hwz.symm)
          · exact hwonly z (mem_erase.mpr ⟨hzc, hzC⟩) hwz
    by_cases hxw : x = w
    · subst x; have hyw : y ≠ w := (Gcur.ne_of_adj hxy).symm
      simp only [f2, Function.update_self, Function.update_of_ne hyw]
      exact (hmissX y hy hxy).symm
    · by_cases hyw : y = w
      · subst y; simp only [f2, Function.update_of_ne hxw, Function.update_self]
        exact hmissX x hx hxy.symm
      · simp only [f2, Function.update_of_ne hxw, Function.update_of_ne hyw]
        exact hf1prop x (mem_union_left _ hx) y (mem_union_left _ hy) hxy
  obtain ⟨hagr0, hsame0, hf1₀p, hf2₀p, hf1₀L, _⟩ :=
    commonLiftChain_fn_spec hb3 hLcard hchain hwDcur hwDeg ⟨c0, hc0Ccur, hwc0⟩ f1 f2 hf1prop hf2prop
      (fun z hzw => by simp [f2, Function.update_of_ne hzw])
  set res := commonLiftChain_fn ∅ b Lset w recs f1 f2
  set f1₀ := res.1
  set f2₀ := res.2
  simp only [union_empty] at hagr0 hf1₀p hf2₀p hf1₀L
  have hf1_X : colorClassOn (Dcur ∪ Ccur) f1 X = insert v (Ccur.erase c0) := by
    ext z; simp only [colorClassOn, mem_filter, mem_union, mem_insert, f1]
    by_cases hzc : z = c0
    · subst z; rw [ite_eq_left rfl]
      exact iff_of_false (fun h => inaccEmb_not_mem A hB j ((show inaccEmb A hB j = X from h.2) ▸ hXA))
        (by rintro (h | h)
            · exact Finset.disjoint_right.mp hDisjDC hc0Ccur (h ▸ hvDcur)
            · exact (mem_erase.mp h).1 rfl)
    · rw [ite_eq_right hzc]
      by_cases hzEr : z ∈ Dcur.erase v
      · rw [ite_eq_left hzEr]
        exact iff_of_false (fun h => inaccEmb_not_mem A hB (g z) (h.2 ▸ hXA))
          (by rintro (rfl | hzC)
              · exact (mem_erase.mp hzEr).1 rfl
              · exact Finset.disjoint_left.mp hDisjDC (mem_of_mem_erase hzEr) (mem_of_mem_erase hzC))
      · rw [ite_eq_right hzEr]; simp only [and_true, mem_erase]
        constructor
        · rintro (hzD | hzC)
          · left; by_contra hne; exact hzEr (mem_erase.mpr ⟨hne, hzD⟩)
          · exact Or.inr ⟨hzc, hzC⟩
        · rintro (rfl | ⟨_, hzC⟩); exact Or.inl hvDcur; exact Or.inr hzC
  have hf1_Xcard : (colorClassOn (Dcur ∪ Ccur) f1 X).card = Ccur.card := by
    have hvnot : v ∉ Ccur.erase c0 := fun h => Finset.disjoint_left.mp hDisjDC hvDcur (mem_of_mem_erase h)
    rw [hf1_X, card_insert_of_notMem hvnot, card_erase_of_mem hc0Ccur]
    have hpos : 1 ≤ Ccur.card := card_pos.mpr ⟨c0, hc0Ccur⟩; omega
  have hf1_B : ∀ j' : Fin b, (colorClassOn (Dcur ∪ Ccur) f1 (inaccEmb A hB j')).card =
      q + if j' = j then 1 else 0 := fun j' => by
    have heq : colorClassOn (Dcur ∪ Ccur) f1 (inaccEmb A hB j') =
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
              fun h => h.elim (fun e => (hzc e).elim) (fun ⟨_, h2⟩ => ⟨Or.inl (mem_of_mem_erase hzEr), congrArg (inaccEmb A hB) h2⟩)⟩
          · rw [ite_eq_right hjj]; simp only [mem_filter]
            exact ⟨fun h => ⟨hzEr, (inaccEmb A hB).injective h.2⟩,
              fun ⟨_, h2⟩ => ⟨Or.inl (mem_of_mem_erase hzEr), congrArg (inaccEmb A hB) h2⟩⟩
        · rw [ite_eq_right hzEr]
          by_cases hjj : j' = j
          · subst j'; rw [ite_eq_left rfl]; simp only [mem_insert, mem_filter]
            exact iff_of_false (fun h => inaccEmb_not_mem A hB j (h.2.symm ▸ hXA))
              (by rintro (h | ⟨h, _⟩); exact hzc h; exact hzEr h)
          · rw [ite_eq_right hjj]; simp only [mem_filter]
            exact iff_of_false (fun h => inaccEmb_not_mem A hB j' (h.2.symm ▸ hXA)) (fun h => hzEr h.1)
    rw [heq]
    by_cases hjj : j' = j
    · subst j'; rw [ite_eq_left rfl, ite_eq_left rfl]
      have hc0not : c0 ∉ colorClassOn (Dcur.erase v) g j := fun h =>
        Finset.disjoint_right.mp hDisjDC hc0Ccur (mem_of_mem_erase (mem_filter.mp h).1)
      rw [card_insert_of_notMem hc0not, hgCard j]
    · rw [ite_eq_right hjj, ite_eq_right hjj, hgCard j', add_zero]
  have hf1₀_inL : ∀ z ∈ D ∪ C0, f1₀ z ∈ Lset := fun z hz => by
    by_contra hnotL
    have hDisj0 : Disjoint D C0 := Finset.disjoint_left.mpr fun x hxD hxC =>
      (mem_sdiff.mp (mem_filter.mp hxC).1).2 hxD
    have htot : (D ∪ C0).card = b * s + 1 + C0.card := by
      rw [card_union_of_disjoint hDisj0, st.dcard]
    have hsumL : ∑ α ∈ Lset, (colorClassOn (D ∪ C0) f1₀ α).card = b * s + 1 + C0.card := by
      rw [sum_insert hXnotB, hf1₀L X (mem_insert_self X _), hf1_Xcard]
      have hBsum : ∑ α ∈ univ \ A, (colorClassOn (D ∪ C0) f1₀ α).card = b * s + 1 := by
        have hbij : ∑ α ∈ univ \ A, (colorClassOn (D ∪ C0) f1₀ α).card =
            ∑ j' : Fin b, (colorClassOn (D ∪ C0) f1₀ (inaccEmb A hB j')).card := by
          refine (Finset.sum_bij (fun (j' : Fin b) _ => inaccEmb A hB j')
            (fun j' _ => mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB j'⟩)
            (fun _ _ _ _ e => (inaccEmb A hB).injective e)
            (fun α hα => let ⟨j', hj'⟩ := inaccEmb_surj A hB (mem_sdiff.mp hα).2; ⟨j', mem_univ j', hj'⟩)
            (fun _ _ => rfl)).symm
        rw [hbij]
        have hterm : ∀ j' : Fin b, (colorClassOn (D ∪ C0) f1₀ (inaccEmb A hB j')).card =
            s + if j' = j then 1 else 0 := fun j' => by
          rw [hf1₀L (inaccEmb A hB j') (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB j'⟩)),
            hf1_B j']; omega
        rw [sum_congr rfl fun j' _ => hterm j', sum_add_distrib]
        simp [Finset.sum_ite_eq']
      rw [hBsum]; omega
    have hfilt : ((D ∪ C0).filter fun x => f1₀ x ∈ Lset).card = (D ∪ C0).card := by
      rw [← sum_card_fiberwise_eq_card_filter (s := D ∪ C0) (t := Lset) (g := f1₀)]
      exact hsumL.trans htot.symm
    have heq : (D ∪ C0).filter (fun x => f1₀ x ∈ Lset) = D ∪ C0 :=
      eq_of_subset_of_card_le (filter_subset _ _) hfilt.ge
    exact hnotL (mem_filter.mp (show z ∈ (D ∪ C0).filter (fun x => f1₀ x ∈ Lset) from heq.symm ▸ hz)).2
  unfold localExit_twoSoloSame_fn
  dsimp only
  set F1 : Fin n → Fin r := fun z => if z ∈ D ∪ C0 then f1₀ z else c z
  have hDC0subV : D ∪ C0 ⊆ V := union_subset st.sub (Subset.trans (filter_subset _ _) sdiff_subset)
  have hUrestEq : V \ (D ∪ C0) = U \ C0 := by ext x; simp only [U, mem_sdiff, mem_union]; tauto
  have hcOutNotL : ∀ z ∈ U \ C0, c z ∉ Lset := fun z hz hL => by
    rcases mem_insert.mp hL with h1 | h2
    · exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, h1⟩)
    · exact (mem_sdiff.mp h2).2 (st.colA z (mem_sdiff.mp hz).1)
  have hF1prop : IsProperOn G V r F1 := by
    intro x hx y hy hxy
    by_cases hxDC : x ∈ D ∪ C0 <;> by_cases hyDC : y ∈ D ∪ C0
    · simp only [F1, ite_eq_left hxDC, ite_eq_left hyDC]; exact hf1₀p x hxDC y hyDC hxy
    · simp only [F1, ite_eq_left hxDC, ite_eq_right hyDC]
      intro e; exact hcOutNotL y (hUrestEq ▸ mem_sdiff.mpr ⟨hy, hyDC⟩) (e ▸ hf1₀_inL x hxDC)
    · simp only [F1, ite_eq_right hxDC, ite_eq_left hyDC]
      intro e; exact hcOutNotL x (hUrestEq ▸ mem_sdiff.mpr ⟨hx, hxDC⟩) (e.symm ▸ hf1₀_inL y hyDC)
    · simp only [F1, ite_eq_right hxDC, ite_eq_right hyDC]
      exact st.proper x (mem_sdiff.mp (hUrestEq ▸ mem_sdiff.mpr ⟨hx, hxDC⟩)).1
        y (mem_sdiff.mp (hUrestEq ▸ mem_sdiff.mpr ⟨hy, hyDC⟩)).1 hxy
  have hF1classL : ∀ α ∈ Lset, colorClassOn V F1 α = colorClassOn (D ∪ C0) f1₀ α := fun α hα => by
    ext z; simp only [colorClassOn, mem_filter, F1]
    by_cases hzDC : z ∈ D ∪ C0
    · simp [hzDC, hDC0subV hzDC]
    · rw [ite_eq_right hzDC]; simp only [hzDC, false_and, iff_false]
      rintro ⟨hzV, hcz⟩; exact hcOutNotL z (hUrestEq ▸ mem_sdiff.mpr ⟨hzV, hzDC⟩) (hcz ▸ hα)
  have hF1classOther : ∀ k ∈ A.erase X, colorClassOn V F1 k = colorClassOn U c k := fun k hk => by
    have hkNotL : k ∉ Lset := fun h => by
      rcases mem_insert.mp h with h1 | h2
      · exact (mem_erase.mp hk).1 h1
      · exact (mem_sdiff.mp h2).2 (mem_of_mem_erase hk)
    ext z; simp only [colorClassOn, mem_filter, F1]
    by_cases hzDC : z ∈ D ∪ C0
    · rw [ite_eq_left hzDC]
      exact iff_of_false (fun h => hkNotL (h.2 ▸ hf1₀_inL z hzDC))
        (fun ⟨hzU, hcz⟩ => (mem_erase.mp hk).1 (hcz.symm.trans (mem_filter.mp ((mem_union.mp hzDC).resolve_left (mem_sdiff.mp hzU).2)).2))
    · rw [ite_eq_right hzDC]
      exact and_congr_left fun _ => ⟨fun hzV => (mem_sdiff.mp (hUrestEq ▸ mem_sdiff.mpr ⟨hzV, hzDC⟩)).1,
        fun hzU => sdiff_subset hzU⟩
  have hSL' : S ≠ L' := fun e => inaccEmb_not_mem A hB j (show L' ∈ A from e ▸ st.hSA)
  have hF1near : Near G V F1 s S L' := by
    refine ⟨hF1prop, hSL', ?_, ?_, ?_⟩
    · by_cases hXS : X = S
      · subst hXS
        rw [hF1classL X (mem_insert_self X _), hf1₀L X (mem_insert_self X _), hf1_Xcard]
        have h1 : C0.card + 1 = s := st.short; omega
      · rw [hF1classOther S (mem_erase.mpr ⟨Ne.symm hXS, st.hSA⟩)]; exact st.short
    · rw [hF1classL L' (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB j⟩)),
        hf1₀L L' (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB j⟩)),
        hf1_B j, ite_eq_left rfl]; omega
    · intro k hkS hkL'
      by_cases hkA : k ∈ A
      · by_cases hkX : k = X
        · subst k; rw [hF1classL X (mem_insert_self X _), hf1₀L X (mem_insert_self X _), hf1_Xcard]
          have h1 : C0.card = s := st.full X (mem_erase.mpr ⟨hkS, hXA⟩); omega
        · rw [hF1classOther k (mem_erase.mpr ⟨hkX, hkA⟩)]; exact st.full k (mem_erase.mpr ⟨hkS, hkA⟩)
      · obtain ⟨j', rfl⟩ := inaccEmb_surj A hB hkA
        have hjj : j' ≠ j := fun e => hkL' (e ▸ rfl)
        rw [hF1classL (inaccEmb A hB j') (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB j'⟩)),
          hf1₀L (inaccEmb A hB j') (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, inaccEmb_not_mem A hB j'⟩)),
          hf1_B j', ite_eq_right hjj]; omega
  have hAsubAcc : A ⊆ accessibleClasses G V r F1 S := by
    rcases hTerm with ⟨hAS, _⟩ | ⟨hX, ht, hXleaf⟩
    · rw [hAS]; exact singleton_subset_iff.mpr (accessibleClasses_spec G V r F1 S).1
    · apply acc_subset_of_valid_tree G (t := t)
      refine ⟨ht.1, fun z hz => ?_⟩
      obtain ⟨hpA, hpedge, hprk⟩ := ht.2 z hz
      have hpneX : t.parent z ≠ X := fun e => hXleaf (mem_image.mpr ⟨z, hz, e⟩)
      refine ⟨hpA, ?_, hprk⟩
      apply (AccessTree.edge_iff G V F1 z (t.parent z)).mpr
      obtain ⟨u, hne, huz, humiss⟩ := (AccessTree.edge_iff G U c z (t.parent z)).mp hpedge
      have huz' : u ∈ colorClassOn V F1 z := by
        by_cases hzX : z = X
        · subst z
          have huM : u ∈ M := by
            have hAS : A ≠ {S} := fun e => by rw [e] at hX; simp at hX
            change u ∈ if A = {S} then ∅ else movable G U c A X
            rw [ite_eq_right hAS]; exact mem_filter.mpr ⟨huz, t.parent X, hpA, hne.symm, humiss⟩
          have huCcur : u ∈ Ccur := hMsub huM
          have huc0 : u ≠ c0 := fun e => hc0NotM (e ▸ huM)
          have huNotEr : u ∉ Dcur.erase v := fun h => Finset.disjoint_left.mp hDisjDC (mem_of_mem_erase h) huCcur
          have huF1 : F1 u = X := by
            have huDC0 : u ∈ D ∪ C0 := mem_union_right _ huz
            simp only [F1, ite_eq_left huDC0, (hagr0 u (mem_union_right _ huCcur)).1,
              f1, ite_eq_right huc0, ite_eq_right huNotEr]
          exact mem_filter.mpr ⟨hDC0subV (mem_union_right _ huz), huF1⟩
        · rw [hF1classOther z (mem_erase.mpr ⟨hzX, (mem_erase.mp hz).2⟩)]; exact huz
      exact ⟨u, hne, huz', fun y hy => humiss y (hF1classOther (t.parent z) (mem_erase.mpr ⟨hpneX, hpA⟩) ▸ hy)⟩
  have hgwAcc : inaccEmb A hB (g w) ∈ accessibleClasses G V r F1 S := by
    have hwNotC0 : w ≠ c0 := fun e => Finset.disjoint_left.mp hDisjDC hwDcur (e ▸ hc0Ccur)
    have hwEr : w ∈ Dcur.erase v := mem_erase.mpr ⟨hvwne.symm, hwDcur⟩
    have hwDC0 : w ∈ D ∪ C0 := mem_union_left _ (hSub.1 hwDcur)
    have hwCol : w ∈ colorClassOn V F1 (inaccEmb A hB (g w)) := by
      refine mem_filter.mpr ⟨hDC0subV hwDC0, ?_⟩
      simp only [F1, ite_eq_left hwDC0, (hagr0 w (mem_union_left _ hwDcur)).1,
        f1, ite_eq_right hwNotC0, ite_eq_left hwEr]
    by_contra hnot
    obtain ⟨u, hu, hwu⟩ := (accessibleClasses_spec G V r F1 S).2.1 _ hnot X (hAsubAcc hXA) w hwCol
    rw [hF1classL X (mem_insert_self X _)] at hu
    obtain ⟨huDC0, hfu⟩ := mem_filter.mp hu
    have huw : u ≠ w := (G.ne_of_adj hwu).symm
    have hf2w : f2₀ w = X := (hagr0 w (mem_union_left _ hwDcur)).2.trans (Function.update_self w X f1)
    have hf2u : f2₀ u = X := (hsame0 u huw).symm.trans hfu
    exact hf2₀p w hwDC0 u huDC0 hwu (hf2w.trans hf2u.symm)
  have hlt : A.card < (accessibleClasses G V r F1 S).card := by
    have h1 := card_le_card (insert_subset hgwAcc hAsubAcc)
    rw [card_insert_of_notMem (inaccEmb_not_mem A hB (g w))] at h1; omega
  exact ⟨hF1near, hlt⟩

/-! ### 4. Computable unmodified local test on a terminal class `X` (or root `S` alone) -/

/-- Exhaustion payload of `localTestOnTerminal` (used by `FixedDescent` and `FixedReplayTwo`). -/
structure LocalExhaust (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D C0 M : Finset (Fin n)) (b s : ℕ) : Type where
  Gcur : SimpleGraph (Fin n)
  Dcur : Finset (Fin n)
  Ccur : Finset (Fin n)
  q : ℕ
  recs : List (DelRec n)
  hchain : DelChainValid ∅ ∅ b G Gcur D Dcur C0 Ccur recs
  hq : q + recs.length = s
  hDcard : Dcur.card = b * q + 1
  hCcard : Ccur.card + recs.length = C0.card
  hMsub : M ⊆ Ccur
  hDsub : Dcur ⊆ D
  hCsub : Ccur ⊆ C0
  hAdjC : ∀ y ∈ Dcur, ∀ c' ∈ Ccur, Gcur.Adj y c' ↔ G.Adj y c'
  hDelNoC : ∀ y ∈ D \ Dcur, ∀ c' ∈ Ccur, ¬ G.Adj y c'
  hAllHit : ∀ y ∈ Dcur, ∃ c' ∈ Ccur, Gcur.Adj y c'
  hNoMarkSolo : ∀ m ∈ M, ∀ y ∈ Dcur, ¬ (Gcur.Adj y m ∧ ∀ c' ∈ Ccur.erase m, ¬ Gcur.Adj y c')
  hUnmSolos : ∀ [DecidableRel Gcur.Adj], ∀ c' ∈ Ccur \ M,
    (Dcur.filter fun y => Gcur.Adj y c' ∧ ∀ c'' ∈ Ccur.erase c', ¬ Gcur.Adj y c'').card ≤ b - 1
  hUnmDeg : ∀ [DecidableRel Gcur.Adj], ∀ c' ∈ Ccur \ M, (Dcur.filter (Gcur.Adj c')).card ≤ b + 1
  hDdeg : ∀ [DecidableRel Gcur.Adj], ∀ y ∈ Dcur, (Dcur.filter (Gcur.Adj y)).card ≤ b
  hTot : ∀ [DecidableRel Gcur.Adj], ∀ y ∈ Dcur,
    (Dcur.filter (Gcur.Adj y)).card + (Ccur.filter (Gcur.Adj y)).card ≤ b + 1
  hBip : b = 2 → IsBipartiteOn Gcur Dcur
  hClean : 3 ≤ b → IsClean Gcur Dcur b
  hCert : 2 * D.card ≤ 2 * b * (C0.card - M.card) + ∑ x ∈ M, (D.filter (G.Adj x)).card

/-- Computable unmodified local test on a terminal class `X` (or root `S` alone when `A = {S}`).
Returns `some (ex, ot)` when a valid `PhaseExit` is found, or `none` when exhausted. -/
def localTestOnTerminal_fn (V D : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S X : Fin r) (t : Tree r) (c : Fin n → Fin r) (hb : 2 ≤ b)
    (oracle : 3 ≤ b → DivOracle n b) :
    Option (PhaseExit n r × Option FixedSchedule.CallTree) :=
  let U := V \ D
  let C0 := colorClassOn U c X
  let M := if A = {S} then ∅ else movable G U c A X
  match runLocalEngine_fn G D C0 M ∅ ∅ b s hb oracle with
  | .miss _ _ Dcur _ _ recs v g ot =>
    some (localExit_miss_fn G V D Dcur A hB S X t c recs v g, ot)
  | .markSolo _ _ Dcur _ _ recs v m g ot =>
    some (localExit_markSolo_fn G V D Dcur A hB S X t c recs v m g, ot)
  | .twoSoloReplace _ _ Dcur _ _ recs v w c0 g' ot =>
    some (localExit_twoSoloReplace_fn G V D Dcur A hB S X t c recs v w c0 g', ot)
  | .twoSoloSame _ _ Dcur _ _ recs v w c0 g j ot =>
    some (localExit_twoSoloSame_fn V D Dcur A hB S X c recs v w c0 g j, ot)
  | .exhausted _ _ _ _ _ _ => none

theorem localTestOnTerminal_fn_spec {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S X : Fin r} {t : Tree r} {c : Fin n → Fin r}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (hTerm : (A = {S} ∧ X = S) ∨ (X ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D) c) t ∧ X ∉ internal A S t))
    (oracle : 3 ≤ b → DivOracle n b) :
    match localTestOnTerminal_fn G (s := s) V D A hB S X t c st.hb oracle with
    | some (ex, ot) => ex.Valid G V A s ∧ OracleTreeOk b D.card s ot
    | none =>
      Nonempty (LocalExhaust G D (colorClassOn (V \ D) c X)
        (if A = {S} then ∅ else movable G (V \ D) c A X) b s) := by
  have hXA : X ∈ A := hTerm.elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ mem_singleton_self S) (fun h => mem_of_mem_erase h.1)
  have hout := runLocalEngine_fn_spec G (phaseToLocalState G st hd hXA hStruct) oracle
  unfold localTestOnTerminal_fn
  dsimp only
  cases hrun : runLocalEngine_fn G D (colorClassOn (V \ D) c X)
      (if A = {S} then ∅ else movable G (V \ D) c A X) ∅ ∅ b s st.hb oracle with
  | miss Gcur decCur Dcur Ccur q recs v g ot =>
    rw [hrun] at hout; dsimp only
    let : DecidableRel Gcur.Adj := decCur
    obtain ⟨hchain, hq, hDcard, hCcard, hMsub, _, hvD, hvmiss, _, _, hCind, _, _, hg, hot⟩ := hout
    exact ⟨localExit_miss_fn_spec G (hB := hB) st hTerm hchain hq hDcard hCcard hMsub
      (mem_sdiff.mp hvD).1 hvmiss hCind hg, hot⟩
  | markSolo Gcur decCur Dcur Ccur q recs v m g ot =>
    rw [hrun] at hout; dsimp only
    let : DecidableRel Gcur.Adj := decCur
    obtain ⟨hchain, hq, hDcard, hCcard, hMsub, _, hvD, hmM, _, hvonly, _, hCind, _, _, hg, hot⟩ := hout
    exact ⟨localExit_markSolo_fn_spec G (hB := hB) st hTerm hchain hq hDcard hCcard hMsub
      (mem_sdiff.mp hvD).1 hmM hvonly hCind hg, hot⟩
  | twoSoloReplace Gcur decCur Dcur Ccur q recs v w c0 g' ot =>
    rw [hrun] at hout; dsimp only
    let : DecidableRel Gcur.Adj := decCur
    obtain ⟨hchain, hq, hDcard, hCcard, hMsub, _, hvD, hwD, hc0CM, hvwne, hvwno, _, hvonly, _, hwonly,
      _, _, hCind, _, hg', hot⟩ := hout
    exact ⟨localExit_twoSoloReplace_fn_spec G (hB := hB) st hTerm hchain hq hDcard hCcard hMsub
      (mem_sdiff.mp hvD).1 (mem_sdiff.mp hwD).1 hc0CM hvwne hvwno hvonly hwonly hCind hg', hot⟩
  | twoSoloSame Gcur decCur Dcur Ccur q recs v w c0 g j ot =>
    rw [hrun] at hout; dsimp only
    let : DecidableRel Gcur.Adj := decCur
    obtain ⟨hb3, hchain, hq, hDcard, hCcard, hMsub, _, hvD, hwD, hc0CM, hvwne, hvwno, _, hvonly,
      hwc0, hwonly, hwDeg, _, _, _, hCind, _, hg, hjmiss, hot⟩ := hout
    exact ⟨localExit_twoSoloSame_fn_spec G (hB := hB) st hTerm hb3 hchain hq hDcard hCcard hMsub
      (mem_sdiff.mp hvD).1 (mem_sdiff.mp hwD).1 hc0CM hvwne hvwno hvonly hwc0 hwonly hwDeg hCind hg hjmiss, hot⟩
  | exhausted Gcur decCur Dcur Ccur q recs =>
    rw [hrun] at hout; dsimp only
    let : DecidableRel Gcur.Adj := decCur
    obtain ⟨hchain, hq, hDcard, hCcard, hMsub, _, hDsub, hCsub, hAdjC, hDelNoC, hAllHit, hNoMS,
      hUnmS, hUnmD, hDdeg, hTot, hBip, hClean, hCert⟩ := hout
    simp only [sdiff_empty, card_empty, Nat.sub_zero, filter_empty, add_zero] at *
    exact ⟨⟨Gcur, Dcur, Ccur, q, recs, hchain, hq, hDcard, hCcard, hMsub, hDsub, hCsub, hAdjC, hDelNoC,
      hAllHit, hNoMS, fun {_} c' hc' => by convert hUnmS c' hc',
      fun {_} c' hc' => by convert hUnmD c' hc',
      fun {_} y hy => by convert hDdeg y hy,
      fun {_} y hy => by convert hTot y hy, hBip, hClean, hCert⟩⟩

/-- Legacy wrapper for `localTestOnTerminal`. -/
theorem localTestOnTerminal {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S X : Fin r} {t : Tree r} {c : Fin n → Fin r}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (hTerm : (A = {S} ∧ X = S) ∨ (X ∈ A.erase S ∧ Valid A S (AccessTree.edge G (V \ D) c) t ∧ X ∉ internal A S t))
    (oracle : 3 ≤ b → DivOracle n b) :
    (∃ (ex : PhaseExit n r) (calls : ℕ), ex.Valid G V A s ∧ calls ≤ 1) ∨
    Nonempty (LocalExhaust G D (colorClassOn (V \ D) c X)
      (if A = {S} then ∅ else movable G (V \ D) c A X) b s) := by
  have h := localTestOnTerminal_fn_spec G (hB := hB) st hd hStruct hTerm oracle
  cases hr : localTestOnTerminal_fn G (s := s) V D A hB S X t c st.hb oracle with
  | some p => rw [hr] at h; exact Or.inl ⟨p.1, 1, h.1, le_rfl⟩
  | none => rw [hr] at h; exact Or.inr h

/-! ### 5. Computable corollaries: `a = 1` closure (`solveOneAcc_fn`) and leaf sweep (`testAllLeavesLocal_fn`) -/

/-- Computable closure of `a = 1` (`A = {S}`). -/
def solveOneAcc_fn (V D : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S : Fin r) (t : Tree r) (c : Fin n → Fin r) (hb : 2 ≤ b)
    (oracle : 3 ≤ b → DivOracle n b) :
    PhaseExit n r × Option FixedSchedule.CallTree :=
  match localTestOnTerminal_fn G (s := s) V D A hB S S t c hb oracle with
  | some res => res
  | none => (PhaseExit.equal c, none)

theorem solveOneAcc_fn_spec {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S : Fin r} {t : Tree r} {c : Fin n → Fin r}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (hAS : A = {S}) (oracle : 3 ≤ b → DivOracle n b) :
    let res := solveOneAcc_fn G (s := s) V D A hB S t c st.hb oracle
    res.1.Valid G V A s ∧ OracleTreeOk b D.card s res.2 := by
  have h := localTestOnTerminal_fn_spec G (hB := hB) (X := S) (t := t) st hd hStruct (Or.inl ⟨hAS, rfl⟩) oracle
  unfold solveOneAcc_fn
  cases hr : localTestOnTerminal_fn G (s := s) V D A hB S S t c st.hb oracle with
  | some res => rw [hr] at h; exact h
  | none =>
    exfalso
    rw [hr] at h
    obtain ⟨hexh⟩ := h
    have hCert := hexh.hCert
    rw [ite_eq_left hAS] at hCert
    simp only [card_empty, Nat.sub_zero, sum_empty, add_zero] at hCert
    have hDcard := st.dcard
    have hScard := st.short
    rw [hDcard] at hCert
    have h2 : 2 * (b * s + 1) = 2 * b * s + 2 := by ring
    have hle : 2 * b * (colorClassOn (V \ D) c S).card ≤ 2 * b * s :=
      Nat.mul_le_mul_left (2 * b) (by omega)
    omega

/-- Legacy wrapper for `solveOneAcc`. -/
theorem solveOneAcc {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S : Fin r} {t : Tree r} {c : Fin n → Fin r}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (hAS : A = {S}) (oracle : 3 ≤ b → DivOracle n b) :
    ∃ (ex : PhaseExit n r) (calls : ℕ), ex.Valid G V A s ∧ calls ≤ 1 := by
  have h := solveOneAcc_fn_spec G (hB := hB) (t := t) st hd hStruct hAS oracle
  exact ⟨(solveOneAcc_fn G (s := s) V D A hB S t c st.hb oracle).1, 1, h.1, le_rfl⟩

/-- **Pressure inequality (`eq:pressure`) & leaf degree bound** on exhaustion at a full terminal leaf `X`. -/
lemma pressure_of_exhaust {V D : Finset (Fin n)} {A : Finset (Fin r)} {S X : Fin r}
    {c : Fin n → Fin r} (st : PhaseState G V A S b s c D)
    (hd : ∀ x ∈ V, degIn G V x ≤ r) (hX : X ∈ A.erase S)
    (hexh : LocalExhaust G D (colorClassOn (V \ D) c X) (movable G (V \ D) c A X) b s) :
    let U := V \ D
    let M := movable G U c A X
    (2 * b * M.card + 2 ≤ ∑ x ∈ M, degIn G D x) ∧
    (∃ x ∈ M, 2 * b + 1 ≤ degIn G D x) ∧
    (b ≤ ((A.erase X).filter (AccessTree.edge G U c X)).card) := by
  set U := V \ D
  set M := movable G U c A X
  have hCert := hexh.hCert
  have hC0 : (colorClassOn U c X).card = s := st.full X hX
  have hD : D.card = b * s + 1 := st.dcard
  have hMle : M.card ≤ s := hC0 ▸ card_le_card (filter_subset _ _)
  have hPress : 2 * b * M.card + 2 ≤ ∑ x ∈ M, degIn G D x := by
    have hmul : 2 * b * (s - M.card) + 2 * b * M.card = 2 * b * s := by
      rw [← Nat.mul_add]; congr 1; omega
    have h2 : 2 * (b * s + 1) = 2 * b * s + 2 := by ring
    have heq : (∑ x ∈ M, (D.filter (G.Adj x)).card) = ∑ x ∈ M, degIn G D x := rfl
    rw [hD, hC0, heq] at hCert; omega
  have hexHeavy : ∃ x ∈ M, 2 * b + 1 ≤ degIn G D x := by
    by_contra hno; push Not at hno
    have hsum : ∑ x ∈ M, degIn G D x ≤ ∑ _x ∈ M, 2 * b := sum_le_sum fun x hx => by have := hno x hx; omega
    simp only [sum_const, smul_eq_mul] at hsum
    have : M.card * (2 * b) = 2 * b * M.card := Nat.mul_comm _ _
    omega
  obtain ⟨x, hxM, hxDeg⟩ := hexHeavy
  have hxX : x ∈ colorClassOn U c X := (mem_filter.mp hxM).1
  have hxV : x ∈ V := sdiff_subset (mem_filter.mp hxX).1
  have hdegV : degIn G V x ≤ r := hd x hxV
  have hdegU : degIn G U x ≤ r - degIn G D x := by
    have hsp : degIn G U x + degIn G D x = degIn G V x := degIn_sdiff G st.sub x
    omega
  set Hit := (A.erase X).filter fun k => ∃ y ∈ colorClassOn U c k, G.Adj x y
  have hHitLe : Hit.card ≤ degIn G U x := by
    have hsub : Hit ⊆ (nbrsIn G U x).image c := by
      intro k hk; obtain ⟨_, y, hyk, hxy⟩ := mem_filter.mp hk
      exact mem_image.mpr ⟨y, (mem_nbrsIn G).mpr ⟨(mem_filter.mp hyk).1, hxy⟩, (mem_filter.mp hyk).2⟩
    exact (card_le_card hsub).trans card_image_le
  have hMissSub : (A.erase X) \ Hit ⊆ (A.erase X).filter (AccessTree.edge G U c X) := by
    intro k hk; obtain ⟨hkEr, hkNotHit⟩ := mem_sdiff.mp hk
    refine mem_filter.mpr ⟨hkEr, (AccessTree.edge_iff G U c X k).mpr ?_⟩
    refine ⟨x, (mem_erase.mp hkEr).1.symm, hxX, fun y hy hxy => hkNotHit (mem_filter.mpr ⟨hkEr, y, hy, hxy⟩)⟩
  have hOut : b ≤ ((A.erase X).filter (AccessTree.edge G U c X)).card := by
    have h1 : ((A.erase X) \ Hit).card ≤ ((A.erase X).filter (AccessTree.edge G U c X)).card := card_le_card hMissSub
    have hHitsub : Hit ⊆ A.erase X := filter_subset _ _
    rw [card_sdiff_of_subset hHitsub, card_erase_of_mem (mem_of_mem_erase hX)] at h1
    have hsp : degIn G U x + degIn G D x = degIn G V x := degIn_sdiff G st.sub x
    have hAb := st.hAb
    have hApos : 1 ≤ A.card := card_pos.mpr ⟨X, mem_of_mem_erase hX⟩
    omega
  exact ⟨hPress, ⟨x, hxM, hxDeg⟩, hOut⟩

/-- Computable leaf sweep (Section 9.4 end). -/
def testAllLeavesLocal_fn (V D : Finset (Fin n)) (A : Finset (Fin r)) (hB : (univ \ A).card = b)
    (S : Fin r) (t : Tree r) (c : Fin n → Fin r) (hb : 2 ≤ b)
    (oracle : 3 ≤ b → DivOracle n b) :
    Option (PhaseExit n r × Option FixedSchedule.CallTree) :=
  (((A.erase S).filter (· ∉ internal A S t)).sort (· ≤ ·)).findSome? fun X =>
    localTestOnTerminal_fn G (s := s) V D A hB S X t c hb oracle

theorem testAllLeavesLocal_fn_spec {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S X0 : Fin r} {t : Tree r} {c : Fin n → Fin r}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (ht : Valid A S (AccessTree.edge G (V \ D) c) t)
    (hX0 : X0 ∈ A.erase S) (hX0leaf : X0 ∉ internal A S t)
    (hX0uniq : ∀ y ∈ internal A S t, AccessTree.edge G (V \ D) c X0 y → y = t.parent X0)
    (oracle : 3 ≤ b → DivOracle n b) :
    match testAllLeavesLocal_fn G (s := s) V D A hB S t c st.hb oracle with
    | some (ex, ot) => ex.Valid G V A s ∧ OracleTreeOk b D.card s ot
    | none =>
      (∀ X ∈ A.erase S, X ∉ internal A S t →
        (2 * b * (movable G (V \ D) c A X).card + 2 ≤ ∑ x ∈ movable G (V \ D) c A X, degIn G D x) ∧
        (∃ x ∈ movable G (V \ D) c A X, 2 * b + 1 ≤ degIn G D x) ∧
        (b ≤ ((A.erase X).filter (AccessTree.edge G (V \ D) c X)).card)) ∧
      b ≤ ((A.erase S).filter (· ∉ internal A S t)).card ∧
      b + 1 ≤ A.card := by
  set U := V \ D
  have hAS : A ≠ {S} := fun e => by rw [e] at hX0; simp at hX0
  unfold testAllLeavesLocal_fn
  cases hf : (((A.erase S).filter (· ∉ internal A S t)).sort (· ≤ ·)).findSome?
      (fun X => localTestOnTerminal_fn G (s := s) V D A hB S X t c st.hb oracle) with
  | some p =>
    rcases p with ⟨ex, ot⟩
    dsimp only
    obtain ⟨X, hXmem, hXres⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨hX, hXleaf⟩ := mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hXmem)
    have hsp := localTestOnTerminal_fn_spec G (hB := hB) st hd hStruct (Or.inr ⟨hX, ht, hXleaf⟩) oracle
    rw [hXres] at hsp
    exact hsp
  | none =>
    dsimp only
    have hall : ∀ X ∈ A.erase S, X ∉ internal A S t →
        (2 * b * (movable G U c A X).card + 2 ≤ ∑ x ∈ movable G U c A X, degIn G D x) ∧
        (∃ x ∈ movable G U c A X, 2 * b + 1 ≤ degIn G D x) ∧
        (b ≤ ((A.erase X).filter (AccessTree.edge G U c X)).card) := fun X hX hXleaf => by
      have hXnone := List.findSome?_eq_none_iff.mp hf X
        ((Finset.mem_sort (· ≤ ·)).mpr (mem_filter.mpr ⟨hX, hXleaf⟩))
      have hsp := localTestOnTerminal_fn_spec G (hB := hB) st hd hStruct (Or.inr ⟨hX, ht, hXleaf⟩) oracle
      rw [hXnone, ite_eq_right hAS] at hsp
      obtain ⟨hexh⟩ := hsp
      exact pressure_of_exhaust G st hd hX hexh
    set Leaves := (A.erase S).filter (· ∉ internal A S t)
    have hX0out : b ≤ ((A.erase X0).filter (AccessTree.edge G U c X0)).card := (hall X0 hX0 hX0leaf).2.2
    have hTargetSub : ((A.erase X0).filter (AccessTree.edge G U c X0)).erase (t.parent X0) ⊆ Leaves.erase X0 := by
      intro y hy
      obtain ⟨hyNeP, hyF⟩ := mem_erase.mp hy
      obtain ⟨hyEr, hyEdge⟩ := mem_filter.mp hyF
      obtain ⟨hyNeX0, hyA⟩ := mem_erase.mp hyEr
      have hyNotInt : y ∉ internal A S t := fun hInt => hyNeP (hX0uniq y hInt hyEdge)
      have hyNeS : y ≠ S := by
        intro hyS; subst y
        have hSInt : S ∈ internal A S t := by
          obtain ⟨z, hz, hmin⟩ := exists_min_image (A.erase S) t.rank ⟨X0, hX0⟩
          have hpA := (ht.2 z hz).1
          have hplt := (ht.2 z hz).2.2
          have hpS : t.parent z = S := by
            by_contra hne
            have := hmin (t.parent z) (mem_erase.mpr ⟨hne, hpA⟩); omega
          exact mem_image.mpr ⟨z, hz, hpS⟩
        exact hyNotInt hSInt
      exact mem_erase.mpr ⟨hyNeX0, mem_filter.mpr ⟨mem_erase.mpr ⟨hyNeS, hyA⟩, hyNotInt⟩⟩
    have hX0inL : X0 ∈ Leaves := mem_filter.mpr ⟨hX0, hX0leaf⟩
    have hLgeB : b ≤ Leaves.card := by
      have h1 := card_le_card hTargetSub
      rw [card_erase_of_mem hX0inL] at h1
      have h2 : ((A.erase X0).filter (AccessTree.edge G U c X0)).card - 1 ≤
          (((A.erase X0).filter (AccessTree.edge G U c X0)).erase (t.parent X0)).card := by
        by_cases hm : t.parent X0 ∈ (A.erase X0).filter (AccessTree.edge G U c X0)
        · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      have hpos : 1 ≤ Leaves.card := card_pos.mpr ⟨X0, hX0inL⟩
      omega
    have hAge : b + 1 ≤ A.card := by
      have h1 : Leaves.card ≤ (A.erase S).card := card_le_card (filter_subset _ _)
      rw [card_erase_of_mem st.hSA] at h1
      have hpos : 1 ≤ A.card := card_pos.mpr ⟨S, st.hSA⟩
      omega
    exact ⟨hall, hLgeB, hAge⟩

/-- Legacy wrapper for `testAllLeavesLocal`. -/
theorem testAllLeavesLocal {V D : Finset (Fin n)} {A : Finset (Fin r)} {hB : (univ \ A).card = b}
    {S X0 : Fin r} {t : Tree r} {c : Fin n → Fin r}
    (st : PhaseState G V A S b s c D) (hd : ∀ x ∈ V, degIn G V x ≤ r)
    (hStruct : (b = 2 → IsBipartiteOn G D) ∧ (3 ≤ b → IsClean G D b))
    (ht : Valid A S (AccessTree.edge G (V \ D) c) t)
    (hX0 : X0 ∈ A.erase S) (hX0leaf : X0 ∉ internal A S t)
    (hX0uniq : ∀ y ∈ internal A S t, AccessTree.edge G (V \ D) c X0 y → y = t.parent X0)
    (oracle : 3 ≤ b → DivOracle n b) :
    (∃ (ex : PhaseExit n r) (calls : ℕ), ex.Valid G V A s ∧ calls ≤ 1) ∨
    ((∀ X ∈ A.erase S, X ∉ internal A S t →
        (2 * b * (movable G (V \ D) c A X).card + 2 ≤ ∑ x ∈ movable G (V \ D) c A X, degIn G D x) ∧
        (∃ x ∈ movable G (V \ D) c A X, 2 * b + 1 ≤ degIn G D x) ∧
        (b ≤ ((A.erase X).filter (AccessTree.edge G (V \ D) c X)).card)) ∧
      b ≤ ((A.erase S).filter (· ∉ internal A S t)).card ∧
      b + 1 ≤ A.card) := by
  have h := testAllLeavesLocal_fn_spec G (hB := hB) st hd hStruct ht hX0 hX0leaf hX0uniq oracle
  cases hr : testAllLeavesLocal_fn G (s := s) V D A hB S t c st.hb oracle with
  | some p => rw [hr] at h; exact Or.inl ⟨p.1, 1, h.1, le_rfl⟩
  | none => rw [hr] at h; exact Or.inr h

end KKMS.FixedLocalTest
