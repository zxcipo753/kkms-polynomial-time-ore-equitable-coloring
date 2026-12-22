module

public import KKMS.IndexedRows

@[expose] public section

namespace KKMS

open SimpleGraph Finset

/-- The width-square estimate with the root palette retained. This uses the subtree
invariant of the actual returned node, before projecting away its width-square field. -/
theorem weighted_short_rounds {N k s : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {nc : NodeCost} (hN : N = k * s) (hI : NodeCostInv G univ k s nc) :
    k * nc.shortRounds ≤ 24 * N ^ 2 := by
  have hw : nc.widths ≤ 2 * N := by
    calc nc.widths ≤ (2 * k - 1) * s := hI.widths_le
         _ ≤ (2 * k) * s := Nat.mul_le_mul_right _ (by omega)
         _ = 2 * N := by rw [hN, Nat.mul_assoc]
  calc k * nc.shortRounds ≤ k * (12 * nc.widthSq) := Nat.mul_le_mul_left _ hI.shortRounds_le
       _ ≤ k * (12 * (2 * N * s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
         (hI.widthSq_le.trans (Nat.mul_le_mul_right s hw)))
       _ = 24 * N ^ 2 := by rw [hN]; ring

/-- Only the branch k < n uses the padded search. -/
lemma strictOreColor_weighted (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hOre : HasOreDegreeLe G (2 * k - 1)) (hkn : k < n) :
    let c := (strictOreColor n k hn hk G).2
    c.paddedN = k * ((n + k - 1) / k) ∧ k * c.shortRounds ≤ 24 * c.paddedN ^ 2 ∧
    c.pairChecks ≤ c.paddedN * (c.widths + c.nodes) + 6 * k * c.shortRounds := by
  unfold strictOreColor
  simp only [dite_eq_right (Nat.not_le.mpr hkn)]
  obtain ⟨hnN, hlt, _, hs⟩ := padSize_bounds hn hk hkn
  set s := (n + k - 1) / k
  set N := k * s
  set H := paddedGraph (N := N) G
  have hed : HasStrictOreOn H univ k := (hasStrictOreOn_univ_iff H k).mpr
    (paddedGraph_hasOre hnN (by omega) G hOre)
  have hc := strictNode_spec H N univ k s (by simp) hk (by omega) (by simp [N]) hed
  cases he : strictNode H univ k s N with
  | mk classes nc =>
    rw [he] at hc
    exact ⟨rfl, weighted_short_rounds H (k := k) (s := s) (nc := nc) rfl hc.2, hc.2.pops_le⟩

namespace StrictSpaceCost

variable {n k m : ℕ} {c : StrictSpaceCost}

lemma stack_bound (ht : c.time.Valid n)
    (hr : k * c.time.shortRounds ≤ 24 * c.time.paddedN ^ 2) :
    c.initialSlots ≤ 4 * c.time.paddedN ^ 2 ∧ c.popBudget k ≤ 148 * c.time.paddedN ^ 2 := by
  obtain ⟨_, hnodes, hw, _⟩ := ht
  have hi : c.initialSlots ≤ 4 * c.time.paddedN ^ 2 := by
    calc c.initialSlots ≤ c.time.paddedN * (4 * c.time.paddedN) :=
           Nat.mul_le_mul_left _ (by omega : c.time.widths + c.time.nodes ≤ 4 * c.time.paddedN)
         _ = 4 * c.time.paddedN ^ 2 := by ring
  refine ⟨hi, ?_⟩
  rw [popBudget, Nat.mul_assoc]
  omega

set_option maxHeartbeats 800000 in
lemma indexed_bound (hn : 1 ≤ n) (hk : 1 ≤ k) (ht : c.time.Valid n)
    (hs : k < n → k * c.time.shortRounds ≤ 24 * c.time.paddedN ^ 2) :
    c.indexedWork n k ≤ 4800 * min k n * n ^ 2 := by
  unfold indexedWork
  by_cases hd : n ≤ k
  · rw [ite_eq_left hd, min_eq_right hd]
    exact (Nat.le_mul_of_pos_right n (Nat.one_le_pow 2 n hn)).trans
      (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide))
  rw [ite_eq_right hd, min_eq_left (by omega : k ≤ n)]
  have ⟨hi, hp⟩ := stack_bound ht (hs (by omega))
  obtain ⟨hlt, hnodes, _, _, hgain, hf, _, hr, _, _, hsh, hsteps, _⟩ := ht
  let N := c.time.paddedN
  have ha : 1 ≤ N ∨ N = 0 := by omega
  have hn2 : N ≤ N ^ 2 := by
    rcases ha with h | h
    · exact (Nat.pow_one N).symm.le.trans (Nat.pow_le_pow_right h (by decide : 1 ≤ 2))
    · simp [h]
  have h1 : k * N * (c.time.nodes + c.time.steps) ≤ 14 * k * N ^ 2 := by
    calc k * N * (c.time.nodes + c.time.steps) ≤ k * N * (14 * N) :=
           Nat.mul_le_mul_left _ (by omega)
         _ = 14 * k * N ^ 2 := by ring
  have h2 : 2 * k * c.popBudget k ≤ 296 * k * N ^ 2 := by
    calc 2 * k * c.popBudget k ≤ 2 * k * (148 * N ^ 2) := Nat.mul_le_mul_left _ hp
         _ = 296 * k * N ^ 2 := by ring
  have h3 : 20 * k * c.time.rounds ≤ 640 * k * N ^ 2 := by
    calc 20 * k * c.time.rounds ≤ 20 * k * (32 * N ^ 2) := Nat.mul_le_mul_left _ hr
         _ = 640 * k * N ^ 2 := by ring
  have h4 : 2 * k * c.time.shifts ≤ 160 * k * N ^ 2 := by
    calc 2 * k * c.time.shifts ≤ 2 * k * (80 * N ^ 2) := Nat.mul_le_mul_left _ hsh
         _ = 160 * k * N ^ 2 := by ring
  have hNsq : c.time.paddedN ^ 2 = N ^ 2 := rfl
  have h5 : 2 * k * (c.time.fullShifts + 2 * N) ≤ 10 * k * N ^ 2 := by
    calc 2 * k * (c.time.fullShifts + 2 * N) ≤ 2 * k * (5 * N ^ 2) :=
           Nat.mul_le_mul_left _ (by omega)
         _ = 10 * k * N ^ 2 := by ring
  have h6 : c.initialSlots ≤ 4 * k * N ^ 2 := hi.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 4 hk))
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add h1 h2) h3) h4) h5) h6).trans
  calc _ = 1124 * k * N ^ 2 := by ring
       _ ≤ 1200 * k * (2 * n) ^ 2 := Nat.mul_le_mul
         (Nat.mul_le_mul_right _ (by decide)) (Nat.pow_le_pow_left hlt.le 2)
       _ = 4800 * k * n ^ 2 := by ring

lemma valid_of_search (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ht : c.time.Valid n) (hrows : c.rowSlots = (if n ≤ k then 0 else 2 * m))
    (hsearch : k < n → c.time.paddedN = k * ((n + k - 1) / k) ∧
      k * c.time.shortRounds ≤ 24 * c.time.paddedN ^ 2 ∧ c.time.pairChecks ≤ c.popBudget k) : c.Valid n k m := by
  refine ⟨ht, hrows, ?_, ?_, ?_, indexed_bound hn hk ht (fun h => (hsearch h).2.1)⟩
  · have hlt := ht.1
    unfold space_words
    by_cases hd : n ≤ k
    · rw [ite_eq_left hd]; omega
    rw [ite_eq_right hd] at hrows ⊢
    omega
  · intro hd
    exact ⟨ite_eq_left hd, ite_eq_left hd⟩
  · intro hkn
    obtain ⟨hN, hr, hp⟩ := hsearch hkn
    obtain ⟨hi, hb⟩ := stack_bound ht hr
    exact ⟨hN, hr, hi, hb, hp⟩

end StrictSpaceCost

/-- Run the strict driver with adjacency decisions made from the compact index. -/
def indexedColor (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : (Fin n → Fin k) × StrictCost :=
  if hkn : k < n then
    let s := (n + k - 1) / k
    let N := k * s
    let hN : n ≤ N := (padSize_bounds hn hk hkn).1
    let (classes, nc) := Compact.rootNode G hN k s
    let cpad := classesToColoring k hk classes
    let c : Fin n → Fin k := fun u =>
      if hu : u.val < N then cpad ⟨u.val, hu⟩ else ⟨0, hk⟩
    (c, toStrictCost N nc)
  else strictOreColor n k hn hk G

/-- The index changes neither a label nor a counter in the original algorithm. -/
theorem indexedColor_eq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    indexedColor n k hn hk G = strictOreColor n k hn hk G := by
  unfold indexedColor
  by_cases hkn : k < n
  · simp only [dite_eq_left hkn, Compact.rootNode_eq, strictOreColor,
      dite_eq_right (Nat.not_le.mpr hkn)]
  rw [dite_eq_right hkn]

def strictOreSpace (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Fin n → Fin k) × StrictSpaceCost :=
  let res := indexedColor n k hn hk G
  (res.1, ⟨res.2, if n ≤ k then 0 else rowVolume G⟩)

theorem strictOreSpace_spec (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hOre : HasOreDegreeLe G (2 * k - 1)) :
    let res := strictOreSpace n k hn hk G
    IsEquitableColoring G k res.1 ∧ IsEquitableColoringFloorCeil G k res.1 ∧
      res.2.Valid n k G.edgeFinset.card := by
  simp only [strictOreSpace, indexedColor_eq]
  obtain ⟨heq, hfc, ht⟩ := strictOreColor_spec n k hn hk G hOre
  refine ⟨heq, hfc, StrictSpaceCost.valid_of_search hn hk ht ?_
    (strictOreColor_weighted n k hn hk G hOre)⟩
  rw [rowVolume_eq]

theorem theorem1_1_strictOreSpace : SpecGate.Theorem1_1_StrictOreSpaceStmt :=
  by
    refine ⟨strictOreSpace, ?_⟩
    intro n k hn hk G _ ho
    obtain ⟨he, hc, hv⟩ := strictOreSpace_spec n k hn hk G ho
    refine ⟨he, hc, hv, hv.2.2.2.2.2, hv.2.2.1, ?_⟩
    by_cases hd : n ≤ k
    · simp only [strictOreSpace, indexedColor_eq, strictOreColor, dite_eq_left hd]
      exact Nat.zero_le _
    exact (hv.2.2.2.2.1 (by omega)).2.2.2.2

namespace Compact

variable {n N k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Charge a slot only on the original row of a selected center. -/
def incidences (h : n ≤ N) (V : Finset (Fin N)) (j : ℕ) : ℕ :=
  ∑ x : Fin n, if liftVertex h x ∈ V ∧ (originalRow G h V x).card = j then
    (originalRow G h V x).card else 0

lemma incidence_slots (h : n ≤ N) (V : Finset (Fin N)) (j : ℕ) :
    incidences G h V j ≤ rowVolume G := by
  refine le_trans ?_ (originalRow_total G h V)
  apply sum_le_sum
  intro x _
  split
  · exact le_rfl
  · exact Nat.zero_le _

/-- Simultaneous storage for the root index, the active filtered rows,
the incidence lists, the active padding, pending siblings and bucket arrays.
Node descriptors and reusable scratch are charged at their reserved sizes. -/
def occupied (h : n ≤ N) (V : Finset (Fin N)) (L : List (Finset (Fin N)))
    (j frames : ℕ) : ℕ :=
  n + (n + (build G h univ).slots + (∑ x : Fin n, (originalRow G h V x).card) +
    incidences G h V j) + (padding n V).card + ((V :: L).map Finset.card).sum +
    8 * (4 * j + 1) + 4 * frames + 64 * N

theorem workspace (hn : 1 ≤ n) (hk : 1 ≤ k) (ho : HasOreDegreeLe G (2 * k - 1))
    (hkn : k < n) (h : n ≤ N) (hN : N = k * ((n + k - 1) / k))
    {V : Finset (Fin N)} {L : List (Finset (Fin N))} (hf : Frontier N (V :: L))
    {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hl : HasStrictOreOn (paddedGraph G) V j) :
    let c := (strictOreSpace n k hn hk G).2
    (build G h V).shared.card ≤ j ∧
      occupied G h V L j N ≤ c.space_words n k ∧
      c.space_words n k ≤ 192 * (n + G.edgeFinset.card + 1) := by
  let c := (strictOreSpace n k hn hk G).2
  have hv : c.Valid n k G.edgeFinset.card := (strictOreSpace_spec n k hn hk G ho).2.2
  have he : c.time.paddedN = N := (hv.2.2.2.2.1 hkn).1.trans hN.symm
  have ht := padding_le G hj hl
  refine ⟨ht, ?_, hv.2.2.1⟩
  have hr := hv.2.1
  have hs := index_slots G h univ
  have ha := originalRow_total G h V
  have hi := incidence_slots G h V j
  have hp := frontier_slots hf
  rw [rowVolume_eq] at ha hi
  change occupied G h V L j N ≤ c.space_words n k
  unfold occupied StrictSpaceCost.space_words
  rw [ite_eq_right (Nat.not_le.mpr hkn)] at hr ⊢
  omega

/-- Addresses in the actual depth-first order. A child is selected by
the same tests as in strictNode. The push stores just its pending list,
including an empty list for a completed first sibling. -/
inductive Visit (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (K S : ℕ) :
    Finset (Fin N) → ℕ → ℕ → List (Finset (Fin N)) → Prop
  | root : Visit H K S univ K S []
  | down {V j u L} (parent : Visit H K S V j u L)
      {a : Child N} (ha : a ∈ children H V j u) :
      Visit H K S a.active a.palette a.width (a.pending :: L)

theorem visit_inv {H : SimpleGraph (Fin N)} [DecidableRel H.Adj]
    {K S j u : ℕ} {V : Finset (Fin N)} {L : List (Finset (Fin N))}
    (hk : 1 ≤ K) (hs : 1 ≤ S) (hN : N = K * S) (ho : HasStrictOreOn H univ K)
    (v : Visit H K S V j u L) :
    Frontier N (V :: L) ∧ V.card + L.length ≤ N ∧ 1 ≤ j ∧ j ≤ K ∧ 1 ≤ u ∧
      V.card = j * u ∧ HasStrictOreOn H V j := by
  induction v with
  | root =>
    exact ⟨.start, by simp, hk, le_rfl, hs, by rw [card_univ, Fintype.card_fin, hN], ho⟩
  | @down U i t M _ a ha ih =>
    obtain ⟨hf, hp, hi, hik, ht, hc, hOre⟩ := ih
    have h := strictNode_spec H (N - M.length) U i t (by omega) hi ht hc hOre
    obtain ⟨haU, hbU, hd, hlt, hj, hji, hu, he, hl⟩ := h.2.below a ha
    exact ⟨.push hf haU hbU hd, by rw [List.length_cons]; omega, hj, hji.trans hik, hu, he, hl⟩

/-- At every reachable call both the row representation and the workspace
bound follow from the root input promise. Local Ore bounds, the disjoint
stack and the number of live descriptors are consequences. -/
theorem execution_space (hn : 1 ≤ n) (hk : 1 ≤ k) (ho : HasOreDegreeLe G (2 * k - 1))
    (hkn : k < n) (hN : N = k * ((n + k - 1) / k))
    {V : Finset (Fin N)} {L : List (Finset (Fin N))} {j u : ℕ}
    (v : Visit (paddedGraph G) k ((n + k - 1) / k) V j u L) :
    let h : n ≤ N := hN.symm ▸ (padSize_bounds hn hk hkn).1
    let c := (strictOreSpace n k hn hk G).2
    (∀ x, (build G h V).row h x = nbrsIn (paddedGraph G) V x) ∧
      (build G h V).shared.card ≤ j ∧ (V :: L).Pairwise Disjoint ∧
      (V :: L).length ≤ N ∧
      occupied G h V L j (V :: L).length ≤ c.space_words n k ∧
      c.space_words n k ≤ 192 * (n + G.edgeFinset.card + 1) := by
  obtain ⟨hnN, hlt, _, hs⟩ := padSize_bounds hn hk hkn
  have h : n ≤ N := by omega
  have he : HasStrictOreOn (paddedGraph (N := N) G) univ k :=
    (hasStrictOreOn_univ_iff _ _).mpr (paddedGraph_hasOre h (by omega) G ho)
  obtain ⟨hf, hp, hj, hjk, hu, hc, hl⟩ := visit_inv hk (by omega) hN he v
  have hlen : (V :: L).length ≤ N := by
    have := Nat.mul_pos hj hu
    rw [List.length_cons]
    omega
  obtain ⟨hw, hw', hm⟩ := workspace G hn hk ho hkn h hN hf hj hjk hl
  refine ⟨read_row G h V, hw, frontier_disjoint hf, hlen, le_trans ?_ hw', hm⟩
  unfold occupied
  omega

end Compact

end KKMS
