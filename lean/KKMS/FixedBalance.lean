module

public import KKMS.FixedOneInacc
public import KKMS.BicliqueTransfer
public import KKMS.FixedSchedule

@[expose] public section

/-! Section 9.3: Delayed coloring, special components (`K_{b+1}` and `K_{b,b}`),
symmetry swaps, solo exchanges (`lem:exchange`), and exchange chains (`lem:chain`). -/

namespace KKMS.FixedBalance

open SimpleGraph Finset FixedPhase LeafRouting AccessTree FixedOneInacc BicliqueTransfer

variable {n r s b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-! ### 1. Special components (`K_{b+1}` and `K_{b,b}`) and clean sides -/

/-- A `(b + 1)`-clique inside `D`. When `Δ(D) ≤ b`, it is automatically a component of `G[D]`. -/
def IsCliqueComp (D Q : Finset (Fin n)) (b : ℕ) : Prop :=
  Q ⊆ D ∧ Q.card = b + 1 ∧ IsCliqueIn G Q

/-- A `K_{b, b}` biclique inside `D`. When `Δ(D) ≤ b`, it is automatically a component of `G[D]`. -/
def IsBicliqueComp (D Q : Finset (Fin n)) (b : ℕ) : Prop :=
  Q ⊆ D ∧ ∃ A B : Finset (Fin n),
    Disjoint A B ∧ A ∪ B = Q ∧ A.card = b ∧ B.card = b ∧
    IsIndep G A ∧ IsIndep G B ∧ ∀ a ∈ A, ∀ y ∈ B, G.Adj a y

/-- A special component (`K_{b+1}` or `K_{b,b}`) inside `D`. -/
def IsSpecialComp (D Q : Finset (Fin n)) (b : ℕ) : Prop :=
  IsCliqueComp G D Q b ∨ IsBicliqueComp G D Q b

def NoClique (D : Finset (Fin n)) (b : ℕ) : Prop :=
  ∀ Q : Finset (Fin n), ¬ IsCliqueComp G D Q b

def NoBiclique (D : Finset (Fin n)) (b : ℕ) : Prop :=
  ∀ Q : Finset (Fin n), ¬ IsBicliqueComp G D Q b

def IsClean (D : Finset (Fin n)) (b : ℕ) : Prop :=
  NoClique G D b ∧ NoBiclique G D b

def IsBipartiteOn (D : Finset (Fin n)) : Prop :=
  ∃ P : Finset (Fin n), P ⊆ D ∧ IsIndep G P ∧ IsIndep G (D \ P)

/-- Every vertex of a `(b + 1)`-clique has degree `b` inside it, so when `Δ(D) ≤ b`,
a `(b + 1)`-clique has no edges leaving it in `D` and is a connected component of `G[D]`. -/
lemma cliqueComp_closed {D Q : Finset (Fin n)} (hdeg : ∀ x ∈ D, degIn G D x ≤ b)
    (hQ : IsCliqueComp G D Q b) :
    (∀ x ∈ Q, degIn G Q x = b) ∧
    (∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q) ∧
    (∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y) := by
  obtain ⟨hQD, hQc, hQcl⟩ := hQ
  have hdegQ : ∀ x ∈ Q, degIn G Q x = b := by
    intro x hx
    have heq : nbrsIn G Q x = Q.erase x := by
      ext y; simp only [mem_nbrsIn, mem_erase]
      exact ⟨fun ⟨hyQ, hxy⟩ => ⟨(G.ne_of_adj hxy).symm, hyQ⟩,
        fun ⟨hyx, hyQ⟩ => ⟨hyQ, hQcl x hx y hyQ hyx.symm⟩⟩
    unfold degIn; rw [heq, card_erase_of_mem hx, hQc]; omega
  refine ⟨hdegQ, ?_, ?_⟩
  · intro x hx y hyD hxy
    by_contra hynotQ
    have hsub : insert y (nbrsIn G Q x) ⊆ nbrsIn G D x := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hzQ
      · exact (mem_nbrsIn G).mpr ⟨hyD, hxy⟩
      · exact (mem_nbrsIn G).mpr ⟨hQD ((mem_nbrsIn G).mp hzQ).1, ((mem_nbrsIn G).mp hzQ).2⟩
    have hynot : y ∉ nbrsIn G Q x := fun h => hynotQ ((mem_nbrsIn G).mp h).1
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hynot] at hle
    have h1 := hdegQ x hx
    have h2 := hdeg x (hQD hx)
    unfold degIn at h1 h2; omega
  · intro x hx y hy
    by_cases hxy : x = y
    · subst y; exact ReachIn.refl hx
    · exact ReachIn.step (ReachIn.refl hx) hy (hQcl x hx y hy hxy)

/-- Every vertex of a `K_{b,b}` has degree `b` inside it, so when `Δ(D) ≤ b`,
a `K_{b,b}` has no edges leaving it in `D` and (for `1 ≤ b`) is connected. -/
lemma bicliqueComp_closed {D Q : Finset (Fin n)} (hb : 1 ≤ b)
    (hdeg : ∀ x ∈ D, degIn G D x ≤ b) (hQ : IsBicliqueComp G D Q b) :
    Q.card = 2 * b ∧
    (∀ x ∈ Q, degIn G Q x = b) ∧
    (∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q) ∧
    (∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y) := by
  obtain ⟨hQD, A, B, hAB, hU, hAc, hBc, hAi, hBi, hall⟩ := hQ
  have hQc : Q.card = 2 * b := by rw [← hU, card_union_of_disjoint hAB, hAc, hBc]; omega
  have hnbrA : ∀ a ∈ A, nbrsIn G Q a = B := by
    intro a ha
    ext y; simp only [mem_nbrsIn]
    constructor
    · rintro ⟨hyQ, hay⟩
      rw [← hU] at hyQ
      exact (mem_union.mp hyQ).resolve_left fun hyA => hAi a ha y hyA hay
    · intro hyB
      exact ⟨hU ▸ mem_union_right _ hyB, hall a ha y hyB⟩
  have hnbrB : ∀ y ∈ B, nbrsIn G Q y = A := by
    intro y hy
    ext a; simp only [mem_nbrsIn]
    constructor
    · rintro ⟨haQ, hya⟩
      rw [← hU] at haQ
      exact (mem_union.mp haQ).resolve_right fun haB => hBi y hy a haB hya
    · intro haA
      exact ⟨hU ▸ mem_union_left _ haA, (hall a haA y hy).symm⟩
  have hdegQ : ∀ x ∈ Q, degIn G Q x = b := by
    intro x hx
    rw [← hU] at hx
    rcases mem_union.mp hx with hxA | hxB
    · unfold degIn; rw [hnbrA x hxA, hBc]
    · unfold degIn; rw [hnbrB x hxB, hAc]
  refine ⟨hQc, hdegQ, ?_, ?_⟩
  · intro x hx y hyD hxy
    by_contra hynotQ
    have hsub : insert y (nbrsIn G Q x) ⊆ nbrsIn G D x := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hzQ
      · exact (mem_nbrsIn G).mpr ⟨hyD, hxy⟩
      · exact (mem_nbrsIn G).mpr ⟨hQD ((mem_nbrsIn G).mp hzQ).1, ((mem_nbrsIn G).mp hzQ).2⟩
    have hynot : y ∉ nbrsIn G Q x := fun h => hynotQ ((mem_nbrsIn G).mp h).1
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hynot] at hle
    have h1 := hdegQ x hx
    have h2 := hdeg x (hQD hx)
    unfold degIn at h1 h2; omega
  · intro x hx y hy
    have hAne : A.Nonempty := card_pos.mp (by omega)
    have hBne : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨b0, hb0⟩ := hBne
    have hx' := hx; rw [← hU] at hx'
    have hy' := hy; rw [← hU] at hy'
    rcases mem_union.mp hx' with hxA | hxB <;> rcases mem_union.mp hy' with hyA | hyB
    · exact ReachIn.step (ReachIn.step (ReachIn.refl hx) (hU ▸ mem_union_right _ hb0) (hall x hxA b0 hb0))
        hy (hall y hyA b0 hb0).symm
    · exact ReachIn.step (ReachIn.refl hx) hy (hall x hxA y hyB)
    · exact ReachIn.step (ReachIn.refl hx) hy (hall y hyA x hxB).symm
    · exact ReachIn.step (ReachIn.step (ReachIn.refl hx) (hU ▸ mem_union_left _ ha0) (hall a0 ha0 x hxB).symm)
        hy (hall a0 ha0 y hyB)

/-- Every closed nonempty connected subset of `D` equals the unique component in `componentsOf G D`
containing any of its vertices. -/
lemma mem_componentsOf_of_closed_conn {D Q : Finset (Fin n)}
    (hQsub : Q ⊆ D) (hQne : Q.Nonempty)
    (hQcl : ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q)
    (hQconn : ∀ x ∈ Q, ∀ y ∈ Q, ReachIn G Q x y) :
    Q ∈ componentsOf G D := by
  obtain ⟨v, hvQ⟩ := hQne
  obtain ⟨hprops, _, hcov⟩ := componentsOf_spec G D
  have hvD : v ∈ D := hQsub hvQ
  rw [← hcov] at hvD
  have hex : ∃ C ∈ componentsOf G D, v ∈ C := by
    have hgen : ∀ (ls : List (Finset (Fin n))), v ∈ ls.foldr (· ∪ ·) ∅ → ∃ C ∈ ls, v ∈ C := by
      intro ls; induction ls with
      | nil => intro h; exact (notMem_empty v h).elim
      | cons C tl ih =>
        intro h; rcases mem_union.mp h with h1 | h2
        · exact ⟨C, List.mem_cons_self, h1⟩
        · obtain ⟨K, hK, hvK⟩ := ih h2; exact ⟨K, List.mem_cons_of_mem _ hK, hvK⟩
    exact hgen _ hvD
  obtain ⟨C, hCmem, hvC⟩ := hex
  obtain ⟨hCsub, _, hCcl, hCconn⟩ := hprops C hCmem
  have hQeqC : Q = C := by
    apply Subset.antisymm
    · intro x hx
      have hstay : ∀ a b', ReachIn G Q a b' → a ∈ C → b' ∈ C := by
        intro a b' hr; induction hr with
        | refl _ => exact id
        | @step p q _ hqQ hadj ih => intro ha; exact hCcl p (ih ha) q (hQsub hqQ) hadj
      exact hstay v x (hQconn v hvQ x hx) hvC
    · intro x hx
      have hstay : ∀ a b', ReachIn G C a b' → a ∈ Q → b' ∈ Q := by
        intro a b' hr; induction hr with
        | refl _ => exact id
        | @step p q _ hqC hadj ih => intro ha; exact hQcl p (ih ha) q (hCsub hqC) hadj
      exact hstay v x (hCconn v hvC x hx) hvQ
  rwa [hQeqC]

/-- Computable checker for a `(b + 1)`-clique component `Q`. -/
def isCliqueCompBool (Q : Finset (Fin n)) (b : ℕ) : Bool :=
  decide (Q.card = b + 1 ∧ ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v)

/-- Computable checker for a `K_{b, b}` biclique component `Q`. -/
def isBicliqueCompBool (Q : Finset (Fin n)) (b : ℕ) : Bool :=
  if h : Q.Nonempty then
    let x := Q.min' h
    let B := nbrsIn G Q x
    let A := Q \ B
    decide (A.card = b ∧ B.card = b ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) ∧
      (∀ u ∈ A, ∀ v ∈ B, G.Adj u v))
  else false

def isSpecialCompBool (Q : Finset (Fin n)) (b : ℕ) : Bool :=
  isCliqueCompBool G Q b || isBicliqueCompBool G Q b

lemma isCliqueCompBool_iff {D Q : Finset (Fin n)} (hQD : Q ⊆ D) :
    isCliqueCompBool G Q b = true ↔ IsCliqueComp G D Q b := by
  unfold isCliqueCompBool IsCliqueComp IsCliqueIn
  simp [hQD]

lemma isBicliqueCompBool_iff {D Q : Finset (Fin n)} (hb : 1 ≤ b) (hQD : Q ⊆ D) :
    isBicliqueCompBool G Q b = true ↔ IsBicliqueComp G D Q b := by
  unfold isBicliqueCompBool IsBicliqueComp IsIndep
  constructor
  · intro h
    split_ifs at h with hne
    obtain ⟨hAc, hBc, hAi, hBi, hall⟩ := of_decide_eq_true h
    set x := Q.min' hne
    set B := nbrsIn G Q x
    set A := Q \ B
    have hBsub : B ⊆ Q := filter_subset _ _
    exact ⟨hQD, A, B, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hBsub, hAc, hBc, hAi, hBi, hall⟩
  · rintro ⟨_, A, B, hAB, hU, hAc, hBc, hAi, hBi, hall⟩
    have hQne : Q.Nonempty := by
      have hAne : A.Nonempty := card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hAne
      exact ⟨a, hU ▸ mem_union_left _ ha⟩
    rw [dite_eq_left hQne]
    set x := Q.min' hQne
    have hxQ : x ∈ Q := min'_mem Q hQne
    rw [← hU] at hxQ
    have hdecide : ∀ (A' B' : Finset (Fin n)), Disjoint A' B' → A' ∪ B' = Q →
        A'.card = b → B'.card = b →
        (∀ u ∈ A', ∀ v ∈ A', ¬ G.Adj u v) → (∀ u ∈ B', ∀ v ∈ B', ¬ G.Adj u v) →
        (∀ u ∈ A', ∀ v ∈ B', G.Adj u v) → x ∈ A' →
        nbrsIn G Q x = B' ∧ Q \ nbrsIn G Q x = A' := by
      intro A' B' hAB' hU' _ _ hAi' _ hall' hxA'
      have h1 : nbrsIn G Q x = B' := by
        ext y; simp only [mem_nbrsIn]
        refine ⟨fun ⟨hyQ, hxy⟩ => (mem_union.mp (hU'.symm ▸ hyQ)).resolve_left (fun hyA' => hAi' x hxA' y hyA' hxy),
          fun hyB' => ⟨hU' ▸ mem_union_right _ hyB', hall' x hxA' y hyB'⟩⟩
      refine ⟨h1, ?_⟩
      rw [h1, ← hU', union_sdiff_cancel_right hAB']
    rcases mem_union.mp hxQ with hxA | hxB
    · obtain ⟨h1, h2⟩ := hdecide A B hAB hU hAc hBc hAi hBi hall hxA
      dsimp only
      rw [h2, h1]
      exact decide_eq_true ⟨hAc, hBc, hAi, hBi, hall⟩
    · obtain ⟨h1, h2⟩ := hdecide B A hAB.symm (by rw [union_comm, hU]) hBc hAc hBi hAi
        (fun u hu v hv => (hall v hv u hu).symm) hxB
      dsimp only
      rw [h2, h1]
      exact decide_eq_true ⟨hBc, hAc, hBi, hAi, fun u hu v hv => (hall v hv u hu).symm⟩

/-- Find a `K_{b,b}` component of `G[D]`, if any exists. -/
def findBicliqueComp (D : Finset (Fin n)) (b : ℕ) : Option (Finset (Fin n)) :=
  (componentsOf G D).find? (fun Q => isBicliqueCompBool G Q b)

/-- Find the special component (`K_{b+1}` or `K_{b,b}`) containing `p` in `G[D]`, if any. -/
def findSpecialCompAt (D : Finset (Fin n)) (b : ℕ) (p : Fin n) : Option (Finset (Fin n)) :=
  (componentsOf G D).find? (fun Q => decide (p ∈ Q) && isSpecialCompBool G Q b)

/-- Number of `K_{b,b}` components in `G[D]`. -/
def bicliqueCount (D : Finset (Fin n)) (b : ℕ) : ℕ :=
  ((componentsOf G D).filter (fun Q => isBicliqueCompBool G Q b)).length

lemma findBicliqueComp_spec {D : Finset (Fin n)} (hb : 1 ≤ b) (hdeg : ∀ x ∈ D, degIn G D x ≤ b) :
    (∀ Q, findBicliqueComp G D b = some Q → Q ∈ componentsOf G D ∧ IsBicliqueComp G D Q b) ∧
    (findBicliqueComp G D b = none → NoBiclique G D b) := by
  obtain ⟨hprops, _, _⟩ := componentsOf_spec G D
  constructor
  · intro Q hQ
    unfold findBicliqueComp at hQ
    have hmem := List.mem_of_find?_eq_some hQ
    have hbool : isBicliqueCompBool G Q b = true := by simpa using List.find?_some hQ
    exact ⟨hmem, (isBicliqueCompBool_iff G hb (hprops Q hmem).1).mp hbool⟩
  · intro hnone Q hQ
    have hcl := bicliqueComp_closed G hb hdeg hQ
    have hQne : Q.Nonempty := card_pos.mp (by omega)
    have hmem := mem_componentsOf_of_closed_conn G hQ.1 hQne hcl.2.2.1 hcl.2.2.2
    have hfn := List.find?_eq_none.mp hnone Q hmem
    have ht := (isBicliqueCompBool_iff G hb hQ.1).mpr hQ
    exact hfn ht

lemma findSpecialCompAt_spec {D : Finset (Fin n)} {p : Fin n} (hb : 1 ≤ b)
    (hdeg : ∀ x ∈ D, degIn G D x ≤ b) :
    (∀ Q, findSpecialCompAt G D b p = some Q →
      Q ∈ componentsOf G D ∧ p ∈ Q ∧ IsSpecialComp G D Q b) ∧
    (findSpecialCompAt G D b p = none → ∀ Q, p ∈ Q → ¬ IsSpecialComp G D Q b) := by
  obtain ⟨hprops, _, _⟩ := componentsOf_spec G D
  constructor
  · intro Q hQ
    unfold findSpecialCompAt at hQ
    have hmem := List.mem_of_find?_eq_some hQ
    have hbool : (decide (p ∈ Q) && isSpecialCompBool G Q b) = true := by simpa using List.find?_some hQ
    rw [Bool.and_eq_true] at hbool
    have hpQ : p ∈ Q := of_decide_eq_true hbool.1
    have hsp : IsSpecialComp G D Q b := by
      unfold isSpecialCompBool at hbool
      rw [Bool.or_eq_true] at hbool
      rcases hbool.2 with h1 | h2
      · exact Or.inl ((isCliqueCompBool_iff G (hprops Q hmem).1).mp h1)
      · exact Or.inr ((isBicliqueCompBool_iff G hb (hprops Q hmem).1).mp h2)
    exact ⟨hmem, hpQ, hsp⟩
  · intro hnone Q hpQ hsp
    have hQmem : Q ∈ componentsOf G D := by
      rcases hsp with hcl | hbi
      · have hc := cliqueComp_closed G hdeg hcl
        exact mem_componentsOf_of_closed_conn G hcl.1 ⟨p, hpQ⟩ hc.2.1 hc.2.2
      · have hc := bicliqueComp_closed G hb hdeg hbi
        exact mem_componentsOf_of_closed_conn G hbi.1 ⟨p, hpQ⟩ hc.2.2.1 hc.2.2.2
    have hfn := List.find?_eq_none.mp hnone Q hQmem
    have hspb : isSpecialCompBool G Q b = true := by
      unfold isSpecialCompBool; rw [Bool.or_eq_true]
      rcases hsp with hcl | hbi
      · exact Or.inl ((isCliqueCompBool_iff G hcl.1).mpr hcl)
      · exact Or.inr ((isBicliqueCompBool_iff G hb hbi.1).mpr hbi)
    have : (decide (p ∈ Q) && isSpecialCompBool G Q b) = true := by simp [hpQ, hspb]
    exact hfn this

omit [DecidableRel G.Adj] in
/-- Removing a vertex from a graph cannot create any `K_{b+1}` or `K_{b,b}` component. -/
lemma isClean_erase {D : Finset (Fin n)} (h : IsClean G D b) (v : Fin n) :
    IsClean G (D.erase v) b :=
  ⟨fun Q hQ => h.1 Q ⟨Subset.trans hQ.1 (erase_subset v D), hQ.2⟩,
   fun Q hQ => h.2 Q ⟨Subset.trans hQ.1 (erase_subset v D), hQ.2⟩⟩

omit [DecidableRel G.Adj] in
lemma noClique_subset {D₁ D₂ : Finset (Fin n)} (hsub : D₁ ⊆ D₂) (h : NoClique G D₂ b) :
    NoClique G D₁ b :=
  fun Q hQ => h Q ⟨Subset.trans hQ.1 hsub, hQ.2⟩

omit [DecidableRel G.Adj] in
lemma noBiclique_subset {D₁ D₂ : Finset (Fin n)} (hsub : D₁ ⊆ D₂) (h : NoBiclique G D₂ b) :
    NoBiclique G D₁ b :=
  fun Q hQ => h Q ⟨Subset.trans hQ.1 hsub, hQ.2⟩

/-! ### 2. Symmetry permutation on a special component (`sec:lazy`) -/

/-- Build an explicit involution swapping two disjoint equal-sized finsets `A, B ⊆ Fin n`,
fixing every vertex outside `A ∪ B`, and mapping `a0 ∈ A` to `b0 ∈ B`. -/
def swapShoresPerm (A B : Finset (Fin n)) (_hAB : Disjoint A B)
    (_hcard : A.card = B.card) (a0 b0 : Fin n) (_ha0 : a0 ∈ A) (_hb0 : b0 ∈ B) :
    Equiv.Perm (Fin n) :=
  let A' := A.erase a0
  let B' := B.erase b0
  let as := A'.sort (· ≤ ·)
  let bs := B'.sort (· ≤ ·)
  let pairs : List (Fin n × Fin n) := (a0, b0) :: as.zip bs
  pairs.foldr (fun xy acc => Equiv.swap xy.1 xy.2 * acc) 1

private lemma disjoint_swaps_perm {l : List (Fin n × Fin n)}
    (hnd1 : (l.map Prod.fst).Nodup) (hnd2 : (l.map Prod.snd).Nodup)
    (hdisj : ∀ a ∈ l.map Prod.fst, a ∉ l.map Prod.snd) :
    let π := l.foldr (fun xy acc => Equiv.swap xy.1 xy.2 * acc) 1
    (∀ p ∈ l, π p.1 = p.2 ∧ π p.2 = p.1) ∧
    (∀ x, x ∉ l.map Prod.fst → x ∉ l.map Prod.snd → π x = x) := by
  induction l with
  | nil => simp
  | cons p tl ih =>
    rcases p with ⟨a, y⟩
    obtain ⟨ha_not1, hnd1'⟩ := List.nodup_cons.mp hnd1
    obtain ⟨hy_not2, hnd2'⟩ := List.nodup_cons.mp hnd2
    have hay : a ≠ y := fun e => hdisj a List.mem_cons_self (e ▸ List.mem_cons_self)
    have ha_not2 : a ∉ tl.map Prod.snd := fun h => hdisj a List.mem_cons_self (List.mem_cons_of_mem y h)
    have hy_not1 : y ∉ tl.map Prod.fst := fun h => hdisj y (List.mem_cons_of_mem a h) List.mem_cons_self
    have hdisj' : ∀ u ∈ tl.map Prod.fst, u ∉ tl.map Prod.snd := fun u hu hv =>
      hdisj u (List.mem_cons_of_mem a hu) (List.mem_cons_of_mem y hv)
    obtain ⟨hmem_tl, hout_tl⟩ := ih hnd1' hnd2' hdisj'
    set π' := tl.foldr (fun xy acc => Equiv.swap xy.1 xy.2 * acc) 1
    change (∀ q ∈ (a, y) :: tl, (Equiv.swap a y * π') q.1 = q.2 ∧ (Equiv.swap a y * π') q.2 = q.1) ∧
      (∀ x, x ∉ a :: tl.map Prod.fst → x ∉ y :: tl.map Prod.snd → (Equiv.swap a y * π') x = x)
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · simp only [Equiv.Perm.mul_apply, hout_tl a ha_not1 ha_not2, hout_tl y hy_not1 hy_not2,
          Equiv.swap_apply_left, Equiv.swap_apply_right, and_self]
      · obtain ⟨h1, h2⟩ := hmem_tl q hq'
        have hq1_ne_a : q.1 ≠ a := fun e => ha_not1 (List.mem_map.mpr ⟨q, hq', e⟩)
        have hq1_ne_y : q.1 ≠ y := fun e => hy_not1 (List.mem_map.mpr ⟨q, hq', e⟩)
        have hq2_ne_a : q.2 ≠ a := fun e => ha_not2 (List.mem_map.mpr ⟨q, hq', e⟩)
        have hq2_ne_y : q.2 ≠ y := fun e => hy_not2 (List.mem_map.mpr ⟨q, hq', e⟩)
        simp only [Equiv.Perm.mul_apply, h1, h2,
          Equiv.swap_apply_of_ne_of_ne hq2_ne_a hq2_ne_y,
          Equiv.swap_apply_of_ne_of_ne hq1_ne_a hq1_ne_y, and_self]
    · intro x hx1 hx2
      have hxa : x ≠ a := fun e => hx1 (e ▸ List.mem_cons_self)
      have hxy : x ≠ y := fun e => hx2 (e ▸ List.mem_cons_self)
      have hx1' : x ∉ tl.map Prod.fst := fun h => hx1 (List.mem_cons_of_mem a h)
      have hx2' : x ∉ tl.map Prod.snd := fun h => hx2 (List.mem_cons_of_mem y h)
      simp only [Equiv.Perm.mul_apply, hout_tl x hx1' hx2', Equiv.swap_apply_of_ne_of_ne hxa hxy]

lemma swapShoresPerm_spec (A B : Finset (Fin n)) (hAB : Disjoint A B)
    (hcard : A.card = B.card) (a0 b0 : Fin n) (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) :
    let π := swapShoresPerm A B hAB hcard a0 b0 ha0 hb0
    π a0 = b0 ∧ π b0 = a0 ∧
    (∀ x ∈ A, π x ∈ B) ∧ (∀ x ∈ B, π x ∈ A) ∧
    (∀ x, x ∉ A ∪ B → π x = x) := by
  set A' := A.erase a0
  set B' := B.erase b0
  set as := A'.sort (· ≤ ·)
  set bs := B'.sort (· ≤ ·)
  have hlen : as.length = bs.length := by
    simp only [as, bs, length_sort, A', B', card_erase_of_mem ha0, card_erase_of_mem hb0, hcard]
  have hfst : ((a0, b0) :: as.zip bs).map Prod.fst = a0 :: as := by
    simp [List.map_fst_zip (le_of_eq hlen)]
  have hsnd : ((a0, b0) :: as.zip bs).map Prod.snd = b0 :: bs := by
    simp [List.map_snd_zip (le_of_eq hlen.symm)]
  have hnd1 : (((a0, b0) :: as.zip bs).map Prod.fst).Nodup := by
    rw [hfst]; refine List.nodup_cons.mpr ⟨?_, A'.sort_nodup _⟩
    simp [as, A']
  have hnd2 : (((a0, b0) :: as.zip bs).map Prod.snd).Nodup := by
    rw [hsnd]; refine List.nodup_cons.mpr ⟨?_, B'.sort_nodup _⟩
    simp [bs, B']
  have hmemA : ∀ x, x ∈ a0 :: as ↔ x ∈ A := fun x => by
    simp only [List.mem_cons, as, mem_sort, A', mem_erase]
    constructor
    · rintro (rfl | ⟨_, h⟩); exact ha0; exact h
    · intro hx; by_cases h : x = a0; exact Or.inl h; exact Or.inr ⟨h, hx⟩
  have hmemB : ∀ x, x ∈ b0 :: bs ↔ x ∈ B := fun x => by
    simp only [List.mem_cons, bs, mem_sort, B', mem_erase]
    constructor
    · rintro (rfl | ⟨_, h⟩); exact hb0; exact h
    · intro hx; by_cases h : x = b0; exact Or.inl h; exact Or.inr ⟨h, hx⟩
  have hdisj : ∀ a ∈ ((a0, b0) :: as.zip bs).map Prod.fst,
      a ∉ ((a0, b0) :: as.zip bs).map Prod.snd := by
    rw [hfst, hsnd]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hAB ((hmemA x).mp hx1) ((hmemB x).mp hx2)
  obtain ⟨hmem, hout⟩ := disjoint_swaps_perm hnd1 hnd2 hdisj
  have hp0 := hmem (a0, b0) List.mem_cons_self
  refine ⟨hp0.1, hp0.2, ?_, ?_, ?_⟩
  · intro x hxA
    have hx : x ∈ ((a0, b0) :: as.zip bs).map Prod.fst := by rw [hfst]; exact (hmemA x).mpr hxA
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hq' := hmem q hq
    change ((((a0, b0) :: as.zip bs).foldr (fun (xy : Fin n × Fin n) acc => Equiv.swap xy.1 xy.2 * acc) 1) q.1) ∈ B
    rw [hq'.1]
    exact (hmemB q.2).mp (hsnd ▸ List.mem_map_of_mem (f := Prod.snd) hq)
  · intro x hxB
    have hx : x ∈ ((a0, b0) :: as.zip bs).map Prod.snd := by rw [hsnd]; exact (hmemB x).mpr hxB
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hq' := hmem q hq
    change ((((a0, b0) :: as.zip bs).foldr (fun (xy : Fin n × Fin n) acc => Equiv.swap xy.1 xy.2 * acc) 1) q.2) ∈ A
    rw [hq'.2]
    exact (hmemA q.1).mp (hfst ▸ List.mem_map_of_mem (f := Prod.fst) hq)
  · intro x hx
    have h1 : x ∉ ((a0, b0) :: as.zip bs).map Prod.fst := by
      rw [hfst]; intro h; exact hx (mem_union_left _ ((hmemA x).mp h))
    have h2 : x ∉ ((a0, b0) :: as.zip bs).map Prod.snd := by
      rw [hsnd]; intro h; exact hx (mem_union_right _ ((hmemB x).mp h))
    exact hout x h1 h2

/-- Symmetry permutation on a special component `Q` of `D` containing `p` and `v`:
fixes everything outside `Q`, swaps `p ↔ v`, and is an automorphism of `G[D]`! -/
def specialSwapPerm (_D Q : Finset (Fin n)) (b : ℕ) (p v : Fin n) : Equiv.Perm (Fin n) :=
  if isCliqueCompBool G Q b then Equiv.swap p v
  else
    if hne : Q.Nonempty then
      let x := Q.min' hne
      let B := nbrsIn G Q x
      let A := Q \ B
      if h : Disjoint A B ∧ A.card = B.card then
        if hpA : p ∈ A then
          if hvB : v ∈ B then swapShoresPerm A B h.1 h.2 p v hpA hvB
          else Equiv.swap p v
        else if hpB : p ∈ B then
          if hvA : v ∈ A then swapShoresPerm B A h.1.symm h.2.symm p v hpB hvA
          else Equiv.swap p v
        else 1
      else 1
    else 1

/-- If `Q` is a special component of `D` containing `p` and `v`, then `π = specialSwapPerm G D Q b p v`
maps `D.erase v` bijectively onto `D.erase p` and preserves adjacency on `D`! -/
theorem specialSwapPerm_spec {D Q : Finset (Fin n)} {p v : Fin n} (hb : 1 ≤ b)
    (hdeg : ∀ x ∈ D, degIn G D x ≤ b)
    (hsp : IsSpecialComp G D Q b) (hpQ : p ∈ Q) (hvQ : v ∈ Q) :
    let π := specialSwapPerm G D Q b p v
    π p = v ∧ π v = p ∧
    (∀ x ∈ D, π x ∈ D) ∧
    (∀ x ∈ D, ∀ y ∈ D, G.Adj x y → G.Adj (π x) (π y)) ∧
    (∀ x ∈ D.erase v, π x ∈ D.erase p) := by
  have hQsub : Q ⊆ D := hsp.elim (fun h => h.1) (fun h => h.1)
  have hcl_closed : ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q :=
    hsp.elim (fun h => (cliqueComp_closed G hdeg h).2.1) (fun h => (bicliqueComp_closed G hb hdeg h).2.2.1)
  have hswap_ok : ∀ (π : Equiv.Perm (Fin n)), π p = v → π v = p →
      (∀ x ∈ Q, π x ∈ Q) → (∀ x, x ∉ Q → π x = x) →
      (∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → G.Adj (π x) (π y)) →
      π p = v ∧ π v = p ∧ (∀ x ∈ D, π x ∈ D) ∧
      (∀ x ∈ D, ∀ y ∈ D, G.Adj x y → G.Adj (π x) (π y)) ∧
      (∀ x ∈ D.erase v, π x ∈ D.erase p) := by
    intro π hpv hvp hQmap hout hQadj
    have hDmap : ∀ x ∈ D, π x ∈ D := fun x hx => by
      by_cases hxQ : x ∈ Q
      · exact hQsub (hQmap x hxQ)
      · rw [hout x hxQ]; exact hx
    refine ⟨hpv, hvp, hDmap, ?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxQ : x ∈ Q
      · have hyQ : y ∈ Q := hcl_closed x hxQ y hy hxy
        exact hQadj x hxQ y hyQ hxy
      · have hyQ : y ∉ Q := fun h => hxQ (hcl_closed y h x hx hxy.symm)
        rw [hout x hxQ, hout y hyQ]; exact hxy
    · intro x hx
      obtain ⟨hxv, hxD⟩ := mem_erase.mp hx
      refine mem_erase.mpr ⟨fun e => hxv (π.injective (e.trans hvp.symm)), hDmap x hxD⟩
  unfold specialSwapPerm
  by_cases hcl : isCliqueCompBool G Q b = true
  · rw [hcl, ite_eq_left rfl]
    have hQc : IsCliqueComp G D Q b := (isCliqueCompBool_iff G hQsub).mp hcl
    refine hswap_ok (Equiv.swap p v) (Equiv.swap_apply_left p v) (Equiv.swap_apply_right p v) ?_ ?_ ?_
    · intro x hx
      by_cases hxp : x = p
      · subst x; rw [Equiv.swap_apply_left]; exact hvQ
      · by_cases hxv : x = v
        · subst x; rw [Equiv.swap_apply_right]; exact hpQ
        · rw [Equiv.swap_apply_of_ne_of_ne hxp hxv]; exact hx
    · intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hpQ)) (fun e => hx (e ▸ hvQ))
    · intro x hx y hy hxy
      have hne : Equiv.swap p v x ≠ Equiv.swap p v y := fun e => G.ne_of_adj hxy ((Equiv.swap p v).injective e)
      have hx' : Equiv.swap p v x ∈ Q := by
        by_cases hxp : x = p; subst x; simpa using hvQ
        by_cases hxv : x = v; subst x; simpa using hpQ
        rwa [Equiv.swap_apply_of_ne_of_ne hxp hxv]
      have hy' : Equiv.swap p v y ∈ Q := by
        by_cases hyp : y = p; subst y; simpa using hvQ
        by_cases hyv : y = v; subst y; simpa using hpQ
        rwa [Equiv.swap_apply_of_ne_of_ne hyp hyv]
      exact hQc.2.2 _ hx' _ hy' hne
  · rw [Bool.not_eq_true] at hcl
    rw [hcl, ite_eq_right (by simp)]
    have hbi : IsBicliqueComp G D Q b := hsp.resolve_left fun hc => by
      have := (isCliqueCompBool_iff G hQsub).mpr hc; simp [hcl] at this
    have hQne : Q.Nonempty := ⟨p, hpQ⟩
    rw [dite_eq_left hQne]
    set x := Q.min' hQne
    set B := nbrsIn G Q x
    set A := Q \ B
    have hbib := (isBicliqueCompBool_iff G hb hQsub).mpr hbi
    unfold isBicliqueCompBool at hbib
    rw [dite_eq_left hQne] at hbib
    obtain ⟨hAc, hBc, hAi, hBi, hall⟩ := of_decide_eq_true hbib
    have hBsub : B ⊆ Q := filter_subset _ _
    have hAB : Disjoint A B := Finset.sdiff_disjoint
    have hU : A ∪ B = Q := Finset.sdiff_union_of_subset hBsub
    have hcond : Disjoint A B ∧ A.card = B.card := ⟨hAB, hAc.trans hBc.symm⟩
    rw [dite_eq_left hcond]
    have hAdjIff : ∀ u ∈ Q, ∀ w ∈ Q, G.Adj u w ↔ (u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A) := by
      intro u hu w hw
      rcases mem_union.mp (hU.symm ▸ hu) with huA | huB <;> rcases mem_union.mp (hU.symm ▸ hw) with hwA | hwB
      · exact iff_of_false (hAi u huA w hwA) (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact Finset.disjoint_left.mp hAB hwA h; exact Finset.disjoint_left.mp hAB huA h)
      · exact iff_of_true (hall u huA w hwB) (Or.inl ⟨huA, hwB⟩)
      · exact iff_of_true (hall w hwA u huB).symm (Or.inr ⟨huB, hwA⟩)
      · exact iff_of_false (hBi u huB w hwB) (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact Finset.disjoint_left.mp hAB h huB; exact Finset.disjoint_left.mp hAB h hwB)
    by_cases hpA : p ∈ A
    · rw [dite_eq_left hpA]
      by_cases hvB : v ∈ B
      · rw [dite_eq_left hvB]
        have hs := swapShoresPerm_spec A B hAB hcond.2 p v hpA hvB
        dsimp only at hs
        have hAsubQ : A ⊆ Q := hU ▸ subset_union_left
        have hBsubQ : B ⊆ Q := hU ▸ subset_union_right
        refine hswap_ok _ hs.1 hs.2.1 ?_ ?_ ?_
        · intro u hu
          rcases mem_union.mp (hU.symm ▸ hu) with huA | huB
          · exact hBsubQ (hs.2.2.1 u huA)
          · exact hAsubQ (hs.2.2.2.1 u huB)
        · intro u hu; exact hs.2.2.2.2 u (hU.symm ▸ hu)
        · intro u hu w hw huw
          rcases (hAdjIff u hu w hw).mp huw with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
          · exact (hall _ (hs.2.2.2.1 w hwB) _ (hs.2.2.1 u huA)).symm
          · exact hall _ (hs.2.2.2.1 u huB) _ (hs.2.2.1 w hwA)
      · rw [dite_eq_right hvB]
        have hvA : v ∈ A := (mem_union.mp (hU.symm ▸ hvQ)).resolve_right hvB
        refine hswap_ok (Equiv.swap p v) (Equiv.swap_apply_left p v) (Equiv.swap_apply_right p v) ?_ ?_ ?_
        · intro u hu
          by_cases h1 : u = p; subst u; simpa using hvQ
          by_cases h2 : u = v; subst u; simpa using hpQ
          rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro u hu; exact Equiv.swap_apply_of_ne_of_ne (fun e => hu (e ▸ hpQ)) (fun e => hu (e ▸ hvQ))
        · intro u hu w hw huw
          have hmemA : ∀ z ∈ A, Equiv.swap p v z ∈ A := fun z hz => by
            by_cases h1 : z = p; subst z; simpa using hvA
            by_cases h2 : z = v; subst z; simpa using hpA
            rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hfixB : ∀ z ∈ B, Equiv.swap p v z = z := fun z hz =>
            Equiv.swap_apply_of_ne_of_ne (fun e => Finset.disjoint_left.mp hAB hpA (e ▸ hz))
              (fun e => Finset.disjoint_left.mp hAB hvA (e ▸ hz))
          rcases (hAdjIff u hu w hw).mp huw with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
          · rw [hfixB w hwB]; exact hall _ (hmemA u huA) w hwB
          · rw [hfixB u huB]; exact (hall _ (hmemA w hwA) u huB).symm
    · rw [dite_eq_right hpA]
      have hpB : p ∈ B := (mem_union.mp (hU.symm ▸ hpQ)).resolve_left hpA
      rw [dite_eq_left hpB]
      by_cases hvA : v ∈ A
      · rw [dite_eq_left hvA]
        have hs := swapShoresPerm_spec B A hAB.symm hcond.2.symm p v hpB hvA
        dsimp only at hs
        have hAsubQ : A ⊆ Q := hU ▸ subset_union_left
        have hBsubQ : B ⊆ Q := hU ▸ subset_union_right
        refine hswap_ok _ hs.1 hs.2.1 ?_ ?_ ?_
        · intro u hu
          rcases mem_union.mp (hU.symm ▸ hu) with huA | huB
          · exact hBsubQ (hs.2.2.2.1 u huA)
          · exact hAsubQ (hs.2.2.1 u huB)
        · intro u hu; exact hs.2.2.2.2 u (by rw [union_comm, hU]; exact hu)
        · intro u hu w hw huw
          rcases (hAdjIff u hu w hw).mp huw with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
          · exact (hall _ (hs.2.2.1 w hwB) _ (hs.2.2.2.1 u huA)).symm
          · exact hall _ (hs.2.2.1 u huB) _ (hs.2.2.2.1 w hwA)
      · rw [dite_eq_right hvA]
        have hvB : v ∈ B := (mem_union.mp (hU.symm ▸ hvQ)).resolve_left hvA
        refine hswap_ok (Equiv.swap p v) (Equiv.swap_apply_left p v) (Equiv.swap_apply_right p v) ?_ ?_ ?_
        · intro u hu
          by_cases h1 : u = p; subst u; simpa using hvQ
          by_cases h2 : u = v; subst u; simpa using hpQ
          rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro u hu; exact Equiv.swap_apply_of_ne_of_ne (fun e => hu (e ▸ hpQ)) (fun e => hu (e ▸ hvQ))
        · intro u hu w hw huw
          have hmemB : ∀ z ∈ B, Equiv.swap p v z ∈ B := fun z hz => by
            by_cases h1 : z = p; subst z; simpa using hvB
            by_cases h2 : z = v; subst z; simpa using hpB
            rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hfixA : ∀ z ∈ A, Equiv.swap p v z = z := fun z hz =>
            Equiv.swap_apply_of_ne_of_ne (fun e => Finset.disjoint_left.mp hAB (e ▸ hz) hpB)
              (fun e => Finset.disjoint_left.mp hAB (e ▸ hz) hvB)
          rcases (hAdjIff u hu w hw).mp huw with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
          · rw [hfixA u huA]; exact hall u huA _ (hmemB w hwB)
          · rw [hfixA w hwA]; exact (hall w hwA _ (hmemB u huB)).symm

omit [DecidableRel G.Adj] in
/-- Transport an equal `b`-coloring of `U₀` along a graph isomorphism `π : U ≃ U₀` (`π` is a
permutation of `Fin n` mapping `U` into `U₀` with `U.card = U₀.card` and preserving edges on `U`). -/
lemma equal_comp_perm {U U₀ : Finset (Fin n)} {f₀ : Fin n → Fin b} {π : Equiv.Perm (Fin n)}
    (hcard : U.card = U₀.card) (hmap : ∀ x ∈ U, π x ∈ U₀)
    (hadj : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → G.Adj (π x) (π y))
    (heq : IsEqualOn G U₀ b f₀) :
    IsEqualOn G U b (f₀ ∘ π) := by
  have himg : U.image π = U₀ := Finset.eq_of_subset_of_card_le
    (fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hmap x hx)
    (by rw [card_image_of_injective U π.injective, hcard])
  refine ⟨fun u hu v hv huv => heq.1 (π u) (hmap u hu) (π v) (hmap v hv) (hadj u hu v hv huv), ?_⟩
  have hclass : ∀ j : Fin b, (colorClassOn U (f₀ ∘ π) j).card = (colorClassOn U₀ f₀ j).card := by
    intro j
    refine Finset.card_bij (fun x _ => π x) ?_ (fun _ _ _ _ e => π.injective e) ?_
    · intro x hx; obtain ⟨hxU, hfx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hmap x hxU, hfx⟩
    · intro y hy; obtain ⟨hyU₀, hfy⟩ := mem_filter.mp hy
      obtain ⟨x, hxU, rfl⟩ := mem_image.mp (himg.symm ▸ hyU₀)
      exact ⟨x, mem_filter.mpr ⟨hxU, hfy⟩, rfl⟩
  intro i j; rw [hclass i, hclass j, heq.2 i j]

/-! ### 3. Delayed balancing (`sec:lazy`, at most one divisible call) -/

/-- Validity predicate for the optional recursive call tree returned by a palette-`b` oracle call
inside a parent graph of order `≤ N` and class size `s`. -/
def OracleTreeValid (b N s c : ℕ) (ot : Option FixedSchedule.CallTree) : Prop :=
  ∀ tr, ot = some tr →
    3 ≤ b ∧ tr.Valid N c b ∧ (b ≤ N → tr.ConnectedValid N s c b)

/-- Universal validity over all parent bounds `(N, s, c)` above `(Vcard, q)`. -/
def OracleTreeOk (b Vcard q : ℕ) (ot : Option FixedSchedule.CallTree) : Prop :=
  ∀ N s c : ℕ, 1 ≤ N → 1 ≤ s → 1 ≤ c → Vcard ≤ N → q ≤ s → OracleTreeValid b N s c ot

lemma oracleTreeOk_none (b Vcard q : ℕ) : OracleTreeOk b Vcard q none :=
  fun _ _ _ _ _ _ _ _ _ h => by cases h

lemma oracleTreeOk_mono {b V1 V2 q1 q2 : ℕ} {ot : Option FixedSchedule.CallTree}
    (hV : V1 ≤ V2) (hq : q1 ≤ q2) (h : OracleTreeOk b V1 q1 ot) :
    OracleTreeOk b V2 q2 ot :=
  fun N s c hN hs hc hVN hqs => h N s c hN hs hc (hV.trans hVN) (hq.trans hqs)

/-- Inductive divisible solver oracle for palette `b` (`b ≥ 3`): solves any divisible admissible
subset `U ⊆ Fin n` (`|U| = b * q`, `Δ(U) ≤ b`, `NoClique`, and `Odd b → NoBiclique`), returning
BOTH the equal `b`-coloring AND its actual executed `FixedSchedule.CallTree`! -/
structure DivOracle (n b : ℕ) where
  solve : (G : SimpleGraph (Fin n)) → [DecidableRel G.Adj] →
    (U : Finset (Fin n)) → (q : ℕ) → (Fin n → Fin b) × FixedSchedule.CallTree
  spec : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) (q : ℕ),
    U.card = b * q → (∀ x ∈ U, degIn G U x ≤ b) → NoClique G U b →
    (Odd b → NoBiclique G U b) → IsEqualOn G U b (solve G U q).1
  valid : ∀ (N c : ℕ), 1 ≤ N → 1 ≤ c →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) (q : ℕ),
      U.card ≤ N → U.card = b * q → (∀ x ∈ U, degIn G U x ≤ b) → NoClique G U b →
      (Odd b → NoBiclique G U b) → FixedSchedule.CallTree.Valid N c b (solve G U q).2
  connValid : ∀ (N s c : ℕ), 1 ≤ N → 1 ≤ s → 1 ≤ c → b ≤ N →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) (q : ℕ),
      U.card ≤ N → q ≤ s → U.card = b * q → (∀ x ∈ U, degIn G U x ≤ b) → NoClique G U b →
      (Odd b → NoBiclique G U b) → FixedSchedule.CallTree.ConnectedValid N s c b (solve G U q).2

/-- Under `Δ(U) ≤ r`, every odd-shore biclique of order `2r` has BOTH shores of size `r`,
hence `NoBiclique G U r` rules out EVERY `IsOddShoreBicliqueOn G r B`! -/
lemma noOddShoreBiclique_of_deg_le
    {U : Finset (Fin n)} {r : ℕ} (hd : ∀ x ∈ U, degIn G U x ≤ r)
    (hNoBic : Odd r → NoBiclique G U r) :
    ∀ B ⊆ U, ¬ IsOddShoreBicliqueOn G r B := by
  intro B hBU ⟨A, B', hBUeq, hdisj, hoddA, hA1, _, hABsum, hbi⟩
  have hAcardLe : A.card ≤ r := by
    have hBne : B'.Nonempty := card_pos.mp (by omega)
    obtain ⟨b0, hb0⟩ := hBne
    have hsub : A ⊆ nbrsIn G U b0 := fun a ha =>
      (mem_nbrsIn G).mpr ⟨hBU (hBUeq ▸ mem_union_left _ ha), (hbi a ha b0 hb0).symm⟩
    exact (card_le_card hsub).trans (hd b0 (hBU (hBUeq ▸ mem_union_right _ hb0)))
  have hBcardLe : B'.card ≤ r := by
    obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
    have hsub : B' ⊆ nbrsIn G U a0 := fun b hb =>
      (mem_nbrsIn G).mpr ⟨hBU (hBUeq ▸ mem_union_right _ hb), hbi a0 ha0 b hb⟩
    exact (card_le_card hsub).trans (hd a0 (hBU (hBUeq ▸ mem_union_left _ ha0)))
  have hAeq : A.card = r := by omega
  have hBeq : B'.card = r := by omega
  have hOddR : Odd r := hAeq ▸ hoddA
  have hAind : IsIndep G A := fun x hx y hy hxy => by
    have hsub : insert y B' ⊆ nbrsIn G U x :=
      insert_subset ((mem_nbrsIn G).mpr ⟨hBU (hBUeq ▸ mem_union_left _ hy), hxy⟩)
        (fun b hb => (mem_nbrsIn G).mpr ⟨hBU (hBUeq ▸ mem_union_right _ hb), hbi x hx b hb⟩)
    have hyNotB : y ∉ B' := Finset.disjoint_left.mp hdisj hy
    have hle := (card_le_card hsub).trans (hd x (hBU (hBUeq ▸ mem_union_left _ hx)))
    rw [card_insert_of_notMem hyNotB, hBeq] at hle; omega
  have hBind : IsIndep G B' := fun x hx y hy hxy => by
    have hsub : insert y A ⊆ nbrsIn G U x :=
      insert_subset ((mem_nbrsIn G).mpr ⟨hBU (hBUeq ▸ mem_union_right _ hy), hxy⟩)
        (fun a ha => (mem_nbrsIn G).mpr ⟨hBU (hBUeq ▸ mem_union_left _ ha), (hbi a ha x hx).symm⟩)
    have hyNotA : y ∉ A := Finset.disjoint_right.mp hdisj hy
    have hle := (card_le_card hsub).trans (hd x (hBU (hBUeq ▸ mem_union_right _ hx)))
    rw [card_insert_of_notMem hyNotA, hAeq] at hle; omega
  exact hNoBic hOddR B ⟨hBU, A, B', hdisj, hBUeq.symm, hAeq, hBeq, hAind, hBind, hbi⟩

/-- Base divisible oracle for `r = 3` built directly from `BicliqueTransfer.solveDisconnectedThree`,
emitting a concrete leaf `FixedSchedule.CallTree` with `0` recursive calls! -/
def divOracleThree (n : ℕ) : DivOracle n 3 where
  solve := fun G _ U _ =>
    match (solveDisconnectedThree G U).1 with
    | some c => (c, .node 3 (max 1 (U.card ^ 2)) (max 1 U.card) [])
    | none => (fun _ => 0, .node 3 1 1 [])
  spec := fun G _ U q hUcard hd hNoCl hOddNoBic => by
    have hOre : HasOreOn G U 6 := fun u hu v hv _ => by
      have h1 := hd u hu; have h2 := hd v hv; omega
    have hK4 : ∀ Q ⊆ U, Q.card = 4 → ¬ IsCliqueIn G Q := fun Q hQU hQc hcl => hNoCl Q ⟨hQU, hQc, hcl⟩
    have hNoBi : ∀ B ⊆ U, ¬ IsOddShoreBicliqueOn G 3 B := noOddShoreBiclique_of_deg_le G hd hOddNoBic
    obtain ⟨c, hsome, heq⟩ := solveDisconnectedThree_succeeds_of_nonDivComp G hOre hK4 (Or.inl hNoBi)
    rw [hsome]
    exact isEqualOn_of_isEquitableOn_dvd (by decide) (by rw [hUcard]; simp) heq
  valid := fun N c hN hc G _ U _ hUN _ _ _ _ => by
    have hown1 : max 1 (U.card ^ 2) ≤ c * N ^ 18 := by
      have h1 : 1 ≤ c * N ^ 18 := Nat.mul_pos hc (Nat.pow_pos hN)
      have h2 : U.card ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hUN 2
      have h3 : N ^ 2 ≤ N ^ 18 := Nat.pow_le_pow_right hN (by decide : 2 ≤ 18)
      have h4 : N ^ 18 ≤ c * N ^ 18 := Nat.le_mul_of_pos_left _ hc
      exact max_le h1 (h2.trans (h3.trans h4))
    have hlive1 : max 1 U.card ≤ FixedSchedule.frame N := by
      have h1 := FixedSchedule.frame_pos hN
      have h2 : U.card ≤ FixedSchedule.frame N := by
        have hN2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN
        unfold FixedSchedule.frame; omega
      exact max_le h1 h2
    cases (solveDisconnectedThree G U).1 with
    | some col =>
        exact .node 3 (max 1 (U.card ^ 2)) (max 1 U.card) [] le_rfl (le_max_left _ _) hown1
          (le_max_left _ _) hlive1 (by simp) (fun _ h => by cases h) (fun _ h => by cases h)
    | none =>
        exact .node 3 1 1 [] le_rfl le_rfl (Nat.mul_pos hc (Nat.pow_pos hN))
          le_rfl (FixedSchedule.frame_pos hN) (by simp) (fun _ h => by cases h) (fun _ h => by cases h)
  connValid := fun N s c hN _ hc h3N G _ U _ hUN _ _ _ _ _ => by
    have hown1 : max 1 (U.card ^ 2) ≤ c * N ^ 18 := by
      have h1 : 1 ≤ c * N ^ 18 := Nat.mul_pos hc (Nat.pow_pos hN)
      have h2 : U.card ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hUN 2
      have h3 : N ^ 2 ≤ N ^ 18 := Nat.pow_le_pow_right hN (by decide : 2 ≤ 18)
      have h4 : N ^ 18 ≤ c * N ^ 18 := Nat.le_mul_of_pos_left _ hc
      exact max_le h1 (h2.trans (h3.trans h4))
    have hlive1 : max 1 U.card ≤ FixedSchedule.frame N := by
      have h1 := FixedSchedule.frame_pos hN
      have h2 : U.card ≤ FixedSchedule.frame N := by
        have hN2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN
        unfold FixedSchedule.frame; omega
      exact max_le h1 h2
    cases (solveDisconnectedThree G U).1 with
    | some col =>
        exact .node 3 (max 1 (U.card ^ 2)) (max 1 U.card) [] le_rfl h3N (le_max_left _ _) hown1
          (le_max_left _ _) hlive1 (by simp) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    | none =>
        exact .node 3 1 1 [] le_rfl h3N le_rfl (Nat.mul_pos hc (Nat.pow_pos hN))
          le_rfl (FixedSchedule.frame_pos hN) (by simp) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)

/-- Balance a bipartite set `U` of size `2 * q` and max degree `≤ 2` with `0` recursive calls. -/
def balanceTwo (U : Finset (Fin n)) (q : ℕ) : Fin n → Fin 2 :=
  match orientTwoColor G U q with
  | some P => fun x => if x ∈ P then (0 : Fin 2) else (1 : Fin 2)
  | none => fun _ => (0 : Fin 2)

theorem balanceTwo_spec {U : Finset (Fin n)} {q : ℕ}
    (hcard : U.card = 2 * q) (hbip : IsBipartiteOn G U) (hdeg : ∀ x ∈ U, degIn G U x ≤ 2) :
    IsEqualOn G U 2 (balanceTwo G U q) := by
  unfold balanceTwo
  have hspec := orientTwoColor_spec G U q
  cases ho : orientTwoColor G U q with
  | none =>
    rw [ho] at hspec
    exact (hspec (deg2_bipartite_balanced G hcard hbip hdeg)).elim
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
      have hcard_all : ∀ j : Fin 2,
          (colorClassOn U (fun x => if x ∈ P then (0 : Fin 2) else (1 : Fin 2)) j).card = q := by
        intro j
        fin_cases j
        · exact h0.symm ▸ hPc
        · change (colorClassOn U (fun x => if x ∈ P then (0 : Fin 2) else (1 : Fin 2)) 1).card = q
          rw [h1, card_sdiff_of_subset hPU, hcard, hPc]; omega
      intro i j; exact (hcard_all i).trans (hcard_all j).symm

/-- Given a list of disjoint `K_{b,b}` components (`b ≥ 3`, odd) and a proper coloring of the rest
with one extra vertex in color `col`, color all bicliques sequentially using `colorOddBiclique`
so the extra unit simply shifts to a final color `col'` and every class grows by `2 * m`! -/
def attachOddBicliques (b : ℕ) (hb : 3 ≤ b) :
    List (Finset (Fin n)) → (Fin n → Fin b) → Fin b → (Fin n → Fin b) × Fin b
  | [], f, col => (f, col)
  | Q :: qs, f, col =>
    let col' : Fin b := ⟨(col.val + 1) % b, Nat.mod_lt _ (by omega)⟩
    let cQ : Fin n → Fin b :=
      if hne : Q.Nonempty then
        let x := Q.min' hne
        let B := nbrsIn G Q x
        let A := Q \ B
        colorOddBiclique A B b col col'
      else f
    let f' : Fin n → Fin b := fun v => if v ∈ Q then cQ v else f v
    attachOddBicliques b hb qs f' col'

lemma attachOddBicliques_spec (hb : 3 ≤ b) (hodd : Odd b) :
    ∀ (qs : List (Finset (Fin n))) (U : Finset (Fin n)) (f : Fin n → Fin b) (col : Fin b) (q : ℕ),
      qs.Pairwise Disjoint →
      (∀ Q ∈ qs, Disjoint Q U) →
      (∀ Q ∈ qs, ∀ x ∈ Q, ∀ y ∈ U ∪ qs.foldr (· ∪ ·) ∅, G.Adj x y → y ∈ Q) →
      (∀ Q ∈ qs, IsBicliqueComp G (U ∪ qs.foldr (· ∪ ·) ∅) Q b) →
      IsProperOn G U b f →
      (∀ j : Fin b, (colorClassOn U f j).card = q + if j = col then 1 else 0) →
      let res := attachOddBicliques G b hb qs f col
      IsProperOn G (U ∪ qs.foldr (· ∪ ·) ∅) b res.1 ∧
      ∀ j : Fin b, (colorClassOn (U ∪ qs.foldr (· ∪ ·) ∅) res.1 j).card =
        q + 2 * qs.length + if j = res.2 then 1 else 0 := by
  intro qs
  induction qs with
  | nil =>
    intro U f col q _ _ _ _ hprop hcard
    simpa [attachOddBicliques] using ⟨hprop, hcard⟩
  | cons Q tl ih =>
    intro U f col q hpw hdisjU hcl hbi hprop hcard
    obtain ⟨hQpw, hpw'⟩ := List.pairwise_cons.mp hpw
    have hQU : Disjoint Q U := hdisjU Q List.mem_cons_self
    have hQbi : IsBicliqueComp G (U ∪ (Q ∪ tl.foldr (· ∪ ·) ∅)) Q b := hbi Q List.mem_cons_self
    have hcolne : col ≠ ⟨(col.val + 1) % b, Nat.mod_lt _ (by omega)⟩ := by
      intro e; have hv := congrArg Fin.val e; dsimp only at hv
      have hlt : col.val < b := col.isLt
      by_cases hlast : col.val + 1 < b
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have : col.val + 1 = b := by omega
        rw [this, Nat.mod_self] at hv; omega
    set col' : Fin b := ⟨(col.val + 1) % b, Nat.mod_lt _ (by omega)⟩
    have hQne : Q.Nonempty := by
      obtain ⟨_, A, _, _, hU, hAc, _, _, _, _⟩ := hQbi
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
      exact ⟨a, hU ▸ mem_union_left _ ha⟩
    set x := Q.min' hQne
    set B := nbrsIn G Q x
    set A := Q \ B
    have hbib := (isBicliqueCompBool_iff G (by omega) hQbi.1).mpr hQbi
    unfold isBicliqueCompBool at hbib
    rw [dite_eq_left hQne] at hbib
    obtain ⟨hAc, hBc, hAi, hBi, hall⟩ := of_decide_eq_true hbib
    have hAc' : A.card = b := hAc
    have hBc' : B.card = b := hBc
    have hBsub : B ⊆ Q := filter_subset _ _
    have hAB : Disjoint A B := Finset.sdiff_disjoint
    have hABu : A ∪ B = Q := Finset.sdiff_union_of_subset hBsub
    have hnbrA : ∀ a ∈ A, nbrsIn G (A ∪ B) a = B := fun a ha => by
      ext y; simp only [mem_nbrsIn]
      exact ⟨fun ⟨hy, hay⟩ => (mem_union.mp hy).resolve_left (fun hyA => hAi a ha y hyA hay),
        fun hyB => ⟨mem_union_right _ hyB, hall a ha y hyB⟩⟩
    have hnbrB : ∀ y ∈ B, nbrsIn G (A ∪ B) y = A := fun y hy => by
      ext a; simp only [mem_nbrsIn]
      exact ⟨fun ⟨ha, hya⟩ => (mem_union.mp ha).resolve_right (fun haB => hBi y hy a haB hya),
        fun haA => ⟨mem_union_left _ haA, (hall a haA y hy).symm⟩⟩
    have hcolQ := colorOddBiclique_spec G hb hcolne hAB (hAc' ▸ hodd) (by omega) (by omega)
      (by omega) hnbrA hnbrB
    rw [hABu] at hcolQ
    set cQ := colorOddBiclique A B b col col'
    set f' : Fin n → Fin b := fun v => if v ∈ Q then cQ v else f v
    have hUQ_eq : (U ∪ Q) ∪ tl.foldr (· ∪ ·) ∅ = U ∪ (Q ∪ tl.foldr (· ∪ ·) ∅) := union_assoc _ _ _
    have hprop' : IsProperOn G (U ∪ Q) b f' := by
      intro u hu v hv huv
      by_cases huQ : u ∈ Q <;> by_cases hvQ : v ∈ Q
      · simp only [f', ite_eq_left huQ, ite_eq_left hvQ]
        exact hcolQ.1 u huQ v hvQ huv
      · exfalso
        have hvU : v ∈ U := (mem_union.mp hv).resolve_right hvQ
        exact hvQ (hcl Q List.mem_cons_self u huQ v (mem_union_left _ hvU) huv)
      · exfalso
        have huU : u ∈ U := (mem_union.mp hu).resolve_right huQ
        exact huQ (hcl Q List.mem_cons_self v hvQ u (mem_union_left _ huU) huv.symm)
      · simp only [f', ite_eq_right huQ, ite_eq_right hvQ]
        exact hprop u ((mem_union.mp hu).resolve_right huQ) v ((mem_union.mp hv).resolve_right hvQ) huv
    have hcard' : ∀ j : Fin b, (colorClassOn (U ∪ Q) f' j).card = (q + 2) + if j = col' then 1 else 0 := by
      intro j
      have hsplit : colorClassOn (U ∪ Q) f' j = colorClassOn U f j ∪ colorClassOn Q cQ j := by
        ext v; simp only [colorClassOn, mem_filter, mem_union, f']
        by_cases hvQ : v ∈ Q
        · have hvnotU : v ∉ U := Finset.disjoint_left.mp hQU hvQ
          simp [hvQ, hvnotU]
        · simp [hvQ]
      have hd' : Disjoint (colorClassOn U f j) (colorClassOn Q cQ j) :=
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) hQU.symm
      rw [hsplit, card_union_of_disjoint hd', hcard j, hcolQ.2 j]
      by_cases hj1 : j = col
      · subst j; simp [hcolne]
      · by_cases hj2 : j = col'
        · subst j; simp [Ne.symm hcolne]
        · simp [hj1, hj2]
    have hdisj' : ∀ K ∈ tl, Disjoint K (U ∪ Q) := fun K hK =>
      disjoint_union_right.mpr ⟨hdisjU K (List.mem_cons_of_mem Q hK), (hQpw K hK).symm⟩
    have hrec := ih (U ∪ Q) f' col' (q + 2) hpw' hdisj'
      (fun K hK a ha y hy => hcl K (List.mem_cons_of_mem Q hK) a ha y (hUQ_eq ▸ hy))
      (fun K hK => by rw [hUQ_eq]; exact hbi K (List.mem_cons_of_mem Q hK))
      hprop' hcard'
    dsimp only at hrec
    unfold attachOddBicliques
    dsimp only
    rw [dite_eq_left hQne]
    simp only [List.foldr_cons]
    rw [← hUQ_eq]
    refine ⟨hrec.1, fun j => ?_⟩
    have h2 := hrec.2 j
    rw [List.length_cons]
    change (colorClassOn (U ∪ Q ∪ tl.foldr (· ∪ ·) ∅) (attachOddBicliques G b hb tl f' col').1 j).card =
      q + 2 * (tl.length + 1) + if j = (attachOddBicliques G b hb tl f' col').2 then 1 else 0
    omega

/-- Balance a set `U` of order `b * q + 1` (`b ≥ 3`, `Δ(U) ≤ b`, `NoClique G U b`, possibly with
intact `K_{b,b}` components!) into a proper `b`-coloring with one class of size `q + 1` and all
others of size `q`, using **AT MOST ONE** call to `oracle.solve` and returning its `CallTree`! -/
def balanceOneExtra (oracle : DivOracle n b) (hb : 3 ≤ b) (U : Finset (Fin n)) (_q : ℕ) :
    (Fin n → Fin b) × Fin b × Option FixedSchedule.CallTree :=
  let bics := if b % 2 = 1 then (componentsOf G U).filter (fun Q => isBicliqueCompBool G Q b) else []
  let R := U \ bics.foldr (· ∪ ·) ∅
  if hR : R.Nonempty then
    let h0 := R.min' hR
    let q' := (R.card - 1) / b
    let base := oracle.solve G (R.erase h0) q'
    let mh := moveHole G R b h0 base.1
    let fin := attachOddBicliques G b hb bics mh.1 mh.2
    (fin.1, fin.2, some base.2)
  else (fun _ => ⟨0, by omega⟩, ⟨0, by omega⟩, none)

set_option maxHeartbeats 800000 in
theorem balanceOneExtra_spec (oracle : DivOracle n b) (hb : 3 ≤ b)
    {U : Finset (Fin n)} {q : ℕ}
    (hcard : U.card = b * q + 1) (hdeg : ∀ x ∈ U, degIn G U x ≤ b) (hnoc : NoClique G U b) :
    let res := balanceOneExtra G oracle hb U q
    IsProperOn G U b res.1 ∧
    (∀ j : Fin b, (colorClassOn U res.1 j).card = q + if j = res.2.1 then 1 else 0) ∧
    OracleTreeOk b U.card q res.2.2 := by
  obtain ⟨hprops, hpw, hcov⟩ := componentsOf_spec G U
  set bics := if b % 2 = 1 then (componentsOf G U).filter (fun Q => isBicliqueCompBool G Q b) else []
  set Bset := bics.foldr (· ∪ ·) ∅
  set R := U \ Bset
  have hbics_sub : ∀ Q ∈ bics, Q ∈ componentsOf G U ∧ IsBicliqueComp G U Q b := by
    intro Q hQ
    unfold bics at hQ
    by_cases hodd : b % 2 = 1
    · rw [ite_eq_left hodd] at hQ
      obtain ⟨hmem, hbool⟩ := List.mem_filter.mp hQ
      exact ⟨hmem, (isBicliqueCompBool_iff G (by omega) (hprops Q hmem).1).mp hbool⟩
    · rw [ite_eq_right hodd] at hQ; cases hQ
  have hBsubU : Bset ⊆ U := by
    have hgen : ∀ (ls : List (Finset (Fin n))), (∀ Q ∈ ls, Q ⊆ U) → ls.foldr (· ∪ ·) ∅ ⊆ U := by
      intro ls; induction ls with
      | nil => intro _; exact empty_subset _
      | cons Q tl ih =>
        intro h
        exact union_subset (h Q List.mem_cons_self) (ih fun K hK => h K (List.mem_cons_of_mem Q hK))
    exact hgen bics fun Q hQ => (hbics_sub Q hQ).2.1
  have hbics_pw : bics.Pairwise Disjoint := by
    unfold bics; split_ifs
    · exact hpw.filter _
    · exact List.Pairwise.nil
  have hBcard : Bset.card = 2 * b * bics.length := by
    have hgen : ∀ (ls : List (Finset (Fin n))), ls.Pairwise Disjoint →
        (∀ Q ∈ ls, Q.card = 2 * b) → (ls.foldr (· ∪ ·) ∅).card = 2 * b * ls.length := by
      intro ls; induction ls with
      | nil => intro _ _; simp
      | cons Q tl ih =>
        intro hpw' hcs
        obtain ⟨hQpw, hpw''⟩ := List.pairwise_cons.mp hpw'
        simp only [List.foldr_cons, List.length_cons]
        have hdisj : Disjoint Q (tl.foldr (· ∪ ·) ∅) := by
          apply Finset.disjoint_left.mpr
          intro x hxQ hxF
          have hmem : ∀ (ms : List (Finset (Fin n))), x ∈ ms.foldr (· ∪ ·) ∅ → ∃ K ∈ ms, x ∈ K := by
            intro ms; induction ms with
            | nil => intro h; exact (notMem_empty x h).elim
            | cons K ks ihk =>
              intro h; rcases mem_union.mp h with h1 | h2
              · exact ⟨K, List.mem_cons_self, h1⟩
              · obtain ⟨K', hK', hx'⟩ := ihk h2; exact ⟨K', List.mem_cons_of_mem _ hK', hx'⟩
          obtain ⟨K, hK, hxK⟩ := hmem tl hxF
          exact Finset.disjoint_left.mp (hQpw K hK) hxQ hxK
        rw [card_union_of_disjoint hdisj, hcs Q List.mem_cons_self,
          ih hpw'' fun K hK => hcs K (List.mem_cons_of_mem Q hK)]
        ring
    exact hgen bics hbics_pw fun Q hQ => (bicliqueComp_closed G (by omega) hdeg (hbics_sub Q hQ).2).1
  have hRcard : R.card + 2 * b * bics.length = b * q + 1 := by
    rw [← hBcard, card_sdiff_add_card_eq_card hBsubU, hcard]
  have h2le : 2 * bics.length ≤ q := by
    by_contra hgt
    have h1 : b * q + 2 ≤ b * (2 * bics.length) := by
      have : q + 1 ≤ 2 * bics.length := by omega
      have := Nat.mul_le_mul_left b this
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have h2 : 2 * b * bics.length = b * (2 * bics.length) := by ring
    rw [h2] at hRcard
    omega
  have hRpos : 0 < R.card := by
    have h2 : 2 * b * bics.length = b * (2 * bics.length) := by ring
    have := Nat.mul_le_mul_left b h2le
    omega
  have hRne : R.Nonempty := card_pos.mp hRpos
  set h0 := R.min' hRne
  have hh0R : h0 ∈ R := min'_mem R hRne
  set q' := (R.card - 1) / b
  have hq'_eq : q' = q - 2 * bics.length := by
    have h1 : R.card - 1 = b * (q - 2 * bics.length) := by
      have : 2 * b * bics.length = b * (2 * bics.length) := by ring
      rw [Nat.mul_sub]; omega
    rw [show q' = (R.card - 1) / b from rfl, h1, Nat.mul_div_cancel_left _ (by omega)]
  have hRerCard : (R.erase h0).card = b * q' := by
    rw [card_erase_of_mem hh0R, hq'_eq, Nat.mul_sub]
    have : 2 * b * bics.length = b * (2 * bics.length) := by ring
    omega
  have hRsubU : R ⊆ U := sdiff_subset
  have hRdeg : ∀ x ∈ R, degIn G R x ≤ b := fun x hx => (degIn_mono G hRsubU x).trans (hdeg x (hRsubU hx))
  have hRerDeg : ∀ x ∈ R.erase h0, degIn G (R.erase h0) x ≤ b := fun x hx =>
    (degIn_mono G (erase_subset h0 R) x).trans (hRdeg x (mem_of_mem_erase hx))
  have hRnoc : NoClique G R b := noClique_subset G hRsubU hnoc
  have hRerNoc : NoClique G (R.erase h0) b := noClique_subset G (erase_subset h0 R) hRnoc
  have hRerNob : Odd b → NoBiclique G (R.erase h0) b := by
    intro hodd Q hQ
    have hodd_mod : b % 2 = 1 := Nat.odd_iff.mp hodd
    have hQU : IsBicliqueComp G U Q b := ⟨Subset.trans hQ.1 (Subset.trans (erase_subset h0 R) hRsubU), hQ.2⟩
    have hcl := bicliqueComp_closed G (by omega) hdeg hQU
    have hQmem := mem_componentsOf_of_closed_conn G hQU.1 (card_pos.mp (by omega)) hcl.2.2.1 hcl.2.2.2
    have hQbics : Q ∈ bics := by
      unfold bics; rw [ite_eq_left hodd_mod]
      exact List.mem_filter.mpr ⟨hQmem, (isBicliqueCompBool_iff G (by omega) hQU.1).mpr hQU⟩
    obtain ⟨v, hvQ⟩ := card_pos.mp (show 0 < Q.card by omega)
    have hvB : v ∈ Bset := by
      have hgen : ∀ (ls : List (Finset (Fin n))), Q ∈ ls → v ∈ ls.foldr (· ∪ ·) ∅ := by
        intro ls; induction ls with
        | nil => intro h; cases h
        | cons K ks ih =>
          intro h; rcases List.mem_cons.mp h with rfl | h'
          · exact mem_union_left _ hvQ
          · exact mem_union_right _ (ih h')
      exact hgen bics hQbics
    exact (mem_sdiff.mp (mem_of_mem_erase (hQ.1 hvQ))).2 hvB
  have hbase := oracle.spec G (R.erase h0) q' hRerCard hRerDeg hRerNoc hRerNob
  have hbase_card : ∀ j : Fin b, (colorClassOn (R.erase h0) (oracle.solve G (R.erase h0) q').1 j).card = q' := by
    have hsum : ∑ j : Fin b, (colorClassOn (R.erase h0) (oracle.solve G (R.erase h0) q').1 j).card = (R.erase h0).card :=
      sum_card_fiberwise_eq_card_filter (s := R.erase h0) (t := univ) (g := (oracle.solve G (R.erase h0) q').1)
        |>.trans (by simp)
    intro j
    have hall : ∑ k : Fin b, (colorClassOn (R.erase h0) (oracle.solve G (R.erase h0) q').1 k).card =
        b * (colorClassOn (R.erase h0) (oracle.solve G (R.erase h0) q').1 j).card := by
      calc _ = ∑ _k : Fin b, (colorClassOn (R.erase h0) (oracle.solve G (R.erase h0) q').1 j).card :=
            sum_congr rfl fun k _ => hbase.2 k j
           _ = _ := by simp
    rw [hall, hRerCard] at hsum
    exact Nat.eq_of_mul_eq_mul_left (by omega) hsum
  have hOreR : HasOreOn G R (2 * b) := fun u hu v hv _ => by have := hRdeg u hu; have := hRdeg v hv; omega
  have hKfreeR : ∀ Q : Finset (Fin n), Q ⊆ R → Q.card = b + 1 → ¬ IsCliqueIn G Q :=
    fun Q hQR hQc hQcl => hRnoc Q ⟨hQR, hQc, hQcl⟩
  have hmh := moveHole_spec G hb hOreR hKfreeR hh0R (hRdeg h0 hh0R) hbase.1
  dsimp only at hmh
  have hmh_card : ∀ j : Fin b,
      (colorClassOn R (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).1 j).card =
        q' + if j = (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).2 then 1 else 0 :=
    fun j => by rw [hmh.2 j, hbase_card j]
  have hRB_eq : R ∪ Bset = U := Finset.sdiff_union_of_subset hBsubU
  unfold balanceOneExtra
  dsimp only
  rw [dite_eq_left hRne]
  have hTreeOk : OracleTreeOk b U.card q (some (oracle.solve G (R.erase h0) q').2) := by
    intro N s' c hN hs' hc hUN hqs' tr htr
    cases htr
    have hsubU : R.erase h0 ⊆ U := Subset.trans (erase_subset h0 R) hRsubU
    have hleN : (R.erase h0).card ≤ N := (card_le_card hsubU).trans hUN
    have hq'le : q' ≤ s' := by omega
    exact ⟨hb, oracle.valid N c hN hc G (R.erase h0) q' hleN hRerCard hRerDeg hRerNoc hRerNob,
      fun hbN => oracle.connValid N s' c hN hs' hc hbN G (R.erase h0) q' hleN hq'le hRerCard hRerDeg hRerNoc hRerNob⟩
  by_cases hodd_mod : b % 2 = 1
  · have hodd : Odd b := Nat.odd_iff.mpr hodd_mod
    have hatt := attachOddBicliques_spec G hb hodd bics R
      (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).1
      (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).2 q'
      hbics_pw
      (fun Q hQ => Finset.disjoint_left.mpr fun v hvQ hvR => (mem_sdiff.mp hvR).2 (by
        have hgen : ∀ (ls : List (Finset (Fin n))), Q ∈ ls → v ∈ ls.foldr (· ∪ ·) ∅ := by
          intro ls; induction ls with
          | nil => intro h; cases h
          | cons K ks ih =>
            intro h; rcases List.mem_cons.mp h with rfl | h'
            · exact mem_union_left _ hvQ
            · exact mem_union_right _ (ih h')
        exact hgen bics hQ))
      (fun Q hQ x hx y hy hxy => (hprops Q (hbics_sub Q hQ).1).2.2.1 x hx y (hRB_eq ▸ hy) hxy)
      (fun Q hQ => hRB_eq.symm ▸ (hbics_sub Q hQ).2)
      hmh.1 hmh_card
    dsimp only at hatt
    rw [hRB_eq] at hatt
    refine ⟨hatt.1, fun j => ?_, hTreeOk⟩
    have h2 := hatt.2 j
    have hsumq : q' + 2 * bics.length = q := by omega
    change (colorClassOn U (attachOddBicliques G b hb bics (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).1
      (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).2).1 j).card =
      q + if j = (attachOddBicliques G b hb bics (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).1
      (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).2).2 then 1 else 0
    rw [h2, hsumq]
  · have hbics_nil : bics = [] := by unfold bics; rw [ite_eq_right hodd_mod]
    have hReqU : R = U := by simp [R, Bset, hbics_nil]
    have hq'eq : q' = q := by rw [hq'_eq, hbics_nil]; simp
    have hatt_nil : attachOddBicliques G b hb bics
        (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).1
        (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).2 =
        moveHole G R b h0 (oracle.solve G (R.erase h0) q').1 := by
      rw [hbics_nil]; rfl
    refine ⟨?_, fun j => ?_, hTreeOk⟩
    · change IsProperOn G U b (attachOddBicliques G b hb bics
        (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).1
        (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).2).1
      rw [hatt_nil]; exact hReqU ▸ hmh.1
    · change (colorClassOn U (attachOddBicliques G b hb bics
        (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).1
        (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).2).1 j).card =
        q + if j = (attachOddBicliques G b hb bics
          (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).1
          (moveHole G R b h0 (oracle.solve G (R.erase h0) q').1).2).2 then 1 else 0
      rw [hatt_nil]
      have h1 := hmh_card j
      rw [← hReqU, h1, hq'eq]

/-- Balance `D.erase v` when `v` lies in a `K_{b,b}` component `Q` of `D` (`b ≥ 3`, `|D| = b*s + 1`,
`Δ(D) ≤ b`, `NoClique G D b`) using **AT MOST ONE** call to `oracle.solve` and returning its `CallTree`! -/
def balanceBicliqueDel (oracle : DivOracle n b) (hb : 3 ≤ b)
    (D Q : Finset (Fin n)) (s : ℕ) (v : Fin n) : (Fin n → Fin b) × Option FixedSchedule.CallTree :=
  if b % 2 = 0 then
    let out := oracle.solve G (D.erase v) s
    (out.1, some out.2)
  else
    let R := D \ Q
    let base := balanceOneExtra G oracle hb R (s - 2)
    let fR := base.1
    let col := base.2.1
    let col' : Fin b := ⟨(col.val + 1) % b, Nat.mod_lt _ (by omega)⟩
    let cQ : Fin n → Fin b :=
      let B := nbrsIn G Q v
      let A := Q \ B
      let aList := A.sort (· ≤ ·)
      let a0 := aList.getD 0 v
      let raw := colorOddBiclique B A b col col'
      fun u => raw (Equiv.swap v a0 u)
    (fun u => if u ∈ R then fR u else cQ u, base.2.2)

set_option maxHeartbeats 1200000 in
theorem balanceBicliqueDel_spec (oracle : DivOracle n b) (hb : 3 ≤ b)
    {D Q : Finset (Fin n)} {s : ℕ} {v : Fin n}
    (hcard : D.card = b * s + 1) (hdeg : ∀ x ∈ D, degIn G D x ≤ b)
    (hnoc : NoClique G D b) (hQ : IsBicliqueComp G D Q b) (hvQ : v ∈ Q) :
    let res := balanceBicliqueDel G oracle hb D Q s v
    IsEqualOn G (D.erase v) b res.1 ∧ OracleTreeOk b D.card s res.2 := by
  have hQsubD : Q ⊆ D := hQ.1
  have hQcl := bicliqueComp_closed G (by omega) hdeg hQ
  have hvD : v ∈ D := hQsubD hvQ
  unfold balanceBicliqueDel
  by_cases heven : b % 2 = 0
  · rw [ite_eq_left heven]
    have hnotOdd : ¬ Odd b := by intro ⟨k, hk⟩; omega
    have hErCard : (D.erase v).card = b * s := by rw [card_erase_of_mem hvD, hcard]; omega
    have hErDeg : ∀ x ∈ D.erase v, degIn G (D.erase v) x ≤ b := fun x hx =>
      (degIn_mono G (erase_subset v D) x).trans (hdeg x (mem_of_mem_erase hx))
    have hErNoc : NoClique G (D.erase v) b := noClique_subset G (erase_subset v D) hnoc
    refine ⟨oracle.spec G (D.erase v) s hErCard hErDeg hErNoc (fun h => (hnotOdd h).elim), ?_⟩
    intro N s' c hN hs' hc hDN hss' tr htr
    cases htr
    have hleN : (D.erase v).card ≤ N := (card_le_card (erase_subset v D)).trans hDN
    exact ⟨hb, oracle.valid N c hN hc G (D.erase v) s hleN hErCard hErDeg hErNoc (fun h => (hnotOdd h).elim),
      fun hbN => oracle.connValid N s' c hN hs' hc hbN G (D.erase v) s hleN hss' hErCard hErDeg hErNoc (fun h => (hnotOdd h).elim)⟩
  · rw [ite_eq_right heven]
    have hodd : Odd b := Nat.odd_iff.mpr (by omega)
    set R := D \ Q
    have h2s : 2 ≤ s := by
      have hle := card_le_card hQsubD
      rw [hQcl.1, hcard] at hle
      by_contra hlt
      have hs1 : s ≤ 1 := by omega
      have := Nat.mul_le_mul_left b hs1
      omega
    have hRcard : R.card = b * (s - 2) + 1 := by
      rw [card_sdiff_of_subset hQsubD, hcard, hQcl.1, Nat.mul_sub]
      have hmul : b * 2 ≤ b * s := Nat.mul_le_mul_left b h2s
      have h2b : b * 2 = 2 * b := by ring
      omega
    have hRdeg : ∀ x ∈ R, degIn G R x ≤ b := fun x hx =>
      (degIn_mono G sdiff_subset x).trans (hdeg x (sdiff_subset hx))
    have hRnoc : NoClique G R b := noClique_subset G sdiff_subset hnoc
    have hbase := balanceOneExtra_spec G oracle hb hRcard hRdeg hRnoc
    set fR := (balanceOneExtra G oracle hb R (s - 2)).1
    set col := (balanceOneExtra G oracle hb R (s - 2)).2.1
    set col' : Fin b := ⟨(col.val + 1) % b, Nat.mod_lt _ (by omega)⟩
    have hcolne : col ≠ col' := by
      intro e; have hv := congrArg Fin.val e; dsimp only [col'] at hv
      have hlt : col.val < b := col.isLt
      by_cases hlast : col.val + 1 < b
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have : col.val + 1 = b := by omega
        rw [this, Nat.mod_self] at hv; omega
    set B := nbrsIn G Q v
    set A := Q \ B
    obtain ⟨_, A0, B0, hAB0, hU0, hA0c, hB0c, hA0i, hB0i, hall0⟩ := hQ
    have hshores : Disjoint B A ∧ B ∪ A = Q ∧ B.card = b ∧ A.card = b ∧
        IsIndep G B ∧ IsIndep G A ∧ (∀ y ∈ B, ∀ a ∈ A, G.Adj y a) ∧ v ∈ A := by
      have hfix : ∀ (S1 S2 : Finset (Fin n)), Disjoint S1 S2 → S1 ∪ S2 = Q →
          S1.card = b → S2.card = b → IsIndep G S1 → IsIndep G S2 →
          (∀ a ∈ S1, ∀ y ∈ S2, G.Adj a y) → v ∈ S1 →
          B = S2 ∧ A = S1 := by
        intro S1 S2 h12 hU12 _ _ h1i _ hall12 hv1
        have hBeq : B = S2 := by
          ext y; simp only [B, mem_nbrsIn]
          exact ⟨fun ⟨hyQ, hvy⟩ => (mem_union.mp (hU12.symm ▸ hyQ)).resolve_left (fun hy1 => h1i v hv1 y hy1 hvy),
            fun hy2 => ⟨hU12 ▸ mem_union_right _ hy2, hall12 v hv1 y hy2⟩⟩
        refine ⟨hBeq, ?_⟩
        rw [show A = Q \ B from rfl, hBeq, ← hU12, union_sdiff_cancel_right h12]
      rcases mem_union.mp (hU0.symm ▸ hvQ) with hvA0 | hvB0
      · obtain ⟨hBeq, hAeq⟩ := hfix A0 B0 hAB0 hU0 hA0c hB0c hA0i hB0i hall0 hvA0
        rw [hBeq, hAeq]
        exact ⟨hAB0.symm, by rw [union_comm, hU0], hB0c, hA0c, hB0i, hA0i,
          fun y hy a ha => (hall0 a ha y hy).symm, hvA0⟩
      · obtain ⟨hBeq, hAeq⟩ := hfix B0 A0 hAB0.symm (by rw [union_comm, hU0]) hB0c hA0c hB0i hA0i
          (fun y hy a ha => (hall0 a ha y hy).symm) hvB0
        rw [hBeq, hAeq]
        exact ⟨hAB0, hU0, hA0c, hB0c, hA0i, hB0i, hall0, hvB0⟩
    obtain ⟨hBA, hBAu, hBc, hAc, hBi, hAi, hallBA, hvA⟩ := hshores
    have hnbrB : ∀ y ∈ B, nbrsIn G (B ∪ A) y = A := fun y hy => by
      ext a; simp only [mem_nbrsIn]
      exact ⟨fun ⟨ha, hya⟩ => (mem_union.mp ha).resolve_left (fun haB => hBi y hy a haB hya),
        fun haA => ⟨mem_union_right _ haA, hallBA y hy a haA⟩⟩
    have hnbrA : ∀ a ∈ A, nbrsIn G (B ∪ A) a = B := fun a ha => by
      ext y; simp only [mem_nbrsIn]
      exact ⟨fun ⟨hy, hay⟩ => (mem_union.mp hy).resolve_right (fun hyA => hAi a ha y hyA hay),
        fun hyB => ⟨mem_union_left _ hyB, (hallBA y hyB a ha).symm⟩⟩
    have hraw := colorOddBiclique_spec G hb hcolne hBA (hBc ▸ hodd) (by omega) (by omega)
      (by omega) hnbrB hnbrA
    rw [hBAu] at hraw
    set aList := A.sort (· ≤ ·)
    have halen : aList.length = b := by rw [length_sort, hAc]
    set a0 := aList.getD 0 v
    have hane : aList ≠ [] := by intro h; rw [h] at halen; simp at halen; omega
    obtain ⟨ax, axs, hax⟩ := List.exists_cons_of_ne_nil hane
    have ha0_eq : a0 = aList[0]'(by rw [halen]; omega) := by
      unfold a0; simp [hax]
    have ha0A : a0 ∈ A := by
      rw [ha0_eq]; exact (mem_sort _).mp (List.getElem_mem (by rw [halen]; omega))
    have hraw_a0 : colorOddBiclique B A b col col' a0 = col' := by
      unfold colorOddBiclique
      have hle : B.card ≤ A.card := by omega
      rw [ite_eq_left hle]
      dsimp only
      have ha0notB : a0 ∉ B := fun h => Finset.disjoint_left.mp hBA h ha0A
      have hidxB : (B.sort (· ≤ ·)).idxOf? a0 = none := by
        rw [List.idxOf?_eq_none_iff]; intro h; exact ha0notB ((mem_sort _).mp h)
      rw [hidxB]
      have hidxA : aList.idxOf? a0 = some 0 := by
        rw [ha0_eq, List.idxOf?_eq_some_iff]
        exact ⟨by rw [halen]; omega, rfl, fun k hk => by omega⟩
      change (match aList.idxOf? a0 with | some idx => _ | none => col) = col'
      rw [hidxA]; simp
    set σ := Equiv.swap v a0
    set cQ : Fin n → Fin b := fun u => colorOddBiclique B A b col col' (σ u)
    have hσQ : ∀ u ∈ Q, σ u ∈ Q := fun u hu => by
      by_cases h1 : u = v; subst u; simpa [σ] using hBAu ▸ mem_union_right _ ha0A
      by_cases h2 : u = a0; subst u; simpa [σ] using hvQ
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hσadj : ∀ u ∈ Q, ∀ w ∈ Q, G.Adj u w → G.Adj (σ u) (σ w) := by
      intro u hu w hw huw
      have hσA : ∀ z ∈ A, σ z ∈ A := fun z hz => by
        by_cases h1 : z = v; subst z; simpa [σ] using ha0A
        by_cases h2 : z = a0; subst z; simpa [σ] using hvA
        rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hσB : ∀ z ∈ B, σ z = z := fun z hz =>
        Equiv.swap_apply_of_ne_of_ne (fun e => Finset.disjoint_left.mp hBA (e ▸ hz) hvA)
          (fun e => Finset.disjoint_left.mp hBA (e ▸ hz) ha0A)
      rcases mem_union.mp (hBAu.symm ▸ hu) with huB | huA <;> rcases mem_union.mp (hBAu.symm ▸ hw) with hwB | hwA
      · exact (hBi u huB w hwB huw).elim
      · rw [hσB u huB]; exact hallBA u huB _ (hσA w hwA)
      · rw [hσB w hwB]; exact (hallBA w hwB _ (hσA u huA)).symm
      · exact (hAi u huA w hwA huw).elim
    have hcQprop : IsProperOn G Q b cQ := fun u hu w hw huw =>
      hraw.1 (σ u) (hσQ u hu) (σ w) (hσQ w hw) (hσadj u hu w hw huw)
    have hcQv : cQ v = col' := by simp only [cQ, σ, Equiv.swap_apply_left]; exact hraw_a0
    have hcQcard : ∀ j : Fin b, (colorClassOn (Q.erase v) cQ j).card = if j = col then 1 else 2 := by
      intro j
      have hQbij : (colorClassOn Q cQ j).card = (colorClassOn Q (colorOddBiclique B A b col col') j).card := by
        refine Finset.card_bij (fun u _ => σ u) ?_ (fun _ _ _ _ e => σ.injective e) ?_
        · intro u hu; exact mem_filter.mpr ⟨hσQ u (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
        · intro y hy; exact ⟨σ y, mem_filter.mpr ⟨hσQ y (mem_filter.mp hy).1, by simp [cQ, σ, (mem_filter.mp hy).2]⟩, by simp [σ]⟩
      rw [hraw.2 j] at hQbij
      by_cases hj : j = col'
      · subst j
        have hvmem : v ∈ colorClassOn Q cQ col' := mem_filter.mpr ⟨hvQ, hcQv⟩
        have heq : colorClassOn (Q.erase v) cQ col' = (colorClassOn Q cQ col').erase v := by
          ext u; simp [colorClassOn]; tauto
        rw [heq, card_erase_of_mem hvmem, hQbij, ite_eq_right hcolne.symm, ite_eq_left rfl]
        rw [ite_eq_right hcolne.symm]
      · have heq : colorClassOn (Q.erase v) cQ j = colorClassOn Q cQ j := by
          ext u; simp only [colorClassOn, mem_filter, mem_erase]
          exact ⟨fun ⟨⟨_, huQ⟩, hu⟩ => ⟨huQ, hu⟩,
            fun ⟨huQ, hu⟩ => ⟨⟨fun e => hj (hu.symm.trans (e.symm ▸ hcQv)), huQ⟩, hu⟩⟩
        rw [heq, hQbij, ite_eq_right hj]
    have hsplitD : D.erase v = R ∪ Q.erase v := by
      ext u; simp only [mem_erase, mem_union, R, mem_sdiff]
      constructor
      · rintro ⟨huv, huD⟩
        by_cases huQ : u ∈ Q
        · exact Or.inr ⟨huv, huQ⟩
        · exact Or.inl ⟨huD, huQ⟩
      · rintro (⟨huD, huQ⟩ | ⟨huv, huQ⟩)
        · exact ⟨fun e => huQ (e ▸ hvQ), huD⟩
        · exact ⟨huv, hQsubD huQ⟩
    have hdisjRQ : Disjoint R (Q.erase v) :=
      Finset.disjoint_left.mpr fun u huR huQ => (mem_sdiff.mp huR).2 (mem_of_mem_erase huQ)
    set f := fun u => if u ∈ R then fR u else cQ u
    dsimp only
    change IsEqualOn G (D.erase v) b f ∧ OracleTreeOk b D.card s (balanceOneExtra G oracle hb R (s - 2)).2.2
    refine ⟨⟨?_, ?_⟩, oracleTreeOk_mono (card_le_card sdiff_subset) (Nat.sub_le s 2) hbase.2.2⟩
    · intro u hu w hw huw
      rw [hsplitD] at hu hw
      by_cases huR : u ∈ R <;> by_cases hwR : w ∈ R
      · simp only [f, ite_eq_left huR, ite_eq_left hwR]; exact hbase.1 u huR w hwR huw
      · exfalso
        have hwQ : w ∈ Q := mem_of_mem_erase ((mem_union.mp hw).resolve_left hwR)
        exact (mem_sdiff.mp huR).2 (hQcl.2.2.1 w hwQ u (sdiff_subset huR) huw.symm)
      · exfalso
        have huQ : u ∈ Q := mem_of_mem_erase ((mem_union.mp hu).resolve_left huR)
        exact (mem_sdiff.mp hwR).2 (hQcl.2.2.1 u huQ w (sdiff_subset hwR) huw)
      · simp only [f, ite_eq_right huR, ite_eq_right hwR]
        exact hcQprop u (mem_of_mem_erase ((mem_union.mp hu).resolve_left huR))
          w (mem_of_mem_erase ((mem_union.mp hw).resolve_left hwR)) huw
    · have hclass : ∀ j : Fin b, (colorClassOn (D.erase v) f j).card = s := by
        intro j
        have heq : colorClassOn (D.erase v) f j = colorClassOn R fR j ∪ colorClassOn (Q.erase v) cQ j := by
          rw [hsplitD]; ext u; simp only [colorClassOn, mem_filter, mem_union, f]
          by_cases huR : u ∈ R
          · have hunotQ : u ∉ Q.erase v := Finset.disjoint_left.mp hdisjRQ huR
            simp [huR, hunotQ]
          · simp [huR]
        have hd' : Disjoint (colorClassOn R fR j) (colorClassOn (Q.erase v) cQ j) :=
          Disjoint.mono (filter_subset _ _) (filter_subset _ _) hdisjRQ
        rw [heq, card_union_of_disjoint hd', hbase.2.1 j, hcQcard j]
        split_ifs <;> omega
      intro i j; rw [hclass i, hclass j]

/-- Balance `D.erase v` on a clean side `D` (`b ≥ 3`, `|D| = b*s + 1`) using `1` call to `oracle.solve`,
returning its actual executed `CallTree`. -/
def balanceCleanDel (oracle : DivOracle n b) (D : Finset (Fin n)) (s : ℕ) (v : Fin n) :
    (Fin n → Fin b) × Option FixedSchedule.CallTree :=
  let out := oracle.solve G (D.erase v) s
  (out.1, some out.2)

theorem balanceCleanDel_spec (oracle : DivOracle n b) {D : Finset (Fin n)} {s : ℕ} {v : Fin n}
    (hb : 3 ≤ b) (hcard : D.card = b * s + 1) (hdeg : ∀ x ∈ D, degIn G D x ≤ b)
    (hclean : IsClean G D b) (hvD : v ∈ D) :
    let res := balanceCleanDel G oracle D s v
    IsEqualOn G (D.erase v) b res.1 ∧ OracleTreeOk b D.card s res.2 := by
  have hcl' := isClean_erase G hclean v
  have hErCard : (D.erase v).card = b * s := by rw [card_erase_of_mem hvD, hcard]; omega
  have hErDeg : ∀ x ∈ D.erase v, degIn G (D.erase v) x ≤ b := fun x hx =>
    (degIn_mono G (erase_subset v D) x).trans (hdeg x (mem_of_mem_erase hx))
  refine ⟨oracle.spec G (D.erase v) s hErCard hErDeg hcl'.1 (fun _ => hcl'.2), ?_⟩
  intro N s' c hN hs' hc hDN hss' tr htr
  cases htr
  have hleN : (D.erase v).card ≤ N := (card_le_card (erase_subset v D)).trans hDN
  exact ⟨hb, oracle.valid N c hN hc G (D.erase v) s hleN hErCard hErDeg hcl'.1 (fun _ => hcl'.2),
    fun hbN => oracle.connValid N s' c hN hs' hc hbN G (D.erase v) s hleN hss' hErCard hErDeg hcl'.1 (fun _ => hcl'.2)⟩

end KKMS.FixedBalance
