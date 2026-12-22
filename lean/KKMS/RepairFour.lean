module

public import KKMS.BicliqueTransfer

@[expose] public section

/-!
# Section 7.4: Four-Color Repair with Maximum Degree Four (`KKMS/RepairFour.lean`)

This file implements and proves completely (self-contained, zero axioms) Section 7.4 of the paper:
- **Lemma 7.6 (`lem:clean`)**: cleaning exchange chain locating a nonadjacent solo pair `(v, w)` at
  a common vertex `c ∈ S` with either no `K_{3,3}` in `D = V \ S` or `v` in a `K_{3,3}` component
  of `D` (in at most `|V|` stages of at most `|S|` exchanges each).
- **Lemma 7.7 (`lem:one`)**: one accessible class (`a = 1`) — a single invocation of
  `BicliqueTransfer.solveDisconnectedThree` on `D \ {v}` yields either an equal 4-coloring or a
  near 4-coloring with at least 2 accessible classes.
- **Lemma 7.8 (`lem:two`)**: two accessible classes (`a = 2`) — triangle deletion loop, direct
  lifts, and at most 3 `orientTwoColor` tests via `TwoColorOrient.lem_solos`.
- **Lemma 7.9 (`lem:threefull`)**: three accessible classes (`a = 3`) — exports from `X` and `H`
  plus `TwoColorOrient.lem_largepath` and Hall matching (`findDistinctReps`) on balanced `L ∪ H`
  paths.
- **Proposition 7.10 (`prop:four`)**: `repairNearFour` repairing every near 4-coloring of a
  `K_4`-free graph with `Δ ≤ 4`.
- **`solveResidualFour`**, **`solveOrdinaryFour`**, and **`solveOrdinaryFourEquitable`** (via
  `BicliqueTransfer.paddedSet` for arbitrary order `C.card`).
-/

namespace KKMS

open SimpleGraph Finset

namespace RepairFour

variable {N : ℕ}

/-! ### 0. Basic Helpers for `K_{3,3}` Components & Near-4 Colorings -/

/-- A subset `Q ⊆ Fin N` induces `K_{3,3}` in `G`: `Q = A ∪ B` disjoint, `|A| = |B| = 3`,
both independent, and completely joined. -/
def IsK33 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (Q : Finset (Fin N)) : Prop :=
  BicliqueTransfer.IsOddShoreBicliqueOn G 3 Q ∧ Q.card = 6 ∧ ∀ x ∈ Q, degIn G Q x = 3

/-- Under `∀ u ∈ D, degIn G D u ≤ 3`, every odd-shore biclique `IsOddShoreBicliqueOn G 3 Q`
inside `D` is automatically `K_{3,3}` (3-regular, order 6, closed in `D`, and connected). -/
lemma isK33_of_oddShoreBicliqueOn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {D Q : Finset (Fin N)} (hDeg3 : ∀ u ∈ D, degIn G D u ≤ 3)
    (hQD : Q ⊆ D) (hbi : BicliqueTransfer.IsOddShoreBicliqueOn G 3 Q) :
    IsK33 G Q ∧
    (∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q) ∧
    (∃ A B : Finset (Fin N), A ∪ B = Q ∧ Disjoint A B ∧ A.card = 3 ∧ B.card = 3 ∧
      IsIndep G A ∧ IsIndep G B ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) := by
  obtain ⟨A, B, hQeq, hdisj, hOdd, hA1, hA6, hABsum, hjoin⟩ := hbi
  have hAB : A ∪ B = Q := hQeq.symm
  have hQcard : Q.card = 6 := by
    rw [hQeq, Finset.card_union_of_disjoint hdisj]; omega
  -- Every `a ∈ A` has `B ⊆ nbrsIn G Q a ⊆ nbrsIn G D a`, so `B.card ≤ degIn G D a ≤ 3`, and symmetrically `A.card ≤ 3`!
  have hB_le3 : B.card ≤ 3 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have haQ : a ∈ Q := hAB ▸ Finset.mem_union_left B ha
    have hsub : B ⊆ nbrsIn G D a := fun b hb =>
      (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ Finset.mem_union_right A hb), hjoin a ha b hb⟩
    exact le_trans (Finset.card_le_card hsub) (hDeg3 a (hQD haQ))
  have hA_le3 : A.card ≤ 3 := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hbQ : b ∈ Q := hAB ▸ Finset.mem_union_right A hb
    have hsub : A ⊆ nbrsIn G D b := fun a ha =>
      (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ Finset.mem_union_left B ha), (hjoin a ha b hb).symm⟩
    exact le_trans (Finset.card_le_card hsub) (hDeg3 b (hQD hbQ))
  have hA3 : A.card = 3 := by omega
  have hB3 : B.card = 3 := by omega
  have hnbrA : ∀ a ∈ A, nbrsIn G D a = B := fun a ha => by
    have hsub : B ⊆ nbrsIn G D a := fun b hb =>
      (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ Finset.mem_union_right A hb), hjoin a ha b hb⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by have := hDeg3 a (hQD (hAB ▸ Finset.mem_union_left B ha)); unfold degIn at this; omega)).symm
  have hnbrB : ∀ b ∈ B, nbrsIn G D b = A := fun b hb => by
    have hsub : A ⊆ nbrsIn G D b := fun a ha =>
      (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ Finset.mem_union_left B ha), (hjoin a ha b hb).symm⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by have := hDeg3 b (hQD (hAB ▸ Finset.mem_union_right A hb)); unfold degIn at this; omega)).symm
  have hAi : IsIndep G A := fun a1 ha1 a2 ha2 hadj => by
    have hmem : a2 ∈ B := hnbrA a1 ha1 ▸ (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ Finset.mem_union_left B ha2), hadj⟩
    exact Finset.disjoint_left.mp hdisj ha2 hmem
  have hBi : IsIndep G B := fun b1 hb1 b2 hb2 hadj => by
    have hmem : b2 ∈ A := hnbrB b1 hb1 ▸ (mem_nbrsIn G).mpr ⟨hQD (hAB ▸ Finset.mem_union_right A hb2), hadj⟩
    exact Finset.disjoint_right.mp hdisj hb2 hmem
  have hdegQ : ∀ x ∈ Q, degIn G Q x = 3 := by
    intro x hx
    rcases Finset.mem_union.mp (hAB.symm ▸ hx) with hxA | hxB
    · have hnbr : nbrsIn G Q x = B := by
        ext y; simp only [mem_nbrsIn]
        constructor
        · rintro ⟨hyQ, hxy⟩
          rcases Finset.mem_union.mp (hAB.symm ▸ hyQ) with hyA | hyB
          · exact absurd hxy (hAi x hxA y hyA)
          · exact hyB
        · intro hyB; exact ⟨hAB ▸ Finset.mem_union_right A hyB, hjoin x hxA y hyB⟩
      unfold degIn; rw [hnbr, hB3]
    · have hnbr : nbrsIn G Q x = A := by
        ext y; simp only [mem_nbrsIn]
        constructor
        · rintro ⟨hyQ, hxy⟩
          rcases Finset.mem_union.mp (hAB.symm ▸ hyQ) with hyA | hyB
          · exact hyA
          · exact absurd hxy (hBi x hxB y hyB)
        · intro hyA; exact ⟨hAB ▸ Finset.mem_union_left B hyA, (hjoin y hyA x hxB).symm⟩
      unfold degIn; rw [hnbr, hA3]
  have hcl : ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q := by
    intro x hx y hy hxy
    have hsub : nbrsIn G Q x ⊆ nbrsIn G D x := fun z hz =>
      (mem_nbrsIn G).mpr ⟨hQD ((mem_nbrsIn G).mp hz).1, ((mem_nbrsIn G).mp hz).2⟩
    have hEq : nbrsIn G Q x = nbrsIn G D x :=
      Finset.eq_of_subset_of_card_le hsub (by have := hdegQ x hx; have := hDeg3 x (hQD hx); unfold degIn at *; omega)
    exact ((mem_nbrsIn G).mp (hEq ▸ (mem_nbrsIn G).mpr ⟨hy, hxy⟩)).1
  exact ⟨⟨⟨A, B, hQeq, hdisj, hOdd, hA1, hA6, hABsum, hjoin⟩, hQcard, hdegQ⟩,
    hcl, ⟨A, B, hAB, hdisj, hA3, hB3, hAi, hBi, hjoin⟩⟩

/-- Computable test whether a component `C` of `D` (with `Δ(G[D]) ≤ 3`) is a `K_{3,3}` component. -/
def isK33Comp (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (C : Finset (Fin N)) : Bool :=
  match BicliqueTransfer.classifyComp G 3 C with
  | BicliqueTransfer.CompKind.oddBiclique _ _ => true
  | _ => false

lemma isK33Comp_true_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {D C : Finset (Fin N)} (hDeg3 : ∀ u ∈ D, degIn G D u ≤ 3)
    (hCD : C ⊆ D) (hCne : C.Nonempty)
    (hCcl : ∀ x ∈ C, ∀ y ∈ D, G.Adj x y → y ∈ C)
    (hCconn : ∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y) :
    isK33Comp G C = true ↔ IsK33 G C := by
  have hOre : HasOreOn G D 6 := fun u hu v hv _ => by have := hDeg3 u hu; have := hDeg3 v hv; omega
  have hsp := BicliqueTransfer.classifyComp_spec G (by decide : 3 ≤ 3) hOre hCD hCne hCcl hCconn
  unfold isK33Comp
  constructor
  · intro h
    cases hc : BicliqueTransfer.classifyComp G 3 C with
    | clique => rw [hc] at h; cases h
    | ordinary => rw [hc] at h; cases h
    | oddBiclique A B =>
      exact (isK33_of_oddShoreBicliqueOn G hDeg3 hCD (hsp.2.2.1.mp ⟨A, B, hc⟩)).1
  · intro hK
    obtain ⟨A, B, hc⟩ := hsp.2.2.1.mpr hK.1
    rw [hc]

/-- List of `K_{3,3}` components of `G[D]`. -/
def k33Comps (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : Finset (Fin N)) :
    List (Finset (Fin N)) :=
  (componentsOf G D).filter (isK33Comp G)

lemma k33Comps_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {D : Finset (Fin N)} (hDeg3 : ∀ u ∈ D, degIn G D u ≤ 3) :
    (∀ Q ∈ k33Comps G D, Q ∈ componentsOf G D ∧ Q ⊆ D ∧ IsK33 G Q ∧
      ∀ x ∈ Q, ∀ y ∈ D, G.Adj x y → y ∈ Q) ∧
    (∀ Q : Finset (Fin N), Q ⊆ D → IsK33 G Q → Q ∈ k33Comps G D) ∧
    (k33Comps G D).Pairwise Disjoint ∧
    (k33Comps G D).Nodup := by
  obtain ⟨hprops, hpw, hcov⟩ := componentsOf_spec G D
  refine ⟨?_, ?_, hpw.filter _, ?_⟩
  · intro Q hQ
    have ⟨hQm, hQb⟩ := List.mem_filter.mp hQ
    obtain ⟨hQD, hQne, hQcl, hQconn⟩ := hprops Q hQm
    exact ⟨hQm, hQD, (isK33Comp_true_iff G hDeg3 hQD hQne hQcl hQconn).mp hQb, hQcl⟩
  · intro Q hQD hK
    obtain ⟨A, B, hAB, hdisj, hA3, hB3, hAi, hBi, hjoin⟩ :=
      (isK33_of_oddShoreBicliqueOn G hDeg3 hQD hK.1).2.2
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have ha0Q : a0 ∈ Q := hAB ▸ Finset.mem_union_left B ha0
    have ha0D : a0 ∈ D := hQD ha0Q
    -- Find the component `C ∈ componentsOf G D` containing `a0`; show `C = Q`!
    have hexC : ∃ C ∈ componentsOf G D, a0 ∈ C := by
      have hfold : ∀ (ls : List (Finset (Fin N))) (x : Fin N),
          x ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ ls, x ∈ C := fun ls x => by
        induction ls with | nil => simp | cons C tl ih => simp [ih]
      exact (hfold _ a0).mp (hcov.symm ▸ ha0D)
    obtain ⟨C, hCm, ha0C⟩ := hexC
    obtain ⟨hCD, hCne, hCcl, hCconn⟩ := hprops C hCm
    have hQcl := (isK33_of_oddShoreBicliqueOn G hDeg3 hQD hK.1).2.1
    have hCeqQ : C = Q := by
      ext x; constructor
      · intro hxC
        -- `ReachIn G C a0 x` stays inside `Q` because `Q` is closed in `D`!
        have hreach := hCconn a0 ha0C x hxC
        have hstay : ∀ {u v}, ReachIn G C u v → u ∈ Q → v ∈ Q := by
          intro u v hr; induction hr with
          | refl => intro hu; exact hu
          | step _ hv hadj ih => intro huQ; exact hQcl _ (ih huQ) _ (hCD hv) hadj
        exact hstay hreach ha0Q
      · intro hxQ
        rcases Finset.mem_union.mp (hAB.symm ▸ hxQ) with hxA | hxB
        · obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          have hb0C : b0 ∈ C := hCcl a0 ha0C b0 (hQD (hAB ▸ Finset.mem_union_right A hb0)) (hjoin a0 ha0 b0 hb0)
          exact hCcl b0 hb0C x (hQD hxQ) (hjoin x hxA b0 hb0).symm
        · exact hCcl a0 ha0C x (hQD hxQ) (hjoin a0 ha0 x hxB)
    subst hCeqQ
    exact List.mem_filter.mpr ⟨hCm, (isK33Comp_true_iff G hDeg3 hCD hCne hCcl hCconn).mpr hK⟩
  · -- Pairwise disjoint nonempty sets are `Nodup`!
    have hne_all : ∀ Q ∈ k33Comps G D, Q.Nonempty := fun Q hQ =>
      (hprops Q (List.mem_filter.mp hQ).1).2.1
    have hpw' : (k33Comps G D).Pairwise Disjoint := hpw.filter (isK33Comp G)
    revert hne_all hpw'
    induction (k33Comps G D) with
    | nil => intro _ _; exact List.nodup_nil
    | cons Q tl ih =>
      intro hne_all hpw'
      have ⟨h1, h2⟩ := List.pairwise_cons.mp hpw'
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih (fun X hX => hne_all X (List.mem_cons_of_mem Q hX)) h2⟩
      obtain ⟨x, hx⟩ := hne_all Q List.mem_cons_self
      exact Finset.disjoint_left.mp (h1 Q hm) hx hx

/-! ### 1. Lemma 7.6 (`lem:clean`): Cleaning Exchange Chain for One Accessible Class -/

/-- State invariant for Lemma 7.6 (`lem:clean`): `S ⊆ V` is independent with `|S| + 1 = s`, and
every payer `u ∈ V \ S` has at least one neighbor in `S` (hence `degIn G (V \ S) u ≤ 3`). -/
def CleanState (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (S : Finset (Fin N)) : Prop :=
  S ⊆ V ∧ S.card + 1 = s ∧ IsIndep G S ∧ ∀ u ∈ V \ S, 1 ≤ degIn G S u

lemma cleanState_deg3 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ}
    (hDeg4 : ∀ v ∈ V, degIn G V v ≤ 4) (hSt : CleanState G V s S) :
    ∀ u ∈ V \ S, degIn G (V \ S) u ≤ 3 := by
  intro u hu
  have huV : u ∈ V := (Finset.mem_sdiff.mp hu).1
  have hdisj : Disjoint (nbrsIn G S u) (nbrsIn G (V \ S) u) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact (Finset.mem_sdiff.mp ((mem_nbrsIn G).mp hz2).1).2 ((mem_nbrsIn G).mp hz1).1
  have hsub : nbrsIn G S u ∪ nbrsIn G (V \ S) u ⊆ nbrsIn G V u := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (mem_nbrsIn G).mpr ⟨hSt.1 ((mem_nbrsIn G).mp h).1, ((mem_nbrsIn G).mp h).2⟩
    · exact (mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp ((mem_nbrsIn G).mp h).1).1, ((mem_nbrsIn G).mp h).2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have h1 := hSt.2.2.2 u hu
  have h4 := hDeg4 u huV
  unfold degIn at h1 h4 ⊢; omega

/-- A vertex `v ∈ D = V \ S` is *solo* at `c ∈ S` if `nbrsIn G S v = {c}` (equivalently `c ∈ S`,
`G.Adj v c`, and `degIn G S v = 1`). -/
def IsSoloAt (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S : Finset (Fin N)) (v c : Fin N) : Prop :=
  c ∈ S ∧ G.Adj v c ∧ degIn G S v = 1

lemma isSoloAt_unique (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {S : Finset (Fin N)} {v c c' : Fin N}
    (h1 : IsSoloAt G S v c) (hc'S : c' ∈ S) (hvc' : G.Adj v c') : c' = c := by
  have hle1 : (nbrsIn G S v).card ≤ 1 := le_of_eq h1.2.2
  exact Finset.card_le_one.mp hle1 c' ((mem_nbrsIn G).mpr ⟨hc'S, hvc'⟩) c ((mem_nbrsIn G).mpr ⟨h1.1, h1.2.1⟩)

/-- Every vertex of a `K_{3,3}` component `Q ⊆ V \ S` is solo at its unique neighbor in `S`. -/
lemma k33_vertex_solo (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S Q : Finset (Fin N)} {s : ℕ}
    (hDeg4 : ∀ v ∈ V, degIn G V v ≤ 4) (hSt : CleanState G V s S)
    (hQD : Q ⊆ V \ S) (hK : IsK33 G Q) {v : Fin N} (hv : v ∈ Q) :
    ∃ c ∈ S, IsSoloAt G S v c ∧ nbrsIn G V v = insert c (nbrsIn G Q v) := by
  have hvD : v ∈ V \ S := hQD hv
  have hvV : v ∈ V := (Finset.mem_sdiff.mp hvD).1
  obtain ⟨c, hcN⟩ := Finset.card_pos.mp (hSt.2.2.2 v hvD)
  have ⟨hcS, hvc⟩ := (mem_nbrsIn G).mp hcN
  have hdisj : Disjoint (nbrsIn G S v) (nbrsIn G Q v) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact (Finset.mem_sdiff.mp (hQD ((mem_nbrsIn G).mp hz2).1)).2 ((mem_nbrsIn G).mp hz1).1
  have hsub : nbrsIn G S v ∪ nbrsIn G Q v ⊆ nbrsIn G V v := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (mem_nbrsIn G).mpr ⟨hSt.1 ((mem_nbrsIn G).mp h).1, ((mem_nbrsIn G).mp h).2⟩
    · exact (mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp (hQD ((mem_nbrsIn G).mp h).1)).1, ((mem_nbrsIn G).mp h).2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have hQ3 : (nbrsIn G Q v).card = 3 := hK.2.2 v hv
  have hV4 : (nbrsIn G V v).card ≤ 4 := hDeg4 v hvV
  have hS1 : (nbrsIn G S v).card = 1 := by
    have := hSt.2.2.2 v hvD; unfold degIn at this; omega
  have hSeq : nbrsIn G S v = {c} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hcN) (by simp [hS1])).symm
  have hVeq : nbrsIn G V v = insert c (nbrsIn G Q v) := by
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_union_of_disjoint hdisj, hS1, hQ3]; omega)
    rw [← hEq, hSeq, Finset.singleton_union]
  exact ⟨c, hcS, ⟨hcS, hvc, hS1⟩, hVeq⟩

/-- Target pair predicate for Lemma 7.6 (`lem:clean`): nonadjacent solos `v, w ∈ V \ S` at the same
`c ∈ S`, with either no `K_{3,3}` in `V \ S` or `v` in a `K_{3,3}` component of `V \ S`. -/
def ValidCleanPair (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) (v w c : Fin N) : Prop :=
  v ∈ V \ S ∧ w ∈ V \ S ∧ v ≠ w ∧ ¬ G.Adj v w ∧
  IsSoloAt G S v c ∧ IsSoloAt G S w c ∧
  (k33Comps G (V \ S) = [] ∨ ∃ Q ∈ k33Comps G (V \ S), v ∈ Q)

/-- Computable search for a nonadjacent solo `w` sharing `v`'s unique short contact `c ∈ S`. -/
def findSoloPartner (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) (v : Fin N) : Option (Fin N × Fin N) :=
  match (nbrsIn G S v).sort (· ≤ ·) with
  | [c] =>
    match ((V \ S).filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ G.Adj w c ∧ degIn G S w = 1)).sort (· ≤ ·) with
    | [] => none
    | w :: _ => some (w, c)
  | _ => none

lemma findSoloPartner_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) (v : Fin N) :
    match findSoloPartner G V S v with
    | some (w, c) => w ∈ V \ S ∧ v ≠ w ∧ ¬ G.Adj v w ∧ IsSoloAt G S v c ∧ IsSoloAt G S w c
    | none => ∀ c ∈ S, IsSoloAt G S v c → ∀ w ∈ V \ S, w ≠ v → IsSoloAt G S w c → G.Adj v w := by
  unfold findSoloPartner
  cases hs : (nbrsIn G S v).sort (· ≤ ·) with
  | nil =>
    intro c hcS hsol
    have hm : c ∈ (nbrsIn G S v).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ((mem_nbrsIn G).mpr ⟨hcS, hsol.2.1⟩)
    rw [hs] at hm; simp at hm
  | cons c tl =>
    cases tl with
    | cons c2 tl2 =>
      intro c' _ hsol
      have hlen : ((nbrsIn G S v).sort (· ≤ ·)).length = (nbrsIn G S v).card := Finset.length_sort _
      have hcard : (nbrsIn G S v).card = 1 := hsol.2.2
      rw [hs, hcard] at hlen
      simp at hlen
    | nil =>
      have hcN : c ∈ nbrsIn G S v := (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
      have ⟨hcS, hvc⟩ := (mem_nbrsIn G).mp hcN
      have hv1 : degIn G S v = 1 := by
        unfold degIn
        rw [← Finset.length_sort (· ≤ ·), hs]
        rfl
      dsimp only
      cases hw : ((V \ S).filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ G.Adj w c ∧ degIn G S w = 1)).sort (· ≤ ·) with
      | nil =>
        intro c' hc'S hsol' w hwD hne hwsol
        have hceq : c = c' := isSoloAt_unique G hsol' hcS hvc
        subst c'
        by_contra hnot
        have hm : w ∈ ((V \ S).filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ G.Adj w c ∧ degIn G S w = 1)).sort (· ≤ ·) :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hwD, hne, hnot, hwsol.2.1, hwsol.2.2⟩)
        rw [hw] at hm; simp at hm
      | cons w _ =>
        have hwm_mem : w ∈ (V \ S).filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ G.Adj w c ∧ degIn G S w = 1) :=
          (Finset.mem_sort (· ≤ ·)).mp (by rw [hw]; exact List.mem_cons_self)
        have hwm := Finset.mem_filter.mp hwm_mem
        exact ⟨hwm.1, Ne.symm hwm.2.1, hwm.2.2.1, ⟨hcS, hvc, hv1⟩, ⟨hcS, hwm.2.2.2.1, hwm.2.2.2.2⟩⟩

/-- When `V \ S` has no `K_{3,3}` component, direct discharging proves a nonadjacent solo pair
exists (`3s + 1 > 3(s - 1)` and `K_4`-freeness). -/
lemma exists_cleanPair_of_noK33 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ}
    (hcard : V.card = 4 * s) (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hDeg4 : ∀ v ∈ V, degIn G V v ≤ 4) (hSt : CleanState G V s S) :
    ∃ v ∈ V \ S, ∃ w c, w ∈ V \ S ∧ v ≠ w ∧ ¬ G.Adj v w ∧
      IsSoloAt G S v c ∧ IsSoloAt G S w c := by
  set D := V \ S
  have hSc := hSt.2.1
  have hDcard : D.card = 3 * s + 1 := by
    rw [Finset.card_sdiff_of_subset hSt.1, hcard]
    omega
  -- Count solo edges twice. If each short vertex has at most two solos, it
  -- receives at most six units, but the vertices of D send at least two each.
  let D1 := D.filter (fun u => degIn G S u = 1)
  let D2 := D.filter (fun u => 2 ≤ degIn G S u)
  have hDpart : D1 ∪ D2 = D := by
    ext u; simp only [D1, D2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu; have h1 := hSt.2.2.2 u hu; by_cases h : degIn G S u = 1
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, by omega⟩
  have hDdisj : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hD12 : D1.card + D2.card = D.card := by
    rw [← Finset.card_union_of_disjoint hDdisj, hDpart]
  -- Double count edges `(c, u)` from `S` to `D1` and `D2`:
  have hsum1 : ∑ c ∈ S, degIn G D1 c = D1.card := by
    calc ∑ c ∈ S, degIn G D1 c
        = ∑ c ∈ S, ∑ u ∈ D1, if G.Adj c u then 1 else 0 :=
          Finset.sum_congr rfl (fun c _ => by unfold degIn nbrsIn; rw [Finset.card_filter])
      _ = ∑ u ∈ D1, ∑ c ∈ S, if G.Adj c u then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ D1, degIn G S u := Finset.sum_congr rfl (fun u _ => by
          unfold degIn nbrsIn; rw [Finset.card_filter]
          exact Finset.sum_congr rfl (fun c _ => by simp [G.adj_comm]))
      _ = ∑ _u ∈ D1, 1 := Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
      _ = D1.card := by simp
  have hsum2 : 2 * D2.card ≤ ∑ c ∈ S, degIn G D2 c := by
    calc 2 * D2.card = ∑ _u ∈ D2, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ D2, degIn G S u := Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
      _ = ∑ u ∈ D2, ∑ c ∈ S, if G.Adj c u then 1 else 0 := Finset.sum_congr rfl (fun u _ => by
          unfold degIn nbrsIn; rw [Finset.card_filter]
          exact Finset.sum_congr rfl (fun c _ => by simp [G.adj_comm]))
      _ = ∑ c ∈ S, ∑ u ∈ D2, if G.Adj c u then 1 else 0 := Finset.sum_comm
      _ = ∑ c ∈ S, degIn G D2 c :=
          Finset.sum_congr rfl (fun c _ => by unfold degIn nbrsIn; rw [Finset.card_filter])
  -- Hence some `c ∈ S` has `degIn G D1 c ≥ 3`!
  have hex_c : ∃ c ∈ S, 3 ≤ degIn G D1 c := by
    by_contra hall; push Not at hall
    have hle6 : ∀ c ∈ S, 2 * degIn G D1 c + degIn G D2 c ≤ 6 := by
      intro c hc
      have h1 : degIn G D1 c ≤ 2 := by have := hall c hc; omega
      have hdisj_c : Disjoint (nbrsIn G D1 c) (nbrsIn G D2 c) :=
        Disjoint.mono (fun _ h => ((mem_nbrsIn G).mp h).1) (fun _ h => ((mem_nbrsIn G).mp h).1) hDdisj
      have hsub_c : nbrsIn G D1 c ∪ nbrsIn G D2 c ⊆ nbrsIn G V c := by
        intro z hz; rcases Finset.mem_union.mp hz with h | h
        · exact (mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ((mem_nbrsIn G).mp h).1).1).1, ((mem_nbrsIn G).mp h).2⟩
        · exact (mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp ((mem_nbrsIn G).mp h).1).1).1, ((mem_nbrsIn G).mp h).2⟩
      have hsum_c : degIn G D1 c + degIn G D2 c ≤ 4 := by
        have hle := Finset.card_le_card hsub_c
        rw [Finset.card_union_of_disjoint hdisj_c] at hle
        exact le_trans hle (hDeg4 c (hSt.1 hc))
      omega
    have htot : ∑ c ∈ S, (2 * degIn G D1 c + degIn G D2 c) ≤ 6 * S.card := by
      calc ∑ c ∈ S, (2 * degIn G D1 c + degIn G D2 c)
          ≤ ∑ _c ∈ S, 6 := Finset.sum_le_sum hle6
        _ = 6 * S.card := by simp [Nat.mul_comm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum1] at htot
    omega
  obtain ⟨c, hcS, hc3⟩ := hex_c
  -- Pick 3 distinct solos `u1, u2, u3 ∈ nbrsIn G D1 c`; they cannot all be pairwise adjacent (else `{c, u1, u2, u3}` is `K_4`)!
  obtain ⟨u1, hu1, u2, hu2, h12⟩ := Finset.one_lt_card.mp (by unfold degIn at hc3; omega : 1 < (nbrsIn G D1 c).card)
  have hpos3 : 0 < (((nbrsIn G D1 c).erase u1).erase u2).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hu2⟩), Finset.card_erase_of_mem hu1]
    unfold degIn at hc3; omega
  obtain ⟨u3, hu3'⟩ := Finset.card_pos.mp hpos3
  have h32 : u3 ≠ u2 := (Finset.mem_erase.mp hu3').1
  have h31 : u3 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3').2).1
  have hu3 : u3 ∈ nbrsIn G D1 c := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3').2).2
  have hmem_sol : ∀ u ∈ nbrsIn G D1 c, u ∈ D ∧ IsSoloAt G S u c := fun u hu => by
    have ⟨huD1, hcu⟩ := (mem_nbrsIn G).mp hu
    have ⟨huD, hu1'⟩ := Finset.mem_filter.mp huD1
    exact ⟨huD, hcS, hcu.symm, hu1'⟩
  obtain ⟨hu1D, hsol1⟩ := hmem_sol u1 hu1
  obtain ⟨hu2D, hsol2⟩ := hmem_sol u2 hu2
  obtain ⟨hu3D, hsol3⟩ := hmem_sol u3 hu3
  by_cases ha12 : G.Adj u1 u2
  · by_cases ha13 : G.Adj u1 u3
    · by_cases ha23 : G.Adj u2 u3
      · exfalso
        have hcNotD : c ∉ D := fun h => (Finset.mem_sdiff.mp h).2 hcS
        have hc1 : c ≠ u1 := fun h => hcNotD (h ▸ hu1D)
        have hc2 : c ≠ u2 := fun h => hcNotD (h ▸ hu2D)
        have hc3' : c ≠ u3 := fun h => hcNotD (h ▸ hu3D)
        let Q : Finset (Fin N) := {c, u1, u2, u3}
        have hQV : Q ⊆ V := by
          intro x hx; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hSt.1 hcS
          · exact (Finset.mem_sdiff.mp hu1D).1
          · exact (Finset.mem_sdiff.mp hu2D).1
          · exact (Finset.mem_sdiff.mp hu3D).1
        have hQ4 : Q.card = 4 := by
          simp only [Q]
          rw [Finset.card_insert_of_notMem (by simp [hc1, hc2, hc3']),
              Finset.card_insert_of_notMem (by simp [h12, h31.symm]),
              Finset.card_pair h32.symm]
        have hQcl : IsCliqueIn G Q := by
          intro x hx y hy hxy
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hsol1.2.1.symm
          · exact hsol2.2.1.symm
          · exact hsol3.2.1.symm
          · exact hsol1.2.1
          · exact absurd rfl hxy
          · exact ha12
          · exact ha13
          · exact hsol2.2.1
          · exact ha12.symm
          · exact absurd rfl hxy
          · exact ha23
          · exact hsol3.2.1
          · exact ha13.symm
          · exact ha23.symm
          · exact absurd rfl hxy
        exact hK4 Q hQV hQ4 hQcl
      · exact ⟨u2, hu2D, u3, c, hu3D, h32.symm, ha23, hsol2, hsol3⟩
    · exact ⟨u1, hu1D, u3, c, hu3D, h31.symm, ha13, hsol1, hsol3⟩
  · exact ⟨u1, hu1D, u2, c, hu2D, h12, ha12, hsol1, hsol2⟩

/-- One exchange step of the cleaning chain (`lem:clean`): swaps a departure `v ∈ Q` (from a
`K_{3,3}` component `Q` of `D = V \ S`) with its unique short neighbor `c ∈ S`, preserving
`CleanState` whenever `findSoloPartner G V S v = none`! -/
lemma cleanExchange_preserves (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S Q : Finset (Fin N)} {s : ℕ} {v c : Fin N}
    (hDeg4 : ∀ u ∈ V, degIn G V u ≤ 4) (hSt : CleanState G V s S)
    (hQD : Q ⊆ V \ S) (hK : IsK33 G Q) (hvQ : v ∈ Q)
    (hsol : IsSoloAt G S v c)
    (hnoPair : ∀ w ∈ V \ S, w ≠ v → IsSoloAt G S w c → G.Adj v w) :
    let S' := insert v (S.erase c)
    CleanState G V s S' ∧
    V \ S' = insert c ((V \ S).erase v) ∧
    (∀ Q' ∈ k33Comps G (V \ S'), c ∉ Q' → Q' ∈ k33Comps G (V \ S) ∧ Q' ≠ Q) := by
  set D := V \ S
  set S' := insert v (S.erase c)
  set D' := V \ S'
  have hvD : v ∈ D := hQD hvQ
  have hvV : v ∈ V := (Finset.mem_sdiff.mp hvD).1
  have hvNotS : v ∉ S := (Finset.mem_sdiff.mp hvD).2
  obtain ⟨c₀, hc₀, hsolo, _⟩ := k33_vertex_solo G hDeg4 hSt hQD hK hvQ
  have heq : c₀ = c := isSoloAt_unique G hsol hc₀ hsolo.2.1
  subst c₀
  have hcS : c ∈ S := hc₀
  have hvc : G.Adj v c := hsolo.2.1
  have hD'_eq : D' = insert c (D.erase v) := by
    ext x; simp only [D', S', D, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxV, hnot⟩
      by_cases hxc : x = c
      · exact Or.inl hxc
      · right; refine ⟨fun hxv => hnot (Or.inl hxv), hxV, fun hxS => hnot (Or.inr ⟨hxc, hxS⟩)⟩
    · rintro (rfl | ⟨hxv, hxV, hxNotS⟩)
      · exact ⟨hSt.1 hcS, by rintro (h | ⟨h, _⟩); exact hvNotS (h ▸ hcS); exact h rfl⟩
      · exact ⟨hxV, by rintro (h | ⟨_, hxS⟩); exact hxv h; exact hxNotS hxS⟩
  have hS'_sub : S' ⊆ V := Finset.insert_subset_iff.mpr ⟨hvV, Subset.trans (Finset.erase_subset c S) hSt.1⟩
  have hS'_card : S'.card + 1 = s := by
    rw [Finset.card_insert_of_notMem (fun h => hvNotS (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem hcS]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨c, hcS⟩
    rw [Nat.sub_add_cancel hpos]
    exact hSt.2.1
  have hS'_ind : IsIndep G S' := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact G.loopless.irrefl _ hxy
    · have ⟨hync, hyS⟩ := Finset.mem_erase.mp hy'
      exact hync (isSoloAt_unique G hsol hyS hxy)
    · have ⟨hxnc, hxS⟩ := Finset.mem_erase.mp hx'
      exact hxnc (isSoloAt_unique G hsol hxS hxy.symm)
    · exact hSt.2.2.1 x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hxy
  have hS'_cov : ∀ u ∈ D', 1 ≤ degIn G S' u := by
    intro u hu
    rw [hD'_eq] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨Finset.mem_insert_self v _, hvc.symm⟩⟩
    · have ⟨huv, huD⟩ := Finset.mem_erase.mp hu'
      by_cases huc : G.Adj u c
      · by_cases hu1 : degIn G S u = 1
        · have huv_adj : G.Adj v u := hnoPair u huD huv ⟨hcS, huc, hu1⟩
          exact Finset.card_pos.mpr ⟨v, (mem_nbrsIn G).mpr ⟨Finset.mem_insert_self v _, huv_adj.symm⟩⟩
        · have hge2 : 2 ≤ (nbrsIn G S u).card := by have := hSt.2.2.2 u huD; unfold degIn at *; omega
          have hpos : 0 < ((nbrsIn G S u).erase c).card := by
            rw [Finset.card_erase_of_mem ((mem_nbrsIn G).mpr ⟨hcS, huc⟩)]; omega
          obtain ⟨c2, hc2⟩ := Finset.card_pos.mp hpos
          have ⟨hc2nc, hc2N⟩ := Finset.mem_erase.mp hc2
          have ⟨hc2S, huc2⟩ := (mem_nbrsIn G).mp hc2N
          exact Finset.card_pos.mpr ⟨c2, (mem_nbrsIn G).mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hc2nc, hc2S⟩), huc2⟩⟩
      · obtain ⟨c2, hc2N⟩ := Finset.card_pos.mp (hSt.2.2.2 u huD)
        have ⟨hc2S, huc2⟩ := (mem_nbrsIn G).mp hc2N
        have hc2nc : c2 ≠ c := fun h => huc (h ▸ huc2)
        exact Finset.card_pos.mpr ⟨c2, (mem_nbrsIn G).mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hc2nc, hc2S⟩), huc2⟩⟩
  have hSt' : CleanState G V s S' := ⟨hS'_sub, hS'_card, hS'_ind, hS'_cov⟩
  refine ⟨hSt', hD'_eq, ?_⟩
  -- Any `K_{3,3}` component `Q'` of `D'` not containing `c` is a `K_{3,3}` component of `D` distinct from `Q`!
  intro Q' hQ' hcNotQ'
  have hDeg3' := cleanState_deg3 G hDeg4 hSt'
  have hDeg3 := cleanState_deg3 G hDeg4 hSt
  obtain ⟨_, hQ'D', hQ'K, _⟩ := (k33Comps_spec G hDeg3').1 Q' hQ'
  have hQ'D : Q' ⊆ D := by
    intro x hx
    have hxD' : x ∈ D' := hQ'D' hx
    rw [hD'_eq] at hxD'
    rcases Finset.mem_insert.mp hxD' with rfl | hx'
    · exact absurd hx hcNotQ'
    · exact (Finset.mem_erase.mp hx').2
  have hQ'inD : Q' ∈ k33Comps G D := (k33Comps_spec G hDeg3).2.1 Q' hQ'D hQ'K
  have hne : Q' ≠ Q := fun heq => by
    have hvQ' : v ∈ Q' := heq ▸ hvQ
    exact (Finset.mem_sdiff.mp (hQ'D' hvQ')).2 (Finset.mem_insert_self v _)
  exact ⟨hQ'inD, hne⟩

/-- Helper: every 5-vertex remnant `Q.erase v` of a `K_{3,3}` graph `Q` is connected, and any
`K_{3,3}` graph `Q'` containing `Q.erase v` and an extra vertex `c ∉ Q.erase v` forces `c` to be
adjacent to ALL 3 neighbors of `v` in `Q`! -/
lemma k33_remnant_completion (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {Q Q' : Finset (Fin N)} {v c : Fin N}
    (hK : IsK33 G Q) (hvQ : v ∈ Q) (hK' : IsK33 G Q') (hcQ' : c ∈ Q')
    (hcNot : c ∉ Q.erase v)
    (hsub : Q.erase v ⊆ Q') :
    ∀ x ∈ nbrsIn G Q v, G.Adj c x := by
  have hQ'_eq : Q' = insert c (Q.erase v) := by
    have hsub' : insert c (Q.erase v) ⊆ Q' := Finset.insert_subset_iff.mpr ⟨hcQ', hsub⟩
    refine (Finset.eq_of_subset_of_card_le hsub' ?_).symm
    rw [Finset.card_insert_of_notMem hcNot, Finset.card_erase_of_mem hvQ, hK.2.1, hK'.2.1]
  intro x hx
  have ⟨hxQ, hvx⟩ := (mem_nbrsIn G).mp hx
  have hxv : x ≠ v := (G.ne_of_adj hvx).symm
  have hxEr : x ∈ Q.erase v := Finset.mem_erase.mpr ⟨hxv, hxQ⟩
  -- `degIn G (Q.erase v) x = 2` (since `degIn G Q x = 3` and `G.Adj x v`), while `degIn G Q' x = 3`!
  have hdeg_er : degIn G (Q.erase v) x = 2 := by
    have hEq : nbrsIn G (Q.erase v) x = (nbrsIn G Q x).erase v := by
      ext z; simp only [mem_nbrsIn, Finset.mem_erase]; tauto
    unfold degIn; rw [hEq, Finset.card_erase_of_mem ((mem_nbrsIn G).mpr ⟨hvQ, hvx.symm⟩)]
    have := hK.2.2 x hxQ; unfold degIn at this; omega
  have hdeg_Q' : degIn G Q' x = 3 := hK'.2.2 x (hsub hxEr)
  by_contra hnc
  have hEq : nbrsIn G Q' x = nbrsIn G (Q.erase v) x := by
    ext z; rw [hQ'_eq]; simp only [mem_nbrsIn, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hxz⟩
      · exact absurd hxz.symm hnc
      · exact ⟨hz, hxz⟩
    · rintro ⟨hz, hxz⟩; exact ⟨Or.inr hz, hxz⟩
  unfold degIn at hdeg_er hdeg_Q'; rw [hEq] at hdeg_Q'; omega

/-- Helper: `Q.erase v` is connected (`ReachIn G (Q.erase v)`) for any `v ∈ Q` in a `K_{3,3}`! -/
lemma k33_remnant_connected (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {Q : Finset (Fin N)} {v : Fin N} (hK : IsK33 G Q) (hvQ : v ∈ Q) :
    ∀ x ∈ Q.erase v, ∀ y ∈ Q.erase v, ReachIn G (Q.erase v) x y := by
  have hDeg3 : ∀ u ∈ Q, degIn G Q u ≤ 3 := fun u hu => le_of_eq (hK.2.2 u hu)
  obtain ⟨A, B, hAB, hdisj, hA3, hB3, hAi, hBi, hjoin⟩ :=
    (isK33_of_oddShoreBicliqueOn G hDeg3 Subset.rfl hK.1).2.2
  -- Each shore retains at least two vertices after the deletion.
  have hsize : (Q.erase v).card = 5 := by
    rw [Finset.card_erase_of_mem hvQ, hK.2.1]
  have hcover : A.erase v ∪ B.erase v = Q.erase v := by
    rw [← hAB]
    ext z
    simp only [Finset.mem_union, Finset.mem_erase]
    tauto
  have hsum := Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.erase_subset v A) (Finset.erase_subset v B) hdisj)
  rw [hcover, hsize] at hsum
  have hleA := Finset.card_le_card (Finset.erase_subset v A)
  have hleB := Finset.card_le_card (Finset.erase_subset v B)
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase v).card)
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < (B.erase v).card)
  have ha0Er : a0 ∈ Q.erase v := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha0).1, hAB ▸ Finset.mem_union_left B (Finset.mem_erase.mp ha0).2⟩
  have hb0Er : b0 ∈ Q.erase v := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb0).1, hAB ▸ Finset.mem_union_right A (Finset.mem_erase.mp hb0).2⟩
  intro x hx y hy
  have hxQ := (Finset.mem_erase.mp hx).2; have hyQ := (Finset.mem_erase.mp hy).2
  rcases Finset.mem_union.mp (hAB.symm ▸ hxQ) with hxA | hxB <;>
    rcases Finset.mem_union.mp (hAB.symm ▸ hyQ) with hyA | hyB
  · exact ReachIn.step
      (ReachIn.step (ReachIn.refl hx) hb0Er (hjoin x hxA b0 (Finset.mem_erase.mp hb0).2))
      hy (hjoin y hyA b0 (Finset.mem_erase.mp hb0).2).symm
  · exact ReachIn.step (ReachIn.refl hx) hy (hjoin x hxA y hyB)
  · exact ReachIn.step (ReachIn.refl hx) hy (hjoin y hyA x hxB).symm
  · exact ReachIn.step
      (ReachIn.step (ReachIn.refl hx) ha0Er (hjoin a0 (Finset.mem_erase.mp ha0).2 x hxB).symm)
      hy (hjoin a0 (Finset.mem_erase.mp ha0).2 y hyB)

/-- Helper: if `Q'` is closed in `D'`, `R ⊆ D'` is connected, and `Q' ∩ R` is nonempty, then `R ⊆ Q'`! -/
lemma connected_subset_of_meet_closed (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {D' Q' R : Finset (Fin N)} (hRD' : R ⊆ D')
    (hQ'cl : ∀ x ∈ Q', ∀ y ∈ D', G.Adj x y → y ∈ Q')
    (hRconn : ∀ x ∈ R, ∀ y ∈ R, ReachIn G R x y)
    {z : Fin N} (hzQ' : z ∈ Q') (hzR : z ∈ R) : R ⊆ Q' := by
  intro y hy
  have hstay : ∀ {u v}, ReachIn G R u v → u ∈ Q' → v ∈ Q' := by
    intro u v hr; induction hr with
    | refl => intro hu; exact hu
    | step _ hv hadj ih => intro hu; exact hQ'cl _ (ih hu) _ (hRD' hv) hadj
  exact hstay (hRconn z hzR y hy) hzQ'

/-- **Cleaning chain loop** for a single stage of Lemma 7.6 (`lem:clean`): starts at a `K_{3,3}`
component `Q_0` of `D_0 = V \ S_0` where every vertex of `Q_0` failed `findSoloPartner`, and runs
at most `|S_0|` exchanges; returns either `Sum.inl (S', v, w, c)` (a valid clean pair) or
`Sum.inr S'` with strictly fewer `K_{3,3}` components (`(k33Comps G (V \ S')).length < (k33Comps G (V \ S_0)).length`)! -/
def cleanChainLoop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) :
    ℕ → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Fin N →
      (Finset (Fin N) × Fin N × Fin N × Fin N) ⊕ Finset (Fin N)
  | 0, S, _, _, _ => Sum.inr S
  | fuel + 1, S, _usedS0, _Q, v =>
    match findSoloPartner G V S v with
    | some (w, c) => Sum.inl (S, v, w, c)
    | none =>
      match (nbrsIn G S v).sort (· ≤ ·) with
      | [c] =>
        let S' := insert v (S.erase c)
        let D' := V \ S'
        match (k33Comps G D').find? (fun Q' => decide (c ∈ Q')) with
        | none => Sum.inr S'
        | some Q' =>
          -- Pick any neighbor `v'` of `c` in `Q'`!
          match (nbrsIn G Q' c).sort (· ≤ ·) with
          | [] => Sum.inr S'
          | v' :: _ => cleanChainLoop G V fuel S' (insert c _usedS0) Q' v'
      | _ => Sum.inr S

/-- Inductive invariant along a cleaning chain (`lem:clean`): tracks the list of earlier
remnants `rems` (`R_k = Q_k \ {v_k}`) plus their witness subsets (`N_{Q_k}(v_k)`). -/
def ChainInv (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S0 : Finset (Fin N)) (s : ℕ)
    (S usedS0 Q : Finset (Fin N)) (v : Fin N) : Prop :=
  CleanState G V s S ∧
  usedS0 ⊆ S0 ∧
  S0 \ usedS0 ⊆ S ∧
  Q ∈ k33Comps G (V \ S) ∧
  v ∈ Q ∧
  (∃ c ∈ S0 \ usedS0, IsSoloAt G S v c) ∧
  (∀ c' ∈ S0 \ usedS0, ¬ ∀ x ∈ nbrsIn G Q v, G.Adj c' x) ∧
  ∃ rems : List (Finset (Fin N) × Fin N),
    (∀ p ∈ rems,
      IsK33 G p.1 ∧ p.2 ∈ p.1 ∧ p.1.erase p.2 ⊆ V \ S ∧ Disjoint (p.1.erase p.2) Q ∧
      (∀ c' ∈ S0 \ usedS0, ¬ ∀ x ∈ nbrsIn G p.1 p.2, G.Adj c' x)) ∧
    (∀ u ∈ S \ (S0 \ usedS0), ∃ p ∈ rems, u = p.2 ∧ nbrsIn G V u ⊆ p.1 ∪ usedS0) ∧
    (∀ c_old ∈ usedS0, c_old ∈ nbrsIn G Q v ∨ ∃ p ∈ rems, c_old ∈ p.1.erase p.2)

lemma cleanChainLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S0 : Finset (Fin N)} {s : ℕ}
    (hDeg4 : ∀ u ∈ V, degIn G V u ≤ 4) (hSt0 : CleanState G V s S0) :
    ∀ (fuel : ℕ) (S usedS0 Q : Finset (Fin N)) (v : Fin N),
      (S0 \ usedS0).card ≤ fuel →
      ChainInv G V S0 s S usedS0 Q v →
      match cleanChainLoop G V fuel S usedS0 Q v with
      | Sum.inl (S', v', w', c') => CleanState G V s S' ∧ ValidCleanPair G V S' v' w' c'
      | Sum.inr S' => CleanState G V s S' ∧ (k33Comps G (V \ S')).length < (k33Comps G (V \ S)).length := by
  intro fuel
  induction fuel with
  | zero =>
    intro S usedS0 Q v hle hInv
    obtain ⟨_, _, _, _, _, ⟨c, hcU, _⟩, _⟩ := hInv
    have hpos : 0 < (S0 \ usedS0).card := Finset.card_pos.mpr ⟨c, hcU⟩
    omega
  | succ fuel ih =>
    intro S usedS0 Q v hle hInv
    obtain ⟨hSt, hUsedSub, hRemSub, hQmem, hvQ, ⟨c0, hc0Rem, hsol0⟩, hno_all_Q, rems, hrems, hdep, husedLoc⟩ := hInv
    have hDeg3 := cleanState_deg3 G hDeg4 hSt
    obtain ⟨_, hQD, hQK, hQcl⟩ := (k33Comps_spec G hDeg3).1 Q hQmem
    dsimp only [cleanChainLoop]
    have hfp := findSoloPartner_spec G V S v
    cases hf : findSoloPartner G V S v with
    | some wc =>
      obtain ⟨w, c⟩ := wc
      rw [hf] at hfp
      exact ⟨hSt, hQD hvQ, hfp.1, hfp.2.1, hfp.2.2.1, hfp.2.2.2.1, hfp.2.2.2.2, Or.inr ⟨Q, hQmem, hvQ⟩⟩
    | none =>
      rw [hf] at hfp
      have hnbrS_eq : nbrsIn G S v = {c0} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨hsol0.1, hsol0.2.1⟩))
          (by simp [show (nbrsIn G S v).card = 1 from hsol0.2.2])).symm
      have hsort_eq : (nbrsIn G S v).sort (· ≤ ·) = [c0] := by
        rw [hnbrS_eq]; exact Finset.sort_singleton _ _
      rw [hsort_eq]
      dsimp only
      set S' := insert v (S.erase c0)
      set D' := V \ S'
      have hexch := cleanExchange_preserves G hDeg4 hSt hQD hQK hvQ hsol0 (hfp c0 hsol0.1 hsol0)
      obtain ⟨hSt', hD'_eq, hkeep⟩ := hexch
      have hDeg3' := cleanState_deg3 G hDeg4 hSt'
      have hlen_lt_if_no_c0 : (∀ Q' ∈ k33Comps G D', c0 ∉ Q') →
          (k33Comps G D').length < (k33Comps G (V \ S)).length := by
        intro hnoc0
        have hnd' : (k33Comps G D').Nodup := (k33Comps_spec G hDeg3').2.2.2
        have hsub : (k33Comps G D').toFinset ⊆ (k33Comps G (V \ S)).toFinset.erase Q := by
          intro Q' hQ'
          have hQ'm := List.mem_toFinset.mp hQ'
          have ⟨h1, h2⟩ := hkeep Q' hQ'm (hnoc0 Q' hQ'm)
          exact Finset.mem_erase.mpr ⟨h2, List.mem_toFinset.mpr h1⟩
        have hle_c := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnd',
            Finset.card_erase_of_mem (List.mem_toFinset.mpr hQmem),
            List.toFinset_card_of_nodup (k33Comps_spec G hDeg3).2.2.2] at hle_c
        have hpos : 0 < (k33Comps G (V \ S)).length := List.length_pos_of_mem hQmem
        omega
      cases hfind : (k33Comps G D').find? (fun Q' => decide (c0 ∈ Q')) with
      | none =>
        refine ⟨hSt', hlen_lt_if_no_c0 (fun Q' hQ' hc0Q' => ?_)⟩
        have := List.find?_eq_none.mp hfind Q' hQ'
        simp [hc0Q'] at this
      | some Q' =>
        have hQ'mem : Q' ∈ k33Comps G D' := List.mem_of_find?_eq_some hfind
        have hfound := List.find?_some hfind
        have hc0Q' : c0 ∈ Q' := of_decide_eq_true hfound
        obtain ⟨_, hQ'D', hQ'K, hQ'cl⟩ := (k33Comps_spec G hDeg3').1 Q' hQ'mem
        have hlen_le : (k33Comps G D').length ≤ (k33Comps G (V \ S)).length := by
          have hsub : (k33Comps G D').toFinset.erase Q' ⊆ (k33Comps G (V \ S)).toFinset.erase Q := by
            intro R hR
            have ⟨hRne, hRm⟩ := Finset.mem_erase.mp hR
            have hRm' := List.mem_toFinset.mp hRm
            have hc0notR : c0 ∉ R := fun hc0R => by
              have hdisj := pairwise_disjoint_of_ne (k33Comps_spec G hDeg3').2.2.1 hRm' hQ'mem hRne
              exact Finset.disjoint_left.mp hdisj hc0R hc0Q'
            have ⟨h1, h2⟩ := hkeep R hRm' hc0notR
            exact Finset.mem_erase.mpr ⟨h2, List.mem_toFinset.mpr h1⟩
          have hnd' : (k33Comps G D').Nodup := (k33Comps_spec G hDeg3').2.2.2
          have hle_c := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hQ'mem),
              List.toFinset_card_of_nodup hnd',
              Finset.card_erase_of_mem (List.mem_toFinset.mpr hQmem),
              List.toFinset_card_of_nodup (k33Comps_spec G hDeg3).2.2.2] at hle_c
          have hpos1 : 1 ≤ (k33Comps G D').length := List.length_pos_of_mem hQ'mem
          have hpos2 : 1 ≤ (k33Comps G (V \ S)).length := List.length_pos_of_mem hQmem
          omega
        have hne_nbrs : (nbrsIn G Q' c0).sort (· ≤ ·) ≠ [] := by
          intro hem
          have hlen := Finset.length_sort (· ≤ ·) (s := nbrsIn G Q' c0)
          rw [hem] at hlen; have := hQ'K.2.2 c0 hc0Q'; unfold degIn at this; simp at hlen; omega
        dsimp only
        cases hvn : (nbrsIn G Q' c0).sort (· ≤ ·) with
        | nil => exact absurd hvn hne_nbrs
        | cons v' _ =>
          dsimp only
          have hv'N : v' ∈ nbrsIn G Q' c0 := (Finset.mem_sort (· ≤ ·)).mp (by rw [hvn]; exact List.mem_cons_self)
          have ⟨hv'Q', hc0v'⟩ := (mem_nbrsIn G).mp hv'N
          set usedS0' := insert c0 usedS0
          set rems' := (Q, v) :: rems
          have hc0S0 : c0 ∈ S0 := (Finset.mem_sdiff.mp hc0Rem).1
          have hrem_eq : S0 \ usedS0' = (S0 \ usedS0).erase c0 := by
            ext x; simp only [usedS0', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          have hfuel' : (S0 \ usedS0').card ≤ fuel := by
            rw [hrem_eq, Finset.card_erase_of_mem hc0Rem]
            have := Finset.card_pos.mpr ⟨c0, hc0Rem⟩; omega
          have hQer_sub_D' : Q.erase v ⊆ D' := by
            intro x hx
            dsimp only [D', S']
            rw [hD'_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hQD (Finset.mem_erase.mp hx).2⟩)
          have hQ'_disj_Qer : Disjoint (Q.erase v) Q' := by
            rw [Finset.disjoint_left]; intro z hzQer hzQ'
            have hsubQer : Q.erase v ⊆ Q' :=
              connected_subset_of_meet_closed G hQer_sub_D' hQ'cl (k33_remnant_connected G hQK hvQ) hzQ' hzQer
            have hc0NotQer : c0 ∉ Q.erase v := fun h => (Finset.mem_sdiff.mp (hQD (Finset.mem_erase.mp h).2)).2 hsol0.1
            exact hno_all_Q c0 hc0Rem (k33_remnant_completion G hQK hvQ hQ'K hc0Q' hc0NotQer hsubQer)
          have hrems'_ok : ∀ p ∈ rems',
              IsK33 G p.1 ∧ p.2 ∈ p.1 ∧ p.1.erase p.2 ⊆ D' ∧ Disjoint (p.1.erase p.2) Q' ∧
              (∀ c' ∈ S0 \ usedS0', ¬ ∀ x ∈ nbrsIn G p.1 p.2, G.Adj c' x) := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hQK, hvQ, hQer_sub_D', hQ'_disj_Qer, fun c' hc' => hno_all_Q c' (Finset.mem_erase.mp (hrem_eq ▸ hc')).2⟩
            · obtain ⟨hK1, hp2, hsubD, hdisjQ, hnoAll⟩ := hrems p hp'
              have hsubD' : p.1.erase p.2 ⊆ D' := by
                intro x hx
                dsimp only [D', S']
                rw [hD'_eq]
                have hxv : x ≠ v := fun heq => Finset.disjoint_left.mp hdisjQ hx (heq ▸ hvQ)
                exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, hsubD hx⟩)
              have hdisjQ' : Disjoint (p.1.erase p.2) Q' := by
                rw [Finset.disjoint_left]; intro z hzP hzQ'
                have hsubP : p.1.erase p.2 ⊆ Q' :=
                  connected_subset_of_meet_closed G hsubD' hQ'cl (k33_remnant_connected G hK1 hp2) hzQ' hzP
                have hc0NotP : c0 ∉ p.1.erase p.2 := fun h => (Finset.mem_sdiff.mp (hsubD h)).2 hsol0.1
                exact hnoAll c0 hc0Rem (k33_remnant_completion G hK1 hp2 hQ'K hc0Q' hc0NotP hsubP)
              exact ⟨hK1, hp2, hsubD', hdisjQ', fun c' hc' => hnoAll c' (Finset.mem_erase.mp (hrem_eq ▸ hc')).2⟩
          have hdep' : ∀ u ∈ S' \ (S0 \ usedS0'), ∃ p ∈ rems', u = p.2 ∧ nbrsIn G V u ⊆ p.1 ∪ usedS0' := by
            intro u hu
            have ⟨huS', huNotRem'⟩ := Finset.mem_sdiff.mp hu
            rcases Finset.mem_insert.mp huS' with huv | huEr
            · subst u
              refine ⟨(Q, v), List.mem_cons_self, rfl, ?_⟩
              obtain ⟨c1, hc1S, hsol1, hVeq⟩ := k33_vertex_solo G hDeg4 hSt hQD hQK hvQ
              have hc1eq : c1 = c0 := isSoloAt_unique G hsol0 hc1S hsol1.2.1
              subst c1; rw [hVeq]
              intro z hz; rcases Finset.mem_insert.mp hz with hzc | hzN
              · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl hzc))
              · exact Finset.mem_union_left _ ((mem_nbrsIn G).mp hzN).1
            · have ⟨hunc0, huS⟩ := Finset.mem_erase.mp huEr
              have huNotRem : u ∉ S0 \ usedS0 := fun h => huNotRem' (hrem_eq ▸ Finset.mem_erase.mpr ⟨hunc0, h⟩)
              obtain ⟨p, hp, rfl, hsub⟩ := hdep u (Finset.mem_sdiff.mpr ⟨huS, huNotRem⟩)
              exact ⟨p, List.mem_cons_of_mem _ hp, rfl,
                Subset.trans hsub (Finset.union_subset_union Subset.rfl (Finset.subset_insert c0 usedS0))⟩
          have husedLoc' : ∀ c_old ∈ usedS0', c_old ∈ nbrsIn G Q' v' ∨ ∃ p ∈ rems', c_old ∈ p.1.erase p.2 := by
            intro c_old hc_old
            rcases Finset.mem_insert.mp hc_old with rfl | h'
            · exact Or.inl ((mem_nbrsIn G).mpr ⟨hc0Q', hc0v'.symm⟩)
            · right
              rcases husedLoc c_old h' with hN | ⟨p, hp, hmem⟩
              · refine ⟨(Q, v), List.mem_cons_self, Finset.mem_erase.mpr ⟨?_, ((mem_nbrsIn G).mp hN).1⟩⟩
                exact (G.ne_of_adj ((mem_nbrsIn G).mp hN).2).symm
              · exact ⟨p, List.mem_cons_of_mem _ hp, hmem⟩
          have hv'_solo : ∃ c' ∈ S0 \ usedS0', IsSoloAt G S' v' c' := by
            obtain ⟨c', hc'S', hsol', _⟩ := k33_vertex_solo G hDeg4 hSt' hQ'D' hQ'K hv'Q'
            refine ⟨c', ?_, hsol'⟩
            by_contra hc'Not
            obtain ⟨p, hp, rfl, hsub⟩ := hdep' c' (Finset.mem_sdiff.mpr ⟨hc'S', hc'Not⟩)
            have hv'in : v' ∈ p.1 ∪ usedS0' :=
              hsub ((mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp (hQ'D' hv'Q')).1, hsol'.2.1.symm⟩)
            rcases Finset.mem_union.mp hv'in with hv'P | hv'U
            · have hv'ne : v' ≠ p.2 := (G.ne_of_adj hsol'.2.1)
              exact Finset.disjoint_left.mp (hrems'_ok p hp).2.2.2.1 (Finset.mem_erase.mpr ⟨hv'ne, hv'P⟩) hv'Q'
            · rcases Finset.mem_insert.mp hv'U with rfl | hv'U0
              · exact G.loopless.irrefl _ hc0v'
              · rcases husedLoc v' hv'U0 with hN | ⟨p0, hp0, hmem0⟩
                · exact Finset.disjoint_left.mp hQ'_disj_Qer
                    (Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_nbrsIn G).mp hN).2).symm, ((mem_nbrsIn G).mp hN).1⟩) hv'Q'
                · exact Finset.disjoint_left.mp (hrems'_ok p0 (List.mem_cons_of_mem _ hp0)).2.2.2.1 hmem0 hv'Q'
          have hno_all_Q' : ∀ c' ∈ S0 \ usedS0', ¬ ∀ x ∈ nbrsIn G Q' v', G.Adj c' x := fun c' hc' hall =>
            hSt0.2.2.1 c' (Finset.mem_sdiff.mp hc').1 c0 hc0S0 (hall c0 ((mem_nbrsIn G).mpr ⟨hc0Q', hc0v'.symm⟩))
          have hInv' : ChainInv G V S0 s S' usedS0' Q' v' :=
            ⟨hSt', Finset.insert_subset_iff.mpr ⟨hc0S0, hUsedSub⟩,
             fun x hx => Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hrem_eq ▸ hx)).1,
               hRemSub (Finset.mem_erase.mp (hrem_eq ▸ hx)).2⟩),
             hQ'mem, hv'Q', hv'_solo, hno_all_Q', rems', hrems'_ok, hdep', husedLoc'⟩
          have hrec := ih S' usedS0' Q' v' hfuel' hInv'
          cases hres : cleanChainLoop G V fuel S' usedS0' Q' v' with
          | inl tup =>
            obtain ⟨_, _, _, _⟩ := tup
            rw [hres] at hrec
            exact hrec
          | inr S'' => rw [hres] at hrec; exact ⟨hrec.1, lt_of_lt_of_le hrec.2 hlen_le⟩

/-- **Outer stage loop for Lemma 7.6 (`lem:clean`)**: runs at most `|V|` stages of `cleanChainLoop`
(each stage either finds a valid clean pair or decreases `(k33Comps G (V \ S)).length` by at least 1). -/
def cleanStagesLoop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) :
    ℕ → Finset (Fin N) → Option (Finset (Fin N) × Fin N × Fin N × Fin N)
  | 0, _ => none
  | fuel + 1, S =>
    let D := V \ S
    match k33Comps G D with
    | [] =>
      -- No `K_{3,3}` in `D`: scan all `v ∈ D` for `findSoloPartner G V S v`!
      match (D.sort (· ≤ ·)).findSome? (fun v =>
          (findSoloPartner G V S v).map (fun wc => (S, v, wc.1, wc.2))) with
      | some res => some res
      | none => none
    | Q0 :: _ =>
      -- Test every vertex `v ∈ Q0` first!
      match (Q0.sort (· ≤ ·)).findSome? (fun v =>
          (findSoloPartner G V S v).map (fun wc => (S, v, wc.1, wc.2))) with
      | some res => some res
      | none =>
        match Q0.sort (· ≤ ·) with
        | [] => none
        | v0 :: _ =>
          match cleanChainLoop G V S.card S ∅ Q0 v0 with
          | Sum.inl res => some res
          | Sum.inr S' => cleanStagesLoop G V fuel S'

/-- **Lemma 7.6 (`lem:clean`)**: starting from any `CleanState G V s S` (`1 ≤ s`),
`cleanStagesLoop G V (V.card + 1) S` deterministically returns `some (S', v, w, c)` satisfying
`CleanState G V s S'` and `ValidCleanPair G V S' v w c`! -/
theorem cleanStagesLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s)
    (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hDeg4 : ∀ u ∈ V, degIn G V u ≤ 4) :
    ∀ (fuel : ℕ) (S : Finset (Fin N)),
      (k33Comps G (V \ S)).length + 1 ≤ fuel →
      CleanState G V s S →
      ∃ S' v w c, cleanStagesLoop G V fuel S = some (S', v, w, c) ∧
        CleanState G V s S' ∧ ValidCleanPair G V S' v w c := by
  intro fuel
  induction fuel with
  | zero => intro _ hle _; omega
  | succ fuel ih =>
    intro S hle hSt
    have hDeg3 := cleanState_deg3 G hDeg4 hSt
    dsimp only [cleanStagesLoop]
    cases hk : k33Comps G (V \ S) with
    | nil =>
      -- No `K_{3,3}` in `D = V \ S`! By `exists_cleanPair_of_noK33`, some `v ∈ D` has a solo partner!
      have hex := exists_cleanPair_of_noK33 G hcard hK4 hDeg4 hSt
      dsimp only
      cases hfs : ((V \ S).sort (· ≤ ·)).findSome?
          (fun v => (findSoloPartner G V S v).map (fun wc => (S, v, wc.1, wc.2))) with
      | none =>
        exfalso
        obtain ⟨v, hvD, w, c, hwD, hvw, hna, hvsol, hwsol⟩ := hex
        have hnone := List.findSome?_eq_none_iff.mp hfs v ((Finset.mem_sort (· ≤ ·)).mpr hvD)
        have hfp := findSoloPartner_spec G V S v
        cases hf : findSoloPartner G V S v with
        | some _ => rw [hf] at hnone; simp at hnone
        | none => rw [hf] at hfp; exact hna (hfp c hvsol.1 hvsol w hwD hvw.symm hwsol)
      | some res =>
        obtain ⟨v', hv'm, hv'eq⟩ := List.exists_of_findSome?_eq_some hfs
        have hv'D : v' ∈ V \ S := (Finset.mem_sort (· ≤ ·)).mp hv'm
        have hfp := findSoloPartner_spec G V S v'
        cases hf : findSoloPartner G V S v' with
        | none => rw [hf] at hv'eq; simp at hv'eq
        | some wc =>
          obtain ⟨w, c⟩ := wc
          rw [hf] at hv'eq hfp
          have hr : (S, v', w, c) = res := Option.some.inj hv'eq
          subst res
          exact ⟨S, v', w, c, rfl, hSt, hv'D, hfp.1, hfp.2.1, hfp.2.2.1, hfp.2.2.2.1, hfp.2.2.2.2, Or.inl hk⟩
    | cons Q0 rest =>
      have hQ0mem : Q0 ∈ k33Comps G (V \ S) := hk ▸ List.mem_cons_self
      obtain ⟨_, hQ0D, hQ0K, _⟩ := (k33Comps_spec G hDeg3).1 Q0 hQ0mem
      dsimp only
      cases hfs : (Q0.sort (· ≤ ·)).findSome?
          (fun v => (findSoloPartner G V S v).map (fun wc => (S, v, wc.1, wc.2))) with
      | some res =>
        obtain ⟨v', hv'm, hv'eq⟩ := List.exists_of_findSome?_eq_some hfs
        have hv'Q0 : v' ∈ Q0 := (Finset.mem_sort (· ≤ ·)).mp hv'm
        have hfp := findSoloPartner_spec G V S v'
        cases hf : findSoloPartner G V S v' with
        | none => rw [hf] at hv'eq; simp at hv'eq
        | some wc =>
          obtain ⟨w, c⟩ := wc
          rw [hf] at hv'eq hfp
          have hr : (S, v', w, c) = res := Option.some.inj hv'eq
          subst res
          exact ⟨S, v', w, c, rfl, hSt, hQ0D hv'Q0, hfp.1, hfp.2.1, hfp.2.2.1, hfp.2.2.2.1, hfp.2.2.2.2,
            Or.inr ⟨Q0, hQ0mem, hv'Q0⟩⟩
      | none =>
        -- Every vertex of `Q0` failed `findSoloPartner`, so start `cleanChainLoop` at `v0`!
        have hQ0ne : Q0.sort (· ≤ ·) ≠ [] := by
          intro hem; have hlen := Finset.length_sort (· ≤ ·) (s := Q0)
          rw [hem, hQ0K.2.1] at hlen; simp at hlen
        dsimp only
        cases hv0 : Q0.sort (· ≤ ·) with
        | nil => exact absurd hv0 hQ0ne
        | cons v0 _ =>
          have hv0Q0 : v0 ∈ Q0 := (Finset.mem_sort (· ≤ ·)).mp (by rw [hv0]; exact List.mem_cons_self)
          obtain ⟨c0, hc0S, hsol0, _⟩ := k33_vertex_solo G hDeg4 hSt hQ0D hQ0K hv0Q0
          -- Prove `∀ c' ∈ S \ ∅, ¬ ∀ x ∈ nbrsIn G Q0 v0, G.Adj c' x`!
          -- Indeed, `nbrsIn G Q0 v0` has 3 pairwise nonadjacent vertices (the opposite shore of `Q0`!),
          -- ALL solo in `S`; if `c'` saw all 3, any 2 of them would give a solo partner for `x1 ∈ Q0`!
          have hno_all_Q0 : ∀ c' ∈ S \ ∅, ¬ ∀ x ∈ nbrsIn G Q0 v0, G.Adj c' x := by
            intro c' hc' hall
            have hc'S : c' ∈ S := (Finset.mem_sdiff.mp hc').1
            have h3 : (nbrsIn G Q0 v0).card = 3 := hQ0K.2.2 v0 hv0Q0
            obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (nbrsIn G Q0 v0).card)
            have ⟨hx1Q0, hv0x1⟩ := (mem_nbrsIn G).mp hx1
            have ⟨hx2Q0, hv0x2⟩ := (mem_nbrsIn G).mp hx2
            -- `x1` and `x2` are nonadjacent (both in the opposite shore of `v0` in `Q0`)!
            have hna12 : ¬ G.Adj x1 x2 := by
              obtain ⟨A, B, hAB, _, _, _, hAi, hBi, _⟩ :=
                (isK33_of_oddShoreBicliqueOn G hDeg3 hQ0D hQ0K.1).2.2
              rcases Finset.mem_union.mp (hAB.symm ▸ hv0Q0) with hvA | hvB
              · have hx1B : x1 ∈ B := by
                  rcases Finset.mem_union.mp (hAB.symm ▸ hx1Q0) with hA | hB
                  · exact absurd hv0x1 (hAi v0 hvA x1 hA)
                  · exact hB
                have hx2B : x2 ∈ B := by
                  rcases Finset.mem_union.mp (hAB.symm ▸ hx2Q0) with hA | hB
                  · exact absurd hv0x2 (hAi v0 hvA x2 hA)
                  · exact hB
                exact hBi x1 hx1B x2 hx2B
              · have hx1A : x1 ∈ A := by
                  rcases Finset.mem_union.mp (hAB.symm ▸ hx1Q0) with hA | hB
                  · exact hA
                  · exact absurd hv0x1 (hBi v0 hvB x1 hB)
                have hx2A : x2 ∈ A := by
                  rcases Finset.mem_union.mp (hAB.symm ▸ hx2Q0) with hA | hB
                  · exact hA
                  · exact absurd hv0x2 (hBi v0 hvB x2 hB)
                exact hAi x1 hx1A x2 hx2A
            obtain ⟨c1, hc1S, hsol1, _⟩ := k33_vertex_solo G hDeg4 hSt hQ0D hQ0K hx1Q0
            obtain ⟨c2, hc2S, hsol2, _⟩ := k33_vertex_solo G hDeg4 hSt hQ0D hQ0K hx2Q0
            have hc1eq : c' = c1 := isSoloAt_unique G hsol1 hc'S (hall x1 hx1).symm
            have hc2eq : c' = c2 := isSoloAt_unique G hsol2 hc'S (hall x2 hx2).symm
            subst c1 c2
            have hnone := List.findSome?_eq_none_iff.mp hfs x1 ((Finset.mem_sort (· ≤ ·)).mpr hx1Q0)
            have hfp := findSoloPartner_spec G V S x1
            cases hf : findSoloPartner G V S x1 with
            | some _ => rw [hf] at hnone; simp at hnone
            | none => rw [hf] at hfp; exact hna12 (hfp c' hc'S hsol1 x2 (hQ0D hx2Q0) hx12.symm hsol2)
          have hInv0 : ChainInv G V S s S ∅ Q0 v0 :=
            ⟨hSt, Finset.empty_subset _, by simp, hQ0mem, hv0Q0,
             ⟨c0, by simpa using hc0S, hsol0⟩, hno_all_Q0,
             [], fun _ h => by simp at h, fun u hu => by simp at hu, fun _ h => by simp at h⟩
          have hSc : S.card = s - 1 :=
            Nat.add_right_cancel (hSt.2.1.trans (Nat.sub_add_cancel hs).symm)
          have hch := cleanChainLoop_spec G hDeg4 hSt (s - 1) S ∅ Q0 v0
            (by rw [Finset.sdiff_empty, hSc]) hInv0
          rw [← hSc] at hch
          dsimp only
          cases hres : cleanChainLoop G V S.card S ∅ Q0 v0 with
          | inl tup =>
            obtain ⟨S1, v1, w1, c1⟩ := tup
            rw [hres] at hch
            exact ⟨S1, v1, w1, c1, rfl, hch.1, hch.2⟩
          | inr S' =>
            rw [hres] at hch
            have hdec : (k33Comps G (V \ S')).length < (k33Comps G (V \ S)).length := hch.2
            exact ih S' (by omega) hch.1

/-! ### 2. Lemma 7.7 (`lem:one`): One Accessible Class via Disconnected Three-Coloring -/

private lemma indep_insert_vertex {G : SimpleGraph (Fin N)} {U : Finset (Fin N)} {v : Fin N}
    (hi : IsIndep G U) (hmiss : ∀ x ∈ U, ¬ G.Adj v x) : IsIndep G (insert v U) := by
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact G.loopless.irrefl _ hxy
  · exact hmiss y hy' hxy
  · exact hmiss x hx' hxy.symm
  · exact hi x hx' y hy' hxy

private lemma proper_of_indep_classes {G : SimpleGraph (Fin N)} {V : Finset (Fin N)}
    {r : ℕ} {d : Fin N → Fin r} (hi : ∀ k, IsIndep G (colorClassOn V d k)) :
    IsProperOn G V r d := by
  intro x hx y hy hxy heq
  exact hi (d x) x (Finset.mem_filter.mpr ⟨hx, rfl⟩) y
    (Finset.mem_filter.mpr ⟨hy, heq.symm⟩) hxy

/-- Rebuild the recipient class after deleting a solo. The last branch
uses the degree bound only at the common recipient. -/
def soloExit (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {m : ℕ} (V S : Finset (Fin N)) (iS : Fin (m + 1)) (v w c : Fin N)
    (f : Fin N → Fin m) : Option (Fin N → Fin (m + 1)) :=
  let D' := (V \ S).erase v
  let otherCols : Fin m → Fin (m + 1) := fun j =>
    if j.1 < iS.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
  let S' := insert v (S.erase c)
  let cBase : Fin N → Fin (m + 1) := fun u =>
    if u ∈ S' then iS else otherCols (f u)
  match (List.finRange m).find? (fun j =>
      decide (∀ u ∈ D', f u = j → ¬ G.Adj c u)) with
  | some j =>
    some (Function.update cBase c (otherCols j))
  | none =>
    some (Function.update (Function.update cBase c (otherCols (f w))) w iS)

set_option maxHeartbeats 3000000 in
theorem soloExit_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {m : ℕ} {V S : Finset (Fin N)} {s : ℕ} {iS : Fin (m + 1)} {v w c : Fin N}
    {f : Fin N → Fin m} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hSt : CleanState G V s S)
    (hvD : v ∈ V \ S) (hwD : w ∈ V \ S) (hvw : v ≠ w) (hna : ¬ G.Adj v w)
    (hvsol : IsSoloAt G S v c) (hwsol : IsSoloAt G S w c)
    (hdeg : degIn G V c ≤ m + 1)
    (hsize : ((V \ S).erase v).card = m * s) (hf_equal : IsEqualOn G ((V \ S).erase v) m f) :
    ∃ d : Fin N → Fin (m + 1),
      soloExit G V S iS v w c f = some d ∧
      (IsEqualOn G V (m + 1) d ∨
       ∃ iL : Fin (m + 1),
         (IsProperOn G V (m + 1) d ∧ iS ≠ iL ∧
          (colorClassOn V d iS).card + 1 = s ∧
          (colorClassOn V d iL).card = s + 1 ∧
          ∀ k : Fin (m + 1), k ≠ iS → k ≠ iL → (colorClassOn V d k).card = s) ∧
         2 ≤ (accessibleClasses G V (m + 1) d iS).card) := by
  set D := V \ S
  set D' := D.erase v
  have hSc := hSt.2.1
  have hf_card : ∀ j : Fin m, (colorClassOn D' f j).card = s :=
    equalOn_class_card hm hsize hf_equal
  let otherCols : Fin m → Fin (m + 1) := fun j =>
    if j.1 < iS.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
  have hval (j : Fin m) : (otherCols j).val = if j.val < iS.val then j.val else j.val + 1 := by
    unfold otherCols
    by_cases hj : j.val < iS.val
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
  have hoth_ne : ∀ j : Fin m, otherCols j ≠ iS := fun j heq => by
    have h := congrArg Fin.val heq
    rw [hval] at h
    split_ifs at h <;> omega
  have hoth_inj : Function.Injective otherCols := by
    intro a b heq
    have h := congrArg Fin.val heq
    rw [hval, hval] at h
    apply Fin.ext
    split_ifs at h <;> omega
  have hoth_surj : ∀ col : Fin (m + 1), col ≠ iS → ∃ j : Fin m, otherCols j = col := fun col hne => by
    have hv : col.val ≠ iS.val := fun h => hne (Fin.ext h)
    by_cases hlt : col.val < iS.val
    · refine ⟨⟨col.val, by omega⟩, Fin.ext ?_⟩
      rw [hval, ite_eq_left hlt]
    · refine ⟨⟨col.val - 1, by omega⟩, Fin.ext ?_⟩
      have hge : ¬ col.val - 1 < iS.val := by omega
      rw [hval, ite_eq_right hge]
      exact Nat.sub_add_cancel (by omega : 1 ≤ col.val)
  set S' := insert v (S.erase c)
  set cBase : Fin N → Fin (m + 1) := fun u => if u ∈ S' then iS else otherCols (f u)
  have hcS : c ∈ S := hvsol.1
  have hvNotS : v ∉ S := (Finset.mem_sdiff.mp hvD).2
  have hwD' : w ∈ D' := Finset.mem_erase.mpr ⟨hvw.symm, hwD⟩
  have hcNotS' : c ∉ S' := by
    intro hm; rcases Finset.mem_insert.mp hm with rfl | h'
    · exact hvNotS hcS
    · exact (Finset.mem_erase.mp h').1 rfl
  have hcNotD' : c ∉ D' := fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2 hcS
  have hS'_sub : S' ⊆ V := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hvD).1, Subset.trans (Finset.erase_subset c S) hSt.1⟩
  have hS'_card : S'.card + 1 = s := by
    have hvOut : v ∉ S.erase c := fun h => hvNotS (Finset.mem_erase.mp h).2
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨c, hcS⟩
    rw [Finset.card_insert_of_notMem hvOut, Finset.card_erase_of_mem hcS, Nat.sub_add_cancel hpos]
    exact hSc
  have hS'_ind : IsIndep G S' := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact G.loopless.irrefl _ hxy
    · exact (Finset.mem_erase.mp hy').1 (isSoloAt_unique G hvsol (Finset.mem_erase.mp hy').2 hxy)
    · exact (Finset.mem_erase.mp hx').1 (isSoloAt_unique G hvsol (Finset.mem_erase.mp hx').2 hxy.symm)
    · exact hSt.2.2.1 x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hxy
  have hpartV : ∀ u ∈ V, u = c ∨ u ∈ S' ∨ u ∈ D' := fun u huV => by
    by_cases huc : u = c
    · exact Or.inl huc
    · by_cases huS : u ∈ S
      · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huc, huS⟩)))
      · by_cases huv : u = v
        · exact Or.inr (Or.inl (huv ▸ Finset.mem_insert_self v _))
        · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨huv, Finset.mem_sdiff.mpr ⟨huV, huS⟩⟩))
  have hdisj_S'D' : Disjoint S' D' := by
    rw [Finset.disjoint_left]; intro u huS' huD'
    have ⟨huv, huD⟩ := Finset.mem_erase.mp huD'
    rcases Finset.mem_insert.mp huS' with rfl | h'
    · exact huv rfl
    · exact (Finset.mem_sdiff.mp huD).2 (Finset.mem_erase.mp h').2
  have hw_no_S' : ∀ u ∈ S', ¬ G.Adj w u := fun u huS' hwu => by
    rcases Finset.mem_insert.mp huS' with rfl | h'
    · exact hna hwu.symm
    · exact (Finset.mem_erase.mp h').1 (isSoloAt_unique G hwsol (Finset.mem_erase.mp h').2 hwu)
  have hD'V : D' ⊆ V := fun _ hu => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hu).2).1
  have hother_ind (k : Fin m) : IsIndep G (colorClassOn D' f k) := by
    intro a ha b hb hab
    exact hf_equal.1 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hproper (d : Fin N → Fin (m + 1)) (hshort : IsIndep G (colorClassOn V d iS))
      (hrest : ∀ k, IsIndep G (colorClassOn V d (otherCols k))) : IsProperOn G V (m + 1) d := by
    apply proper_of_indep_classes
    intro col
    by_cases h : col = iS
    · rw [h]; exact hshort
    · obtain ⟨k, rfl⟩ := hoth_surj col h
      exact hrest k
  let placed (j : Fin m) := Function.update cBase c (otherCols j)
  have hshort (j : Fin m) : colorClassOn V (placed j) iS = S' := by
    ext u
    rw [colorClassOn, Finset.mem_filter]
    by_cases huc : u = c
    · subst u
      simp [placed, hoth_ne j, hcNotS']
    · rw [show placed j u = cBase u by simp only [placed, Function.update_of_ne huc]]
      by_cases hu : u ∈ S'
      · simp [cBase, hu, hS'_sub hu]
      · simp [cBase, hu, hoth_ne (f u)]
  have hother (j k : Fin m) : colorClassOn V (placed j) (otherCols k) =
      if k = j then insert c (colorClassOn D' f k) else colorClassOn D' f k := by
    ext u
    rw [colorClassOn, Finset.mem_filter]
    by_cases huc : u = c
    · subst u
      by_cases hkj : k = j
      · subst k
        simp [placed, hSt.1 hcS]
      · rw [ite_eq_right hkj]
        have hne : otherCols j ≠ otherCols k := fun h => hkj (hoth_inj h.symm)
        simp [placed, hne, colorClassOn, hcNotD']
    · have hmem : (u ∈ V ∧ placed j u = otherCols k) ↔ u ∈ colorClassOn D' f k := by
        rw [show placed j u = cBase u by simp only [placed, Function.update_of_ne huc], colorClassOn, Finset.mem_filter]
        constructor
        · rintro ⟨huV, heq⟩
          rcases hpartV u huV with h | huS | huD
          · exact absurd h huc
          · rw [show cBase u = iS by simp only [cBase, huS, ↓reduceIte]] at heq
            exact absurd heq.symm (hoth_ne k)
          · have hn : u ∉ S' := Finset.disjoint_right.mp hdisj_S'D' huD
            rw [show cBase u = otherCols (f u) by simp only [cBase, hn, ↓reduceIte]] at heq
            exact ⟨huD, hoth_inj heq⟩
        · rintro ⟨huD, hu⟩
          have hn : u ∉ S' := Finset.disjoint_right.mp hdisj_S'D' huD
          exact ⟨hD'V huD, by simp [cBase, hn, hu]⟩
      split_ifs
      · simp only [Finset.mem_insert, huc, false_or]
        exact hmem
      · exact hmem
  have hcNotClass (k : Fin m) : c ∉ colorClassOn D' f k :=
    fun h => hcNotD' (Finset.mem_filter.mp h).1
  unfold soloExit
  dsimp only
  cases hfind : (List.finRange m).find? (fun j => decide (∀ u ∈ D', f u = j → ¬ G.Adj c u)) with
  | some j =>
    have hfound := List.find?_some hfind
    have hno_cj : ∀ u ∈ D', f u = j → ¬ G.Adj c u := of_decide_eq_true hfound
    have hprop' : IsProperOn G V (m + 1) (placed j) := by
      apply hproper
      · rw [hshort]; exact hS'_ind
      · intro k
        rw [hother]
        split_ifs with hkj
        · subst k
          exact indep_insert_vertex (hother_ind j) (fun u hu =>
            hno_cj u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2)
        · exact hother_ind k
    refine ⟨placed j, rfl, Or.inr ⟨otherCols j, ?_, ?_⟩⟩
    · refine ⟨hprop', Ne.symm (hoth_ne j), by rw [hshort]; exact hS'_card, ?_, ?_⟩
      · rw [hother j j, ite_eq_left (rfl : j = j), Finset.card_insert_of_notMem (hcNotClass j), hf_card]
      · intro col hneS hneL
        obtain ⟨k, rfl⟩ := hoth_surj col hneS
        have hkj : k ≠ j := fun h => hneL (congrArg otherCols h)
        rw [hother j k, ite_eq_right hkj, hf_card]
    · have hacc := accessibleClasses_spec G V (m + 1) (placed j) iS
      have hwclass : w ∈ colorClassOn V (placed j) (otherCols (f w)) := by
        have hm : w ∈ colorClassOn D' f (f w) := Finset.mem_filter.mpr ⟨hwD', rfl⟩
        rw [hother]
        split_ifs
        · exact Finset.mem_insert_of_mem hm
        · exact hm
      have hwacc : otherCols (f w) ∈ accessibleClasses G V (m + 1) (placed j) iS := by
        by_contra hn
        obtain ⟨u, hu, hwu⟩ := hacc.2.1 _ hn iS hacc.1 w hwclass
        rw [hshort] at hu
        exact hw_no_S' u hu hwu
      exact Finset.one_lt_card.mpr ⟨otherCols (f w), hwacc, iS, hacc.1, hoth_ne (f w)⟩
  | none =>
    have hall_see : ∀ j : Fin m, ∃ u ∈ D', f u = j ∧ G.Adj c u := fun j => by
      by_contra hn
      exact List.find?_eq_none.mp hfind j (List.mem_finRange j)
        (decide_eq_true (fun u hu he hadj => hn ⟨u, hu, he, hadj⟩))
    have hc_only_w : ∀ u ∈ D', f u = f w → u ≠ w → ¬ G.Adj c u := by
      intro u huD' hfu huw hcu
      let A : Fin m → Finset (Fin N) := fun j => nbrsIn G (colorClassOn D' f j) c
      have hpw : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint A := fun j1 _ j2 _ hne => by
        rw [Function.onFun, Finset.disjoint_left]; intro z hz1 hz2
        have h1 := (Finset.mem_filter.mp ((mem_nbrsIn G).mp hz1).1).2
        have h2 := (Finset.mem_filter.mp ((mem_nbrsIn G).mp hz2).1).2
        exact hne (h1.symm.trans h2)
      have hsub : insert v (Finset.univ.biUnion A) ⊆ nbrsIn G V c := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp hvD).1, hvsol.2.1.symm⟩
        · obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hz'
          exact (mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp ((mem_nbrsIn G).mp hzj).1).1).2).1,
            ((mem_nbrsIn G).mp hzj).2⟩
      have hvNotU : v ∉ Finset.univ.biUnion A := fun hm => by
        obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hm
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp ((mem_nbrsIn G).mp hvj).1).1).1 rfl
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hvNotU, Finset.card_biUnion hpw] at hcard_le
      have hge1 : ∀ j : Fin m, 1 ≤ (A j).card := fun j => by
        obtain ⟨x, hxD', hfx, hcx⟩ := hall_see j
        exact Finset.card_pos.mpr ⟨x, (mem_nbrsIn G).mpr ⟨Finset.mem_filter.mpr ⟨hxD', hfx⟩, hcx⟩⟩
      have hge2 : 2 ≤ (A (f w)).card := by
        have hpair : ({w, u} : Finset (Fin N)) ⊆ A (f w) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (mem_nbrsIn G).mpr ⟨Finset.mem_filter.mpr ⟨hwD', rfl⟩, hwsol.2.1.symm⟩
          · rw [Finset.mem_singleton.mp hz']
            exact (mem_nbrsIn G).mpr ⟨Finset.mem_filter.mpr ⟨huD', hfu⟩, hcu⟩
        exact le_trans (by rw [Finset.card_pair huw.symm]) (Finset.card_le_card hpair)
      have hsum : m + 1 ≤ ∑ j : Fin m, (A j).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f w))]
        have hrest : m - 1 ≤ ∑ j ∈ Finset.univ.erase (f w), (A j).card := by
          calc m - 1 = ∑ _j ∈ Finset.univ.erase (f w), 1 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            _ ≤ ∑ j ∈ Finset.univ.erase (f w), (A j).card := Finset.sum_le_sum (fun j _ => hge1 j)
        omega
      have hdegc : (nbrsIn G V c).card ≤ m + 1 := hdeg
      omega
    let d := Function.update (placed (f w)) w iS
    have hclassS : colorClassOn V d iS = insert w S' := by
      rw [← hshort (f w)]
      ext u
      by_cases hu : u = w
      · subst u
        simp [colorClassOn, d, hD'V hwD']
      · simp only [colorClassOn, Finset.mem_filter, d, Function.update_of_ne hu,
          Finset.mem_insert, hu, false_or]
    have hclassK (k : Fin m) : colorClassOn V d (otherCols k) =
        (colorClassOn V (placed (f w)) (otherCols k)).erase w := by
      ext u
      by_cases hu : u = w
      · subst u
        simp [colorClassOn, d, Ne.symm (hoth_ne k)]
      · rw [Finset.mem_erase, and_iff_right hu]
        simp only [colorClassOn, Finset.mem_filter, d, Function.update_of_ne hu]
    have hwIn : w ∈ colorClassOn D' f (f w) := Finset.mem_filter.mpr ⟨hwD', rfl⟩
    have hwc : w ≠ c := fun h => hcNotD' (h ▸ hwD')
    have hchanged : colorClassOn V d (otherCols (f w)) =
        insert c ((colorClassOn D' f (f w)).erase w) := by
      rw [hclassK, hother, ite_eq_left (show f w = f w from rfl)]
      ext u
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases h : u = c
      · subst u; simp [Ne.symm hwc]
      · simp [h]
    have hunchanged (k : Fin m) (hk : k ≠ f w) :
        colorClassOn V d (otherCols k) = colorClassOn D' f k := by
      rw [hclassK, hother, ite_eq_right hk, Finset.erase_eq_of_notMem]
      exact fun hm => hk (Finset.mem_filter.mp hm).2.symm
    have hprop' : IsProperOn G V (m + 1) d := by
      apply hproper
      · rw [hclassS]
        exact indep_insert_vertex hS'_ind hw_no_S'
      · intro k
        by_cases hk : k = f w
        · subst k
          rw [hchanged]
          apply indep_insert_vertex
          · exact fun a ha b hb => hother_ind (f w) a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2
          · intro u hu
            obtain ⟨huw, huF⟩ := Finset.mem_erase.mp hu
            exact hc_only_w u (Finset.mem_filter.mp huF).1 (Finset.mem_filter.mp huF).2 huw
        · rw [hunchanged k hk]
          exact hother_ind k
    have hcard_all : ∀ col : Fin (m + 1), (colorClassOn V d col).card = s := fun col => by
      by_cases hciS : col = iS
      · rw [hciS, hclassS, Finset.card_insert_of_notMem (Finset.disjoint_right.mp hdisj_S'D' hwD')]
        exact hS'_card
      · obtain ⟨k, rfl⟩ := hoth_surj col hciS
        by_cases hk : k = f w
        · subst k
          rw [hchanged, Finset.card_insert_of_notMem (fun h => hcNotClass _ (Finset.mem_erase.mp h).2),
              Finset.card_erase_of_mem hwIn, hf_card, Nat.sub_add_cancel hs]
        · rw [hunchanged k hk, hf_card]
    exact ⟨d, rfl, Or.inl ⟨hprop', fun i j => (hcard_all i).trans (hcard_all j).symm⟩⟩

/-- Given `CleanState G V s S` and a valid clean pair `(v, w, c)`, invoke
`BicliqueTransfer.solveDisconnectedThree G ((V \ S).erase v)` and rebuild a 4-coloring `c'` on `V`
which is EITHER an equal 4-coloring (`IsEqualOn G V 4 c'`) OR a near 4-coloring
(`IsNearOn G V 4 c' s iS iL`) with at least 2 accessible classes (`2 ≤ (accessibleClasses G V 4 c' iS).card`)! -/
def repairOneAccessible (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) (iS : Fin 4) (v w c : Fin N) : Option (Fin N → Fin 4) :=
  let D' := (V \ S).erase v
  match (BicliqueTransfer.solveDisconnectedThree G D').1 with
  | none => none
  | some c3 => soloExit G V S iS v w c c3

set_option maxHeartbeats 2400000 in
/-- **Lemma 7.7 (`lem:one`)**: from any `CleanState G V s S` (`1 ≤ s`) and valid clean pair
`(v, w, c)`, `repairOneAccessible` ALWAYS succeeds and returns `c'` which is either an equal
4-coloring of `V` or a near 4-coloring of `V` with `iS` short, some `iL` large, and
`2 ≤ (accessibleClasses G V 4 c' iS).card`! -/
theorem repairOneAccessible_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S : Finset (Fin N)} {s : ℕ} {iS : Fin 4} {v w c : Fin N}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s)
    (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hDeg4 : ∀ u ∈ V, degIn G V u ≤ 4)
    (hSt : CleanState G V s S) (hPair : ValidCleanPair G V S v w c) :
    ∃ c' : Fin N → Fin 4,
      repairOneAccessible G V S iS v w c = some c' ∧
      (IsEqualOn G V 4 c' ∨
       ∃ iL : Fin 4,
         (IsProperOn G V 4 c' ∧ iS ≠ iL ∧
          (colorClassOn V c' iS).card + 1 = s ∧
          (colorClassOn V c' iL).card = s + 1 ∧
          ∀ k : Fin 4, k ≠ iS → k ≠ iL → (colorClassOn V c' k).card = s) ∧
         2 ≤ (accessibleClasses G V 4 c' iS).card) := by
  set D := V \ S
  set D' := D.erase v
  obtain ⟨hvD, hwD, hvw, hna, hvsol, hwsol, hK33cond⟩ := hPair
  have hDeg3 := cleanState_deg3 G hDeg4 hSt
  have hSc := hSt.2.1
  have hDcard : D.card = 3 * s + 1 := by
    unfold D
    rw [Finset.card_sdiff_of_subset hSt.1, hcard]
    omega
  have hD'card : D'.card = 3 * s := by
    have hv : v ∈ D := hvD
    rw [Finset.card_erase_of_mem hv, hDcard, Nat.add_sub_cancel]
  have hOreD' : HasOreOn G D' 6 := fun x hx y hy _ =>
    Nat.add_le_add
      (le_trans (degIn_mono G (Finset.erase_subset v D) x) (hDeg3 x (Finset.mem_erase.mp hx).2))
      (le_trans (degIn_mono G (Finset.erase_subset v D) y) (hDeg3 y (Finset.mem_erase.mp hy).2))
  have hK4D' : ∀ Q ⊆ D', Q.card = 4 → ¬ IsCliqueIn G Q := fun Q hQ =>
    hK4 Q (Subset.trans hQ (Subset.trans (Finset.erase_subset v D) Finset.sdiff_subset))
  -- Supply `hnonRigid` for `BicliqueTransfer.solveDisconnectedThree_succeeds_of_nonDivComp`:
  -- Either `D` has no `K_{3,3}` (so `D'` has no odd-shore biclique!) OR `v ∈ Q_0` gives a closed
  -- 5-vertex component `Q_0.erase v` in `D'` with `5 % 3 ≠ 0`!
  have hnonRigid : (∀ B ⊆ D', ¬ BicliqueTransfer.IsOddShoreBicliqueOn G 3 B) ∨
      ∃ C0 ⊆ D', (∀ x ∈ C0, ∀ y ∈ D', G.Adj x y → y ∈ C0) ∧ C0.card % 3 ≠ 0 := by
    rcases hK33cond with hnil | ⟨Q0, hQ0m, hvQ0⟩
    · left; intro B hBD' hbi
      have hBD : B ⊆ D := Subset.trans hBD' (Finset.erase_subset v D)
      have hK := (isK33_of_oddShoreBicliqueOn G hDeg3 hBD hbi).1
      have hBm := (k33Comps_spec G hDeg3).2.1 B hBD hK
      rw [hnil] at hBm; simp at hBm
    · right
      obtain ⟨_, hQ0D, hQ0K, hQ0cl⟩ := (k33Comps_spec G hDeg3).1 Q0 hQ0m
      refine ⟨Q0.erase v, Finset.erase_subset_erase v hQ0D, ?_, ?_⟩
      · intro x hx y hy hxy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
          hQ0cl x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy⟩
      · rw [Finset.card_erase_of_mem hvQ0, hQ0K.2.1]; decide
  obtain ⟨c3, hc3_eq, hc3_eqb⟩ :=
    BicliqueTransfer.solveDisconnectedThree_succeeds_of_nonDivComp G hOreD' hK4D' hnonRigid
  have hc3_equal : IsEqualOn G D' 3 c3 :=
    BicliqueTransfer.isEqualOn_of_isEquitableOn_dvd (by decide) (by rw [hD'card]; omega) hc3_eqb
  unfold repairOneAccessible
  dsimp only
  rw [hc3_eq]
  exact soloExit_spec G (by decide) hs hSt hvD hwD hvw hna hvsol hwsol
    (hDeg4 c (hSt.1 hvsol.1)) hD'card hc3_equal

/-! ### 3. Lemma 7.8 (`lem:two`): Two Accessible Classes (Triangle Deletion + `lem:solos`) -/

/-- State invariant for Lemma 7.8 (`lem:two`): local graph `H` on `X ∪ D` with `|X| = q`,
`|D| = 2q + 1`, nonempty `Marks ⊆ X`, local degree bounds, and bipartite `H[D]`. -/
def TwoAccState (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (X D Marks : Finset (Fin N)) (q : ℕ) : Prop :=
  Disjoint X D ∧ X.card = q ∧ D.card = 2 * q + 1 ∧ IsIndep H X ∧
  Marks ⊆ X ∧ Marks.Nonempty ∧
  (∀ x ∈ X \ Marks, degIn H D x ≤ 3) ∧
  (∀ x ∈ Marks, degIn H D x ≤ 4) ∧
  (∀ y ∈ D, degIn H X y + degIn H D y ≤ 3 ∧ degIn H D y ≤ 2) ∧
  (∃ P0 : Finset (Fin N), P0 ⊆ D ∧ IsIndep H P0 ∧ IsIndep H (D \ P0))

/-- Find a triangle `(c, v, w)` with `c ∈ X \ Marks`, `v, w ∈ D`, `H.Adj v w`, and `v, w` both
solo at `c` in `X`. -/
def findTwoAccTriangle (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (X D Marks : Finset (Fin N)) : Option (Fin N × Fin N × Fin N) :=
  ((X \ Marks).sort (· ≤ ·)).findSome? (fun c =>
    let sols := (D.filter (fun y => H.Adj y c ∧ degIn H X y = 1)).sort (· ≤ ·)
    sols.findSome? (fun v =>
      (sols.find? (fun w => decide (v ≠ w ∧ H.Adj v w))).map (fun w => (c, v, w))))

lemma findTwoAccTriangle_spec (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (X D Marks : Finset (Fin N)) :
    match findTwoAccTriangle H X D Marks with
    | some (c, v, w) =>
      c ∈ X \ Marks ∧ v ∈ D ∧ w ∈ D ∧ v ≠ w ∧ H.Adj v w ∧
      H.Adj v c ∧ degIn H X v = 1 ∧ H.Adj w c ∧ degIn H X w = 1
    | none =>
      ∀ c ∈ X \ Marks, ∀ v ∈ D, ∀ w ∈ D,
        H.Adj v c → degIn H X v = 1 → H.Adj w c → degIn H X w = 1 → ¬ H.Adj v w := by
  unfold findTwoAccTriangle
  cases hf : ((X \ Marks).sort (· ≤ ·)).findSome? (fun c =>
      let sols := (D.filter (fun y => H.Adj y c ∧ degIn H X y = 1)).sort (· ≤ ·)
      sols.findSome? (fun v =>
        (sols.find? (fun w => decide (v ≠ w ∧ H.Adj v w))).map (fun w => (c, v, w)))) with
  | some tup =>
    obtain ⟨c, v, w⟩ := tup
    obtain ⟨c', hc'm, hc'eq⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨v', hv'm, hv'eq⟩ := List.exists_of_findSome?_eq_some hc'eq
    cases hw : ((D.filter (fun y => H.Adj y c' ∧ degIn H X y = 1)).sort (· ≤ ·)).find?
        (fun w => decide (v' ≠ w ∧ H.Adj v' w)) with
    | none => rw [hw] at hv'eq; simp at hv'eq
    | some w' =>
      rw [hw] at hv'eq; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv'eq
      obtain ⟨hc, hv, hw'⟩ := hv'eq
      subst c' v' w'
      have hcM : c ∈ X \ Marks := (Finset.mem_sort (· ≤ ·)).mp hc'm
      have hvF := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hv'm)
      have hwF := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hw))
      have hfound := List.find?_some hw
      have hvw : v ≠ w ∧ H.Adj v w := of_decide_eq_true hfound
      exact ⟨hcM, hvF.1, hwF.1, hvw.1, hvw.2, hvF.2.1, hvF.2.2, hwF.2.1, hwF.2.2⟩
  | none =>
    intro c hcM v hvD w hwD hvc hv1 hwc hw1 hvw
    have hnone := List.findSome?_eq_none_iff.mp hf c ((Finset.mem_sort (· ≤ ·)).mpr hcM)
    have hvm : v ∈ (D.filter (fun y => H.Adj y c ∧ degIn H X y = 1)).sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hvD, hvc, hv1⟩)
    have hwm : w ∈ (D.filter (fun y => H.Adj y c ∧ degIn H X y = 1)).sort (· ≤ ·) :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hwD, hwc, hw1⟩)
    have hnone_v := List.findSome?_eq_none_iff.mp hnone v hvm
    cases hw : ((D.filter (fun y => H.Adj y c ∧ degIn H X y = 1)).sort (· ≤ ·)).find?
        (fun w => decide (v ≠ w ∧ H.Adj v w)) with
    | some _ => rw [hw] at hnone_v; simp at hnone_v
    | none =>
      have := List.find?_eq_none.mp hw w hwm
      simp [H.ne_of_adj hvw, hvw] at this

/-- Lift an equal 3-coloring `c3` of `U = (X' \ {m}) ∪ D'` to `U ∪ {c, v, w}` via `findDistinctReps`
on the 3-element available-color list family (`Fin 3 → Finset (Fin 3)`). -/
def liftTwoAccTriangle (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (U : Finset (Fin N)) (c v w : Fin N) (c3 : Fin N → Fin 3) : Fin N → Fin 3 :=
  let verts : Fin 3 → Fin N := ![c, v, w]
  let lists : Fin 3 → Finset (Fin 3) := fun i =>
    Finset.univ.filter (fun col => ∀ u ∈ U, H.Adj (verts i) u → c3 u ≠ col)
  match findDistinctReps lists with
  | some f =>
    Function.update (Function.update (Function.update c3 c (f 0)) v (f 1)) w (f 2)
  | none => c3

lemma liftTwoAccTriangle_spec (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    {U : Finset (Fin N)} {c v w : Fin N} {c3 : Fin N → Fin 3} {q : ℕ}
    (hcNot : c ∉ U) (hvNot : v ∉ U) (hwNot : w ∉ U)
    (hcv : c ≠ v) (hcw : c ≠ w) (hvw : v ≠ w)
    (hcDeg : degIn H U c ≤ 1) (hvDeg : degIn H U v ≤ 1) (hwDeg : degIn H U w ≤ 1)
    (hPortsDiff : ∀ pv ∈ nbrsIn H U v, ∀ pw ∈ nbrsIn H U w, c3 pv ≠ c3 pw)
    (hc3_eq : IsEqualOn H U 3 c3) (hc3_card : ∀ col : Fin 3, (colorClassOn U c3 col).card = q) :
    let U' := insert c (insert v (insert w U))
    let c' := liftTwoAccTriangle H U c v w c3
    IsEqualOn H U' 3 c' ∧ ∀ col : Fin 3, (colorClassOn U' c' col).card = q + 1 := by
  let verts : Fin 3 → Fin N := ![c, v, w]
  let lists : Fin 3 → Finset (Fin 3) := fun i =>
    Finset.univ.filter (fun col => ∀ u ∈ U, H.Adj (verts i) u → c3 u ≠ col)
  -- Each `lists i` has size `≥ 2` (forbidding at most 1 color from `Fin 3`), and `lists 1 ∪ lists 2 = univ`!
  have hlist_ge2 : ∀ i : Fin 3, 2 ≤ (lists i).card := fun i => by
    have hd1 : (nbrsIn H U (verts i)).card ≤ 1 := by
      fin_cases i; exact hcDeg; exact hvDeg; exact hwDeg
    by_cases hem : nbrsIn H U (verts i) = ∅
    · have hEq : lists i = Finset.univ := by
        ext col; simp only [lists, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro u hu hadj
        have hm : u ∈ nbrsIn H U (verts i) := (mem_nbrsIn H).mpr ⟨hu, hadj⟩
        rw [hem] at hm; simp at hm
      rw [hEq, Finset.card_univ, Fintype.card_fin]; decide
    · obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have hsub : (Finset.univ : Finset (Fin 3)).erase (c3 u0) ⊆ lists i := by
        intro col hcol
        have hne : col ≠ c3 u0 := (Finset.mem_erase.mp hcol).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ col, fun u hu hadj => ?_⟩
        have hu_eq : u = u0 := Finset.card_le_one.mp hd1 u ((mem_nbrsIn H).mpr ⟨hu, hadj⟩) u0 hu0
        subst hu_eq; exact hne.symm
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
      exact hle
  have h12_univ : lists 1 ∪ lists 2 = Finset.univ := by
    ext col; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_contra hnot; push Not at hnot
    simp only [lists, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, Classical.not_not] at hnot
    obtain ⟨⟨pv, hpvU, hpvA, hpvC⟩, ⟨pw, hpwU, hpwA, hpwC⟩⟩ := hnot
    exact hPortsDiff pv ((mem_nbrsIn H).mpr ⟨hpvU, hpvA⟩) pw ((mem_nbrsIn H).mpr ⟨hpwU, hpwA⟩)
      (hpvC.trans hpwC.symm)
  -- Hall's condition holds for `lists : Fin 3 → Finset (Fin 3)`!
  have hHall : ∀ S : Finset (Fin 3), S.card ≤ (S.biUnion lists).card := by
    intro S
    by_cases h0 : S.card = 0
    · omega
    · by_cases h3 : S.card = 3
      · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact h3)
        have hbu : S.biUnion lists = Finset.univ := by
          rw [hSu]; ext col; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          have hmem : col ∈ lists 1 ∪ lists 2 := by rw [h12_univ]; exact Finset.mem_univ col
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact ⟨1, h1⟩
          · exact ⟨2, h2⟩
        rw [hbu, Finset.card_univ, Fintype.card_fin]; omega
      · have hle2 : S.card ≤ 2 := by
          have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
        obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hle := Finset.card_le_card (Finset.subset_biUnion_of_mem lists hiS)
        have := hlist_ge2 i; omega
  obtain ⟨f, hres, hf_inj, hf_mem⟩ := (findDistinctReps_spec lists).2 hHall
  unfold liftTwoAccTriangle
  dsimp only
  rw [hres]
  set U' := insert c (insert v (insert w U))
  set c' := Function.update (Function.update (Function.update c3 c (f 0)) v (f 1)) w (f 2)
  have hf01 : f 0 ≠ f 1 := fun h => by have := hf_inj h; simp at this
  have hf02 : f 0 ≠ f 2 := fun h => by have := hf_inj h; simp at this
  have hf12 : f 1 ≠ f 2 := fun h => by have := hf_inj h; simp at this
  have hc'_c : c' c = f 0 := by simp [c', Function.update_of_ne hcv, Function.update_of_ne hcw]
  have hc'_v : c' v = f 1 := by simp [c', Function.update_of_ne hvw]
  have hc'_w : c' w = f 2 := by simp [c']
  have hc'_U : ∀ u ∈ U, c' u = c3 u := fun u hu => by
    have h1 : u ≠ w := fun h => hwNot (h ▸ hu)
    have h2 : u ≠ v := fun h => hvNot (h ▸ hu)
    have h3 : u ≠ c := fun h => hcNot (h ▸ hu)
    simp [c', Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  have hprop' : IsProperOn H U' 3 c' := by
    intro x hx y hy hxy hceq
    rcases Finset.mem_insert.mp hx with rfl | hx1 <;> rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact H.loopless.irrefl _ hxy
    · rcases Finset.mem_insert.mp hy1 with rfl | hy2
      · rw [hc'_c, hc'_v] at hceq; exact hf01 hceq
      · rcases Finset.mem_insert.mp hy2 with rfl | hyU
        · rw [hc'_c, hc'_w] at hceq; exact hf02 hceq
        · rw [hc'_c, hc'_U y hyU] at hceq
          exact (Finset.mem_filter.mp (hf_mem 0)).2 y hyU hxy hceq.symm
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · rw [hc'_v, hc'_c] at hceq; exact hf01 hceq.symm
      · rcases Finset.mem_insert.mp hx2 with rfl | hxU
        · rw [hc'_w, hc'_c] at hceq; exact hf02 hceq.symm
        · rw [hc'_U x hxU, hc'_c] at hceq
          exact (Finset.mem_filter.mp (hf_mem 0)).2 x hxU hxy.symm hceq
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2 <;> rcases Finset.mem_insert.mp hy1 with rfl | hy2
      · exact H.loopless.irrefl _ hxy
      · rcases Finset.mem_insert.mp hy2 with rfl | hyU
        · rw [hc'_v, hc'_w] at hceq; exact hf12 hceq
        · rw [hc'_v, hc'_U y hyU] at hceq
          exact (Finset.mem_filter.mp (hf_mem 1)).2 y hyU hxy hceq.symm
      · rcases Finset.mem_insert.mp hx2 with rfl | hxU
        · rw [hc'_w, hc'_v] at hceq; exact hf12 hceq.symm
        · rw [hc'_U x hxU, hc'_v] at hceq
          exact (Finset.mem_filter.mp (hf_mem 1)).2 x hxU hxy.symm hceq
      · rcases Finset.mem_insert.mp hx2 with rfl | hxU <;> rcases Finset.mem_insert.mp hy2 with rfl | hyU
        · exact H.loopless.irrefl _ hxy
        · rw [hc'_w, hc'_U y hyU] at hceq
          exact (Finset.mem_filter.mp (hf_mem 2)).2 y hyU hxy hceq.symm
        · rw [hc'_U x hxU, hc'_w] at hceq
          exact (Finset.mem_filter.mp (hf_mem 2)).2 x hxU hxy.symm hceq
        · rw [hc'_U x hxU, hc'_U y hyU] at hceq
          exact hc3_eq.1 x hxU y hyU hxy hceq
  -- Since `f : Fin 3 → Fin 3` is injective, `f` is surjective, so EVERY color `col : Fin 3` receives
  -- exactly ONE of `{c, v, w}`!
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  have hcard' : ∀ col : Fin 3, (colorClassOn U' c' col).card = q + 1 := fun col => by
    obtain ⟨idx, hidx⟩ := hf_surj col
    have hEq : colorClassOn U' c' col = insert (verts idx) (colorClassOn U c3 col) := by
      apply Finset.ext; intro u; simp only [colorClassOn, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨huU', hcu⟩
        rcases Finset.mem_insert.mp huU' with rfl | hu1
        · left; rw [hc'_c] at hcu
          have h0 : idx = 0 := hf_inj (hidx.trans hcu.symm); subst h0; rfl
        · rcases Finset.mem_insert.mp hu1 with rfl | hu2
          · left; rw [hc'_v] at hcu
            have h1 : idx = 1 := hf_inj (hidx.trans hcu.symm); subst h1; rfl
          · rcases Finset.mem_insert.mp hu2 with rfl | huU
            · left; rw [hc'_w] at hcu
              have h2 : idx = 2 := hf_inj (hidx.trans hcu.symm); subst h2; rfl
            · right; exact ⟨huU, (hc'_U u huU).symm.trans hcu⟩
      · rintro (rfl | ⟨huU, hcu⟩)
        · fin_cases idx
          · exact ⟨Finset.mem_insert_self c _, hc'_c.trans hidx⟩
          · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v _), hc'_v.trans hidx⟩
          · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self w _)), hc'_w.trans hidx⟩
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)), (hc'_U u huU).trans hcu⟩
    have hnot : verts idx ∉ colorClassOn U c3 col := fun hm => by
      have hU := (Finset.mem_filter.mp hm).1
      fin_cases idx; exact hcNot hU; exact hvNot hU; exact hwNot hU
    rw [hEq, Finset.card_insert_of_notMem hnot, hc3_card col]
  exact ⟨⟨hprop', fun i j => (hcard' i).trans (hcard' j).symm⟩, hcard'⟩

/-- Recursive solver for Lemma 7.8 (`lem:two`): returns `some (m, c3)` where `m ∈ Marks` and
`c3` is an equal 3-coloring of `(X.erase m) ∪ D` in `H`! -/
def solveTwoAccLoop :
    ℕ → ∀ (H : SimpleGraph (Fin N)) [DecidableRel H.Adj],
      Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → ℕ → Option (Fin N × (Fin N → Fin 3))
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, H, _, X, D, Marks, q =>
    -- Case A: payer `y ∈ D` misses `X` (`degIn H X y = 0`)!
    match (D.filter (fun y => degIn H X y = 0)).sort (· ≤ ·) with
    | y :: _ =>
      match Marks.sort (· ≤ ·) with
      | m :: _ =>
        match orientTwoColor H (D.erase y) q with
        | some P => some (m, colorOfThreeSets (insert y (X.erase m)) P)
        | none => none
      | [] => none
    | [] =>
      -- Case B: payer `y ∈ D` is solo at a mark `m ∈ Marks`!
      match (Marks.sort (· ≤ ·)).findSome? (fun m =>
          ((D.filter (fun y => H.Adj y m ∧ degIn H X y = 1)).sort (· ≤ ·)).head?.map (fun y => (m, y))) with
      | some (m, y) =>
        match orientTwoColor H (D.erase y) q with
        | some P => some (m, colorOfThreeSets (insert y (X.erase m)) P)
        | none => none
      | none =>
        -- Case C: triangle `(c, v, w)` with `c ∈ X \ Marks`, `v, w ∈ D` adjacent solos at `c`!
        match findTwoAccTriangle H X D Marks with
        | some (c, v, w) =>
          let X' := X.erase c
          let D' := (D.erase v).erase w
          let pvOpt := (nbrsIn H D' v).sort (· ≤ ·) |>.head?
          let pwOpt := (nbrsIn H D' w).sort (· ≤ ·) |>.head?
          match pvOpt, pwOpt with
          | some pv, some pw =>
            let H' := addEdge H pv pw
            match solveTwoAccLoop fuel H' X' D' Marks (q - 1) with
            | some (m, c3) => some (m, liftTwoAccTriangle H (X'.erase m ∪ D') c v w c3)
            | none => none
          | _, _ =>
            match solveTwoAccLoop fuel H X' D' Marks (q - 1) with
            | some (m, c3) => some (m, liftTwoAccTriangle H (X'.erase m ∪ D') c v w c3)
            | none => none
        | none =>
          -- Case D: discharging guarantees an unmarked `c ∈ X \ Marks` with `2` or `3` independent solos,
          -- and `lem_solos` guarantees a pair `(v, w)` whose `orientTwoColor` succeeds!
          match Marks.sort (· ≤ ·) with
          | m :: _ =>
            ((X \ Marks).sort (· ≤ ·)).findSome? (fun c =>
              let sols := (D.filter (fun y => H.Adj y c ∧ degIn H X y = 1)).sort (· ≤ ·)
              sols.findSome? (fun v =>
                sols.findSome? (fun w =>
                  if v ≠ w then
                    match orientTwoColor H (insert c ((D.erase v).erase w)) q with
                    | some P => some (m, colorOfThreeSets (insert v (insert w ((X.erase m).erase c))) P)
                    | none => none
                  else none)))
          | [] => none

set_option maxHeartbeats 6000000 in
/-- **Lemma 7.8 (`lem:two`)**: for any `TwoAccState H X D Marks q` with `q ≤ fuel`,
`solveTwoAccLoop fuel H X D Marks q` returns `some (m, c3)` with `m ∈ Marks`, `IsEqualOn H (X.erase m ∪ D) 3 c3`,
and every color class of size `q`! -/
theorem solveTwoAccLoop_spec :
    ∀ (fuel : ℕ) (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
      (X D Marks : Finset (Fin N)) (q : ℕ),
      q ≤ fuel → TwoAccState H X D Marks q →
      ∃ m c3, solveTwoAccLoop fuel H X D Marks q = some (m, c3) ∧
        m ∈ Marks ∧ IsEqualOn H (X.erase m ∪ D) 3 c3 ∧
        ∀ col : Fin 3, (colorClassOn (X.erase m ∪ D) c3 col).card = q := by
  intro fuel
  induction fuel with
  | zero =>
    intro H _ X D Marks q hle hSt
    obtain ⟨_, hXc, _, _, hMX, ⟨m, hm⟩, _⟩ := hSt
    have := Finset.card_pos.mpr ⟨m, hMX hm⟩; omega
  | succ fuel ih =>
    intro H _ X D Marks q hle hSt
    obtain ⟨hXD, hXc, hDc, hXi, hMX, hMne, hUnm3, hMk4, hDdeg, ⟨P0, hP0D, hP0i, hP0ci⟩⟩ := hSt
    have hq1 : 1 ≤ q := by
      obtain ⟨m, hm⟩ := hMne
      have := Finset.card_pos.mpr ⟨m, hMX hm⟩; omega
    -- Helper: coloring `(insert y (X.erase m), P, D.erase y \ P)` when `y ∈ D`, `m ∈ Marks`,
    -- `y` has no neighbor in `X.erase m`, and `P ⊆ D.erase y` is a balanced bipartition!
    have hbal_case : ∀ (m y : Fin N), m ∈ Marks → y ∈ D →
        (∀ x ∈ X.erase m, ¬ H.Adj y x) →
        ∃ P, orientTwoColor H (D.erase y) q = some P ∧
          IsEqualOn H (X.erase m ∪ D) 3 (colorOfThreeSets (insert y (X.erase m)) P) ∧
          ∀ col : Fin 3, (colorClassOn (X.erase m ∪ D) (colorOfThreeSets (insert y (X.erase m)) P) col).card = q := by
      intro m y hmM hyD hyNoX
      have hDy_card : (D.erase y).card = 2 * q := by rw [Finset.card_erase_of_mem hyD]; omega
      have hDy_bip : ∃ P0' : Finset (Fin N), P0' ⊆ D.erase y ∧ IsIndep H P0' ∧ IsIndep H ((D.erase y) \ P0') := by
        refine ⟨P0.erase y, Finset.erase_subset_erase y hP0D,
          fun a ha b hb => hP0i a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2,
          fun a ha b hb => ?_⟩
        have ha' : a ∈ D \ P0 := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).2,
          fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).1, h⟩)⟩
        have hb' : b ∈ D \ P0 := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).2,
          fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1, h⟩)⟩
        exact hP0ci a ha' b hb'
      have hDy_deg2 : ∀ z ∈ D.erase y, degIn H (D.erase y) z ≤ 2 := fun z hz =>
        le_trans (degIn_mono H (Finset.erase_subset y D) z) (hDdeg z (Finset.mem_erase.mp hz).2).2
      have hexP := deg2_bipartite_balanced H hDy_card hDy_bip hDy_deg2
      have hor := orientTwoColor_spec H (D.erase y) q
      cases hres : orientTwoColor H (D.erase y) q with
      | none => rw [hres] at hor; exact absurd hexP hor
      | some P =>
        rw [hres] at hor
        obtain ⟨hPDy, hPq, hPi, hPci⟩ := hor
        set A := insert y (X.erase m)
        set B := P
        set C := (D.erase y) \ P
        have hcov : A ∪ B ∪ C = X.erase m ∪ D := by
          ext z; simp only [A, B, C, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro (((rfl | ⟨hzm, hzX⟩) | hzP) | ⟨⟨_, hzD⟩, _⟩)
            · exact Or.inr hyD
            · exact Or.inl ⟨hzm, hzX⟩
            · exact Or.inr (Finset.mem_erase.mp (hPDy hzP)).2
            · exact Or.inr hzD
          · rintro (⟨hzm, hzX⟩ | hzD)
            · exact Or.inl (Or.inl (Or.inr ⟨hzm, hzX⟩))
            · by_cases hzy : z = y
              · exact Or.inl (Or.inl (Or.inl hzy))
              · by_cases hzP : z ∈ P
                · exact Or.inl (Or.inr hzP)
                · exact Or.inr ⟨⟨hzy, hzD⟩, hzP⟩
        have hAB : Disjoint A B := by
          rw [Finset.disjoint_left]; intro z hzA hzP
          rcases Finset.mem_insert.mp hzA with rfl | hzX
          · exact (Finset.mem_erase.mp (hPDy hzP)).1 rfl
          · exact Finset.disjoint_left.mp hXD (Finset.mem_erase.mp hzX).2 (Finset.mem_erase.mp (hPDy hzP)).2
        have hAC : Disjoint A C := by
          rw [Finset.disjoint_left]; intro z hzA hzC
          rcases Finset.mem_insert.mp hzA with rfl | hzX
          · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzC).1).1 rfl
          · exact Finset.disjoint_left.mp hXD (Finset.mem_erase.mp hzX).2 (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzC).1).2
        have hBC : Disjoint B C := Finset.disjoint_sdiff
        have hAc : A.card = q := by
          rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hXD (Finset.mem_erase.mp h).2 hyD),
              Finset.card_erase_of_mem (hMX hmM)]; omega
        have hCc : C.card = q := by
          rw [Finset.card_sdiff_of_subset hPDy, hDy_card, hPq]; omega
        have hAi : IsIndep H A := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haX <;> rcases Finset.mem_insert.mp hb with rfl | hbX
          · exact H.loopless.irrefl _ hab
          · exact hyNoX b hbX hab
          · exact hyNoX a haX hab.symm
          · exact hXi a (Finset.mem_erase.mp haX).2 b (Finset.mem_erase.mp hbX).2 hab
        have heq := colorOfThreeSets_spec H hcov hAB hAC hBC hAc hPq hCc hAi hPi hPci
        have hcardU : (X.erase m ∪ D).card = 3 * q := by
          rw [Finset.card_union_of_disjoint (Disjoint.mono (Finset.erase_subset m X) Subset.rfl hXD),
              Finset.card_erase_of_mem (hMX hmM), hXc, hDc]; omega
        exact ⟨P, rfl, heq, equalOn_class_card (by decide) hcardU heq⟩
    dsimp only [solveTwoAccLoop]
    cases hA : (D.filter (fun y => degIn H X y = 0)).sort (· ≤ ·) with
    | cons y _ =>
      have hyF_mem : y ∈ D.filter (fun y => degIn H X y = 0) :=
        (Finset.mem_sort (· ≤ ·)).mp (by rw [hA]; exact List.mem_cons_self)
      have hyF := Finset.mem_filter.mp hyF_mem
      have hMsort_ne : Marks.sort (· ≤ ·) ≠ [] := by
        intro hem; obtain ⟨m0, hm0⟩ := hMne
        have hm := (Finset.mem_sort (· ≤ ·)).mpr hm0; rw [hem] at hm; simp at hm
      cases hMs : Marks.sort (· ≤ ·) with
      | nil => exact absurd hMs hMsort_ne
      | cons m _ =>
        have hmM : m ∈ Marks := (Finset.mem_sort (· ≤ ·)).mp (by rw [hMs]; exact List.mem_cons_self)
        have hyNoX : ∀ x ∈ X.erase m, ¬ H.Adj y x := fun x hx hyx => by
          have hpos : 0 < degIn H X y := Finset.card_pos.mpr ⟨x, (mem_nbrsIn H).mpr ⟨(Finset.mem_erase.mp hx).2, hyx⟩⟩
          omega
        obtain ⟨P, hPeq, heq, hcards⟩ := hbal_case m y hmM hyF.1 hyNoX
        dsimp only
        rw [hPeq]
        exact ⟨m, colorOfThreeSets (insert y (X.erase m)) P, rfl, hmM, heq, hcards⟩
    | nil =>
      -- Every `y ∈ D` has `1 ≤ degIn H X y`!
      have hD_ge1 : ∀ y ∈ D, 1 ≤ degIn H X y := fun y hy => by
        by_contra h0; have hd0 : degIn H X y = 0 := by omega
        have hm : y ∈ (D.filter (fun y => degIn H X y = 0)).sort (· ≤ ·) :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hy, hd0⟩)
        rw [hA] at hm; simp at hm
      dsimp only
      cases hB : (Marks.sort (· ≤ ·)).findSome? (fun m =>
          ((D.filter (fun y => H.Adj y m ∧ degIn H X y = 1)).sort (· ≤ ·)).head?.map (fun y => (m, y))) with
      | some my =>
        obtain ⟨m, y⟩ := my
        obtain ⟨m', hm'm, hm'eq⟩ := List.exists_of_findSome?_eq_some hB
        cases hyL : (D.filter (fun y => H.Adj y m' ∧ degIn H X y = 1)).sort (· ≤ ·) with
        | nil => rw [hyL] at hm'eq; simp at hm'eq
        | cons y' _ =>
          rw [hyL] at hm'eq; simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm'eq
          obtain ⟨hm, hy⟩ := hm'eq
          subst m' y'
          have hmM : m ∈ Marks := (Finset.mem_sort (· ≤ ·)).mp hm'm
          have hyF_mem : y ∈ D.filter (fun y => H.Adj y m ∧ degIn H X y = 1) :=
            (Finset.mem_sort (· ≤ ·)).mp (by rw [hyL]; exact List.mem_cons_self)
          have hyF := Finset.mem_filter.mp hyF_mem
          have hyNoX : ∀ x ∈ X.erase m, ¬ H.Adj y x := fun x hx hyx => by
            have ⟨hxm, hxX⟩ := Finset.mem_erase.mp hx
            have hle1 : (nbrsIn H X y).card ≤ 1 := le_of_eq hyF.2.2
            exact hxm (Finset.card_le_one.mp hle1 x ((mem_nbrsIn H).mpr ⟨hxX, hyx⟩) m ((mem_nbrsIn H).mpr ⟨hMX hmM, hyF.2.1⟩))
          obtain ⟨P, hPeq, heq, hcards⟩ := hbal_case m y hmM hyF.1 hyNoX
          dsimp only
          rw [hPeq]
          exact ⟨m, colorOfThreeSets (insert y (X.erase m)) P, rfl, hmM, heq, hcards⟩
      | none =>
        -- No mark `m ∈ Marks` has a solo in `D`!
        have hNoMarkSolo : ∀ m ∈ Marks, ∀ y ∈ D, H.Adj y m → degIn H X y ≠ 1 := fun m hm y hy hym hd1 => by
          have hnone := List.findSome?_eq_none_iff.mp hB m ((Finset.mem_sort (· ≤ ·)).mpr hm)
          cases hyL : (D.filter (fun y => H.Adj y m ∧ degIn H X y = 1)).sort (· ≤ ·) with
          | cons _ _ => rw [hyL] at hnone; simp at hnone
          | nil =>
            have hm' : y ∈ (D.filter (fun y => H.Adj y m ∧ degIn H X y = 1)).sort (· ≤ ·) :=
              (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hy, hym, hd1⟩)
            rw [hyL] at hm'; simp at hm'
        dsimp only
        have htri := findTwoAccTriangle_spec H X D Marks
        cases hC : findTwoAccTriangle H X D Marks with
        | some cvw =>
          obtain ⟨c, v, w⟩ := cvw
          rw [hC] at htri
          obtain ⟨hcXM, hvD, hwD, hvw, hvwA, hvcA, hv1, hwcA, hw1⟩ := htri
          have ⟨hcX, hcNotM⟩ := Finset.mem_sdiff.mp hcXM
          set X' := X.erase c
          set D' := (D.erase v).erase w
          have hX'D' : Disjoint X' D' := Disjoint.mono (Finset.erase_subset c X) (Subset.trans (Finset.erase_subset w _) (Finset.erase_subset v D)) hXD
          have hMsubX' : Marks ⊆ X' := fun m hm => Finset.mem_erase.mpr ⟨fun h => hcNotM (h ▸ hm), hMX hm⟩
          have hq2 : 2 ≤ q := by
            obtain ⟨m0, hm0⟩ := hMne
            have hne : m0 ≠ c := fun h => hcNotM (h ▸ hm0)
            have hsub : ({m0, c} : Finset (Fin N)) ⊆ X := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | h; exact hMX hm0; rw [Finset.mem_singleton.mp h]; exact hcX
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne, hXc] at this; omega
          have hX'c : X'.card = q - 1 := by rw [Finset.card_erase_of_mem hcX, hXc]
          have hD'c : D'.card = 2 * (q - 1) + 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, hwD⟩), Finset.card_erase_of_mem hvD, hDc]; omega
          have hD'_sub : D' ⊆ D := Subset.trans (Finset.erase_subset w _) (Finset.erase_subset v D)
          -- Local degree of `c, v, w` into `X' ∪ D'` is `≤ 1`!
          have hcv_ne : c ≠ v := fun h => Finset.disjoint_left.mp hXD hcX (h ▸ hvD)
          have hcw_ne : c ≠ w := fun h => Finset.disjoint_left.mp hXD hcX (h ▸ hwD)
          have hc_deg1 : degIn H (X' ∪ D') c ≤ 1 := by
            have hsub : insert v (insert w (nbrsIn H D' c)) ⊆ nbrsIn H D c := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
              · exact (mem_nbrsIn H).mpr ⟨hvD, hvcA.symm⟩
              · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                · exact (mem_nbrsIn H).mpr ⟨hwD, hwcA.symm⟩
                · exact (mem_nbrsIn H).mpr ⟨hD'_sub ((mem_nbrsIn H).mp hz2).1, ((mem_nbrsIn H).mp hz2).2⟩
            have hvNot : v ∉ insert w (nbrsIn H D' c) := fun h => by
              rcases Finset.mem_insert.mp h with h1 | h2
              · exact hvw h1
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp ((mem_nbrsIn H).mp h2).1).2).1 rfl
            have hwNot : w ∉ nbrsIn H D' c := fun h => (Finset.mem_erase.mp ((mem_nbrsIn H).mp h).1).1 rfl
            have hle_c := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hvNot, Finset.card_insert_of_notMem hwNot] at hle_c
            have h3 := hUnm3 c hcXM
            have hEq : nbrsIn H (X' ∪ D') c = nbrsIn H D' c := by
              ext z; simp only [mem_nbrsIn, Finset.mem_union]
              constructor
              · rintro ⟨hzX | hzD, hcz⟩
                · exact absurd hcz (hXi c hcX z (Finset.mem_erase.mp hzX).2)
                · exact ⟨hzD, hcz⟩
              · rintro ⟨hzD, hcz⟩; exact ⟨Or.inr hzD, hcz⟩
            unfold degIn at h3 ⊢; rw [hEq]; omega
          have hv_deg1 : degIn H (X' ∪ D') v ≤ 1 ∧ nbrsIn H (X' ∪ D') v = nbrsIn H D' v := by
            have hEq : nbrsIn H (X' ∪ D') v = nbrsIn H D' v := by
              ext z; simp only [mem_nbrsIn, Finset.mem_union]
              constructor
              · rintro ⟨hzX | hzD, hvz⟩
                · have ⟨hzc, hzX'⟩ := Finset.mem_erase.mp hzX
                  have hle1 : (nbrsIn H X v).card ≤ 1 := by unfold degIn at hv1; omega
                  exact absurd (Finset.card_le_one.mp hle1 z ((mem_nbrsIn H).mpr ⟨hzX', hvz⟩) c ((mem_nbrsIn H).mpr ⟨hcX, hvcA⟩)) hzc
                · exact ⟨hzD, hvz⟩
              · rintro ⟨hzD, hvz⟩; exact ⟨Or.inr hzD, hvz⟩
            have hsub : insert w (nbrsIn H D' v) ⊆ nbrsIn H D v := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact (mem_nbrsIn H).mpr ⟨hwD, hvwA⟩
              · exact (mem_nbrsIn H).mpr ⟨hD'_sub ((mem_nbrsIn H).mp hz').1, ((mem_nbrsIn H).mp hz').2⟩
            have hwNot : w ∉ nbrsIn H D' v := fun h => (Finset.mem_erase.mp ((mem_nbrsIn H).mp h).1).1 rfl
            have hle_v := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hwNot] at hle_v
            have h2 := (hDdeg v hvD).2
            refine ⟨?_, hEq⟩
            unfold degIn at h2 ⊢
            rw [hEq]
            omega
          have hw_deg1 : degIn H (X' ∪ D') w ≤ 1 ∧ nbrsIn H (X' ∪ D') w = nbrsIn H D' w := by
            have hEq : nbrsIn H (X' ∪ D') w = nbrsIn H D' w := by
              ext z; simp only [mem_nbrsIn, Finset.mem_union]
              constructor
              · rintro ⟨hzX | hzD, hwz⟩
                · have ⟨hzc, hzX'⟩ := Finset.mem_erase.mp hzX
                  have hle1 : (nbrsIn H X w).card ≤ 1 := by unfold degIn at hw1; omega
                  exact absurd (Finset.card_le_one.mp hle1 z ((mem_nbrsIn H).mpr ⟨hzX', hwz⟩) c ((mem_nbrsIn H).mpr ⟨hcX, hwcA⟩)) hzc
                · exact ⟨hzD, hwz⟩
              · rintro ⟨hzD, hwz⟩; exact ⟨Or.inr hzD, hwz⟩
            have hsub : insert v (nbrsIn H D' w) ⊆ nbrsIn H D w := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact (mem_nbrsIn H).mpr ⟨hvD, hvwA.symm⟩
              · exact (mem_nbrsIn H).mpr ⟨hD'_sub ((mem_nbrsIn H).mp hz').1, ((mem_nbrsIn H).mp hz').2⟩
            have hvNot : v ∉ nbrsIn H D' w := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ((mem_nbrsIn H).mp h).1).2).1 rfl
            have hle_w := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hvNot] at hle_w
            have h2 := (hDdeg w hwD).2
            refine ⟨?_, hEq⟩
            unfold degIn at h2 ⊢
            rw [hEq]
            omega
          -- Helper to lift from `H'` (where `H ≤ H'` on `X' ∪ D'`) back to `H`!
          have hlift_from : ∀ (H' : SimpleGraph (Fin N)) [DecidableRel H'.Adj],
              (∀ a b, H.Adj a b → H'.Adj a b) →
              TwoAccState H' X' D' Marks (q - 1) →
              (∀ pv ∈ nbrsIn H D' v, ∀ pw ∈ nbrsIn H D' w, H'.Adj pv pw) →
              ∃ m c3, solveTwoAccLoop fuel H' X' D' Marks (q - 1) = some (m, c3) ∧
                m ∈ Marks ∧
                IsEqualOn H (X.erase m ∪ D) 3 (liftTwoAccTriangle H (X'.erase m ∪ D') c v w c3) ∧
                ∀ col : Fin 3, (colorClassOn (X.erase m ∪ D) (liftTwoAccTriangle H (X'.erase m ∪ D') c v w c3) col).card = q := by
            intro H' _ hleG hSt' hPortsAdj
            obtain ⟨m, c3, hrec, hmM, hc3_eq', hc3_cards⟩ := ih H' X' D' Marks (q - 1) (by omega) hSt'
            have hc3_eq : IsEqualOn H (X'.erase m ∪ D') 3 c3 :=
              ⟨fun a ha b hb hab => hc3_eq'.1 a ha b hb (hleG a b hab), hc3_eq'.2⟩
            have hU_eq : insert c (insert v (insert w (X'.erase m ∪ D'))) = X.erase m ∪ D := by
              have hcm : c ≠ m := fun h => hcNotM (h ▸ hmM)
              ext z; simp only [X', D', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hzm, _, hzX⟩ | ⟨_, _, hzD⟩)
                · exact Or.inl ⟨hcm, hcX⟩
                · exact Or.inr hvD
                · exact Or.inr hwD
                · exact Or.inl ⟨hzm, hzX⟩
                · exact Or.inr hzD
              · rintro (⟨hzm, hzX⟩ | hzD)
                · by_cases hzc : z = c
                  · exact Or.inl hzc
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hzm, hzc, hzX⟩)))
                · by_cases hzv : z = v
                  · exact Or.inr (Or.inl hzv)
                  · by_cases hzw : z = w
                    · exact Or.inr (Or.inr (Or.inl hzw))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hzw, hzv, hzD⟩)))
            have hUsub : X'.erase m ∪ D' ⊆ X' ∪ D' := Finset.union_subset_union (Finset.erase_subset m X') Subset.rfl
            have hPortsDiff : ∀ pv ∈ nbrsIn H (X'.erase m ∪ D') v, ∀ pw ∈ nbrsIn H (X'.erase m ∪ D') w, c3 pv ≠ c3 pw := by
              intro pv hpv pw hpw
              have hpvD' : pv ∈ nbrsIn H D' v := by
                rw [← hv_deg1.2]
                exact (mem_nbrsIn H).mpr ⟨hUsub ((mem_nbrsIn H).mp hpv).1, ((mem_nbrsIn H).mp hpv).2⟩
              have hpwD' : pw ∈ nbrsIn H D' w := by
                rw [← hw_deg1.2]
                exact (mem_nbrsIn H).mpr ⟨hUsub ((mem_nbrsIn H).mp hpw).1, ((mem_nbrsIn H).mp hpw).2⟩
              exact hc3_eq'.1 pv (Finset.mem_union_right _ ((mem_nbrsIn H).mp hpvD').1)
                pw (Finset.mem_union_right _ ((mem_nbrsIn H).mp hpwD').1) (hPortsAdj pv hpvD' pw hpwD')
            have hlift := liftTwoAccTriangle_spec H
              (U := X'.erase m ∪ D') (c := c) (v := v) (w := w) (c3 := c3) (q := q - 1)
              (fun h => by
                rcases Finset.mem_union.mp h with hx | hd
                · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 rfl
                · exact Finset.disjoint_left.mp hXD hcX (hD'_sub hd))
              (fun h => by
                rcases Finset.mem_union.mp h with hx | hd
                · exact Finset.disjoint_left.mp hXD (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2 hvD
                · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1 rfl)
              (fun h => by
                rcases Finset.mem_union.mp h with hx | hd
                · exact Finset.disjoint_left.mp hXD (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2 hwD
                · exact (Finset.mem_erase.mp hd).1 rfl)
              hcv_ne hcw_ne hvw
              (le_trans (degIn_mono H hUsub c) hc_deg1)
              (le_trans (degIn_mono H hUsub v) hv_deg1.1)
              (le_trans (degIn_mono H hUsub w) hw_deg1.1)
              hPortsDiff hc3_eq hc3_cards
            rw [hU_eq, Nat.sub_add_cancel hq1] at hlift
            exact ⟨m, c3, hrec, hmM, hlift.1, hlift.2⟩
          -- Helper: `TwoAccState H X' D' Marks (q - 1)` holds for `H` itself (used when at least one port is missing)!
          have hSt_plain : TwoAccState H X' D' Marks (q - 1) :=
            ⟨hX'D', hX'c, hD'c, fun a ha b hb => hXi a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2,
             hMsubX', hMne,
             fun x hx => le_trans (degIn_mono H hD'_sub x) (hUnm3 x (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2, (Finset.mem_sdiff.mp hx).2⟩)),
             fun x hx => le_trans (degIn_mono H hD'_sub x) (hMk4 x hx),
             fun y hy => ⟨le_trans
               (Nat.add_le_add (degIn_mono H (Finset.erase_subset c X) y) (degIn_mono H hD'_sub y))
               (hDdeg y (hD'_sub hy)).1,
               le_trans (degIn_mono H hD'_sub y) (hDdeg y (hD'_sub hy)).2⟩,
             ⟨P0 ∩ D', Finset.inter_subset_right,
              fun a ha b hb => hP0i a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1,
              fun a ha b hb => hP0ci a (Finset.mem_sdiff.mpr ⟨hD'_sub (Finset.mem_sdiff.mp ha).1, fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp ha).1⟩)⟩)
                b (Finset.mem_sdiff.mpr ⟨hD'_sub (Finset.mem_sdiff.mp hb).1, fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hb).1⟩)⟩)⟩⟩
          -- Match `(pvOpt, pwOpt)`!
          dsimp only
          cases hpv : (nbrsIn H D' v).sort (· ≤ ·) |>.head? with
          | none =>
            have hno_v : ∀ pv ∈ nbrsIn H D' v, False := fun pv hpv' => by
              cases hs : (nbrsIn H D' v).sort (· ≤ ·) with
              | cons _ _ => rw [hs] at hpv; simp at hpv
              | nil => have hm := (Finset.mem_sort (· ≤ ·)).mpr hpv'; rw [hs] at hm; simp at hm
            obtain ⟨m, c3, hrec, hmM, heq, hcards⟩ :=
              hlift_from H (fun _ _ h => h) hSt_plain (fun pv hpv' _ _ => False.elim (hno_v pv hpv'))
            rw [hrec]; exact ⟨m, _, rfl, hmM, heq, hcards⟩
          | some pv =>
            cases hpw : (nbrsIn H D' w).sort (· ≤ ·) |>.head? with
            | none =>
              have hno_w : ∀ pw ∈ nbrsIn H D' w, False := fun pw hpw' => by
                cases hs : (nbrsIn H D' w).sort (· ≤ ·) with
                | cons _ _ => rw [hs] at hpw; simp at hpw
                | nil => have hm := (Finset.mem_sort (· ≤ ·)).mpr hpw'; rw [hs] at hm; simp at hm
              obtain ⟨m, c3, hrec, hmM, heq, hcards⟩ :=
                hlift_from H (fun _ _ h => h) hSt_plain (fun _ _ pw hpw' => False.elim (hno_w pw hpw'))
              rw [hrec]; exact ⟨m, _, rfl, hmM, heq, hcards⟩
            | some pw =>
              have hpvN : pv ∈ nbrsIn H D' v := by
                cases hs : (nbrsIn H D' v).sort (· ≤ ·) with
                | nil => rw [hs] at hpv; simp at hpv
                | cons x _ => rw [hs] at hpv; simp at hpv; subst hpv; exact (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
              have hpwN : pw ∈ nbrsIn H D' w := by
                cases hs : (nbrsIn H D' w).sort (· ≤ ·) with
                | nil => rw [hs] at hpw; simp at hpw
                | cons x _ => rw [hs] at hpw; simp at hpw; subst hpw; exact (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
              have ⟨hpvD', hvpv⟩ := (mem_nbrsIn H).mp hpvN
              have ⟨hpwD', hwpw⟩ := (mem_nbrsIn H).mp hpwN
              -- `pv` and `pw` lie on OPPOSITE sides of `(P0, D \ P0)` (since `v-w` is an edge, `v-pv`, `w-pw`!)
              have hopp : (pv ∈ P0 ∧ pw ∉ P0) ∨ (pv ∉ P0 ∧ pw ∈ P0) := by
                by_cases hvP0 : v ∈ P0
                · have hwNot : w ∉ P0 := fun h => hP0i v hvP0 w h hvwA
                  have hpvNot : pv ∉ P0 := fun h => hP0i v hvP0 pv h hvpv
                  have hpwP0 : pw ∈ P0 := by
                    by_contra hnot; exact hP0ci w (Finset.mem_sdiff.mpr ⟨hwD, hwNot⟩) pw (Finset.mem_sdiff.mpr ⟨hD'_sub hpwD', hnot⟩) hwpw
                  exact Or.inr ⟨hpvNot, hpwP0⟩
                · have hwP0 : w ∈ P0 := by
                    by_contra hnot; exact hP0ci v (Finset.mem_sdiff.mpr ⟨hvD, hvP0⟩) w (Finset.mem_sdiff.mpr ⟨hwD, hnot⟩) hvwA
                  have hpvP0 : pv ∈ P0 := by
                    by_contra hnot; exact hP0ci v (Finset.mem_sdiff.mpr ⟨hvD, hvP0⟩) pv (Finset.mem_sdiff.mpr ⟨hD'_sub hpvD', hnot⟩) hvpv
                  have hpwNot : pw ∉ P0 := fun h => hP0i w hwP0 pw h hwpw
                  exact Or.inl ⟨hpvP0, hpwNot⟩
              have hpv_ne_pw : pv ≠ pw := by
                intro heq
                rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h2 (heq ▸ h1)
                · exact h1 (heq.symm ▸ h2)
              set H' := addEdge H pv pw
              have hleG : ∀ a b, H.Adj a b → H'.Adj a b := fun a b hab => Or.inl hab
              -- Show `TwoAccState H' X' D' Marks (q - 1)`: adding edge `(pv, pw)` inside `D'` preserves
              -- `IsIndep H' X'`, `degIn H' D' x = degIn H D' x` for `x ∈ X'`, bipartition `(P0 ∩ D', D' \ P0)`,
              -- AND `degIn H' D' y ≤ degIn H D y` for ALL `y ∈ D'` (since `pv` lost `v` and gained at most `pw`,
              -- `pw` lost `w` and gained at most `pv`, and every other `y` is untouched!!)!
              have hdeg_D'_le : ∀ y ∈ D', degIn H' D' y ≤ degIn H D y := by
                intro y _
                by_cases hyv : y = pv
                · subst pv
                  have hsub : nbrsIn H' D' y ⊆ insert pw (nbrsIn H D' y) := by
                    intro z hz
                    rcases ((mem_nbrsIn H').mp hz).2 with hH | ⟨_, ⟨_, hzpw⟩ | ⟨hypw, _⟩⟩
                    · exact Finset.mem_insert_of_mem ((mem_nbrsIn H).mpr ⟨((mem_nbrsIn H').mp hz).1, hH⟩)
                    · exact Finset.mem_insert.mpr (Or.inl hzpw)
                    · exact absurd hypw hpv_ne_pw
                  have hsub2 : insert v (nbrsIn H D' y) ⊆ nbrsIn H D y := by
                    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                    · exact (mem_nbrsIn H).mpr ⟨hvD, hvpv.symm⟩
                    · exact (mem_nbrsIn H).mpr ⟨hD'_sub ((mem_nbrsIn H).mp hz').1, ((mem_nbrsIn H).mp hz').2⟩
                  have hvNot : v ∉ nbrsIn H D' y := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ((mem_nbrsIn H).mp h).1).2).1 rfl
                  have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
                  have h2 := Finset.card_le_card hsub2; rw [Finset.card_insert_of_notMem hvNot] at h2
                  unfold degIn; omega
                · by_cases hyw : y = pw
                  · subst pw
                    have hsub : nbrsIn H' D' y ⊆ insert pv (nbrsIn H D' y) := by
                      intro z hz
                      rcases ((mem_nbrsIn H').mp hz).2 with hH | ⟨_, ⟨hypv, _⟩ | ⟨_, hzpv⟩⟩
                      · exact Finset.mem_insert_of_mem ((mem_nbrsIn H).mpr ⟨((mem_nbrsIn H').mp hz).1, hH⟩)
                      · exact absurd hypv (Ne.symm hpv_ne_pw)
                      · exact Finset.mem_insert.mpr (Or.inl hzpv)
                    have hsub2 : insert w (nbrsIn H D' y) ⊆ nbrsIn H D y := by
                      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                      · exact (mem_nbrsIn H).mpr ⟨hwD, hwpw.symm⟩
                      · exact (mem_nbrsIn H).mpr ⟨hD'_sub ((mem_nbrsIn H).mp hz').1, ((mem_nbrsIn H).mp hz').2⟩
                    have hwNot : w ∉ nbrsIn H D' y := fun h => (Finset.mem_erase.mp ((mem_nbrsIn H).mp h).1).1 rfl
                    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
                    have h2 := Finset.card_le_card hsub2; rw [Finset.card_insert_of_notMem hwNot] at h2
                    unfold degIn; omega
                  · have hEq : nbrsIn H' D' y = nbrsIn H D' y := by
                      ext z; simp only [mem_nbrsIn, H', addEdge]
                      constructor
                      · rintro ⟨hz, hH | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩
                        · exact ⟨hz, hH⟩
                        · exact absurd rfl hyv
                        · exact absurd rfl hyw
                      · rintro ⟨hz, hH⟩; exact ⟨hz, Or.inl hH⟩
                    unfold degIn; rw [hEq]; exact degIn_mono H hD'_sub y
              have hdeg_X'_eq : ∀ y ∈ D', degIn H' X' y = degIn H X' y := fun y _ => by
                unfold degIn; congr 1; ext z; simp only [mem_nbrsIn, H', addEdge]
                constructor
                · rintro ⟨hz, hH | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩
                  · exact ⟨hz, hH⟩
                  · exact absurd hpwD' (Finset.disjoint_left.mp hX'D' hz)
                  · exact absurd hpvD' (Finset.disjoint_left.mp hX'D' hz)
                · rintro ⟨hz, hH⟩; exact ⟨hz, Or.inl hH⟩
              have hdeg_from_X'_eq : ∀ x ∈ X', degIn H' D' x = degIn H D' x := fun x hx => by
                unfold degIn; congr 1; ext z; simp only [mem_nbrsIn, H', addEdge]
                constructor
                · rintro ⟨hz, hH | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩⟩
                  · exact ⟨hz, hH⟩
                  · exact absurd hpvD' (Finset.disjoint_left.mp hX'D' hx)
                  · exact absurd hpwD' (Finset.disjoint_left.mp hX'D' hx)
                · rintro ⟨hz, hH⟩; exact ⟨hz, Or.inl hH⟩
              have hSt' : TwoAccState H' X' D' Marks (q - 1) := by
                refine ⟨hX'D', hX'c, hD'c, ?_, hMsubX', hMne, ?_, ?_, ?_, ?_⟩
                · intro a ha b hb hab
                  rcases hab with hH | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
                  · exact hXi a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hH
                  · exact Finset.disjoint_left.mp hX'D' ha hpvD'
                  · exact Finset.disjoint_left.mp hX'D' ha hpwD'
                · intro x hx
                  rw [hdeg_from_X'_eq x (Finset.mem_sdiff.mp hx).1]
                  exact hSt_plain.2.2.2.2.2.2.1 x hx
                · intro x hx
                  rw [hdeg_from_X'_eq x (hMsubX' hx)]
                  exact hSt_plain.2.2.2.2.2.2.2.1 x hx
                · intro y hy
                  rw [hdeg_X'_eq y hy]
                  have h1 := degIn_mono H (Finset.erase_subset c X) y
                  have h2 := hdeg_D'_le y hy
                  have h3 := hDdeg y (hD'_sub hy)
                  exact ⟨le_trans (Nat.add_le_add h1 h2) h3.1, le_trans h2 h3.2⟩
                · refine ⟨P0 ∩ D', Finset.inter_subset_right, ?_, ?_⟩
                  · intro a ha b hb hab
                    rcases hab with hH | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                    · exact hP0i a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hH
                    · rcases hopp with ⟨_, h2⟩ | ⟨h1, _⟩
                      · exact h2 (Finset.mem_inter.mp hb).1
                      · exact h1 (Finset.mem_inter.mp ha).1
                    · rcases hopp with ⟨_, h2⟩ | ⟨h1, _⟩
                      · exact h2 (Finset.mem_inter.mp ha).1
                      · exact h1 (Finset.mem_inter.mp hb).1
                  · intro a ha b hb hab
                    have haN : a ∉ P0 := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp ha).1⟩)
                    have hbN : b ∉ P0 := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hb).1⟩)
                    rcases hab with hH | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                    · exact hP0ci a (Finset.mem_sdiff.mpr ⟨hD'_sub (Finset.mem_sdiff.mp ha).1, haN⟩)
                        b (Finset.mem_sdiff.mpr ⟨hD'_sub (Finset.mem_sdiff.mp hb).1, hbN⟩) hH
                    · rcases hopp with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact haN h1
                      · exact hbN h2
                    · rcases hopp with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact hbN h1
                      · exact haN h2
              have hPortsAdj : ∀ pv' ∈ nbrsIn H D' v, ∀ pw' ∈ nbrsIn H D' w, H'.Adj pv' pw' := fun pv' hpv' pw' hpw' => by
                have hpv_eq : pv' = pv := Finset.card_le_one.mp
                  (by rw [← hv_deg1.2]; exact hv_deg1.1) pv' hpv' pv hpvN
                have hpw_eq : pw' = pw := Finset.card_le_one.mp
                  (by rw [← hw_deg1.2]; exact hw_deg1.1) pw' hpw' pw hpwN
                exact Or.inr ⟨hpv_ne_pw, Or.inl ⟨hpv_eq, hpw_eq⟩⟩
              obtain ⟨m, c3, hrec, hmM, heq, hcards⟩ := hlift_from H' hleG hSt' hPortsAdj
              dsimp only
              rw [hrec]
              exact ⟨m, _, rfl, hmM, heq, hcards⟩
        | none =>
          rw [hC] at htri
          dsimp only
          -- Case D: discharging guarantees an unmarked `c ∈ X \ Marks` with `2` or `3` independent solos,
          -- and `TwoColorOrient.lem_solos` guarantees a pair `(v, w)` whose `orientTwoColor` succeeds!
          have hMsort_ne : Marks.sort (· ≤ ·) ≠ [] := by
            intro hem; obtain ⟨m0, hm0⟩ := hMne
            have hm := (Finset.mem_sort (· ≤ ·)).mpr hm0; rw [hem] at hm; simp at hm
          cases hMs : Marks.sort (· ≤ ·) with
          | nil => exact absurd hMs hMsort_ne
          | cons m _ =>
            have hmM : m ∈ Marks := (Finset.mem_sort (· ≤ ·)).mp (by rw [hMs]; exact List.mem_cons_self)
            -- Discharging (scaled by 2, pure `ℕ` arithmetic): some `c ∈ X \ Marks` has `2 ≤ degIn H D1 c`!
            let D1 := D.filter (fun y => degIn H X y = 1)
            let D2 := D.filter (fun y => 2 ≤ degIn H X y)
            have hDpart : D1 ∪ D2 = D := by
              ext y; simp only [D1, D2, Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
              · intro hy; have h1 := hD_ge1 y hy; by_cases h : degIn H X y = 1
                · exact Or.inl ⟨hy, h⟩
                · exact Or.inr ⟨hy, by omega⟩
            have hDdisj : Disjoint D1 D2 := by
              rw [Finset.disjoint_left]; intro y h1 h2
              have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
            have hD12 : D1.card + D2.card = D.card := by rw [← Finset.card_union_of_disjoint hDdisj, hDpart]
            have hsum1 : ∑ x ∈ X, degIn H D1 x = D1.card := by
              calc ∑ x ∈ X, degIn H D1 x
                  = ∑ x ∈ X, ∑ y ∈ D1, if H.Adj x y then 1 else 0 :=
                    Finset.sum_congr rfl (fun x _ => by unfold degIn nbrsIn; rw [Finset.card_filter])
                _ = ∑ y ∈ D1, ∑ x ∈ X, if H.Adj x y then 1 else 0 := Finset.sum_comm
                _ = ∑ y ∈ D1, degIn H X y := Finset.sum_congr rfl (fun y _ => by
                    unfold degIn nbrsIn; rw [Finset.card_filter]
                    exact Finset.sum_congr rfl (fun x _ => by simp [H.adj_comm]))
                _ = ∑ _y ∈ D1, 1 := Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2)
                _ = D1.card := by simp
            have hsum2 : 2 * D2.card ≤ ∑ x ∈ X, degIn H D2 x := by
              calc 2 * D2.card = ∑ _y ∈ D2, 2 := by simp [Nat.mul_comm]
                _ ≤ ∑ y ∈ D2, degIn H X y := Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)
                _ = ∑ y ∈ D2, ∑ x ∈ X, if H.Adj x y then 1 else 0 := Finset.sum_congr rfl (fun y _ => by
                    unfold degIn nbrsIn; rw [Finset.card_filter]
                    exact Finset.sum_congr rfl (fun x _ => by simp [H.adj_comm]))
                _ = ∑ x ∈ X, ∑ y ∈ D2, if H.Adj x y then 1 else 0 := Finset.sum_comm
                _ = ∑ x ∈ X, degIn H D2 x :=
                    Finset.sum_congr rfl (fun x _ => by unfold degIn nbrsIn; rw [Finset.card_filter])
            have hex_c : ∃ c ∈ X \ Marks, 2 ≤ degIn H D1 c := by
              by_contra hall; push Not at hall
              have hle4 : ∀ x ∈ X, 2 * degIn H D1 x + degIn H D2 x ≤ 4 := by
                intro x hx
                have hdisj_x : Disjoint (nbrsIn H D1 x) (nbrsIn H D2 x) :=
                  Disjoint.mono (fun _ h => ((mem_nbrsIn H).mp h).1) (fun _ h => ((mem_nbrsIn H).mp h).1) hDdisj
                have hsub_x : nbrsIn H D1 x ∪ nbrsIn H D2 x ⊆ nbrsIn H D x := by
                  intro z hz; rcases Finset.mem_union.mp hz with h | h
                  · exact (mem_nbrsIn H).mpr ⟨(Finset.mem_filter.mp ((mem_nbrsIn H).mp h).1).1, ((mem_nbrsIn H).mp h).2⟩
                  · exact (mem_nbrsIn H).mpr ⟨(Finset.mem_filter.mp ((mem_nbrsIn H).mp h).1).1, ((mem_nbrsIn H).mp h).2⟩
                have hsum_x : degIn H D1 x + degIn H D2 x ≤ degIn H D x := by
                  have := Finset.card_le_card hsub_x; rw [Finset.card_union_of_disjoint hdisj_x] at this; exact this
                by_cases hxM : x ∈ Marks
                · have h0 : degIn H D1 x = 0 := by
                    rw [degIn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                    intro y hy; have ⟨hyD1, hxy⟩ := (mem_nbrsIn H).mp hy
                    have ⟨hyD, hy1⟩ := Finset.mem_filter.mp hyD1
                    exact hNoMarkSolo x hxM y hyD hxy.symm hy1
                  have h4 := hMk4 x hxM; omega
                · have h1 : degIn H D1 x ≤ 1 := by have := hall x (Finset.mem_sdiff.mpr ⟨hx, hxM⟩); omega
                  have h3 := hUnm3 x (Finset.mem_sdiff.mpr ⟨hx, hxM⟩); omega
              have htot : ∑ x ∈ X, (2 * degIn H D1 x + degIn H D2 x) ≤ 4 * X.card := by
                calc ∑ x ∈ X, (2 * degIn H D1 x + degIn H D2 x)
                    ≤ ∑ _x ∈ X, 4 := Finset.sum_le_sum hle4
                  _ = 4 * X.card := by simp [Nat.mul_comm]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum1] at htot
              omega
            -- Prove the `findSome?` over `X \ Marks` returns `some (m, c3)`!
            dsimp only
            cases hsearch : ((X \ Marks).sort (· ≤ ·)).findSome? (fun c =>
                let sols := (D.filter (fun y => H.Adj y c ∧ degIn H X y = 1)).sort (· ≤ ·)
                sols.findSome? (fun v =>
                  sols.findSome? (fun w =>
                    if v ≠ w then
                      match orientTwoColor H (insert c ((D.erase v).erase w)) q with
                      | some P => some (m, colorOfThreeSets (insert v (insert w ((X.erase m).erase c))) P)
                      | none => none
                    else none))) with
            | none =>
              exfalso
              obtain ⟨c0, hc0XM, hc0ge2⟩ := hex_c
              have hc0X : c0 ∈ X := (Finset.mem_sdiff.mp hc0XM).1
              have hc0NotD : c0 ∉ D := fun h => Finset.disjoint_left.mp hXD hc0X h
              let Solos := D.filter (fun y => H.Adj y c0 ∧ degIn H X y = 1)
              have hSol_eq : Solos = nbrsIn H D1 c0 := by
                ext y; simp only [Solos, D1, mem_nbrsIn, Finset.mem_filter, H.adj_comm]; tauto
              have hSolSub : Solos ⊆ nbrsIn H D c0 := fun y hy =>
                (mem_nbrsIn H).mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.1.symm⟩
              have hSolInd : IsIndep H Solos := fun v hv w hw =>
                htri c0 hc0XM v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1
                  (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv).2.2
                  (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2
              have hSolCard : Solos.card = 2 ∨ Solos.card = 3 := by
                have hle3 : Solos.card ≤ 3 := le_trans (Finset.card_le_card hSolSub) (hUnm3 c0 hc0XM)
                rw [hSol_eq] at hle3 ⊢; unfold degIn at hc0ge2; omega
              have hTwoCase : Solos.card = 2 → ∀ z ∈ nbrsIn H D c0, z ∉ Solos → degIn H D z ≤ 1 := by
                intro _ z hz hzNot
                have ⟨hzD, hc0z⟩ := (mem_nbrsIn H).mp hz
                have hz_ne1 : degIn H X z ≠ 1 := fun hd1 => hzNot (Finset.mem_filter.mpr ⟨hzD, hc0z.symm, hd1⟩)
                have h1 := hD_ge1 z hzD; have h3 := (hDdeg z hzD).1; omega
              obtain ⟨v, hvS, w, hwS, hvw, P, hPsub, hPq, hPi, hPci⟩ :=
                lem_solos H hDc ⟨P0, hP0D, hP0i, hP0ci⟩ (fun x hx => (hDdeg x hx).2)
                  hc0NotD (hUnm3 c0 hc0XM) hSolSub hSolInd hSolCard hTwoCase
              have hnone_c := List.findSome?_eq_none_iff.mp hsearch c0 ((Finset.mem_sort (· ≤ ·)).mpr hc0XM)
              have hnone_v := List.findSome?_eq_none_iff.mp hnone_c v ((Finset.mem_sort (· ≤ ·)).mpr hvS)
              have hnone_w := List.findSome?_eq_none_iff.mp hnone_v w ((Finset.mem_sort (· ≤ ·)).mpr hwS)
              rw [ite_eq_left hvw] at hnone_w
              have hor := orientTwoColor_spec H (insert c0 ((D.erase v).erase w)) q
              cases hres : orientTwoColor H (insert c0 ((D.erase v).erase w)) q with
              | some _ => rw [hres] at hnone_w; simp at hnone_w
              | none => rw [hres] at hor; exact hor ⟨P, hPsub, hPq, hPi, hPci⟩
            | some res =>
              obtain ⟨m', c3⟩ := res
              obtain ⟨c0, hc0m, hc0eq⟩ := List.exists_of_findSome?_eq_some hsearch
              obtain ⟨v, hvm, hveq⟩ := List.exists_of_findSome?_eq_some hc0eq
              obtain ⟨w, hwm, hweq⟩ := List.exists_of_findSome?_eq_some hveq
              split_ifs at hweq with hvw
              cases hres : orientTwoColor H (insert c0 ((D.erase v).erase w)) q with
              | none => rw [hres] at hweq; simp at hweq
              | some P =>
                rw [hres] at hweq
                have hp : (m, colorOfThreeSets (insert v (insert w ((X.erase m).erase c0))) P) =
                    (m', c3) := Option.some.inj hweq
                have hm : m' = m := (congrArg Prod.fst hp).symm
                have hc : c3 = colorOfThreeSets (insert v (insert w ((X.erase m).erase c0))) P :=
                  (congrArg Prod.snd hp).symm
                subst m' c3
                have hc0XM : c0 ∈ X \ Marks := (Finset.mem_sort (· ≤ ·)).mp hc0m
                have ⟨hc0X, hc0NotM⟩ := Finset.mem_sdiff.mp hc0XM
                have hvF := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hvm)
                have hwF := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hwm)
                have hor := orientTwoColor_spec H (insert c0 ((D.erase v).erase w)) q
                rw [hres] at hor
                obtain ⟨hPsub, hPq, hPi, hPci⟩ := hor
                have hcm : c0 ≠ m := fun h => hc0NotM (h ▸ hmM)
                have hna_vw : ¬ H.Adj v w :=
                  htri c0 hc0XM v hvF.1 w hwF.1 hvF.2.1 hvF.2.2 hwF.2.1 hwF.2.2
                set A := insert v (insert w ((X.erase m).erase c0))
                set D_rem := insert c0 ((D.erase v).erase w)
                set C := D_rem \ P
                have hcov : A ∪ P ∪ C = X.erase m ∪ D := by
                  ext z; simp only [A, C, D_rem, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
                  constructor
                  · rintro ((((rfl | rfl | ⟨_, hzm, hzX⟩) | hzP)) | ⟨rfl | ⟨_, _, hzD⟩, _⟩)
                    · exact Or.inr hvF.1
                    · exact Or.inr hwF.1
                    · exact Or.inl ⟨hzm, hzX⟩
                    · rcases Finset.mem_insert.mp (hPsub hzP) with rfl | h'
                      · exact Or.inl ⟨hcm, hc0X⟩
                      · exact Or.inr (Finset.mem_erase.mp (Finset.mem_erase.mp h').2).2
                    · exact Or.inl ⟨hcm, hc0X⟩
                    · exact Or.inr hzD
                  · rintro (⟨hzm, hzX⟩ | hzD)
                    · by_cases hzc : z = c0
                      · by_cases hzP : z ∈ P
                        · exact Or.inl (Or.inr hzP)
                        · exact Or.inr ⟨Or.inl hzc, hzP⟩
                      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hzc, hzm, hzX⟩)))
                    · by_cases hzv : z = v
                      · exact Or.inl (Or.inl (Or.inl hzv))
                      · by_cases hzw : z = w
                        · exact Or.inl (Or.inl (Or.inr (Or.inl hzw)))
                        · by_cases hzP : z ∈ P
                          · exact Or.inl (Or.inr hzP)
                          · exact Or.inr ⟨Or.inr ⟨hzw, hzv, hzD⟩, hzP⟩
                have hADrem : Disjoint A D_rem := by
                  rw [Finset.disjoint_left]; intro z hzA hzR
                  rcases Finset.mem_insert.mp hzA with rfl | hz1
                  · rcases Finset.mem_insert.mp hzR with h1 | h2
                    · exact Finset.disjoint_left.mp hXD hc0X (h1 ▸ hvF.1)
                    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1 rfl
                  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                    · rcases Finset.mem_insert.mp hzR with h1 | h2
                      · exact Finset.disjoint_left.mp hXD hc0X (h1 ▸ hwF.1)
                      · exact (Finset.mem_erase.mp h2).1 rfl
                    · have ⟨hzc, hzEr⟩ := Finset.mem_erase.mp hz2
                      have hzX := (Finset.mem_erase.mp hzEr).2
                      rcases Finset.mem_insert.mp hzR with rfl | h2
                      · exact hzc rfl
                      · exact Finset.disjoint_left.mp hXD hzX (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2
                have hAB : Disjoint A P := Disjoint.mono Subset.rfl hPsub hADrem
                have hAC : Disjoint A C := Disjoint.mono Subset.rfl Finset.sdiff_subset hADrem
                have hBC : Disjoint P C := Finset.disjoint_sdiff
                have hAc : A.card = q := by
                  have hq2 : 2 ≤ q := by
                    have hsub : ({m, c0} : Finset (Fin N)) ⊆ X := by
                      intro z hz; rcases Finset.mem_insert.mp hz with rfl | h; exact hMX hmM; rw [Finset.mem_singleton.mp h]; exact hc0X
                    have := Finset.card_le_card hsub; rw [Finset.card_pair hcm.symm, hXc] at this; omega
                  rw [Finset.card_insert_of_notMem (fun h => by
                        rcases Finset.mem_insert.mp h with h1 | h2
                        · exact hvw h1
                        · exact Finset.disjoint_left.mp hXD (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2 hvF.1),
                      Finset.card_insert_of_notMem (fun h =>
                        Finset.disjoint_left.mp hXD (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2 hwF.1),
                      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcm, hc0X⟩),
                      Finset.card_erase_of_mem (hMX hmM), hXc]; omega
                have hCc : C.card = q := by
                  have hDrem_c : D_rem.card = 2 * q := by
                    rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hXD hc0X (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2),
                        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, hwF.1⟩),
                        Finset.card_erase_of_mem hvF.1, hDc]; omega
                  have hPR : P ⊆ D_rem := hPsub
                  rw [Finset.card_sdiff_of_subset hPR, hDrem_c, hPq]
                  omega
                have hAi : IsIndep H A := by
                  have hv_only : ∀ x ∈ (X.erase m).erase c0, ¬ H.Adj v x := fun x hx hvx => by
                    have ⟨hxc, hxEr⟩ := Finset.mem_erase.mp hx
                    have hxX := (Finset.mem_erase.mp hxEr).2
                    have hle1 : (nbrsIn H X v).card ≤ 1 := le_of_eq hvF.2.2
                    exact hxc (Finset.card_le_one.mp hle1 x ((mem_nbrsIn H).mpr ⟨hxX, hvx⟩) c0 ((mem_nbrsIn H).mpr ⟨hc0X, hvF.2.1⟩))
                  have hw_only : ∀ x ∈ (X.erase m).erase c0, ¬ H.Adj w x := fun x hx hwx => by
                    have ⟨hxc, hxEr⟩ := Finset.mem_erase.mp hx
                    have hxX := (Finset.mem_erase.mp hxEr).2
                    have hle1 : (nbrsIn H X w).card ≤ 1 := le_of_eq hwF.2.2
                    exact hxc (Finset.card_le_one.mp hle1 x ((mem_nbrsIn H).mpr ⟨hxX, hwx⟩) c0 ((mem_nbrsIn H).mpr ⟨hc0X, hwF.2.1⟩))
                  intro a ha b hb hab
                  rcases Finset.mem_insert.mp ha with rfl | ha1 <;> rcases Finset.mem_insert.mp hb with rfl | hb1
                  · exact H.loopless.irrefl _ hab
                  · rcases Finset.mem_insert.mp hb1 with rfl | hb2
                    · exact hna_vw hab
                    · exact hv_only b hb2 hab
                  · rcases Finset.mem_insert.mp ha1 with rfl | ha2
                    · exact hna_vw hab.symm
                    · exact hv_only a ha2 hab.symm
                  · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;> rcases Finset.mem_insert.mp hb1 with rfl | hb2
                    · exact H.loopless.irrefl _ hab
                    · exact hw_only b hb2 hab
                    · exact hw_only a ha2 hab.symm
                    · exact hXi a (Finset.mem_erase.mp (Finset.mem_erase.mp ha2).2).2
                        b (Finset.mem_erase.mp (Finset.mem_erase.mp hb2).2).2 hab
                have heq := colorOfThreeSets_spec H hcov hAB hAC hBC hAc hPq hCc hAi hPi hPci
                have hcardU : (X.erase m ∪ D).card = 3 * q := by
                  rw [Finset.card_union_of_disjoint (Disjoint.mono (Finset.erase_subset m X) Subset.rfl hXD),
                      Finset.card_erase_of_mem (hMX hmM), hXc, hDc]; omega
                exact ⟨m, colorOfThreeSets A P, rfl, hmM, heq, equalOn_class_card (by decide) hcardU heq⟩

/-! ### 4. Lemma 7.9 (`lem:threefull`): Three Accessible Classes (`lem:largepath` + Hall Matching) -/

/-- Turn a 4-way partition `(A, B, C, D)` of `V` into a 4-coloring `Fin N → Fin 4`. -/
def colorOfFourSets (A B C : Finset (Fin N)) : Fin N → Fin 4 := fun v =>
  if v ∈ A then ⟨0, by decide⟩
  else if v ∈ B then ⟨1, by decide⟩
  else if v ∈ C then ⟨2, by decide⟩
  else ⟨3, by decide⟩

lemma colorOfFourSets_spec (G : SimpleGraph (Fin N))
    {V A B C D : Finset (Fin N)} {s : ℕ}
    (hcov : A ∪ B ∪ C ∪ D = V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hAc : A.card = s) (hBc : B.card = s) (hCc : C.card = s) (hDc : D.card = s)
    (hAi : IsIndep G A) (hBi : IsIndep G B) (hCi : IsIndep G C) (hDi : IsIndep G D) :
    IsEqualOn G V 4 (colorOfFourSets A B C) := by
  have hcl0 : colorClassOn V (colorOfFourSets A B C) ⟨0, by decide⟩ = A := by
    apply Finset.ext; intro v; unfold colorClassOn; rw [Finset.mem_filter]; simp only [colorOfFourSets]
    constructor
    · rintro ⟨_, h⟩; split_ifs at h with h1 h2 h3; exact h1; simp at h; simp at h; simp at h
    · intro hvA; exact ⟨hcov ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvA)), by simp [hvA]⟩
  have hcl1 : colorClassOn V (colorOfFourSets A B C) ⟨1, by decide⟩ = B := by
    apply Finset.ext; intro v; unfold colorClassOn; rw [Finset.mem_filter]; simp only [colorOfFourSets]
    constructor
    · rintro ⟨_, h⟩; split_ifs at h with h1 h2 h3; simp at h; exact h2; simp at h; simp at h
    · intro hvB
      have hNA : v ∉ A := Finset.disjoint_right.mp hAB hvB
      exact ⟨hcov ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hvB)), by simp [hNA, hvB]⟩
  have hcl2 : colorClassOn V (colorOfFourSets A B C) ⟨2, by decide⟩ = C := by
    apply Finset.ext; intro v; unfold colorClassOn; rw [Finset.mem_filter]; simp only [colorOfFourSets]
    constructor
    · rintro ⟨_, h⟩; split_ifs at h with h1 h2 h3; simp at h; simp at h; exact h3; simp at h
    · intro hvC
      have hNA : v ∉ A := Finset.disjoint_right.mp hAC hvC
      have hNB : v ∉ B := Finset.disjoint_right.mp hBC hvC
      exact ⟨hcov ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hvC), by simp [hNA, hNB, hvC]⟩
  have hcl3 : colorClassOn V (colorOfFourSets A B C) ⟨3, by decide⟩ = D := by
    apply Finset.ext; intro v; unfold colorClassOn; rw [Finset.mem_filter]; simp only [colorOfFourSets]
    constructor
    · rintro ⟨hvV, h⟩
      split_ifs at h with h1 h2 h3
      · simp at h
      · simp at h
      · simp at h
      · rcases Finset.mem_union.mp (hcov.symm ▸ hvV) with hABC | hvD
        · rcases Finset.mem_union.mp hABC with hABm | hvC
          · rcases Finset.mem_union.mp hABm with hvA | hvB
            · exact absurd hvA h1
            · exact absurd hvB h2
          · exact absurd hvC h3
        · exact hvD
    · intro hvD
      have hNA : v ∉ A := Finset.disjoint_right.mp hAD hvD
      have hNB : v ∉ B := Finset.disjoint_right.mp hBD hvD
      have hNC : v ∉ C := Finset.disjoint_right.mp hCD hvD
      exact ⟨hcov ▸ Finset.mem_union_right _ hvD, by simp [hNA, hNB, hNC]⟩
  have hclasses : ∀ i : Fin 4, IsIndep G (colorClassOn V (colorOfFourSets A B C) i) ∧
      (colorClassOn V (colorOfFourSets A B C) i).card = s := by
    intro i
    match i with
    | ⟨0, _⟩ => rw [hcl0]; exact ⟨hAi, hAc⟩
    | ⟨1, _⟩ => rw [hcl1]; exact ⟨hBi, hBc⟩
    | ⟨2, _⟩ => rw [hcl2]; exact ⟨hCi, hCc⟩
    | ⟨3, _⟩ => rw [hcl3]; exact ⟨hDi, hDc⟩
  exact ⟨proper_of_indep_classes (fun i => (hclasses i).1),
    fun i j => (hclasses i).2.trans (hclasses j).2.symm⟩

/-- Direct-move and two-color export trials from `(S, T, H, L)` where both `T` and `H` point
directly to `S`. -/
def tryThreeAccExports (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S T H L : Finset (Fin N)) (s : ℕ) : Option (Fin N → Fin 4) :=
  -- 1. Direct move `y ∈ L` missing `S`
  match (L.filter (fun y => ∀ z ∈ S, ¬ G.Adj y z)).sort (· ≤ ·) with
  | y :: _ => some (colorOfFourSets (insert y S) T H)
  | [] =>
    -- 2. Direct move `y ∈ L` missing `T` (via a witness `mT ∈ T` missing `S`)
    match (L.filter (fun y => ∀ z ∈ T, ¬ G.Adj y z)).sort (· ≤ ·),
          (T.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) with
    | y :: _, mT :: _ => some (colorOfFourSets (insert mT S) (insert y (T.erase mT)) H)
    | _, _ =>
      -- 3. Direct move `y ∈ L` missing `H` (via a witness `mH ∈ H` missing `S`)
      match (L.filter (fun y => ∀ z ∈ H, ¬ G.Adj y z)).sort (· ≤ ·),
            (H.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) with
      | y :: _, mH :: _ => some (colorOfFourSets (insert mH S) T (insert y (H.erase mH)))
      | _, _ =>
        -- 4. Export `x ∈ T` missing `S` and orient `(T.erase x) ∪ L`
        match ((T.filter (fun x => ∀ z ∈ S, ¬ G.Adj x z)).sort (· ≤ ·)).findSome? (fun x =>
            (orientTwoColor G (T.erase x ∪ L) s).map (fun P => colorOfFourSets (insert x S) H P)) with
        | some c => some c
        | none =>
          -- 5. Export `x ∈ T` missing `H` (sending witness `mH ∈ H` to `S`) and orient `(T.erase x) ∪ L`
          match (H.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) with
          | mH :: _ =>
            ((T.filter (fun x => ∀ z ∈ H, ¬ G.Adj x z)).sort (· ≤ ·)).findSome? (fun x =>
              (orientTwoColor G (T.erase x ∪ L) s).map (fun P =>
                colorOfFourSets (insert mH S) (insert x (H.erase mH)) P))
          | [] => none

set_option maxHeartbeats 1800000 in
/-- Exact soundness and failure invariants of `tryThreeAccExports`. -/
lemma tryThreeAccExports_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S T H L : Finset (Fin N)} {s : ℕ}
    (hcov : S ∪ T ∪ H ∪ L = V)
    (hST : Disjoint S T) (hSH : Disjoint S H) (hSL : Disjoint S L)
    (hTH : Disjoint T H) (hTL : Disjoint T L) (hHL : Disjoint H L)
    (hSi : IsIndep G S) (hTi : IsIndep G T) (hHi : IsIndep G H) (hLi : IsIndep G L)
    (hSc : S.card + 1 = s) (hTc : T.card = s) (hHc : H.card = s) (hLc : L.card = s + 1)
    (hMovT_S : (T.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).Nonempty)
    (hMovH_S : (H.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).Nonempty) :
    match tryThreeAccExports G S T H L s with
    | some c => IsEqualOn G V 4 c
    | none =>
      (∀ y ∈ L, (∃ z ∈ S, G.Adj y z) ∧ (∃ z ∈ T, G.Adj y z) ∧ (∃ z ∈ H, G.Adj y z)) ∧
      (∀ x ∈ T, ((∀ z ∈ S, ¬ G.Adj x z) ∨ (∀ z ∈ H, ¬ G.Adj x z)) →
        ¬ ∃ P : Finset (Fin N), P ⊆ T.erase x ∪ L ∧ P.card = s ∧
          IsIndep G P ∧ IsIndep G ((T.erase x ∪ L) \ P)) := by
  unfold tryThreeAccExports
  -- Helper: given a disjoint pair `(A, B)` of independent `s`-sets covering `S ∪ H ∪ {x}` for some `x ∈ T`
  -- and disjoint from `T.erase x ∪ L`, plus `orientTwoColor G (T.erase x ∪ L) s = some P`, produce `IsEqualOn G V 4`!
  have hbuild_orient : ∀ (x : Fin N) (A B P : Finset (Fin N)),
      x ∈ T → A ∪ B ∪ (T.erase x ∪ L) = V →
      Disjoint A B → Disjoint A (T.erase x ∪ L) → Disjoint B (T.erase x ∪ L) →
      A.card = s → B.card = s → IsIndep G A → IsIndep G B →
      P ⊆ T.erase x ∪ L → P.card = s → IsIndep G P → IsIndep G ((T.erase x ∪ L) \ P) →
      IsEqualOn G V 4 (colorOfFourSets A B P) := by
    intro x A B P hxT hcovAB hAB hATL hBTL hAc hBc hAi hBi hPsub hPc hPi hPci
    set D := (T.erase x ∪ L) \ P
    have hcov4 : A ∪ B ∪ P ∪ D = V := by
      rw [← hcovAB, Finset.union_assoc (A ∪ B) P D]
      unfold D
      rw [Finset.union_sdiff_of_subset hPsub]
    have hTL_card : (T.erase x ∪ L).card = 2 * s := by
      rw [Finset.card_union_of_disjoint (Disjoint.mono (Finset.erase_subset x T) Subset.rfl hTL),
          Finset.card_erase_of_mem hxT, hTc, hLc]
      omega
    have hDc : D.card = s := by unfold D; rw [Finset.card_sdiff_of_subset hPsub, hTL_card, hPc]; omega
    exact colorOfFourSets_spec G hcov4 hAB
      (Disjoint.mono Subset.rfl hPsub hATL) (Disjoint.mono Subset.rfl Finset.sdiff_subset hATL)
      (Disjoint.mono Subset.rfl hPsub hBTL) (Disjoint.mono Subset.rfl Finset.sdiff_subset hBTL)
      Finset.disjoint_sdiff hAc hBc hPc hDc hAi hBi hPi hPci
  cases h1 : (L.filter (fun y => ∀ z ∈ S, ¬ G.Adj y z)).sort (· ≤ ·) with
  | cons y _ =>
    have hyF_mem : y ∈ L.filter (fun y => ∀ z ∈ S, ¬ G.Adj y z) :=
      (Finset.mem_sort (· ≤ ·)).mp (by rw [h1]; exact List.mem_cons_self)
    have hyF := Finset.mem_filter.mp hyF_mem
    have hyL : y ∈ L := hyF.1
    have hcov4 : insert y S ∪ T ∪ H ∪ L.erase y = V := by
      rw [← hcov]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hzy : z = y
      · subst hzy; simp [hyL]
      · simp [hzy]
    have hyNotS : y ∉ S := Finset.disjoint_right.mp hSL hyL
    refine colorOfFourSets_spec G hcov4
      (Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_right.mp hTL hyL, hST⟩)
      (Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_right.mp hHL hyL, hSH⟩)
      (Finset.disjoint_insert_left.mpr ⟨fun h => (Finset.mem_erase.mp h).1 rfl, Disjoint.mono Subset.rfl (Finset.erase_subset y L) hSL⟩)
      hTH (Disjoint.mono Subset.rfl (Finset.erase_subset y L) hTL)
      (Disjoint.mono Subset.rfl (Finset.erase_subset y L) hHL)
      (by rw [Finset.card_insert_of_notMem hyNotS]; exact hSc) hTc hHc
      (by rw [Finset.card_erase_of_mem hyL, hLc, Nat.add_sub_cancel])
      (indep_insert_vertex hSi hyF.2) hTi hHi
      (fun a ha b hb => hLi a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)
  | nil =>
    have hLseeS : ∀ y ∈ L, ∃ z ∈ S, G.Adj y z := fun y hy => by
      by_contra hno; push Not at hno
      have hm : y ∈ (L.filter (fun y => ∀ z ∈ S, ¬ G.Adj y z)).sort (· ≤ ·) :=
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hy, hno⟩)
      rw [h1] at hm; simp at hm
    have hMovT_ne : (T.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) ≠ [] := by
      intro hem; obtain ⟨u, hu⟩ := hMovT_S
      have hm := (Finset.mem_sort (· ≤ ·)).mpr hu; rw [hem] at hm; simp at hm
    have hMovH_ne : (H.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) ≠ [] := by
      intro hem; obtain ⟨u, hu⟩ := hMovH_S
      have hm := (Finset.mem_sort (· ≤ ·)).mpr hu; rw [hem] at hm; simp at hm
    cases h2L : (L.filter (fun y => ∀ z ∈ T, ¬ G.Adj y z)).sort (· ≤ ·) with
    | cons y _ =>
      cases h2T : (T.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) with
      | nil => exact absurd h2T hMovT_ne
      | cons mT _ =>
        have hyF_mem : y ∈ L.filter (fun y => ∀ z ∈ T, ¬ G.Adj y z) :=
          (Finset.mem_sort (· ≤ ·)).mp (by rw [h2L]; exact List.mem_cons_self)
        have hyF := Finset.mem_filter.mp hyF_mem
        have hmF_mem : mT ∈ T.filter (fun mT => ∀ z ∈ S, ¬ G.Adj mT z) :=
          (Finset.mem_sort (· ≤ ·)).mp (by rw [h2T]; exact List.mem_cons_self)
        have hmF := Finset.mem_filter.mp hmF_mem
        have hcov4 : insert mT S ∪ insert y (T.erase mT) ∪ H ∪ L.erase y = V := by
          rw [← hcov]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hzm : z = mT
          · subst hzm; simp [hmF.1]
          · by_cases hzy : z = y
            · subst hzy; simp [hyF.1]
            · simp [hzm, hzy]
        refine colorOfFourSets_spec G hcov4
          (Finset.disjoint_insert_left.mpr ⟨fun h => by
              rcases Finset.mem_insert.mp h with h1 | h2
              · exact Finset.disjoint_left.mp hTL hmF.1 (h1 ▸ hyF.1)
              · exact (Finset.mem_erase.mp h2).1 rfl,
            Finset.disjoint_insert_right.mpr ⟨Finset.disjoint_right.mp hSL hyF.1,
              Disjoint.mono Subset.rfl (Finset.erase_subset mT T) hST⟩⟩)
          (Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hTH hmF.1, hSH⟩)
          (Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp hTL hmF.1 (Finset.mem_erase.mp h).2,
            Disjoint.mono Subset.rfl (Finset.erase_subset y L) hSL⟩)
          (Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_right.mp hHL hyF.1, Disjoint.mono (Finset.erase_subset mT T) Subset.rfl hTH⟩)
          (Finset.disjoint_insert_left.mpr ⟨fun h => (Finset.mem_erase.mp h).1 rfl,
            Disjoint.mono (Finset.erase_subset mT T) (Finset.erase_subset y L) hTL⟩)
          (Disjoint.mono Subset.rfl (Finset.erase_subset y L) hHL)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hST hmF.1)]; exact hSc)
          (by rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hTL (Finset.mem_erase.mp h).2 hyF.1),
                  Finset.card_erase_of_mem hmF.1, hTc]; omega)
          hHc (by rw [Finset.card_erase_of_mem hyF.1, hLc, Nat.add_sub_cancel])
          (indep_insert_vertex hSi hmF.2)
          (indep_insert_vertex
            (fun a ha b hb => hTi a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)
            (fun b hb => hyF.2 b (Finset.mem_erase.mp hb).2))
          hHi (fun a ha b hb => hLi a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)
    | nil =>
      have hLseeT : ∀ y ∈ L, ∃ z ∈ T, G.Adj y z := fun y hy => by
        by_contra hno; push Not at hno
        have hm : y ∈ (L.filter (fun y => ∀ z ∈ T, ¬ G.Adj y z)).sort (· ≤ ·) :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hy, hno⟩)
        rw [h2L] at hm; simp at hm
      cases h3L : (L.filter (fun y => ∀ z ∈ H, ¬ G.Adj y z)).sort (· ≤ ·) with
      | cons y _ =>
        cases h3H : (H.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) with
        | nil => exact absurd h3H hMovH_ne
        | cons mH _ =>
          have hyF_mem : y ∈ L.filter (fun y => ∀ z ∈ H, ¬ G.Adj y z) :=
            (Finset.mem_sort (· ≤ ·)).mp (by rw [h3L]; exact List.mem_cons_self)
          have hyF := Finset.mem_filter.mp hyF_mem
          have hmF_mem : mH ∈ H.filter (fun mH => ∀ z ∈ S, ¬ G.Adj mH z) :=
            (Finset.mem_sort (· ≤ ·)).mp (by rw [h3H]; exact List.mem_cons_self)
          have hmF := Finset.mem_filter.mp hmF_mem
          have hcov4 : insert mH S ∪ T ∪ insert y (H.erase mH) ∪ L.erase y = V := by
            rw [← hcov]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hzm : z = mH
            · subst hzm; simp [hmF.1]
            · by_cases hzy : z = y
              · subst hzy; simp [hyF.1]
              · simp [hzm, hzy]
          refine colorOfFourSets_spec G hcov4
            (Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_right.mp hTH hmF.1, hST⟩)
            (Finset.disjoint_insert_left.mpr ⟨fun h => by
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact Finset.disjoint_left.mp hHL hmF.1 (h1 ▸ hyF.1)
                · exact (Finset.mem_erase.mp h2).1 rfl,
              Finset.disjoint_insert_right.mpr ⟨Finset.disjoint_right.mp hSL hyF.1,
                Disjoint.mono Subset.rfl (Finset.erase_subset mH H) hSH⟩⟩)
            (Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp hHL hmF.1 (Finset.mem_erase.mp h).2,
              Disjoint.mono Subset.rfl (Finset.erase_subset y L) hSL⟩)
            (Finset.disjoint_insert_right.mpr ⟨Finset.disjoint_right.mp hTL hyF.1,
              Disjoint.mono Subset.rfl (Finset.erase_subset mH H) hTH⟩)
            (Disjoint.mono Subset.rfl (Finset.erase_subset y L) hTL)
            (Finset.disjoint_insert_left.mpr ⟨fun h => (Finset.mem_erase.mp h).1 rfl,
              Disjoint.mono (Finset.erase_subset mH H) (Finset.erase_subset y L) hHL⟩)
            (by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hSH hmF.1)]; exact hSc)
            hTc
            (by rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hHL (Finset.mem_erase.mp h).2 hyF.1),
                    Finset.card_erase_of_mem hmF.1, hHc]; omega)
            (by rw [Finset.card_erase_of_mem hyF.1, hLc, Nat.add_sub_cancel])
            (indep_insert_vertex hSi hmF.2) hTi
            (indep_insert_vertex
              (fun a ha b hb => hHi a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)
              (fun b hb => hyF.2 b (Finset.mem_erase.mp hb).2))
            (fun a ha b hb => hLi a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)
      | nil =>
        have hLseeH : ∀ y ∈ L, ∃ z ∈ H, G.Adj y z := fun y hy => by
          by_contra hno; push Not at hno
          have hm : y ∈ (L.filter (fun y => ∀ z ∈ H, ¬ G.Adj y z)).sort (· ≤ ·) :=
            (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hy, hno⟩)
          rw [h3L] at hm; simp at hm
        cases h4 : ((T.filter (fun x => ∀ z ∈ S, ¬ G.Adj x z)).sort (· ≤ ·)).findSome? (fun x =>
            (orientTwoColor G (T.erase x ∪ L) s).map (fun P => colorOfFourSets (insert x S) H P)) with
        | some c =>
          obtain ⟨x, hxm, hxeq⟩ := List.exists_of_findSome?_eq_some h4
          have hxF := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hxm)
          have hor := orientTwoColor_spec G (T.erase x ∪ L) s
          cases hP : orientTwoColor G (T.erase x ∪ L) s with
          | none => rw [hP] at hxeq; simp at hxeq
          | some P =>
            rw [hP] at hxeq hor; simp only [Option.map_some, Option.some.injEq] at hxeq; subst hxeq
            refine hbuild_orient x (insert x S) H P hxF.1 ?_
              (Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hTH hxF.1, hSH⟩)
              (Finset.disjoint_insert_left.mpr ⟨fun h => by
                  rcases Finset.mem_union.mp h with h1 | h2
                  · exact (Finset.mem_erase.mp h1).1 rfl
                  · exact Finset.disjoint_left.mp hTL hxF.1 h2,
                Finset.disjoint_union_right.mpr ⟨Disjoint.mono Subset.rfl (Finset.erase_subset x T) hST, hSL⟩⟩)
              (Finset.disjoint_union_right.mpr ⟨Disjoint.mono Subset.rfl (Finset.erase_subset x T) hTH.symm, hHL⟩)
              (by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hST hxF.1)]; exact hSc) hHc
              (indep_insert_vertex hSi hxF.2)
              hHi hor.1 hor.2.1 hor.2.2.1 hor.2.2.2
            · rw [← hcov]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              by_cases hzx : z = x
              · subst hzx; simp [hxF.1]
              · tauto
        | none =>
          cases hHwit : (H.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) with
          | nil => exact absurd hHwit hMovH_ne
          | cons mH _ =>
            have hmHF_mem : mH ∈ H.filter (fun mH => ∀ z ∈ S, ¬ G.Adj mH z) :=
              (Finset.mem_sort (· ≤ ·)).mp (by rw [hHwit]; exact List.mem_cons_self)
            have hmHF := Finset.mem_filter.mp hmHF_mem
            dsimp only
            cases h5 : ((T.filter (fun x => ∀ z ∈ H, ¬ G.Adj x z)).sort (· ≤ ·)).findSome? (fun x =>
                (orientTwoColor G (T.erase x ∪ L) s).map (fun P =>
                  colorOfFourSets (insert mH S) (insert x (H.erase mH)) P)) with
            | some c =>
              obtain ⟨x, hxm, hxeq⟩ := List.exists_of_findSome?_eq_some h5
              have hxF := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hxm)
              have hor := orientTwoColor_spec G (T.erase x ∪ L) s
              cases hP : orientTwoColor G (T.erase x ∪ L) s with
              | none => rw [hP] at hxeq; simp at hxeq
              | some P =>
                rw [hP] at hxeq hor; simp only [Option.map_some, Option.some.injEq] at hxeq; subst hxeq
                refine hbuild_orient x (insert mH S) (insert x (H.erase mH)) P hxF.1 ?_
                  (Finset.disjoint_insert_left.mpr ⟨fun h => by
                      rcases Finset.mem_insert.mp h with h1 | h2
                      · exact Finset.disjoint_left.mp hTH hxF.1 (h1 ▸ hmHF.1)
                      · exact (Finset.mem_erase.mp h2).1 rfl,
                    Finset.disjoint_insert_right.mpr ⟨Finset.disjoint_right.mp hST hxF.1,
                      Disjoint.mono Subset.rfl (Finset.erase_subset mH H) hSH⟩⟩)
                  (Finset.disjoint_insert_left.mpr ⟨fun h => by
                      rcases Finset.mem_union.mp h with h1 | h2
                      · exact Finset.disjoint_right.mp hTH hmHF.1 (Finset.mem_erase.mp h1).2
                      · exact Finset.disjoint_left.mp hHL hmHF.1 h2,
                    Finset.disjoint_union_right.mpr ⟨Disjoint.mono Subset.rfl (Finset.erase_subset x T) hST, hSL⟩⟩)
                  (Finset.disjoint_insert_left.mpr ⟨fun h => by
                      rcases Finset.mem_union.mp h with h1 | h2
                      · exact (Finset.mem_erase.mp h1).1 rfl
                      · exact Finset.disjoint_left.mp hTL hxF.1 h2,
                    Finset.disjoint_union_right.mpr ⟨Disjoint.mono (Finset.erase_subset mH H) (Finset.erase_subset x T) hTH.symm,
                      Disjoint.mono (Finset.erase_subset mH H) Subset.rfl hHL⟩⟩)
                  (by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hSH hmHF.1)]; exact hSc)
                  (by rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hTH hxF.1 (Finset.mem_erase.mp h).2),
                          Finset.card_erase_of_mem hmHF.1, hHc]; omega)
                  (indep_insert_vertex hSi hmHF.2)
                  (indep_insert_vertex
                    (fun a ha b hb => hHi a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)
                    (fun b hb => hxF.2 b (Finset.mem_erase.mp hb).2))
                  hor.1 hor.2.1 hor.2.2.1 hor.2.2.2
                · rw [← hcov]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                  by_cases hzm : z = mH
                  · subst hzm; simp [hmHF.1]
                  · by_cases hzx : z = x
                    · subst hzx; simp [hxF.1]
                    · tauto
            | none =>
              refine ⟨fun y hy => ⟨hLseeS y hy, hLseeT y hy, hLseeH y hy⟩, fun x hxT hmov => ?_⟩
              rcases hmov with hnoS | hnoH
              · have hnone := List.findSome?_eq_none_iff.mp h4 x ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hxT, hnoS⟩))
                have hor := orientTwoColor_spec G (T.erase x ∪ L) s
                cases hP : orientTwoColor G (T.erase x ∪ L) s with
                | some _ => rw [hP] at hnone; simp at hnone
                | none => rw [hP] at hor; exact hor
              · have hnone := List.findSome?_eq_none_iff.mp h5 x ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hxT, hnoH⟩))
                have hor := orientTwoColor_spec G (T.erase x ∪ L) s
                cases hP : orientTwoColor G (T.erase x ∪ L) s with
                | some _ => rw [hP] at hnone; simp at hnone
                | none => rw [hP] at hor; exact hor

/-- **Lemma 7.9 (`lem:threefull`) algorithm**: repairs three accessible classes `(S, X, H, L)`
where both `X` and `H` point directly to `S`, using export trials, balanced `L ∪ H` path
switching guided by Hall matching (`findDistinctReps`), and a second round of exports from `X`. -/
def solveThreeAcc (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S X H L : Finset (Fin N)) (s : ℕ) : Option (Fin N → Fin 4) :=
  match tryThreeAccExports G S X H L s with
  | some c => some c
  | none =>
    match tryThreeAccExports G S H X L s with
    | some c => some c
    | none =>
      let comps := componentsOf G (H ∪ L)
      -- Collect components `C` containing a vertex `y ∈ C ∩ L` with `degIn G X y = 2`!
      let badComps := comps.filter (fun C => decide (∃ y ∈ C ∩ L, degIn G X y = 2))
      -- For each `C ∈ badComps`, extract `(yEnd, hEnd)` (unique degree-1 endpoints in `C ∩ L` and `C ∩ H`)
      let yEnd : Finset (Fin N) → Option (Fin N) := fun C =>
        ((C ∩ L).filter (fun y => degIn G C y = 1)).sort (· ≤ ·) |>.head?
      let hEnd : Finset (Fin N) → Option (Fin N) := fun C =>
        ((C ∩ H).filter (fun h => degIn G C h = 1)).sort (· ≤ ·) |>.head?
      let easySwitch := badComps.filter (fun C =>
        match hEnd C with
        | some he => decide (degIn G X he ≤ 1)
        | none => false)
      let listed := badComps.filter (fun C =>
        match hEnd C with
        | some he => decide (2 ≤ degIn G X he)
        | none => false)
      let lists : Fin listed.length → Finset (Fin N) := fun k =>
        let C := listed[k.val]'k.isLt
        let nY := match yEnd C with | some ye => nbrsIn G X ye | none => ∅
        let nH := match hEnd C with | some he => nbrsIn G X he | none => ∅
        nY ∪ nH
      match findDistinctReps lists with
      | none => none
      | some rep =>
        let matchedSwitch : List (Finset (Fin N)) :=
          (List.finRange listed.length).filterMap (fun k =>
            let C := listed[k.val]'k.isLt
            match yEnd C with
            | some ye => if rep k ∈ nbrsIn G X ye then none else some C
            | none => none)
        let swUnion : Finset (Fin N) := (easySwitch ++ matchedSwitch).foldr (· ∪ ·) ∅
        let H' := (H \ swUnion) ∪ (L ∩ swUnion)
        let L' := (L \ swUnion) ∪ (H ∩ swUnion)
        tryThreeAccExports G S X H' L' s

set_option maxHeartbeats 2400000 in
/-- **Lemma 7.9 (`lem:threefull`)**: under `Δ(G[V]) ≤ 4`, if `(S, X, H, L)` partition `V` into
independent sets of sizes `(s - 1, s, s, s + 1)` with both `X` and `H` pointing directly to `S`,
`solveThreeAcc G S X H L s` ALWAYS returns `some c` with `IsEqualOn G V 4 c`! -/
theorem solveThreeAcc_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V S X H L : Finset (Fin N)} {s : ℕ}
    (hcov : S ∪ X ∪ H ∪ L = V)
    (hSX : Disjoint S X) (hSH : Disjoint S H) (hSL : Disjoint S L)
    (hXH : Disjoint X H) (hXL : Disjoint X L) (hHL : Disjoint H L)
    (hSi : IsIndep G S) (hXi : IsIndep G X) (hHi : IsIndep G H) (hLi : IsIndep G L)
    (hSc : S.card + 1 = s) (hXc : X.card = s) (hHc : H.card = s) (hLc : L.card = s + 1)
    (hDeg4 : ∀ v ∈ V, degIn G V v ≤ 4)
    (hMovX_S : (X.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).Nonempty)
    (hMovH_S : (H.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).Nonempty) :
    ∃ c : Fin N → Fin 4, solveThreeAcc G S X H L s = some c ∧ IsEqualOn G V 4 c := by
  have hSV : S ⊆ V := hcov ▸ Subset.trans Finset.subset_union_left (Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hXV : X ⊆ V := hcov ▸ Subset.trans Finset.subset_union_right (Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hHV : H ⊆ V := hcov ▸ Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hLV : L ⊆ V := hcov ▸ Finset.subset_union_right
  have hcov_swap : S ∪ H ∪ X ∪ L = V := by
    rw [← hcov]; ext z; simp only [Finset.mem_union]; tauto
  unfold solveThreeAcc
  have ht1 := tryThreeAccExports_spec G hcov hSX hSH hSL hXH hXL hHL hSi hXi hHi hLi hSc hXc hHc hLc hMovX_S hMovH_S
  cases he1 : tryThreeAccExports G S X H L s with
  | some c => rw [he1] at ht1; exact ⟨c, rfl, ht1⟩
  | none =>
    rw [he1] at ht1
    dsimp only
    have ht2 := tryThreeAccExports_spec G hcov_swap hSH hSX hSL hXH.symm hHL hXL hSi hHi hXi hLi hSc hHc hXc hLc hMovH_S hMovX_S
    cases he2 : tryThreeAccExports G S H X L s with
    | some c => rw [he2] at ht2; exact ⟨c, rfl, ht2⟩
    | none =>
      rw [he2] at ht2
      dsimp only
      obtain ⟨hLsee, _⟩ := ht1
      obtain ⟨_, hNoBalH⟩ := ht2
      -- Degree bounds for `y ∈ L`: sees `S, X, H`, so `degIn G X y + degIn G H y ≤ 3`, both in `{1, 2}`!
      have hLdeg_sum : ∀ y ∈ L, 1 ≤ degIn G X y ∧ 1 ≤ degIn G H y ∧ degIn G X y + degIn G H y ≤ 3 := by
        intro y hy
        obtain ⟨⟨zS, hzS, hyzS⟩, ⟨zX, hzX, hyzX⟩, ⟨zH, hzH, hyzH⟩⟩ := hLsee y hy
        have h1X : 1 ≤ degIn G X y := Finset.card_pos.mpr ⟨zX, (mem_nbrsIn G).mpr ⟨hzX, hyzX⟩⟩
        have h1H : 1 ≤ degIn G H y := Finset.card_pos.mpr ⟨zH, (mem_nbrsIn G).mpr ⟨hzH, hyzH⟩⟩
        have hsub : insert zS (nbrsIn G X y ∪ nbrsIn G H y) ⊆ nbrsIn G V y := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (mem_nbrsIn G).mpr ⟨hSV hzS, hyzS⟩
          · rcases Finset.mem_union.mp hz' with h | h
            · exact (mem_nbrsIn G).mpr ⟨hXV ((mem_nbrsIn G).mp h).1, ((mem_nbrsIn G).mp h).2⟩
            · exact (mem_nbrsIn G).mpr ⟨hHV ((mem_nbrsIn G).mp h).1, ((mem_nbrsIn G).mp h).2⟩
        have hdisj_XH : Disjoint (nbrsIn G X y) (nbrsIn G H y) :=
          Disjoint.mono (fun _ h => ((mem_nbrsIn G).mp h).1) (fun _ h => ((mem_nbrsIn G).mp h).1) hXH
        have hzSnot : zS ∉ nbrsIn G X y ∪ nbrsIn G H y := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact Finset.disjoint_left.mp hSX hzS ((mem_nbrsIn G).mp h1).1
          · exact Finset.disjoint_left.mp hSH hzS ((mem_nbrsIn G).mp h2).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hzSnot, Finset.card_union_of_disjoint hdisj_XH] at hle
        have h4 := hDeg4 y (hLV hy); unfold degIn at h4 h1X h1H ⊢; omega
      -- Set up `MovH` for `lem_largepath` on `(H, L)`:
      let MovH := H.filter (fun u => (∀ z ∈ S, ¬ G.Adj u z) ∨ (∀ z ∈ X, ¬ G.Adj u z))
      have hMovH_ne : MovH.Nonempty := by
        obtain ⟨u, hu⟩ := hMovH_S
        have ⟨huH, huNoS⟩ := Finset.mem_filter.mp hu
        exact ⟨u, Finset.mem_filter.mpr ⟨huH, Or.inl huNoS⟩⟩
      have hImmovH_deg : ∀ h ∈ H \ MovH, degIn G L h ≤ 2 ∧ 1 ≤ degIn G X h ∧ degIn G X h + degIn G L h ≤ 3 := by
        intro h hh
        have ⟨hhH, hhNotM⟩ := Finset.mem_sdiff.mp hh
        have hseeS : ∃ z ∈ S, G.Adj h z := by
          by_contra hno; push Not at hno; exact hhNotM (Finset.mem_filter.mpr ⟨hhH, Or.inl hno⟩)
        have hseeX : ∃ z ∈ X, G.Adj h z := by
          by_contra hno; push Not at hno; exact hhNotM (Finset.mem_filter.mpr ⟨hhH, Or.inr hno⟩)
        obtain ⟨zS, hzS, hhzS⟩ := hseeS
        obtain ⟨zX, hzX, hhzX⟩ := hseeX
        have h1X : 1 ≤ degIn G X h := Finset.card_pos.mpr ⟨zX, (mem_nbrsIn G).mpr ⟨hzX, hhzX⟩⟩
        have hsub : insert zS (nbrsIn G X h ∪ nbrsIn G L h) ⊆ nbrsIn G V h := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (mem_nbrsIn G).mpr ⟨hSV hzS, hhzS⟩
          · rcases Finset.mem_union.mp hz' with h1 | h2
            · exact (mem_nbrsIn G).mpr ⟨hXV ((mem_nbrsIn G).mp h1).1, ((mem_nbrsIn G).mp h1).2⟩
            · exact (mem_nbrsIn G).mpr ⟨hLV ((mem_nbrsIn G).mp h2).1, ((mem_nbrsIn G).mp h2).2⟩
        have hdisj_XL : Disjoint (nbrsIn G X h) (nbrsIn G L h) :=
          Disjoint.mono (fun _ a => ((mem_nbrsIn G).mp a).1) (fun _ a => ((mem_nbrsIn G).mp a).1) hXL
        have hzSnot : zS ∉ nbrsIn G X h ∪ nbrsIn G L h := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp hSX hzS ((mem_nbrsIn G).mp h1).1
          · exact Finset.disjoint_left.mp hSL hzS ((mem_nbrsIn G).mp h2).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hzSnot, Finset.card_union_of_disjoint hdisj_XL] at hle
        have h4 := hDeg4 h (hHV hhH); unfold degIn at h4 h1X ⊢; omega
      obtain ⟨hprops, hpw, hcov_HL⟩ := componentsOf_spec G (H ∪ L)
      set comps := componentsOf G (H ∪ L)
      set badComps := comps.filter (fun C => decide (∃ y ∈ C ∩ L, degIn G X y = 2))
      set yEnd : Finset (Fin N) → Option (Fin N) := fun C =>
        ((C ∩ L).filter (fun y => degIn G C y = 1)).sort (· ≤ ·) |>.head?
      set hEnd : Finset (Fin N) → Option (Fin N) := fun C =>
        ((C ∩ H).filter (fun h => degIn G C h = 1)).sort (· ≤ ·) |>.head?
      -- Apply `lem_largepath` to EVERY `C ∈ badComps`!
      have hbad_spec : ∀ C ∈ badComps,
          C ∈ comps ∧ Disjoint C MovH ∧ (C ∩ L).card = (C ∩ H).card ∧
          ∃ ye ∈ C ∩ L, ∃ he ∈ C ∩ H,
            yEnd C = some ye ∧ hEnd C = some he ∧
            degIn G X ye = 2 ∧
            (∀ y ∈ C ∩ L, y ≠ ye → degIn G X y = 1) ∧
            (∀ h ∈ C ∩ H, 1 ≤ degIn G C h) ∧
            (∀ h ∈ C ∩ H, h ≠ he → degIn G X h = 1) ∧
            1 ≤ degIn G X he ∧ degIn G X he ≤ 2 := by
        intro C hCbad
        have hCm : C ∈ comps := (List.mem_filter.mp hCbad).1
        have hexY : ∃ y ∈ C ∩ L, degIn G X y = 2 := by
          simpa only [decide_eq_true_eq] using (List.mem_filter.mp hCbad).2
        obtain ⟨y0, hy0CL, hy0X2⟩ := hexY
        have ⟨hy0C, hy0L⟩ := Finset.mem_inter.mp hy0CL
        obtain ⟨hCsub, _, hCcl, hCconn⟩ := hprops C hCm
        have hy0H1 : degIn G H y0 = 1 := by have := hLdeg_sum y0 hy0L; omega
        have hLdegH : ∀ y ∈ L, 1 ≤ degIn G H y ∧ degIn G H y ≤ 2 := fun y hy => by
          have := hLdeg_sum y hy; omega
        have hlp := lem_largepath G hHL hHi hLi (by omega) hLdegH
          (Finset.filter_subset _ _) hMovH_ne (fun h hh => (hImmovH_deg h hh).1)
          (fun m hm => by
            simpa only [hHc] using hNoBalH m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)
          hCsub hCcl hCconn hy0C hy0L hy0H1
        obtain ⟨hdisjM, hbal, hL_uniq, he, hheCH, hhe1, hH_uniq⟩ := hlp
        have hdegC_L : ∀ y ∈ C ∩ L, degIn G C y = degIn G H y := fun y hy => by
          have ⟨hyC, hyL⟩ := Finset.mem_inter.mp hy
          unfold degIn; congr 1; ext z; simp only [mem_nbrsIn]
          constructor
          · rintro ⟨hzC, hyz⟩
            rcases Finset.mem_union.mp (hCsub hzC) with hH | hL
            · exact ⟨hH, hyz⟩
            · exact absurd hyz (hLi y hyL z hL)
          · rintro ⟨hzH, hyz⟩
            exact ⟨hCcl y hyC z (Finset.mem_union_left L hzH) hyz, hyz⟩
        have hdegC_H : ∀ h ∈ C ∩ H, degIn G C h = degIn G L h := fun h hh => by
          have ⟨hhC, hhH⟩ := Finset.mem_inter.mp hh
          unfold degIn; congr 1; ext z; simp only [mem_nbrsIn]
          constructor
          · rintro ⟨hzC, hhz⟩
            rcases Finset.mem_union.mp (hCsub hzC) with hH | hL
            · exact absurd hhz (hHi h hhH z hH)
            · exact ⟨hL, hhz⟩
          · rintro ⟨hzL, hhz⟩
            exact ⟨hCcl h hhC z (Finset.mem_union_right H hzL) hhz, hhz⟩
        have hyEnd_eq : yEnd C = some y0 := by
          have hfilt : (C ∩ L).filter (fun y => degIn G C y = 1) = {y0} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hyCL, hy1⟩
              by_contra hne; have := hL_uniq y hyCL hne; omega
            · intro hy
              subst y
              exact ⟨hy0CL, (hdegC_L y0 hy0CL).trans hy0H1⟩
          unfold yEnd
          rw [hfilt, Finset.sort_singleton]
          rfl
        have hhEnd_eq : hEnd C = some he := by
          have hfilt : (C ∩ H).filter (fun h => degIn G C h = 1) = {he} := by
            ext h; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hhCH, hh1⟩
              by_contra hne; have := hH_uniq h hhCH hne; omega
            · rintro rfl; exact ⟨hheCH, hhe1⟩
          unfold hEnd
          rw [hfilt, Finset.sort_singleton]
          rfl
        have hhe_immov : he ∈ H \ MovH := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hheCH).2,
          Finset.disjoint_left.mp hdisjM (Finset.mem_inter.mp hheCH).1⟩
        have hhe_deg := hImmovH_deg he hhe_immov
        have hhe_L1 : degIn G L he = 1 := (hdegC_H he hheCH).symm.trans hhe1
        refine ⟨hCm, hdisjM, hbal, y0, hy0CL, he, hheCH, hyEnd_eq, hhEnd_eq, hy0X2, ?_, ?_, ?_, hhe_deg.2.1, by omega⟩
        · intro y hyCL hne
          have h2 : degIn G H y = 2 := (hdegC_L y hyCL).symm.trans (hL_uniq y hyCL hne)
          have := hLdeg_sum y (Finset.mem_inter.mp hyCL).2; omega
        · intro h hhCH
          by_cases hheq : h = he
          · subst hheq; omega
          · have := hH_uniq h hhCH hheq; omega
        · intro h hhCH hne
          have hh_immov : h ∈ H \ MovH := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hhCH).2,
            Finset.disjoint_left.mp hdisjM (Finset.mem_inter.mp hhCH).1⟩
          have h2 : degIn G L h = 2 := (hdegC_H h hhCH).symm.trans (hH_uniq h hhCH hne)
          have := hImmovH_deg h hh_immov; omega
      set easySwitch := badComps.filter (fun C =>
        match hEnd C with | some he => decide (degIn G X he ≤ 1) | none => false)
      set listed := badComps.filter (fun C =>
        match hEnd C with | some he => decide (2 ≤ degIn G X he) | none => false)
      set lists : Fin listed.length → Finset (Fin N) := fun k =>
        let C := listed[k.val]'k.isLt
        let nY := match yEnd C with | some ye => nbrsIn G X ye | none => ∅
        let nH := match hEnd C with | some he => nbrsIn G X he | none => ∅
        nY ∪ nH
      have listed_mem (k : Fin listed.length) :
          listed[k.val]'k.isLt ∈ badComps ∧
          (match hEnd (listed[k.val]'k.isLt) with
           | some he => decide (2 ≤ degIn G X he)
           | none => false) = true := by
        have hk : listed[k.val]'k.isLt ∈ listed := List.getElem_mem (l := listed) k.isLt
        exact List.mem_filter.mp hk
      -- Pairwise disjointness of `listed`:
      have hpw_bad : badComps.Pairwise Disjoint := hpw.filter _
      have hpw_listed : listed.Pairwise Disjoint := hpw_bad.filter _
      have hpw_idx : ∀ k1 k2 : Fin listed.length, k1 ≠ k2 →
          Disjoint (listed[k1.val]'k1.isLt) (listed[k2.val]'k2.isLt) := by
        have hpw_get := List.pairwise_iff_getElem.mp hpw_listed
        intro k1 k2 hne
        have hne' : k1.val ≠ k2.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact hpw_get k1.1 k2.1 k1.isLt k2.isLt hlt
        · exact (hpw_get k2.1 k1.1 k2.isLt k1.isLt hgt).symm
      -- Verify Hall's condition for `lists : Fin listed.length → Finset (Fin N)` (`4 * |I| ≤ 4 * |⋃_{k ∈ I} lists k|`)!
      have hHall : ∀ I : Finset (Fin listed.length), I.card ≤ (I.biUnion lists).card := by
        intro I
        let endPair : Fin listed.length → Finset (Fin N) := fun k =>
          match yEnd (listed[k.val]'k.isLt), hEnd (listed[k.val]'k.isLt) with
          | some ye, some he => {ye, he}
          | _, _ => ∅
        have hend_spec : ∀ k : Fin listed.length,
            endPair k ⊆ listed[k.val]'k.isLt ∧ (endPair k).card = 2 ∧
            ∀ z ∈ endPair k, z ∈ V ∧ degIn G X z = 2 ∧ (k ∈ I → nbrsIn G X z ⊆ I.biUnion lists) := by
          intro k
          obtain ⟨hk_bad, hk_ge2⟩ := listed_mem k
          obtain ⟨_, _, _, ye, hyeCL, he, hheCH, hyeEq, hheEq, hyeX2, _, _, _, _, hheX2⟩ :=
            hbad_spec (listed[k.val]'k.isLt) hk_bad
          have hhe_ge : 2 ≤ degIn G X he := by
            simpa only [hheEq, decide_eq_true_eq] using hk_ge2
          have hheXeq2 : degIn G X he = 2 := le_antisymm hheX2 hhe_ge
          have hne_yh : ye ≠ he := fun h =>
            Finset.disjoint_left.mp hHL (Finset.mem_inter.mp hheCH).2 (h ▸ (Finset.mem_inter.mp hyeCL).2)
          have hep : endPair k = {ye, he} := by simp [endPair, hyeEq, hheEq]
          have hlist_eq : lists k = nbrsIn G X ye ∪ nbrsIn G X he := by simp [lists, hyeEq, hheEq]
          have hsub : endPair k ⊆ listed[k.val]'k.isLt := by
            rw [hep]
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact (Finset.mem_inter.mp hyeCL).1
            · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_inter.mp hheCH).1
          refine ⟨hsub, by rw [hep, Finset.card_pair hne_yh], ?_⟩
          have hsubI (hkI : k ∈ I) : nbrsIn G X ye ∪ nbrsIn G X he ⊆ I.biUnion lists := by
            rw [← hlist_eq]
            exact Finset.subset_biUnion_of_mem lists hkI
          intro z hz; rw [hep] at hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ⟨hLV (Finset.mem_inter.mp hyeCL).2, hyeX2, fun hkI =>
              Subset.trans Finset.subset_union_left (hsubI hkI)⟩
          · rw [Finset.mem_singleton.mp hz']
            exact ⟨hHV (Finset.mem_inter.mp hheCH).2, hheXeq2, fun hkI =>
              Subset.trans Finset.subset_union_right (hsubI hkI)⟩
        set Ends := I.biUnion endPair
        set U := I.biUnion lists
        have hpw_end : (I : Set (Fin listed.length)).PairwiseDisjoint endPair := fun k1 _ k2 _ hne =>
          Disjoint.mono (hend_spec k1).1 (hend_spec k2).1 (hpw_idx k1 k2 hne)
        have hEnds_card : Ends.card = 2 * I.card := by
          rw [Finset.card_biUnion hpw_end, Finset.sum_congr rfl (fun k _ => (hend_spec k).2.1),
              Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        have hU_sub_X : U ⊆ X := by
          intro x hx; obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
          have hk_bad : listed[k.val]'k.isLt ∈ badComps := (listed_mem k).1
          obtain ⟨_, _, _, ye, _, he, _, hyeEq, hheEq, _⟩ := hbad_spec (listed[k.val]'k.isLt) hk_bad
          simp only [lists, hyeEq, hheEq, Finset.mem_union] at hxk
          rcases hxk with h | h <;> exact ((mem_nbrsIn G).mp h).1
        have hEnds_sub_V : Ends ⊆ V := fun z hz => by
          obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hz; exact ((hend_spec k).2.2 z hzk).1
        -- Double counting edges between `Ends` and `U`: `4 * I.card = 2 * Ends.card = ∑ z ∈ Ends, degIn G U z = ∑ x ∈ U, degIn G Ends x ≤ 4 * U.card`!
        have hdeg_z : ∀ z ∈ Ends, degIn G U z = 2 := fun z hz => by
          obtain ⟨k, hkI, hzk⟩ := Finset.mem_biUnion.mp hz
          have ⟨_, hdegX, hsubU⟩ := (hend_spec k).2.2 z hzk
          have hEq : nbrsIn G U z = nbrsIn G X z := by
            ext x; simp only [mem_nbrsIn]
            exact ⟨fun ⟨hxU, hzx⟩ => ⟨hU_sub_X hxU, hzx⟩,
                   fun ⟨hxX, hzx⟩ => ⟨hsubU hkI ((mem_nbrsIn G).mpr ⟨hxX, hzx⟩), hzx⟩⟩
          unfold degIn; rw [hEq]; exact hdegX
        have hsum_dbl : 4 * I.card ≤ 4 * U.card := by
          calc 4 * I.card = 2 * Ends.card := by rw [hEnds_card]; omega
            _ = ∑ _z ∈ Ends, 2 := by simp [Nat.mul_comm]
            _ = ∑ z ∈ Ends, degIn G U z := Finset.sum_congr rfl (fun z hz => (hdeg_z z hz).symm)
            _ = ∑ z ∈ Ends, ∑ x ∈ U, if G.Adj z x then 1 else 0 :=
                Finset.sum_congr rfl (fun z _ => by unfold degIn nbrsIn; rw [Finset.card_filter])
            _ = ∑ x ∈ U, ∑ z ∈ Ends, if G.Adj z x then 1 else 0 := Finset.sum_comm
            _ = ∑ x ∈ U, degIn G Ends x := Finset.sum_congr rfl (fun x _ => by
                unfold degIn nbrsIn; rw [Finset.card_filter]
                exact Finset.sum_congr rfl (fun z _ => by simp [G.adj_comm]))
            _ ≤ ∑ _x ∈ U, 4 := Finset.sum_le_sum (fun x hx => le_trans (degIn_mono G hEnds_sub_V x) (hDeg4 x (hXV (hU_sub_X hx))))
            _ = 4 * U.card := by simp [Nat.mul_comm]
        exact Nat.le_of_mul_le_mul_left hsum_dbl (by decide : 0 < 4)
      -- Now run `findDistinctReps lists` and perform the switch!
      cases hrep : findDistinctReps lists with
      | none =>
        obtain ⟨f, hf, _, _⟩ := (findDistinctReps_spec lists).2 hHall
        rw [hrep] at hf
        cases hf
      | some rep =>
        obtain ⟨hrep_inj, hrep_mem⟩ := (findDistinctReps_spec lists).1 rep hrep
        dsimp only
        set matchedSwitch : List (Finset (Fin N)) :=
          (List.finRange listed.length).filterMap (fun k =>
            let C := listed[k.val]'k.isLt
            match yEnd C with
            | some ye => if rep k ∈ nbrsIn G X ye then none else some C
            | none => none)
        set swList := easySwitch ++ matchedSwitch
        set swUnion : Finset (Fin N) := swList.foldr (· ∪ ·) ∅
        let H' := (H \ swUnion) ∪ (L ∩ swUnion)
        let L' := (L \ swUnion) ∪ (H ∩ swUnion)
        have hmem_foldr : ∀ (ls : List (Finset (Fin N))) (z : Fin N),
            z ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ ls, z ∈ C := fun ls z => by
          induction ls with | nil => simp | cons C tl ih => simp [ih]
        -- Every `C ∈ swList` is in `badComps`!
        have hsw_bad : ∀ C ∈ swList, C ∈ badComps := by
          intro C hC; rcases List.mem_append.mp hC with hE | hM
          · exact (List.mem_filter.mp hE).1
          · obtain ⟨k, _, hkEq⟩ := List.mem_filterMap.mp hM
            have hk_bad : listed[k.val]'k.isLt ∈ badComps := (listed_mem k).1
            obtain ⟨_, _, _, ye, _, _, _, hyeEq, _⟩ := hbad_spec (listed[k.val]'k.isLt) hk_bad
            simp only [hyeEq] at hkEq
            by_cases h : rep k ∈ nbrsIn G X ye
            · rw [ite_eq_left h] at hkEq
              cases hkEq
            · rw [ite_eq_right h] at hkEq
              rw [← Option.some.inj hkEq]
              exact hk_bad
        have hsw_closed : ∀ u ∈ swUnion, ∀ v ∈ H ∪ L, G.Adj u v → v ∈ swUnion := by
          intro u hu v hv huv
          obtain ⟨C, hCm, huC⟩ := (hmem_foldr swList u).mp hu
          have hvC := (hprops C (hbad_spec C (hsw_bad C hCm)).1).2.2.1 u huC v hv huv
          exact (hmem_foldr swList v).mpr ⟨C, hCm, hvC⟩
        have hsw_bal : (L ∩ swUnion).card = (H ∩ swUnion).card := by
          -- Every component `C ∈ comps` is either contained in `swUnion` or disjoint from `swUnion`!
          have hsub_comps : ∀ (ls : List (Finset (Fin N))),
              (∀ C ∈ ls, C ∈ comps ∧ (C ∩ L).card = (C ∩ H).card) → ls.Pairwise Disjoint →
              (L ∩ ls.foldr (· ∪ ·) ∅).card = (H ∩ ls.foldr (· ∪ ·) ∅).card := by
            intro ls; induction ls with
            | nil => intro _ _; simp
            | cons C tl ih =>
              intro hall hpw_l
              have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpw_l
              have hCdisj : Disjoint C (tl.foldr (· ∪ ·) ∅) := by
                rw [Finset.disjoint_left]; intro z hzC hztl
                obtain ⟨D, hD, hzD⟩ := (hmem_foldr tl z).mp hztl
                exact Finset.disjoint_left.mp (hph D hD) hzC hzD
              simp only [List.foldr_cons, Finset.inter_union_distrib_left]
              rw [Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCdisj),
                  Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCdisj),
                  Finset.inter_comm L C, Finset.inter_comm H C, (hall C List.mem_cons_self).2,
                  ih (fun D hD => hall D (List.mem_cons_of_mem C hD)) hpt]
          -- Replace `swList` by `swComps := comps.filter (fun C => decide (C ∈ swList))` (automatically pairwise disjoint)!
          let swComps := comps.filter (fun C => decide (C ∈ swList))
          have hswU_eq : swUnion = swComps.foldr (· ∪ ·) ∅ := by
            ext z; simp only [swUnion, hmem_foldr, swComps, List.mem_filter, decide_eq_true_eq]
            exact ⟨fun ⟨C, hCm, hzC⟩ => ⟨C, ⟨(hbad_spec C (hsw_bad C hCm)).1, hCm⟩, hzC⟩,
                   fun ⟨C, ⟨_, hCm⟩, hzC⟩ => ⟨C, hCm, hzC⟩⟩
          rw [hswU_eq]
          exact hsub_comps swComps (fun C hC => by
            have ⟨h1, h2⟩ := List.mem_filter.mp hC
            exact ⟨h1, (hbad_spec C (hsw_bad C (of_decide_eq_true h2))).2.2.1⟩) (hpw.filter _)
        -- Basic properties of `(S, X, H', L')`:
        have hHL'_eq : H' ∪ L' = H ∪ L := by
          ext z; simp only [H', L', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          by_cases hsw : z ∈ swUnion
          · simp [hsw, or_comm]
          · simp [hsw]
        have hcov' : S ∪ X ∪ H' ∪ L' = V := by
          rw [Finset.union_assoc (S ∪ X) H' L', hHL'_eq, ← Finset.union_assoc, hcov]
        have hHL'_disj : Disjoint H' L' := by
          rw [Finset.disjoint_left]; intro z hzH' hzL'
          simp only [H', L', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hzH' hzL'
          rcases hzH' with ⟨hzH, hns⟩ | ⟨hzL, hs⟩ <;> rcases hzL' with ⟨hzL', hns'⟩ | ⟨hzH', hs'⟩
          · exact Finset.disjoint_left.mp hHL hzH hzL'
          · exact hns hs'
          · exact hns' hs
          · exact Finset.disjoint_left.mp hHL hzH' hzL
        have hSH' : Disjoint S H' := Disjoint.mono Subset.rfl (by intro z hz; exact hHL'_eq ▸ Finset.mem_union_left L' hz) (Finset.disjoint_union_right.mpr ⟨hSH, hSL⟩)
        have hSL' : Disjoint S L' := Disjoint.mono Subset.rfl (by intro z hz; exact hHL'_eq ▸ Finset.mem_union_right H' hz) (Finset.disjoint_union_right.mpr ⟨hSH, hSL⟩)
        have hXH' : Disjoint X H' := Disjoint.mono Subset.rfl (by intro z hz; exact hHL'_eq ▸ Finset.mem_union_left L' hz) (Finset.disjoint_union_right.mpr ⟨hXH, hXL⟩)
        have hXL' : Disjoint X L' := Disjoint.mono Subset.rfl (by intro z hz; exact hHL'_eq ▸ Finset.mem_union_right H' hz) (Finset.disjoint_union_right.mpr ⟨hXH, hXL⟩)
        have hH'i : IsIndep G H' := by
          intro a ha b hb hab
          rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
          · exact hHi a (Finset.mem_sdiff.mp ha1).1 b (Finset.mem_sdiff.mp hb1).1 hab
          · exact (Finset.mem_sdiff.mp ha1).2 (hsw_closed b (Finset.mem_inter.mp hb2).2 a (Finset.mem_union_left L (Finset.mem_sdiff.mp ha1).1) hab.symm)
          · exact (Finset.mem_sdiff.mp hb1).2 (hsw_closed a (Finset.mem_inter.mp ha2).2 b (Finset.mem_union_left L (Finset.mem_sdiff.mp hb1).1) hab)
          · exact hLi a (Finset.mem_inter.mp ha2).1 b (Finset.mem_inter.mp hb2).1 hab
        have hL'i : IsIndep G L' := by
          intro a ha b hb hab
          rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
          · exact hLi a (Finset.mem_sdiff.mp ha1).1 b (Finset.mem_sdiff.mp hb1).1 hab
          · exact (Finset.mem_sdiff.mp ha1).2 (hsw_closed b (Finset.mem_inter.mp hb2).2 a (Finset.mem_union_right H (Finset.mem_sdiff.mp ha1).1) hab.symm)
          · exact (Finset.mem_sdiff.mp hb1).2 (hsw_closed a (Finset.mem_inter.mp ha2).2 b (Finset.mem_union_right H (Finset.mem_sdiff.mp hb1).1) hab)
          · exact hHi a (Finset.mem_inter.mp ha2).1 b (Finset.mem_inter.mp hb2).1 hab
        have hH'c : H'.card = s := by
          have hd : Disjoint (H \ swUnion) (L ∩ swUnion) := by
            rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
          have hsp : (H \ swUnion).card + (H ∩ swUnion).card = H.card := Finset.card_sdiff_add_card_inter H swUnion
          rw [Finset.card_union_of_disjoint hd, hsw_bal, hsp, hHc]
        have hL'c : L'.card = s + 1 := by
          have hd : Disjoint (L \ swUnion) (H ∩ swUnion) := by
            rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
          have hsp : (L \ swUnion).card + (L ∩ swUnion).card = L.card := Finset.card_sdiff_add_card_inter L swUnion
          rw [Finset.card_union_of_disjoint hd, ← hsw_bal, hsp, hLc]
        have hMovH'_S : (H'.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).Nonempty := by
          obtain ⟨u, hu⟩ := hMovH_S
          have ⟨huH, huNoS⟩ := Finset.mem_filter.mp hu
          have huM : u ∈ MovH := Finset.mem_filter.mpr ⟨huH, Or.inl huNoS⟩
          have huNotSw : u ∉ swUnion := fun hm => by
            obtain ⟨C, hCm, huC⟩ := (hmem_foldr swList u).mp hm
            exact Finset.disjoint_left.mp (hbad_spec C (hsw_bad C hCm)).2.1 huC huM
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huH, huNotSw⟩), huNoS⟩⟩
        -- Run `tryThreeAccExports G S X H' L' s`: it MUST return `some c`!
        have ht3 := tryThreeAccExports_spec G hcov' hSX hSH' hSL' hXH' hXL' hHL'_disj hSi hXi hH'i hL'i
          hSc hXc hH'c hL'c hMovX_S hMovH'_S
        change ∃ c, tryThreeAccExports G S X H' L' s = some c ∧ IsEqualOn G V 4 c
        cases he3 : tryThreeAccExports G S X H' L' s with
        | some c => rw [he3] at ht3; exact ⟨c, rfl, ht3⟩
        | none =>
          exfalso
          rw [he3] at ht3
          obtain ⟨hL'see, hNoBalX'⟩ := ht3
          -- Every `y ∈ L'` with `degIn G X y = 2` is the active end of a unique `k : Fin listed.length` with `rep k ∈ nbrsIn G X y`!
          have hdeg2_rep : ∀ y ∈ L', degIn G X y = 2 → ∃ k : Fin listed.length, y ∈ listed[k.val]'k.isLt ∧ rep k ∈ nbrsIn G X y := by
            intro y hyL' hyX2
            have hyHL : y ∈ H ∪ L := hHL'_eq ▸ Finset.mem_union_right H' hyL'
            obtain ⟨C, hCm, hyC⟩ := (hmem_foldr comps y).mp (hcov_HL.symm ▸ hyHL)
            -- Show `C ∈ listed` (hence `∃ k, listed[k] = C`)!
            have hCbad : C ∈ badComps := by
              rcases Finset.mem_union.mp hyL' with hyLns | hyHsw
              · exact List.mem_filter.mpr ⟨hCm, decide_eq_true ⟨y, Finset.mem_inter.mpr ⟨hyC, (Finset.mem_sdiff.mp hyLns).1⟩, hyX2⟩⟩
              · obtain ⟨C', hC'sw, hyC'⟩ := (hmem_foldr swList y).mp (Finset.mem_inter.mp hyHsw).2
                have hC'm := (hbad_spec C' (hsw_bad C' hC'sw)).1
                have hEq : C = C' := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw hCm hC'm hne) hyC hyC'
                exact hEq ▸ hsw_bad C' hC'sw
            obtain ⟨_, _, _, ye, _, he, _, hyeEq, hheEq, _, hL_oth, _, hH_oth, _, _⟩ := hbad_spec C hCbad
            -- Show `C ∈ listed` (cannot be in `easySwitch`, because if `C ∈ easySwitch`, `C ⊆ swUnion` so `y ∈ C ∩ H`,
            -- and every `h ∈ C ∩ H` has `degIn G X h ≤ 1` when `degIn G X he ≤ 1`, contradicting `hyX2`!)
            have hC_ge2 : 2 ≤ degIn G X he := by
              by_contra hlt
              have hle : degIn G X he ≤ 1 := by omega
              have hCeasy : C ∈ easySwitch := List.mem_filter.mpr ⟨hCbad, by simp [hheEq, hle]⟩
              have hCsw : C ⊆ swUnion := fun z hz => (hmem_foldr swList z).mpr ⟨C, List.mem_append_left _ hCeasy, hz⟩
              rcases Finset.mem_union.mp hyL' with hyLns | hyHsw
              · exact (Finset.mem_sdiff.mp hyLns).2 (hCsw hyC)
              · have hyCH : y ∈ C ∩ H := Finset.mem_inter.mpr ⟨hyC, (Finset.mem_inter.mp hyHsw).1⟩
                by_cases hyhe : y = he
                · subst hyhe; omega
                · have := hH_oth y hyCH hyhe; omega
            have hClisted : C ∈ listed := List.mem_filter.mpr ⟨hCbad, by simp [hheEq, hC_ge2]⟩
            obtain ⟨idx, hidx, hCeq⟩ := List.mem_iff_getElem.mp hClisted
            let k : Fin listed.length := ⟨idx, hidx⟩
            have hlk : listed[k.val]'k.isLt = C := hCeq
            refine ⟨k, by rw [hlk]; exact hyC, ?_⟩
            have hrepm := hrep_mem k
            simp only [lists, hlk, hyeEq, hheEq, Finset.mem_union] at hrepm
            rcases Finset.mem_union.mp hyL' with hyLns | hyHsw
            · -- `y ∈ L \ swUnion`: `y` MUST be `ye` (other `C ∩ L` vertices have `degIn G X = 1`),
              -- AND `C ∉ matchedSwitch`, which means `rep k ∈ nbrsIn G X ye`!
              have hyye : y = ye := by
                by_contra hne; have := hL_oth y (Finset.mem_inter.mpr ⟨hyC, (Finset.mem_sdiff.mp hyLns).1⟩) hne; omega
              subst ye
              by_contra hnot
              have hCmS : C ∈ matchedSwitch := List.mem_filterMap.mpr ⟨k, List.mem_finRange k, by simp [hlk, hyeEq, hnot]⟩
              exact (Finset.mem_sdiff.mp hyLns).2 ((hmem_foldr swList y).mpr ⟨C, List.mem_append_right _ hCmS, hyC⟩)
            · -- `y ∈ H ∩ swUnion`: `y` MUST be `he`, AND `C ∈ swList` (cannot be in `easySwitch` since `degIn G X he ≥ 2`),
              -- so `C ∈ matchedSwitch`, which means `rep k ∉ nbrsIn G X ye`, hence `rep k ∈ nbrsIn G X he`!
              have hyhe : y = he := by
                by_contra hne; have := hH_oth y (Finset.mem_inter.mpr ⟨hyC, (Finset.mem_inter.mp hyHsw).1⟩) hne; omega
              subst he
              obtain ⟨C', hC'sw, hyC'⟩ := (hmem_foldr swList y).mp (Finset.mem_inter.mp hyHsw).2
              have hC'm := (hbad_spec C' (hsw_bad C' hC'sw)).1
              have hCC' : C = C' := by
                by_contra hne
                exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw hCm hC'm hne) hyC hyC'
              rw [← hCC'] at hC'sw
              rcases List.mem_append.mp hC'sw with hE | hM
              · have hE2 := (List.mem_filter.mp hE).2; simp [hheEq] at hE2; omega
              · obtain ⟨k', _, hk'eq⟩ := List.mem_filterMap.mp hM
                have hk'_bad := (listed_mem k').1
                obtain ⟨_, _, _, ye', _, _, _, hye'Eq, _⟩ := hbad_spec (listed[k'.val]'k'.isLt) hk'_bad
                simp only [hye'Eq] at hk'eq
                by_cases hrep_in : rep k' ∈ nbrsIn G X ye'
                · rw [ite_eq_left hrep_in] at hk'eq
                  cases hk'eq
                · rw [ite_eq_right hrep_in] at hk'eq
                  have hlk' : listed[k'.val]'k'.isLt = C := Option.some.inj hk'eq
                  have hkk' : k' = k := by
                    by_contra hne
                    exact Finset.disjoint_left.mp (hpw_idx k' k hne)
                      (by rw [hlk']; exact hyC) (by rw [hlk]; exact hyC)
                  subst k'
                  rw [hlk, hyeEq] at hye'Eq
                  have hyy : ye = ye' := Option.some.inj hye'Eq
                  subst ye'
                  exact hrepm.resolve_left hrep_in
          -- Now pick an excess component `D ∈ componentsOf G (X ∪ L')` (`(D ∩ X).card < (D ∩ L').card`)!
          obtain ⟨hprX, hpwX, hcovX⟩ := componentsOf_spec G (X ∪ L')
          have hexD : ∃ D ∈ componentsOf G (X ∪ L'), (D ∩ X).card < (D ∩ L').card := by
            by_contra hall; push Not at hall
            have hsum_le : ∀ (ls : List (Finset (Fin N))),
                (∀ D ∈ ls, D ⊆ X ∪ L' ∧ (D ∩ L').card ≤ (D ∩ X).card) → ls.Pairwise Disjoint →
                (ls.foldr (· ∪ ·) ∅ ∩ L').card ≤ (ls.foldr (· ∪ ·) ∅ ∩ X).card := by
              intro ls; induction ls with
              | nil => intro _ _; simp
              | cons D tl ih =>
                intro h1 h2; have ⟨hph, hpt⟩ := List.pairwise_cons.mp h2
                have hDd : Disjoint D (tl.foldr (· ∪ ·) ∅) := by
                  rw [Finset.disjoint_left]; intro z hzD hztl
                  obtain ⟨E, hE, hzE⟩ := (hmem_foldr tl z).mp hztl
                  exact Finset.disjoint_left.mp (hph E hE) hzD hzE
                simp only [List.foldr_cons, Finset.union_inter_distrib_right]
                rw [Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hDd),
                    Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hDd)]
                have ha := (h1 D List.mem_cons_self).2
                have hb := ih (fun E hE => h1 E (List.mem_cons_of_mem D hE)) hpt; omega
            have hle := hsum_le (componentsOf G (X ∪ L')) (fun D hD => ⟨(hprX D hD).1, hall D hD⟩) hpwX
            rw [hcovX] at hle
            have h1 : (X ∪ L') ∩ L' = L' := Finset.inter_eq_right.mpr Finset.subset_union_right
            have h2 : (X ∪ L') ∩ X = X := Finset.inter_eq_right.mpr Finset.subset_union_left
            rw [h1, h2, hL'c, hXc] at hle; omega
          obtain ⟨D, hDm, hDexc⟩ := hexD
          obtain ⟨hDsub, _, hDcl, hDconn⟩ := hprX D hDm
          -- Every `y ∈ D ∩ L'` has `degIn G X y = 2` (by `lem_largepath` on `(X, L', MovX')`, no `y ∈ D ∩ L'` can have `degIn G X y = 1`!)
          have hL'degX : ∀ y ∈ L', 1 ≤ degIn G X y ∧ degIn G X y ≤ 2 := by
            intro y hy
            obtain ⟨⟨zS, hzS, hyzS⟩, ⟨zX, hzX, hyzX⟩, ⟨zH, hzH, hyzH⟩⟩ := hL'see y hy
            have h1X : 1 ≤ degIn G X y := Finset.card_pos.mpr ⟨zX, (mem_nbrsIn G).mpr ⟨hzX, hyzX⟩⟩
            have hsub : insert zS (insert zH (nbrsIn G X y)) ⊆ nbrsIn G V y := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
              · exact (mem_nbrsIn G).mpr ⟨hSV hzS, hyzS⟩
              · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                · exact (mem_nbrsIn G).mpr ⟨hcov' ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hzH), hyzH⟩
                · exact (mem_nbrsIn G).mpr ⟨hXV ((mem_nbrsIn G).mp hz2).1, ((mem_nbrsIn G).mp hz2).2⟩
            have hzHnot : zH ∉ nbrsIn G X y := fun h => Finset.disjoint_right.mp hXH' hzH ((mem_nbrsIn G).mp h).1
            have hzSnot : zS ∉ insert zH (nbrsIn G X y) := fun h => by
              rcases Finset.mem_insert.mp h with rfl | h2
              · exact Finset.disjoint_left.mp hSH' hzS hzH
              · exact Finset.disjoint_left.mp hSX hzS ((mem_nbrsIn G).mp h2).1
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hzSnot, Finset.card_insert_of_notMem hzHnot] at hle
            have h4 := hDeg4 y (hcov' ▸ Finset.mem_union_right _ hy); unfold degIn at h4 h1X ⊢; omega
          let MovX' := X.filter (fun u => (∀ z ∈ S, ¬ G.Adj u z) ∨ (∀ z ∈ H', ¬ G.Adj u z))
          have hMovX'_ne : MovX'.Nonempty := by
            obtain ⟨u, hu⟩ := hMovX_S; exact ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, Or.inl (Finset.mem_filter.mp hu).2⟩⟩
          have hImmovX'_deg : ∀ x ∈ X \ MovX', degIn G L' x ≤ 2 := by
            intro x hx
            have ⟨hxX, hxNotM⟩ := Finset.mem_sdiff.mp hx
            have hseeS : ∃ z ∈ S, G.Adj x z := by by_contra hno; push Not at hno; exact hxNotM (Finset.mem_filter.mpr ⟨hxX, Or.inl hno⟩)
            have hseeH' : ∃ z ∈ H', G.Adj x z := by by_contra hno; push Not at hno; exact hxNotM (Finset.mem_filter.mpr ⟨hxX, Or.inr hno⟩)
            obtain ⟨zS, hzS, hxzS⟩ := hseeS; obtain ⟨zH, hzH, hxzH⟩ := hseeH'
            have hsub : insert zS (insert zH (nbrsIn G L' x)) ⊆ nbrsIn G V x := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
              · exact (mem_nbrsIn G).mpr ⟨hSV hzS, hxzS⟩
              · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                · exact (mem_nbrsIn G).mpr ⟨hcov' ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hzH), hxzH⟩
                · exact (mem_nbrsIn G).mpr ⟨hcov' ▸ Finset.mem_union_right _ ((mem_nbrsIn G).mp hz2).1, ((mem_nbrsIn G).mp hz2).2⟩
            have hzHnot : zH ∉ nbrsIn G L' x := fun h => Finset.disjoint_left.mp hHL'_disj hzH ((mem_nbrsIn G).mp h).1
            have hzSnot : zS ∉ insert zH (nbrsIn G L' x) := fun h => by
              rcases Finset.mem_insert.mp h with rfl | h2
              · exact Finset.disjoint_left.mp hSH' hzS hzH
              · exact Finset.disjoint_left.mp hSL' hzS ((mem_nbrsIn G).mp h2).1
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hzSnot, Finset.card_insert_of_notMem hzHnot] at hle
            have h4 := hDeg4 x (hXV hxX); unfold degIn at h4 ⊢; omega
          have hall_deg2 : ∀ y ∈ D ∩ L', degIn G X y = 2 := by
            intro y hy
            have ⟨hyD, hyL'⟩ := Finset.mem_inter.mp hy
            have h12 := hL'degX y hyL'
            by_contra hne2
            have hd1 : degIn G X y = 1 := by omega
            have hlp := lem_largepath G hXL' hXi hL'i (by omega) hL'degX (Finset.filter_subset _ _) hMovX'_ne
              hImmovX'_deg (fun m hm => by
                simpa only [hXc] using hNoBalX' m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)
              hDsub hDcl hDconn hyD hyL' hd1
            exact (ne_of_lt hDexc) hlp.2.1.symm
          -- Inject `D ∩ L'` into `D ∩ X` via `y ↦ rep (k y)`!
          have hinj_card : (D ∩ L').card ≤ (D ∩ X).card := by
            have hpick : ∀ y ∈ D ∩ L', ∃ k : Fin listed.length, y ∈ listed[k.val]'k.isLt ∧ rep k ∈ D ∩ X := fun y hy => by
              obtain ⟨k, hyk, hrepN⟩ := hdeg2_rep y (Finset.mem_inter.mp hy).2 (hall_deg2 y hy)
              have ⟨hrepX, hyrep⟩ := (mem_nbrsIn G).mp hrepN
              exact ⟨k, hyk, Finset.mem_inter.mpr ⟨hDcl y (Finset.mem_inter.mp hy).1 (rep k) (Finset.mem_union_left L' hrepX) hyrep, hrepX⟩⟩
            classical
            let f : Fin N → Fin N := fun y =>
              if h : y ∈ D ∩ L' then rep (Classical.choose (hpick y h)) else y
            have hf (y : Fin N) (hy : y ∈ D ∩ L') :
                f y = rep (Classical.choose (hpick y hy)) := by
              unfold f
              rw [dite_eq_left hy]
            have hmaps : ∀ y ∈ D ∩ L', f y ∈ D ∩ X := by
              intro y hy
              rw [hf y hy]
              exact (Classical.choose_spec (hpick y hy)).2
            refine Finset.card_le_card_of_injOn f hmaps ?_
            intro y1 hy1 y2 hy2 heq
            rw [hf y1 hy1, hf y2 hy2] at heq
            let k := Classical.choose (hpick y1 hy1)
            have hk_eq : k = Classical.choose (hpick y2 hy2) := hrep_inj heq
            have hy1k : y1 ∈ listed[k.val]'k.isLt := (Classical.choose_spec (hpick y1 hy1)).1
            have hy2k : y2 ∈ listed[k.val]'k.isLt := by
              rw [hk_eq]
              exact (Classical.choose_spec (hpick y2 hy2)).1
            -- Both `y1, y2 ∈ listed[k] ∩ L'`: in `listed[k]`, AT MOST ONE vertex of `listed[k] ∩ L'` has `degIn G X = 2`!
            have hk_bad : listed[k.val]'k.isLt ∈ badComps := (listed_mem k).1
            obtain ⟨_, _, _, ye, _, he, _, _, _, _, hL_oth, _, hH_oth, _, _⟩ := hbad_spec (listed[k.val]'k.isLt) hk_bad
            have hy1_deg2 := hall_deg2 y1 hy1
            have hy2_deg2 := hall_deg2 y2 hy2
            -- Either `listed[k] ⊆ swUnion` (so `y1, y2 ∈ listed[k] ∩ H`, both `= he`) OR `Disjoint listed[k] swUnion` (so `y1, y2 ∈ listed[k] ∩ L`, both `= ye`)!
            by_cases hswk : listed[k.val]'k.isLt ∈ swList
            · have hsub_sw : listed[k.val]'k.isLt ⊆ swUnion := fun z hz => (hmem_foldr swList z).mpr ⟨listed[k.val]'k.isLt, hswk, hz⟩
              have hy1H : y1 ∈ listed[k.val]'k.isLt ∩ H := by
                rcases Finset.mem_union.mp (Finset.mem_inter.mp hy1).2 with h1 | h2
                · exact absurd (hsub_sw hy1k) (Finset.mem_sdiff.mp h1).2
                · exact Finset.mem_inter.mpr ⟨hy1k, (Finset.mem_inter.mp h2).1⟩
              have hy2H : y2 ∈ listed[k.val]'k.isLt ∩ H := by
                rcases Finset.mem_union.mp (Finset.mem_inter.mp hy2).2 with h1 | h2
                · exact absurd (hsub_sw hy2k) (Finset.mem_sdiff.mp h1).2
                · exact Finset.mem_inter.mpr ⟨hy2k, (Finset.mem_inter.mp h2).1⟩
              have h1 : y1 = he := by by_contra hne; have := hH_oth y1 hy1H hne; omega
              have h2 : y2 = he := by by_contra hne; have := hH_oth y2 hy2H hne; omega
              exact h1.trans h2.symm
            · have hdisj_sw : Disjoint (listed[k.val]'k.isLt) swUnion := by
                rw [Finset.disjoint_left]; intro z hzk hzsw
                obtain ⟨C', hC'sw, hzC'⟩ := (hmem_foldr swList z).mp hzsw
                have hne : listed[k.val]'k.isLt ≠ C' := fun h => hswk (h ▸ hC'sw)
                exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hpw
                  (hbad_spec (listed[k.val]'k.isLt) hk_bad).1 (hbad_spec C' (hsw_bad C' hC'sw)).1 hne) hzk hzC'
              have hy1L : y1 ∈ listed[k.val]'k.isLt ∩ L := by
                rcases Finset.mem_union.mp (Finset.mem_inter.mp hy1).2 with h1 | h2
                · exact Finset.mem_inter.mpr ⟨hy1k, (Finset.mem_sdiff.mp h1).1⟩
                · exact absurd (Finset.mem_inter.mp h2).2 (Finset.disjoint_left.mp hdisj_sw hy1k)
              have hy2L : y2 ∈ listed[k.val]'k.isLt ∩ L := by
                rcases Finset.mem_union.mp (Finset.mem_inter.mp hy2).2 with h1 | h2
                · exact Finset.mem_inter.mpr ⟨hy2k, (Finset.mem_sdiff.mp h1).1⟩
                · exact absurd (Finset.mem_inter.mp h2).2 (Finset.disjoint_left.mp hdisj_sw hy2k)
              have h1 : y1 = ye := by by_contra hne; have := hL_oth y1 hy1L hne; omega
              have h2 : y2 = ye := by by_contra hne; have := hL_oth y2 hy2L hne; omega
              exact h1.trans h2.symm
          exact (not_le_of_gt hDexc) hinj_card

/-! ### 5. Proposition 7.10 (`prop:four`), `solveResidualFour`, `solveOrdinaryFour`, & `solveOrdinaryFourEquitable` -/

/-- Helper: repair a near 4-coloring `c` on `V` when `2 ≤ (accessibleClasses G V 4 c iS).card`
(move path if `iL ∈ Acc`, `solveTwoAccLoop` if `|Acc| = 2`, or `solveThreeAcc` if `|Acc| = 3`). -/
def repairNearFourGe2 (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (c : Fin N → Fin 4) : Fin N → Fin 4 :=
  let cols : List (Fin 4) := List.finRange 4
  match cols.find? (fun i => decide ((colorClassOn V c i).card + 1 = s)),
        cols.find? (fun i => decide ((colorClassOn V c i).card = s + 1)) with
  | some iS, some iL =>
    match findMovePath G V 4 c iL iS with
    | some p => applyMovePath G V c p
    | none =>
      let Acc := accessibleClasses G V 4 c iS
      let fulls := cols.filter (fun i => decide (i ≠ iS ∧ i ≠ iL))
      match fulls with
      | [i1, i2] =>
        let S := colorClassOn V c iS
        let L := colorClassOn V c iL
        let F1 := colorClassOn V c i1
        let F2 := colorClassOn V c i2
        if i1 ∈ Acc ∧ i2 ∈ Acc then
          -- 3 accessible classes: arrange both full classes pointing directly to `S`!
          let m1S := F1.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)
          let m2S := F2.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)
          if m1S.Nonempty ∧ m2S.Nonempty then
            (solveThreeAcc G S F1 F2 L s).getD c
          else if m1S.Nonempty then
            match m1S.sort (· ≤ ·) with
            | x0 :: _ => (solveThreeAcc G (F1.erase x0) (insert x0 S) F2 L s).getD c
            | [] => c
          else
            match m2S.sort (· ≤ ·) with
            | x0 :: _ => (solveThreeAcc G (F2.erase x0) (insert x0 S) F1 L s).getD c
            | [] => c
        else
          -- 2 accessible classes: pick the accessible full class `X` and run `solveTwoAccLoop`!
          let (X, D) := if i1 ∈ Acc then (F1, F2 ∪ L) else (F2, F1 ∪ L)
          let Marks := X.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)
          match solveTwoAccLoop s G X D Marks s with
          | some (m, c3) =>
            fun u =>
              if u ∈ insert m S then ⟨0, by decide⟩
              else ⟨(c3 u).val + 1, by omega⟩
          | none => c
      | _ => c
  | _, _ => c

set_option maxHeartbeats 2400000 in
/-- Correctness of `repairNearFourGe2`: repairs every near 4-coloring with `Δ ≤ 4` and at least
2 accessible classes (or `iL ∈ Acc`). -/
theorem repairNearFourGe2_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} {c : Fin N → Fin 4} {iS0 iL0 : Fin 4}
    (hs : 1 ≤ s) (hDeg4 : ∀ v ∈ V, degIn G V v ≤ 4)
    (hnear : IsProperOn G V 4 c ∧ iS0 ≠ iL0 ∧
      (colorClassOn V c iS0).card + 1 = s ∧
      (colorClassOn V c iL0).card = s + 1 ∧
      ∀ k : Fin 4, k ≠ iS0 → k ≠ iL0 → (colorClassOn V c k).card = s)
    (hge2 : 2 ≤ (accessibleClasses G V 4 c iS0).card) :
    IsEqualOn G V 4 (repairNearFourGe2 G V s c) := by
  obtain ⟨hprop, hSL_ne, hS0c, hL0c, hrest0⟩ := hnear
  set cols : List (Fin 4) := List.finRange 4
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
  unfold repairNearFourGe2; dsimp only; rw [hfindS, hfindL]; dsimp only
  have hAcc := accessibleClasses_spec G V 4 c iS0
  set Acc := accessibleClasses G V 4 c iS0
  cases hmp : findMovePath G V 4 c iL0 iS0 with
  | some p =>
    dsimp only
    have hloop := moveLayersLoop_spec G V 4 c iS0 4 {iS0} {iS0} [{iS0}] (by simp)
      Subset.rfl (Finset.mem_singleton_self iS0)
      (fun L hL => by rw [List.mem_singleton.mp hL])
      (fun x hx => ⟨{iS0}, List.mem_cons_self, hx⟩)
      (by simp [ValidMoveLayers]) rfl (by simp)
    set res := moveLayersLoop G V 4 c 4 {iS0} {iS0} [{iS0}]
    have hdrop_mp : ∀ ls, ValidMoveLayers G V c iS0 ls →
        findMovePath.dropTo G V 4 c iL0 ls = some p →
        IsMovePath G V c p ∧ ∃ (hp : 1 ≤ p.length), p[0] = iL0 ∧ p[p.length - 1] = iS0 := by
      intro ls; induction ls with
      | nil => intro h; exact False.elim h
      | cons L rest ih =>
        intro hvl hdt
        unfold findMovePath.dropTo at hdt
        split_ifs at hdt with hiL
        · cases hdt
          have hbt := backtrackMoveLayers_spec G V c iS0 (L :: rest) iL0 hvl hiL
          exact ⟨hbt.1, hbt.2.2⟩
        · cases rest with
          | nil => cases hdt
          | cons prev tl => exact ih hvl.2.2 hdt
    obtain ⟨hmp_p, hp1, hp0, hplast⟩ := hdrop_mp res.2 hloop.2.2.1 hmp
    have hp2 : 2 ≤ p.length := by
      by_contra hlt; have h1 : p.length = 1 := by omega
      have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
      rw [hp0, hplast] at this; exact hSL_ne this.symm
    obtain ⟨hprop', _, hchg⟩ := applyMovePath_spec G hprop hmp_p hp1
    obtain ⟨_, hLdec, hSinc, hrest_eq⟩ := hchg hp2
    rw [hp0] at hLdec hrest_eq; rw [hplast] at hSinc hrest_eq
    have hcards : ∀ j : Fin 4, (colorClassOn V (applyMovePath G V c p) j).card = s := fun j => by
      by_cases hjS : j = iS0
      · subst hjS; omega
      · by_cases hjL : j = iL0
        · subst hjL; omega
        · rw [hrest_eq j hjL hjS]; exact hrest0 j hjS hjL
    exact ⟨hprop', fun i j => by rw [hcards i, hcards j]⟩
  | none =>
    dsimp only
    have hL_not_acc : iL0 ∉ Acc := fun hLacc => by
      obtain ⟨p, hp, _⟩ := hAcc.2.2 iL0 hLacc; rw [hmp] at hp; cases hp
    -- `fulls` has exact length 2 (`[i1, i2]`)!
    set fulls := cols.filter (fun i => decide (i ≠ iS0 ∧ i ≠ iL0))
    have hfulls_nd : fulls.Nodup := (List.nodup_finRange 4).filter _
    have hfulls_len : fulls.length = 2 := by
      have hto : fulls.toFinset = (Finset.univ.erase iS0).erase iL0 := by
        ext i; simp only [fulls, cols, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      have hlen := congrArg Finset.card hto
      rw [List.toFinset_card_of_nodup hfulls_nd,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hSL_ne.symm, Finset.mem_univ iL0⟩),
          Finset.card_erase_of_mem (Finset.mem_univ iS0), Finset.card_univ, Fintype.card_fin] at hlen
      exact hlen
    cases hfl : fulls with
    | nil => rw [hfl] at hfulls_len; simp at hfulls_len
    | cons i1 tl =>
      cases tl with
      | nil => rw [hfl] at hfulls_len; simp at hfulls_len
      | cons i2 tl2 =>
        cases tl2 with
        | cons _ _ => rw [hfl] at hfulls_len; simp only [List.length_cons] at hfulls_len; omega
        | nil =>
          dsimp only
          have h12_ne : i1 ≠ i2 := by
            rw [hfl] at hfulls_nd
            exact fun h => (List.nodup_cons.mp hfulls_nd).1 (by rw [h]; exact List.mem_cons_self)
          have hm1full : i1 ∈ fulls := by rw [hfl]; exact List.mem_cons_self
          have hm2full : i2 ∈ fulls := by rw [hfl]; exact List.mem_cons_of_mem i1 List.mem_cons_self
          have h1f : i1 ≠ iS0 ∧ i1 ≠ iL0 :=
            of_decide_eq_true (List.mem_filter.mp hm1full).2
          have h2f : i2 ≠ iS0 ∧ i2 ≠ iL0 :=
            of_decide_eq_true (List.mem_filter.mp hm2full).2
          have hall4 : ∀ col : Fin 4, col = iS0 ∨ col = iL0 ∨ col = i1 ∨ col = i2 := fun col => by
            by_cases hcS : col = iS0
            · exact Or.inl hcS
            · by_cases hcL : col = iL0
              · exact Or.inr (Or.inl hcL)
              · have hm : col ∈ fulls := List.mem_filter.mpr ⟨List.mem_finRange col, decide_eq_true ⟨hcS, hcL⟩⟩
                rw [hfl, List.mem_cons, List.mem_singleton] at hm
                rcases hm with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
          set S := colorClassOn V c iS0
          set L := colorClassOn V c iL0
          set F1 := colorClassOn V c i1
          set F2 := colorClassOn V c i2
          have hcovV : S ∪ F1 ∪ F2 ∪ L = V := by
            ext v; simp only [S, F1, F2, L, colorClassOn, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
            · intro hv; rcases hall4 (c v) with h | h | h | h
              · exact Or.inl (Or.inl (Or.inl ⟨hv, h⟩))
              · exact Or.inr ⟨hv, h⟩
              · exact Or.inl (Or.inl (Or.inr ⟨hv, h⟩))
              · exact Or.inl (Or.inr ⟨hv, h⟩)
          have hdisj_col : ∀ a b : Fin 4, a ≠ b → Disjoint (colorClassOn V c a) (colorClassOn V c b) := fun a b hab =>
            Finset.disjoint_left.mpr (fun v h1 h2 => hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
          have hind_col : ∀ a : Fin 4, IsIndep G (colorClassOn V c a) := fun a u hu v hv huv =>
            hprop u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
              ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
          have hSF1 := hdisj_col iS0 i1 h1f.1.symm
          have hSF2 := hdisj_col iS0 i2 h2f.1.symm
          have hSL := hdisj_col iS0 iL0 hSL_ne
          have hF1F2 := hdisj_col i1 i2 h12_ne
          have hF1L := hdisj_col i1 iL0 h1f.2
          have hF2L := hdisj_col i2 iL0 h2f.2
          have hF1c : F1.card = s := hrest0 i1 h1f.1 h1f.2
          have hF2c : F2.card = s := hrest0 i2 h2f.1 h2f.2
          -- Helper: if `i ∈ Acc` and `i ≠ iS0`, look at the first move arc from `i`:
          have hstep_from_acc : ∀ i : Fin 4, i ∈ Acc → i ≠ iS0 →
              ∃ j ∈ Acc, j ≠ i ∧ HasMoveArc G V c i j := fun i hiAcc hiNe => by
            obtain ⟨p, _, hmp_p, hp1, hp0, hplast⟩ := hAcc.2.2 i hiAcc
            have hp2 : 2 ≤ p.length := by
              by_contra hlt; have h1 : p.length = 1 := by omega
              have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
              rw [hp0, hplast] at this; exact hiNe this
            have harc0 := hmp_p.2 0 (by omega); rw [hp0] at harc0
            have h1acc : p[1]'(by omega) ∈ Acc := by
              have hall_a : ∀ k, k < p.length → p[p.length - 1 - k]'(by omega) ∈ Acc := by
                intro k; induction k with
                | zero => intro _; simpa [hplast] using hAcc.1
                | succ k' ihk =>
                  intro hk
                  have hnext : p[p.length - 1 - k']'(by omega) ∈ Acc := ihk (by omega)
                  have harc := hmp_p.2 (p.length - 1 - (k' + 1)) (by omega)
                  have hidx : p.length - 1 - (k' + 1) + 1 = p.length - 1 - k' := by omega
                  by_contra hnot_k
                  obtain ⟨u, _, hu, hno⟩ := harc
                  have hnext' : p[p.length - 1 - (k' + 1) + 1]'(by omega) ∈ Acc := by simpa [hidx] using hnext
                  obtain ⟨w, hw, huw⟩ := hAcc.2.1 _ hnot_k _ hnext' u hu
                  exact hno w hw huw
              have h1a := hall_a (p.length - 2) (by omega)
              have : p[p.length - 1 - (p.length - 2)]'(by omega) = p[1]'(by omega) := by congr 1; omega
              exact this ▸ h1a
            obtain ⟨u, hne, hu, hmiss⟩ := harc0
            exact ⟨p[1]'(by omega), h1acc, Ne.symm hne, u, hne, hu, hmiss⟩
          by_cases h3acc : i1 ∈ Acc ∧ i2 ∈ Acc
          · rw [ite_eq_left h3acc]
            split_ifs with hm12 hm1
            · -- 3 accessible classes, both `F1` and `F2` point directly to `S`!
              obtain ⟨c', hc'eq, hc'ok⟩ := solveThreeAcc_spec G hcovV hSF1 hSF2 hSL hF1F2 hF1L hF2L
                (hind_col iS0) (hind_col i1) (hind_col i2) (hind_col iL0) hS0c hF1c hF2c hL0c hDeg4 hm12.1 hm12.2
              rw [hc'eq]; exact hc'ok
            · -- 3 accessible classes, `F1` points to `S` and `F2` does NOT point to `S`, so `F2` points to `F1`!
              have hm2_empty : ¬ (F2.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).Nonempty := fun h => hm12 ⟨hm1, h⟩
              obtain ⟨j, hjAcc, hjNe2, u2, _, hu2F2, hu2Noj⟩ := hstep_from_acc i2 h3acc.2 h2f.1
              have hj1 : j = i1 := by
                rcases hall4 j with rfl | rfl | rfl | rfl
                · exact absurd ⟨u2, Finset.mem_filter.mpr ⟨hu2F2, hu2Noj⟩⟩ hm2_empty
                · exact absurd hjAcc hL_not_acc
                · rfl
                · exact absurd rfl hjNe2
              subst j
              have hne1 : (F1.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) ≠ [] := by
                intro hem; obtain ⟨x0, hx0⟩ := hm1; have hm := (Finset.mem_sort (· ≤ ·)).mpr hx0; rw [hem] at hm; simp at hm
              cases hx1 : (F1.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) with
              | nil => exact absurd hx1 hne1
              | cons x0 _ =>
                have hx0m : x0 ∈ F1.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z) :=
                  (Finset.mem_sort (· ≤ ·)).mp (by rw [hx1]; exact List.mem_cons_self)
                have hx0F := Finset.mem_filter.mp hx0m
                have hcov_n : F1.erase x0 ∪ insert x0 S ∪ F2 ∪ L = V := by
                  rw [← hcovV]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                  by_cases hzx : z = x0
                  · subst z; simp [hx0F.1]
                  · tauto
                have hx0NotS : x0 ∉ S := Finset.disjoint_right.mp hSF1 hx0F.1
                have hMov_n1 : ((insert x0 S).filter (fun u => ∀ z ∈ F1.erase x0, ¬ G.Adj u z)).Nonempty :=
                  ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self x0 S, fun z hz => hind_col i1 x0 hx0F.1 z (Finset.mem_erase.mp hz).2⟩⟩
                have hMov_n2 : (F2.filter (fun u => ∀ z ∈ F1.erase x0, ¬ G.Adj u z)).Nonempty :=
                  ⟨u2, Finset.mem_filter.mpr ⟨hu2F2, fun z hz => hu2Noj z (Finset.mem_erase.mp hz).2⟩⟩
                obtain ⟨c', hc'eq, hc'ok⟩ := solveThreeAcc_spec G hcov_n
                  (Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_erase.mp h).1 rfl, Disjoint.mono (Finset.erase_subset x0 F1) Subset.rfl hSF1.symm⟩)
                  (Disjoint.mono (Finset.erase_subset x0 F1) Subset.rfl hF1F2)
                  (Disjoint.mono (Finset.erase_subset x0 F1) Subset.rfl hF1L)
                  (Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hF1F2 hx0F.1, hSF2⟩)
                  (Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hF1L hx0F.1, hSL⟩) hF2L
                  (fun a ha b hb => hind_col i1 a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)
                  (indep_insert_vertex (hind_col iS0) hx0F.2)
                  (hind_col i2) (hind_col iL0)
                  (by rw [Finset.card_erase_of_mem hx0F.1, hF1c]; exact Nat.sub_add_cancel hs)
                  (by rw [Finset.card_insert_of_notMem hx0NotS]; exact hS0c) hF2c hL0c hDeg4 hMov_n1 hMov_n2
                dsimp only; rw [hc'eq]; exact hc'ok
            · -- 3 accessible classes, `F1` does NOT point to `S` → `F2` MUST point to `S` and `F1` points to `F2`!
              obtain ⟨j1, hj1Acc, hj1Ne1, u1, _, hu1F1, hu1Noj⟩ := hstep_from_acc i1 h3acc.1 h1f.1
              have hj1_eq : j1 = i2 := by
                rcases hall4 j1 with rfl | rfl | rfl | rfl
                · exact absurd ⟨u1, Finset.mem_filter.mpr ⟨hu1F1, hu1Noj⟩⟩ hm1
                · exact absurd hj1Acc hL_not_acc
                · exact absurd rfl hj1Ne1
                · rfl
              subst j1
              have hm2 : (F2.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).Nonempty := by
                -- `i2 ∈ Acc` must have a shortest move path to `iS0`; its last arc before `iS0` comes from `i1` or `i2`,
                -- and `i1` has NO arc to `iS0`, so `i2` MUST have a move arc directly to `iS0`!
                obtain ⟨p, _, hmp_p, hp1, hp0, hplast⟩ := hAcc.2.2 i2 h3acc.2
                have hp2 : 2 ≤ p.length := by
                  by_contra hlt; have h1 : p.length = 1 := by omega
                  have : p[0]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
                  rw [hp0, hplast] at this; exact h2f.1 this
                have harc_last := hmp_p.2 (p.length - 2) (by omega)
                have hlast_idx : p.length - 2 + 1 = p.length - 1 := by omega
                have hdest : p[p.length - 2 + 1]'(by omega) = iS0 := by simpa only [hlast_idx] using hplast
                rw [hdest] at harc_last
                have hsrc_acc : p[p.length - 2]'(by omega) ∈ Acc := by
                  obtain ⟨u, _, hu, hno⟩ := harc_last
                  by_contra hnot; obtain ⟨w, hw, huw⟩ := hAcc.2.1 _ hnot iS0 hAcc.1 u hu; exact hno w hw huw
                have hsrc_eq : p[p.length - 2]'(by omega) = i2 := by
                  have hneS : p[p.length - 2]'(by omega) ≠ iS0 := by
                    obtain ⟨_, hne, _⟩ := harc_last
                    exact hne
                  rcases hall4 (p[p.length - 2]'(by omega)) with h | h | h | h
                  · exact absurd h hneS
                  · exact absurd (h ▸ hsrc_acc) hL_not_acc
                  · rw [h] at harc_last; obtain ⟨u, _, hu, hno⟩ := harc_last
                    exact absurd ⟨u, Finset.mem_filter.mpr ⟨hu, hno⟩⟩ hm1
                  · exact h
                rw [hsrc_eq] at harc_last; obtain ⟨u, _, hu, hno⟩ := harc_last
                exact ⟨u, Finset.mem_filter.mpr ⟨hu, hno⟩⟩
              have hne2 : (F2.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) ≠ [] := by
                intro hem; obtain ⟨x0, hx0⟩ := hm2; have hm := (Finset.mem_sort (· ≤ ·)).mpr hx0; rw [hem] at hm; simp at hm
              cases hx2 : (F2.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)).sort (· ≤ ·) with
              | nil => exact absurd hx2 hne2
              | cons x0 _ =>
                have hx0m : x0 ∈ F2.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z) :=
                  (Finset.mem_sort (· ≤ ·)).mp (by rw [hx2]; exact List.mem_cons_self)
                have hx0F := Finset.mem_filter.mp hx0m
                have hcov_n : F2.erase x0 ∪ insert x0 S ∪ F1 ∪ L = V := by
                  rw [← hcovV]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                  by_cases hzx : z = x0
                  · subst z; simp [hx0F.1]
                  · tauto
                have hx0NotS : x0 ∉ S := Finset.disjoint_right.mp hSF2 hx0F.1
                have hMov_n1 : ((insert x0 S).filter (fun u => ∀ z ∈ F2.erase x0, ¬ G.Adj u z)).Nonempty :=
                  ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self x0 S, fun z hz => hind_col i2 x0 hx0F.1 z (Finset.mem_erase.mp hz).2⟩⟩
                have hMov_n2 : (F1.filter (fun u => ∀ z ∈ F2.erase x0, ¬ G.Adj u z)).Nonempty :=
                  ⟨u1, Finset.mem_filter.mpr ⟨hu1F1, fun z hz => hu1Noj z (Finset.mem_erase.mp hz).2⟩⟩
                obtain ⟨c', hc'eq, hc'ok⟩ := solveThreeAcc_spec G hcov_n
                  (Finset.disjoint_insert_right.mpr ⟨fun h => (Finset.mem_erase.mp h).1 rfl, Disjoint.mono (Finset.erase_subset x0 F2) Subset.rfl hSF2.symm⟩)
                  (Disjoint.mono (Finset.erase_subset x0 F2) Subset.rfl hF1F2.symm)
                  (Disjoint.mono (Finset.erase_subset x0 F2) Subset.rfl hF2L)
                  (Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_right.mp hF1F2 hx0F.1, hSF1⟩)
                  (Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp hF2L hx0F.1, hSL⟩) hF1L
                  (fun a ha b hb => hind_col i2 a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2)
                  (indep_insert_vertex (hind_col iS0) hx0F.2)
                  (hind_col i1) (hind_col iL0)
                  (by rw [Finset.card_erase_of_mem hx0F.1, hF2c]; exact Nat.sub_add_cancel hs)
                  (by rw [Finset.card_insert_of_notMem hx0NotS]; exact hS0c) hF1c hL0c hDeg4 hMov_n1 hMov_n2
                dsimp only; rw [hc'eq]; exact hc'ok
          · rw [ite_eq_right h3acc]
            have h1_or_2 : i1 ∈ Acc ∨ i2 ∈ Acc := by
              by_contra hneither; push Not at hneither
              have hsub : Acc ⊆ {iS0} := fun col hcol => by
                rcases hall4 col with rfl | rfl | rfl | rfl
                · exact Finset.mem_singleton_self _
                · exact absurd hcol hL_not_acc
                · exact absurd hcol hneither.1
                · exact absurd hcol hneither.2
              have hle := Finset.card_le_card hsub
              rw [Finset.card_singleton] at hle
              have hmore : 1 < Acc.card := hge2
              exact (not_le_of_gt hmore) hle
            -- Unified helper for `(iX, iY)` where `iX ∈ Acc`, `iY ∉ Acc` (`{iX, iY} = {i1, i2}`)!
            have htwo_done : ∀ (iX iY : Fin 4),
                iX ∈ Acc → iY ∉ Acc → iX ≠ iS0 → iX ≠ iL0 → iY ≠ iS0 → iY ≠ iL0 → iX ≠ iY →
                let X := colorClassOn V c iX
                let D := colorClassOn V c iY ∪ L
                let Marks := X.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)
                IsEqualOn G V 4 (match solveTwoAccLoop s G X D Marks s with
                  | some (m, c3) => fun u =>
                    if u ∈ insert m S then ⟨0, by decide⟩
                    else ⟨(c3 u).val + 1, by omega⟩
                  | none => c) := by
              intro iX iY hXacc hYnot hXS hXL hYS hYL hXY
              dsimp only
              set X := colorClassOn V c iX
              set Y := colorClassOn V c iY
              set D := Y ∪ L
              set Marks := X.filter (fun u => ∀ z ∈ S, ¬ G.Adj u z)
              have hSX' := hdisj_col iS0 iX hXS.symm
              have hSY' := hdisj_col iS0 iY hYS.symm
              have hXY' := hdisj_col iX iY hXY
              have hXL' := hdisj_col iX iL0 hXL
              have hYL' := hdisj_col iY iL0 hYL
              have hXD : Disjoint X D := Finset.disjoint_union_right.mpr ⟨hXY', hXL'⟩
              have hSD : Disjoint S D := Finset.disjoint_union_right.mpr ⟨hSY', hSL⟩
              have hallXY (j : Fin 4) : j = iS0 ∨ j = iL0 ∨ j = iX ∨ j = iY := by
                rcases hall4 j with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · by_cases h1 : i1 = iX; exact Or.inr (Or.inr (Or.inl (h.trans h1)))
                  have h2 : i1 = iY := by
                    rcases hall4 iX with h' | h' | h' | h'
                    · exact absurd h' hXS
                    · exact absurd h' hXL
                    · exact absurd h'.symm h1
                    · rcases hall4 iY with h'' | h'' | h'' | h''
                      · exact absurd h'' hYS
                      · exact absurd h'' hYL
                      · exact h''.symm
                      · exact absurd (h'.trans h''.symm) hXY
                  exact Or.inr (Or.inr (Or.inr (h.trans h2)))
                · by_cases h1 : i2 = iX; exact Or.inr (Or.inr (Or.inl (h.trans h1)))
                  have h2 : i2 = iY := by
                    rcases hall4 iX with h' | h' | h' | h'
                    · exact absurd h' hXS
                    · exact absurd h' hXL
                    · rcases hall4 iY with h'' | h'' | h'' | h''
                      · exact absurd h'' hYS
                      · exact absurd h'' hYL
                      · exact absurd (h'.trans h''.symm) hXY
                      · exact h''.symm
                    · exact absurd h'.symm h1
                  exact Or.inr (Or.inr (Or.inr (h.trans h2)))
              have hcov_2 : S ∪ X ∪ D = V := by
                ext v; simp only [S, X, D, Y, L, colorClassOn, Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | (⟨hv, _⟩ | ⟨hv, _⟩)) <;> exact hv
                · intro hv
                  rcases hallXY (c v) with h | h | h | h
                  · exact Or.inl (Or.inl ⟨hv, h⟩)
                  · exact Or.inr (Or.inr ⟨hv, h⟩)
                  · exact Or.inl (Or.inr ⟨hv, h⟩)
                  · exact Or.inr (Or.inl ⟨hv, h⟩)
              have hMne : Marks.Nonempty := by
                obtain ⟨j, hjAcc, hjNeX, u, _, huX, huNoj⟩ := hstep_from_acc iX hXacc hXS
                have hjS : j = iS0 := by
                  by_contra hne
                  have hneY : j ≠ iY := fun h => hYnot (h ▸ hjAcc)
                  have hneL : j ≠ iL0 := fun h => hL_not_acc (h ▸ hjAcc)
                  rcases hallXY j with h | h | h | h <;> contradiction
                subst j; exact ⟨u, Finset.mem_filter.mpr ⟨huX, huNoj⟩⟩
              have hDseeS : ∀ y ∈ D, ∃ z ∈ S, G.Adj y z := fun y hy => by
                rcases Finset.mem_union.mp hy with hyY | hyL
                · exact hAcc.2.1 iY hYnot iS0 hAcc.1 y hyY
                · exact hAcc.2.1 iL0 hL_not_acc iS0 hAcc.1 y hyL
              have hDseeX : ∀ y ∈ D, ∃ z ∈ X, G.Adj y z := fun y hy => by
                rcases Finset.mem_union.mp hy with hyY | hyL
                · exact hAcc.2.1 iY hYnot iX hXacc y hyY
                · exact hAcc.2.1 iL0 hL_not_acc iX hXacc y hyL
              have hSt : TwoAccState G X D Marks s := by
                have hSV : S ⊆ V := Finset.filter_subset _ V
                have hXV : X ⊆ V := Finset.filter_subset _ V
                have hDV : D ⊆ V := Finset.union_subset (Finset.filter_subset _ V) (Finset.filter_subset _ V)
                have hDc : D.card = 2 * s + 1 := by
                  have hdisjYL : Disjoint Y L := hYL'
                  have hLc : L.card = s + 1 := hL0c
                  have hYc : Y.card = s := hrest0 iY hYS hYL
                  unfold D
                  rw [Finset.card_union_of_disjoint hdisjYL, hYc, hLc]
                  omega
                refine ⟨hXD, hrest0 iX hXS hXL, hDc,
                  hind_col iX, Finset.filter_subset _ _, hMne, ?_, ?_, ?_, ?_⟩
                · intro x hx
                  have ⟨hxX, hxNotM⟩ := Finset.mem_sdiff.mp hx
                  have hexS : ∃ z ∈ S, G.Adj x z := by by_contra hno; push Not at hno; exact hxNotM (Finset.mem_filter.mpr ⟨hxX, hno⟩)
                  obtain ⟨zS, hzS, hxzS⟩ := hexS
                  have hsub : insert zS (nbrsIn G D x) ⊆ nbrsIn G V x := by
                    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                    · exact (mem_nbrsIn G).mpr ⟨hSV hzS, hxzS⟩
                    · exact (mem_nbrsIn G).mpr ⟨hDV ((mem_nbrsIn G).mp hz').1, ((mem_nbrsIn G).mp hz').2⟩
                  have hzNot : zS ∉ nbrsIn G D x := fun h => Finset.disjoint_left.mp hSD hzS ((mem_nbrsIn G).mp h).1
                  have hle := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hzNot] at hle
                  have h4 := hDeg4 x (hXV hxX); unfold degIn at h4 ⊢; omega
                · intro x hx; exact le_trans (degIn_mono G hDV x) (hDeg4 x (hXV (Finset.mem_filter.mp hx).1))
                · intro y hy
                  obtain ⟨zS, hzS, hyzS⟩ := hDseeS y hy
                  obtain ⟨zX, hzX, hyzX⟩ := hDseeX y hy
                  have h1X : 1 ≤ degIn G X y := Finset.card_pos.mpr ⟨zX, (mem_nbrsIn G).mpr ⟨hzX, hyzX⟩⟩
                  have hsub : insert zS (nbrsIn G X y ∪ nbrsIn G D y) ⊆ nbrsIn G V y := by
                    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                    · exact (mem_nbrsIn G).mpr ⟨hSV hzS, hyzS⟩
                    · rcases Finset.mem_union.mp hz' with h1 | h2
                      · exact (mem_nbrsIn G).mpr ⟨hXV ((mem_nbrsIn G).mp h1).1, ((mem_nbrsIn G).mp h1).2⟩
                      · exact (mem_nbrsIn G).mpr ⟨hDV ((mem_nbrsIn G).mp h2).1, ((mem_nbrsIn G).mp h2).2⟩
                  have hdisj_n : Disjoint (nbrsIn G X y) (nbrsIn G D y) :=
                    Disjoint.mono (fun _ h => ((mem_nbrsIn G).mp h).1) (fun _ h => ((mem_nbrsIn G).mp h).1) hXD
                  have hzNot : zS ∉ nbrsIn G X y ∪ nbrsIn G D y := fun h => by
                    rcases Finset.mem_union.mp h with h1 | h2
                    · exact Finset.disjoint_left.mp hSX' hzS ((mem_nbrsIn G).mp h1).1
                    · exact Finset.disjoint_left.mp hSD hzS ((mem_nbrsIn G).mp h2).1
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem hzNot, Finset.card_union_of_disjoint hdisj_n] at hle
                  have h4 := hDeg4 y (hDV hy); unfold degIn at h4 h1X ⊢; omega
                · refine ⟨Y, Finset.subset_union_left, hind_col iY, ?_⟩
                  have hdiff : D \ Y = L := by
                    ext v; simp only [D, Finset.mem_sdiff, Finset.mem_union]
                    exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn, fun h => ⟨Or.inr h, Finset.disjoint_right.mp hYL' h⟩⟩
                  rw [hdiff]; exact hind_col iL0
              obtain ⟨m, c3, hrec, hmM, hc3_eq, hc3_cards⟩ := solveTwoAccLoop_spec s G X D Marks s le_rfl hSt
              rw [hrec]; dsimp only
              have ⟨hmX, hmNoS⟩ := Finset.mem_filter.mp hmM
              set U := X.erase m ∪ D
              set A := insert m S
              have hdisj_AU : Disjoint A U := Finset.disjoint_insert_left.mpr
                ⟨fun h => by rcases Finset.mem_union.mp h with h1 | h2
                             · exact (Finset.mem_erase.mp h1).1 rfl
                             · exact Finset.disjoint_left.mp hXD hmX h2,
                 Finset.disjoint_union_right.mpr ⟨Disjoint.mono Subset.rfl (Finset.erase_subset m X) hSX', hSD⟩⟩
              have hAU_eq : A ∪ U = V := by
                rw [← hcov_2]; ext z; simp only [A, U, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                by_cases hzm : z = m
                · subst z; simp [hmX]
                · tauto
              have hAi : IsIndep G A := indep_insert_vertex (hind_col iS0) hmNoS
              let cOut : Fin N → Fin 4 := fun u =>
                if u ∈ A then ⟨0, by decide⟩ else ⟨(c3 u).val + 1, by omega⟩
              change IsEqualOn G V 4 cOut
              have hcl0 : colorClassOn V cOut ⟨0, by decide⟩ = A := by
                ext u
                by_cases hu : u ∈ A
                · have huV : u ∈ V := hAU_eq ▸ Finset.mem_union_left U hu
                  simp [colorClassOn, cOut, hu, huV]
                · simp [colorClassOn, cOut, hu]
              have hcl_k (k : Fin 3) :
                  colorClassOn V cOut ⟨k.val + 1, by omega⟩ = colorClassOn U c3 k := by
                ext u
                unfold colorClassOn
                rw [Finset.mem_filter, Finset.mem_filter]
                constructor
                · rintro ⟨huV, h⟩
                  by_cases huA : u ∈ A
                  · simp [cOut, huA] at h
                  · have huU : u ∈ U := (Finset.mem_union.mp (hAU_eq.symm ▸ huV)).resolve_left huA
                    unfold cOut at h
                    rw [ite_eq_right huA] at h
                    exact ⟨huU, Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
                · rintro ⟨huU, hcu⟩
                  have huNA : u ∉ A := Finset.disjoint_right.mp hdisj_AU huU
                  refine ⟨hAU_eq ▸ Finset.mem_union_right A huU, ?_⟩
                  unfold cOut
                  rw [ite_eq_right huNA]
                  exact Fin.ext (congrArg (fun t : Fin 3 => t.val + 1) hcu)
              have hkk (k : Fin 3) :
                  IsIndep G (colorClassOn V cOut ⟨k.val + 1, by omega⟩) ∧
                  (colorClassOn V cOut ⟨k.val + 1, by omega⟩).card = s := by
                rw [hcl_k k]
                refine ⟨?_, hc3_cards k⟩
                intro a ha b hb hab
                exact hc3_eq.1 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
                  ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
              have hclasses (i : Fin 4) :
                  IsIndep G (colorClassOn V cOut i) ∧ (colorClassOn V cOut i).card = s := by
                match i with
                | ⟨0, _⟩ =>
                  rw [hcl0]
                  refine ⟨hAi, ?_⟩
                  unfold A
                  rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hSX' hmX)]
                  exact hS0c
                | ⟨1, _⟩ => exact hkk 0
                | ⟨2, _⟩ => exact hkk 1
                | ⟨3, _⟩ => exact hkk 2
              exact ⟨proper_of_indep_classes (fun i => (hclasses i).1),
                fun i j => (hclasses i).2.trans (hclasses j).2.symm⟩
            by_cases h1in : i1 ∈ Acc
            · have h2not : i2 ∉ Acc := fun h2in => h3acc ⟨h1in, h2in⟩
              rw [ite_eq_left h1in]
              exact htwo_done i1 i2 h1in h2not h1f.1 h1f.2 h2f.1 h2f.2 h12_ne
            · have h2in : i2 ∈ Acc := h1_or_2.resolve_left h1in
              rw [ite_eq_right h1in]
              exact htwo_done i2 i1 h2in h1in h2f.1 h2f.2 h1f.1 h1f.2 h12_ne.symm

/-- **Proposition 7.10 (`prop:four`) algorithm**: repairs ANY near 4-coloring `c` of a `K_4`-free
graph `G` on `V` with `Δ(G[V]) ≤ 4` (with at most one invocation of `solveDisconnectedThree`
when `|Acc| = 1`)! -/
def repairNearFour (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) (c : Fin N → Fin 4) : Fin N → Fin 4 :=
  let cols : List (Fin 4) := List.finRange 4
  match cols.find? (fun i => decide ((colorClassOn V c i).card + 1 = s)) with
  | none => c
  | some iS =>
    let Acc := accessibleClasses G V 4 c iS
    if 2 ≤ Acc.card then
      repairNearFourGe2 G V s c
    else
      -- `|Acc| = 1`: run Lemma 7.6 (`cleanStagesLoop`) + Lemma 7.7 (`repairOneAccessible`)!
      let S := colorClassOn V c iS
      match cleanStagesLoop G V (V.card + 1) S with
      | none => c
      | some (S', v, w, c_s) =>
        match repairOneAccessible G V S' iS v w c_s with
        | none => c
        | some c1 =>
          if cols.all (fun i => decide ((colorClassOn V c1 i).card = s)) then c1
          else repairNearFourGe2 G V s c1

/-- **Proposition 7.10 (`prop:four`)**: for every `K_4`-free graph `G` on `V` with `|V| = 4s`
(`1 ≤ s`) and `Δ(G[V]) ≤ 4`, `repairNearFour G V s c` repairs any near 4-coloring `c` to an
exact equal 4-coloring `IsEqualOn G V 4`! -/
theorem repairNearFour_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} {c : Fin N → Fin 4}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s)
    (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hDeg4 : ∀ v ∈ V, degIn G V v ≤ 4)
    (hnear : ∃ iS iL : Fin 4,
      IsProperOn G V 4 c ∧ iS ≠ iL ∧
      (colorClassOn V c iS).card + 1 = s ∧
      (colorClassOn V c iL).card = s + 1 ∧
      ∀ k : Fin 4, k ≠ iS → k ≠ iL → (colorClassOn V c k).card = s) :
    IsEqualOn G V 4 (repairNearFour G V s c) := by
  obtain ⟨iS0, iL0, hnear0⟩ := hnear
  obtain ⟨hprop, hSL_ne, hS0c, hL0c, hrest0⟩ := hnear0
  set cols : List (Fin 4) := List.finRange 4
  have hfindS : cols.find? (fun i => decide ((colorClassOn V c i).card + 1 = s)) = some iS0 := by
    cases hf : cols.find? (fun i => decide ((colorClassOn V c i).card + 1 = s)) with
    | none =>
      exact False.elim (List.find?_eq_none.mp hf iS0 (List.mem_finRange iS0) (decide_eq_true hS0c))
    | some j =>
      have hj := List.find?_some hf; simp only [decide_eq_true_eq] at hj
      congr 1; by_contra hne
      by_cases hjl : j = iL0; subst hjl; omega; have := hrest0 j hne hjl; omega
  unfold repairNearFour; dsimp only; rw [hfindS]; dsimp only
  have hAcc := accessibleClasses_spec G V 4 c iS0
  set Acc := accessibleClasses G V 4 c iS0
  by_cases hge2 : 2 ≤ Acc.card
  · rw [ite_eq_left hge2]
    exact repairNearFourGe2_spec G (iS0 := iS0) (iL0 := iL0) hs hDeg4
      ⟨hprop, hSL_ne, hS0c, hL0c, hrest0⟩ hge2
  · rw [ite_eq_right hge2]
    set S := colorClassOn V c iS0
    have hAcc_eq : Acc = {iS0} := by
      have hsub : {iS0} ⊆ Acc := Finset.singleton_subset_iff.mpr hAcc.1
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; omega)).symm
    have hSt0 : CleanState G V s S := by
      refine ⟨Finset.filter_subset _ V, hS0c,
        fun a ha b hb hab => hprop a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm), ?_⟩
      intro u hu
      have ⟨huV, huNotS⟩ := Finset.mem_sdiff.mp hu
      have hcu_ne : c u ≠ iS0 := fun h => huNotS (Finset.mem_filter.mpr ⟨huV, h⟩)
      have hcu_notAcc : c u ∉ Acc := fun h => hcu_ne (Finset.mem_singleton.mp (hAcc_eq ▸ h))
      obtain ⟨w, hwS, huw⟩ := hAcc.2.1 (c u) hcu_notAcc iS0 hAcc.1 u (Finset.mem_filter.mpr ⟨huV, rfl⟩)
      exact Finset.card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hwS, huw⟩⟩
    have hlen_le : (k33Comps G (V \ S)).length + 1 ≤ V.card + 1 := by
      have hDeg3 := cleanState_deg3 G hDeg4 hSt0
      have hspec := k33Comps_spec G hDeg3
      have hcnt : ∀ (ls : List (Finset (Fin N))),
          (∀ Q ∈ ls, Q ⊆ V ∧ Q.Nonempty) → ls.Pairwise Disjoint →
          ls.length ≤ (ls.foldr (· ∪ ·) ∅).card ∧ ls.foldr (· ∪ ·) ∅ ⊆ V := by
        intro ls; induction ls with
        | nil => intro _ _; simp
        | cons Q tl ih =>
          intro h1 h2; have ⟨hph, hpt⟩ := List.pairwise_cons.mp h2
          have ⟨hQV, hQne⟩ := h1 Q List.mem_cons_self
          have ⟨hrec1, hrec2⟩ := ih (fun R hR => h1 R (List.mem_cons_of_mem Q hR)) hpt
          have hmem_f : ∀ (l : List (Finset (Fin N))) (x : Fin N), x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ R ∈ l, x ∈ R := fun l x => by
            induction l with | nil => simp | cons R t iht => simp [iht]
          have hdisj : Disjoint Q (tl.foldr (· ∪ ·) ∅) := by
            rw [Finset.disjoint_left]; intro z hzQ hztl
            obtain ⟨R, hR, hzR⟩ := (hmem_f tl z).mp hztl
            exact Finset.disjoint_left.mp (hph R hR) hzQ hzR
          simp only [List.foldr_cons, List.length_cons]
          rw [Finset.card_union_of_disjoint hdisj]
          have hpos : 1 ≤ Q.card := Finset.card_pos.mpr hQne
          exact ⟨by omega, Finset.union_subset hQV hrec2⟩
      have hres := hcnt (k33Comps G (V \ S))
        (fun Q hQ => ⟨Subset.trans (hspec.1 Q hQ).2.1 Finset.sdiff_subset,
          Finset.card_pos.mp (by rw [(hspec.1 Q hQ).2.2.1.2.1]; decide)⟩) hspec.2.2.1
      have hleV := Finset.card_le_card hres.2
      omega
    obtain ⟨S', v, w, c_s, hclean, hSt', hPair⟩ :=
      cleanStagesLoop_spec G hs hcard hK4 hDeg4 (V.card + 1) S hlen_le hSt0
    rw [hclean]; dsimp only
    obtain ⟨c1, h1eq, h1res⟩ := repairOneAccessible_spec G (iS := iS0) hs hcard hK4 hDeg4 hSt' hPair
    rw [h1eq]; dsimp only
    split_ifs with hall_eq
    · rcases h1res with heq | ⟨iL1, hnear1, _⟩
      · exact heq
      · exfalso
        have hS1 := List.all_eq_true.mp hall_eq iS0 (List.mem_finRange iS0)
        simp only [decide_eq_true_eq] at hS1
        have := hnear1.2.2.1; omega
    · rcases h1res with heq | ⟨iL1, hnear1, hge2_1⟩
      · exfalso
        have hcards1 := equalOn_class_card (by decide : 1 ≤ 4) hcard heq
        exact hall_eq (List.all_eq_true.mpr (fun i _ => decide_eq_true (hcards1 i)))
      · exact repairNearFourGe2_spec G (iS0 := iS0) (iL0 := iL1) hs hDeg4 hnear1 hge2_1

/-- Edge-insertion loop for residual `K_4`-free graphs with `Δ ≤ 4` (mirrors `RepairThree.insertEdgesThreeLoop`). -/
def insertEdgesFourLoop (V : Finset (Fin N)) (s : ℕ) :
    List (Fin N × Fin N) → List (Fin N × Fin N) → (Fin N → Fin 4) → Fin N → Fin 4
  | _, [], c => c
  | built, (u, v) :: rest, c =>
    let built' := (u, v) :: built
    let H' := graphOfEdgeList built'
    let c1 := holeRepairEdge H' V 4 u v c
    let c2 :=
      if decide (∀ i j : Fin 4, (colorClassOn V c1 i).card = (colorClassOn V c1 j).card) then c1
      else repairNearFour H' V s c1
    insertEdgesFourLoop V s built' rest c2

/-- Residual 4-color solver for `K_4`-free graphs with `Δ(G[V]) ≤ 4` and `|V| = 4s` (`1 ≤ s`). -/
def solveResidualFour (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) : Fin N → Fin 4 :=
  insertEdgesFourLoop V s [] (edgesInList G V) (initEqualColor V 4 (by decide))

lemma insertEdgesFourLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s)
    (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hDeg4 : ∀ v ∈ V, degIn G V v ≤ 4) :
    ∀ (rest built : List (Fin N × Fin N)) (c : Fin N → Fin 4),
      (∀ e ∈ built, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      (∀ e ∈ rest, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      (∀ e ∈ rest, e ∉ built ∧ (e.2, e.1) ∉ built) →
      rest.Nodup →
      (∀ e ∈ rest, e.1 < e.2) →
      IsEqualOn (graphOfEdgeList built) V 4 c →
      IsEqualOn (graphOfEdgeList (rest.reverse ++ built)) V 4 (insertEdgesFourLoop V s built rest c) := by
  intro rest
  induction rest with
  | nil =>
    intro built c _ _ _ _ _ heq
    simpa [insertEdgesFourLoop] using heq
  | cons e tl ih =>
    obtain ⟨u, v⟩ := e
    intro built c hbuilt hrest hfresh hnd hlt heq
    have ⟨huV, hvV, huvG⟩ := hrest (u, v) List.mem_cons_self
    have huv_lt : u < v := hlt (u, v) List.mem_cons_self
    set built' := (u, v) :: built
    set H' := graphOfEdgeList built'
    have hbuilt' : ∀ e' ∈ built', e'.1 ∈ V ∧ e'.2 ∈ V ∧ G.Adj e'.1 e'.2 := by
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he''
      · exact ⟨huV, hvV, huvG⟩
      · exact hbuilt e' he''
    have hsubG : ∀ x y, H'.Adj x y → G.Adj x y := by
      intro x y ⟨_, hmem⟩
      rcases hmem with h | h
      · exact (hbuilt' (x, y) h).2.2
      · exact (hbuilt' (y, x) h).2.2.symm
    have hDeg4' : ∀ x ∈ V, degIn H' V x ≤ 4 := fun x hx =>
      le_trans (degIn_mono_graph hsubG V x) (hDeg4 x hx)
    have hK4' : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn H' Q :=
      fun Q hQV hQc hcl => hK4 Q hQV hQc (fun a ha b hb hne => hsubG a b (hcl a ha b hb hne))
    have hOre' : HasOreOn H' V (2 * 4) := fun a ha b hb _ => by
      rw [two_mul]
      exact Nat.add_le_add (hDeg4' a ha) (hDeg4' b hb)
    have hK5' : ∀ Q ⊆ V, Q.card = 4 + 1 → ¬ IsCliqueIn H' Q := by
      intro Q hQ hq hcl
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      exact hK4' (Q.erase a) (Subset.trans (Finset.erase_subset a Q) hQ)
        (by rw [Finset.card_erase_of_mem ha, hq])
        (fun x hx y hy => hcl x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2)
    have huvH' : H'.Adj u v := ⟨ne_of_lt huv_lt, Or.inl List.mem_cons_self⟩
    have hdel_eq : ∀ x y, (delEdge H' u v).Adj x y → (graphOfEdgeList built).Adj x y := by
      intro x y ⟨⟨hne, hmem⟩, hnotuv⟩
      refine ⟨hne, ?_⟩
      rcases hmem with h | h
      · rcases List.mem_cons.mp h with heq' | hm'
        · cases heq'; exact absurd (Or.inl ⟨rfl, rfl⟩) hnotuv
        · exact Or.inl hm'
      · rcases List.mem_cons.mp h with heq' | hm'
        · cases heq'; exact absurd (Or.inr ⟨rfl, rfl⟩) hnotuv
        · exact Or.inr hm'
    have heq_del : IsEqualOn (delEdge H' u v) V 4 c :=
      ⟨fun x hx y hy hxy => heq.1 x hx y hy (hdel_eq x y hxy), heq.2⟩
    have hrep := holeRepairEdge_spec H' (by decide : 3 ≤ 4) hcard hOre' hK5' huV hvV huvH' heq_del
    set c1 := holeRepairEdge H' V 4 u v c
    have hc2_eq : IsEqualOn H' V 4
        (if decide (∀ i j : Fin 4, (colorClassOn V c1 i).card = (colorClassOn V c1 j).card) then c1
         else repairNearFour H' V s c1) := by
      split_ifs with heqc1
      · rcases hrep with hE | hN
        · exact hE
        · exact ⟨hN.1, of_decide_eq_true heqc1⟩
      · rcases hrep with hE | hN
        · exfalso; exact heqc1 (decide_eq_true hE.2)
        · obtain ⟨iS, iL, hclasses⟩ := nearOn_base_card (by decide : 2 ≤ 4) hcard hN
          exact repairNearFour_spec H' hs hcard hK4' hDeg4' ⟨iS, iL, hN.1, hclasses⟩
    have htl_fresh : ∀ e' ∈ tl, e' ∉ built' ∧ (e'.2, e'.1) ∉ built' := by
      intro e' he'
      have ⟨hf1, hf2⟩ := hfresh e' (List.mem_cons_of_mem _ he')
      have hne1 : e' ≠ (u, v) := fun h => (List.nodup_cons.mp hnd).1 (h ▸ he')
      have hne2 : (e'.2, e'.1) ≠ (u, v) := by
        intro h
        have hlt' := hlt e' (List.mem_cons_of_mem _ he')
        have h1 : e'.2 = u := congrArg Prod.fst h
        have h2 : e'.1 = v := congrArg Prod.snd h
        omega
      exact ⟨fun hm => by rcases List.mem_cons.mp hm with h | h <;> contradiction,
             fun hm => by rcases List.mem_cons.mp hm with h | h <;> contradiction⟩
    have hrec := ih built' _ hbuilt'
      (fun e' he' => hrest e' (List.mem_cons_of_mem _ he'))
      htl_fresh (List.nodup_cons.mp hnd).2
      (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
      hc2_eq
    have hlist_eq : ((u, v) :: tl).reverse ++ built = tl.reverse ++ built' := by
      simp [built', List.reverse_cons, List.append_assoc]
    rw [hlist_eq]
    exact hrec

theorem solveResidualFour_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ}
    (hs : 1 ≤ s) (hcard : V.card = 4 * s)
    (hK4 : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hDeg4 : ∀ v ∈ V, degIn G V v ≤ 4) :
    IsEqualOn G V 4 (solveResidualFour G V s) := by
  unfold solveResidualFour
  set es := edgesInList G V
  have hrest : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2 := by
    intro e he
    simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort] at he
    obtain ⟨u, hu, v, hv, h⟩ := he
    split_ifs at h with hlt
    · cases h; exact ⟨hu, hv, hlt.2⟩
  have hlt : ∀ e ∈ es, e.1 < e.2 := by
    intro e he
    simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort] at he
    obtain ⟨u, _, v, _, h⟩ := he
    split_ifs at h with hlt'
    · cases h; exact hlt'.1
  have hnd : es.Nodup := by
    have hnd_vs : (V.sort (· ≤ ·)).Nodup := V.sort_nodup (· ≤ ·)
    unfold es edgesInList
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · have hinj : ∀ (l : List (Fin N)), l.Nodup →
          (l.filterMap (fun v => if u < v ∧ G.Adj u v then some (u, v) else none)).Nodup := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a tl ihl =>
          intro hnd_l
          have ⟨ha_not, hnd_tl⟩ := List.nodup_cons.mp hnd_l
          simp only [List.filterMap_cons]
          split_ifs with hok
          · refine List.nodup_cons.mpr ⟨fun hm => ?_, ihl hnd_tl⟩
            obtain ⟨b, hb, hbeq⟩ := List.mem_filterMap.mp hm
            split_ifs at hbeq with hok'
            · cases hbeq; exact ha_not hb
          · exact ihl hnd_tl
      exact hinj _ hnd_vs
    · refine hnd_vs.imp_of_mem (fun {u1 u2} _ _ hne => ?_)
      intro p hp1 hp2
      obtain ⟨v1, _, hv1⟩ := List.mem_filterMap.mp hp1
      obtain ⟨v2, _, hv2⟩ := List.mem_filterMap.mp hp2
      split_ifs at hv1 with h1; split_ifs at hv2 with h2
      · cases hv1; cases hv2; exact hne rfl
  have hres := insertEdgesFourLoop_spec G hs hcard hK4 hDeg4 es []
    (initEqualColor V 4 (by decide)) (fun _ h => by simp at h) hrest
    (fun _ _ => by simp) hnd hlt (initEqualColor_spec V (by decide) hcard)
  refine ⟨fun u hu v hv huv => ?_, hres.2⟩
  have hne : u ≠ v := G.ne_of_adj huv
  have hmem : (u, v) ∈ es.reverse ∨ (v, u) ∈ es.reverse := by
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · left; rw [List.mem_reverse]
      simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
      exact ⟨u, hu, v, hv, by simp [hlt', huv]⟩
    · right; rw [List.mem_reverse]
      simp only [es, edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
      exact ⟨v, hv, u, hu, by simp [hgt', huv.symm]⟩
  exact hres.1 u hu v hv ⟨hne, by simpa using hmem⟩

/-- **Complete Ordinary Four-Color Construction (`Δ ≤ 4`, `4 ∣ |V|`)**:
via `section6Solve 4` + `solveResidualFour`! -/
def solveOrdinaryFour (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (s : ℕ) : (Fin N → Fin 4) × ℕ × ℕ × ℕ :=
  section6Solve 4 (by decide) (fun G' _ V' s' => solveResidualFour G' V' s') (s + 1) G V s

theorem solveOrdinaryFour_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {s : ℕ} (hs : 1 ≤ s) (hcard : V.card = 4 * s)
    (hAdm : IsAdmissibleOn G V 4) (hDeg4 : ∀ v ∈ V, degIn G V v ≤ 4) :
    let (c, red, pa, sc) := solveOrdinaryFour G V s
    IsEqualOn G V 4 c ∧ red ≤ s ∧ pa ≤ 4 ∧ sc ≤ 1 := by
  unfold solveOrdinaryFour
  exact section6Solve_spec 4 (by decide) 4 (by decide)
    (fun G' _ V' s' => solveResidualFour G' V' s')
    (fun G' _ V' s' hs3 hVc _ _ hdeg4 hnoK4 =>
      solveResidualFour_spec G' (by omega) hVc hnoK4 hdeg4)
    (s + 1) G V s (by omega) hs hcard hAdm hDeg4

/-- **Equitable Ordinary Four-Color Construction for Arbitrary Order `C.card` (`Δ ≤ 4`)**:
pads `C` by `pad = (4 - C.card % 4) % 4 < 4` clique vertices via `BicliqueTransfer.paddedGraph`
and restricts the equal 4-coloring back to `C`! -/
def solveOrdinaryFourEquitable (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : Finset (Fin N)) : Fin N → Fin 4 :=
  if C.card = 0 then fun _ => ⟨0, by decide⟩
  else
    let pad := (4 - C.card % 4) % 4
    let Gp := BicliqueTransfer.paddedGraph G pad
    let Cp := BicliqueTransfer.paddedSet C pad
    let s := (C.card + pad) / 4
    let cp := (solveOrdinaryFour Gp Cp s).1
    fun v => cp (Fin.castAdd pad v)

theorem solveOrdinaryFourEquitable_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C : Finset (Fin N)} (hAdm : IsAdmissibleOn G C 4) (hDeg4 : ∀ v ∈ C, degIn G C v ≤ 4) :
    BicliqueTransfer.IsEquitableOn G C 4 (solveOrdinaryFourEquitable G C) := by
  unfold solveOrdinaryFourEquitable
  split_ifs with h0
  · have hCe : C = ∅ := Finset.card_eq_zero.mp h0
    subst hCe; exact ⟨fun _ h => by simp at h, fun _ _ => by simp [colorClassOn]⟩
  · set pad := (4 - C.card % 4) % 4
    have hpad_lt : pad < 4 := Nat.mod_lt _ (by decide)
    have hdiv4 : (C.card + pad) % 4 = 0 := by unfold pad; omega
    have hs1 : 1 ≤ (C.card + pad) / 4 := by omega
    have hps := BicliqueTransfer.paddedSet_spec G (C := C) (r := 4) hpad_lt
    have hcard_eq : (BicliqueTransfer.paddedSet C pad).card = 4 * ((C.card + pad) / 4) := by
      rw [hps.1]
      omega
    have hord := solveOrdinaryFour_spec (BicliqueTransfer.paddedGraph G pad) hs1
      hcard_eq (hps.2.2.2.2.2.1 hAdm) (hps.2.2.2.2.1 4 hDeg4 (by omega))
    exact hps.2.2.2.2.2.2 _ hord.1

end RepairFour

end KKMS
