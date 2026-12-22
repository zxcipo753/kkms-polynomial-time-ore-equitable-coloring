module

public import KKMS.ImbalanceRegular
public import KKMS.RepairThree

@[expose] public section

/-!
# Section 8.3 & Disconnected Compensation: Biclique Transfers, Clique Padding, and Disconnected 3-Coloring

This shared module provides:
1. Subset equitability (`IsEquitableOn`, `EquitablyColorableOn`) and exact clique padding
   (`padWithClique`) converting any ordinary component to order divisible by `r` while preserving
   `Θ ≤ 2r`, `Δ ≤ r`, and admissibility.
2. Exact component classification (`classifyComp`: `K_{r+1}`, odd-shore biclique `K_{m, 2r-m}`,
   or ordinary admissible component).
3. Equitable alignment of disjoint components (`alignTwoEquitable`, `alignEquitableList`).
4. Odd-shore biclique transfer `2·1 - e_i + e_j` (`colorOddBiclique`, Proposition 8.2 `prop:test`).
5. Universal disconnected composer (`composeWithBicliques`) + exact obstruction converse
   (`not_equitablyColorableOn_of_obstruction`).
6. Complete disconnected 3-color solver (`solveDisconnectedThree`), immediately serving both
   Lemma 7.7 (`lem:one` in `RepairFour.lean`) and Theorem 1.3(i) (`EqualityDecision.lean`).
-/

namespace KKMS

open SimpleGraph

namespace BicliqueTransfer

open Imbalance ImbalanceRegular

private lemma getD_of_bound {α : Type} (xs : List α) (d : α) {i : ℕ} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

variable {N : ℕ}

/-! ### 1. Subset Equitability and Clique Padding (`G ⊔ K_{pad}`) -/

/-- A proper `r`-coloring of `G[V]` whose color-class sizes on `V` differ by at most `1`. -/
def IsEquitableOn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) : Prop :=
  IsProperOn G V r c ∧ ∀ i j : Fin r, (colorClassOn V c i).card ≤ (colorClassOn V c j).card + 1

/-- Existence of an equitable `r`-coloring of `G[V]`. -/
def EquitablyColorableOn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (r : ℕ) : Prop :=
  ∃ c : Fin N → Fin r, IsEquitableOn G V r c

lemma isEquitableOn_of_isEqualOn {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {r : ℕ} {c : Fin N → Fin r}
    (h : IsEqualOn G V r c) : IsEquitableOn G V r c :=
  ⟨h.1, fun i j => by rw [h.2 i j]; omega⟩

lemma colorClassOn_sum (V : Finset (Fin N)) {r : ℕ} (c : Fin N → Fin r) :
    ∑ i : Fin r, (colorClassOn V c i).card = V.card := by
  unfold colorClassOn
  rw [← Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr (fun u h1 h2 =>
    hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
  congr 1; ext u; simp

/-- Every equitable `r`-coloring of `V` has every color class of size `V.card / r` or `V.card / r + 1`,
with exactly `V.card % r` classes of size `V.card / r + 1`! -/
lemma equitableOn_card_bounds {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {r : ℕ} {c : Fin N → Fin r}
    (hr : 1 ≤ r) (heq : IsEquitableOn G V r c) :
    (∀ i : Fin r, (colorClassOn V c i).card = V.card / r ∨ (colorClassOn V c i).card = V.card / r + 1) ∧
    ((Finset.univ : Finset (Fin r)).filter (fun i => (colorClassOn V c i).card = V.card / r + 1)).card = V.card % r := by
  have hsum := colorClassOn_sum V c
  let q := V.card / r
  let rem := V.card % r
  have hdiv : r * q + rem = V.card := by dsimp only [q, rem]; exact Nat.div_add_mod V.card r
  have hrem_lt : rem < r := Nat.mod_lt V.card (by omega)
  have hge_q : ∀ i : Fin r, q ≤ (colorClassOn V c i).card := fun i => by
    by_contra hlt
    have hle_all : ∀ j : Fin r, (colorClassOn V c j).card ≤ q := fun j => by have := heq.2 j i; omega
    have hsum_lt : ∑ j : Fin r, (colorClassOn V c j).card < r * q := by
      have h1 : ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, (colorClassOn V c j).card ≤ (r - 1) * q := by
        calc ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, (colorClassOn V c j).card
            ≤ ∑ _j ∈ (Finset.univ : Finset (Fin r)).erase i, q := Finset.sum_le_sum (fun j _ => hle_all j)
          _ = (r - 1) * q := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have : q + (r - 1) * q = r * q := by
        calc q + (r - 1) * q = (1 + (r - 1)) * q := by rw [Nat.add_mul, Nat.one_mul]
          _ = r * q := by rw [show 1 + (r - 1) = r by omega]
      omega
    omega
  have hle_q1 : ∀ i : Fin r, (colorClassOn V c i).card ≤ q + 1 := fun i => by
    by_contra hgt
    have hge_all : ∀ j : Fin r, q + 1 ≤ (colorClassOn V c j).card := fun j => by have := heq.2 i j; omega
    have hsum_gt : r * (q + 1) < ∑ j : Fin r, (colorClassOn V c j).card := by
      have h1 : (r - 1) * (q + 1) ≤ ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, (colorClassOn V c j).card := by
        calc (r - 1) * (q + 1)
            = ∑ _j ∈ (Finset.univ : Finset (Fin r)).erase i, (q + 1) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, (colorClassOn V c j).card :=
                Finset.sum_le_sum (fun j _ => hge_all j)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have : (q + 1) + (r - 1) * (q + 1) = r * (q + 1) := by
        calc (q + 1) + (r - 1) * (q + 1) = (1 + (r - 1)) * (q + 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = r * (q + 1) := by rw [show 1 + (r - 1) = r by omega]
      omega
    have : r * (q + 1) = r * q + r := by ring
    omega
  have hor : ∀ i : Fin r, (colorClassOn V c i).card = q ∨ (colorClassOn V c i).card = q + 1 := fun i => by
    have := hge_q i; have := hle_q1 i; omega
  refine ⟨hor, ?_⟩
  let big := (Finset.univ : Finset (Fin r)).filter (fun i => (colorClassOn V c i).card = q + 1)
  let small := (Finset.univ : Finset (Fin r)).filter (fun i => (colorClassOn V c i).card ≠ q + 1)
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
    (p := fun i => (colorClassOn V c i).card = q + 1)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  change big.card + small.card = r at hpart
  have hsum2 : ∑ i : Fin r, (colorClassOn V c i).card = big.card * (q + 1) + small.card * q := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r)) (fun i => (colorClassOn V c i).card = q + 1)]
    have h1 : ∑ i ∈ big, (colorClassOn V c i).card = big.card * (q + 1) := by
      have hbig : ∀ i ∈ big, (colorClassOn V c i).card = q + 1 :=
        fun _ hi => (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl hbig, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ i ∈ small, (colorClassOn V c i).card = small.card * q := by
      have hsmall : ∀ i ∈ small, (colorClassOn V c i).card = q :=
        fun i hi => (hor i).resolve_right (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl hsmall, Finset.sum_const, smul_eq_mul]
    exact congrArg₂ (· + ·) h1 h2
  have hlin : big.card * (q + 1) + small.card * q = (big.card + small.card) * q + big.card := by ring
  rw [hsum, hlin, hpart] at hsum2
  change big.card = rem
  exact Nat.add_left_cancel (hsum2.symm.trans hdiv.symm)

/-- When `r ∣ V.card`, every equitable `r`-coloring of `V` is equal! -/
lemma isEqualOn_of_isEquitableOn_dvd {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {r : ℕ} {c : Fin N → Fin r}
    (hr : 1 ≤ r) (hdvd : V.card % r = 0) (heq : IsEquitableOn G V r c) :
    IsEqualOn G V r c := by
  have ⟨hor, hbig⟩ := equitableOn_card_bounds hr heq
  rw [hdvd] at hbig
  have hnone : ∀ i : Fin r, (colorClassOn V c i).card = V.card / r := fun i => by
    refine (hor i).resolve_right (fun hi => ?_)
    have hpos : 0 < ((Finset.univ : Finset (Fin r)).filter (fun j => (colorClassOn V c j).card = V.card / r + 1)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    omega
  exact ⟨heq.1, fun i j => (hnone i).trans (hnone j).symm⟩

private theorem castAdd_inj (n k : ℕ) : Function.Injective (Fin.castAdd k : Fin n → Fin (n + k)) := by
  intro i j h
  have hv := congrArg Fin.val h
  exact Fin.ext hv

private theorem natAdd_inj (k n : ℕ) : Function.Injective (Fin.natAdd n : Fin k → Fin (n + k)) := by
  intro i j h
  have hv : n + i.val = n + j.val := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel hv)

/-- Graph `G ⊔ K_{pad}` on `Fin (N + pad)` obtained by adjoining a disjoint clique `K_{pad}`! -/
def paddedGraph (G : SimpleGraph (Fin N)) (pad : ℕ) : SimpleGraph (Fin (N + pad)) where
  Adj u v :=
    (∃ (hu : u.val < N) (hv : v.val < N), G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (N ≤ u.val ∧ N ≤ v.val ∧ u ≠ v)
  symm := ⟨fun u v h => by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, hv, hne⟩
    · exact Or.inl ⟨hv, hu, hadj.symm⟩
    · exact Or.inr ⟨hv, hu, hne.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, _, hadj⟩ | ⟨_, _, hne⟩
    · exact G.loopless.irrefl _ hadj
    · exact hne rfl⟩

instance instDecidableRelPaddedGraph (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (pad : ℕ) :
    DecidableRel (paddedGraph G pad).Adj := fun u v => by
  unfold paddedGraph; dsimp only
  by_cases hu : u.val < N
  · by_cases hv : v.val < N
    · by_cases hadj : G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      · exact isTrue (Or.inl ⟨hu, hv, hadj⟩)
      · exact isFalse (by rintro (⟨_, _, h⟩ | ⟨h1, _, _⟩); exact hadj h; omega)
    · exact isFalse (by rintro (⟨_, h, _⟩ | ⟨h1, _, _⟩) <;> omega)
  · by_cases hv : v.val < N
    · exact isFalse (by rintro (⟨h, _, _⟩ | ⟨_, h2, _⟩) <;> omega)
    · by_cases hne : u ≠ v
      · exact isTrue (Or.inr ⟨by omega, by omega, hne⟩)
      · exact isFalse (by rintro (⟨h, _, _⟩ | ⟨_, _, h⟩); omega; exact hne h)

/-- Vertex subset `C ⊔ K_{pad}` inside `Fin (N + pad)`. -/
def paddedSet (C : Finset (Fin N)) (pad : ℕ) : Finset (Fin (N + pad)) :=
  C.map ⟨Fin.castAdd pad, by
    intro i j h
    have hv := congrArg Fin.val h
    exact Fin.ext hv⟩ ∪
    (Finset.univ : Finset (Fin pad)).map ⟨Fin.natAdd N, by
      intro i j h
      have hv : N + i.val = N + j.val := congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel hv)⟩

lemma paddedSet_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C : Finset (Fin N)} {r pad : ℕ} (hpad_lt : pad < r) :
    let Gp := paddedGraph G pad
    let Vp := paddedSet C pad
    Vp.card = C.card + pad ∧
    (∀ u ∈ C, degIn Gp Vp (Fin.castAdd pad u) = degIn G C u) ∧
    (∀ t : Fin pad, degIn Gp Vp (Fin.natAdd N t) = pad - 1) ∧
    (HasOreOn G C (2 * r) → HasOreOn Gp Vp (2 * r)) ∧
    (∀ maxD, (∀ u ∈ C, degIn G C u ≤ maxD) → pad ≤ maxD + 1 → ∀ w ∈ Vp, degIn Gp Vp w ≤ maxD) ∧
    (IsAdmissibleOn G C r → IsAdmissibleOn Gp Vp r) ∧
    (∀ c : Fin (N + pad) → Fin r, IsEqualOn Gp Vp r c →
      IsEquitableOn G C r (fun u => c (Fin.castAdd pad u))) := by
  set Gp := paddedGraph G pad
  set Vp := paddedSet C pad
  set C' := C.map ⟨Fin.castAdd pad, castAdd_inj N pad⟩
  set K' := (Finset.univ : Finset (Fin pad)).map ⟨Fin.natAdd N, natAdd_inj pad N⟩
  have hdisj : Disjoint C' K' := Finset.disjoint_left.mpr (fun w h1 h2 => by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨t, _, ht⟩ := Finset.mem_map.mp h2
    have hv : N + t.val = u.val := congrArg Fin.val ht
    omega)
  have hcard : Vp.card = C.card + pad := by
    change (C' ∪ K').card = C.card + pad
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdegC : ∀ u ∈ C, degIn Gp Vp (Fin.castAdd pad u) = degIn G C u := fun u _ => by
    have hbij : (nbrsIn G C u).map ⟨Fin.castAdd pad, castAdd_inj N pad⟩ = nbrsIn Gp Vp (Fin.castAdd pad u) := by
      ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_nbrsIn]
      constructor
      · rintro ⟨v, ⟨hvC, huv⟩, rfl⟩
        exact ⟨Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hvC, rfl⟩), Or.inl ⟨u.isLt, v.isLt, huv⟩⟩
      · rintro ⟨hwV, hadj⟩
        rcases hadj with ⟨_, hwN, huv⟩ | ⟨huN, _, _⟩
        · rcases Finset.mem_union.mp hwV with hwC' | hwK'
          · obtain ⟨v, hvC, rfl⟩ := Finset.mem_map.mp hwC'
            exact ⟨v, ⟨hvC, huv⟩, rfl⟩
          · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hwK'; dsimp only [Function.Embedding.coeFn_mk, Fin.natAdd] at hwN; omega
        · exact absurd u.isLt (Nat.not_lt_of_ge huN)
    unfold degIn; rw [← hbij, Finset.card_map]
  have hdegK : ∀ t : Fin pad, degIn Gp Vp (Fin.natAdd N t) = pad - 1 := fun t => by
    have hbij : ((Finset.univ : Finset (Fin pad)).erase t).map ⟨Fin.natAdd N, natAdd_inj pad N⟩ =
        nbrsIn Gp Vp (Fin.natAdd N t) := by
      ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase, Finset.mem_univ, and_true, mem_nbrsIn]
      constructor
      · rintro ⟨s, hst, rfl⟩
        exact ⟨Finset.mem_union_right _ (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩),
          Or.inr ⟨Nat.le_add_right N t.val, Nat.le_add_right N s.val, fun h => hst (natAdd_inj pad N h.symm)⟩⟩
      · rintro ⟨hwV, hadj⟩
        rcases hadj with ⟨htN, _, _⟩ | ⟨_, hwN, hne⟩
        · dsimp only [Fin.natAdd] at htN; omega
        · rcases Finset.mem_union.mp hwV with hwC' | hwK'
          · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hwC'
            exact absurd u.isLt (Nat.not_lt_of_ge hwN)
          · obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hwK'
            exact ⟨s, fun h => hne (congrArg (Fin.natAdd N) h.symm), rfl⟩
    unfold degIn; rw [← hbij, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
  have hOre_fn : HasOreOn G C (2 * r) → HasOreOn Gp Vp (2 * r) := fun hOre w1 hw1 w2 hw2 hadj => by
    rcases hadj with ⟨h1, h2, hG⟩ | ⟨h1, h2, _⟩
    · rcases Finset.mem_union.mp hw1 with hw1C | hw1K
      · rcases Finset.mem_union.mp hw2 with hw2C | hw2K
        · obtain ⟨u1, hu1, rfl⟩ := Finset.mem_map.mp hw1C
          obtain ⟨u2, hu2, rfl⟩ := Finset.mem_map.mp hw2C
          dsimp only [Function.Embedding.coeFn_mk] at h1 h2 hG ⊢
          rw [hdegC u1 hu1, hdegC u2 hu2]; exact hOre u1 hu1 u2 hu2 hG
        · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hw2K; dsimp only [Function.Embedding.coeFn_mk, Fin.natAdd] at h2; omega
      · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hw1K; dsimp only [Function.Embedding.coeFn_mk, Fin.natAdd] at h1; omega
    · rcases Finset.mem_union.mp hw1 with hw1C | hw1K
      · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw1C; exact absurd u.isLt (Nat.not_lt_of_ge h1)
      · rcases Finset.mem_union.mp hw2 with hw2C | hw2K
        · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw2C; exact absurd u.isLt (Nat.not_lt_of_ge h2)
        · obtain ⟨t1, _, rfl⟩ := Finset.mem_map.mp hw1K; obtain ⟨t2, _, rfl⟩ := Finset.mem_map.mp hw2K
          dsimp only [Function.Embedding.coeFn_mk]; rw [hdegK t1, hdegK t2]; omega
  have hMaxD : ∀ maxD, (∀ u ∈ C, degIn G C u ≤ maxD) → pad ≤ maxD + 1 → ∀ w ∈ Vp, degIn Gp Vp w ≤ maxD := fun maxD hd hp w hw => by
    rcases Finset.mem_union.mp hw with hwC | hwK
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hwC; dsimp only [Function.Embedding.coeFn_mk]; rw [hdegC u hu]; exact hd u hu
    · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hwK; dsimp only [Function.Embedding.coeFn_mk]; rw [hdegK t]; omega
  have hAdm_fn : IsAdmissibleOn G C r → IsAdmissibleOn Gp Vp r := fun hAdm => by
    refine ⟨hOre_fn hAdm.1, ?_, ?_⟩
    · intro Q hQV hQc hQcl
      -- No edge crosses between `C'` and `K'`, so `Q ⊆ C'` OR `Q ⊆ K'` (`|K'| = pad < r < r + 1`, impossible!)
      have hsub_or : Q ⊆ C' ∨ Q ⊆ K' := by
        obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        rcases Finset.mem_union.mp (hQV hq0) with h0C | h0K
        · left; intro q hq
          rcases Finset.mem_union.mp (hQV hq) with hC | hK
          · exact hC
          · exfalso; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h0C; obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hK
            have hne : Fin.castAdd pad u ≠ Fin.natAdd N t := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            rcases hQcl _ hq0 _ hq hne with ⟨_, ht, _⟩ | ⟨hu, _, _⟩ <;> [ (dsimp at ht; omega) ; (dsimp at hu; omega) ]
        · right; intro q hq
          rcases Finset.mem_union.mp (hQV hq) with hC | hK
          · exfalso; obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp h0K; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hC
            have hne : Fin.natAdd N t ≠ Fin.castAdd pad u := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            rcases hQcl _ hq0 _ hq hne with ⟨ht, _, _⟩ | ⟨_, hu, _⟩ <;> [ (dsimp at ht; omega) ; (dsimp at hu; omega) ]
          · exact hK
      rcases hsub_or with hQC | hQK
      · let Q0 : Finset (Fin N) := C.filter (fun u => Fin.castAdd pad u ∈ Q)
        have hQ0img : Q0.map ⟨Fin.castAdd pad, castAdd_inj N pad⟩ = Q := by
          ext w; simp only [Q0, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter]
          exact ⟨fun ⟨u, ⟨_, hu⟩, h⟩ => h ▸ hu, fun hw => by obtain ⟨u, huC, rfl⟩ := Finset.mem_map.mp (hQC hw); exact ⟨u, ⟨huC, hw⟩, rfl⟩⟩
        have hcardQ : Q0.card = Q.card := by rw [← hQ0img, Finset.card_map]
        refine hAdm.2.1 Q0 (Finset.filter_subset _ _) (hcardQ.trans hQc) ?_
        intro u hu v hv huv
        rcases hQcl _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2 (fun h => huv (castAdd_inj N pad h)) with
          ⟨_, _, hG⟩ | ⟨huN, _, _⟩
        · exact hG
        · exact absurd u.isLt (Nat.not_lt_of_ge huN)
      · have hle := Finset.card_le_card hQK
        change Q.card ≤ ((Finset.univ : Finset (Fin pad)).map ⟨Fin.natAdd N, natAdd_inj pad N⟩).card at hle
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle; omega
    · intro A B hAV hBV hdisjAB hodd hA1 hAlt hsum hbi
      have hB1 : 1 ≤ B.card := by omega
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hno_cross : ∀ x ∈ C', ∀ y ∈ K', ¬ Gp.Adj x y := fun x hx y hy hadj => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hy
        rcases hadj with ⟨_, ht, _⟩ | ⟨hu, _, _⟩ <;> [ (dsimp at ht; omega) ; (dsimp at hu; omega) ]
      rcases Finset.mem_union.mp (hAV ha0) with ha0C | ha0K
      · have hBC : B ⊆ C' := fun b hb => (Finset.mem_union.mp (hBV hb)).resolve_right (fun hbK => hno_cross a0 ha0C b hbK (hbi a0 ha0 b hb))
        have hAC : A ⊆ C' := fun a ha => (Finset.mem_union.mp (hAV ha)).resolve_right (fun haK => hno_cross b0 (hBC hb0) a haK (hbi a ha b0 hb0).symm)
        let A0 := C.filter (fun u => Fin.castAdd pad u ∈ A)
        let B0 := C.filter (fun u => Fin.castAdd pad u ∈ B)
        have hA0img : A0.map ⟨Fin.castAdd pad, castAdd_inj N pad⟩ = A := by
          ext w; simp only [A0, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter]
          exact ⟨fun ⟨u, ⟨_, hu⟩, h⟩ => h ▸ hu, fun hw => by obtain ⟨u, huC, rfl⟩ := Finset.mem_map.mp (hAC hw); exact ⟨u, ⟨huC, hw⟩, rfl⟩⟩
        have hB0img : B0.map ⟨Fin.castAdd pad, castAdd_inj N pad⟩ = B := by
          ext w; simp only [B0, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter]
          exact ⟨fun ⟨u, ⟨_, hu⟩, h⟩ => h ▸ hu, fun hw => by obtain ⟨u, huC, rfl⟩ := Finset.mem_map.mp (hBC hw); exact ⟨u, ⟨huC, hw⟩, rfl⟩⟩
        have hA0c : A0.card = A.card := by rw [← hA0img, Finset.card_map]
        have hB0c : B0.card = B.card := by rw [← hB0img, Finset.card_map]
        refine hAdm.2.2 A0 B0 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (Finset.disjoint_left.mpr (fun u h1 h2 => Finset.disjoint_left.mp hdisjAB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2))
          (hA0c ▸ hodd) (hA0c ▸ hA1) (hA0c ▸ hAlt) (by omega) ?_
        intro a ha b hb
        rcases hbi _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 with ⟨_, _, hG⟩ | ⟨haN, _, _⟩
        · exact hG
        · exact absurd a.isLt (Nat.not_lt_of_ge haN)
      · have hBK : B ⊆ K' := fun b hb => (Finset.mem_union.mp (hBV hb)).resolve_left (fun hbC => hno_cross b hbC a0 ha0K (hbi a0 ha0 b hb).symm)
        have hAK : A ⊆ K' := fun a ha => (Finset.mem_union.mp (hAV ha)).resolve_left (fun haC => hno_cross a haC b0 (hBK hb0) (hbi a ha b0 hb0))
        have hle := Finset.card_le_card (Finset.union_subset hAK hBK)
        unfold K' at hle
        rw [Finset.card_union_of_disjoint hdisjAB, hsum, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle; omega
  have hrest : ∀ c : Fin (N + pad) → Fin r, IsEqualOn Gp Vp r c →
      IsEquitableOn G C r (fun u => c (Fin.castAdd pad u)) := fun c heq => by
    have hprop : IsProperOn G C r (fun u => c (Fin.castAdd pad u)) := fun u hu v hv huv =>
      heq.1 _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
        _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩)) (Or.inl ⟨u.isLt, v.isLt, huv⟩)
    have hKle1 : ∀ i : Fin r, (colorClassOn K' c i).card ≤ 1 := fun i =>
      Finset.card_le_one.mpr (fun x hx y hy => by
        by_contra hxy
        have ⟨hxK, hfx⟩ := Finset.mem_filter.mp hx; have ⟨hyK, hfy⟩ := Finset.mem_filter.mp hy
        obtain ⟨t1, _, rfl⟩ := Finset.mem_map.mp hxK; obtain ⟨t2, _, rfl⟩ := Finset.mem_map.mp hyK
        exact heq.1 _ (Finset.mem_union_right _ hxK) _ (Finset.mem_union_right _ hyK)
          (Or.inr ⟨Nat.le_add_right N t1.val, Nat.le_add_right N t2.val, hxy⟩) (hfx.trans hfy.symm))
    have hCeq : ∀ i : Fin r, (colorClassOn C (fun u => c (Fin.castAdd pad u)) i).card = (colorClassOn C' c i).card := fun i => by
      have hbij : (colorClassOn C (fun u => c (Fin.castAdd pad u)) i).map ⟨Fin.castAdd pad, castAdd_inj N pad⟩ =
          colorClassOn C' c i := by
        ext w; simp only [C', colorClassOn, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨huC, hfu⟩, rfl⟩
          exact ⟨⟨u, huC, rfl⟩, hfu⟩
        · rintro ⟨⟨u, huC, rfl⟩, hfu⟩
          exact ⟨u, ⟨huC, hfu⟩, rfl⟩
      rw [← hbij, Finset.card_map]
    have hsp : ∀ i : Fin r, (colorClassOn Vp c i).card = (colorClassOn C' c i).card + (colorClassOn K' c i).card := fun i => by
      unfold colorClassOn
      change (Finset.filter (fun v => c v = i) (C' ∪ K')).card = _
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    refine ⟨hprop, fun i j => ?_⟩
    rw [hCeq i, hCeq j]
    have h1 := heq.2 i j; rw [hsp i, hsp j] at h1
    have hki := hKle1 i; have hkj := hKle1 j; omega
  exact ⟨hcard, hdegC, hdegK, hOre_fn, hMaxD, hAdm_fn, hrest⟩

/-! ### 2. Exact Component Classification (`K_{r+1}`, Odd-Shore Biclique, or Ordinary) -/

/-- Exact component classification for a connected component `C` of `G[V]` (`r ≥ 3`). -/
inductive CompKind (N : ℕ) where
  | clique : CompKind N
  | oddBiclique : Finset (Fin N) → Finset (Fin N) → CompKind N
  | ordinary : CompKind N
  deriving DecidableEq

/-- `C` is a `K_{r+1}` component. -/
def IsCliqueExceptionOn (G : SimpleGraph (Fin N)) (r : ℕ) (C : Finset (Fin N)) : Prop :=
  C.card = r + 1 ∧ IsCliqueIn G C

/-- `C` is an odd-shore biclique `K_{m, 2r - m}` with odd `m` and `1 ≤ m < 2r`. -/
def IsOddShoreBicliqueOn (G : SimpleGraph (Fin N)) (r : ℕ) (C : Finset (Fin N)) : Prop :=
  ∃ A B : Finset (Fin N),
    C = A ∪ B ∧ Disjoint A B ∧ Odd A.card ∧ 1 ≤ A.card ∧ A.card < 2 * r ∧
    A.card + B.card = 2 * r ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- Computable `O(|C|^2)` classifier for a connected component `C` of `G[V]`. -/
def classifyComp (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : ℕ) (C : Finset (Fin N)) : CompKind N :=
  if C.card = r + 1 ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v then
    CompKind.clique
  else if C.card = 2 * r then
    match C.sort (· ≤ ·) with
    | [] => CompKind.ordinary
    | v0 :: _ =>
      let B := nbrsIn G C v0
      let A := C \ B
      if Odd A.card ∧ 1 ≤ A.card ∧ A.card < 2 * r ∧
          (∀ a ∈ A, nbrsIn G C a = B) ∧ (∀ b ∈ B, nbrsIn G C b = A) then
        CompKind.oddBiclique A B
      else CompKind.ordinary
  else CompKind.ordinary

lemma classifyComp_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V C : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hOre : HasOreOn G V (2 * r))
    (hCV : C ⊆ V) (hCne : C.Nonempty)
    (hCclosed : ∀ x ∈ C, ∀ y ∈ V, G.Adj x y → y ∈ C)
    (hCconn : ∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y) :
    (classifyComp G r C = CompKind.clique ↔ IsCliqueExceptionOn G r C) ∧
    (∀ A B, classifyComp G r C = CompKind.oddBiclique A B →
      C = A ∪ B ∧ Disjoint A B ∧ Odd A.card ∧ 1 ≤ A.card ∧ A.card < 2 * r ∧
      A.card + B.card = 2 * r ∧ (∀ a ∈ A, nbrsIn G C a = B) ∧ (∀ b ∈ B, nbrsIn G C b = A) ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∧
    ((∃ A B, classifyComp G r C = CompKind.oddBiclique A B) ↔ IsOddShoreBicliqueOn G r C) ∧
    (classifyComp G r C = CompKind.ordinary ↔ ¬ IsCliqueExceptionOn G r C ∧ ¬ IsOddShoreBicliqueOn G r C) ∧
    (classifyComp G r C = CompKind.ordinary → IsAdmissibleOn G C r) := by
  have hOreC : HasOreOn G C (2 * r) := hasOreOn_mono_vertices hCV hOre
  have hcl_iff : classifyComp G r C = CompKind.clique ↔ IsCliqueExceptionOn G r C := by
    unfold classifyComp IsCliqueExceptionOn IsCliqueIn
    by_cases h : C.card = r + 1 ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v
    · rw [ite_eq_left h]
      exact iff_of_true rfl h
    · rw [ite_eq_right h]
      refine ⟨fun hbad => ?_, fun hc => (h hc).elim⟩
      by_cases h2 : C.card = 2 * r
      · rw [ite_eq_left h2] at hbad
        cases hs : C.sort (· ≤ ·) with
        | nil => rw [hs] at hbad; cases hbad
        | cons v0 tl =>
          rw [hs] at hbad
          dsimp only at hbad
          split_ifs at hbad
      · rw [ite_eq_right h2] at hbad; cases hbad
  have hbi_sound : ∀ A B, classifyComp G r C = CompKind.oddBiclique A B →
      C = A ∪ B ∧ Disjoint A B ∧ Odd A.card ∧ 1 ≤ A.card ∧ A.card < 2 * r ∧
      A.card + B.card = 2 * r ∧ (∀ a ∈ A, nbrsIn G C a = B) ∧ (∀ b ∈ B, nbrsIn G C b = A) ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro A B hres
    unfold classifyComp at hres
    by_cases h1 : C.card = r + 1 ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v
    · rw [ite_eq_left h1] at hres; cases hres
    · rw [ite_eq_right h1] at hres
      by_cases h2 : C.card = 2 * r
      · simp only [eq_true h2, ↓reduceIte] at hres
        cases hs : C.sort (· ≤ ·) with
        | nil => rw [hs] at hres; cases hres
        | cons v0 tl =>
          rw [hs] at hres; dsimp only at hres
          set B0 := nbrsIn G C v0; set A0 := C \ B0
          by_cases h3 : Odd A0.card ∧ 1 ≤ A0.card ∧ A0.card < 2 * r ∧
              (∀ a ∈ A0, nbrsIn G C a = B0) ∧ (∀ b ∈ B0, nbrsIn G C b = A0)
          · simp only [eq_true h3, ↓reduceIte, CompKind.oddBiclique.injEq] at hres
            rcases hres with ⟨rfl, rfl⟩
            have hBsub : B0 ⊆ C := fun x hx => ((mem_nbrsIn G).mp hx).1
            have hU : C = A0 ∪ B0 := (Finset.sdiff_union_of_subset hBsub).symm
            have hdisj : Disjoint A0 B0 := Finset.sdiff_disjoint
            have hsum : A0.card + B0.card = 2 * r := by rw [← Finset.card_union_of_disjoint hdisj, ← hU, h2]
            refine ⟨hU, hdisj, h3.1, h3.2.1, h3.2.2.1, hsum, h3.2.2.2.1, h3.2.2.2.2, fun a ha b hb => ?_⟩
            exact ((mem_nbrsIn G).mp (h3.2.2.2.1 a ha ▸ hb)).2
          · simp only [eq_false h3, ↓reduceIte] at hres; cases hres
      · simp only [eq_false h2, ↓reduceIte] at hres; cases hres
  have hbi_iff : (∃ A B, classifyComp G r C = CompKind.oddBiclique A B) ↔ IsOddShoreBicliqueOn G r C := by
    constructor
    · rintro ⟨A, B, h⟩
      obtain ⟨hU, hdisj, hodd, hA1, hAlt, hsum, _, _, hbi⟩ := hbi_sound A B h
      exact ⟨A, B, hU, hdisj, hodd, hA1, hAlt, hsum, hbi⟩
    · rintro ⟨A, B, hU, hdisj, hodd, hA1, hAlt, hsum, hbi⟩
      have hC2r : C.card = 2 * r := by rw [hU, Finset.card_union_of_disjoint hdisj, hsum]
      have hne_cl : ¬ (C.card = r + 1 ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) := fun h => by omega
      have hAC : A ⊆ C := by rw [hU]; exact Finset.subset_union_left
      have hBC : B ⊆ C := by rw [hU]; exact Finset.subset_union_right
      have hsat := biclique_saturated_component hOreC hAC hBC hA1 (by omega) hsum hbi
      unfold classifyComp
      simp only [eq_false hne_cl, eq_true hC2r, ↓reduceIte]
      cases hs : C.sort (· ≤ ·) with
      | nil =>
        obtain ⟨x, hx⟩ := hCne
        have hm := (Finset.mem_sort (· ≤ ·)).mpr hx
        rw [hs] at hm
        cases hm
      | cons v0 tl =>
        dsimp only
        have hv0C : v0 ∈ C := (Finset.mem_sort (· ≤ ·)).mp (hs ▸ List.mem_cons_self)
        rw [hU] at hv0C
        rcases Finset.mem_union.mp hv0C with hv0A | hv0B
        · have hB0 : nbrsIn G C v0 = B := hsat.1 v0 hv0A
          have hA0 : C \ nbrsIn G C v0 = A := by rw [hB0, hU]; exact Finset.union_sdiff_cancel_right hdisj
          rw [hA0, hB0, ite_eq_left ⟨hodd, hA1, hAlt, hsat.1, hsat.2⟩]; exact ⟨A, B, rfl⟩
        · have hB0 : nbrsIn G C v0 = A := hsat.2 v0 hv0B
          have hA0 : C \ nbrsIn G C v0 = B := by rw [hB0, hU]; exact Finset.union_sdiff_cancel_left hdisj
          have hoddB : Odd B.card := by obtain ⟨k, hk⟩ := hodd; exact ⟨r - k - 1, by omega⟩
          rw [hA0, hB0, ite_eq_left ⟨hoddB, by omega, by omega, hsat.2, hsat.1⟩]; exact ⟨B, A, rfl⟩
  have hord_iff : classifyComp G r C = CompKind.ordinary ↔ ¬ IsCliqueExceptionOn G r C ∧ ¬ IsOddShoreBicliqueOn G r C := by
    rw [← hcl_iff, ← hbi_iff]
    cases classifyComp G r C <;> simp
  have hord_adm : classifyComp G r C = CompKind.ordinary → IsAdmissibleOn G C r := by
    intro hord
    have ⟨hncl, hnbi⟩ := hord_iff.mp hord
    have hneighbor : ∀ x ∈ C, ∀ y ∈ V, G.Adj x y → y ∈ nbrsIn G C x :=
      fun x hx y hy hxy => (mem_nbrsIn G).mpr ⟨hCclosed x hx y hy hxy, hxy⟩
    refine ⟨hOreC, ?_, ?_⟩
    · intro Q hQC hQc hQcl
      have hsat := clique_saturated_component (by omega : 1 ≤ r) hOreC hQC hQc hQcl
      have hQeq : Q = C := by
        obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        refine Finset.eq_of_subset_of_card_le hQC (Finset.card_le_card (fun y hyC => ?_))
        have hrch := hCconn q0 (hQC hq0) y hyC
        clear hyC
        induction hrch with
        | refl _ => exact hq0
        | step _ hb hba ih =>
          have hm := hneighbor _ (hQC ih) _ (hCV hb) hba
          rw [hsat _ ih] at hm; exact Finset.mem_of_mem_erase hm
      exact hncl ⟨hQeq ▸ hQc, hQeq ▸ hQcl⟩
    · intro A B hAC hBC hdisj hodd hA1 hAlt hsum hbi
      have hsat := biclique_saturated_component hOreC hAC hBC hA1 (by omega) hsum hbi
      have hABeq : A ∪ B = C := by
        obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        refine Finset.eq_of_subset_of_card_le (Finset.union_subset hAC hBC) (Finset.card_le_card (fun y hyC => ?_))
        have hrch := hCconn a0 (hAC ha0) y hyC
        clear hyC
        induction hrch with
        | refl _ => exact Finset.mem_union_left _ ha0
        | step _ hb hba ih =>
          rcases Finset.mem_union.mp ih with ha | hb'
          · have hm := hneighbor _ (hAC ha) _ (hCV hb) hba
            rw [hsat.1 _ ha] at hm
            exact Finset.mem_union_right _ hm
          · have hm := hneighbor _ (hBC hb') _ (hCV hb) hba
            rw [hsat.2 _ hb'] at hm
            exact Finset.mem_union_left _ hm
      exact hnbi ⟨A, B, hABeq.symm, hdisj, hodd, hA1, hAlt, hsum, hbi⟩
  exact ⟨hcl_iff, hbi_sound, hbi_iff, hord_iff, hord_adm⟩

/-! ### 3. Equitable Alignment of Disjoint Components -/

/-- Align equitable coloring `c2` on `W` with equitable coloring `c1` on `U` (`Disjoint U W`, no cross edges)
by mapping larger classes of `c2` to smaller classes of `c1`! -/
def alignTwoEquitable {r : ℕ} (U W : Finset (Fin N)) (c1 c2 : Fin N → Fin r) : Fin N → Fin r :=
  if _hr : 1 ≤ r then
    let q1 := U.card / r
    let q2 := W.card / r
    let small1 := (List.finRange r).filter (fun i => decide ((colorClassOn U c1 i).card = q1))
    let big1 := (List.finRange r).filter (fun i => decide ((colorClassOn U c1 i).card ≠ q1))
    let ord1 := small1 ++ big1
    let big2 := (List.finRange r).filter (fun i => decide ((colorClassOn W c2 i).card = q2 + 1))
    let small2 := (List.finRange r).filter (fun i => decide ((colorClassOn W c2 i).card ≠ q2 + 1))
    let ord2 := big2 ++ small2
    fun v =>
      if v ∈ U then c1 v
      else
        let idx := ord2.idxOf (c2 v)
        ord1.getD idx (c2 v)
  else c1

lemma alignTwoEquitable_spec (G : SimpleGraph (Fin N))
    {U W : Finset (Fin N)} {r : ℕ} {c1 c2 : Fin N → Fin r}
    (hr : 1 ≤ r) (hdisj : Disjoint U W)
    (hno : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w)
    (heq1 : IsEquitableOn G U r c1) (heq2 : IsEquitableOn G W r c2) :
    IsEquitableOn G (U ∪ W) r (alignTwoEquitable U W c1 c2) := by
  unfold alignTwoEquitable; simp only [dite_eq_left hr]
  set q1 := U.card / r; set q2 := W.card / r
  set small1 := (List.finRange r).filter (fun i => decide ((colorClassOn U c1 i).card = q1))
  set big1 := (List.finRange r).filter (fun i => decide ((colorClassOn U c1 i).card ≠ q1))
  set ord1 := small1 ++ big1
  set big2 := (List.finRange r).filter (fun i => decide ((colorClassOn W c2 i).card = q2 + 1))
  set small2 := (List.finRange r).filter (fun i => decide ((colorClassOn W c2 i).card ≠ q2 + 1))
  set ord2 := big2 ++ small2
  have hpart_list : ∀ (p : Fin r → Bool),
      ((List.finRange r).filter p ++ (List.finRange r).filter (fun i => !p i)).Nodup ∧
      ((List.finRange r).filter p ++ (List.finRange r).filter (fun i => !p i)).length = r ∧
      ∀ i : Fin r, i ∈ (List.finRange r).filter p ++ (List.finRange r).filter (fun i => !p i) := fun p => by
    have hnd := List.nodup_finRange r
    have hnd1 := hnd.filter p; have hnd2 := hnd.filter (fun i => !p i)
    have hdisj_l : List.Disjoint ((List.finRange r).filter p) ((List.finRange r).filter (fun i => !p i)) := by
      intro x hx1 hx2; have h1 := (List.mem_filter.mp hx1).2; have h2 := (List.mem_filter.mp hx2).2
      rw [h1] at h2; simp at h2
    have hmem : ∀ i : Fin r, i ∈ (List.finRange r).filter p ++ (List.finRange r).filter (fun i => !p i) := fun i => by
      cases hp : p i
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hp]⟩)
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange i, hp⟩)
    have hnd_app : ((List.finRange r).filter p ++ (List.finRange r).filter (fun i => !p i)).Nodup :=
      List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb hab => hdisj_l ha (hab ▸ hb)⟩
    have hlen : ((List.finRange r).filter p ++ (List.finRange r).filter (fun i => !p i)).length = r := by
      have hfin : ((List.finRange r).filter p ++ (List.finRange r).filter (fun i => !p i)).toFinset = Finset.univ := by
        ext i
        exact iff_of_true (List.mem_toFinset.mpr (hmem i)) (Finset.mem_univ i)
      have := congrArg Finset.card hfin
      rw [List.toFinset_card_of_nodup hnd_app, Finset.card_univ, Fintype.card_fin] at this; exact this
    exact ⟨hnd_app, hlen, hmem⟩
  have hord1_p : (fun i : Fin r => decide ((colorClassOn U c1 i).card ≠ q1)) =
      (fun i => !(decide ((colorClassOn U c1 i).card = q1))) := by ext i; simp
  have hord2_p : (fun i : Fin r => decide ((colorClassOn W c2 i).card ≠ q2 + 1)) =
      (fun i => !(decide ((colorClassOn W c2 i).card = q2 + 1))) := by ext i; simp
  have ho1 := hpart_list (fun i => decide ((colorClassOn U c1 i).card = q1))
  rw [← hord1_p] at ho1
  change ord1.Nodup ∧ ord1.length = r ∧ ∀ i : Fin r, i ∈ ord1 at ho1
  obtain ⟨hnd1, hlen1, hmem1⟩ := ho1
  have ho2 := hpart_list (fun i => decide ((colorClassOn W c2 i).card = q2 + 1))
  rw [← hord2_p] at ho2
  change ord2.Nodup ∧ ord2.length = r ∧ ∀ i : Fin r, i ∈ ord2 at ho2
  obtain ⟨hnd2, hlen2, hmem2⟩ := ho2
  -- Define bijection `pi : Fin r → Fin r` sending `ord2[t] ↦ ord1[t]`!
  let pi : Fin r → Fin r := fun col => ord1.getD (ord2.idxOf col) col
  have hpi_get : ∀ t (ht : t < r),
      pi (ord2[t]'(hlen2.symm ▸ ht)) = ord1[t]'(hlen1.symm ▸ ht) := fun t ht => by
    dsimp only [pi]
    rw [List.Nodup.idxOf_getElem hnd2 t (hlen2.symm ▸ ht)]
    exact getD_of_bound ord1 _ (hlen1.symm ▸ ht)
  have hpi_inj : Function.Injective pi := by
    intro a b hab
    obtain ⟨t1, ht1, rfl⟩ := List.mem_iff_getElem.mp (hmem2 a)
    obtain ⟨t2, ht2, rfl⟩ := List.mem_iff_getElem.mp (hmem2 b)
    rw [hpi_get t1 (hlen2 ▸ ht1), hpi_get t2 (hlen2 ▸ ht2)] at hab
    have hteq := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd1)
      (a₁ := ⟨t1, by omega⟩) (a₂ := ⟨t2, by omega⟩) hab)
    dsimp only at hteq; subst hteq; rfl
  set c := fun v => if v ∈ U then c1 v else pi (c2 v)
  have hprop : IsProperOn G (U ∪ W) r c := by
    intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huU | huW <;> rcases Finset.mem_union.mp hv with hvU | hvW
    · simp only [c, eq_true huU, eq_true hvU, ↓reduceIte]; exact heq1.1 u huU v hvU huv
    · exact absurd huv (hno u huU v hvW)
    · exact absurd huv.symm (hno v hvU u huW)
    · have huNU : u ∉ U := fun h => Finset.disjoint_left.mp hdisj h huW
      have hvNU : v ∉ U := fun h => Finset.disjoint_left.mp hdisj h hvW
      simp only [c, eq_false huNU, eq_false hvNU, ↓reduceIte]
      intro h; exact heq2.1 u huW v hvW huv (hpi_inj h)
  -- Compute exact class size at `ord1[t]` for every `t < r`!
  have h1_b := (equitableOn_card_bounds hr heq1).1
  have h2_b := (equitableOn_card_bounds hr heq2).1
  have hcard_t : ∀ t (ht : t < r),
      (colorClassOn (U ∪ W) c (ord1[t]'(hlen1.symm ▸ ht))).card =
        q1 + (if t < small1.length then 0 else 1) + q2 + (if t < big2.length then 1 else 0) := by
    intro t ht
    set col := ord1[t]'(hlen1.symm ▸ ht)
    have hsp : (colorClassOn (U ∪ W) c col).card = (colorClassOn U c col).card + (colorClassOn W c col).card := by
      unfold colorClassOn; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    have hUeq : colorClassOn U c col = colorClassOn U c1 col := by
      ext u; simp only [colorClassOn, Finset.mem_filter, c]
      exact ⟨fun ⟨hu, h⟩ => ⟨hu, by simp [hu] at h; exact h⟩, fun ⟨hu, h⟩ => ⟨hu, by simp [hu, h]⟩⟩
    have hWeq : colorClassOn W c col = colorClassOn W c2 (ord2[t]'(hlen2.symm ▸ ht)) := by
      ext w; simp only [colorClassOn, Finset.mem_filter, c]
      constructor
      · rintro ⟨hw, h⟩
        have hwNU : w ∉ U := fun hm => Finset.disjoint_left.mp hdisj hm hw
        simp only [eq_false hwNU, ↓reduceIte] at h
        exact ⟨hw, hpi_inj (h.trans (hpi_get t ht).symm)⟩
      · rintro ⟨hw, h⟩
        have hwNU : w ∉ U := fun hm => Finset.disjoint_left.mp hdisj hm hw
        exact ⟨hw, by simp only [eq_false hwNU, ↓reduceIte]; rw [h]; exact hpi_get t ht⟩
    have hc1_t : (colorClassOn U c1 col).card = q1 + (if t < small1.length then 0 else 1) := by
      by_cases hlt : t < small1.length
      · rw [ite_eq_left hlt, Nat.add_zero]
        have hm : col ∈ small1 := by
          dsimp only [col, ord1]; rw [List.getElem_append_left hlt]; exact List.getElem_mem hlt
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      · rw [ite_eq_right hlt]
        have hm : col ∈ big1 := by
          dsimp only [col, ord1]; rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _
        exact (h1_b col).resolve_left (of_decide_eq_true (List.mem_filter.mp hm).2)
    have hc2_t : (colorClassOn W c2 (ord2[t]'(hlen2.symm ▸ ht))).card = q2 + (if t < big2.length then 1 else 0) := by
      by_cases hlt : t < big2.length
      · rw [ite_eq_left hlt]
        have hm : ord2[t]'(hlen2.symm ▸ ht) ∈ big2 := by
          dsimp only [ord2]; rw [List.getElem_append_left hlt]; exact List.getElem_mem hlt
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      · rw [ite_eq_right hlt, Nat.add_zero]
        have hm : ord2[t]'(hlen2.symm ▸ ht) ∈ small2 := by
          dsimp only [ord2]; rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _
        exact (h2_b _).resolve_right (of_decide_eq_true (List.mem_filter.mp hm).2)
    rw [hsp, hUeq, hWeq, hc1_t, hc2_t]; omega
  refine ⟨hprop, fun i j => ?_⟩
  obtain ⟨ti, hti, rfl⟩ := List.mem_iff_getElem.mp (hmem1 i)
  obtain ⟨tj, htj, rfl⟩ := List.mem_iff_getElem.mp (hmem1 j)
  rw [hcard_t ti (hlen1 ▸ hti), hcard_t tj (hlen1 ▸ htj)]
  by_cases hcmp : big2.length ≤ small1.length
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- Align a list of pairwise-disjoint, no-cross-edge subsets with equitable `r`-colorings into one equitable `r`-coloring! -/
def alignEquitableList {r : ℕ} (hr : 1 ≤ r) :
    List (Finset (Fin N) × (Fin N → Fin r)) → Finset (Fin N) × (Fin N → Fin r)
  | [] => (∅, fun _ => ⟨0, by omega⟩)
  | (C, c) :: rest =>
    let subResult := alignEquitableList hr rest
    let U := subResult.1
    let cU := subResult.2
    (C ∪ U, alignTwoEquitable C U c cU)

private lemma mem_mapped_union {α : Type} {ls : List α} {f : α → Finset (Fin N)} {v : Fin N}
    (hv : v ∈ (ls.map f).foldr (· ∪ ·) ∅) : ∃ q ∈ ls, v ∈ f q := by
  obtain ⟨X, hX, hvX⟩ := mem_foldr_union.mp hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hX
  exact ⟨q, hq, hvX⟩

lemma alignEquitableList_spec (G : SimpleGraph (Fin N)) {r : ℕ} (hr : 1 ≤ r) :
    ∀ (ls : List (Finset (Fin N) × (Fin N → Fin r))),
      (ls.map Prod.fst).Pairwise Disjoint →
      (∀ p ∈ ls, ∀ q ∈ ls, p.1 ≠ q.1 → ∀ u ∈ p.1, ∀ v ∈ q.1, ¬ G.Adj u v) →
      (∀ p ∈ ls, IsEquitableOn G p.1 r p.2) →
      let res := alignEquitableList hr ls
      res.1 = (ls.map Prod.fst).foldr (· ∪ ·) ∅ ∧
      IsEquitableOn G res.1 r res.2 := by
  intro ls; induction ls with
  | nil =>
    intro _ _ _
    dsimp only [alignEquitableList]
    refine ⟨rfl, ⟨fun _ hu => absurd hu (Finset.notMem_empty _), fun i j => ?_⟩⟩
    have h0 : ∀ k : Fin r, (colorClassOn (∅ : Finset (Fin N)) (fun _ => ⟨0, by omega⟩) k).card = 0 :=
      fun k => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun _ h =>
        Finset.notMem_empty _ (Finset.mem_filter.mp h).1)
    rw [h0 i, h0 j]; exact Nat.zero_le 1
  | cons p rest ih =>
    obtain ⟨C, c⟩ := p
    intro hpw hno heqs
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hrec := ih hpw.2
      (fun a ha b hb => hno a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha => heqs a (List.mem_cons_of_mem _ ha))
    set res := alignEquitableList hr rest
    have hdisj : Disjoint C res.1 := by
      rw [hrec.1]
      apply Finset.disjoint_left.mpr
      intro v hvC hv
      obtain ⟨Q, hQ, hvQ⟩ := mem_foldr_union.mp hv
      exact Finset.disjoint_left.mp (hpw.1 Q hQ) hvC hvQ
    have hno_cross : ∀ u ∈ C, ∀ v ∈ res.1, ¬ G.Adj u v := by
      intro u hu v hv
      rw [hrec.1] at hv
      obtain ⟨q, hq, hvq⟩ := mem_mapped_union hv
      have hd := hpw.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hne : C ≠ q.1 := fun h => Finset.disjoint_left.mp hd hu (h ▸ hu)
      exact hno (C, c) List.mem_cons_self q (List.mem_cons_of_mem _ hq) hne u hu v hvq
    dsimp only [alignEquitableList]
    exact ⟨congrArg (fun T : Finset (Fin N) => C ∪ T) hrec.1,
      alignTwoEquitable_spec G hr hdisj hno_cross (heqs (C, c) List.mem_cons_self) hrec.2⟩

/-! ### 4. Odd-Shore Biclique Transfer `2·1 - e_i + e_j` (`prop:test`) -/

/-- Explicit proper `r`-coloring of an odd-shore biclique `K_{m, 2r - m}` (`r ≥ 3`, shores `A, B`)
with class counts `2·1 - e_i + e_j` (`i` gets `1`, `j` gets `3`, every other color gets `2`)! -/
def colorOddBiclique (A B : Finset (Fin N)) (r : ℕ) (i j : Fin r) : Fin N → Fin r :=
  let (S, L) := if A.card ≤ B.card then (A, B) else (B, A)
  let sList := S.sort (· ≤ ·)
  let lList := L.sort (· ≤ ·)
  let others := (List.finRange r).filter (fun col => decide (col ≠ i ∧ col ≠ j))
  let p := (S.card - 1) / 2
  fun v =>
    match sList.idxOf? v with
    | some idx =>
      if idx = 0 then i
      else others.getD ((idx - 1) / 2) i
    | none =>
      match lList.idxOf? v with
      | some idx =>
        if idx < 3 then j
        else others.getD (p + (idx - 3) / 2) j
      | none => i

private lemma idxOf?_at_index {xs : List (Fin N)} (hnd : xs.Nodup) {t : ℕ}
    (ht : t < xs.length) : xs.idxOf? (xs[t]'ht) = some t := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨ht, rfl, fun k hk he => ?_⟩
  have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨k, lt_trans hk ht⟩) (a₂ := ⟨t, ht⟩) he)
  exact (ne_of_lt hk) h

-- Count a class on a shore by counting the positions assigned its color.
private lemma class_card_by_index {r : ℕ} (U : Finset (Fin N)) (c : Fin N → Fin r)
    (f : ℕ → Fin r)
    (hc : ∀ t (ht : t < (U.sort (· ≤ ·)).length), c ((U.sort (· ≤ ·))[t]'ht) = f t)
    (col : Fin r) :
    (colorClassOn U c col).card = ((Finset.range U.card).filter (fun t => f t = col)).card := by
  set xs := U.sort (· ≤ ·)
  have hlen : xs.length = U.card := Finset.length_sort _
  have hnd : xs.Nodup := U.sort_nodup (· ≤ ·)
  have hbound : ∀ t ∈ (Finset.range U.card).filter (fun t => f t = col), t < xs.length := by
    intro t ht
    rw [hlen]
    exact Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  symm
  refine Finset.card_bij (fun t ht => xs[t]'(hbound t ht)) ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (hbound t ht)),
      (hc t (hbound t ht)).trans (Finset.mem_filter.mp ht).2⟩
  · intro a ha b hb he
    have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨a, hbound a ha⟩) (a₂ := ⟨b, hbound b hb⟩) he)
    exact h
  · intro u hu
    obtain ⟨huU, hcu⟩ := Finset.mem_filter.mp hu
    have hm : u ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr huU
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlen ▸ ht), (hc t ht).symm.trans hcu⟩, rfl⟩

set_option maxHeartbeats 2400000 in
lemma colorOddBiclique_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {A B : Finset (Fin N)} {r : ℕ} {i j : Fin r}
    (hr : 3 ≤ r) (hij : i ≠ j) (hdisj : Disjoint A B)
    (hodd : Odd A.card) (hA1 : 1 ≤ A.card) (hAlt : A.card < 2 * r) (hsum : A.card + B.card = 2 * r)
    (hnbrA : ∀ a ∈ A, nbrsIn G (A ∪ B) a = B)
    (hnbrB : ∀ b ∈ B, nbrsIn G (A ∪ B) b = A) :
    let c := colorOddBiclique A B r i j
    IsProperOn G (A ∪ B) r c ∧
    ∀ col : Fin r, (colorClassOn (A ∪ B) c col).card = if col = i then 1 else if col = j then 3 else 2 := by
  -- Helper proving the result assuming `S.card ≤ L.card`!
  have hmain : ∀ (S L : Finset (Fin N)),
      Disjoint S L → Odd S.card → 1 ≤ S.card → S.card ≤ L.card → S.card + L.card = 2 * r →
      (∀ a ∈ S, nbrsIn G (S ∪ L) a = L) → (∀ b ∈ L, nbrsIn G (S ∪ L) b = S) →
      let sList := S.sort (· ≤ ·)
      let lList := L.sort (· ≤ ·)
      let others := (List.finRange r).filter (fun col => decide (col ≠ i ∧ col ≠ j))
      let p := (S.card - 1) / 2
      let c : Fin N → Fin r := fun v =>
        match sList.idxOf? v with
        | some idx => if idx = 0 then i else others.getD ((idx - 1) / 2) i
        | none =>
          match lList.idxOf? v with
          | some idx => if idx < 3 then j else others.getD (p + (idx - 3) / 2) j
          | none => i
      IsProperOn G (S ∪ L) r c ∧
      ∀ col : Fin r, (colorClassOn (S ∪ L) c col).card = if col = i then 1 else if col = j then 3 else 2 := by
    intro S L hSL hoddS hS1 hSLle hSLsum hnS hnL
    set sList := S.sort (· ≤ ·); set lList := L.sort (· ≤ ·)
    set others := (List.finRange r).filter (fun col => decide (col ≠ i ∧ col ≠ j))
    set p := (S.card - 1) / 2
    set c : Fin N → Fin r := fun v =>
      match sList.idxOf? v with
      | some idx => if idx = 0 then i else others.getD ((idx - 1) / 2) i
      | none =>
        match lList.idxOf? v with
        | some idx => if idx < 3 then j else others.getD (p + (idx - 3) / 2) j
        | none => i
    have hL3 : 3 ≤ L.card := by omega
    have hS_odd_eq : S.card = 2 * p + 1 := by obtain ⟨k, hk⟩ := hoddS; dsimp only [p]; omega
    have hq_def : L.card = 2 * (r - 2 - p) + 3 := by omega
    have hp_le : p ≤ r - 2 := by omega
    have hoth_nd : others.Nodup := (List.nodup_finRange r).filter _
    have hoth_len : others.length = r - 2 := by
      have hfin : others.toFinset = ((Finset.univ : Finset (Fin r)).erase i).erase j := by
        ext col; simp only [others, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      have := congrArg Finset.card hfin
      rw [List.toFinset_card_of_nodup hoth_nd, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.sub_sub] at this
      exact this
    have hoth_ne : ∀ k (hk : k < others.length), others[k]'hk ≠ i ∧ others[k]'hk ≠ j := fun k hk =>
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (l := others) (n := k) hk)).2
    have hndS : sList.Nodup := S.sort_nodup (· ≤ ·)
    have hndL : lList.Nodup := L.sort_nodup (· ≤ ·)
    have hlenS : sList.length = S.card := Finset.length_sort _
    have hlenL : lList.length = L.card := Finset.length_sort _
    let sc (t : ℕ) := if t = 0 then i else others.getD ((t - 1) / 2) i
    let lc (t : ℕ) := if t < 3 then j else others.getD (p + (t - 3) / 2) j
    have hc_S : ∀ t (ht : t < sList.length), c (sList[t]'ht) = sc t := by
      intro t ht
      have hidx := idxOf?_at_index hndS ht
      simp only [c, hidx, sc]
    have hc_L : ∀ t (ht : t < lList.length), c (lList[t]'ht) = lc t := by
      intro t ht
      have hnotS : lList[t]'ht ∉ sList := fun hm =>
        Finset.disjoint_left.mp hSL ((Finset.mem_sort (· ≤ ·)).mp hm)
          ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ht))
      have hidxS : sList.idxOf? (lList[t]'ht) = none := List.idxOf?_eq_none_iff.mpr hnotS
      have hidxL := idxOf?_at_index hndL ht
      simp only [c, hidxS, hidxL, lc]
    -- In particular, when L has just three vertices, no position on L uses the remaining palette.
    have hs_idx (t : ℕ) (ht : t < S.card) (h : t ≠ 0) : (t - 1) / 2 < others.length := by
      rw [hoth_len]
      exact lt_of_lt_of_le (by omega : (t - 1) / 2 < p) hp_le
    have hl_idx (t : ℕ) (ht : t < L.card) (h : ¬ t < 3) : p + (t - 3) / 2 < others.length := by omega
    have hs_first (t : ℕ) (h : t = 0) : sc t = i := by unfold sc; rw [ite_eq_left h]
    have hl_first (t : ℕ) (h : t < 3) : lc t = j := by unfold lc; rw [ite_eq_left h]
    have hs_rest (t : ℕ) (ht : t < S.card) (h : t ≠ 0) :
        sc t = others[(t - 1) / 2]'(hs_idx t ht h) := by
      unfold sc
      rw [ite_eq_right h, getD_of_bound others i (hs_idx t ht h)]
    have hl_rest (t : ℕ) (ht : t < L.card) (h : ¬ t < 3) :
        lc t = others[p + (t - 3) / 2]'(hl_idx t ht h) := by
      unfold lc
      rw [ite_eq_right h, getD_of_bound others j (hl_idx t ht h)]
    have hoth_inj (a b : ℕ) (ha : a < others.length) (hb : b < others.length) :
        others[a]'ha = others[b]'hb ↔ a = b := by
      constructor
      · intro he
        have h := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hoth_nd)
          (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) he)
        exact h
      · rintro rfl; rfl
    have hprop : IsProperOn G (S ∪ L) r c := by
      have hno_SL : ∀ u ∈ S, ∀ v ∈ L, c u ≠ c v := by
        intro u hu v hv
        have hum : u ∈ sList := (Finset.mem_sort (· ≤ ·)).mpr hu
        have hvm : v ∈ lList := (Finset.mem_sort (· ≤ ·)).mpr hv
        obtain ⟨tu, htu, rfl⟩ := List.mem_iff_getElem.mp hum
        obtain ⟨tv, htv, rfl⟩ := List.mem_iff_getElem.mp hvm
        have hu' : tu < S.card := hlenS ▸ htu
        have hv' : tv < L.card := hlenL ▸ htv
        rw [hc_S tu htu, hc_L tv htv]
        by_cases h1 : tu = 0 <;> by_cases h2 : tv < 3
        · rw [hs_first tu h1, hl_first tv h2]; exact hij
        · rw [hs_first tu h1, hl_rest tv hv' h2]
          exact (hoth_ne _ (hl_idx tv hv' h2)).1.symm
        · rw [hs_rest tu hu' h1, hl_first tv h2]
          exact (hoth_ne _ (hs_idx tu hu' h1)).2
        · rw [hs_rest tu hu' h1, hl_rest tv hv' h2]
          intro he
          have h := (hoth_inj _ _ (hs_idx tu hu' h1) (hl_idx tv hv' h2)).mp he
          omega
      intro u hu v hv huv
      rcases Finset.mem_union.mp hu with huS | huL <;> rcases Finset.mem_union.mp hv with hvS | hvL
      · exfalso; exact Finset.disjoint_left.mp hSL hvS (hnS u huS ▸ (mem_nbrsIn G).mpr ⟨Finset.mem_union_left _ hvS, huv⟩)
      · exact hno_SL u huS v hvL
      · exact (hno_SL v hvS u huL).symm
      · exfalso; exact Finset.disjoint_left.mp hSL (hnL u huL ▸ (mem_nbrsIn G).mpr ⟨Finset.mem_union_right _ hvL, huv⟩) hvL
    -- Exact color-class counts!
    have hcnt : ∀ col : Fin r, (colorClassOn (S ∪ L) c col).card = if col = i then 1 else if col = j then 3 else 2 := by
      intro col
      have hsp : (colorClassOn (S ∪ L) c col).card = (colorClassOn S c col).card + (colorClassOn L c col).card := by
        unfold colorClassOn; rw [Finset.filter_union, Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hSL)]
      rw [hsp, class_card_by_index S c sc hc_S col, class_card_by_index L c lc hc_L col]
      by_cases hci : col = i
      · rw [ite_eq_left hci, hci]
        have hS1' : (Finset.range S.card).filter (fun t => sc t = i) = {0} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨ht, he⟩
            by_contra h
            rw [hs_rest t ht h] at he
            exact (hoth_ne _ (hs_idx t ht h)).1 he
          · intro h; exact ⟨by omega, hs_first t h⟩
        have hL0' : (Finset.range L.card).filter (fun t => lc t = i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro t ht
          obtain ⟨htr, he⟩ := Finset.mem_filter.mp ht
          have hlt := Finset.mem_range.mp htr
          by_cases h : t < 3
          · rw [hl_first t h] at he; exact hij.symm he
          · rw [hl_rest t hlt h] at he
            exact (hoth_ne _ (hl_idx t hlt h)).1 he
        rw [hS1', hL0', Finset.card_singleton, Finset.card_empty, Nat.add_zero]
      · rw [ite_eq_right hci]
        by_cases hcj : col = j
        · rw [ite_eq_left hcj, hcj]
          have hS0' : (Finset.range S.card).filter (fun t => sc t = j) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro t ht
            obtain ⟨htr, he⟩ := Finset.mem_filter.mp ht
            have hlt := Finset.mem_range.mp htr
            by_cases h : t = 0
            · rw [hs_first t h] at he; exact hij he
            · rw [hs_rest t hlt h] at he
              exact (hoth_ne _ (hs_idx t hlt h)).2 he
          have hL3' : (Finset.range L.card).filter (fun t => lc t = j) = Finset.range 3 := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨ht, he⟩
              by_contra h
              rw [hl_rest t ht h] at he
              exact (hoth_ne _ (hl_idx t ht h)).2 he
            · intro h; exact ⟨lt_of_lt_of_le h hL3, hl_first t h⟩
          rw [hS0', hL3', Finset.card_empty, Nat.zero_add, Finset.card_range]
        · rw [ite_eq_right hcj]
          have hcol_in : col ∈ others := List.mem_filter.mpr ⟨List.mem_finRange col, decide_eq_true ⟨hci, hcj⟩⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcol_in
          have hmemS (t : ℕ) :
              t ∈ (Finset.range S.card).filter (fun t => sc t = others[k]'hk) ↔
                t < S.card ∧ t ≠ 0 ∧ (t - 1) / 2 = k := by
            simp only [Finset.mem_filter, Finset.mem_range]
            apply and_congr_right
            intro ht
            by_cases h : t = 0
            · rw [hs_first t h]
              exact iff_of_false (hoth_ne k hk).1.symm (fun he => he.1 h)
            · rw [hs_rest t ht h, hoth_inj _ k (hs_idx t ht h) hk]
              exact ⟨fun he => ⟨h, he⟩, fun he => he.2⟩
          have hmemL (t : ℕ) :
              t ∈ (Finset.range L.card).filter (fun t => lc t = others[k]'hk) ↔
                t < L.card ∧ (¬ t < 3) ∧ p + (t - 3) / 2 = k := by
            simp only [Finset.mem_filter, Finset.mem_range]
            apply and_congr_right
            intro ht
            by_cases h : t < 3
            · rw [hl_first t h]
              exact iff_of_false (hoth_ne k hk).2.symm (fun he => he.1 h)
            · rw [hl_rest t ht h, hoth_inj _ k (hl_idx t ht h) hk]
              exact ⟨fun he => ⟨h, he⟩, fun he => he.2⟩
          by_cases hkp : k < p
          · have hS2 : (Finset.range S.card).filter (fun t => sc t = others[k]'hk) = {2 * k + 1, 2 * k + 2} := by
              ext t
              rw [hmemS t, Finset.mem_insert, Finset.mem_singleton]
              constructor <;> intro h <;> omega
            have hL0 : (Finset.range L.card).filter (fun t => lc t = others[k]'hk) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro t ht
              rw [hmemL t] at ht
              omega
            rw [hS2, hL0, Finset.card_pair (show 2 * k + 1 ≠ 2 * k + 2 by omega),
              Finset.card_empty, Nat.add_zero]
          · have hS0 : (Finset.range S.card).filter (fun t => sc t = others[k]'hk) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro t ht
              rw [hmemS t] at ht
              omega
            have hL2 : (Finset.range L.card).filter (fun t => lc t = others[k]'hk) =
                {2 * (k - p) + 3, 2 * (k - p) + 4} := by
              ext t
              rw [hmemL t, Finset.mem_insert, Finset.mem_singleton]
              constructor <;> intro h <;> omega
            rw [hS0, hL2, Finset.card_empty, Nat.zero_add,
              Finset.card_pair (show 2 * (k - p) + 3 ≠ 2 * (k - p) + 4 by omega)]
    exact ⟨hprop, hcnt⟩
  unfold colorOddBiclique
  by_cases hle : A.card ≤ B.card
  · simp only [eq_true hle, ↓reduceIte]; exact hmain A B hdisj hodd hA1 hle hsum hnbrA hnbrB
  · simp only [eq_false hle, ↓reduceIte]
    have hoddB : Odd B.card := by obtain ⟨k, hk⟩ := hodd; exact ⟨r - k - 1, by omega⟩
    have h := hmain B A hdisj.symm hoddB (by omega) (by omega) (by omega)
      (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm])
    rwa [Finset.union_comm] at h

/-! ### 5. Master Disconnected Composer (`composeWithBicliques`) & Exact Obstruction Converse -/

private lemma class_card_sdiff {r : ℕ} {V T : Finset (Fin N)} (hT : T ⊆ V)
    (g : Fin N → Fin r) (j : Fin r) :
    (colorClassOn V g j).card =
      (colorClassOn (V \ T) g j).card + (colorClassOn T g j).card := by
  unfold colorClassOn
  conv_lhs => rw [← Finset.sdiff_union_of_subset hT]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter Finset.sdiff_disjoint

/-- Exact obstruction theorem: if `G[V]` has a `K_{r+1}` component, OR has a single odd-shore
biclique `B` with `IsRigidOn G (V \ B) r`, then `G[V]` has NO equitable `r`-coloring! -/
theorem not_equitablyColorableOn_of_obstruction (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 1 ≤ r) :
    ((∃ C ⊆ V, IsCliqueExceptionOn G r C) ∨
     (∃ B ⊆ V, IsOddShoreBicliqueOn G r B ∧ IsRigidOn G (V \ B) r)) →
    ¬ EquitablyColorableOn G V r := by
  rintro (⟨C, hCV, hCc, hCcl⟩ | ⟨B, hBV, ⟨A, B', hBU, hdisjAB, hoddA, _, _, hABsum, hbi⟩, hrig⟩) ⟨c, hprop, heq⟩
  · -- `C` is a `K_{r+1}`: impossible to properly `r`-color!
    have hinj : Set.InjOn c (C : Set (Fin N)) := fun u hu v hv heqc => by
      by_contra huv; exact hprop u (hCV hu) v (hCV hv) (hCcl u hu v hv huv) heqc
    have hle := Finset.card_le_univ (C.image c)
    rw [Finset.card_image_of_injOn hinj, hCc, Fintype.card_fin] at hle; omega
  · -- `B = A ∪ B'` has order `2 * r`, `IsRigidOn G (V \ B) r` forces `r ∣ (V \ B).card`, so `r ∣ V.card`!
    -- Hence `c` is equal on `V` AND equal on `V \ B`, so every color class in `B` has size `2` (EVEN),
    -- contradicting `Odd A.card`!
    have hBc : B.card = 2 * r := by rw [hBU, Finset.card_union_of_disjoint hdisjAB, hABsum]
    have hcR_eq : IsEqualOn G (V \ B) r c := hrig.2 c (fun u hu v hv huv => hprop u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv)
    set s := (colorClassOn (V \ B) c ⟨0, by omega⟩).card
    have hRcard : (V \ B).card = r * s := by
      calc
        (V \ B).card = ∑ i : Fin r, (colorClassOn (V \ B) c i).card := (colorClassOn_sum _ c).symm
        _ = ∑ _i : Fin r, s := Finset.sum_congr rfl (fun i _ => hcR_eq.2 i ⟨0, by omega⟩)
        _ = r * s := by simp
    have hVcard : V.card = r * (s + 2) := by
      have hsp := Finset.card_sdiff_add_card_eq_card hBV
      rw [hRcard, hBc] at hsp
      rw [Nat.mul_add, Nat.mul_comm r 2]
      exact hsp.symm
    have hcV_eq : IsEqualOn G V r c := isEqualOn_of_isEquitableOn_dvd hr (Nat.mod_eq_zero_of_dvd ⟨s + 2, hVcard⟩) ⟨hprop, heq⟩
    have hBcc2 : ∀ i : Fin r, (colorClassOn B c i).card = 2 := fun i => by
      have hsp := class_card_sdiff hBV c i
      rw [equalOn_class_card hr hVcard hcV_eq i, equalOn_class_card hr hRcard hcR_eq i] at hsp; omega
    -- Every color `i` appearing in `A` CANNOT appear in `B'`, so `colorClassOn A c i = colorClassOn B c i` (card `2`!)
    have hAcc_even : ∀ i : Fin r, (colorClassOn A c i).card = 0 ∨ (colorClassOn A c i).card = 2 := fun i => by
      by_cases hex : (colorClassOn A c i).Nonempty
      · right; obtain ⟨a, ha⟩ := hex; have ⟨haA, hca⟩ := Finset.mem_filter.mp ha
        have heqA : colorClassOn A c i = colorClassOn B c i := by
          have hsub : A ∪ B' ⊆ V := by rw [← hBU]; exact hBV
          ext x
          simp only [colorClassOn, Finset.mem_filter, hBU, Finset.mem_union]
          constructor
          · exact fun ⟨hxA, hcx⟩ => ⟨Or.inl hxA, hcx⟩
          · rintro ⟨hx, hcx⟩
            refine ⟨hx.resolve_right (fun hxB => ?_), hcx⟩
            exact hprop a (hsub (Finset.mem_union_left _ haA)) x (hsub (Finset.mem_union_right _ hxB))
              (hbi a haA x hxB) (hca.trans hcx.symm)
        rw [heqA, hBcc2 i]
      · left; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hex)
    have hAeven : Even A.card := by
      rw [← colorClassOn_sum A c]
      have hsum_ev : ∀ S : Finset (Fin r), Even (∑ i ∈ S, (colorClassOn A c i).card) := fun S => by
        induction S using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | insert i S hi ih =>
          rw [Finset.sum_insert hi]
          rcases hAcc_even i with h0 | h2
          · rw [h0, Nat.zero_add]; exact ih
          · rw [h2]; obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, by omega⟩
      exact hsum_ev Finset.univ
    obtain ⟨u, hu⟩ := hoddA
    obtain ⟨v, hv⟩ := hAeven
    omega

/-- Color a list of `t ≥ 2` odd-shore bicliques along a closed walk on `{0, 1, 2}` so every
color class receives total weight `2 * t`! -/
def colorBicliqueWalk (r : ℕ) (hr : 3 ≤ r) :
    List (Finset (Fin N) × Finset (Fin N)) → Fin N → Fin r
  | [] => fun _ => ⟨0, by omega⟩
  | [(A1, B1), (A2, B2)] =>
    let c1 := colorOddBiclique A1 B1 r ⟨0, by omega⟩ ⟨1, by omega⟩
    let c2 := colorOddBiclique A2 B2 r ⟨1, by omega⟩ ⟨0, by omega⟩
    fun v => if v ∈ A1 ∪ B1 then c1 v else c2 v
  | [(A1, B1), (A2, B2), (A3, B3)] =>
    let c1 := colorOddBiclique A1 B1 r ⟨0, by omega⟩ ⟨1, by omega⟩
    let c2 := colorOddBiclique A2 B2 r ⟨1, by omega⟩ ⟨2, by omega⟩
    let c3 := colorOddBiclique A3 B3 r ⟨2, by omega⟩ ⟨0, by omega⟩
    fun v => if v ∈ A1 ∪ B1 then c1 v else if v ∈ A2 ∪ B2 then c2 v else c3 v
  | (A1, B1) :: (A2, B2) :: rest =>
    let c1 := colorOddBiclique A1 B1 r ⟨0, by omega⟩ ⟨1, by omega⟩
    let c2 := colorOddBiclique A2 B2 r ⟨1, by omega⟩ ⟨0, by omega⟩
    let crest := colorBicliqueWalk r hr rest
    fun v => if v ∈ A1 ∪ B1 then c1 v else if v ∈ A2 ∪ B2 then c2 v else crest v
  | _ => fun _ => ⟨0, by omega⟩

private lemma proper_union_counts {G : SimpleGraph (Fin N)} {U W : Finset (Fin N)}
    {r : ℕ} {c d : Fin N → Fin r} (hd : Disjoint U W)
    (hno : ∀ u ∈ U, ∀ v ∈ W, ¬ G.Adj u v)
    (hc : IsProperOn G U r c) (hd' : IsProperOn G W r d) :
    IsProperOn G (U ∪ W) r (fun v => if v ∈ U then c v else d v) ∧
    ∀ col : Fin r, (colorClassOn (U ∪ W) (fun v => if v ∈ U then c v else d v) col).card =
      (colorClassOn U c col).card + (colorClassOn W d col).card := by
  constructor
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huU | huW <;> rcases Finset.mem_union.mp hv with hvU | hvW
    · simp only [eq_true huU, eq_true hvU, ↓reduceIte]
      exact hc u huU v hvU huv
    · exact absurd huv (hno u huU v hvW)
    · exact absurd huv.symm (hno v hvU u huW)
    · have huN : u ∉ U := fun h => Finset.disjoint_left.mp hd h huW
      have hvN : v ∉ U := fun h => Finset.disjoint_left.mp hd h hvW
      simp only [eq_false huN, eq_false hvN, ↓reduceIte]
      exact hd' u huW v hvW huv
  · intro col
    unfold colorClassOn
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
    refine congrArg₂ Nat.add (congrArg Finset.card ?_) (congrArg Finset.card ?_)
    · apply Finset.filter_congr
      intro v hv
      simp only [eq_true hv, ↓reduceIte]
    · apply Finset.filter_congr
      intro v hv
      have hn : v ∉ U := fun h => Finset.disjoint_left.mp hd h hv
      simp only [eq_false hn, ↓reduceIte]

private lemma pair_transfer_sum {r : ℕ} {i j : Fin r} (hij : i ≠ j) (col : Fin r) :
    (if col = i then 1 else if col = j then 3 else 2) +
    (if col = j then 1 else if col = i then 3 else 2) = (4 : ℕ) := by
  by_cases hi : col = i
  · subst col; simp [hij]
  by_cases hj : col = j
  · subst col; simp [hij.symm]
  simp [hi, hj]

private lemma triple_transfer_sum {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (col : Fin r) :
    (if col = i then 1 else if col = j then 3 else 2) +
    ((if col = j then 1 else if col = k then 3 else 2) +
     (if col = k then 1 else if col = i then 3 else 2)) = (6 : ℕ) := by
  by_cases hi : col = i
  · subst col; simp [hij, hki.symm]
  by_cases hj : col = j
  · subst col; simp [hij.symm, hjk]
  by_cases hk : col = k
  · subst col; simp [hki, hjk.symm]
  simp [hi, hj, hk]

lemma colorBicliqueWalk_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {r : ℕ} (hr : 3 ≤ r) :
    ∀ (bs : List (Finset (Fin N) × Finset (Fin N))),
      (bs.length = 0 ∨ 2 ≤ bs.length) →
      (bs.map (fun p => p.1 ∪ p.2)).Pairwise Disjoint →
      (∀ p ∈ bs, ∀ q ∈ bs, p.1 ∪ p.2 ≠ q.1 ∪ q.2 → ∀ u ∈ p.1 ∪ p.2, ∀ v ∈ q.1 ∪ q.2, ¬ G.Adj u v) →
      (∀ p ∈ bs, Disjoint p.1 p.2 ∧ Odd p.1.card ∧ 1 ≤ p.1.card ∧ p.1.card < 2 * r ∧ p.1.card + p.2.card = 2 * r ∧
        (∀ a ∈ p.1, nbrsIn G (p.1 ∪ p.2) a = p.2) ∧ (∀ b ∈ p.2, nbrsIn G (p.1 ∪ p.2) b = p.1)) →
      let U := (bs.map (fun p => p.1 ∪ p.2)).foldr (· ∪ ·) ∅
      let c := colorBicliqueWalk r hr bs
      IsProperOn G U r c ∧ ∀ col : Fin r, (colorClassOn U c col).card = 2 * bs.length := by
  intro bs
  -- Strong induction on `bs.length`!
  induction hlen : bs.length using Nat.strong_induction_on generalizing bs with
  | h k ih =>
    intro hlen_ok hpw hno hgood
    have hsep : ∀ p ∈ bs, ∀ q ∈ bs, Disjoint (p.1 ∪ p.2) (q.1 ∪ q.2) →
        ∀ u ∈ p.1 ∪ p.2, ∀ v ∈ q.1 ∪ q.2, ¬ G.Adj u v :=
      fun p hp q hq hd u hu v hv =>
        hno p hp q hq (fun h => Finset.disjoint_left.mp hd hu (h ▸ hu)) u hu v hv
    match bs with
    | [] =>
      have hk : k = 0 := hlen.symm
      refine ⟨fun _ h => by simp at h, fun _ => by simp [colorClassOn, hk]⟩
    | [_] =>
      have hk : k = 1 := hlen.symm
      simp [hk] at hlen_ok
    | [(A1, B1), (A2, B2)] =>
      simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.foldr_cons, List.foldr_nil, Finset.union_empty] at hpw ⊢
      have hdisj12 : Disjoint (A1 ∪ B1) (A2 ∪ B2) := hpw.1 (A2 ∪ B2) rfl
      have hg1 := hgood (A1, B1) (by simp)
      have hg2 := hgood (A2, B2) (by simp)
      have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by intro h; simp at h
      have hc1 := colorOddBiclique_spec G hr h01
        hg1.1 hg1.2.1 hg1.2.2.1 hg1.2.2.2.1 hg1.2.2.2.2.1 hg1.2.2.2.2.2.1 hg1.2.2.2.2.2.2
      have hc2 := colorOddBiclique_spec G hr h01.symm
        hg2.1 hg2.2.1 hg2.2.2.1 hg2.2.2.2.1 hg2.2.2.2.2.1 hg2.2.2.2.2.2.1 hg2.2.2.2.2.2.2
      have hno12 := hsep (A1, B1) (by simp) (A2, B2) (by simp) hdisj12
      have hall := proper_union_counts hdisj12 hno12 hc1.1 hc2.1
      have hk : k = 2 := hlen.symm
      rw [hk]
      unfold colorBicliqueWalk
      refine ⟨hall.1, fun col => ?_⟩
      have h := hall.2 col
      rw [hc1.2 col, hc2.2 col, pair_transfer_sum h01 col] at h
      exact h
    | [(A1, B1), (A2, B2), (A3, B3)] =>
      simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.foldr_cons, List.foldr_nil, Finset.union_empty] at hpw ⊢
      have hdisj12 : Disjoint (A1 ∪ B1) (A2 ∪ B2) := hpw.1 (A2 ∪ B2) (Or.inl rfl)
      have hdisj13 : Disjoint (A1 ∪ B1) (A3 ∪ B3) := hpw.1 (A3 ∪ B3) (Or.inr rfl)
      have hdisj23 : Disjoint (A2 ∪ B2) (A3 ∪ B3) := hpw.2.1 (A3 ∪ B3) rfl
      have hg1 := hgood (A1, B1) (by simp); have hg2 := hgood (A2, B2) (by simp); have hg3 := hgood (A3, B3) (by simp)
      have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by intro h; simp at h
      have h12 : (⟨1, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ := by intro h; simp at h
      have h20 : (⟨2, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := by intro h; simp at h
      have hc1 := colorOddBiclique_spec G hr h01 hg1.1 hg1.2.1 hg1.2.2.1 hg1.2.2.2.1 hg1.2.2.2.2.1 hg1.2.2.2.2.2.1 hg1.2.2.2.2.2.2
      have hc2 := colorOddBiclique_spec G hr h12 hg2.1 hg2.2.1 hg2.2.2.1 hg2.2.2.2.1 hg2.2.2.2.2.1 hg2.2.2.2.2.2.1 hg2.2.2.2.2.2.2
      have hc3 := colorOddBiclique_spec G hr h20 hg3.1 hg3.2.1 hg3.2.2.1 hg3.2.2.2.1 hg3.2.2.2.2.1 hg3.2.2.2.2.2.1 hg3.2.2.2.2.2.2
      have hno12 := hsep (A1, B1) (by simp) (A2, B2) (by simp) hdisj12
      have hno13 := hsep (A1, B1) (by simp) (A3, B3) (by simp) hdisj13
      have hno23 := hsep (A2, B2) (by simp) (A3, B3) (by simp) hdisj23
      have h23 := proper_union_counts hdisj23 hno23 hc2.1 hc3.1
      have hd : Disjoint (A1 ∪ B1) ((A2 ∪ B2) ∪ (A3 ∪ B3)) :=
        Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj13⟩
      have hno' : ∀ u ∈ A1 ∪ B1, ∀ v ∈ (A2 ∪ B2) ∪ (A3 ∪ B3), ¬ G.Adj u v :=
        fun u hu v hv => (Finset.mem_union.mp hv).elim (hno12 u hu v) (hno13 u hu v)
      have hall := proper_union_counts hd hno' hc1.1 h23.1
      have hk : k = 3 := hlen.symm
      rw [hk]
      unfold colorBicliqueWalk
      refine ⟨hall.1, fun col => ?_⟩
      have h := hall.2 col
      rw [h23.2 col, hc1.2 col, hc2.2 col, hc3.2 col, triple_transfer_sum h01 h12 h20 col] at h
      exact h
    | (A1, B1) :: (A2, B2) :: (A3, B3) :: (A4, B4) :: rest =>
      let tail := (A3, B3) :: (A4, B4) :: rest
      have hk : k = tail.length + 2 := hlen.symm
      have hpw' : ((A1 ∪ B1) :: (A2 ∪ B2) :: tail.map (fun p => p.1 ∪ p.2)).Pairwise Disjoint := hpw
      simp only [List.pairwise_cons] at hpw'
      have hrec := ih tail.length (by omega) tail rfl (Or.inr (by simp [tail]))
        hpw'.2.2
        (fun p hp q hq => hno p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
        (fun p hp => hgood p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
      let U_t := (tail.map (fun p => p.1 ∪ p.2)).foldr (· ∪ ·) ∅
      have hdisj12 : Disjoint (A1 ∪ B1) (A2 ∪ B2) := hpw'.1 (A2 ∪ B2) List.mem_cons_self
      have hdisj1t : Disjoint (A1 ∪ B1) U_t := by
        apply Finset.disjoint_left.mpr
        intro v hv1 hv
        obtain ⟨Q, hQ, hvQ⟩ := mem_foldr_union.mp hv
        exact Finset.disjoint_left.mp (hpw'.1 Q (List.mem_cons_of_mem _ hQ)) hv1 hvQ
      have hdisj2t : Disjoint (A2 ∪ B2) U_t := by
        apply Finset.disjoint_left.mpr
        intro v hv2 hv
        obtain ⟨Q, hQ, hvQ⟩ := mem_foldr_union.mp hv
        exact Finset.disjoint_left.mp (hpw'.2.1 Q hQ) hv2 hvQ
      have hg1 := hgood (A1, B1) List.mem_cons_self
      have hg2 := hgood (A2, B2) (List.mem_cons_of_mem _ List.mem_cons_self)
      have h01 : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by intro h; simp at h
      have hc1 := colorOddBiclique_spec G hr h01 hg1.1 hg1.2.1 hg1.2.2.1 hg1.2.2.2.1 hg1.2.2.2.2.1 hg1.2.2.2.2.2.1 hg1.2.2.2.2.2.2
      have hc2 := colorOddBiclique_spec G hr h01.symm hg2.1 hg2.2.1 hg2.2.2.1 hg2.2.2.2.1 hg2.2.2.2.2.1 hg2.2.2.2.2.2.1 hg2.2.2.2.2.2.2
      have hno12 := hsep (A1, B1) List.mem_cons_self (A2, B2)
        (List.mem_cons_of_mem _ List.mem_cons_self) hdisj12
      have hmem_t : ∀ v ∈ U_t, ∃ q ∈ tail, v ∈ q.1 ∪ q.2 :=
        fun _ hv => mem_mapped_union (ls := tail) (f := fun p => p.1 ∪ p.2) hv
      have hno1t : ∀ u ∈ A1 ∪ B1, ∀ v ∈ U_t, ¬ G.Adj u v := fun u hu v hv => by
        obtain ⟨q, hq, hvq⟩ := hmem_t v hv
        exact hsep (A1, B1) List.mem_cons_self q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
          (hpw'.1 (q.1 ∪ q.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩))) u hu v hvq
      have hno2t : ∀ u ∈ A2 ∪ B2, ∀ v ∈ U_t, ¬ G.Adj u v := fun u hu v hv => by
        obtain ⟨q, hq, hvq⟩ := hmem_t v hv
        exact hsep (A2, B2) (List.mem_cons_of_mem _ List.mem_cons_self) q
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
          (hpw'.2.1 (q.1 ∪ q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)) u hu v hvq
      have h2t := proper_union_counts hdisj2t hno2t hc2.1 hrec.1
      have hd : Disjoint (A1 ∪ B1) ((A2 ∪ B2) ∪ U_t) :=
        Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj1t⟩
      have hno' : ∀ u ∈ A1 ∪ B1, ∀ v ∈ (A2 ∪ B2) ∪ U_t, ¬ G.Adj u v :=
        fun u hu v hv => (Finset.mem_union.mp hv).elim (hno12 u hu v) (hno1t u hu v)
      have hall := proper_union_counts hd hno' hc1.1 h2t.1
      unfold colorBicliqueWalk
      refine ⟨hall.1, fun col => ?_⟩
      have h := hall.2 col
      rw [h2t.2 col, hc1.2 col, hc2.2 col, hrec.2 col, ← Nat.add_assoc, pair_transfer_sum h01 col] at h
      exact h.trans (by omega)

/-- **Master Disconnected Composer (`prop:test`)**:
Given `R` (ordinary union) with an equitable `r`-coloring `cR` and a list `bs` of odd-shore biclique
components disjoint from `R`, deterministically produces an equitable `r`-coloring of `R ∪ ⋃ bs`
(or `none` iff `bs.length = 1 ∧ IsRigidOn G R r`), returning the `EqualityCost` of any single
`imbalanceSolveOn` invocation! -/
def composeWithBicliques (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (r : ℕ) (hr : 3 ≤ r) (R : Finset (Fin N)) (cR : Fin N → Fin r)
    (bs : List (Finset (Fin N) × Finset (Fin N))) :
    Option (Fin N → Fin r) × EqualityCost :=
  let zeroCost : EqualityCost := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  match bs with
  | [] => (some cR, zeroCost)
  | [(A, B)] =>
    if R.card % r ≠ 0 then
      let q := R.card / r
      let i := ((List.finRange r).find? (fun col => decide ((colorClassOn R cR col).card = q + 1))).getD ⟨0, by omega⟩
      let j := ((List.finRange r).find? (fun col => decide ((colorClassOn R cR col).card = q))).getD ⟨1, by omega⟩
      let cB := colorOddBiclique A B r i j
      (some (fun v => if v ∈ R then cR v else cB v), zeroCost)
    else
      let subResult := imbalanceSolveOn G R r cR
      let res := subResult.1
      let cost := subResult.2
      match res with
      | none => (none, cost)
      | some cNear =>
        let s := R.card / r
        let iL := ((List.finRange r).find? (fun col => decide ((colorClassOn R cNear col).card = s + 1))).getD ⟨0, by omega⟩
        let iS := ((List.finRange r).find? (fun col => decide ((colorClassOn R cNear col).card + 1 = s))).getD ⟨1, by omega⟩
        let cB := colorOddBiclique A B r iL iS
        (some (fun v => if v ∈ R then cNear v else cB v), cost)
  | b1 :: b2 :: rest =>
    let cBs := colorBicliqueWalk r hr (b1 :: b2 :: rest)
    (some (fun v => if v ∈ R then cR v else cBs v), zeroCost)

set_option maxHeartbeats 2400000 in
theorem composeWithBicliques_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {r : ℕ} (hr : 3 ≤ r) {R : Finset (Fin N)} {cR : Fin N → Fin r}
    {bs : List (Finset (Fin N) × Finset (Fin N))}
    (hOreR : HasOreOn G R (2 * r)) (heqR : IsEquitableOn G R r cR)
    (hdisj_R : ∀ p ∈ bs, Disjoint R (p.1 ∪ p.2))
    (hno_R : ∀ p ∈ bs, ∀ u ∈ R, ∀ v ∈ p.1 ∪ p.2, ¬ G.Adj u v)
    (hpw : (bs.map (fun p => p.1 ∪ p.2)).Pairwise Disjoint)
    (hno_bs : ∀ p ∈ bs, ∀ q ∈ bs, p.1 ∪ p.2 ≠ q.1 ∪ q.2 → ∀ u ∈ p.1 ∪ p.2, ∀ v ∈ q.1 ∪ q.2, ¬ G.Adj u v)
    (hgood : ∀ p ∈ bs, Disjoint p.1 p.2 ∧ Odd p.1.card ∧ 1 ≤ p.1.card ∧ p.1.card < 2 * r ∧ p.1.card + p.2.card = 2 * r ∧
      (∀ a ∈ p.1, nbrsIn G (p.1 ∪ p.2) a = p.2) ∧ (∀ b ∈ p.2, nbrsIn G (p.1 ∪ p.2) b = p.1)) :
    let U := R ∪ (bs.map (fun p => p.1 ∪ p.2)).foldr (· ∪ ·) ∅
    let res := composeWithBicliques G r hr R cR bs
    (res.1 = none ↔ bs.length = 1 ∧ IsRigidOn G R r) ∧
    (∀ c, res.1 = some c → IsEquitableOn G U r c) ∧
    (1 ≤ U.card → res.2.Valid U.card) := by
  have hzero_valid : ∀ n : ℕ, 1 ≤ n → (⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ : EqualityCost).Valid n := by
    intro n _; unfold EqualityCost.Valid; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  match bs with
  | [] =>
    unfold composeWithBicliques; dsimp only
    refine ⟨by simp, fun c hc => by cases hc; simpa using heqR, fun hU1 => hzero_valid _ hU1⟩
  | [(A, B)] =>
    unfold composeWithBicliques; dsimp only
    have hdisjRB : Disjoint R (A ∪ B) := hdisj_R (A, B) List.mem_cons_self
    have hnoRB := hno_R (A, B) List.mem_cons_self
    have hg := hgood (A, B) List.mem_cons_self
    have hUeq : R ∪ ([(A, B)].map (fun p => p.1 ∪ p.2)).foldr (· ∪ ·) ∅ = R ∪ (A ∪ B) := by simp
    rw [hUeq]
    by_cases hndiv : R.card % r ≠ 0
    · simp only [eq_true hndiv, ↓reduceIte]
      have ⟨hor, hbig⟩ := equitableOn_card_bounds (by omega : 1 ≤ r) heqR
      have hrem_lt : R.card % r < r := Nat.mod_lt R.card (by omega)
      have hex_i : ∃ i : Fin r, (List.finRange r).find? (fun col => decide ((colorClassOn R cR col).card = R.card / r + 1)) = some i := by
        cases hf : (List.finRange r).find? (fun col => decide ((colorClassOn R cR col).card = R.card / r + 1)) with
        | some i => exact ⟨i, rfl⟩
        | none =>
          exfalso; obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ : Finset (Fin r)).filter (fun col => (colorClassOn R cR col).card = R.card / r + 1)).card)
          exact List.find?_eq_none.mp hf i0 (List.mem_finRange i0) (decide_eq_true (Finset.mem_filter.mp hi0).2)
      have hex_j : ∃ j : Fin r, (List.finRange r).find? (fun col => decide ((colorClassOn R cR col).card = R.card / r)) = some j := by
        cases hf : (List.finRange r).find? (fun col => decide ((colorClassOn R cR col).card = R.card / r)) with
        | some j => exact ⟨j, rfl⟩
        | none =>
          exfalso
          have hsub : (Finset.univ : Finset (Fin r)) ⊆ (Finset.univ : Finset (Fin r)).filter (fun col => (colorClassOn R cR col).card = R.card / r + 1) := fun col _ =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ col, (hor col).resolve_left (fun h =>
              List.find?_eq_none.mp hf col (List.mem_finRange col) (decide_eq_true h))⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin, hbig] at hle; omega
      obtain ⟨i, hi_eq⟩ := hex_i; obtain ⟨j, hj_eq⟩ := hex_j
      have hci : (colorClassOn R cR i).card = R.card / r + 1 := by
        simpa only [decide_eq_true_eq] using List.find?_some hi_eq
      have hcj : (colorClassOn R cR j).card = R.card / r := by
        simpa only [decide_eq_true_eq] using List.find?_some hj_eq
      have hij : i ≠ j := fun h => by rw [h] at hci; omega
      have hnot_rig : ¬ IsRigidOn G R r := fun hrig => by
        have hEq := hrig.2 cR heqR.1; have := hEq.2 i j; omega
      refine ⟨by simp [hnot_rig], fun c hc => ?_, fun hU1 => hzero_valid _ hU1⟩
      simp only [hi_eq, hj_eq, Option.getD_some, Option.some.injEq] at hc; subst hc
      have hcB := colorOddBiclique_spec G hr hij hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2
      have hall := proper_union_counts hdisjRB hnoRB heqR.1 hcB.1
      refine ⟨hall.1, fun a b => ?_⟩
      have hbounds (col : Fin r) :
          R.card / r + 2 ≤ (colorClassOn R cR col).card + (if col = i then 1 else if col = j then 3 else 2) ∧
          (colorClassOn R cR col).card + (if col = i then 1 else if col = j then 3 else 2) ≤ R.card / r + 3 := by
        by_cases hi : col = i
        · rw [ite_eq_left hi, hi, hci]; omega
        · rw [ite_eq_right hi]
          by_cases hj : col = j
          · rw [ite_eq_left hj, hj, hcj]; omega
          · rw [ite_eq_right hj]
            have := hor col
            omega
      rw [hall.2 a, hall.2 b, hcB.2 a, hcB.2 b]
      have ha := hbounds a
      have hb := hbounds b
      omega
    · push Not at hndiv
      simp only [hndiv, ne_eq, not_true_eq_false, ↓reduceIte]
      have heq_eq : IsEqualOn G R r cR := isEqualOn_of_isEquitableOn_dvd (by omega) hndiv heqR
      have himb := imbalanceSolveOn_spec G hr hOreR heq_eq
      set imb := imbalanceSolveOn G R r cR
      have hcost_valid : ∀ n : ℕ, R.card ≤ n → 1 ≤ n → imb.2.Valid n := fun n hRn hn1 => by
        by_cases hR0 : R.card = 0
        · -- If `R = ∅`, `isBasicDecomposable G ∅ r = (true, ⟨0, 0, 0⟩)` so `imb.2` has `rigidityCalls = 1`, `wordOps = 1`, all valid for `n ≥ 1`!
          have hRe : R = ∅ := Finset.card_eq_zero.mp hR0
          have hbd_sp := isBasicDecomposable_spec G hr (kFree_succ_of_properOn G heq_eq.1)
          have hbd_t : (isBasicDecomposable G R r).1 = true := hbd_sp.1.mpr ⟨fun _ h => by rw [hRe] at h; simp at h,
            ⟨[], List.Pairwise.nil, hRe.symm, fun _ h => by simp at h⟩⟩
          have htr0 : (isBasicDecomposable G R r).2.templateTrials = 0 := by have := hbd_sp.2.1; rw [hR0] at this; omega
          have hsc0 : (isBasicDecomposable G R r).2.scans = 0 := by have := hbd_sp.2.2.1; rw [hR0] at this; omega
          have hpr0 : (isBasicDecomposable G R r).2.probes = 0 := by have := hbd_sp.2.2.2; rw [hR0, htr0] at this; simp at this; omega
          have himb2 : imb.2 = ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1⟩ := by
            dsimp only [imb, imbalanceSolveOn]; rewrite [hbd_t, htr0, hsc0, hpr0]; rfl
          rw [himb2]; unfold EqualityCost.Valid; dsimp only
          have hM2 : 2 ≤ 2 * n := by omega
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by have := Nat.pow_le_pow_left hM2 3; omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by have := Nat.one_le_pow 20 (2 * n) (by omega); nlinarith⟩
        · have hR1 : 1 ≤ R.card := by omega
          have hv := himb.2.2 hR1
          unfold EqualityCost.Valid at hv ⊢
          have hM : 2 * R.card ≤ 2 * n := by omega
          have hp : ∀ k : ℕ, (2 * R.card) ^ k ≤ (2 * n) ^ k := fun k => Nat.pow_le_pow_left hM k
          exact ⟨le_trans hv.1 hM, le_trans hv.2.1 hM, le_trans hv.2.2.1 hM,
            le_trans hv.2.2.2.1 (hp 2), le_trans hv.2.2.2.2.1 (hp 2), hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
            le_trans hv.2.2.2.2.2.2.2.1 (hp 3), le_trans hv.2.2.2.2.2.2.2.2.1 (hp 3),
            le_trans hv.2.2.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_left 2 (hp 2)),
            le_trans hv.2.2.2.2.2.2.2.2.2.2.1 (hp 4), hv.2.2.2.2.2.2.2.2.2.2.2.1,
            le_trans hv.2.2.2.2.2.2.2.2.2.2.2.2.1 (hp 3),
            le_trans hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_left 64 (hp 8)),
            le_trans hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_left 256 (hp 11)),
            le_trans hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_left 16 (hp 3)),
            le_trans hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_left (2 ^ 42) (hp 6)),
            le_trans hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM,
            hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            le_trans hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_left 16 (hp 7)),
            le_trans hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_left (2 ^ 50) (hp 12)),
            le_trans hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_left (2 ^ 50) (hp 12)),
            le_trans hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Nat.mul_le_mul_left (2 ^ 60) (hp 20))⟩
      cases himb1 : imb.1 with
      | none =>
        dsimp only
        refine ⟨⟨fun _ => ⟨rfl, himb.1.mp himb1⟩, fun _ => rfl⟩, (fun _ h => by cases h),
          fun hU1 => hcost_valid _ (Finset.card_le_card Finset.subset_union_left) hU1⟩
      | some cNear =>
        dsimp only
        have hnear := himb.2.1 cNear himb1
        have hnot_rig : ¬ IsRigidOn G R r := fun hr' => by rw [himb.1.mpr hr'] at himb1; cases himb1
        have hRcard : R.card = r * (R.card / r) := by
          have hdiv := Nat.div_add_mod R.card r
          rw [hndiv, Nat.add_zero] at hdiv
          exact hdiv.symm
        obtain ⟨iS0, iL0, hne0, hS0, hL0, hO0⟩ := nearOn_base_card (by omega : 2 ≤ r) hRcard hnear
        have hiL_eq : (List.finRange r).find? (fun col => decide ((colorClassOn R cNear col).card = R.card / r + 1)) = some iL0 := by
          cases hf : (List.finRange r).find? (fun col => decide ((colorClassOn R cNear col).card = R.card / r + 1)) with
          | none => exfalso; exact List.find?_eq_none.mp hf iL0 (List.mem_finRange iL0) (decide_eq_true hL0)
          | some iL =>
            have h := List.find?_some hf
            simp only [decide_eq_true_eq] at h
            congr 1
            by_contra hne; by_cases hs : iL = iS0
            · subst iL; omega
            · have := hO0 iL hs hne; omega
        have hiS_eq : (List.finRange r).find? (fun col => decide ((colorClassOn R cNear col).card + 1 = R.card / r)) = some iS0 := by
          cases hf : (List.finRange r).find? (fun col => decide ((colorClassOn R cNear col).card + 1 = R.card / r)) with
          | none => exfalso; exact List.find?_eq_none.mp hf iS0 (List.mem_finRange iS0) (decide_eq_true hS0)
          | some iS =>
            have h := List.find?_some hf
            simp only [decide_eq_true_eq] at h
            congr 1
            by_contra hne; by_cases hl : iS = iL0
            · subst iS; omega
            · have := hO0 iS hne hl; omega
        refine ⟨by simp [hnot_rig], fun c hc => ?_, fun hU1 => hcost_valid _ (Finset.card_le_card Finset.subset_union_left) hU1⟩
        simp only [hiL_eq, hiS_eq, Option.getD_some, Option.some.injEq] at hc; subst hc
        have hcB := colorOddBiclique_spec G hr hne0.symm hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2
        have hall := proper_union_counts hdisjRB hnoRB hnear.1 hcB.1
        refine ⟨hall.1, fun a b => ?_⟩
        have htot (col : Fin r) :
            (colorClassOn R cNear col).card + (if col = iL0 then 1 else if col = iS0 then 3 else 2) =
              R.card / r + 2 := by
          by_cases h1 : col = iL0
          · rw [ite_eq_left h1, h1]; omega
          · rw [ite_eq_right h1]
            by_cases h2 : col = iS0
            · rw [ite_eq_left h2, h2]; omega
            · rw [ite_eq_right h2, hO0 col h2 h1]
        rw [hall.2 a, hall.2 b, hcB.2 a, hcB.2 b, htot a, htot b]
        omega
  | b1 :: b2 :: rest =>
    unfold composeWithBicliques; dsimp only
    set bs' := b1 :: b2 :: rest
    set U_bs := (bs'.map (fun p => p.1 ∪ p.2)).foldr (· ∪ ·) ∅
    have hw := colorBicliqueWalk_spec G hr bs' (Or.inr (by simp [bs'])) hpw hno_bs hgood
    have hmem : ∀ v ∈ U_bs, ∃ q ∈ bs', v ∈ q.1 ∪ q.2 :=
      fun _ hv => mem_mapped_union (ls := bs') (f := fun p => p.1 ∪ p.2) hv
    have hdisjRU : Disjoint R U_bs := by
      apply Finset.disjoint_left.mpr
      intro v hvR hv
      obtain ⟨q, hq, hvq⟩ := hmem v hv
      exact Finset.disjoint_left.mp (hdisj_R q hq) hvR hvq
    have hnoRU : ∀ u ∈ R, ∀ v ∈ U_bs, ¬ G.Adj u v := fun u hu v hv => by
      obtain ⟨q, hq, hvq⟩ := hmem v hv
      exact hno_R q hq u hu v hvq
    have hall := proper_union_counts hdisjRU hnoRU heqR.1 hw.1
    refine ⟨by simp [bs'], fun c hc => ?_, fun hU1 => hzero_valid _ hU1⟩
    cases hc
    refine ⟨hall.1, fun a b => ?_⟩
    rw [hall.2 a, hall.2 b, hw.2 a, hw.2 b]
    have := heqR.2 a b
    omega

/-! ### 6. Complete Disconnected Three-Color Solver (Serves Both Lemma 7.7 `lem:one` & Theorem 1.3(i)) -/

/-- Equitable 3-coloring of ANY single 3-admissible subset `C` (arbitrary order, via `padWithClique` + `solveOrdinaryThree`)! -/
def solveOrdinaryThreeEquitable (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : Finset (Fin N)) : Fin N → Fin 3 :=
  if _hC0 : C.card = 0 then fun _ => 0
  else
    let pad := (3 - C.card % 3) % 3
    let Gp := paddedGraph G pad
    let Vp := paddedSet C pad
    let s := (C.card + pad) / 3
    let c := (solveOrdinaryThree Gp Vp s).1
    fun u => c (Fin.castAdd pad u)

lemma solveOrdinaryThreeEquitable_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C : Finset (Fin N)} (hAdm : IsAdmissibleOn G C 3) :
    IsEquitableOn G C 3 (solveOrdinaryThreeEquitable G C) := by
  unfold solveOrdinaryThreeEquitable
  by_cases hC0 : C.card = 0
  · rw [dite_eq_left hC0]
    have hCe : C = ∅ := Finset.card_eq_zero.mp hC0
    subst hCe; exact ⟨fun _ h => by simp at h, fun _ _ => by simp [colorClassOn]⟩
  · rw [dite_eq_right hC0]
    set pad := (3 - C.card % 3) % 3
    have hpad_lt : pad < 3 := Nat.mod_lt _ (by omega)
    have hdiv3 : (C.card + pad) % 3 = 0 := by dsimp only [pad]; omega
    have hsp := paddedSet_spec G (C := C) (r := 3) hpad_lt
    have hcard_eq : (paddedSet C pad).card = 3 * ((C.card + pad) / 3) := by rw [hsp.1]; omega
    have hs1 : 1 ≤ (C.card + pad) / 3 := by omega
    have hsol := solveOrdinaryThree_spec (paddedGraph G pad) hs1 hcard_eq (hsp.2.2.2.2.2.1 hAdm)
    exact hsp.2.2.2.2.2.2 _ hsol.1

/-- Universal component-partition solver given ANY single-ordinary-component equitable `r`-coloring oracle! -/
def solveByComponents (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (hr : 3 ≤ r)
    (solveOrd : Finset (Fin N) → Fin N → Fin r) : Option (Fin N → Fin r) × EqualityCost :=
  let cs := componentsOf G V
  let zeroCost : EqualityCost := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  if cs.any (fun C => decide (classifyComp G r C = CompKind.clique)) then
    (none, zeroCost)
  else
    let ords := cs.filterMap (fun C =>
      match classifyComp G r C with
      | CompKind.ordinary => some (C, solveOrd C)
      | _ => none)
    let bs := cs.filterMap (fun C =>
      match classifyComp G r C with
      | CompKind.oddBiclique A B => some (A, B)
      | _ => none)
    let subResult := alignEquitableList (by omega : 1 ≤ r) ords
    let R := subResult.1
    let cR := subResult.2
    composeWithBicliques G r hr R cR bs

lemma pairwise_component_images {α : Type} (g : α → Finset (Fin N))
    (f : Finset (Fin N) → Option α) (cs : List (Finset (Fin N)))
    (hpw : cs.Pairwise Disjoint) (hf : ∀ C ∈ cs, ∀ p, f C = some p → g p = C) :
    ((cs.filterMap f).map g).Pairwise Disjoint := by
  induction cs with
  | nil => exact List.Pairwise.nil
  | cons C tl ih =>
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hrest := ih htail (fun D hD => hf D (List.mem_cons_of_mem C hD))
    simp only [List.filterMap_cons]
    cases he : f C with
    | none => exact hrest
    | some p =>
      refine List.pairwise_cons.mpr ⟨?_, hrest⟩
      intro X hX
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hX
      obtain ⟨D, hD, hqD⟩ := List.mem_filterMap.mp hq
      rw [hf C List.mem_cons_self p he, hf D (List.mem_cons_of_mem C hD) q hqD]
      exact hhead D hD

theorem solveByComponents_certificate (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r) (hOre : HasOreOn G V (2 * r))
    (solveOrd : Finset (Fin N) → Fin N → Fin r)
    (hsolveOrd : ∀ C ∈ componentsOf G V, classifyComp G r C = CompKind.ordinary → IsEquitableOn G C r (solveOrd C)) :
    let res := solveByComponents G V r hr solveOrd
    (res.1 = none → (∃ C ⊆ V, IsCliqueExceptionOn G r C) ∨
      (∃ B ⊆ V, IsOddShoreBicliqueOn G r B ∧ IsRigidOn G (V \ B) r)) ∧
    (∀ c, res.1 = some c → IsEquitableOn G V r c) ∧
    (1 ≤ V.card → res.2.Valid V.card) := by
  have hcs := componentsOf_spec G V
  simp only [solveByComponents]
  set cs := componentsOf G V
  have hzero_valid : ∀ n : ℕ, 1 ≤ n → (⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ : EqualityCost).Valid n := by
    intro n _; unfold EqualityCost.Valid; dsimp only; exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  by_cases hcl : cs.any (fun C => decide (classifyComp G r C = CompKind.clique)) = true
  · simp only [hcl, ↓reduceIte]
    obtain ⟨C, hCm, hCcl⟩ := List.any_eq_true.mp hcl
    obtain ⟨hCV, hCne, hCcl', hCconn⟩ := hcs.1 C hCm
    have hclEx := (classifyComp_spec G hr hOre hCV hCne hCcl' hCconn).1.mp (of_decide_eq_true hCcl)
    exact ⟨fun _ => Or.inl ⟨C, hCV, hclEx⟩, (fun _ h => by cases h), fun hV1 => hzero_valid _ hV1⟩
  · simp only [ite_eq_right hcl]
    have hno_cl : ∀ C ∈ cs, classifyComp G r C ≠ CompKind.clique := fun C hCm h => by
      apply hcl
      exact List.any_eq_true.mpr ⟨C, hCm, decide_eq_true h⟩
    set ords := cs.filterMap (fun C => match classifyComp G r C with | CompKind.ordinary => some (C, solveOrd C) | _ => none)
    set bs := cs.filterMap (fun C => match classifyComp G r C with | CompKind.oddBiclique A B => some (A, B) | _ => none)
    -- Every `C ∈ cs` goes into EITHER `ords` OR `bs` (disjoint partition of `cs`!)!
    have hords_mem : ∀ p ∈ ords, p.1 ∈ cs ∧ classifyComp G r p.1 = CompKind.ordinary ∧ p.2 = solveOrd p.1 := by
      intro p hp; obtain ⟨C, hCm, hCeq⟩ := List.mem_filterMap.mp hp
      cases hc : classifyComp G r C <;> rw [hc] at hCeq <;> cases hCeq; exact ⟨hCm, hc, rfl⟩
    have hbs_mem : ∀ p ∈ bs, p.1 ∪ p.2 ∈ cs ∧ classifyComp G r (p.1 ∪ p.2) = CompKind.oddBiclique p.1 p.2 := by
      intro p hp; obtain ⟨C, hCm, hCeq⟩ := List.mem_filterMap.mp hp
      cases hc : classifyComp G r C <;> rw [hc] at hCeq <;> cases hCeq
      obtain ⟨hCV, hCne, hCcl', hCconn⟩ := hcs.1 C hCm
      have hU := ((classifyComp_spec G hr hOre hCV hCne hCcl' hCconn).2.1 _ _ hc).1
      exact ⟨hU ▸ hCm, hU ▸ hc⟩
    -- Pairwise disjointness & no cross-edges across distinct components of `cs`!
    have hcs_no : ∀ C1 ∈ cs, ∀ C2 ∈ cs, C1 ≠ C2 → ∀ u ∈ C1, ∀ v ∈ C2, ¬ G.Adj u v := fun C1 h1 C2 h2 hne u hu v hv huv => by
      have hdisj := pairwise_disjoint_of_ne hcs.2.1 h1 h2 hne
      have hvC1 := (hcs.1 C1 h1).2.2.1 u hu v ((hcs.1 C2 h2).1 hv) huv
      exact Finset.disjoint_left.mp hdisj hvC1 hv
    have hords_pw : (ords.map Prod.fst).Pairwise Disjoint := by
      unfold ords
      apply pairwise_component_images _ _ cs hcs.2.1
      intro C _ p he
      cases hc : classifyComp G r C <;> rw [hc] at he <;> cases he
      rfl
    have hbs_pw : (bs.map (fun p => p.1 ∪ p.2)).Pairwise Disjoint := by
      unfold bs
      apply pairwise_component_images _ _ cs hcs.2.1
      intro C hC p he
      cases hc : classifyComp G r C <;> rw [hc] at he <;> cases he
      obtain ⟨hCV, hCne, hCcl, hCconn⟩ := hcs.1 C hC
      exact ((classifyComp_spec G hr hOre hCV hCne hCcl hCconn).2.1 _ _ hc).1.symm
    have halign := alignEquitableList_spec G (by omega : 1 ≤ r) ords hords_pw
      (fun p hp q hq hne => hcs_no p.1 (hords_mem p hp).1 q.1 (hords_mem q hq).1 hne)
      (fun p hp => by rw [(hords_mem p hp).2.2]; exact hsolveOrd p.1 (hords_mem p hp).1 (hords_mem p hp).2.1)
    set R := (alignEquitableList (by omega : 1 ≤ r) ords).1
    set cR := (alignEquitableList (by omega : 1 ≤ r) ords).2
    have hRfold : R = (ords.map Prod.fst).foldr (· ∪ ·) ∅ := halign.1
    have hU_eq_V : R ∪ (bs.map (fun p => p.1 ∪ p.2)).foldr (· ∪ ·) ∅ = V := by
      rw [hRfold, ← hcs.2.2]
      ext x; simp only [Finset.mem_union]
      have hfold_iff : ∀ (ls : List (Finset (Fin N))), x ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ ls, x ∈ A := fun ls => by
        induction ls with
        | nil => simp
        | cons A tl ih => simp [ih]
      rw [hfold_iff, hfold_iff, hfold_iff]
      constructor
      · rintro (⟨A, hA, hxA⟩ | ⟨A, hA, hxA⟩)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA; exact ⟨p.1, (hords_mem p hp).1, hxA⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA; exact ⟨p.1 ∪ p.2, (hbs_mem p hp).1, hxA⟩
      · rintro ⟨C, hCm, hxC⟩
        cases hc : classifyComp G r C with
        | clique => exact absurd hc (hno_cl C hCm)
        | ordinary =>
          left; refine ⟨C, List.mem_map.mpr ⟨(C, solveOrd C), List.mem_filterMap.mpr ⟨C, hCm, by rw [hc]⟩, rfl⟩, hxC⟩
        | oddBiclique A B =>
          obtain ⟨hCV, hCne, hCcl', hCconn⟩ := hcs.1 C hCm
          have hU := ((classifyComp_spec G hr hOre hCV hCne hCcl' hCconn).2.1 A B hc).1
          right; refine ⟨A ∪ B, List.mem_map.mpr ⟨(A, B), List.mem_filterMap.mpr ⟨C, hCm, by rw [hc]⟩, rfl⟩, hU ▸ hxC⟩
    have hRV : R ⊆ V := hU_eq_V ▸ Finset.subset_union_left
    have hR_mem : ∀ u ∈ R, ∃ C ∈ cs, classifyComp G r C = CompKind.ordinary ∧ u ∈ C := fun u hu => by
      rw [hRfold] at hu
      have hfold_iff : ∀ (ls : List (Finset (Fin N))), u ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ ls, u ∈ A := fun ls => by
        induction ls with | nil => simp | cons A tl ih => simp [ih]
      obtain ⟨A, hA, huA⟩ := (hfold_iff _).mp hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
      exact ⟨p.1, (hords_mem p hp).1, (hords_mem p hp).2.1, huA⟩
    have hdisj_R : ∀ p ∈ bs, Disjoint R (p.1 ∪ p.2) := fun p hp => Finset.disjoint_left.mpr (fun u huR huB => by
      obtain ⟨C, hCm, hCord, huC⟩ := hR_mem u huR
      have hne : C ≠ p.1 ∪ p.2 := fun h => by rw [h, (hbs_mem p hp).2] at hCord; cases hCord
      exact Finset.disjoint_left.mp (pairwise_disjoint_of_ne hcs.2.1 hCm (hbs_mem p hp).1 hne) huC huB)
    have hno_R : ∀ p ∈ bs, ∀ u ∈ R, ∀ v ∈ p.1 ∪ p.2, ¬ G.Adj u v := fun p hp u huR v hvB => by
      obtain ⟨C, hCm, hCord, huC⟩ := hR_mem u huR
      have hne : C ≠ p.1 ∪ p.2 := fun h => by rw [h, (hbs_mem p hp).2] at hCord; cases hCord
      exact hcs_no C hCm (p.1 ∪ p.2) (hbs_mem p hp).1 hne u huC v hvB
    have hgood : ∀ p ∈ bs, Disjoint p.1 p.2 ∧ Odd p.1.card ∧ 1 ≤ p.1.card ∧ p.1.card < 2 * r ∧ p.1.card + p.2.card = 2 * r ∧
        (∀ a ∈ p.1, nbrsIn G (p.1 ∪ p.2) a = p.2) ∧ (∀ b ∈ p.2, nbrsIn G (p.1 ∪ p.2) b = p.1) := fun p hp => by
      obtain ⟨hCV, hCne, hCcl', hCconn⟩ := hcs.1 (p.1 ∪ p.2) (hbs_mem p hp).1
      have hsp := (classifyComp_spec G hr hOre hCV hCne hCcl' hCconn).2.1 p.1 p.2 (hbs_mem p hp).2
      exact ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1⟩
    have hcomp := composeWithBicliques_spec G hr (hasOreOn_mono_vertices hRV hOre) halign.2 hdisj_R hno_R hbs_pw
      (fun p hp q hq hne => hcs_no (p.1 ∪ p.2) (hbs_mem p hp).1 (q.1 ∪ q.2) (hbs_mem q hq).1 hne) hgood
    rw [hU_eq_V] at hcomp
    refine ⟨fun hnone => ?_, hcomp.2.1, hcomp.2.2⟩
    obtain ⟨hbs1, hrigR⟩ := hcomp.1.mp hnone
    obtain ⟨p, hbs_eq⟩ := List.length_eq_one_iff.mp hbs1
    have hp_in : p ∈ bs := by rw [hbs_eq]; exact List.mem_cons_self
    have hVeq : R = V \ (p.1 ∪ p.2) := by
      rw [← hU_eq_V, hbs_eq]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      exact (Finset.union_sdiff_cancel_right (hdisj_R p hp_in)).symm
    obtain ⟨hCV, hCne, hCcl', hCconn⟩ := hcs.1 _ (hbs_mem p hp_in).1
    have hbiOn : IsOddShoreBicliqueOn G r (p.1 ∪ p.2) :=
      (classifyComp_spec G hr hOre hCV hCne hCcl' hCconn).2.2.1.mp ⟨p.1, p.2, (hbs_mem p hp_in).2⟩
    exact Or.inr ⟨p.1 ∪ p.2, hCV, hbiOn, hVeq ▸ hrigR⟩

theorem solveByComponents_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r) (hOre : HasOreOn G V (2 * r))
    (solveOrd : Finset (Fin N) → Fin N → Fin r)
    (hsolveOrd : ∀ C ∈ componentsOf G V, classifyComp G r C = CompKind.ordinary → IsEquitableOn G C r (solveOrd C)) :
    let res := solveByComponents G V r hr solveOrd
    (res.1.isSome ↔ EquitablyColorableOn G V r) ∧
    (∀ c, res.1 = some c → IsEquitableOn G V r c) ∧
    (1 ≤ V.card → res.2.Valid V.card) := by
  have cert := solveByComponents_certificate G hr hOre solveOrd hsolveOrd
  refine ⟨?_, cert.2⟩
  constructor
  · intro hsome
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨c, cert.2.1 c hc⟩
  · intro hcol
    cases he : (solveByComponents G V r hr solveOrd).1 with
    | some _ => rfl
    | none => exact False.elim (not_equitablyColorableOn_of_obstruction G (by omega) (cert.1 he) hcol)

/-- **Complete Disconnected 3-Color Construction**: handles ANY graph with `Θ(G[V]) ≤ 6` (including
arbitrary `K_{3,3}` / `K_{1,5}` biclique components and non-3-divisible orders)! -/
def solveDisconnectedThree (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) : Option (Fin N → Fin 3) × EqualityCost :=
  solveByComponents G V 3 (by decide) (solveOrdinaryThreeEquitable G)

theorem solveDisconnectedThree_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} (hOre : HasOreOn G V 6) :
    let res := solveDisconnectedThree G V
    (res.1.isSome ↔ EquitablyColorableOn G V 3) ∧
    (∀ c, res.1 = some c → IsEquitableOn G V 3 c) ∧
    (1 ≤ V.card → res.2.Valid V.card) := by
  have hcs := componentsOf_spec G V
  refine solveByComponents_spec G (by decide) hOre (solveOrdinaryThreeEquitable G) (fun C hCm hord => ?_)
  obtain ⟨hCV, hCne, hCcl, hCconn⟩ := hcs.1 C hCm
  exact solveOrdinaryThreeEquitable_spec G ((classifyComp_spec G (by decide) hOre hCV hCne hCcl hCconn).2.2.2.2 hord)

/-- **Key Corollary for Lemma 7.7 (`lem:one`)**: If `G[V]` has `Θ ≤ 6`, no `K_4`, and EITHER no
odd-shore biclique component OR some adjacency-closed subset `C0 ⊆ V` with `C0.card % 3 ≠ 0`
(such as `K_{2,3}` of order `5`!), then `solveDisconnectedThree G V` ALWAYS returns `some c`! -/
theorem solveDisconnectedThree_succeeds_of_nonDivComp (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} (hOre : HasOreOn G V 6)
    (hK4free : ∀ Q ⊆ V, Q.card = 4 → ¬ IsCliqueIn G Q)
    (hnonRigid : (∀ B ⊆ V, ¬ IsOddShoreBicliqueOn G 3 B) ∨
      ∃ C0 ⊆ V, (∀ x ∈ C0, ∀ y ∈ V, G.Adj x y → y ∈ C0) ∧ C0.card % 3 ≠ 0) :
    ∃ c : Fin N → Fin 3, (solveDisconnectedThree G V).1 = some c ∧ IsEquitableOn G V 3 c := by
  have cert := solveByComponents_certificate G (by decide : 3 ≤ 3) hOre
    (solveOrdinaryThreeEquitable G) (fun C hCm hord => by
      obtain ⟨hCV, hCne, hCcl, hCconn⟩ := (componentsOf_spec G V).1 C hCm
      exact solveOrdinaryThreeEquitable_spec G
        ((classifyComp_spec G (by decide) hOre hCV hCne hCcl hCconn).2.2.2.2 hord))
  have hnot_rig_any : ∀ B ⊆ V, IsOddShoreBicliqueOn G 3 B → ¬ IsRigidOn G (V \ B) 3 := by
    intro B hBV hbi hrig
    rcases hnonRigid with hnoB | ⟨C0, hC0V, hC0cl, hC0ndiv⟩
    · exact hnoB B hBV hbi
    · -- Since `B` is a connected component of size `6` (saturated biclique) and `C0` is adjacency-closed with `3 ∤ C0.card`,
      -- `C0 \ B` is adjacency-closed in `V \ B` with `3 ∤ (C0 \ B).card` (since `B ⊆ C0 ∨ Disjoint B C0`, and `3 ∣ 6`!)!
      obtain ⟨A, B', hBU, hdisjAB, _, hA1, hAlt, hABsum, hbiE⟩ := hbi
      have hBc6 : B.card = 6 := by rw [hBU, Finset.card_union_of_disjoint hdisjAB, hABsum]
      have hB_or : B ⊆ C0 ∨ Disjoint B C0 := by
        by_cases hi : (B ∩ C0).Nonempty
        · left; obtain ⟨x0, hx0⟩ := hi; have ⟨hx0B, hx0C⟩ := Finset.mem_inter.mp hx0
          have hBsub : ∀ x ∈ B, x ∈ C0 := fun x hxB => by
            rw [hBU] at hx0B hxB
            rcases Finset.mem_union.mp hx0B with h0A | h0B <;> rcases Finset.mem_union.mp hxB with hA | hB
            · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
              have hbC := hC0cl x0 hx0C b (hBV (hBU ▸ Finset.mem_union_right _ hb)) (hbiE x0 h0A b hb)
              exact hC0cl b hbC x (hBV (hBU ▸ Finset.mem_union_left _ hA)) (hbiE x hA b hb).symm
            · exact hC0cl x0 hx0C x (hBV (hBU ▸ Finset.mem_union_right _ hB)) (hbiE x0 h0A x hB)
            · exact hC0cl x0 hx0C x (hBV (hBU ▸ Finset.mem_union_left _ hA)) (hbiE x hA x0 h0B).symm
            · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
              have haC := hC0cl x0 hx0C a (hBV (hBU ▸ Finset.mem_union_left _ ha)) (hbiE a ha x0 h0B).symm
              exact hC0cl a haC x (hBV (hBU ▸ Finset.mem_union_right _ hB)) (hbiE a ha x hB)
          exact hBsub
        · right; exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hi)
      set D := C0 \ B
      have hD_ndiv : D.card % 3 ≠ 0 := by
        rcases hB_or with hBC | hdisjBC
        · have hle := Finset.card_le_card hBC
          unfold D
          rw [Finset.card_sdiff_of_subset hBC, hBc6]; omega
        · have : D = C0 := Finset.sdiff_eq_self_of_disjoint hdisjBC.symm; rw [this]; exact hC0ndiv
      have hD_cl : ∀ x ∈ D, ∀ y ∈ V \ B, G.Adj x y → y ∈ D := fun x hx y hy hxy =>
        Finset.mem_sdiff.mpr ⟨hC0cl x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hxy, (Finset.mem_sdiff.mp hy).2⟩
      -- Pick a proper 3-coloring `f` of `V \ B` from `hrig`: since `3 ∤ D.card`, two colors `i, j` have UNEQUAL counts on `D`;
      -- swapping `i ↔ j` on `D` alone preserves propriety on `V \ B` and breaks equality on `V \ B`, contradicting `hrig`!
      obtain ⟨⟨f, hfprop⟩, hall_eq⟩ := hrig
      have hfeq := hall_eq f hfprop
      have hex_neq : ∃ i j : Fin 3, (colorClassOn D f i).card ≠ (colorClassOn D f j).card := by
        by_contra hall; push Not at hall
        have hsum := colorClassOn_sum D f
        rw [Finset.sum_congr rfl (fun i _ => hall i 0)] at hsum; simp at hsum; omega
      obtain ⟨i, j, hne_ij⟩ := hex_neq
      let f' : Fin N → Fin 3 := fun v => if v ∈ D then (if f v = i then j else if f v = j then i else f v) else f v
      have hf'_prop : IsProperOn G (V \ B) 3 f' := by
        intro u hu v hv huv
        by_cases huD : u ∈ D
        · have hvD : v ∈ D := hD_cl u huD v hv huv
          simp only [f', eq_true huD, eq_true hvD, ↓reduceIte]
          have hne := hfprop u hu v hv huv
          intro h
          have hswap_inj : ∀ i j a b : Fin 3,
              (if a = i then j else if a = j then i else a) =
              (if b = i then j else if b = j then i else b) → a = b := by decide
          exact hne (hswap_inj i j (f u) (f v) h)
        · have hvND : v ∉ D := fun hvD => huD (hD_cl v hvD u hu huv.symm)
          simp only [f', eq_false huD, eq_false hvND, ↓reduceIte]; exact hfprop u hu v hv huv
      have hf'_eq := hall_eq f' hf'_prop
      have hDsub : D ⊆ V \ B := Finset.sdiff_subset_sdiff hC0V (Finset.Subset.refl B)
      have hsp := class_card_sdiff (r := 3) hDsub
      have hout : ∀ col : Fin 3, colorClassOn ((V \ B) \ D) f' col = colorClassOn ((V \ B) \ D) f col := fun col => by
        unfold colorClassOn
        apply Finset.filter_congr
        intro u hu
        unfold f'
        rw [ite_eq_right (Finset.mem_sdiff.mp hu).2]
      have hin_i : colorClassOn D f' i = colorClassOn D f j := by
        ext u; simp only [colorClassOn, Finset.mem_filter, f']
        have hij : i ≠ j := fun h => hne_ij (h ▸ rfl)
        constructor
        · rintro ⟨hu, h⟩; simp only [eq_true hu, ↓reduceIte] at h
          split_ifs at h with h1 h2; exact absurd h hij.symm; exact ⟨hu, h2⟩; exact absurd h h1
        · rintro ⟨hu, h⟩; simp [hu, h, hij.symm]
      have hin_j : colorClassOn D f' j = colorClassOn D f i := by
        ext u; simp only [colorClassOn, Finset.mem_filter, f']
        have hij : i ≠ j := fun h => hne_ij (h ▸ rfl)
        constructor
        · rintro ⟨hu, h⟩; simp only [eq_true hu, ↓reduceIte] at h
          split_ifs at h with h1 h2; exact ⟨hu, h1⟩; exact absurd h hij; exact absurd h h2
        · rintro ⟨hu, h⟩; simp [hu, h]
      have h1 := hfeq.2 i j; have h2 := hf'_eq.2 i j
      rw [hsp f i, hsp f j] at h1
      rw [hsp f' i, hsp f' j, hout i, hout j, hin_i, hin_j] at h2
      omega
  cases hres : (solveDisconnectedThree G V).1 with
  | some c => exact ⟨c, rfl, cert.2.1 c hres⟩
  | none =>
    exfalso
    rcases cert.1 hres with ⟨C, hCV, hCc, hcl⟩ | ⟨B, hBV, hbi, hrig⟩
    · exact hK4free C hCV hCc hcl
    · exact hnot_rig_any B hBV hbi hrig

end BicliqueTransfer

end KKMS
