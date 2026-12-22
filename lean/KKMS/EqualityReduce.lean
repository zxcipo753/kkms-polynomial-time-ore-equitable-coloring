module

public import KKMS.PairColor
public import KKMS.StrictAlgorithm

@[expose] public section

/-!
# Equality Reductions at `Θ(G) ≤ 2r` (`Section 6`)

Formalizes Lemmas 6.3–6.4 and the Section 6 reduction-and-lift driver:
1. **Lemma 6.3 (`lem:fold`)**: At a vertex `x` of degree `2r - 2`, reduces by `r` vertices
   preserving admissibility (either deleting `x` + `r - 1` neighbors containing an adjacent pair,
   or folding independent `N(x)` into `r - 1` representatives) with a verified list-lift.
2. **Lemma 6.4 (`lem:ports`)**: Finds an `r`-clique `Q` via at most two neighborhood omissions,
   deletes `Q` and retains or adds an admissible port edge, preserving admissibility (and
   preserving `Δ ≤ r` whenever `Δ ≤ r` initially), with a verified direct list-lift.
3. **Base cases & Section 6 reduction driver (`section6Solve`)**: handles `|V| = r`, `|V| = 2r`
   (via `pairColor2r`), and strict Ore `< 2r` (via `strictNode`), and reduces any remaining
   admissible graph to a residual graph with `Δ ≤ 2r - 3` and no `r`-clique!
-/

namespace KKMS

open SimpleGraph Finset

section EqualityReduce

variable {N : ℕ}

/-! ### 1. Lemma 6.3 (`lem:fold`, Degree `2r - 2` Reduction and List-Lift) -/

/-- Pair consecutive elements of an even-length list into pairs. -/
def pairConsecutive {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairConsecutive rest
  | _ => []

lemma pairConsecutive_length {α : Type*} : ∀ l : List α, 2 * (pairConsecutive l).length ≤ l.length
  | [] => by simp [pairConsecutive]
  | [_] => by simp [pairConsecutive]
  | _ :: _ :: rest => by
    simp only [pairConsecutive, List.length_cons]
    have := pairConsecutive_length rest; omega

lemma pairConsecutive_length_even {α : Type*} : ∀ {l : List α} {k : ℕ},
    l.length = 2 * k → (pairConsecutive l).length = k
  | [], 0, _ => rfl
  | [], k + 1, h => by simp at h
  | [_], _, h => by simp at h; omega
  | _ :: _ :: rest, 0, h => by simp at h
  | _ :: _ :: rest, k + 1, h => by
    simp only [pairConsecutive, List.length_cons] at h ⊢
    exact congrArg (· + 1) (pairConsecutive_length_even (by omega))

lemma pairConsecutive_nodup_props {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup →
      let ps := pairConsecutive l
      (ps.map Prod.fst).Nodup ∧ (ps.map Prod.snd).Nodup ∧
      (∀ p ∈ ps, p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 ≠ p.2) ∧
      (∀ x ∈ ps.map Prod.fst, x ∉ ps.map Prod.snd) ∧
      (Even l.length → ∀ x ∈ l, x ∈ ps.map Prod.fst ∨ x ∈ ps.map Prod.snd)
  | [], _ => by simp [pairConsecutive]
  | [_], _ => by
    refine ⟨by simp [pairConsecutive], by simp [pairConsecutive],
      fun _ h => by simp [pairConsecutive] at h, fun _ h => by simp [pairConsecutive] at h,
      fun hev => by obtain ⟨t, ht⟩ := hev; simp at ht; omega⟩
  | a :: b :: rest, hnd => by
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hab : a ≠ b := fun h => hnd.1 (by simp [h])
    have ha_rest : a ∉ rest := fun h => hnd.1 (List.mem_cons_of_mem b h)
    have hb_rest : b ∉ rest := hnd.2.1
    obtain ⟨hnd1, hnd2, hmem, hdisj, hcov⟩ := pairConsecutive_nodup_props hnd.2.2
    have hmem1 : ∀ x ∈ (pairConsecutive rest).map Prod.fst, x ∈ rest := by
      intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hmem p hp).1
    have hmem2 : ∀ x ∈ (pairConsecutive rest).map Prod.snd, x ∈ rest := by
      intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hmem p hp).2.1
    refine ⟨List.nodup_cons.mpr ⟨fun h => ha_rest (hmem1 a h), hnd1⟩,
            List.nodup_cons.mpr ⟨fun h => hb_rest (hmem2 b h), hnd2⟩, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self, hab⟩
      · obtain ⟨h1, h2, h3⟩ := hmem p hp'
        exact ⟨List.mem_cons_of_mem a (List.mem_cons_of_mem b h1),
               List.mem_cons_of_mem a (List.mem_cons_of_mem b h2), h3⟩
    · intro x hx
      simp only [pairConsecutive, List.map_cons, List.mem_cons] at hx ⊢
      rintro (rfl | hx2)
      · rcases hx with rfl | hx1
        · exact hab rfl
        · exact hb_rest (hmem1 x hx1)
      · rcases hx with rfl | hx1
        · exact ha_rest (hmem2 x hx2)
        · exact hdisj x hx1 hx2
    · intro hev x hx
      have hev_r : Even rest.length := by
        obtain ⟨t, ht⟩ := hev; simp only [List.length_cons] at ht; exact ⟨t - 1, by omega⟩
      simp only [pairConsecutive, List.map_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | hx'
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · rcases hcov hev_r x hx' with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)

/-- Identified graph `foldGraph G ps`: merges each pair `(a, b) ∈ ps` onto representative `a`
by adding edges from `a` to neighbors of `b` outside `ps.map Prod.fst` (no loops/parallel edges). -/
def foldGraph (G : SimpleGraph (Fin N)) (ps : List (Fin N × Fin N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨
    (∃ p ∈ ps, u = p.1 ∧ v ∉ ps.map Prod.fst ∧ G.Adj p.2 v) ∨
    (∃ p ∈ ps, v = p.1 ∧ u ∉ ps.map Prod.fst ∧ G.Adj u p.2))
  symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h | ⟨p, hp, rfl, hv, hadj⟩ | ⟨p, hp, rfl, hu, hadj⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨p, hp, rfl, hv, hadj.symm⟩)
    · exact Or.inr (Or.inl ⟨p, hp, rfl, hu, hadj.symm⟩)⟩⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelFoldGraph (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ps : List (Fin N × Fin N)) : DecidableRel (foldGraph G ps).Adj := fun u v => by
  unfold foldGraph; dsimp only; infer_instance

/-- Explicit lift of a proper `r`-coloring `c'` of `(foldGraph G ps, V \ ({x} ∪ B))` back to `(G, V)`
for Case B (independent `N_V(x)`) of Lemma 6.3 (`lem:fold`). -/
def liftFold (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (x : Fin N) (ps : List (Fin N × Fin N)) (r : ℕ)
    (c' : Fin N → Fin r) : Option (Fin N → Fin r) :=
  if hlen : ps.length + 1 = r then
    let extV := V \ insert x (nbrsIn G V x)
    let L : Fin r → Finset (Fin r) := fun i =>
      if hi : i.val < ps.length then
        let (a, b) := ps[i.val]'hi
        let forbA := (nbrsIn G extV a).image c'
        let forbB := (nbrsIn G extV b).image c'
        Finset.univ \ (forbA ∩ forbB)
      else
        Finset.univ \ (ps.map (fun p => c' p.1)).toFinset
    match findDistinctReps L with
    | none => none
    | some f =>
      some fun v =>
        if v = x then f ⟨r - 1, by omega⟩
        else
          match ps.findIdx? (fun p => decide (v = p.1 ∨ v = p.2)) with
          | none => c' v
          | some idx =>
            if hi : idx < ps.length then
              let (a, b) := ps[idx]'hi
              let colA := c' a
              let colEx := f ⟨idx, by omega⟩
              let bCanTakeEx := decide (colEx ∉ (nbrsIn G extV b).image c')
              if bCanTakeEx then
                if v = a then colA else colEx
              else
                if v = a then colEx else colA
            else c' v
  else none

/-- **Lemma 6.3 (`lem:fold`, Case B: Independent `N_V(x)`)**:
Folding `N_V(x)` into `r - 1` representatives preserves admissibility, shrinks `|V|` by `r`,
and `liftFold` lifts EVERY proper `r`-coloring of `(G', V')` to `(G, V)` adding `+1` to every color class! -/
theorem foldIndep_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r) (hAdm : IsAdmissibleOn G V r)
    {x : Fin N} (hxV : x ∈ V) (hdx : degIn G V x = 2 * r - 2)
    (hind : IsIndep G (nbrsIn G V x)) :
    let ps := pairConsecutive ((nbrsIn G V x).sort (· ≤ ·))
    let Qdel := insert x (ps.map Prod.snd).toFinset
    let V' := V \ Qdel
    let G' := foldGraph G ps
    Qdel ⊆ V ∧ Qdel.card = r ∧ IsAdmissibleOn G' V' r ∧
    (∀ c' : Fin N → Fin r, IsProperOn G' V' r c' →
      ∃ c : Fin N → Fin r, liftFold G V x ps r c' = some c ∧
        IsProperOn G V r c ∧
        ∀ i : Fin r, (colorClassOn V c i).card = (colorClassOn V' c' i).card + 1) := by
  set nl := (nbrsIn G V x).sort (· ≤ ·)
  set ps := pairConsecutive nl
  set Aset := (ps.map Prod.fst).toFinset
  set Bset := (ps.map Prod.snd).toFinset
  set Qdel := insert x Bset
  set V' := V \ Qdel
  set G' := foldGraph G ps
  have hnl_len : nl.length = 2 * (r - 1) := by
    rw [Finset.length_sort]; unfold degIn at hdx; omega
  have hnl_nd : nl.Nodup := (nbrsIn G V x).sort_nodup (· ≤ ·)
  have hps_len : ps.length = r - 1 := pairConsecutive_length_even hnl_len
  obtain ⟨hnd1, hnd2, hpmem, hdisj_ab, hcov_nl⟩ := pairConsecutive_nodup_props hnl_nd
  have hmem_nl : ∀ u, u ∈ nl ↔ u ∈ nbrsIn G V x := fun u => Finset.mem_sort (· ≤ ·)
  have hA_sub_N : Aset ⊆ nbrsIn G V x := fun u hu =>
    (hmem_nl u).mp (by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu); exact (hpmem p hp).1)
  have hB_sub_N : Bset ⊆ nbrsIn G V x := fun u hu =>
    (hmem_nl u).mp (by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu); exact (hpmem p hp).2.1)
  have hN_sub_V : nbrsIn G V x ⊆ V := fun u hu => ((mem_nbrsIn G).mp hu).1
  have hx_not_N : x ∉ nbrsIn G V x := fun h => G.loopless.irrefl x ((mem_nbrsIn G).mp h).2
  have hQdel_sub : Qdel ⊆ V := Finset.insert_subset hxV (Subset.trans hB_sub_N hN_sub_V)
  have hBcard : Bset.card = r - 1 := by
    rw [List.toFinset_card_of_nodup hnd2, List.length_map, hps_len]
  have hQdel_card : Qdel.card = r := by
    rw [Finset.card_insert_of_notMem (fun h => hx_not_N (hB_sub_N h)), hBcard]; omega
  have hAB_disj : Disjoint Aset Bset := Finset.disjoint_left.mpr (fun u h1 h2 =>
    hdisj_ab u (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2))
  have hA_sub_V' : Aset ⊆ V' := fun u hu =>
    Finset.mem_sdiff.mpr ⟨hN_sub_V (hA_sub_N hu), fun hq => by
      rcases Finset.mem_insert.mp hq with rfl | hb
      · exact hx_not_N (hA_sub_N hu)
      · exact Finset.disjoint_left.mp hAB_disj hu hb⟩
  have hN_eq_AB : nbrsIn G V x = Aset ∪ Bset := by
    ext u
    simp only [Finset.mem_union, Aset, Bset, List.mem_toFinset]
    constructor
    · intro hu; exact hcov_nl ⟨r - 1, by omega⟩ u ((hmem_nl u).mpr hu)
    · rintro (h | h)
      · exact hA_sub_N (List.mem_toFinset.mpr h)
      · exact hB_sub_N (List.mem_toFinset.mpr h)
  -- Every `u ∈ nbrsIn G V x` has `degIn G V u ≤ 2`, hence at most 1 neighbor in `extV = V \ ({x} ∪ N_V(x))`!
  set extV := V \ insert x (nbrsIn G V x)
  have hV'_eq : V' = Aset ∪ extV := by
    ext u
    simp only [V', Qdel, extV, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, hN_eq_AB]
    constructor
    · rintro ⟨huV, hnot⟩
      by_cases huA : u ∈ Aset
      · exact Or.inl huA
      · exact Or.inr ⟨huV, fun h => by rcases h with rfl | h1 | h2 <;> tauto⟩
    · rintro (huA | ⟨huV, hnot⟩)
      · exact ⟨hN_sub_V (hA_sub_N huA), fun h => by
          rcases h with rfl | huB
          · exact hx_not_N (hA_sub_N huA)
          · exact Finset.disjoint_left.mp hAB_disj huA huB⟩
      · exact ⟨huV, fun h => hnot (by rcases h with rfl | huB; exact Or.inl rfl; exact Or.inr (Or.inr huB))⟩
  have hdeg_ext_le1 : ∀ u ∈ nbrsIn G V x, degIn G extV u ≤ 1 := by
    intro u hu
    have hux : G.Adj x u := ((mem_nbrsIn G).mp hu).2
    have hdu : degIn G V u ≤ 2 := by
      have := hAdm.1 x hxV u (hN_sub_V hu) hux; omega
    have hsub : insert x (nbrsIn G extV u) ⊆ nbrsIn G V u := by
      refine Finset.insert_subset ((mem_nbrsIn G).mpr ⟨hxV, hux.symm⟩) ?_
      intro w hw; rw [mem_nbrsIn] at hw ⊢; exact ⟨(Finset.mem_sdiff.mp hw.1).1, hw.2⟩
    have hx_not : x ∉ nbrsIn G extV u := fun h => (Finset.mem_sdiff.mp ((mem_nbrsIn G).mp h).1).2 (Finset.mem_insert_self x _)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx_not] at hc
    unfold degIn at hdu ⊢; omega
  -- Unique partner lookup for `a ∈ Aset`:
  have hpair_uniq : ∀ p q : Fin N × Fin N, p ∈ ps → q ∈ ps → p.1 = q.1 → p = q := by
    intro p q hp hq h1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hij : i = j := by
      have hi' : i < (ps.map Prod.fst).length := by simp [hi]
      have hj' : j < (ps.map Prod.fst).length := by simp [hj]
      have hget : (ps.map Prod.fst)[i]'hi' = (ps.map Prod.fst)[j]'hj' := by simpa using h1
      exact (List.Nodup.getElem_inj_iff hnd1).mp hget
    subst hij; rfl
  -- Degree bounds in `(G', V')`:
  -- (1) Every `a ∈ Aset` has `degIn G' V' a ≤ 2`!
  have hdeg'_A : ∀ a ∈ Aset, degIn G' V' a ≤ 2 := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hp1N : p.1 ∈ nbrsIn G V x := (hmem_nl _).mp (hpmem p hp).1
    have hp2N : p.2 ∈ nbrsIn G V x := (hmem_nl _).mp (hpmem p hp).2.1
    have hsub : nbrsIn G' V' p.1 ⊆ nbrsIn G extV p.1 ∪ nbrsIn G extV p.2 := by
      intro w hw
      obtain ⟨hwV', hne, hadj⟩ := (mem_nbrsIn G').mp hw
      have hw_notA : w ∉ Aset := by
        intro hwA
        have hwN : w ∈ nbrsIn G V x := hA_sub_N hwA
        rcases hadj with hg | ⟨q, _, _, hwNot, _⟩ | ⟨q, hq, hqw, haNot, _⟩
        · exact hind p.1 hp1N w hwN hg
        · exact hwNot (List.mem_toFinset.mp hwA)
        · exact haNot (List.mem_toFinset.mp ha)
      have hw_ext : w ∈ extV := (Finset.mem_union.mp (hV'_eq ▸ hwV')).resolve_left hw_notA
      rw [Finset.mem_union, mem_nbrsIn, mem_nbrsIn]
      rcases hadj with hg | ⟨q, hq, hqp, _, hqb⟩ | ⟨q, _, _, haNot, _⟩
      · exact Or.inl ⟨hw_ext, hg⟩
      · have hpeq : q = p := hpair_uniq q p hq hp hqp.symm
        subst hpeq; exact Or.inr ⟨hw_ext, hqb⟩
      · exact absurd (List.mem_toFinset.mp ha) haNot
    calc degIn G' V' p.1
        ≤ (nbrsIn G extV p.1 ∪ nbrsIn G extV p.2).card := Finset.card_le_card hsub
      _ ≤ degIn G extV p.1 + degIn G extV p.2 := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hdeg_ext_le1 p.1 hp1N) (hdeg_ext_le1 p.2 hp2N)
      _ = 2 := rfl
  -- (2) Every `w ∈ extV` has `degIn G' V' w ≤ degIn G V w`!
  have hdeg'_ext : ∀ w ∈ extV, degIn G' V' w ≤ degIn G V w := by
    intro w hw
    have hw_notA : w ∉ Aset := fun h =>
      (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem (hA_sub_N h))
    -- Inject `nbrsIn G' V' w` into `nbrsIn G V w`!
    let phi : Fin N → Fin N := fun u =>
      if G.Adj w u then u
      else match ps.find? (fun p => decide (u = p.1)) with
           | some p => p.2
           | none => u
    have hphi_maps : ∀ u ∈ nbrsIn G' V' w, phi u ∈ nbrsIn G V w := by
      intro u hu
      obtain ⟨huV', hne, hadj⟩ := (mem_nbrsIn G').mp hu
      dsimp only [phi]
      by_cases hwu : G.Adj w u
      · simp only [hwu, ↓reduceIte]; exact (mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp huV').1, hwu⟩
      · simp only [hwu, ↓reduceIte]
        rcases hadj with hg | ⟨p, hp, hwp, _, _⟩ | ⟨p, hp, rfl, _, hwp2⟩
        · exact absurd hg hwu
        · exact absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, hwp.symm⟩)) hw_notA
        · cases hf : ps.find? (fun q => decide (p.1 = q.1)) with
          | none =>
            have := List.find?_eq_none.mp hf p hp; simp at this
          | some q =>
            have hq : q ∈ ps := List.mem_of_find?_eq_some hf
            have hq1 : p.1 = q.1 := by simpa using List.find?_some hf
            have hqp : q = p := hpair_uniq q p hq hp hq1.symm
            subst hqp
            exact (mem_nbrsIn G).mpr ⟨hN_sub_V ((hmem_nl _).mp (hpmem q hq).2.1), hwp2⟩
    have hphi_inj : Set.InjOn phi (nbrsIn G' V' w : Set (Fin N)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 := ((mem_nbrsIn G').mp hu₁).1
      have h2 := ((mem_nbrsIn G').mp hu₂).1
      -- Helper: if `¬ G.Adj w u`, then `u = p.1` and `phi u = p.2 ∈ Bset`, while if `G.Adj w u`, `phi u = u ∈ V'` (disjoint from `Bset`!)
      have hnotB : ∀ u ∈ V', u ∉ Bset := fun u huV' huB =>
        (Finset.mem_sdiff.mp huV').2 (Finset.mem_insert_of_mem huB)
      have hcase : ∀ u ∈ nbrsIn G' V' w, ¬ G.Adj w u →
          ∃ p ∈ ps, u = p.1 ∧ phi u = p.2 ∧ p.2 ∈ Bset := by
        intro u hu hna
        obtain ⟨_, _, hg | ⟨p, hp, hwp, _, _⟩ | ⟨p, hp, rfl, _, _⟩⟩ := (mem_nbrsIn G').mp hu
        · exact absurd hg hna
        · exact absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, hwp.symm⟩)) hw_notA
        · refine ⟨p, hp, rfl, ?_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
          dsimp only [phi]; simp only [hna, ↓reduceIte]
          cases hf : ps.find? (fun q => decide (p.1 = q.1)) with
          | none => have := List.find?_eq_none.mp hf p hp; simp at this
          | some q =>
            have hq1 : p.1 = q.1 := by simpa using List.find?_some hf
            have hqp : q = p := hpair_uniq q p (List.mem_of_find?_eq_some hf) hp hq1.symm
            rw [hqp]
      by_cases hwu1 : G.Adj w u₁ <;> by_cases hwu2 : G.Adj w u₂
      · dsimp only [phi] at heq; simp only [hwu1, hwu2, ↓reduceIte] at heq; exact heq
      · obtain ⟨_, _, _, hphi2, hB2⟩ := hcase u₂ hu₂ hwu2
        have hphi1 : phi u₁ = u₁ := by simp [phi, hwu1]
        have hu1B : u₁ ∈ Bset := by rw [← hphi1, heq, hphi2]; exact hB2
        exact absurd hu1B (hnotB u₁ h1)
      · obtain ⟨_, _, _, hphi1, hB1⟩ := hcase u₁ hu₁ hwu1
        have hphi2 : phi u₂ = u₂ := by simp [phi, hwu2]
        have hu2B : u₂ ∈ Bset := by rw [← hphi2, ← heq, hphi1]; exact hB1
        exact absurd hu2B (hnotB u₂ h2)
      · obtain ⟨p₁, hp₁, rfl, hphi1, _⟩ := hcase u₁ hu₁ hwu1
        obtain ⟨p₂, hp₂, rfl, hphi2, _⟩ := hcase u₂ hu₂ hwu2
        have hp2_eq : p₁.2 = p₂.2 := hphi1.symm.trans (heq.trans hphi2)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp₁
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp₂
        have hij : i = j := by
          change (ps.map Prod.snd).Nodup at hnd2
          have hi' : i < (ps.map Prod.snd).length := by simp [hi]
          have hj' : j < (ps.map Prod.snd).length := by simp [hj]
          have hget : (ps.map Prod.snd)[i]'hi' = (ps.map Prod.snd)[j]'hj' := by
            rw [List.getElem_map, List.getElem_map]; exact hp2_eq
          exact (List.Nodup.getElem_inj_iff hnd2).mp hget
        subst hij; rfl
    exact Finset.card_le_card_of_injOn phi hphi_maps hphi_inj
  -- (3) Prove `IsAdmissibleOn G' V' r`!
  have hOre' : HasOreOn G' V' (2 * r) := by
    intro u hu v hv huv
    have hV'_deg_le : ∀ w ∈ extV, degIn G' V' w ≤ 2 * r - 2 := fun w hw =>
      le_trans (hdeg'_ext w hw) (degIn_le_two_r_sub_two_of_admissible (by omega) hAdm (Finset.mem_sdiff.mp hw).1)
    rcases Finset.mem_union.mp (hV'_eq ▸ hu) with huA | huE <;>
      rcases Finset.mem_union.mp (hV'_eq ▸ hv) with hvA | hvE
    · have := hdeg'_A u huA; have := hdeg'_A v hvA; omega
    · have := hdeg'_A u huA; have := hV'_deg_le v hvE; omega
    · have := hV'_deg_le u huE; have := hdeg'_A v hvA; omega
    · have hu_notA : u ∉ Aset := fun h => (Finset.mem_sdiff.mp huE).2 (Finset.mem_insert_of_mem (hA_sub_N h))
      have hv_notA : v ∉ Aset := fun h => (Finset.mem_sdiff.mp hvE).2 (Finset.mem_insert_of_mem (hA_sub_N h))
      have huvG : G.Adj u v := by
        rcases huv.2 with hg | ⟨p, hp, rfl, _, _⟩ | ⟨p, hp, rfl, _, _⟩
        · exact hg
        · exact absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)) hu_notA
        · exact absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)) hv_notA
      have h1 := hdeg'_ext u huE
      have h2 := hdeg'_ext v hvE
      have h3 := hAdm.1 u (Finset.mem_sdiff.mp huE).1 v (Finset.mem_sdiff.mp hvE).1 huvG
      omega
  have hG'_on_ext : ∀ u ∈ extV, ∀ v ∈ extV, G'.Adj u v → G.Adj u v := by
    intro u hu v hv huv
    have hu_notA : u ∉ Aset := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem (hA_sub_N h))
    have hv_notA : v ∉ Aset := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem (hA_sub_N h))
    rcases huv.2 with hg | ⟨p, hp, rfl, _, _⟩ | ⟨p, hp, rfl, _, _⟩
    · exact hg
    · exact absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)) hu_notA
    · exact absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)) hv_notA
  have hAdm' : IsAdmissibleOn G' V' r := by
    refine ⟨hOre', ?_, ?_⟩
    · intro Q hQV' hQc hcl
      have hQext : Q ⊆ extV := by
        intro w hwQ
        rcases Finset.mem_union.mp (hV'_eq ▸ hQV' hwQ) with hwA | hwE
        · have hdw : r ≤ degIn G' V' w := by
            have hsub : Q.erase w ⊆ nbrsIn G' V' w := fun z hz =>
              (mem_nbrsIn G').mpr ⟨hQV' (Finset.mem_of_mem_erase hz), hcl w hwQ z (Finset.mem_of_mem_erase hz) (Finset.mem_erase.mp hz).1.symm⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hwQ, hQc] at hc; exact hc
          have := hdeg'_A w hwA; omega
        · exact hwE
      exact hAdm.2.1 Q (Subset.trans hQext Finset.sdiff_subset) hQc
        (fun u hu v hv hne => hG'_on_ext u (hQext hu) v (hQext hv) (hcl u hu v hv hne))
    · intro A B hAV' hBV' hdisj hodd hA1 hAlt hsum hbi
      -- Neither shore can have size `1` because `degIn G' V' ≤ 2 * r - 2`!
      have hdeg_all : ∀ w ∈ V', degIn G' V' w ≤ 2 * r - 2 := fun w hw => by
        rcases Finset.mem_union.mp (hV'_eq ▸ hw) with hwA | hwE
        · have := hdeg'_A w hwA; omega
        · exact le_trans (hdeg'_ext w hwE)
            (degIn_le_two_r_sub_two_of_admissible (by omega) hAdm (Finset.mem_sdiff.mp hwE).1)
      have hA_ge3 : 3 ≤ A.card := by
        by_contra hlt
        have hAeq1 : A.card = 1 := by obtain ⟨t, ht⟩ := hodd; omega
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have hsub : B ⊆ nbrsIn G' V' a₀ := fun b hb => (mem_nbrsIn G').mpr ⟨hBV' hb, hbi a₀ ha₀ b hb⟩
        have hc := Finset.card_le_card hsub
        have hd := hdeg_all a₀ (hAV' ha₀)
        unfold degIn at hd; omega
      have hB_ge3 : 3 ≤ B.card := by
        by_contra hlt
        have hBeq1 : B.card = 1 := by obtain ⟨t, ht⟩ := hodd; omega
        obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        have hsub : A ⊆ nbrsIn G' V' b₀ := fun a ha => (mem_nbrsIn G').mpr ⟨hAV' ha, (hbi a ha b₀ hb₀).symm⟩
        have hc := Finset.card_le_card hsub
        have hd := hdeg_all b₀ (hBV' hb₀)
        unfold degIn at hd; omega
      have hAext : A ⊆ extV := fun a ha => by
        rcases Finset.mem_union.mp (hV'_eq ▸ hAV' ha) with haA | haE
        · have hsub : B ⊆ nbrsIn G' V' a := fun b hb => (mem_nbrsIn G').mpr ⟨hBV' hb, hbi a ha b hb⟩
          have hc := Finset.card_le_card hsub; have hd := hdeg'_A a haA; unfold degIn at hd; omega
        · exact haE
      have hBext : B ⊆ extV := fun b hb => by
        rcases Finset.mem_union.mp (hV'_eq ▸ hBV' hb) with hbA | hbE
        · have hsub : A ⊆ nbrsIn G' V' b := fun a ha => (mem_nbrsIn G').mpr ⟨hAV' ha, (hbi a ha b hb).symm⟩
          have hc := Finset.card_le_card hsub; have hd := hdeg'_A b hbA; unfold degIn at hd; omega
        · exact hbE
      exact hAdm.2.2 A B (Subset.trans hAext Finset.sdiff_subset) (Subset.trans hBext Finset.sdiff_subset)
        hdisj hodd hA1 hAlt hsum (fun a ha b hb => hG'_on_ext a (hAext ha) b (hBext hb) (hbi a ha b hb))
  -- (4) Prove `liftFold` lifts EVERY proper coloring `c'` of `(G', V')`!
  refine ⟨hQdel_sub, hQdel_card, hAdm', fun c' hprop' => ?_⟩
  unfold liftFold
  have hlen_r : ps.length + 1 = r := by omega
  rw [dite_eq_left hlen_r]
  set L : Fin r → Finset (Fin r) := fun i =>
    if hi : i.val < ps.length then
      let (a, b) := ps[i.val]'hi
      let forbA := (nbrsIn G extV a).image c'
      let forbB := (nbrsIn G extV b).image c'
      Finset.univ \ (forbA ∩ forbB)
    else
      Finset.univ \ (ps.map (fun p => c' p.1)).toFinset
  -- Key properties of `L`:
  have hL_pair_card : ∀ (i : Fin r) (hi : i.val < ps.length),
      r - 1 ≤ (L i).card ∧ c' (ps[i.val]'hi).1 ∈ L i := by
    intro i hi
    set p := ps[i.val]'hi
    have hp : p ∈ ps := List.getElem_mem _
    have hp1N : p.1 ∈ nbrsIn G V x := (hmem_nl _).mp (hpmem p hp).1
    have hp2N : p.2 ∈ nbrsIn G V x := (hmem_nl _).mp (hpmem p hp).2.1
    have hL_eq : L i = Finset.univ \ ((nbrsIn G extV p.1).image c' ∩ (nbrsIn G extV p.2).image c') := by
      simp [L, hi, p]
    rw [hL_eq]
    have hcap_le1 : ((nbrsIn G extV p.1).image c' ∩ (nbrsIn G extV p.2).image c').card ≤ 1 :=
      le_trans (Finset.card_le_card Finset.inter_subset_left)
        (le_trans Finset.card_image_le (hdeg_ext_le1 p.1 hp1N))
    have hcard : r - 1 ≤ (Finset.univ \ ((nbrsIn G extV p.1).image c' ∩ (nbrsIn G extV p.2).image c')).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hnot_forb : c' p.1 ∉ (nbrsIn G extV p.1).image c' ∩ (nbrsIn G extV p.2).image c' := by
      intro hmem
      obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmem).1
      have ⟨hwE, hp1w⟩ := (mem_nbrsIn G).mp hw
      have hp1V' : p.1 ∈ V' := hA_sub_V' (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      have hwV' : w ∈ V' := hV'_eq ▸ Finset.mem_union_right _ hwE
      exact hprop' p.1 hp1V' w hwV' ⟨G.ne_of_adj hp1w, Or.inl hp1w⟩ hcw.symm
    exact ⟨hcard, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_forb⟩⟩
  have hL_x_pos : 1 ≤ (L ⟨r - 1, by omega⟩).card := by
    have hnot : ¬ (r - 1 < ps.length) := by omega
    have hLx : L ⟨r - 1, by omega⟩ = Finset.univ \ (ps.map (fun p => c' p.1)).toFinset := by
      simp [L, hnot]
    rw [hLx, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : (ps.map (fun p => c' p.1)).toFinset.card ≤ ps.length :=
      le_trans (List.toFinset_card_le _) (by simp)
    omega
  -- Verify Hall's condition for `L`!
  have hHall : SatisfiesHall L := by
    intro S
    by_cases hS0 : S.card = 0
    · omega
    · by_cases hS1 : S.card = 1
      · obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hpos : 1 ≤ (L i).card := by
          by_cases hi : i.val < ps.length
          · have := (hL_pair_card i hi).1; omega
          · have heq : i = ⟨r - 1, by omega⟩ := Fin.ext (by have := i.isLt; simp; omega)
            rw [heq]; exact hL_x_pos
        exact le_trans (by omega) (le_trans hpos (Finset.card_le_card (Finset.subset_biUnion_of_mem L hiS)))
      · by_cases hSr : S.card < r
        · -- `2 ≤ S.card ≤ r - 1`: `S` contains some pair index `i` with `i.val < ps.length`!
          have hex : ∃ i ∈ S, i.val < ps.length := by
            by_contra hno; push Not at hno
            have hsub : S ⊆ {⟨r - 1, by omega⟩} := fun i hi =>
              Finset.mem_singleton.mpr (Fin.ext (by have := hno i hi; have := i.isLt; simp; omega))
            have := Finset.card_le_card hsub; simp at this; omega
          obtain ⟨i, hiS, hi⟩ := hex
          exact le_trans (by omega) (le_trans (hL_pair_card i hi).1
            (Finset.card_le_card (Finset.subset_biUnion_of_mem L hiS)))
        · -- `S.card = r`, so `S = Finset.univ`!
          have hSu : S = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simp; omega)
          subst hSu
          have hbi_univ : (Finset.univ : Finset (Fin r)).biUnion L = Finset.univ := by
            ext col
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
            by_cases hex : ∃ (i : Fin r), i.val < ps.length ∧ col ∈ L i
            · obtain ⟨i, _, hcol⟩ := hex; exact ⟨i, hcol⟩
            · -- `col ∉ L i` for every pair `i`, so `col ≠ c' p.1` for every `p ∈ ps`, hence `col ∈ L ⟨r-1, _⟩`!
              refine ⟨⟨r - 1, by omega⟩, ?_⟩
              have hnot : ¬ (r - 1 < ps.length) := by omega
              simp only [L, hnot, ↓reduceDIte, Finset.mem_sdiff, Finset.mem_univ, true_and,
                List.mem_toFinset, List.mem_map]
              rintro ⟨p, hp, rfl⟩
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
              exact hex ⟨⟨idx, by omega⟩, hidx, (hL_pair_card ⟨idx, by omega⟩ hidx).2⟩
          rw [hbi_univ]
  obtain ⟨f, hfind, hfinj, hfmem⟩ := (findDistinctReps_spec L).2 hHall
  dsimp only
  rw [hfind]
  set c : Fin N → Fin r := fun v =>
    if v = x then f ⟨r - 1, by omega⟩
    else
      match ps.findIdx? (fun p => decide (v = p.1 ∨ v = p.2)) with
      | none => c' v
      | some idx =>
        if hi : idx < ps.length then
          let (a, b) := ps[idx]'hi
          let colA := c' a
          let colEx := f ⟨idx, by omega⟩
          let bCanTakeEx := decide (colEx ∉ (nbrsIn G extV b).image c')
          if bCanTakeEx then
            if v = a then colA else colEx
          else
            if v = a then colEx else colA
        else c' v
  -- Exact evaluation of `c` on `x`, on `extV`, and on each pair `ps[idx] = (a, b)`!
  have hc_x : c x = f ⟨r - 1, by omega⟩ := by simp [c]
  have hidx_ext : ∀ w ∈ extV, ps.findIdx? (fun p => decide (w = p.1 ∨ w = p.2)) = none := by
    intro w hw
    rw [List.findIdx?_eq_none_iff]
    intro p hp
    simp only [decide_eq_false_iff_not, not_or]
    have hwNotN : w ∉ nbrsIn G V x := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h)
    exact ⟨fun h => hwNotN (h ▸ (hmem_nl _).mp (hpmem p hp).1),
           fun h => hwNotN (h ▸ (hmem_nl _).mp (hpmem p hp).2.1)⟩
  have hc_ext : ∀ w ∈ extV, c w = c' w := by
    intro w hw
    have hwx : w ≠ x := fun h => by
      subst h; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_self _ _)
    simp only [c, hwx, ↓reduceIte, hidx_ext w hw]
  have hidx_pair : ∀ (idx : ℕ) (hi : idx < ps.length) (v : Fin N),
      (v = (ps[idx]'hi).1 ∨ v = (ps[idx]'hi).2) →
      ps.findIdx? (fun p => decide (v = p.1 ∨ v = p.2)) = some idx := by
    intro idx hi v hv
    have hex : ∃ p ∈ ps, decide (v = p.1 ∨ v = p.2) = true :=
      ⟨ps[idx]'hi, List.getElem_mem _, decide_eq_true hv⟩
    cases hf : ps.findIdx? (fun p => decide (v = p.1 ∨ v = p.2)) with
    | none =>
      obtain ⟨p, hp, hpt⟩ := hex
      have := List.findIdx?_eq_none_iff.mp hf p hp
      rw [hpt] at this; simp at this
    | some j =>
      have hj : j < ps.length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
      have hvj : v = (ps[j]'hj).1 ∨ v = (ps[j]'hj).2 := by
        have h1 := List.findIdx?_eq_some_iff_getElem.mp hf
        simpa using h1.2.1
      have hji : j = idx := by
        rcases hv with rfl | rfl <;> rcases hvj with h | h
        · change (ps.map Prod.fst).Nodup at hnd1
          have hj' : j < (ps.map Prod.fst).length := by simp [hj]
          have hi' : idx < (ps.map Prod.fst).length := by simp [hi]
          have hget : (ps.map Prod.fst)[j]'hj' = (ps.map Prod.fst)[idx]'hi' := by
            rw [List.getElem_map, List.getElem_map]; exact h.symm
          exact (List.Nodup.getElem_inj_iff hnd1).mp hget
        · exact absurd (List.mem_map.mpr ⟨ps[j]'hj, List.getElem_mem _, h.symm⟩)
            (hdisj_ab _ (List.mem_map.mpr ⟨ps[idx]'hi, List.getElem_mem _, rfl⟩))
        · exact absurd (List.mem_map.mpr ⟨ps[idx]'hi, List.getElem_mem _, rfl⟩)
            (hdisj_ab _ (List.mem_map.mpr ⟨ps[j]'hj, List.getElem_mem _, h.symm⟩))
        · change (ps.map Prod.snd).Nodup at hnd2
          have hj' : j < (ps.map Prod.snd).length := by simp [hj]
          have hi' : idx < (ps.map Prod.snd).length := by simp [hi]
          have hget : (ps.map Prod.snd)[j]'hj' = (ps.map Prod.snd)[idx]'hi' := by
            rw [List.getElem_map, List.getElem_map]; exact h.symm
          exact (List.Nodup.getElem_inj_iff hnd2).mp hget
      rw [hji]
  have hpair_colors : ∀ (idx : ℕ) (hi : idx < ps.length),
      let (a, b) := ps[idx]'hi
      ((c a = c' a ∧ c b = f ⟨idx, by omega⟩) ∨ (c a = f ⟨idx, by omega⟩ ∧ c b = c' a)) ∧
      (∀ w ∈ nbrsIn G extV a, c' w ≠ c a) ∧
      (∀ w ∈ nbrsIn G extV b, c' w ≠ c b) := by
    intro idx hi
    set a := (ps[idx]'hi).1; set b := (ps[idx]'hi).2
    have hp : (a, b) ∈ ps := List.getElem_mem _
    have hax : a ≠ x := fun h => hx_not_N (h ▸ (hmem_nl _).mp (hpmem _ hp).1)
    have hbx : b ≠ x := fun h => hx_not_N (h ▸ (hmem_nl _).mp (hpmem _ hp).2.1)
    have hab : a ≠ b := (hpmem _ hp).2.2
    have hw_in_V' : ∀ w ∈ extV, w ∈ V \ insert x (ps.map Prod.snd).toFinset := fun w hwE =>
      show w ∈ V' from hV'_eq.symm ▸ Finset.mem_union_right _ hwE
    have hca_safe : ∀ w ∈ nbrsIn G extV a, c' w ≠ c' a := by
      intro w hw heq
      have ⟨hwE, haw⟩ := (mem_nbrsIn G).mp hw
      exact hprop' a (hA_sub_V' (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b), hp, rfl⟩)))
        w (hw_in_V' w hwE) ⟨G.ne_of_adj haw, Or.inl haw⟩ heq.symm
    have hcb_safe : ∀ w ∈ nbrsIn G extV b, c' w ≠ c' a := by
      intro w hw heq
      have ⟨hwE, hbw⟩ := (mem_nbrsIn G).mp hw
      have hw_notA : w ∉ ps.map Prod.fst := fun hm =>
        (Finset.mem_sdiff.mp hwE).2 (Finset.mem_insert_of_mem (hA_sub_N (List.mem_toFinset.mpr hm)))
      have haw_ne : a ≠ w := fun h => hw_notA (h ▸ List.mem_map.mpr ⟨(a, b), hp, rfl⟩)
      exact hprop' a (hA_sub_V' (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b), hp, rfl⟩)))
        w (hw_in_V' w hwE) ⟨haw_ne, Or.inr (Or.inl ⟨(a, b), hp, rfl, hw_notA, hbw⟩)⟩ heq.symm
    have hfi := hfmem ⟨idx, by omega⟩
    simp only [L, hi, ↓reduceDIte, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter] at hfi
    have ha_idx := hidx_pair idx hi a (Or.inl rfl)
    have hb_idx := hidx_pair idx hi b (Or.inr rfl)
    have hpair_eta : ps[idx]'hi = (a, b) := rfl
    by_cases hcan : f ⟨idx, by omega⟩ ∉ (nbrsIn G extV b).image c'
    · have htrue : decide (f ⟨idx, by omega⟩ ∉ (nbrsIn G extV b).image c') = true := decide_eq_true hcan
      have hca : c a = c' a := by
        change (if a = x then _ else _) = _
        simp only [eq_false hax, ↓reduceIte, ha_idx, dite_eq_left hi, hpair_eta, htrue]
      have hcb : c b = f ⟨idx, by omega⟩ := by
        change (if b = x then _ else _) = _
        simp only [eq_false hbx, ↓reduceIte, hb_idx, dite_eq_left hi, hpair_eta, htrue, eq_false (Ne.symm hab)]
      refine ⟨Or.inl ⟨hca, hcb⟩, ?_, ?_⟩
      · intro w hw; change c' w ≠ c a; rw [hca]; exact hca_safe w hw
      · intro w hw heq; change c' w = c b at heq; rw [hcb] at heq
        exact hcan (Finset.mem_image.mpr ⟨w, hw, heq⟩)
    · have ha_can : f ⟨idx, by omega⟩ ∉ (nbrsIn G extV a).image c' := fun h => hfi ⟨h, not_not.mp hcan⟩
      have hfalse : decide (f ⟨idx, by omega⟩ ∉ (nbrsIn G extV b).image c') = false := decide_eq_false hcan
      have hca : c a = f ⟨idx, by omega⟩ := by
        change (if a = x then _ else _) = _
        simp only [eq_false hax, ↓reduceIte, ha_idx, dite_eq_left hi, hpair_eta, hfalse, Bool.false_eq_true]
      have hcb : c b = c' a := by
        change (if b = x then _ else _) = _
        simp only [eq_false hbx, ↓reduceIte, hb_idx, dite_eq_left hi, hpair_eta, hfalse, Bool.false_eq_true, eq_false (Ne.symm hab)]
      refine ⟨Or.inr ⟨hca, hcb⟩, ?_, ?_⟩
      · intro w hw heq; change c' w = c a at heq; rw [hca] at heq
        exact ha_can (Finset.mem_image.mpr ⟨w, hw, heq⟩)
      · intro w hw; change c' w ≠ c b; rw [hcb]; exact hcb_safe w hw
  -- Check `c x` differs from `c u` for every `u ∈ nbrsIn G V x`!
  have hcx_diff : ∀ u ∈ nbrsIn G V x, c x ≠ c u := by
    intro u hu
    have hux_mem : u ∈ Aset ∪ Bset := hN_eq_AB ▸ hu
    obtain ⟨p, hp, hup⟩ : ∃ p ∈ ps, u = p.1 ∨ u = p.2 := by
      rcases Finset.mem_union.mp hux_mem with hA | hB
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA); exact ⟨p, hp, Or.inl rfl⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB); exact ⟨p, hp, Or.inr rfl⟩
    obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hpc := (hpair_colors idx hi).1
    have hfx_notA : f ⟨r - 1, by omega⟩ ≠ c' (ps[idx]'hi).1 := by
      have hfx := hfmem ⟨r - 1, by omega⟩
      have hnot : ¬ (r - 1 < ps.length) := by omega
      simp only [L, hnot, ↓reduceDIte, Finset.mem_sdiff, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_map] at hfx
      intro heq; exact hfx ⟨ps[idx]'hi, List.getElem_mem _, heq.symm⟩
    have hfx_notF : f ⟨r - 1, by omega⟩ ≠ f ⟨idx, by omega⟩ := fun heq => by
      have := congrArg Fin.val (hfinj heq); dsimp at this; omega
    rw [hc_x]
    rcases hup with rfl | rfl
    · rcases hpc with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp only [List.get_eq_getElem] at h1; rw [h1]; exact hfx_notA
      · simp only [List.get_eq_getElem] at h1; rw [h1]; exact hfx_notF
    · rcases hpc with ⟨_, h2⟩ | ⟨_, h2⟩
      · simp only [List.get_eq_getElem] at h2; rw [h2]; exact hfx_notF
      · simp only [List.get_eq_getElem] at h2; rw [h2]; exact hfx_notA
  -- Properness on `V`!
  have hprop_V : IsProperOn G V r c := by
    intro u hu v hv huv
    have hpart : ∀ w ∈ V, w = x ∨ w ∈ nbrsIn G V x ∨ w ∈ extV := fun w hw => by
      by_cases h1 : w = x
      · exact Or.inl h1
      · by_cases h2 : w ∈ nbrsIn G V x
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hw, by simp [h1, h2]⟩))
    rcases hpart u hu with rfl | huN | huE <;> rcases hpart v hv with rfl | hvN | hvE
    · exact absurd huv (G.loopless.irrefl _)
    · exact hcx_diff v hvN
    · exact absurd ((mem_nbrsIn G).mpr ⟨hv, huv⟩) (fun h => (Finset.mem_sdiff.mp hvE).2 (Finset.mem_insert_of_mem h))
    · exact (hcx_diff u huN).symm
    · exact absurd huv (hind u huN v hvN)
    · -- `u ∈ N_V(x)`, `v ∈ extV`!
      obtain ⟨p, hp, hup⟩ : ∃ p ∈ ps, u = p.1 ∨ u = p.2 := by
        rcases Finset.mem_union.mp (hN_eq_AB ▸ huN) with hA | hB
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA); exact ⟨p, hp, Or.inl rfl⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB); exact ⟨p, hp, Or.inr rfl⟩
      obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [hc_ext v hvE]
      rcases hup with rfl | rfl
      · exact ((hpair_colors idx hi).2.1 v ((mem_nbrsIn G).mpr ⟨hvE, huv⟩)).symm
      · exact ((hpair_colors idx hi).2.2 v ((mem_nbrsIn G).mpr ⟨hvE, huv⟩)).symm
    · exact absurd ((mem_nbrsIn G).mpr ⟨hu, huv.symm⟩) (fun h => (Finset.mem_sdiff.mp huE).2 (Finset.mem_insert_of_mem h))
    · obtain ⟨p, hp, hvp⟩ : ∃ p ∈ ps, v = p.1 ∨ v = p.2 := by
        rcases Finset.mem_union.mp (hN_eq_AB ▸ hvN) with hA | hB
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA); exact ⟨p, hp, Or.inl rfl⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB); exact ⟨p, hp, Or.inr rfl⟩
      obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      rw [hc_ext u huE]
      rcases hvp with rfl | rfl
      · exact (hpair_colors idx hi).2.1 u ((mem_nbrsIn G).mpr ⟨huE, huv.symm⟩)
      · exact (hpair_colors idx hi).2.2 u ((mem_nbrsIn G).mpr ⟨huE, huv.symm⟩)
    · rw [hc_ext u huE, hc_ext v hvE]
      exact hprop' u (show u ∈ V' from hV'_eq.symm ▸ Finset.mem_union_right _ huE)
        v (show v ∈ V' from hV'_eq.symm ▸ Finset.mem_union_right _ hvE)
        ⟨G.ne_of_adj huv, Or.inl huv⟩
  -- Color class counts: `(colorClassOn V c col).card = (colorClassOn V' c' col).card + 1`!
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  have hcounts : ∀ col : Fin r, (colorClassOn V c col).card = (colorClassOn V' c' col).card + 1 := by
    intro col
    -- Split `V = extV ⊔ {x} ⊔ (Aset ∪ Bset)` and `V' = extV ⊔ Aset`!
    have hdisj_EA : Disjoint extV Aset := Finset.disjoint_left.mpr (fun w hE hA =>
      (Finset.mem_sdiff.mp hE).2 (Finset.mem_insert_of_mem (hA_sub_N hA)))
    have hV'_cc : (colorClassOn V' c' col).card =
        (colorClassOn extV c' col).card + (colorClassOn Aset c' col).card := by
      unfold colorClassOn
      rw [hV'_eq, Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_EA.symm)]
      omega
    have hV_eq3 : V = extV ∪ insert x (Aset ∪ Bset) := by
      ext w
      simp only [extV, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, hN_eq_AB]
      constructor
      · intro hw
        by_cases h1 : w = x ∨ w ∈ Aset ∨ w ∈ Bset
        · exact Or.inr h1
        · exact Or.inl ⟨hw, h1⟩
      · rintro (⟨hw, _⟩ | rfl | hA | hB)
        · exact hw
        · exact hxV
        · exact hN_sub_V (hA_sub_N hA)
        · exact hN_sub_V (hB_sub_N hB)
    have hdisj_E_xN : Disjoint extV (insert x (Aset ∪ Bset)) := Finset.disjoint_left.mpr (fun w hE hxN => by
      have := (Finset.mem_sdiff.mp hE).2; rw [hN_eq_AB] at this; exact this hxN)
    have hV_cc : (colorClassOn V c col).card =
        (colorClassOn extV c col).card + (if c x = col then 1 else 0) +
        (colorClassOn (Aset ∪ Bset) c col).card := by
      unfold colorClassOn
      rw [hV_eq3, Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_E_xN)]
      have hxNotAB : x ∉ Aset ∪ Bset := hN_eq_AB ▸ hx_not_N
      rw [Finset.filter_insert]
      split_ifs with hcx
      · rw [Finset.card_insert_of_notMem (fun h => hxNotAB (Finset.mem_filter.mp h).1)]; omega
      · omega
    have hExt_eq : colorClassOn extV c col = colorClassOn extV c' col := by
      ext w; simp only [colorClassOn, Finset.mem_filter]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, (hc_ext w hw).symm.trans h⟩, fun ⟨hw, h⟩ => ⟨hw, (hc_ext w hw).trans h⟩⟩
    -- Count on `Aset ∪ Bset` vs `Aset`: each pair `ps[idx] = (a, b)` contributes `{c' a, f idx}` to `c` vs `{c' a}` to `c'`!
    have hAB_vs_A : (colorClassOn (Aset ∪ Bset) c col).card =
        (colorClassOn Aset c' col).card +
        ((List.finRange ps.length).filter (fun j => decide (f ⟨j.val, by omega⟩ = col))).length := by
      -- Map `Fin ps.length` bijectively to `Aset` (via `p.1`) and count pairs!
      have hA_cnt : (colorClassOn Aset c' col).card =
          ∑ j : Fin ps.length, if c' (ps[j.val]'j.isLt).1 = col then 1 else 0 := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun a ha => ⟨ps.findIdx (fun p => decide (a = p.1)), ?_⟩) ?_ ?_ ?_
        · have haA : a ∈ ps.map Prod.fst := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp haA
          exact List.findIdx_lt_length.mpr ⟨p, hp, by simp⟩
        · intro a ha
          have haA : a ∈ ps.map Prod.fst := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
          have hca : c' a = col := (Finset.mem_filter.mp ha).2
          have hex : ∃ p ∈ ps, decide (a = p.1) = true := by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp haA; exact ⟨p, hp, by simp⟩
          have hget : a = (ps[ps.findIdx (fun p => decide (a = p.1))]'(List.findIdx_lt_length.mpr hex)).1 := by
            simpa using List.findIdx_getElem (p := fun p => decide (a = p.1)) (xs := ps) (w := List.findIdx_lt_length.mpr hex)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hget]; exact hca
        · intro a₁ ha₁ a₂ ha₂ hfin
          have hlt1 : ps.findIdx (fun p => decide (a₁ = p.1)) < ps.length := by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp ha₁).1)
            exact List.findIdx_lt_length.mpr ⟨p, hp, by simp⟩
          have hlt2 : ps.findIdx (fun p => decide (a₂ = p.1)) < ps.length := by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp ha₂).1)
            exact List.findIdx_lt_length.mpr ⟨p, hp, by simp⟩
          have h1 : a₁ = (ps[ps.findIdx (fun p => decide (a₁ = p.1))]'hlt1).1 := by
            simpa using List.findIdx_getElem (p := fun p => decide (a₁ = p.1)) (xs := ps) (w := hlt1)
          have h2 : a₂ = (ps[ps.findIdx (fun p => decide (a₂ = p.1))]'hlt2).1 := by
            simpa using List.findIdx_getElem (p := fun p => decide (a₂ = p.1)) (xs := ps) (w := hlt2)
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          rw [h1, h2]; simp [hval]
        · intro j hj
          have hcj : c' (ps[j.val]'j.isLt).1 = col := (Finset.mem_filter.mp hj).2
          set a := (ps[j.val]'j.isLt).1
          have haA : a ∈ Aset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨ps[j.val]'j.isLt, List.getElem_mem _, rfl⟩)
          refine ⟨a, Finset.mem_filter.mpr ⟨haA, hcj⟩, Fin.ext ?_⟩
          dsimp only
          have hlt := (List.findIdx_lt_length (p := fun p => decide (a = p.1))).mpr
            ⟨ps[j.val]'j.isLt, List.getElem_mem _, by simp [a]⟩
          have hget : a = (ps[ps.findIdx (fun p => decide (a = p.1))]'hlt).1 := by
            simpa using List.findIdx_getElem (p := fun p => decide (a = p.1)) (xs := ps) (w := hlt)
          change (ps.map Prod.fst).Nodup at hnd1
          have h1 : (ps.map Prod.fst)[ps.findIdx (fun p => decide (a = p.1))]'(by simp [hlt]) =
                    (ps.map Prod.fst)[j.val]'(by simp [j.isLt]) := by
            rw [List.getElem_map, List.getElem_map]; exact hget.symm
          exact (List.Nodup.getElem_inj_iff hnd1).mp h1
      have hAB_cnt : (colorClassOn (Aset ∪ Bset) c col).card =
          ∑ j : Fin ps.length, ((if c (ps[j.val]'j.isLt).1 = col then 1 else 0) +
                                (if c (ps[j.val]'j.isLt).2 = col then 1 else 0)) := by
        have hun : Aset ∪ Bset = (Finset.univ : Finset (Fin ps.length)).biUnion
            (fun j => {(ps[j.val]'j.isLt).1, (ps[j.val]'j.isLt).2}) := by
          ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Aset, Bset, List.mem_toFinset, List.mem_map]
          constructor
          · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp; exact ⟨⟨j, hj⟩, Or.inl rfl⟩
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp; exact ⟨⟨j, hj⟩, Or.inr rfl⟩
          · rintro ⟨j, rfl | rfl⟩
            · exact Or.inl ⟨ps[j.val]'j.isLt, List.getElem_mem _, rfl⟩
            · exact Or.inr ⟨ps[j.val]'j.isLt, List.getElem_mem _, rfl⟩
        have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin ps.length)) : Set (Fin ps.length))
            (fun j : Fin ps.length => ({(ps[j.val]'j.isLt).1, (ps[j.val]'j.isLt).2} : Finset (Fin N))) := by
          intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro z h1 h2
          have e1 := hidx_pair j₁.val j₁.isLt z (by simpa using h1)
          have e2 := hidx_pair j₂.val j₂.isLt z (by simpa using h2)
          exact hne (Fin.ext (Option.some.inj (e1.symm.trans e2)))
        unfold colorClassOn
        rw [hun, Finset.filter_biUnion, Finset.card_biUnion (fun j₁ h1 j₂ h2 hne =>
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hpw h1 h2 hne))]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hne_pair : (ps[j.val]'j.isLt).1 ≠ (ps[j.val]'j.isLt).2 := (hpmem _ (List.getElem_mem _)).2.2
        rw [Finset.filter_insert, Finset.filter_singleton]
        split_ifs <;> simp [hne_pair]
      have hF_cnt : ((List.finRange ps.length).filter (fun j => decide (f ⟨j.val, by omega⟩ = col))).length =
          ∑ j : Fin ps.length, if f ⟨j.val, by omega⟩ = col then 1 else 0 := by
        rw [← Finset.card_filter]
        have hnd_fr : (List.finRange ps.length).Nodup := List.nodup_finRange ps.length
        rw [← List.toFinset_card_of_nodup (hnd_fr.filter _)]
        congr 1; ext j; simp
      rw [hAB_cnt, hA_cnt, hF_cnt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hpcj := (hpair_colors j.val j.isLt).1
      rcases hpcj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.get_eq_getElem] at h1 h2; rw [h1, h2]
      · simp only [List.get_eq_getElem] at h1 h2; rw [h1, h2, add_comm]
    -- Finally, since `f : Fin r → Fin r` is a bijection, `col` occurs EXACTLY ONCE among `f 0, ..., f (r - 1)`!
    have huniq_f : (if c x = col then 1 else 0) +
        ((List.finRange ps.length).filter (fun j => decide (f ⟨j.val, by omega⟩ = col))).length = 1 := by
      obtain ⟨k, hfk⟩ := hfsurj col
      rw [hc_x]
      have hF_cnt : ((List.finRange ps.length).filter (fun j => decide (f ⟨j.val, by omega⟩ = col))).length =
          ∑ j : Fin ps.length, if f ⟨j.val, by omega⟩ = col then 1 else 0 := by
        rw [← Finset.card_filter]
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange ps.length).filter _)]
        congr 1; ext j; simp
      rw [hF_cnt]
      by_cases hk_lt : k.val < ps.length
      · have hne_x : f ⟨r - 1, by omega⟩ ≠ col := fun h => by
          have := congrArg Fin.val (hfinj (h.trans hfk.symm)); dsimp at this; omega
        simp only [hne_x, ↓reduceIte, zero_add]
        have hsum1 : ∑ j : Fin ps.length, (if f ⟨j.val, by omega⟩ = col then 1 else 0) =
            ∑ j : Fin ps.length, (if j = ⟨k.val, hk_lt⟩ then 1 else 0) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hjk : j = ⟨k.val, hk_lt⟩
          · subst hjk; simp [hfk]
          · have hne : f ⟨j.val, by omega⟩ ≠ col := fun h => hjk (Fin.ext (by
              have := congrArg Fin.val (hfinj (h.trans hfk.symm)); simpa using this))
            simp [hjk, hne]
        rw [hsum1]; simp
      · have hk_eq : k = ⟨r - 1, by omega⟩ := Fin.ext (by have := k.isLt; simp; omega)
        rw [hk_eq] at hfk
        simp only [hfk, ↓reduceIte]
        have hsum0 : ∑ j : Fin ps.length, (if f ⟨j.val, by omega⟩ = col then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          have hne : f ⟨j.val, by omega⟩ ≠ col := fun h => by
            have := congrArg Fin.val (hfinj (h.trans hfk.symm)); dsimp at this; omega
          simp [hne]
        rw [hsum0]
    rw [hV_cc, hExt_eq, hAB_vs_A, hV'_cc]
    have hrearr : (colorClassOn extV c' col).card + (if c x = col then 1 else 0) +
        ((colorClassOn Aset c' col).card +
          ((List.finRange ps.length).filter (fun j => decide (f ⟨j.val, by omega⟩ = col))).length) =
        ((colorClassOn extV c' col).card + (colorClassOn Aset c' col).card) +
        ((if c x = col then 1 else 0) +
          ((List.finRange ps.length).filter (fun j => decide (f ⟨j.val, by omega⟩ = col))).length) := by ring
    rw [hrearr, huniq_f]
  exact ⟨c, rfl, hprop_V, hcounts⟩

/-! ### 4. Lemma 6.4 (`lem:ports`, `r`-Clique Search, Port Edge & Direct List-Lift) -/

instance instDecidableIsCliqueIn (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Q : Finset (Fin N)) : Decidable (IsCliqueIn G Q) :=
  inferInstanceAs (Decidable (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v))

/-- Test neighborhoods with at most 2 omissions to find an `r`-clique in `G[V]` (`lem:ports`). -/
def findRClique (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) : Option (Finset (Fin N)) :=
  (V.sort (· ≤ ·)).findSome? fun v =>
    let nbrs := nbrsIn G V v
    let d := nbrs.card
    if d = r - 1 then
      let Q := insert v nbrs
      if decide (IsCliqueIn G Q) then some Q else none
    else if d = r then
      (nbrs.sort (· ≤ ·)).findSome? fun w =>
        let Q := insert v (nbrs.erase w)
        if decide (IsCliqueIn G Q) then some Q else none
    else if d = r + 1 then
      let nl := nbrs.sort (· ≤ ·)
      nl.findSome? fun w₁ =>
        nl.findSome? fun w₂ =>
          if w₁ < w₂ then
            let Q := insert v ((nbrs.erase w₁).erase w₂)
            if decide (IsCliqueIn G Q) then some Q else none
          else none
    else none

/-- Soundness + completeness of `findRClique` under `HasOreOn G V (2 * r)` (`r ≥ 2`). -/
lemma findRClique_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 2 ≤ r) (hOre : HasOreOn G V (2 * r)) :
    (∀ Q, findRClique G V r = some Q → Q ⊆ V ∧ Q.card = r ∧ IsCliqueIn G Q) ∧
    ((∃ Q ⊆ V, Q.card = r ∧ IsCliqueIn G Q) → (findRClique G V r).isSome) := by
  constructor
  · intro Q hfind
    unfold findRClique at hfind
    obtain ⟨v, hv_mem, hv_some⟩ := List.exists_of_findSome?_eq_some hfind
    have hvV : v ∈ V := (Finset.mem_sort (· ≤ ·)).mp hv_mem
    set nbrs := nbrsIn G V v
    have hnbrsV : nbrs ⊆ V := fun w hw => ((mem_nbrsIn G).mp hw).1
    have hvNotN : v ∉ nbrs := fun h => G.loopless.irrefl v ((mem_nbrsIn G).mp h).2
    dsimp only at hv_some
    by_cases hd1 : nbrs.card = r - 1
    · simp only [eq_true hd1, ↓reduceIte] at hv_some
      by_cases hcl : IsCliqueIn G (insert v nbrs)
      · simp only [decide_eq_true hcl, ↓reduceIte, Option.some.injEq] at hv_some; subst hv_some
        exact ⟨Finset.insert_subset hvV hnbrsV,
                by rw [Finset.card_insert_of_notMem hvNotN, hd1]; omega, hcl⟩
      · simp only [decide_eq_false hcl, Bool.false_eq_true, ↓reduceIte] at hv_some; cases hv_some
    · simp only [eq_false hd1, ↓reduceIte] at hv_some
      by_cases hd2 : nbrs.card = r
      · simp only [eq_true hd2, ↓reduceIte] at hv_some
        obtain ⟨w, hw_mem, hw_some⟩ := List.exists_of_findSome?_eq_some hv_some
        have hwN : w ∈ nbrs := (Finset.mem_sort (· ≤ ·)).mp hw_mem
        by_cases hcl : IsCliqueIn G (insert v (nbrs.erase w))
        · simp only [decide_eq_true hcl, ↓reduceIte, Option.some.injEq] at hw_some; subst hw_some
          exact ⟨Finset.insert_subset hvV (Subset.trans (Finset.erase_subset w nbrs) hnbrsV),
                  by rw [Finset.card_insert_of_notMem (fun h => hvNotN (Finset.mem_of_mem_erase h)),
                         Finset.card_erase_of_mem hwN, hd2]; omega, hcl⟩
        · simp only [decide_eq_false hcl, Bool.false_eq_true, ↓reduceIte] at hw_some; cases hw_some
      · simp only [eq_false hd2, ↓reduceIte] at hv_some
        by_cases hd3 : nbrs.card = r + 1
        · simp only [eq_true hd3, ↓reduceIte] at hv_some
          obtain ⟨w₁, hw1_mem, hw1_some⟩ := List.exists_of_findSome?_eq_some hv_some
          obtain ⟨w₂, hw2_mem, hw2_some⟩ := List.exists_of_findSome?_eq_some hw1_some
          have hw1N : w₁ ∈ nbrs := (Finset.mem_sort (· ≤ ·)).mp hw1_mem
          have hw2N : w₂ ∈ nbrs := (Finset.mem_sort (· ≤ ·)).mp hw2_mem
          by_cases hlt : w₁ < w₂
          · simp only [eq_true hlt, ↓reduceIte] at hw2_some
            by_cases hcl : IsCliqueIn G (insert v ((nbrs.erase w₁).erase w₂))
            · simp only [decide_eq_true hcl, ↓reduceIte, Option.some.injEq] at hw2_some; subst hw2_some
              have hne12 : w₂ ≠ w₁ := ne_of_gt hlt
              exact ⟨Finset.insert_subset hvV (Subset.trans (Finset.erase_subset _ _)
                        (Subset.trans (Finset.erase_subset _ _) hnbrsV)),
                      by rw [Finset.card_insert_of_notMem (fun h => hvNotN (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))),
                             Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12, hw2N⟩),
                             Finset.card_erase_of_mem hw1N, hd3]; omega, hcl⟩
            · simp only [decide_eq_false hcl, Bool.false_eq_true, ↓reduceIte] at hw2_some; cases hw2_some
          · simp only [eq_false hlt, ↓reduceIte] at hw2_some; cases hw2_some
        · simp only [eq_false hd3, ↓reduceIte] at hv_some; cases hv_some
  · rintro ⟨Q, hQV, hQc, hcl⟩
    by_contra hnone
    have hfn : findRClique G V r = none := Option.not_isSome_iff_eq_none.mp hnone
    obtain ⟨v, hvQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    obtain ⟨u, huQ, huv⟩ : ∃ u ∈ Q, u ≠ v := by
      have hne : (Q.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvQ, hQc]; omega)
      obtain ⟨u, hu⟩ := hne; exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
    have hsubQ : ∀ x ∈ Q, Q.erase x ⊆ nbrsIn G V x := fun x hx y hy =>
      (mem_nbrsIn G).mpr ⟨hQV (Finset.mem_of_mem_erase hy), hcl x hx y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1.symm⟩
    have hdeg_ge : ∀ x ∈ Q, r - 1 ≤ degIn G V x := fun x hx => by
      have := Finset.card_le_card (hsubQ x hx); rw [Finset.card_erase_of_mem hx, hQc] at this; exact this
    have hdv_ge := hdeg_ge v hvQ
    have hdu_ge := hdeg_ge u huQ
    have hsum := hOre v (hQV hvQ) u (hQV huQ) (hcl v hvQ u huQ huv.symm)
    have hdv_le : degIn G V v ≤ r + 1 := by omega
    unfold findRClique at hfn
    have hfv := List.findSome?_eq_none_iff.mp hfn v ((Finset.mem_sort (· ≤ ·)).mpr (hQV hvQ))
    set nbrs := nbrsIn G V v
    have hQv_sub : Q.erase v ⊆ nbrs := hsubQ v hvQ
    have hQv_card : (Q.erase v).card = r - 1 := by rw [Finset.card_erase_of_mem hvQ, hQc]
    have hQ_eq_ins : insert v (Q.erase v) = Q := Finset.insert_erase hvQ
    dsimp only at hfv
    change (if nbrs.card = r - 1 then _ else if nbrs.card = r then _ else if nbrs.card = r + 1 then _ else none) = none at hfv
    have hd_cases : nbrs.card = r - 1 ∨ nbrs.card = r ∨ nbrs.card = r + 1 := by
      have hnc : nbrs.card = degIn G V v := rfl
      omega
    rcases hd_cases with hd1 | hd2 | hd3
    · simp only [eq_true hd1, ↓reduceIte] at hfv
      have hQe : insert v nbrs = Q := by
        rw [← Finset.eq_of_subset_of_card_le hQv_sub (by omega), hQ_eq_ins]
      rw [hQe] at hfv; simp [hcl] at hfv
    · have hne1 : nbrs.card ≠ r - 1 := by omega
      simp only [eq_false hne1, eq_true hd2, ↓reduceIte] at hfv
      have hdiff1 : (nbrs \ Q.erase v).card = 1 := by
        rw [Finset.card_sdiff_of_subset hQv_sub, hd2, hQv_card]; omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff1
      have hwN : w ∈ nbrs := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
      have hfw := List.findSome?_eq_none_iff.mp hfv w ((Finset.mem_sort (· ≤ ·)).mpr hwN)
      have hQe : insert v (nbrs.erase w) = Q := by
        have h1 : nbrs.erase w = Q.erase v := by
          ext z; rw [Finset.mem_erase]
          constructor
          · rintro ⟨hzw, hzN⟩
            by_contra hzNot
            have : z ∈ nbrs \ Q.erase v := Finset.mem_sdiff.mpr ⟨hzN, hzNot⟩
            rw [hw_eq, Finset.mem_singleton] at this; exact hzw this
          · intro hz
            refine ⟨fun hzw => ?_, hQv_sub hz⟩
            have := Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)
            exact this.2 (hzw ▸ hz)
        rw [h1, hQ_eq_ins]
      rw [hQe] at hfw; simp [hcl] at hfw
    · have hne1 : nbrs.card ≠ r - 1 := by omega
      have hne2 : nbrs.card ≠ r := by omega
      simp only [eq_false hne1, eq_false hne2, eq_true hd3, ↓reduceIte] at hfv
      have hdiff2 : (nbrs \ Q.erase v).card = 2 := by
        rw [Finset.card_sdiff_of_subset hQv_sub, hd3, hQv_card]; omega
      obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hdiff2
      let w₁ := min a b; let w₂ := max a b
      have hlt12 : w₁ < w₂ := by
        rcases lt_or_gt_of_ne hab with h | h <;> simp [w₁, w₂, le_of_lt h, h]
      have hw12_eq : nbrs \ Q.erase v = {w₁, w₂} := by
        rw [hab_eq]; ext z; simp only [w₁, w₂, Finset.mem_insert, Finset.mem_singleton]
        rcases le_total a b with h | h <;> simp [h, or_comm]
      have hw1N : w₁ ∈ nbrs := (Finset.mem_sdiff.mp (hw12_eq ▸ Finset.mem_insert_self w₁ {w₂})).1
      have hw2N : w₂ ∈ nbrs := (Finset.mem_sdiff.mp (hw12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))).1
      have hfw1 := List.findSome?_eq_none_iff.mp hfv w₁ ((Finset.mem_sort (· ≤ ·)).mpr hw1N)
      have hfw2 := List.findSome?_eq_none_iff.mp hfw1 w₂ ((Finset.mem_sort (· ≤ ·)).mpr hw2N)
      simp only [hlt12, ↓reduceIte] at hfw2
      have hQe : insert v ((nbrs.erase w₁).erase w₂) = Q := by
        have h1 : (nbrs.erase w₁).erase w₂ = Q.erase v := by
          ext z; rw [Finset.mem_erase, Finset.mem_erase]
          constructor
          · rintro ⟨hz2, hz1, hzN⟩
            by_contra hzNot
            have : z ∈ nbrs \ Q.erase v := Finset.mem_sdiff.mpr ⟨hzN, hzNot⟩
            rw [hw12_eq] at this; simp [hz1, hz2] at this
          · intro hz
            have hnot1 : w₁ ∉ Q.erase v := (Finset.mem_sdiff.mp (hw12_eq ▸ Finset.mem_insert_self w₁ {w₂})).2
            have hnot2 : w₂ ∉ Q.erase v := (Finset.mem_sdiff.mp (hw12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))).2
            exact ⟨fun h => hnot2 (h ▸ hz), fun h => hnot1 (h ▸ hz), hQv_sub hz⟩
        rw [h1, hQ_eq_ins]
      rw [hQe] at hfw2; simp [hcl] at hfw2

/-- Choose the reduced graph `(G', V \ Q)` for an `r`-clique `Q` (`lem:ports`):
if some `q ∈ Q` has external degree `≠ 1`, just return `G`; otherwise find two distinct ports `x, y`
making `(addEdge G x y, V \ Q)` admissible! -/
def choosePortEdge (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V Q : Finset (Fin N)) (r : ℕ) : Option (Fin N × Fin N) :=
  if decide (∀ q ∈ Q, degIn G (V \ Q) q = 1) then
    let ports := (Q.biUnion (fun q => nbrsIn G (V \ Q) q)).sort (· ≤ ·)
    ports.findSome? fun x =>
      ports.findSome? fun y =>
        if x < y ∧ isAdmissibleOnBool (addEdge G x y) (V \ Q) r then some (x, y) else none
  else
    none

/-- Graph obtained by adding the port edge chosen by `choosePortEdge`, if any. -/
def portGraph (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V Q : Finset (Fin N)) (r : ℕ) : SimpleGraph (Fin N) :=
  match choosePortEdge G V Q r with
  | none => G
  | some (x, y) => addEdge G x y

instance instDecidableRelPortGraph (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V Q : Finset (Fin N)) (r : ℕ) : DecidableRel (portGraph G V Q r).Adj := by
  unfold portGraph
  cases choosePortEdge G V Q r with
  | none => infer_instance
  | some xy => exact instDecidableRelAddEdge G xy.1 xy.2

/-- **Lemma 6.4 (`lem:ports`)**: Deleting an `r`-clique `Q` and optionally adding the chosen port edge
preserves admissibility (and preserves `Δ ≤ d` for any `d ≥ r`), and `directListLift` lifts EVERY
proper `r`-coloring of the reduced graph back to `(G, V)` adding `+1` to every color class! -/
theorem cliquePorts_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V Q : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r) (hAdm : IsAdmissibleOn G V r)
    (hQV : Q ⊆ V) (hQc : Q.card = r) (hcl : IsCliqueIn G Q) :
    let G' := portGraph G V Q r
    IsAdmissibleOn G' (V \ Q) r ∧
    (∀ u ∈ V \ Q, degIn G' (V \ Q) u ≤ max r (degIn G V u)) ∧
    (∀ c' : Fin N → Fin r, IsProperOn G' (V \ Q) r c' →
      ∃ c : Fin N → Fin r, directListLift G V Q c' = some c ∧
        (∀ v ∉ Q, c v = c' v) ∧
        IsProperOn G V r c ∧
        ∀ i : Fin r, (colorClassOn V c i).card = (colorClassOn (V \ Q) c' i).card + 1) := by
  have hq_in_deg : ∀ q ∈ Q, degIn G Q q = r - 1 := by
    intro q hq
    have heq : nbrsIn G Q q = Q.erase q := by
      ext w; simp only [mem_nbrsIn, Finset.mem_erase]
      exact ⟨fun ⟨hw, hqw⟩ => ⟨(G.ne_of_adj hqw).symm, hw⟩, fun ⟨hne, hw⟩ => ⟨hw, hcl q hq w hw hne.symm⟩⟩
    unfold degIn; rw [heq, Finset.card_erase_of_mem hq, hQc]
  have hq_deg_split : ∀ q ∈ Q, degIn G V q = (r - 1) + degIn G (V \ Q) q := by
    intro q hq
    have h1 := degIn_sdiff G hQV q
    rw [hq_in_deg q hq] at h1
    omega
  -- Every `q ∈ Q` has `degIn G (V \ Q) q ≤ 2`; if some `q₀` has `deg = 2`, every other `q` has `deg = 0`!
  have hq_ext_bound : ∀ q ∈ Q, degIn G (V \ Q) q ≤ 2 := by
    intro q hq
    obtain ⟨q', hq', hne⟩ : ∃ q' ∈ Q, q' ≠ q := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hq, hQc]; omega : 0 < (Q.erase q).card)
      exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
    have hsum := hAdm.1 q (hQV hq) q' (hQV hq') (hcl q hq q' hq' hne.symm)
    have := hq_deg_split q hq; have := hq_deg_split q' hq'; omega
  have hq_deg2_others : ∀ q₀ ∈ Q, degIn G (V \ Q) q₀ = 2 →
      ∀ q ∈ Q, q ≠ q₀ → degIn G (V \ Q) q = 0 := by
    intro q₀ hq0 hd2 q hq hne
    have hsum := hAdm.1 q₀ (hQV hq0) q (hQV hq) (hcl q₀ hq0 q hq hne.symm)
    have := hq_deg_split q₀ hq0; have := hq_deg_split q hq; omega
  by_cases hall1 : ∀ q ∈ Q, degIn G (V \ Q) q = 1
  · -- Port case: every `q ∈ Q` has a unique port in `V \ Q`!
    set P := Q.biUnion (fun q => nbrsIn G (V \ Q) q)
    have hPV : P ⊆ V \ Q := by
      intro x hx
      obtain ⟨q, _, hxq⟩ := Finset.mem_biUnion.mp hx
      exact ((mem_nbrsIn G).mp hxq).1
    have hport_deg_le : ∀ x ∈ P, degIn G V x ≤ r ∧ degIn G (V \ Q) x ≤ r - 1 := by
      intro x hx
      obtain ⟨q, hqQ, hxq⟩ := Finset.mem_biUnion.mp hx
      have ⟨hxVQ, hqx⟩ := (mem_nbrsIn G).mp hxq
      have hsum := hAdm.1 q (hQV hqQ) x (Finset.sdiff_subset hxVQ) hqx
      have hdq := hq_deg_split q hqQ
      have hd1 := hall1 q hqQ
      have hspl := degIn_sdiff G hQV x
      have hxq_pos : 1 ≤ degIn G Q x := Finset.card_pos.mpr ⟨q, (mem_nbrsIn G).mpr ⟨hqQ, hqx.symm⟩⟩
      omega
    -- Show `2 ≤ P.card` (otherwise single port `p` completes a `K_{r+1}` with `Q`!)
    have hP_ge2 : 2 ≤ P.card := by
      by_contra hlt
      obtain ⟨q₀, hq0⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      obtain ⟨p, hp0⟩ := Finset.card_pos.mp (by have := hall1 q₀ hq0; unfold degIn at this; omega : 0 < (nbrsIn G (V \ Q) q₀).card)
      have hpP : p ∈ P := Finset.mem_biUnion.mpr ⟨q₀, hq0, hp0⟩
      have hP_eq : P = {p} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpP) (by simp; omega)).symm
      have hpVQ : p ∈ V \ Q := hPV hpP
      have hpNotQ : p ∉ Q := (Finset.mem_sdiff.mp hpVQ).2
      refine hAdm.2.1 (insert p Q) (Finset.insert_subset (Finset.sdiff_subset hpVQ) hQV)
        (by rw [Finset.card_insert_of_notMem hpNotQ, hQc]) ?_
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huQ <;> rcases Finset.mem_insert.mp hv with rfl | hvQ
      · exact absurd rfl huv
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hall1 v hvQ; unfold degIn at this; omega : 0 < (nbrsIn G (V \ Q) v).card)
        have hwP : w ∈ P := Finset.mem_biUnion.mpr ⟨v, hvQ, hw⟩
        have hwp : w = u := Finset.mem_singleton.mp (hP_eq ▸ hwP)
        exact (hwp ▸ ((mem_nbrsIn G).mp hw).2).symm
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hall1 u huQ; unfold degIn at this; omega : 0 < (nbrsIn G (V \ Q) u).card)
        have hwP : w ∈ P := Finset.mem_biUnion.mpr ⟨u, huQ, hw⟩
        have hwp : w = v := Finset.mem_singleton.mp (hP_eq ▸ hwP)
        exact hwp ▸ ((mem_nbrsIn G).mp hw).2
      · exact hcl u huQ v hvQ huv
    -- Prove SOME distinct pair `x < y` in `P` makes `addEdge G x y` admissible on `V \ Q`!
    have hex_pair : ∃ x ∈ P, ∃ y ∈ P, x < y ∧ IsAdmissibleOn (addEdge G x y) (V \ Q) r := by
      have hOre_add : ∀ x ∈ P, ∀ y ∈ P, HasOreOn (addEdge G x y) (V \ Q) (2 * r) := by
        intro x hx y hy u hu v hv huv
        have hle_u := degIn_addEdge_le G (x := x) (y := y) (V \ Q) u
        have hle_v := degIn_addEdge_le G (x := x) (y := y) (V \ Q) v
        have hd_cap : ∀ z ∈ V \ Q, degIn (addEdge G x y) (V \ Q) z ≤
            if z = x ∨ z = y then r else degIn G V z := by
          intro z _
          have h1 := degIn_addEdge_le G (x := x) (y := y) (V \ Q) z
          split_ifs with hxy
          · simp only [eq_true hxy, ↓reduceIte] at h1
            rcases hxy with hzx | hzy
            · rw [hzx] at h1 ⊢; have := (hport_deg_le x hx).2; omega
            · rw [hzy] at h1 ⊢; have := (hport_deg_le y hy).2; omega
          · simp only [eq_false hxy, ↓reduceIte, add_zero] at h1
            have := degIn_mono G (Finset.sdiff_subset : V \ Q ⊆ V) z; omega
        rcases huv with hg | ⟨hne, ⟨hux, hvy⟩ | ⟨huy, hvx⟩⟩
        · by_cases hu_xy : u = x ∨ u = y <;> by_cases hv_xy : v = x ∨ v = y
          · have h1 := hd_cap u hu; have h2 := hd_cap v hv
            simp only [hu_xy, hv_xy, ↓reduceIte] at h1 h2; omega
          · have h2 := degIn_addEdge_other G (V \ Q) (fun h => hv_xy (Or.inl h)) (fun h => hv_xy (Or.inr h))
            have h3 := hAdm.1 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) hg
            have h4 := degIn_mono G (Finset.sdiff_subset : V \ Q ⊆ V) v
            have hu_lost : degIn G (V \ Q) u + 1 ≤ degIn G V u := by
              have huP : u ∈ P := by rcases hu_xy with rfl | rfl; exact hx; exact hy
              obtain ⟨q, hqQ, hqu⟩ := Finset.mem_biUnion.mp huP
              have hspl := degIn_sdiff G hQV u
              have hpos : 1 ≤ degIn G Q u := Finset.card_pos.mpr ⟨q, (mem_nbrsIn G).mpr ⟨hqQ, ((mem_nbrsIn G).mp hqu).2.symm⟩⟩
              omega
            simp only [hu_xy, ↓reduceIte] at hle_u; omega
          · have h1 := degIn_addEdge_other G (V \ Q) (fun h => hu_xy (Or.inl h)) (fun h => hu_xy (Or.inr h))
            have h3 := hAdm.1 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) hg
            have h4 := degIn_mono G (Finset.sdiff_subset : V \ Q ⊆ V) u
            have hv_lost : degIn G (V \ Q) v + 1 ≤ degIn G V v := by
              have hvP : v ∈ P := by rcases hv_xy with rfl | rfl; exact hx; exact hy
              obtain ⟨q, hqQ, hqv⟩ := Finset.mem_biUnion.mp hvP
              have hspl := degIn_sdiff G hQV v
              have hpos : 1 ≤ degIn G Q v := Finset.card_pos.mpr ⟨q, (mem_nbrsIn G).mpr ⟨hqQ, ((mem_nbrsIn G).mp hqv).2.symm⟩⟩
              omega
            simp only [hv_xy, ↓reduceIte] at hle_v; omega
          · have h1 := degIn_addEdge_other G (V \ Q) (fun h => hu_xy (Or.inl h)) (fun h => hu_xy (Or.inr h))
            have h2 := degIn_addEdge_other G (V \ Q) (fun h => hv_xy (Or.inl h)) (fun h => hv_xy (Or.inr h))
            have h3 := hAdm.1 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) hg
            have h4 := degIn_mono G (Finset.sdiff_subset : V \ Q ⊆ V) u
            have h5 := degIn_mono G (Finset.sdiff_subset : V \ Q ⊆ V) v
            omega
        · subst hux; subst hvy
          have h1 := hd_cap u hu; have h2 := hd_cap v hv
          simp only [true_or, or_true, ↓reduceIte] at h1 h2; omega
        · subst huy; subst hvx
          have h1 := hd_cap u hu; have h2 := hd_cap v hv
          simp only [true_or, or_true, ↓reduceIte] at h1 h2; omega
      -- Pick any two distinct `x, y ∈ P` (`x < y`):
      obtain ⟨x, hxP, y, hyP, hxy_lt⟩ : ∃ x ∈ P, ∃ y ∈ P, x < y := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨a, ha, b, hb, h⟩
        · exact ⟨b, hb, a, ha, h⟩
      by_cases hadm_xy : IsAdmissibleOn (addEdge G x y) (V \ Q) r
      · exact ⟨x, hxP, y, hyP, hxy_lt, hadm_xy⟩
      · -- Adding `xy` created an exception `E ⊆ V \ Q` containing `xy`, with every vertex of `E`
        -- having `deg_{H+xy} = r` and closed under `H`-edges!
        have hAdmH : IsAdmissibleOn G (V \ Q) r := isAdmissibleOn_mono_vertices Finset.sdiff_subset hAdm
        have hxy_ne : x ≠ y := ne_of_lt hxy_lt
        have hxy_notG : ¬ G.Adj x y := by
          intro hadj
          have hsub : ∀ u v, (addEdge G x y).Adj u v → G.Adj u v := fun u v h => by
            rcases h with hg | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact hg
            · exact hadj
            · exact hadj.symm
          exact hadm_xy (isAdmissibleOn_mono_edges hsub hAdmH)
        -- Extract the saturated exception `E` containing `x, y`:
        have hex_E : ∃ E ⊆ V \ Q, x ∈ E ∧ y ∈ E ∧
            (∀ w ∈ E, degIn (addEdge G x y) (V \ Q) w = r) ∧
            (∀ w ∈ E, nbrsIn (addEdge G x y) (V \ Q) w ⊆ E) := by
          have hOreXY := hOre_add x hxP y hyP
          unfold IsAdmissibleOn at hadm_xy
          have hnot_both : ¬ ((∀ Q' ⊆ V \ Q, Q'.card = r + 1 → ¬ IsCliqueIn (addEdge G x y) Q') ∧
              (∀ A B, A ⊆ V \ Q → B ⊆ V \ Q → Disjoint A B → Odd A.card → 1 ≤ A.card →
                A.card < 2 * r → A.card + B.card = 2 * r → ¬ ∀ a ∈ A, ∀ b ∈ B, (addEdge G x y).Adj a b)) :=
            fun h => hadm_xy ⟨hOreXY, h.1, h.2⟩
          rw [not_and_or] at hnot_both
          rcases hnot_both with hCl | hBi
          · push Not at hCl
            obtain ⟨E, hEVQ, hEc, hEcl⟩ := hCl
            have hxyE : x ∈ E ∧ y ∈ E := by
              by_contra hnot
              refine hAdmH.2.1 E hEVQ hEc (fun u hu v hv hne => ?_)
              rcases hEcl u hu v hv hne with hg | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact hg
              · exact absurd ⟨hu, hv⟩ hnot
              · exact absurd ⟨hv, hu⟩ hnot
            have hsat := clique_saturated_component (by omega) hOreXY hEVQ hEc hEcl
            refine ⟨E, hEVQ, hxyE.1, hxyE.2, fun w hw => ?_, fun w hw => ?_⟩
            · unfold degIn; rw [hsat w hw, Finset.card_erase_of_mem hw, hEc]; omega
            · rw [hsat w hw]; exact Finset.erase_subset w E
          · push Not at hBi
            obtain ⟨A, B, hAVQ, hBVQ, hdisj, hodd, hA1, hAlt, hsum, hbi⟩ := hBi
            have hB1 : 1 ≤ B.card := by omega
            have hxyAB : (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by
              by_contra hnot
              refine hAdmH.2.2 A B hAVQ hBVQ hdisj hodd hA1 hAlt hsum (fun a ha b hb => ?_)
              rcases hbi a ha b hb with hg | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact hg
              · exact absurd (Or.inl ⟨ha, hb⟩) hnot
              · exact absurd (Or.inr ⟨hb, ha⟩) hnot
            obtain ⟨hsatA, hsatB⟩ := biclique_saturated_component hOreXY hAVQ hBVQ hA1 hB1 hsum hbi
            -- Since `deg_{H+xy}(x) ≤ r` and `deg_{H+xy}(y) ≤ r` while `|A| + |B| = 2r`, `|A| = |B| = r`!
            have hdx_le : degIn (addEdge G x y) (V \ Q) x ≤ r := by
              have h1 := degIn_addEdge_le G (x := x) (y := y) (V \ Q) x
              have h2 := (hport_deg_le x hxP).2; simp at h1; omega
            have hdy_le : degIn (addEdge G x y) (V \ Q) y ≤ r := by
              have h1 := degIn_addEdge_le G (x := x) (y := y) (V \ Q) y
              have h2 := (hport_deg_le y hyP).2; simp at h1; omega
            have hAB_r : A.card = r ∧ B.card = r := by
              rcases hxyAB with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
              · have h1 : degIn (addEdge G x y) (V \ Q) x = B.card := by unfold degIn; rw [hsatA x hxA]
                have h2 : degIn (addEdge G x y) (V \ Q) y = A.card := by unfold degIn; rw [hsatB y hyB]
                omega
              · have h1 : degIn (addEdge G x y) (V \ Q) x = A.card := by unfold degIn; rw [hsatB x hxB]
                have h2 : degIn (addEdge G x y) (V \ Q) y = B.card := by unfold degIn; rw [hsatA y hyA]
                omega
            refine ⟨A ∪ B, Finset.union_subset hAVQ hBVQ,
                    by rcases hxyAB with ⟨h, _⟩ | ⟨h, _⟩; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ h,
                    by rcases hxyAB with ⟨_, h⟩ | ⟨_, h⟩; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ h,
                    fun w hw => ?_, fun w hw => ?_⟩
            · rcases Finset.mem_union.mp hw with hwA | hwB
              · unfold degIn; rw [hsatA w hwA, hAB_r.2]
              · unfold degIn; rw [hsatB w hwB, hAB_r.1]
            · rcases Finset.mem_union.mp hw with hwA | hwB
              · rw [hsatA w hwA]; exact Finset.subset_union_right
              · rw [hsatB w hwB]; exact Finset.subset_union_left
        obtain ⟨E, hEVQ, hxE, hyE, hEdeg, hEcl⟩ := hex_E
        -- In `H = (G, V \ Q)`, both `x` and `y` have `deg_H = r - 1`, so each has AT MOST 1 neighbor in `Q`!
        have hdegH_x : degIn G (V \ Q) x = r - 1 := by
          have h1 := degIn_addEdge_le G (x := x) (y := y) (V \ Q) x
          have h2 := hEdeg x hxE
          have h3 := (hport_deg_le x hxP).2
          simp at h1; omega
        have hdegH_y : degIn G (V \ Q) y = r - 1 := by
          have h1 := degIn_addEdge_le G (x := x) (y := y) (V \ Q) y
          have h2 := hEdeg y hyE
          have h3 := (hport_deg_le y hyP).2
          simp at h1; omega
        have hdegQ_x : degIn G Q x = 1 := by
          have hspl := degIn_sdiff G hQV x
          have hle := (hport_deg_le x hxP).1
          obtain ⟨q, hqQ, hqx⟩ := Finset.mem_biUnion.mp hxP
          have hpos : 1 ≤ degIn G Q x := Finset.card_pos.mpr ⟨q, (mem_nbrsIn G).mpr ⟨hqQ, ((mem_nbrsIn G).mp hqx).2.symm⟩⟩
          omega
        have hdegQ_y : degIn G Q y = 1 := by
          have hspl := degIn_sdiff G hQV y
          have hle := (hport_deg_le y hyP).1
          obtain ⟨q, hqQ, hqy⟩ := Finset.mem_biUnion.mp hyP
          have hpos : 1 ≤ degIn G Q y := Finset.card_pos.mpr ⟨q, (mem_nbrsIn G).mpr ⟨hqQ, ((mem_nbrsIn G).mp hqy).2.symm⟩⟩
          omega
        -- Since `|Q| = r ≥ 3`, there is a vertex `q₃ ∈ Q` whose port `z ∈ P` satisfies `z ≠ x` and `z ≠ y`!
        have hex_z : ∃ z ∈ P, z ≠ x ∧ z ≠ y := by
          have hsub : (nbrsIn G Q x ∪ nbrsIn G Q y).card ≤ 2 := by
            calc (nbrsIn G Q x ∪ nbrsIn G Q y).card ≤ degIn G Q x + degIn G Q y := Finset.card_union_le _ _
              _ = 2 := by omega
          have hne_rem : (Q \ (nbrsIn G Q x ∪ nbrsIn G Q y)).Nonempty :=
            Finset.card_pos.mp (by
              have h1 := Finset.card_sdiff_add_card_inter Q (nbrsIn G Q x ∪ nbrsIn G Q y)
              have h2 : (Q ∩ (nbrsIn G Q x ∪ nbrsIn G Q y)).card ≤ 2 :=
                le_trans (Finset.card_le_card Finset.inter_subset_right) hsub
              omega)
          obtain ⟨q₃, hq3⟩ := hne_rem
          have ⟨hq3Q, hq3_not⟩ := Finset.mem_sdiff.mp hq3
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by have := hall1 q₃ hq3Q; unfold degIn at this; omega : 0 < (nbrsIn G (V \ Q) q₃).card)
          have hq3z := ((mem_nbrsIn G).mp hz).2
          have hzx : z ≠ x := fun h => hq3_not (Finset.mem_union_left _ ((mem_nbrsIn G).mpr ⟨hq3Q, (h ▸ hq3z).symm⟩))
          have hzy : z ≠ y := fun h => hq3_not (Finset.mem_union_right _ ((mem_nbrsIn G).mpr ⟨hq3Q, (h ▸ hq3z).symm⟩))
          exact ⟨z, Finset.mem_biUnion.mpr ⟨q₃, hq3Q, hz⟩, hzx, hzy⟩
        obtain ⟨z, hzP, hzx, hzy⟩ := hex_z
        -- `z ∉ E` (because every `w ∈ E \ {x, y}` has `deg_H(w) = r`, while `deg_H(z) ≤ r - 1`!)
        have hz_notE : z ∉ E := by
          intro hzE
          have h1 := degIn_addEdge_other G (V \ Q) hzx hzy
          have h2 := hEdeg z hzE
          have h3 := (hport_deg_le z hzP).2
          omega
        -- `E` has NO `G`-edge leaving `E` in `V \ Q`!
        have hE_closed_H : ∀ w ∈ E, ∀ u ∈ V \ Q, G.Adj w u → u ∈ E := fun w hw u hu hwu =>
          hEcl w hw ((mem_nbrsIn (addEdge G x y)).mpr ⟨hu, Or.inl hwu⟩)
        -- Therefore `addEdge G x z` IS ADMISSIBLE on `V \ Q`!
        have hadm_xz : IsAdmissibleOn (addEdge G x z) (V \ Q) r := by
          refine ⟨hOre_add x hxP z hzP, ?_, ?_⟩
          · -- No `K_{r+1}` in `H + xz`!
            intro K hKVQ hKc hKcl
            have hxzK : x ∈ K ∧ z ∈ K := by
              by_contra hnot
              refine hAdmH.2.1 K hKVQ hKc (fun u hu v hv hne => ?_)
              rcases hKcl u hu v hv hne with hg | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact hg
              · exact absurd ⟨hu, hv⟩ hnot
              · exact absurd ⟨hv, hu⟩ hnot
            -- Pick a 3rd vertex `w ∈ K \ {x, z}`: `w` sees both `x` and `z` via `G`-edges, contradicting `hE_closed_H`!
            have hne3 : (K.erase x |>.erase z).Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzx, hxzK.2⟩),
                  Finset.card_erase_of_mem hxzK.1, hKc]; omega)
            obtain ⟨w, hw⟩ := hne3
            have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
            have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
            have hwK : w ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
            have hxwG : G.Adj x w := by
              rcases hKcl x hxzK.1 w hwK hwx.symm with hg | ⟨_, ⟨_, rfl⟩ | ⟨h, _⟩⟩
              · exact hg
              · exact absurd rfl hwz
              · exact absurd h hzx.symm
            have hwzG : G.Adj w z := by
              rcases hKcl w hwK z hxzK.2 hwz with hg | ⟨_, ⟨rfl, _⟩ | ⟨_, h⟩⟩
              · exact hg
              · exact absurd rfl hwx
              · exact absurd h hzx
            have hwE : w ∈ E := hE_closed_H x hxE w (hKVQ hwK) hxwG
            exact hz_notE (hE_closed_H w hwE z (hKVQ hxzK.2) hwzG)
          · -- No odd-shore `K_{m, 2r-m}` in `H + xz`!
            intro A B hAVQ hBVQ hdisj hodd hA1 hAlt hsum hbi
            have hxzAB : (x ∈ A ∧ z ∈ B) ∨ (x ∈ B ∧ z ∈ A) := by
              by_contra hnot
              refine hAdmH.2.2 A B hAVQ hBVQ hdisj hodd hA1 hAlt hsum (fun a ha b hb => ?_)
              rcases hbi a ha b hb with hg | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact hg
              · exact absurd (Or.inl ⟨ha, hb⟩) hnot
              · exact absurd (Or.inr ⟨hb, ha⟩) hnot
            have hdx_le : degIn (addEdge G x z) (V \ Q) x ≤ r := by
              have h1 := degIn_addEdge_le G (x := x) (y := z) (V \ Q) x
              have h2 := (hport_deg_le x hxP).2; simp at h1; omega
            have hdz_le : degIn (addEdge G x z) (V \ Q) z ≤ r := by
              have h1 := degIn_addEdge_le G (x := x) (y := z) (V \ Q) z
              have h2 := (hport_deg_le z hzP).2; simp at h1; omega
            have hA_ge2 : 2 ≤ A.card := by
              rcases hxzAB with ⟨hxA, hzB⟩ | ⟨hxB, hzA⟩
              · have hsub : A ⊆ nbrsIn (addEdge G x z) (V \ Q) z := fun a ha => (mem_nbrsIn _).mpr ⟨hAVQ ha, (hbi a ha z hzB).symm⟩
                have hsubB : B ⊆ nbrsIn (addEdge G x z) (V \ Q) x := fun b hb => (mem_nbrsIn _).mpr ⟨hBVQ hb, hbi x hxA b hb⟩
                have hcA := Finset.card_le_card hsub; have hcB := Finset.card_le_card hsubB
                unfold degIn at hdx_le hdz_le; omega
              · have hsub : A ⊆ nbrsIn (addEdge G x z) (V \ Q) x := fun a ha => (mem_nbrsIn _).mpr ⟨hAVQ ha, (hbi a ha x hxB).symm⟩
                have hsubB : B ⊆ nbrsIn (addEdge G x z) (V \ Q) z := fun b hb => (mem_nbrsIn _).mpr ⟨hBVQ hb, hbi z hzA b hb⟩
                have hcA := Finset.card_le_card hsub; have hcB := Finset.card_le_card hsubB
                unfold degIn at hdx_le hdz_le; omega
            have hB_ge2 : 2 ≤ B.card := by
              rcases hxzAB with ⟨hxA, hzB⟩ | ⟨hxB, hzA⟩
              · have hsub : A ⊆ nbrsIn (addEdge G x z) (V \ Q) z := fun a ha => (mem_nbrsIn _).mpr ⟨hAVQ ha, (hbi a ha z hzB).symm⟩
                have hcA := Finset.card_le_card hsub; unfold degIn at hdz_le; omega
              · have hsub : A ⊆ nbrsIn (addEdge G x z) (V \ Q) x := fun a ha => (mem_nbrsIn _).mpr ⟨hAVQ ha, (hbi a ha x hxB).symm⟩
                have hcA := Finset.card_le_card hsub; unfold degIn at hdx_le; omega
            -- Pick `a' ∈ A \ {x, z}` and `b' ∈ B \ {x, z}`: gives a 3-edge `G`-path `x - b' - a' - z` (or `x - a' - b' - z`), contradicting `hE_closed_H`!
            rcases hxzAB with ⟨hxA, hzB⟩ | ⟨hxB, hzA⟩
            · obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxA]; omega : 0 < (A.erase x).card)
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hzB]; omega : 0 < (B.erase z).card)
              have ⟨ha'x, ha'A⟩ := Finset.mem_erase.mp ha'
              have ⟨hb'z, hb'B⟩ := Finset.mem_erase.mp hb'
              have ha'z : a' ≠ z := fun h => Finset.disjoint_left.mp hdisj ha'A (h ▸ hzB)
              have hb'x : b' ≠ x := fun h => Finset.disjoint_right.mp hdisj hb'B (h ▸ hxA)
              have hxb' : G.Adj x b' := by
                rcases hbi x hxA b' hb'B with hg | ⟨_, ⟨_, rfl⟩ | ⟨h, _⟩⟩
                · exact hg
                · exact absurd rfl hb'z
                · exact absurd h hzx.symm
              have hb'a' : G.Adj b' a' := by
                rcases (hbi a' ha'A b' hb'B).symm with hg | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
                · exact hg
                · exact absurd rfl hb'x
                · exact absurd rfl hb'z
              have ha'zG : G.Adj a' z := by
                rcases hbi a' ha'A z hzB with hg | ⟨_, ⟨rfl, _⟩ | ⟨_, h⟩⟩
                · exact hg
                · exact absurd rfl ha'x
                · exact absurd h hzx
              have hb'E := hE_closed_H x hxE b' (hBVQ hb'B) hxb'
              have ha'E := hE_closed_H b' hb'E a' (hAVQ ha'A) hb'a'
              exact hz_notE (hE_closed_H a' ha'E z (hBVQ hzB) ha'zG)
            · obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hzA]; omega : 0 < (A.erase z).card)
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxB]; omega : 0 < (B.erase x).card)
              have ⟨ha'z, ha'A⟩ := Finset.mem_erase.mp ha'
              have ⟨hb'x, hb'B⟩ := Finset.mem_erase.mp hb'
              have ha'x : a' ≠ x := fun h => Finset.disjoint_left.mp hdisj ha'A (h ▸ hxB)
              have hb'z : b' ≠ z := fun h => Finset.disjoint_right.mp hdisj hb'B (h ▸ hzA)
              have hxa' : G.Adj x a' := by
                rcases (hbi a' ha'A x hxB).symm with hg | ⟨_, ⟨_, rfl⟩ | ⟨h, _⟩⟩
                · exact hg
                · exact absurd rfl ha'z
                · exact absurd h hzx.symm
              have ha'b' : G.Adj a' b' := by
                rcases hbi a' ha'A b' hb'B with hg | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
                · exact hg
                · exact absurd rfl ha'x
                · exact absurd rfl ha'z
              have hb'zG : G.Adj b' z := by
                rcases (hbi z hzA b' hb'B).symm with hg | ⟨_, ⟨rfl, _⟩ | ⟨_, h⟩⟩
                · exact hg
                · exact absurd rfl hb'x
                · exact absurd h hzx
              have ha'E := hE_closed_H x hxE a' (hAVQ ha'A) hxa'
              have hb'E := hE_closed_H a' ha'E b' (hBVQ hb'B) ha'b'
              exact hz_notE (hE_closed_H b' hb'E z (hAVQ hzA) hb'zG)
        rcases lt_or_gt_of_ne hzx with h | h
        · refine ⟨z, hzP, x, hxP, h, isAdmissibleOn_mono_edges (fun u v huv => ?_) hadm_xz⟩
          rcases huv with g | ⟨hne, o⟩
          · exact Or.inl g
          · exact Or.inr ⟨hne.symm, o.symm⟩
        · exact ⟨x, hxP, z, hzP, h, hadm_xz⟩
    -- Now `choosePortEdge G V Q r` MUST return `some (x, y)`!
    have hsearch_some : ((P.sort (· ≤ ·)).findSome? (fun x =>
        (P.sort (· ≤ ·)).findSome? (fun y =>
          if x < y ∧ isAdmissibleOnBool (addEdge G x y) (V \ Q) r then some (x, y) else none))).isSome = true := by
      cases hsearch : (P.sort (· ≤ ·)).findSome? (fun x =>
          (P.sort (· ≤ ·)).findSome? (fun y =>
            if x < y ∧ isAdmissibleOnBool (addEdge G x y) (V \ Q) r then some (x, y) else none)) with
      | some _ => rfl
      | none =>
        exfalso
        obtain ⟨x, hxP, y, hyP, hlt, hadm⟩ := hex_pair
        have h1 := List.findSome?_eq_none_iff.mp hsearch x ((Finset.mem_sort (· ≤ ·)).mpr hxP)
        have h2 := List.findSome?_eq_none_iff.mp h1 y ((Finset.mem_sort (· ≤ ·)).mpr hyP)
        have hb : isAdmissibleOnBool (addEdge G x y) (V \ Q) r = true :=
          (isAdmissibleOnBool_eq_true_iff (addEdge G x y) (V \ Q) (by omega)).mpr hadm
        simp [hlt, hb] at h2
    obtain ⟨⟨x, y⟩, hsearch⟩ := Option.isSome_iff_exists.mp hsearch_some
    have hchoose : choosePortEdge G V Q r = some (x, y) := by
      unfold choosePortEdge; simp only [decide_eq_true hall1, ↓reduceIte]; exact hsearch
    have hpg_to : ∀ u v, (portGraph G V Q r).Adj u v → (addEdge G x y).Adj u v := by
      intro u v h; unfold portGraph at h; rw [hchoose] at h; exact h
    have hpg_from : ∀ u v, (addEdge G x y).Adj u v → (portGraph G V Q r).Adj u v := by
      intro u v h; unfold portGraph; rw [hchoose]; exact h
    obtain ⟨x', hx'_m, hsome1⟩ := List.exists_of_findSome?_eq_some hsearch
    obtain ⟨y', hy'_m, hsome2⟩ := List.exists_of_findSome?_eq_some hsome1
    split_ifs at hsome2 with hcond
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsome2
      obtain ⟨rfl, rfl⟩ := hsome2
      have hxP : x' ∈ P := (Finset.mem_sort (· ≤ ·)).mp hx'_m
      have hyP : y' ∈ P := (Finset.mem_sort (· ≤ ·)).mp hy'_m
      have hAdm' : IsAdmissibleOn (addEdge G x' y') (V \ Q) r :=
        (isAdmissibleOnBool_eq_true_iff (addEdge G x' y') (V \ Q) (by omega)).mp hcond.2
      refine ⟨isAdmissibleOn_mono_edges hpg_to hAdm', ?_, ?_⟩
      · intro u hu
        have h0 := degIn_mono_graph hpg_to (V \ Q) u
        have h1 := degIn_addEdge_le G (x := x') (y := y') (V \ Q) u
        by_cases huxy : u = x' ∨ u = y'
        · simp only [eq_true huxy, ↓reduceIte] at h1
          have hle : degIn G (V \ Q) u ≤ r - 1 := by
            rcases huxy with h | h
            · rw [h]; exact (hport_deg_le x' hxP).2
            · rw [h]; exact (hport_deg_le y' hyP).2
          omega
        · simp only [eq_false huxy, ↓reduceIte, add_zero] at h1
          have h2 := degIn_mono G (Finset.sdiff_subset : V \ Q ⊆ V) u
          omega
      · intro c' hprop_pg
        have hprop' : IsProperOn (addEdge G x' y') (V \ Q) r c' :=
          fun u hu v hv huv => hprop_pg u hu v hv (hpg_from u v huv)
        have hpropG : IsProperOn G (V \ Q) r c' := fun u hu v hv huv => hprop' u hu v hv (Or.inl huv)
        have hcxy : c' x' ≠ c' y' :=
          hprop' x' (hPV hxP) y' (hPV hyP) (Or.inr ⟨ne_of_lt hcond.1, Or.inl ⟨rfl, rfl⟩⟩)
        set listOf : Fin N → Finset (Fin r) := fun q =>
          (Finset.univ : Finset (Fin r)) \ (nbrsIn G (V \ Q) q).image c'
        have hHall : ∀ S : Finset (Fin N), S ⊆ Q → S.card ≤ (S.biUnion listOf).card := by
          intro S hSQ
          by_cases hS0 : S.card = 0
          · omega
          · by_cases hSr : S.card < r
            · obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
              have hle : ((nbrsIn G (V \ Q) q).image c').card ≤ 1 :=
                le_trans Finset.card_image_le (le_of_eq (hall1 q (hSQ hqS)))
              have hcard : r - 1 ≤ (listOf q).card := by
                dsimp only [listOf]
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
              exact le_trans (by omega) (le_trans hcard (Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hqS)))
            · have hSeq : S = Q := Finset.eq_of_subset_of_card_le hSQ (by omega)
              rw [hSeq]
              obtain ⟨qx, hqxQ, hqx_mem⟩ := Finset.mem_biUnion.mp hxP
              obtain ⟨qy, hqyQ, hqy_mem⟩ := Finset.mem_biUnion.mp hyP
              have hnbr_eq : ∀ q ∈ Q, ∀ w, w ∈ nbrsIn G (V \ Q) q → nbrsIn G (V \ Q) q = {w} := fun q hq w hw =>
                (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw) (by simp; exact le_of_eq (hall1 q hq))).symm
              have huniv : Q.biUnion listOf = Finset.univ := by
                ext col
                simp only [listOf, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
                by_cases hcx : col = c' x'
                · refine ⟨qy, hqyQ, ?_⟩
                  rw [hnbr_eq qy hqyQ y' hqy_mem, Finset.image_singleton, Finset.mem_singleton]
                  exact hcx ▸ hcxy
                · refine ⟨qx, hqxQ, ?_⟩
                  rw [hnbr_eq qx hqxQ x' hqx_mem, Finset.image_singleton, Finset.mem_singleton]
                  exact hcx
              rw [huniv]; simp [hQc]
        exact directListLift_spec G hQV hQc hpropG hHall
  · -- Non-port case: deletion alone suffices!
    have hchoose : choosePortEdge G V Q r = none := by
      unfold choosePortEdge; simp only [decide_eq_false hall1, Bool.false_eq_true, ↓reduceIte]
    have hpg_to : ∀ u v, (portGraph G V Q r).Adj u v → G.Adj u v := by
      intro u v h; unfold portGraph at h; rw [hchoose] at h; exact h
    have hpg_from : ∀ u v, G.Adj u v → (portGraph G V Q r).Adj u v := by
      intro u v h; unfold portGraph; rw [hchoose]; exact h
    refine ⟨isAdmissibleOn_mono_edges hpg_to (isAdmissibleOn_mono_vertices Finset.sdiff_subset hAdm),
            fun u _ => le_trans (degIn_mono_graph hpg_to (V \ Q) u) (le_trans (degIn_mono G Finset.sdiff_subset u) (le_max_right r _)), ?_⟩
    intro c' hprop_pg
    have hprop' : IsProperOn G (V \ Q) r c' := fun u hu v hv huv => hprop_pg u hu v hv (hpg_from u v huv)
    push Not at hall1
    obtain ⟨q₀, hq0Q, hq0_ne1⟩ := hall1
    set listOf : Fin N → Finset (Fin r) := fun q =>
      (Finset.univ : Finset (Fin r)) \ (nbrsIn G (V \ Q) q).image c'
    have hHall : ∀ S : Finset (Fin N), S ⊆ Q → S.card ≤ (S.biUnion listOf).card := by
      intro S hSQ
      by_cases hS0 : S.card = 0
      · omega
      · by_cases hdeg2 : degIn G (V \ Q) q₀ = 2
        · by_cases hS1 : S.card = 1
          · obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have hle : ((nbrsIn G (V \ Q) q).image c').card ≤ 2 :=
              le_trans Finset.card_image_le (hq_ext_bound q (hSQ hqS))
            have hcard : r - 2 ≤ (listOf q).card := by
              dsimp only [listOf]
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
            exact le_trans (by omega) (le_trans hcard (Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hqS)))
          · have hex : ∃ q ∈ S, q ≠ q₀ := by
              by_contra hno; push Not at hno
              have hsub : S ⊆ {q₀} := fun q hq => Finset.mem_singleton.mpr (hno q hq)
              have := Finset.card_le_card hsub; simp at this; omega
            obtain ⟨q, hqS, hqne⟩ := hex
            have h0 : nbrsIn G (V \ Q) q = ∅ := Finset.card_eq_zero.mp (hq_deg2_others q₀ hq0Q hdeg2 q (hSQ hqS) hqne)
            have hfull : (listOf q).card = r := by
              dsimp only [listOf]
              rw [h0, Finset.image_empty, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]
            have hSle : S.card ≤ r := by rw [← hQc]; exact Finset.card_le_card hSQ
            exact le_trans hSle (le_trans (le_of_eq hfull.symm) (Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hqS)))
        · have hq0_0 : degIn G (V \ Q) q₀ = 0 := by have := hq_ext_bound q₀ hq0Q; omega
          by_cases h2ex : ∃ q₁ ∈ Q, degIn G (V \ Q) q₁ = 2
          · obtain ⟨q₁, hq1Q, hq1_2⟩ := h2ex
            by_cases hS1 : S.card = 1
            · obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
              have hle : ((nbrsIn G (V \ Q) q).image c').card ≤ 2 :=
                le_trans Finset.card_image_le (hq_ext_bound q (hSQ hqS))
              have hcard : r - 2 ≤ (listOf q).card := by
                dsimp only [listOf]
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
              exact le_trans (by omega) (le_trans hcard (Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hqS)))
            · have hex : ∃ q ∈ S, q ≠ q₁ := by
                by_contra hno; push Not at hno
                have hsub : S ⊆ {q₁} := fun q hq => Finset.mem_singleton.mpr (hno q hq)
                have := Finset.card_le_card hsub; simp at this; omega
              obtain ⟨q, hqS, hqne⟩ := hex
              have h0 : nbrsIn G (V \ Q) q = ∅ := Finset.card_eq_zero.mp (hq_deg2_others q₁ hq1Q hq1_2 q (hSQ hqS) hqne)
              have hfull : (listOf q).card = r := by
                dsimp only [listOf]
                rw [h0, Finset.image_empty, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]
              have hSle : S.card ≤ r := by rw [← hQc]; exact Finset.card_le_card hSQ
              exact le_trans hSle (le_trans (le_of_eq hfull.symm) (Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hqS)))
          · push Not at h2ex
            have hle1 : ∀ q ∈ Q, degIn G (V \ Q) q ≤ 1 := fun q hq => by
              have := hq_ext_bound q hq; have := h2ex q hq; omega
            by_cases hSr : S.card < r
            · obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
              have hle : ((nbrsIn G (V \ Q) q).image c').card ≤ 1 :=
                le_trans Finset.card_image_le (hle1 q (hSQ hqS))
              have hcard : r - 1 ≤ (listOf q).card := by
                dsimp only [listOf]
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
              exact le_trans (by omega) (le_trans hcard (Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hqS)))
            · have hSeq : S = Q := Finset.eq_of_subset_of_card_le hSQ (by omega)
              rw [hSeq]
              have h0 : nbrsIn G (V \ Q) q₀ = ∅ := Finset.card_eq_zero.mp hq0_0
              have hfull : (listOf q₀).card = r := by
                dsimp only [listOf]
                rw [h0, Finset.image_empty, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]
              have hQ_le := Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hq0Q)
              omega
    exact directListLift_spec G hQV hQc hprop' hHall

/-! ### 5. Lemma 6.3 Case A (Adjacent Pair in `N_V(x)`) & Unified Reduction Driver -/

/-- Pick the `r`-set `Q` in Lemma 6.3 Case A when `N_V(x)` contains an adjacent pair `y₁ ~ y₂`. -/
def highDegAdjSet (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (x y₁ y₂ : Fin N) (r : ℕ) : Finset (Fin N) :=
  let rem := ((nbrsIn G V x \ {y₁, y₂}).sort (· ≤ ·)).take (r - 3)
  insert x (insert y₁ (insert y₂ rem.toFinset))

/-- Specification of Lemma 6.3 Case A: deleting `Q = highDegAdjSet` preserves admissibility
and `directListLift` lifts every proper `r`-coloring of `V \ Q` back to `V`. -/
theorem highDegAdj_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r) (hAdm : IsAdmissibleOn G V r)
    {x y₁ y₂ : Fin N} (hxV : x ∈ V) (hdx : degIn G V x = 2 * r - 2)
    (hy1 : y₁ ∈ nbrsIn G V x) (hy2 : y₂ ∈ nbrsIn G V x) (hy12 : G.Adj y₁ y₂) :
    let Q := highDegAdjSet G V x y₁ y₂ r
    Q ⊆ V ∧ Q.card = r ∧ IsAdmissibleOn G (V \ Q) r ∧
    (∀ c' : Fin N → Fin r, IsProperOn G (V \ Q) r c' →
      ∃ c : Fin N → Fin r, directListLift G V Q c' = some c ∧
        (∀ v ∉ Q, c v = c' v) ∧
        IsProperOn G V r c ∧
        ∀ i : Fin r, (colorClassOn V c i).card = (colorClassOn (V \ Q) c' i).card + 1) := by
  set rem := ((nbrsIn G V x \ {y₁, y₂}).sort (· ≤ ·)).take (r - 3)
  set Q := insert x (insert y₁ (insert y₂ rem.toFinset))
  have hne12 : y₁ ≠ y₂ := G.ne_of_adj hy12
  have hN_sub : nbrsIn G V x ⊆ V := fun w hw => ((mem_nbrsIn G).mp hw).1
  have hxNotN : x ∉ nbrsIn G V x := fun h => G.loopless.irrefl x ((mem_nbrsIn G).mp h).2
  have hrem_sub : rem.toFinset ⊆ nbrsIn G V x \ {y₁, y₂} := fun w hw =>
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hw))
  have hrem_card : rem.toFinset.card = r - 3 := by
    have hnd : rem.Nodup := ((nbrsIn G V x \ {y₁, y₂}).sort_nodup (· ≤ ·)).take
    rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
    have hpair_sub : ({y₁, y₂} : Finset (Fin N)) ⊆ nbrsIn G V x :=
      Finset.insert_subset hy1 (Finset.singleton_subset_iff.mpr hy2)
    rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hne12]
    unfold degIn at hdx; omega
  have hQV : Q ⊆ V := Finset.insert_subset hxV (Finset.insert_subset (hN_sub hy1)
    (Finset.insert_subset (hN_sub hy2) (Subset.trans (Subset.trans hrem_sub Finset.sdiff_subset) hN_sub)))
  have hy2_not_rem : y₂ ∉ rem.toFinset := fun h => (Finset.mem_sdiff.mp (hrem_sub h)).2 (by simp)
  have hy1_not : y₁ ∉ insert y₂ rem.toFinset := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne12, fun h => (Finset.mem_sdiff.mp (hrem_sub h)).2 (by simp)⟩
  have hx_not : x ∉ insert y₁ (insert y₂ rem.toFinset) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => hxNotN (h ▸ hy1), fun h => hxNotN (h ▸ hy2),
           fun h => hxNotN (Finset.sdiff_subset (hrem_sub h))⟩
  have hQc : Q.card = r := by
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy1_not,
        Finset.card_insert_of_notMem hy2_not_rem, hrem_card]; omega
  refine ⟨hQV, hQc, isAdmissibleOn_mono_vertices Finset.sdiff_subset hAdm, fun c' hprop' => ?_⟩
  -- External degrees of vertices in `Q`:
  -- `degIn G (V \ Q) x = r - 1`, every `y ∈ Q.erase x` has `degIn G (V \ Q) y ≤ 1`, and `y₁, y₂` have `degIn G (V \ Q) = 0`!
  have hQ_other_N : ∀ y ∈ Q, y ≠ x → y ∈ nbrsIn G V x := by
    intro y hy hyx
    rcases Finset.mem_insert.mp hy with rfl | h1
    · exact absurd rfl hyx
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact hy1
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact hy2
        · exact Finset.sdiff_subset (hrem_sub h3)
  have hdeg_other_le1 : ∀ y ∈ Q, y ≠ x → degIn G (V \ Q) y ≤ 1 := by
    intro y hy hyx
    have hyN := hQ_other_N y hy hyx
    have hxy := ((mem_nbrsIn G).mp hyN).2
    have hdy_le2 : degIn G V y ≤ 2 := by have := hAdm.1 x hxV y (hN_sub hyN) hxy; omega
    have hspl := degIn_sdiff G hQV y
    have hxQ : x ∈ Q := Finset.mem_insert_self x _
    have hpos : 1 ≤ degIn G Q y := Finset.card_pos.mpr ⟨x, (mem_nbrsIn G).mpr ⟨hxQ, hxy.symm⟩⟩
    omega
  have hdeg_y1_0 : degIn G (V \ Q) y₁ = 0 := by
    have hxy1 := ((mem_nbrsIn G).mp hy1).2
    have hdy_le2 : degIn G V y₁ ≤ 2 := by have := hAdm.1 x hxV y₁ (hN_sub hy1) hxy1; omega
    have hspl := degIn_sdiff G hQV y₁
    have hsub2 : ({x, y₂} : Finset (Fin N)) ⊆ nbrsIn G Q y₁ :=
      Finset.insert_subset ((mem_nbrsIn G).mpr ⟨Finset.mem_insert_self x _, hxy1.symm⟩)
        (Finset.singleton_subset_iff.mpr ((mem_nbrsIn G).mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ _)), hy12⟩))
    have hxy2_ne : x ≠ y₂ := fun h => hxNotN (h ▸ hy2)
    have h2 : 2 ≤ degIn G Q y₁ := by have := Finset.card_le_card hsub2; rw [Finset.card_pair hxy2_ne] at this; exact this
    omega
  have hdeg_x_le : degIn G (V \ Q) x ≤ r - 1 := by
    have hspl := degIn_sdiff G hQV x
    have hsub : Q.erase x ⊆ nbrsIn G Q x := fun y hy =>
      (mem_nbrsIn G).mpr ⟨Finset.mem_of_mem_erase hy, ((mem_nbrsIn G).mp (hQ_other_N y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1)).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_insert_self x _), hQc] at hc
    have hdQ : degIn G Q x = (nbrsIn G Q x).card := rfl
    omega
  set listOf : Fin N → Finset (Fin r) := fun q =>
    (Finset.univ : Finset (Fin r)) \ (nbrsIn G (V \ Q) q).image c'
  have hHall : ∀ S : Finset (Fin N), S ⊆ Q → S.card ≤ (S.biUnion listOf).card := by
    intro S hSQ
    by_cases hS0 : S.card = 0
    · omega
    · by_cases hS1 : S.card = 1
      · obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hle : ((nbrsIn G (V \ Q) q).image c').card ≤ r - 1 := by
          refine le_trans Finset.card_image_le ?_
          by_cases hqx : q = x
          · subst hqx; exact hdeg_x_le
          · have h1 := hdeg_other_le1 q (hSQ hqS) hqx
            change degIn G (V \ Q) q ≤ r - 1; omega
        have hcard : 1 ≤ (listOf q).card := by
          dsimp only [listOf]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        exact le_trans (by omega) (le_trans hcard (Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hqS)))
      · by_cases hSr : S.card < r
        · have hex : ∃ q ∈ S, q ≠ x := by
            by_contra hno; push Not at hno
            have hsub : S ⊆ {x} := fun q hq => Finset.mem_singleton.mpr (hno q hq)
            have := Finset.card_le_card hsub; simp at this; omega
          obtain ⟨q, hqS, hqx⟩ := hex
          have hle : ((nbrsIn G (V \ Q) q).image c').card ≤ 1 :=
            le_trans Finset.card_image_le (hdeg_other_le1 q (hSQ hqS) hqx)
          have hcard : r - 1 ≤ (listOf q).card := by
            dsimp only [listOf]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
          exact le_trans (by omega) (le_trans hcard (Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hqS)))
        · have hSeq : S = Q := Finset.eq_of_subset_of_card_le hSQ (by omega)
          subst hSeq
          have h0 : nbrsIn G (V \ Q) y₁ = ∅ := Finset.card_eq_zero.mp hdeg_y1_0
          have hfull : (listOf y₁).card = r := by
            dsimp only [listOf]
            rw [h0, Finset.image_empty, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]
          have hy1Q : y₁ ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_self y₁ _)
          have hQ_le := Finset.card_le_card (Finset.subset_biUnion_of_mem listOf hy1Q)
          omega
  exact directListLift_spec G hQV hQc hprop' hHall

/-- Base case 1 (`|V| = r`): assign distinct colors `0..r-1` directly. -/
def baseColor1r (V : Finset (Fin N)) (r : ℕ) (hr : 1 ≤ r) : Fin N → Fin r :=
  let vl := V.sort (· ≤ ·)
  fun v =>
    let idx := vl.idxOf v
    if h : idx < r then ⟨idx, h⟩ else ⟨0, hr⟩

lemma baseColor1r_spec (G : SimpleGraph (Fin N)) {V : Finset (Fin N)} {r : ℕ}
    (hr : 1 ≤ r) (hVc : V.card = r) :
    IsEqualOn G V r (baseColor1r V r hr) := by
  set vl := V.sort (· ≤ ·)
  have hlen : vl.length = r := by rw [Finset.length_sort, hVc]
  have hnd : vl.Nodup := V.sort_nodup (· ≤ ·)
  have hiff : ∀ v ∈ V, ∀ i : Fin r, baseColor1r V r hr v = i ↔ v = vl[i.val]'(hlen.symm ▸ i.isLt) := by
    intro v hv i
    have hvvl : v ∈ vl := (Finset.mem_sort (· ≤ ·)).mpr hv
    have hlt : vl.idxOf v < r := hlen ▸ List.idxOf_lt_length_of_mem hvvl
    have hval : baseColor1r V r hr v = ⟨vl.idxOf v, hlt⟩ := by
      unfold baseColor1r; dsimp only; exact dite_eq_left hlt
    rw [hval]
    constructor
    · intro h
      have hidx : vl.idxOf v = i.val := congrArg Fin.val h
      have hget := List.getElem_idxOf (hlen.symm ▸ hlt)
      simpa [hidx] using hget.symm
    · intro rfl
      exact Fin.ext (List.Nodup.idxOf_getElem hnd i.val (hlen.symm ▸ i.isLt))
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv hcol
    have hu1 := (hiff u hu (baseColor1r V r hr u)).mp rfl
    have hv1 := (hiff v hv (baseColor1r V r hr u)).mp hcol.symm
    exact G.ne_of_adj huv (hu1.trans hv1.symm)
  · have hcc : ∀ i : Fin r, (colorClassOn V (baseColor1r V r hr) i).card = 1 := by
      intro i
      set x := vl[i.val]'(hlen.symm ▸ i.isLt)
      have hxV : x ∈ V := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      have heq : colorClassOn V (baseColor1r V r hr) i = {x} := by
        ext v; simp only [colorClassOn, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hv, hc⟩ => (hiff v hv i).mp hc, fun h => h ▸ ⟨hxV, (hiff x hxV i).mpr rfl⟩⟩
      rw [heq, Finset.card_singleton]
    intro i j; rw [hcc i, hcc j]

/-- Base case 3 (Strict Ore `Θ(G[V]) ≤ 2r - 1` on `|V| = r * s`): directly invokes Part I's `strictNode`! -/
def baseColorStrictOre (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r s : ℕ) (hr : 1 ≤ r) : Fin N → Fin r :=
  let (classes, _) := strictNode G V r s V.card
  fun v =>
    let idx := classes.findIdx (fun C => decide (v ∈ C))
    if h : idx < r then ⟨idx, h⟩ else ⟨0, hr⟩

lemma baseColorStrictOre_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hVc : V.card = r * s) (hOre : HasOreOn G V (2 * r - 1)) :
    IsEqualOn G V r (baseColorStrictOre G V r s hr) := by
  have hStrict : HasStrictOreOn G V r := hOre
  have hspec := strictNode_spec G V.card V r s le_rfl hr hs hVc hStrict
  unfold baseColorStrictOre
  cases hres : strictNode G V r s V.card with
  | mk classes nc =>
    rw [hres] at hspec
    dsimp only
    obtain ⟨hC, _⟩ := hspec
    set c : Fin N → Fin r := fun v =>
      let idx := classes.findIdx (fun C => decide (v ∈ C))
      if h : idx < r then ⟨idx, h⟩ else ⟨0, hr⟩
    have hiff : ∀ v ∈ V, ∀ i : Fin r, c v = i ↔ v ∈ classes[i.val]'(hC.len.symm ▸ i.isLt) := by
      intro v hv i
      have hv_ex : ∃ C ∈ classes, decide (v ∈ C) = true := by
        obtain ⟨C, hCm, hvC⟩ := mem_foldr_union.mp (hC.cover.symm ▸ hv)
        exact ⟨C, hCm, decide_eq_true hvC⟩
      set idx := classes.findIdx (fun C => decide (v ∈ C))
      have hidx_lt : idx < classes.length := List.findIdx_lt_length.mpr hv_ex
      have hidx_r : idx < r := hC.len ▸ hidx_lt
      have hv_idx : v ∈ classes[idx]'hidx_lt := by
        simpa using List.findIdx_getElem (p := fun C => decide (v ∈ C)) (xs := classes) (w := hidx_lt)
      have hcv : c v = ⟨idx, hidx_r⟩ := by simp [c, idx, hidx_r]
      constructor
      · intro hci
        have hval : idx = i.val := congrArg Fin.val (hcv.symm.trans hci)
        simpa [hval] using hv_idx
      · intro hvi
        have hval : idx = i.val := by
          by_contra hne
          have hdisj : Disjoint (classes[idx]'hidx_lt) (classes[i.val]'(hC.len.symm ▸ i.isLt)) := by
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hC.disj idx i.val hidx_lt (hC.len.symm ▸ i.isLt) hlt
            · exact (List.pairwise_iff_getElem.mp hC.disj i.val idx (hC.len.symm ▸ i.isLt) hidx_lt hgt).symm
          exact Finset.disjoint_left.mp hdisj hv_idx hvi
        rw [hcv]; exact Fin.ext hval
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv hcol
      have hu1 := (hiff u hu (c u)).mp rfl
      have hv1 := (hiff v hv (c u)).mp hcol.symm
      exact hC.indep _ (List.getElem_mem _) u hu1 v hv1 huv
    · have hcc : ∀ i : Fin r, (colorClassOn V c i).card = s := by
        intro i
        have heq : colorClassOn V c i = classes[i.val]'(hC.len.symm ▸ i.isLt) := by
          ext v; simp only [colorClassOn, Finset.mem_filter]
          exact ⟨fun ⟨hv, hc⟩ => (hiff v hv i).mp hc,
                 fun hvi => ⟨hC.sub _ (List.getElem_mem _) hvi, (hiff v (hC.sub _ (List.getElem_mem _) hvi) i).mpr hvi⟩⟩
        rw [heq]; exact hC.card_eq _ (List.getElem_mem _)
      intro i j; rw [hcc i, hcc j]

/-- Parametric Section 6 solver: given any residual equal-coloring oracle `solveRes` for
irreducible admissible graphs (no vertex of degree `2r - 2`, no `r`-clique, `|V| ≥ 3r`,
`Θ = 2r`), recursively reduces via `lem:fold` and `lem:ports` and lifts back to `(G, V)`!
Counted steps: `(coloring, reductions, pairAugs, strictCalls)`. -/
def section6Solve (r : ℕ) (hr : 3 ≤ r)
    (solveRes : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (_V : Finset (Fin N)) (_s : ℕ), Fin N → Fin r) :
    ℕ → ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], Finset (Fin N) → ℕ → (Fin N → Fin r) × ℕ × ℕ × ℕ
  | 0, _, _, _, _ => (fun _ => ⟨0, by omega⟩, 0, 0, 0)
  | fuel + 1, G, _, V, s =>
    if s ≤ 1 then
      (baseColor1r V r (by omega), 0, 0, 0)
    else if s = 2 then
      (pairColor2r G V r (by omega), 0, r, 0)
    else if decide (∀ u ∈ V, ∀ v ∈ V, G.Adj u v → degIn G V u + degIn G V v ≤ 2 * r - 1) then
      (baseColorStrictOre G V r s (by omega), 0, 0, 1)
    else
      -- Try Lemma 6.3 (`lem:fold`): find vertex `x ∈ V` of degree `2 * r - 2`
      match (V.sort (· ≤ ·)).find? (fun x => decide (degIn G V x = 2 * r - 2)) with
      | some x =>
        let nl := (nbrsIn G V x).sort (· ≤ ·)
        match nl.findSome? (fun y₁ => (nl.find? (fun y₂ => decide (G.Adj y₁ y₂))).map (fun y₂ => (y₁, y₂))) with
        | some (y₁, y₂) =>
          let Q := highDegAdjSet G V x y₁ y₂ r
          let (c', red, pa, sc) := section6Solve r hr solveRes fuel G (V \ Q) (s - 1)
          let c := (directListLift G V Q c').getD c'
          (c, red + 1, pa, sc)
        | none =>
          let ps := pairConsecutive nl
          let Qdel := insert x (ps.map Prod.snd).toFinset
          let G' := foldGraph G ps
          let (c', red, pa, sc) := section6Solve r hr solveRes fuel G' (V \ Qdel) (s - 1)
          let c := (liftFold G V x ps r c').getD c'
          (c, red + 1, pa, sc)
      | none =>
        -- Try Lemma 6.4 (`lem:ports`): find an `r`-clique `Q`
        match findRClique G V r with
        | some Q =>
          let G' := portGraph G V Q r
          let (c', red, pa, sc) := section6Solve r hr solveRes fuel G' (V \ Q) (s - 1)
          let c := (directListLift G V Q c').getD c'
          (c, red + 1, pa, sc)
        | none =>
          (solveRes G V s, 0, 0, 0)

/-- Full specification of `section6Solve`!
In particular:
- If `maxDegCap` holds (`d ≥ r` and `∀ v ∈ V, degIn G V v ≤ d` with `d < 2 * r - 2` when `r = 4, d = 4`),
  the degree cap `≤ d` is preserved through EVERY reduction step!
- Every irreducible residual call satisfies `IsAdmissibleOn G_res V_res r`, `3 ≤ s_res`,
  `∀ v ∈ V_res, degIn G_res V_res v ≤ 2 * r - 3`, and `∀ Q ⊆ V_res, Q.card = r → ¬ IsCliqueIn G_res Q`! -/
theorem section6Solve_spec (r : ℕ) (hr : 3 ≤ r) (dCap : ℕ) (hdCap : r ≤ dCap)
    (solveRes : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], Finset (Fin N) → ℕ → Fin N → Fin r)
    (hRes : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V : Finset (Fin N)) (s : ℕ),
      3 ≤ s → V.card = r * s → IsAdmissibleOn G V r →
      (∀ v ∈ V, degIn G V v ≤ 2 * r - 3) →
      (∀ v ∈ V, degIn G V v ≤ dCap) →
      (∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q) →
      IsEqualOn G V r (solveRes G V s)) :
    ∀ (fuel : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V : Finset (Fin N)) (s : ℕ),
      s ≤ fuel → 1 ≤ s → V.card = r * s → IsAdmissibleOn G V r →
      (∀ v ∈ V, degIn G V v ≤ dCap) →
      let (c, red, pa, sc) := section6Solve r hr solveRes fuel G V s
      IsEqualOn G V r c ∧ red ≤ s ∧ pa ≤ r ∧ sc ≤ 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ s hle hs _ _ _; omega
  | succ fuel ih =>
    intro G _ V s hle hs hVc hAdm hCap
    dsimp only [section6Solve]
    by_cases hs1 : s ≤ 1
    · simp only [hs1, ↓reduceIte]
      have hs_eq : s = 1 := by omega
      exact ⟨baseColor1r_spec G (by omega) (by rw [hVc, hs_eq, mul_one]), by omega, Nat.zero_le _, Nat.zero_le _⟩
    · simp only [hs1, ↓reduceIte]
      by_cases hs2 : s = 2
      · simp only [hs2, ↓reduceIte]
        exact ⟨pairColor2r_spec G (by omega) (by rw [hVc, hs2, mul_comm]) hAdm, Nat.zero_le _, le_rfl, Nat.zero_le _⟩
      · simp only [hs2, ↓reduceIte]
        have hs3 : 3 ≤ s := by omega
        by_cases hstr : ∀ u ∈ V, ∀ v ∈ V, G.Adj u v → degIn G V u + degIn G V v ≤ 2 * r - 1
        · simp only [decide_eq_true hstr, ↓reduceIte]
          exact ⟨baseColorStrictOre_spec G (by omega) hs hVc hstr, Nat.zero_le _, Nat.zero_le _, le_rfl⟩
        · simp only [decide_eq_false hstr, Bool.false_eq_true, ↓reduceIte]
          cases hfx : (V.sort (· ≤ ·)).find? (fun x => decide (degIn G V x = 2 * r - 2)) with
          | some x =>
            dsimp only
            have hxV : x ∈ V := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hfx)
            have hdx : degIn G V x = 2 * r - 2 := by simpa using List.find?_some hfx
            -- Note: since `degIn G V x = 2 * r - 2 ≤ dCap`, we have `2 * r - 2 ≤ dCap`!
            have hdCap_ge : 2 * r - 2 ≤ dCap := by have := hCap x hxV; omega
            set nl := (nbrsIn G V x).sort (· ≤ ·)
            cases hpair : nl.findSome? (fun y₁ => (nl.find? (fun y₂ => decide (G.Adj y₁ y₂))).map (fun y₂ => (y₁, y₂))) with
            | some yy =>
              obtain ⟨y₁, y₂⟩ := yy
              dsimp only
              obtain ⟨y₁', hy1'_m, hmap⟩ := List.exists_of_findSome?_eq_some hpair
              cases hfy2 : nl.find? (fun y₂ => decide (G.Adj y₁' y₂)) with
              | none => simp [hfy2] at hmap
              | some y₂' =>
                rw [hfy2] at hmap; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
                obtain ⟨h1, h2⟩ := hmap
                rw [h1] at hfy2 hy1'_m
                rw [h2] at hfy2
                have hy1 : y₁ ∈ nbrsIn G V x := (Finset.mem_sort (· ≤ ·)).mp hy1'_m
                have hy2 : y₂ ∈ nbrsIn G V x := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hfy2)
                have hy12 : G.Adj y₁ y₂ := by simpa using List.find?_some hfy2
                obtain ⟨hQV, hQc, hAdm', hLift⟩ := highDegAdj_spec G hr hAdm hxV hdx hy1 hy2 hy12
                set Q := highDegAdjSet G V x y₁ y₂ r
                have hcard' : (V \ Q).card = r * (s - 1) := by
                  rw [Finset.card_sdiff_of_subset hQV, hVc, hQc]
                  have : r * (s - 1) + r = r * s := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
                  omega
                have hCap' : ∀ v ∈ V \ Q, degIn G (V \ Q) v ≤ dCap := fun v hv =>
                  le_trans (degIn_mono G Finset.sdiff_subset v) (hCap v (Finset.sdiff_subset hv))
                have hrec := ih G (V \ Q) (s - 1) (by omega) (by omega) hcard' hAdm' hCap'
                cases hres : section6Solve r hr solveRes fuel G (V \ Q) (s - 1) with
                | mk c' rest =>
                  obtain ⟨red, pa, sc⟩ := rest
                  rw [hres] at hrec; dsimp only
                  obtain ⟨heq', hred, hpa, hsc⟩ := hrec
                  obtain ⟨c, hdl, _, hprop, hcnt⟩ := hLift c' heq'.1
                  rw [hdl]; dsimp only [Option.getD_some]
                  exact ⟨⟨hprop, fun i j => by rw [hcnt i, hcnt j, heq'.2 i j]⟩, by omega, hpa, hsc⟩
            | none =>
              dsimp only
              have hind : IsIndep G (nbrsIn G V x) := by
                intro y₁ hy1 y₂ hy2 hadj
                have h1 := List.findSome?_eq_none_iff.mp hpair y₁ ((Finset.mem_sort (· ≤ ·)).mpr hy1)
                cases hfy2 : nl.find? (fun w => decide (G.Adj y₁ w)) with
                | some _ => simp [hfy2] at h1
                | none =>
                  have := List.find?_eq_none.mp hfy2 y₂ ((Finset.mem_sort (· ≤ ·)).mpr hy2)
                  simp [hadj] at this
              obtain ⟨hQdel, hQcard, hAdm', hLift⟩ := foldIndep_spec G hr hAdm hxV hdx hind
              set ps := pairConsecutive nl
              set Qdel := insert x (ps.map Prod.snd).toFinset
              set G' := foldGraph G ps
              have hcard' : (V \ Qdel).card = r * (s - 1) := by
                rw [Finset.card_sdiff_of_subset hQdel, hVc, hQcard]
                have : r * (s - 1) + r = r * s := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
                omega
              have hCap' : ∀ v ∈ V \ Qdel, degIn G' (V \ Qdel) v ≤ dCap := fun v hv =>
                le_trans (degIn_le_two_r_sub_two_of_admissible (by omega) hAdm' hv) hdCap_ge
              have hrec := ih G' (V \ Qdel) (s - 1) (by omega) (by omega) hcard' hAdm' hCap'
              cases hres : section6Solve r hr solveRes fuel G' (V \ Qdel) (s - 1) with
              | mk c' rest =>
                obtain ⟨red, pa, sc⟩ := rest
                rw [hres] at hrec; dsimp only
                obtain ⟨heq', hred, hpa, hsc⟩ := hrec
                obtain ⟨c, hlf, hprop, hcnt⟩ := hLift c' heq'.1
                rw [hlf]; dsimp only [Option.getD_some]
                exact ⟨⟨hprop, fun i j => by rw [hcnt i, hcnt j, heq'.2 i j]⟩, by omega, hpa, hsc⟩
          | none =>
            dsimp only
            have hdeg_le : ∀ v ∈ V, degIn G V v ≤ 2 * r - 3 := by
              intro v hv
              have hle2 := degIn_le_two_r_sub_two_of_admissible (by omega) hAdm hv
              have hne := List.find?_eq_none.mp hfx v ((Finset.mem_sort (· ≤ ·)).mpr hv)
              simp only [decide_eq_true_eq] at hne; omega
            cases hcl : findRClique G V r with
            | some Q =>
              dsimp only
              obtain ⟨hQV, hQc, hQcl⟩ := (findRClique_spec G (by omega) hAdm.1).1 Q hcl
              obtain ⟨hAdm', hDeg', hLift⟩ := cliquePorts_spec G hr hAdm hQV hQc hQcl
              set G' := portGraph G V Q r
              have hcard' : (V \ Q).card = r * (s - 1) := by
                rw [Finset.card_sdiff_of_subset hQV, hVc, hQc]
                have : r * (s - 1) + r = r * s := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hs]
                omega
              have hCap' : ∀ v ∈ V \ Q, degIn G' (V \ Q) v ≤ dCap := fun v hv => by
                have h1 := hDeg' v hv
                have h2 := hCap v (Finset.sdiff_subset hv)
                change degIn (portGraph G V Q r) (V \ Q) v ≤ dCap
                omega
              have hrec := ih G' (V \ Q) (s - 1) (by omega) (by omega) hcard' hAdm' hCap'
              cases hres : section6Solve r hr solveRes fuel G' (V \ Q) (s - 1) with
              | mk c' rest =>
                obtain ⟨red, pa, sc⟩ := rest
                rw [hres] at hrec; dsimp only
                obtain ⟨heq', hred, hpa, hsc⟩ := hrec
                obtain ⟨c, hdl, _, hprop, hcnt⟩ := hLift c' heq'.1
                rw [hdl]; dsimp only [Option.getD_some]
                exact ⟨⟨hprop, fun i j => by rw [hcnt i, hcnt j, heq'.2 i j]⟩, by omega, hpa, hsc⟩
            | none =>
              dsimp only
              have hnoCl : ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q := fun Q hQV hQc hQcl => by
                have := (findRClique_spec G (by omega) hAdm.1).2 ⟨Q, hQV, hQc, hQcl⟩
                rw [hcl] at this; simp at this
              exact ⟨hRes G V s hs3 hVc hAdm hdeg_le hCap hnoCl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

end EqualityReduce

end KKMS
