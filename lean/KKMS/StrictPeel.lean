module

public import KKMS.Basic

@[expose] public section

/-!
# Pendant Clique Peeling (`Lemma 2.3`, `lem:peel`)

Implements deterministic partition-refinement detection of a pendant `K_k` (a `k`-clique
`Q ⊆ V` with one attachment vertex `a ∈ Q` of degree `k` and `k - 1` vertices of degree
`k - 1` having identical closed neighborhood `Q`), proves both soundness and completeness
(so `findPendantClique = none` rules out any pendant `K_k`, needed by Section 4.2), and
proves coloring extension from `V \ Q` back to `V`.
-/

namespace KKMS

open SimpleGraph Finset

section PendantPeel

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- A `k`-clique `Q ⊆ V` with attachment vertex `a ∈ Q` having exactly one edge out of `Q`,
and all other vertices in `Q` having no edges out of `Q`. -/
structure IsPendantClique (V Q : Finset (Fin N)) (a : Fin N) (k : ℕ) : Prop where
  subset : Q ⊆ V
  card_eq : Q.card = k
  att_mem : a ∈ Q
  isClique : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.Adj x y
  att_deg : degIn G V a = k
  other_deg : ∀ u ∈ Q.erase a, degIn G V u = k - 1

/-- Every non-attachment vertex of a pendant clique has no neighbors in `V \ Q`. -/
lemma IsPendantClique.other_no_ext {V Q : Finset (Fin N)} {a : Fin N} {k : ℕ}
    (hP : IsPendantClique G V Q a k) {u : Fin N} (hu : u ∈ Q.erase a) :
    ∀ w ∈ V \ Q, ¬ G.Adj u w := by
  intro w hw hadj
  have huQ : u ∈ Q := (mem_erase.mp hu).2
  have hQ_sub : Q.erase u ⊆ nbrsIn G Q u := by
    intro y hy
    rw [mem_nbrsIn]
    exact ⟨(mem_erase.mp hy).2, hP.isClique u huQ y (mem_erase.mp hy).2 (Ne.symm (mem_erase.mp hy).1)⟩
  have hdegQ : k - 1 ≤ degIn G Q u := by
    have hcard := Finset.card_le_card hQ_sub
    rw [Finset.card_erase_of_mem huQ, hP.card_eq] at hcard
    exact hcard
  have hdegExt : 1 ≤ degIn G (V \ Q) u :=
    Finset.card_pos.mpr ⟨w, (mem_nbrsIn G).mpr ⟨hw, hadj⟩⟩
  have hsum := degIn_sdiff G hP.subset u
  have hdu := hP.other_deg u hu
  omega

/-- The attachment vertex of a pendant clique has at most one neighbor in `V \ Q`
(in fact exactly one). -/
lemma IsPendantClique.att_ext_deg_eq_one {V Q : Finset (Fin N)} {a : Fin N} {k : ℕ}
    (hP : IsPendantClique G V Q a k) :
    degIn G (V \ Q) a = 1 := by
  have hQ_eq : nbrsIn G Q a = Q.erase a := by
    ext y
    simp only [mem_nbrsIn, mem_erase]
    constructor
    · rintro ⟨hyQ, hay⟩
      exact ⟨fun heq => G.loopless.irrefl a (heq ▸ hay), hyQ⟩
    · rintro ⟨hne, hyQ⟩
      exact ⟨hyQ, hP.isClique a hP.att_mem y hyQ (Ne.symm hne)⟩
  have hdegQ : degIn G Q a = k - 1 := by
    unfold degIn
    rw [hQ_eq, Finset.card_erase_of_mem hP.att_mem, hP.card_eq]
  have hsum := degIn_sdiff G hP.subset a
  have hda := hP.att_deg
  have hk1 : 1 ≤ k := by
    rw [← hP.card_eq]
    exact Finset.card_pos.mpr ⟨a, hP.att_mem⟩
  omega

/-- One refinement step splitting each block `B` according to membership of `v` in the closed
neighborhood of each `u ∈ B`. -/
def refineStep (v : Fin N) (blocks : List (Finset (Fin N))) : List (Finset (Fin N)) :=
  blocks.flatMap fun B =>
    let B1 := B.filter (fun u => u = v ∨ G.Adj u v)
    let B2 := B.filter (fun u => ¬ (u = v ∨ G.Adj u v))
    (if B1.Nonempty then [B1] else []) ++ (if B2.Nonempty then [B2] else [])

/-- Full partition refinement of `D` across a list of splitter vertices `vs`. -/
def refineBlocks (vs : List (Fin N)) (blocks : List (Finset (Fin N))) :
    List (Finset (Fin N)) :=
  vs.foldl (fun acc v => refineStep G v acc) blocks

lemma mem_refineStep_iff (v : Fin N) (blocks : List (Finset (Fin N))) (B' : Finset (Fin N)) :
    B' ∈ refineStep G v blocks ↔
      ∃ B ∈ blocks, B'.Nonempty ∧
        (B' = B.filter (fun u => u = v ∨ G.Adj u v) ∨
         B' = B.filter (fun u => ¬ (u = v ∨ G.Adj u v))) := by
  unfold refineStep
  simp only [List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨B, hB, h1 | h2⟩
    · split_ifs at h1 with hne
      · simp only [List.mem_singleton] at h1
        exact ⟨B, hB, h1 ▸ hne, Or.inl h1⟩
      · simp at h1
    · split_ifs at h2 with hne
      · simp only [List.mem_singleton] at h2
        exact ⟨B, hB, h2 ▸ hne, Or.inr h2⟩
      · simp at h2
  · rintro ⟨B, hB, hne, rfl | rfl⟩
    · exact ⟨B, hB, Or.inl (by simp only [hne, ↓reduceIte, List.mem_singleton])⟩
    · exact ⟨B, hB, Or.inr (by simp only [hne, ↓reduceIte, List.mem_singleton])⟩

/-- Partition-refinement invariant: blocks cover `D`, are nonempty, pairwise disjoint,
and two elements of `D` share a block iff they agree on `u = v ∨ G.Adj u v` for all
splitters `v ∈ vs`. -/
lemma refineBlocks_inv (D : Finset (Fin N)) (vs : List (Fin N)) :
    let init := if D.Nonempty then [D] else []
    let out := refineBlocks G vs init
    (∀ B ∈ out, B.Nonempty ∧ B ⊆ D) ∧
    (∀ u ∈ D, ∃ B ∈ out, u ∈ B) ∧
    (∀ B ∈ out, ∀ u ∈ B, ∀ w ∈ B, ∀ v ∈ vs,
      (u = v ∨ G.Adj u v) ↔ (w = v ∨ G.Adj w v)) ∧
    (∀ B ∈ out, ∀ u ∈ B, ∀ w ∈ D,
      (∀ v ∈ vs, (u = v ∨ G.Adj u v) ↔ (w = v ∨ G.Adj w v)) → w ∈ B) := by
  induction vs using List.reverseRecOn with
  | nil =>
    simp only [refineBlocks, List.foldl_nil]
    split_ifs with hD
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact ⟨hD, Subset.rfl⟩
      · intro u hu; exact ⟨D, List.mem_singleton.mpr rfl, hu⟩
      · intro _ _ _ _ _ _ _ hv; simp at hv
      · intro B hB _ _ w hw _; simp only [List.mem_singleton] at hB; subst hB; exact hw
    · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      subst hDe
      simp
  | append_singleton vs v ih =>
    intro init
    dsimp only [refineBlocks] at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := vs.foldl (fun acc v => refineStep G v acc) init
    obtain ⟨hsub, hcov, hagree, hcomplete⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B' hB'
      obtain ⟨B, hB, hne, rfl | rfl⟩ := (mem_refineStep_iff G v prev B').mp hB'
      · exact ⟨hne, Subset.trans (Finset.filter_subset _ B) (hsub B hB).2⟩
      · exact ⟨hne, Subset.trans (Finset.filter_subset _ B) (hsub B hB).2⟩
    · intro u hu
      obtain ⟨B, hB, huB⟩ := hcov u hu
      by_cases hp : u = v ∨ G.Adj u v
      · refine ⟨B.filter (fun z => z = v ∨ G.Adj z v), ?_, Finset.mem_filter.mpr ⟨huB, hp⟩⟩
        rw [mem_refineStep_iff]
        exact ⟨B, hB, ⟨u, Finset.mem_filter.mpr ⟨huB, hp⟩⟩, Or.inl rfl⟩
      · refine ⟨B.filter (fun z => ¬ (z = v ∨ G.Adj z v)), ?_, Finset.mem_filter.mpr ⟨huB, hp⟩⟩
        rw [mem_refineStep_iff]
        exact ⟨B, hB, ⟨u, Finset.mem_filter.mpr ⟨huB, hp⟩⟩, Or.inr rfl⟩
    · intro B' hB' u hu w hw x hx
      obtain ⟨B, hB, _, rfl | rfl⟩ := (mem_refineStep_iff G v prev B').mp hB'
      · rw [Finset.mem_filter] at hu hw
        rcases List.mem_append.mp hx with hxv | hxv
        · exact hagree B hB u hu.1 w hw.1 x hxv
        · simp only [List.mem_singleton] at hxv; subst hxv
          exact ⟨fun _ => hw.2, fun _ => hu.2⟩
      · rw [Finset.mem_filter] at hu hw
        rcases List.mem_append.mp hx with hxv | hxv
        · exact hagree B hB u hu.1 w hw.1 x hxv
        · simp only [List.mem_singleton] at hxv; subst hxv
          exact ⟨fun h => absurd h hu.2, fun h => absurd h hw.2⟩
    · intro B' hB' u hu w hw hall
      obtain ⟨B, hB, _, rfl | rfl⟩ := (mem_refineStep_iff G v prev B').mp hB'
      · rw [Finset.mem_filter] at hu ⊢
        have hwB : w ∈ B := hcomplete B hB u hu.1 w hw (fun x hx => hall x (List.mem_append_left _ hx))
        have hvv := hall v (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        exact ⟨hwB, hvv.mp hu.2⟩
      · rw [Finset.mem_filter] at hu ⊢
        have hwB : w ∈ B := hcomplete B hB u hu.1 w hw (fun x hx => hall x (List.mem_append_left _ hx))
        have hvv := hall v (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        exact ⟨hwB, fun hw' => hu.2 (hvv.mpr hw')⟩

/-- Check whether a candidate block `B` of degree-`(k-1)` vertices forms a pendant `K_k`. -/
def checkPendantBlock (V : Finset (Fin N)) (k : ℕ) (B : Finset (Fin N)) :
    Option (Finset (Fin N) × Fin N) :=
  if B.card = k - 1 then
    match B.sort (· ≤ ·) with
    | [] => none
    | u :: _ =>
      let cl := closedNbrsIn G V {u}
      let extra := cl \ B
      match extra.sort (· ≤ ·) with
      | [a] => if degIn G V a = k then some (insert a B, a) else none
      | _ => none
  else none

/-- Deterministic `O(p^2)` search for a pendant `K_k` in `V` (Lemma 2.3). -/
def findPendantClique (V : Finset (Fin N)) (k : ℕ) : Option (Finset (Fin N) × Fin N) :=
  let D := V.filter (fun u => degIn G V u = k - 1)
  let init := if D.Nonempty then [D] else []
  let blocks := refineBlocks G (V.sort (· ≤ ·)) init
  blocks.findSome? (checkPendantBlock G V k)

/-- Soundness of `findPendantClique` (Lemma 2.3): any returned `(Q, a)` is a valid pendant
`K_k` in `V`. -/
lemma findPendantClique_sound {V : Finset (Fin N)} {k : ℕ} (hk : 2 ≤ k)
    {Q : Finset (Fin N)} {a : Fin N}
    (hres : findPendantClique G V k = some (Q, a)) :
    IsPendantClique G V Q a k := by
  unfold findPendantClique at hres
  set D := V.filter (fun u => degIn G V u = k - 1)
  set init := if D.Nonempty then [D] else []
  set vs := V.sort (· ≤ ·)
  set blocks := refineBlocks G vs init
  obtain ⟨B, hB, hcheck⟩ := List.exists_of_findSome?_eq_some hres
  obtain ⟨hsub, _, hagree, _⟩ := refineBlocks_inv G D vs
  have hBD : B ⊆ D := (hsub B hB).2
  unfold checkPendantBlock at hcheck
  split_ifs at hcheck with hcard
  · cases hsort : B.sort (· ≤ ·) with
    | nil => simp [hsort] at hcheck
    | cons u rest =>
      simp only [hsort] at hcheck
      have huB : u ∈ B := (Finset.mem_sort (· ≤ ·)).mp (by simp [hsort])
      have huD : u ∈ D := hBD huB
      have huV : u ∈ V := (Finset.mem_filter.mp huD).1
      have hdu : degIn G V u = k - 1 := (Finset.mem_filter.mp huD).2
      set cl := closedNbrsIn G V {u}
      set extra := cl \ B
      -- Every vertex of `B` has identical closed neighborhood `cl` in `V`
      have hcl_eq : ∀ w ∈ B, closedNbrsIn G V {w} = cl := by
        intro w hw
        ext v
        simp only [cl, closedNbrsIn, mem_filter, mem_singleton, exists_eq_left]
        constructor
        · rintro ⟨hvV, hrel⟩
          have hv_vs : v ∈ vs := (Finset.mem_sort (· ≤ ·)).mpr hvV
          have hiff := hagree B hB w hw u huB v hv_vs
          have hrel' : w = v ∨ G.Adj w v := by
            rcases hrel with rfl | hAdj
            · exact Or.inl rfl
            · exact Or.inr hAdj
          have hu' := hiff.mp hrel'
          exact ⟨hvV, hu'.imp Eq.symm id⟩
        · rintro ⟨hvV, hrel⟩
          have hv_vs : v ∈ vs := (Finset.mem_sort (· ≤ ·)).mpr hvV
          have hiff := hagree B hB u huB w hw v hv_vs
          have hrel' : u = v ∨ G.Adj u v := by
            rcases hrel with rfl | hAdj
            · exact Or.inl rfl
            · exact Or.inr hAdj
          have hw' := hiff.mp hrel'
          exact ⟨hvV, hw'.imp Eq.symm id⟩
      have hB_sub_cl : B ⊆ cl := by
        intro w hw
        rw [← hcl_eq w hw]
        simp only [closedNbrsIn, mem_filter, mem_singleton]
        exact ⟨(Finset.mem_filter.mp (hBD hw)).1, Or.inl trivial⟩
      cases hextra : extra.sort (· ≤ ·) with
      | nil => simp [cl, extra, hextra] at hcheck
      | cons a' tail =>
        cases tail with
        | cons _ _ => simp [cl, extra, hextra] at hcheck
        | nil =>
          simp only [cl, extra, hextra] at hcheck
          split_ifs at hcheck with hda'
          simp only [Option.some.injEq, Prod.mk.injEq] at hcheck
          obtain ⟨rfl, rfl⟩ := hcheck
          have ha_extra : a' ∈ extra := (Finset.mem_sort (· ≤ ·)).mp (by simp [hextra])
          have ha_cl : a' ∈ cl := (Finset.mem_sdiff.mp ha_extra).1
          have ha_notB : a' ∉ B := (Finset.mem_sdiff.mp ha_extra).2
          have ha_V : a' ∈ V := (Finset.mem_filter.mp ha_cl).1
          have hextra_eq : extra = {a'} := by
            ext x
            rw [← Finset.mem_sort (· ≤ ·), hextra]
            simp
          have hcl_eq_Q : cl = insert a' B := by
            have h1 : extra ∪ B = cl := Finset.sdiff_union_of_subset hB_sub_cl
            rw [hextra_eq, Finset.singleton_union] at h1
            exact h1.symm
          refine ⟨?_, ?_, ?_, ?_, hda', ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxB
            · exact ha_V
            · exact (Finset.mem_filter.mp (hBD hxB)).1
          · rw [Finset.card_insert_of_notMem ha_notB, hcard]; omega
          · exact Finset.mem_insert_self a' B
          · intro x hx y hy hne
            rcases Finset.mem_insert.mp hx with rfl | hxB
            · rcases Finset.mem_insert.mp hy with rfl | hyB
              · exact absurd rfl hne
              · have hx_cl : x ∈ closedNbrsIn G V {y} := by
                  rw [hcl_eq y hyB, hcl_eq_Q]; exact Finset.mem_insert_self x B
                simp only [closedNbrsIn, mem_filter, mem_singleton, exists_eq_left] at hx_cl
                rcases hx_cl.2 with rfl | hadj
                · exact absurd rfl hne
                · exact hadj.symm
            · have hy_cl : y ∈ closedNbrsIn G V {x} := by
                rw [hcl_eq x hxB, hcl_eq_Q]; exact hy
              simp only [closedNbrsIn, mem_filter, mem_singleton, exists_eq_left] at hy_cl
              rcases hy_cl.2 with rfl | hadj
              · exact absurd rfl hne
              · exact hadj
          · intro w hw
            rw [Finset.erase_insert ha_notB] at hw
            exact (Finset.mem_filter.mp (hBD hw)).2

/-- Completeness of `findPendantClique` (Lemma 2.3): if `V` contains ANY pendant `K_k`,
then `findPendantClique G V k` succeeds (`isSome`). -/
lemma findPendantClique_complete {V Q : Finset (Fin N)} {a : Fin N} {k : ℕ} (hk : 2 ≤ k)
    (hP : IsPendantClique G V Q a k) :
    (findPendantClique G V k).isSome := by
  unfold findPendantClique
  set D := V.filter (fun u => degIn G V u = k - 1)
  set init := if D.Nonempty then [D] else []
  set vs := V.sort (· ≤ ·)
  set blocks := refineBlocks G vs init
  obtain ⟨hsub, hcov, hagree, hcomplete⟩ := refineBlocks_inv G D vs
  -- Pick any `u₀ ∈ Q.erase a`
  have hQea_card : (Q.erase a).card = k - 1 := by
    rw [Finset.card_erase_of_mem hP.att_mem, hP.card_eq]
  have hQea_ne : (Q.erase a).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hQea_ne
  have hu₀D : u₀ ∈ D :=
    Finset.mem_filter.mpr ⟨hP.subset (Finset.mem_erase.mp hu₀).2, hP.other_deg u₀ hu₀⟩
  obtain ⟨B, hB, hu₀B⟩ := hcov u₀ hu₀D
  -- Every vertex `w ∈ Q.erase a` has closed neighborhood `Q` in `V`
  have hcl_Q : ∀ w ∈ Q.erase a, closedNbrsIn G V {w} = Q := by
    intro w hw
    have hwQ : w ∈ Q := (Finset.mem_erase.mp hw).2
    ext v
    simp only [closedNbrsIn, mem_filter, mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hvV, rfl | hadj⟩
      · exact hwQ
      · by_contra hvQ
        exact hP.other_no_ext G hw v (Finset.mem_sdiff.mpr ⟨hvV, hvQ⟩) hadj
    · intro hvQ
      refine ⟨hP.subset hvQ, ?_⟩
      by_cases hvw : v = w
      · exact Or.inl hvw
      · exact Or.inr (hP.isClique w hwQ v hvQ (Ne.symm hvw))
  -- Therefore `B = Q.erase a`!
  have hB_eq : B = Q.erase a := by
    ext w
    constructor
    · intro hwB
      have hwD : w ∈ D := (hsub B hB).2 hwB
      have hwV : w ∈ V := (Finset.mem_filter.mp hwD).1
      have hdw : degIn G V w = k - 1 := (Finset.mem_filter.mp hwD).2
      have hw_vs : w ∈ vs := (Finset.mem_sort (· ≤ ·)).mpr hwV
      have hiff := hagree B hB w hwB u₀ hu₀B w hw_vs
      have hu₀_rel : u₀ = w ∨ G.Adj u₀ w := hiff.mp (Or.inl rfl)
      have hwQ : w ∈ Q := by
        rw [← hcl_Q u₀ hu₀]
        simp only [closedNbrsIn, mem_filter, mem_singleton, exists_eq_left]
        exact ⟨hwV, hu₀_rel.imp Eq.symm id⟩
      have hwa : w ≠ a := by
        intro hEq; subst hEq
        have := hP.att_deg
        omega
      exact Finset.mem_erase.mpr ⟨hwa, hwQ⟩
    · intro hw
      have hwD : w ∈ D :=
        Finset.mem_filter.mpr ⟨hP.subset (Finset.mem_erase.mp hw).2, hP.other_deg w hw⟩
      apply hcomplete B hB u₀ hu₀B w hwD
      intro v hv_vs
      have hvV : v ∈ V := (Finset.mem_sort (· ≤ ·)).mp hv_vs
      have h1 : (u₀ = v ∨ G.Adj u₀ v) ↔ v ∈ Q := by
        rw [← hcl_Q u₀ hu₀]
        simp only [closedNbrsIn, mem_filter, mem_singleton, exists_eq_left, hvV, true_and]
        exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
      have h2 : (w = v ∨ G.Adj w v) ↔ v ∈ Q := by
        rw [← hcl_Q w hw]
        simp only [closedNbrsIn, mem_filter, mem_singleton, exists_eq_left, hvV, true_and]
        exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
      exact h1.trans h2.symm
  -- Hence `checkPendantBlock G V k B` returns `some (Q, a)`!
  have hcheck_some : (checkPendantBlock G V k B).isSome := by
    unfold checkPendantBlock
    simp only [hB_eq, hQea_card, ↓reduceIte]
    cases hsort : (Q.erase a).sort (· ≤ ·) with
    | nil =>
      exfalso
      have : u₀ ∈ (Q.erase a).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hu₀
      simp [hsort] at this
    | cons u rest =>
      have huQea : u ∈ Q.erase a := (Finset.mem_sort (· ≤ ·)).mp (by simp [hsort])
      have hcl : closedNbrsIn G V {u} = Q := hcl_Q u huQea
      have hextra : closedNbrsIn G V {u} \ Q.erase a = {a} := by
        rw [hcl]
        ext x
        simp only [mem_sdiff, mem_erase, mem_singleton]
        constructor
        · rintro ⟨hxQ, hnot⟩
          by_contra hne
          exact hnot ⟨hne, hxQ⟩
        · rintro rfl
          exact ⟨hP.att_mem, fun h => h.1 rfl⟩
      have hextra_sort : (closedNbrsIn G V {u} \ Q.erase a).sort (· ≤ ·) = [a] := by
        rw [hextra]
        simp
      simp [hextra_sort, hP.att_deg]
  rw [Option.isSome_iff_exists] at hcheck_some ⊢
  obtain ⟨res, hres⟩ := hcheck_some
  cases hfind : blocks.findSome? (checkPendantBlock G V k) with
  | none =>
    exfalso
    have hnone := List.findSome?_eq_none_iff.mp hfind B hB
    rw [hres] at hnone
    cases hnone
  | some ans => exact ⟨ans, rfl⟩

/-! ### Coloring Extension across a Peeled Pendant Clique -/

/-- A partition of `V` into `k` pairwise disjoint independent `s`-subsets. -/
structure EqualClasses (V : Finset (Fin N)) (k s : ℕ) where
  cls : Fin k → Finset (Fin N)
  sub : ∀ i : Fin k, cls i ⊆ V
  card_eq : ∀ i : Fin k, (cls i).card = s
  indep : ∀ i : Fin k, IsIndep G (cls i)
  disj : ∀ i j : Fin k, i ≠ j → Disjoint (cls i) (cls j)
  cover : (Finset.univ : Finset (Fin k)).biUnion cls = V

/-- Extend an equal coloring `C'` of `V \ Q` (sizes `s - 1`) across a pendant `K_k` `Q`
to an equal coloring of `V` (sizes `s`). -/
def extendPendantClique {V Q : Finset (Fin N)} {a : Fin N} {k s : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (hP : IsPendantClique G V Q a k)
    (C' : EqualClasses G (V \ Q) k (s - 1)) : EqualClasses G V k s :=
  -- Find a color `i₀` whose class contains no neighbor of `a`
  let safeColors : Finset (Fin k) :=
    Finset.univ.filter (fun i => ∀ w ∈ C'.cls i, ¬ G.Adj a w)
  have hsafe_ne : safeColors.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    -- Every color `i : Fin k` has a neighbor of `a` in `C'.cls i`, giving `≥ k` distinct
    -- neighbors of `a` in `V \ Q`, contradicting `degIn G (V \ Q) a = 1` and `k ≥ 2`!
    have hex : ∀ i : Fin k, ∃ w ∈ C'.cls i, G.Adj a w := by
      intro i
      by_contra hnone
      push Not at hnone
      have hi : i ∈ safeColors := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnone⟩
      simp [hemp] at hi
    -- Pick two distinct colors `0` and `1`
    obtain ⟨w0, hw0, hadj0⟩ := hex ⟨0, by omega⟩
    obtain ⟨w1, hw1, hadj1⟩ := hex ⟨1, by omega⟩
    have hne : w0 ≠ w1 := by
      intro heq; subst heq
      have hdisj := C'.disj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
      exact Finset.disjoint_left.mp hdisj hw0 hw1
    have hsub : ({w0, w1} : Finset (Fin N)) ⊆ nbrsIn G (V \ Q) a := by
      intro w hw
      rw [mem_nbrsIn]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ⟨C'.sub _ hw0, hadj0⟩
      · rw [Finset.mem_singleton] at hw'; subst hw'
        exact ⟨C'.sub _ hw1, hadj1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    have hdeg1 := hP.att_ext_deg_eq_one G
    unfold degIn at hdeg1
    omega
  let i₀ : Fin k := (safeColors.sort (· ≤ ·)).head (by
    intro hemp
    obtain ⟨i, hi⟩ := hsafe_ne
    have : i ∈ safeColors.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hi
    simp [hemp] at this)
  have hi₀_safe : ∀ w ∈ C'.cls i₀, ¬ G.Adj a w := by
    have hmem : i₀ ∈ safeColors := (Finset.mem_sort (· ≤ ·)).mp (List.head_mem _)
    exact (Finset.mem_filter.mp hmem).2
  -- Biject the `k - 1` remaining colors `(Finset.univ.erase i₀)` with `Q.erase a`
  let otherColors : List (Fin k) := (Finset.univ.erase i₀).sort (· ≤ ·)
  let otherVerts : List (Fin N) := (Q.erase a).sort (· ≤ ·)
  have hlenC : otherColors.length = k - 1 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
  have hlenV : otherVerts.length = k - 1 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem hP.att_mem, hP.card_eq]
  let chosenVert (i : Fin k) : Fin N :=
    if i = i₀ then a
    else if hlt : otherColors.idxOf i < otherVerts.length then
      otherVerts[otherColors.idxOf i]
    else a
  have hchosen_ne_spec : ∀ i : Fin k, i ≠ i₀ →
      ∃ hlt : otherColors.idxOf i < otherVerts.length,
        chosenVert i = otherVerts[otherColors.idxOf i] ∧
        otherVerts[otherColors.idxOf i] ∈ Q.erase a := by
    intro i hi
    have hi_mem : i ∈ otherColors :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hidx : otherColors.idxOf i < otherColors.length := List.idxOf_lt_length_iff.mpr hi_mem
    have hltV : otherColors.idxOf i < otherVerts.length := by omega
    refine ⟨hltV, ?_, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hltV)⟩
    simp [chosenVert, hi, hltV]
  have hchosen_bij : ∀ i : Fin k, chosenVert i ∈ Q := by
    intro i
    by_cases hi : i = i₀
    · simp [chosenVert, hi, hP.att_mem]
    · obtain ⟨_, heq, hmem⟩ := hchosen_ne_spec i hi
      rw [heq]
      exact (Finset.mem_erase.mp hmem).2
  have hchosen_inj : Function.Injective chosenVert := by
    intro i j hij
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact hi.trans hj.symm
    · exfalso
      obtain ⟨_, hvj, hmemj⟩ := hchosen_ne_spec j hj
      have hvi : chosenVert i = a := by simp [chosenVert, hi]
      exact (Finset.mem_erase.mp hmemj).1 (hvj.symm.trans (hij.symm.trans hvi))
    · exfalso
      obtain ⟨_, hvi, hmemi⟩ := hchosen_ne_spec i hi
      have hvj : chosenVert j = a := by simp [chosenVert, hj]
      exact (Finset.mem_erase.mp hmemi).1 (hvi.symm.trans (hij.trans hvj))
    · obtain ⟨hltVi, hvi, _⟩ := hchosen_ne_spec i hi
      obtain ⟨hltVj, hvj, _⟩ := hchosen_ne_spec j hj
      have helem : otherVerts[otherColors.idxOf i] = otherVerts[otherColors.idxOf j] :=
        hvi.symm.trans (hij.trans hvj)
      have hnodupV : otherVerts.Nodup := (Q.erase a).sort_nodup (· ≤ ·)
      have hidx_eq_ij : otherColors.idxOf i = otherColors.idxOf j :=
        (List.Nodup.getElem_inj_iff hnodupV).mp helem
      have hidx_i : otherColors.idxOf i < otherColors.length := by omega
      have hidx_j : otherColors.idxOf j < otherColors.length := by omega
      have hget_i := List.getElem_idxOf hidx_i
      have hget_j := List.getElem_idxOf hidx_j
      rw [← hget_i, ← hget_j]
      simp [hidx_eq_ij]
  have hchosen_image : Finset.univ.image chosenVert = Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hchosen_bij i
    · rw [Finset.card_image_of_injective _ hchosen_inj, Finset.card_univ, Fintype.card_fin,
          hP.card_eq]
  have hs_pos : 1 ≤ s := hs
  { cls := fun i => insert (chosenVert i) (C'.cls i)
    sub := fun i => Finset.insert_subset (hP.subset (hchosen_bij i))
      (Subset.trans (C'.sub i) Finset.sdiff_subset)
    card_eq := fun i => by
      have hnot : chosenVert i ∉ C'.cls i := by
        intro hm
        exact (Finset.mem_sdiff.mp (C'.sub i hm)).2 (hchosen_bij i)
      rw [Finset.card_insert_of_notMem hnot, C'.card_eq i]
      omega
    indep := fun i => by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact G.loopless.irrefl _ hxy
      · by_cases hi : i = i₀
        · subst hi
          have hval : chosenVert i₀ = a := by simp [chosenVert]
          rw [hval] at hxy
          exact hi₀_safe y hy' hxy
        · have hmem_ea : chosenVert i ∈ Q.erase a := by
            refine Finset.mem_erase.mpr ⟨?_, hchosen_bij i⟩
            intro heq
            have hval : chosenVert i₀ = a := by simp [chosenVert]
            exact hi (hchosen_inj (heq.trans hval.symm))
          exact hP.other_no_ext G hmem_ea y (C'.sub i hy') hxy
      · by_cases hi : i = i₀
        · subst hi
          have hval : chosenVert i₀ = a := by simp [chosenVert]
          rw [hval] at hxy
          exact hi₀_safe x hx' hxy.symm
        · have hmem_ea : chosenVert i ∈ Q.erase a := by
            refine Finset.mem_erase.mpr ⟨?_, hchosen_bij i⟩
            intro heq
            have hval : chosenVert i₀ = a := by simp [chosenVert]
            exact hi (hchosen_inj (heq.trans hval.symm))
          exact hP.other_no_ext G hmem_ea x (C'.sub i hx') hxy.symm
      · exact C'.indep i x hx' y hy' hxy
    disj := fun i j hij => by
      rw [Finset.disjoint_left]
      intro v hvi hvj
      rcases Finset.mem_insert.mp hvi with rfl | hvi' <;>
        rcases Finset.mem_insert.mp hvj with hvj_eq | hvj'
      · exact hij (hchosen_inj hvj_eq)
      · exact (Finset.mem_sdiff.mp (C'.sub j hvj')).2 (hchosen_bij i)
      · exact (Finset.mem_sdiff.mp (C'.sub i hvi')).2 (hvj_eq ▸ hchosen_bij j)
      · exact Finset.disjoint_left.mp (C'.disj i j hij) hvi' hvj'
    cover := by
      ext v
      simp only [mem_biUnion, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨i, rfl | hv'⟩
        · exact hP.subset (hchosen_bij i)
        · exact (Finset.mem_sdiff.mp (C'.sub i hv')).1
      · intro hvV
        by_cases hvQ : v ∈ Q
        · rw [← hchosen_image] at hvQ
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvQ
          exact ⟨i, Or.inl rfl⟩
        · have hv_diff : v ∈ V \ Q := Finset.mem_sdiff.mpr ⟨hvV, hvQ⟩
          rw [← C'.cover] at hv_diff
          obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv_diff
          exact ⟨i, Or.inr hvi⟩ }

end PendantPeel

end KKMS
