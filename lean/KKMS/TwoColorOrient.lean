module

public import KKMS.HoleMove

@[expose] public section

/-!
# Move Paths, Two-Color Orientation DP, Three-Class Edits, `lem:solos`, and `lem:largepath` (`Section 7.2`)

Implements Section 7.2 of the manuscript:
1. **Move digraph, accessible classes, and move paths (`accessibleClasses`, `findMovePath`,
   `applyMovePath`)**: reverse BFS from `iS`, balancing a near coloring when `iL` is accessible,
   or shifting the vacancy to any accessible full class.
2. **Exact two-color orientation DP (`bipartiteShores`, `orientTwoColor`)**: computable
   bipartition of every component (sound, complete, unique) and exact subset-sum DP deciding
   and constructing balanced 2-colorings, plus automatic balancing of `Δ ≤ 2` bipartite even-order
   subgraphs (`deg2_bipartite_balanced`).
3. **Bounded three-class edits (`threeClassEdits`)**: enumerating independent `s`-sets within
   symmetric difference 3 of `iS`, `iF`, or `iL` and testing the remaining `2s` vertices by
   `orientTwoColor`.
4. **Lemma 7.3 (`lem:solos`, `lem_solos`)** and **Lemma 7.4 (`lem:largepath`, `lem_largepath`)**.
-/

namespace KKMS

open SimpleGraph Finset

section TwoColorOrient

variable {N : ℕ}

/-! ### 1. Move Digraph, Accessible Classes, and Move Paths -/

/-- `u` is a move witness from class `i` to class `j` (`i ≠ j`): `u ∈ C_i` has no neighbor in `C_j`. -/
def MoveWitness (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) {r : ℕ}
    (c : Fin N → Fin r) (u : Fin N) (i j : Fin r) : Prop :=
  i ≠ j ∧ u ∈ colorClassOn V c i ∧ ∀ w ∈ colorClassOn V c j, ¬ G.Adj u w

/-- There exists a move arc `i → j` in coloring `c` on `V`. -/
def HasMoveArc (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) {r : ℕ}
    (c : Fin N → Fin r) (i j : Fin r) : Prop :=
  ∃ u : Fin N, MoveWitness G V c u i j

/-- Computable finder of a move witness from class `i` to class `j`. -/
def findMoveWitness (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (c : Fin N → Fin r) (i j : Fin r) : Option (Fin N) :=
  if i = j then none
  else ((colorClassOn V c i).filter (fun u => ∀ w ∈ colorClassOn V c j, ¬ G.Adj u w)).sort (· ≤ ·) |>.head?

lemma findMoveWitness_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (c : Fin N → Fin r) (i j : Fin r) :
    match findMoveWitness G V c i j with
    | some u => MoveWitness G V c u i j
    | none => ¬ HasMoveArc G V c i j := by
  unfold findMoveWitness
  split_ifs with hij
  · rintro ⟨u, hne, _⟩; exact hne hij
  · cases hs : ((colorClassOn V c i).filter (fun u => ∀ w ∈ colorClassOn V c j, ¬ G.Adj u w)).sort (· ≤ ·) with
    | nil =>
      rintro ⟨u, _, hu, hno⟩
      have hm : u ∈ ((colorClassOn V c i).filter (fun u => ∀ w ∈ colorClassOn V c j, ¬ G.Adj u w)).sort (· ≤ ·) :=
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hu, hno⟩)
      rw [hs] at hm; simp at hm
    | cons u _ =>
      have hm := (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
      have ⟨hu, hno⟩ := Finset.mem_filter.mp hm
      exact ⟨hij, hu, hno⟩

/-- Directed move-path validity on a list of classes `p`. -/
def IsMovePath (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) {r : ℕ}
    (c : Fin N → Fin r) (p : List (Fin r)) : Prop :=
  p.Nodup ∧ ∀ (t : ℕ) (ht : t + 1 < p.length), HasMoveArc G V c p[t] p[t + 1]

/-- Reverse BFS layers on `Fin r` computing accessible classes reaching `iS`. -/
def moveLayersLoop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) :
    ℕ → Finset (Fin r) → Finset (Fin r) → List (Finset (Fin r)) → Finset (Fin r) × List (Finset (Fin r))
  | 0, vis, _, acc => (vis, acc)
  | fuel + 1, vis, front, acc =>
    let nxt : Finset (Fin r) :=
      Finset.univ.filter (fun i => i ∉ vis ∧ ∃ j ∈ front, (findMoveWitness G V c i j).isSome)
    if nxt = ∅ then (vis, acc)
    else moveLayersLoop G V r c fuel (vis ∪ nxt) nxt (nxt :: acc)

/-- Set of classes accessible to `iS` (including `iS`). -/
def accessibleClasses (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) (iS : Fin r) : Finset (Fin r) :=
  (moveLayersLoop G V r c r {iS} {iS} [{iS}]).1

/-- Backtrack a simple move path from `i` to `iS` through reverse-BFS layers. -/
def backtrackMoveLayers (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (c : Fin N → Fin r) :
    List (Finset (Fin r)) → Fin r → List (Fin r)
  | [], i => [i]
  | [_], i => [i]
  | _ :: prev :: rest, i =>
    match (prev.filter (fun j => (findMoveWitness G V c i j).isSome)).sort (· ≤ ·) with
    | [] => [i]
    | j :: _ => i :: backtrackMoveLayers G V c (prev :: rest) j

/-- Find a simple move path from `i` to `iS` if `i` is accessible. -/
def findMovePath (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) (i iS : Fin r) : Option (List (Fin r)) :=
  let (_, layers) := moveLayersLoop G V r c r {iS} {iS} [{iS}]
  let rec dropTo : List (Finset (Fin r)) → Option (List (Fin r))
    | [] => none
    | L :: rest => if i ∈ L then some (backtrackMoveLayers G V c (L :: rest) i) else dropTo rest
  dropTo layers

/-- Inductive validity of reverse move-BFS layers `[L_k, ..., L_0]` (pairwise disjoint, `L_0 = {iS}`). -/
def ValidMoveLayers (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) {r : ℕ}
    (c : Fin N → Fin r) (iS : Fin r) : List (Finset (Fin r)) → Prop
  | [] => False
  | [L0] => L0 = {iS}
  | L :: prev :: rest =>
    (∀ j ∈ L, ∀ L' ∈ prev :: rest, j ∉ L') ∧
    (∀ i ∈ L, ∃ j ∈ prev, HasMoveArc G V c i j) ∧
    ValidMoveLayers G V c iS (prev :: rest)

lemma backtrackMoveLayers_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (c : Fin N → Fin r) (iS : Fin r) :
    ∀ (layers : List (Finset (Fin r))) (i : Fin r),
      ValidMoveLayers G V c iS layers →
      (match layers with | [] => False | L :: _ => i ∈ L) →
      let p := backtrackMoveLayers G V c layers i
      IsMovePath G V c p ∧
      (∀ x ∈ p, ∃ L ∈ layers, x ∈ L) ∧
      ∃ (hp : 1 ≤ p.length), p[0] = i ∧ p[p.length - 1] = iS := by
  intro layers
  induction layers with
  | nil => intro _ h; exact False.elim h
  | cons L rest ih =>
    cases rest with
    | nil =>
      intro i hval hi
      simp only [ValidMoveLayers] at hval
      subst hval
      have hiS : i = iS := Finset.mem_singleton.mp hi
      subst hiS
      refine ⟨⟨List.nodup_singleton _, fun t ht => by simp [backtrackMoveLayers] at ht⟩,
        fun x hx => ⟨{i}, List.mem_cons_self, by simp [backtrackMoveLayers] at hx; rw [hx]; exact Finset.mem_singleton_self _⟩,
        by simp [backtrackMoveLayers], rfl, rfl⟩
    | cons prev tl =>
      intro i hval hi
      obtain ⟨hdisjL, hstep, hval_rest⟩ := hval
      obtain ⟨j₀, hj₀prev, hj₀arc⟩ := hstep i hi
      have hj₀some : (findMoveWitness G V c i j₀).isSome = true := by
        have hsp := findMoveWitness_spec G V c i j₀
        cases hf : findMoveWitness G V c i j₀ with
        | none => rw [hf] at hsp; exact absurd hj₀arc hsp
        | some _ => rfl
      have hne_cands : (prev.filter (fun j => (findMoveWitness G V c i j).isSome)).sort (· ≤ ·) ≠ [] := by
        intro hs
        have hm : j₀ ∈ (prev.filter (fun j => (findMoveWitness G V c i j).isSome)).sort (· ≤ ·) :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hj₀prev, hj₀some⟩)
        rw [hs] at hm; simp at hm
      obtain ⟨j, tl', hs⟩ := List.exists_cons_of_ne_nil hne_cands
      have hbt_eq : backtrackMoveLayers G V c (L :: prev :: tl) i =
          i :: backtrackMoveLayers G V c (prev :: tl) j := by
        conv_lhs => unfold backtrackMoveLayers
        rw [hs]
      have hjf := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self))
      have hjprev : j ∈ prev := hjf.1
      have hjarc : HasMoveArc G V c i j := by
        have hsp := findMoveWitness_spec G V c i j
        cases hf : findMoveWitness G V c i j with
        | none => rw [hf] at hjf; simp at hjf
        | some u => rw [hf] at hsp; exact ⟨u, hsp⟩
      set sub := backtrackMoveLayers G V c (prev :: tl) j
      have hrec := ih j hval_rest hjprev
      obtain ⟨⟨hnodup_sub, harcs_sub⟩, hmem_sub, hlen_sub, h0_sub, hlast_sub⟩ := hrec
      have hi_not_sub : i ∉ sub := by
        intro hmem
        obtain ⟨L', hL'mem, hiL'⟩ := hmem_sub i hmem
        exact hdisjL i hi L' hL'mem hiL'
      have hlen_sub' : 1 ≤ sub.length := hlen_sub
      have hlast_gen : ∀ (x : Fin r) (l : List (Fin r)) (hl : 1 ≤ l.length),
          (x :: l)[(x :: l).length - 1]'(by simp) = l[l.length - 1]'(by omega) := by
        intro x l hl; cases l with | nil => simp at hl | cons _ _ => rfl
      have hlast_eq := hlast_gen i sub hlen_sub'
      have hres_cons : IsMovePath G V c (i :: sub) ∧
          (∀ x ∈ i :: sub, ∃ L' ∈ L :: prev :: tl, x ∈ L') ∧
          ∃ (hp : 1 ≤ (i :: sub).length),
            (i :: sub)[0] = i ∧ (i :: sub)[(i :: sub).length - 1] = iS := by
        refine ⟨⟨List.nodup_cons.mpr ⟨hi_not_sub, hnodup_sub⟩, fun t ht => ?_⟩, ?_, by simp, rfl, ?_⟩
        · cases t with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            change HasMoveArc G V c i (backtrackMoveLayers G V c (prev :: tl) j)[0]
            rw [h0_sub]; exact hjarc
          | succ t' =>
            simp only [List.getElem_cons_succ]
            exact harcs_sub t' (by simp at ht; omega)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨L, List.mem_cons_self, hi⟩
          · obtain ⟨L', hL', hxL'⟩ := hmem_sub x hx'
            exact ⟨L', List.mem_cons_of_mem L hL', hxL'⟩
        · exact hlast_eq.trans hlast_sub
      have hgoal : ∀ q : List (Fin r), q = i :: sub →
          IsMovePath G V c q ∧
          (∀ x ∈ q, ∃ L' ∈ L :: prev :: tl, x ∈ L') ∧
          ∃ (hp : 1 ≤ q.length), q[0] = i ∧ q[q.length - 1] = iS := by
        intro q hq; subst hq; exact hres_cons
      exact hgoal _ hbt_eq

lemma moveLayersLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) (iS : Fin r) :
    ∀ (fuel : ℕ) (vis front : Finset (Fin r)) (acc : List (Finset (Fin r))),
      r - vis.card ≤ fuel →
      front ⊆ vis →
      iS ∈ vis →
      (∀ L ∈ acc, L ⊆ vis) →
      (∀ x ∈ vis, ∃ L ∈ acc, x ∈ L) →
      ValidMoveLayers G V c iS acc →
      (match acc with | [] => False | L :: _ => L = front) →
      (∀ i : Fin r, i ∉ vis → ∀ j ∈ vis \ front, ¬ HasMoveArc G V c i j) →
      let (vis', layers) := moveLayersLoop G V r c fuel vis front acc
      iS ∈ vis' ∧
      (∀ x ∈ vis', ∃ L ∈ layers, x ∈ L) ∧
      ValidMoveLayers G V c iS layers ∧
      (∀ i : Fin r, i ∉ vis' → ∀ j ∈ vis', ¬ HasMoveArc G V c i j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis front acc hfuel _ hiS _ hcov hval _ _
    have hvis_eq : vis = Finset.univ := Finset.eq_univ_of_card vis (by
      have hle : vis.card ≤ r := by
        calc vis.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
          _ = r := by simp
      rw [Fintype.card_fin]; omega)
    exact ⟨hiS, hcov, hval, fun i hi => absurd (hvis_eq ▸ Finset.mem_univ i) hi⟩
  | succ fuel ih =>
    intro vis front acc hfuel hfv hiS hacc_sub hcov hval hhead hnoarc
    dsimp only [moveLayersLoop]
    set nxt : Finset (Fin r) :=
      Finset.univ.filter (fun i => i ∉ vis ∧ ∃ j ∈ front, (findMoveWitness G V c i j).isSome)
    split_ifs with hnxt
    · refine ⟨hiS, hcov, hval, fun i hi j hj harc => ?_⟩
      by_cases hjf : j ∈ front
      · have hsome : (findMoveWitness G V c i j).isSome = true := by
          have hs := findMoveWitness_spec G V c i j
          cases hf : findMoveWitness G V c i j with
          | some _ => rfl
          | none => rw [hf] at hs; exact absurd harc hs
        have hmem : i ∈ nxt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, j, hjf, hsome⟩
        rw [hnxt] at hmem; simp at hmem
      · exact hnoarc i hi j (Finset.mem_sdiff.mpr ⟨hj, hjf⟩) harc
    · have hnxt_ne : nxt.Nonempty := Finset.nonempty_iff_ne_empty.mpr hnxt
      have hnxt_disj : Disjoint nxt vis := by
        rw [Finset.disjoint_left]; intro x hx; exact (Finset.mem_filter.mp hx).2.1
      have hcard_gt : vis.card < (vis ∪ nxt).card := by
        rw [Finset.card_union_of_disjoint hnxt_disj.symm]
        have := Finset.card_pos.mpr hnxt_ne; omega
      have hval' : ValidMoveLayers G V c iS (nxt :: acc) := by
        cases hacc : acc with
        | nil => rw [hacc] at hhead; exact False.elim hhead
        | cons L0 tl =>
          rw [hacc] at hhead hval hacc_sub
          subst hhead
          refine ⟨fun x hx L' hL' hxL' => (Finset.mem_filter.mp hx).2.1 (hacc_sub L' hL' hxL'),
            fun i hi => ?_, hval⟩
          obtain ⟨_, _, j, hjf, hsome⟩ := Finset.mem_filter.mp hi
          have hs := findMoveWitness_spec G V c i j
          cases hf : findMoveWitness G V c i j with
          | none => rw [hf] at hsome; simp at hsome
          | some u => rw [hf] at hs; exact ⟨j, hjf, u, hs⟩
      refine ih (vis ∪ nxt) nxt (nxt :: acc) (by omega) Finset.subset_union_right
        (Finset.mem_union_left _ hiS)
        (fun L hL => by
          rcases List.mem_cons.mp hL with rfl | hL'
          · exact Finset.subset_union_right
          · exact Subset.trans (hacc_sub L hL') Finset.subset_union_left)
        (fun x hx => by
          rcases Finset.mem_union.mp hx with h | h
          · obtain ⟨L, hL, hxL⟩ := hcov x h; exact ⟨L, List.mem_cons_of_mem nxt hL, hxL⟩
          · exact ⟨nxt, List.mem_cons_self, h⟩)
        hval' rfl ?_
      intro i hi j hj harc
      have hi_not_vis : i ∉ vis := fun h => hi (Finset.mem_union_left _ h)
      have hi_not_nxt : i ∉ nxt := fun h => hi (Finset.mem_union_right _ h)
      have hj_vis : j ∈ vis := by
        have ⟨hju, hjn⟩ := Finset.mem_sdiff.mp hj
        rcases Finset.mem_union.mp hju with h | h
        · exact h
        · exact absurd h hjn
      by_cases hjf : j ∈ front
      · have hsome : (findMoveWitness G V c i j).isSome = true := by
          have hs := findMoveWitness_spec G V c i j
          cases hf : findMoveWitness G V c i j with
          | some _ => rfl
          | none => rw [hf] at hs; exact absurd harc hs
        exact hi_not_nxt (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_not_vis, j, hjf, hsome⟩)
      · exact hnoarc i hi_not_vis j (Finset.mem_sdiff.mpr ⟨hj_vis, hjf⟩) harc

/-- Full specification of `accessibleClasses` and `findMovePath`. -/
lemma accessibleClasses_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) (iS : Fin r) :
    let Acc := accessibleClasses G V r c iS
    iS ∈ Acc ∧
    (∀ i ∉ Acc, ∀ j ∈ Acc, ∀ u ∈ colorClassOn V c i, ∃ w ∈ colorClassOn V c j, G.Adj u w) ∧
    (∀ i ∈ Acc, ∃ p, findMovePath G V r c i iS = some p ∧
      IsMovePath G V c p ∧ ∃ (hp : 1 ≤ p.length), p[0] = i ∧ p[p.length - 1] = iS) := by
  have hloop := moveLayersLoop_spec G V r c iS r {iS} {iS} [{iS}] (by simp)
    Subset.rfl (Finset.mem_singleton_self iS)
    (fun L hL => by rw [List.mem_singleton.mp hL])
    (fun x hx => ⟨{iS}, List.mem_cons_self, hx⟩)
    (by simp [ValidMoveLayers]) rfl (by simp)
  set res := moveLayersLoop G V r c r {iS} {iS} [{iS}]
  obtain ⟨hiS, hcov, hval, hnoarc⟩ := hloop
  refine ⟨hiS, ?_, ?_⟩
  · intro i hi j hj u hu
    have hij : i ≠ j := fun heq => hi (heq ▸ hj)
    by_contra hno
    push Not at hno
    exact hnoarc i hi j hj ⟨u, hij, hu, hno⟩
  · intro i hi
    unfold findMovePath
    -- Helper on `dropTo`
    suffices ∀ (ls : List (Finset (Fin r))),
        ValidMoveLayers G V c iS ls →
        (∃ L ∈ ls, i ∈ L) →
        ∃ p, findMovePath.dropTo G V r c i ls = some p ∧
          IsMovePath G V c p ∧ ∃ (hp : 1 ≤ p.length), p[0] = i ∧ p[p.length - 1] = iS by
      exact this res.2 hval (hcov i hi)
    intro ls
    induction ls with
    | nil => intro h; exact False.elim h
    | cons L rest ih =>
      intro hvl hex
      dsimp only [findMovePath.dropTo]
      split_ifs with hiL
      · have hbt := backtrackMoveLayers_spec G V c iS (L :: rest) i hvl hiL
        exact ⟨_, rfl, hbt.1, hbt.2.2⟩
      · cases rest with
        | nil =>
          exfalso; obtain ⟨L', hL', hiL'⟩ := hex
          rw [List.mem_singleton.mp hL'] at hiL'; exact hiL hiL'
        | cons prev tl =>
          have hex' : ∃ L' ∈ prev :: tl, i ∈ L' := by
            obtain ⟨L', hL', hiL'⟩ := hex
            rcases List.mem_cons.mp hL' with rfl | hL''
            · exact absurd hiL' hiL
            · exact ⟨L', hL'', hiL'⟩
          exact ih hvl.2.2 hex'

/-- Simultaneous application of a simple move path `p = [i_0, ..., i_k]`: recolors each witness
`u_t ∈ C_{i_t}` to `i_{t+1}` for `0 ≤ t < k`. -/
def movePathWitnesses (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (c : Fin N → Fin r) : List (Fin r) → List (Fin N × Fin r)
  | [] => []
  | [_] => []
  | i :: j :: rest =>
    match findMoveWitness G V c i j with
    | some u => (u, j) :: movePathWitnesses G V c (j :: rest)
    | none => []

def applyUpdates {r : ℕ} (c : Fin N → Fin r) : List (Fin N × Fin r) → Fin N → Fin r
  | [] => c
  | (u, col) :: rest => Function.update (applyUpdates c rest) u col

/-- Apply a move path `p` to coloring `c` on `V`. -/
def applyMovePath (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) {r : ℕ} (c : Fin N → Fin r) (p : List (Fin r)) : Fin N → Fin r :=
  applyUpdates c (movePathWitnesses G V c p)

lemma applyUpdates_spec {r : ℕ} (c : Fin N → Fin r) :
    ∀ (us : List (Fin N × Fin r)),
      (us.map Prod.fst).Nodup →
      (∀ x, (∀ p ∈ us, p.1 ≠ x) → applyUpdates c us x = c x) ∧
      (∀ u col, (u, col) ∈ us → applyUpdates c us u = col) := by
  intro us
  induction us with
  | nil => intro _; exact ⟨fun _ _ => rfl, fun _ _ h => by simp at h⟩
  | cons hd tl ih =>
    obtain ⟨u0, col0⟩ := hd
    intro hnodup
    have hnot : u0 ∉ tl.map Prod.fst := (List.nodup_cons.mp hnodup).1
    have hrec := ih (List.nodup_cons.mp hnodup).2
    refine ⟨fun x hx => ?_, fun u col hmem => ?_⟩
    · have hxu0 : x ≠ u0 := (hx (u0, col0) List.mem_cons_self).symm
      dsimp only [applyUpdates]
      rw [Function.update_of_ne hxu0]
      exact hrec.1 x (fun p hp => hx p (List.mem_cons_of_mem _ hp))
    · dsimp only [applyUpdates]
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq; exact Function.update_self _ _ _
      · have hne : u ≠ u0 := fun h => hnot (h ▸ List.mem_map.mpr ⟨(u, col), htl, rfl⟩)
        rw [Function.update_of_ne hne]
        exact hrec.2 u col htl

/-- Full specification of `applyMovePath`: preserves properness, decreases `p[0]` by 1, increases
`p[last]` by 1 (when `p.length ≥ 2`), and keeps every other color class size unchanged. -/
lemma applyMovePath_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {c : Fin N → Fin r} {p : List (Fin r)}
    (hprop : IsProperOn G V r c) (hmp : IsMovePath G V c p) (hp1 : 1 ≤ p.length) :
    let c' := applyMovePath G V c p
    IsProperOn G V r c' ∧
    (p.length = 1 → c' = c) ∧
    (2 ≤ p.length →
      let i0 := p[0]'(by omega)
      let iL := p[p.length - 1]'(by omega)
      i0 ≠ iL ∧
      (colorClassOn V c' i0).card + 1 = (colorClassOn V c i0).card ∧
      (colorClassOn V c' iL).card = (colorClassOn V c iL).card + 1 ∧
      ∀ j : Fin r, j ≠ i0 → j ≠ iL → (colorClassOn V c' j).card = (colorClassOn V c j).card) := by
  -- Prove by induction on `p` (at each step `i :: j :: rest`, moving one witness `u` from `i` to `j`
  -- after recursively applying `j :: rest`? Even cleaner: prove the direct witness-list characterization!)
  unfold applyMovePath
  suffices ∀ (q : List (Fin r)),
      IsMovePath G V c q → 1 ≤ q.length →
      let c' := applyUpdates c (movePathWitnesses G V c q)
      IsProperOn G V r c' ∧
      (∀ x ∈ V, c' x ≠ c x → ∃ k, k ∈ q.drop 1 ∧ c' x = k ∧ c x ∈ q.dropLast) ∧
      (∀ col : Fin r, col ∉ q.drop 1 → colorClassOn V c' col ⊆ colorClassOn V c col) ∧
      (q.length = 1 → c' = c) ∧
      (∀ h2 : 2 ≤ q.length,
        let i0 := q[0]'(by omega)
        let iL := q[q.length - 1]'(by omega)
        i0 ≠ iL ∧
        (colorClassOn V c' i0).card + 1 = (colorClassOn V c i0).card ∧
        (colorClassOn V c' iL).card = (colorClassOn V c iL).card + 1 ∧
        ∀ col : Fin r, col ≠ i0 → col ≠ iL → (colorClassOn V c' col).card = (colorClassOn V c col).card) by
    have h := this p hmp hp1
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩
  intro q
  induction q with
  | nil => intro _ h1; simp at h1
  | cons a tl ih =>
    cases tl with
    | nil =>
      intro _ _
      refine ⟨hprop, fun _ _ h => absurd rfl h, fun _ _ => Subset.rfl, fun _ => rfl, fun h2 => by simp at h2⟩
    | cons b rest =>
      intro hmp' _
      have hab : HasMoveArc G V c a b := hmp'.2 0 (by simp)
      have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hmp'.1).1
      have hsub_mp : IsMovePath G V c (b :: rest) :=
        ⟨(List.nodup_cons.mp hmp'.1).2, fun t ht => hmp'.2 (t + 1) (by simp at ht ⊢; omega)⟩
      dsimp only [movePathWitnesses]
      have hs := findMoveWitness_spec G V c a b
      cases hf : findMoveWitness G V c a b with
      | none => rw [hf] at hs; exact absurd hab hs
      | some u =>
        rw [hf] at hs
        obtain ⟨hab_ne, hu_mem, hu_no_b⟩ := hs
        have ⟨huV, hcu⟩ := Finset.mem_filter.mp hu_mem
        obtain ⟨hprop_sub, hchg_sub, hsub_class, hlen1_sub, hlen2_sub⟩ := ih hsub_mp (by simp)
        set c1 := applyUpdates c (movePathWitnesses G V c (b :: rest))
        dsimp only
        change IsProperOn G V r (Function.update c1 u b) ∧
          (∀ x ∈ V, Function.update c1 u b x ≠ c x →
            ∃ k ∈ (a :: b :: rest).drop 1, Function.update c1 u b x = k ∧ c x ∈ (a :: b :: rest).dropLast) ∧
          (∀ col : Fin r, col ∉ (a :: b :: rest).drop 1 →
            colorClassOn V (Function.update c1 u b) col ⊆ colorClassOn V c col) ∧
          ((a :: b :: rest).length = 1 → Function.update c1 u b = c) ∧
          (∀ h2 : 2 ≤ (a :: b :: rest).length,
            let i0 := (a :: b :: rest)[0]'(by omega)
            let iL := (a :: b :: rest)[(a :: b :: rest).length - 1]'(by omega)
            i0 ≠ iL ∧
            (colorClassOn V (Function.update c1 u b) i0).card + 1 = (colorClassOn V c i0).card ∧
            (colorClassOn V (Function.update c1 u b) iL).card = (colorClassOn V c iL).card + 1 ∧
            ∀ col : Fin r, col ≠ i0 → col ≠ iL →
              (colorClassOn V (Function.update c1 u b) col).card = (colorClassOn V c col).card)
        -- `u` was untouched by `c1` because `c u = a ∉ (b :: rest).dropLast`!
        have hc1_u : c1 u = a := by
          by_contra hne
          obtain ⟨_, _, _, hca⟩ := hchg_sub u huV (by rw [hcu]; exact hne)
          rw [hcu] at hca
          exact ha_not (List.mem_of_mem_dropLast hca)
        -- `b ∉ (b :: rest).drop 1`, so `colorClassOn V c1 b ⊆ colorClassOn V c b`!
        have hb_not_drop : b ∉ (b :: rest).drop 1 := by
          simp only [List.drop_succ_cons, List.drop_zero]
          exact (List.nodup_cons.mp hsub_mp.1).1
        have hcb_sub : colorClassOn V c1 b ⊆ colorClassOn V c b := hsub_class b hb_not_drop
        -- `c' = Function.update c1 u b` is proper on `V`!
        have hprop' : IsProperOn G V r (Function.update c1 u b) := by
          intro x hx y hy hxy
          by_cases hxu : x = u
          · subst hxu
            have hyu : y ≠ x := (G.ne_of_adj hxy).symm
            rw [Function.update_self, Function.update_of_ne hyu]
            intro hcy
            exact hu_no_b y (hcb_sub (Finset.mem_filter.mpr ⟨hy, hcy.symm⟩)) hxy
          · by_cases hyu : y = u
            · subst hyu
              rw [Function.update_of_ne hxu, Function.update_self]
              intro hcx
              exact hu_no_b x (hcb_sub (Finset.mem_filter.mpr ⟨hx, hcx⟩)) hxy.symm
            · rw [Function.update_of_ne hxu, Function.update_of_ne hyu]
              exact hprop_sub x hx y hy hxy
        -- Exact class card updates from `c1` to `Function.update c1 u b`!
        have hcard_upd : ∀ col : Fin r,
            (colorClassOn V (Function.update c1 u b) col).card =
              if col = a then (colorClassOn V c1 a).card - 1
              else if col = b then (colorClassOn V c1 b).card + 1
              else (colorClassOn V c1 col).card := by
          intro col
          by_cases hca : col = a
          · subst hca
            simp only [↓reduceIte]
            have heq : colorClassOn V (Function.update c1 u b) col = (colorClassOn V c1 col).erase u := by
              ext x; simp only [colorClassOn, Finset.mem_filter, Finset.mem_erase]
              by_cases hxu : x = u
              · subst hxu; simp [hab_ne.symm]
              · simp [hxu]
            have hu_in : u ∈ colorClassOn V c1 col := Finset.mem_filter.mpr ⟨huV, hc1_u⟩
            rw [heq, Finset.card_erase_of_mem hu_in]
          · simp only [eq_false hca, ↓reduceIte]
            by_cases hcb : col = b
            · subst hcb
              simp only [↓reduceIte]
              have heq : colorClassOn V (Function.update c1 u col) col = insert u (colorClassOn V c1 col) := by
                ext x; simp only [colorClassOn, Finset.mem_filter, Finset.mem_insert]
                by_cases hxu : x = u
                · subst hxu; simp [huV]
                · simp [hxu]
              have hu_not : u ∉ colorClassOn V c1 col := fun hm =>
                hab_ne (hc1_u.symm.trans (Finset.mem_filter.mp hm).2)
              rw [heq, Finset.card_insert_of_notMem hu_not]
            · simp only [eq_false hcb, ↓reduceIte]
              congr 1; ext x; simp only [colorClassOn, Finset.mem_filter]
              by_cases hxu : x = u
              · subst hxu; simp [Ne.symm hcb, hc1_u, Ne.symm hca]
              · simp [Function.update_of_ne hxu]
        have hu_in_c1a : 1 ≤ (colorClassOn V c1 a).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huV, hc1_u⟩⟩
        refine ⟨hprop', ?_, ?_, fun h1 => by simp at h1, ?_⟩
        · intro x hx hneq
          by_cases hxu : x = u
          · subst hxu
            refine ⟨b, by simp, Function.update_self _ _ _, ?_⟩
            rw [hcu]; simp [List.dropLast]
          · rw [Function.update_of_ne hxu] at hneq ⊢
            obtain ⟨k, hkdrop, hck, hcx⟩ := hchg_sub x hx hneq
            refine ⟨k, ?_, hck, ?_⟩
            · simp only [List.drop_succ_cons, List.drop_zero]
              exact List.mem_cons_of_mem b (List.mem_of_mem_drop hkdrop)
            · simp only [List.dropLast]; exact List.mem_cons_of_mem a hcx
        · intro col hnot x hx
          have ⟨hxV, hcx⟩ := Finset.mem_filter.mp hx
          have hcolb : col ≠ b := fun h => hnot (h ▸ by simp)
          by_cases hxu : x = u
          · subst hxu; rw [Function.update_self] at hcx; exact absurd hcx.symm hcolb
          · rw [Function.update_of_ne hxu] at hcx
            have hcol_sub : col ∉ (b :: rest).drop 1 := fun hm =>
              hnot (by simp only [List.drop_succ_cons, List.drop_zero]; exact List.mem_cons_of_mem b hm)
            exact hsub_class col hcol_sub (Finset.mem_filter.mpr ⟨hxV, hcx⟩)
        · intro _
          cases rest with
          | nil =>
            have hc1_eq : c1 = c := hlen1_sub rfl
            simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ]
            refine ⟨hab_ne, ?_, ?_, ?_⟩
            · have := hcard_upd a; simp [hc1_eq] at this ⊢; rw [hc1_eq] at hu_in_c1a; omega
            · have := hcard_upd b; simp [hab_ne.symm, hc1_eq] at this ⊢; omega
            · intro col hca hcb; have := hcard_upd col; simp [hca, hcb, hc1_eq] at this ⊢; exact this
          | cons d rest' =>
            obtain ⟨hbL, hcb_sub1, hcL_add1, hrest_eq⟩ := hlen2_sub (by simp)
            set iL := (b :: d :: rest')[(b :: d :: rest').length - 1]'(by simp)
            have hiL_eq : (a :: b :: d :: rest')[(a :: b :: d :: rest').length - 1]'(by simp) = iL := by
              simp [iL]
            have hb_ne_L : b ≠ iL := by simpa [iL] using hbL
            have hcb_sub1' : (colorClassOn V c1 b).card + 1 = (colorClassOn V c b).card := by
              simpa using hcb_sub1
            have hcL_add1' : (colorClassOn V c1 iL).card = (colorClassOn V c iL).card + 1 := by
              simpa [iL] using hcL_add1
            have ha_ne_L : a ≠ iL := fun heq =>
              ha_not (heq ▸ List.getElem_mem (l := b :: d :: rest') (by simp))
            have hca_eq : (colorClassOn V c1 a).card = (colorClassOn V c a).card :=
              hrest_eq a hab_ne ha_ne_L
            rw [hiL_eq]
            simp only [List.getElem_cons_zero]
            refine ⟨ha_ne_L, ?_, ?_, ?_⟩
            · have := hcard_upd a; simp [hca_eq] at this ⊢; omega
            · have := hcard_upd iL; simp [ha_ne_L.symm, hb_ne_L.symm, hcL_add1'] at this; exact this
            · intro col hca hcL
              by_cases hcb : col = b
              · subst hcb
                have := hcard_upd col; simp [hab_ne.symm] at this; omega
              · have := hcard_upd col
                simp [hca, hcb] at this
                rw [this]; exact hrest_eq col hcb hcL

/-! ### 2. Connected Bipartite Edge-Count Lower Bound & Two-Color Orientation DP -/

/-- Double counting of edges across a bipartition `(A, B)`. -/
lemma sum_degIn_bipartite_eq (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {A B : Finset (Fin N)} (_hdisj : Disjoint A B) (hA : IsIndep G A) (hB : IsIndep G B) :
    ∑ a ∈ A, degIn G (A ∪ B) a = ∑ b ∈ B, degIn G (A ∪ B) b := by
  have hdegA : ∀ a ∈ A, degIn G (A ∪ B) a = ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    intro a ha
    unfold degIn
    rw [← Finset.card_filter]
    congr 1; ext b
    simp only [mem_nbrsIn, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hbA | hbB, hab⟩
      · exact absurd hab (hA a ha b hbA)
      · exact ⟨hbB, hab⟩
    · rintro ⟨hbB, hab⟩; exact ⟨Or.inr hbB, hab⟩
  have hdegB : ∀ b ∈ B, degIn G (A ∪ B) b = ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    intro b hb
    unfold degIn
    rw [← Finset.card_filter]
    congr 1; ext a
    simp only [mem_nbrsIn, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨haA | haB, hba⟩
      · exact ⟨haA, hba.symm⟩
      · exact absurd hba (hB b hb a haB)
    · rintro ⟨haA, hab⟩; exact ⟨Or.inl haA, hab.symm⟩
  calc ∑ a ∈ A, degIn G (A ∪ B) a
      = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := Finset.sum_congr rfl hdegA
    _ = ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := Finset.sum_comm
    _ = ∑ b ∈ B, degIn G (A ∪ B) b := (Finset.sum_congr rfl hdegB).symm

/-- **Connectivity edge-count lower bound for bipartite graphs**: in any nonempty connected
bipartite graph `C = A ∪ B`, `A.card + B.card ≤ 1 + ∑ a ∈ A, degIn G C a`. -/
lemma bipartite_connected_edges_ge (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {A B : Finset (Fin N)} (hdisj : Disjoint A B) (_hA : IsIndep G A) (hB : IsIndep G B)
    (hne : (A ∪ B).Nonempty)
    (hconn : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, ReachIn G (A ∪ B) x y) :
    A.card + B.card ≤ 1 + ∑ a ∈ A, degIn G (A ∪ B) a := by
  set C := A ∪ B
  have hCcard : C.card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  -- Induct on `k = C.card - S.card` showing every `S ⊆ C` with `S.Nonempty` and `S.card ≤ 1 + E(S)` extends to `C`!
  suffices ∀ (k : ℕ) (S : Finset (Fin N)),
      S ⊆ C → S.Nonempty → C.card - S.card = k →
      S.card ≤ 1 + ∑ a ∈ S ∩ A, degIn G S a →
      C.card ≤ 1 + ∑ a ∈ C ∩ A, degIn G C a by
    obtain ⟨v0, hv0⟩ := hne
    have hbase : ({v0} : Finset (Fin N)).card ≤ 1 + ∑ a ∈ {v0} ∩ A, degIn G {v0} a := by simp
    have hfinal := this (C.card - 1) {v0} (Finset.singleton_subset_iff.mpr hv0)
      (Finset.singleton_nonempty v0) (by simp) hbase
    have hCA : C ∩ A = A := Finset.inter_eq_right.mpr Finset.subset_union_left
    rw [hCA, hCcard] at hfinal
    exact hfinal
  intro k
  induction k with
  | zero =>
    intro S hSC _ hk hinv
    have hSCeq : S = C := Finset.eq_of_subset_of_card_le hSC (by omega)
    simpa [hSCeq] using hinv
  | succ k ih =>
    intro S hSC hSne hk hinv
    have hdiff_ne : (C \ S).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset hSC]; omega
    -- Find a boundary edge `(u, w)` with `u ∈ S`, `w ∈ C \ S`, `G.Adj u w`!
    obtain ⟨u, huS, w, hwCS, huw⟩ : ∃ u ∈ S, ∃ w ∈ C \ S, G.Adj u w := by
      obtain ⟨x0, hx0⟩ := hSne
      obtain ⟨y0, hy0⟩ := hdiff_ne
      have hr := hconn x0 (hSC hx0) y0 (Finset.mem_sdiff.mp hy0).1
      -- Induct on `ReachIn G C x0 y0`!
      have hy0not : y0 ∉ S := (Finset.mem_sdiff.mp hy0).2
      clear hy0
      induction hr with
      | refl _ => exact absurd hx0 hy0not
      | @step p q hxp hqC hpq ih2 =>
        by_cases hpS : p ∈ S
        · exact ⟨p, hpS, q, Finset.mem_sdiff.mpr ⟨hqC, hy0not⟩, hpq⟩
        · exact ih2 hpS
    have ⟨hwC, hwNotS⟩ := Finset.mem_sdiff.mp hwCS
    set S' := insert w S
    have hS'C : S' ⊆ C := Finset.insert_subset hwC hSC
    have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hwNotS
    -- Show `∑ a ∈ S' ∩ A, degIn G S' a ≥ 1 + ∑ a ∈ S ∩ A, degIn G S a`!
    have hE_inc : 1 + ∑ a ∈ S ∩ A, degIn G S a ≤ ∑ a ∈ S' ∩ A, degIn G S' a := by
      have hmono : ∀ a ∈ S ∩ A, degIn G S a ≤ degIn G S' a :=
        fun a _ => degIn_mono G (Finset.subset_insert w S) a
      rcases Finset.mem_union.mp hwC with hwA | hwB
      · have hinter : S' ∩ A = insert w (S ∩ A) := Finset.insert_inter_of_mem hwA
        have hwNotSA : w ∉ S ∩ A := fun hm => hwNotS (Finset.mem_inter.mp hm).1
        rw [hinter, Finset.sum_insert hwNotSA]
        have hdegw : 1 ≤ degIn G S' w :=
          Finset.card_pos.mpr ⟨u, (mem_nbrsIn G).mpr ⟨Finset.mem_insert_of_mem huS, huw.symm⟩⟩
        have hsum_le := Finset.sum_le_sum hmono
        omega
      · have hwnotA : w ∉ A := fun hm => Finset.disjoint_left.mp hdisj hm hwB
        have hinter : S' ∩ A = S ∩ A := Finset.insert_inter_of_notMem hwnotA
        rw [hinter]
        have huA : u ∈ A := by
          rcases Finset.mem_union.mp (hSC huS) with h | h
          · exact h
          · exact absurd huw (hB u h w hwB)
        have huSA : u ∈ S ∩ A := Finset.mem_inter.mpr ⟨huS, huA⟩
        have hdegu : degIn G S u + 1 ≤ degIn G S' u := by
          have hsub : insert w (nbrsIn G S u) ⊆ nbrsIn G S' u := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hzw | hz'
            · subst hzw; exact (mem_nbrsIn G).mpr ⟨Finset.mem_insert_self z S, huw⟩
            · exact (mem_nbrsIn G).mpr ⟨Finset.mem_insert_of_mem ((mem_nbrsIn G).mp hz').1, ((mem_nbrsIn G).mp hz').2⟩
          have hwnotN : w ∉ nbrsIn G S u := fun hm => hwNotS ((mem_nbrsIn G).mp hm).1
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hwnotN] at hle
          exact hle
        rw [← Finset.add_sum_erase _ _ huSA, ← Finset.add_sum_erase _ _ huSA]
        have hsum_er : ∑ a ∈ (S ∩ A).erase u, degIn G S a ≤ ∑ a ∈ (S ∩ A).erase u, degIn G S' a :=
          Finset.sum_le_sum (fun a ha => hmono a (Finset.mem_erase.mp ha).2)
        omega
    exact ih S' hS'C ⟨w, Finset.mem_insert_self w S⟩ (by omega) (by omega)

/-- Expansion loop for computing the unique bipartition of a connected component `C`. -/
def bipartiteLoop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (C : Finset (Fin N)) :
    ℕ → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) × Finset (Fin N)
  | 0, A, B => (A, B)
  | fuel + 1, A, B =>
    let A' := A ∪ C.filter (fun y => ∃ x ∈ B, G.Adj x y)
    let B' := B ∪ C.filter (fun y => ∃ x ∈ A, G.Adj x y)
    if A' = A ∧ B' = B then (A, B) else bipartiteLoop G C fuel A' B'

/-- Computable bipartition test for a connected nonempty subset `C`: returns `some (A, B)` iff
`G[C]` is bipartite. -/
def bipartiteShores (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : Finset (Fin N)) : Option (Finset (Fin N) × Finset (Fin N)) :=
  match C.sort (· ≤ ·) with
  | [] => some (∅, ∅)
  | v0 :: _ =>
    let (A, B) := bipartiteLoop G C (2 * C.card) {v0} ∅
    if decide (Disjoint A B ∧ A ∪ B = C ∧
        (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)) then
      some (A, B)
    else none

lemma bipartiteLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : Finset (Fin N)) :
    ∀ (fuel : ℕ) (A B : Finset (Fin N)),
      A ⊆ C → B ⊆ C → 2 * C.card - (A.card + B.card) ≤ fuel →
      let (A', B') := bipartiteLoop G C fuel A B
      A ⊆ A' ∧ B ⊆ B' ∧ A' ⊆ C ∧ B' ⊆ C ∧
      (∀ x ∈ A', ∀ y ∈ C, G.Adj x y → y ∈ B') ∧
      (∀ x ∈ B', ∀ y ∈ C, G.Adj x y → y ∈ A') ∧
      (∀ P Q : Finset (Fin N), P ∪ Q = C → IsIndep G P → IsIndep G Q →
        A ⊆ P → B ⊆ Q → A' ⊆ P ∧ B' ⊆ Q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro A B hAC hBC hfuel
    have hAcard : A.card ≤ C.card := Finset.card_le_card hAC
    have hBcard : B.card ≤ C.card := Finset.card_le_card hBC
    have hAeq : A = C := Finset.eq_of_subset_of_card_le hAC (by omega)
    have hBeq : B = C := Finset.eq_of_subset_of_card_le hBC (by omega)
    subst hAeq; subst hBeq
    exact ⟨Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, fun _ _ y hy _ => hy,
      fun _ _ y hy _ => hy, fun _ _ _ _ _ h1 h2 => ⟨h1, h2⟩⟩
  | succ fuel ih =>
    intro A B hAC hBC hfuel
    dsimp only [bipartiteLoop]
    set A1 := A ∪ C.filter (fun y => ∃ x ∈ B, G.Adj x y)
    set B1 := B ∪ C.filter (fun y => ∃ x ∈ A, G.Adj x y)
    have hA1C : A1 ⊆ C := Finset.union_subset hAC (Finset.filter_subset _ C)
    have hB1C : B1 ⊆ C := Finset.union_subset hBC (Finset.filter_subset _ C)
    split_ifs with hfix
    · obtain ⟨hAfix, hBfix⟩ := hfix
      refine ⟨Subset.rfl, Subset.rfl, hAC, hBC, ?_, ?_, fun _ _ _ _ _ h1 h2 => ⟨h1, h2⟩⟩
      · intro x hx y hy hxy
        rw [← hBfix]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, x, hx, hxy⟩)
      · intro x hx y hy hxy
        rw [← hAfix]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, x, hx, hxy⟩)
    · have hgt : A.card + B.card < A1.card + B1.card := by
        have hleA : A.card ≤ A1.card := Finset.card_le_card Finset.subset_union_left
        have hleB : B.card ≤ B1.card := Finset.card_le_card Finset.subset_union_left
        by_cases hAe : A1 = A
        · have hBne : B1 ≠ B := fun hBe => hfix ⟨hAe, hBe⟩
          have hltB : B.card < B1.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, Ne.symm hBne⟩)
          omega
        · have hltA : A.card < A1.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, Ne.symm hAe⟩)
          omega
      have hrec := ih A1 B1 hA1C hB1C (by omega)
      refine ⟨Subset.trans Finset.subset_union_left hrec.1, Subset.trans Finset.subset_union_left hrec.2.1,
        hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_⟩
      intro P Q hPQ hP hQ hAP hBQ
      have hA1P : A1 ⊆ P := by
        refine Finset.union_subset hAP (fun y hy => ?_)
        obtain ⟨hyC, x, hxB, hxy⟩ := Finset.mem_filter.mp hy
        rcases Finset.mem_union.mp (hPQ ▸ hyC) with h | h
        · exact h
        · exact absurd hxy (hQ x (hBQ hxB) y h)
      have hB1Q : B1 ⊆ Q := by
        refine Finset.union_subset hBQ (fun y hy => ?_)
        obtain ⟨hyC, x, hxA, hxy⟩ := Finset.mem_filter.mp hy
        rcases Finset.mem_union.mp (hPQ ▸ hyC) with h | h
        · exact absurd hxy (hP x (hAP hxA) y h)
        · exact h
      exact hrec.2.2.2.2.2.2 P Q hPQ hP hQ hA1P hB1Q

/-- Exact soundness, completeness, and uniqueness of `bipartiteShores` on any connected component `C`. -/
lemma bipartiteShores_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C : Finset (Fin N)} (hconn : ∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y) :
    match bipartiteShores G C with
    | some (A, B) =>
      Disjoint A B ∧ A ∪ B = C ∧ IsIndep G A ∧ IsIndep G B ∧
      ∀ P Q : Finset (Fin N), Disjoint P Q → P ∪ Q = C → IsIndep G P → IsIndep G Q →
        (P = A ∧ Q = B) ∨ (P = B ∧ Q = A)
    | none =>
      ¬ ∃ P Q : Finset (Fin N), Disjoint P Q ∧ P ∪ Q = C ∧ IsIndep G P ∧ IsIndep G Q := by
  unfold bipartiteShores
  cases hs : C.sort (· ≤ ·) with
  | nil =>
    have hCe : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hm := (Finset.mem_sort (· ≤ ·)).mpr hx; rw [hs] at hm; simp at hm
    subst hCe
    refine ⟨Finset.disjoint_empty_left _, by simp, fun _ h => by simp at h, fun _ h => by simp at h, ?_⟩
    intro P Q _ hPQ _ _
    have hPe : P = ∅ := Finset.subset_empty.mp (hPQ ▸ Finset.subset_union_left)
    have hQe : Q = ∅ := Finset.subset_empty.mp (hPQ ▸ Finset.subset_union_right)
    exact Or.inl ⟨hPe, hQe⟩
  | cons v0 _ =>
    have hv0C : v0 ∈ C := (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
    have hloop := bipartiteLoop_spec G C (2 * C.card) {v0} ∅
      (Finset.singleton_subset_iff.mpr hv0C) (Finset.empty_subset C) (by omega)
    set res := bipartiteLoop G C (2 * C.card) {v0} ∅
    obtain ⟨hv0A, _, hAC, hBC, hAB, hBA, hsub_all⟩ := hloop
    -- First show `res.1 ∪ res.2 = C` (by connectivity from `v0 ∈ res.1`)!
    have hcov : res.1 ∪ res.2 = C := by
      refine Subset.antisymm (Finset.union_subset hAC hBC) (fun y hy => ?_)
      have hr := hconn v0 hv0C y hy
      clear hy
      induction hr with
      | refl _ => exact Finset.mem_union_left _ (hv0A (Finset.mem_singleton_self v0))
      | step _ hz hadj ih =>
        rcases Finset.mem_union.mp ih with h | h
        · exact Finset.mem_union_right _ (hAB _ h _ hz hadj)
        · exact Finset.mem_union_left _ (hBA _ h _ hz hadj)
    -- Any bipartition `(P, Q)` of `C` must coincide with `(res.1, res.2)` or `(res.2, res.1)`!
    have huniq : ∀ P Q : Finset (Fin N), Disjoint P Q → P ∪ Q = C → IsIndep G P → IsIndep G Q →
        (P = res.1 ∧ Q = res.2) ∨ (P = res.2 ∧ Q = res.1) := by
      intro P Q hdisjPQ hPQ hP hQ
      rcases Finset.mem_union.mp (hPQ ▸ hv0C) with hv0P | hv0Q
      · obtain ⟨hA_P, hB_Q⟩ := hsub_all P Q hPQ hP hQ (Finset.singleton_subset_iff.mpr hv0P) (Finset.empty_subset Q)
        left
        constructor
        · refine Subset.antisymm (fun x hx => ?_) hA_P
          rcases Finset.mem_union.mp (hcov ▸ (hPQ ▸ Finset.mem_union_left Q hx)) with h | h
          · exact h
          · exact absurd (hB_Q h) (Finset.disjoint_left.mp hdisjPQ hx)
        · refine Subset.antisymm (fun x hx => ?_) hB_Q
          rcases Finset.mem_union.mp (hcov ▸ (hPQ ▸ Finset.mem_union_right P hx)) with h | h
          · exact absurd (hA_P h) (Finset.disjoint_right.mp hdisjPQ hx)
          · exact h
      · obtain ⟨hA_Q, hB_P⟩ := hsub_all Q P (by rw [Finset.union_comm]; exact hPQ) hQ hP
          (Finset.singleton_subset_iff.mpr hv0Q) (Finset.empty_subset P)
        right
        constructor
        · refine Subset.antisymm (fun x hx => ?_) hB_P
          rcases Finset.mem_union.mp (hcov ▸ (hPQ ▸ Finset.mem_union_left Q hx)) with h | h
          · exact absurd (hA_Q h) (Finset.disjoint_left.mp hdisjPQ hx)
          · exact h
        · refine Subset.antisymm (fun x hx => ?_) hA_Q
          rcases Finset.mem_union.mp (hcov ▸ (hPQ ▸ Finset.mem_union_right P hx)) with h | h
          · exact h
          · exact absurd (hB_P h) (Finset.disjoint_right.mp hdisjPQ hx)
    dsimp only
    split_ifs with hok
    · obtain ⟨hd, hu, hia, hib⟩ := of_decide_eq_true hok
      exact ⟨hd, hu, hia, hib, huniq⟩
    · rintro ⟨P, Q, hdisjPQ, hPQ, hP, hQ⟩
      apply hok
      rw [decide_eq_true_eq]
      rcases huniq P Q hdisjPQ hPQ hP hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hdisjPQ, hPQ, hP, hQ⟩
      · exact ⟨hdisjPQ.symm, by rw [Finset.union_comm]; exact hPQ, hQ, hP⟩

/-- Collect bipartitions of all connected components of `G[U]`. -/
def allComponentShores (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (U : Finset (Fin N)) : Option (List (Finset (Fin N) × Finset (Fin N))) :=
  (componentsOf G U).mapM (fun C => bipartiteShores G C)

/-- One DP transition step for a component bipartition `(A, B)`. -/
def orientStep (dp : ℕ → Option (Finset (Fin N))) (A B : Finset (Fin N)) :
    ℕ → Option (Finset (Fin N)) := fun b =>
  match if A.card ≤ b then (dp (b - A.card)).map (· ∪ A) else none with
  | some S => some S
  | none => if B.card ≤ b then (dp (b - B.card)).map (· ∪ B) else none

/-- **Exact two-color orientation DP (`orient`)**: finds a subset `P ⊆ U` of cardinality `s`
such that both `P` and `U \ P` are independent in `G`, iff one exists. -/
def orientTwoColor (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (U : Finset (Fin N)) (s : ℕ) : Option (Finset (Fin N)) :=
  match allComponentShores G U with
  | none => none
  | some shores =>
    let dp := shores.foldl (fun acc ab => orientStep acc ab.1 ab.2)
      (fun b => if b = 0 then some ∅ else none)
    dp s

lemma orient_foldl_spec (G : SimpleGraph (Fin N)) :
    ∀ (shores : List (Finset (Fin N) × Finset (Fin N)))
      (dp0 : ℕ → Option (Finset (Fin N))) (U0 : Finset (Fin N)),
      (∀ b P, dp0 b = some P → P ⊆ U0 ∧ P.card = b ∧ IsIndep G P ∧ IsIndep G (U0 \ P)) →
      (∀ P, P ⊆ U0 → IsIndep G P → IsIndep G (U0 \ P) → (dp0 P.card).isSome = true) →
      (∀ ab ∈ shores, Disjoint ab.1 ab.2 ∧ IsIndep G ab.1 ∧ IsIndep G ab.2 ∧
        Disjoint (ab.1 ∪ ab.2) U0 ∧
        (∀ x ∈ ab.1 ∪ ab.2, ∀ y ∈ U0, ¬ G.Adj x y)) →
      shores.Pairwise (fun ab1 ab2 => Disjoint (ab1.1 ∪ ab1.2) (ab2.1 ∪ ab2.2) ∧
        ∀ x ∈ ab1.1 ∪ ab1.2, ∀ y ∈ ab2.1 ∪ ab2.2, ¬ G.Adj x y) →
      (∀ ab ∈ shores, ∀ P : Finset (Fin N), P ⊆ ab.1 ∪ ab.2 → IsIndep G P →
        IsIndep G ((ab.1 ∪ ab.2) \ P) → P = ab.1 ∨ P = ab.2) →
      let Uall := shores.foldr (fun ab acc => (ab.1 ∪ ab.2) ∪ acc) U0
      let dp := shores.foldl (fun acc ab => orientStep acc ab.1 ab.2) dp0
      (∀ b P, dp b = some P → P ⊆ Uall ∧ P.card = b ∧ IsIndep G P ∧ IsIndep G (Uall \ P)) ∧
      (∀ P, P ⊆ Uall → IsIndep G P → IsIndep G (Uall \ P) → (dp P.card).isSome = true) := by
  intro shores
  induction shores with
  | nil =>
    intro dp0 U0 hsnd hcmp _ _ _
    exact ⟨hsnd, hcmp⟩
  | cons ab rest ih =>
    obtain ⟨A, B⟩ := ab
    intro dp0 U0 hsnd hcmp hall hpw huniq
    have ⟨hABdisj, hAind, hBind, hABdisjU0, hnoedgeU0⟩ := hall (A, B) List.mem_cons_self
    have ⟨hpw_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
    set dp1 := orientStep dp0 A B
    set U1 := (A ∪ B) ∪ U0
    have hsnd1 : ∀ b P, dp1 b = some P → P ⊆ U1 ∧ P.card = b ∧ IsIndep G P ∧ IsIndep G (U1 \ P) := by
      intro b P hdp1
      unfold dp1 orientStep at hdp1
      -- Helper for either choice `(X, Y)` = `(A, B)` or `(B, A)`
      have hchoice : ∀ X Y : Finset (Fin N),
          X ∪ Y = A ∪ B → Disjoint X Y → IsIndep G X → IsIndep G Y →
          X.card ≤ b → ∀ P0, dp0 (b - X.card) = some P0 → P = P0 ∪ X →
          P ⊆ U1 ∧ P.card = b ∧ IsIndep G P ∧ IsIndep G (U1 \ P) := by
        intro X Y hXY hXYd hXi hYi hXb P0 hP0 hPeq
        obtain ⟨hP0U0, hP0card, hP0i, hP0ci⟩ := hsnd (b - X.card) P0 hP0
        have hXdisjU0 : Disjoint X U0 := Disjoint.mono_left (hXY ▸ Finset.subset_union_left) hABdisjU0
        have hYdisjU0 : Disjoint Y U0 := Disjoint.mono_left (hXY ▸ Finset.subset_union_right) hABdisjU0
        have hXdisjP0 : Disjoint P0 X := (Disjoint.mono_right hP0U0 hXdisjU0).symm
        have hdiff_eq : U1 \ P = (U0 \ P0) ∪ Y := by
          ext z
          simp only [U1, hPeq, ← hXY, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨(hzX | hzY) | hzU0, hnot⟩
            · exact absurd (Or.inr hzX) hnot
            · exact Or.inr hzY
            · exact Or.inl ⟨hzU0, fun h => hnot (Or.inl h)⟩
          · rintro (⟨hzU0, hzP0⟩ | hzY)
            · refine ⟨Or.inr hzU0, ?_⟩
              rintro (h | h)
              · exact hzP0 h
              · exact Finset.disjoint_left.mp hXdisjU0 h hzU0
            · refine ⟨Or.inl (Or.inr hzY), ?_⟩
              rintro (h | h)
              · exact Finset.disjoint_left.mp hYdisjU0 hzY (hP0U0 h)
              · exact Finset.disjoint_left.mp hXYd h hzY
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hPeq]; exact Finset.union_subset (Subset.trans hP0U0 Finset.subset_union_right)
            (Subset.trans (hXY ▸ Finset.subset_union_left) Finset.subset_union_left)
        · rw [hPeq, Finset.card_union_of_disjoint hXdisjP0, hP0card]; omega
        · rw [hPeq]; intro x hx y hy
          rcases Finset.mem_union.mp hx with hx0 | hxX <;> rcases Finset.mem_union.mp hy with hy0 | hyX
          · exact hP0i x hx0 y hy0
          · exact fun hadj => hnoedgeU0 y (hXY ▸ Finset.mem_union_left Y hyX) x (hP0U0 hx0) hadj.symm
          · exact fun hadj => hnoedgeU0 x (hXY ▸ Finset.mem_union_left Y hxX) y (hP0U0 hy0) hadj
          · exact hXi x hxX y hyX
        · rw [hdiff_eq]; intro x hx y hy
          rcases Finset.mem_union.mp hx with hx0 | hxY <;> rcases Finset.mem_union.mp hy with hy0 | hyY
          · exact hP0ci x hx0 y hy0
          · exact fun hadj => hnoedgeU0 y (hXY ▸ Finset.mem_union_right X hyY) x (Finset.mem_sdiff.mp hx0).1 hadj.symm
          · exact fun hadj => hnoedgeU0 x (hXY ▸ Finset.mem_union_right X hxY) y (Finset.mem_sdiff.mp hy0).1 hadj
          · exact hYi x hxY y hyY
      cases hm1 : (if A.card ≤ b then (dp0 (b - A.card)).map (· ∪ A) else none) with
      | some S =>
        rw [hm1] at hdp1; cases hdp1
        split_ifs at hm1 with hAb
        cases h0 : dp0 (b - A.card) with
        | none => rw [h0] at hm1; simp at hm1
        | some P0 =>
          rw [h0] at hm1; simp only [Option.map_some, Option.some.injEq] at hm1
          exact hchoice A B rfl hABdisj hAind hBind hAb P0 h0 hm1.symm
      | none =>
        rw [hm1] at hdp1
        split_ifs at hdp1 with hBb
        cases h0 : dp0 (b - B.card) with
        | none => rw [h0] at hdp1; simp at hdp1
        | some P0 =>
          rw [h0] at hdp1; simp only [Option.map_some, Option.some.injEq] at hdp1
          exact hchoice B A (Finset.union_comm B A) hABdisj.symm hBind hAind hBb P0 h0 hdp1.symm
    have hcmp1 : ∀ P, P ⊆ U1 → IsIndep G P → IsIndep G (U1 \ P) → (dp1 P.card).isSome = true := by
      intro P hPU1 hPi hPci
      set P0 := P ∩ U0
      set P1 := P ∩ (A ∪ B)
      have hPsplit : P = P0 ∪ P1 := by
        ext x; simp only [P0, P1, Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hx => by
          rcases Finset.mem_union.mp (hPU1 hx) with h | h
          · exact Or.inr ⟨hx, Finset.mem_union.mp h⟩
          · exact Or.inl ⟨hx, h⟩, fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
      have hP01_disj : Disjoint P0 P1 := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hABdisjU0.symm
      have hPcard : P.card = P0.card + P1.card := by rw [hPsplit, Finset.card_union_of_disjoint hP01_disj]
      have hP0_isSome : (dp0 P0.card).isSome = true := by
        refine hcmp P0 Finset.inter_subset_right
          (fun x hx y hy => hPi x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1) ?_
        intro x hx y hy
        exact hPci x (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1,
          fun hp => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hp, (Finset.mem_sdiff.mp hx).1⟩)⟩)
          y (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hy).1,
          fun hp => (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mpr ⟨hp, (Finset.mem_sdiff.mp hy).1⟩)⟩)
      have hP1_eq : P1 = A ∨ P1 = B := by
        refine huniq (A, B) List.mem_cons_self P1 Finset.inter_subset_right
          (fun x hx y hy => hPi x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1) ?_
        intro x hx y hy
        exact hPci x (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1,
          fun hp => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hp, (Finset.mem_sdiff.mp hx).1⟩)⟩)
          y (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hy).1,
          fun hp => (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mpr ⟨hp, (Finset.mem_sdiff.mp hy).1⟩)⟩)
      unfold dp1 orientStep
      rcases hP1_eq with hA | hB
      · have hsub : P.card - A.card = P0.card := by rw [hPcard, hA]; omega
        have hle : A.card ≤ P.card := by rw [hPcard, hA]; omega
        simp only [eq_true hle, ↓reduceIte, hsub]
        cases h0 : dp0 P0.card with
        | none => rw [h0] at hP0_isSome; simp at hP0_isSome
        | some _ => simp
      · cases hm1 : (if A.card ≤ P.card then (dp0 (P.card - A.card)).map (· ∪ A) else none) with
        | some _ => simp
        | none =>
          have hsub : P.card - B.card = P0.card := by rw [hPcard, hB]; omega
          have hle : B.card ≤ P.card := by rw [hPcard, hB]; omega
          simp only [eq_true hle, ↓reduceIte, hsub]
          cases h0 : dp0 P0.card with
          | none => rw [h0] at hP0_isSome; simp at hP0_isSome
          | some _ => simp
    have hrec := ih dp1 U1 hsnd1 hcmp1
      (fun xy hxy => by
        have h1 := hall xy (List.mem_cons_of_mem _ hxy)
        have h2 := hpw_hd xy hxy
        refine ⟨h1.1, h1.2.1, h1.2.2.1, Finset.disjoint_union_right.mpr ⟨h2.1.symm, h1.2.2.2.1⟩, ?_⟩
        intro x hx y hy hadj
        rcases Finset.mem_union.mp hy with hyAB | hyU0
        · exact h2.2 y hyAB x hx hadj.symm
        · exact h1.2.2.2.2 x hx y hyU0 hadj)
      hpw_tl
      (fun xy hxy => huniq xy (List.mem_cons_of_mem _ hxy))
    -- Note `Uall` equals `rest.foldr ... ((A ∪ B) ∪ U0)` by associativity/commutativity of `∪`!
    have hUall_eq : rest.foldr (fun xy acc => (xy.1 ∪ xy.2) ∪ acc) U1 =
        (A ∪ B) ∪ rest.foldr (fun xy acc => (xy.1 ∪ xy.2) ∪ acc) U0 := by
      clear hrec ih hsnd1 hcmp1 hpw hpw_hd hpw_tl huniq hall hcmp hsnd
      induction rest with
      | nil => rfl
      | cons cd tl ihr =>
        simp only [List.foldr_cons]
        rw [ihr, Finset.union_left_comm]
    rw [List.foldl_cons, List.foldr_cons, ← hUall_eq]
    exact hrec

/-- Exact soundness and completeness of `orientTwoColor`. -/
theorem orientTwoColor_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (U : Finset (Fin N)) (s : ℕ) :
    match orientTwoColor G U s with
    | some P => P ⊆ U ∧ P.card = s ∧ IsIndep G P ∧ IsIndep G (U \ P)
    | none => ¬ ∃ P : Finset (Fin N), P ⊆ U ∧ P.card = s ∧ IsIndep G P ∧ IsIndep G (U \ P) := by
  unfold orientTwoColor allComponentShores
  have hcomps := componentsOf_spec G U
  obtain ⟨hprops, hpw, hcov⟩ := hcomps
  cases hm : (componentsOf G U).mapM (fun C => bipartiteShores G C) with
  | none =>
    rintro ⟨P, hPU, _, hPi, hPci⟩
    -- Every component `C ∈ componentsOf G U` is bipartite (restricted from `(P, U \ P)`),
    -- so `mapM` cannot return `none`!
    have hball : ∀ C ∈ componentsOf G U, (bipartiteShores G C).isSome = true := by
      intro C hC
      have ⟨hCU, _, _, hCconn⟩ := hprops C hC
      have hsp := bipartiteShores_spec G hCconn
      cases hb : bipartiteShores G C with
      | some _ => rfl
      | none =>
        rw [hb] at hsp
        exfalso
        refine hsp ⟨C ∩ P, C \ P, Finset.disjoint_left.mpr (fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2), ?_, ?_, ?_⟩
        · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hxP : x ∈ P <;> simp [hxP]
        · exact fun x hx y hy => hPi x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2
        · exact fun x hx y hy => hPci x (Finset.mem_sdiff.mpr ⟨hCU (Finset.mem_sdiff.mp hx).1,
            (Finset.mem_sdiff.mp hx).2⟩) y (Finset.mem_sdiff.mpr ⟨hCU (Finset.mem_sdiff.mp hy).1,
            (Finset.mem_sdiff.mp hy).2⟩)
    -- Show `List.mapM f l = none → ∃ x ∈ l, f x = none`
    have hmapM_none : ∀ (l : List (Finset (Fin N))) (f : Finset (Fin N) → Option (Finset (Fin N) × Finset (Fin N))),
        l.mapM f = none → ∃ C ∈ l, f C = none := by
      intro l f
      induction l with
      | nil => intro h; simp at h
      | cons a tl ihl =>
        intro h
        simp only [List.mapM_cons, bind, Option.bind] at h
        cases hfa : f a with
        | none => exact ⟨a, List.mem_cons_self, hfa⟩
        | some v =>
          rw [hfa] at h
          cases htl : tl.mapM f with
          | none => obtain ⟨C, hC, hCnone⟩ := ihl htl; exact ⟨C, List.mem_cons_of_mem a hC, hCnone⟩
          | some _ => rw [htl] at h; simp at h
    obtain ⟨C, hC, hCnone⟩ := hmapM_none _ _ hm
    have := hball C hC; rw [hCnone] at this; simp at this
  | some shores =>
    -- Relate `shores` entry-by-entry with `componentsOf G U`!
    have hrel : ∀ (cs : List (Finset (Fin N))) (sh : List (Finset (Fin N) × Finset (Fin N))),
        cs.mapM (fun C => bipartiteShores G C) = some sh →
        (∀ C ∈ cs, C ⊆ U ∧ C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C) ∧
          (∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y)) →
        cs.Pairwise Disjoint →
        (∀ ab ∈ sh, Disjoint ab.1 ab.2 ∧ IsIndep G ab.1 ∧ IsIndep G ab.2 ∧
          Disjoint (ab.1 ∪ ab.2) ∅ ∧ ∀ x ∈ ab.1 ∪ ab.2, ∀ y ∈ (∅ : Finset (Fin N)), ¬ G.Adj x y) ∧
        sh.Pairwise (fun ab1 ab2 => Disjoint (ab1.1 ∪ ab1.2) (ab2.1 ∪ ab2.2) ∧
          ∀ x ∈ ab1.1 ∪ ab1.2, ∀ y ∈ ab2.1 ∪ ab2.2, ¬ G.Adj x y) ∧
        (∀ ab ∈ sh, ∀ P : Finset (Fin N), P ⊆ ab.1 ∪ ab.2 → IsIndep G P →
          IsIndep G ((ab.1 ∪ ab.2) \ P) → P = ab.1 ∨ P = ab.2) ∧
        sh.foldr (fun ab acc => (ab.1 ∪ ab.2) ∪ acc) ∅ = cs.foldr (· ∪ ·) ∅ := by
      intro cs
      induction cs with
      | nil =>
        intro sh hsh _ _
        simp only [List.mapM_nil, pure, Option.some.injEq] at hsh
        subst hsh; simp
      | cons C tl ihc =>
        intro sh hsh hpr hpwc
        simp only [List.mapM_cons, bind, Option.bind] at hsh
        cases hbC : bipartiteShores G C with
        | none => rw [hbC] at hsh; simp at hsh
        | some ab =>
          rw [hbC] at hsh
          cases htl : tl.mapM (fun D => bipartiteShores G D) with
          | none => rw [htl] at hsh; simp at hsh
          | some sh_tl =>
            rw [htl] at hsh; simp only [pure, Option.some.injEq] at hsh
            subst hsh
            have ⟨hCU, _, hCcl, hCconn⟩ := hpr C List.mem_cons_self
            have hspC := bipartiteShores_spec G hCconn
            rw [hbC] at hspC
            obtain ⟨hdisjAB, hABeqC, hAi, hBi, huniqC⟩ := hspC
            have ⟨hpw_hd, hpw_tl⟩ := List.pairwise_cons.mp hpwc
            have hrec := ihc sh_tl htl (fun D hD => hpr D (List.mem_cons_of_mem C hD)) hpw_tl
            -- Helper: every `xy ∈ sh_tl` has `xy.1 ∪ xy.2 ∈ tl`!
            have hmem_tl : ∀ xy ∈ sh_tl, xy.1 ∪ xy.2 ∈ tl := by
              clear hrec hpw_hd hpw_tl hpwc hpr ihc
              revert sh_tl
              induction tl with
              | nil => intro sh_tl h; simp at h; subst h; intro _ hm; simp at hm
              | cons D tl' iht =>
                intro sh_tl h
                simp only [List.mapM_cons, bind, Option.bind] at h
                cases hbD : bipartiteShores G D with
                | none => rw [hbD] at h; simp at h
                | some uv =>
                  rw [hbD] at h
                  cases htl' : tl'.mapM (fun E => bipartiteShores G E) with
                  | none => rw [htl'] at h; simp at h
                  | some sh_tl' =>
                    rw [htl'] at h; simp only [pure, Option.some.injEq] at h
                    subst h
                    -- Wait: `uv.1 ∪ uv.2 = D` needs `bipartiteShores_spec`? Even easier: `bipartiteShores` explicitly checks `A ∪ B = C` via `decide`!
                    have huvD : uv.1 ∪ uv.2 = D := by
                      unfold bipartiteShores at hbD
                      cases hsD : D.sort (· ≤ ·) with
                      | nil =>
                        rw [hsD] at hbD; cases hbD
                        have hDe : D = ∅ := by
                          rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
                          have := (Finset.mem_sort (· ≤ ·)).mpr hx; rw [hsD] at this; simp at this
                        simp [hDe]
                      | cons v0 _ =>
                        rw [hsD] at hbD; dsimp only at hbD
                        split_ifs at hbD with hok
                        · cases hbD; exact (of_decide_eq_true hok).2.1
                    intro xy hxy
                    rcases List.mem_cons.mp hxy with rfl | hxy'
                    · rw [huvD]; exact List.mem_cons_self
                    · exact List.mem_cons_of_mem D (iht sh_tl' htl' xy hxy')
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro xy hxy
              rcases List.mem_cons.mp hxy with rfl | hxy'
              · exact ⟨hdisjAB, hAi, hBi, Finset.disjoint_empty_right _, fun _ _ _ h => by simp at h⟩
              · exact hrec.1 xy hxy'
            · rw [List.pairwise_cons]
              refine ⟨fun xy hxy => ?_, hrec.2.1⟩
              have hDmem := hmem_tl xy hxy
              have hdisjCD := hpw_hd (xy.1 ∪ xy.2) hDmem
              have hDU := (hpr (xy.1 ∪ xy.2) (List.mem_cons_of_mem C hDmem)).1
              rw [hABeqC]
              refine ⟨hdisjCD, fun x hx y hy hadj => ?_⟩
              exact Finset.disjoint_left.mp hdisjCD (hCcl x hx y (hDU hy) hadj) hy
            · intro xy hxy P hPsub hPi hPci
              rcases List.mem_cons.mp hxy with rfl | hxy'
              · rcases huniqC P ((xy.1 ∪ xy.2) \ P) Finset.disjoint_sdiff
                    ((Finset.union_sdiff_of_subset hPsub).trans hABeqC) hPi hPci with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
              · exact hrec.2.2.1 xy hxy' P hPsub hPi hPci
            · simp only [List.foldr_cons, hABeqC, hrec.2.2.2]
    obtain ⟨hall, hpw_sh, huniq_sh, hcov_sh⟩ := hrel (componentsOf G U) shores hm hprops hpw
    have hfold := orient_foldl_spec G shores (fun b => if b = 0 then some ∅ else none) ∅
      (fun b P h => by
        split_ifs at h with hb
        · cases h; exact ⟨Subset.rfl, hb.symm, fun _ h => by simp at h, fun _ h => by simp at h⟩)
      (fun P hP _ _ => by have hPe : P = ∅ := Finset.subset_empty.mp hP; simp [hPe])
      hall hpw_sh huniq_sh
    rw [hcov_sh, hcov] at hfold
    dsimp only
    cases hres : shores.foldl (fun acc ab => orientStep acc ab.1 ab.2)
        (fun b => if b = 0 then some ∅ else none) s with
    | some P => exact hfold.1 s P hres
    | none =>
      rintro ⟨P, hPU, hPs, hPi, hPci⟩
      have hsome := hfold.2 P hPU hPi hPci
      rw [hPs, hres] at hsome; simp at hsome

/-- Any connected bipartite graph `C = A ∪ B` of maximum degree `≤ 2` has `|A.card - B.card| ≤ 1`,
and if `B.card = A.card + 1` then every vertex of degree `≤ 1` in `C` belongs to `B`. -/
lemma deg2_bipartite_comp_balance (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {A B : Finset (Fin N)} (hdisj : Disjoint A B) (hA : IsIndep G A) (hB : IsIndep G B)
    (hne : (A ∪ B).Nonempty)
    (hconn : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, ReachIn G (A ∪ B) x y)
    (hdeg2 : ∀ x ∈ A ∪ B, degIn G (A ∪ B) x ≤ 2) :
    A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 ∧
    (B.card = A.card + 1 → ∀ x ∈ A, degIn G (A ∪ B) x = 2) ∧
    (A.card = B.card + 1 → ∀ x ∈ B, degIn G (A ∪ B) x = 2) := by
  have hedge := bipartite_connected_edges_ge G hdisj hA hB hne hconn
  have hsym := sum_degIn_bipartite_eq G hdisj hA hB
  have hleA : ∑ a ∈ A, degIn G (A ∪ B) a ≤ 2 * A.card := by
    calc ∑ a ∈ A, degIn G (A ∪ B) a
        ≤ ∑ _a ∈ A, 2 := Finset.sum_le_sum (fun a ha => hdeg2 a (Finset.mem_union_left B ha))
      _ = 2 * A.card := by simp [Nat.mul_comm]
  have hleB : ∑ b ∈ B, degIn G (A ∪ B) b ≤ 2 * B.card := by
    calc ∑ b ∈ B, degIn G (A ∪ B) b
        ≤ ∑ _b ∈ B, 2 := Finset.sum_le_sum (fun b hb => hdeg2 b (Finset.mem_union_right A hb))
      _ = 2 * B.card := by simp [Nat.mul_comm]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hBA x hx
    have hsum_eq : ∑ a ∈ A, degIn G (A ∪ B) a = 2 * A.card := by omega
    have h1 := hdeg2 x (Finset.mem_union_left B hx)
    by_contra hne2
    have hlt : degIn G (A ∪ B) x < 2 := by omega
    have hsum_lt : ∑ a ∈ A, degIn G (A ∪ B) a < 2 * A.card := by
      rw [← Finset.add_sum_erase _ _ hx]
      have hrest : ∑ a ∈ A.erase x, degIn G (A ∪ B) a ≤ 2 * (A.card - 1) := by
        calc ∑ a ∈ A.erase x, degIn G (A ∪ B) a
            ≤ ∑ _a ∈ A.erase x, 2 := Finset.sum_le_sum (fun a ha => hdeg2 a (Finset.mem_union_left B (Finset.mem_erase.mp ha).2))
          _ = (A.erase x).card * 2 := by simp
          _ = 2 * (A.card - 1) := by rw [Finset.card_erase_of_mem hx, Nat.mul_comm]
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    omega
  · intro hAB x hx
    have hsum_eq : ∑ b ∈ B, degIn G (A ∪ B) b = 2 * B.card := by omega
    have h1 := hdeg2 x (Finset.mem_union_right A hx)
    by_contra hne2
    have hlt : degIn G (A ∪ B) x < 2 := by omega
    have hsum_lt : ∑ b ∈ B, degIn G (A ∪ B) b < 2 * B.card := by
      rw [← Finset.add_sum_erase _ _ hx]
      have hrest : ∑ b ∈ B.erase x, degIn G (A ∪ B) b ≤ 2 * (B.card - 1) := by
        calc ∑ b ∈ B.erase x, degIn G (A ∪ B) b
            ≤ ∑ _b ∈ B.erase x, 2 := Finset.sum_le_sum (fun b hb => hdeg2 b (Finset.mem_union_right A (Finset.mem_erase.mp hb).2))
          _ = (B.erase x).card * 2 := by simp
          _ = 2 * (B.card - 1) := by rw [Finset.card_erase_of_mem hx, Nat.mul_comm]
      have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    omega

/-- Helper: given a list of pairwise-disjoint bipartite components `(A_i, B_i)` each satisfying
`|A_i.card - B_i.card| ≤ 1`, and a target `s` with `∑ (A_i.card + B_i.card) = 2 * s`, one can
orient each component to hit total size `s` (even while fixing up to `k_fix` chosen orientations
as long as the remaining `m_rem` odd components satisfy `|imbalance| ≤ m_rem`). -/
lemma orient_imbalance_exists (G : SimpleGraph (Fin N)) :
    ∀ (shores : List (Finset (Fin N) × Finset (Fin N))) (d : ℤ),
      (∀ ab ∈ shores, Disjoint ab.1 ab.2 ∧ IsIndep G ab.1 ∧ IsIndep G ab.2 ∧
        (ab.1.card : ℤ) - (ab.2.card : ℤ) ∈ ({-1, 0, 1} : Set ℤ)) →
      shores.Pairwise (fun ab1 ab2 => Disjoint (ab1.1 ∪ ab1.2) (ab2.1 ∪ ab2.2) ∧
        ∀ x ∈ ab1.1 ∪ ab1.2, ∀ y ∈ ab2.1 ∪ ab2.2, ¬ G.Adj x y) →
      |d| ≤ ((shores.filter (fun ab => ab.1.card ≠ ab.2.card)).length : ℤ) →
      (d - ((shores.filter (fun ab => ab.1.card ≠ ab.2.card)).length : ℤ)) % 2 = 0 →
      let U := shores.foldr (fun ab acc => (ab.1 ∪ ab.2) ∪ acc) ∅
      ∃ P : Finset (Fin N), P ⊆ U ∧ IsIndep G P ∧ IsIndep G (U \ P) ∧
        (P.card : ℤ) - ((U \ P).card : ℤ) = d := by
  intro shores
  induction shores with
  | nil =>
    intro d _ _ hle _
    have hd0 : d = 0 := by simp at hle; omega
    subst hd0
    exact ⟨∅, Subset.rfl, fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩
  | cons ab rest ih =>
    obtain ⟨A, B⟩ := ab
    intro d hall hpw hle hpar
    have ⟨hABd, hAi, hBi, hdiff⟩ := hall (A, B) List.mem_cons_self
    have ⟨hpw_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
    have hall_tl := fun xy hxy => hall xy (List.mem_cons_of_mem _ hxy)
    set U_tl := rest.foldr (fun xy acc => (xy.1 ∪ xy.2) ∪ acc) ∅
    have hdisj_tl : Disjoint (A ∪ B) U_tl := by
      clear ih hle hpar hall hall_tl hpw hpw_tl
      induction rest with
      | nil => simp [U_tl]
      | cons cd tl ihr =>
        have h1 := hpw_hd cd List.mem_cons_self
        have h2 := ihr (fun xy hxy => hpw_hd xy (List.mem_cons_of_mem cd hxy))
        exact Finset.disjoint_union_right.mpr ⟨h1.1, h2⟩
    have hnoedge_tl : ∀ x ∈ A ∪ B, ∀ y ∈ U_tl, ¬ G.Adj x y := by
      clear ih hle hpar hall hall_tl hpw hpw_tl hdisj_tl
      induction rest with
      | nil => intro _ _ _ h; simp [U_tl] at h
      | cons cd tl ihr =>
        intro x hx y hy
        simp only [U_tl, List.foldr_cons, Finset.mem_union] at hy
        rcases hy with h | h
        · exact (hpw_hd cd List.mem_cons_self).2 x hx y (Finset.mem_union.mpr h)
        · exact ihr (fun xy hxy => hpw_hd xy (List.mem_cons_of_mem cd hxy)) x hx y h
    -- Helper combining `(X, Y) ∈ {(A, B), (B, A)}` with `P_tl ⊆ U_tl`!
    have hcomb : ∀ (X Y : Finset (Fin N)) (P_tl : Finset (Fin N)),
        X ∪ Y = A ∪ B → Disjoint X Y → IsIndep G X → IsIndep G Y →
        P_tl ⊆ U_tl → IsIndep G P_tl → IsIndep G (U_tl \ P_tl) →
        let U := (A ∪ B) ∪ U_tl
        let P := X ∪ P_tl
        P ⊆ U ∧ IsIndep G P ∧ IsIndep G (U \ P) ∧
        (P.card : ℤ) - ((U \ P).card : ℤ) =
          ((X.card : ℤ) - (Y.card : ℤ)) + ((P_tl.card : ℤ) - ((U_tl \ P_tl).card : ℤ)) := by
      intro X Y P_tl hXY hXYd hXi hYi hPsub hPi hPci
      have hXdisjU : Disjoint X U_tl := Disjoint.mono_left (hXY ▸ Finset.subset_union_left) hdisj_tl
      have hYdisjU : Disjoint Y U_tl := Disjoint.mono_left (hXY ▸ Finset.subset_union_right) hdisj_tl
      have hXdisjP : Disjoint X P_tl := Disjoint.mono_right hPsub hXdisjU
      have hYdisjQ : Disjoint Y (U_tl \ P_tl) := Disjoint.mono_right Finset.sdiff_subset hYdisjU
      have hdiff_eq : ((A ∪ B) ∪ U_tl) \ (X ∪ P_tl) = Y ∪ (U_tl \ P_tl) := by
        ext z
        simp only [← hXY, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨(hzX | hzY) | hzU, hnot⟩
          · exact absurd (Or.inl hzX) hnot
          · exact Or.inl hzY
          · exact Or.inr ⟨hzU, fun h => hnot (Or.inr h)⟩
        · rintro (hzY | ⟨hzU, hzP⟩)
          · refine ⟨Or.inl (Or.inr hzY), ?_⟩
            rintro (h | h)
            · exact Finset.disjoint_left.mp hXYd h hzY
            · exact Finset.disjoint_left.mp hYdisjU hzY (hPsub h)
          · refine ⟨Or.inr hzU, ?_⟩
            rintro (h | h)
            · exact Finset.disjoint_left.mp hXdisjU h hzU
            · exact hzP h
      refine ⟨Finset.union_subset (Subset.trans (hXY ▸ Finset.subset_union_left) Finset.subset_union_left)
          (Subset.trans hPsub Finset.subset_union_right), ?_, ?_, ?_⟩
      · intro x hx y hy
        rcases Finset.mem_union.mp hx with hxX | hxP <;> rcases Finset.mem_union.mp hy with hyX | hyP
        · exact hXi x hxX y hyX
        · exact hnoedge_tl x (hXY ▸ Finset.mem_union_left Y hxX) y (hPsub hyP)
        · exact fun hadj => hnoedge_tl y (hXY ▸ Finset.mem_union_left Y hyX) x (hPsub hxP) hadj.symm
        · exact hPi x hxP y hyP
      · rw [hdiff_eq]
        intro x hx y hy
        rcases Finset.mem_union.mp hx with hxY | hxQ <;> rcases Finset.mem_union.mp hy with hyY | hyQ
        · exact hYi x hxY y hyY
        · exact hnoedge_tl x (hXY ▸ Finset.mem_union_right X hxY) y (Finset.mem_sdiff.mp hyQ).1
        · exact fun hadj => hnoedge_tl y (hXY ▸ Finset.mem_union_right X hyY) x (Finset.mem_sdiff.mp hxQ).1 hadj.symm
        · exact hPci x hxQ y hyQ
      · rw [hdiff_eq, Finset.card_union_of_disjoint hXdisjP, Finset.card_union_of_disjoint hYdisjQ]
        push_cast; ring
    by_cases heq : A.card = B.card
    · have hfilt : ((A, B) :: rest).filter (fun ab => ab.1.card ≠ ab.2.card) =
          rest.filter (fun ab => ab.1.card ≠ ab.2.card) := by simp [heq]
      rw [hfilt] at hle hpar
      obtain ⟨P_tl, hPsub, hPi, hPci, hPd⟩ := ih d hall_tl hpw_tl hle hpar
      have hc := hcomb A B P_tl rfl hABd hAi hBi hPsub hPi hPci
      refine ⟨A ∪ P_tl, hc.1, hc.2.1, hc.2.2.1, ?_⟩
      simp only [List.foldr_cons]; rw [hc.2.2.2, heq, hPd]; ring
    · have hfilt : (((A, B) :: rest).filter (fun ab => ab.1.card ≠ ab.2.card)).length =
          (rest.filter (fun ab => ab.1.card ≠ ab.2.card)).length + 1 := by simp [heq]
      rw [hfilt] at hle hpar
      push_cast at hle hpar
      -- Pick orientation `(X, Y)` whose sign `±1` moves `d` toward `0`!
      have hsign : (A.card : ℤ) - (B.card : ℤ) = 1 ∨ (A.card : ℤ) - (B.card : ℤ) = -1 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdiff
        rcases hdiff with h | h | h
        · exact Or.inr h
        · exfalso; exact heq (by omega)
        · exact Or.inl h
      set d' : ℤ := if 0 ≤ d then d - 1 else d + 1
      have hd'_le : |d'| ≤ ((rest.filter (fun ab => ab.1.card ≠ ab.2.card)).length : ℤ) := by
        dsimp only [d']; split_ifs <;> rw [abs_le] at hle ⊢ <;> omega
      have hd'_par : (d' - ((rest.filter (fun ab => ab.1.card ≠ ab.2.card)).length : ℤ)) % 2 = 0 := by
        dsimp only [d']; split_ifs <;> omega
      obtain ⟨P_tl, hPsub, hPi, hPci, hPd⟩ := ih d' hall_tl hpw_tl hd'_le hd'_par
      by_cases hd0 : 0 ≤ d
      · -- Need `(X.card - Y.card) = 1`
        have hd'_eq : d' = d - 1 := by simp [d', hd0]
        rcases hsign with hpos | hneg
        · have hc := hcomb A B P_tl rfl hABd hAi hBi hPsub hPi hPci
          exact ⟨A ∪ P_tl, hc.1, hc.2.1, hc.2.2.1, by simp only [List.foldr_cons]; rw [hc.2.2.2, hpos, hPd, hd'_eq]; ring⟩
        · have hc := hcomb B A P_tl (Finset.union_comm B A) hABd.symm hBi hAi hPsub hPi hPci
          exact ⟨B ∪ P_tl, hc.1, hc.2.1, hc.2.2.1, by simp only [List.foldr_cons]; rw [hc.2.2.2, hPd, hd'_eq]; omega⟩
      · -- Need `(X.card - Y.card) = -1`
        have hd'_eq : d' = d + 1 := by simp [d', hd0]
        rcases hsign with hpos | hneg
        · have hc := hcomb B A P_tl (Finset.union_comm B A) hABd.symm hBi hAi hPsub hPi hPci
          exact ⟨B ∪ P_tl, hc.1, hc.2.1, hc.2.2.1, by simp only [List.foldr_cons]; rw [hc.2.2.2, hPd, hd'_eq]; omega⟩
        · have hc := hcomb A B P_tl rfl hABd hAi hBi hPsub hPi hPci
          exact ⟨A ∪ P_tl, hc.1, hc.2.1, hc.2.2.1, by simp only [List.foldr_cons]; rw [hc.2.2.2, hneg, hPd, hd'_eq]; ring⟩

/-- **Automatic balancing of `Δ ≤ 2` even-order bipartite graphs**:
if `U.card = 2 * s`, `G[U]` is bipartite, and `∀ x ∈ U, degIn G U x ≤ 2`, then
`∃ P ⊆ U, P.card = s ∧ IsIndep G P ∧ IsIndep G (U \ P)`. -/
theorem deg2_bipartite_balanced (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {U : Finset (Fin N)} {s : ℕ} (hcard : U.card = 2 * s)
    (hbip : ∃ P0 : Finset (Fin N), P0 ⊆ U ∧ IsIndep G P0 ∧ IsIndep G (U \ P0))
    (hdeg2 : ∀ x ∈ U, degIn G U x ≤ 2) :
    ∃ P : Finset (Fin N), P ⊆ U ∧ P.card = s ∧ IsIndep G P ∧ IsIndep G (U \ P) := by
  obtain ⟨P0, hP0U, hP0i, hP0ci⟩ := hbip
  obtain ⟨hprops, hpw, hcov⟩ := componentsOf_spec G U
  -- Split every component `C ∈ componentsOf G U` into `(C ∩ P0, C \ P0)`!
  let shores : List (Finset (Fin N) × Finset (Fin N)) :=
    (componentsOf G U).map (fun C => (C ∩ P0, C \ P0))
  have hcov_sh : shores.foldr (fun ab acc => (ab.1 ∪ ab.2) ∪ acc) ∅ = U := by
    rw [← hcov]
    have hgen : ∀ cs : List (Finset (Fin N)),
        (cs.map (fun C => (C ∩ P0, C \ P0))).foldr (fun ab acc => (ab.1 ∪ ab.2) ∪ acc) ∅ = cs.foldr (· ∪ ·) ∅ := by
      intro cs; induction cs with
      | nil => rfl
      | cons C tl ih =>
        simp only [List.map_cons, List.foldr_cons]
        have hC : C ∩ P0 ∪ C \ P0 = C := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hx : x ∈ P0 <;> simp [hx]
        rw [hC, ih]
    exact hgen (componentsOf G U)
  have hall : ∀ ab ∈ shores, Disjoint ab.1 ab.2 ∧ IsIndep G ab.1 ∧ IsIndep G ab.2 ∧
      (ab.1.card : ℤ) - (ab.2.card : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
    intro ab hab
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hab
    obtain ⟨hCU, hCne, hCcl, hCconn⟩ := hprops C hC
    have hABeq : C ∩ P0 ∪ C \ P0 = C := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ P0 <;> simp [hx]
    have hdisj : Disjoint (C ∩ P0) (C \ P0) :=
      Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
    have hAi : IsIndep G (C ∩ P0) := fun x hx y hy =>
      hP0i x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2
    have hBi : IsIndep G (C \ P0) := fun x hx y hy =>
      hP0ci x (Finset.mem_sdiff.mpr ⟨hCU (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
        y (Finset.mem_sdiff.mpr ⟨hCU (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩)
    have hbal := deg2_bipartite_comp_balance G hdisj hAi hBi (hABeq.symm ▸ hCne)
      (hABeq.symm ▸ hCconn) (fun x hx => by rw [hABeq]; exact le_trans (degIn_mono G hCU x) (hdeg2 x (hCU (hABeq ▸ hx))))
    refine ⟨hdisj, hAi, hBi, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hpw_sh : shores.Pairwise (fun ab1 ab2 => Disjoint (ab1.1 ∪ ab1.2) (ab2.1 ∪ ab2.2) ∧
      ∀ x ∈ ab1.1 ∪ ab1.2, ∀ y ∈ ab2.1 ∪ ab2.2, ¬ G.Adj x y) := by
    rw [List.pairwise_map]
    refine hpw.imp_of_mem (fun {C D} hC hD hdisj => ?_)
    have hCeq : C ∩ P0 ∪ C \ P0 = C := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ P0 <;> simp [hx]
    have hDeq : D ∩ P0 ∪ D \ P0 = D := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ P0 <;> simp [hx]
    rw [hCeq, hDeq]
    refine ⟨hdisj, fun x hx y hy hadj => ?_⟩
    exact Finset.disjoint_left.mp hdisj ((hprops C hC).2.2.1 x hx y ((hprops D hD).1 hy) hadj) hy
  -- Parity: `nOdd % 2 = U.card % 2 = 0`!
  have hodd_even : ((shores.filter (fun ab => ab.1.card ≠ ab.2.card)).length : ℤ) % 2 = 0 := by
    have hpar_sum : ∀ (l : List (Finset (Fin N) × Finset (Fin N))),
        (∀ ab ∈ l, Disjoint ab.1 ab.2 ∧
          (ab.1.card : ℤ) - (ab.2.card : ℤ) ∈ ({-1, 0, 1} : Set ℤ)) →
        l.Pairwise (fun ab1 ab2 => Disjoint (ab1.1 ∪ ab1.2) (ab2.1 ∪ ab2.2)) →
        ((l.foldr (fun (ab : Finset (Fin N) × Finset (Fin N)) acc => (ab.1 ∪ ab.2) ∪ acc) ∅).card : ℤ) % 2 =
          ((l.filter (fun ab => ab.1.card ≠ ab.2.card)).length : ℤ) % 2 := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons ab tl ihl =>
        intro hal hpl
        have ⟨h1, h2⟩ := hal ab List.mem_cons_self
        have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
        have hrec := ihl (fun xy hxy => hal xy (List.mem_cons_of_mem ab hxy)) hpt
        have hdisj_u : Disjoint (ab.1 ∪ ab.2) (tl.foldr (fun xy acc => (xy.1 ∪ xy.2) ∪ acc) ∅) := by
          clear hrec ihl hal hpt hpl
          induction tl with
          | nil => simp
          | cons cd tl' iht =>
            exact Finset.disjoint_union_right.mpr
              ⟨hph cd List.mem_cons_self, iht (fun xy hxy => hph xy (List.mem_cons_of_mem cd hxy))⟩
        simp only [List.foldr_cons]
        rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint h1]
        rw [List.filter_cons]
        by_cases heq : ab.1.card = ab.2.card
        · have hf : decide (ab.1.card ≠ ab.2.card) = false := by simp [heq]
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
          push_cast; omega
        · have ht : decide (ab.1.card ≠ ab.2.card) = true := by simp [heq]
          rw [ht]; simp only [↓reduceIte, List.length_cons]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
          push_cast; omega
    have h1 := hpar_sum shores (fun ab hab => ⟨(hall ab hab).1, (hall ab hab).2.2.2⟩)
      (hpw_sh.imp (fun h => h.1))
    rw [hcov_sh, hcard] at h1
    omega
  obtain ⟨P, hPU, hPi, hPci, hdiff0⟩ := orient_imbalance_exists G shores 0 hall hpw_sh (by simp)
    (by omega)
  rw [hcov_sh] at hPU hPci hdiff0
  have hsum_card : P.card + (U \ P).card = U.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPU]
  exact ⟨P, hPU, by omega, hPi, hPci⟩

/-! ### 3. Bounded Three-Class Edits Enumeration (`threeClassEdits`) -/

/-- Candidate independent `s`-sets within symmetric difference `≤ 3` of `(S, X, L)` on `U = S ∪ X ∪ L`. -/
def candidateEditSets (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S X L : Finset (Fin N)) : List (Finset (Fin N)) :=
  let vsS := S.sort (· ≤ ·)
  let vsX := X.sort (· ≤ ·)
  let vsL := L.sort (· ≤ ·)
  let vsD := (X ∪ L).sort (· ≤ ·)
  let vsSX := (S ∪ X).sort (· ≤ ·)
  let vsSL := (S ∪ L).sort (· ≤ ·)
  -- From S (size s - 1): +1 from D, or -1 from S and +2 from D
  let fromS1 := vsD.map (fun v => insert v S)
  let fromS3 := vsS.flatMap (fun c =>
    vsD.flatMap (fun v => vsD.filterMap (fun w =>
      if v < w then some (insert v (insert w (S.erase c))) else none)))
  -- From X (size s): no change, or -1 from X and +1 from S ∪ L
  let fromX0 := [X]
  let fromX2 := vsX.flatMap (fun x => vsSL.map (fun y => insert y (X.erase x)))
  -- From L (size s + 1): -1 from L, or -2 from L and +1 from S ∪ X
  let fromL1 := vsL.map (fun x => L.erase x)
  let fromL3 := vsL.flatMap (fun x =>
    vsL.flatMap (fun y => if x < y then vsSX.map (fun z => insert z ((L.erase x).erase y)) else []))
  (fromS1 ++ fromS3 ++ fromX0 ++ fromX2 ++ fromL1 ++ fromL3).filter
    (fun A => decide (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v))

/-- **Three-class edit search (`edits`)**: given disjoint `(S, X, L)` of sizes `(s-1, s, s+1)`,
tries every candidate `s`-set at symmetric difference `≤ 3` and tests the complement with `orientTwoColor`. -/
def threeClassEdits (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S X L : Finset (Fin N)) (s : ℕ) : Option (Finset (Fin N) × Finset (Fin N) × Finset (Fin N)) :=
  let U := S ∪ X ∪ L
  (candidateEditSets G S X L).findSome? (fun A =>
    if A.card = s then
      match orientTwoColor G (U \ A) s with
      | some B => some (A, B, (U \ A) \ B)
      | none => none
    else none)

lemma threeClassEdits_sound (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {S X L : Finset (Fin N)} {s : ℕ}
    (hSX : Disjoint S X) (hSL : Disjoint S L) (hXL : Disjoint X L)
    (hSc : S.card + 1 = s) (hXc : X.card = s) (hLc : L.card = s + 1)
    {A B C : Finset (Fin N)}
    (hres : threeClassEdits G S X L s = some (A, B, C)) :
    let U := S ∪ X ∪ L
    A ∪ B ∪ C = U ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    A.card = s ∧ B.card = s ∧ C.card = s ∧
    IsIndep G A ∧ IsIndep G B ∧ IsIndep G C := by
  unfold threeClassEdits at hres
  set U := S ∪ X ∪ L
  have hUcard : U.card = 3 * s := by
    have h1 : (S ∪ X).card = S.card + X.card := Finset.card_union_of_disjoint hSX
    have h2 : Disjoint (S ∪ X) L := Finset.disjoint_union_left.mpr ⟨hSL, hXL⟩
    have h3 : U.card = (S ∪ X).card + L.card := Finset.card_union_of_disjoint h2
    omega
  obtain ⟨A', hA'mem, hmatch⟩ := List.exists_of_findSome?_eq_some hres
  split_ifs at hmatch with hAc
  have hA'sub_and_ind : A' ⊆ U ∧ IsIndep G A' := by
    have hf := List.mem_filter.mp hA'mem
    refine ⟨?_, fun u hu v hv => of_decide_eq_true hf.2 u hu v hv⟩
    have hmem := hf.1
    simp only [List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_sort] at hmem
    rcases hmem with (((((⟨v, hv, rfl⟩ | ⟨c, _, v, hv, w, hw, hvw⟩) | rfl) | ⟨x, _, y, hy, rfl⟩) | ⟨x, _, rfl⟩) |
        ⟨x, _, y, _, hxy⟩)
    · refine Finset.insert_subset ?_ (Subset.trans Finset.subset_union_left Finset.subset_union_left)
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
    · split_ifs at hvw with hlt
      · cases hvw
        refine Finset.insert_subset ?_ (Finset.insert_subset ?_
          (Subset.trans (Finset.erase_subset _ _) (Subset.trans Finset.subset_union_left Finset.subset_union_left)))
        · rcases Finset.mem_union.mp hv with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h
        · rcases Finset.mem_union.mp hw with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h
    · exact Subset.trans Finset.subset_union_right Finset.subset_union_left
    · refine Finset.insert_subset ?_ (Subset.trans (Finset.erase_subset _ _)
        (Subset.trans Finset.subset_union_right Finset.subset_union_left))
      rcases Finset.mem_union.mp hy with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_right _ h
    · exact Subset.trans (Finset.erase_subset _ _) Finset.subset_union_right
    · split_ifs at hxy with hlt
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hxy
        exact Finset.insert_subset (Finset.mem_union_left _ ((Finset.mem_sort (· ≤ ·)).mp hz))
          (Subset.trans (Finset.erase_subset _ _) (Subset.trans (Finset.erase_subset _ _) Finset.subset_union_right))
      · simp at hxy
  have hor := orientTwoColor_spec G (U \ A') s
  cases ho : orientTwoColor G (U \ A') s with
  | none => rw [ho] at hmatch; cases hmatch
  | some B' =>
    rw [ho] at hmatch hor
    cases hmatch
    obtain ⟨hBsub, hBc, hBi, hCi⟩ := hor
    have hUA_card : (U \ A).card = 2 * s := by rw [Finset.card_sdiff_of_subset hA'sub_and_ind.1]; omega
    have hCcard : ((U \ A) \ B).card = s := by rw [Finset.card_sdiff_of_subset hBsub]; omega
    refine ⟨?_, Disjoint.mono_right hBsub Finset.disjoint_sdiff,
      Disjoint.mono_right Finset.sdiff_subset Finset.disjoint_sdiff,
      Finset.disjoint_sdiff, hAc, hBc, hCcard, hA'sub_and_ind.2, hBi, hCi⟩
    rw [Finset.union_assoc, Finset.union_sdiff_of_subset hBsub, Finset.union_sdiff_of_subset hA'sub_and_ind.1]

/-- Completeness of `threeClassEdits`: if `A` is any independent `s`-set in `U = S ∪ X ∪ L`
obtained by one of the 6 edit patterns (symmetric difference `≤ 3` from `S`, `X`, or `L`) and
`U \ A` is equally 2-colorable, then `threeClassEdits G S X L s` returns `some _`. -/
lemma threeClassEdits_complete (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {S X L A : Finset (Fin N)} {s : ℕ}
    (hAc : A.card = s) (hAi : IsIndep G A)
    (hpat : (∃ v ∈ X ∪ L, A = insert v S) ∨
            (∃ c ∈ S, ∃ v ∈ X ∪ L, ∃ w ∈ X ∪ L, v ≠ w ∧ A = insert v (insert w (S.erase c))) ∨
            (A = X) ∨
            (∃ x ∈ X, ∃ y ∈ S ∪ L, A = insert y (X.erase x)) ∨
            (∃ x ∈ L, A = L.erase x) ∨
            (∃ x ∈ L, ∃ y ∈ L, ∃ z ∈ S ∪ X, x ≠ y ∧ A = insert z ((L.erase x).erase y)))
    (hbip : ∃ B : Finset (Fin N), B ⊆ (S ∪ X ∪ L) \ A ∧ B.card = s ∧
      IsIndep G B ∧ IsIndep G (((S ∪ X ∪ L) \ A) \ B)) :
    (threeClassEdits G S X L s).isSome = true := by
  have hAmem : A ∈ candidateEditSets G S X L := by
    unfold candidateEditSets
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true hAi⟩
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_sort]
    rcases hpat with ⟨v, hv, rfl⟩ | ⟨c, hc, v, hv, w, hw, hvw, rfl⟩ | rfl |
        ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, z, hz, hxy, rfl⟩
    · left; left; left; left; left; exact ⟨v, hv, rfl⟩
    · left; left; left; left; right
      rcases lt_or_gt_of_ne hvw with hlt | hgt
      · exact ⟨c, hc, v, hv, w, hw, by simp [hlt]⟩
      · exact ⟨c, hc, w, hw, v, hv, by simp [hgt, Finset.insert_comm]⟩
    · left; left; left; right; rfl
    · left; left; right; exact ⟨x, hx, y, hy, rfl⟩
    · left; right; exact ⟨x, hx, rfl⟩
    · right
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨x, hx, y, hy, by simp only [eq_true hlt, ↓reduceIte, List.mem_map, Finset.mem_sort]; exact ⟨z, hz, rfl⟩⟩
      · exact ⟨y, hy, x, hx, by simp only [eq_true hgt, ↓reduceIte, List.mem_map, Finset.mem_sort]; exact ⟨z, hz, by rw [Finset.erase_right_comm]⟩⟩
  unfold threeClassEdits
  cases hres : (candidateEditSets G S X L).findSome? (fun A' =>
      if A'.card = s then
        match orientTwoColor G ((S ∪ X ∪ L) \ A') s with
        | some B => some (A', B, ((S ∪ X ∪ L) \ A') \ B)
        | none => none
      else none) with
  | some _ => rfl
  | none =>
    exfalso
    have hnone := List.findSome?_eq_none_iff.mp hres A hAmem
    simp only [eq_true hAc, ↓reduceIte] at hnone
    have hor := orientTwoColor_spec G ((S ∪ X ∪ L) \ A) s
    cases ho : orientTwoColor G ((S ∪ X ∪ L) \ A) s with
    | some B => rw [ho] at hnone; cases hnone
    | none => rw [ho] at hor; exact hor hbip

/-! ### 4. Lemma 7.3 (`lem:solos`) and Lemma 7.4 (`lem:largepath`) -/

/-- **Lemma 7.3 (`lem:solos`, Two or Three Solos)**:
Suppose `G[D]` is bipartite of maximum degree `≤ 2`, `D.card = 2 * q + 1`, `c ∉ D`,
`degIn G D c ≤ 3`, and `Solos ⊆ nbrsIn G D c` is an independent set of 2 or 3 solos
(if `Solos.card = 2`, any other `z ∈ nbrsIn G D c \ Solos` has `degIn G D z ≤ 1`).
Then there exist distinct `v, w ∈ Solos` such that `(D \ {v, w}) ∪ {c}` is equally 2-colorable
(with each shore of size `q`). -/
theorem lem_solos (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {D Solos : Finset (Fin N)} {c : Fin N} {q : ℕ}
    (hDcard : D.card = 2 * q + 1)
    (hDbip : ∃ P0 : Finset (Fin N), P0 ⊆ D ∧ IsIndep G P0 ∧ IsIndep G (D \ P0))
    (hDdeg : ∀ x ∈ D, degIn G D x ≤ 2)
    (hcNotD : c ∉ D)
    (hcdeg : degIn G D c ≤ 3)
    (hSolSub : Solos ⊆ nbrsIn G D c)
    (_hSolInd : IsIndep G Solos)
    (hSolCard : Solos.card = 2 ∨ Solos.card = 3)
    (hTwoCase : Solos.card = 2 → ∀ z ∈ nbrsIn G D c, z ∉ Solos → degIn G D z ≤ 1) :
    ∃ v ∈ Solos, ∃ w ∈ Solos, v ≠ w ∧
      ∃ P : Finset (Fin N), P ⊆ insert c ((D.erase v).erase w) ∧ P.card = q ∧
        IsIndep G P ∧ IsIndep G ((insert c ((D.erase v).erase w)) \ P) := by
  obtain ⟨P0, hP0D, hP0i, hP0ci⟩ := hDbip
  rcases hSolCard with hcard2 | hcard3
  · -- Case 1: 2 solos `v, w`!
    obtain ⟨v, w, hvw, hSeq⟩ := Finset.card_eq_two.mp hcard2
    have hvSol : v ∈ Solos := hSeq ▸ Finset.mem_insert_self v {w}
    have hwSol : w ∈ Solos := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    have hvD : v ∈ D := ((mem_nbrsIn G).mp (hSolSub hvSol)).1
    have hwD : w ∈ D := ((mem_nbrsIn G).mp (hSolSub hwSol)).1
    set D' := (D.erase v).erase w
    set U := insert c D'
    have hD'sub : D' ⊆ D := Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hD'card : D'.card = 2 * q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, hwD⟩), Finset.card_erase_of_mem hvD]; omega
    have hUcard : U.card = 2 * q := by
      have hq1 : 1 ≤ q := by
        have h2 : 2 ≤ D.card := by
          rw [← hcard2]; exact Finset.card_le_card (Subset.trans hSolSub (fun x hx => ((mem_nbrsIn G).mp hx).1))
        omega
      rw [Finset.card_insert_of_notMem (fun hm => hcNotD (hD'sub hm))]; omega
    -- `c` has at most 1 neighbor in `D'`!
    have hc_nbrs_D' : (nbrsIn G D' c).card ≤ 1 := by
      have hsub : nbrsIn G D' c ⊆ nbrsIn G D c \ Solos := by
        intro z hz
        have ⟨hzD', hcz⟩ := (mem_nbrsIn G).mp hz
        refine Finset.mem_sdiff.mpr ⟨(mem_nbrsIn G).mpr ⟨hD'sub hzD', hcz⟩, ?_⟩
        rw [hSeq, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hzD').2).1 rfl
        · exact (Finset.mem_erase.mp hzD').1 rfl
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hSolSub, hcard2] at hle
      unfold degIn at hcdeg; omega
    -- `G[U]` is bipartite (`c` has `≤ 1` neighbor in `D'`, put `c` on the opposite side of that neighbor!)
    have hUbip : ∃ P1 : Finset (Fin N), P1 ⊆ U ∧ IsIndep G P1 ∧ IsIndep G (U \ P1) := by
      by_cases hhit : ∃ z ∈ nbrsIn G D' c, z ∈ P0
      · -- Put `c` in `U \ P1` (so `P1 = D' ∩ P0`)!
        obtain ⟨z0, hz0N, hz0P0⟩ := hhit
        have huniq_z : ∀ z ∈ nbrsIn G D' c, z = z0 := fun z hz =>
          Finset.card_le_one.mp hc_nbrs_D' z hz z0 hz0N
        refine ⟨D' ∩ P0, Subset.trans Finset.inter_subset_left (Finset.subset_insert c D'),
          fun x hx y hy => hP0i x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2, ?_⟩
        intro x hx y hy hadj
        have ⟨hxU, hxnot⟩ := Finset.mem_sdiff.mp hx
        have ⟨hyU, hynot⟩ := Finset.mem_sdiff.mp hy
        rcases Finset.mem_insert.mp hxU with rfl | hxD' <;> rcases Finset.mem_insert.mp hyU with rfl | hyD'
        · exact G.loopless.irrefl _ hadj
        · have hyz0 := huniq_z y ((mem_nbrsIn G).mpr ⟨hyD', hadj⟩)
          exact hynot (Finset.mem_inter.mpr ⟨hyD', hyz0 ▸ hz0P0⟩)
        · have hxz0 := huniq_z x ((mem_nbrsIn G).mpr ⟨hxD', hadj.symm⟩)
          exact hxnot (Finset.mem_inter.mpr ⟨hxD', hxz0 ▸ hz0P0⟩)
        · exact hP0ci x (Finset.mem_sdiff.mpr ⟨hD'sub hxD', fun hp => hxnot (Finset.mem_inter.mpr ⟨hxD', hp⟩)⟩)
            y (Finset.mem_sdiff.mpr ⟨hD'sub hyD', fun hp => hynot (Finset.mem_inter.mpr ⟨hyD', hp⟩)⟩) hadj
      · -- Put `c` in `P1 = insert c (D' ∩ P0)`!
        push Not at hhit
        refine ⟨insert c (D' ∩ P0), Finset.insert_subset (Finset.mem_insert_self c D')
            (Subset.trans Finset.inter_subset_left (Finset.subset_insert c D')), ?_, ?_⟩
        · intro x hx y hy hadj
          rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact G.loopless.irrefl _ hadj
          · exact hhit y ((mem_nbrsIn G).mpr ⟨(Finset.mem_inter.mp hy').1, hadj⟩) (Finset.mem_inter.mp hy').2
          · exact hhit x ((mem_nbrsIn G).mpr ⟨(Finset.mem_inter.mp hx').1, hadj.symm⟩) (Finset.mem_inter.mp hx').2
          · exact hP0i x (Finset.mem_inter.mp hx').2 y (Finset.mem_inter.mp hy').2 hadj
        · intro x hx y hy hadj
          have ⟨hxU, hxnot⟩ := Finset.mem_sdiff.mp hx
          have ⟨hyU, hynot⟩ := Finset.mem_sdiff.mp hy
          have hxD' : x ∈ D' := (Finset.mem_insert.mp hxU).resolve_left (fun h => hxnot (h ▸ Finset.mem_insert_self _ _))
          have hyD' : y ∈ D' := (Finset.mem_insert.mp hyU).resolve_left (fun h => hynot (h ▸ Finset.mem_insert_self _ _))
          exact hP0ci x (Finset.mem_sdiff.mpr ⟨hD'sub hxD', fun hp => hxnot (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxD', hp⟩))⟩)
            y (Finset.mem_sdiff.mpr ⟨hD'sub hyD', fun hp => hynot (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hyD', hp⟩))⟩) hadj
    -- `Δ(G[U]) ≤ 2`!
    have hUdeg : ∀ x ∈ U, degIn G U x ≤ 2 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxD'
      · have hnbr' : nbrsIn G U x = nbrsIn G D' x := by
          ext y; simp only [mem_nbrsIn, U, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hy, hadj⟩
            · exact absurd hadj (G.loopless.irrefl y)
            · exact ⟨hy, hadj⟩
          · rintro ⟨hy, hadj⟩; exact ⟨Or.inr hy, hadj⟩
        unfold degIn; rw [hnbr']; omega
      · by_cases hxc : G.Adj x c
        · have hxNotSol : x ∉ Solos := by
            rw [hSeq, Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxD').2).1 rfl
            · exact (Finset.mem_erase.mp hxD').1 rfl
          have hdx1 : degIn G D x ≤ 1 := hTwoCase hcard2 x ((mem_nbrsIn G).mpr ⟨hD'sub hxD', hxc.symm⟩) hxNotSol
          have hsub : nbrsIn G U x ⊆ insert c (nbrsIn G D x) := by
            intro y hy
            have ⟨hyU, hxy⟩ := (mem_nbrsIn G).mp hy
            rcases Finset.mem_insert.mp hyU with rfl | hyD'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem ((mem_nbrsIn G).mpr ⟨hD'sub hyD', hxy⟩)
          have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
          unfold degIn at hdx1 ⊢; omega
        · have hsub : nbrsIn G U x ⊆ nbrsIn G D x := by
            intro y hy
            have ⟨hyU, hxy⟩ := (mem_nbrsIn G).mp hy
            rcases Finset.mem_insert.mp hyU with rfl | hyD'
            · exact absurd hxy hxc
            · exact (mem_nbrsIn G).mpr ⟨hD'sub hyD', hxy⟩
          exact le_trans (Finset.card_le_card hsub) (hDdeg x (hD'sub hxD'))
    obtain ⟨P, hPU, hPc, hPi, hPci⟩ := deg2_bipartite_balanced G hUcard hUbip hUdeg
    exact ⟨v, hvSol, w, hwSol, hvw, P, hPU, hPc, hPi, hPci⟩
  · -- Case 2: 3 solos `Solos = {u1, u2, u3}`!
    have hSolEqNbrs : Solos = nbrsIn G D c :=
      Finset.eq_of_subset_of_card_le hSolSub (by unfold degIn at hcdeg; omega)
    have hSolSubD : Solos ⊆ D := fun x hx => ((mem_nbrsIn G).mp (hSolSub hx)).1
    set R := D \ Solos
    have hRcard : R.card = 2 * (q - 1) := by
      rw [Finset.card_sdiff_of_subset hSolSubD, hcard3]
      have hge3 : 3 ≤ D.card := hcard3 ▸ Finset.card_le_card hSolSubD
      omega
    have hRdeg : ∀ x ∈ R, degIn G R x ≤ 2 := fun x hx =>
      le_trans (degIn_mono G Finset.sdiff_subset x) (hDdeg x (Finset.mem_sdiff.mp hx).1)
    -- Sufficient: find `u ∈ Solos` and a balanced bipartition `(P, R \ P)` of `R` (`P.card = q - 1`)
    -- with `nbrsIn G R u ⊆ P`! Then putting `c ∈ P` and `u ∈ Q` balances `(D \ (Solos.erase u)) ∪ {c}`!
    suffices ∃ u ∈ Solos, ∃ P : Finset (Fin N), P ⊆ R ∧ P.card = q - 1 ∧
        IsIndep G P ∧ IsIndep G (R \ P) ∧ nbrsIn G R u ⊆ P by
      obtain ⟨u, huSol, P, hPR, hPc, hPi, hPci, huNbr⟩ := this
      have her2 : (Solos.erase u).card = 2 := by rw [Finset.card_erase_of_mem huSol, hcard3]
      obtain ⟨v, w, hvw, hvw_eq⟩ := Finset.card_eq_two.mp her2
      have hvSol : v ∈ Solos := (Finset.mem_erase.mp (hvw_eq ▸ Finset.mem_insert_self v {w})).2
      have hwSol : w ∈ Solos := (Finset.mem_erase.mp (hvw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).2
      have hvu : v ≠ u := (Finset.mem_erase.mp (hvw_eq ▸ Finset.mem_insert_self v {w})).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (hvw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1
      have hD'eq : (D.erase v).erase w = insert u R := by
        ext x
        simp only [R, Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxw, hxv, hxD⟩
          by_cases hxu : x = u
          · exact Or.inl hxu
          · refine Or.inr ⟨hxD, fun hxSol => ?_⟩
            have hxEr : x ∈ Solos.erase u := Finset.mem_erase.mpr ⟨hxu, hxSol⟩
            rw [hvw_eq, Finset.mem_insert, Finset.mem_singleton] at hxEr
            rcases hxEr with rfl | rfl <;> contradiction
        · rintro (rfl | ⟨hxD, hxNotSol⟩)
          · exact ⟨hwu.symm, hvu.symm, hSolSubD huSol⟩
          · exact ⟨fun h => hxNotSol (h ▸ hwSol), fun h => hxNotSol (h ▸ hvSol), hxD⟩
      have hUeq : insert c ((D.erase v).erase w) = insert c (insert u R) := by rw [hD'eq]
      have hcNotR : c ∉ R := fun h => hcNotD (Finset.mem_sdiff.mp h).1
      have huNotR : u ∉ R := fun h => (Finset.mem_sdiff.mp h).2 huSol
      have hcneu : c ≠ u := fun h => hcNotD (h ▸ hSolSubD huSol)
      have hc_no_R : ∀ y ∈ R, ¬ G.Adj c y := fun y hy hcy =>
        (Finset.mem_sdiff.mp hy).2 (hSolEqNbrs ▸ (mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp hy).1, hcy⟩)
      have hdiff_eq : insert c (insert u R) \ insert c P = insert u (R \ P) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | rfl | hxR, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact Or.inl rfl
          · exact Or.inr ⟨hxR, fun hp => hnot (Or.inr hp)⟩
        · rintro (rfl | ⟨hxR, hxP⟩)
          · refine ⟨Or.inr (Or.inl rfl), ?_⟩
            rintro (h | h)
            · exact hcneu h.symm
            · exact huNotR (hPR h)
          · refine ⟨Or.inr (Or.inr hxR), ?_⟩
            rintro (h | h)
            · exact hcNotR (h ▸ hxR)
            · exact hxP h
      refine ⟨v, hvSol, w, hwSol, hvw, insert c P, ?_, ?_, ?_, ?_⟩
      · rw [hUeq]; exact Finset.insert_subset_insert c (Subset.trans hPR (Finset.subset_insert u R))
      · rw [Finset.card_insert_of_notMem (fun hm => hcNotR (hPR hm)), hPc]
        have hge3 : 3 ≤ D.card := hcard3 ▸ Finset.card_le_card hSolSubD
        omega
      · intro x hx y hy hadj
        rcases Finset.mem_insert.mp hx with rfl | hxP <;> rcases Finset.mem_insert.mp hy with rfl | hyP
        · exact G.loopless.irrefl _ hadj
        · exact hc_no_R y (hPR hyP) hadj
        · exact hc_no_R x (hPR hxP) hadj.symm
        · exact hPi x hxP y hyP hadj
      · rw [hUeq, hdiff_eq]
        intro x hx y hy hadj
        rcases Finset.mem_insert.mp hx with rfl | hxQ <;> rcases Finset.mem_insert.mp hy with rfl | hyQ
        · exact G.loopless.irrefl _ hadj
        · exact (Finset.mem_sdiff.mp hyQ).2 (huNbr ((mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp hyQ).1, hadj⟩))
        · exact (Finset.mem_sdiff.mp hxQ).2 (huNbr ((mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp hxQ).1, hadj.symm⟩))
        · exact hPci x hxQ y hyQ hadj
    -- Now prove existence of `(u ∈ Solos, balanced P ⊆ R)` using odd-component deficit counting!
    obtain ⟨hprops, hpw, hcov⟩ := componentsOf_spec G R
    -- Define canonical shore list on components `C ∈ componentsOf G R`:
    -- `(C ∩ P0, C \ P0)` has `|A - B| ≤ 1`, and for any `u ∈ Solos`, ALL `R`-neighbors of `u` lie in the SAME side of `(P0, D \ P0)`!
    let shores : List (Finset (Fin N) × Finset (Fin N)) :=
      (componentsOf G R).map (fun C => (C ∩ P0, C \ P0))
    have hcomp_props : ∀ C ∈ componentsOf G R,
        let A := C ∩ P0; let B := C \ P0
        Disjoint A B ∧ A ∪ B = C ∧ IsIndep G A ∧ IsIndep G B ∧
        A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 ∧
        (B.card = A.card + 1 → ∀ x ∈ A, degIn G C x = 2) ∧
        (A.card = B.card + 1 → ∀ x ∈ B, degIn G C x = 2) ∧
        ∑ x ∈ C, (2 - degIn G C x) ≤ 2 := by
      intro C hC
      obtain ⟨hCR, hCne, _, hCconn⟩ := hprops C hC
      have hABeq : C ∩ P0 ∪ C \ P0 = C := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hx : x ∈ P0 <;> simp [hx]
      have hdisj : Disjoint (C ∩ P0) (C \ P0) :=
        Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
      have hAi : IsIndep G (C ∩ P0) := fun x hx y hy =>
        hP0i x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2
      have hBi : IsIndep G (C \ P0) := fun x hx y hy =>
        hP0ci x (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hCR (Finset.mem_sdiff.mp hx).1)).1,
          (Finset.mem_sdiff.mp hx).2⟩)
          y (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hCR (Finset.mem_sdiff.mp hy).1)).1,
          (Finset.mem_sdiff.mp hy).2⟩)
      have hCdeg2 : ∀ x ∈ C, degIn G C x ≤ 2 := fun x hx =>
        le_trans (degIn_mono G hCR x) (hRdeg x (hCR hx))
      have hbal := deg2_bipartite_comp_balance G hdisj hAi hBi (hABeq.symm ▸ hCne)
        (hABeq.symm ▸ hCconn) (hABeq.symm ▸ hCdeg2)
      -- Deficit bound: `∑ x ∈ C, (2 - degIn G C x) = 2 * C.card - (∑_{A} deg + ∑_{B} deg) ≤ 2`!
      have hdef2 : ∑ x ∈ C, (2 - degIn G C x) ≤ 2 := by
        have hsum_add : ∑ x ∈ C, (2 - degIn G C x) + ∑ x ∈ C, degIn G C x = 2 * C.card := by
          rw [← Finset.sum_add_distrib]
          calc ∑ x ∈ C, (2 - degIn G C x + degIn G C x)
              = ∑ _x ∈ C, 2 := Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hCdeg2 x hx))
            _ = 2 * C.card := by simp [Nat.mul_comm]
        have hedge := bipartite_connected_edges_ge G hdisj hAi hBi (hABeq.symm ▸ hCne) (hABeq.symm ▸ hCconn)
        have hsym := sum_degIn_bipartite_eq G hdisj hAi hBi
        have hsplit : ∑ x ∈ C, degIn G C x = ∑ a ∈ C ∩ P0, degIn G C a + ∑ b ∈ C \ P0, degIn G C b := by
          have hs := Finset.sum_union hdisj (f := fun x => degIn G C x)
          rw [hABeq] at hs; exact hs
        rw [hABeq] at hedge hsym
        have hCcard_eq : C.card = (C ∩ P0).card + (C \ P0).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hABeq]
        omega
      rw [hABeq] at hbal
      exact ⟨hdisj, hABeq, hAi, hBi, hbal.1, hbal.2.1, hbal.2.2.1, hbal.2.2.2, hdef2⟩
    -- Helper: for any `u ∈ Solos` and any `C ∈ componentsOf G R`, if `x ∈ C ∩ nbrsIn G R u`,
    -- then `degIn G C x ≤ 1`, so if `C` is an odd component (`(C ∩ P0).card ≠ (C \ P0).card`),
    -- `x` MUST lie in the LARGER shore of `C`!
    have htouch_deg1 : ∀ u ∈ Solos, ∀ C ∈ componentsOf G R, ∀ x ∈ C, G.Adj u x → degIn G C x ≤ 1 := by
      intro u hu C hC x hx hux
      have hxR : x ∈ R := (hprops C hC).1 hx
      have hxD : x ∈ D := (Finset.mem_sdiff.mp hxR).1
      have hsub : insert u (nbrsIn G C x) ⊆ nbrsIn G D x := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (mem_nbrsIn G).mpr ⟨hSolSubD hu, hux.symm⟩
        · exact (mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp ((hprops C hC).1 ((mem_nbrsIn G).mp hy').1)).1,
            ((mem_nbrsIn G).mp hy').2⟩
      have huNotN : u ∉ nbrsIn G C x := fun hm =>
        (Finset.mem_sdiff.mp ((hprops C hC).1 ((mem_nbrsIn G).mp hm).1)).2 hu
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem huNotN] at hle
      have hd2 := hDdeg x hxD
      unfold degIn at hd2 ⊢; omega
    -- Helper: count edges from `Solos` into any component `C` is `≤ ∑ x ∈ C, (2 - degIn G C x) ≤ 2`!
    have hcomp_inc_le2 : ∀ C ∈ componentsOf G R,
        (Solos.filter (fun u => ∃ x ∈ C, G.Adj u x)).card ≤ 2 := by
      intro C hC
      have hCR := (hprops C hC).1
      have hdef := (hcomp_props C hC).2.2.2.2.2.2.2.2
      -- Each `u ∈ Solos` with a neighbor in `C` contributes at least 1 edge `(u, x)` with `x ∈ C`,
      -- and each `x ∈ C` has `degIn G Solos x ≤ 2 - degIn G C x`!
      have hdeg_sol : ∀ x ∈ C, degIn G Solos x ≤ 2 - degIn G C x := by
        intro x hx
        have hxR := hCR hx
        have hxD := (Finset.mem_sdiff.mp hxR).1
        have hsub : nbrsIn G Solos x ∪ nbrsIn G C x ⊆ nbrsIn G D x := by
          intro y hy
          rcases Finset.mem_union.mp hy with h | h
          · exact (mem_nbrsIn G).mpr ⟨hSolSubD ((mem_nbrsIn G).mp h).1, ((mem_nbrsIn G).mp h).2⟩
          · exact (mem_nbrsIn G).mpr ⟨(Finset.mem_sdiff.mp (hCR ((mem_nbrsIn G).mp h).1)).1,
              ((mem_nbrsIn G).mp h).2⟩
        have hdisj_n : Disjoint (nbrsIn G Solos x) (nbrsIn G C x) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          exact (Finset.mem_sdiff.mp (hCR ((mem_nbrsIn G).mp hy2).1)).2 ((mem_nbrsIn G).mp hy1).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_n] at hle
        have hd2 := hDdeg x hxD
        unfold degIn at hd2 ⊢; omega
      have hcount : (Solos.filter (fun u => ∃ x ∈ C, G.Adj u x)).card ≤
          ∑ x ∈ C, degIn G Solos x := by
        calc (Solos.filter (fun u => ∃ x ∈ C, G.Adj u x)).card
            ≤ ∑ u ∈ Solos, degIn G C u := by
              rw [Finset.card_filter]
              refine Finset.sum_le_sum (fun u _ => ?_)
              split_ifs with hex
              · obtain ⟨x, hxC, hux⟩ := hex
                exact Finset.card_pos.mpr ⟨x, (mem_nbrsIn G).mpr ⟨hxC, hux⟩⟩
              · exact Nat.zero_le _
          _ = ∑ u ∈ Solos, ∑ x ∈ C, if G.Adj u x then 1 else 0 := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              unfold degIn nbrsIn; rw [Finset.card_filter]
          _ = ∑ x ∈ C, ∑ u ∈ Solos, if G.Adj u x then 1 else 0 := Finset.sum_comm
          _ = ∑ x ∈ C, degIn G Solos x := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              unfold degIn nbrsIn; rw [Finset.card_filter]
              exact Finset.sum_congr rfl (fun u _ => by simp [G.adj_comm])
      exact le_trans hcount (le_trans (Finset.sum_le_sum hdeg_sol) hdef)
    -- Let `OddComps` be the odd-order components of `R` (where `(C ∩ P0).card ≠ (C \ P0).card`).
    let OddComps := (componentsOf G R).filter (fun C => (C ∩ P0).card ≠ (C \ P0).card)
    -- Helper: given ANY `u ∈ Solos`, if the number `k_u` of odd components touched by `u` satisfies
    -- `2 * k_u ≤ OddComps.length` (Wait: actually `k_u ≤ OddComps.length / 2`! Wait: if `OddComps.length = 0`, `k_u = 0`!
    -- If `OddComps.length = 2`, `k_u ≤ 1`! If `OddComps.length ≥ 4`, `k_u ≤ 2 ≤ OddComps.length / 2`!),
    -- then we can orient every touched component so `u`'s neighbors lie in `P` and still hit total imbalance `0`!
    have horient_for_u : ∀ u ∈ Solos,
        (OddComps.filter (fun C => ∃ x ∈ C, G.Adj u x)).length ≤ OddComps.length / 2 →
        ∃ P : Finset (Fin N), P ⊆ R ∧ P.card = q - 1 ∧
          IsIndep G P ∧ IsIndep G (R \ P) ∧ nbrsIn G R u ⊆ P := by
      intro u hu hkle
      -- Partition `componentsOf G R` into `Touched` (those containing a neighbor of `u`) and `Free`!
      let Touched := (componentsOf G R).filter (fun C => ∃ x ∈ C, G.Adj u x)
      let Free := (componentsOf G R).filter (fun C => ¬ ∃ x ∈ C, G.Adj u x)
      -- For each `C ∈ Touched`, choose orientation `(X_C, Y_C)` with `nbrsIn G C u ⊆ X_C`!
      -- Note: since `u ∈ D` and `(P0, D \ P0)` is a bipartition of `D`, ALL `D`-neighbors of `u` lie in
      -- `D \ P0` (if `u ∈ P0`) or `P0` (if `u ∉ P0`)!
      let pickSide : Finset (Fin N) → Finset (Fin N) × Finset (Fin N) := fun C =>
        if u ∈ P0 then (C \ P0, C ∩ P0) else (C ∩ P0, C \ P0)
      -- Check: for `C ∈ Touched`, `nbrsIn G C u ⊆ (pickSide C).1`, AND if `C ∈ OddComps`,
      -- `(pickSide C).1.card = (pickSide C).2.card + 1` (larger shore!)!
      have hpick_ok : ∀ C ∈ Touched,
          let (X, Y) := pickSide C
          Disjoint X Y ∧ X ∪ Y = C ∧ IsIndep G X ∧ IsIndep G Y ∧
          nbrsIn G C u ⊆ X ∧
          ((C ∩ P0).card ≠ (C \ P0).card → X.card = Y.card + 1) ∧
          ((C ∩ P0).card = (C \ P0).card → X.card = Y.card) := by
        intro C hC
        have hCmem := (List.mem_filter.mp hC).1
        have hex : ∃ x ∈ C, G.Adj u x := of_decide_eq_true (List.mem_filter.mp hC).2
        obtain ⟨x0, hx0C, hux0⟩ := hex
        have hcp := hcomp_props C hCmem
        have hx0deg := htouch_deg1 u hu C hCmem x0 hx0C hux0
        have huD : u ∈ D := hSolSubD hu
        have hCR := (hprops C hCmem).1
        dsimp only [pickSide]
        split_ifs with huP0
        · refine ⟨hcp.1.symm, by rw [Finset.union_comm]; exact hcp.2.1, hcp.2.2.2.1, hcp.2.2.1, ?_, ?_, fun h => h.symm⟩
          · intro y hy
            have ⟨hyC, huy⟩ := (mem_nbrsIn G).mp hy
            exact Finset.mem_sdiff.mpr ⟨hyC, fun hyP0 => hP0i u huP0 y hyP0 huy⟩
          · intro hne
            have hx0notP0 : x0 ∉ P0 := fun hp => hP0i u huP0 x0 hp hux0
            by_cases hgt : (C ∩ P0).card = (C \ P0).card + 1
            · exfalso; have hd2 := hcp.2.2.2.2.2.2.2.1 hgt x0 (Finset.mem_sdiff.mpr ⟨hx0C, hx0notP0⟩); omega
            · dsimp only; have h1 := hcp.2.2.2.2.1; have h2 := hcp.2.2.2.2.2.1; omega
        · refine ⟨hcp.1, hcp.2.1, hcp.2.2.1, hcp.2.2.2.1, ?_, ?_, fun h => h⟩
          · intro y hy
            have ⟨hyC, huy⟩ := (mem_nbrsIn G).mp hy
            refine Finset.mem_inter.mpr ⟨hyC, ?_⟩
            by_contra hyNotP0
            exact hP0ci u (Finset.mem_sdiff.mpr ⟨huD, huP0⟩)
              y (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hCR hyC)).1, hyNotP0⟩) huy
          · intro hne
            have hx0P0 : x0 ∈ P0 := by
              by_contra hnot
              exact hP0ci u (Finset.mem_sdiff.mpr ⟨huD, huP0⟩)
                x0 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hCR hx0C)).1, hnot⟩) hux0
            by_cases hgt : (C \ P0).card = (C ∩ P0).card + 1
            · exfalso; have hd2 := hcp.2.2.2.2.2.2.1 hgt x0 (Finset.mem_inter.mpr ⟨hx0C, hx0P0⟩); omega
            · dsimp only; have h1 := hcp.2.2.2.2.1; have h2 := hcp.2.2.2.2.2.1; omega
      -- Now form `P_touched = ⋃_{C ∈ Touched} (pickSide C).1`, `U_touched = ⋃_{C ∈ Touched} C`,
      -- and orient `Free` using `orient_imbalance_exists` with target `d = -((P_touched).card - (U_touched \ P_touched).card)`!
      set U_T := Touched.foldr (· ∪ ·) ∅
      set P_T := Touched.foldr (fun C acc => (pickSide C).1 ∪ acc) ∅
      set U_F := Free.foldr (· ∪ ·) ∅
      have hpw_T : Touched.Pairwise Disjoint := hpw.filter _
      have hpw_F : Free.Pairwise Disjoint := hpw.filter _
      have hmem_foldr_iff : ∀ (l : List (Finset (Fin N))) (x : Fin N),
          x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ l, x ∈ C := by
        intro l x; induction l with
        | nil => simp
        | cons C tl ihl => simp [ihl]
      have hpw_disj_mem : ∀ (l : List (Finset (Fin N))), l.Pairwise Disjoint →
          ∀ A ∈ l, ∀ B ∈ l, A ≠ B → Disjoint A B := by
        intro l; induction l with
        | nil => intro _ _ h; simp at h
        | cons X tl ih =>
          intro hp A hA B hB hne
          have ⟨h1, h2⟩ := List.pairwise_cons.mp hp
          rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
          · exact absurd rfl hne
          · exact h1 B hB'
          · exact (h1 A hA').symm
          · exact ih h2 A hA' B hB' hne
      have hdisj_TF : Disjoint U_T U_F := by
        have hcomp_disj : ∀ C ∈ Touched, ∀ D ∈ Free, Disjoint C D := by
          intro C hC D hD
          have hCmem := (List.mem_filter.mp hC).1
          have hDmem := (List.mem_filter.mp hD).1
          have hne : C ≠ D := by
            intro heq; subst heq
            have h1 := of_decide_eq_true (List.mem_filter.mp hC).2
            have h2 := of_decide_eq_true (List.mem_filter.mp hD).2
            exact h2 h1
          exact hpw_disj_mem (componentsOf G R) hpw C hCmem D hDmem hne
        rw [Finset.disjoint_left]
        intro x hxT hxF
        obtain ⟨C, hCT, hxC⟩ := (hmem_foldr_iff Touched x).mp hxT
        obtain ⟨D, hDF, hxD⟩ := (hmem_foldr_iff Free x).mp hxF
        exact Finset.disjoint_left.mp (hcomp_disj C hCT D hDF) hxC hxD
      have hUTF_eq : U_T ∪ U_F = R := by
        rw [← hcov]
        have hpart : ∀ (l : List (Finset (Fin N))) (p : Finset (Fin N) → Bool),
            (l.filter p).foldr (· ∪ ·) ∅ ∪ (l.filter (fun x => !p x)).foldr (· ∪ ·) ∅ =
              l.foldr (· ∪ ·) ∅ := by
          intro l p; induction l with
          | nil => simp
          | cons a tl ihl =>
            cases hpa : p a <;> simp [hpa, ← ihl, Finset.union_assoc, Finset.union_left_comm]
        have h1 := hpart (componentsOf G R) (fun C => decide (∃ x ∈ C, G.Adj u x))
        have hpred : (fun C : Finset (Fin N) => decide (¬ ∃ x ∈ C, G.Adj u x)) =
            (fun C => !decide (∃ x ∈ C, G.Adj u x)) := by
          funext C; by_cases h : ∃ x ∈ C, G.Adj u x <;> simp [h]
        change (componentsOf G R |>.filter (fun C => decide (∃ x ∈ C, G.Adj u x))).foldr (· ∪ ·) ∅ ∪
          (componentsOf G R |>.filter (fun C => decide (¬ ∃ x ∈ C, G.Adj u x))).foldr (· ∪ ·) ∅ = _
        rw [hpred]; exact h1
      have hnoedge_TF : ∀ x ∈ U_T, ∀ y ∈ U_F, ¬ G.Adj x y := by
        intro x hx y hy hadj
        obtain ⟨C, hCT, hxC⟩ := (hmem_foldr_iff Touched x).mp hx
        have hyR : y ∈ R := hUTF_eq ▸ Finset.mem_union_right _ hy
        have hyC : y ∈ C := (hprops C (List.mem_filter.mp hCT).1).2.2.1 x hxC y hyR hadj
        have hyUT : y ∈ U_T := (hmem_foldr_iff Touched y).mpr ⟨C, hCT, hyC⟩
        exact Finset.disjoint_left.mp hdisj_TF hyUT hy
      -- Properties of `(P_T, U_T)` by induction on `Touched`!
      set k_u := (OddComps.filter (fun C => ∃ x ∈ C, G.Adj u x)).length
      have hku_eq : k_u = (Touched.filter (fun C => (C ∩ P0).card ≠ (C \ P0).card)).length := by
        simp only [k_u, OddComps, Touched, List.filter_filter]
        rw [show (fun a : Finset (Fin N) => decide (∃ x ∈ a, G.Adj u x) && decide ((a ∩ P0).card ≠ (a \ P0).card)) =
          (fun a => decide ((a ∩ P0).card ≠ (a \ P0).card) && decide (∃ x ∈ a, G.Adj u x)) by
          funext a; exact Bool.and_comm _ _]
      have hPT_props : P_T ⊆ U_T ∧ IsIndep G P_T ∧ IsIndep G (U_T \ P_T) ∧
          (P_T.card : ℤ) - ((U_T \ P_T).card : ℤ) = (k_u : ℤ) ∧
          nbrsIn G R u ⊆ P_T := by
        rw [hku_eq]
        -- Helper over any sublist `ts` of `Touched`
        have hind : ∀ (ts : List (Finset (Fin N))),
            (∀ C ∈ ts, C ∈ Touched) → ts.Pairwise Disjoint →
            let uT := ts.foldr (· ∪ ·) ∅
            let pT := ts.foldr (fun C acc => (pickSide C).1 ∪ acc) ∅
            pT ⊆ uT ∧ IsIndep G pT ∧ IsIndep G (uT \ pT) ∧
            (pT.card : ℤ) - ((uT \ pT).card : ℤ) =
              ((ts.filter (fun C => (C ∩ P0).card ≠ (C \ P0).card)).length : ℤ) ∧
            ∀ C ∈ ts, nbrsIn G C u ⊆ pT := by
          intro ts
          induction ts with
          | nil => intro _ _; simp [IsIndep]
          | cons C tl iht =>
            intro hsub hpw_ts
            have hCT := hsub C List.mem_cons_self
            have ⟨hpw_h, hpw_t⟩ := List.pairwise_cons.mp hpw_ts
            have hrec := iht (fun D hD => hsub D (List.mem_cons_of_mem C hD)) hpw_t
            obtain ⟨hXYd, hXYeq, hXi, hYi, hnbrC, hoddC, hevC⟩ := hpick_ok C hCT
            set uT' := tl.foldr (· ∪ ·) ∅
            set pT' := tl.foldr (fun D acc => (pickSide D).1 ∪ acc) ∅
            have hCdisj_uT' : Disjoint C uT' := by
              rw [Finset.disjoint_left]
              intro x hxC hxuT'
              obtain ⟨D, hD, hxD⟩ := (hmem_foldr_iff tl x).mp hxuT'
              exact Finset.disjoint_left.mp (hpw_h D hD) hxC hxD
            have hnoedge_C : ∀ x ∈ C, ∀ y ∈ uT', ¬ G.Adj x y := by
              intro x hx y hy hadj
              obtain ⟨D, hD, hyD⟩ := (hmem_foldr_iff tl y).mp hy
              have hyR : y ∈ R := (hprops D (List.mem_filter.mp (hsub D (List.mem_cons_of_mem C hD))).1).1 hyD
              have hyC := (hprops C (List.mem_filter.mp hCT).1).2.2.1 x hx y hyR hadj
              exact Finset.disjoint_left.mp hCdisj_uT' hyC hy
            have hXsubC : (pickSide C).1 ⊆ C := by
              intro z hz; rw [← hXYeq]; exact Finset.mem_union_left _ hz
            have hYsubC : (pickSide C).2 ⊆ C := by
              intro z hz; rw [← hXYeq]; exact Finset.mem_union_right _ hz
            have hXdisj_pT' : Disjoint (pickSide C).1 pT' :=
              Disjoint.mono hXsubC hrec.1 hCdisj_uT'
            have hYdisj_qT' : Disjoint (pickSide C).2 (uT' \ pT') :=
              Disjoint.mono hYsubC Finset.sdiff_subset hCdisj_uT'
            have hdiff_eq : (C ∪ uT') \ ((pickSide C).1 ∪ pT') = (pickSide C).2 ∪ (uT' \ pT') := by
              have hmemC : ∀ z, z ∈ C ↔ z ∈ (pickSide C).1 ∨ z ∈ (pickSide C).2 := fun z => by
                conv_lhs => rw [← hXYeq]
                exact Finset.mem_union
              ext z; simp only [Finset.mem_sdiff, Finset.mem_union, hmemC]
              constructor
              · rintro ⟨(hzX | hzY) | hzU, hnot⟩
                · exact absurd (Or.inl hzX) hnot
                · exact Or.inl hzY
                · exact Or.inr ⟨hzU, fun h => hnot (Or.inr h)⟩
              · rintro (hzY | ⟨hzU, hzP⟩)
                · refine ⟨Or.inl (Or.inr hzY), ?_⟩
                  rintro (h | h)
                  · exact Finset.disjoint_left.mp hXYd h hzY
                  · exact Finset.disjoint_left.mp hCdisj_uT' (hYsubC hzY) (hrec.1 h)
                · refine ⟨Or.inr hzU, ?_⟩
                  rintro (h | h)
                  · exact Finset.disjoint_left.mp hCdisj_uT' (hXsubC h) hzU
                  · exact hzP h
            refine ⟨Finset.union_subset (Subset.trans hXsubC Finset.subset_union_left)
                (Subset.trans hrec.1 Finset.subset_union_right), ?_, ?_, ?_, ?_⟩
            · intro x hx y hy
              rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
              · exact hXi x hx1 y hy1
              · exact hnoedge_C x (hXYeq ▸ Finset.mem_union_left _ hx1) y (hrec.1 hy2)
              · exact fun hadj => hnoedge_C y (hXYeq ▸ Finset.mem_union_left _ hy1) x (hrec.1 hx2) hadj.symm
              · exact hrec.2.1 x hx2 y hy2
            · simp only [List.foldr_cons]; rw [hdiff_eq]
              intro x hx y hy
              rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
              · exact hYi x hx1 y hy1
              · exact hnoedge_C x (hYsubC hx1) y (Finset.mem_sdiff.mp hy2).1
              · exact fun hadj => hnoedge_C y (hYsubC hy1) x (Finset.mem_sdiff.mp hx2).1 hadj.symm
              · exact hrec.2.2.1 x hx2 y hy2
            · simp only [List.foldr_cons]
              rw [hdiff_eq, Finset.card_union_of_disjoint hXdisj_pT', Finset.card_union_of_disjoint hYdisj_qT',
                  List.filter_cons]
              by_cases hodd : (C ∩ P0).card ≠ (C \ P0).card
              · have h1 : (pickSide C).1.card = (pickSide C).2.card + 1 := hoddC hodd
                have ht : decide ((C ∩ P0).card ≠ (C \ P0).card) = true := by simp [hodd]
                rw [ht]; simp only [↓reduceIte, List.length_cons]
                have hrec_d := hrec.2.2.2.1
                omega
              · push Not at hodd
                have h1 : (pickSide C).1.card = (pickSide C).2.card := hevC hodd
                have hf : decide ((C ∩ P0).card ≠ (C \ P0).card) = false := by simp [hodd]
                rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hrec_d := hrec.2.2.2.1
                omega
            · intro D hD
              rcases List.mem_cons.mp hD with rfl | hD'
              · exact Subset.trans hnbrC Finset.subset_union_left
              · exact Subset.trans (hrec.2.2.2.2 D hD') Finset.subset_union_right
        have hmain := hind Touched (fun _ h => h) hpw_T
        refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, fun x hx => ?_⟩
        have ⟨hxR, hux⟩ := (mem_nbrsIn G).mp hx
        -- Find component `C ∈ componentsOf G R` containing `x`!
        obtain ⟨C, hCmem, hxC⟩ := (hmem_foldr_iff (componentsOf G R) x).mp (hcov.symm ▸ hxR)
        have hCT : C ∈ Touched := List.mem_filter.mpr ⟨hCmem, decide_eq_true ⟨x, hxC, hux⟩⟩
        exact hmain.2.2.2.2 C hCT ((mem_nbrsIn G).mpr ⟨hxC, hux⟩)
      -- Now orient `Free` with target imbalance `-(k_u : ℤ)`!
      let freeShores := Free.map (fun C => (C ∩ P0, C \ P0))
      have hfree_cov : freeShores.foldr (fun ab acc => (ab.1 ∪ ab.2) ∪ acc) ∅ = U_F := by
        have hgen : ∀ (l : List (Finset (Fin N))),
            (l.map (fun C => (C ∩ P0, C \ P0))).foldr (fun ab acc => (ab.1 ∪ ab.2) ∪ acc) ∅ =
              l.foldr (· ∪ ·) ∅ := by
          intro l; induction l with
          | nil => rfl
          | cons C tl ihf =>
            simp only [List.map_cons, List.foldr_cons]
            have hC : C ∩ P0 ∪ C \ P0 = C := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              by_cases hx : x ∈ P0 <;> simp [hx]
            rw [hC, ihf]
        exact hgen Free
      have hfree_odd : (freeShores.filter (fun ab => ab.1.card ≠ ab.2.card)).length =
          OddComps.length - k_u := by
        have hlen_split : (OddComps.filter (fun C => ∃ x ∈ C, G.Adj u x)).length +
            (OddComps.filter (fun C => ¬ ∃ x ∈ C, G.Adj u x)).length = OddComps.length := by
          have hpart : ∀ (l : List (Finset (Fin N))) (p : Finset (Fin N) → Bool),
              (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
            intro l p; induction l with
            | nil => simp
            | cons a tl ihl => cases hpa : p a <;> simp [hpa] <;> omega
          have hpred : (fun C : Finset (Fin N) => decide (¬ ∃ x ∈ C, G.Adj u x)) =
              (fun C => !decide (∃ x ∈ C, G.Adj u x)) := by
            funext C; by_cases h : ∃ x ∈ C, G.Adj u x <;> simp [h]
          have h1 := hpart OddComps (fun C => decide (∃ x ∈ C, G.Adj u x))
          change (OddComps.filter (fun C => decide (∃ x ∈ C, G.Adj u x))).length +
            (OddComps.filter (fun C => decide (¬ ∃ x ∈ C, G.Adj u x))).length = OddComps.length
          rw [hpred]; exact h1
        have hfree_eq : (freeShores.filter (fun ab => ab.1.card ≠ ab.2.card)).length =
            (OddComps.filter (fun C => ¬ ∃ x ∈ C, G.Adj u x)).length := by
          simp only [freeShores, OddComps, Free, List.filter_map, List.length_map, List.filter_filter]
          congr 2; funext C; exact Bool.and_comm _ _
        omega
      -- Parity of `OddComps.length`: even because `R.card = 2 * (q - 1)` is even!
      have hOdd_even : OddComps.length % 2 = 0 := by
        have hsum_par : ∀ (l : List (Finset (Fin N))),
            (∀ C ∈ l, C ∈ componentsOf G R) → l.Pairwise Disjoint →
            (l.foldr (· ∪ ·) ∅).card % 2 =
              (l.filter (fun C => (C ∩ P0).card ≠ (C \ P0).card)).length % 2 := by
          intro l
          induction l with
          | nil => intro _ _; simp
          | cons C tl ihl =>
            intro hsub hpl
            have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
            have hrec := ihl (fun D hD => hsub D (List.mem_cons_of_mem C hD)) hpt
            have hCdisj : Disjoint C (tl.foldr (· ∪ ·) ∅) := by
              rw [Finset.disjoint_left]; intro x hxC hxtl
              obtain ⟨D, hD, hxD⟩ := (hmem_foldr_iff tl x).mp hxtl
              exact Finset.disjoint_left.mp (hph D hD) hxC hxD
            have hcp := hcomp_props C (hsub C List.mem_cons_self)
            have hCcard : C.card = (C ∩ P0).card + (C \ P0).card := by
              rw [← Finset.card_union_of_disjoint hcp.1, hcp.2.1]
            simp only [List.foldr_cons]
            rw [Finset.card_union_of_disjoint hCdisj, hCcard, List.filter_cons]
            by_cases heq : (C ∩ P0).card = (C \ P0).card
            · have hf : decide ((C ∩ P0).card ≠ (C \ P0).card) = false := by simp [heq]
              rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Nat.add_mod, hrec]; omega
            · have ht : decide ((C ∩ P0).card ≠ (C \ P0).card) = true := by simp [heq]
              rw [ht]; simp only [↓reduceIte, List.length_cons]
              have h1 := hcp.2.2.2.2.1; have h2 := hcp.2.2.2.2.2.1
              rw [Nat.add_mod, hrec]; omega
        have h1 := hsum_par (componentsOf G R) (fun _ h => h) hpw
        rw [hcov, hRcard] at h1
        change ((componentsOf G R).filter (fun C => (C ∩ P0).card ≠ (C \ P0).card)).length % 2 = 0
        omega
      have hfree_all : ∀ ab ∈ freeShores, Disjoint ab.1 ab.2 ∧ IsIndep G ab.1 ∧ IsIndep G ab.2 ∧
          (ab.1.card : ℤ) - (ab.2.card : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
        intro ab hab
        obtain ⟨C, hCF, rfl⟩ := List.mem_map.mp hab
        have hcp := hcomp_props C (List.mem_filter.mp hCF).1
        refine ⟨hcp.1, hcp.2.2.1, hcp.2.2.2.1, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        have h1 := hcp.2.2.2.2.1; have h2 := hcp.2.2.2.2.2.1; omega
      have hfree_pw : freeShores.Pairwise (fun ab1 ab2 => Disjoint (ab1.1 ∪ ab1.2) (ab2.1 ∪ ab2.2) ∧
          ∀ x ∈ ab1.1 ∪ ab1.2, ∀ y ∈ ab2.1 ∪ ab2.2, ¬ G.Adj x y) := by
        rw [List.pairwise_map]
        refine hpw_F.imp_of_mem (fun {C D} hCF hDF hdisj => ?_)
        have hC := (List.mem_filter.mp hCF).1
        have hD := (List.mem_filter.mp hDF).1
        rw [(hcomp_props C hC).2.1, (hcomp_props D hD).2.1]
        refine ⟨hdisj, fun x hx y hy hadj => ?_⟩
        exact Finset.disjoint_left.mp hdisj ((hprops C hC).2.2.1 x hx y ((hprops D hD).1 hy) hadj) hy
      have hku_le_half : k_u ≤ OddComps.length / 2 := hkle
      obtain ⟨P_F, hPFsub, hPFi, hPFci, hPFd⟩ := orient_imbalance_exists G freeShores (-(k_u : ℤ))
        hfree_all hfree_pw
        (by rw [hfree_odd, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; omega)
        (by rw [hfree_odd]; omega)
      rw [hfree_cov] at hPFsub hPFci hPFd
      -- Combine `P = P_T ∪ P_F`!
      have hdiff_all : R \ (P_T ∪ P_F) = (U_T \ P_T) ∪ (U_F \ P_F) := by
        ext z; rw [← hUTF_eq]; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hT | hF, hnot⟩
          · exact Or.inl ⟨hT, fun h => hnot (Or.inl h)⟩
          · exact Or.inr ⟨hF, fun h => hnot (Or.inr h)⟩
        · rintro (⟨hT, hnotT⟩ | ⟨hF, hnotF⟩)
          · refine ⟨Or.inl hT, ?_⟩
            rintro (h | h)
            · exact hnotT h
            · exact Finset.disjoint_left.mp hdisj_TF hT (hPFsub h)
          · refine ⟨Or.inr hF, ?_⟩
            rintro (h | h)
            · exact Finset.disjoint_left.mp hdisj_TF (hPT_props.1 h) hF
            · exact hnotF h
      have hP_card : (P_T ∪ P_F).card = q - 1 := by
        have hd1 : Disjoint P_T P_F := Disjoint.mono hPT_props.1 hPFsub hdisj_TF
        have hd2 : Disjoint (U_T \ P_T) (U_F \ P_F) :=
          Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj_TF
        have htot : (P_T ∪ P_F).card + (R \ (P_T ∪ P_F)).card = R.card := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (hUTF_eq ▸ Finset.union_subset_union hPT_props.1 hPFsub)]
        rw [hdiff_all, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2] at htot
        have h1 := hPT_props.2.2.2.1
        rw [Finset.card_union_of_disjoint hd1]
        omega
      refine ⟨P_T ∪ P_F, hUTF_eq ▸ Finset.union_subset_union hPT_props.1 hPFsub, hP_card, ?_, ?_,
        Subset.trans hPT_props.2.2.2.2 Finset.subset_union_left⟩
      · intro x hx y hy
        rcases Finset.mem_union.mp hx with hxT | hxF <;> rcases Finset.mem_union.mp hy with hyT | hyF
        · exact hPT_props.2.1 x hxT y hyT
        · exact hnoedge_TF x (hPT_props.1 hxT) y (hPFsub hyF)
        · exact fun hadj => hnoedge_TF y (hPT_props.1 hyT) x (hPFsub hxF) hadj.symm
        · exact hPFi x hxF y hyF
      · rw [hdiff_all]
        intro x hx y hy
        rcases Finset.mem_union.mp hx with hxT | hxF <;> rcases Finset.mem_union.mp hy with hyT | hyF
        · exact hPT_props.2.2.1 x hxT y hyT
        · exact hnoedge_TF x (Finset.mem_sdiff.mp hxT).1 y (Finset.mem_sdiff.mp hyF).1
        · exact fun hadj => hnoedge_TF y (Finset.mem_sdiff.mp hyT).1 x (Finset.mem_sdiff.mp hxF).1 hadj.symm
        · exact hPFci x hxF y hyF
    -- Finally, show SOME `u ∈ Solos` satisfies `(OddComps.filter ...).length ≤ OddComps.length / 2`!
    -- Every `u ∈ Solos` has `degIn G R u ≤ 2`, so touches `≤ 2` odd components!
    have hu_le2 : ∀ u ∈ Solos, (OddComps.filter (fun C => ∃ x ∈ C, G.Adj u x)).length ≤ 2 := by
      intro u hu
      have hdu : degIn G R u ≤ 2 := le_trans (degIn_mono G Finset.sdiff_subset u) (hDdeg u (hSolSubD hu))
      -- Every `C ∈ OddComps.filter (∃ x ∈ C, G.Adj u x)` contains a distinct neighbor of `u` in `R`!
      have hpw_f : (OddComps.filter (fun C => ∃ x ∈ C, G.Adj u x)).Pairwise Disjoint :=
        (hpw.filter _).filter _
      have hcard_le : ∀ (l : List (Finset (Fin N))),
          (∀ C ∈ l, C ⊆ R ∧ ∃ x ∈ C, G.Adj u x) → l.Pairwise Disjoint →
          l.length ≤ (nbrsIn G R u).card := by
        intro l; induction l with
        | nil => intro _ _; simp
        | cons C tl ihl =>
          intro hl hpl
          have ⟨hCR, x, hxC, hux⟩ := hl C List.mem_cons_self
          have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
          -- `l.length = 1 + tl.length`, and `x ∈ nbrsIn G R u` is disjoint from all `D ∈ tl`!
          have hsub : tl.length ≤ ((nbrsIn G R u).erase x).card := by
            have hrec : ∀ (l' : List (Finset (Fin N))) (S : Finset (Fin N)),
                (∀ D ∈ l', (D ∩ S).Nonempty) → l'.Pairwise Disjoint → l'.length ≤ S.card := by
              intro l'
              induction l' with
              | nil => intro _ _ _; simp
              | cons D tl' ih' =>
                intro S hne' hp'
                obtain ⟨y, hy⟩ := hne' D List.mem_cons_self
                have ⟨hyD, hyS⟩ := Finset.mem_inter.mp hy
                have ⟨hph', hpt'⟩ := List.pairwise_cons.mp hp'
                have h1 := ih' (S.erase y) (fun E hE => by
                  obtain ⟨z, hz⟩ := hne' E (List.mem_cons_of_mem D hE)
                  have ⟨hzE, hzS⟩ := Finset.mem_inter.mp hz
                  have hzy : z ≠ y := fun heq => Finset.disjoint_left.mp (hph' E hE) hyD (heq ▸ hzE)
                  exact ⟨z, Finset.mem_inter.mpr ⟨hzE, Finset.mem_erase.mpr ⟨hzy, hzS⟩⟩⟩) hpt'
                rw [Finset.card_erase_of_mem hyS] at h1
                have := Finset.card_pos.mpr ⟨y, hyS⟩
                simp only [List.length_cons]; omega
            refine hrec tl ((nbrsIn G R u).erase x) (fun D hD => ?_) hpt
            obtain ⟨hDR, y, hyD, huy⟩ := hl D (List.mem_cons_of_mem C hD)
            have hyx : y ≠ x := fun heq => Finset.disjoint_left.mp (hph D hD) hxC (heq ▸ hyD)
            exact ⟨y, Finset.mem_inter.mpr ⟨hyD, Finset.mem_erase.mpr ⟨hyx, (mem_nbrsIn G).mpr ⟨hDR hyD, huy⟩⟩⟩⟩
          rw [Finset.card_erase_of_mem ((mem_nbrsIn G).mpr ⟨hCR hxC, hux⟩)] at hsub
          have hpos := Finset.card_pos.mpr ⟨x, (mem_nbrsIn G).mpr ⟨hCR hxC, hux⟩⟩
          simp only [List.length_cons]; omega
      exact le_trans (hcard_le _ (fun C hC =>
        ⟨(hprops C (List.mem_filter.mp (List.mem_filter.mp hC).1).1).1,
         of_decide_eq_true (List.mem_filter.mp hC).2⟩) hpw_f) hdu
    -- Case split on `OddComps.length` (even!): `0`, `2`, or `≥ 4`!
    by_cases h4 : 4 ≤ OddComps.length
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Solos.card)
      exact ⟨u, hu, horient_for_u u hu (le_trans (hu_le2 u hu) (by omega))⟩
    · by_cases h0 : OddComps.length = 0
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Solos.card)
        have hlen0 : (OddComps.filter (fun C => ∃ x ∈ C, G.Adj u x)).length = 0 := by
          have := List.length_filter_le (fun C => decide (∃ x ∈ C, G.Adj u x)) OddComps; omega
        exact ⟨u, hu, horient_for_u u hu (by omega)⟩
      · -- `OddComps.length` is 1, 2, or 3 (in fact 2, so `OddComps` is nonempty!):
        -- If every `u ∈ Solos` touched `≥ 2` odd components, then picking `C0 ∈ OddComps`,
        -- wait: since `OddComps.length ≤ 3`, actually `OddComps.length = 2` (even!),
        -- so if every `u ∈ Solos` touches `2` components of `OddComps`, EVERY `u ∈ Solos` touches `C0`,
        -- giving 3 vertices of `Solos` touching `C0`, contradicting `hcomp_inc_le2 C0 ≤ 2`!
        by_contra hnone
        push Not at hnone
        have hOdd_even : OddComps.length % 2 = 0 := by
          -- Same quick parity fact as above
          have hsum_par : ∀ (l : List (Finset (Fin N))),
              (∀ C ∈ l, C ∈ componentsOf G R) → l.Pairwise Disjoint →
              (l.foldr (· ∪ ·) ∅).card % 2 =
                (l.filter (fun C => (C ∩ P0).card ≠ (C \ P0).card)).length % 2 := by
            intro l; induction l with
            | nil => intro _ _; simp
            | cons C tl ihl =>
              intro hsub hpl
              have ⟨hph, hpt⟩ := List.pairwise_cons.mp hpl
              have hrec := ihl (fun D hD => hsub D (List.mem_cons_of_mem C hD)) hpt
              have hCdisj : Disjoint C (tl.foldr (· ∪ ·) ∅) := by
                clear hrec ihl hsub hpt hpl
                induction tl with
                | nil => simp
                | cons D tl' ihd =>
                  exact Finset.disjoint_union_right.mpr
                    ⟨hph D List.mem_cons_self, ihd (fun E hE => hph E (List.mem_cons_of_mem D hE))⟩
              have hcp := hcomp_props C (hsub C List.mem_cons_self)
              have hCcard : C.card = (C ∩ P0).card + (C \ P0).card := by
                rw [← Finset.card_union_of_disjoint hcp.1, hcp.2.1]
              simp only [List.foldr_cons]
              rw [Finset.card_union_of_disjoint hCdisj, hCcard, List.filter_cons]
              by_cases heq : (C ∩ P0).card = (C \ P0).card
              · have hf : decide ((C ∩ P0).card ≠ (C \ P0).card) = false := by simp [heq]
                rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Nat.add_mod, hrec]; omega
              · have ht : decide ((C ∩ P0).card ≠ (C \ P0).card) = true := by simp [heq]
                rw [ht]; simp only [↓reduceIte, List.length_cons]
                have h1 := hcp.2.2.2.2.1; have h2 := hcp.2.2.2.2.2.1
                rw [Nat.add_mod, hrec]; omega
          have h1 := hsum_par (componentsOf G R) (fun _ h => h) hpw
          rw [hcov, hRcard] at h1
          change ((componentsOf G R).filter (fun C => (C ∩ P0).card ≠ (C \ P0).card)).length % 2 = 0
          omega
        have hlen2 : OddComps.length = 2 := by omega
        cases hOC : OddComps with
        | nil => rw [hOC] at hlen2; simp at hlen2
        | cons C0 rest =>
          have hC0mem : C0 ∈ componentsOf G R :=
            (List.mem_filter.mp (hOC ▸ List.mem_cons_self)).1
          have hall_touch_C0 : ∀ u ∈ Solos, ∃ x ∈ C0, G.Adj u x := by
            intro u hu
            have hgt1 : 1 < (OddComps.filter (fun C => ∃ x ∈ C, G.Adj u x)).length := by
              by_contra hle1
              obtain ⟨P, h1, h2, h3, h4, h5⟩ := horient_for_u u hu (by omega)
              exact hnone u hu P h1 h2 h3 h4 h5
            rw [hOC] at hgt1 hlen2
            by_contra hnoC0
            simp only [List.filter_cons, decide_eq_true_eq, hnoC0, ↓reduceIte] at hgt1
            have := List.length_filter_le (fun C => decide (∃ x ∈ C, G.Adj u x)) rest
            simp at hlen2; omega
          have hfilt_eq : Solos.filter (fun u => ∃ x ∈ C0, G.Adj u x) = Solos :=
            Finset.filter_true_of_mem hall_touch_C0
          have hle2 := hcomp_inc_le2 C0 hC0mem
          rw [hfilt_eq, hcard3] at hle2
          omega

/-- **Lemma 7.4 (`lem:largepath`, Paths from a Large End)**:
Suppose `T, L` are disjoint independent sets with `L.card = T.card + 1`, every `y ∈ L` has
`1 ≤ degIn G T y ≤ 2`, `Mov ⊆ T` is nonempty, every `x ∈ T \ Mov` has `degIn G L x ≤ 2`, and
for NO `m ∈ Mov` is `(T.erase m) ∪ L` equally 2-colorable (size `T.card`).
Then for every connected component `C` of `G[T ∪ L]` containing a vertex `y₀ ∈ L` with
`degIn G T y₀ = 1`:
1. `Disjoint C Mov`,
2. `(C ∩ L).card = (C ∩ T).card`,
3. `y₀` is the unique vertex of `C ∩ L` with `degIn G C y < 2` (every other `y ∈ C ∩ L` has `degIn G C y = 2`),
4. There is a unique vertex `x_end ∈ C ∩ T` with `degIn G C x_end = 1`, and every other `x ∈ C ∩ T` has `degIn G C x = 2`. -/
theorem lem_largepath (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {T L Mov : Finset (Fin N)}
    (hdisj : Disjoint T L) (hTi : IsIndep G T) (hLi : IsIndep G L)
    (_hLcard : L.card = T.card + 1)
    (hLdeg : ∀ y ∈ L, 1 ≤ degIn G T y ∧ degIn G T y ≤ 2)
    (hMovSub : Mov ⊆ T) (hMovNe : Mov.Nonempty)
    (hImmovDeg : ∀ x ∈ T \ Mov, degIn G L x ≤ 2)
    (hNoBal : ∀ m ∈ Mov, ¬ ∃ P : Finset (Fin N), P ⊆ T.erase m ∪ L ∧ P.card = T.card ∧
      IsIndep G P ∧ IsIndep G ((T.erase m ∪ L) \ P))
    {C : Finset (Fin N)} {y0 : Fin N}
    (hCsub : C ⊆ T ∪ L)
    (hCclosed : ∀ x ∈ C, ∀ z ∈ T ∪ L, G.Adj x z → z ∈ C)
    (hCconn : ∀ x ∈ C, ∀ z ∈ C, ReachIn G C x z)
    (hy0C : y0 ∈ C) (hy0L : y0 ∈ L) (hy0deg : degIn G T y0 = 1) :
    Disjoint C Mov ∧
    (C ∩ L).card = (C ∩ T).card ∧
    (∀ y ∈ C ∩ L, y ≠ y0 → degIn G C y = 2) ∧
    (∃ x_end ∈ C ∩ T, degIn G C x_end = 1 ∧ ∀ x ∈ C ∩ T, x ≠ x_end → degIn G C x = 2) := by
  -- Helper: swapping `L` and `T` on any closed subset `S ⊆ T.erase m ∪ L` with `(S ∩ L).card = (S ∩ T).card + 1`
  -- contradicts `hNoBal m`!
  have hno_excess_comp : ∀ m ∈ Mov, ∀ S : Finset (Fin N),
      S ⊆ T.erase m ∪ L →
      (∀ x ∈ S, ∀ z ∈ T.erase m ∪ L, G.Adj x z → z ∈ S) →
      (S ∩ L).card = (S ∩ T).card + 1 → False := by
    intro m hm S hSsub hScl hSexc
    set U := T.erase m ∪ L
    set P := ((T.erase m) \ S) ∪ (S ∩ L)
    have hTm_disj_L : Disjoint (T.erase m) L := Disjoint.mono_left (Finset.erase_subset _ _) hdisj
    have hPU : P ⊆ U := Finset.union_subset (Subset.trans Finset.sdiff_subset Finset.subset_union_left)
      (Subset.trans Finset.inter_subset_right Finset.subset_union_right)
    have hPcard : P.card = T.card := by
      have hdisjP : Disjoint ((T.erase m) \ S) (S ∩ L) :=
        Disjoint.mono Finset.sdiff_subset Finset.inter_subset_right hTm_disj_L
      have hSinter_eq : S ∩ T.erase m = S ∩ T := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        refine ⟨fun ⟨hxS, _, hxT⟩ => ⟨hxS, hxT⟩, fun ⟨hxS, hxT⟩ => ⟨hxS, ?_, hxT⟩⟩
        intro rfl
        rcases Finset.mem_union.mp (hSsub hxS) with h | h
        · exact (Finset.mem_erase.mp h).1 rfl
        · exact Finset.disjoint_left.mp hdisj (hMovSub hm) h
      have hsplit : (T.erase m \ S).card + (S ∩ T.erase m).card = (T.erase m).card := by
        have : (T.erase m \ S) ∪ (S ∩ T.erase m) = T.erase m := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          by_cases hx : x ∈ S <;> simp [hx]
        conv_rhs => rw [← this]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
          (fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1))]
      have hTmcard : (T.erase m).card = T.card - 1 := Finset.card_erase_of_mem (hMovSub hm)
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨m, hMovSub hm⟩
      rw [Finset.card_union_of_disjoint hdisjP, hSinter_eq] at *
      omega
    have hPi : IsIndep G P := by
      intro x hx y hy hadj
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hTi x (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx1).1).2
          y (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy1).1).2 hadj
      · exact (Finset.mem_sdiff.mp hx1).2 (hScl y (Finset.mem_inter.mp hy2).1 x
          (Finset.mem_union_left _ (Finset.mem_sdiff.mp hx1).1) hadj.symm)
      · exact (Finset.mem_sdiff.mp hy1).2 (hScl x (Finset.mem_inter.mp hx2).1 y
          (Finset.mem_union_left _ (Finset.mem_sdiff.mp hy1).1) hadj)
      · exact hLi x (Finset.mem_inter.mp hx2).2 y (Finset.mem_inter.mp hy2).2 hadj
    have hPci : IsIndep G (U \ P) := by
      have hdiff : U \ P = (L \ S) ∪ (S ∩ T.erase m) := by
        ext x; simp only [U, P, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨hxT | hxL, hnot⟩
          · by_cases hxS : x ∈ S
            · exact Or.inr ⟨hxS, hxT⟩
            · exact absurd (Or.inl ⟨hxT, hxS⟩) hnot
          · refine Or.inl ⟨hxL, fun hxS => hnot (Or.inr ⟨hxS, hxL⟩)⟩
        · rintro (⟨hxL, hxNotS⟩ | ⟨hxS, hxT⟩)
          · refine ⟨Or.inr hxL, ?_⟩
            rintro (⟨hxT, _⟩ | ⟨hxS, _⟩)
            · exact Finset.disjoint_left.mp hTm_disj_L hxT hxL
            · exact hxNotS hxS
          · refine ⟨Or.inl hxT, ?_⟩
            rintro (⟨_, hxNotS⟩ | ⟨_, hxL⟩)
            · exact hxNotS hxS
            · exact Finset.disjoint_left.mp hTm_disj_L hxT hxL
      rw [hdiff]
      intro x hx y hy hadj
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hLi x (Finset.mem_sdiff.mp hx1).1 y (Finset.mem_sdiff.mp hy1).1 hadj
      · exact (Finset.mem_sdiff.mp hx1).2 (hScl y (Finset.mem_inter.mp hy2).1 x
          (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx1).1) hadj.symm)
      · exact (Finset.mem_sdiff.mp hy1).2 (hScl x (Finset.mem_inter.mp hx2).1 y
          (Finset.mem_union_right _ (Finset.mem_sdiff.mp hy1).1) hadj)
      · exact hTi x (Finset.mem_erase.mp (Finset.mem_inter.mp hx2).2).2
          y (Finset.mem_erase.mp (Finset.mem_inter.mp hy2).2).2 hadj
    exact hNoBal m hm ⟨P, hPU, hPcard, hPi, hPci⟩
  -- Note `degIn G C x = degIn G (T ∪ L) x` for all `x ∈ C`, and for `y ∈ C ∩ L` equals `degIn G T y`,
  -- for `x ∈ C ∩ T` equals `degIn G L x`!
  have hdegC_L : ∀ y ∈ C, y ∈ L → degIn G C y = degIn G T y := by
    intro y hyC hyL
    unfold degIn; congr 1; ext z
    simp only [mem_nbrsIn]
    constructor
    · rintro ⟨hzC, hyz⟩
      rcases Finset.mem_union.mp (hCsub hzC) with hzT | hzL
      · exact ⟨hzT, hyz⟩
      · exact absurd hyz (hLi y hyL z hzL)
    · rintro ⟨hzT, hyz⟩
      exact ⟨hCclosed y hyC z (Finset.mem_union_left L hzT) hyz, hyz⟩
  have hdegC_T : ∀ x ∈ C, x ∈ T → degIn G C x = degIn G L x := by
    intro x hxC hxT
    unfold degIn; congr 1; ext z
    simp only [mem_nbrsIn]
    constructor
    · rintro ⟨hzC, hxz⟩
      rcases Finset.mem_union.mp (hCsub hzC) with hzT | hzL
      · exact absurd hxz (hTi x hxT z hzT)
      · exact ⟨hzL, hxz⟩
    · rintro ⟨hzL, hxz⟩
      exact ⟨hCclosed x hxC z (Finset.mem_union_right T hzL) hxz, hxz⟩
  -- Step 1: Prove `Disjoint C Mov` using a shortest path from `{y0}` to `C ∩ Mov`!
  have hdisjMov : Disjoint C Mov := by
    rw [Finset.disjoint_left]
    intro m₀ hm₀C hm₀Mov
    have hbfs := bfsShortestPath_spec G C {y0} (C ∩ Mov)
    cases hp : bfsShortestPath G C {y0} (C ∩ Mov) with
    | none =>
      rw [hp] at hbfs
      exact hbfs y0 (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self y0, hy0C⟩)
        m₀ (Finset.mem_inter.mpr ⟨hm₀C, hm₀Mov⟩) (hCconn y0 hy0C m₀ hm₀C)
    | some p =>
      rw [hp] at hbfs
      obtain ⟨hpath, hplen1, hp0S, hplastM, hmin⟩ := hbfs
      have hp0_eq : p[0]'(by omega) = y0 := Finset.mem_singleton.mp hp0S
      have hno_early := (shortest_walk_properties hpath.2 hplen1 hp0S hplastM hmin).2.2.2
      set m := p[p.length - 1]'(by omega)
      have ⟨hmC, hmMov⟩ := Finset.mem_inter.mp hplastM
      have hplen2 : 2 ≤ p.length := by
        by_contra hlt
        have hlen1 : p.length = 1 := by omega
        have heq : y0 = m := by rw [← hp0_eq]; congr 1; omega
        exact Finset.disjoint_left.mp hdisj (hMovSub hmMov) (heq ▸ hy0L)
      -- Alternation along `p`: even index ∈ L, odd index ∈ T!
      have halt : ∀ (i : ℕ) (hi : i < p.length),
          (i % 2 = 0 → p[i]'hi ∈ L) ∧ (i % 2 = 1 → p[i]'hi ∈ T) := by
        intro i; induction i with
        | zero =>
          intro hi; refine ⟨fun _ => hp0_eq.symm ▸ hy0L, fun h => by omega⟩
        | succ k ihk =>
          intro hi
          have hprev := ihk (by omega)
          have hadj := hpath.2.2 k hi
          have hmem := hCsub (hpath.2.1 _ (List.getElem_mem hi))
          constructor
          · intro hev
            have hkT := hprev.2 (by omega)
            rcases Finset.mem_union.mp hmem with hT | hL
            · exact absurd hadj (hTi _ hkT _ hT)
            · exact hL
          · intro hodd
            have hkL := hprev.1 (by omega)
            rcases Finset.mem_union.mp hmem with hT | hL
            · exact hT
            · exact absurd hadj (hLi _ hkL _ hL)
      -- Since `m = p[p.length - 1] ∈ T`, `p.length - 1` is ODD!
      have hlast_odd : (p.length - 1) % 2 = 1 := by
        by_contra hne
        have hev : (p.length - 1) % 2 = 0 := by omega
        exact Finset.disjoint_left.mp hdisj (hMovSub hmMov) ((halt (p.length - 1) (by omega)).1 hev)
      -- Prefix `pref := p.take (p.length - 1)` lies in `C.erase m`, has NO neighbors outside `pref` in `C.erase m`,
      -- and has `(pref.toFinset ∩ L).card = (pref.toFinset ∩ T).card + 1`!
      set pref := p.take (p.length - 1)
      set S := pref.toFinset
      have hpref_len : pref.length = p.length - 1 := by simp [pref]
      have hpref_nodup : pref.Nodup := List.Nodup.sublist (List.take_sublist _ _) hpath.1
      have hSsub : S ⊆ T.erase m ∪ L := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
        rw [hpref_len] at hi
        rw [show pref[i] = p[i]'(by omega) by simp [pref]]
        have hne_m : p[i]'(by omega) ≠ m := by
          intro heq
          have hinj := List.nodup_iff_injective_getElem.mp hpath.1
          have := congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) heq)
          dsimp only at this; omega
        rcases Finset.mem_union.mp (hCsub (hpath.2.1 (p[i]'(by omega)) (List.getElem_mem (by omega)))) with hT | hL
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_m, hT⟩)
        · exact Finset.mem_union_right _ hL
      have hScl : ∀ x ∈ S, ∀ z ∈ T.erase m ∪ L, G.Adj x z → z ∈ S := by
        intro x hx z hz hxz
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
        rw [hpref_len] at hi
        rw [show pref[i] = p[i]'(by omega) by simp [pref]] at hxz
        have hzTL : z ∈ T ∪ L := Finset.union_subset_union (Finset.erase_subset m T) Subset.rfl hz
        have hzm : z ≠ m := by
          intro rfl
          rcases Finset.mem_union.mp hz with h | h
          · exact (Finset.mem_erase.mp h).1 rfl
          · exact Finset.disjoint_left.mp hdisj (hMovSub hmMov) h
        have hpiC : p[i]'(by omega) ∈ C := hpath.2.1 (p[i]'(by omega)) (List.getElem_mem (by omega))
        have hzC : z ∈ C := hCclosed _ hpiC z hzTL hxz
        have hznbr : z ∈ nbrsIn G C (p[i]'(by omega)) := (mem_nbrsIn G).mpr ⟨hzC, hxz⟩
        -- Show `nbrsIn G C p[i]` is `{p[1]}` (for `i = 0`) or `{p[i-1], p[i+1]}` (for `1 ≤ i < p.length - 1`)!
        by_cases hi0 : i = 0
        · subst hi0
          have hd1 : degIn G C (p[0]'(by omega)) = 1 := by
            rw [hp0_eq, hdegC_L y0 hy0C hy0L]; exact hy0deg
          have hp1nbr : p[1]'(by omega) ∈ nbrsIn G C (p[0]'(by omega)) :=
            (mem_nbrsIn G).mpr ⟨hpath.2.1 (p[1]'(by omega)) (List.getElem_mem (by omega)), hpath.2.2 0 (by omega)⟩
          have hzeq : z = p[1]'(by omega) := Finset.card_le_one.mp (by unfold degIn at hd1; omega) _ hznbr _ hp1nbr
          by_cases h1last : 1 = p.length - 1
          · exfalso; apply hzm; rw [hzeq]; congr 1
          · rw [hzeq]; exact List.mem_toFinset.mpr (by
              have : p[1]'(by omega) = pref[1]'(by omega) := by simp [pref]
              rw [this]; exact List.getElem_mem (by omega))
        · have hdeg2 : degIn G C (p[i]'(by omega)) ≤ 2 := by
            rcases Finset.mem_union.mp (hCsub hpiC) with hT | hL
            · rw [hdegC_T _ hpiC hT]
              have hnotM : p[i]'(by omega) ∉ Mov := fun hm =>
                hno_early i (by omega) (by omega) (Finset.mem_inter.mpr ⟨hpiC, hm⟩)
              exact hImmovDeg _ (Finset.mem_sdiff.mpr ⟨hT, hnotM⟩)
            · rw [hdegC_L _ hpiC hL]
              exact (hLdeg _ hL).2
          have hadj_prev : G.Adj (p[i - 1]'(by omega)) (p[i]'(by omega)) := by
            have := hpath.2.2 (i - 1) (by omega)
            simpa [show i - 1 + 1 = i by omega] using this
          have hprev_n : p[i - 1]'(by omega) ∈ nbrsIn G C (p[i]'(by omega)) :=
            (mem_nbrsIn G).mpr ⟨hpath.2.1 (p[i - 1]'(by omega)) (List.getElem_mem (by omega)), hadj_prev.symm⟩
          have hnext_n : p[i + 1]'(by omega) ∈ nbrsIn G C (p[i]'(by omega)) :=
            (mem_nbrsIn G).mpr ⟨hpath.2.1 (p[i + 1]'(by omega)) (List.getElem_mem (by omega)), hpath.2.2 i (by omega)⟩
          have hne_pn : p[i - 1]'(by omega) ≠ p[i + 1]'(by omega) := by
            intro heq
            have hinj := List.nodup_iff_injective_getElem.mp hpath.1
            have := congrArg Fin.val (hinj (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) heq)
            dsimp only at this; omega
          have hpair_eq : nbrsIn G C (p[i]'(by omega)) = {p[i - 1]'(by omega), p[i + 1]'(by omega)} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hprev_n
              · rw [Finset.mem_singleton.mp hw']; exact hnext_n
            · rw [Finset.card_pair hne_pn]; exact hdeg2
          rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hznbr
          rcases hznbr with hzeq | hzeq
          · rw [hzeq]; exact List.mem_toFinset.mpr (by
              have : p[i - 1]'(by omega) = pref[i - 1]'(by omega) := by simp [pref]
              rw [this]; exact List.getElem_mem (by omega))
          · by_cases hlast : i + 1 = p.length - 1
            · exfalso; apply hzm; rw [hzeq]; congr 1
            · rw [hzeq]; exact List.mem_toFinset.mpr (by
                have : p[i + 1]'(by omega) = pref[i + 1]'(by omega) := by simp [pref]
                rw [this]; exact List.getElem_mem (by omega))
      -- Count `S ∩ L` and `S ∩ T`: `S` has odd length `p.length - 1`, even indices in `L` and odd in `T`!
      have hSexc : (S ∩ L).card = (S ∩ T).card + 1 := by
        -- Biject `S ∩ L` with even `i < p.length - 1` and `S ∩ T` with odd `i < p.length - 1`!
        let evs := (Finset.range (p.length - 1)).filter (fun i => i % 2 = 0)
        let ods := (Finset.range (p.length - 1)).filter (fun i => i % 2 = 1)
        have hev_card : (S ∩ L).card = evs.card := by
          symm
          refine Finset.card_bij (fun i hi => p[i]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega))
            ?_ ?_ ?_
          · intro i hi
            have ⟨hir, hmod⟩ := Finset.mem_filter.mp hi
            have hilt := Finset.mem_range.mp hir
            refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ?_, (halt i (by omega)).1 hmod⟩
            have : p[i]'(by omega) = pref[i]'(by omega) := by simp [pref]
            rw [this]; exact List.getElem_mem (by omega)
          · intro i hi j hj heq
            have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            have hinj := List.nodup_iff_injective_getElem.mp hpath.1
            exact congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq)
          · intro x hx
            have ⟨hxS, hxL⟩ := Finset.mem_inter.mp hx
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxS)
            rw [hpref_len] at hi
            have hpeq : pref[i]'(by omega) = p[i]'(by omega) := by simp [pref]
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hpeq.symm⟩
            by_contra hne0
            have hmod1 : i % 2 = 1 := by omega
            exact Finset.disjoint_left.mp hdisj ((halt i (by omega)).2 hmod1) (hpeq ▸ hxL)
        have hod_card : (S ∩ T).card = ods.card := by
          symm
          refine Finset.card_bij (fun i hi => p[i]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega))
            ?_ ?_ ?_
          · intro i hi
            have ⟨hir, hmod⟩ := Finset.mem_filter.mp hi
            have hilt := Finset.mem_range.mp hir
            refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ?_, (halt i (by omega)).2 hmod⟩
            have : p[i]'(by omega) = pref[i]'(by omega) := by simp [pref]
            rw [this]; exact List.getElem_mem (by omega)
          · intro i hi j hj heq
            have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            have hinj := List.nodup_iff_injective_getElem.mp hpath.1
            exact congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq)
          · intro x hx
            have ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxS)
            rw [hpref_len] at hi
            have hpeq : pref[i]'(by omega) = p[i]'(by omega) := by simp [pref]
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hpeq.symm⟩
            by_contra hne1
            have hmod0 : i % 2 = 0 := by omega
            exact Finset.disjoint_left.mp hdisj (hpeq ▸ hxT) ((halt i (by omega)).1 hmod0)
        -- For odd `n = p.length - 1`, `evs.card = ods.card + 1` (bijection `i ↦ i + 1` on `evs.erase (n - 1)` → `ods`)!
        have hev_eq_od : evs.card = ods.card + 1 := by
          have hlast_ev : p.length - 2 ∈ evs :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          have hbij : (evs.erase (p.length - 2)).card = ods.card := by
            refine Finset.card_bij (fun i _ => i + 1) ?_ ?_ ?_
            · intro i hi
              have ⟨hne, hif⟩ := Finset.mem_erase.mp hi
              have ⟨hir, hmod⟩ := Finset.mem_filter.mp hif
              have hilt := Finset.mem_range.mp hir
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _ _ _ h; omega
            · intro j hj
              have ⟨hjr, hmod⟩ := Finset.mem_filter.mp hj
              have hjlt := Finset.mem_range.mp hjr
              exact ⟨j - 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩, by omega⟩
          rw [Finset.card_erase_of_mem hlast_ev] at hbij
          have hpos := Finset.card_pos.mpr ⟨p.length - 2, hlast_ev⟩
          omega
        omega
      exact hno_excess_comp m hmMov S hSsub hScl hSexc
  -- Step 2: Now `Disjoint C Mov`, so `G[C]` is a connected bipartite graph of maximum degree `≤ 2`!
  have hCT_CL : C ∩ T ∪ C ∩ L = C := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx,
           fun hx => by rcases Finset.mem_union.mp (hCsub hx) with hT | hL
                        · exact Or.inl ⟨hx, hT⟩
                        · exact Or.inr ⟨hx, hL⟩⟩
  have hdisj_CT_CL : Disjoint (C ∩ T) (C ∩ L) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
  have hCTi : IsIndep G (C ∩ T) := fun x hx y hy =>
    hTi x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2
  have hCLi : IsIndep G (C ∩ L) := fun x hx y hy =>
    hLi x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2
  have hCdeg2 : ∀ x ∈ C, degIn G C x ≤ 2 := by
    intro x hx
    rcases Finset.mem_union.mp (hCsub hx) with hxT | hxL
    · rw [hdegC_T x hx hxT]
      exact hImmovDeg x (Finset.mem_sdiff.mpr ⟨hxT, Finset.disjoint_left.mp hdisjMov hx⟩)
    · rw [hdegC_L x hx hxL]
      exact (hLdeg x hxL).2
  have hbal := deg2_bipartite_comp_balance G hdisj_CT_CL hCTi hCLi (hCT_CL.symm ▸ ⟨y0, hy0C⟩)
    (hCT_CL.symm ▸ hCconn) (hCT_CL.symm ▸ hCdeg2)
  have hy0degC : degIn G C y0 = 1 := by rw [hdegC_L y0 hy0C hy0L]; exact hy0deg
  -- `(C ∩ L).card ≤ (C ∩ T).card` because `y0 ∈ C ∩ L` has degree `1` (`< 2`)!
  have hCL_le_CT : (C ∩ L).card ≤ (C ∩ T).card := by
    by_contra hgt
    have heq : (C ∩ L).card = (C ∩ T).card + 1 := by omega
    obtain ⟨m0, hm0⟩ := hMovNe
    have hCsub_m0 : C ⊆ T.erase m0 ∪ L := by
      intro x hx
      rcases Finset.mem_union.mp (hCsub hx) with hxT | hxL
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨fun hxm => Finset.disjoint_left.mp hdisjMov hx (hxm ▸ hm0), hxT⟩)
      · exact Finset.mem_union_right _ hxL
    exact hno_excess_comp m0 hm0 C hCsub_m0
      (fun x hx z hz hxz => hCclosed x hx z (Finset.union_subset_union (Finset.erase_subset m0 T) Subset.rfl hz) hxz)
      heq
  -- `(C ∩ T).card ≤ (C ∩ L).card` because `e = ∑_{y ∈ C ∩ L} degIn G C y ≤ 2 * |C ∩ L| - 1` and `e ≥ |C| - 1`!
  have hedge := bipartite_connected_edges_ge G hdisj_CT_CL hCTi hCLi (hCT_CL.symm ▸ ⟨y0, hy0C⟩) (hCT_CL.symm ▸ hCconn)
  have hsym := sum_degIn_bipartite_eq G hdisj_CT_CL hCTi hCLi
  rw [hCT_CL] at hedge hsym
  have hy0CL : y0 ∈ C ∩ L := Finset.mem_inter.mpr ⟨hy0C, hy0L⟩
  have hsumL_le : ∑ y ∈ C ∩ L, degIn G C y ≤ 2 * (C ∩ L).card - 1 := by
    rw [← Finset.add_sum_erase _ _ hy0CL, hy0degC]
    have hrest : ∑ y ∈ (C ∩ L).erase y0, degIn G C y ≤ 2 * ((C ∩ L).card - 1) := by
      calc ∑ y ∈ (C ∩ L).erase y0, degIn G C y
          ≤ ∑ _y ∈ (C ∩ L).erase y0, 2 := Finset.sum_le_sum (fun y hy => hCdeg2 y (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1)
        _ = ((C ∩ L).erase y0).card * 2 := by simp
        _ = 2 * ((C ∩ L).card - 1) := by rw [Finset.card_erase_of_mem hy0CL, Nat.mul_comm]
    have hpos : 1 ≤ (C ∩ L).card := Finset.card_pos.mpr ⟨y0, hy0CL⟩
    omega
  have hCcard_sp : C.card = (C ∩ T).card + (C ∩ L).card := by
    conv_lhs => rw [← hCT_CL]
    exact Finset.card_union_of_disjoint hdisj_CT_CL
  have hposCL : 1 ≤ (C ∩ L).card := Finset.card_pos.mpr ⟨y0, hy0CL⟩
  have hCL_eq_CT : (C ∩ L).card = (C ∩ T).card := by omega
  -- Exact edge count `e = 2 * |C ∩ L| - 1 = 2 * |C ∩ T| - 1`!
  have hsumL_eq : ∑ y ∈ C ∩ L, degIn G C y = 2 * (C ∩ L).card - 1 := by omega
  have hsumT_eq : ∑ x ∈ C ∩ T, degIn G C x = 2 * (C ∩ T).card - 1 := by omega
  refine ⟨hdisjMov, hCL_eq_CT, ?_, ?_⟩
  · -- Every `y ∈ (C ∩ L).erase y0` has `degIn G C y = 2`!
    intro y hy hne
    have hyer : y ∈ (C ∩ L).erase y0 := Finset.mem_erase.mpr ⟨hne, hy⟩
    have h1 := hCdeg2 y (Finset.mem_inter.mp hy).1
    by_contra hne2
    have hlt : degIn G C y < 2 := by omega
    have hsum_lt : ∑ z ∈ C ∩ L, degIn G C z < 2 * (C ∩ L).card - 1 := by
      rw [← Finset.add_sum_erase _ _ hy0CL, hy0degC, ← Finset.add_sum_erase _ _ hyer]
      have hrest : ∑ z ∈ ((C ∩ L).erase y0).erase y, degIn G C z ≤ 2 * ((C ∩ L).card - 2) := by
        calc ∑ z ∈ ((C ∩ L).erase y0).erase y, degIn G C z
            ≤ ∑ _z ∈ ((C ∩ L).erase y0).erase y, 2 := Finset.sum_le_sum (fun z hz =>
                hCdeg2 z (Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).1)
          _ = (((C ∩ L).erase y0).erase y).card * 2 := by simp
          _ = 2 * ((C ∩ L).card - 2) := by
              rw [Finset.card_erase_of_mem hyer, Finset.card_erase_of_mem hy0CL, Nat.sub_sub, Nat.mul_comm]
      have hge2 : 2 ≤ (C ∩ L).card := Finset.one_lt_card.mpr ⟨y0, hy0CL, y, hy, hne.symm⟩
      omega
    omega
  · -- Every `x ∈ C ∩ T` has `degIn G C x ≥ 1` (since `C` is connected and `|C| ≥ 2`) and
    -- `∑ x ∈ C ∩ T, (2 - degIn G C x) = 1`, giving a unique `x_end ∈ C ∩ T` of degree `1`!
    have hdefT : ∑ x ∈ C ∩ T, (2 - degIn G C x) = 1 := by
      have hadd : ∑ x ∈ C ∩ T, (2 - degIn G C x) + ∑ x ∈ C ∩ T, degIn G C x = 2 * (C ∩ T).card := by
        rw [← Finset.sum_add_distrib]
        calc ∑ x ∈ C ∩ T, (2 - degIn G C x + degIn G C x)
            = ∑ _x ∈ C ∩ T, 2 := Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hCdeg2 x (Finset.mem_inter.mp hx).1))
          _ = 2 * (C ∩ T).card := by simp [Nat.mul_comm]
      have hpos : 1 ≤ (C ∩ T).card := by
        have := Finset.card_pos.mpr ⟨y0, hy0CL⟩; omega
      omega
    have hex_end : ∃ x_end ∈ C ∩ T, 2 - degIn G C x_end ≥ 1 := by
      by_contra hall0
      push Not at hall0
      have hsum0 : ∑ x ∈ C ∩ T, (2 - degIn G C x) = 0 :=
        Finset.sum_eq_zero (fun x hx => by have := hall0 x hx; omega)
      omega
    obtain ⟨x_end, hx_end, hge1⟩ := hex_end
    have hrest0 : ∑ x ∈ (C ∩ T).erase x_end, (2 - degIn G C x) = 0 := by
      rw [← Finset.add_sum_erase _ _ hx_end] at hdefT; omega
    have hxe_def1 : 2 - degIn G C x_end = 1 := by
      rw [← Finset.add_sum_erase _ _ hx_end] at hdefT; omega
    have hxe_deg2 := hCdeg2 x_end (Finset.mem_inter.mp hx_end).1
    refine ⟨x_end, hx_end, by omega, fun x hx hne => ?_⟩
    have hx0 : 2 - degIn G C x = 0 :=
      (Finset.sum_eq_zero_iff.mp hrest0) x (Finset.mem_erase.mpr ⟨hne, hx⟩)
    have hxd2 := hCdeg2 x (Finset.mem_inter.mp hx).1
    omega

end TwoColorOrient

end KKMS
