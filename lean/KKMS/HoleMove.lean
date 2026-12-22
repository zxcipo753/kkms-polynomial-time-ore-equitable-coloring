module

public import KKMS.EqualityCore

@[expose] public section

/-!
# Moving a Hole, Designated Even Cycles, and Constructive Brooks' Theorem (`Section 7.1`)

Implements Section 7.1 of the manuscript and derives constructive Brooks' theorem under
the Ore equality bound:
1. **Layer-by-layer BFS shortest path (`bfsShortestPath`)**: computable shortest path from
   `S` to `T` in `G[V]` with soundness, `Nodup`, chordlessness, interior disjointness from
   `S ∪ T`, global minimum length over all walks, and exact completeness (`none` iff no
   vertex in `T` is reachable from `S` in `V`).
2. **Lemma 7.1 (`lem:circuit`, `findDesignatedEvenCycle`)**: in any `K_{r+1}`-free
   `r`-regular connected component (`r ≥ 3`), deterministically computes an even simple
   cycle (`4 ≤ ℓ`, `2 ∣ ℓ`) whose designated vertex `cyc[0]` has no incident chord.
3. **Lemma 7.2 (`lem:hole`, `moveHole`, `holeRepairEdge`)**: given a hole coloring on `V`
   with `degIn G V h ≤ r` (`3 ≤ r`, `HasOreOn G V (2 * r)`, `K_{r+1}`-free on `V`), walks
   the hole to a `< r`-degree vertex or rotates around a designated even cycle to restore
   properness while preserving all colored-vertex totals except filling the single hole;
   in particular, repairing a conflicting edge insertion into an equal coloring yields an
   equal or near coloring.
4. **Constructive Brooks' Theorem (`brooksColor`)**: iterating `moveHole` edge by edge
   deterministically constructs a proper `r`-coloring of every `K_{r+1}`-free graph on `V`
   with `HasOreOn G V (2 * r)` and `3 ≤ r`.
-/

namespace KKMS

open SimpleGraph Finset

section HoleMove

variable {N : ℕ}

/-! ### 1. Walks, Paths, Simple Cycles, and Layer-by-Layer BFS Shortest Paths -/

/-- A walk in `G[V]` represented as a nonempty or empty list of vertices. -/
def IsWalkIn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (p : List (Fin N)) : Prop :=
  (∀ x ∈ p, x ∈ V) ∧ ∀ (i : ℕ) (hi : i + 1 < p.length), G.Adj p[i] p[i + 1]

/-- A simple path in `G[V]`. -/
def IsPathIn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (p : List (Fin N)) : Prop :=
  p.Nodup ∧ IsWalkIn G V p

/-- A shortest walk from `S` to `T` inside `G[V]`. -/
def IsShortestPathIn (G : SimpleGraph (Fin N)) (V S T : Finset (Fin N)) (p : List (Fin N)) : Prop :=
  IsPathIn G V p ∧
  ∃ (hp : 1 ≤ p.length),
    p[0] ∈ S ∧
    p[p.length - 1] ∈ T ∧
    ∀ q : List (Fin N), IsWalkIn G V q → ∀ (hq : 1 ≤ q.length),
      q[0] ∈ S → q[q.length - 1] ∈ T → p.length ≤ q.length

/-- A simple cycle in `G[V]` of length `≥ 3`. -/
def IsCycleIn (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (cyc : List (Fin N)) : Prop :=
  3 ≤ cyc.length ∧
  cyc.Nodup ∧
  (∀ x ∈ cyc, x ∈ V) ∧
  ∀ (i : ℕ) (hi : i < cyc.length), G.Adj (cyc[i]'hi) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)))

/-- An even simple cycle in `G[V]` whose designated vertex `cyc[0]` has no incident chord. -/
def IsDesignatedEvenCycle (G : SimpleGraph (Fin N)) (V : Finset (Fin N)) (cyc : List (Fin N)) : Prop :=
  4 ≤ cyc.length ∧
  cyc.length % 2 = 0 ∧
  cyc.Nodup ∧
  (∀ x ∈ cyc, x ∈ V) ∧
  (∀ (i : ℕ) (hi : i < cyc.length), G.Adj (cyc[i]'hi) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)))) ∧
  (∀ (i : ℕ) (hi : i < cyc.length), G.Adj (cyc[0]'(by omega)) (cyc[i]'hi) → i = 1 ∨ i = cyc.length - 1)

lemma isWalkIn_reverse {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {p : List (Fin N)}
    (hp : IsWalkIn G V p) : IsWalkIn G V p.reverse := by
  refine ⟨fun x hx => hp.1 x (List.mem_reverse.mp hx), fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hidx : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
  have hlt : p.length - 1 - (i + 1) + 1 < p.length := by omega
  have hadj := hp.2 (p.length - 1 - (i + 1)) hlt
  have heq : p[p.length - 1 - (i + 1) + 1] = p[p.length - 1 - i] := by congr 1
  rw [heq] at hadj
  exact hadj.symm

lemma isPathIn_reverse {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {p : List (Fin N)}
    (hp : IsPathIn G V p) : IsPathIn G V p.reverse :=
  ⟨List.nodup_reverse.mpr hp.1, isWalkIn_reverse hp.2⟩

lemma isWalkIn_take {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {p : List (Fin N)}
    (hp : IsWalkIn G V p) (k : ℕ) : IsWalkIn G V (p.take k) := by
  refine ⟨fun x hx => hp.1 x (List.mem_of_mem_take hx), fun i hi => ?_⟩
  rw [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact hp.2 i (by omega)

lemma isWalkIn_drop {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {p : List (Fin N)}
    (hp : IsWalkIn G V p) (k : ℕ) : IsWalkIn G V (p.drop k) := by
  refine ⟨fun x hx => hp.1 x (List.mem_of_mem_drop hx), fun i hi => ?_⟩
  rw [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  have heq : k + (i + 1) = (k + i) + 1 := by omega
  simpa [heq] using hp.2 (k + i) (by omega)

lemma isWalkIn_append {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {p q : List (Fin N)}
    (hp : IsWalkIn G V p) (hq : IsWalkIn G V q)
    (hlink : ∀ (hpn : 0 < p.length) (hqn : 0 < q.length), G.Adj p[p.length - 1] q[0]) :
    IsWalkIn G V (p ++ q) := by
  refine ⟨fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hp.1 x h
    · exact hq.1 x h, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < p.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hp.2 i h1
  · by_cases h2 : i < p.length
    · have hi_eq : i = p.length - 1 := by omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have h0 : i + 1 - p.length = 0 := by omega
      have hL : p[i]'h2 = p[p.length - 1]'(by omega) := by congr 1
      have hR : q[i + 1 - p.length]'(by omega) = q[0]'(by omega) := by congr 1
      rw [hL, hR]
      exact hlink (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hsub : i + 1 - p.length = (i - p.length) + 1 := by omega
      simpa [hsub] using hq.2 (i - p.length) (by omega)

lemma isWalkIn_mono_vertices {G : SimpleGraph (Fin N)} {U V : Finset (Fin N)} {p : List (Fin N)}
    (hUV : U ⊆ V) (hp : IsWalkIn G U p) : IsWalkIn G V p :=
  ⟨fun x hx => hUV (hp.1 x hx), hp.2⟩

lemma isWalkIn_mono_edges {G G' : SimpleGraph (Fin N)} {V : Finset (Fin N)} {p : List (Fin N)}
    (hsub : ∀ u v, G'.Adj u v → G.Adj u v) (hp : IsWalkIn G' V p) : IsWalkIn G V p :=
  ⟨hp.1, fun i hi => hsub _ _ (hp.2 i hi)⟩

lemma reachIn_of_isWalkIn {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {p : List (Fin N)}
    (hp : IsWalkIn G V p) :
    ∀ (i : ℕ) (hi : i < p.length), ReachIn G V p[0] p[i] := by
  intro i
  induction i with
  | zero =>
    intro hi
    exact ReachIn.refl (hp.1 p[0] (List.getElem_mem hi))
  | succ k ih =>
    intro hi
    exact ReachIn.step (ih (by omega)) (hp.1 p[k + 1] (List.getElem_mem hi)) (hp.2 k hi)

lemma exists_walk_of_reachIn {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {x y : Fin N}
    (h : ReachIn G V x y) :
    ∃ p : List (Fin N), IsWalkIn G V p ∧ ∃ (hp : 1 ≤ p.length), p[0] = x ∧ p[p.length - 1] = y := by
  induction h with
  | refl hx =>
    refine ⟨[x], ⟨fun w hw => by rw [List.mem_singleton.mp hw]; exact hx, fun i hi => by simp at hi⟩,
      by simp, rfl, rfl⟩
  | @step b c hab hc hbc ih =>
    obtain ⟨p, hp, hplen, hp0, hplast⟩ := ih
    refine ⟨p ++ [c], isWalkIn_append hp
      ⟨fun w hw => by rw [List.mem_singleton.mp hw]; exact hc, fun i hi => by simp at hi⟩
      (fun _ _ => by simp [hplast, hbc]), by simp, ?_, ?_⟩
    · rw [List.getElem_append_left (by omega)]; exact hp0
    · simp

/-- Any minimum-length walk from `S` to `T` in `G[V]` is `Nodup`, chordless, and avoids `S` after
index 0 and `T` before the last index. -/
lemma shortest_walk_properties {G : SimpleGraph (Fin N)} {V S T : Finset (Fin N)} {p : List (Fin N)}
    (hp : IsWalkIn G V p) (hplen : 1 ≤ p.length)
    (hp0 : p[0] ∈ S) (hplast : p[p.length - 1] ∈ T)
    (hmin : ∀ q : List (Fin N), IsWalkIn G V q → ∀ (hq : 1 ≤ q.length),
      q[0] ∈ S → q[q.length - 1] ∈ T → p.length ≤ q.length) :
    p.Nodup ∧
    (∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length), i + 2 ≤ j → ¬ G.Adj p[i] p[j]) ∧
    (∀ (i : ℕ) (hi : i < p.length), 0 < i → p[i] ∉ S) ∧
    (∀ (i : ℕ) (hi : i < p.length), i + 1 < p.length → p[i] ∉ T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Nodup
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    by_contra hne
    have hlt_or : i < j ∨ j < i := by
      have : i ≠ j := fun h => hne (Fin.ext h)
      omega
    suffices ∀ a b : ℕ, (ha : a < p.length) → (hb : b < p.length) → a < b → p[a] ≠ p[b] by
      rcases hlt_or with h | h
      · exact this i j hi hj h heq
      · exact this j i hj hi h heq.symm
    intro a b ha hb hab heq'
    let q := p.take (a + 1) ++ p.drop (b + 1)
    have hq_walk : IsWalkIn G V q := by
      refine isWalkIn_append (isWalkIn_take hp (a + 1)) (isWalkIn_drop hp (b + 1)) ?_
      intro h1 h2
      rw [List.length_take] at h1
      rw [List.length_drop] at h2
      rw [List.getElem_take, List.getElem_drop]
      have hL : p[(p.take (a + 1)).length - 1]'(by rw [List.length_take]; omega) = p[b]'hb := by
        rw [← heq']; congr 1; rw [List.length_take]; omega
      have hR : p[b + 1 + 0]'(by omega) = p[b + 1]'(by omega) := by congr 1
      rw [hL, hR]
      exact hp.2 b (by omega)
    have hq_len : q.length = a + 1 + (p.length - (b + 1)) := by
      simp [q, List.length_take, List.length_drop]; omega
    have hq1 : 1 ≤ q.length := by omega
    have hq0 : q[0] ∈ S := by
      simp only [q]
      rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      exact hp0
    have hqlast : q[q.length - 1] ∈ T := by
      by_cases hbend : b + 1 = p.length
      · have hdrop_nil : p.drop (b + 1) = [] := by simp [hbend]
        have hidx : q[q.length - 1]'(by omega) = p[p.length - 1]'(by omega) := by
          have hb_eq : p[b]'hb = p[p.length - 1]'(by omega) := by congr 1; omega
          rw [← hb_eq, ← heq']
          simp only [q, hdrop_nil, List.append_nil, List.getElem_take]
          congr 1; rw [List.length_take]; omega
        rw [hidx]; exact hplast
      · have hidx : q[q.length - 1]'(by omega) = p[p.length - 1]'(by omega) := by
          simp only [q]
          rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          congr 1; simp [List.length_take] at hq_len ⊢; omega
        rw [hidx]; exact hplast
    have hle := hmin q hq_walk hq1 hq0 hqlast
    omega
  · -- Chordless
    intro i j hi hj hij hadj
    let q := p.take (i + 1) ++ p.drop j
    have hq_walk : IsWalkIn G V q := by
      refine isWalkIn_append (isWalkIn_take hp (i + 1)) (isWalkIn_drop hp j) ?_
      intro h1 h2
      rw [List.length_take] at h1
      rw [List.length_drop] at h2
      rw [List.getElem_take, List.getElem_drop]
      have hL : p[(p.take (i + 1)).length - 1]'(by rw [List.length_take]; omega) = p[i]'hi := by
        congr 1; rw [List.length_take]; omega
      have hR : p[j + 0]'(by omega) = p[j]'hj := by congr 1
      rw [hL, hR]; exact hadj
    have hq_len : q.length = i + 1 + (p.length - j) := by
      simp [q, List.length_take, List.length_drop]; omega
    have hq1 : 1 ≤ q.length := by omega
    have hq0 : q[0] ∈ S := by
      simp only [q]
      rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      exact hp0
    have hqlast : q[q.length - 1] ∈ T := by
      have hidx : q[q.length - 1]'(by omega) = p[p.length - 1]'(by omega) := by
        simp only [q]
        rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp [List.length_take] at hq_len ⊢; omega
      rw [hidx]; exact hplast
    have hle := hmin q hq_walk hq1 hq0 hqlast
    omega
  · -- Interior avoids S
    intro i hi hi0 hiS
    let q := p.drop i
    have hq_walk : IsWalkIn G V q := isWalkIn_drop hp i
    have hq_len : q.length = p.length - i := List.length_drop
    have hq1 : 1 ≤ q.length := by omega
    have hq0 : q[0] ∈ S := by simpa [q] using hiS
    have hqlast : q[q.length - 1] ∈ T := by
      have hidx : q[q.length - 1]'(by omega) = p[p.length - 1]'(by omega) := by
        simp only [q, List.getElem_drop]; congr 1; rw [List.length_drop]; omega
      rw [hidx]; exact hplast
    have hle := hmin q hq_walk hq1 hq0 hqlast
    omega
  · -- Interior avoids T
    intro i hi hilt hiT
    let q := p.take (i + 1)
    have hq_walk : IsWalkIn G V q := isWalkIn_take hp (i + 1)
    have hq_len : q.length = i + 1 := by simp [q, List.length_take]; omega
    have hq1 : 1 ≤ q.length := by omega
    have hq0 : q[0] ∈ S := by simp only [q, List.getElem_take]; exact hp0
    have hqlast : q[q.length - 1] ∈ T := by
      have hidx : q[q.length - 1]'(by omega) = p[i]'hi := by
        simp only [q, List.getElem_take]; congr 1; rw [List.length_take]; omega
      rw [hidx]; exact hiT
    have hle := hmin q hq_walk hq1 hq0 hqlast
    omega

/-- Next BFS layer in `G[V]` from `frontier` excluding `visited`. -/
def nextBfsLayer (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V visited frontier : Finset (Fin N)) : Finset (Fin N) :=
  V.filter (fun y => y ∉ visited ∧ ∃ x ∈ frontier, G.Adj x y)

/-- Layer-by-layer BFS returning reverse list of layers `[L_k, ..., L_0]` on first hit of `T`. -/
def bfsLayersLoop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V T : Finset (Fin N)) :
    ℕ → Finset (Fin N) → Finset (Fin N) → List (Finset (Fin N)) → Option (List (Finset (Fin N)))
  | 0, _, _, _ => none
  | fuel + 1, visited, frontier, acc =>
    if (frontier ∩ T).Nonempty then
      some (frontier :: acc)
    else
      let nxt := nextBfsLayer G V visited frontier
      if nxt = ∅ then none
      else bfsLayersLoop G V T fuel (visited ∪ nxt) nxt (frontier :: acc)

/-- Backtrack from `t` through reverse BFS layers `[L_k, ..., L_0]` to obtain a reversed walk. -/
def backtrackBfsLayers (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    List (Finset (Fin N)) → Fin N → List (Fin N)
  | [], t => [t]
  | [_], t => [t]
  | _ :: prev :: rest, t =>
    match (prev.filter (fun x => G.Adj x t)).sort (· ≤ ·) with
    | [] => [t]
    | x :: _ => t :: backtrackBfsLayers G (prev :: rest) x

/-- Computable BFS shortest path from `S` to `T` inside `G[V]`. -/
def bfsShortestPath (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S T : Finset (Fin N)) : Option (List (Fin N)) :=
  let L0 := S ∩ V
  match bfsLayersLoop G V T (V.card + 1) L0 L0 [] with
  | none => none
  | some layers =>
    match layers with
    | [] => none
    | Lk :: _ =>
      match (Lk ∩ T).sort (· ≤ ·) with
      | [] => none
      | t :: _ => some (backtrackBfsLayers G layers t).reverse

/-- Inductive invariant for a valid reverse list of BFS layers `[L_k, ..., L_0]`. -/
def ValidBfsLayers (G : SimpleGraph (Fin N)) (V S : Finset (Fin N)) :
    List (Finset (Fin N)) → Prop
  | [] => False
  | [L0] => L0 = S ∩ V
  | L :: prev :: rest =>
    L ⊆ V ∧ (∀ y ∈ L, ∃ x ∈ prev, G.Adj x y) ∧ ValidBfsLayers G V S (prev :: rest)

lemma backtrackBfsLayers_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S : Finset (Fin N)) :
    ∀ (layers : List (Finset (Fin N))) (t : Fin N),
      ValidBfsLayers G V S layers →
      (match layers with | [] => False | L :: _ => t ∈ L) →
      let revp := backtrackBfsLayers G layers t
      IsWalkIn G V revp.reverse ∧
      revp.length = layers.length ∧
      ∃ (hlen : 1 ≤ revp.reverse.length),
        revp.reverse[0] ∈ S ∧
        revp.reverse[revp.reverse.length - 1] = t := by
  intro layers
  induction layers with
  | nil => intro _ h; exact False.elim h
  | cons L rest ih =>
    cases rest with
    | nil =>
      intro t hval ht
      simp only [ValidBfsLayers] at hval
      subst hval
      have htS : t ∈ S := (Finset.mem_inter.mp ht).1
      have htV : t ∈ V := (Finset.mem_inter.mp ht).2
      refine ⟨⟨fun x hx => by simp [backtrackBfsLayers] at hx; subst hx; exact htV,
        fun i hi => by simp [backtrackBfsLayers] at hi⟩, by simp [backtrackBfsLayers],
        by simp [backtrackBfsLayers], by simpa [backtrackBfsLayers] using htS,
        by simp [backtrackBfsLayers]⟩
    | cons prev tl =>
      intro t hval ht
      obtain ⟨hLV, hstep, hval_rest⟩ := hval
      have htV : t ∈ V := hLV ht
      obtain ⟨x₀, hx₀prev, hx₀adj⟩ := hstep t ht
      have hne_s : (prev.filter (fun x => G.Adj x t)).sort (· ≤ ·) ≠ [] := by
        intro hnil
        have hmem0 : x₀ ∈ prev.filter (fun x => G.Adj x t) := Finset.mem_filter.mpr ⟨hx₀prev, hx₀adj⟩
        have hmem := (Finset.mem_sort (· ≤ ·)).mpr hmem0
        rw [hnil] at hmem; simp at hmem
      obtain ⟨x, xs, hs⟩ := List.exists_cons_of_ne_nil hne_s
      have hbt_eq : backtrackBfsLayers G (L :: prev :: tl) t = t :: backtrackBfsLayers G (prev :: tl) x := by
        simp only [backtrackBfsLayers, hs]
      have hxmem : x ∈ prev.filter (fun z => G.Adj z t) :=
        (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
      have ⟨hxprev, hxadj⟩ := Finset.mem_filter.mp hxmem
      have hrec := ih x hval_rest hxprev
      obtain ⟨hwalk_sub, hlen_sub, hlen1, hstart, hend⟩ := hrec
      set sub := backtrackBfsLayers G (prev :: tl) x
      have hrev_eq : (t :: sub).reverse = sub.reverse ++ [t] := List.reverse_cons
      simp only [hbt_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hrev_eq]
        refine isWalkIn_append hwalk_sub
          ⟨fun w hw => by rw [List.mem_singleton.mp hw]; exact htV, fun i hi => by simp at hi⟩ ?_
        intro _ _
        have hend' : sub.reverse[sub.reverse.length - 1]'(by omega) = x := hend
        simp only [hend', List.getElem_singleton]
        exact hxadj
      · simp [sub, hlen_sub]
      · simp [hrev_eq]
      · simp only [hrev_eq]
        rw [List.getElem_append_left (by omega)]
        exact hstart
      · simp [hrev_eq]

lemma bfsLayersLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S T : Finset (Fin N)) :
    ∀ (fuel : ℕ) (visited frontier : Finset (Fin N)) (acc : List (Finset (Fin N))),
      V.card - visited.card + 1 ≤ fuel →
      frontier ⊆ visited →
      visited ⊆ V →
      S ∩ V ⊆ visited →
      ValidBfsLayers G V S (frontier :: acc) →
      Disjoint (visited \ frontier) T →
      (∀ x ∈ visited \ frontier, ∀ y ∈ V, G.Adj x y → y ∈ visited) →
      (∀ q : List (Fin N), IsWalkIn G V q → ∀ (hq : 1 ≤ q.length), q[0] ∈ S →
        (q.length ≤ acc.length → q[q.length - 1] ∈ visited \ frontier) ∧
        (q.length = acc.length + 1 → q[q.length - 1] ∈ visited)) →
      match bfsLayersLoop G V T fuel visited frontier acc with
      | some layers =>
        ∃ Lk rest, layers = Lk :: rest ∧
          ValidBfsLayers G V S layers ∧
          (Lk ∩ T).Nonempty ∧
          ∀ q : List (Fin N), IsWalkIn G V q → ∀ (hq : 1 ≤ q.length),
            q[0] ∈ S → q[q.length - 1] ∈ T → layers.length ≤ q.length
      | none =>
        ∀ s ∈ S ∩ V, ∀ t ∈ T, ¬ ReachIn G V s t := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ hfuel; omega
  | succ fuel ih =>
    intro visited frontier acc hfuel hfv hvV hSV hvalid hdisj hclosed hreach
    dsimp only [bfsLayersLoop]
    split_ifs with hhit hnext
    · refine ⟨frontier, acc, rfl, hvalid, hhit, ?_⟩
      intro q hq hq1 hq0 hqlast
      by_contra hlt
      have hle : q.length ≤ acc.length := by simp at hlt; omega
      have hmem := (hreach q hq hq1 hq0).1 hle
      exact Finset.disjoint_left.mp hdisj hmem hqlast
    · -- `nxt = ∅`: `visited` is closed in `V` and disjoint from `T`
      have hdisj_all : Disjoint visited T := by
        rw [Finset.disjoint_left]
        intro x hx hxT
        by_cases hxf : x ∈ frontier
        · exact hhit ⟨x, Finset.mem_inter.mpr ⟨hxf, hxT⟩⟩
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hx, hxf⟩) hxT
      have hclosed_all : ∀ x ∈ visited, ∀ y ∈ V, G.Adj x y → y ∈ visited := by
        intro x hx y hy hxy
        by_cases hxf : x ∈ frontier
        · by_contra hy_not
          have hynxt : y ∈ nextBfsLayer G V visited frontier :=
            Finset.mem_filter.mpr ⟨hy, hy_not, x, hxf, hxy⟩
          rw [hnext] at hynxt; simp at hynxt
        · exact hclosed x (Finset.mem_sdiff.mpr ⟨hx, hxf⟩) y hy hxy
      intro s hs t ht hrt
      have hmem_vis : ∀ {a b}, ReachIn G V a b → a ∈ visited → b ∈ visited := by
        intro a b hab
        induction hab with
        | refl _ => exact id
        | step _ hz hadj ih2 => intro ha; exact hclosed_all _ (ih2 ha) _ hz hadj
      exact Finset.disjoint_left.mp hdisj_all (hmem_vis hrt (hSV hs)) ht
    · -- Recurse on `nxt`
      set nxt := nextBfsLayer G V visited frontier
      have hnxt_sub_V : nxt ⊆ V := fun y hy => (Finset.mem_filter.mp hy).1
      have hnxt_disj_vis : Disjoint nxt visited := by
        rw [Finset.disjoint_left]
        intro y hy hyvis
        exact (Finset.mem_filter.mp hy).2.1 hyvis
      have hnxt_ne : nxt.Nonempty := Finset.nonempty_iff_ne_empty.mpr hnext
      have hvis'_card : (visited ∪ nxt).card = visited.card + nxt.card :=
        Finset.card_union_of_disjoint hnxt_disj_vis.symm
      have hnxt_pos : 1 ≤ nxt.card := Finset.card_pos.mpr hnxt_ne
      have hsdiff_eq : (visited ∪ nxt) \ nxt = visited := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact h
          · exact absurd h hn
        · intro hx
          exact ⟨Or.inl hx, fun hn => Finset.disjoint_left.mp hnxt_disj_vis hn hx⟩
      have hdisj_vis : Disjoint visited T := by
        rw [Finset.disjoint_left]
        intro x hx hxT
        by_cases hxf : x ∈ frontier
        · exact hhit ⟨x, Finset.mem_inter.mpr ⟨hxf, hxT⟩⟩
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hx, hxf⟩) hxT
      have hclosed_vis : ∀ x ∈ visited, ∀ y ∈ V, G.Adj x y → y ∈ visited ∪ nxt := by
        intro x hx y hy hxy
        by_cases hxf : x ∈ frontier
        · by_cases hyvis : y ∈ visited
          · exact Finset.mem_union_left _ hyvis
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hyvis, x, hxf, hxy⟩)
        · exact Finset.mem_union_left _ (hclosed x (Finset.mem_sdiff.mpr ⟨hx, hxf⟩) y hy hxy)
      have hvu_le : (visited ∪ nxt).card ≤ V.card := Finset.card_le_card (Finset.union_subset hvV hnxt_sub_V)
      refine ih (visited ∪ nxt) nxt (frontier :: acc)
        (by omega)
        Finset.subset_union_right
        (Finset.union_subset hvV hnxt_sub_V)
        (Subset.trans hSV Finset.subset_union_left)
        ⟨hnxt_sub_V, fun y hy => (Finset.mem_filter.mp hy).2.2, hvalid⟩
        (by rw [hsdiff_eq]; exact hdisj_vis)
        (by rw [hsdiff_eq]; exact hclosed_vis)
        ?_
      intro q hq hq1 hq0
      constructor
      · intro hle
        rw [hsdiff_eq]
        simp only [List.length_cons] at hle
        by_cases hlt : q.length ≤ acc.length
        · exact Finset.sdiff_subset ((hreach q hq hq1 hq0).1 hlt)
        · exact (hreach q hq hq1 hq0).2 (by omega)
      · intro heq
        simp only [List.length_cons] at heq
        let q' := q.take (acc.length + 1)
        have hq'_walk : IsWalkIn G V q' := isWalkIn_take hq (acc.length + 1)
        have hq'_len : q'.length = acc.length + 1 := by simp [q', List.length_take]; omega
        have hq'_0 : q'[0] ∈ S := by simp only [q', List.getElem_take]; exact hq0
        have hprev_mem : q'[q'.length - 1] ∈ visited := (hreach q' hq'_walk (by omega) hq'_0).2 hq'_len
        have hprev_eq : q'[q'.length - 1] = q[acc.length] := by
          simp only [q', List.getElem_take]; congr 1; rw [List.length_take]; omega
        rw [hprev_eq] at hprev_mem
        have hlast_V : q[q.length - 1] ∈ V := hq.1 _ (List.getElem_mem (by omega))
        have hadj : G.Adj q[acc.length] q[q.length - 1] := by
          have h1 := hq.2 acc.length (by omega)
          have hidx : acc.length + 1 = q.length - 1 := by omega
          simpa [hidx] using h1
        exact hclosed_vis _ hprev_mem _ hlast_V hadj

/-- Full soundness and completeness specification of `bfsShortestPath`. -/
lemma bfsShortestPath_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V S T : Finset (Fin N)) :
    match bfsShortestPath G V S T with
    | some p => IsShortestPathIn G V S T p
    | none => ∀ s ∈ S ∩ V, ∀ t ∈ T, ¬ ReachIn G V s t := by
  unfold bfsShortestPath
  set L0 := S ∩ V
  have hloop := bfsLayersLoop_spec G V S T (V.card + 1) L0 L0 []
    (by omega) Subset.rfl Finset.inter_subset_right Subset.rfl
    (by simp [ValidBfsLayers, L0])
    (by simp)
    (by simp)
    (fun q hq hq1 hq0 => ⟨fun hle => by simp only [List.length_nil] at hle; omega, fun heq => by
      simp only [List.length_nil, Nat.zero_add] at heq
      have h0 : q.length - 1 = 0 := by omega
      have hqeq : q[q.length - 1]'(by omega) = q[0]'(by omega) := by congr 1
      rw [hqeq]
      exact Finset.mem_inter.mpr ⟨hq0, hq.1 q[0] (List.getElem_mem (by omega))⟩⟩)
  dsimp only
  cases hres : bfsLayersLoop G V T (V.card + 1) L0 L0 [] with
  | none =>
    rw [hres] at hloop
    exact hloop
  | some layers =>
    rw [hres] at hloop
    obtain ⟨Lk, rest, rfl, hval, hhit, hmin⟩ := hloop
    dsimp only
    cases hs : (Lk ∩ T).sort (· ≤ ·) with
    | nil =>
      exfalso
      obtain ⟨t, ht⟩ := hhit
      have hmem := (Finset.mem_sort (· ≤ ·)).mpr ht
      rw [hs] at hmem; simp at hmem
    | cons t _ =>
      have htmem : t ∈ Lk ∩ T :=
        (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
      have ⟨htLk, htT⟩ := Finset.mem_inter.mp htmem
      have hbt := backtrackBfsLayers_spec G V S (Lk :: rest) t hval htLk
      obtain ⟨hwalk, hlen_eq, hlen1, hstart, hend⟩ := hbt
      set p := (backtrackBfsLayers G (Lk :: rest) t).reverse
      have hplen : p.length = (Lk :: rest).length := by simp [p, hlen_eq]
      have hmin_p : ∀ q : List (Fin N), IsWalkIn G V q → ∀ (hq : 1 ≤ q.length),
          q[0] ∈ S → q[q.length - 1] ∈ T → p.length ≤ q.length := by
        intro q hq hq1 hq0 hqlast
        rw [hplen]
        exact hmin q hq hq1 hq0 hqlast
      have hnodup := (shortest_walk_properties hwalk hlen1 hstart (by rw [hend]; exact htT) hmin_p).1
      exact ⟨⟨hnodup, hwalk⟩, hlen1, hstart, by rw [hend]; exact htT, hmin_p⟩

/-! ### 2. Lemma 7.1 (`lem:circuit`): Designated Even Cycle in a `K_{r+1}`-Free `r`-Regular Component -/

/-- Rotate a list `cyc` left by `k` positions. -/
def cycRot (cyc : List (Fin N)) (k : ℕ) : List (Fin N) :=
  cyc.drop k ++ cyc.take k

lemma cycRot_length (cyc : List (Fin N)) (k : ℕ) :
    (cycRot cyc k).length = cyc.length := by
  unfold cycRot
  rw [List.length_append, List.length_drop, List.length_take]
  omega

lemma cycRot_getElem (cyc : List (Fin N)) {k : ℕ} (hk : k < cyc.length)
    {i : ℕ} (hi : i < cyc.length) :
    (cycRot cyc k)[i]'(by rw [cycRot_length]; exact hi) = cyc[(k + i) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases h1 : i < cyc.length - k
  · have hL : (cycRot cyc k)[i]'(by rw [cycRot_length]; exact hi) = cyc[k + i]'(by omega) := by
      simp only [cycRot, List.getElem_append_left (by rw [List.length_drop]; exact h1), List.getElem_drop]
    rw [hL]; congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hL : (cycRot cyc k)[i]'(by rw [cycRot_length]; exact hi) = cyc[i - (cyc.length - k)]'(by omega) := by
      have hle : (cyc.drop k).length ≤ i := by rw [List.length_drop]; omega
      simp only [cycRot, List.getElem_append_right hle, List.getElem_take]
      congr 1; rw [List.length_drop]
    rw [hL]; congr 1
    have hsub : k + i = (i - (cyc.length - k)) + cyc.length := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma mem_cycRot_iff (cyc : List (Fin N)) (k : ℕ) (x : Fin N) :
    x ∈ cycRot cyc k ↔ x ∈ cyc := by
  unfold cycRot
  constructor
  · intro hx
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro hx
    have hsplit := List.take_append_drop k cyc
    rw [← hsplit] at hx
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h

lemma isCycleIn_cycRot {G : SimpleGraph (Fin N)} {V : Finset (Fin N)} {cyc : List (Fin N)}
    (hcyc : IsCycleIn G V cyc) {k : ℕ} (hk : k < cyc.length) :
    IsCycleIn G V (cycRot cyc k) := by
  obtain ⟨h3, hnodup, hsub, hadj⟩ := hcyc
  refine ⟨by rw [cycRot_length]; exact h3, ?_, fun x hx => hsub x ((mem_cycRot_iff cyc k x).mp hx), ?_⟩
  · -- Nodup via injective getElem
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    rw [cycRot_length] at hi hj
    dsimp only at heq
    rw [cycRot_getElem cyc hk hi, cycRot_getElem cyc hk hj] at heq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hmod : (k + i) % cyc.length = (k + j) % cyc.length := by
      have hfin := hinj (a₁ := ⟨(k + i) % cyc.length, Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨(k + j) % cyc.length, Nat.mod_lt _ (by omega)⟩) heq
      exact congrArg Fin.val hfin
    apply Fin.ext; dsimp only
    by_cases hki : k + i < cyc.length <;> by_cases hkj : k + j < cyc.length
    · rw [Nat.mod_eq_of_lt hki, Nat.mod_eq_of_lt hkj] at hmod; omega
    · rw [Nat.mod_eq_of_lt hki] at hmod
      have : (k + j) % cyc.length = k + j - cyc.length := by
        have hsub : k + j = (k + j - cyc.length) + cyc.length := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt hkj] at hmod
      have : (k + i) % cyc.length = k + i - cyc.length := by
        have hsub : k + i = (k + i - cyc.length) + cyc.length := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hi' : (k + i) % cyc.length = k + i - cyc.length := by
        have hsub : k + i = (k + i - cyc.length) + cyc.length := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hj' : (k + j) % cyc.length = k + j - cyc.length := by
        have hsub : k + j = (k + j - cyc.length) + cyc.length := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · intro i hi
    rw [cycRot_length] at hi
    rw [cycRot_getElem cyc hk hi]
    have hmod_lt : (i + 1) % (cycRot cyc k).length < cyc.length := by
      rw [cycRot_length]; exact Nat.mod_lt _ (by omega)
    rw [cycRot_getElem cyc hk hmod_lt]
    have hidx : (k + (i + 1) % (cycRot cyc k).length) % cyc.length =
        ((k + i) % cyc.length + 1) % cyc.length := by
      rw [cycRot_length]
      have h1 : (k + (i + 1) % cyc.length) % cyc.length = (k + (i + 1)) % cyc.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : ((k + i) % cyc.length + 1) % cyc.length = (k + i + 1) % cyc.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, h2, Nat.add_assoc]
    simpa [hidx] using hadj ((k + i) % cyc.length) (Nat.mod_lt _ (by omega))

/-- Select the `(v, J)` pair minimizing `J.card` among `v ∈ C` and components `J` of `C.erase v`. -/
def minBranchBlock (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : Finset (Fin N)) : Finset (Fin N) × Finset (Fin N) :=
  let cands : List (Fin N × Finset (Fin N)) :=
    (C.sort (· ≤ ·)).flatMap (fun v => (componentsOf G (C.erase v)).map (fun J => (v, J)))
  match cands with
  | [] => (C, ∅)
  | (v0, J0) :: rest =>
    let best := rest.foldl (fun acc cur => if cur.2.card < acc.2.card then cur else acc) (v0, J0)
    (insert best.1 best.2, best.2)

lemma foldl_min_card_spec {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : α),
      let best := l.foldl (fun acc cur => if f cur < f acc then cur else acc) init
      (best = init ∨ best ∈ l) ∧ f best ≤ f init ∧ ∀ x ∈ l, f best ≤ f x := by
  intro l
  induction l with
  | nil => intro init; exact ⟨Or.inl rfl, le_rfl, fun _ h => by simp at h⟩
  | cons a tl ih =>
    intro init
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hmem, hle_a, hall⟩ := ih a
      refine ⟨?_, by omega, ?_⟩
      · rcases hmem with h | hm
        · rw [h]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem a hm)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hle_a
        · exact hall x hx'
    · obtain ⟨hmem, hle_i, hall⟩ := ih init
      refine ⟨?_, hle_i, ?_⟩
      · rcases hmem with h | hm
        · rw [h]; exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hm)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hall x hx'

/-- Exact properties of the minimal 2-connected block `B = insert v J` from `minBranchBlock`. -/
lemma minBranchBlock_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r) (hCne : C.Nonempty)
    (_hCconn : ∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y)
    (hCreg : ∀ x ∈ C, degIn G C x = r) :
    let (B, J) := minBranchBlock G C
    B ⊆ C ∧ J ⊆ B ∧ J.Nonempty ∧
    (∀ x ∈ J, degIn G B x = r) ∧
    (∀ w ∈ B, ∀ x ∈ B.erase w, ∀ y ∈ B.erase w, ReachIn G (B.erase w) x y) ∧
    r + 1 ≤ B.card := by
  obtain ⟨u₀, hu₀⟩ := hCne
  have hCcard : r + 1 ≤ C.card := by
    have hsub : insert u₀ (nbrsIn G C u₀) ⊆ C := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu₀
      · exact ((mem_nbrsIn G).mp hx').1
    have hnot : u₀ ∉ nbrsIn G C u₀ := fun hm => G.loopless.irrefl u₀ ((mem_nbrsIn G).mp hm).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hle
    have hdeg := hCreg u₀ hu₀; unfold degIn at hdeg; omega
  unfold minBranchBlock
  set cands := (C.sort (· ≤ ·)).flatMap (fun v => (componentsOf G (C.erase v)).map (fun J => (v, J)))
  have hcands_mem : ∀ v J, (v, J) ∈ cands ↔ v ∈ C ∧ J ∈ componentsOf G (C.erase v) := by
    intro v J
    simp only [cands, List.mem_flatMap, List.mem_map, Finset.mem_sort]
    constructor
    · rintro ⟨v', hv', J', hJ', heq⟩
      cases heq; exact ⟨hv', hJ'⟩
    · rintro ⟨hv, hJ⟩
      exact ⟨v, hv, J, hJ, rfl⟩
  have hcands_ne : cands ≠ [] := by
    have hne_er : (C.erase u₀).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₀]; omega)
    obtain ⟨w, hw⟩ := hne_er
    have hcov := (componentsOf_spec G (C.erase u₀)).2.2
    have hmem_ex : ∃ J ∈ componentsOf G (C.erase u₀), w ∈ J := by
      rw [← hcov] at hw
      clear hcov
      generalize componentsOf G (C.erase u₀) = cs at hw ⊢
      induction cs with
      | nil => simp at hw
      | cons D tl ih =>
        simp only [List.foldr_cons, Finset.mem_union] at hw
        rcases hw with h | h
        · exact ⟨D, List.mem_cons_self, h⟩
        · obtain ⟨J, hJ, hwJ⟩ := ih h; exact ⟨J, List.mem_cons_of_mem D hJ, hwJ⟩
    obtain ⟨J, hJ, _⟩ := hmem_ex
    intro hnil
    have hm := (hcands_mem u₀ J).mpr ⟨hu₀, hJ⟩
    rw [hnil] at hm; simp at hm
  cases hc : cands with
  | nil => exact absurd hc hcands_ne
  | cons p0 rest =>
    obtain ⟨v0, J0⟩ := p0
    dsimp only
    set best := rest.foldl (fun acc cur => if cur.2.card < acc.2.card then cur else acc) (v0, J0)
    have hfold : (best = (v0, J0) ∨ best ∈ rest) ∧ best.2.card ≤ J0.card ∧ ∀ x ∈ rest, best.2.card ≤ x.2.card :=
      foldl_min_card_spec (fun p : Fin N × Finset (Fin N) => p.2.card) rest (v0, J0)
    have hbest_in : best ∈ cands := by
      rw [hc]
      rcases hfold.1 with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    have hbest_min : ∀ v ∈ C, ∀ J' ∈ componentsOf G (C.erase v), best.2.card ≤ J'.card := by
      intro v hv J' hJ'
      have hmem : (v, J') ∈ cands := (hcands_mem v J').mpr ⟨hv, hJ'⟩
      rw [hc] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · have hJeq : J' = J0 := congrArg Prod.snd h
        rw [hJeq]; exact hfold.2.1
      · exact hfold.2.2 (v, J') h
    obtain ⟨hvC, hJcomp⟩ := (hcands_mem best.1 best.2).mp hbest_in
    obtain ⟨hJsub, hJne, hJclosed, hJconn⟩ := (componentsOf_spec G (C.erase best.1)).1 best.2 hJcomp
    set v := best.1
    set J := best.2
    set B := insert v J
    have hBC : B ⊆ C := Finset.insert_subset hvC (Subset.trans hJsub (Finset.erase_subset v C))
    have hJB : J ⊆ B := Finset.subset_insert v J
    have hvnotJ : v ∉ J := fun hvJ => (Finset.mem_erase.mp (hJsub hvJ)).1 rfl
    have hdegJ : ∀ x ∈ J, degIn G B x = r := by
      intro x hx
      have hnbr : nbrsIn G B x = nbrsIn G C x := by
        ext y
        rw [mem_nbrsIn, mem_nbrsIn]
        constructor
        · rintro ⟨hyB, hxy⟩; exact ⟨hBC hyB, hxy⟩
        · rintro ⟨hyC, hxy⟩
          refine ⟨?_, hxy⟩
          by_cases hyv : y = v
          · rw [hyv]; exact Finset.mem_insert_self v J
          · exact Finset.mem_insert_of_mem (hJclosed x hx y (Finset.mem_erase.mpr ⟨hyv, hyC⟩) hxy)
      unfold degIn; rw [hnbr]; exact hCreg x (hBC (hJB hx))
    have hBcard : r + 1 ≤ B.card := by
      obtain ⟨x₀, hx₀⟩ := hJne
      have hsub : insert x₀ (nbrsIn G B x₀) ⊆ B := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hJB hx₀
        · exact ((mem_nbrsIn G).mp hy').1
      have hnot : x₀ ∉ nbrsIn G B x₀ := fun hm => G.loopless.irrefl x₀ ((mem_nbrsIn G).mp hm).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hle
      have hd := hdegJ x₀ hx₀; unfold degIn at hd; omega
    have h2conn : ∀ w ∈ B, ∀ x ∈ B.erase w, ∀ y ∈ B.erase w, ReachIn G (B.erase w) x y := by
      intro w hw
      by_cases hwv : w = v
      · rw [hwv]
        have hBer : B.erase v = J := Finset.erase_insert hvnotJ
        rw [hBer]
        exact hJconn
      · have hwJ : w ∈ J := by
          rcases Finset.mem_insert.mp hw with h | h
          · exact absurd h hwv
          · exact h
        -- Show every `x ∈ B.erase w` reaches `v` in `B.erase w`!
        have hvBer : v ∈ B.erase w := Finset.mem_erase.mpr ⟨Ne.symm hwv, Finset.mem_insert_self v J⟩
        have hreach_v : ∀ x ∈ B.erase w, ReachIn G (B.erase w) x v := by
          intro x hx
          by_contra hnot
          -- Component `K = compOf G (B.erase w) x` does not contain `v`, hence `K ⊆ J.erase w`,
          -- and `K` is a component of `C.erase w` of strictly smaller size than `J`!
          set K := compOf G (B.erase w) x
          have hKsub : K ⊆ B.erase w := compOf_subset G (B.erase w) x
          have hxK : x ∈ K := compOf_self_mem G hx
          have hvnotK : v ∉ K := fun hvK => hnot ((mem_compOf_iff G hx v).mp hvK)
          have hKsubJ : K ⊆ J.erase w := by
            intro z hz
            have hzBer := hKsub hz
            have ⟨hzw, hzB⟩ := Finset.mem_erase.mp hzBer
            rcases Finset.mem_insert.mp hzB with rfl | hzJ
            · exact absurd hz hvnotK
            · exact Finset.mem_erase.mpr ⟨hzw, hzJ⟩
          have hKlt : K.card < J.card := by
            have hle := Finset.card_le_card hKsubJ
            rw [Finset.card_erase_of_mem hwJ] at hle
            have : 1 ≤ J.card := Finset.card_pos.mpr hJne
            omega
          -- Every `C.erase w`-neighbor of `K` lies in `B.erase w`, hence in `K`!
          have hKclosedC : ∀ z ∈ K, ∀ y ∈ C.erase w, G.Adj z y → y ∈ K := by
            intro z hz y hy hzy
            have hzJ : z ∈ J := (Finset.mem_erase.mp (hKsubJ hz)).2
            have ⟨hyw, hyC⟩ := Finset.mem_erase.mp hy
            have hyB : y ∈ B := by
              by_cases hyv : y = v
              · rw [hyv]; exact Finset.mem_insert_self v J
              · exact Finset.mem_insert_of_mem (hJclosed z hzJ y (Finset.mem_erase.mpr ⟨hyv, hyC⟩) hzy)
            exact compOf_closed G hx z hz y (Finset.mem_erase.mpr ⟨hyw, hyB⟩) hzy
          -- Pick the component `J'` of `C.erase w` containing `x`!
          have hxCer : x ∈ C.erase w := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hBC (Finset.mem_erase.mp hx).2⟩
          have hcov := (componentsOf_spec G (C.erase w)).2.2
          have hex : ∃ J' ∈ componentsOf G (C.erase w), x ∈ J' := by
            rw [← hcov] at hxCer
            clear hcov
            generalize componentsOf G (C.erase w) = cs at hxCer ⊢
            induction cs with
            | nil => simp at hxCer
            | cons D tl ih =>
              simp only [List.foldr_cons, Finset.mem_union] at hxCer
              rcases hxCer with h | h
              · exact ⟨D, List.mem_cons_self, h⟩
              · obtain ⟨J', hJ', hxJ'⟩ := ih h; exact ⟨J', List.mem_cons_of_mem D hJ', hxJ'⟩
          obtain ⟨J', hJ'mem, hxJ'⟩ := hex
          obtain ⟨hJ'sub, _, _, hJ'conn⟩ := (componentsOf_spec G (C.erase w)).1 J' hJ'mem
          have hJ'subK : J' ⊆ K := by
            have hlift : ∀ {a b}, ReachIn G J' a b → ReachIn G (C.erase w) a b := by
              intro a b hab
              induction hab with
              | refl h => exact ReachIn.refl (hJ'sub h)
              | step _ hu hadj ih2 => exact ReachIn.step ih2 (hJ'sub hu) hadj
            have hclose : ∀ {a b}, ReachIn G (C.erase w) a b → a ∈ K → b ∈ K := by
              intro a b hab
              induction hab with
              | refl _ => exact id
              | step _ hu hadj ih2 => intro ha; exact hKclosedC _ (ih2 ha) _ hu hadj
            intro z hz
            exact hclose (hlift (hJ'conn x hxJ' z hz)) hxK
          have hcard_le : J'.card ≤ K.card := Finset.card_le_card hJ'subK
          have hmin_ge := hbest_min w (hBC hw) J' hJ'mem
          omega
        intro x hx y hy
        exact reachIn_trans (hreach_v x hx) (reachIn_symm (hreach_v y hy))
    exact ⟨hBC, hJB, hJne, hdegJ, h2conn, hBcard⟩

/-- Check if `B` contains a triangle; if so return one `(a, b, c)`. -/
def findTriangle (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (B : Finset (Fin N)) : Option (Fin N × Fin N × Fin N) :=
  let vs := B.sort (· ≤ ·)
  vs.findSome? (fun a =>
    vs.findSome? (fun b =>
      if G.Adj a b then
        vs.findSome? (fun c =>
          if G.Adj a c ∧ G.Adj b c then some (a, b, c) else none)
      else none))

lemma findTriangle_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (B : Finset (Fin N)) :
    match findTriangle G B with
    | some (a, b, c) => a ∈ B ∧ b ∈ B ∧ c ∈ B ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
    | none => ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  unfold findTriangle
  set vs := B.sort (· ≤ ·)
  cases h : vs.findSome? (fun a => vs.findSome? (fun b =>
      if G.Adj a b then vs.findSome? (fun c => if G.Adj a c ∧ G.Adj b c then some (a, b, c) else none)
      else none)) with
  | some t =>
    obtain ⟨a, ha, h1⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨b, hb, h2⟩ := List.exists_of_findSome?_eq_some h1
    split_ifs at h2 with hab
    obtain ⟨c, hc, h3⟩ := List.exists_of_findSome?_eq_some h2
    split_ifs at h3 with hbc
    cases h3
    exact ⟨(Finset.mem_sort (· ≤ ·)).mp ha, (Finset.mem_sort (· ≤ ·)).mp hb,
      (Finset.mem_sort (· ≤ ·)).mp hc, hab, hbc.1, hbc.2⟩
  | none =>
    intro a ha b hb c hc ⟨hab, hac, hbc⟩
    have ha' := (Finset.mem_sort (· ≤ ·)).mpr ha
    have hb' := (Finset.mem_sort (· ≤ ·)).mpr hb
    have hc' := (Finset.mem_sort (· ≤ ·)).mpr hc
    have h1 := List.findSome?_eq_none_iff.mp h a ha'
    have h2 := List.findSome?_eq_none_iff.mp h1 b hb'
    simp only [eq_true hab, ↓reduceIte] at h2
    have h3 := List.findSome?_eq_none_iff.mp h2 c hc'
    simp [hac, hbc] at h3

/-- Greedily extend a clique `K ⊆ B` to a maximal clique in `B`. -/
def extendMaxClique (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (B K : Finset (Fin N)) : Finset (Fin N) :=
  (B.sort (· ≤ ·)).foldl (fun acc x =>
    if x ∉ acc ∧ ∀ y ∈ acc, G.Adj x y then insert x acc else acc) K

lemma extendMaxClique_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {B K : Finset (Fin N)} (hKB : K ⊆ B) (hKcl : IsCliqueIn G K) :
    let M := extendMaxClique G B K
    K ⊆ M ∧ M ⊆ B ∧ IsCliqueIn G M ∧ ∀ u ∈ B \ M, ∃ z ∈ M, ¬ G.Adj u z := by
  unfold extendMaxClique
  suffices ∀ (l : List (Fin N)) (acc : Finset (Fin N)),
      (∀ x ∈ l, x ∈ B) → acc ⊆ B → IsCliqueIn G acc →
      let M := l.foldl (fun a x => if x ∉ a ∧ ∀ y ∈ a, G.Adj x y then insert x a else a) acc
      acc ⊆ M ∧ M ⊆ B ∧ IsCliqueIn G M ∧ ∀ u ∈ l, u ∉ M → ∃ z ∈ M, ¬ G.Adj u z by
    have h := this (B.sort (· ≤ ·)) K (fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx) hKB hKcl
    refine ⟨h.1, h.2.1, h.2.2.1, fun u hu => ?_⟩
    have ⟨huB, huM⟩ := Finset.mem_sdiff.mp hu
    exact h.2.2.2 u ((Finset.mem_sort (· ≤ ·)).mpr huB) huM
  intro l
  induction l with
  | nil =>
    intro acc _ haccB hcl
    exact ⟨Subset.rfl, haccB, hcl, fun _ h => by simp at h⟩
  | cons a tl ih =>
    intro acc hl haccB hcl
    have haB : a ∈ B := hl a List.mem_cons_self
    have htlB : ∀ x ∈ tl, x ∈ B := fun x hx => hl x (List.mem_cons_of_mem a hx)
    dsimp only [List.foldl_cons]
    split_ifs with hadd
    · have hcl' : IsCliqueIn G (insert a acc) := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact absurd rfl huv
        · exact hadd.2 v hv'
        · exact (hadd.2 u hu').symm
        · exact hcl u hu' v hv' huv
      have hrec := ih (insert a acc) htlB (Finset.insert_subset haB haccB) hcl'
      refine ⟨Subset.trans (Finset.subset_insert a acc) hrec.1, hrec.2.1, hrec.2.2.1, fun u hu huM => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact absurd (hrec.1 (Finset.mem_insert_self u acc)) huM
      · exact hrec.2.2.2 u hu' huM
    · have hrec := ih acc htlB haccB hcl
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun u hu huM => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · push Not at hadd
        have hnotacc : u ∉ acc := fun hm => huM (hrec.1 hm)
        obtain ⟨z, hz, hnotadj⟩ := hadd hnotacc
        exact ⟨z, hrec.1 hz, hnotadj⟩
      · exact hrec.2.2.2 u hu' huM

/-- Find a globally shortest simple cycle in `G[B]` by running BFS in `delEdge G a b` over all edges. -/
def findShortestCycle (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (B : Finset (Fin N)) : Option (List (Fin N)) :=
  let vs := B.sort (· ≤ ·)
  let cands : List (List (Fin N)) :=
    vs.flatMap (fun a =>
      vs.filterMap (fun b =>
        if G.Adj a b then bfsShortestPath (delEdge G a b) B {a} {b} else none))
  match cands with
  | [] => none
  | c0 :: rest =>
    some (rest.foldl (fun acc cur => if cur.length < acc.length then cur else acc) c0)

/-- Any cycle `cyc` in `G[B]` induces a walk in `delEdge G cyc[0] cyc[cyc.length - 1]` of the same length. -/
lemma cycle_gives_delEdge_walk {G : SimpleGraph (Fin N)} {B : Finset (Fin N)} {cyc : List (Fin N)}
    (hcyc : IsCycleIn G B cyc) :
    let a := cyc[0]'(by have := hcyc.1; omega)
    let b := cyc[cyc.length - 1]'(by have := hcyc.1; omega)
    G.Adj a b ∧ IsWalkIn (delEdge G a b) B cyc := by
  obtain ⟨h3, hnodup, hsub, hadj⟩ := hcyc
  set a := cyc[0]'(by omega)
  set b := cyc[cyc.length - 1]'(by omega)
  have hab : G.Adj a b := by
    have h1 := hadj (cyc.length - 1) (by omega)
    have hmod : (cyc.length - 1 + 1) % cyc.length = 0 := by
      rw [show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self]
    simp only [hmod] at h1
    exact h1.symm
  refine ⟨hab, hsub, fun i hi => ⟨?_, ?_⟩⟩
  · have h1 := hadj i (by omega)
    have hR : cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[i + 1]'hi := by
      congr 1; exact Nat.mod_eq_of_lt hi
    rwa [hR] at h1
  · have hinj := List.nodup_iff_injective_getElem.mp hnodup
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hi0 : i = 0 := congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨0, by omega⟩) h1)
      have hi1 : i + 1 = cyc.length - 1 :=
        congrArg Fin.val (hinj (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨cyc.length - 1, by omega⟩) h2)
      omega
    · have hi1 : i = cyc.length - 1 :=
        congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨cyc.length - 1, by omega⟩) h1)
      omega

/-- Exact specification of `findShortestCycle` on a 2-connected graph `B` (`|B| ≥ 4`). -/
lemma findShortestCycle_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {B : Finset (Fin N)} (hB4 : 4 ≤ B.card)
    (h2conn : ∀ w ∈ B, ∀ x ∈ B.erase w, ∀ y ∈ B.erase w, ReachIn G (B.erase w) x y)
    (hedge : ∃ a ∈ B, ∃ b ∈ B, G.Adj a b) :
    ∃ cyc, findShortestCycle G B = some cyc ∧
      IsCycleIn G B cyc ∧
      ∀ cyc', IsCycleIn G B cyc' → cyc.length ≤ cyc'.length := by
  unfold findShortestCycle
  set vs := B.sort (· ≤ ·)
  set cands := vs.flatMap (fun a =>
      vs.filterMap (fun b =>
        if G.Adj a b then bfsShortestPath (delEdge G a b) B {a} {b} else none))
  have hcands_mem : ∀ p, p ∈ cands ↔
      ∃ a ∈ B, ∃ b ∈ B, G.Adj a b ∧ bfsShortestPath (delEdge G a b) B {a} {b} = some p := by
    intro p
    simp only [cands, vs, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      split_ifs at h with hab
      exact ⟨a, ha, b, hb, hab, h⟩
    · rintro ⟨a, ha, b, hb, hab, hp⟩
      exact ⟨a, ha, b, hb, by simp [hab, hp]⟩
  -- Every vertex in a 2-connected graph of order `≥ 4` with an edge has degree `≥ 2`,
  -- so for `(a, b)` with `G.Adj a b`, `ReachIn (delEdge G a b) B a b` holds!
  have hdel_reach : ∀ a ∈ B, ∀ b ∈ B, G.Adj a b → ReachIn (delEdge G a b) B a b := by
    intro a ha b hb hab
    -- First show `a` has a neighbor `c ∈ B` distinct from `b`!
    have hother : ∃ c ∈ B, c ≠ b ∧ G.Adj a c := by
      -- Since `|B| ≥ 4`, pick `d ∈ B \ {a, b}`. Since `B.erase b` is connected, `a` reaches `d` in `B.erase b`,
      -- so the first step from `a` gives a neighbor `c ∈ B.erase b` of `a`!
      have hex_d : ∃ d ∈ B, d ≠ a ∧ d ≠ b := by
        have hpos : 0 < ((B.erase a).erase b).card := by
          have h1 : (B.erase a).card = B.card - 1 := Finset.card_erase_of_mem ha
          have h2 : ((B.erase a).erase b).card ≥ (B.erase a).card - 1 := Finset.pred_card_le_card_erase
          omega
        obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
        have h1 := Finset.mem_erase.mp hd
        have h2 := Finset.mem_erase.mp h1.2
        exact ⟨d, h2.2, h2.1, h1.1⟩
      obtain ⟨d, hdB, hda, hdb⟩ := hex_d
      have hrad := h2conn b hb a (Finset.mem_erase.mpr ⟨G.ne_of_adj hab, ha⟩)
        d (Finset.mem_erase.mpr ⟨hdb, hdB⟩)
      obtain ⟨p, hp, hplen, hp0, hplast⟩ := exists_walk_of_reachIn hrad
      have h2 : 2 ≤ p.length := by
        by_contra hlt
        have hlen1 : p.length = 1 := by omega
        have : p[0] = p[p.length - 1] := by congr 1; omega
        rw [hp0, hplast] at this; exact hda this.symm
      have hc_mem := hp.1 p[1] (List.getElem_mem (by omega))
      have ⟨hcb, hcB⟩ := Finset.mem_erase.mp hc_mem
      have hac : G.Adj a p[1] := by simpa [hp0] using hp.2 0 (by omega)
      exact ⟨p[1], hcB, hcb, hac⟩
    obtain ⟨c, hcB, hcb, hac⟩ := hother
    have hca : c ≠ a := (G.ne_of_adj hac).symm
    have hba : b ≠ a := (G.ne_of_adj hab).symm
    have hrcb := h2conn a ha c (Finset.mem_erase.mpr ⟨hca, hcB⟩) b (Finset.mem_erase.mpr ⟨hba, hb⟩)
    -- Convert `ReachIn G (B.erase a) c b` into `ReachIn (delEdge G a b) B c b`
    have hrcb' : ReachIn (delEdge G a b) B c b := by
      have hconv : ∀ {p q}, ReachIn G (B.erase a) p q → ReachIn (delEdge G a b) B p q := by
        intro p q hpq
        induction hpq with
        | refl hp => exact ReachIn.refl (Finset.mem_erase.mp hp).2
        | @step u v hpu hv huv ih =>
          have huBer : u ∈ B.erase a := by
            cases hpu with
            | refl h => exact h
            | step _ h _ => exact h
          have hua : u ≠ a := (Finset.mem_erase.mp huBer).1
          have hva : v ≠ a := (Finset.mem_erase.mp hv).1
          have hvB : v ∈ B := (Finset.mem_erase.mp hv).2
          refine ReachIn.step ih hvB ⟨huv, ?_⟩
          rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
          · exact hua rfl
          · exact hva rfl
      exact hconv hrcb
    have hac_del : (delEdge G a b).Adj a c := ⟨hac, by
      rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
      · exact hcb rfl
      · exact hba rfl⟩
    exact reachIn_trans (ReachIn.step (ReachIn.refl ha) hcB hac_del) hrcb'
  -- Every candidate in `cands` is a valid simple cycle in `G[B]`!
  have hcands_cycle : ∀ p ∈ cands, IsCycleIn G B p := by
    intro p hp
    obtain ⟨a, ha, b, hb, hab, hbfs⟩ := (hcands_mem p).mp hp
    have hspec := bfsShortestPath_spec (delEdge G a b) B {a} {b}
    rw [hbfs] at hspec
    obtain ⟨⟨hnodup, hwalk⟩, hlen1, hp0, hplast, _⟩ := hspec
    have hp0_eq : p[0] = a := Finset.mem_singleton.mp hp0
    have hplast_eq : p[p.length - 1] = b := Finset.mem_singleton.mp hplast
    have hlen3 : 3 ≤ p.length := by
      by_contra hlt
      have hcases : p.length = 1 ∨ p.length = 2 := by omega
      rcases hcases with h1 | h2
      · have : p[0] = p[p.length - 1] := by congr 1; omega
        rw [hp0_eq, hplast_eq] at this
        exact G.ne_of_adj hab this
      · have hadj01 := hwalk.2 0 (by omega)
        have h1eq : p[1]'(by omega) = b := by
          have hidx : p[1]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
          exact hidx.trans hplast_eq
        rw [hp0_eq, h1eq] at hadj01
        exact hadj01.2 (Or.inl ⟨rfl, rfl⟩)
    refine ⟨hlen3, hnodup, hwalk.1, fun i hi => ?_⟩
    by_cases hilt : i + 1 < p.length
    · have hR : p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega)) = p[i + 1]'hilt := by
        congr 1; exact Nat.mod_eq_of_lt hilt
      rw [hR]; exact (hwalk.2 i hilt).1
    · have hL : p[i]'hi = b := by
        have : p[i]'hi = p[p.length - 1]'(by omega) := by congr 1; omega
        exact this.trans hplast_eq
      have hR : p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega)) = a := by
        have : p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega)) = p[0]'(by omega) := by
          congr 1; rw [show i + 1 = p.length by omega, Nat.mod_self]
        exact this.trans hp0_eq
      rw [hL, hR]; exact hab.symm
  -- `cands` is nonempty because `hedge` gives an edge `(a, b)`
  have hcands_ne : cands ≠ [] := by
    obtain ⟨a, ha, b, hb, hab⟩ := hedge
    have hspec := bfsShortestPath_spec (delEdge G a b) B {a} {b}
    cases hbfs : bfsShortestPath (delEdge G a b) B {a} {b} with
    | none =>
      rw [hbfs] at hspec
      exact absurd (hdel_reach a ha b hb hab)
        (hspec a (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self a, ha⟩) b (Finset.mem_singleton_self b))
    | some p =>
      intro hnil
      have hm := (hcands_mem p).mpr ⟨a, ha, b, hb, hab, hbfs⟩
      rw [hnil] at hm; simp at hm
  dsimp only
  cases hc : cands with
  | nil => exact absurd hc hcands_ne
  | cons c0 rest =>
    set best := rest.foldl (fun acc cur => if cur.length < acc.length then cur else acc) c0
    have hfold : (best = c0 ∨ best ∈ rest) ∧ best.length ≤ c0.length ∧ ∀ x ∈ rest, best.length ≤ x.length :=
      foldl_min_card_spec List.length rest c0
    have hbest_mem : best ∈ cands := by
      rw [hc]
      rcases hfold.1 with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem c0 h
    refine ⟨best, ?_, hcands_cycle best hbest_mem, fun cyc' hcyc' => ?_⟩
    · dsimp only [cands] at hc
      rw [hc]
    have hlen_cyc' := hcyc'.1
    set a := cyc'[0]'(by omega)
    set b := cyc'[cyc'.length - 1]'(by omega)
    have haB : a ∈ B := hcyc'.2.2.1 a (List.getElem_mem (by omega))
    have hbB : b ∈ B := hcyc'.2.2.1 b (List.getElem_mem (by omega))
    obtain ⟨hab, hwalk_del⟩ := cycle_gives_delEdge_walk hcyc'
    have hspec := bfsShortestPath_spec (delEdge G a b) B {a} {b}
    cases hbfs : bfsShortestPath (delEdge G a b) B {a} {b} with
    | none =>
      rw [hbfs] at hspec
      have hr : ReachIn (delEdge G a b) B a b := by
        simpa [a, b] using reachIn_of_isWalkIn hwalk_del (cyc'.length - 1) (by omega)
      exact absurd hr (hspec a (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self a, haB⟩)
        b (Finset.mem_singleton_self b))
    | some p =>
      rw [hbfs] at hspec
      have hple : p.length ≤ cyc'.length :=
        hspec.2.2.2.2 cyc' hwalk_del (by omega) (Finset.mem_singleton.mpr rfl) (Finset.mem_singleton.mpr rfl)
      have hp_mem : p ∈ cands := (hcands_mem p).mpr ⟨a, haB, b, hbB, hab, hbfs⟩
      rw [hc] at hp_mem
      have hbest_le_p : best.length ≤ p.length := by
        rcases List.mem_cons.mp hp_mem with rfl | hp'
        · exact hfold.2.1
        · exact hfold.2.2 p hp'
      omega

/-- A globally shortest cycle in `G[B]` is induced (has no chords). -/
lemma shortest_cycle_induced {G : SimpleGraph (Fin N)} {B : Finset (Fin N)} {cyc : List (Fin N)}
    (hcyc : IsCycleIn G B cyc) (hmin : ∀ cyc', IsCycleIn G B cyc' → cyc.length ≤ cyc'.length) :
    ∀ (i j : ℕ) (hi : i < cyc.length) (hj : j < cyc.length),
      G.Adj cyc[i] cyc[j] → (i + 1) % cyc.length = j ∨ (j + 1) % cyc.length = i := by
  intro i j hi hj hadj
  -- Rotate `cyc` so `i` moves to index `0`, then `j` moves to `k = (j + cyc.length - i) % cyc.length`
  let R := cycRot cyc i
  have hRcyc : IsCycleIn G B R := isCycleIn_cycRot hcyc hi
  have hRlen : R.length = cyc.length := cycRot_length cyc i
  let k := (j + cyc.length - i) % cyc.length
  have hk_lt : k < cyc.length := Nat.mod_lt _ (by have := hcyc.1; omega)
  have hR0 : R[0]'(by omega) = cyc[i] := by
    have h1 := cycRot_getElem cyc hi (show 0 < cyc.length by omega)
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hi] at h1
    exact h1
  have hRk : R[k]'(by omega) = cyc[j] := by
    have h1 := cycRot_getElem cyc hi hk_lt
    have hmod : (i + k) % cyc.length = j := by
      simp only [k]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : i + (j + cyc.length - i) = j + cyc.length := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    simpa [R, hmod] using h1
  have hadjR : G.Adj (R[0]'(by omega)) (R[k]'(by omega)) := by rw [hR0, hRk]; exact hadj
  have hk_ne0 : k ≠ 0 := by
    intro h0
    have hkeq : R[k]'(by omega) = R[0]'(by omega) := by congr 1
    rw [hkeq] at hadjR; exact G.loopless.irrefl _ hadjR
  by_contra hnot
  push Not at hnot
  have hk_ne1 : k ≠ 1 := by
    intro h1; apply hnot.1
    by_cases hlt : i + 1 < cyc.length
    · rw [Nat.mod_eq_of_lt hlt]
      by_cases hij : i ≤ j
      · have : k = j - i := by simp only [k]; rw [show j + cyc.length - i = (j - i) + cyc.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : k = j + cyc.length - i := by simp only [k]; rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · have hi_last : i = cyc.length - 1 := by omega
      rw [show i + 1 = cyc.length by omega, Nat.mod_self]
      have : k = j + 1 := by
        simp only [k, hi_last]; rw [show j + cyc.length - (cyc.length - 1) = j + 1 by omega]
        by_cases hj' : j + 1 < cyc.length
        · rw [Nat.mod_eq_of_lt hj']
        · exfalso; have hj_last : j = cyc.length - 1 := by omega
          have heq_ij : cyc[i]'hi = cyc[j]'hj := by congr 1; omega
          rw [heq_ij] at hadj; exact G.loopless.irrefl _ hadj
      omega
  have hk_nelast : k ≠ cyc.length - 1 := by
    intro hlast; apply hnot.2
    by_cases hlt : j + 1 < cyc.length
    · rw [Nat.mod_eq_of_lt hlt]
      by_cases hij : i ≤ j
      · have : k = j - i := by simp only [k]; rw [show j + cyc.length - i = (j - i) + cyc.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : k = j + cyc.length - i := by simp only [k]; rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · have hj_last : j = cyc.length - 1 := by omega
      rw [show j + 1 = cyc.length by omega, Nat.mod_self]
      have : k = cyc.length - 1 - i := by
        simp only [k, hj_last]; rw [show cyc.length - 1 + cyc.length - i = (cyc.length - 1 - i) + cyc.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  -- Now `2 ≤ k ≤ cyc.length - 2`, so `R.take (k + 1)` is a strictly shorter cycle!
  let sub := R.take (k + 1)
  have hsub_len : sub.length = k + 1 := by simp [sub, List.length_take]; omega
  have hsub_cyc : IsCycleIn G B sub := by
    refine ⟨by omega, List.Nodup.sublist (List.take_sublist _ _) hRcyc.2.1,
      fun x hx => hRcyc.2.2.1 x (List.mem_of_mem_take hx), fun m hm => ?_⟩
    rw [hsub_len] at hm
    by_cases hmlt : m + 1 < k + 1
    · have hL : sub[m]'(by omega) = R[m]'(by omega) := by simp only [sub, List.getElem_take]
      have hR : sub[(m + 1) % sub.length]'(Nat.mod_lt _ (by omega)) = R[(m + 1) % R.length]'(Nat.mod_lt _ (by omega)) := by
        simp only [sub, List.getElem_take]
        congr 1; rw [hsub_len, Nat.mod_eq_of_lt hmlt, Nat.mod_eq_of_lt (by omega)]
      rw [hL, hR]; exact hRcyc.2.2.2 m (by omega)
    · have hL : sub[m]'(by omega) = R[k]'(by omega) := by
        simp only [sub, List.getElem_take]; congr 1; omega
      have hR : sub[(m + 1) % sub.length]'(Nat.mod_lt _ (by omega)) = R[0]'(by omega) := by
        simp only [sub, List.getElem_take]; congr 1; rw [hsub_len, show m + 1 = k + 1 by omega, Nat.mod_self]
      rw [hL, hR]; exact hadjR.symm
  have hle := hmin sub hsub_cyc
  omega

/-- On a globally shortest odd cycle `cyc` of length `≥ 5`, every outside vertex `u ∈ B \ cyc`
has at most 1 neighbor on `cyc`. -/
lemma shortest_odd_cycle_unique_contact {G : SimpleGraph (Fin N)} {B : Finset (Fin N)} {cyc : List (Fin N)}
    (hcyc : IsCycleIn G B cyc) (hmin : ∀ cyc', IsCycleIn G B cyc' → cyc.length ≤ cyc'.length)
    (h5 : 5 ≤ cyc.length) (hodd : cyc.length % 2 = 1)
    {u : Fin N} (huB : u ∈ B) (huNot : u ∉ cyc)
    {x y : Fin N} (hx : x ∈ cyc) (hy : y ∈ cyc) (hux : G.Adj u x) (huy : G.Adj u y) :
    x = y := by
  by_contra hxy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  -- Rotate `cyc` so `i` is at index `0` and `j` is at `k` (`0 < k < g`)
  let R := cycRot cyc i
  have hRcyc : IsCycleIn G B R := isCycleIn_cycRot hcyc hi
  have hRlen : R.length = cyc.length := cycRot_length cyc i
  let k := (j + cyc.length - i) % cyc.length
  have hk_lt : k < cyc.length := Nat.mod_lt _ (by omega)
  have hR0 : R[0]'(by omega) = cyc[i] := by
    have h1 := cycRot_getElem cyc hi (show 0 < cyc.length by omega)
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hi] at h1
    exact h1
  have hRk : R[k]'(by omega) = cyc[j] := by
    have h1 := cycRot_getElem cyc hi hk_lt
    have hmod : (i + k) % cyc.length = j := by
      simp only [k]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : i + (j + cyc.length - i) = j + cyc.length := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    simpa [R, hmod] using h1
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hkeq : R[k]'(by omega) = R[0]'(by omega) := by congr 1
    rw [hkeq] at hRk
    exact hxy (hR0.symm.trans hRk)
  have huNotR : u ∉ R := fun hm => huNot ((mem_cycRot_iff cyc i u).mp hm)
  -- Either `k ≤ g / 2` (use `u :: R.take (k + 1)`) or `g - k ≤ g / 2` (use `u :: R.drop k ++ [R[0]]`, wait: `(R.drop k).reverse ++ [R[0]]` -> `u :: R.drop k`!)
  by_cases hkle : k ≤ cyc.length / 2
  · let c' := u :: R.take (k + 1)
    have hc'_len : c'.length = k + 2 := by simp [c', List.length_take]; omega
    have hc'_cyc : IsCycleIn G B c' := by
      refine ⟨by omega, List.nodup_cons.mpr ⟨fun hm => huNotR (List.mem_of_mem_take hm),
        List.Nodup.sublist (List.take_sublist _ _) hRcyc.2.1⟩, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact huB
        · exact hRcyc.2.2.1 w (List.mem_of_mem_take hw')
      · intro m hm
        rw [hc'_len] at hm
        by_cases hm0 : m = 0
        · subst hm0
          have hmod1 : 1 % c'.length = 1 := by rw [hc'_len]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod1, c', List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_take, hR0]
          exact hux
        · by_cases hmlast : m = k + 1
          · subst hmlast
            have hmod0 : (k + 1 + 1) % c'.length = 0 := by rw [hc'_len, Nat.mod_self]
            simp only [hmod0, c', List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_take, hRk]
            exact huy.symm
          · have hmod : (m + 1) % c'.length = m + 1 := by rw [hc'_len]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hmod, c']
            obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
            simp only [List.getElem_cons_succ, List.getElem_take]
            have h1 := hRcyc.2.2.2 t (by omega)
            have hR : R[(t + 1) % R.length]'(Nat.mod_lt _ (by omega)) = R[t + 1]'(by omega) := by
              congr 1; exact Nat.mod_eq_of_lt (by omega)
            rwa [hR] at h1
    have hle := hmin c' hc'_cyc
    omega
  · -- `cyc.length - k ≤ cyc.length / 2`: use `u :: R[0] :: (R.drop k).reverse`?
    -- Even simpler: `u :: R.drop k ++ [R[0]]` has length `1 + (g - k) + 1 = g - k + 2`!
    -- Wait: check endpoints! `u -> R[k] -> R[k+1] -> ... -> R[g-1] -> R[0] -> u`!
    -- That is `[u] ++ R.drop k ++ [R[0]]`, wait: `R[0] ∉ R.drop k` since `k ≥ 1` and `R.Nodup`!
    let c' := u :: (R.drop k ++ [R[0]'(by omega)])
    have hc'_len : c'.length = cyc.length - k + 2 := by
      simp [c', List.length_append, List.length_drop]; omega
    have hR0_not_drop : R[0]'(by omega) ∉ R.drop k := by
      intro hm
      obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp hm
      rw [List.length_drop] at ht
      rw [List.getElem_drop] at heq
      have hinj := List.nodup_iff_injective_getElem.mp hRcyc.2.1
      have h0 : k + t = 0 :=
        congrArg Fin.val (hinj (a₁ := ⟨k + t, by omega⟩) (a₂ := ⟨0, by omega⟩) heq)
      omega
    have hnodup_tail : (R.drop k ++ [R[0]'(by omega)]).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.Nodup.sublist (List.drop_sublist _ _) hRcyc.2.1, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton.mp hb] at hab
      rw [hab] at ha
      exact hR0_not_drop ha
    have hc'_cyc : IsCycleIn G B c' := by
      refine ⟨by omega, List.nodup_cons.mpr ⟨?_, hnodup_tail⟩, ?_, ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with h | h
        · exact huNotR (List.mem_of_mem_drop h)
        · rw [List.mem_singleton.mp h] at huNotR
          exact huNotR (List.getElem_mem (by omega))
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact huB
        · rcases List.mem_append.mp hw' with h | h
          · exact hRcyc.2.2.1 w (List.mem_of_mem_drop h)
          · rw [List.mem_singleton.mp h]; exact hRcyc.2.2.1 _ (List.getElem_mem (by omega))
      · intro m hm
        rw [hc'_len] at hm
        by_cases hm0 : m = 0
        · subst hm0
          have hmod1 : 1 % c'.length = 1 := by rw [hc'_len]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod1, c', List.getElem_cons_zero, List.getElem_cons_succ]
          rw [List.getElem_append_left (by rw [List.length_drop]; omega), List.getElem_drop]
          simp only [Nat.add_zero, hRk]
          exact huy
        · by_cases hmlast : m = cyc.length - k + 1
          · subst hmlast
            have hmod0 : (cyc.length - k + 1 + 1) % c'.length = 0 := by rw [hc'_len, Nat.mod_self]
            simp only [hmod0, c', List.getElem_cons_zero, List.getElem_cons_succ]
            rw [List.getElem_append_right (by rw [List.length_drop]; omega)]
            have hidx0 : cyc.length - k - (R.drop k).length = 0 := by rw [List.length_drop]; omega
            simp only [hidx0, List.getElem_singleton, hR0]
            exact hux.symm
          · have hmod : (m + 1) % c'.length = m + 1 := by rw [hc'_len]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hmod, c']
            obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
            simp only [List.getElem_cons_succ]
            by_cases htlast : t + 1 < R.length - k
            · rw [List.getElem_append_left (by rw [List.length_drop]; omega),
                  List.getElem_append_left (by rw [List.length_drop]; exact htlast),
                  List.getElem_drop, List.getElem_drop]
              have h1 := hRcyc.2.2.2 (k + t) (by omega)
              have hR : R[(k + t + 1) % R.length]'(Nat.mod_lt _ (by omega)) = R[k + (t + 1)]'(by omega) := by
                congr 1; rw [Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
              rwa [hR] at h1
            · have ht_eq : t = R.length - k - 1 := by omega
              rw [List.getElem_append_left (by rw [List.length_drop]; omega),
                  List.getElem_append_right (by rw [List.length_drop]; omega),
                  List.getElem_drop]
              have hidx0 : t + 1 - (R.drop k).length = 0 := by rw [List.length_drop]; omega
              simp only [hidx0, List.getElem_singleton]
              have h1 := hRcyc.2.2.2 (R.length - 1) (by omega)
              have hmodR0 : (R.length - 1 + 1) % R.length = 0 := by
                rw [show R.length - 1 + 1 = R.length by omega, Nat.mod_self]
              have hkt : k + t = R.length - 1 := by omega
              simpa [hkt, hmodR0] using h1
    have hle := hmin c' hc'_cyc
    omega

/-- Common ear search: given `Base ⊆ B`, find `(c₁, c₂, q)` where `c₁ ≠ c₂ ∈ Base`, `q` is a
shortest path in `B \ Base` from `nbrs(c₁)` to `nbrs(c₂)`. -/
def findOutsideEar (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (B Base : Finset (Fin N)) : Option (Fin N × Fin N × List (Fin N)) :=
  let out := B \ Base
  (Base.sort (· ≤ ·)).findSome? (fun c1 =>
    let S := out.filter (fun u => G.Adj u c1)
    let T := out.filter (fun u => ∃ c2 ∈ Base.erase c1, G.Adj u c2)
    match bfsShortestPath G out S T with
    | none => none
    | some q =>
      match q.getLast? with
      | none => none
      | some w =>
        match ((Base.erase c1).filter (fun c2 => G.Adj w c2)).sort (· ≤ ·) with
        | [] => none
        | c2 :: _ => some (c1, c2, q))

lemma findOutsideEar_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {B Base : Finset (Fin N)} (hBaseB : Base ⊆ B) (hBase2 : 2 ≤ Base.card)
    (hOutNe : (B \ Base).Nonempty)
    (h2conn : ∀ w ∈ B, ∀ x ∈ B.erase w, ∀ y ∈ B.erase w, ReachIn G (B.erase w) x y)
    (huniq : ∀ u ∈ B \ Base, ∀ c1 ∈ Base, ∀ c2 ∈ Base, G.Adj u c1 → G.Adj u c2 → c1 = c2) :
    ∃ c1 c2 q, findOutsideEar G B Base = some (c1, c2, q) ∧
      c1 ∈ Base ∧ c2 ∈ Base ∧ c1 ≠ c2 ∧
      IsPathIn G (B \ Base) q ∧
      2 ≤ q.length ∧
      (∀ (hp : 0 < q.length), G.Adj q[0] c1) ∧
      (∀ (hp : 0 < q.length), G.Adj q[q.length - 1] c2) ∧
      (∀ (i : ℕ) (hi : i < q.length), 2 ≤ i → ¬ G.Adj q[0] q[i]) := by
  set out := B \ Base
  -- First prove existence of some `c1 ∈ Base` with a path in `out` from `S(c1)` to `T(c1)`!
  have hex_c1 : ∃ c1 ∈ Base,
      (bfsShortestPath G out (out.filter (fun u => G.Adj u c1))
        (out.filter (fun u => ∃ c2 ∈ Base.erase c1, G.Adj u c2))).isSome = true := by
    obtain ⟨w₀, hw₀⟩ := hOutNe
    set D := compOf G out w₀
    have hDsub : D ⊆ out := compOf_subset G out w₀
    have hw₀D : w₀ ∈ D := compOf_self_mem G hw₀
    -- Collect `Contacts := Base.filter (fun c => ∃ u ∈ D, G.Adj u c)`
    set Contacts := Base.filter (fun c => ∃ u ∈ D, G.Adj u c)
    -- Show `2 ≤ Contacts.card` using 2-connectivity of `B`!
    have hC2 : 2 ≤ Contacts.card := by
      by_contra hlt
      -- Either `Contacts = ∅` or `Contacts = {c0}`
      obtain ⟨c0, hc0Base, hsub_c0⟩ : ∃ c0 ∈ Base, Contacts ⊆ {c0} := by
        by_cases hemp : Contacts = ∅
        · obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (by omega : 0 < Base.card)
          exact ⟨c0, hc0, by rw [hemp]; exact Finset.empty_subset _⟩
        · obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hcard1 : Contacts.card = 1 := by
            have := Finset.card_pos.mpr ⟨c0, hc0⟩; omega
          have heq : Contacts = {c0} := Finset.card_eq_one.mp hcard1 |> fun ⟨z, hz⟩ => by
            rw [hz] at hc0 ⊢; rw [Finset.mem_singleton.mp hc0]
          exact ⟨c0, (Finset.mem_filter.mp hc0).1, by rw [heq]⟩
      -- Pick `c1 ∈ Base.erase c0` (exists since `2 ≤ Base.card`)
      have hc1_ex : (Base.erase c0).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc0Base]; omega)
      obtain ⟨c1, hc1er⟩ := hc1_ex
      have ⟨hc1ne, hc1Base⟩ := Finset.mem_erase.mp hc1er
      have hw₀B : w₀ ∈ B := (Finset.mem_sdiff.mp hw₀).1
      have hw₀ne : w₀ ≠ c0 := fun h => (Finset.mem_sdiff.mp hw₀).2 (h ▸ hc0Base)
      have hreach := h2conn c0 (hBaseB hc0Base) w₀ (Finset.mem_erase.mpr ⟨hw₀ne, hw₀B⟩)
        c1 (Finset.mem_erase.mpr ⟨hc1ne, hBaseB hc1Base⟩)
      -- Show `D` is closed in `B.erase c0`!
      have hDclosed : ∀ x ∈ D, ∀ y ∈ B.erase c0, G.Adj x y → y ∈ D := by
        intro x hx y hy hxy
        have ⟨hyc0, hyB⟩ := Finset.mem_erase.mp hy
        by_cases hyBase : y ∈ Base
        · exfalso
          have hyCon : y ∈ Contacts := Finset.mem_filter.mpr ⟨hyBase, x, hx, hxy⟩
          exact hyc0 (Finset.mem_singleton.mp (hsub_c0 hyCon))
        · exact compOf_closed G hw₀ x hx y (Finset.mem_sdiff.mpr ⟨hyB, hyBase⟩) hxy
      have hc1D : c1 ∈ D := by
        have hclose : ∀ {a b}, ReachIn G (B.erase c0) a b → a ∈ D → b ∈ D := by
          intro a b hab
          induction hab with
          | refl _ => exact id
          | step _ hz hadj ih => intro ha; exact hDclosed _ (ih ha) _ hz hadj
        exact hclose hreach hw₀D
      exact (Finset.mem_sdiff.mp (hDsub hc1D)).2 hc1Base
    obtain ⟨c1, hc1Con, c2, hc2Con, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < Contacts.card)
    obtain ⟨hc1Base, u1, hu1D, hu1c1⟩ := Finset.mem_filter.mp hc1Con
    obtain ⟨hc2Base, u2, hu2D, hu2c2⟩ := Finset.mem_filter.mp hc2Con
    have hu1out : u1 ∈ out := hDsub hu1D
    have hu2out : u2 ∈ out := hDsub hu2D
    have hreach12 : ReachIn G out u1 u2 :=
      reachIn_trans (reachIn_symm ((mem_compOf_iff G hw₀ u1).mp hu1D)) ((mem_compOf_iff G hw₀ u2).mp hu2D)
    refine ⟨c1, hc1Base, ?_⟩
    have hspec := bfsShortestPath_spec G out (out.filter (fun u => G.Adj u c1))
      (out.filter (fun u => ∃ c' ∈ Base.erase c1, G.Adj u c'))
    cases hbfs : bfsShortestPath G out (out.filter (fun u => G.Adj u c1))
        (out.filter (fun u => ∃ c' ∈ Base.erase c1, G.Adj u c')) with
    | some _ => rfl
    | none =>
      rw [hbfs] at hspec
      exfalso
      exact hspec u1 (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hu1out, hu1c1⟩, hu1out⟩)
        u2 (Finset.mem_filter.mpr ⟨hu2out, c2, Finset.mem_erase.mpr ⟨Ne.symm hc12, hc2Base⟩, hu2c2⟩)
        hreach12
  -- Now prove `findOutsideEar` returns `some (c1, c2, q)`!
  unfold findOutsideEar
  -- Helper showing any `c1` whose `bfsShortestPath` is `some q` produces `some (c1, c2, q)`
  have hfn_some : ∀ c1 ∈ Base, ∀ q,
      bfsShortestPath G out (out.filter (fun u => G.Adj u c1))
        (out.filter (fun u => ∃ c2 ∈ Base.erase c1, G.Adj u c2)) = some q →
      ∃ c2, c2 ∈ Base ∧ c1 ≠ c2 ∧
        (match bfsShortestPath G out (out.filter (fun u => G.Adj u c1))
            (out.filter (fun u => ∃ c2 ∈ Base.erase c1, G.Adj u c2)) with
         | none => none
         | some q' =>
           match q'.getLast? with
           | none => none
           | some w =>
             match ((Base.erase c1).filter (fun c2 => G.Adj w c2)).sort (· ≤ ·) with
             | [] => none
             | c2 :: _ => some (c1, c2, q')) = some (c1, c2, q) ∧
        IsPathIn G out q ∧ 2 ≤ q.length ∧
        (∀ (hp : 0 < q.length), G.Adj q[0] c1) ∧
        (∀ (hp : 0 < q.length), G.Adj q[q.length - 1] c2) ∧
        (∀ (i : ℕ) (hi : i < q.length), 2 ≤ i → ¬ G.Adj q[0] q[i]) := by
    intro c1 hc1Base q hbfs
    have hspec := bfsShortestPath_spec G out (out.filter (fun u => G.Adj u c1))
      (out.filter (fun u => ∃ c2 ∈ Base.erase c1, G.Adj u c2))
    rw [hbfs] at hspec
    obtain ⟨hpath, hq1, hq0S, hqlastT, hmin⟩ := hspec
    have hq0_adj : G.Adj q[0] c1 := (Finset.mem_filter.mp hq0S).2
    have hqlast_mem := Finset.mem_filter.mp hqlastT
    obtain ⟨c2₀, hc2₀er, hqlast_c2₀⟩ := hqlast_mem.2
    have hq_ne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : q.getLast? = some (q[q.length - 1]'(by omega)) := List.getLast?_eq_some_getLast hq_ne ▸ by
      rw [List.getLast_eq_getElem]
    have hq2 : 2 ≤ q.length := by
      by_contra hlt
      have hlen1 : q.length = 1 := by omega
      have h0eq : q[0]'(by omega) = q[q.length - 1]'(by omega) := by congr 1; omega
      have hu_out : q[0]'(by omega) ∈ out := hpath.2.1 _ (List.getElem_mem (by omega))
      have hadj2 : G.Adj (q[0]'(by omega)) c2₀ := by rw [h0eq]; exact hqlast_c2₀
      have heq := huniq _ hu_out c1 hc1Base c2₀ (Finset.mem_erase.mp hc2₀er).2 hq0_adj hadj2
      exact (Finset.mem_erase.mp hc2₀er).1 heq.symm
    have hchord := (shortest_walk_properties hpath.2 hq1 hq0S hqlastT hmin).2.1
    cases hs : ((Base.erase c1).filter (fun c2 => G.Adj (q[q.length - 1]'(by omega)) c2)).sort (· ≤ ·) with
    | nil =>
      exfalso
      have hm := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hc2₀er, hqlast_c2₀⟩)
      rw [hs] at hm; simp at hm
    | cons c2 _ =>
      have hc2f : c2 ∈ (Base.erase c1).filter (fun c2 => G.Adj (q[q.length - 1]'(by omega)) c2) :=
        (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
      have ⟨hc2er, hqlast_c2⟩ := Finset.mem_filter.mp hc2f
      have ⟨hc2ne, hc2Base⟩ := Finset.mem_erase.mp hc2er
      refine ⟨c2, hc2Base, Ne.symm hc2ne, ?_, hpath, hq2, fun _ => hq0_adj, fun _ => hqlast_c2,
        fun i hi hi2 => hchord 0 i (by omega) hi (by omega)⟩
      simp only [hbfs, hlast_eq, hs]
  cases hres : (Base.sort (· ≤ ·)).findSome? (fun c1 =>
      let S := out.filter (fun u => G.Adj u c1)
      let T := out.filter (fun u => ∃ c2 ∈ Base.erase c1, G.Adj u c2)
      match bfsShortestPath G out S T with
      | none => none
      | some q =>
        match q.getLast? with
        | none => none
        | some w =>
          match ((Base.erase c1).filter (fun c2 => G.Adj w c2)).sort (· ≤ ·) with
          | [] => none
          | c2 :: _ => some (c1, c2, q)) with
  | none =>
    exfalso
    obtain ⟨c1, hc1Base, hsome⟩ := hex_c1
    cases hbfs : bfsShortestPath G out (out.filter (fun u => G.Adj u c1))
        (out.filter (fun u => ∃ c2 ∈ Base.erase c1, G.Adj u c2)) with
    | none => rw [hbfs] at hsome; simp at hsome
    | some q =>
      obtain ⟨c2, _, _, heq_some, _⟩ := hfn_some c1 hc1Base q hbfs
      have hnone := List.findSome?_eq_none_iff.mp hres c1 ((Finset.mem_sort (· ≤ ·)).mpr hc1Base)
      dsimp only at hnone
      rw [heq_some] at hnone
      cases hnone
  | some triple =>
    obtain ⟨c1, hc1sort, hmatch⟩ := List.exists_of_findSome?_eq_some hres
    have hc1Base : c1 ∈ Base := (Finset.mem_sort (· ≤ ·)).mp hc1sort
    dsimp only at hmatch
    cases hbfs : bfsShortestPath G out (out.filter (fun u => G.Adj u c1))
        (out.filter (fun u => ∃ c2 ∈ Base.erase c1, G.Adj u c2)) with
    | none => rw [hbfs] at hmatch; cases hmatch
    | some q =>
      obtain ⟨c2, hc2Base, hc12, heq_some, hpath, hq2, hq0, hqlast, hchord⟩ := hfn_some c1 hc1Base q hbfs
      rw [hbfs] at heq_some
      rw [hbfs] at hmatch
      rw [heq_some] at hmatch
      cases hmatch
      exact ⟨c1, c2, q, rfl, hc1Base, hc2Base, hc12, hpath, hq2, hq0, hqlast, hchord⟩

/-- Helper closing an ear path `q` in `B \ Base` with a simple path `arc` in `Base` from `c₂` to `c₁`
into a designated even cycle with `q[0]` designated. -/
lemma close_ear_to_designated_cycle {G : SimpleGraph (Fin N)} {B Base : Finset (Fin N)}
    {c1 c2 : Fin N} {q arc : List (Fin N)}
    (hBaseB : Base ⊆ B)
    (hc1 : c1 ∈ Base)
    (huniq : ∀ u ∈ B \ Base, ∀ x ∈ Base, ∀ y ∈ Base, G.Adj u x → G.Adj u y → x = y)
    (hq : IsPathIn G (B \ Base) q) (hq2 : 2 ≤ q.length)
    (hq0 : G.Adj (q[0]'(by omega)) c1) (hqlast : G.Adj (q[q.length - 1]'(by omega)) c2)
    (hqchord : ∀ (i : ℕ) (hi : i < q.length), 2 ≤ i → ¬ G.Adj (q[0]'(by omega)) q[i])
    (harc : IsPathIn G Base arc) (harc2 : 2 ≤ arc.length)
    (harc0 : arc[0]'(by omega) = c2) (harclast : arc[arc.length - 1]'(by omega) = c1)
    (heven : (q.length + arc.length) % 2 = 0) :
    IsDesignatedEvenCycle G B (q ++ arc) := by
  have hlen : (q ++ arc).length = q.length + arc.length := List.length_append
  have hnodup : (q ++ arc).Nodup := by
    rw [List.nodup_append]
    refine ⟨hq.1, harc.1, fun a ha b hb hab => ?_⟩
    rw [hab] at ha
    exact (Finset.mem_sdiff.mp (hq.2.1 b ha)).2 (harc.2.1 b hb)
  have hsubB : ∀ x ∈ q ++ arc, x ∈ B := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact (Finset.mem_sdiff.mp (hq.2.1 x h)).1
    · exact hBaseB (harc.2.1 x h)
  have hwalk_all : IsWalkIn G B (q ++ arc) :=
    isWalkIn_append (isWalkIn_mono_vertices Finset.sdiff_subset hq.2)
      (isWalkIn_mono_vertices hBaseB harc.2)
      (fun _ _ => by rw [harc0]; exact hqlast)
  refine ⟨by omega, by rw [hlen]; exact heven, hnodup, hsubB, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i + 1 < (q ++ arc).length
    · have hR : (q ++ arc)[(i + 1) % (q ++ arc).length]'(Nat.mod_lt _ (by omega)) = (q ++ arc)[i + 1]'hlt := by
        congr 1; exact Nat.mod_eq_of_lt hlt
      rw [hR]; exact hwalk_all.2 i hlt
    · have hL : (q ++ arc)[i]'hi = c1 := by
        rw [List.getElem_append_right (by omega)]
        have : arc[i - q.length]'(by omega) = arc[arc.length - 1]'(by omega) := by congr 1; omega
        exact this.trans harclast
      have hR : (q ++ arc)[(i + 1) % (q ++ arc).length]'(Nat.mod_lt _ (by omega)) = q[0]'(by omega) := by
        have h0 : (q ++ arc)[(i + 1) % (q ++ arc).length]'(Nat.mod_lt _ (by omega)) = (q ++ arc)[0]'(by omega) := by
          congr 1; rw [show i + 1 = (q ++ arc).length by omega, Nat.mod_self]
        rw [h0, List.getElem_append_left (by omega)]
      rw [hL, hR]; exact hq0.symm
  · intro i hi hadj
    rw [List.getElem_append_left (by omega)] at hadj
    by_cases hiq : i < q.length
    · rw [List.getElem_append_left hiq] at hadj
      by_cases hi0 : i = 0
      · subst hi0; exact absurd hadj (G.loopless.irrefl _)
      · by_cases hi1 : i = 1
        · exact Or.inl hi1
        · exact absurd hadj (hqchord i hiq (by omega))
    · rw [List.getElem_append_right (by omega)] at hadj
      have hq0_out : q[0]'(by omega) ∈ B \ Base := hq.2.1 _ (List.getElem_mem (by omega))
      have harc_mem : arc[i - q.length]'(by omega) ∈ Base := harc.2.1 _ (List.getElem_mem (by omega))
      have heq_c1 : arc[i - q.length]'(by omega) = c1 :=
        huniq _ hq0_out _ harc_mem c1 hc1 hadj hq0
      have hinj := List.nodup_iff_injective_getElem.mp harc.1
      have hpos : i - q.length = arc.length - 1 :=
        congrArg Fin.val (hinj (a₁ := ⟨i - q.length, by omega⟩)
          (a₂ := ⟨arc.length - 1, by omega⟩) (heq_c1.trans harclast.symm))
      exact Or.inr (by omega)

/-- **Lemma 7.1 (`lem:circuit`)**: Computable finder of a designated even simple cycle in a
`K_{r+1}`-free `r`-regular connected component `C` (`r ≥ 3`). -/
def findDesignatedEvenCycle (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C : Finset (Fin N)) : List (Fin N) :=
  let B := (minBranchBlock G C).1
  match findTriangle G B with
  | some (a, b, c) =>
    let K := extendMaxClique G B {a, b, c}
    let out := B \ K
    match (out.sort (· ≤ ·)).findSome? (fun u =>
        let nbrs := (K.filter (fun x => G.Adj u x)).sort (· ≤ ·)
        match nbrs with
        | x :: y :: _ =>
          match (K.filter (fun z => ¬ G.Adj u z)).sort (· ≤ ·) with
          | z :: _ => some [u, x, z, y]
          | [] => none
        | _ => none) with
    | some cyc => cyc
    | none =>
      match findOutsideEar G B K with
      | some (c1, c2, q) =>
        if q.length % 2 = 0 then
          q ++ [c2, c1]
        else
          match ((K.erase c1).erase c2).sort (· ≤ ·) with
          | c3 :: _ => q ++ [c2, c3, c1]
          | [] => []
      | none => []
  | none =>
    match findShortestCycle G B with
    | none => []
    | some cyc =>
      if cyc.length % 2 = 0 then
        cyc
      else
        let Base := cyc.toFinset
        match findOutsideEar G B Base with
        | none => []
        | some (c1, c2, q) =>
          let i2 := cyc.idxOf c2
          let R := cycRot cyc i2
          let pos := R.idxOf c1
          let arc1 := R.take (pos + 1)
          let arc2 := (R.headD c2) :: (R.drop pos).reverse
          if (q.length + arc1.length) % 2 = 0 then q ++ arc1 else q ++ arc2

/-- **Proof of Lemma 7.1 (`lem:circuit`)**: `findDesignatedEvenCycle` always returns a valid
designated even simple cycle inside `C`. -/
theorem findDesignatedEvenCycle_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {C : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r) (hCne : C.Nonempty)
    (hCconn : ∀ x ∈ C, ∀ y ∈ C, ReachIn G C x y)
    (hCreg : ∀ x ∈ C, degIn G C x = r)
    (hKfree : ∀ Q : Finset (Fin N), Q ⊆ C → Q.card = r + 1 → ¬ IsCliqueIn G Q) :
    IsDesignatedEvenCycle G C (findDesignatedEvenCycle G C) := by
  have hminB := minBranchBlock_spec G hr hCne hCconn hCreg
  set B := (minBranchBlock G C).1
  set J := (minBranchBlock G C).2
  obtain ⟨hBC, hJB, hJne, hdegJ, h2conn, hBcard⟩ := hminB
  change B ⊆ C at hBC
  change J ⊆ B at hJB
  change J.Nonempty at hJne
  change ∀ x ∈ J, degIn G B x = r at hdegJ
  change ∀ w ∈ B, ∀ x ∈ B.erase w, ∀ y ∈ B.erase w, ReachIn G (B.erase w) x y at h2conn
  change r + 1 ≤ B.card at hBcard
  -- Suffices to show `IsDesignatedEvenCycle G B _` since `B ⊆ C`
  suffices IsDesignatedEvenCycle G B (findDesignatedEvenCycle G C) by
    exact ⟨this.1, this.2.1, this.2.2.1, fun x hx => hBC (this.2.2.2.1 x hx),
      this.2.2.2.2.1, this.2.2.2.2.2⟩
  unfold findDesignatedEvenCycle
  dsimp only
  have htri_spec := findTriangle_spec G B
  cases htri : findTriangle G B with
  | some t =>
    rw [htri] at htri_spec
    obtain ⟨a, b, c⟩ := t
    obtain ⟨haB, hbB, hcB, hab, hac, hbc⟩ := htri_spec
    have hK0sub : ({a, b, c} : Finset (Fin N)) ⊆ B := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact haB
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hbB
        · rw [Finset.mem_singleton.mp hx'']; exact hcB
    have hK0cl : IsCliqueIn G ({a, b, c} : Finset (Fin N)) := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact absurd rfl huv
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact hab
        · rw [Finset.mem_singleton.mp hv'']; exact hac
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · exact hab.symm
        · rw [Finset.mem_singleton.mp hu'']; exact hac.symm
      · rcases Finset.mem_insert.mp hu' with rfl | hu'' <;>
          rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact absurd rfl huv
        · rw [Finset.mem_singleton.mp hv'']; exact hbc
        · rw [Finset.mem_singleton.mp hu'']; exact hbc.symm
        · rw [Finset.mem_singleton.mp hu'', Finset.mem_singleton.mp hv''] at huv
          exact absurd rfl huv
    set K := extendMaxClique G B {a, b, c}
    obtain ⟨hK0K, hKB, hKcl, hKmax⟩ := extendMaxClique_spec G hK0sub hK0cl
    change ({a, b, c} : Finset (Fin N)) ⊆ K at hK0K
    change K ⊆ B at hKB
    change IsCliqueIn G K at hKcl
    change ∀ u ∈ B \ K, ∃ z ∈ K, ¬ G.Adj u z at hKmax
    have hK3 : 3 ≤ K.card := by
      have hab_ne : a ≠ b := G.ne_of_adj hab
      have hac_ne : a ≠ c := G.ne_of_adj hac
      have hbc_ne : b ≠ c := G.ne_of_adj hbc
      have hcard3 : ({a, b, c} : Finset (Fin N)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc_ne]
        · simp [hab_ne, hac_ne]
      exact hcard3 ▸ Finset.card_le_card hK0K
    have hKler : K.card ≤ r := by
      by_contra hgt
      obtain ⟨Q, hQK, hQcard⟩ := Finset.exists_subset_card_eq (show r + 1 ≤ K.card by omega)
      exact hKfree Q (Subset.trans hQK (Subset.trans hKB hBC)) hQcard
        (fun u hu v hv huv => hKcl u (hQK hu) v (hQK hv) huv)
    have hOutNe : (B \ K).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset hKB]
      have hBge : r + 1 ≤ B.card := hBcard
      have hKle : K.card ≤ r := hKler
      omega
    -- Check whether any outside vertex sees ≥ 2 vertices of `K`
    cases htwo : ((B \ K).sort (· ≤ ·)).findSome? (fun u =>
        let nbrs := (K.filter (fun x => G.Adj u x)).sort (· ≤ ·)
        match nbrs with
        | x :: y :: _ =>
          match (K.filter (fun z => ¬ G.Adj u z)).sort (· ≤ ·) with
          | z :: _ => some [u, x, z, y]
          | [] => none
        | _ => none) with
    | some cyc =>
      obtain ⟨u, husort, hmatch⟩ := List.exists_of_findSome?_eq_some htwo
      have huOut : u ∈ B \ K := (Finset.mem_sort (· ≤ ·)).mp husort
      have ⟨huB, huNotK⟩ := Finset.mem_sdiff.mp huOut
      dsimp only at hmatch
      cases hnbrs : (K.filter (fun x => G.Adj u x)).sort (· ≤ ·) with
      | nil => rw [hnbrs] at hmatch; cases hmatch
      | cons x tl1 =>
        rw [hnbrs] at hmatch
        cases tl1 with
        | nil => cases hmatch
        | cons y tl2 =>
          dsimp only at hmatch
          cases hmiss : (K.filter (fun z => ¬ G.Adj u z)).sort (· ≤ ·) with
          | nil => rw [hmiss] at hmatch; cases hmatch
          | cons z _ =>
            rw [hmiss] at hmatch
            simp only [Option.some.injEq] at hmatch
            subst hmatch
            have hx_f := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (by rw [hnbrs]; exact List.mem_cons_self))
            have hy_f := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp
              (by rw [hnbrs]; exact List.mem_cons_of_mem x List.mem_cons_self))
            have hz_f := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (by rw [hmiss]; exact List.mem_cons_self))
            have hnodup_n : (x :: y :: tl2).Nodup := hnbrs ▸ (K.filter (fun z => G.Adj u z)).sort_nodup (· ≤ ·)
            have hxy : x ≠ y := fun h => (List.nodup_cons.mp hnodup_n).1 (h ▸ List.mem_cons_self)
            have hux : G.Adj u x := hx_f.2
            have huy : G.Adj u y := hy_f.2
            have hnotuz : ¬ G.Adj u z := hz_f.2
            have hxz : x ≠ z := fun h => hnotuz (h ▸ hux)
            have hyz : y ≠ z := fun h => hnotuz (h ▸ huy)
            have hux_ne : u ≠ x := G.ne_of_adj hux
            have huy_ne : u ≠ y := G.ne_of_adj huy
            have huz_ne : u ≠ z := fun h => huNotK (h ▸ hz_f.1)
            suffices IsDesignatedEvenCycle G B [u, x, z, y] by
              dsimp only
              exact (congrArg (fun o => match o with
                | some cyc => cyc
                | none =>
                  match findOutsideEar G B K with
                  | some (c1, c2, q) =>
                    if q.length % 2 = 0 then q ++ [c2, c1]
                    else match ((K.erase c1).erase c2).sort (· ≤ ·) with
                      | c3 :: _ => q ++ [c2, c3, c1]
                      | [] => []
                  | none => []) htwo).symm ▸ this
            refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
            · simp [hux_ne, huz_ne, huy_ne, hxz, hxy, hyz.symm]
            · intro w hw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact huB
              · exact hKB hx_f.1
              · exact hKB hz_f.1
              · exact hKB hy_f.1
            · intro i hi
              match i with
              | 0 => exact hux
              | 1 => exact hKcl x hx_f.1 z hz_f.1 hxz
              | 2 => exact hKcl z hz_f.1 y hy_f.1 hyz.symm
              | 3 => simpa using huy.symm
              | _ + 4 => simp at hi
            · intro i hi hadj
              match i with
              | 0 => exact absurd hadj (G.loopless.irrefl u)
              | 1 => exact Or.inl rfl
              | 2 => exact absurd hadj hnotuz
              | 3 => exact Or.inr rfl
              | _ + 4 => simp at hi
    | none =>
      -- Every `u ∈ B \ K` has at most 1 neighbor in `K`!
      have huniq : ∀ u ∈ B \ K, ∀ c1 ∈ K, ∀ c2 ∈ K, G.Adj u c1 → G.Adj u c2 → c1 = c2 := by
        intro u hu c1 hc1 c2 hc2 huc1 huc2
        by_contra hne
        have hnone := List.findSome?_eq_none_iff.mp htwo u ((Finset.mem_sort (· ≤ ·)).mpr hu)
        dsimp only at hnone
        have hcard2 : 2 ≤ (K.filter (fun x => G.Adj u x)).card :=
          Finset.one_lt_card.mpr ⟨c1, Finset.mem_filter.mpr ⟨hc1, huc1⟩,
            c2, Finset.mem_filter.mpr ⟨hc2, huc2⟩, hne⟩
        have hlen2 : 2 ≤ ((K.filter (fun x => G.Adj u x)).sort (· ≤ ·)).length := by
          rw [Finset.length_sort]; exact hcard2
        cases hnbrs : (K.filter (fun x => G.Adj u x)).sort (· ≤ ·) with
        | nil => rw [hnbrs] at hlen2; simp at hlen2
        | cons x tl1 =>
          rw [hnbrs] at hlen2 hnone
          cases tl1 with
          | nil => simp at hlen2
          | cons y tl2 =>
            dsimp only at hnone
            obtain ⟨z, hzK, hnotuz⟩ := hKmax u hu
            cases hmiss : (K.filter (fun z => ¬ G.Adj u z)).sort (· ≤ ·) with
            | nil =>
              have hm0 : z ∈ K.filter (fun z => ¬ G.Adj u z) := Finset.mem_filter.mpr ⟨hzK, hnotuz⟩
              have hm := (Finset.mem_sort (· ≤ ·)).mpr hm0
              rw [hmiss] at hm; simp at hm
            | cons z' _ => rw [hmiss] at hnone; cases hnone
      obtain ⟨c1, c2, q, hear, hc1K, hc2K, hc12, hqpath, hq2, hq0, hqlast, hqchord⟩ :=
        findOutsideEar_spec G hKB (by have := hK3; omega) hOutNe h2conn huniq
      suffices IsDesignatedEvenCycle G B (match findOutsideEar G B K with
          | some (c1, c2, q) =>
            if q.length % 2 = 0 then q ++ [c2, c1]
            else match ((K.erase c1).erase c2).sort (· ≤ ·) with
              | c3 :: _ => q ++ [c2, c3, c1]
              | [] => []
          | none => []) by
        dsimp only
        exact (congrArg (fun o => match o with
          | some cyc => cyc
          | none =>
            match findOutsideEar G B K with
            | some (c1, c2, q) =>
              if q.length % 2 = 0 then q ++ [c2, c1]
              else match ((K.erase c1).erase c2).sort (· ≤ ·) with
                | c3 :: _ => q ++ [c2, c3, c1]
                | [] => []
            | none => []) htwo).symm ▸ this
      rw [hear]
      dsimp only
      split_ifs with heven
      · refine close_ear_to_designated_cycle (arc := [c2, c1]) hKB hc1K huniq hqpath hq2
          (hq0 (by omega)) (hqlast (by omega)) hqchord ?_
          (show 2 ≤ [c2, c1].length from le_refl 2) rfl rfl
          (show (q.length + 2) % 2 = 0 by omega)
        refine ⟨by simp [hc12.symm], fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> assumption, fun i hi => ?_⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hKcl c2 hc2K c1 hc1K hc12.symm
      · have hex3 : ((K.erase c1).erase c2).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc12.symm, hc2K⟩),
              Finset.card_erase_of_mem hc1K]; omega
        cases hs3 : ((K.erase c1).erase c2).sort (· ≤ ·) with
        | nil =>
          exfalso; obtain ⟨z, hz⟩ := hex3
          have hm := (Finset.mem_sort (· ≤ ·)).mpr hz; rw [hs3] at hm; simp at hm
        | cons c3 _ =>
          have hc3m := (Finset.mem_sort (· ≤ ·)).mp (by rw [hs3]; exact List.mem_cons_self)
          have ⟨hc3ne2, hc3er1⟩ := Finset.mem_erase.mp hc3m
          have ⟨hc3ne1, hc3K⟩ := Finset.mem_erase.mp hc3er1
          refine close_ear_to_designated_cycle (arc := [c2, c3, c1]) hKB hc1K huniq hqpath hq2
            (hq0 (by omega)) (hqlast (by omega)) hqchord ?_
            (show 2 ≤ [c2, c3, c1].length by simp) rfl rfl
            (show (q.length + 3) % 2 = 0 by omega)
          refine ⟨by simp [hc3ne2.symm, hc12.symm, hc3ne1], fun w hw => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl <;> assumption, fun i hi => ?_⟩
          match i with
          | 0 => exact hKcl c2 hc2K c3 hc3K hc3ne2.symm
          | 1 => exact hKcl c3 hc3K c1 hc1K hc3ne1
          | _ + 2 => simp at hi; omega
  | none =>
    rw [htri] at htri_spec
    -- `B` is triangle-free! And `B` has an edge (pick `x ∈ J`, `degIn G B x = r ≥ 3`).
    have hedge : ∃ a ∈ B, ∃ b ∈ B, G.Adj a b := by
      obtain ⟨x, hxJ⟩ := hJne
      have hpos : 0 < (nbrsIn G B x).card := by
        have hd : degIn G B x = r := hdegJ x hxJ; unfold degIn at hd; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      exact ⟨x, hJB hxJ, y, ((mem_nbrsIn G).mp hy).1, ((mem_nbrsIn G).mp hy).2⟩
    obtain ⟨cyc, hfind, hcyc, hmin⟩ := findShortestCycle_spec G (by have := hBcard; omega) h2conn hedge
    change IsDesignatedEvenCycle G B (match findShortestCycle G B with | _ => _)
    rw [hfind]
    dsimp only
    -- Since `B` is triangle-free, `cyc.length ≥ 4`!
    have hcyc4 : 4 ≤ cyc.length := by
      have h3 := hcyc.1
      by_contra hlt
      have heq3 : cyc.length = 3 := by omega
      have h01 := hcyc.2.2.2 0 (by omega)
      have h12 := hcyc.2.2.2 1 (by omega)
      have h20 := hcyc.2.2.2 2 (by omega)
      simp only [heq3] at h01 h12 h20
      exact htri_spec (cyc[0]'(by omega)) (hcyc.2.2.1 _ (List.getElem_mem (by omega)))
        (cyc[1]'(by omega)) (hcyc.2.2.1 _ (List.getElem_mem (by omega)))
        (cyc[2]'(by omega)) (hcyc.2.2.1 _ (List.getElem_mem (by omega)))
        ⟨h01, h20.symm, h12⟩
    have hind := shortest_cycle_induced hcyc hmin
    split_ifs with heven
    · -- Even shortest cycle is already a designated even cycle!
      refine ⟨hcyc4, heven, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2, fun i hi hadj => ?_⟩
      rcases hind 0 i (by omega) hi hadj with h1 | h2
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; exact Or.inl h1.symm
      · by_cases hilt : i + 1 < cyc.length
        · rw [Nat.mod_eq_of_lt hilt] at h2; omega
        · exact Or.inr (by omega)
    · -- Odd shortest cycle of length `≥ 5`: `Base = cyc.toFinset ⊂ B` and unique contact!
      have hodd : cyc.length % 2 = 1 := by omega
      have hcyc5 : 5 ≤ cyc.length := by omega
      set Base := cyc.toFinset
      have hBaseB : Base ⊆ B := fun x hx => hcyc.2.2.1 x (List.mem_toFinset.mp hx)
      have hBaseCard : Base.card = cyc.length := List.toFinset_card_of_nodup hcyc.2.1
      -- Show `(B \ Base).Nonempty`: if `Base = B`, any `x ∈ J ⊆ Base` would have degree `≤ 2` in `Base`, contradicting `degIn G B x = r ≥ 3`!
      have hOutNe : (B \ Base).Nonempty := by
        by_contra hemp
        have hBeq : B = Base := Subset.antisymm (fun x hx => by
          by_contra hxnot; exact hemp ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxnot⟩⟩) hBaseB
        obtain ⟨x, hxJ⟩ := hJne
        have hxBase : x ∈ Base := hBeq ▸ hJB hxJ
        have hxcyc : x ∈ cyc := List.mem_toFinset.mp hxBase
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxcyc
        have hnbr_sub' : nbrsIn G B cyc[i] ⊆
            {cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)),
             cyc[(i + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (by omega))} := by
          intro y hy
          have ⟨hyB, hadj⟩ := (mem_nbrsIn G).mp hy
          have hyBase : y ∈ Base := hBeq ▸ hyB
          have hycyc : y ∈ cyc := List.mem_toFinset.mp hyBase
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hycyc
          rcases hind i j hi hj hadj with h1 | h2
          · exact Finset.mem_insert.mpr (Or.inl (by congr 1; exact h1.symm))
          · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
            congr 1
            by_cases hjlt : j + 1 < cyc.length
            · rw [Nat.mod_eq_of_lt hjlt] at h2
              have : (i + cyc.length - 1) % cyc.length = j := by
                rw [show i + cyc.length - 1 = j + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
              exact this.symm
            · have hjlast : j = cyc.length - 1 := by omega
              rw [show j + 1 = cyc.length by omega, Nat.mod_self] at h2
              subst h2
              rw [show 0 + cyc.length - 1 = cyc.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
              exact hjlast
        have hle2 := le_trans (Finset.card_le_card hnbr_sub') (Finset.card_le_two)
        have hdeg := hdegJ cyc[i] hxJ
        unfold degIn at hdeg
        omega
      have huniq : ∀ u ∈ B \ Base, ∀ c1 ∈ Base, ∀ c2 ∈ Base, G.Adj u c1 → G.Adj u c2 → c1 = c2 := by
        intro u hu c1 hc1 c2 hc2 huc1 huc2
        have ⟨huB, huNot⟩ := Finset.mem_sdiff.mp hu
        exact shortest_odd_cycle_unique_contact hcyc hmin hcyc5 hodd huB
          (fun hm => huNot (List.mem_toFinset.mpr hm))
          (List.mem_toFinset.mp hc1) (List.mem_toFinset.mp hc2) huc1 huc2
      obtain ⟨c1, c2, q, hear, hc1Base, hc2Base, hc12, hqpath, hq2, hq0, hqlast, hqchord⟩ :=
        findOutsideEar_spec G hBaseB (by omega) hOutNe h2conn huniq
      rw [hear]
      dsimp only
      have hc2cyc : c2 ∈ cyc := List.mem_toFinset.mp hc2Base
      have hc1cyc : c1 ∈ cyc := List.mem_toFinset.mp hc1Base
      set i2 := cyc.idxOf c2
      have hi2 : i2 < cyc.length := List.idxOf_lt_length_of_mem hc2cyc
      set R := cycRot cyc i2
      have hRcyc : IsCycleIn G B R := isCycleIn_cycRot hcyc hi2
      have hRlen : R.length = cyc.length := cycRot_length cyc i2
      have hR0 : R[0]'(by omega) = c2 := by
        have h1 := cycRot_getElem cyc hi2 (show 0 < cyc.length by omega)
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hi2] at h1
        rw [h1]; exact List.getElem_idxOf hi2
      have hRhead : R.headD c2 = c2 := by
        cases hR : R with
        | nil => rw [hR] at hRlen; simp at hRlen; omega
        | cons x xs =>
          simp only [List.headD_cons]
          have : R[0]'(by omega) = x := by simp [hR]
          rw [← this, hR0]
      have hc1R : c1 ∈ R := (mem_cycRot_iff cyc i2 c1).mpr hc1cyc
      set pos := R.idxOf c1
      have hpos_lt : pos < R.length := List.idxOf_lt_length_of_mem hc1R
      have hRpos : R[pos]'hpos_lt = c1 := List.getElem_idxOf hpos_lt
      have hpos_ge1 : 1 ≤ pos := by
        by_contra h0
        have hp0 : pos = 0 := by omega
        have : R[0]'(by omega) = c1 := by simpa [hp0] using hRpos
        exact hc12 (this.symm.trans hR0)
      set arc1 := R.take (pos + 1)
      set arc2 := R.headD c2 :: (R.drop pos).reverse
      have harc1_len : arc1.length = pos + 1 := by simp [arc1, List.length_take]; omega
      have harc2_len : arc2.length = R.length - pos + 1 := by
        simp [arc2, List.length_reverse, List.length_drop]
      have harc1_path : IsPathIn G Base arc1 := by
        refine ⟨List.Nodup.sublist (List.take_sublist _ _) hRcyc.2.1,
          fun x hx => List.mem_toFinset.mpr ((mem_cycRot_iff cyc i2 x).mp (List.mem_of_mem_take hx)),
          fun i hi => ?_⟩
        rw [harc1_len] at hi
        simp only [arc1, List.getElem_take]
        have h1 := hRcyc.2.2.2 i (by omega)
        have hR : R[(i + 1) % R.length]'(Nat.mod_lt _ (by omega)) = R[i + 1]'(by omega) := by
          congr 1; exact Nat.mod_eq_of_lt (by omega)
        rwa [hR] at h1
      have harc2_path : IsPathIn G Base arc2 := by
        have hR0_not_drop : R[0]'(by omega) ∉ R.drop pos := by
          intro hm
          obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp hm
          rw [List.length_drop] at ht; rw [List.getElem_drop] at heq
          have hinj := List.nodup_iff_injective_getElem.mp hRcyc.2.1
          have h0 : pos + t = 0 :=
            congrArg Fin.val (hinj (a₁ := ⟨pos + t, by omega⟩) (a₂ := ⟨0, by omega⟩) heq)
          omega
        refine ⟨List.nodup_cons.mpr ⟨by
          rw [hRhead, ← hR0, List.mem_reverse]; exact hR0_not_drop,
          List.nodup_reverse.mpr (List.Nodup.sublist (List.drop_sublist _ _) hRcyc.2.1)⟩,
          fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · rw [hRhead]; exact hc2Base
            · exact List.mem_toFinset.mpr ((mem_cycRot_iff cyc i2 x).mp
                (List.mem_of_mem_drop (List.mem_reverse.mp hx'))),
          fun i hi => ?_⟩
        rw [harc2_len] at hi
        by_cases hi0 : i = 0
        · subst hi0
          simp only [arc2, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [hRhead, ← hR0, List.getElem_reverse, List.getElem_drop]
          have hidx : pos + ((R.drop pos).length - 1 - 0) = R.length - 1 := by
            rw [List.length_drop]; omega
          simp only [hidx]
          have h1 := hRcyc.2.2.2 (R.length - 1) (by omega)
          have hmod0 : (R.length - 1 + 1) % R.length = 0 := by
            rw [show R.length - 1 + 1 = R.length by omega, Nat.mod_self]
          simp only [hmod0] at h1
          exact h1.symm
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          simp only [arc2, List.getElem_cons_succ]
          have hdrop_walk : IsWalkIn G Base (R.drop pos) := by
            refine ⟨fun x hx => List.mem_toFinset.mpr ((mem_cycRot_iff cyc i2 x).mp (List.mem_of_mem_drop hx)),
              fun m hm => ?_⟩
            rw [List.length_drop] at hm
            rw [List.getElem_drop, List.getElem_drop]
            have h1 := hRcyc.2.2.2 (pos + m) (by omega)
            have hR : R[(pos + m + 1) % R.length]'(Nat.mod_lt _ (by omega)) = R[pos + (m + 1)]'(by omega) := by
              congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
            rwa [hR] at h1
          exact (isWalkIn_reverse hdrop_walk).2 t (by rw [List.length_reverse, List.length_drop]; omega)
      split_ifs with hev1
      · refine close_ear_to_designated_cycle hBaseB hc1Base huniq hqpath hq2
          (hq0 (by omega)) (hqlast (by omega)) hqchord harc1_path (by omega) ?_ ?_ hev1
        · simp only [arc1, List.getElem_take]; exact hR0
        · simp only [arc1, List.getElem_take]
          have hidx : min (pos + 1) R.length - 1 = pos := by omega
          simpa [hidx] using hRpos
      · have hev2 : (q.length + arc2.length) % 2 = 0 := by omega
        refine close_ear_to_designated_cycle hBaseB hc1Base huniq hqpath hq2
          (hq0 (by omega)) (hqlast (by omega)) hqchord harc2_path (by omega) ?_ ?_ hev2
        · simp only [arc2, List.getElem_cons_zero]; exact hRhead
        · have hstep : arc2[arc2.length - 1]'(by omega) =
              (R.headD c2 :: (R.drop pos).reverse)[(R.length - pos - 1) + 1]'(by simp [List.length_drop]; omega) := by
            simp only [arc2]; congr 1; simp [List.length_drop]; omega
          rw [hstep, List.getElem_cons_succ, List.getElem_reverse, List.getElem_drop]
          have hidx : (R.drop pos).length - 1 - (R.length - pos - 1) = 0 := by
            rw [List.length_drop]; omega
          simp only [hidx, Nat.add_zero]
          exact hRpos

/-! ### 3. Lemma 7.2 (`lem:hole`): Moving a Hole & Restoring Properness -/

/-- Find the first color in `Fin r` unused on `nbrsIn G V h`, if any. -/
def findFreeColor (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) (h : Fin N) : Option (Fin r) :=
  (List.finRange r).find? (fun col => decide (∀ y ∈ nbrsIn G V h, c y ≠ col))

lemma findFreeColor_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (c : Fin N → Fin r) (h : Fin N) :
    match findFreeColor G V r c h with
    | some col => ∀ y ∈ nbrsIn G V h, c y ≠ col
    | none => ∀ col : Fin r, ∃ y ∈ nbrsIn G V h, c y = col := by
  unfold findFreeColor
  cases hf : (List.finRange r).find? (fun col => decide (∀ y ∈ nbrsIn G V h, c y ≠ col)) with
  | some col =>
    have hp := List.find?_some hf
    exact of_decide_eq_true hp
  | none =>
    intro col
    have hp := List.find?_eq_none.mp hf col (List.mem_finRange col)
    have hnot : ¬ ∀ y ∈ nbrsIn G V h, c y ≠ col := by
      intro hall; exact hp (decide_eq_true hall)
    push Not at hnot
    exact hnot

/-- If `degIn G V h < r`, `findFreeColor` always returns `some col`. -/
lemma findFreeColor_isSome_of_deg_lt (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {c : Fin N → Fin r} {h : Fin N}
    (hlt : degIn G V h < r) : (findFreeColor G V r c h).isSome = true := by
  have hspec := findFreeColor_spec G V r c h
  cases hf : findFreeColor G V r c h with
  | some _ => rfl
  | none =>
    rw [hf] at hspec
    exfalso
    have hsurj : (nbrsIn G V h).image c = Finset.univ := by
      ext col; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact hspec col
    have hcard : r = ((nbrsIn G V h).image c).card := by
      rw [hsurj, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_image_le (f := c) (s := nbrsIn G V h)
    unfold degIn at hlt; omega

/-- If `findFreeColor` returns `none` and `degIn G V h ≤ r`, then `degIn G V h = r` and `c` is
injective on `nbrsIn G V h` (so sliding the hole to any neighbor preserves properness). -/
lemma no_free_color_inj (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {c : Fin N → Fin r} {h : Fin N}
    (hnone : findFreeColor G V r c h = none) (hdeg : degIn G V h ≤ r) :
    degIn G V h = r ∧ ∀ y ∈ nbrsIn G V h, ∀ z ∈ nbrsIn G V h, c y = c z → y = z := by
  have hspec := findFreeColor_spec G V r c h
  rw [hnone] at hspec
  have hsurj : (nbrsIn G V h).image c = Finset.univ := by
    ext col; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact hspec col
  have himg_card : ((nbrsIn G V h).image c).card = r := by
    rw [hsurj, Finset.card_univ, Fintype.card_fin]
  have hle := Finset.card_image_le (f := c) (s := nbrsIn G V h)
  have hdegeq : degIn G V h = r := by unfold degIn at hdeg ⊢; omega
  refine ⟨hdegeq, ?_⟩
  have hcard_eq : ((nbrsIn G V h).image c).card = (nbrsIn G V h).card := by
    unfold degIn at hdegeq; omega
  exact Finset.injOn_of_card_image_eq hcard_eq

/-- Slide the hole from `h` to adjacent `w` by copying `c w` into `h`. -/
def slideHole {r : ℕ} (c : Fin N → Fin r) (h w : Fin N) : Fin N → Fin r :=
  Function.update c h (c w)

lemma slideHole_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {c : Fin N → Fin r} {h w : Fin N}
    (hhV : h ∈ V) (hwV : w ∈ V) (hhw : G.Adj h w)
    (hprop : IsProperOn G (V.erase h) r c)
    (hnone : findFreeColor G V r c h = none) (hdeg : degIn G V h ≤ r) :
    IsProperOn G (V.erase w) r (slideHole c h w) ∧
    (∀ x, x ≠ h → slideHole c h w x = c x) ∧
    slideHole c h w h = c w ∧
    ∀ col : Fin r,
      (colorClassOn (V.erase w) (slideHole c h w) col).card = (colorClassOn (V.erase h) c col).card := by
  obtain ⟨_, hinj⟩ := no_free_color_inj G hnone hdeg
  have hne : h ≠ w := G.ne_of_adj hhw
  refine ⟨?_, fun x hx => by unfold slideHole; exact Function.update_of_ne hx (c w) c,
    by unfold slideHole; exact Function.update_self h (c w) c, ?_⟩
  · intro u hu v hv huv
    have ⟨huw, huV⟩ := Finset.mem_erase.mp hu
    have ⟨hvw, hvV⟩ := Finset.mem_erase.mp hv
    by_cases huh : u = h
    · subst huh
      have hvh : v ≠ u := (G.ne_of_adj huv).symm
      rw [slideHole, Function.update_self, Function.update_of_ne hvh]
      intro heq
      have hv_eq := hinj w ((mem_nbrsIn G).mpr ⟨hwV, hhw⟩) v ((mem_nbrsIn G).mpr ⟨hvV, huv⟩) heq
      exact hvw hv_eq.symm
    · by_cases hvh : v = h
      · subst hvh
        rw [slideHole, Function.update_of_ne huh, Function.update_self]
        intro heq
        have hu_eq := hinj u ((mem_nbrsIn G).mpr ⟨huV, huv.symm⟩) w ((mem_nbrsIn G).mpr ⟨hwV, hhw⟩) heq
        exact huw hu_eq
      · rw [slideHole, Function.update_of_ne huh, Function.update_of_ne hvh]
        exact hprop u (Finset.mem_erase.mpr ⟨huh, huV⟩) v (Finset.mem_erase.mpr ⟨hvh, hvV⟩) huv
  · intro col
    -- Bijection between `colorClassOn (V.erase w) (slideHole c h w) col` and `colorClassOn (V.erase h) c col`:
    -- maps `h ↦ w` and keeps every `x ≠ h` fixed!
    apply Finset.card_bij (fun x _ => if x = h then w else x)
    · intro x hx
      have ⟨hxer, hcx⟩ := Finset.mem_filter.mp hx
      have ⟨hxw, hxV⟩ := Finset.mem_erase.mp hxer
      split_ifs with hxh
      · subst hxh
        rw [slideHole, Function.update_self] at hcx
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hwV⟩, hcx⟩
      · rw [slideHole, Function.update_of_ne hxh] at hcx
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxh, hxV⟩, hcx⟩
    · intro x hx y hy heq
      have hxw := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
      have hyw := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
      split_ifs at heq with hxh hyh
      · exact hxh.trans hyh.symm
      · exact absurd heq.symm hyw
      · exact absurd heq hxw
      · exact heq
    · intro y hy
      have ⟨hyer, hcy⟩ := Finset.mem_filter.mp hy
      have ⟨hyh, hyV⟩ := Finset.mem_erase.mp hyer
      by_cases hyw : y = w
      · subst hyw
        refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hhV⟩, ?_⟩, by simp⟩
        rw [slideHole, Function.update_self]; exact hcy
      · refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyw, hyV⟩, ?_⟩, by simp [hyh]⟩
        rw [slideHole, Function.update_of_ne hyh]; exact hcy

/-- Fill the hole `h` with a free color `col`. -/
lemma fillHole_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {c : Fin N → Fin r} {h : Fin N} {col : Fin r}
    (hhV : h ∈ V) (hprop : IsProperOn G (V.erase h) r c)
    (hfree : ∀ y ∈ nbrsIn G V h, c y ≠ col) :
    IsProperOn G V r (Function.update c h col) ∧
    ∀ j : Fin r,
      (colorClassOn V (Function.update c h col) j).card =
        (colorClassOn (V.erase h) c j).card + (if j = col then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    by_cases huh : u = h
    · subst huh
      have hvh : v ≠ u := (G.ne_of_adj huv).symm
      rw [Function.update_self, Function.update_of_ne hvh]
      exact (hfree v ((mem_nbrsIn G).mpr ⟨hv, huv⟩)).symm
    · by_cases hvh : v = h
      · subst hvh
        rw [Function.update_of_ne huh, Function.update_self]
        exact hfree u ((mem_nbrsIn G).mpr ⟨hu, huv.symm⟩)
      · rw [Function.update_of_ne huh, Function.update_of_ne hvh]
        exact hprop u (Finset.mem_erase.mpr ⟨huh, hu⟩) v (Finset.mem_erase.mpr ⟨hvh, hv⟩) huv
  · intro j
    have hsplit : colorClassOn V (Function.update c h col) j =
        (if j = col then insert h (colorClassOn (V.erase h) c j) else colorClassOn (V.erase h) c j) := by
      ext x
      by_cases hxj : j = col
      · simp only [eq_true hxj, ↓reduceIte, colorClassOn, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_erase]
        by_cases hxh : x = h
        · subst hxh; simp [hhV, hxj]
        · simp [hxh]
      · simp only [eq_false hxj, ↓reduceIte, colorClassOn, Finset.mem_filter, Finset.mem_erase]
        by_cases hxh : x = h
        · subst hxh; simp [Ne.symm hxj]
        · simp [hxh]
    rw [hsplit]
    by_cases hj : j = col
    · simp only [eq_true hj, ↓reduceIte]
      exact Finset.card_insert_of_notMem (fun hm => (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl)
    · simp only [eq_false hj, ↓reduceIte, add_zero]

/-- Walk the hole along a vertex list `h :: rest`, stopping immediately if a free color is found.
Returns `Sum.inl (c', col)` when filled with `col`, or `Sum.inr (c', h_end)` if no free color was found. -/
def walkHoleAlong (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) :
    (Fin N → Fin r) → Fin N → List (Fin N) → ((Fin N → Fin r) × Fin r) ⊕ ((Fin N → Fin r) × Fin N)
  | c, h, [] =>
    match findFreeColor G V r c h with
    | some col => Sum.inl (Function.update c h col, col)
    | none => Sum.inr (c, h)
  | c, h, w :: rest =>
    match findFreeColor G V r c h with
    | some col => Sum.inl (Function.update c h col, col)
    | none => walkHoleAlong G V r (slideHole c h w) w rest

lemma walkHoleAlong_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) :
    ∀ (rest : List (Fin N)) (h : Fin N) (c : Fin N → Fin r),
      IsWalkIn G V (h :: rest) →
      (∀ (i : ℕ) (hi : i < rest.length), degIn G V ((h :: rest)[i]'(by simp; omega)) ≤ r) →
      IsProperOn G (V.erase h) r c →
      match walkHoleAlong G V r c h rest with
      | Sum.inl (c', col) =>
        IsProperOn G V r c' ∧
        ∀ j : Fin r, (colorClassOn V c' j).card =
          (colorClassOn (V.erase h) c j).card + (if j = col then 1 else 0)
      | Sum.inr (c', hend) =>
        hend = (h :: rest)[rest.length]'(by simp) ∧
        IsProperOn G (V.erase hend) r c' ∧
        findFreeColor G V r c' hend = none ∧
        (∀ x, x ∉ h :: rest → c' x = c x) ∧
        ∀ j : Fin r, (colorClassOn (V.erase hend) c' j).card = (colorClassOn (V.erase h) c j).card := by
  intro rest
  induction rest with
  | nil =>
    intro h c hwalk _ hprop
    have hhV : h ∈ V := hwalk.1 h List.mem_cons_self
    dsimp only [walkHoleAlong]
    have hspec := findFreeColor_spec G V r c h
    cases hf : findFreeColor G V r c h with
    | some col =>
      rw [hf] at hspec
      exact fillHole_spec G hhV hprop hspec
    | none =>
      exact ⟨rfl, hprop, hf, fun _ _ => rfl, fun _ => rfl⟩
  | cons w tl ih =>
    intro h c hwalk hdeg hprop
    have hhV : h ∈ V := hwalk.1 h List.mem_cons_self
    have hwV : w ∈ V := hwalk.1 w (List.mem_cons_of_mem h List.mem_cons_self)
    have hhw : G.Adj h w := hwalk.2 0 (by simp)
    dsimp only [walkHoleAlong]
    have hspec := findFreeColor_spec G V r c h
    cases hf : findFreeColor G V r c h with
    | some col =>
      rw [hf] at hspec
      exact fillHole_spec G hhV hprop hspec
    | none =>
      have hdegh : degIn G V h ≤ r := hdeg 0 (by simp)
      obtain ⟨hprop', hother', _, hcards'⟩ := slideHole_spec G hhV hwV hhw hprop hf hdegh
      have hwalk_tl : IsWalkIn G V (w :: tl) :=
        ⟨fun x hx => hwalk.1 x (List.mem_cons_of_mem h hx),
         fun i hi => hwalk.2 (i + 1) (by simp at hi ⊢; omega)⟩
      have hdeg_tl : ∀ (i : ℕ) (hi : i < tl.length), degIn G V ((w :: tl)[i]'(by simp; omega)) ≤ r :=
        fun i hi => hdeg (i + 1) (by simp; omega)
      have hrec := ih w (slideHole c h w) hwalk_tl hdeg_tl hprop'
      cases hres : walkHoleAlong G V r (slideHole c h w) w tl with
      | inl p =>
        rw [hres] at hrec
        exact ⟨hrec.1, fun j => by rw [hrec.2 j, hcards' j]⟩
      | inr p =>
        rw [hres] at hrec
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun x hx => ?_, fun j => by rw [hrec.2.2.2.2 j, hcards' j]⟩
        have hxh : x ≠ h := fun heq => hx (heq ▸ List.mem_cons_self)
        have hxtl : x ∉ w :: tl := fun hm => hx (List.mem_cons_of_mem h hm)
        rw [hrec.2.2.2.1 x hxtl, hother' x hxh]

/-- Exact value of the coloring produced by pure hole sliding along a list `h :: rest` when
every step is blocked (no free color found). -/
def pureSlideAlong {r : ℕ} : (Fin N → Fin r) → Fin N → List (Fin N) → Fin N → Fin r
  | c, _, [] => c
  | c, h, w :: rest => pureSlideAlong (slideHole c h w) w rest

lemma walkHoleAlong_inr_eq_pureSlide (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) :
    ∀ (rest : List (Fin N)) (h : Fin N) (c c' : Fin N → Fin r) (hend : Fin N),
      walkHoleAlong G V r c h rest = Sum.inr (c', hend) →
      c' = pureSlideAlong c h rest := by
  intro rest
  induction rest with
  | nil =>
    intro h c c' hend hres
    simp only [walkHoleAlong] at hres
    cases hf : findFreeColor G V r c h with
    | some _ => rw [hf] at hres; cases hres
    | none => rw [hf] at hres; cases hres; rfl
  | cons w tl ih =>
    intro h c c' hend hres
    simp only [walkHoleAlong] at hres
    cases hf : findFreeColor G V r c h with
    | some _ => rw [hf] at hres; cases hres
    | none =>
      rw [hf] at hres
      exact ih w (slideHole c h w) c' hend hres

/-- Exact effect of `pureSlideAlong` on a nodup prefix `v_0, v_1, ..., v_k` followed by `v_0`:
for every `0 ≤ j < k`, the new color at `v_{j+1}` equals the old color at `v_{j+2}` (mod `k`,
with `v_k` receiving the old color at `v_1`), while vertices outside `{v_0, ..., v_k}` are unchanged. -/
lemma pureSlideAlong_nodup_prefix {r : ℕ} :
    ∀ (l : List (Fin N)) (h : Fin N) (c : Fin N → Fin r),
      (h :: l).Nodup →
      (∀ x, x ∉ h :: l → pureSlideAlong c h l x = c x) ∧
      (∀ (j : ℕ) (hj : j < l.length),
        pureSlideAlong c h l ((h :: l)[j]'(by simp; omega)) = c (l[j]'hj)) := by
  intro l
  induction l with
  | nil =>
    intro h c _
    exact ⟨fun _ _ => rfl, fun _ hj => by simp at hj⟩
  | cons w tl ih =>
    intro h c hnodup
    have hnot : h ∉ w :: tl := (List.nodup_cons.mp hnodup).1
    have hnodup_tl : (w :: tl).Nodup := (List.nodup_cons.mp hnodup).2
    have hrec := ih w (slideHole c h w) hnodup_tl
    refine ⟨fun x hx => ?_, fun j hj => ?_⟩
    · have hxh : x ≠ h := fun heq => hx (heq ▸ List.mem_cons_self)
      have hxtl : x ∉ w :: tl := fun hm => hx (List.mem_cons_of_mem h hm)
      dsimp only [pureSlideAlong]
      rw [hrec.1 x hxtl, slideHole, Function.update_of_ne hxh]
    · dsimp only [pureSlideAlong]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [hrec.1 h hnot, slideHole, Function.update_self]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        rw [hrec.2 j' (by simp at hj; omega)]
        have hne : tl[j']'(by simp at hj; omega) ≠ h := fun heq =>
          hnot (heq ▸ List.mem_cons_of_mem w (List.getElem_mem (by simp at hj; omega)))
        rw [slideHole, Function.update_of_ne hne]

/-- Exact cyclic shift of colors after one full circuit `[v_0, v_1, ..., v_{ℓ-1}, v_0]`. -/
lemma pureSlideAlong_cycle_shift {r : ℕ} {cyc : List (Fin N)} (h4 : 4 ≤ cyc.length)
    (hnodup : cyc.Nodup) (c : Fin N → Fin r) :
    let v0 := cyc[0]'(by omega)
    let c' := pureSlideAlong c v0 (cyc.tail ++ [v0])
    (∀ x, x ∉ cyc → c' x = c x) ∧
    (∀ (j : ℕ) (hj : j < cyc.length - 1),
      c' (cyc[j + 1]'(by omega)) = c (cyc[(j + 1) % (cyc.length - 1) + 1]'(by
        have := Nat.mod_lt (j + 1) (show 0 < cyc.length - 1 by omega); omega))) := by
  obtain ⟨v0, tl, hcyc⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < cyc.length))
  subst hcyc
  simp only [List.length_cons] at h4
  have htl_len : 3 ≤ tl.length := by omega
  have hsplit : ∀ (m : List (Fin N)) (a : Fin N) (col : Fin N → Fin r) (hm : m ≠ []),
      pureSlideAlong col a (m ++ [v0]) =
        slideHole (pureSlideAlong col a m) (m.getLast hm) v0 := by
    intro m
    induction m with
    | nil => intro _ _ h; exact absurd rfl h
    | cons b rest ihm =>
      intro a col _
      cases rest with
      | nil => simp [pureSlideAlong]
      | cons d rest' =>
        simp only [List.cons_append, pureSlideAlong]
        exact ihm b (slideHole col a b) (List.cons_ne_nil d rest')
  have htl_ne : tl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpref := pureSlideAlong_nodup_prefix tl v0 c hnodup
  set c1 := pureSlideAlong c v0 tl
  set vlast := tl.getLast htl_ne
  have hvlast_eq : vlast = tl[tl.length - 1]'(by omega) := List.getLast_eq_getElem htl_ne
  have hceq : pureSlideAlong c v0 (tl ++ [v0]) = slideHole c1 vlast v0 :=
    hsplit tl v0 c htl_ne
  have hv0_not_tl : v0 ∉ tl := (List.nodup_cons.mp hnodup).1
  have hnodup_tl : tl.Nodup := (List.nodup_cons.mp hnodup).2
  have hc1_v0 : c1 v0 = c (tl[0]'(by omega)) := by
    simpa [c1] using hpref.2 0 (by omega)
  dsimp only
  simp only [List.tail_cons, List.getElem_cons_zero]
  rw [hceq]
  refine ⟨fun x hx => ?_, fun j hj => ?_⟩
  · have hxnot : x ∉ v0 :: tl := hx
    have hxvlast : x ≠ vlast := fun heq => hxnot (heq ▸ List.mem_cons_of_mem v0 (List.getLast_mem htl_ne))
    rw [slideHole, Function.update_of_ne hxvlast]
    exact hpref.1 x hxnot
  · simp only [List.length_cons, Nat.add_sub_cancel] at hj ⊢
    simp only [List.getElem_cons_succ]
    by_cases hjlast : j + 1 < tl.length
    · have hne : tl[j]'hj ≠ vlast := by
        rw [hvlast_eq]
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hnodup_tl
        have := congrArg Fin.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨tl.length - 1, by omega⟩) heq)
        dsimp only at this
        omega
      rw [slideHole, Function.update_of_ne hne]
      have hstep := hpref.2 (j + 1) hjlast
      simp only [List.getElem_cons_succ] at hstep
      rw [hstep]
      congr 1; congr 1; exact (Nat.mod_eq_of_lt hjlast).symm
    · have hjeq : j = tl.length - 1 := by omega
      have heq_vlast : tl[j]'hj = vlast := by rw [hvlast_eq]; congr 1
      rw [heq_vlast, slideHole, Function.update_self, hc1_v0]
      congr 1; congr 1; rw [show j + 1 = tl.length by omega, Nat.mod_self]

/-- Perform up to `fuel` circuits around a designated even cycle `cyc` starting with hole at `cyc[0]`. -/
def rotateCycleLoop (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (cyc : List (Fin N)) (v0 : Fin N) :
    ℕ → (Fin N → Fin r) → Option ((Fin N → Fin r) × Fin r)
  | 0, _ => none
  | fuel + 1, c =>
    match walkHoleAlong G V r c v0 (cyc.tail ++ [v0]) with
    | Sum.inl res => some res
    | Sum.inr (c', _) => rotateCycleLoop G V r cyc v0 fuel c'

/-- **Proof of the Cycle-Rotation Argument in Lemma 7.2**: After at most `cyc.length - 1` circuits
around a designated even cycle in an `r`-regular component, a free color MUST be found. -/
lemma rotateCycleLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {cyc : List (Fin N)} {c0 : Fin N → Fin r}
    (hcyc : IsDesignatedEvenCycle G V cyc)
    (hreg : ∀ x ∈ cyc, degIn G V x = r)
    (hprop0 : IsProperOn G (V.erase (cyc[0]'(by have := hcyc.1; omega))) r c0) :
    ∃ c' col, rotateCycleLoop G V r cyc (cyc[0]'(by have := hcyc.1; omega)) (cyc.length - 1) c0 =
        some (c', col) ∧
      IsProperOn G V r c' ∧
      ∀ j : Fin r, (colorClassOn V c' j).card =
        (colorClassOn (V.erase (cyc[0]'(by have := hcyc.1; omega))) c0 j).card +
          (if j = col then 1 else 0) := by
  obtain ⟨h4, heven, hnodup, hsub, hadj, hnochord⟩ := hcyc
  set ℓ := cyc.length
  set m := ℓ - 1
  set v0 := cyc[0]'(by omega)
  have hm_pos : 3 ≤ m := by omega
  have hm_odd : m % 2 = 1 := by omega
  have hcons_cyc : v0 :: cyc.tail = cyc := by
    obtain ⟨a, tl, hc⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < cyc.length))
    have hav : v0 = a := by simp only [v0, hc, List.getElem_cons_zero]
    simp [hc, hav]
  have hwalk_cyc : IsWalkIn G V (v0 :: (cyc.tail ++ [v0])) := by
    have heq_list : v0 :: (cyc.tail ++ [v0]) = cyc ++ [v0] := by
      rw [← List.cons_append, hcons_cyc]
    rw [heq_list]
    refine isWalkIn_append ⟨hsub, fun i hi => ?_⟩
      ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact hsub v0 (List.getElem_mem (by omega)),
       fun i hi => by simp at hi⟩ ?_
    · have h1 := hadj i (by omega)
      have hR : cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = cyc[i + 1]'hi := by
        congr 1; exact Nat.mod_eq_of_lt hi
      rwa [hR] at h1
    · intro _ _
      have h1 := hadj (ℓ - 1) (by omega)
      have hR : cyc[(ℓ - 1 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = v0 := by
        simp only [v0]; congr 1; rw [show ℓ - 1 + 1 = cyc.length by omega, Nat.mod_self]
      rw [hR] at h1
      simpa [ℓ] using h1
  have hdeg_cyc : ∀ (i : ℕ) (hi : i < (cyc.tail ++ [v0]).length),
      degIn G V ((v0 :: (cyc.tail ++ [v0]))[i]'(by simp only [List.length_cons]; omega)) ≤ r := by
    intro i hi
    have hmem : (v0 :: (cyc.tail ++ [v0]))[i]'(by simp only [List.length_cons]; omega) ∈ cyc := by
      have heq_list : v0 :: (cyc.tail ++ [v0]) = cyc ++ [v0] := by
        rw [← List.cons_append, hcons_cyc]
      have hm : (v0 :: (cyc.tail ++ [v0]))[i]'(by simp only [List.length_cons]; omega) ∈ cyc ++ [v0] :=
        heq_list ▸ List.getElem_mem (l := v0 :: (cyc.tail ++ [v0])) (n := i) (by simp only [List.length_cons]; omega)
      rw [List.mem_append] at hm
      rcases hm with h | h
      · exact h
      · rw [List.mem_singleton.mp h]; exact List.getElem_mem (by omega)
    exact le_of_eq (hreg _ hmem)
  -- Track the state `(t, c_t)` after `t` unsuccessful circuits:
  -- `c_t` agrees with `c0` outside `cyc`, and `c_t (cyc[j+1]) = c0 (cyc[(j + t) % m + 1])`!
  -- First prove an auxiliary lemma over `k ≤ m` steps starting from `t`!
  suffices ∀ (k t : ℕ) (ct : Fin N → Fin r),
      t + k = m →
      IsProperOn G (V.erase v0) r ct →
      (∀ col : Fin r, (colorClassOn (V.erase v0) ct col).card = (colorClassOn (V.erase v0) c0 col).card) →
      (∀ x, x ∉ cyc → ct x = c0 x) →
      (∀ (j : ℕ) (hj : j < m), ct (cyc[j + 1]'(by omega)) = c0 (cyc[(j + t) % m + 1]'(by
        have := Nat.mod_lt (j + t) (by omega : 0 < m); omega))) →
      (∀ (s : ℕ), s < t →
        findFreeColor G V r (fun x => if x ∉ cyc then c0 x else c0 (cyc[((cyc.idxOf x - 1) + s) % m + 1]'(by
          have := Nat.mod_lt ((cyc.idxOf x - 1) + s) (by omega : 0 < m); omega))) v0 = none) →
      ∃ c' col, rotateCycleLoop G V r cyc v0 k ct = some (c', col) ∧
        IsProperOn G V r c' ∧
        ∀ j : Fin r, (colorClassOn V c' j).card =
          (colorClassOn (V.erase v0) c0 j).card + (if j = col then 1 else 0) by
    refine this m 0 c0 (by omega) hprop0 (fun _ => rfl) (fun _ _ => rfl) ?_ (fun _ h => by omega)
    intro j hj; simp [Nat.mod_eq_of_lt hj]
  intro k
  induction k with
  | zero =>
    intro t ct htk _ _ _ _ hblocked
    -- Here `t = m` and EVERY rotation `s < m` was blocked at `v0`! Derive a parity contradiction!
    exfalso
    have htm : t = m := by omega
    -- Define the initial color word `w(j) = c0(cyc[j + 1])` for `j < m`
    let w : ℕ → Fin r := fun j => c0 (cyc[j % m + 1]'(by
      have := Nat.mod_lt j (by omega : 0 < m); omega))
    let f : ℕ → Fin N → Fin r := fun s x =>
      if x ∉ cyc then c0 x
      else c0 (cyc[((cyc.idxOf x - 1) + s) % m + 1]'(by
        have := Nat.mod_lt ((cyc.idxOf x - 1) + s) (by omega : 0 < m); omega))
    -- Note `cyc[1]` and `cyc[m]` are distinct neighbors of `v0` in `V`
    set v1 := cyc[1]'(by omega)
    set vm := cyc[m]'(by omega)
    have hv1_nbr : v1 ∈ nbrsIn G V v0 :=
      (mem_nbrsIn G).mpr ⟨hsub v1 (List.getElem_mem (by omega)), by
        have h := hadj 0 (by omega)
        have hR : cyc[(0 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = v1 := by
          simp only [v1]; congr 1; exact Nat.mod_eq_of_lt (by omega)
        rwa [hR] at h⟩
    have hvm_nbr : vm ∈ nbrsIn G V v0 :=
      (mem_nbrsIn G).mpr ⟨hsub vm (List.getElem_mem (by omega)), by
        have h := hadj m (by omega)
        have hR : cyc[(m + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = v0 := by
          simp only [v0]; congr 1; rw [show m + 1 = cyc.length by omega, Nat.mod_self]
        rw [hR] at h; exact h.symm⟩
    have hv1_ne_vm : v1 ≠ vm := by
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hval := congrArg Fin.val (hinj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨m, by omega⟩) heq)
      dsimp only at hval
      omega
    -- Every neighbor `y ∈ nbrsIn G V v0` other than `v1, vm` is NOT in `cyc` (by `hnochord`)!
    have hout_not_cyc : ∀ y ∈ nbrsIn G V v0, y ≠ v1 → y ≠ vm → y ∉ cyc := by
      intro y hy hy1 hym hycyc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hycyc
      rcases hnochord i hi ((mem_nbrsIn G).mp hy).2 with rfl | rfl
      · exact hy1 rfl
      · exact hym rfl
    -- Compute `f s v1 = w s` and `f s vm = w (m - 1 + s)` for all `s`!
    have hf_v1 : ∀ s, f s v1 = w s := by
      intro s
      have hv1_mem : v1 ∈ cyc := List.getElem_mem (by omega)
      have hidx : cyc.idxOf v1 = 1 := List.Nodup.idxOf_getElem hnodup 1 (by omega)
      simp only [f, w, hv1_mem, not_true_eq_false, ↓reduceIte, hidx, Nat.sub_self, Nat.zero_add]
    have hf_vm : ∀ s, f s vm = w (m - 1 + s) := by
      intro s
      have hvm_mem : vm ∈ cyc := List.getElem_mem (by omega)
      have hidx : cyc.idxOf vm = m := List.Nodup.idxOf_getElem hnodup m (by omega)
      simp only [f, w, hvm_mem, not_true_eq_false, ↓reduceIte, hidx]
    -- At every `s < m`, `f s` is surjective & injective on `nbrsIn G V v0` (which has size `r`),
    -- and agrees with `c0` on `Out := (nbrsIn G V v0).erase v1 |>.erase vm`!
    set a := w 0
    set b := w (m - 1)
    have hdeg_v0 : degIn G V v0 = r := hreg v0 (List.getElem_mem (by omega))
    -- At `s = 0`: `f 0 v1 = a`, `f 0 vm = b`, so `a ≠ b` and `{a, b}` is disjoint from `c0 '' Out`!
    have hinj0 : ∀ y ∈ nbrsIn G V v0, ∀ z ∈ nbrsIn G V v0, f 0 y = f 0 z → y = z :=
      (no_free_color_inj G (hblocked 0 (by omega)) (le_of_eq hdeg_v0)).2
    have hab : a ≠ b := by
      intro heq
      have := hinj0 v1 hv1_nbr vm hvm_nbr (by rw [hf_v1 0, hf_vm 0]; simpa [a, b] using heq)
      exact hv1_ne_vm this
    have hout_avoid : ∀ y ∈ nbrsIn G V v0, y ≠ v1 → y ≠ vm → c0 y ≠ a ∧ c0 y ≠ b := by
      intro y hy hy1 hym
      have hynot := hout_not_cyc y hy hy1 hym
      have hfy0 : f 0 y = c0 y := by simp [f, hynot]
      constructor
      · intro hya
        exact hy1 (hinj0 y hy v1 hv1_nbr (by rw [hfy0, hf_v1 0]; exact hya))
      · intro hyb
        exact hym (hinj0 y hy vm hvm_nbr (by rw [hfy0, hf_vm 0]; simpa [b] using hyb))
    -- For every `s < m`, both `a` and `b` must appear in `{f s v1, f s vm}` = `{w s, w (m - 1 + s)}`!
    have hpair : ∀ s, s < m → (w s = a ∧ w (m - 1 + s) = b) ∨ (w s = b ∧ w (m - 1 + s) = a) := by
      intro s hs
      have hnone := hblocked s (by omega)
      have hsurj := findFreeColor_spec G V r (f s) v0
      rw [hnone] at hsurj
      obtain ⟨ya, hya_nbr, hya_col⟩ := hsurj a
      obtain ⟨yb, hyb_nbr, hyb_col⟩ := hsurj b
      have hya_end : ya = v1 ∨ ya = vm := by
        by_contra hneither
        push Not at hneither
        have hnot := hout_not_cyc ya hya_nbr hneither.1 hneither.2
        have hval : f s ya = c0 ya := by simp [f, hnot]
        rw [hval] at hya_col
        exact (hout_avoid ya hya_nbr hneither.1 hneither.2).1 hya_col
      have hyb_end : yb = v1 ∨ yb = vm := by
        by_contra hneither
        push Not at hneither
        have hnot := hout_not_cyc yb hyb_nbr hneither.1 hneither.2
        have hval : f s yb = c0 yb := by simp [f, hnot]
        rw [hval] at hyb_col
        exact (hout_avoid yb hyb_nbr hneither.1 hneither.2).2 hyb_col
      rcases hya_end with rfl | rfl <;> rcases hyb_end with rfl | rfl
      · exact absurd (hya_col.symm.trans hyb_col) hab
      · left; exact ⟨by rw [← hf_v1 s]; exact hya_col, by rw [← hf_vm s]; exact hyb_col⟩
      · right; exact ⟨by rw [← hf_v1 s]; exact hyb_col, by rw [← hf_vm s]; exact hya_col⟩
      · exact absurd (hya_col.symm.trans hyb_col) hab
    -- Note `w (m - 1 + s) = w (s - 1)` for `1 ≤ s < m`!
    -- Therefore for all `0 ≤ j < m - 1`, `{w (j + 1), w j} = {a, b}` so `w (j + 1) ≠ w j` and `w j ∈ {a, b}`!
    have hstep_alt : ∀ j, j + 1 < m →
        (w j = a → w (j + 1) = b) ∧ (w j = b → w (j + 1) = a) := by
      intro j hj
      have hp := hpair (j + 1) hj
      have hmod_eq : (m - 1 + (j + 1)) % m = j % m := by
        rw [show m - 1 + (j + 1) = j + m by omega, Nat.add_mod_right]
      have hweq : w (m - 1 + (j + 1)) = w j := by simp only [w, hmod_eq]
      rw [hweq] at hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h => absurd (h.symm.trans h2) hab, fun _ => h1⟩
      · exact ⟨fun _ => h1, fun h => absurd (h.symm.trans h2) hab.symm⟩
    have halt : ∀ j, j < m → w j = if j % 2 = 0 then a else b := by
      intro j
      induction j with
      | zero => intro _; simp [a]
      | succ j' ihj =>
        intro hj
        have hprev := ihj (by omega)
        have hst := hstep_alt j' hj
        by_cases hev : j' % 2 = 0
        · simp only [eq_true hev, ↓reduceIte] at hprev
          have hodd' : (j' + 1) % 2 ≠ 0 := by omega
          simp only [eq_false hodd', ↓reduceIte]
          exact hst.1 hprev
        · simp only [eq_false hev, ↓reduceIte] at hprev
          have hev' : (j' + 1) % 2 = 0 := by omega
          simp only [eq_true hev', ↓reduceIte]
          exact hst.2 hprev
    -- Since `m` is odd (`m % 2 = 1`), `m - 1` is EVEN, so `w (m - 1) = a`, contradicting `a ≠ b = w (m - 1)`!
    have hlast := halt (m - 1) (by omega)
    have hmeven : (m - 1) % 2 = 0 := by omega
    simp only [eq_true hmeven, ↓reduceIte] at hlast
    exact hab hlast.symm
  | succ k ih =>
    intro t ct htk hpropt hcardst houtt hvalst hblocked
    dsimp only [rotateCycleLoop]
    have hwspec := walkHoleAlong_spec G V r (cyc.tail ++ [v0]) v0 ct hwalk_cyc hdeg_cyc hpropt
    cases hres : walkHoleAlong G V r ct v0 (cyc.tail ++ [v0]) with
    | inl res =>
      rw [hres] at hwspec
      exact ⟨res.1, res.2, rfl, hwspec.1, fun j => by rw [hwspec.2 j, hcardst j]⟩
    | inr res =>
      rw [hres] at hwspec
      obtain ⟨hend_eq, hprop', _, _, hcards'⟩ := hwspec
      have hv0_end : res.2 = v0 := by
        rw [hend_eq]
        have hlen : (cyc.tail ++ [v0]).length = cyc.tail.length + 1 := by simp
        simp only [List.getElem_cons_succ, hlen]
        rw [List.getElem_append_right (by omega)]
        simp
      rw [hv0_end] at hprop' hcards'
      -- Also `findFreeColor G V r ct v0 = none` (otherwise `walkHoleAlong` would have returned `Sum.inl` on step 0!)
      have hct_none : findFreeColor G V r ct v0 = none := by
        cases htail : cyc.tail ++ [v0] with
        | nil => simp at htail
        | cons w tl =>
          rw [htail] at hres
          simp only [walkHoleAlong] at hres
          cases hf : findFreeColor G V r ct v0 with
          | some _ => rw [hf] at hres; cases hres
          | none => rfl
      -- Compute `res.1 = pureSlideAlong ct v0 (cyc.tail ++ [v0])`
      have hpure := walkHoleAlong_inr_eq_pureSlide G V r (cyc.tail ++ [v0]) v0 ct res.1 res.2 hres
      obtain ⟨hout_step, hshift_step⟩ := pureSlideAlong_cycle_shift h4 hnodup ct
      -- Prove `ct` agrees on `nbrsIn G V v0` with the canonical rotation function `f t`
      have hft_none : findFreeColor G V r (fun x => if x ∉ cyc then c0 x else c0 (cyc[((cyc.idxOf x - 1) + t) % m + 1]'(by
          have := Nat.mod_lt ((cyc.idxOf x - 1) + t) (by omega : 0 < m); omega))) v0 = none := by
        -- Show `ct` and `f t` take identical values on EVERY `y ∈ nbrsIn G V v0`!
        have heq_on_nbrs : ∀ y ∈ nbrsIn G V v0,
            (if y ∉ cyc then c0 y else c0 (cyc[((cyc.idxOf y - 1) + t) % m + 1]'(by
              have := Nat.mod_lt ((cyc.idxOf y - 1) + t) (by omega : 0 < m); omega))) = ct y := by
          intro y hy
          by_cases hycyc : y ∈ cyc
          · simp only [hycyc, not_true_eq_false, ↓reduceIte]
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hycyc
            have hi0 : i ≠ 0 := fun h0 => by
              subst h0; exact G.loopless.irrefl v0 ((mem_nbrsIn G).mp hy).2
            have hidx : cyc.idxOf cyc[i] = i := List.Nodup.idxOf_getElem hnodup i hi
            have hval := hvalst (i - 1) (by omega)
            have hi_eq : i - 1 + 1 = i := by omega
            simp only [hidx]
            rw [← hval]
            congr 2
          · simp only [hycyc, not_false_eq_true, ↓reduceIte]
            exact (houtt y hycyc).symm
        unfold findFreeColor at hct_none ⊢
        have hfn_eq : (fun col : Fin r => decide (∀ y ∈ nbrsIn G V v0,
            (if y ∉ cyc then c0 y else c0 (cyc[((cyc.idxOf y - 1) + t) % m + 1]'(by
              have := Nat.mod_lt ((cyc.idxOf y - 1) + t) (by omega : 0 < m); omega))) ≠ col)) =
            (fun col : Fin r => decide (∀ y ∈ nbrsIn G V v0, ct y ≠ col)) := by
          funext col
          congr 1; apply propext
          exact ⟨fun h y hy => by rw [← heq_on_nbrs y hy]; exact h y hy,
                 fun h y hy => by rw [heq_on_nbrs y hy]; exact h y hy⟩
        rw [hfn_eq]
        exact hct_none
      -- Apply IH at `(k, t + 1, res.1)`!
      refine ih (t + 1) res.1 (by omega) hprop'
        (fun col => by rw [hcards' col, hcardst col])
        (fun x hx => by rw [hpure, hout_step x hx, houtt x hx])
        (fun j hj => ?_)
        (fun s hs => ?_)
      · rw [hpure, hshift_step j hj, hvalst ((j + 1) % m) (Nat.mod_lt _ (by omega))]
        congr 2
        have hmod : ((j + 1) % m + t) % m = (j + (t + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 t]
        rw [hmod]
      · by_cases hst : s < t
        · exact hblocked s hst
        · have heq : s = t := by omega
          subst heq; exact hft_none

/-- **Lemma 7.2 (`lem:hole`)**: Move a hole `h0 ∈ V` (`degIn G V h0 ≤ r`) to restore properness
on all of `V` while only filling color `col` (leaving all other colored-vertex totals unchanged). -/
def moveHole (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (h0 : Fin N) (c : Fin N → Fin r) : (Fin N → Fin r) × Fin r :=
  let Comp := compOf G V h0
  let Low := Comp.filter (fun x => degIn G V x < r)
  if Low.Nonempty then
    match bfsShortestPath G Comp {h0} Low with
    | some (_ :: rest) =>
      match walkHoleAlong G V r c h0 rest with
      | Sum.inl res => res
      | Sum.inr _ => (c, c h0)
    | _ => (c, c h0)
  else
    let cyc := findDesignatedEvenCycle G Comp
    match cyc with
    | [] => (c, c h0)
    | v0 :: _ =>
      match bfsShortestPath G Comp {h0} {v0} with
      | some (_ :: rest) =>
        match walkHoleAlong G V r c h0 rest with
        | Sum.inl res => res
        | Sum.inr (c1, _) =>
          match rotateCycleLoop G V r cyc v0 (cyc.length - 1) c1 with
          | some res => res
          | none => (c, c h0)
      | _ => (c, c h0)

/-- **Proof of Lemma 7.2 (`lem:hole`)**: `moveHole` always succeeds for `3 ≤ r`,
`HasOreOn G V (2 * r)`, `K_{r+1}`-free on `V`, `h0 ∈ V`, `degIn G V h0 ≤ r`,
`IsProperOn G (V.erase h0) r c`. -/
theorem moveHole_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} {h0 : Fin N} {c : Fin N → Fin r}
    (hr : 3 ≤ r) (hOre : HasOreOn G V (2 * r))
    (hKfree : ∀ Q : Finset (Fin N), Q ⊆ V → Q.card = r + 1 → ¬ IsCliqueIn G Q)
    (hh0 : h0 ∈ V) (hdegh0 : degIn G V h0 ≤ r) (hprop : IsProperOn G (V.erase h0) r c) :
    let (c', col) := moveHole G V r h0 c
    IsProperOn G V r c' ∧
    ∀ j : Fin r, (colorClassOn V c' j).card =
      (colorClassOn (V.erase h0) c j).card + (if j = col then 1 else 0) := by
  unfold moveHole
  set Comp := compOf G V h0
  set Low := Comp.filter (fun x => degIn G V x < r)
  have hCompSub : Comp ⊆ V := compOf_subset G V h0
  have hh0Comp : h0 ∈ Comp := compOf_self_mem G hh0
  have hCompClosed : ∀ x ∈ Comp, ∀ y ∈ V, G.Adj x y → y ∈ Comp := compOf_closed G hh0
  have hCompConn : ∀ x ∈ Comp, ∀ y ∈ Comp, ReachIn G Comp x y := by
    have hreach_in_Comp : ∀ {a b : Fin N}, a ∈ Comp → ReachIn G V a b → ReachIn G Comp a b := by
      intro a b ha hrb
      induction hrb with
      | refl _ => exact ReachIn.refl ha
      | @step q u _ huV hqu ih =>
        have hqC : q ∈ Comp := by
          cases ih with
          | refl h => exact h
          | step _ h _ => exact h
        exact ReachIn.step ih (hCompClosed q hqC u huV hqu) hqu
    intro x hx y hy
    exact hreach_in_Comp hx (reachIn_trans (reachIn_symm ((mem_compOf_iff G hh0 x).mp hx))
      ((mem_compOf_iff G hh0 y).mp hy))
  have hdeg_comp : ∀ x ∈ Comp, degIn G Comp x = degIn G V x := by
    intro x hx
    unfold degIn; congr 1; ext y
    rw [mem_nbrsIn, mem_nbrsIn]
    exact ⟨fun ⟨hy, hxy⟩ => ⟨hCompSub hy, hxy⟩, fun ⟨hy, hxy⟩ => ⟨hCompClosed x hx y hy hxy, hxy⟩⟩
  dsimp only
  split_ifs with hLowNe
  · -- Case 1: `Low` is nonempty → walk along shortest path from `h0` to `Low`!
    have hbfs_spec := bfsShortestPath_spec G Comp {h0} Low
    cases hbfs : bfsShortestPath G Comp {h0} Low with
    | none =>
      rw [hbfs] at hbfs_spec
      exfalso
      obtain ⟨w, hwLow⟩ := hLowNe
      exact hbfs_spec h0 (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self h0, hh0Comp⟩) w hwLow
        (hCompConn h0 hh0Comp w (Finset.mem_filter.mp hwLow).1)
    | some p =>
      rw [hbfs] at hbfs_spec
      obtain ⟨hpath, hplen1, hp0S, hplastLow, hmin⟩ := hbfs_spec
      have hno_early_Low := (shortest_walk_properties hpath.2 hplen1 hp0S hplastLow hmin).2.2.2
      cases hp : p with
      | nil => simp [hp] at hplen1
      | cons a rest =>
        have ha_eq : a = h0 := by
          have := Finset.mem_singleton.mp hp0S
          simpa [hp] using this
        subst a
        -- Show every strictly earlier vertex `p[i]` (`i < rest.length`) has `degIn G V p[i] ≤ r`!
        have hdeg_pre : ∀ (i : ℕ) (hi : i < rest.length),
            degIn G V ((h0 :: rest)[i]'(by simp; omega)) ≤ r := by
          intro i
          induction i with
          | zero => intro _; exact hdegh0
          | succ k ihk =>
            intro hk
            have hk_lt : k < p.length := by simp [hp]; omega
            have hnotLow : p[k]'hk_lt ∉ Low := hno_early_Low k hk_lt (by simp [hp]; omega)
            have hpk_Comp : p[k]'hk_lt ∈ Comp := hpath.2.1 _ (List.getElem_mem hk_lt)
            have hpk_ge : r ≤ degIn G V (p[k]'hk_lt) := by
              by_contra hlt
              exact hnotLow (Finset.mem_filter.mpr ⟨hpk_Comp, by omega⟩)
            have hadj_k : G.Adj (p[k]'hk_lt) (p[k + 1]'(by simp [hp]; omega)) :=
              hpath.2.2 k (by simp [hp]; omega)
            have hpk1_Comp : p[k + 1]'(by simp [hp]; omega) ∈ Comp :=
              hpath.2.1 _ (List.getElem_mem (by simp [hp]; omega))
            have hsum := hOre _ (hCompSub hpk_Comp) _ (hCompSub hpk1_Comp) hadj_k
            have hidx : (h0 :: rest)[k + 1]'(by simp; omega) = p[k + 1]'(by simp [hp]; omega) := by simp [hp]
            rw [hidx]; omega
        have hwalkV : IsWalkIn G V (h0 :: rest) :=
          hp ▸ isWalkIn_mono_vertices hCompSub hpath.2
        have hwspec := walkHoleAlong_spec G V r rest h0 c hwalkV hdeg_pre hprop
        cases hw : walkHoleAlong G V r c h0 rest with
        | inl res => rw [hw] at hwspec; simpa only [hw] using hwspec
        | inr res =>
          rw [hw] at hwspec
          exfalso
          obtain ⟨hend_eq, _, hnone, _, _⟩ := hwspec
          have hend_last : res.2 = p[p.length - 1]'(by omega) := by
            rw [hend_eq]
            simp only [hp, List.length_cons, Nat.add_sub_cancel]
          have hdeg_lt : degIn G V res.2 < r := by
            rw [hend_last]; exact (Finset.mem_filter.mp hplastLow).2
          have hsome := findFreeColor_isSome_of_deg_lt G (c := res.1) hdeg_lt
          rw [hnone] at hsome; simp at hsome
  · -- Case 2: `Low = ∅` → every vertex of `Comp` has degree `≥ r`, hence `Comp` is `r`-regular!
    have hge_r : ∀ x ∈ Comp, r ≤ degIn G V x := by
      intro x hx
      by_contra hlt
      exact hLowNe ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩⟩
    have hregV : ∀ x ∈ Comp, degIn G V x = r := by
      intro x hx
      have hge := hge_r x hx
      have hpos : 0 < (nbrsIn G V x).card := by unfold degIn at hge; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      have ⟨hyV, hxy⟩ := (mem_nbrsIn G).mp hy
      have hyComp : y ∈ Comp := hCompClosed x hx y hyV hxy
      have hgey := hge_r y hyComp
      have hsum := hOre x (hCompSub hx) y hyV hxy
      omega
    have hregComp : ∀ x ∈ Comp, degIn G Comp x = r := fun x hx => by
      rw [hdeg_comp x hx]; exact hregV x hx
    have hKfreeComp : ∀ Q : Finset (Fin N), Q ⊆ Comp → Q.card = r + 1 → ¬ IsCliqueIn G Q :=
      fun Q hQ => hKfree Q (Subset.trans hQ hCompSub)
    have hcyc_spec := findDesignatedEvenCycle_spec G hr ⟨h0, hh0Comp⟩ hCompConn hregComp hKfreeComp
    set cyc := findDesignatedEvenCycle G Comp
    cases hcyc : cyc with
    | nil =>
      exfalso; have := hcyc_spec.1; rw [hcyc] at this; simp at this
    | cons v0 ctail =>
      have hv0_eq : v0 = cyc[0]'(by have := hcyc_spec.1; omega) := by simp [hcyc]
      have hv0Comp : v0 ∈ Comp := hcyc_spec.2.2.2.1 v0 (by rw [hcyc]; exact List.mem_cons_self)
      have hbfs_spec := bfsShortestPath_spec G Comp {h0} {v0}
      cases hbfs : bfsShortestPath G Comp {h0} {v0} with
      | none =>
        rw [hbfs] at hbfs_spec
        exfalso
        exact hbfs_spec h0 (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self h0, hh0Comp⟩)
          v0 (Finset.mem_singleton_self v0) (hCompConn h0 hh0Comp v0 hv0Comp)
      | some p =>
        rw [hbfs] at hbfs_spec
        obtain ⟨hpath, hplen1, hp0S, hplastV0, _⟩ := hbfs_spec
        cases hp : p with
        | nil => simp [hp] at hplen1
        | cons a rest =>
          have ha_eq : a = h0 := by
            have := Finset.mem_singleton.mp hp0S; simpa [hp] using this
          subst a
          have hwalkV : IsWalkIn G V (h0 :: rest) :=
            hp ▸ isWalkIn_mono_vertices hCompSub hpath.2
          have hdeg_p : ∀ (i : ℕ) (hi : i < rest.length),
              degIn G V ((h0 :: rest)[i]'(by simp; omega)) ≤ r := by
            intro i hi
            have hm : (h0 :: rest)[i]'(by simp; omega) ∈ Comp :=
              hpath.2.1 _ (by rw [hp]; exact List.getElem_mem (l := h0 :: rest) (n := i) (by simp; omega))
            exact le_of_eq (hregV _ hm)
          have hwspec := walkHoleAlong_spec G V r rest h0 c hwalkV hdeg_p hprop
          cases hw : walkHoleAlong G V r c h0 rest with
          | inl res => rw [hw] at hwspec; simpa only [hbfs, hp, hw] using hwspec
          | inr res =>
            rw [hw] at hwspec
            obtain ⟨hend_eq, hprop1, _, _, hcards1⟩ := hwspec
            have hres2_eq : res.2 = v0 := by
              rw [hend_eq]
              have := Finset.mem_singleton.mp hplastV0
              simpa [hp] using this
            rw [hres2_eq] at hprop1 hcards1
            have hcycV : IsDesignatedEvenCycle G V (v0 :: ctail) :=
              ⟨hcyc ▸ hcyc_spec.1, hcyc ▸ hcyc_spec.2.1, hcyc ▸ hcyc_spec.2.2.1,
               fun x hx => hCompSub (hcyc_spec.2.2.2.1 x (hcyc ▸ hx)),
               hcyc ▸ hcyc_spec.2.2.2.2.1, hcyc ▸ hcyc_spec.2.2.2.2.2⟩
            have hrot := rotateCycleLoop_spec G hcycV
              (fun x hx => hregV x (hcyc_spec.2.2.2.1 x (hcyc ▸ hx))) hprop1
            obtain ⟨c', col, hrot_eq, hprop', hcards'⟩ := hrot
            simp only [List.getElem_cons_zero] at hrot_eq hcards'
            simp only [hbfs, hp, hw, hrot_eq]
            exact ⟨hprop', fun j => by rw [hcards' j, hcards1 j]⟩

/-- **Lemma 7.2 (Edge-Insertion Form)**: Given a proper equal coloring `c` of `delEdge G u v`
on `V` (`V.card = r * s`, `3 ≤ r`, `HasOreOn G V (2 * r)`, `K_{r+1}`-free on `V`),
`holeRepairEdge` deterministically produces a proper coloring `c'` of `G` on `V` that is either
`IsEqualOn G V r c'` or `IsNearOn G V r c'`. -/
def holeRepairEdge (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (u v : Fin N) (c : Fin N → Fin r) : Fin N → Fin r :=
  if c u ≠ c v then c
  else
    let h0 := if degIn G V u ≤ degIn G V v then u else v
    (moveHole G V r h0 c).1

lemma holeRepairEdge_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r s : ℕ} {u v : Fin N} {c : Fin N → Fin r}
    (hr : 3 ≤ r) (hcard : V.card = r * s)
    (hOre : HasOreOn G V (2 * r))
    (hKfree : ∀ Q : Finset (Fin N), Q ⊆ V → Q.card = r + 1 → ¬ IsCliqueIn G Q)
    (hu : u ∈ V) (hv : v ∈ V) (huv : G.Adj u v)
    (heq : IsEqualOn (delEdge G u v) V r c) :
    IsEqualOn G V r (holeRepairEdge G V r u v c) ∨
    IsNearOn G V r (holeRepairEdge G V r u v c) := by
  unfold holeRepairEdge
  by_cases hne : c u ≠ c v
  · simp only [eq_true hne, ↓reduceIte]
    left
    refine ⟨fun x hx y hy hxy => ?_, heq.2⟩
    by_cases hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    · exact heq.1 x hx y hy ⟨hxy, hpair⟩
  · simp only [eq_false hne, ↓reduceIte]
    push Not at hne
    set h0 := if degIn G V u ≤ degIn G V v then u else v
    have hh0V : h0 ∈ V := by unfold h0; split_ifs <;> assumption
    have hsum := hOre u hu v hv huv
    have hdegh0 : degIn G V h0 ≤ r := by unfold h0; split_ifs <;> omega
    have hprop_er : IsProperOn G (V.erase h0) r c := by
      intro x hx y hy hxy
      have ⟨hxh0, hxV⟩ := Finset.mem_erase.mp hx
      have ⟨hyh0, hyV⟩ := Finset.mem_erase.mp hy
      refine heq.1 x hxV y hyV ⟨hxy, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · by_cases hle : degIn G V x ≤ degIn G V y
        · exact hxh0 (by simp [h0, hle])
        · exact hyh0 (by simp [h0, hle])
      · by_cases hle : degIn G V y ≤ degIn G V x
        · exact hyh0 (by simp [h0, hle])
        · exact hxh0 (by simp [h0, hle])
    set res := moveHole G V r h0 c
    have hmh : IsProperOn G V r res.1 ∧ ∀ j : Fin r,
        (colorClassOn V res.1 j).card = (colorClassOn (V.erase h0) c j).card + (if j = res.2 then 1 else 0) :=
      moveHole_spec G hr hOre hKfree hh0V hdegh0 hprop_er
    obtain ⟨hprop', hcards'⟩ := hmh
    have hcard_er : ∀ j : Fin r,
        (colorClassOn (V.erase h0) c j).card + (if j = c h0 then 1 else 0) = s := by
      intro j
      have heqj := equalOn_class_card (by omega : 1 ≤ r) hcard heq j
      have hsplit : colorClassOn V c j =
          if j = c h0 then insert h0 (colorClassOn (V.erase h0) c j) else colorClassOn (V.erase h0) c j := by
        ext x
        by_cases hxj : j = c h0
        · simp only [eq_true hxj, ↓reduceIte, colorClassOn, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_erase]
          by_cases hxh : x = h0
          · subst hxh; simp [hh0V, hxj]
          · simp [hxh]
        · simp only [eq_false hxj, ↓reduceIte, colorClassOn, Finset.mem_filter, Finset.mem_erase]
          by_cases hxh : x = h0
          · subst hxh; simp [Ne.symm hxj]
          · simp [hxh]
      rw [hsplit] at heqj
      by_cases hj : j = c h0
      · simp only [eq_true hj, ↓reduceIte] at heqj ⊢
        have hnotmem : h0 ∉ colorClassOn (V.erase h0) c j := fun hm =>
          (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
        rw [Finset.card_insert_of_notMem hnotmem] at heqj
        exact heqj
      · simp only [eq_false hj, ↓reduceIte, add_zero] at heqj ⊢
        exact heqj
    change IsEqualOn G V r res.1 ∨ IsNearOn G V r res.1
    by_cases hsame : res.2 = c h0
    · left
      refine ⟨hprop', fun i j => ?_⟩
      have hi := hcards' i; have hj := hcards' j
      have hci := hcard_er i; have hcj := hcard_er j
      rw [hsame] at hi hj
      omega
    · right
      refine ⟨hprop', s, c h0, res.2, Ne.symm hsame, ?_, ?_, ?_⟩
      · have h1 := hcards' (c h0); have h2 := hcard_er (c h0)
        simp only [eq_false (Ne.symm hsame), ↓reduceIte, add_zero] at h1
        simp only [↓reduceIte] at h2
        omega
      · have h1 := hcards' res.2; have h2 := hcard_er res.2
        simp only [↓reduceIte] at h1
        simp only [eq_false hsame, ↓reduceIte, add_zero] at h2
        omega
      · intro j hjS hjL
        have h1 := hcards' j; have h2 := hcard_er j
        simp only [eq_false hjL, ↓reduceIte, add_zero] at h1
        simp only [eq_false hjS, ↓reduceIte, add_zero] at h2
        omega

/-! ### 4. Constructive Brooks' Theorem Under `Θ ≤ 2r` (`r ≥ 3`, `K_{r+1}`-Free) -/

/-- Edges of `G[V]` as an ordered list of pairs `(u, v)` with `u < v`. -/
def edgesInList (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (V : Finset (Fin N)) :
    List (Fin N × Fin N) :=
  let vs := V.sort (· ≤ ·)
  vs.flatMap (fun u => vs.filterMap (fun v => if u < v ∧ G.Adj u v then some (u, v) else none))

/-- Graph consisting only of the undirected edges in `es`. -/
def graphOfEdgeList (es : List (Fin N × Fin N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelGraphOfEdgeList (es : List (Fin N × Fin N)) :
    DecidableRel (graphOfEdgeList es).Adj := fun u v => by
  unfold graphOfEdgeList; dsimp only; infer_instance

/-- Edge-by-edge Brooks' coloring loop using `moveHole`. -/
def brooksLoop (V : Finset (Fin N)) (r : ℕ) :
    List (Fin N × Fin N) → List (Fin N × Fin N) → (Fin N → Fin r) → Fin N → Fin r
  | _, [], c => c
  | built, (u, v) :: rest, c =>
    let built' := (u, v) :: built
    let H' := graphOfEdgeList built'
    let c' :=
      if c u ≠ c v then c
      else
        let h0 := if degIn H' V u ≤ degIn H' V v then u else v
        (moveHole H' V r h0 c).1
    brooksLoop V r built' rest c'

/-- **Constructive Brooks' Theorem under `Θ(G[V]) ≤ 2r` (`r ≥ 3`, `K_{r+1}`-free)**:
deterministically constructs a proper `r`-coloring on `V`. -/
def brooksColor (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V : Finset (Fin N)) (r : ℕ) (hr : 1 ≤ r) : Fin N → Fin r :=
  brooksLoop V r [] (edgesInList G V) (fun _ => ⟨0, by omega⟩)

lemma brooksLoop_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hOre : HasOreOn G V (2 * r))
    (hKfree : ∀ Q : Finset (Fin N), Q ⊆ V → Q.card = r + 1 → ¬ IsCliqueIn G Q) :
    ∀ (rest built : List (Fin N × Fin N)) (c : Fin N → Fin r),
      (∀ e ∈ built, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      (∀ e ∈ rest, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      IsProperOn (graphOfEdgeList built) V r c →
      IsProperOn (graphOfEdgeList (rest.reverse ++ built)) V r (brooksLoop V r built rest c) := by
  intro rest
  induction rest with
  | nil =>
    intro built c _ _ hprop
    simpa [brooksLoop] using hprop
  | cons e tl ih =>
    obtain ⟨u, v⟩ := e
    intro built c hbuilt hrest hprop
    have ⟨huV, hvV, huvG⟩ := hrest (u, v) List.mem_cons_self
    have htl : ∀ e' ∈ tl, e'.1 ∈ V ∧ e'.2 ∈ V ∧ G.Adj e'.1 e'.2 :=
      fun e' he' => hrest e' (List.mem_cons_of_mem (u, v) he')
    set built' := (u, v) :: built
    have hbuilt' : ∀ e' ∈ built', e'.1 ∈ V ∧ e'.2 ∈ V ∧ G.Adj e'.1 e'.2 := by
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he''
      · exact ⟨huV, hvV, huvG⟩
      · exact hbuilt e' he''
    set H' := graphOfEdgeList built'
    have hsubG : ∀ x y, H'.Adj x y → G.Adj x y := by
      intro x y ⟨_, hmem⟩
      rcases hmem with h | h
      · exact (hbuilt' (x, y) h).2.2
      · exact (hbuilt' (y, x) h).2.2.symm
    have hOre' : HasOreOn H' V (2 * r) := hasOreOn_mono_edges hsubG hOre
    have hKfree' : ∀ Q : Finset (Fin N), Q ⊆ V → Q.card = r + 1 → ¬ IsCliqueIn H' Q :=
      fun Q hQV hQc hcl => hKfree Q hQV hQc (fun x hx y hy hne => hsubG x y (hcl x hx y hy hne))
    have huvH' : H'.Adj u v := ⟨G.ne_of_adj huvG, Or.inl List.mem_cons_self⟩
    have hprop' : IsProperOn H' V r
        (if c u ≠ c v then c
         else
           let h0 := if degIn H' V u ≤ degIn H' V v then u else v
           (moveHole H' V r h0 c).1) := by
      by_cases hne : c u ≠ c v
      · simp only [eq_true hne, ↓reduceIte]
        intro x hx y hy ⟨hxy_ne, hmem⟩
        rcases hmem with h | h
        · rcases List.mem_cons.mp h with heq | hmem'
          · cases heq; exact hne
          · exact hprop x hx y hy ⟨hxy_ne, Or.inl hmem'⟩
        · rcases List.mem_cons.mp h with heq | hmem'
          · cases heq; exact hne.symm
          · exact hprop x hx y hy ⟨hxy_ne, Or.inr hmem'⟩
      · simp only [eq_false hne, ↓reduceIte]
        set h0 := if degIn H' V u ≤ degIn H' V v then u else v
        have hh0V : h0 ∈ V := by unfold h0; split_ifs <;> assumption
        have hsum := hOre' u huV v hvV huvH'
        have hdegh0 : degIn H' V h0 ≤ r := by unfold h0; split_ifs <;> omega
        have hprop_er : IsProperOn H' (V.erase h0) r c := by
          intro x hx y hy ⟨hxy_ne, hmem⟩
          have ⟨hxh0, hxV⟩ := Finset.mem_erase.mp hx
          have ⟨hyh0, hyV⟩ := Finset.mem_erase.mp hy
          rcases hmem with h | h
          · rcases List.mem_cons.mp h with heq | hmem'
            · cases heq
              by_cases hle : degIn H' V u ≤ degIn H' V v
              · exact absurd (by simp [h0, hle]) hxh0
              · exact absurd (by simp [h0, hle]) hyh0
            · exact hprop x hxV y hyV ⟨hxy_ne, Or.inl hmem'⟩
          · rcases List.mem_cons.mp h with heq | hmem'
            · cases heq
              by_cases hle : degIn H' V u ≤ degIn H' V v
              · exact absurd (by simp [h0, hle]) hyh0
              · exact absurd (by simp [h0, hle]) hxh0
            · exact hprop x hxV y hyV ⟨hxy_ne, Or.inr hmem'⟩
        exact (moveHole_spec H' hr hOre' hKfree' hh0V hdegh0 hprop_er).1
    have hrec := ih built' _ hbuilt' htl hprop'
    have hlist_eq : ((u, v) :: tl).reverse ++ built = tl.reverse ++ built' := by
      simp [built', List.reverse_cons, List.append_assoc]
    rw [hlist_eq]
    exact hrec

/-- **Proof of Constructive Brooks' Theorem (`brooksColor_spec`)**:
Every `K_{r+1}`-free graph `G` on `V` with `HasOreOn G V (2 * r)` and `3 ≤ r` is properly
`r`-colored by `brooksColor G V r`. -/
theorem brooksColor_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} {r : ℕ} (hr : 3 ≤ r)
    (hOre : HasOreOn G V (2 * r))
    (hKfree : ∀ Q : Finset (Fin N), Q ⊆ V → Q.card = r + 1 → ¬ IsCliqueIn G Q) :
    IsProperOn G V r (brooksColor G V r (by omega)) := by
  unfold brooksColor
  have hrest : ∀ e ∈ edgesInList G V, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2 := by
    intro e he
    simp only [edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort] at he
    obtain ⟨u, hu, v, hv, h⟩ := he
    split_ifs at h with hlt
    cases h; exact ⟨hu, hv, hlt.2⟩
  have hprop0 : IsProperOn (graphOfEdgeList ([] : List (Fin N × Fin N))) V r (fun _ => ⟨0, by omega⟩) := by
    intro u _ v _ ⟨_, h⟩; simp at h
  have hres := brooksLoop_spec G hr hOre hKfree (edgesInList G V) [] (fun _ => ⟨0, by omega⟩)
    (fun _ h => by simp at h) hrest hprop0
  intro u hu v hv huv
  have hne : u ≠ v := G.ne_of_adj huv
  have hmem_rev : (u, v) ∈ (edgesInList G V).reverse ∨ (v, u) ∈ (edgesInList G V).reverse := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      rw [List.mem_reverse]
      simp only [edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
      exact ⟨u, hu, v, hv, by simp [hlt, huv]⟩
    · right
      rw [List.mem_reverse]
      simp only [edgesInList, List.mem_flatMap, List.mem_filterMap, Finset.mem_sort]
      exact ⟨v, hv, u, hu, by simp [hgt, huv.symm]⟩
  exact hres u hu v hv ⟨hne, by simpa using hmem_rev⟩

end HoleMove

end KKMS
