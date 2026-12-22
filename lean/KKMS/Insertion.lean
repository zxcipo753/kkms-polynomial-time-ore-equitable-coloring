module

public import KKMS.DirectDeparture

@[expose] public section

/-! Prefix insertion on a clique-free residual. A suspended prefix
contains the new edge and a proper near coloring. It can be resumed
from the recorded suffix once the remaining phase has been solved. -/

namespace KKMS.Insertion

open SimpleGraph Finset FixedPhase

variable {n r s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {V : Finset (Fin n)} {c : Fin n → Fin r}

def five (V : Finset (Fin n)) (s : ℕ) (f : Fin n → Fin 5) : Fin n → Fin 5 :=
  match (List.finRange 5).find? (fun i => decide ((colorClassOn V f i).card + 1 = s)) with
  | none => f
  | some i =>
    if (accessibleClasses G V 5 f i).card ≤ 1 then
      (SoloFive.repair G V (colorClassOn V f i) i s).getD f
    else f

theorem five_spec {f : Fin n → Fin 5} (hc : V.card = 5 * s)
    (hd : ∀ x ∈ V, degIn G V x ≤ 5)
    (hk : ∀ Q ⊆ V, Q.card = 5 → ¬ IsCliqueIn G Q)
    (hn : IsNearOn G V 5 f) :
    let g := five G V s f
    IsEqualOn G V 5 g ∨ ∃ i j, Near G V g s i j ∧ 2 ≤ (accessibleClasses G V 5 g i).card := by
  obtain ⟨i,j,h1,h2,h3,h4⟩ := nearOn_base_card (by decide) hc hn
  have h : Near G V f s i j := ⟨hn.1,h1,h2,h3,h4⟩
  unfold five
  rw [(labels G h).1]
  dsimp only
  by_cases ha : (accessibleClasses G V 5 f i).card ≤ 1
  · obtain ⟨g, he, hres⟩ := SoloFive.one G hc hd hk h ha
    rw [ite_eq_left ha, he, Option.getD_some]
    exact hres.imp_right (fun q => ⟨i,q⟩)
  rw [ite_eq_right ha]
  exact Or.inr ⟨i, j, h, by omega⟩

def improve (V : Finset (Fin n)) (s : ℕ) (f : Fin n → Fin r) : Fin n → Fin r :=
  if ∀ x ∈ V, degIn G V x ≤ r then
    if h4 : r = 4 then
      fun x => (RepairFour.repairNearFour G V s (fun y => (f y).cast h4) x).cast h4.symm
    else if h5 : r = 5 then
      fun x => (five G V s (fun y => (f y).cast h5) x).cast h5.symm
    else f
  else f

def Pending (V : Finset (Fin n)) (s : ℕ) (f : Fin n → Fin r) : Prop :=
  ∃ i j, Near G V f s i j ∧
    ((∀ x ∈ V, degIn G V x ≤ r) →
      r ≠ 4 ∧ (r = 5 → 2 ≤ (accessibleClasses G V r f i).card))

theorem improve_spec (hr : 3 ≤ r) (hs : 1 ≤ s) (hc : V.card = r * s)
    (hk : ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q)
    (hn : IsNearOn G V r c) :
    let g := improve G V s c
    IsEqualOn G V r g ∨ Pending G V s g := by
  obtain ⟨i,j,h1,h2,h3,h4⟩ := nearOn_base_card (by omega) hc hn
  have h : Near G V c s i j := ⟨hn.1,h1,h2,h3,h4⟩
  unfold improve
  by_cases hd : ∀ x ∈ V, degIn G V x ≤ r
  · rw [ite_eq_left hd]
    by_cases he : r = 4
    · rw [dite_eq_left he]
      subst r
      exact Or.inl (RepairFour.repairNearFour_spec G hs hc hk hd ⟨i,j,hn.1,h1,h2,h3,h4⟩)
    rw [dite_eq_right he]
    by_cases hf : r = 5
    · rw [dite_eq_left hf]
      subst r
      rcases five_spec G hc hd hk hn with hg | ⟨x,y,hg,ha⟩
      · exact Or.inl hg
      · exact Or.inr ⟨x,y,hg,fun _ => ⟨he,fun _ => ha⟩⟩
    rw [dite_eq_right hf]
    exact Or.inr ⟨i,j,h,fun _ => ⟨he,fun hx => (hf hx).elim⟩⟩
  rw [ite_eq_right hd]
  exact Or.inr ⟨i,j,h,fun h' => (hd h').elim⟩

def uniform (V : Finset (Fin n)) (f : Fin n → Fin r) : Bool :=
  decide (∀ i j, (colorClassOn V f i).card = (colorClassOn V f j).card)

def firstPass (V : Finset (Fin n)) (s : ℕ) (f : Fin n → Fin r) : Fin n → Fin r :=
  if uniform V f then f else
  match route G V s f with
  | some g => g
  | none =>
    let g := improve G V s f
    if uniform V g then g else (route G V s g).getD g

theorem firstPass_spec (hr : 3 ≤ r) (hs : 1 ≤ s) (hc : V.card = r * s)
    (hk : ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q)
    (hin : IsEqualOn G V r c ∨ IsNearOn G V r c) :
    let g := firstPass G V s c
    IsEqualOn G V r g ∨ (Pending G V s g ∧ route G V s g = none) := by
  unfold firstPass
  by_cases he : uniform V c = true
  · rw [ite_eq_left he]
    exact Or.inl ⟨hin.elim And.left And.left, of_decide_eq_true he⟩
  rw [ite_eq_right he]
  have hn := hin.resolve_left (fun h => he (decide_eq_true h.2))
  cases hm : route G V s c with
  | some g => exact Or.inl ((route_spec G hr hc hn).1 g hm)
  | none =>
    dsimp only
    set g := improve G V s c
    have h := improve_spec G hr hs hc hk hn
    by_cases hu : uniform V g = true
    · rw [ite_eq_left hu]
      rcases h with hg | ⟨_,_,hg,_⟩
      · exact Or.inl hg
      · exact Or.inl ⟨hg.proper, of_decide_eq_true hu⟩
    rw [ite_eq_right hu]
    have hp : Pending G V s g := h.resolve_left (fun he' => hu (decide_eq_true he'.2))
    have hnear : IsNearOn G V r g := by
      obtain ⟨i,j,hg,_⟩ := hp
      exact ⟨hg.proper, s, i, j, hg.ne, hg.short, hg.long, hg.full⟩
    cases hg : route G V s g with
    | none => exact Or.inr ⟨hp, hg⟩
    | some f => exact Or.inl ((route_spec G hr hc hnear).1 f hg)

def advance (V : Finset (Fin n)) (s : ℕ) (f : Fin n → Fin r) : Fin n → Fin r :=
  let g := firstPass G V s f
  if uniform V g then g else (DirectDeparture.attempt G V s g).getD g

theorem advance_spec (hr : 3 ≤ r) (hs : 1 ≤ s) (hc : V.card = r * s)
    (hk : ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q)
    (hin : IsEqualOn G V r c ∨ IsNearOn G V r c) :
    let g := advance G V s c
    IsEqualOn G V r g ∨ (Pending G V s g ∧ route G V s g = none) := by
  have h := firstPass_spec G hr hs hc hk hin
  unfold advance
  dsimp only
  by_cases hu : uniform V (firstPass G V s c) = true
  · rw [ite_eq_left hu]
    exact h
  rw [ite_eq_right hu]
  cases he : DirectDeparture.attempt G V s (firstPass G V s c) with
  | none => exact h
  | some g => exact Or.inl (DirectDeparture.attempt_spec G he)

abbrev Edges (n : ℕ) := List (Fin n × Fin n)

inductive Result (n r : ℕ) where
  | done (f : Fin n → Fin r)
  | paused (built remaining : Edges n) (f : Fin n → Fin r)

def loop (V : Finset (Fin n)) (s : ℕ) :
    Edges n → Edges n → (Fin n → Fin r) → Result n r × ℕ
  | [], _, f => (.done f, 0)
  | (u,v) :: tl, built, f =>
    let es := (u,v) :: built
    let H := graphOfEdgeList es
    let g := advance H V s (holeRepairEdge H V r u v f)
    if uniform V g then
      let out := loop V s tl es g
      (out.1, out.2 + 1)
    else (.paused es tl g, 1)

def run (V : Finset (Fin n)) (s : ℕ) (hr : 3 ≤ r) :=
  loop V s (edgesInList G V) [] (initEqualColor V r (by omega))

def Post (V : Finset (Fin n)) (s : ℕ) (es : Edges n) : Result n r → Prop
  | .done g => IsEqualOn (graphOfEdgeList es) V r g
  | .paused built tl g =>
    es = tl.reverse ++ built ∧
    Pending (graphOfEdgeList built) V s g ∧ route (graphOfEdgeList built) V s g = none

set_option maxHeartbeats 1200000 in
theorem loop_spec (hr : 3 ≤ r) (hs : 1 ≤ s) (hc : V.card = r * s)
    (ho : HasOreOn G V (2 * r)) (hk : ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q) :
    ∀ (rest built : Edges n) (f : Fin n → Fin r),
      (∀ e ∈ built, G.Adj e.1 e.2) →
      (∀ e ∈ rest, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2) →
      IsEqualOn (graphOfEdgeList built) V r f →
      let out := loop V s rest built f
      Post V s (rest.reverse ++ built) out.1 ∧ out.2 ≤ rest.length := by
  intro rest
  induction rest with
  | nil => intro built f _ _ heq; exact ⟨heq, le_rfl⟩
  | cons e tl ih =>
    obtain ⟨u,v⟩ := e
    intro built f hbuilt hrest heq
    obtain ⟨huV, hvV, huvG⟩ := hrest (u,v) List.mem_cons_self
    have hne := G.ne_of_adj (show G.Adj u v from huvG)
    set built' := (u,v) :: built
    set H' := graphOfEdgeList built'
    have hbuilt' : ∀ e ∈ built', G.Adj e.1 e.2 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | hm
      · exact huvG
      · exact hbuilt e hm
    have hsubG : ∀ x y, H'.Adj x y → G.Adj x y := by
      intro x y ⟨_, hmem⟩
      rcases hmem with h | h
      · exact hbuilt' (x,y) h
      · exact (show G.Adj y x from hbuilt' (y,x) h).symm
    have hOre' := hasOreOn_mono_edges hsubG ho
    have hkr (Q : Finset (Fin n)) (hq : Q ⊆ V) (hsize : Q.card = r) :
        ¬ IsCliqueIn H' Q := fun h => hk Q hq hsize fun a ha b hb hn => hsubG a b (h a ha b hb hn)
    have hK : ∀ Q ⊆ V, Q.card = r + 1 → ¬ IsCliqueIn H' Q := by
      intro Q hQ hq hcl
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < Q.card)
      exact hkr (Q.erase a) (Subset.trans (erase_subset a Q) hQ)
        (by rw [card_erase_of_mem ha, hq]; omega)
        (fun x hx y hy => hcl x (mem_erase.mp hx).2 y (mem_erase.mp hy).2)
    have huvH' : H'.Adj u v := ⟨hne, Or.inl List.mem_cons_self⟩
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
    have heq_del : IsEqualOn (delEdge H' u v) V r f :=
      ⟨fun x hx y hy hxy => heq.1 x hx y hy (hdel_eq x y hxy), heq.2⟩
    have hrep := holeRepairEdge_spec H' hr hc hOre' hK huV hvV huvH' heq_del
    let g := advance H' V s (holeRepairEdge H' V r u v f)
    have hg := advance_spec H' hr hs hc hkr hrep
    have hlist : ((u, v) :: tl).reverse ++ built = tl.reverse ++ built' := by
      simp [built', List.reverse_cons, List.append_assoc]
    rw [hlist, loop]
    dsimp only
    by_cases hbal : uniform V g = true
    · rw [ite_eq_left hbal]
      have heq' : IsEqualOn H' V r g := by
        rcases hg with h | ⟨⟨_,_,h,_⟩,_⟩
        · exact h
        · exact ⟨h.proper, of_decide_eq_true hbal⟩
      have ht := ih built' g hbuilt' (fun e he => hrest e (List.mem_cons_of_mem _ he)) heq'
      exact ⟨ht.1, Nat.succ_le_succ ht.2⟩
    rw [ite_eq_right hbal]
    have hm := hg.resolve_left (fun h => hbal (decide_eq_true h.2))
    exact ⟨⟨rfl,hm⟩, Nat.succ_le_succ (Nat.zero_le _)⟩

lemma edge_mem {u v : Fin n} (hu : u ∈ V) (hv : v ∈ V) (he : G.Adj u v) :
    (u,v) ∈ (edgesInList G V).reverse ∨ (v,u) ∈ (edgesInList G V).reverse := by
  rcases lt_or_gt_of_ne (G.ne_of_adj he) with hlt | hgt
  · left
    simp only [List.mem_reverse, edgesInList, List.mem_flatMap, List.mem_filterMap, mem_sort]
    exact ⟨u, hu, v, hv, by simp [hlt, he]⟩
  · right
    simp only [List.mem_reverse, edgesInList, List.mem_flatMap, List.mem_filterMap, mem_sort]
    exact ⟨v, hv, u, hu, by simp [hgt, he.symm]⟩

lemma edge_rows (V : Finset (Fin n)) :
    ∀ e ∈ edgesInList G V, e.1 ∈ V ∧ e.2 ∈ V ∧ G.Adj e.1 e.2 := by
  intro e he
  simp only [edgesInList, List.mem_flatMap, List.mem_filterMap, mem_sort] at he
  obtain ⟨u, hu, v, hv, h⟩ := he
  split_ifs at h with hlt
  · cases h; exact ⟨hu, hv, hlt.2⟩

lemma edge_count (V : Finset (Fin n)) (ho : HasOreOn G V (2 * r)) :
    (edgesInList G V).length ≤ V.card * min V.card (2 * r) := by
  let vs := V.sort (· ≤ ·)
  let row (u : Fin n) := vs.filterMap fun v =>
    if u < v ∧ G.Adj u v then some (u,v) else none
  have bound (u) (hu : u ∈ V) : (row u).length ≤ min V.card (2 * r) := by
    let F (v : Fin n) := if u < v ∧ G.Adj u v then some (u,v) else none
    have hcount (l : List (Fin n)) (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ V) :
        (l.filterMap F).length ≤ (l.toFinset ∩ nbrsIn G V u).card := by
      induction l with
      | nil => simp
      | cons v l ih =>
        obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hnd
        have hh := ih hnd' (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        rw [List.filterMap_cons, List.toFinset_cons]
        by_cases ha : u < v ∧ G.Adj u v
        · have hm : v ∈ nbrsIn G V u := (mem_nbrsIn G).mpr ⟨hsub v List.mem_cons_self, ha.2⟩
          have he : insert v l.toFinset ∩ nbrsIn G V u =
              insert v (l.toFinset ∩ nbrsIn G V u) := by
            ext x
            simp only [mem_inter, mem_insert]
            by_cases h : x = v
            · subst x; simp [hm]
            · simp [h]
          rw [he, card_insert_of_notMem (fun h => hn (List.mem_toFinset.mp (mem_inter.mp h).1))]
          simp only [F, ite_eq_left ha, List.length_cons]
          exact Nat.succ_le_succ hh
        · simp only [F, ite_eq_right ha]
          exact hh.trans (card_le_card (fun _ hx =>
            mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩))
    have h := hcount vs (V.sort_nodup _) (fun _ hx => (mem_sort _).mp hx)
    have hl : (row u).length ≤ degIn G V u :=
      h.trans (card_le_card inter_subset_right)
    refine le_min (hl.trans (card_le_card (filter_subset _ _))) (hl.trans ?_)
    by_cases hn : (nbrsIn G V u).Nonempty
    · obtain ⟨v,hv⟩ := hn
      obtain ⟨hvV,huv⟩ := (mem_nbrsIn G).mp hv
      exact (Nat.le_add_right _ _).trans (ho u hu v hvV huv)
    · rw [degIn, not_nonempty_iff_eq_empty.mp hn, card_empty]
      exact Nat.zero_le _
  have total (l : List (Fin n)) (hl : ∀ u ∈ l, u ∈ V) :
      (l.flatMap row).length ≤ l.length * min V.card (2 * r) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
      exact Nat.add_le_add (ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)))
        (bound a (hl _ List.mem_cons_self))
  have hh := total vs (fun _ hu => (mem_sort _).mp hu)
  rw [show vs.length = V.card by unfold vs; rw [length_sort]] at hh
  exact hh

theorem run_spec (hr : 3 ≤ r) (hs : 1 ≤ s) (hc : V.card = r * s)
    (ho : HasOreOn G V (2 * r)) (hk : ∀ Q ⊆ V, Q.card = r → ¬ IsCliqueIn G Q) :
    let out := run G V s hr
    out.2 ≤ V.card * min V.card (2 * r) ∧
      match out.1 with
      | .done g => IsEqualOn G V r g
      | .paused built tl g =>
        (edgesInList G V).reverse = tl.reverse ++ built ∧
        Pending (graphOfEdgeList built) V s g ∧ route (graphOfEdgeList built) V s g = none := by
  have h := loop_spec G hr hs hc ho hk (edgesInList G V) [] (initEqualColor V r (by omega))
    (fun _ h => by cases h) (edge_rows G V) (initEqualColor_spec V (by omega) hc)
  have hp : Post V s ((edgesInList G V).reverse ++ []) (run G V s hr).1 := h.1
  rw [List.append_nil] at hp
  refine ⟨h.2.trans (edge_count G V ho), ?_⟩
  cases he : (run G V s hr).1 with
  | done g =>
    rw [he] at hp
    change IsEqualOn (graphOfEdgeList (edgesInList G V).reverse) V r g at hp
    exact ⟨fun u hu v hv huv => hp.1 u hu v hv ⟨G.ne_of_adj huv, edge_mem G hu hv huv⟩, hp.2⟩
  | paused built tl g =>
    rw [he] at hp
    exact hp

end KKMS.Insertion
