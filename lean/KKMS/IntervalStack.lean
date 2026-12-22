module

public import KKMS.ShortInspection

@[expose] public section

/-! Pending ends for the short intervals of one cut. A push reads at most
three closed rows. The list is the stack order and its finite set is the
membership table. Only new entries are prepended. -/

namespace KKMS.ShortStack

open Finset SimpleGraph

variable {N k s d t p : ℕ} {V A B D : Finset (Fin N)} {q : List (Fin N)}
  {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]

def start (V : Finset (Fin N)) (active : Bool) : List (Fin N) :=
  if active then V.sort (· ≤ ·) else []

def rows (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V D : Finset (Fin N)) : Finset (Fin N) :=
  D.biUnion (fun x => insert x (nbrsIn G V x))

def enqueue (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V D : Finset (Fin N)) (q : List (Fin N)) : List (Fin N) :=
  ((rows G V D \ q.toFinset).sort (· ≤ ·)) ++ q

lemma rows_eq (hD : D ⊆ V) : rows G V D = closedNbrsIn G V D := by
  ext y
  simp only [rows, closedNbrsIn, mem_biUnion, mem_insert, mem_nbrsIn, mem_filter]
  constructor
  · rintro ⟨x, hx, rfl | ⟨hy, he⟩⟩
    · exact ⟨hD hx, Or.inl hx⟩
    · exact ⟨hy, Or.inr ⟨x, hx, he⟩⟩
  · rintro ⟨hy, hx | ⟨x, hx, he⟩⟩
    · exact ⟨y, hx, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr ⟨hy, he⟩⟩

theorem enqueue_spec (hD : D ⊆ V) (hd : D.card ≤ 3)
    (hk : 1 ≤ k) (ho : HasStrictOreOn G V k)
    (hq : q.Nodup) (hv : q.toFinset ⊆ V) :
    let q' := enqueue G V D q
    q'.Nodup ∧ q'.toFinset ⊆ V ∧
      q'.toFinset = q.toFinset ∪ closedNbrsIn G V D ∧ q'.length ≤ q.length + 6 * k := by
  have he : (enqueue G V D q).toFinset = q.toFinset ∪ closedNbrsIn G V D := by
    ext x
    simp only [enqueue, List.mem_toFinset, List.mem_append, mem_sort, mem_sdiff,
      rows_eq hD, mem_union]
    tauto
  have hb : (rows G V D).card ≤ 6 * k := by
    have ht := push_bound G V ∅ (B := D) hk ho (empty_subset _) hD
    simp only [touched, empty_sdiff, sdiff_empty, empty_union] at ht
    rw [rows_eq hD]
    exact ht.trans ((Nat.mul_le_mul_left (2 * k) hd).trans (by omega))
  dsimp only
  refine ⟨List.nodup_append.mpr ⟨sort_nodup _ _, hq, ?_⟩, ?_, he, ?_⟩
  · intro x hx y hy heq
    exact (mem_sdiff.mp ((mem_sort _).mp hx)).2 (List.mem_toFinset.mpr (heq.symm ▸ hy))
  · rw [he]
    exact union_subset hv (filter_subset _ _)
  · unfold enqueue
    rw [List.length_append, length_sort]
    have := card_le_card (show rows G V D \ q.toFinset ⊆ rows G V D from sdiff_subset)
    omega

theorem remainder (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : Finset (Fin N)) (k : ℕ) (hn : q.Nodup) (hv : q.toFinset ⊆ V) :
    let rest := (inspect G V A k q).2.1
    rest.Nodup ∧ rest.toFinset ⊆ V := by
  induction q with
  | nil => exact ⟨hn, hv⟩
  | cons y ys ih =>
    have hn' := (List.nodup_cons.mp hn).2
    have hv' : ys.toFinset ⊆ V := fun _ hm =>
      hv (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp hm))))
    rw [inspect]
    cases pop G V A k y with
    | none => exact ih hn' hv'
    | some pair => cases pair; exact ⟨hn', hv'⟩

/-- The first bound is independent of the number of intervals once
the last inspection has happened. The second retains the unspent pops
in the current interval. -/
structure Account (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V A : Finset (Fin N)) (k s d t p : ℕ) (active : Bool) (q : List (Fin N)) : Prop where
  total : p ≤ V.card * (s + 1) + 6 * k * t
  idle : active = false → p ≤ V.card * d + 6 * k * t
  live : active = true → q.Nodup ∧ q.toFinset ⊆ V ∧ Covers G V A k q.toFinset ∧
    p + q.length ≤ V.card * (d + 1) + 6 * k * t

theorem beginInterval (active : Bool)
    (ht : p ≤ V.card * (s + 1) + 6 * k * t) (hi : p ≤ V.card * d + 6 * k * t) :
    Account G V A k s d t p active (start V active) := by
  refine ⟨ht, fun _ => hi, ?_⟩
  intro ha
  rw [start, ite_eq_left ha]
  have he : (V.sort (· ≤ ·)).toFinset = V := by ext; simp
  rw [he, length_sort, Nat.mul_succ]
  exact ⟨V.sort_nodup _, fun _ h => h, init G, by omega⟩

theorem Account.finish {a : Bool} (h : Account G V A k s d t p a q) (ha : a = true) :
    Account G V A k s (d + 1) t p false [] :=
  ⟨h.total, fun _ => (Nat.le_add_right _ _).trans (h.live ha).2.2.2,
    fun e => by cases e⟩

theorem Account.stay {a : Bool} (h : Account G V A k s d t p a q) (ha : a = false)
    (B : Finset (Fin N)) : Account G V B k s d t p a q :=
  ⟨h.total, h.idle, fun e => by rw [ha] at e; cases e⟩

theorem Account.advance {a : Bool} (h : Account G V A k s d t p a q) (ha : a = true)
    (hk : 1 ≤ k) (ho : HasStrictOreOn G V k) (hd : d + 1 ≤ 1 + s)
    {tail : List (Fin N)} {checks : ℕ} (hn : tail.Nodup) (hv : tail.toFinset ⊆ V)
    (hl : tail.length + checks = q.length)
    (hD : D ⊆ V) (hsize : D.card ≤ 3)
    (hc : Covers G V B k (tail.toFinset ∪ closedNbrsIn G V D)) :
    Account G V B k s d (t + 1) (p + checks) a (enqueue G V D tail) := by
  have hp := (h.live ha).2.2.2
  obtain ⟨hn', hv', he, hlen⟩ := enqueue_spec hD hsize hk ho hn hv
  have hm := Nat.mul_le_mul_left V.card (show d + 1 ≤ s + 1 by omega)
  refine ⟨?_, (fun e => by rw [ha] at e; cases e), fun _ => ⟨hn', hv', he.symm ▸ hc, ?_⟩⟩
  · rw [Nat.mul_succ (6 * k)]
    omega
  · rw [Nat.mul_succ (6 * k)]
    omega

theorem Account.single {a : Bool} (h : Account G V A k s d t p a q) (ha : a = true)
    (hk : 1 ≤ k) (ho : HasStrictOreOn G V k) (hd : d + 1 ≤ 1 + s)
    {x : Fin N} (hx : x ∈ V) (hc : (A \ B) ∪ (B \ A) ⊆ {x}) :
    Account G V B k s d (t + 1) p a (enqueue G V {x} q) := by
  obtain ⟨hn, hv, hq, _⟩ := h.live ha
  apply h.advance ha hk ho hd (checks := 0) hn hv rfl (singleton_subset_iff.mpr hx) (by simp)
  have he := union_subset_union (Subset.refl q.toFinset)
    (closedNbrsIn_mono_right G (V := V) hc)
  exact fun y z hl => (refresh G hq B y z hl).imp (fun m => he m) (fun m => he m)

theorem Account.inspect_bounds {a : Bool} (h : Account G V A k s d t p a q) (ha : a = true)
    (hd : d + 1 ≤ 1 + s) :
    let res := inspect G V A k q
    res.2.2 ≤ V.card ∧ p + res.2.2 ≤ V.card * (s + 1) + 6 * k * t := by
  obtain ⟨hn, hv, hq, hp⟩ := h.live ha
  have hl := (inspect_spec G V A q hq).1
  have hlen := card_le_card hv
  rw [List.toFinset_card_of_nodup hn] at hlen
  have hm := Nat.mul_le_mul_left V.card (show d + 1 ≤ s + 1 by omega)
  dsimp only
  constructor <;> omega

theorem Account.triple {a : Bool} (h : Account G V A k s d t p a q) (ha : a = true)
    (hk : 2 ≤ k) (ho : HasStrictOreOn G V k) (hd : d + 1 ≤ 1 + s)
    (hV : V.card = k * s) (hA : A ⊆ V) (hs : A.card < s) (hi : IsIndep G A)
    {x y z : Fin N} {tail : List (Fin N)} {checks : ℕ}
    (he : inspect G V A k q = (some (x,y,z), tail, checks)) :
    Account G V (insert y (insert z (A.erase x))) k s d (t + 1) (p + checks) a
      (enqueue G V {x,y,z} tail) := by
  obtain ⟨hn, hv, hq, _⟩ := h.live ha
  have ht := remainder G A k hn hv
  have hl := (inspect_spec G V A q hq).1
  have hh : (inspect G V A k q).1 = some (x,y,z) := by rw [he]
  have hp := (inspect_spec G V A q hq).2.2 x y z hh
  obtain ⟨hx, _, hy, hz, _, _, _⟩ := hit G V A hp.1
  have hc := (exchange G V A hk hV hA hs hi hq hh).2.2.2.2
  rw [he] at ht hl hc
  have hD : ({x,y,z} : Finset (Fin N)) ⊆ V :=
    insert_subset (hA hx) (insert_subset hy.1 (singleton_subset_iff.mpr hz.1))
  have hs3 : ({x,y,z} : Finset (Fin N)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) _)
  apply h.advance ha (by omega) ho hd ht.1 ht.2 hl hD hs3
  let B := insert y (insert z (A.erase x))
  have hdiff : (A \ B) ∪ (B \ A) ⊆ ({x,y,z} : Finset (Fin N)) := by
    intro u hu
    simp only [B, mem_union, mem_sdiff, mem_insert, mem_erase, mem_singleton] at hu ⊢
    tauto
  have hsub := union_subset_union (Subset.refl tail.toFinset)
    (closedNbrsIn_mono_right G (V := V) hdiff)
  exact fun u v hlive => (hc u v hlive).imp (fun m => hsub m) (fun m => hsub m)

end KKMS.ShortStack
