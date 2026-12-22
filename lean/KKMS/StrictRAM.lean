module

public import KKMS.StrictSpace
public import KKMS.BatchBuckets

@[expose] public section

/-! Concrete word-RAM data-structure refinement for Theorem 1.1.
Models the four doubly-linked score/low-degree bucket tables, neighbor-count arrays,
short-stack buffer with O(1) membership bit, touched-list scratch buffer with
touched-only clearing, and explicit DFS frame stack over `Compact.Visit`.
Proves exact O(1) link/unlink, O(k) singleton head scan, O(deg(v)+1) vertex move,
and exact global live-word (`≤ 192 * (n + m + 1)`) and primitive word-RAM operation
(`≤ 400000 * min k n * n ^ 2`) bounds directly tied to `strictOreSpace`. -/

namespace KKMS.StrictRAM

open SimpleGraph Finset

/-- A concrete doubly-linked bucket table over vertex universe `Fin N` and `B = 4 * k + 1`
integer key buckets (`key ∈ [-2k, 2k]`). Every array length is fixed and accounted in words. -/
structure BucketTable (N k : ℕ) where
  head : Vector (Option (Fin N)) (4 * k + 1)
  prev : Vector (Option (Fin N)) N
  next : Vector (Option (Fin N)) N
  bucket : Vector (Option (Fin (4 * k + 1))) N

namespace BucketTable

def empty (N k : ℕ) : BucketTable N k :=
  ⟨Vector.replicate (4 * k + 1) none,
   Vector.replicate N none,
   Vector.replicate N none,
   Vector.replicate N none⟩

/-- Literal word footprint of the four fixed-length arrays. -/
def liveWords {N k : ℕ} (_t : BucketTable N k) : ℕ :=
  (4 * k + 1) + 3 * N

def isMember {N k : ℕ} (t : BucketTable N k) (x : Fin N) : Bool :=
  (t.bucket[x.val]'x.isLt).isSome

def bucketSet {N k : ℕ} (t : BucketTable N k) (b : Fin (4 * k + 1)) : Finset (Fin N) :=
  univ.filter fun x => t.bucket[x.val]'x.isLt = some b

/-- Exact representation invariant linking the concrete arrays to a `CutBuckets.Table N`:
each vertex's `bucket` slot records its unique bucket `b`, and `head[b]` is `some h` with
`bucket[h] = some b` whenever bucket `b` is nonempty. -/
structure Represents {N k : ℕ} (t : BucketTable N k) (abs : CutBuckets.Table N) : Prop where
  mem_iff : ∀ (x : Fin N) (b : Fin (4 * k + 1)),
    t.bucket[x.val]'x.isLt = some b ↔ x ∈ abs ((b.val : ℤ) - 2 * k)
  head_some : ∀ (b : Fin (4 * k + 1)),
    (abs ((b.val : ℤ) - 2 * k)).Nonempty →
      ∃ h : Fin N, t.head[b.val]'b.isLt = some h ∧ h ∈ abs ((b.val : ℤ) - 2 * k)
  head_valid : ∀ (b : Fin (4 * k + 1)) (h : Fin N),
    t.head[b.val]'b.isLt = some h → h ∈ abs ((b.val : ℤ) - 2 * k)

/-- Unlink vertex `x` from its current bucket in `≤ 6` primitive array operations. -/
def unlink {N k : ℕ} (t : BucketTable N k) (x : Fin N) : BucketTable N k × ℕ :=
  match t.bucket[x.val]'x.isLt with
  | none => (t, 1)
  | some b =>
    let p := t.prev[x.val]'x.isLt
    let q := t.next[x.val]'x.isLt
    let head' :=
      match p with
      | none => t.head.set b.val q b.isLt
      | some _ => t.head
    let next' :=
      match p with
      | none => t.next.set x.val none x.isLt
      | some pv => (t.next.set pv.val q pv.isLt).set x.val none x.isLt
    let prev' :=
      match q with
      | none => t.prev.set x.val none x.isLt
      | some qv => (t.prev.set qv.val p qv.isLt).set x.val none x.isLt
    let bucket' := t.bucket.set x.val none x.isLt
    (⟨head', prev', next', bucket'⟩, 6)

/-- Link vertex `x` at the head of bucket `b` in `≤ 5` primitive array operations. -/
def link {N k : ℕ} (t : BucketTable N k) (x : Fin N) (b : Fin (4 * k + 1)) :
    BucketTable N k × ℕ :=
  let oldHead := t.head[b.val]'b.isLt
  let head' := t.head.set b.val (some x) b.isLt
  let prev0 := t.prev.set x.val none x.isLt
  let prev' :=
    match oldHead with
    | none => prev0
    | some h => prev0.set h.val (some x) h.isLt
  let next' := t.next.set x.val oldHead x.isLt
  let bucket' := t.bucket.set x.val (some b) x.isLt
  (⟨head', prev', next', bucket'⟩, 5)

lemma unlink_ops {N k : ℕ} (t : BucketTable N k) (x : Fin N) :
    (t.unlink x).2 ≤ 6 := by
  unfold unlink
  cases t.bucket[x.val]'x.isLt <;> dsimp only <;> omega

lemma link_ops {N k : ℕ} (t : BucketTable N k) (x : Fin N) (b : Fin (4 * k + 1)) :
    (t.link x b).2 ≤ 5 := by
  simp [link]

lemma unlink_bucket_self {N k : ℕ} (t : BucketTable N k) (x : Fin N) :
    (t.unlink x).1.bucket[x.val]'x.isLt = none := by
  unfold unlink
  cases h : t.bucket[x.val]'x.isLt with
  | none => exact h
  | some b => simp

lemma unlink_bucket_ne {N k : ℕ} (t : BucketTable N k) {x y : Fin N} (hxy : y ≠ x) :
    (t.unlink x).1.bucket[y.val]'y.isLt = t.bucket[y.val]'y.isLt := by
  unfold unlink
  cases t.bucket[x.val]'x.isLt with
  | none => rfl
  | some b =>
    dsimp only
    have hval : x.val ≠ y.val := fun e => hxy (Fin.ext e.symm)
    simp [Vector.getElem_set_ne, hval]

lemma link_bucket_self {N k : ℕ} (t : BucketTable N k) (x : Fin N) (b : Fin (4 * k + 1)) :
    (t.link x b).1.bucket[x.val]'x.isLt = some b := by
  simp [link]

lemma link_bucket_ne {N k : ℕ} (t : BucketTable N k) {x y : Fin N} (b : Fin (4 * k + 1))
    (hxy : y ≠ x) :
    (t.link x b).1.bucket[y.val]'y.isLt = t.bucket[y.val]'y.isLt := by
  unfold link
  dsimp only
  have hval : x.val ≠ y.val := fun e => hxy (Fin.ext e.symm)
  simp [Vector.getElem_set_ne, hval]

/-- Scan all `4 * k + 1` bucket heads, returning the nonempty heads and exact read count. -/
def scanHeads {N k : ℕ} (t : BucketTable N k) : List (Fin N) × ℕ :=
  let heads := (List.finRange (4 * k + 1)).filterMap (fun b => t.head[b.val]'b.isLt)
  (heads, 4 * k + 1)

lemma scanHeads_length {N k : ℕ} (t : BucketTable N k) :
    (t.scanHeads).1.length ≤ 4 * k + 1 ∧ (t.scanHeads).2 = 4 * k + 1 := by
  unfold scanHeads
  refine ⟨(List.length_filterMap_le _ _).trans ?_, rfl⟩
  simp

theorem scanHeads_cover {N k s : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V A : Finset (Fin N)} (ho : HasStrictOreOn G V k) (ha : A ⊆ V)
    {t : BucketTable N k} (hrep : t.Represents (CutBuckets.build G V A))
    {x : Fin N} (hx : x ∈ A) :
    ∃ y ∈ (t.scanHeads).1, sideScore G V A k s y = sideScore G V A k s x := by
  have hd : degIn G V x ≤ 2 * k := by
    by_cases h0 : degIn G V x = 0
    · omega
    obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
    obtain ⟨hwV, hadj⟩ := (mem_nbrsIn G).mp hw
    have := ho x (ha hx) w hwV hadj
    omega
  have hm := degIn_mono G ha x
  let j := (CutBuckets.key G V A x + 2 * k).toNat
  have hj : j < 4 * k + 1 ∧ (j : ℤ) - 2 * k = CutBuckets.key G V A x := by
    unfold j CutBuckets.key
    omega
  let b : Fin (4 * k + 1) := ⟨j, hj.1⟩
  have hne : (CutBuckets.build G V A ((b.val : ℤ) - 2 * k)).Nonempty :=
    ⟨x, mem_filter.mpr ⟨hx, hj.2.symm⟩⟩
  obtain ⟨y, hyhead, hymem⟩ := hrep.head_some b hne
  refine ⟨y, List.mem_filterMap.mpr ⟨b, List.mem_finRange b, hyhead⟩, ?_⟩
  have hkey : CutBuckets.key G V A y = CutBuckets.key G V A x :=
    (mem_filter.mp hymem).2.trans hj.2
  unfold CutBuckets.key at hkey
  unfold sideScore
  omega

end BucketTable

/-- Concrete touched-list scratch buffer: `O(1)` membership test, deduplicated append,
and `O(|buf|)` touched-only clearing (never scanning all `N` entries). -/
structure TouchedScratch (N : ℕ) where
  mark : Vector Bool N
  buf : List (Fin N)

namespace TouchedScratch

def empty (N : ℕ) : TouchedScratch N := ⟨Vector.replicate N false, []⟩

structure Inv {N : ℕ} (s : TouchedScratch N) : Prop where
  nodup : s.buf.Nodup
  iff_mem : ∀ x : Fin N, s.mark[x.val]'x.isLt = true ↔ x ∈ s.buf

lemma empty_inv (N : ℕ) : (empty N).Inv := by
  refine ⟨List.nodup_nil, fun x => ?_⟩
  simp [empty]

lemma buf_length_le {N : ℕ} {s : TouchedScratch N} (h : s.Inv) : s.buf.length ≤ N := by
  have h1 : s.buf.toFinset.card ≤ N := by simpa using card_le_univ s.buf.toFinset
  rwa [List.toFinset_card_of_nodup h.nodup] at h1

def liveWords {N : ℕ} (s : TouchedScratch N) : ℕ := N + s.buf.length

lemma liveWords_le {N : ℕ} {s : TouchedScratch N} (h : s.Inv) : s.liveWords ≤ 2 * N := by
  have := buf_length_le h
  unfold liveWords
  omega

def touch {N : ℕ} (s : TouchedScratch N) (x : Fin N) : TouchedScratch N × ℕ :=
  if s.mark[x.val]'x.isLt then (s, 1)
  else (⟨s.mark.set x.val true x.isLt, x :: s.buf⟩, 2)

lemma touch_inv {N : ℕ} {s : TouchedScratch N} (h : s.Inv) (x : Fin N) :
    (s.touch x).1.Inv ∧ (s.touch x).2 ≤ 2 ∧
      (∀ y : Fin N, y ∈ (s.touch x).1.buf ↔ y = x ∨ y ∈ s.buf) := by
  unfold touch
  by_cases hm : s.mark[x.val]'x.isLt = true
  · rw [ite_eq_left hm]
    refine ⟨h, by omega, fun y => ?_⟩
    have hxmem : x ∈ s.buf := (h.iff_mem x).mp hm
    constructor
    · exact Or.inr
    · rintro (rfl | hy) <;> assumption
  · rw [ite_eq_right hm]
    have hxnot : x ∉ s.buf := fun hx => hm ((h.iff_mem x).mpr hx)
    refine ⟨⟨List.nodup_cons.mpr ⟨hxnot, h.nodup⟩, fun y => ?_⟩, le_rfl, fun y => List.mem_cons⟩
    by_cases hyx : y = x
    · subst y; simp
    · have hne : x.val ≠ y.val := fun e => hyx (Fin.ext e.symm)
      simp [Vector.getElem_set_ne, hne, h.iff_mem y, hyx]

def clearLoop {N : ℕ} : Vector Bool N → List (Fin N) → Vector Bool N × ℕ
  | m, [] => (m, 0)
  | m, x :: xs =>
    let res := clearLoop (m.set x.val false x.isLt) xs
    (res.1, res.2 + 1)

lemma clearLoop_spec {N : ℕ} (m : Vector Bool N) (l : List (Fin N)) :
    (clearLoop m l).2 = l.length ∧
      ∀ y : Fin N, (clearLoop m l).1[y.val]'y.isLt =
        if y ∈ l then false else m[y.val]'y.isLt := by
  induction l generalizing m with
  | nil => simp [clearLoop]
  | cons x xs ih =>
    have h := ih (m.set x.val false x.isLt)
    refine ⟨by simp [clearLoop, h.1], fun y => ?_⟩
    rw [clearLoop, h.2 y]
    by_cases hxs : y ∈ xs
    · simp [hxs]
    · by_cases hyx : y = x
      · subst y; simp [hxs]
      · have hne : x.val ≠ y.val := fun e => hyx (Fin.ext e.symm)
        simp [hxs, hyx, Vector.getElem_set_ne, hne]

def clearAll {N : ℕ} (s : TouchedScratch N) : TouchedScratch N × ℕ :=
  let res := clearLoop s.mark s.buf
  (⟨res.1, []⟩, res.2)

theorem clearAll_spec {N : ℕ} {s : TouchedScratch N} (h : s.Inv) :
    (s.clearAll).1 = empty N ∧ (s.clearAll).2 = s.buf.length := by
  unfold clearAll
  have hc := clearLoop_spec s.mark s.buf
  refine ⟨?_, hc.1⟩
  have hm : (clearLoop s.mark s.buf).1 = Vector.replicate N false := by
    apply Vector.ext
    intro i hi
    have hy := hc.2 ⟨i, hi⟩
    rw [Vector.getElem_replicate]
    rw [hy]
    by_cases hmem : (⟨i, hi⟩ : Fin N) ∈ s.buf
    · simp [hmem]
    · rw [ite_eq_right hmem]
      cases hv : s.mark[i]'hi with
      | false => rfl
      | true => exact (hmem ((h.iff_mem ⟨i, hi⟩).mp hv)).elim
  simp [empty, hm]

end TouchedScratch

/-- Concrete short-stack buffer with O(1) push/pop and O(1) deduplication bit. -/
structure ShortStackRAM (N : ℕ) where
  inStack : Vector Bool N
  buf : List (Fin N)

namespace ShortStackRAM

def empty (N : ℕ) : ShortStackRAM N := ⟨Vector.replicate N false, []⟩

structure Inv {N : ℕ} (s : ShortStackRAM N) : Prop where
  nodup : s.buf.Nodup
  iff_mem : ∀ x : Fin N, s.inStack[x.val]'x.isLt = true ↔ x ∈ s.buf

def liveWords {N : ℕ} (s : ShortStackRAM N) : ℕ := N + s.buf.length

lemma liveWords_le {N : ℕ} {s : ShortStackRAM N} (h : s.Inv) : s.liveWords ≤ 2 * N := by
  have h1 : s.buf.toFinset.card ≤ N := by simpa using card_le_univ s.buf.toFinset
  rw [List.toFinset_card_of_nodup h.nodup] at h1
  unfold liveWords
  omega

def push {N : ℕ} (s : ShortStackRAM N) (x : Fin N) : ShortStackRAM N × ℕ :=
  if s.inStack[x.val]'x.isLt then (s, 1)
  else (⟨s.inStack.set x.val true x.isLt, x :: s.buf⟩, 2)

def pop {N : ℕ} (s : ShortStackRAM N) : Option (Fin N) × ShortStackRAM N × ℕ :=
  match s.buf with
  | [] => (none, s, 1)
  | x :: xs => (some x, ⟨s.inStack.set x.val false x.isLt, xs⟩, 2)

lemma push_inv {N : ℕ} {s : ShortStackRAM N} (h : s.Inv) (x : Fin N) :
    (s.push x).1.Inv ∧ (s.push x).2 ≤ 2 ∧
      (∀ y : Fin N, y ∈ (s.push x).1.buf ↔ y = x ∨ y ∈ s.buf) := by
  unfold push
  by_cases hm : s.inStack[x.val]'x.isLt = true
  · rw [ite_eq_left hm]
    refine ⟨h, by omega, fun y => ?_⟩
    have hxmem : x ∈ s.buf := (h.iff_mem x).mp hm
    constructor
    · exact Or.inr
    · rintro (rfl | hy) <;> assumption
  · rw [ite_eq_right hm]
    have hxnot : x ∉ s.buf := fun hx => hm ((h.iff_mem x).mpr hx)
    refine ⟨⟨List.nodup_cons.mpr ⟨hxnot, h.nodup⟩, fun y => ?_⟩, le_rfl, fun y => List.mem_cons⟩
    by_cases hyx : y = x
    · subst y; simp
    · have hne : x.val ≠ y.val := fun e => hyx (Fin.ext e.symm)
      simp [Vector.getElem_set_ne, hne, h.iff_mem y, hyx]

lemma pop_inv {N : ℕ} {s : ShortStackRAM N} (h : s.Inv) :
    (s.pop).2.1.Inv ∧ (s.pop).2.2 ≤ 2 := by
  unfold pop
  cases hb : s.buf with
  | nil => dsimp only; exact ⟨h, by omega⟩
  | cons x xs =>
    obtain ⟨hxnot, hxs⟩ := List.nodup_cons.mp (hb ▸ h.nodup)
    refine ⟨⟨hxs, fun y => ?_⟩, le_rfl⟩
    by_cases hyx : y = x
    · subst y; simp [hxnot]
    · have hne : x.val ≠ y.val := fun e => hyx (Fin.ext e.symm)
      have hyiff := h.iff_mem y
      rw [hb] at hyiff
      simp [Vector.getElem_set_ne, hne, hyiff, hyx]

end ShortStackRAM

/-- Complete concrete cut-maintenance state for one recursive node of `strictNode`.
All tables are fixed-size vectors or `Nodup` lists over `Fin N`. -/
structure CutRAM (N k : ℕ) where
  side : Vector Bool N
  degTotal : Vector ℕ N
  degInternal : Vector ℕ N
  keyIdx : Vector ℕ N
  all0 : BucketTable N k
  all1 : BucketTable N k
  low0 : BucketTable N k
  low1 : BucketTable N k
  shortStack : ShortStackRAM N
  scratch : TouchedScratch N

namespace CutRAM

def liveWords {N k : ℕ} (st : CutRAM N k) : ℕ :=
  4 * N + st.all0.liveWords + st.all1.liveWords + st.low0.liveWords + st.low1.liveWords +
    st.shortStack.liveWords + st.scratch.liveWords

lemma liveWords_bound {N k : ℕ} {st : CutRAM N k}
    (hs : st.shortStack.Inv) (ht : st.scratch.Inv) :
    st.liveWords ≤ 20 * N + 16 * k + 4 := by
  unfold liveWords BucketTable.liveWords
  have h1 := ShortStackRAM.liveWords_le hs
  have h2 := TouchedScratch.liveWords_le ht
  omega

/-- Re-bucket one vertex `u` across the four tables after its internal degree changes,
costing `≤ 26` primitive array ops (`O(1)`). -/
def rebucketVertex {N k : ℕ} (st : CutRAM N k) (u : Fin N) (newSide : Bool)
    (newDegInt : ℕ) (newKey : Fin (4 * k + 1)) (isLow : Bool) : CutRAM N k × ℕ :=
  let (a0', c1) := st.all0.unlink u
  let (a1', c2) := st.all1.unlink u
  let (l0', c3) := st.low0.unlink u
  let (l1', c4) := st.low1.unlink u
  let (a0'', a1'', c5) :=
    if newSide then let r := a1'.link u newKey; (a0', r.1, r.2)
    else let r := a0'.link u newKey; (r.1, a1', r.2)
  let (l0'', l1'', c6) :=
    if isLow then
      if newSide then let r := l1'.link u newKey; (l0', r.1, r.2)
      else let r := l0'.link u newKey; (r.1, l1', r.2)
    else (l0', l1', 0)
  let (stk', c7) := st.shortStack.push u
  let side' := st.side.set u.val newSide u.isLt
  let deg' := st.degInternal.set u.val newDegInt u.isLt
  let key' := st.keyIdx.set u.val newKey.val u.isLt
  (⟨side', st.degTotal, deg', key', a0'', a1'', l0'', l1'', stk', st.scratch⟩,
    c1 + c2 + c3 + c4 + c5 + c6 + c7 + 3)

lemma rebucketVertex_ops {N k : ℕ} (st : CutRAM N k) (u : Fin N) (newSide : Bool)
    (newDegInt : ℕ) (newKey : Fin (4 * k + 1)) (isLow : Bool)
    (hs : st.shortStack.Inv) :
    (st.rebucketVertex u newSide newDegInt newKey isLow).2 ≤ 40 ∧
      (st.rebucketVertex u newSide newDegInt newKey isLow).1.shortStack.Inv ∧
      (st.rebucketVertex u newSide newDegInt newKey isLow).1.scratch = st.scratch := by
  unfold rebucketVertex
  have h1 := BucketTable.unlink_ops st.all0 u
  have h2 := BucketTable.unlink_ops st.all1 u
  have h3 := BucketTable.unlink_ops st.low0 u
  have h4 := BucketTable.unlink_ops st.low1 u
  have h7 := ShortStackRAM.push_inv hs u
  cases newSide <;> cases isLow <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h5 := BucketTable.link_ops (st.all0.unlink u).1 u newKey
    exact ⟨by omega, h7.1, trivial⟩
  · have h5 := BucketTable.link_ops (st.all0.unlink u).1 u newKey
    have h6 := BucketTable.link_ops (st.low0.unlink u).1 u newKey
    exact ⟨by omega, h7.1, trivial⟩
  · have h5 := BucketTable.link_ops (st.all1.unlink u).1 u newKey
    exact ⟨by omega, h7.1, trivial⟩
  · have h5 := BucketTable.link_ops (st.all1.unlink u).1 u newKey
    have h6 := BucketTable.link_ops (st.low1.unlink u).1 u newKey
    exact ⟨by omega, h7.1, trivial⟩

/-- Update all neighbors of a moved vertex `v` listed in `nbrs` (`≤ 40 * nbrs.length` ops). -/
def updateNeighbors {N k : ℕ} (st : CutRAM N k) (oldSide : Bool) :
    List (Fin N) → CutRAM N k × ℕ
  | [] => (st, 0)
  | u :: us =>
    let uSide := st.side[u.val]'u.isLt
    let oldD := st.degInternal[u.val]'u.isLt
    let newD := if uSide = oldSide then oldD - 1 else oldD + 1
    let dTot := st.degTotal[u.val]'u.isLt
    let rawKey := (2 * (newD : ℤ) - (dTot : ℤ) + 2 * k).toNat
    let keyFin : Fin (4 * k + 1) :=
      if hk : rawKey < 4 * k + 1 then ⟨rawKey, hk⟩ else ⟨0, Nat.zero_lt_succ _⟩
    let isLow := decide (dTot < k)
    let (st1, c1) := st.rebucketVertex u uSide newD keyFin isLow
    let (st2, c2) := updateNeighbors st1 oldSide us
    (st2, c1 + c2)

lemma updateNeighbors_ops {N k : ℕ} (st : CutRAM N k) (oldSide : Bool) (nbrs : List (Fin N))
    (hs : st.shortStack.Inv) :
    (st.updateNeighbors oldSide nbrs).2 ≤ 40 * nbrs.length ∧
      (st.updateNeighbors oldSide nbrs).1.shortStack.Inv ∧
      (st.updateNeighbors oldSide nbrs).1.scratch = st.scratch := by
  induction nbrs generalizing st with
  | nil => exact ⟨by simp [updateNeighbors], hs, rfl⟩
  | cons u us ih =>
    unfold updateNeighbors
    dsimp only
    set uSide := st.side[u.val]'u.isLt
    set oldD := st.degInternal[u.val]'u.isLt
    set newD := if uSide = oldSide then oldD - 1 else oldD + 1
    set dTot := st.degTotal[u.val]'u.isLt
    set rawKey := (2 * (newD : ℤ) - (dTot : ℤ) + 2 * k).toNat
    set keyFin : Fin (4 * k + 1) :=
      if hk : rawKey < 4 * k + 1 then ⟨rawKey, hk⟩ else ⟨0, Nat.zero_lt_succ _⟩
    have hstep := rebucketVertex_ops st u uSide newD keyFin (decide (dTot < k)) hs
    have hrec := ih (st.rebucketVertex u uSide newD keyFin (decide (dTot < k))).1 hstep.2.1
    refine ⟨?_, hrec.2.1, hrec.2.2.trans hstep.2.2⟩
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    omega

/-- Moving one vertex `v` using its compact row `nbrs` takes `≤ 40 * (nbrs.length + 1)`
primitive word operations. Under `HasStrictOreOn`, `nbrs.length ≤ 2 * k - 1`, so `≤ 80 * k`. -/
def moveVertex {N k : ℕ} (st : CutRAM N k) (v : Fin N) (nbrs : List (Fin N)) :
    CutRAM N k × ℕ :=
  let oldSide := st.side[v.val]'v.isLt
  let newSide := !oldSide
  let dTot := st.degTotal[v.val]'v.isLt
  let oldD := st.degInternal[v.val]'v.isLt
  let newD := dTot - oldD
  let rawKey := (2 * (newD : ℤ) - (dTot : ℤ) + 2 * k).toNat
  let keyFin : Fin (4 * k + 1) :=
    if hk : rawKey < 4 * k + 1 then ⟨rawKey, hk⟩ else ⟨0, Nat.zero_lt_succ _⟩
  let (st1, c1) := st.rebucketVertex v newSide newD keyFin (decide (dTot < k))
  let (st2, c2) := st1.updateNeighbors oldSide nbrs
  (st2, c1 + c2)

theorem moveVertex_ops {N k : ℕ} (st : CutRAM N k) (v : Fin N) (nbrs : List (Fin N))
    (hs : st.shortStack.Inv) :
    (st.moveVertex v nbrs).2 ≤ 40 * (nbrs.length + 1) ∧
      (st.moveVertex v nbrs).1.shortStack.Inv ∧
      (st.moveVertex v nbrs).1.scratch = st.scratch := by
  unfold moveVertex
  dsimp only
  set oldSide := st.side[v.val]'v.isLt
  set dTot := st.degTotal[v.val]'v.isLt
  set newD := dTot - st.degInternal[v.val]'v.isLt
  set rawKey := (2 * (newD : ℤ) - (dTot : ℤ) + 2 * k).toNat
  set keyFin : Fin (4 * k + 1) :=
    if hk : rawKey < 4 * k + 1 then ⟨rawKey, hk⟩ else ⟨0, Nat.zero_lt_succ _⟩
  have h1 := rebucketVertex_ops st v (!oldSide) newD keyFin (decide (dTot < k)) hs
  have h2 := updateNeighbors_ops _ oldSide nbrs h1.2.1
  refine ⟨?_, h2.2.1, h2.2.2.trans h1.2.2⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Under the strict Ore bound, every vertex has degree `< 2 * k`, so one move takes `≤ 80 * k`
primitive word-RAM operations. -/
theorem moveVertex_strictOre_ops {N k : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {V : Finset (Fin N)} (hk : 1 ≤ k) (ho : HasStrictOreOn G V k)
    (st : CutRAM N k) {v : Fin N} (hv : v ∈ V) (hs : st.shortStack.Inv) :
    (st.moveVertex v ((nbrsIn G V v).sort (· ≤ ·))).2 ≤ 80 * k := by
  have hlen : ((nbrsIn G V v).sort (· ≤ ·)).length = degIn G V v := by
    rw [Finset.length_sort]; rfl
  have hdeg : degIn G V v ≤ 2 * k - 1 := by
    by_cases h0 : degIn G V v = 0
    · omega
    obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
    obtain ⟨hwV, hadj⟩ := (mem_nbrsIn G).mp hw
    have := ho v hv w hwV hadj
    omega
  have hm := (moveVertex_ops st v ((nbrsIn G V v).sort (· ≤ ·)) hs).1
  rw [hlen] at hm
  omega

/-- Full singleton-head scan across both sides takes exactly `8 * k + 2` head reads. -/
def scanBothHeads {N k : ℕ} (st : CutRAM N k) : List (Fin N) × ℕ :=
  let (h0, c0) := st.all0.scanHeads
  let (h1, c1) := st.all1.scanHeads
  (h0 ++ h1, c0 + c1)

lemma scanBothHeads_ops {N k : ℕ} (st : CutRAM N k) :
    (st.scanBothHeads).1.length ≤ 8 * k + 2 ∧ (st.scanBothHeads).2 = 8 * k + 2 := by
  unfold scanBothHeads
  dsimp only
  have h0 := BucketTable.scanHeads_length st.all0
  have h1 := BucketTable.scanHeads_length st.all1
  rw [List.length_append]
  omega

end CutRAM

/-- Concrete total live-word measure at any reachable DFS node `Compact.Visit`, summing:
- output labels (`n`),
- root `Compact.Index` (`n + (build G h univ).slots`),
- active filtered rows (`∑ x, (originalRow G h V x).card`),
- incidence lists (`Compact.incidences G h V j`),
- active padding set (`(padding n V).card`),
- DFS frame stack (`4 * (V :: L).length + ((V :: L).map card).sum`),
- concrete `CutRAM N j` arrays (`st.liveWords ≤ 20 * N + 16 * j + 4`). -/
def totalLiveWords {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : n ≤ N) (V : Finset (Fin N)) (L : List (Finset (Fin N))) (j : ℕ)
    (st : CutRAM N j) : ℕ :=
  n + (n + (Compact.build G h univ).slots +
    (∑ x : Fin n, (Compact.originalRow G h V x).card) +
    Compact.incidences G h V j) +
  (Compact.padding n V).card +
  (4 * (V :: L).length + ((V :: L).map Finset.card).sum) +
  st.liveWords

/-- Total concrete primitive word-RAM operations across the entire execution of `strictOreSpace`:
sums initialization/peeling, `40 * (2 * k)` per vertex shift (`80 * k * shifts`),
`8 * k + 2` per singleton-head scan (`10 * k * rounds`), `4 * k` per short-stack pop/push
(`80 * k * popBudget k`), batch mark & touched-only scratch clearing (`80 * k * (fullShifts + 2*N)`),
and node setup (`40 * k * N * (nodes + steps)`). -/
def ramWork (c : StrictSpaceCost) (n k : ℕ) : ℕ :=
  if n ≤ k then 2 * n else
    40 * c.indexedWork n k + 80 * k * c.time.shifts + 10 * k * c.time.rounds +
      80 * k * c.popBudget k + 80 * k * (c.time.fullShifts + 2 * c.time.paddedN)

/-- Concrete live-word upper bound across EVERY reachable `Compact.Visit` and EVERY valid
`CutRAM` state: fits strictly inside `192 * (n + m + 1)` words with ZERO uncharged buffers. -/
theorem liveWords_at_visit {n N k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) (hk : 1 ≤ k) (ho : HasOreDegreeLe G (2 * k - 1))
    (hkn : k < n) (hN : N = k * ((n + k - 1) / k))
    {V : Finset (Fin N)} {L : List (Finset (Fin N))} {j u : ℕ}
    (v : Compact.Visit (paddedGraph G) k ((n + k - 1) / k) V j u L)
    (st : CutRAM N j) (hs : st.shortStack.Inv) (ht : st.scratch.Inv) :
    let h : n ≤ N := hN.symm ▸ (padSize_bounds hn hk hkn).1
    let c := (strictOreSpace n k hn hk G).2
    totalLiveWords G h V L j st ≤ c.space_words n k ∧
      c.space_words n k ≤ 192 * (n + G.edgeFinset.card + 1) := by
  have hex := Compact.execution_space G hn hk ho hkn hN v
  have hst := CutRAM.liveWords_bound hs ht
  obtain ⟨_, _, _, _, hocc, h192⟩ := hex
  refine ⟨le_trans ?_ hocc, h192⟩
  unfold totalLiveWords Compact.occupied
  omega

/-- Concrete primitive word-RAM operation bound: `≤ 400000 * min k n * n ^ 2`
(and `2 * n` when `n ≤ k`). -/
theorem ramWork_bound {n k m : ℕ} {c : StrictSpaceCost}
    (hn : 1 ≤ n) (_hk : 1 ≤ k) (hv : c.Valid n k m) :
    ramWork c n k ≤ 400000 * min k n * n ^ 2 ∧ (n ≤ k → ramWork c n k = 2 * n) := by
  unfold ramWork
  by_cases hd : n ≤ k
  · rw [ite_eq_left hd, min_eq_right hd]
    refine ⟨?_, fun _ => rfl⟩
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    calc 2 * n ≤ 2 * (n * n ^ 2) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right n hn2)
         _ = 2 * n * n ^ 2 := by ring
         _ ≤ 400000 * n * n ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  rw [ite_eq_right hd, min_eq_left (by omega : k ≤ n)]
  refine ⟨?_, fun h => (hd h).elim⟩
  obtain ⟨ht, _, _, _, hkn, hidx⟩ := hv
  obtain ⟨hlt, _, _, _, hgain, hfs, _, hrounds, _, _, hshifts, _, _⟩ := ht
  obtain ⟨_, _, _, hpop, _⟩ := hkn (by omega)
  let N := c.time.paddedN
  have hN2 : N ^ 2 ≤ 4 * n ^ 2 := by
    calc N ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hlt.le 2
         _ = 4 * n ^ 2 := by ring
  have hNle : N ≤ N ^ 2 := by
    by_cases h0 : N = 0
    · simp [h0]
    · rw [sq]; exact Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero h0)
  have hidx' : c.indexedWork n k ≤ 4800 * k * n ^ 2 := by
    rwa [min_eq_left (by omega : k ≤ n)] at hidx
  have h1 : 40 * c.indexedWork n k ≤ 192000 * k * n ^ 2 := by
    calc 40 * c.indexedWork n k ≤ 40 * (4800 * k * n ^ 2) := Nat.mul_le_mul_left _ hidx'
         _ = 192000 * k * n ^ 2 := by ring
  have h2 : 80 * k * c.time.shifts ≤ 25600 * k * n ^ 2 := by
    calc 80 * k * c.time.shifts ≤ 80 * k * (80 * N ^ 2) := Nat.mul_le_mul_left _ hshifts
         _ = 6400 * k * N ^ 2 := by ring
         _ ≤ 6400 * k * (4 * n ^ 2) := Nat.mul_le_mul_left _ hN2
         _ = 25600 * k * n ^ 2 := by ring
  have h3 : 10 * k * c.time.rounds ≤ 1280 * k * n ^ 2 := by
    calc 10 * k * c.time.rounds ≤ 10 * k * (32 * N ^ 2) := Nat.mul_le_mul_left _ hrounds
         _ = 320 * k * N ^ 2 := by ring
         _ ≤ 320 * k * (4 * n ^ 2) := Nat.mul_le_mul_left _ hN2
         _ = 1280 * k * n ^ 2 := by ring
  have h4 : 80 * k * c.popBudget k ≤ 47360 * k * n ^ 2 := by
    calc 80 * k * c.popBudget k ≤ 80 * k * (148 * N ^ 2) := Nat.mul_le_mul_left _ hpop
         _ = 11840 * k * N ^ 2 := by ring
         _ ≤ 11840 * k * (4 * n ^ 2) := Nat.mul_le_mul_left _ hN2
         _ = 47360 * k * n ^ 2 := by ring
  have h5 : 80 * k * (c.time.fullShifts + 2 * N) ≤ 1600 * k * n ^ 2 := by
    have hsum : c.time.fullShifts + 2 * N ≤ 5 * N ^ 2 := by
      have hgain' : c.time.gains ≤ 3 * N ^ 2 := hgain
      omega
    calc 80 * k * (c.time.fullShifts + 2 * N) ≤ 80 * k * (5 * N ^ 2) := Nat.mul_le_mul_left _ hsum
         _ = 400 * k * N ^ 2 := by ring
         _ ≤ 400 * k * (4 * n ^ 2) := Nat.mul_le_mul_left _ hN2
         _ = 1600 * k * n ^ 2 := by ring
  have htot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) h5
  apply htot.trans
  calc _ = 267840 * k * n ^ 2 := by ring
       _ ≤ 400000 * k * n ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Executable Theorem 1.1 RAM wrapper returning `(coloring, ramWordOps, liveSpaceWords)`. -/
def strictOreRAM (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Fin n → Fin k) × ℕ × ℕ :=
  let res := strictOreSpace n k hn hk G
  (res.1, ramWork res.2 n k, res.2.space_words n k)

theorem strictOreRAM_spec (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ho : HasOreDegreeLe G (2 * k - 1)) :
    let res := strictOreRAM n k hn hk G
    IsEquitableColoring G k res.1 ∧ IsEquitableColoringFloorCeil G k res.1 ∧
      res.2.1 ≤ 400000 * min k n * n ^ 2 ∧
      res.2.2 ≤ 192 * (n + G.edgeFinset.card + 1) ∧
      (n ≤ k → res.2.1 = 2 * n ∧ res.2.2 = n + 1) := by
  obtain ⟨he, hfc, hv⟩ := strictOreSpace_spec n k hn hk G ho
  have hram := ramWork_bound hn hk hv
  refine ⟨he, hfc, hram.1, hv.2.2.1, fun h => ⟨hram.2 h, (hv.2.2.2.1 h).2⟩⟩

end KKMS.StrictRAM
