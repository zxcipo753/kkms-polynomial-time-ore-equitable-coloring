module

public import KKMS.StageBudget

@[expose] public section

/-! Concrete word-RAM operational and simultaneous-live-object refinement for Theorem 1.6
(quadratic-time compensation from an equal coloring, uniformly in `r`).
Explicitly accounts for every simultaneously live matrix, color-indexed contact table,
arc table, dense matching matrix, vertex scratch vector, and saved clique-restoration frame,
together with per-operation word-RAM counts for row construction, membership checks,
rigidity trials, local switch states, matching probes, three-color cycles, six-vertex
squares, port recolorings, and restoration lifts. -/

namespace KKMS.CompensationRAM

open SimpleGraph Finset StageSearch

/-- Concrete live-memory layout simultaneously resident during `StageDriver.descend`:
- `adjMat`: adjacency matrix (`n * n` words)
- `idxMat`: vertex index / position matrix (`n * n` words)
- `contactTable`, `inArcs`, `outArcs`: three `n × r` indexed tables (`3 * n * r` words)
- `denseMatch`: dense list-matching matrix (`r * r` words)
- `vertexVecs`: 8 vertex-indexed vectors (current color, trial color, degrees, marks,
  labels, visited flags, port path index, shift successors — `8 * n` words)
- `savedFrames`: stack of at most `d` clique-restoration frames (`2 * r + 4` words each:
  `r` clique vertices, `r` port vertices, 2 overlay endpoints, 2 frame delimiters). -/
structure LiveLayout (n r : ℕ) where
  adjMat : Vector (Vector Bool n) n
  idxMat : Vector (Vector ℕ n) n
  contactTable : Vector (Vector (Option (Fin n)) r) n
  inArcs : Vector (Vector (Option (Fin n)) r) n
  outArcs : Vector (Vector (Option (Fin n)) r) n
  denseMatch : Vector (Vector Bool r) r
  vertexVecs : Vector (Vector ℕ n) 8
  savedFrames : List (Vector ℕ (2 * r + 4))

namespace LiveLayout

/-- Literal word count of every simultaneously live array and saved restoration frame. -/
def liveWords {n r : ℕ} (L : LiveLayout n r) : ℕ :=
  2 * n ^ 2 + 3 * (n * r) + r ^ 2 + 8 * n + (2 * r + 4) * L.savedFrames.length

theorem liveWords_eq_budget {n r : ℕ} (L : LiveLayout n r) (c : CompensationBudget)
    (hlen : L.savedFrames.length ≤ c.descents) :
    L.liveWords ≤ c.words n r := by
  unfold liveWords CompensationBudget.words
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hlen) _

theorem liveWords_quadratic {n r : ℕ} (L : LiveLayout n r) (hr0 : 1 ≤ r) (hr : r ≤ n)
    (hdepth : r * L.savedFrames.length ≤ n) (hn : 1 ≤ n) :
    L.liveWords ≤ 20 * n ^ 2 := by
  have hnr : n * r ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ hr
  have hr2 : r ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hr 2
  have hn2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right n hn
  have hlen : L.savedFrames.length ≤ n :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans hdepth
  unfold liveWords
  have hfr : (2 * r + 4) * L.savedFrames.length ≤ 6 * n := by
    rw [add_mul, mul_assoc 2 r L.savedFrames.length]
    omega
  omega

/-- Every nonempty saved restoration stack pushed along a descent of length `d` (`r * d ≤ n`)
respects the `20 * n^2` simultaneous live-word cap. -/
def empty (n r : ℕ) : LiveLayout n r :=
  ⟨Vector.replicate n (Vector.replicate n false),
   Vector.replicate n (Vector.replicate n 0),
   Vector.replicate n (Vector.replicate r none),
   Vector.replicate n (Vector.replicate r none),
   Vector.replicate n (Vector.replicate r none),
   Vector.replicate r (Vector.replicate r false),
   Vector.replicate 8 (Vector.replicate n 0),
   []⟩

def pushFrame {n r : ℕ} (L : LiveLayout n r) (frame : Vector ℕ (2 * r + 4)) :
    LiveLayout n r :=
  { L with savedFrames := frame :: L.savedFrames }

lemma pushFrame_len {n r : ℕ} (L : LiveLayout n r) (frame : Vector ℕ (2 * r + 4)) :
    (L.pushFrame frame).savedFrames.length = L.savedFrames.length + 1 := rfl

end LiveLayout

/-- Complete per-operation word-RAM accounting for Theorem 1.6, explicitly charging:
- building & clearing the `n × r` contact/arc tables and membership checks per stage and rigidity call (`20 * tables`),
- copying & restoring graphs/colors on every descent (`16 * d * n * r + 16 * d * n`),
- template trials (`16 * templateTrials`),
- local switch state generation, copy & rollback (`16 * switchStates`),
- dense list-matching construction, probes & restoration (`16 * matchingProbes`),
- three-color cycle tracing, path indexing, rotation & shift trials (`16 * cycleWork`),
- six-vertex square prefix visits & lifts (`16 * squareTests`),
- port-separation vector writes & recolorings (`16 * portWrites`). -/
def ramOps (c : CompensationBudget) (n r : ℕ) : ℕ :=
  20 * c.tables n r + 16 * c.descents * (n * r + n) +
    16 * c.templateTrials + 16 * c.switchStates + 16 * c.matchingProbes +
    16 * c.cycleWork + 16 * c.squareTests + 16 * c.portWrites n

def ramFactor : ℕ := 20 * CompensationBudget.factor + 32

theorem ramOps_bound {n r : ℕ} {c : CompensationBudget} (hn : 1 ≤ n) (hr : 3 ≤ r)
    (hdiv : r ∣ n) (hv : c.Valid n r) :
    ramOps c n r ≤ ramFactor * n ^ 2 ∧ c.words n r ≤ 20 * n ^ 2 := by
  have hrn : r ≤ n := Nat.le_of_dvd hn hdiv
  obtain ⟨hd, _, _, _, htab, _, _, _, _, _, _, _, _, _, hwork, hwords⟩ := hv
  refine ⟨?_, hwords⟩
  have h1 : c.descents * (n * r + n) ≤ 2 * n ^ 2 := by
    have hdle : c.descents ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans hd
    have h1a : c.descents * (n * r) ≤ n ^ 2 := by
      calc c.descents * (n * r) = (r * c.descents) * n := by ring
           _ ≤ n * n := Nat.mul_le_mul_right n hd
           _ = n ^ 2 := by rw [sq]
    have h1b : c.descents * n ≤ n ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right n hdle
    rw [Nat.mul_add]
    omega
  have h2 : ramOps c n r ≤ 20 * c.work n r + 16 * c.descents * (n * r + n) := by
    unfold ramOps CompensationBudget.work
    omega
  calc ramOps c n r ≤ 20 * c.work n r + 16 * (c.descents * (n * r + n)) := by
          rw [← Nat.mul_assoc]; exact h2
       _ ≤ 20 * (CompensationBudget.factor * n ^ 2) + 16 * (2 * n ^ 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hwork) (Nat.mul_le_mul_left _ h1)
       _ = ramFactor * n ^ 2 := by unfold ramFactor; ring

/-- Executable Theorem 1.6 RAM wrapper returning `(result, ramWordOps, peakLiveWords)`. -/
def compensationRAM {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin r) : Option (Fin n → Fin r) × ℕ × ℕ :=
  let res := StageSearch.solve G f
  (res.1, ramOps res.2 n r, res.2.words n r)

theorem compensationRAM_spec {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r) (hdiv : r ∣ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin r)
    (ho : HasOreDegreeLe G (2 * r)) (he : IsEqualColoring G r f) :
    let res := compensationRAM G f
    (res.1 = none ↔ IsRigid G r) ∧
      (∀ c, res.1 = some c → IsNearColoring G r c) ∧
      res.2.1 ≤ ramFactor * n ^ 2 ∧
      res.2.2 ≤ 20 * n ^ 2 ∧
      ∀ L : LiveLayout n r, L.savedFrames.length ≤ (StageSearch.solve G f).2.descents →
        L.liveWords ≤ res.2.2 := by
  have hs := StageSearch.solve_spec hn hr hdiv G f ho he
  have hram := ramOps_bound hn hr hdiv hs.2.2
  refine ⟨hs.1, hs.2.1, hram.1, hram.2, fun L hlen => LiveLayout.liveWords_eq_budget L _ hlen⟩

end KKMS.CompensationRAM
