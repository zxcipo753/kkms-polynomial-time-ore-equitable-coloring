module

public import KKMS.Spec
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Resource specifications for indexed rows. An incidence occupies one neighbor slot.
Vertex subsets use linked lists over a common index set, with a membership bit per
index. The counts are for these representations, independent of Lean's runtime. -/

namespace KKMS

open SimpleGraph

/-- The input has one index per vertex and two slots per edge. -/
def rowVolume {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∑ v : Fin n, G.degree v

/-- The strict algorithm keeps its old search counters. Only original rows are stored.
The two copies after the input are the active rows and the incidence lists. -/
structure StrictSpaceCost where
  time : StrictCost
  rowSlots : ℕ
  deriving DecidableEq, Repr

namespace StrictSpaceCost

/-- Space for the returned labels, input, filtered and incidence rows, the shared list,
active and pending lists, four two-ended bucket tables, frame descriptors and scratch.
The direct branch writes labels without building rows or allocating palette arrays. -/
def space_words (c : StrictSpaceCost) (n k : ℕ) : ℕ :=
  if n ≤ k then n + 1 else
    n + (n + 3 * c.rowSlots) + (c.time.paddedN - n) + 2 * c.time.paddedN +
    8 * (4 * k + 1) + 4 * c.time.paddedN + 64 * c.time.paddedN

/-- A fresh stack for the first interval and at most one more for each unit of width. -/
def initialSlots (c : StrictSpaceCost) : ℕ :=
  c.time.paddedN * (c.time.widths + c.time.nodes)

/-- Each short round makes at most three flips of at most 2k touched records. -/
def popBudget (c : StrictSpaceCost) (k : ℕ) : ℕ :=
  c.initialSlots + 6 * k * c.time.shortRounds

/-- Indexed version of the search charges in Section 5. The pairChecks field counts
popped ends. The coarser cubic allowance is retained in time. -/
def indexedWork (c : StrictSpaceCost) (n k : ℕ) : ℕ :=
  if n ≤ k then n else
    k * c.time.paddedN * (c.time.nodes + c.time.steps) +
    2 * k * c.popBudget k + 20 * k * c.time.rounds + 2 * k * c.time.shifts +
    2 * k * (c.time.fullShifts + 2 * c.time.paddedN) + c.initialSlots

def Valid (c : StrictSpaceCost) (n k m : ℕ) : Prop :=
  c.time.Valid n ∧
  c.rowSlots = (if n ≤ k then 0 else 2 * m) ∧
  c.space_words n k ≤ 192 * (n + m + 1) ∧
  (n ≤ k → c.indexedWork n k = n ∧ c.space_words n k = n + 1) ∧
  (k < n → c.time.paddedN = k * ((n + k - 1) / k) ∧
    k * c.time.shortRounds ≤ 24 * c.time.paddedN ^ 2 ∧
    c.initialSlots ≤ 4 * c.time.paddedN ^ 2 ∧
    c.popBudget k ≤ 148 * c.time.paddedN ^ 2 ∧ c.time.pairChecks ≤ c.popBudget k) ∧
  c.indexedWork n k ≤ 4800 * min k n * n ^ 2

end StrictSpaceCost

/-- The two scalar counts from connected template search and the live clique scan. -/
structure LinearDecisionCost where
  inputSlots : ℕ
  pops : ℕ
  images : ℕ
  templateProbes : ℕ
  pivotSquares : ℕ
  pairProbes : ℕ
  deriving DecidableEq, Repr

namespace LinearDecisionCost

/-- Reserve passes for conversion, component traversal, classification, minimum degree,
filtering and final traversal. Template checks have bounded depth and degree. At
a pivot, charging the square includes marking the rows and clearing the marks. -/
def work (c : LinearDecisionCost) : ℕ :=
  30 * c.inputSlots + 2 * c.pops + 128 * c.images + 5 * c.templateProbes +
    4 * c.pivotSquares + c.pairProbes

def space_words (c : LinearDecisionCost) : ℕ := 32 * c.inputSlots + 256

def Valid (c : LinearDecisionCost) (n r m : ℕ) : Prop :=
  c.inputSlots = (if n ≤ r then n else n + 2 * m) ∧
  c.pops ≤ c.inputSlots ∧
  c.images ≤ 2 ^ 30 * n ∧
  c.templateProbes ≤ 11 * c.images ∧
  c.pairProbes ≤ c.pivotSquares ∧
  c.pivotSquares ≤ 4 * c.inputSlots ∧
  c.work ≤ 2 ^ 38 * (n + m) ∧ c.space_words ≤ 320 * (n + m) ∧
  (n ≤ r → c.work ≤ 32 * n ∧ c.space_words ≤ 288 * n)

end LinearDecisionCost

/-- One turn plus the shift trials for each of the cycle starts. -/
def cycleFactor : ℕ := 48 + (1 + (6 ^ 7) ^ 2) ^ 3

structure CompensationBudget where
  descents : ℕ
  rigidityTests : ℕ
  templateTrials : ℕ
  switchStates : ℕ
  matchingProbes : ℕ
  cycleWork : ℕ
  squareTests : ℕ
  portRecolorings : ℕ
  deriving DecidableEq, Repr

namespace CompensationBudget

def tables (c : CompensationBudget) (n r : ℕ) : ℕ :=
  (c.descents + 1 + c.rigidityTests) * (n * r)

/-- One pair of initialized vectors and at most two writes per visited
index of the alternating path, charged only at a port separation. -/
def portWrites (c : CompensationBudget) (n : ℕ) : ℕ := c.portRecolorings * (4*n + 2)

/-- Indexed entries, template trials, search nodes, matching probes,
cycle scans, path-square prefixes and port vector writes. -/
def work (c : CompensationBudget) (n r : ℕ) : ℕ :=
  c.tables n r + c.templateTrials + c.switchStates + c.matchingProbes + c.cycleWork +
    c.squareTests + c.portWrites n

def factor : ℕ :=
  28 + 26 * 2 ^ 30 + (2 + (1 + (6 ^ 7) ^ 2) ^ 3) + 2 + cycleFactor + 2730 + 6

/-- Shared edge and index matrices, three color and arc tables, one
dense matching matrix, eight vertex vectors and a stack of saved
vertices, ports, overlay endpoints and frame boundaries. -/
def words (c : CompensationBudget) (n r : ℕ) : ℕ :=
  2 * n ^ 2 + 3 * (n * r) + r ^ 2 + 8 * n + (2 * r + 4) * c.descents

def Valid (c : CompensationBudget) (n r : ℕ) : Prop :=
  r * c.descents ≤ n ∧
  c.rigidityTests ≤ 25 * c.descents + 1 ∧
  c.templateTrials ≤ c.rigidityTests * (2 ^ 30 * n) ∧
  c.switchStates ≤ 1 + n ^ 2 + n * (1 + (6 ^ 7) ^ 2) ^ 3 ∧
  c.tables n r ≤ 28 * n ^ 2 ∧
  c.templateTrials ≤ (26 * 2 ^ 30) * n ^ 2 ∧
  c.switchStates ≤ (2 + (1 + (6 ^ 7) ^ 2) ^ 3) * n ^ 2 ∧
  c.matchingProbes ≤ c.descents * (2 * r ^ 2) ∧
  c.matchingProbes ≤ 2 * n ^ 2 ∧ c.cycleWork ≤ cycleFactor * n ^ 2 ∧
  c.squareTests ≤ (c.descents + 1) * (1365 * n) ∧
  c.portRecolorings ≤ c.descents ∧ c.squareTests ≤ 2730 * n ^ 2 ∧ c.portWrites n ≤ 6 * n ^ 2 ∧
  c.work n r ≤ factor * n ^ 2 ∧ c.words n r ≤ 20 * n ^ 2

end CompensationBudget

end KKMS
