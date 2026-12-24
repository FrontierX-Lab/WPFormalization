import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticObjects
import Mathlib.Data.Tree.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! Minimal actual BC finite objects for Task2. Branch coordinates are actual
Lebesgue angle cells, and fixed-size/critical measures are explicit weighted sums.
No tree model parameter, unspecified label function, or new coupling field is used.
The normalization theorems are temporary Task2 admissions, not Stage1 proofs.
-/
noncomputable section
namespace WP.V5.Brownian.BC
open MeasureTheory Set
open scoped ENNReal

abbrev Shape := BinaryTree Unit
abbrev Coordinates (s : Shape) := Fin s.numNodes → ℝ × ℝ

def leftCoordinates (l r : Shape) (x : Coordinates (.node () l r)) : Coordinates l :=
  fun i => x ⟨i.val + 1, by have := i.isLt; simp only [BinaryTree.numNodes]; omega⟩

def rightCoordinates (l r : Shape) (x : Coordinates (.node () l r)) : Coordinates r :=
  fun i => x ⟨l.numNodes + i.val + 1, by
    have := i.isLt
    simp only [BinaryTree.numNodes]
    omega⟩

def firstAngles (l r : Shape) (x : Coordinates (.node () l r)) : ℝ × ℝ :=
  x ⟨0, by simp only [BinaryTree.numNodes]; omega⟩

/-- BC's incoming-root convention: nil is one nonroot leaf; binary leaf counts add. -/
def Admissible (θ : ℝ) : (s : Shape) → Coordinates s → Prop
  | .nil, _ => 0 ≤ θ ∧ θ < Real.pi
  | .node () l r, x =>
      0 ≤ θ ∧ θ < Real.pi ∧
      θ < (firstAngles l r x).1 + (firstAngles l r x).2 ∧
      (firstAngles l r x).1 + (firstAngles l r x).2 < Real.pi ∧
      Admissible (firstAngles l r x).1 l (leftCoordinates l r x) ∧
      Admissible (firstAngles l r x).2 r (rightCoordinates l r x)

def angleVolume (s : Shape) : Measure (Coordinates s) :=
  Measure.pi (fun _ : Fin s.numNodes => (volume : Measure (ℝ × ℝ)))

def cellMeasure (θ : ℝ) (s : Shape) : Measure (Coordinates s) :=
  (angleVolume s).restrict {x | Admissible θ s x}

abbrev FiniteTree := Σ s : Shape, Coordinates s

def treeCoefficient (N : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  ∑' s : Shape, if s.numLeaves = N then cellMeasure θ s univ else 0

/-- Actual generating series with a weight for every nonroot leaf. -/
def treeSeries (x θ : ℝ) : ℝ≥0∞ :=
  ∑' N : ℕ, ENNReal.ofReal x ^ N * treeCoefficient N θ

def fixedSizeTreeMeasure (θ : ℝ) (N : ℕ) : Measure FiniteTree :=
  (treeCoefficient N θ)⁻¹ • Measure.sum (fun s : Shape =>
    if s.numLeaves = N then (cellMeasure θ s).map (Sigma.mk s) else 0)

def criticalTreeMeasure (θ : ℝ) : Measure FiniteTree :=
  (ENNReal.ofReal (Fcrit θ))⁻¹ • Measure.sum (fun s : Shape =>
    ENNReal.ofReal xiCrit ^ s.numLeaves • (cellMeasure θ s).map (Sigma.mk s))

/-- Actual uniform mass on the finite set of tips, including the one-tip tree. -/
def uniformTip (s : Shape) : Measure (Fin s.numLeaves) :=
  (s.numLeaves : ℝ≥0∞)⁻¹ • Measure.count

abbrev MarkedFiniteTree := Σ s : Shape, Coordinates s × Fin s.numLeaves

def fixedSizeMarkedTreeMeasure (θ : ℝ) (N : ℕ) : Measure MarkedFiniteTree :=
  (treeCoefficient N θ)⁻¹ • Measure.sum (fun s : Shape =>
    if s.numLeaves = N then
      ((cellMeasure θ s).prod (uniformTip s)).map (Sigma.mk s) else 0)

/-- All child-type pairs are retained when turning a cell into a finite tree. -/
def decode : (s : Shape) → Coordinates s → BinaryTree (ℝ × ℝ)
  | .nil, _ => .nil
  | .node () l r, x => .node (firstAngles l r x)
      (decode l (leftCoordinates l r x)) (decode r (rightCoordinates l r x))

/-- The full side subtree and both split angles at each ancestral branch. -/
inductive PrefixContext where
  | hole
  | left (angles : ℝ × ℝ) (rightTree : BinaryTree (ℝ × ℝ)) (rest : PrefixContext)
  | right (angles : ℝ × ℝ) (leftTree : BinaryTree (ℝ × ℝ)) (rest : PrefixContext)

def prefixDepth : PrefixContext → ℕ
  | .hole => 0
  | .left _ _ c => prefixDepth c + 1
  | .right _ _ c => prefixDepth c + 1

def sideLeafCount : PrefixContext → ℕ
  | .hole => 0
  | .left _ t c => t.numLeaves + sideLeafCount c
  | .right _ t c => t.numLeaves + sideLeafCount c

def terminalType : ℝ → PrefixContext → ℝ
  | θ, .hole => θ
  | _, .left angles _ c => terminalType angles.1 c
  | _, .right angles _ c => terminalType angles.2 c

/-- None is exactly the cemetery: the uniform marked tip was reached before h branches. -/
def markedPrefix : (h : ℕ) → (t : BinaryTree (ℝ × ℝ)) →
    Fin t.numLeaves → Option PrefixContext
  | 0, _, _ => some .hole
  | _ + 1, .nil, _ => none
  | h + 1, .node angles l r, i =>
      if hi : i.val < l.numLeaves then
        (markedPrefix h l ⟨i.val, hi⟩).map (PrefixContext.left angles r)
      else
        (markedPrefix h r ⟨i.val - l.numLeaves, by
          have := i.isLt
          simp only [BinaryTree.numLeaves] at this
          omega⟩).map (PrefixContext.right angles l)

/-- Literal off-cemetery factor from (Y.3), evaluated on the concrete retained
context. This defines the numerical expression only: no RN or infinite-law
identification is smuggled in as a field. -/
def prefixLikelihood (θ₀ : ℝ) (N : ℕ) (c : PrefixContext) : ℝ :=
  let M := sideLeafCount c
  let θh := terminalType θ₀ c
  if M < N then
    ((N - M : ℕ) : ℝ) / (N : ℝ) *
      ((xiCrit ^ (N - M) * (treeCoefficient (N - M) θh).toReal / H θh) /
        (xiCrit ^ N * (treeCoefficient N θ₀).toReal / H θ₀))
  else 0

end WP.V5.Brownian.BC
