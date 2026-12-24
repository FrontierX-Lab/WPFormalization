import Papers.WP.Proof.Geometry.V5PointedMeasured
import Papers.WP.Proof.Geometry.ProperCostIntegrability
import Papers.WP.Proof.Geometry.ProperBallDominatedConvergence
import Papers.WP.Proof.Geometry.CompactGPQuotient
import Papers.WP.Proof.Geometry.CompactMeasuredComparison
import Papers.WP.Proof.Geometry.CompactGHPQuotient
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LeftRight

/-! Exact original definitions and instances, moved without mathematical changes. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal
namespace WP.V5.MeasuredGeometry

instance (X : PointedMeasured) : Nonempty X := ⟨X.root⟩

instance (X : CompactPointedMeasured) : Nonempty X := ⟨X.root⟩

instance (X : ProperPointedMeasured) : Nonempty X := ⟨X.root⟩

def CompactPointedMeasured.toProper (X : CompactPointedMeasured) : ProperPointedMeasured where
  toPointedMeasured := X.toPointedMeasured
  proper := inferInstance
  locallyFinite := inferInstance

/-- Quot supplies the equivalence closure without using an admitted Setoid
proof in any definition. The exact equality characterizations are stated below. -/
def CompactGHP := Quot (fun X Y : CompactPointedMeasured =>
  RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured)

def CompactGP := Quot (fun X Y : CompactPointedMeasured =>
  RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured)

def toCompactGHP (X : CompactPointedMeasured) : CompactGHP := Quot.mk _ X

def toCompactGP (X : CompactPointedMeasured) : CompactGP := Quot.mk _ X

/-- Taking the infimum over representatives avoids using an unproved quotient
invariance lemma as part of a distance definition. -/
def compactGHPDistance (x y : CompactGHP) : ℝ :=
  sInf {δ : ℝ | ∃ X Y : CompactPointedMeasured,
    toCompactGHP X = x ∧ toCompactGHP Y = y ∧
    δ = compactGHP X.toPointedMeasured Y.toPointedMeasured}

def compactGPDistance (x y : CompactGP) : ℝ :=
  sInf {δ : ℝ | ∃ X Y : CompactPointedMeasured,
    toCompactGP X = x ∧ toCompactGP Y = y ∧
    δ = compactGP X.toPointedMeasured Y.toPointedMeasured}

/-- The ball-generated topology of a specified distance function. No arbitrary
metric is chosen, and no metric axiom is stored as an input field. -/
abbrev distanceTopology {S : Type*} (d : S → S → ℝ) : TopologicalSpace S :=
  TopologicalSpace.generateFrom {U | ∃ x ε, 0 < ε ∧ U = {y | d x y < ε}}

instance : TopologicalSpace CompactGHP := distanceTopology compactGHPDistance

instance : TopologicalSpace CompactGP := distanceTopology compactGPDistance

instance : MeasurableSpace CompactGHP := borel CompactGHP

instance : MeasurableSpace CompactGP := borel CompactGP

instance : BorelSpace CompactGHP := ⟨rfl⟩

instance : BorelSpace CompactGP := ⟨rfl⟩

/-- The explicit ADH integral, used by v5 also for proper nonlength spaces.
The nonnegative radius is obtained from r only on the integration domain r>0. -/
def localGHP (X Y : ProperPointedMeasured) : ℝ :=
  ∫ r : ℝ in Ioi 0, Real.exp (-r) * min 1
    (compactGHP (closedBallSpace X.toPointedMeasured r.toNNReal)
      (closedBallSpace Y.toPointedMeasured r.toNNReal))

def localGP (X Y : ProperPointedMeasured) : ℝ :=
  ∫ r : ℝ in Ioi 0, Real.exp (-r) * min 1
    (compactGP (closedBallSpace X.toPointedMeasured r.toNNReal)
      (closedBallSpace Y.toPointedMeasured r.toNNReal))

def ProperGHP := Quot (fun X Y : ProperPointedMeasured =>
  RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured)

def ProperGP := Quot (fun X Y : ProperPointedMeasured =>
  RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured)

def toProperGHP (X : ProperPointedMeasured) : ProperGHP := Quot.mk _ X

def toProperGP (X : ProperPointedMeasured) : ProperGP := Quot.mk _ X

def localGHPDistance (x y : ProperGHP) : ℝ :=
  sInf {δ : ℝ | ∃ X Y : ProperPointedMeasured,
    toProperGHP X = x ∧ toProperGHP Y = y ∧ δ = localGHP X Y}

def localGPDistance (x y : ProperGP) : ℝ :=
  sInf {δ : ℝ | ∃ X Y : ProperPointedMeasured,
    toProperGP X = x ∧ toProperGP Y = y ∧ δ = localGP X Y}

instance : TopologicalSpace ProperGHP := distanceTopology localGHPDistance

instance : TopologicalSpace ProperGP := distanceTopology localGPDistance

instance : MeasurableSpace ProperGHP := borel ProperGHP

instance : MeasurableSpace ProperGP := borel ProperGP

instance : BorelSpace ProperGHP := ⟨rfl⟩

instance : BorelSpace ProperGP := ⟨rfl⟩

/-- Ordinary global geodesicity in the actual metric, rather than an intrinsic
metric imposed on a ball. -/
def Geodesic (X : PointedMeasured) : Prop :=
  ∀ x y : X, ∃ γ : Icc (0 : ℝ) (dist x y) → X,
    Isometry γ ∧ γ ⟨0, by simp⟩ = x ∧ γ ⟨dist x y, by simp⟩ = y

/-- Boundary-mass condition uses the actual restricted ambient distance. -/
def NullRadialBoundary (X : PointedMeasured) (r : ℝ≥0) : Prop :=
  X.measure (sphere X.root (r : ℝ)) = 0

/-- The actual compact-class-valued restriction map is available without an
admitted compactness or finite-mass construction. -/
def compactBallGHP (X : ProperPointedMeasured) (r : ℝ≥0) : CompactGHP :=
  toCompactGHP (X.closedBall r)

def compactBallGP (X : ProperPointedMeasured) (r : ℝ≥0) : CompactGP :=
  toCompactGP (X.closedBall r)

/-- On proper spaces the usual approximate-midpoint condition specifies the
length-space subdomain used in ADH. It is not imposed on v5's prelimit spaces. -/
def ApproximateMidpoints (X : PointedMeasured) : Prop :=
  ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ z : X,
    |2 * dist x z - dist x y| + |2 * dist y z - dist x y| ≤ ε

/-- The explicit length-space part of the full proper isometry-class space. -/
def ProperLengthGHP := {x : ProperGHP | ∃ X : ProperPointedMeasured,
  toProperGHP X = x ∧ ApproximateMidpoints X.toPointedMeasured}

end WP.V5.MeasuredGeometry
