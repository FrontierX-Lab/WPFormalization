import Mathlib
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Papers.WP.Proof.Geometry.HyperbolicMeasure

/-! Admission-free proposal for actual quotient PDE eigenvectors.

This uses the already constructed Poincare orbit surface and its actual area.
The positive hyperbolic differential expression is literally -y^2 times the
real two-dimensional Euclidean Laplacian of the lifted function. It supplies
neither a closed self-adjoint operator nor its spectral resolution. Those
identifications must be separate accurately sourced classical theorems.

No arbitrary eigenvalue map, beta, trace, limit law or new-result field appears.
The definitions are meaningful on every discrete free actual subgroup; local
finiteness, finite-area spectral consequences and the WP common realization
are not asserted. -/
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
namespace WP.V5.Task2.CriticalMoving.ActualPDE
open WP.Geometry.HyperbolicModel Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal NNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The exact pre-existing quotient and measure; no new surface carrier is introduced. -/
abbrev Surface := OrbitSurface Γ
abbrev surfaceArea : Measure (Surface Γ) := OrbitSurface.area Γ
abbrev L2Space := Lp ℂ 2 (surfaceArea Γ)

/-- The actual quotient pullback, extended by zero outside the open upper half-plane. -/
def zeroExtendedLift (u : Surface Γ → ℂ) (z : ℂ) : ℂ :=
  if hz : 0 < z.im then u (OrbitSurface.projection Γ ⟨z, hz⟩) else 0

def upperHalfPlaneSet : Set ℂ := {z | 0 < z.im}

/-- Positive Laplace sign convention from the paper, applied only at upstairs points. -/
def positiveHyperbolicExpression (u : Surface Γ → ℂ) (z : ℍ) : ℂ :=
  -((z.im ^ 2 : ℝ) : ℂ) *
    Laplacian.laplacian (zeroExtendedLift Γ u) (z : ℂ)

/-- Smoothness is local to H2; the irrelevant zero extension need not be smooth at y=0. -/
def IsSmoothSquareIntegrable (u : Surface Γ → ℂ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (zeroExtendedLift Γ u) upperHalfPlaneSet ∧
    MemLp u 2 (surfaceArea Γ)

/-- A literal geometric PDE eigensection; the zero solution is intentionally allowed. -/
def IsEigenSection (lam : ℝ) (u : Surface Γ → ℂ) : Prop :=
  IsSmoothSquareIntegrable Γ u ∧ ∀ z : ℍ,
    positiveHyperbolicExpression Γ u z =
      (lam : ℂ) * u (OrbitSurface.projection Γ z)

/-- Actual L2 classes admitting a smooth representative satisfying this PDE. -/
def eigenL2Vectors (lam : ℝ) : Set (L2Space Γ) :=
  {v | ∃ u : Surface Γ → ℂ, ∃ hu : IsEigenSection Γ lam u,
    (hu.1.2.toLp u) = v}

/-- Linear span is admission-free. The theorem that the solution set already is
linear, and its identification with the closed operator's kernel, remain separate. -/
def eigenL2Span (lam : ℝ) : Submodule ℂ (L2Space Γ) :=
  Submodule.span ℂ (eigenL2Vectors Γ lam)

/-- Extended multiplicity, avoiding finrank's zero value for infinite-dimensional
spaces. It is the supremum of dimensions of finite independent eigenfamilies. -/
def multiplicity (lam : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ⨆ (_h : ∃ v : Fin k → L2Space Γ,
    LinearIndependent ℂ v ∧ ∀ i, v i ∈ eigenL2Span Γ lam), (k : ℝ≥0∞)

/-- Positive subquarter atoms only, with actual PDE multiplicities. Local
finiteness requires a classical finite-area theorem and is not built into this sum. -/
def positiveSubquarterMeasure : Measure ℝ :=
  Measure.sum fun lam : ℝ =>
    if 0 < lam ∧ lam < 1 / 4 then multiplicity Γ lam • Measure.dirac lam else 0

def IsL2PdeEigenvalue (lam : ℝ) : Prop :=
  ∃ v : L2Space Γ, v ∈ eigenL2Vectors Γ lam ∧ v ≠ 0

/-- The source's capped positive-eigenvalue infimum. Equality to the genuine
operator gap is still a classical identification, requiring actual cusps. -/
def cappedPdeGap : ℝ :=
  sInf ({(1 / 4 : ℝ)} ∪ {lam : ℝ | 0 < lam ∧ lam < 1 / 4 ∧ IsL2PdeEigenvalue Γ lam})

/-- Normalized characteristic function using the same actual quotient area.
Its use as an L2 vector requires the ordinary finite-positive-area conditions. -/
def normalizedObservation (A : Set (Surface Γ)) (x : Surface Γ) : ℂ :=
  if x ∈ A then ((Real.sqrt ((surfaceArea Γ A).toReal))⁻¹ : ℂ) else 0

end WP.V5.Task2.CriticalMoving.ActualPDE
