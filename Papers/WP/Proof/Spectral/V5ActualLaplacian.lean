import Papers.WP.Proof.Spectral.V5UnboundedSpectrum
import Papers.WP.Proof.Spectral.ActualQuotientPDE

/-! The actual compact-core differential graph on the existing quotient surface.
All objects are determined by the same quotient, actual area and literal ActualPDE.
Proof parameters only certify that these specified relations are single-valued;
they do not supply an arbitrary Laplacian, spectrum, trace or paper conclusion.
The needed classical construction/regularity theorems are declared separately. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.ActualOperator
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open WP.Geometry.HyperbolicModel
open PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
abbrev H := ActualPDE.L2Space Γ

/-- Actual C_c-infinity functions paired with their descended hyperbolic Laplacian.
Existence of the descended second component is not assumed for arbitrary functions. -/
def compactCorePairs : Set (H Γ × H Γ) :=
  {p | ∃ u v : ActualPDE.Surface Γ → ℂ,
    ∃ hu : ActualPDE.IsSmoothSquareIntegrable Γ u,
    ∃ hv : MemLp v 2 (ActualPDE.surfaceArea Γ),
      HasCompactSupport u ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
        v (OrbitSurface.projection Γ z)) ∧
      hu.2.toLp u = p.1 ∧ hv.toLp v = p.2}

/-- The finite linear span does not assert any analytic estimate or new result. -/
def compactCoreGraph : Submodule ℂ (H Γ × H Γ) :=
  Submodule.span ℂ (compactCorePairs Γ)

/-- The canonical closed differential relation, defined without choosing an extension. -/
def closedDifferentialGraph : Submodule ℂ (H Γ × H Γ) :=
  (compactCoreGraph Γ).topologicalClosure

def minimalLaplacian (hG : GraphSingleValued (compactCoreGraph Γ)) : H Γ →ₗ.[ℂ] H Γ :=
  operatorFromGraph (compactCoreGraph Γ) hG

def laplacian (hG : GraphSingleValued (closedDifferentialGraph Γ)) : H Γ →ₗ.[ℂ] H Γ :=
  operatorFromGraph (closedDifferentialGraph Γ) hG

/-- The maximal operator is the actual Hilbert adjoint; its interpretation
requires the separately stated density theorem for the specified compact core. -/
def maximalLaplacian (hG : GraphSingleValued (compactCoreGraph Γ)) : H Γ →ₗ.[ℂ] H Γ :=
  (minimalLaplacian Γ hG).adjoint

theorem laplacian_graph (hG : GraphSingleValued (closedDifferentialGraph Γ)) :
    (laplacian Γ hG).graph = closedDifferentialGraph Γ :=
  operatorFromGraph_graph _ hG

theorem laplacian_isClosed (hG : GraphSingleValued (closedDifferentialGraph Γ)) :
    (laplacian Γ hG).IsClosed := by
  rw [LinearPMap.IsClosed, laplacian_graph]
  exact (compactCoreGraph Γ).isClosed_topologicalClosure

/-- This is the actual positive subquarter measure of the specified closed
operator. Elliptic regularity identifies it with the existing PDE definition. -/
def lowSpectrum (hG : GraphSingleValued (closedDifferentialGraph Γ)) : Measure ℝ :=
  PartialSpectral.positiveSubquarterMeasure (laplacian Γ hG)

section FiniteArea
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

def oneL2 : H Γ := (memLp_const (1 : ℂ)).toLp (fun _ : ActualPDE.Surface Γ => (1 : ℂ))

def constants : Submodule ℂ (H Γ) := Submodule.span ℂ {oneL2 Γ}

def meanZero : Submodule ℂ (H Γ) := (constants Γ)ᗮ

instance meanZero_completeSpace : CompleteSpace (meanZero Γ) := by
  change CompleteSpace ((constants Γ)ᗮ)
  infer_instance

/-- Genuine spectral gap: bottom of the resolvent spectrum on constants-perp.
It is not capped at one quarter by definition, including on compact quotients. -/
def spectralGap (hG : GraphSingleValued (closedDifferentialGraph Γ)) : ℝ :=
  spectralBottomOn (laplacian Γ hG) (meanZero Γ)

end FiniteArea
end WP.V5.Task2.CriticalMoving.ActualOperator
