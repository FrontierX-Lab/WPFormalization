import Papers.WP.Proof.Spectral.ActualDualEnergy

/-! Uninhabited ordinary source targets, on the fixed actual quotient and graph.
No energy identity, Neumann identification or paper comparison is admitted here.
-/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar.ClassicalTargets

open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

abbrev Plane := ℝ × ℝ

def planeLift (u : ActualPDE.Surface Γ → ℂ) (p : Plane) : ℂ :=
  ActualPDE.zeroExtendedLift Γ u ⟨p.1, p.2⟩

def upperPlane : Set Plane := {p | 0 < p.2}

def testX (phi : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ phi p (1, 0)

def testY (phi : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ phi p (0, 1)

/-- Ordinary distributional derivatives on an explicit open plane set. -/
def WeakGradientOn (Omega : Set Plane) (f gx gy : Plane → ℂ) : Prop :=
  LocallyIntegrableOn f Omega volume ∧
    LocallyIntegrableOn gx Omega volume ∧
    LocallyIntegrableOn gy Omega volume ∧
    ∀ phi : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Omega →
      (∫ p in Omega, f p * (testX phi p : ℂ)) =
        -(∫ p in Omega, gx p * (phi p : ℂ)) ∧
      (∫ p in Omega, f p * (testY phi p : ℂ)) =
        -(∫ p in Omega, gy p * (phi p : ℂ))

/-- Actual distributional coordinate derivatives on the upper half-plane. -/
def IsWeakGradient (u : ActualPDE.Surface Γ → ℂ) (gx gy : Plane → ℂ) : Prop :=
  WeakGradientOn upperPlane (planeLift Γ u) gx gy

/-- Same actual fundamental domain, Poincare metric and hyperbolic area.
The y² factor is exactly the cotangent metric; there is no factor 1/2. -/
def gradientEnergy (gx gy : Plane → ℂ) : ℝ≥0∞ :=
  ∫⁻ z : ℍ in OrbitSurface.fundamentalDomain Γ,
    ENNReal.ofReal (z.im ^ 2 *
      (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2))

/-- The empty weak-gradient family gives infinity, rather than a junk zero. -/
def weakEnergy (u : ActualPDE.Surface Γ → ℂ) : ℝ≥0∞ :=
  ⨅ gx : Plane → ℂ, ⨅ gy : Plane → ℂ,
    ⨅ (_h : IsWeakGradient Γ u gx gy), gradientEnergy Γ gx gy

/-- The classical complete-boundaryless operator/form dictionary.
This is a TYPE-only proposal, not an inhabited energy-source record. -/
def ActualFormDictionary
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) : Prop :=
  ∀ (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)),
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (hu.toLp u) = weakEnergy Γ u

end WP.V5.Stage1.FermiCollar.ClassicalTargets
