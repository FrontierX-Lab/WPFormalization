import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Objects

/-! TYPE ONLY. Each target remains uninhabited pending exact Root review.
No paper beta/eta/mean/count or uniform regularized-v5 conclusion is a field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzeExact
open WP.V5.Spectral.ModelZeta WP.V5.Task2.CriticalMoving Set
open scoped MatrixGroups UpperHalfPlane NNReal

/-- Schulze3.18 on the proved normalized(0,0,s) family, including pinching0.
The continuous object is Z/D, with D0=1, NOT Z alone or the beta quotient. -/
def JointNormalizedContinuityTarget : Prop :=
  ∃ Z : ℝ≥0 → ℂ → ℂ, ActualContinuation Z ∧
    ContinuousOn (fun p : ℝ≥0 × ℂ => Z p.1 p.2 / sourceEdgeFactor p.1 p.2)
      {p | (1 / 2 : ℝ) < p.2.re}

/-- Schulze3.21 on that SAME normal family. The analytic extension at ALL
small spectral zeros is genuine, including the endpoint constant zero mode.
The full source polynomial is retained; OWN BMM/beta identification comes later. -/
def FullSmallRegularizationTarget (F : NormalSourceFamily) : Prop :=
  ∀ Z : ℝ≥0 → ℂ → ℂ, ActualContinuation Z →
    fullSmallSpectrumFinite F ∧
      ∃ R : ℝ≥0 → ℂ → ℂ,
        (∀ s : ℝ≥0, AnalyticOnNhd ℂ (R s) (rightHalfPlane (1 / 2)) ∧
          ∀ z ∈ rightHalfPlane (1 / 2), R s z ≠ 0 ∧
            Z s z = sourceEdgeFactor s z * fullSmallSpectralPolynomial F s z * R s z) ∧
        ∀ S : ℝ, 0 < S → ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane (1 / 2) →
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℝ≥0, (s : ℝ) ≤ S → ∀ z ∈ K,
            c ≤ ‖R s z‖ ∧ ‖R s z‖ ≤ C

/-- Explicit fixed-surface divisor scope needed if the analytic removable
assertion is split off from3.21. This is a TYPE-only review option, not a
third approved prior. It keeps exact zero order by a local analytic factor
and the actual complex eigenspace dimension, never a chosen spectral list. -/
def ExactSpectralDivisorTarget (F : NormalSourceFamily) : Prop :=
  ∀ Z : ℝ≥0 → ℂ → ℂ, ActualContinuation Z → ∀ s : ℝ≥0,
    let := F.discrete s
    let := F.free s
    let Op := ActualOperator.laplacian (sourceGroup s) (F.graph s)
    ∀ z0 ∈ rightHalfPlane (1 / 2),
      (Z s z0 = 0 ↔ ∃ t : ℝ, PartialSpectral.IsEigenvalue Op t ∧ (t : ℂ) = z0 * (1 - z0)) ∧
      ∀ t : ℝ, PartialSpectral.IsEigenvalue Op t → (t : ℂ) = z0 * (1 - z0) →
        FiniteDimensional ℂ (PartialSpectral.eigenspace Op t) ∧
          ∃ g : ℂ → ℂ, AnalyticAt ℂ g z0 ∧ g z0 ≠ 0 ∧
            (Z s =ᶠ[nhds z0] fun z => (z - z0) ^
              Module.finrank ℂ (PartialSpectral.eigenspace Op t) * g z)

/-- Exact LOCAL compact-family prime-geodesic count scope of Schulze1.9.
The index is the original actual unoriented geometric primitive quotient,
and finiteness is not hidden in Nat.card's totalization. No desired Laplace
summability, parameter Borel property or eta/A bound is an input/output field. -/
def LocalPrimitiveCountTarget : Prop :=
  ∀ s0 : ℝ≥0, ∃ U : Set ℝ≥0, IsOpen U ∧ s0 ∈ U ∧
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ U, ∀ r : ℝ, 0 < r →
      Set.Finite {a : WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.Classes.Primitive
          (sourceGroup s) | WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.Classes.length
          (sourceGroup s) a ≤ r} ∧
        (Nat.card {a : WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.Classes.Primitive
          (sourceGroup s) // WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.Classes.length
          (sourceGroup s) a ≤ r} : ℝ) ≤ C * Real.exp r

end WP.V5.Spectral.SchulzeExact
