import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakHorizontal

/-! Directional derivatives on the regular strip for a compactly supported test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {I J : Type} {N : ℕ}

def OnStrip (r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ u v, 0 < u ∧ v < r ∧ ∀ t, t ∉ Ioo u v → f t = 0

def NullDerivative (r : ℝ) (μ F : Fin N → E → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → OnStrip r f →
    (∀ k, Integrable (fun y => deriv f (μ k y) * F k y)) ∧
      (∑ k, ∫ y, deriv f (μ k y) * F k y) = 0

theorem level_rule {x : E} {μ χ : E → ℝ} {M : Set E} {f : ℝ → ℝ}
    (hx : M ∈ 𝓝 x) (hμ : ContDiffAt ℝ 1 μ x) (hχ : ContDiffAt ℝ 1 χ x)
    (hf : ContDiff ℝ 1 f) (Q B : Alt d 2) (θ : Alt d 1)
    (h : boundaryFlux Q B θ (fderiv ℝ χ x) = 0) :
    boundaryFlux Q B θ (fderiv ℝ (M.indicator (fun y => f (μ y) * χ y)) x) =
      deriv f (μ x) * χ x * boundaryFlux Q B θ (fderiv ℝ μ x) := by
  have he : M.indicator (fun y => f (μ y) * χ y) =ᶠ[𝓝 x] (f ∘ μ) * χ := by
    filter_upwards [hx] with y hy using indicator_of_mem hy _
  have hq : HasFDerivAt (f ∘ μ) (deriv f (μ x) • fderiv ℝ μ x) x := by
    have hh := (hf.differentiable (by simp) (μ x)).hasDerivAt.hasFDerivAt.comp x
      (hμ.differentiableAt one_ne_zero).hasFDerivAt
    convert! hh using 1
    ext v
    simp [mul_comm]
  rw [he.fderiv_eq, (hq.mul (hχ.differentiableAt one_ne_zero).hasFDerivAt).fderiv, boundary_add]
  unfold boundaryFlux at *
  rw [flux_smul, flux_smul, flux_smul, h]
  ring

def stripWeight (M : Set E) (μ χ w : E → ℝ)
    (Q B : E → Alt d 2) (θ : E → Alt d 1) : E → ℝ :=
  M.indicator (fun x => w x * χ x * boundaryFlux (Q x) (B x) (θ x) (fderiv ℝ μ x))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
