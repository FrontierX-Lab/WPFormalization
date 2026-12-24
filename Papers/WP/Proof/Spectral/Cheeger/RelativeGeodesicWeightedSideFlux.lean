import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOrientedGraphStokes
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicIntegratedPoincareFlux

/-! The local flux of the original side, tested against one chart
weight. The term involving the derivative of that weight is explicit. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Set

namespace WP.Spectral.RelativeGeodesic

/-- Weighted Stokes on either chosen positively oriented local graph
chart, including the derivative-of-weight term used in the finite sum. -/
theorem oriented_upper_graph_side_weighted_stokes
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (A B W : ℝ × ℝ → ℝ)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hW : ContDiff ℝ 1 W) (hWC : HasCompactSupport W) :
    let U := {p : ℝ × ℝ | g p.1 < p.2}
    (∫ p in U, W p * (fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1))) =
      (∫ t : ℝ, W (t,g t) * (A (t,g t) + deriv g t * B (t,g t))) -
        ∫ p in U, (fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p) := by
  let U := {p : ℝ × ℝ | g p.1 < p.2}
  let P := W * A
  let Q := W * B
  let J (p : ℝ × ℝ) := W p * (fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1))
  let R (p : ℝ × ℝ) := fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p
  have hP : ContDiff ℝ 1 P := hW.mul hA
  have hQ : ContDiff ℝ 1 Q := hW.mul hB
  have hPC : HasCompactSupport P := HasCompactSupport.mul_right hWC
  have hQC : HasCompactSupport Q := HasCompactSupport.mul_right hWC
  have hEq (p : ℝ × ℝ) : fderiv ℝ Q p (1,0) - fderiv ℝ P p (0,1) = J p + R p := by
    have hW' := (hW.differentiable one_ne_zero p).hasFDerivAt
    have hP' := hW'.mul (hA.differentiable one_ne_zero p).hasFDerivAt
    have hQ' := hW'.mul (hB.differentiable one_ne_zero p).hasFDerivAt
    rw [hP'.fderiv,hQ'.fderiv]
    simp only [smul_apply,add_apply,smul_eq_mul,J,R]
    ring
  have hJU : IntegrableOn J U := by
    let T (p : ℝ × ℝ) := fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1)
    have hT : Continuous T :=
      ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
        ((hA.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hJS : HasCompactSupport (W * T) := HasCompactSupport.mul_right hWC
    exact ((hW.continuous.mul hT).integrable_of_hasCompactSupport hJS).integrableOn
  have hRU : IntegrableOn R U := by
    let W₁ (p : ℝ × ℝ) := fderiv ℝ W p (1,0)
    let W₂ (p : ℝ × ℝ) := fderiv ℝ W p (0,1)
    have hW₁ : Continuous W₁ := (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hW₂ : Continuous W₂ := (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hR₁ : HasCompactSupport (W₁ * B) :=
      HasCompactSupport.mul_right (hWC.fderiv_apply ℝ (1,0))
    have hR₂ : HasCompactSupport (W₂ * A) :=
      HasCompactSupport.mul_right (hWC.fderiv_apply ℝ (0,1))
    exact (((hW₁.mul hB.continuous).sub (hW₂.mul hA.continuous)).integrable_of_hasCompactSupport
      (hR₁.sub hR₂)).integrableOn
  have hLocal := oriented_upper_graph_side_stokes g hg P Q hP hQ hPC hQC
  have hArea : (∫ p in U, fderiv ℝ Q p (1,0) - fderiv ℝ P p (0,1)) = ∫ p in U, J p + R p :=
    integral_congr_ae (Filter.Eventually.of_forall hEq)
  have hBoundary (t : ℝ) : P (t,g t) + deriv g t * Q (t,g t) =
      W (t,g t) * (A (t,g t) + deriv g t * B (t,g t)) := by
    change W (t,g t) * A (t,g t) + deriv g t * (W (t,g t) * B (t,g t)) = _
    ring
  rw [hArea,integral_add hJU hRU] at hLocal
  simp_rw [hBoundary] at hLocal
  exact eq_sub_of_add_eq hLocal

/-- The weighted difference of actual area densities on a graph side
equals its time-integrated original boundary flux and the explicit
weight derivative term. -/
theorem poincare_area_change_on_original_graph_side
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hPos : ∀ p, y p ≠ 0) (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (W : ℝ × ℝ → ℝ) (hW : ContDiff ℝ 1 W) (hWC : HasCompactSupport W) :
    let U := {p : ℝ × ℝ | g p.1 < p.2}
    let J := poincarePullbackDensity x y (0,(1,0)) (0,(0,1))
    let A := integratedPoincareFlux x y (1,0)
    let B := integratedPoincareFlux x y (0,1)
    (∫ p in U, W p * (J (1,p) - J (0,p))) =
      (∫ t : ℝ, W (t,g t) * (A (t,g t) + deriv g t * B (t,g t))) -
        ∫ p in U, (fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p) := by
  obtain ⟨hDiff,hJ⟩ := integrated_poincare_flux_area_change x y hx hy hPos
  simp_rw [hJ]
  exact oriented_upper_graph_side_weighted_stokes g hg _ _ W (hDiff (1,0)) (hDiff (0,1)) hW hWC

end WP.Spectral.RelativeGeodesic
