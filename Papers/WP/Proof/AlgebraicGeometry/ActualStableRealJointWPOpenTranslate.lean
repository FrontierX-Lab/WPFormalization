import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenLimit
/-! Local openness of an equidimensional differentiable map with discrete fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set MeasureTheory Module ContinuousLinearMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree

variable {r : ℕ}
local notation "E" => Fin r → ℝ


def mass (K : Set E) (f : E → E) (ψ : E → ℝ) (z : E) :=
  ∫ y in K, ψ (f y + z) * (fderiv ℝ f y).det

theorem derivative_mass {K : Set E} (hK : IsCompact K) {f : E → E} (hf : ContDiff ℝ 1 f)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (z : E) :
    HasFDerivAt (mass K f ψ)
      (∫ y in K, (fderiv ℝ f y).det • fderiv ℝ ψ (f y + z)) z := by
  let J (y : E) := (fderiv ℝ f y).det
  have hj : Continuous J := continuous_det.comp (hf.continuous_fderiv one_ne_zero)
  have hd := hψ.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hd
  let F (w y : E) := ψ (f y + w) * J y
  let G (w y : E) := J y • fderiv ℝ ψ (f y + w)
  have ha (w : E) : Continuous (F w) :=
    (hψ.continuous.comp (hf.continuous.add continuous_const)).mul hj
  have hb (w : E) : Continuous (G w) :=
    hj.smul (hd.comp (hf.continuous.add continuous_const))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict K) (F := F) (F' := G) (bound := fun y => ‖J y‖ * C)
    univ_mem (Eventually.of_forall fun w => (ha w).aestronglyMeasurable)
    ((ha z).continuousOn.integrableOn_compact hK) (hb z).aestronglyMeasurable
    (Eventually.of_forall fun y w _ => ?_) ?_ (Eventually.of_forall fun y w _ => ?_)
  · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  · exact (hj.norm.mul continuous_const).continuousOn.integrableOn_compact hK
  · have hp := (hψ.differentiable (by simp) (f y + w)).hasFDerivAt
    simpa [F,G] using (hp.comp w ((hasFDerivAt_id (𝕜 := ℝ) w).const_add (f y))).mul_const (J y)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
