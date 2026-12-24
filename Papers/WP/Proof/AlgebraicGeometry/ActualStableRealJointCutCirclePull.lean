import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCircleClosed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripMass

/-! Differential of a local unit phase with the exact sign of the collision gauge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)



open ComplexEtale Physical Physical.Weak WP.Geometry.Cohomology
variable {d : ℕ}
local notation "V" => RealModel d
variable {z f : RealModel d → ℂ} {B : RealModel d → ℝ} {x : RealModel d}


variable {φ : RealModel d → RealModel d}

theorem corrected_pull (hz : ContDiffAt ℝ 1 z (φ x)) (hn : z (φ x) ≠ 0)
    (hB : ContDiffAt ℝ 1 B (φ x)) (hφ : ContDiffAt ℝ 1 φ x) :
    (corrected z B (φ x)).compContinuousLinearMap (fderiv ℝ φ x) =
      corrected (z ∘ φ) (B ∘ φ) x := by
  ext v
  let L := fderiv ℝ φ x
  change corrected z B (φ x) (L ∘ v) = corrected (z ∘ φ) (B ∘ φ) x v
  rw [show v = ![v 0] by funext j; fin_cases j; rfl,
    show L ∘ ![v 0] = ![L (v 0)] by funext j; fin_cases j; rfl,
    corrected_apply hz hn hB,corrected_apply (hz.comp x hφ) hn (hB.comp x hφ),
    fderiv_comp x (hz.differentiableAt one_ne_zero) (hφ.differentiableAt one_ne_zero),
    fderiv_comp x (hB.differentiableAt one_ne_zero) (hφ.differentiableAt one_ne_zero)]
  rfl

theorem corrected_pull_closed (hz : ContDiffAt ℝ 1 z (φ x)) (hn : z (φ x) ≠ 0)
    (hB : ContDiffAt ℝ 1 B (φ x)) (hφ : ContDiffAt ℝ 1 φ x) :
    Differentials (fun y => (corrected z B (φ y)).compContinuousLinearMap
      (fderiv ℝ φ y)) 0 x := by
  refine (corrected_closed (hz.comp x hφ) hn (hB.comp x hφ)).congr ?_ .rfl
  filter_upwards [hφ.continuousAt.eventually (hz.eventually (by simp)),
    hφ.continuousAt.eventually (hz.continuousAt.eventually_ne hn),
    hφ.continuousAt.eventually (hB.eventually (by simp)), hφ.eventually (by simp)]
    with y h h₁ h₂ h₃ using corrected_pull h h₁ h₂ h₃

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
