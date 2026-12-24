import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapChart

/-! Orient the chart transgression to the signed volume removed by the cap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d

variable {U : Set (RealModel d)} {Q T : RealModel d → Alt d 2}
    {η : RealModel d → Alt d 1} {w : RealModel d → ℝ}

theorem chart_flux_neg (Q T : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ) :
    flux Q T (-η) ξ = -flux Q T η ξ := by
  have h := flux_sub Q T η η ξ 2
  rw [show η - (2 : ℝ) • η = -η by module, show (2 : ℝ) = 1 + 1 by norm_num,
    add_mul, one_mul, sub_add_cancel_left] at h
  exact h

theorem chart_scale {x : E} (ht : Differentials η T x) (r : ℝ) :
    Differentials (r • η) (r • T) x := by
  refine (ht.smul (f := fun _ => r) contDiffAt_const).congr .rfl ?_
  filter_upwards with y
  rw [fderiv_const_apply]
  simp only [realModelOneWedge, ContinuousLinearMap.zero_smulRight,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero, zero_add]
  rfl

def chartSample (Q T : E → Alt d 2) (η : E → Alt d 1) (w : E → ℝ) (r : ℝ) (y : E) :=
  flux (Q y) (r • -T y) (r • η y) (fderiv ℝ w y) +
    w y * (liouville (Q y) - liouville (Q y - r • T y))

theorem chart_sample_zero (hd : 0 < d) (ho : IsOpen U) (hw : Test w U)
    (hq : ∀ y ∈ U, Differentials Q 0 y) (ht : ∀ y ∈ U, Differentials η T y) (r : ℝ) :
    Integrable (chartSample Q T η w r) ∧ (∫ y, chartSample Q T η w r y) = 0 := by
  obtain ⟨hi,hz⟩ := chart_flux_zero hd ho hw hq (fun y hy => chart_scale (ht y hy) (-r))
  have he : chartSample Q T η w r = fun y =>
      -(flux (Q y) (((-r) • T) y) (((-r) • η) y) (fderiv ℝ w y) +
        w y * (liouville (Q y + ((-r) • T) y) - liouville (Q y))) := by
    funext y
    simp only [chartSample, Pi.smul_apply, smul_neg, neg_smul, chart_flux_neg, sub_eq_add_neg]
    ring
  rw [he, integral_neg, hz, neg_zero]
  exact ⟨hi.neg,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
