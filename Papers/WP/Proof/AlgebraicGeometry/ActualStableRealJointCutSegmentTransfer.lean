import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentCorner

/-! Split the flux across a physical level into its two oriented endpoint terms. -/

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



open RingFlux

theorem endpoint_transfer {N : ℕ} {P C F R : Fin N → RealModel d → ℝ}
    (hp : ∀ l, Integrable (P l)) (hc : ∀ l, Integrable (C l))
    (hr : Vanishing R)
    (he : ∀ l, (fun y => P l y - C l y) =ᵐ[volume] fun y => F l y + R l y) :
    (∀ l, Integrable (F l)) ∧ (∑ l, ∫ y, F l y) =
      (∑ l, ∫ y, P l y) - ∑ l, ∫ y, C l y := by
  have hf (l) : Integrable (F l) := by
    refine (((hp l).sub (hc l)).sub (hr.1 l)).congr ?_
    filter_upwards [he l] with y hy
    change P l y - C l y - R l y = F l y
    rw [hy,add_sub_cancel_right]
  refine ⟨hf,?_⟩
  have hh (l) : (∫ y, F l y) + (∫ y, R l y) =
      (∫ y, P l y) - ∫ y, C l y := by
    rw [← integral_add (hf l) (hr.1 l),← integral_sub (hp l) (hc l)]
    exact integral_congr_ae (he l).symm
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hr.2,add_zero] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => hh l)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
