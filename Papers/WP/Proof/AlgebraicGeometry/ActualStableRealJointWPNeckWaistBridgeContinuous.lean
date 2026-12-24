import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistBridgeSplit

/-! Isolate the derivative of a scalar cutoff in the bridge endpoint. -/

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




theorem continuous_wedge_one {x : RealModel d} {q : E → E →L[ℝ] ℝ} {θ : E → Alt d 1}
    (hq : ContinuousAt q x) (hθ : ContinuousAt θ x) :
    ContinuousAt (fun y => realModelOneWedge (q y) (θ y)) x := by
  let L := alternatizeUncurryFinCLM (n := 1) ℝ E ℝ
  let B := ContinuousLinearMap.smulRightL ℝ E (Alt d 1)
  exact L.continuous.continuousAt.comp ((B.continuous.continuousAt.comp hq).clm_apply hθ)

private theorem local_sum {x : RealModel d} (f : Fin (d + 1) → E → ℝ)
    (h : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i, f i y) x :=
  tendsto_finsetSum (f := f) (a := fun i => f i x) _ fun i _ => h i

theorem continuous_flux_at {x : RealModel d} {Q A : E → Alt d 2}
    {θ : E → Alt d 1} {q : E → E →L[ℝ] ℝ}
    (hQ : ContinuousAt Q x) (hA : ContinuousAt A x)
    (hθ : ContinuousAt θ x) (hq : ContinuousAt q x) :
    ContinuousAt (fun y => flux (Q y) (A y) (θ y) (q y)) x := by
  simp_rw [← localized_flux, localizedMass]
  have ht := continuous_wedge_one hq hθ
  refine local_sum _ fun i => local_sum _ fun j => ?_
  exact continuousAt_const.mul ((liouville_continuous _).continuousAt.comp
    ((hQ.add (hA.const_smul (node i))).add (ht.const_smul (node j))))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
