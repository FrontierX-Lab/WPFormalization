import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHeightChoice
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




open Annuli

theorem gradient_majorize {T : RealModel d → ℝ} {R C b : ℝ} {Q D B : Alt d 2}
    {θ β : Alt d 1} {ξ η : E →L[ℝ] ℝ} {u : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (ht : ∀ z, ‖z‖ ^ 2 ≤ T z) (hQ : Controlled T 1 Q)
    (hD : Controlled T R D) (hθ : Controlled T R (realModelOneWedge ξ θ))
    (hB : ‖B‖ ≤ C) (hβ : ‖β‖ ≤ C) (hη : ∀ z, ‖η z‖ ^ 2 ≤ T z) (hu : ‖u‖ ≤ 1)
    (hh : ∀ Q A X, Controlled T (2 + C ^ 2 + C + R) Q →
      Controlled T (2 + C ^ 2 + C + R) A → Controlled T (2 + C ^ 2 + C + R) X →
      ‖localizedMass Q A X‖ ≤ b) :
    ‖gradientFlux Q D (u • B) θ β ξ η‖ ≤ b + b := by
  have ht' := fun z => (sq_nonneg _).trans (ht z)
  have hc : Controlled T C (u • B) := ((Controlled.bounded ht hB).smul u).mono ht'
    (mul_le_of_le_one_left hC hu)
  have hx (A : Alt d 2) (ha : Controlled T (1 + C ^ 2 + C) A) :
      ‖flux (Q + A) (D - A) θ ξ‖ ≤ b := by
    have he : Controlled T (1 + C ^ 2 + C) (-A) := by
      simpa only [norm_neg, norm_one, one_mul, neg_smul, one_smul] using ha.smul (-1)
    rw [← localized_flux, sub_eq_add_neg]
    exact hh _ _ _ ((hQ.add ha).mono ht' (by linarith))
      ((hD.add he).mono ht' (by linarith)) (hθ.mono ht' (by linarith [sq_nonneg C]))
  exact (norm_sub_le _ _).trans (add_le_add
    (hx _ ((Controlled.radial ht hη hβ).add hc)) (hx _ (hc.mono ht' (by linarith [sq_nonneg C]))))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
