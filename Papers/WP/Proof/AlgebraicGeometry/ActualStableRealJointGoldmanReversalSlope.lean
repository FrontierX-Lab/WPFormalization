import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalLift

/-! An orientation reversing lift carries opposite signed distance and angular velocity. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Reflection

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open RelativeHomeomorphGerm PlanarDiskCollarGerm
open WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource WP.Topology.PlaneIsotopy
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Filling.Developing.Mirror

theorem negative_affine_sign
    (P Q : SL(2, ℝ)) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity (F.trans vertical))
    (a b : ℝ) (ha : a ≠ 0)
    (hAxis : ∀ t : ℝ, F (P • Axial.axis t) = Q • Axial.axis (a*t+b)) :
    ∀ z : ℍ, (P⁻¹ • z).re ≠ 0 →
      a * (P⁻¹ • z).re * (Q⁻¹ • F z).re < 0 := by
  obtain ⟨T,hT⟩ := QuotientGroup.mk_surjective (reflectingPSL (QuotientGroup.mk Q))
  have hA (x : ℍ) : vertical (Q • x) = T • vertical x := by
    change vertical ((QuotientGroup.mk Q : PSL2) • x) =
      (QuotientGroup.mk T : PSL2) • vertical x
    rw [hT,vertical_action]
  have hB (t : ℝ) : (F.trans vertical) (P • Axial.axis t) = T • Axial.axis (a*t+b) := by
    have hV (r : ℝ) : vertical (Axial.axis r) = Axial.axis r := by
      apply UpperHalfPlane.ext
      rw [vertical_val]
      exact Complex.ext (neg_zero) (neg_neg _)
    change vertical (F _) = _
    rw [hAxis,hA,hV]
  intro z hz
  have h := original_plane_cuff_affine_slope_controls_side P T (F.trans vertical)
    hF a b ha hB z hz
  have hV : T⁻¹ • (F.trans vertical) z = vertical (Q⁻¹ • F z) := by
    apply (Homeomorph.smul (α := ℍ) T).injective
    change T • (T⁻¹ • vertical (F z)) = T • vertical _
    rw [smul_inv_smul,← hA,smul_inv_smul]
  have hv (w : ℍ) : (vertical w).re = -w.re := by
    change ((vertical w : ℍ) : ℂ).re = _
    rw [vertical_val]
    rfl
  rwa [hV,hv,mul_neg,neg_pos] at h

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
