import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalNormalize
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffSides

/-! An orientation reversal inverting the axis word fixes both of its named adjacent components. -/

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

open WP.V5.BoundaryRelabelProposal WP.V5.Local.Joint

theorem reversed_shores {R : SurfaceGroup} (a : PSLAxis R) (D : CutSides a)
    (hb : InjOn (projection R ∘ a.axis) (Ico 0 a.period))
    (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R)) (hIso : IsotopicToIdentity (F.trans vertical))
    (hEquiv : ∀ (g : Deck R) (z : ℍ), F ((g : PSL2) • z) = (e g : PSL2) • F z)
    (r : ℝ) (hA : ∀ t, F (a.axis t) = a.axis (r - t)) :
    F '' componentRegion a D.left = componentRegion a D.left ∧
      F '' componentRegion a D.right = componentRegion a D.right := by
  have hAxis : F '' WP.V5.Local.FN.axisWall a = WP.V5.Local.FN.axisWall a := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨_,(hA t).symm⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨_,⟨r - t,rfl⟩,by rw [hA,sub_sub_cancel]⟩
  have hBoth := actual_normalized_cuff_side_regions_transport R a a D D hb F e hEquiv hAxis
  have hSign := negative_affine_sign D.normalization D.normalization F hIso (-1) r
    (by norm_num) (fun t => by
      rw [← D.normalizedAxis,← D.normalizedAxis,hA,neg_one_mul,add_comm,sub_eq_add_neg])
  obtain ⟨z,hZ⟩ := ConnectedComponents.surjective_coe D.left
  have hZmem : z.val ∈ componentRegion a D.left := ⟨z,hZ,rfl⟩
  have hNeg : ((D.normalization⁻¹ : SL(2,ℝ)) • z.val).re < 0 := by
    obtain ⟨u,hu,hU⟩ := D.leftSide hZmem
    rw [←hU,inv_smul_smul]
    exact hu
  apply hBoth.resolve_right
  intro h
  have hTarget : 0 < ((D.normalization⁻¹ : SL(2,ℝ)) • F z.val).re := by
    obtain ⟨u,hu,hU⟩ := D.rightSide (h.1 ▸ mem_image_of_mem F hZmem)
    rw [← hU,inv_smul_smul]
    exact hu
  have h := hSign z.val hNeg.ne
  rw [neg_one_mul] at h
  exact (mul_pos (neg_pos.mpr hNeg) hTarget).not_ge h.le

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
