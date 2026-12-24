import Papers.WP.Proof.Geometry.ProperSupportReconstruction.SupportCarrier
import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped NNReal Topology Classical
namespace WP.V5.MeasuredGeometry.ProperGPSupport

/-- A point of the restricted support is always a point of the global support
(or the original root). No converse at the outer sphere is asserted. -/
def largeToGlobal (X : ProperPointedMeasured) (R : ℝ≥0)
    (a : supportCarrier (X.closedBall R).toProper) : supportCarrier X :=
  ⟨a.val.val, by
    rcases a.property with ha | ha
    · exact Or.inl (subtype_support_val X.measure (closedBall X.root (R : ℝ))
        isClosed_closedBall.measurableSet a.val ha)
    · exact Or.inr (congrArg Subtype.val ha)⟩

/-- Strict interior points of the global support survive restriction. The
strict inequality is essential and is obtained from a larger good ball. -/
def globalToLarge (X : ProperPointedMeasured) (R : ℝ≥0) (a : supportCarrier X)
    (ha : dist a.val X.root < (R : ℝ)) : supportCarrier (X.closedBall R).toProper :=
  ⟨⟨a.val,ha.le⟩, by
    rcases a.property with hx | hx
    · exact Or.inl (interior_support_subtype X.measure (closedBall X.root (R : ℝ))
        isClosed_closedBall.measurableSet a.val hx (ball_subset_interior_closedBall ha))
    · exact Or.inr (Subtype.ext hx)⟩

/-- True whole-carrier isometry of the SMALL support ball and the corresponding
ball inside a LARGER restricted support. Their measures are handled separately. -/
def smallLargeIsometry (X : ProperPointedMeasured) (r R : ℝ≥0) (hr : r < R) :
    closedBall (supportCarrier X).root (r : ℝ) ≃ᵢ
      closedBall (supportCarrier (X.closedBall R).toProper).root (r : ℝ) where
  toFun a := ⟨globalToLarge X R a.val (a.property.trans_lt hr), a.property⟩
  invFun a := ⟨largeToGlobal X R a.val, a.property⟩
  left_inv a := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv a := by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl
  isometry_toFun _ _ := rfl

 theorem smallLargeIsometry_root (X : ProperPointedMeasured) (r R : ℝ≥0) (hr : r < R) :
    smallLargeIsometry X r R hr
      ⟨(supportCarrier X).root,mem_closedBall_self r.property⟩ =
      ⟨(supportCarrier (X.closedBall R).toProper).root,mem_closedBall_self r.property⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rfl

end WP.V5.MeasuredGeometry.ProperGPSupport
