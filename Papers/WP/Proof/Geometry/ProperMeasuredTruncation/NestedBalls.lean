import Papers.WP.Proof.Geometry.V5PointedMeasured

/-! Actual nested ambient closed balls and the original unnormalized comap
measure. No properness, length condition, or null-sphere assumption is needed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped NNReal
namespace WP.V5.MeasuredGeometry.ProperTruncation

def nestedBallIsometry (X : PointedMeasured) (r R : ℝ≥0) (hr : r ≤ R) :
    closedBallSpace X r ≃ᵢ closedBallSpace (closedBallSpace X R) r where
  toFun x := ⟨⟨x.val, x.property.trans (show (r : ℝ) ≤ R from hr)⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

theorem nestedBallIsometry_root (X : PointedMeasured) (r R : ℝ≥0) (hr : r ≤ R) :
    nestedBallIsometry X r R hr (closedBallSpace X r).root =
      (closedBallSpace (closedBallSpace X R) r).root := rfl

theorem nestedBallIsometry_measure (X : PointedMeasured) (r R : ℝ≥0) (hr : r ≤ R) :
    (closedBallSpace X r).measure.map (nestedBallIsometry X r R hr) =
      (closedBallSpace (closedBallSpace X R) r).measure := by
  let A := closedBall X.root (r : ℝ)
  let rootR : closedBall X.root (R : ℝ) := ⟨X.root, mem_closedBall_self R.property⟩
  let B := closedBall rootR (r : ℝ)
  let E : A ≃ᵢ B := nestedBallIsometry X r R hr
  change (X.measure.comap (Subtype.val : A → X)).map E =
    (X.measure.comap (Subtype.val : closedBall X.root (R : ℝ) → X)).comap
      (Subtype.val : B → closedBall X.root (R : ℝ))
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply E.continuous.measurable hS,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet]
  congr 1
  simp only [image_image]
  have hc : (Subtype.val : A → X) = (fun b : B => b.val.val) ∘ E := rfl
  change (Subtype.val : A → X) '' (E ⁻¹' S) = (fun b : B => b.val.val) '' S
  rw [hc, image_comp, image_preimage_eq S E.surjective]

theorem nested_closedBall_measured_isometry (X : PointedMeasured) (r R : ℝ≥0)
    (hr : r ≤ R) :
    RootedMeasuredIsometry (closedBallSpace X r)
      (closedBallSpace (closedBallSpace X R) r) :=
  ⟨nestedBallIsometry X r R hr, nestedBallIsometry_root X r R hr,
    nestedBallIsometry_measure X r R hr⟩

end WP.V5.MeasuredGeometry.ProperTruncation
