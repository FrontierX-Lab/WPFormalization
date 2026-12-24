import Papers.WP.Proof.Geometry.ProperSupportReconstruction.LargerBall

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped NNReal Topology Classical
namespace WP.V5.MeasuredGeometry.ProperGPSupport

/-- Exact original comap measures agree through the genuine smaller/larger
support-ball isometry. No same-radius support-intersection identity is used. -/
theorem smallLargeIsometry_measure (X : ProperPointedMeasured) (r R : ℝ≥0) (hr : r < R) :
    ((closedBallSpace (supportCarrier X).toPointedMeasured r).measure).map
      (smallLargeIsometry X r R hr) =
      (closedBallSpace (supportCarrier (X.closedBall R).toProper).toPointedMeasured r).measure := by
  let S : Set X := X.measure.support ∪ {X.root}
  let T : Set (closedBall X.root (R : ℝ)) :=
    (X.measure.comap (Subtype.val : closedBall X.root (R : ℝ) → X)).support ∪
      {⟨X.root,mem_closedBall_self R.property⟩}
  let rootS : S := ⟨X.root,Or.inr rfl⟩
  let rootT : T := ⟨⟨X.root,mem_closedBall_self R.property⟩,Or.inr rfl⟩
  let A := closedBall rootS (r : ℝ)
  let B := closedBall rootT (r : ℝ)
  let E : A ≃ᵢ B := smallLargeIsometry X r R hr
  change ((X.measure.comap (Subtype.val : S → X)).comap (Subtype.val : A → S)).map E =
    ((X.measure.comap (Subtype.val : closedBall X.root (R : ℝ) → X)).comap
      (Subtype.val : T → closedBall X.root (R : ℝ))).comap (Subtype.val : B → T)
  apply Measure.ext
  intro C hC
  rw [Measure.map_apply E.continuous.measurable hC]
  rw [comap_subtype_coe_apply isClosed_closedBall.measurableSet,
    comap_subtype_coe_apply (X.measure.isClosed_support.union isClosed_singleton).measurableSet,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet,
    comap_subtype_coe_apply
      ((X.measure.comap (Subtype.val : closedBall X.root (R : ℝ) → X)).isClosed_support.union isClosed_singleton).measurableSet,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet]
  congr 1
  simp only [image_image]
  have hc : (fun a : A => a.val.val) = (fun b : B => b.val.val.val) ∘ E := rfl
  change (fun a : A => a.val.val) '' (E ⁻¹' C) = (fun b : B => b.val.val.val) '' C
  rw [hc, image_comp, image_preimage_eq C E.surjective]

 theorem smallLarge_measured_isometry (X : ProperPointedMeasured) (r R : ℝ≥0) (hr : r < R) :
    RootedMeasuredIsometry (closedBallSpace (supportCarrier X).toPointedMeasured r)
      (closedBallSpace (supportCarrier (X.closedBall R).toProper).toPointedMeasured r) :=
  ⟨smallLargeIsometry X r R hr, smallLargeIsometry_root X r R hr,
    smallLargeIsometry_measure X r R hr⟩

end WP.V5.MeasuredGeometry.ProperGPSupport
