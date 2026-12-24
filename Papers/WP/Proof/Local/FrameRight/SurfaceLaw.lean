import Papers.WP.Proof.Local.FrameRight.Measure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Function
namespace WP.V5.Local.FrameRight
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.SurfaceRooting

/-- The ORIGINAL physical area-angle surface law is the genuine quotient
frame law pushed through the actual entire-subgroup read map. -/
theorem surfaceFrameLaw_eq_frame_read (Γ : CofiniteSurfaceGroup) :
    surfaceFrameLaw Γ=(normalizedFrameMeasure Γ.val).map (readFrameSurface Γ.val) := by
  rw [normalizedFrameMeasure,Measure.map_smul _ (measurable_readFrameSurface Γ.val).aemeasurable,
    frameMeasure,Measure.map_map (measurable_readFrameSurface Γ.val)
      ((continuous_frameProjection Γ.val).comp continuous_modelFrame).measurable]
  rfl

theorem measurable_fixed_reframe (h : PSL2) :
    Measurable (fun Γ : SurfaceGroup => reframedSurface Γ h) :=
  Measurable.of_uncurry_right (f := fun Γ : SurfaceGroup => fun h : PSL2 => reframedSurface Γ h)
    measurable_reframedSurface

/-- Exact conjugation invariance of the SAME uniform-area/uniform-angle law.
It is proved from actual right Haar invariance, not postulated as a law field. -/
theorem actual_surfaceFrameLaw_conjugation_invariant (Γ : CofiniteSurfaceGroup) (h : PSL2) :
    (surfaceFrameLaw Γ).map (fun G : SurfaceGroup => reframedSurface G h)=surfaceFrameLaw Γ := by
  rw [surfaceFrameLaw_eq_frame_read]
  have he : (fun fr : FrameBundle Γ.val => reframedSurface (readFrameSurface Γ.val fr) h)=
      (fun fr => readFrameSurface Γ.val (frameRight Γ.val h fr)) :=
    funext (fun fr => (readFrameSurface_right Γ.val h fr).symm)
  rw [Measure.map_map (measurable_fixed_reframe h) (measurable_readFrameSurface Γ.val)]
  change (normalizedFrameMeasure Γ.val).map
    (fun fr => reframedSurface (readFrameSurface Γ.val fr) h)=_
  rw [he]
  exact ((Measure.map_map (measurable_readFrameSurface Γ.val)
    (measurable_frameRight Γ.val h)).symm.trans
      (congrArg (Measure.map (readFrameSurface Γ.val))
        (actual_normalized_frameRight_measurePreserving Γ.val h).map_eq))

end WP.V5.Local.FrameRight
