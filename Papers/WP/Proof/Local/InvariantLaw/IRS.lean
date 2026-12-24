import Papers.WP.Proof.Local.FrameRight.SourceWP
import Papers.WP.Proof.Local.Targets.OrientationDictionary

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Local.InvariantLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.Statements

/-- The actual SurfaceGroup invariant law gives exactly the original IRS
property on the original Chabauty SubgroupState, with its existing sigma. -/
theorem actual_surfaceIRS_of_reframe_invariant (η : Measure SurfaceGroup)
    [IsProbabilityMeasure η]
    (hi : ∀ h : PSL2, η.map (fun Γ => reframedSurface Γ h)=η) : IsSurfaceIRS η := by
  refine ⟨inferInstance,fun h => ?_⟩
  rw [Measure.map_map (measurable_frameConjugate h) measurable_subtype_coe]
  have he : (η.map (fun Γ => reframedSurface Γ h)).map
      (fun Γ : SurfaceGroup => Γ.val)=η.map (fun Γ : SurfaceGroup => Γ.val) :=
    congrArg (Measure.map (fun Γ : SurfaceGroup => Γ.val)) (hi h)
  rw [Measure.map_map measurable_subtype_coe (FrameRight.measurable_fixed_reframe h)] at he
  exact he

end WP.V5.Local.InvariantLaw
