import Papers.WP.Proof.Local.PositiveGenusScreenRecord.FrameIntegral
import Papers.WP.Proof.Local.ParabolicMean.Arithmetic
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Local.ScreenRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.PositiveStarCount WP.V5.Local.FrameRight WP.V5.Local.PositiveEnvelope
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.SurfaceRooting WP.V5.Local.ParabolicMean
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.RawFibre WP.V5.Stage1.CoherentLift
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} (SB : SourceBundle A hc) (W0 : ClassicalWPSource SB)

/-- The ORIGINAL WP/area-angle rooted subgroup law, not a fixed frame or an
arbitrary pushforward default, satisfies the true geometric screen bound. -/
theorem actual_source_screen_mass_le_positive_fibres (g n : ℕ) (hs : Stable g n) (N : ℕ)
    (SP : ∀X : G.Moduli g n (fun _=>0),SupportingPieceClassics (A.model g n X) (hc g n X)) :
    surfaceRootedWPLaw SB g n hs {Gamma | alternatingPair Gamma N}≤
      ENNReal.ofReal ((physicalArea g n)⁻¹)*
        ∫⁻X,positivePhysicalFibreSum (A.model g n X) (hc g n X) (SB.regularity g n hs X)
          (chosenSourceLift (A.model g n X).surface) (sourceCuspEquiv W0 g n hs X) (SP X)
          (N:ℝ) (screenTypeCap N) (screenTypeCap N) (80*(N:ℝ)) ∂wpProbability G g n := by
  have hset:=measurableSet_alternatingPair N
  rw [surfaceRootedWPLaw,Measure.bind_apply hset (measurable_sourceSurfaceLaw SB g n hs).aemeasurable]
  calc
    _≤∫⁻X,ENNReal.ofReal ((physicalArea g n)⁻¹)*
        positivePhysicalFibreSum (A.model g n X) (hc g n X) (SB.regularity g n hs X)
          (chosenSourceLift (A.model g n X).surface) (sourceCuspEquiv W0 g n hs X) (SP X)
          (N:ℝ) (screenTypeCap N) (screenTypeCap N) (80*(N:ℝ)) ∂wpProbability G g n:=by
      apply lintegral_mono
      intro X
      dsimp only
      rw [surfaceFrameLaw_eq_frame_read,Measure.map_apply
        (measurable_readFrameSurface (SB.cofiniteGroup g n hs X).val) hset,
        normalizedFrameMeasure,Measure.smul_apply,smul_eq_mul]
      change (area (SB.group g n hs X) univ)⁻¹*frameMeasure (SB.group g n hs X)
        {fr | alternatingPair (readFrameSurface (SB.group g n hs X) fr) N}≤_
      rw [SB.actualArea]
      change (ENNReal.ofReal (physicalArea g n))⁻¹*frameMeasure (SB.group g n hs X)
        {fr | alternatingPair (readFrameSurface (SB.group g n hs X) fr) N}≤_
      rw [←ENNReal.ofReal_inv_of_pos (physicalArea_pos g n hs)]
      exact mul_le_mul_right (actual_screen_frame_mass_le_positive_fibres
        (A.model g n X) (hc g n X) (SB.regularity g n hs X)
        (chosenSourceLift (A.model g n X).surface) (sourceCuspEquiv W0 g n hs X) (SP X) N) _
    _=_:=lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end WP.V5.Local.ScreenRecord
