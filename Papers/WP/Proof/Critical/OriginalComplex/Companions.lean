import Papers.WP.Proof.Critical.ActualNonsimpleSupport.FullFilling
import Papers.WP.Proof.External.ShortActualCutRealizationGeometry
import Papers.WP.Proof.Critical.ShortConfigurationRecordingSupportingSelected
import Papers.WP.Proof.External.IntrinsicCompletionClassics

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.OriginalComplex
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.ShortActualCutRealizationGeometry
open WP.Critical.ShortConfiguration WP.V5.Stage1.NonsimpleArea

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

/-- OWN companion constructor on the SAME original actual family.
The approved generic intrinsic-length completion leaf is applied internally;
no paper completion, classification or statistical result field is assumed. -/
theorem original_companions :
    SingleCurveCutCompanionData Cuts (originalSingleCurvePieces A T AC) where
  region := originalSingleCurvePieces_region A T AC
  boundary := originalSingleCurvePieces_boundary A T AC
  completion g n hg X γ hns := by
    intro _k o κ hκ
    constructor
    intro c heq
    let Q:=(originalSingleCurvePieces A T AC).piece g n hg X γ hns
    have hI : (intrinsicInterior Q.piece.model).Nonempty := by
      obtain ⟨p,hp⟩:=primitive_trace_nonempty (A.model g n X) (A.primitiveEquiv g n X γ)
      obtain ⟨q,hq,_⟩:=Q.contains hp
      exact ⟨q,hq⟩
    exact WP.Geometry.Classical.same_image_intrinsic_completion (A.model g n X) (AC.complete_domain g n X) Q.piece ((Cuts.cut o X κ hκ).piece c)
      (originalSingleCurvePieces_region A T AC g n hg X γ hns)
      (originalSingleCurvePieces_boundary A T AC g n hg X γ hns)
      (Cuts.region o X κ hκ c) (Cuts.boundary o X κ hκ c) hI heq

end WP.V5.Stage1.OriginalComplex
