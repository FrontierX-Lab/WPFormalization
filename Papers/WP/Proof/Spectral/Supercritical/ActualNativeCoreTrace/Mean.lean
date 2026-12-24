import Papers.WP.Proof.Spectral.Supercritical.ActualCoreMean.Restriction
import Papers.WP.Proof.Geometry.ActualTrimmedPieceIdentification.ActualTrimmedPieceArea
import Papers.WP.Proof.Geometry.ActualTrimmedPieceIdentification.ActualTrimmedPieceIsometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.ActualNativeCoreTrace
open WP.RandomGeometry WP.Critical WP.V5.Stage1.ActualCoreMean
open Set MeasureTheory WP.V5.Stage1.FermiCollar WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→ H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance nativeTraceMeanDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance nativeTraceMeanFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)




/-- The actual trimmed-domain average equals the original caller's SAME
masked average, using true whole-map measure preservation. -/
theorem trimmed_average_eq_original_mask (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F0 : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)
    (u : ConvexDomain.Space (pieceGroup Gamma F0 z) (pieceDomain Gamma F0 z) → ℂ) :
    (⨍ x,u (actualTrimmedPieceInclusion Gamma F0 z b x)
      ∂ConvexDomain.canonicalArea (pieceGroup Gamma F0 z) (actualTrimmedPieceDomain Gamma F0 z b))=
    ⨍ y,u y ∂(ConvexDomain.canonicalArea (pieceGroup Gamma F0 z) (pieceDomain Gamma F0 z)).restrict
      ((closedPieceAmbientMap Gamma F0 z) ⁻¹' actualTrimmedAmbient Gamma F0 b) := by
  have hmp:=actual_trimmed_piece_measurePreserving Gamma F0 z b
  have hemb : MeasurableEmbedding (actualTrimmedPieceInclusion Gamma F0 z b) := by
    apply (actualTrimmedPieceInclusion_isEmbedding Gamma F0 z b).measurableEmbedding
    rw [actualTrimmedPieceInclusion_range]
    exact (actualTrimmedAmbient_measurable Gamma F0 b).preimage
      (closedPieceAmbientMap_continuous Gamma F0 z).measurable
  have hm : (ConvexDomain.canonicalArea (pieceGroup Gamma F0 z)
      (actualTrimmedPieceDomain Gamma F0 z b)).real Set.univ=
      ((ConvexDomain.canonicalArea (pieceGroup Gamma F0 z) (pieceDomain Gamma F0 z)).restrict
        ((closedPieceAmbientMap Gamma F0 z) ⁻¹' actualTrimmedAmbient Gamma F0 b)).real Set.univ := by
    rw [measureReal_def,measureReal_def,actual_trimmed_piece_area_eq_original_mask,Measure.restrict_apply_univ]
  rw [average_eq,average_eq,hm,hmp.integral_comp hemb u]

/-- The SAME actual ambient function has exactly the core mean used by
the native H1 trace producer; no unspecified mean identification is assumed. -/
theorem ambient_core_mean_eq_trimmed_average
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ)
    (c : Fin (T.cut o).components) (u : OrbitSurface l.group → ℂ)
    (hu : MemLp u 2 (OrbitSurface.area l.group)) :
    ambientCoreMeanMap A T AC o X kappa l p hp b (hu.toLp u) c=
      ⨍ x,u (closedPieceAmbientMap l.group F (p c) (actualTrimmedPieceInclusion l.group F (p c) b x))
        ∂ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
          (actualTrimmedPieceDomain l.group F (p c) b) := by
  calc
    _=⨍ x,(hu.toLp u) (closedPieceAmbientMap l.group F (p c) x)
      ∂nativeMaskedMeasure A T AC o X kappa l p b c :=
      ambientCoreMeanMap_apply A T AC o X kappa l p hp b c (hu.toLp u)
    _=⨍ x,u (closedPieceAmbientMap l.group F (p c) x)
      ∂nativeMaskedMeasure A T AC o X kappa l p b c :=
      average_congr ((nativeMaskedPullback_quasiMeasurePreserving A T AC o X kappa l p hp b c).ae hu.coeFn_toLp)
    _=_ := (trimmed_average_eq_original_mask l.group F (p c) b (u ∘ closedPieceAmbientMap l.group F (p c))).symm

end WP.V5.Stage1.ActualNativeCoreTrace
