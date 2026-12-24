import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeMassPartition.Components
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedCutMass

/-! ANY given genuine same-image chamber family has the exact original
component labels, bijectively. This uses actual component topology and the
same source isometry, not a genus/area/metric identification assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.OriginalNativeMassPartition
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
local instance originalMaskDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance originalMaskFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)

/-- The actual full closed-piece measure-preserving map identifies EVERY
measurable ambient mask for the given caller and its canonical lift. No
full-area equality is used as a substitute for this measure dictionary. -/
theorem original_native_masked_area_eq_canonical (C:CutComponentRealization A T o X kappa ho)
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(C.piece c).point '' intrinsicInterior (C.piece c).model)
    (K:Set (OrbitSurface l.group))(hK:MeasurableSet K)(c:Fin (T.cut o).components):
    let e:=originalNativeComponentsEquiv A T AC o X kappa ho l C p hp hY
    ConvexDomain.canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
        ((closedPieceAmbientMap l.group F (p c)) ⁻¹' K)=
      ConvexDomain.canonicalArea (pieceGroup l.group F (GlobalFactory.lift l.group F (e c)))
        (pieceDomain l.group F (GlobalFactory.lift l.group F (e c)))
        ((closedPieceAmbientMap l.group F (GlobalFactory.lift l.group F (e c))) ⁻¹' K):=by
  dsimp only
  let e:=originalNativeComponentsEquiv A T AC o X kappa ho l C p hp hY
  have hImg:ambientComponentImage l.group F (p c)=
      ambientComponentImage l.group F (GlobalFactory.lift l.group F (e c)):=by
    exact MarkedCut.factory_image_eq l.group F (p c) (hp c)
  rw [(actual_closed_cut_measurePreserving l.group F (p c) (hp c)).measure_preimage hK.nullMeasurableSet,
    (actual_closed_cut_measurePreserving l.group F _ (GlobalFactory.lift_mem l.group F _)).measure_preimage hK.nullMeasurableSet,
    Measure.restrict_apply hK,Measure.restrict_apply hK,hImg]

/-- ALL original component labels partition the SAME literal trimming
mask. The canonical0c8b partition is transported through the genuinely
proved caller-family equivalence and measure-preserving maps. -/
theorem original_native_trimmed_mass_partition (C:CutComponentRealization A T o X kappa ho)
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(C.piece c).point '' intrinsicInterior (C.piece c).model)
    (b:ℝ)(hb:∀c∈F,Classes.length l.group c< b):
    (∑c:Fin (T.cut o).components,ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
        (pieceDomain l.group F (p c)) ((closedPieceAmbientMap l.group F (p c)) ⁻¹' actualTrimmedAmbient l.group F b))=
      OrbitSurface.area l.group (actualTrimmedAmbient l.group F b) ∧
    (∑c:Fin (T.cut o).components,(ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
        (pieceDomain l.group F (p c)) ((closedPieceAmbientMap l.group F (p c)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal)=
      (OrbitSurface.area l.group (actualTrimmedAmbient l.group F b)).toReal:=by
  let e:=originalNativeComponentsEquiv A T AC o X kappa ho l C p hp hY
  have hK:MeasurableSet (actualTrimmedAmbient l.group F b):=actualTrimmedAmbient_measurable l.group F b
  have hcan:=actual_trimmed_component_area_partition l.group F b hb (e:=e.symm)
  have hsum:(∑c:Fin (T.cut o).components,ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)) ((closedPieceAmbientMap l.group F (p c)) ⁻¹' actualTrimmedAmbient l.group F b))=
        OrbitSurface.area l.group (actualTrimmedAmbient l.group F b):=by
    calc
      _=∑c:Fin (T.cut o).components,ConvexDomain.canonicalArea (pieceGroup l.group F (GlobalFactory.lift l.group F (e c)))
          (pieceDomain l.group F (GlobalFactory.lift l.group F (e c)))
          ((closedPieceAmbientMap l.group F (GlobalFactory.lift l.group F (e c))) ⁻¹' actualTrimmedAmbient l.group F b):=
        Finset.sum_congr rfl (fun c _=>original_native_masked_area_eq_canonical A T AC o X kappa ho l C p hp hY _ hK c)
      _=_:=by simpa only [Equiv.symm_symm] using hcan
  refine ⟨hsum,?_⟩
  have hf:OrbitSurface.area l.group univ≠⊤:=source_lift_finite_area (B).surface hc l
  have hfinite (c:Fin (T.cut o).components):ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)) ((closedPieceAmbientMap l.group F (p c)) ⁻¹' actualTrimmedAmbient l.group F b)≠⊤:=by
    rw [(actual_closed_cut_measurePreserving l.group F (p c) (hp c)).measure_preimage hK.nullMeasurableSet,
      Measure.restrict_apply hK]
    exact ne_top_of_le_ne_top hf (measure_mono (subset_univ _))
  have hh:=congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun c _=>hfinite c)] at hh
  exact hh

end WP.V5.Stage1.OriginalNativeMassPartition

