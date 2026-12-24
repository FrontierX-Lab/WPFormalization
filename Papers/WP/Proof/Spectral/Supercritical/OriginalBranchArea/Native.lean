import Papers.WP.Proof.Spectral.Supercritical.OriginalBranchArea.Dictionary
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ComponentImages
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Factory

/-! Every original cut component, not only pants, has the SAME native area
through its genuinely produced chamber image. No native type tag, assumed
isometry, model selector or area comparison field is added. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Stage1.SourceBranchArea
open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Local.CoreSL
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance nativeAreaDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance nativeAreaFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F0"=>physicalCut A X kappa
local notation "HS0"=>physicalCut_simple A T AC o X kappa ho
local notation "HD0"=>physicalCut_disjoint A T AC o X kappa ho
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F0
local notation "HS"=>PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F0 HS0
local notation "HD"=>PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F0 HD0
local notation "HF"=>source_lift_finite_area (BorderedGeometry.surface (A.model g n X)) hc l
local notation "Q"=>IntrinsicULift.sourceFiniteCutPiece B hc l F0 HS0 HD0
local notation "R"=>CutComponentRealization.piece (Cuts.cut o X kappa ho)

/-- FULL actual native canonical area, for ANY same-image chamber witness.
Both ordinary region.area_image dictionaries act on the SAME ambient set. -/
theorem original_component_native_area (c:Fin (T.cut o).components)
    (p:ℍ)(hp:p∈cutOpen l.group F)
    (hY:sourceImage B hc l F p=(R c).point '' intrinsicInterior (R c).model):
    ConvexDomain.canonicalArea (pieceGroup l.group F p) (pieceDomain l.group F p) univ=
      (R c).model.surface.area univ:=by
  have hQY:(Q p hp).point '' intrinsicInterior (Q p hp).model=
      (R c).point '' intrinsicInterior (R c).model:=by
    dsimp only [IntrinsicULift.sourceFiniteCutPiece]
    rw [IntrinsicULift.sourcePiece_image]
    change (sourceIsometry (B).surface hc l) ''
      (closedPieceAmbientMap l.group F p '' intrinsicInterior
        (OriginalBD.borderedGeometry l.group F p hp HF HS HD))=_
    rw [IntrinsicBoundary.ambient_image_interior]
    exact hY
  have harea:(Q p hp).model.surface.area univ=(R c).model.surface.area univ:=by
    rw [←(IntrinsicULift.sourceFiniteCutPiece_region B hc l F0 HS0 HD0 p hp).area_image,
      hQY,(Cuts.region o X kappa ho c).area_image]
  change (IntrinsicULift.liftSurface.{u}
    (OriginalBD.borderedGeometry l.group F p hp HF HS HD).surface).area univ=_ at harea
  rwa [IntrinsicULift.liftSurface_area_univ] at harea

/-- Actual canonical branch area and the universal trimmed-mask upper bound
for EVERY given original-indexed chamber family. The witness is not reselected. -/
theorem original_native_planar_branch_area
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e:Fin k)(U:Finset (Fin (T.cut o).components))
    (hside:(T.cut o).IsSide e U)(hgen:(T.cut o).SideGenus U 0):
    (∑c∈U,ConvexDomain.canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c)) univ)=
      ENNReal.ofReal (2*Real.pi*((((T.cut o).cuspSet U).card:ℝ)-1)) ∧
    ∀K:Set (OrbitSurface l.group),
      (∑c∈U,ConvexDomain.canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
        ((closedPieceAmbientMap l.group F (p c)) ⁻¹' K))≤
      ENNReal.ofReal (2*Real.pi*((((T.cut o).cuspSet U).card:ℝ)-1)):=by
  have he:(∑c∈U,ConvexDomain.canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c)) univ)=
      ENNReal.ofReal (2*Real.pi*((((T.cut o).cuspSet U).card:ℝ)-1)):=by
    calc
      _=∑c∈U,(R c).model.surface.area univ:=Finset.sum_congr rfl (fun c _=>
        original_component_native_area A T AC Cuts o X kappa ho l c (p c) (hp c) (hY c))
      _=_:=actual_original_planar_branch_area A T o X kappa ho (Cuts.cut o X kappa ho) e U hside hgen
  refine ⟨he,?_⟩
  intro K
  rw [←he]
  exact Finset.sum_le_sum (fun c _=>measure_mono (subset_univ _))

/-- The chamber family is genuinely produced from the original complete
component partition. No given hY, native labels or completion is assumed. -/
theorem exists_original_native_area_family:
    ∃p:Fin (T.cut o).components→ℍ,∃_hp:∀c,p c∈cutOpen l.group F,
      (∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model) ∧
      (∀c,ConvexDomain.canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c)) univ=
        (R c).model.surface.area univ):=by
  have hh:∀c:Fin (T.cut o).components,∃p:ℍ,∃hp:p∈cutOpen l.group F,
      sourceImage B hc l F p=(R c).point '' intrinsicInterior (R c).model:=by
    intro c
    exact exists_original_component_native_image A T AC o X kappa ho l (Cuts.cut o X kappa ho) c
  choose p hp hY using hh
  exact ⟨p,hp,hY,fun c=>original_component_native_area A T AC Cuts o X kappa ho l c (p c) (hp c) (hY c)⟩

end WP.V5.Stage1.SourceBranchArea
