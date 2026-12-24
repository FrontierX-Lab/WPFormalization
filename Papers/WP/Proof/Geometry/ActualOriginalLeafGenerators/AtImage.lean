import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.NativeCompletion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.LeafGenerators
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
  (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)(AC:AmbientCurveCompatibility A T)
  (Cuts:ActualCutRealizationData A T AC.complete_domain)
  {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
  (κ:Fin k→H.Primitive g n X)(hκ:T.orbitMem o X κ)
  (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local instance leafGeneratorDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance leafGeneratorFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l

/-- The approved intrinsic completion applies at ANY given genuine native
chamber with the SAME original physical image. It does not replace that
chamber by an independently chosen witness or identify two choices of maps. -/
theorem completion_at_original_component_image (c:Fin (T.cut o).components)
    (z:ℍ)(hz:z∈cutOpen l.group F)
    (hY:sourceImage B hc l F z=((Cuts.cut o X κ hκ).piece c).point ''
      intrinsicInterior ((Cuts.cut o X κ hκ).piece c).model) :
    Nonempty (SameImageCompletionData
      (IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀ z hz)
      ((Cuts.cut o X κ hκ).piece c)) := by
  let Q:=IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀ z hz
  let R:=(Cuts.cut o X κ hκ).piece c
  have hQY:Q.point '' intrinsicInterior Q.model=R.point '' intrinsicInterior R.model := by
    dsimp only [Q,IntrinsicULift.sourceFiniteCutPiece]
    rw [IntrinsicULift.sourcePiece_image]
    change sourceIsometry (B).surface hc l ''
      (closedPieceAmbientMap l.group F z '' intrinsicInterior
        (OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area (B).surface hc l)
          (PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀ HS₀)
          (PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀ HD₀)))=_
    rw [IntrinsicBoundary.ambient_image_interior]
    exact hY
  have hI:(intrinsicInterior Q.model).Nonempty := by
    refine ⟨Q.model.surface.project z,z,?_,rfl⟩
    change z∈interior (pieceDomain l.group F z)
    rw [pieceDomain_interior_eq_component l.group F z hz]
    exact mem_cutComponent l.group F z hz
  exact WP.Geometry.Classical.same_image_intrinsic_completion B hc Q R
    (IntrinsicULift.sourceFiniteCutPiece_region B hc l F₀ HS₀ HD₀ z hz)
    (IntrinsicULift.sourceFiniteCutPiece_boundaryData B hc l F₀ HS₀ HD₀ z hz)
    (Cuts.region o X κ hκ c) (Cuts.boundary o X κ hκ c) hI hQY

end WP.V5.Stage1.LeafGenerators
