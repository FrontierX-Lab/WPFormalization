import Papers.WP.Proof.Spectral.Supercritical.ActualNativeCoreTrace.Label
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeMassPartition.Components

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.OriginalNativeSidePairs
open WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance nativeSideSignatureDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance nativeSideSignatureFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Actual primitive/side signatures of the GIVEN original caller family. -/
def nativeSideSignature (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) :
    (Σc : Fin (T.cut o).components,ConnectedComponents
      (ConvexDomain.boundary (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c)))) → F × Bool :=
  fun v=>finiteCutSideEmbedding l.group F HS HD (p v.1) (hp v.1) v.2

/-- Equal ACTUAL primitive-side signatures force the same original
component and the same entire physical boundary circle. Cross-component
uniqueness is geometric, not inferred from cardinality or period. -/
theorem nativeSideSignature_injective
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model) :
    Function.Injective (nativeSideSignature A T AC o X κ hκ l p hp) := by
  rintro ⟨c,v⟩ ⟨d,w⟩ he
  let i:=boundaryComponentLift l.group F HS HD (p c) (hp c) v
  let j:=boundaryComponentLift l.group F HS HD (p d) (hp d) w
  change (i.val.1,cutLiftSide l.group (p c) i.val.1.val i.val.2)=
    (j.val.1,cutLiftSide l.group (p d) j.val.1.val j.val.2) at he
  have hec : i.val.1=j.val.1:=congrArg (fun t : F × Bool=>t.1) he
  have hes : cutLiftSide l.group (p c) i.val.1.val i.val.2=
      cutLiftSide l.group (p d) i.val.1.val j.val.2 := by
    simpa only [hec] using congrArg (fun t : F × Bool=>t.2) he
  have hjL : axisLift l.group i.val.1.val j.val.2⊆frontier (pieceDomain l.group F (p d)):=
    hec.symm ▸ j.property
  have hOmega:=GlobalFactory.same_side_ambient_image l.group F HS HD (p c) (p d)
    (hp c) (hp d) i.val.1.val i.val.1.property i.val.2 j.val.2 i.property hjL hes
  have hmem : OrbitSurface.projection l.group (p c)∈ambientComponentImage l.group F (p c) :=
    ⟨p c,mem_cutComponent l.group F (p c) (hp c),rfl⟩
  have hmemd : OrbitSurface.projection l.group (p c)∈ambientComponentImage l.group F (p d):=hOmega ▸ hmem
  rw [MarkedCut.factory_image_eq l.group F (p d) (hp d)] at hmemd
  have hfac : MarkedCut.factoryVertex l.group F (p c) (hp c)=
      MarkedCut.factoryVertex l.group F (p d) (hp d) :=
    (GlobalFactory.componentImage_iff l.group F _ ⟨OrbitSurface.projection l.group (p c),hp c⟩).mp hmemd
  have hcd : c=d := (original_native_components_bijective A T AC o X κ hκ l
    (Cuts.cut o X κ hκ) p hp hY).1 hfac
  subst d
  have hvw : v=w := (finiteCutSideEmbedding l.group F HS HD (p c) (hp c)).injective he
  cases hvw
  rfl

end WP.V5.Stage1.OriginalNativeSidePairs
