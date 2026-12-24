import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeMassPartition.Mask
import Papers.WP.Proof.Spectral.Supercritical.NativeRetainedStar.Native
import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Connectivity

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
open WP.RandomGeometry WP.Critical WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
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
local instance originalRootDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance originalRootFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)

/-- Deterministic mass identity on the SAME actual caller family. The
source consumer below supplies singleton isolation internally from the
proved geometric/statistical producer; it is not a new normal field. -/
theorem actual_root_mass_eq_unselected_original_children (C:CutComponentRealization A T o X kappa ho)
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(C.piece c).point '' intrinsicInterior (C.piece c).model)
    (U:Fin k→ Finset (Fin (T.cut o).components))(hside:∀e,(T.cut o).IsSide e (U e))
    (b tau:ℝ)(hb:∀c∈F,Classes.length l.group c< b)
    (hiso:∀e∈retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau,
      U e={PlanarCut.childEnd (T.cut o) U e}):
    let E:=retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau
    let leaves:=E.image (fun e=>PlanarCut.childEnd (T.cut o) U e)
    nativeRetainedRootMass A T AC o X kappa l p U b tau=
      ∑c∈Finset.univ\leaves,(ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
        (pieceDomain l.group F (p c))
        ((closedPieceAmbientMap l.group F (p c)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal:=by
  dsimp only
  let E:=retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau
  let child:Fin k→ Fin (T.cut o).components:=fun e=>PlanarCut.childEnd (T.cut o) U e
  let leaves:=E.image child
  let m:Fin (T.cut o).components→ℝ:=fun c=>(ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
    (pieceDomain l.group F (p c))
    ((closedPieceAmbientMap l.group F (p c)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal
  have hSel:selectedNativeCapMass A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau=
      ∑c∈leaves,m c:=by
    have himage:(∑c∈leaves,m c)=∑e∈E,m (child e):=by
      unfold leaves
      rw [Finset.sum_image]
      intro e he f hf hsame
      by_contra hne
      apply RootLeafIsolation.distinct_sides_ne (T.cut o) e f (U e) (U f) (hside e) (hside f) hne
      rw [hiso e he,hiso f hf]
      exact congrArg (fun v:Fin (T.cut o).components=>({v}:Finset (Fin (T.cut o).components))) hsame
    rw [himage]
    unfold selectedNativeCapMass
    apply Finset.sum_congr rfl
    intro e he
    simp only [nativeSideMass,hiso e he,Finset.sum_singleton,m,child]
  have hTotal:=(original_native_trimmed_mass_partition A T AC o X kappa ho l C p hp hY b hb).2
  change (∑c:Fin (T.cut o).components,m c)=_ at hTotal
  unfold nativeRetainedRootMass
  rw [←hTotal,hSel]
  have hAdd:=Finset.sum_sdiff (f:=m) (Finset.subset_univ leaves)
  change (∑c:Fin (T.cut o).components,m c)-(∑c∈leaves,m c)=∑c∈Finset.univ\leaves,m c
  linarith

end WP.V5.Stage1.OriginalNativeMassPartition

