import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.Lift
import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.FiniteGraph
import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedMeanMass.Native
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualCoreBaseline
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialCellMass
import Papers.WP.Proof.Spectral.Supercritical.OriginalCollarEnergy.Original

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.RetainedGraphTrial
open WP.RandomGeometry WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.ActualRetainedMeanMass WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.FermiCollar WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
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
local instance nativeCopyDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance nativeCopyFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- The genuine retained coordinates, copied onto ALL original cut
components and reindexed by the GIVEN actual caller family. -/
def retainedFactoryCopy
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (side : Fin k→Finset (Fin (T.cut o).components)) (b tau : ℝ) :
    (Option (Fin (retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau).card)→ℂ)→ₗ[ℂ]
        (GlobalFactory.Components l.group F→ℂ) :=
  (originalFactoryVector A T AC Cuts o X κ hκ l p hp hY).comp
    (retainedCopy (fun j=>PlanarCut.childEnd (T.cut o) side (selectedEdge _ j)))

theorem retainedFactoryCopy_one
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (side : Fin k→Finset (Fin (T.cut o).components)) (b tau : ℝ) :
    retainedFactoryCopy A T AC Cuts o X κ hκ l p hp hY side b tau (fun _=>1)=fun _=>1 := rfl

/-- Every actual star mass and full conductance is preserved. The
isolation inputs are genuine original-cut statements supplied by RootLeaves. -/
theorem retainedFactoryCopy_mass_energy
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (side : Fin k→Finset (Fin (T.cut o).components)) (hside : ∀i,(T.cut o).IsSide i (side i))
    (root : Fin (T.cut o).components) (b tau : ℝ) (hb : ∀c∈F,Classes.length l.group c<b)
    (hiso : ∀i∈retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b tau,
      side i={PlanarCut.childEnd (T.cut o) side i})
    (hparent : ∀i∈retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b tau,
      PlanarCut.parentEnd (T.cut o) side i=root)
    (hint : ∀i∈retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b tau,
      (T.cut o).internalEdges (side i)=∅)
    (hinj : Function.Injective (fun j : Fin (retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau).card=>PlanarCut.childEnd (T.cut o) side (selectedEdge _ j)))
    (hroot : ∀j : Fin (retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b tau).card,
      PlanarCut.childEnd (T.cut o) side (selectedEdge _ j)≠root) :
    let E:=retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b tau
    let := GlobalFactory.finite_components l.group F (source_lift_finite_area (B).surface hc l) HS HD
    let := Fintype.ofFinite (GlobalFactory.Components l.group F)
    let L:=retainedFactoryCopy A T AC Cuts o X κ hκ l p hp hY side b tau
    Function.Injective L ∧ ∀a : Option (Fin E.card)→ℂ,
      (∑v : GlobalFactory.Components l.group F,
        (OrbitSurface.area l.group (GlobalFactory.componentImage l.group F v∩actualTrimmedAmbient l.group F b)).toReal*‖L a v‖^2)=
        nativeRetainedRootMass A T AC o X κ l p side b tau*‖a none‖^2+
          ∑j,nativeRetainedLeafMass A T AC o X κ l p side b tau j*‖a (some j)‖^2 ∧
      (∑c : F,conductance (Classes.length l.group c.val)
        (physicalTrimmingRadius (Classes.length l.group c.val) b)*
        ‖L a (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c,false)).1)-
          L a (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c,true)).1)‖^2)=
        ∑j,nativeRetainedConductance A T AC o X κ l p side b tau j*‖a (some j)-a none‖^2 := by
  classical
  let E:=retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b tau
  let leaf:=fun j : Fin E.card=>PlanarCut.childEnd (T.cut o) side (selectedEdge E j)
  let V:=Finset.univ\E.image (PlanarCut.childEnd (T.cut o) side)
  let L:=retainedFactoryCopy A T AC Cuts o X κ hκ l p hp hY side b tau
  let := GlobalFactory.finite_components l.group F (source_lift_finite_area (B).surface hc l) HS HD
  let := Fintype.ofFinite (GlobalFactory.Components l.group F)
  dsimp only
  constructor
  · intro a d had
    apply retainedCopy_injective leaf hinj root hroot
    funext c
    have he:=congrFun had (originalNativeComponentsEquiv A T AC o X κ hκ l (Cuts.cut o X κ hκ) p hp hY c)
    simpa only [retainedFactoryCopy,LinearMap.comp_apply,originalFactoryVector_apply] using he
  · intro a
    have hcopyroot : retainedCopy leaf a root=a none:=retainedCopy_unselected leaf a root hroot
    have hcollapse : collapseLinearMap root V (retainedCopy leaf a)=retainedCopy leaf a := by
      funext v
      by_cases hv : v∈V
      · have hn : ∀j : Fin E.card,leaf j≠v:=by
          intro j hj
          exact (Finset.mem_sdiff.mp hv).2
            (Finset.mem_image.mpr ⟨selectedEdge E j,selectedEdge_mem E j,hj⟩)
        simp only [collapseLinearMap,LinearMap.coe_mk,AddHom.coe_mk,hv,ite_true,
          hcopyroot,retainedCopy_unselected leaf a v hn]
      · simp only [collapseLinearMap,LinearMap.coe_mk,AddHom.coe_mk,hv,ite_false]
    have hm:=native_retained_mass_eq_collapsed A T AC o X κ hκ l (Cuts.cut o X κ hκ)
      p hp hY side hside b tau hb hiso root (retainedCopy leaf a)
    dsimp only at hm
    rw [hcollapse,hcopyroot] at hm
    have hsel (j : Fin E.card) : retainedCopy leaf a
        (PlanarCut.childEnd (T.cut o) side (selectedEdge E j))=a (some j):=
      retainedCopy_leaf leaf hinj a j
    constructor
    · rw [show L a=originalFactoryVector A T AC Cuts o X κ hκ l p hp hY (retainedCopy leaf a) from rfl,
        originalFactoryVector_mass A T AC Cuts o X κ hκ l p hp hY _
          (actualTrimmedAmbient_measurable l.group F b) (retainedCopy leaf a)]
      exact hm.symm.trans (congrArg
        (fun x : ℝ=>nativeRetainedRootMass A T AC o X κ l p side b tau*‖a none‖^2+x)
        (Finset.sum_congr rfl (fun j _=>congrArg
          (fun z : ℂ=>nativeRetainedLeafMass A T AC o X κ l p side b tau j*‖z‖^2) (hsel j))))
    · rw [show L a=originalFactoryVector A T AC Cuts o X κ hκ l p hp hY (retainedCopy leaf a) from rfl,
        originalFactoryVector_energy A T AC Cuts o X κ hκ l p hp hY e b (retainedCopy leaf a)]
      exact retainedCopy_graph_energy (T.cut o) side hside E root hiso hparent hint hinj hroot
        (fun i=>conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)) a

end WP.V5.Stage1.RetainedGraphTrial
