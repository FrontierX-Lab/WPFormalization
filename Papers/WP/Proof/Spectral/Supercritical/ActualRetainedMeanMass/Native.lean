import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedMeanMass.Finite
import Papers.WP.Proof.Spectral.Supercritical.ActualCoreMean.Restriction
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeMassPartition.Root

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.ActualRetainedMeanMass
open WP.RandomGeometry WP.Critical WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Spectral.SupercriticalStar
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
local instance retainedMeanMassDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance retainedMeanMassFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)




/-- Actual m0 and retained-leaf masses give EXACTLY the full collapsed
core mass. Isolation is the genuine source hypothesis, not a new field. -/
theorem native_retained_mass_eq_collapsed
    (C0 : CutComponentRealization A T o X kappa ho)
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(C0.piece c).point '' intrinsicInterior (C0.piece c).model)
    (side : Fin k → Finset (Fin (T.cut o).components)) (hside : ∀e,(T.cut o).IsSide e (side e))
    (b tau : ℝ) (hb : ∀c∈F,Classes.length l.group c<b)
    (hiso : ∀e∈retainedSourceEdges A T AC o X kappa l p side (actualTrimmedAmbient l.group F b) b tau,
      side e={PlanarCut.childEnd (T.cut o) side e})
    (root : Fin (T.cut o).components) (a : Fin (T.cut o).components → ℂ) :
    let E:=retainedSourceEdges A T AC o X kappa l p side (actualTrimmedAmbient l.group F b) b tau
    let V:=Finset.univ\E.image (PlanarCut.childEnd (T.cut o) side)
    nativeRetainedRootMass A T AC o X kappa l p side b tau*‖a root‖^2+
      (∑j : Fin E.card,nativeRetainedLeafMass A T AC o X kappa l p side b tau j*
        ‖a (PlanarCut.childEnd (T.cut o) side (selectedEdge E j))‖^2)=
      ∑v : Fin (T.cut o).components,
        (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
          ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal*
          ‖collapseLinearMap root V a v‖^2 := by
  dsimp only
  let E:=retainedSourceEdges A T AC o X kappa l p side (actualTrimmedAmbient l.group F b) b tau
  let child:=PlanarCut.childEnd (T.cut o) side
  let leaves:=E.image child
  let V:Finset (Fin (T.cut o).components):=Finset.univ\leaves
  let m:=fun v : Fin (T.cut o).components=>
    (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
      ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal
  have hroot:=actual_root_mass_eq_unselected_original_children A T AC o X kappa ho l
    C0 p hp hY side hside b tau hb hiso
  change nativeRetainedRootMass A T AC o X kappa l p side b tau=∑v∈V,m v at hroot
  have himage : (∑v∈leaves,m v*‖a v‖^2)=∑e∈E,m (child e)*‖a (child e)‖^2 := by
    unfold leaves
    rw [Finset.sum_image]
    intro e he d hd hsame
    by_contra hne
    apply RootLeafIsolation.distinct_sides_ne (T.cut o) e d (side e) (side d) (hside e) (hside d) hne
    rw [hiso e he,hiso d hd]
    exact congrArg (fun v : Fin (T.cut o).components=>({v}:Finset (Fin (T.cut o).components))) hsame
  have hleafsum : (∑j : Fin E.card,nativeRetainedLeafMass A T AC o X kappa l p side b tau j*
      ‖a (child (selectedEdge E j))‖^2)=∑v∈leaves,m v*‖a v‖^2 := by
    change (∑j : Fin E.card,
      nativeSideMass A T AC o X kappa l p (side (selectedEdge E j)) (actualTrimmedAmbient l.group F b)*
        ‖a (child (selectedEdge E j))‖^2)=_
    rw [selectedEdge_sum E (fun e=>nativeSideMass A T AC o X kappa l p (side e)
      (actualTrimmedAmbient l.group F b)*‖a (child e)‖^2),himage]
    apply Finset.sum_congr rfl
    intro e he
    simp only [nativeSideMass,hiso e he,Finset.sum_singleton,m,child]
  have hv : Vᶜ=leaves := by simp [V,Finset.compl_eq_univ_sdiff]
  have hh:=collapse_mass_decomposition root V m a
  rw [hv] at hh
  change nativeRetainedRootMass A T AC o X kappa l p side b tau*‖a root‖^2+
    (∑j : Fin E.card,nativeRetainedLeafMass A T AC o X kappa l p side b tau j*
      ‖a (child (selectedEdge E j))‖^2)=∑v,m v*‖collapseLinearMap root V a v‖^2
  rw [hroot,hleafsum]
  exact hh.symm

/-- J is indexed in the EXACT Fin(card E) order of the existing finite
star model, retaining the original selectedEdge enumeration. -/
def ambientOrderedRetainedMeanMap
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F) (b tau : ℝ)
    (side : Fin k → Finset (Fin (T.cut o).components)) (root : Fin (T.cut o).components) :
    Lp ℂ 2 (OrbitSurface.area l.group) →ₗ[ℂ]
      (Option (Fin (retainedSourceEdges A T AC o X kappa l p side
        (actualTrimmedAmbient l.group F b) b tau).card) → ℂ) :=
  (rootLeafLinearMap root (fun j=>PlanarCut.childEnd (T.cut o) side (selectedEdge _ j))).comp
    (ambientCoreMeanMap A T AC o X kappa l p hp b)

/-- The existing REAL physical star mass is exactly the complex physical
star mass after adding real and imaginary parts; there is no factor2. -/
theorem complex_star_mass {r : ℕ} (m0 : ℝ) (m : Fin r → ℝ) (a : Option (Fin r) → ℂ) :
    starMass m0 m (fun v=>(a v).re)+starMass m0 m (fun v=>(a v).im)=
      m0*‖a none‖^2+∑j,m j*‖a (some j)‖^2 := by
  simp only [starMass,Complex.sq_norm,Complex.normSq_apply,←sq,mul_add,Finset.sum_add_distrib]
  ring

/-- The actual L2-to-J map has EXACTLY the original finite star mass in
its existing selectedEdge/Fin(card E) ordering. -/
theorem original_ambient_retained_mass_eq_collapsed
    (C0 : CutComponentRealization A T o X kappa ho)
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(C0.piece c).point '' intrinsicInterior (C0.piece c).model)
    (side : Fin k → Finset (Fin (T.cut o).components)) (hside : ∀e,(T.cut o).IsSide e (side e))
    (b tau : ℝ) (hb : ∀c∈F,Classes.length l.group c<b)
    (hiso : ∀e∈retainedSourceEdges A T AC o X kappa l p side (actualTrimmedAmbient l.group F b) b tau,
      side e={PlanarCut.childEnd (T.cut o) side e})
    (root : Fin (T.cut o).components) (u : Lp ℂ 2 (OrbitSurface.area l.group)) :
    let E:=retainedSourceEdges A T AC o X kappa l p side (actualTrimmedAmbient l.group F b) b tau
    let V:=Finset.univ\E.image (PlanarCut.childEnd (T.cut o) side)
    let J:=ambientOrderedRetainedMeanMap A T AC o X kappa l p hp b tau side root
    let m0:=nativeRetainedRootMass A T AC o X kappa l p side b tau
    let m:=nativeRetainedLeafMass A T AC o X kappa l p side b tau
    starMass m0 m (fun v=>(J u v).re)+starMass m0 m (fun v=>(J u v).im)=
      ∑v : Fin (T.cut o).components,
        (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
          ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal*
          ‖collapseLinearMap root V (ambientCoreMeanMap A T AC o X kappa l p hp b u) v‖^2 := by
  dsimp only
  rw [complex_star_mass]
  exact native_retained_mass_eq_collapsed A T AC o X kappa ho l C0 p hp hY side hside b tau hb hiso
    root (ambientCoreMeanMap A T AC o X kappa l p hp b u)

end WP.V5.Stage1.ActualRetainedMeanMass
