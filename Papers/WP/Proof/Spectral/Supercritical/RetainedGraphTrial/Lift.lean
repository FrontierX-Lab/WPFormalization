import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.Catalog
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualCoreBaseline
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialCellMass
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeMassPartition.Mask
import Papers.WP.Proof.Spectral.Supercritical.OriginalCollarEnergy.Original

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.FermiCollar WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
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
local instance factoryLiftDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance factoryLiftFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Reindex an original component vector by the SAME actual chamber family. -/
def originalFactoryVector
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model) :
    (Fin (T.cut o).components→ℂ)→ₗ[ℂ](GlobalFactory.Components l.group F→ℂ) :=
  LinearMap.pi (fun v=>LinearMap.proj
    ((originalNativeComponentsEquiv A T AC o X κ hκ l (Cuts.cut o X κ hκ) p hp hY).symm v))

theorem originalFactoryVector_apply
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (a : Fin (T.cut o).components→ℂ) (c : Fin (T.cut o).components) :
    originalFactoryVector A T AC Cuts o X κ hκ l p hp hY a
      (originalNativeComponentsEquiv A T AC o X κ hκ l (Cuts.cut o X κ hκ) p hp hY c)=a c := by
  simp only [originalFactoryVector,LinearMap.pi_apply,LinearMap.proj_apply,Equiv.symm_apply_apply]

/-- The actual physical primitive-side catalogue preserves both original
edge endpoints up to reversal; the squared complex jump is exact. -/
theorem originalFactoryVector_edge_jump
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (a : Fin (T.cut o).components→ℂ) (i : Fin k) :
    let q:=originalCutClassEquiv A T AC o X κ hκ l
    let v:=originalFactoryVector A T AC Cuts o X κ hκ l p hp hY a
    ‖v (((MarkedCut.globalSideEquiv l.group F HS HD).symm (q i,false)).1)-
      v (((MarkedCut.globalSideEquiv l.group F HS HD).symm (q i,true)).1)‖^2=
      ‖a ((T.cut o).edgeVertex (i,0))-a ((T.cut o).edgeVertex (i,1))‖^2 := by
  dsimp only
  let sig:=fun s : Fin k×Fin 2=>nativeSideSignature A T AC o X κ hκ l p hp
    ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm s)
  have hfirst (t : Fin 2) : (sig (i,t)).1=originalCutClassEquiv A T AC o X κ hκ l i:=
    Subtype.ext (original_side_signature_primitive A T AC Cuts o X κ hκ l p hp e (i,t))
  have hval (t : Fin 2) : originalFactoryVector A T AC Cuts o X κ hκ l p hp hY a
      (((MarkedCut.globalSideEquiv l.group F HS HD).symm
        (originalCutClassEquiv A T AC o X κ hκ l i,(sig (i,t)).2)).1)=
        a ((T.cut o).edgeVertex (i,t)) := by
    rw [←hfirst t]
    rw [←original_catalog_vertex A T AC Cuts o X κ hκ l p hp hY e (i,t)]
    exact originalFactoryVector_apply A T AC Cuts o X κ hκ l p hp hY a _
  have hne : (sig (i,0)).2≠(sig (i,1)).2:=original_edge_sides_ne A T AC Cuts o X κ hκ l p hp hY e i
  have h0:=hval 0
  have h1:=hval 1
  cases hs0 : (sig (i,0)).2 <;> cases hs1 : (sig (i,1)).2 <;>
    simp_all [norm_sub_rev]

/-- Full physical conductances, with no orientation or boundary factor. -/
theorem originalFactoryVector_energy
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (a : Fin (T.cut o).components→ℂ) :
    let v:=originalFactoryVector A T AC Cuts o X κ hκ l p hp hY a
    (∑c : F,conductance (Classes.length l.group c.val)
      (physicalTrimmingRadius (Classes.length l.group c.val) b)*
      ‖v (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c,false)).1)-
        v (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c,true)).1)‖^2)=
    ∑i : Fin k,conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)*
      ‖a ((T.cut o).edgeVertex (i,0))-a ((T.cut o).edgeVertex (i,1))‖^2 := by
  dsimp only
  let v:=originalFactoryVector A T AC Cuts o X κ hκ l p hp hY a
  let f:=fun c : F=>conductance (Classes.length l.group c.val)
    (physicalTrimmingRadius (Classes.length l.group c.val) b)*
    ‖v (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c,false)).1)-
      v (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c,true)).1)‖^2
  rw [←(originalCutClassEquiv A T AC o X κ hκ l).sum_comp f]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [f]
  rw [originalFactoryVector_edge_jump A T AC Cuts o X κ hκ l p hp hY e a i,
    originalCutClassEquiv_val,primitiveEquiv_length,A.length_eq]

/-- The actual whole quotient cell mask has exactly the GIVEN caller's
masked area, for every measurable ambient mask. -/
theorem originalFactoryVector_mass
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (K : Set (OrbitSurface l.group)) (hK : MeasurableSet K)
    (a : Fin (T.cut o).components→ℂ) :
    let := GlobalFactory.finite_components l.group F (source_lift_finite_area (B).surface hc l) HS HD
    let := Fintype.ofFinite (GlobalFactory.Components l.group F)
    (∑v : GlobalFactory.Components l.group F,
      (OrbitSurface.area l.group (GlobalFactory.componentImage l.group F v ∩ K)).toReal*
        ‖originalFactoryVector A T AC Cuts o X κ hκ l p hp hY a v‖^2)=
      ∑c : Fin (T.cut o).components,
        (ConvexDomain.canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
          ((closedPieceAmbientMap l.group F (p c)) ⁻¹' K)).toReal*‖a c‖^2 := by
  classical
  let := GlobalFactory.finite_components l.group F (source_lift_finite_area (B).surface hc l) HS HD
  let := Fintype.ofFinite (GlobalFactory.Components l.group F)
  dsimp only
  let E:=originalNativeComponentsEquiv A T AC o X κ hκ l (Cuts.cut o X κ hκ) p hp hY
  let f:=fun v : GlobalFactory.Components l.group F=>
    (OrbitSurface.area l.group (GlobalFactory.componentImage l.group F v ∩ K)).toReal*
      ‖originalFactoryVector A T AC Cuts o X κ hκ l p hp hY a v‖^2
  rw [←E.sum_comp f]
  apply Finset.sum_congr rfl
  intro c _
  have hm:=original_native_masked_area_eq_canonical A T AC o X κ hκ l (Cuts.cut o X κ hκ)
    p hp hY K hK c
  dsimp only at hm
  rw [actual_factory_mask_mass_eq l.group F (E c) K hK] at hm
  dsimp only [f,E]
  rw [originalFactoryVector_apply,←hm]

end WP.V5.Stage1.RetainedGraphTrial
