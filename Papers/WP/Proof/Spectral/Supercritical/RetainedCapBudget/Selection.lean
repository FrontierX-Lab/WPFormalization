import Papers.WP.Proof.Spectral.Supercritical.RetainedCapBudget.Eligibility
import Papers.WP.Proof.Spectral.Supercritical.EligibleCapMass.Selection

/-! Literal native area below a labelled original cut edge, restricted to a
common ambient mask. In the application this mask is the actual physical
trimming complement, never an assumed mass/area comparison field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Stage1.RetainedCapBudget
open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.FermiCollar WP.V5.DenseGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A T)(Cuts:ActualCutRealizationData A T AC.complete_domain)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance selectionDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance selectionFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)
local notation "R"=>CutComponentRealization.piece (Cuts.cut o X kappa ho)

/-- Sum of the actual native side-mask masses of the literal retained edges. -/
def selectedNativeCapMass (p:Fin (T.cut o).components→ℍ)
    (U:Fin k→Finset (Fin (T.cut o).components))(K:Set (OrbitSurface l.group))
    (b tau:ℝ):ℝ:=∑e∈retainedSourceEdges A T AC o X kappa l p U K b tau,
      nativeSideMass A T AC o X kappa l p (U e) K

/-- The SAME actual selected native masses are dominated by the original
ALL-eligible physical-waist count. Nesting can only overcount. Distinctness
comes from the actual original orbit, not an assumed factorial coefficient. -/
theorem actual_selected_native_cap_mass_le
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (U:Fin k→Finset (Fin (T.cut o).components))(K:Set (OrbitSurface l.group))
    (b tau delta:ℝ)(hsmall:delta≤b/4)(hlen:∀e,H.length (kappa e)≤delta)
    (hside:∀e,(T.cut o).IsSide e (U e))(hgen:∀e,(T.cut o).SideGenus (U e) 0)
    (hlabel:∀e,H.planarSide (kappa e)=some ((T.cut o).cuspSet (U e))):
    selectedNativeCapMass A T AC o X kappa l p U K b tau≤
      EligibleCapMass.eligibleCapAreaBudget H X tau:=by
  let E:=retainedSourceEdges A T AC o X kappa l p U K b tau
  let V:=E.image kappa
  have hi:=T.orbit_injective o X kappa ho
  have hel:∀gamma∈V,WP.RandomGeometry.IsPlanarPrimitive H gamma ∧
      H.length gamma≤physicalP*tau*((WP.RandomGeometry.planarPrimitiveCuspType H gamma:ℝ)-1):=by
    intro gamma hgamma
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hgamma
    exact retained_source_edge_eligible A T AC Cuts o X kappa ho l p hp hY U K b tau delta hsmall e he
      (hlen e) (hside e) (hgen e) _ (hlabel e) rfl
  have hcap:∀e∈E,nativeSideMass A T AC o X kappa l p (U e) K≤
      2*Real.pi*((WP.RandomGeometry.planarPrimitiveCuspType H (kappa e):ℝ)-1):=by
    intro e _
    rw [WP.RandomGeometry.planarPrimitiveCuspType_of_side H (kappa e) _ (hlabel e)]
    exact nativeSideMass_le A T AC Cuts o X kappa ho l p hp hY e (U e) (hside e) (hgen e) K
  calc
    _≤∑e∈E,2*Real.pi*((WP.RandomGeometry.planarPrimitiveCuspType H (kappa e):ℝ)-1):=
      Finset.sum_le_sum hcap
    _=2*Real.pi*(∑e∈E,((WP.RandomGeometry.planarPrimitiveCuspType H (kappa e):ℝ)-1)):=by rw [Finset.mul_sum]
    _=2*Real.pi*(∑gamma∈V,((WP.RandomGeometry.planarPrimitiveCuspType H gamma:ℝ)-1)):=by
      dsimp only [V]
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact hi hab
    _≤_:=EligibleCapMass.selected_eligible_waist_area_le H X tau V hel

end WP.V5.Stage1.RetainedCapBudget
