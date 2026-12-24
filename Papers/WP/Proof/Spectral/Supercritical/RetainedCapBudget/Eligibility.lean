import Papers.WP.Proof.Spectral.Supercritical.RetainedCapBudget.Mass
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmingConductance
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCurveTypes
import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters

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
local instance eligibilityDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance eligibilityFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)
local notation "R"=>CutComponentRealization.piece (Cuts.cut o X kappa ho)

/-- The physical coefficient uses the period of THIS actual mapped native
primitive, not an unrelated equal numerical boundary length. -/
theorem original_native_cut_waist_period (e:Fin k):
    Classes.length l.group (CoherentLift.primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (kappa e)))=H.length (kappa e):=by
  rw [CoherentLift.primitiveEquiv_length,A.length_eq]

/-- Literal retained edges: only strictly positive actual side mass can be
used as a denominator. In particular Lean's division-by-zero convention
cannot spuriously retain a zero-mass edge. -/
def retainedSourceEdges (p:Fin (T.cut o).components→ℍ)
    (U:Fin k→Finset (Fin (T.cut o).components))(K:Set (OrbitSurface l.group))
    (b tau:ℝ):Finset (Fin k):=Finset.univ.filter (fun e=>
      0<nativeSideMass A T AC o X kappa l p (U e) K ∧
      conductance (H.length (kappa e)) (physicalTrimmingRadius (H.length (kappa e)) b)/
        nativeSideMass A T AC o X kappa l p (U e) K≤tau)

/-- Full physical conductance, not half-collar conductance, gives the source
waist eligibility when combined with the proved actual branch mass bound. -/
lemma physical_retained_waist_bound (ell delta b W tau h:ℝ)
    (hell:0<ell)(hdelta:ell≤delta)(hsmall:delta≤b/4)(hW:0<W)
    (hcap:W≤2*Real.pi*h)
    (hretain:conductance ell (physicalTrimmingRadius ell b)/W≤tau):
    ell≤physicalP*tau*h:=by
  have hk:ell/Real.pi≤conductance ell (physicalTrimmingRadius ell b):=
    (actual_trimming_conductance_error ell delta b hell hdelta hsmall).1
  have hkap:0<conductance ell (physicalTrimmingRadius ell b):=(div_pos hell Real.pi_pos).trans_le hk
  have htau:0<tau:=(div_pos hkap hW).trans_le hretain
  have hkw:conductance ell (physicalTrimmingRadius ell b)≤tau*W:=(div_le_iff₀ hW).mp hretain
  have he:ell/Real.pi≤tau*(2*Real.pi*h):=hk.trans (hkw.trans (mul_le_mul_of_nonneg_left hcap htau.le))
  have hp:ell≤(tau*(2*Real.pi*h))*Real.pi:=(div_le_iff₀ Real.pi_pos).mp he
  convert hp using 1
  unfold physicalP
  ring

/-- The source primitive eligibility is produced from the SAME native mask
mass, original side/cusp labels and actual retained-edge membership. -/
theorem retained_source_edge_eligible
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (U:Fin k→Finset (Fin (T.cut o).components))(K:Set (OrbitSurface l.group))
    (b tau delta:ℝ)(hsmall:delta≤b/4)(e:Fin k)
    (hmem:e∈retainedSourceEdges A T AC o X kappa l p U K b tau)
    (hdelta:H.length (kappa e)≤delta)
    (hside:(T.cut o).IsSide e (U e))(hgen:(T.cut o).SideGenus (U e) 0)
    (S:Finset (Fin n))(hS:H.planarSide (kappa e)=some S)(hcusp:(T.cut o).cuspSet (U e)=S):
    WP.RandomGeometry.IsPlanarPrimitive H (kappa e) ∧
      H.length (kappa e)≤physicalP*tau*((WP.RandomGeometry.planarPrimitiveCuspType H (kappa e):ℝ)-1):=by
  have hm:0<nativeSideMass A T AC o X kappa l p (U e) K ∧
      conductance (H.length (kappa e)) (physicalTrimmingRadius (H.length (kappa e)) b)/
        nativeSideMass A T AC o X kappa l p (U e) K≤tau:=(Finset.mem_filter.mp hmem).2
  refine ⟨⟨S,hS⟩,?_⟩
  rw [WP.RandomGeometry.planarPrimitiveCuspType_of_side H (kappa e) S hS]
  have hcap:=nativeSideMass_le A T AC Cuts o X kappa ho l p hp hY e (U e) hside hgen K
  rw [hcusp] at hcap
  exact physical_retained_waist_bound (H.length (kappa e)) delta b _ tau _
    (H.length_pos _) hdelta hsmall hm.1 hcap hm.2

end WP.V5.Stage1.RetainedCapBudget
