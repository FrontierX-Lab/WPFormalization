import Papers.WP.Proof.Spectral.Supercritical.OriginalCutPaths.Source
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeMassPartition.Mask
import Papers.WP.Proof.Spectral.Supercritical.NativeRetainedStar.Native
import Papers.WP.Proof.Spectral.Supercritical.LogCuspBudget.BranchEuler

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.OriginalCutPaths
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
local instance originalPathNativeDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance originalPathNativeFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)


/-- Exact real-mass dictionary on ANY original side, preserving the SAME
caller, mask and whole native quotient. -/
lemma native_side_mass_eq_sum_real
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (b:ℝ)(U:Finset (Fin (T.cut o).components)):
    nativeSideMass A T AC o X kappa l p U (actualTrimmedAmbient l.group F b)=
      ∑v∈U,(ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
        ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal:=by
  have hK:MeasurableSet (actualTrimmedAmbient l.group F b):=actualTrimmedAmbient_measurable l.group F b
  have hf:OrbitSurface.area l.group univ≠⊤:=source_lift_finite_area (B).surface hc l
  have hfinite (v:Fin (T.cut o).components):ConvexDomain.canonicalArea (pieceGroup l.group F (p v))
      (pieceDomain l.group F (p v)) ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)≠⊤:=by
    rw[(actual_closed_cut_measurePreserving l.group F (p v) (hp v)).measure_preimage hK.nullMeasurableSet,
      Measure.restrict_apply hK]
    exact ne_top_of_le_ne_top hf (measure_mono (subset_univ _))
  unfold nativeSideMass
  exact ENNReal.toReal_sum (fun v _=>hfinite v)

/-- SAME original native physical masses/conductances realize the finite
contraction. Only the genuine analytic collar/core-trace inequalities and
the original branch-size/root-leaf hypotheses remain explicit here. -/
theorem original_native_cut_contracted_mean_energy
    (C0:CutComponentRealization A T o X kappa ho)
    (p0:Fin (T.cut o).components→ℍ)(hp:∀c,p0 c∈cutOpen l.group F)
    (_hY:∀c,sourceImage B hc l F (p0 c)=(C0.piece c).point '' intrinsicInterior (C0.piece c).model)
    (side:Fin k→ Finset (Fin (T.cut o).components))(hside:∀e,(T.cut o).IsSide e (side e))
    (hgen:∀e,(T.cut o).SideGenus (side e) 0)
    (root:Fin (T.cut o).components)(hrootpos:0<(T.cut o).genus root)
    (b K tau T0 E0:ℝ)(hK0:0≤ K)(htau:0< tau)(hcusp:∀e,(((T.cut o).cuspSet (side e)).card:ℝ)≤ K)
    (delta:ℝ)(hdelta:delta≤ b/4)(hlen:∀e,H.length (kappa e)≤ delta)
    (a:Fin (T.cut o).components→ℝ)(pp qq:Fin k→ℝ)
    (hiso:∀e∈retainedSourceEdges A T AC o X kappa l p0 side (actualTrimmedAmbient l.group F b) b tau,
      side e={PlanarCut.childEnd (T.cut o) side e})
    (hcollar:∑e:Fin k,conductance (H.length (kappa e)) (physicalTrimmingRadius (H.length (kappa e)) b)*(pp e-qq e)^2≤ E0)
    (htrace:∑e:Fin k,nativeSideMass A T AC o X kappa l p0 (side e) (actualTrimmedAmbient l.group F b)*
      ((pp e-a ((T.cut o).edgeVertex (e,0)))^2+(qq e-a ((T.cut o).edgeVertex (e,1)))^2)≤ T0*E0):
    let retained:=retainedSourceEdges A T AC o X kappa l p0 side (actualTrimmedAmbient l.group F b) b tau
    let contracted:=Finset.univ \ retained.image (PlanarCut.childEnd (T.cut o) side)
    (∑v∈contracted,(ConvexDomain.canonicalArea (pieceGroup l.group F (p0 v)) (pieceDomain l.group F (p0 v))
      ((closedPieceAmbientMap l.group F (p0 v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal*(a v-a root)^2)≤
      (2*K/tau+4*K*T0)*E0:=by
  dsimp only
  have hcuts:∀e,∃U,(T.cut o).IsSide e U:=fun e=>⟨side e,hside e⟩
  have hroot:∀e,root∉side e:=fun e=>PlanarCut.root_not_mem_planar_side (T.cut o)
    (T.cut_connected o) hcuts root hrootpos e (side e) (hside e) (hgen e)
  have hcard:∀e,((side e).card:ℝ)≤ K:=by
    intro e
    have hh:=LogCuspBudget.planar_side_vertex_budget (T.cut o) (T.cut_stable o) e (side e) (hside e) (hgen e)
    have hr:((side e).card:ℝ)+1≤(((T.cut o).cuspSet (side e)).card:ℝ):=by exact_mod_cast hh
    linarith [hcusp e]
  let m:Fin (T.cut o).components→ℝ:=fun v=>(ConvexDomain.canonicalArea (pieceGroup l.group F (p0 v))
    (pieceDomain l.group F (p0 v)) ((closedPieceAmbientMap l.group F (p0 v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal
  let kap:Fin k→ℝ:=fun e=>conductance (H.length (kappa e)) (physicalTrimmingRadius (H.length (kappa e)) b)
  have hk:∀e,0≤ kap e:=by
    intro e
    exact (div_pos (H.length_pos _) Real.pi_pos).le.trans
      (actual_trimming_conductance_error _ delta b (H.length_pos _) (hlen e) hdelta).1
  have hmass (e:Fin k):nativeSideMass A T AC o X kappa l p0 (side e) (actualTrimmedAmbient l.group F b)=∑v∈side e,m v:=
    native_side_mass_eq_sum_real A T AC o X kappa l p0 hp b (side e)
  have hr:retainedSourceEdges A T AC o X kappa l p0 side (actualTrimmedAmbient l.group F b) b tau=
      Finset.univ.filter (fun e:Fin k=>0<(∑v∈side e,m v) ∧kap e/(∑v∈side e,m v)≤ tau):=by
    unfold retainedSourceEdges
    simp only [hmass,kap]
  have hi:∀e∈Finset.univ.filter (fun e:Fin k=>0<(∑v∈side e,m v) ∧kap e/(∑v∈side e,m v)≤ tau),
      side e={PlanarCut.childEnd (T.cut o) side e}:=by
    simpa only [hr] using hiso
  have htr:(∑e:Fin k,(∑v∈side e,m v)*
      ((pp e-a ((T.cut o).edgeVertex (e,0)))^2+(qq e-a ((T.cut o).edgeVertex (e,1)))^2))≤ T0*E0:=by
    simpa only [hmass] using htrace
  rw[hr]
  exact original_cut_contracted_mean_energy (T.cut o) (T.cut_connected o) side hside root hroot
    m a (fun _=>ENNReal.toReal_nonneg) kap pp qq hk K tau T0 E0 hK0 htau hcard hi hcollar htr

end WP.V5.Stage1.OriginalCutPaths
