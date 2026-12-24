import Papers.WP.Proof.Spectral.Supercritical.NativeRetainedStar.Selection
import Papers.WP.Proof.Spectral.Supercritical.RetainedCapBudget.Fraction

/-! The SAME native selected side masses and physical full conductances
construct the retained weighted star. No actual surface spectrum is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Stage1.NativeRetainedStar
open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.DenseGeometry WP.V5.Spectral.SupercriticalStar
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)
    (AC:AmbientCurveCompatibility A T)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→H.Primitive g n X)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance nativeStarDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance nativeStarFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)

def nativeRetainedLeafMass (p:Fin (T.cut o).components→ℍ)
    (U:Fin k→Finset (Fin (T.cut o).components))(b tau:ℝ):
    Fin (retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau).card→ℝ:=
  fun j=>nativeSideMass A T AC o X kappa l p
    (U (selectedEdge (retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau) j))
    (actualTrimmedAmbient l.group F b)

def nativeRetainedConductance (p:Fin (T.cut o).components→ℍ)
    (U:Fin k→Finset (Fin (T.cut o).components))(b tau:ℝ):
    Fin (retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau).card→ℝ:=
  fun j=>let e:=selectedEdge (retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau) j
    conductance (H.length (kappa e)) (physicalTrimmingRadius (H.length (kappa e)) b)

def nativeRetainedRootMass (p:Fin (T.cut o).components→ℍ)
    (U:Fin k→Finset (Fin (T.cut o).components))(b tau:ℝ):ℝ:=
  (OrbitSurface.area l.group (actualTrimmedAmbient l.group F b)).toReal-
    selectedNativeCapMass A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau

/-- Given the independently proved cap-fraction bound, the computed
native star genuinely has positive root/leaf masses, full physical
conductances, SAME total trimmed area and exact inclusive count sandwich.
The source consumer below supplies that fraction bound internally. -/
theorem actual_native_retained_star_count (ho:T.orbitMem o X kappa)(hg:2≤ g)
    (p:Fin (T.cut o).components→ℍ)(U:Fin k→Finset (Fin (T.cut o).components))
    (b tau delta:ℝ)(hb0:0≤ b)(hsmall:b≤(2*Real.exp 1)⁻¹)(hbpi:b≤ Real.pi/3)
    (hdelta:delta≤ b/4)(hlen:∀e,H.length (kappa e)≤ delta)
    (hfrac:selectedNativeCapFraction A T AC o X kappa l p U b tau<1):
    let m:=nativeRetainedLeafMass A T AC o X kappa l p U b tau
    let kappas:=nativeRetainedConductance A T AC o X kappa l p U b tau
    let m0:=nativeRetainedRootMass A T AC o X kappa l p U b tau
    0< m0 ∧(∀j,0< m j) ∧(∀j,0< kappas j) ∧
      totalMass m0 m=(OrbitSurface.area l.group (actualTrimmedAmbient l.group F b)).toReal ∧
      leafFraction m0 m=selectedNativeCapFraction A T AC o X kappa l p U b tau ∧
      ∀lambda:ℝ,0≤ lambda→
        literalRateCount m kappas ((1-selectedNativeCapFraction A T AC o X kappa l p U b tau)*lambda)≤ starPositiveCount m0 m kappas lambda ∧
        starPositiveCount m0 m kappas lambda≤ literalRateCount m kappas lambda:=by
  let E:=retainedSourceEdges A T AC o X kappa l p U (actualTrimmedAmbient l.group F b) b tau
  let W:Fin k→ℝ:=fun e=>nativeSideMass A T AC o X kappa l p (U e) (actualTrimmedAmbient l.group F b)
  let kap:Fin k→ℝ:=fun e=>conductance (H.length (kappa e)) (physicalTrimmingRadius (H.length (kappa e)) b)
  have hA:0<(OrbitSurface.area l.group (actualTrimmedAmbient l.group F b)).toReal:=by
    have hh:=source_native_trimmed_area_genus_lower A T AC o X kappa ho l hg b delta hb0 hsmall hbpi hlen hdelta
    have hgp:0<(g:ℝ):=by exact_mod_cast (show 0< g by omega)
    exact (mul_pos Real.pi_pos hgp).trans_le hh
  have hW:∀e∈E,0< W e:=by
    intro e he
    exact (Finset.mem_filter.mp he).2.1
  have hkap:∀e∈E,0< kap e:=by
    intro e _
    exact (div_pos (H.length_pos _) Real.pi_pos).trans_le
      (actual_trimming_conductance_error _ delta b (H.length_pos _) (hlen e) hdelta).1
  have hb:=selected_star_mass_and_positive_count
    (OrbitSurface.area l.group (actualTrimmedAmbient l.group F b)).toReal E W kap hA hW hkap hfrac
  exact hb

end WP.V5.Stage1.NativeRetainedStar
