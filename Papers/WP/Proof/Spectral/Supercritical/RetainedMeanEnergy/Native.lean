import Papers.WP.Proof.Spectral.Supercritical.RetainedMeanEnergy.Energy
import Papers.WP.Proof.Spectral.Supercritical.ActualRetainedMeanMass.Native

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.RetainedMeanEnergy
open WP.RandomGeometry WP.Critical WP.V5.Stage1.ActualRetainedMeanMass WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Spectral.SupercriticalStar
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
local instance retainedMeanEnergyDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance retainedMeanEnergyFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)




/-- The existing REAL star energy splits into the exact complex energy,
with no factor or orientation normalization change. -/
theorem complex_star_energy {r : ℕ} (kap : Fin r → ℝ) (a : Option (Fin r) → ℂ) :
    starEnergy kap (fun v=>(a v).re)+starEnergy kap (fun v=>(a v).im)=
      ∑j,kap j*‖a (some j)-a none‖^2 := by
  simp only [starEnergy,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,←sq,mul_add,Finset.sum_add_distrib]

/-- Source-facing retained-star energy for the actual L2-to-J map and
the SAME full physical conductances. The two genuine analytic estimates
remain explicit PARTIAL premises; no desired J-energy bound is a field. -/
theorem actual_retained_mean_energy_bound
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (side : Fin k → Finset (Fin (T.cut o).components)) (root : Fin (T.cut o).components)
    (b delta tau T0 E0 : ℝ) (hdelta : delta≤b/4) (hlen : ∀e,H.length (kappa e)≤delta)
    (htau : 0<tau) (hT : 0≤T0) (hE : 0≤E0)
    (u : Lp ℂ 2 (OrbitSurface.area l.group)) :
    let E:=retainedSourceEdges A T AC o X kappa l p side (actualTrimmedAmbient l.group F b) b tau
    let J:=ambientOrderedRetainedMeanMap A T AC o X kappa l p hp b tau side root
    let m:=nativeRetainedLeafMass A T AC o X kappa l p side b tau
    let kap:=nativeRetainedConductance A T AC o X kappa l p side b tau
    ∀ pp qq : Fin E.card → ℂ,
      (∑j,kap j*‖pp j-qq j‖^2)≤E0 →
      (∑j,m j*(‖pp j-J u none‖^2+‖qq j-J u (some j)‖^2))≤T0*E0 →
      starEnergy kap (fun v=>(J u v).re)+starEnergy kap (fun v=>(J u v).im)≤
        (1+Real.sqrt (2*tau*T0))^2*E0 := by
  dsimp only
  let E:=retainedSourceEdges A T AC o X kappa l p side (actualTrimmedAmbient l.group F b) b tau
  let kap:=nativeRetainedConductance A T AC o X kappa l p side b tau
  let m:=nativeRetainedLeafMass A T AC o X kappa l p side b tau
  let J:=ambientOrderedRetainedMeanMap A T AC o X kappa l p hp b tau side root
  have hk (j : Fin E.card) : 0≤kap j := by
    let e:=selectedEdge E j
    change 0≤conductance (H.length (kappa e)) (physicalTrimmingRadius (H.length (kappa e)) b)
    exact (div_pos (H.length_pos _) Real.pi_pos).le.trans
      (actual_trimming_conductance_error _ delta b (H.length_pos _) (hlen e) hdelta).1
  have hr (j : Fin E.card) : kap j≤tau*m j := by
    have hh:=(Finset.mem_filter.mp (selectedEdge_mem E j)).2
    change 0 < m j ∧kap j/m j≤tau at hh
    exact (div_le_iff₀ hh.1).mp hh.2
  intro pp qq hcollar htrace
  rw [complex_star_energy]
  exact retained_mean_energy_bound kap m hk tau T0 E0 htau.le hT hE hr
    (J u none) (fun j=>J u (some j)) pp qq hcollar htrace

end WP.V5.Stage1.RetainedMeanEnergy
