import Papers.WP.Proof.Spectral.Supercritical.TrimmedGradientPartition.Density
import Papers.WP.Proof.Spectral.Supercritical.ActualCoreMeanPartition.Partition

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.TrimmedGradientPartition
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.ActualCoreMeanPartition WP.V5.Task2.CriticalMoving WP.RandomGeometry WP.Critical WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.OriginalNativeMassPartition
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
local instance trimmedEnergyPartitionDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance trimmedEnergyPartitionFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)




/-- The EXACT sum over ANY original same-image caller family is the
ambient gradient density restricted to the SAME physical trimming mask. -/
theorem original_trimmed_gradient_energy_partition
    (C0 : CutComponentRealization A T o X kappa ho)
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(C0.piece c).point '' intrinsicInterior (C0.piece c).model)
    (b : ℝ) (hb : ∀a∈F,Classes.length l.group a<b)
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u) :
    (∑c : Fin (T.cut o).components,
      domainGradientEnergy (pieceGroup l.group F (p c)) (actualTrimmedPieceDomain l.group F (p c) b)
        (fun t=>fderiv ℝ (planeLift l.group u) t (1,0))
        (fun t=>fderiv ℝ (planeLift l.group u) t (0,1)))=
      ∫⁻q in actualTrimmedAmbient l.group F b,
        ENNReal.ofReal (complexSurfaceGradientDensity l.group u (hu.1.of_le (by simp)) q)
        ∂OrbitSurface.area l.group := by
  rw [Finset.sum_congr rfl (fun c _=>actual_trimmed_gradient_energy_eq_original_mask
    l.group F (p c) b u (hu.1.of_le (by simp)))]
  exact original_native_masked_lintegral_partition A T AC o X kappa ho l C0 p hp hY b hb _
    (continuous_complexSurfaceGradientDensity l.group u (hu.1.of_le (by simp))).measurable.ennreal_ofReal

/-- There is NO number-of-components loss: all actual trimmed energies
sum to at most the SAME ambient closed-differential-graph energy. -/
theorem original_sum_trimmed_gradient_energy_le_closed
    (C0 : CutComponentRealization A T o X kappa ho)
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(C0.piece c).point '' intrinsicInterior (C0.piece c).model)
    (b : ℝ) (hb : ∀a∈F,Classes.length l.group a<b)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u) :
    (∑c : Fin (T.cut o).components,
      domainGradientEnergy (pieceGroup l.group F (p c)) (actualTrimmedPieceDomain l.group F (p c) b)
        (fun t=>fderiv ℝ (planeLift l.group u) t (1,0))
        (fun t=>fderiv ℝ (planeLift l.group u) t (0,1)))≤
      WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u) := by
  rw [original_trimmed_gradient_energy_partition A T AC o X kappa ho l C0 p hp hY b hb u hu,
    actual_smooth_closed_energy_eq_surface_integral l.group hG u hu]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end WP.V5.Stage1.TrimmedGradientPartition
