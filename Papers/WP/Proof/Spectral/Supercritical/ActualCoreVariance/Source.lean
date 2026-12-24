import Papers.WP.Proof.Spectral.Supercritical.ActualCoreVariance.Local
import Papers.WP.Proof.Spectral.Supercritical.TrimmedGradientPartition.Source
import Papers.WP.Proof.Spectral.Supercritical.ActualCoreVariance.MeanSquare

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.ActualCoreVariance
open WP.V5.Stage1.ActualNativeCoreTrace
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
local instance globalCoreVarianceDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance globalCoreVarianceFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)




/-- ALL actual caller centered variances are bounded by SAME ambient
closedGraph energy. The operator gap remains the ORIGINAL geometric premise,
not a supplied variance estimate or random-event field. -/
theorem global_original_masked_variance_bound
    (C0 : CutComponentRealization A T o X kappa ho)
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(C0.piece c).point '' intrinsicInterior (C0.piece c).model)
    (b : ℝ) (hb : ∀i,H.length (kappa i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (gamma : ℝ) (hgamma : 0<gamma)
    (hgap : ∀c,originalNeumannVarianceGap (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
      (pieceDomain_interior_nonempty l.group F (p c) (hp c)) gamma)
    (u : OrbitSurface l.group→ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable l.group u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u)<⊤) :
    (∑c : Fin (T.cut o).components,∫⁻q,ENNReal.ofReal
      (‖u (closedPieceAmbientMap l.group F (p c) q)-
        ambientCoreMeanMap A T AC o X kappa l p hp b (hu.2.toLp u) c‖^2)
        ∂nativeMaskedMeasure A T AC o X kappa l p b c)≤
      ENNReal.ofReal (4/gamma)*WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u) := by
  have hF : ∀a∈F,Classes.length l.group a<b := by
    intro a ha
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hd
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (kappa i)))<b
    rw [primitiveEquiv_length,A.length_eq]
    exact hb i
  have hlocal (c : Fin (T.cut o).components) :
      (∫⁻q,ENNReal.ofReal (‖u (closedPieceAmbientMap l.group F (p c) q)-
        ambientCoreMeanMap A T AC o X kappa l p hp b (hu.2.toLp u) c‖^2)
        ∂nativeMaskedMeasure A T AC o X kappa l p b c)≤
      ENNReal.ofReal (4/gamma)*domainGradientEnergy (pieceGroup l.group F (p c))
        (actualTrimmedPieceDomain l.group F (p c) b)
        (fun t=>fderiv ℝ (planeLift l.group u) t (1,0))
        (fun t=>fderiv ℝ (planeLift l.group u) t (0,1)) := by
    have hh:=actual_original_masked_variance_bound l.group F
      (PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l (physicalCut A X kappa)
        (physicalCut_simple A T AC o X kappa ho))
      (PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l (physicalCut A X kappa)
        (physicalCut_disjoint A T AC o X kappa ho))
      (p c) (hp c) (source_lift_finite_area (B).surface hc l) b hF hsmall hG gamma hgamma (hgap c) u hu hE
    dsimp only at hh
    have hmean : ambientCoreMeanMap A T AC o X kappa l p hp b (hu.2.toLp u) c=
        (⨍q,u (closedPieceAmbientMap l.group F (p c) q)∂nativeMaskedMeasure A T AC o X kappa l p b c) :=
      (ambient_core_mean_eq_trimmed_average A T AC o X kappa l p hp b c u hu.2).trans
        (trimmed_average_eq_original_mask l.group F (p c) b (u ∘ closedPieceAmbientMap l.group F (p c)))
    rw [hmean]
    exact hh
  calc
    _≤∑c : Fin (T.cut o).components,ENNReal.ofReal (4/gamma)*
      domainGradientEnergy (pieceGroup l.group F (p c)) (actualTrimmedPieceDomain l.group F (p c) b)
        (fun t=>fderiv ℝ (planeLift l.group u) t (1,0))
        (fun t=>fderiv ℝ (planeLift l.group u) t (0,1)) := Finset.sum_le_sum (fun c _=>hlocal c)
    _≤_ := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_right
      exact TrimmedGradientPartition.original_sum_trimmed_gradient_energy_le_closed A T AC o X kappa ho l
        C0 p hp hY b hF hG u hu

end WP.V5.Stage1.ActualCoreVariance
