import Papers.WP.Proof.Spectral.Supercritical.ActualMaskMass.FiniteMeasure
import Papers.WP.Proof.Spectral.Supercritical.ActualCoreVariance.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.ActualMaskMass
open WP.V5.Stage1.ActualCoreVariance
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
local instance maskMassDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance maskMassFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)




/-- EXACT actual physical mask mass = full old masked core-mean mass plus
ALL actual centered variances. The same L2 class is used only inside integrals. -/
theorem original_masked_mass_decomposition
    (C0 : CutComponentRealization A T o X kappa ho)
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(C0.piece c).point '' intrinsicInterior (C0.piece c).model)
    (b : ℝ) (hb : ∀a∈F,Classes.length l.group a<b)
    (u : OrbitSurface l.group→ℂ) (hu : MemLp u 2 (OrbitSurface.area l.group)) :
    (∫⁻x in actualTrimmedAmbient l.group F b,ENNReal.ofReal (‖u x‖^2)∂OrbitSurface.area l.group)=
      ENNReal.ofReal (∑c : Fin (T.cut o).components,
        (nativeMaskedMeasure A T AC o X kappa l p b c).real univ*
          ‖ambientCoreMeanMap A T AC o X kappa l p hp b (hu.toLp u) c‖^2)+
      ∑c : Fin (T.cut o).components,∫⁻q,ENNReal.ofReal
        (‖u (closedPieceAmbientMap l.group F (p c) q)-
          ambientCoreMeanMap A T AC o X kappa l p hp b (hu.toLp u) c‖^2)
          ∂nativeMaskedMeasure A T AC o X kappa l p b c := by
  have hlocal (c : Fin (T.cut o).components) :
      (∫⁻q,ENNReal.ofReal (‖u (closedPieceAmbientMap l.group F (p c) q)‖^2)
        ∂nativeMaskedMeasure A T AC o X kappa l p b c)=
      ENNReal.ofReal ((nativeMaskedMeasure A T AC o X kappa l p b c).real univ*
        ‖ambientCoreMeanMap A T AC o X kappa l p hp b (hu.toLp u) c‖^2)+
      ∫⁻q,ENNReal.ofReal (‖u (closedPieceAmbientMap l.group F (p c) q)-
        ambientCoreMeanMap A T AC o X kappa l p hp b (hu.toLp u) c‖^2)
        ∂nativeMaskedMeasure A T AC o X kappa l p b c := by
    let :=nativeMaskedMeasure_finite A T AC o X kappa l p hp b c
    have hU : MemLp (u ∘ closedPieceAmbientMap l.group F (p c)) 2
        (nativeMaskedMeasure A T AC o X kappa l p b c) :=
      (actual_closed_cut_memLp l.group F (p c) (hp c) hu).mono_measure Measure.restrict_le_self
    have hm : ambientCoreMeanMap A T AC o X kappa l p hp b (hu.toLp u) c=
        (⨍q,u (closedPieceAmbientMap l.group F (p c) q)∂nativeMaskedMeasure A T AC o X kappa l p b c) :=
      (ambient_core_mean_eq_trimmed_average A T AC o X kappa l p hp b c u hu).trans
        (trimmed_average_eq_original_mask l.group F (p c) b (u ∘ closedPieceAmbientMap l.group F (p c)))
    have hh:=complex_mean_square_decomposition_nn (nativeMaskedMeasure A T AC o X kappa l p b c)
      (u ∘ closedPieceAmbientMap l.group F (p c)) hU
    simpa only [Function.comp_apply,←hm] using hh
  have hpartition :
      (∑c : Fin (T.cut o).components,∫⁻q,ENNReal.ofReal (‖u (closedPieceAmbientMap l.group F (p c) q)‖^2)
        ∂nativeMaskedMeasure A T AC o X kappa l p b c)=
      ∫⁻x in actualTrimmedAmbient l.group F b,ENNReal.ofReal (‖u x‖^2)∂OrbitSurface.area l.group := by
    calc
      _=∑c : Fin (T.cut o).components,∫⁻q,ENNReal.ofReal
          (‖(hu.toLp u) (closedPieceAmbientMap l.group F (p c) q)‖^2)
          ∂nativeMaskedMeasure A T AC o X kappa l p b c := by
        apply Finset.sum_congr rfl
        intro c _
        apply lintegral_congr_ae
        filter_upwards [(nativeMaskedPullback_quasiMeasurePreserving A T AC o X kappa l p hp b c).ae
          hu.coeFn_toLp] with q hq
        rw [hq]
      _=∫⁻x in actualTrimmedAmbient l.group F b,ENNReal.ofReal (‖(hu.toLp u) x‖^2)∂OrbitSurface.area l.group :=
        original_native_masked_lintegral_partition A T AC o X kappa ho l C0 p hp hY b hb _
          ((Lp.stronglyMeasurable (hu.toLp u)).measurable.norm.pow_const 2).ennreal_ofReal
      _=_ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hu.coeFn_toLp] with q hq
        rw [hq]
  rw [←hpartition]
  rw [Finset.sum_congr rfl (fun c _=>hlocal c),Finset.sum_add_distrib]
  rw [ENNReal.ofReal_sum_of_nonneg (fun c _=>mul_nonneg measureReal_nonneg (sq_nonneg _))]

/-- The actual mask contributes at most SAME physical core mean mass plus
(4/gamma) times SAME closedGraph energy. No L2 mass bound is a given field. -/
theorem actual_mask_mass_le_core_means_energy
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
    (∫⁻x in actualTrimmedAmbient l.group F b,ENNReal.ofReal (‖u x‖^2)∂OrbitSurface.area l.group)≤
      ENNReal.ofReal (∑c : Fin (T.cut o).components,
        (nativeMaskedMeasure A T AC o X kappa l p b c).real univ*
          ‖ambientCoreMeanMap A T AC o X kappa l p hp b (hu.2.toLp u) c‖^2)+
      ENNReal.ofReal (4/gamma)*WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hu.2.toLp u) := by
  have hF : ∀a∈F,Classes.length l.group a<b := by
    intro a ha
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hd
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (kappa i)))<b
    rw [primitiveEquiv_length,A.length_eq]
    exact hb i
  rw [original_masked_mass_decomposition A T AC o X kappa ho l C0 p hp hY b hF u hu.2]
  exact add_le_add_right (global_original_masked_variance_bound A T AC o X kappa ho l
    C0 p hp hY b hb hsmall hG gamma hgamma hgap u hu hE) _

end WP.V5.Stage1.ActualMaskMass
