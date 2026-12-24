import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticOutgoingCoefficient
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingCuspGraph
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ZeroMeanAtlasSubspace
import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.CuspTailCover
import Papers.WP.Proof.Spectral.Funnel.Energy.CuspEmbeddedTailDecay
import Papers.WP.Proof.Spectral.OperatorFormCore.RealEigenspan

/-! The subtraction of both literal constant-mode waves leaves exact zero
means throughout each original physical cusp. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology ContDiff BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar WP.V5.Stage1.DenseCuspZero
open WP.V5.Stage1.CuspFourier

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem original_horocycle_slice_continuous
    (f : ActualPDE.Surface Γ → ℂ) (hf : Continuous f) (i : Fin C.count)
    (y : ℝ) (hy : 0<y) : Continuous (fun t => Cusps.pullback C f i t y) := by
  simp only [Cusps.pullback,dite_eq_left hy]
  apply hf.comp
  apply (OrbitSurface.continuous_projection Γ).comp
  apply (isometry_smul ℍ (C.scaling i)).continuous.comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  exact Complex.continuous_ofReal.add continuous_const

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem original_horocycle_integral_eq_log_mode
    (f : ActualPDE.Surface Γ → ℂ) (i : Fin C.count) {Y : ℝ} (hY : 0<Y) (r : ℝ) :
    (∫ t, Cusps.pullback C f i t (Y*Real.exp r) ∂Cusps.horocycleMeasure) =
      actualRadialCoefficient (actualLogCuspPullback Γ f (C.scaling i) Y hY) 0 r := by
  have hpos : 0<Y*Real.exp r := mul_pos hY (Real.exp_pos _)
  simp only [Cusps.horocycleMeasure,Cusps.pullback,dite_eq_left hpos,actualRadialCoefficient,
    actualCircleCoefficient,circleMode,Int.cast_zero,mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,
    map_one,one_mul,intervalIntegral.integral_of_le zero_le_one]
  rw [restrict_Ioc_eq_restrict_Icc]
  congr 1
  funext t
  unfold actualLogCuspPullback Cusps.horocyclePoint
  have hPt : Cusps.upperPoint t ⟨Y*Real.exp r,hpos⟩ = logarithmicCuspPoint Y hY (r,t) := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · simp [logarithmicCuspPoint,Cusps.upperPoint]
    · simp [logarithmicCuspPoint,Cusps.upperPoint,←Complex.ofReal_exp]
  simp [hPt]

/-- The native wave with its incoming and outgoing zeroth modes removed
has literal zero angular mean on every native deep tail. -/
theorem original_right_wave_subtract_modes_hasZeroTailMeans
    (u : ActualPDE.Surface Γ → ℂ) (hu : Continuous u) (j : Fin C.count) (s : ℂ)
    {T Y : ℝ} (hY : 0<Y) (hI : ∀ i, C.height i<Y) (hT : ∀ i, C.height i<T)
    (hYT : T+1≤Y) (β : Fin C.count → ℂ)
    (hMode : ∀ i r, actualRadialCoefficient
      (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
        (if i=j then (Y : ℂ)^s else 0)*Complex.exp (s*(r : ℂ)) +
          ((Y : ℂ)^(1-s)*β i)*Complex.exp ((1-s)*(r : ℂ))) :
    HasZeroTailMeans C Y⁻¹ (u-originalIncomingCuspWave Γ C j s T-
      ∑ i, β i • originalIncomingCuspWave Γ C i (1-s) T) := by
  classical
  let b := originalIncomingCuspWave Γ C j s T
  let c (i : Fin C.count) := originalIncomingCuspWave Γ C i (1-s) T
  let w := u-b-∑ i,β i • c i
  have hb : Continuous b := continuous_of_zeroExtendedLift_continuousOn Γ
    (original_incoming_cusp_wave_smooth Γ C j s (hT j)).continuousOn
  have hc (i : Fin C.count) : Continuous (c i) := continuous_of_zeroExtendedLift_continuousOn Γ
    (original_incoming_cusp_wave_smooth Γ C i (1-s) (hT i)).continuousOn
  have hSum : Continuous (∑ i, β i • c i) := by
    rw [show (∑ i, β i • c i) = (fun q => ∑ i,(β i • c i) q) by ext q; exact Finset.sum_apply q _ _]
    exact continuous_finsetSum Finset.univ fun i _ => (hc i).const_smul (β i)
  have hw : Continuous w := (hu.sub hb).sub hSum
  intro i
  rw [inv_inv]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with y hy
  have hpos : 0<y := hY.trans_le hy
  let r := Real.log (y/Y)
  have hr : 0≤r := Real.log_nonneg (le_div_iff₀ hY |>.mpr (by simpa using hy))
  have hReal : Y*Real.exp r=y := by
    rw [Real.exp_log (div_pos hpos hY),mul_div_cancel₀ _ hY.ne']
  let pull (v : ActualPDE.Surface Γ → ℂ) (t : ℝ) := Cusps.pullback C v i t y
  have hInt (v : ActualPDE.Surface Γ → ℂ) (hv : Continuous v) :
      Integrable (pull v) Cusps.horocycleMeasure :=
    (original_horocycle_slice_continuous Γ C v hv i y hpos).continuousOn.integrableOn_Icc
  refine ⟨hInt w hw,?_⟩
  have hPull : pull w = pull u-pull b-∑ k,β k • pull (c k) := by
    funext t
    simp [pull,Cusps.pullback,dite_eq_left hpos,w,Finset.sum_apply,b,c]
  change (∫ t,pull w t ∂Cusps.horocycleMeasure)=0
  rw [hPull,MeasureTheory.integral_sub' ((hInt u hu).sub (hInt b hb))
      (integrable_finsetSum' Finset.univ fun k _ => (hInt (c k) (hc k)).smul (β k)),
    MeasureTheory.integral_sub' (hInt u hu) (hInt b hb)]
  have hIntegralSum : (∫ t,(∑ k,β k • pull (c k)) t ∂Cusps.horocycleMeasure) =
      ∑ k,∫ t,(β k • pull (c k)) t ∂Cusps.horocycleMeasure := by
    simpa only [←Finset.sum_apply] using
      (MeasureTheory.integral_finsetSum Finset.univ
        (f := fun k => β k • pull (c k)) (fun k _ => (hInt (c k) (hc k)).smul (β k)))
  rw [hIntegralSum]
  have hSmul (k : Fin C.count) : (∫ t,(β k • pull (c k)) t ∂Cusps.horocycleMeasure) =
      β k*(∫ t,pull (c k) t ∂Cusps.horocycleMeasure) := by
    simpa only [Pi.smul_apply,smul_eq_mul] using
      (integral_smul (μ := Cusps.horocycleMeasure) (β k) (pull (c k)))
  simp only [hSmul]
  have hEq (v : ActualPDE.Surface Γ → ℂ) :
      (∫ t,pull v t ∂Cusps.horocycleMeasure) =
        actualRadialCoefficient (actualLogCuspPullback Γ v (C.scaling i) Y hY) 0 r := by
    rw [←original_horocycle_integral_eq_log_mode Γ C v i hY r,hReal]
  simp only [hEq,hMode i r,b,c]
  simp only [original_cutoff_deep_zero_mode Γ C i _ _ (hT _) hY (hI i) hYT r hr]
  simp only [ite_mul,zero_mul,mul_ite]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    ring
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- An actual right resolvent has no continuum mean after subtracting its
single outgoing mode on each exact period-one cusp. -/
theorem original_right_outgoing_modes_subtracted_hasZeroTailMeans
    (u : ActualPDE.Surface Γ → ℂ) (hu : Continuous u) (s : ℂ)
    {T Y : ℝ} (hY : 0<Y) (hI : ∀ i, C.height i<Y) (hT : ∀ i, C.height i<T)
    (hYT : T+1≤Y) (β : Fin C.count → ℂ)
    (hMode : ∀ i r, 0 < r → actualRadialCoefficient
      (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
        β i*((Y : ℂ)^(1-s)*Complex.exp ((1-s)*(r : ℂ)))) :
    HasZeroTailMeans C Y⁻¹ (u-∑ i, β i • originalIncomingCuspWave Γ C i (1-s) T) := by
  classical
  let c (i : Fin C.count) := originalIncomingCuspWave Γ C i (1-s) T
  let w := u-∑ i,β i • c i
  have hc (i : Fin C.count) : Continuous (c i) := continuous_of_zeroExtendedLift_continuousOn Γ
    (original_incoming_cusp_wave_smooth Γ C i (1-s) (hT i)).continuousOn
  have hSum : Continuous (∑ i, β i • c i) := by
    rw [show (∑ i, β i • c i) = (fun q => ∑ i,(β i • c i) q) by ext q; exact Finset.sum_apply q _ _]
    exact continuous_finsetSum Finset.univ fun i _ => (hc i).const_smul (β i)
  have hw : Continuous w := hu.sub hSum
  intro i
  rw [inv_inv,←restrict_Ioi_eq_restrict_Ici]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  have hpos : 0<y := hY.trans hy
  let r := Real.log (y/Y)
  have hr : 0<r := Real.log_pos ((lt_div_iff₀ hY).mpr (by simpa using hy))
  have hReal : Y*Real.exp r=y := by
    rw [Real.exp_log (div_pos hpos hY),mul_div_cancel₀ _ hY.ne']
  let pull (v : ActualPDE.Surface Γ → ℂ) (t : ℝ) := Cusps.pullback C v i t y
  have hInt (v : ActualPDE.Surface Γ → ℂ) (hv : Continuous v) :
      Integrable (pull v) Cusps.horocycleMeasure :=
    (original_horocycle_slice_continuous Γ C v hv i y hpos).continuousOn.integrableOn_Icc
  refine ⟨hInt w hw,?_⟩
  have hPull : pull w = pull u-∑ k,β k • pull (c k) := by
    funext t
    simp [pull,Cusps.pullback,dite_eq_left hpos,w,Finset.sum_apply]
  change (∫ t,pull w t ∂Cusps.horocycleMeasure)=0
  rw [hPull,MeasureTheory.integral_sub' (hInt u hu)
      (integrable_finsetSum' Finset.univ fun k _ => (hInt (c k) (hc k)).smul (β k))]
  have hIntegralSum : (∫ t,(∑ k,β k • pull (c k)) t ∂Cusps.horocycleMeasure) =
      ∑ k,∫ t,(β k • pull (c k)) t ∂Cusps.horocycleMeasure := by
    simpa only [←Finset.sum_apply] using
      (MeasureTheory.integral_finsetSum Finset.univ
        (f := fun k => β k • pull (c k)) (fun k _ => (hInt (c k) (hc k)).smul (β k)))
  rw [hIntegralSum]
  have hSmul (k : Fin C.count) : (∫ t,(β k • pull (c k)) t ∂Cusps.horocycleMeasure) =
      β k*(∫ t,pull (c k) t ∂Cusps.horocycleMeasure) := by
    simpa only [Pi.smul_apply,smul_eq_mul] using
      (integral_smul (μ := Cusps.horocycleMeasure) (β k) (pull (c k)))
  have hEq (v : ActualPDE.Surface Γ → ℂ) :
      (∫ t,pull v t ∂Cusps.horocycleMeasure) =
        actualRadialCoefficient (actualLogCuspPullback Γ v (C.scaling i) Y hY) 0 r := by
    rw [←original_horocycle_integral_eq_log_mode Γ C v i hY r,hReal]
  simp only [hSmul,hEq,hMode i r hr,c]
  simp only [original_cutoff_deep_zero_mode Γ C i _ _ (hT _) hY (hI i) hYT r hr.le]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true,sub_self]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

#print axioms original_right_wave_subtract_modes_hasZeroTailMeans

/-- Every at-threshold or embedded actual eigensection has zero angular
means in the original cusp atlas at every positive height. -/
theorem original_embedded_eigensection_hasZeroTailMeans
    (β : ℝ) (hβ : 1/4 ≤ β) (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsEigenSection Γ β u) (a : ℝ) (ha : 0 < a) :
    HasZeroTailMeans C a⁻¹ u := by
  intro j
  have hC := actual_complex_surface_continuous Γ u (hu.1.1.of_le (by simp))
  have hFrame := atlas_generator_signed_frame Γ C j
  have hInj := Cusps.cusp_atlas_projection_injOn_raised_strip Γ C j (C.height j) le_rfl
  have hZero := actual_log_cusp_zero_mode_eq_zero Γ u (C.scaling j) (C.height j) (C.height_pos j)
    (C.generator j) hFrame β hβ (isC2EigenSection_of_smooth Γ hu) hInj
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with y hy
  have hy' : (a⁻¹)⁻¹ ≤ y := hy
  have hY : 0 < y := ha.trans_le (by simpa only [inv_inv] using hy')
  refine ⟨?_,?_⟩
  · exact (original_horocycle_slice_continuous Γ C u hC j y hY).continuousOn.integrableOn_compact
      isCompact_Icc
  · let r := Real.log (y / C.height j)
    have hR : C.height j * Real.exp r = y := by
      rw [Real.exp_log (div_pos hY (C.height_pos j)),mul_div_cancel₀ _ (C.height_pos j).ne']
    rw [← hR, original_horocycle_integral_eq_log_mode Γ C u j (C.height_pos j) r,hZero]
    rfl

open ActualOperator PartialSpectral WP.V5.Spectral.OperatorFormCore

/-- The complete actual eigenspan above the threshold lies in the literal
closed zero-mean cusp subspace. It includes arbitrary linear combinations
of all the original embedded eigenspaces. -/
theorem original_embedded_eigenspan_le_zero_mean
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (S : Set ℝ)
    (hS : S ⊆ Ici (1/4 : ℝ)) (a : ℝ) (ha : 1/(2*Real.sinh (1/4)) < a) :
    realEigenspan (laplacian Γ hG) S ≤
      (originalZeroMeanAtlasSubspace Γ C hArea a ha).comap (laplacian Γ hG).domain.subtype := by
  let A := laplacian Γ hG
  have hAPos : 0 < a := (by positivity : 0 < 1/(2*Real.sinh (1/4))).trans ha
  have ha' : 1/(2*Real.sinh (1/4)) < (a⁻¹)⁻¹ := by simpa only [inv_inv] using ha
  apply iSup_le
  intro β v hv
  have hV : A v = (β.val : ℂ) • (v : ActualOperator.H Γ) := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
  have hm : (v : ActualOperator.H Γ) ∈ eigenspace A β.val :=
    (WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff A β.val _).mpr ⟨v.property,hV⟩
  have hP : (v : ActualOperator.H Γ) ∈ ActualPDE.eigenL2Vectors Γ β.val :=
    (eigenspace_carrier_eq_pde Γ hG β.val) ▸ hm
  obtain ⟨u,hu,huV⟩ := hP
  change (v : ActualOperator.H Γ) ∈ originalZeroMeanAtlasSubspace Γ C hArea a ha
  rw [← huV]
  have h := (mem_original_zero_mean_atlas_subspace_iff Γ C hArea a⁻¹ ha' u hu.1.2).mpr
    (original_embedded_eigensection_hasZeroTailMeans Γ C β.val (hS β.property) u hu a hAPos)
  simpa only [inv_inv] using h

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
