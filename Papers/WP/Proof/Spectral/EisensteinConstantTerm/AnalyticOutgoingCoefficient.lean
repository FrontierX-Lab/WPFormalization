import Papers.WP.Proof.Spectral.Funnel.Energy.CuspPeriodMass
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticCuspResolventFamily
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ParametricOutgoingMode

/-! Read the outgoing constant-term coefficient from the true L² remainder
using one finite physical cusp band, giving its analytic dependence. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff MatrixGroups UpperHalfPlane ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.FunnelModes
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

/-- The band between logarithmic heights zero and one in the actual cusp. -/
def originalTraceBand (i : Fin C.count) (Y : ℝ) : Set (ActualPDE.Surface Γ) :=
  OrbitSurface.projection Γ '' ((fun z : ℍ => C.scaling i • z) ''
    (horoballStrip 1 Y ∩ {z : ℍ | z.im < Y*Real.exp 1}))

private theorem originalTraceBand_measurable (i : Fin C.count) (Y : ℝ)
    (hInj : InjOn (OrbitSurface.projection Γ)
      ((fun z : ℍ => C.scaling i • z) '' horoballStrip 1 Y)) :
    MeasurableSet (originalTraceBand Γ C i Y) := by
  let P : ℍ ≃ₜ ℍ := Homeomorph.smul (C.scaling i)
  have hT : MeasurableSet (horoballStrip 1 Y ∩ {z : ℍ | z.im < Y*Real.exp 1}) :=
    (measurableSet_horoballStrip _ _).inter (measurableSet_lt UpperHalfPlane.continuous_im.measurable measurable_const)
  have hP := P.measurableEmbedding.measurableSet_image.mpr hT
  exact hP.image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn
    (hInj.mono (Set.image_mono inter_subset_left))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem originalTraceBand_read (i : Fin C.count) {Y : ℝ} (hY : 0<Y)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => C.scaling i • z) '' horoballStrip 1 Y))
    (r t : ℝ) (hr : 0<r) (ht : t ∈ Ico (0:ℝ) 1) :
    Cusps.horocyclePoint Γ (C.scaling i) t ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩ ∈
      originalTraceBand Γ C i Y ↔ r<1 := by
  let z := Cusps.upperPoint t ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩
  have hZim : z.im = Y*Real.exp r := by change (_+_*Complex.I).im = _; simp only [Complex.add_im,
    Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add]
  have hZre : z.re = t := by simp [z,Cusps.upperPoint]
  have hZ : z ∈ horoballStrip 1 Y := by
    refine ⟨hZre.symm ▸ ht,?_⟩
    rw [hZim]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr hr) hY
  change OrbitSurface.projection Γ (C.scaling i • z) ∈ originalTraceBand Γ C i Y ↔ _
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,hEq⟩
    have hwz := hInj (mem_image_of_mem _ hw.1) (mem_image_of_mem _ hZ) hEq
    have he : w = z := (isometry_smul ℍ (C.scaling i)).injective hwz
    have hh := hw.2
    change w.im < Y*Real.exp 1 at hh
    rw [he,hZim] at hh
    by_contra! he
    exact (not_le_of_gt hh) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hY.le)
  · intro h
    refine ⟨C.scaling i • z,⟨z,⟨hZ,?_⟩,rfl⟩,rfl⟩
    change z.im < Y*Real.exp 1
    rw [hZim]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hY

private theorem exists_integral_band_CLM (B : Set (ActualPDE.Surface Γ)) (hB : MeasurableSet B)
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] :
    ∃ L : ActualOperator.H Γ →L[ℂ] ℂ, ∀ v : ActualOperator.H Γ,
      L v = ∫ x in B, v x ∂ActualPDE.surfaceArea Γ := by
  let I : ActualPDE.Surface Γ → ℂ := B.indicator (fun _ => 1)
  have hI : MemLp I 2 (ActualPDE.surfaceArea Γ) := (memLp_const 1).indicator hB
  refine ⟨innerSL ℂ (hI.toLp I),fun v => ?_⟩
  change inner ℂ (hI.toLp I) v = _
  rw [MeasureTheory.L2.inner_def,←integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [hI.coeFn_toLp] with x hx
  rw [hx,RCLike.inner_apply]
  by_cases he : x ∈ B <;> simp [I,he]

private def bandOutgoingDenominator (Y : ℝ) (s : ℂ) : ℂ := ((1-Complex.exp (-s))/s)/(Y : ℂ)

private theorem bandOutgoingDenominator_ne_zero {Y : ℝ} (hY : 0<Y) {s : ℂ} (hs : 0<s.re) :
    bandOutgoingDenominator Y s ≠ 0 := by
  have hS : s ≠ 0 := fun h => by simp [h] at hs
  have hE : 1-Complex.exp (-s) ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    simp only [norm_one,Complex.norm_exp,Complex.neg_re] at he
    exact (ne_of_lt (Real.exp_lt_one_iff.mpr (by linarith))).symm he
  exact div_ne_zero (div_ne_zero hE hS) (Complex.ofReal_ne_zero.mpr hY.ne')

private theorem bandOutgoingDenominator_analyticAt {Y : ℝ} (hY : 0<Y) {s : ℂ} (hs : 0<s.re) :
    AnalyticAt ℂ (bandOutgoingDenominator Y) s := by
  have hS : s ≠ 0 := fun h => by simp [h] at hs
  have hE : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-z)) s := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.exp_analytic (𝕂 := ℂ) (-s)).comp (f := fun z : ℂ => -z) analyticAt_id.neg
  exact ((analyticAt_const.sub hE).div analyticAt_id hS).div analyticAt_const (Complex.ofReal_ne_zero.mpr hY.ne')

private theorem integral_band_outgoing_exponent (s : ℂ) (hS : s ≠ 0) (Y : ℝ) (B : ℂ) :
    (∫ r : ℝ in Ioo (0:ℝ) 1, (Y*Real.exp r)⁻¹ • (B*Complex.exp ((1-s)*(r : ℂ)))) =
      bandOutgoingDenominator Y s*B := by
  have hEq (r : ℝ) : (Y*Real.exp r)⁻¹ • (B*Complex.exp ((1-s)*(r : ℂ))) =
      ((Y : ℂ)⁻¹*B)*Complex.exp (-s*(r : ℂ)) := by
    rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_exp,mul_inv_rev]
    have hE : Complex.exp ((1-s)*(r : ℂ)) = Complex.exp (r : ℂ)*Complex.exp (-s*(r : ℂ)) := by
      rw [←Complex.exp_add]
      congr 1
      ring
    rw [hE]
    have hC : Complex.exp (r:ℂ) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hC]
  simp_rw [hEq]
  rw [integral_const_mul,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have hd (r : ℝ) : HasDerivAt (fun t : ℝ => (-s)⁻¹*Complex.exp (-s*(t : ℂ)))
      (Complex.exp (-s*(r : ℂ))) r := by
    have h := (hasDerivAt_complex_exp_height (-s) r).const_mul ((-s)⁻¹)
    simpa only [←mul_assoc,inv_mul_cancel₀ (neg_ne_zero.mpr hS),one_mul] using h
  have hC : Continuous (fun r : ℝ => Complex.exp (-s*(r : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hC.intervalIntegrable _ _)]
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,mul_one,
    bandOutgoingDenominator,div_eq_mul_inv,inv_neg]
  ring

/-- Read the true outgoing coefficient from a fixed bounded linear band
observation and the exact nonzero normalization factor. -/
theorem actual_outgoing_coefficient_band_readout
    (u : ActualPDE.Surface Γ → ℂ) (i j : Fin C.count) (s : ℂ) (hs : 1/2<s.re)
    {Y T : ℝ} (hY : 0<Y) (hI : C.height i < Y) (hT : C.height j < T) (hYT : T+1≤Y)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hPDE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z))
    (hLp : MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ))
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => C.scaling i • z) '' horoballStrip 1 Y))
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] :
    let b := originalIncomingCuspWave Γ C j s T
    let w := u-b
    ∃ B : ℂ,
      (∀ r : ℝ, actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
        (if i=j then (Y : ℂ)^s else 0)*Complex.exp (s*(r : ℂ))+B*Complex.exp ((1-s)*(r : ℂ))) ∧
      (∫ x in originalTraceBand Γ C i Y, w x ∂ActualPDE.surfaceArea Γ) = bandOutgoingDenominator Y s*B := by
  dsimp only
  let P := C.scaling i
  let b := originalIncomingCuspWave Γ C j s T
  let w := u-b
  let S := originalTraceBand Γ C i Y
  let U := OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y)
  let g := S.indicator w
  have hS := originalTraceBand_measurable Γ C i Y hInj
  have hSU : S ⊆ U := Set.image_mono (Set.image_mono inter_subset_left)
  have huc := continuous_of_zeroExtendedLift_continuousOn Γ hu.continuousOn
  have hB := original_incoming_cusp_wave_smooth Γ C j s hT
  have hbc := continuous_of_zeroExtendedLift_continuousOn Γ hB.continuousOn
  have hgM := (huc.sub hbc).measurable.indicator hS
  have hgI := (hLp.integrable (by norm_num)).indicator hS
  have hF := actual_log_cusp_integral_of_integrable Γ g hgM hgI P Y hY hInj
  obtain ⟨B,hBmode⟩ := actual_normalized_incoming_constant_mode Γ C u i j s hs hT hY hI hYT hu hPDE hLp hInj
  refine ⟨B,hBmode,?_⟩
  have hM (r : ℝ) (hr : 0<r) :
      (∫ t in Ico (0:ℝ) 1, actualLogCuspPullback Γ w P Y hY (r,t)) = B*Complex.exp ((1-s)*(r : ℂ)) := by
    let I (f : ActualPDE.Surface Γ → ℂ) := ∫ t in (0:ℝ)..1, actualLogCuspPullback Γ f P Y hY (r,t)
    have hCoef (f : ActualPDE.Surface Γ → ℂ) : I f = actualRadialCoefficient (actualLogCuspPullback Γ f P Y hY) 0 r := by
      simp [I,actualRadialCoefficient,actualCircleCoefficient,circleMode]
    have hCoord : Continuous (fun t : ℝ => Cusps.horocyclePoint Γ P t
        ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩) := by
      apply (OrbitSurface.continuous_projection Γ).comp
      apply (isometry_smul ℍ P).continuous.comp
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      change Continuous (fun t : ℝ => (t : ℂ) + ((Y*Real.exp r : ℝ) : ℂ)*Complex.I)
      exact Complex.continuous_ofReal.add continuous_const
    have hEq (t : ℝ) : logarithmicCuspPoint Y hY (r,t) =
        Cusps.upperPoint t ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩ := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · simp [logarithmicCuspPoint,Cusps.upperPoint]
      · change Y*Real.exp r = ((t : ℂ)+((Y*Real.exp r : ℝ) : ℂ)*Complex.I).im
        simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
          Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add]
    have hC (f : ActualPDE.Surface Γ → ℂ) (hf : Continuous f) :
        Continuous (fun t : ℝ => actualLogCuspPullback Γ f P Y hY (r,t)) := by
      simp only [actualLogCuspPullback,hEq]
      exact hf.comp hCoord
    have hLin : I w = I u-I b := intervalIntegral.integral_sub
      ((hC u huc).intervalIntegrable _ _) ((hC b hbc).intervalIntegrable _ _)
    rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
    change I w = _
    rw [hLin,hCoef u,hCoef b,hBmode r,original_cutoff_deep_zero_mode Γ C i j s hT hY hI hYT r hr.le,
      add_sub_cancel_left]
  have hZ : (∫ x in U, g x ∂ActualPDE.surfaceArea Γ) = ∫ x in S, w x ∂ActualPDE.surfaceArea Γ := by
    rw [show g = S.indicator w from rfl,setIntegral_indicator hS,inter_eq_right.mpr hSU]
  rw [←hZ,←hF.2]
  have hSum (r : ℝ) (hr : r∈Ioi (0:ℝ)) :
      (∫ t in Ico (0:ℝ) 1, g (OrbitSurface.projection Γ (P • logarithmicCuspPoint Y hY (r,t)))) =
        if r<1 then B*Complex.exp ((1-s)*(r : ℂ)) else 0 := by
    have hX (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
        OrbitSurface.projection Γ (P • logarithmicCuspPoint Y hY (r,t)) ∈ S ↔ r<1 := by
      have hEq : logarithmicCuspPoint Y hY (r,t) =
          Cusps.upperPoint t ⟨Y*Real.exp r,mul_pos hY (Real.exp_pos _)⟩ := by
        apply UpperHalfPlane.ext
        apply Complex.ext
        · simp [logarithmicCuspPoint,Cusps.upperPoint]
        · change Y*Real.exp r = ((t : ℂ)+((Y*Real.exp r : ℝ) : ℂ)*Complex.I).im
          simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
            Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add]
      rw [hEq]
      exact originalTraceBand_read Γ C i hY hInj r t hr ht
    by_cases h : r<1
    · rw [ite_eq_left h,←hM r hr]
      exact setIntegral_congr_fun measurableSet_Ico fun t ht => indicator_of_mem ((hX t ht).mpr h) _
    · rw [ite_eq_right h]
      calc
        _ = ∫ _ : ℝ in Ico (0:ℝ) 1, (0 : ℂ) :=
          setIntegral_congr_fun measurableSet_Ico fun t ht => indicator_of_notMem (fun he => h ((hX t ht).mp he)) _
        _ = _ := by simp
  calc
    _ = ∫ r in Ioi (0:ℝ), (Iio (1:ℝ)).indicator
        (fun r : ℝ => (Y*Real.exp r)⁻¹ • (B*Complex.exp ((1-s)*(r : ℂ)))) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [hSum r hr]
      by_cases h : r<1 <;> simp [h]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio]
      exact integral_band_outgoing_exponent s (fun h => by norm_num [h] at hs) Y B

/-- The actual initial scattering entry has a holomorphic continuation to
all right-half-plane parameters in the true quotient resolvent set. Its
values are the coefficients of the actual incoming-normalized waves. -/
theorem exists_analytic_outgoing_scattering_entry
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (i j : Fin C.count)
    {Y T : ℝ} (hY : 0<Y) (hI : C.height i < Y) (hT : C.height j < T) (hYT : T+1≤Y)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => C.scaling i • z) '' horoballStrip 1 Y)) :
    ∃ M : ℂ → ℂ,
      (∀ s, 1/2<s.re → IsResolventAt (laplacian Γ hG) (s*(1-s)) → AnalyticAt ℂ M s) ∧
      (∀ s, 1<s.re → M s = scatteringMatrix Γ C E s i j) ∧
      ∀ s, 1/2<s.re → IsResolventAt (laplacian Γ hG) (s*(1-s)) →
        ∀ u : ActualPDE.Surface Γ → ℂ,
          ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet →
          (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z)) →
          MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ) →
          ∀ r : ℝ, actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
            (if i=j then (Y : ℂ)^s else 0)*Complex.exp (s*(r : ℂ)) +
              ((Y : ℂ)^(1-s)*M s)*Complex.exp ((1-s)*(r : ℂ)) := by
  have : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨hArea.lt_top⟩
  obtain ⟨W,hWA,hW⟩ := exists_analytic_actual_resolvent_remainder_family Γ C j hG hArea hT
  obtain ⟨L,hL⟩ := exists_integral_band_CLM Γ (originalTraceBand Γ C i Y)
    (originalTraceBand_measurable Γ C i Y hInj)
  let A := laplacian Γ hG
  let k (s : ℂ) := bandOutgoingDenominator Y s
  let M (s : ℂ) := (L (W s)/k s)/(Y : ℂ)^(1-s)
  have hPower (s : ℂ) : (Y : ℂ)^(1-s) = Complex.exp ((1-s)*(Real.log Y : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'),←Complex.ofReal_log hY.le,mul_comm]
  have hPowerNe (s : ℂ) : (Y : ℂ)^(1-s) ≠ 0 := by rw [hPower]; exact Complex.exp_ne_zero _
  have hRead (s : ℂ) (hs : 1/2<s.re) (hS : IsResolventAt A (s*(1-s)))
      (u : ActualPDE.Surface Γ → ℂ)
      (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
      (hP : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z))
      (hLp : MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ)) :
      ∀ r : ℝ, actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
        (if i=j then (Y : ℂ)^s else 0)*Complex.exp (s*(r : ℂ)) +
          ((Y : ℂ)^(1-s)*M s)*Complex.exp ((1-s)*(r : ℂ)) := by
    obtain ⟨B,hB,hBand⟩ := actual_outgoing_coefficient_band_readout Γ C u i j s hs hY hI hT hYT hu hP hLp hInj
    have hW' := hW s hS u hu hP hLp
    have hObs := hL (W s)
    rw [←hW'] at hObs
    have hB' : L (W s) = k s*B := by
      rw [←hW',hObs]
      apply (integral_congr_ae (ae_restrict_of_ae hLp.coeFn_toLp)).trans
      exact hBand
    have hK : k s ≠ 0 := bandOutgoingDenominator_ne_zero hY (by linarith)
    have hNorm : B = (Y : ℂ)^(1-s)*M s := by
      dsimp [M]
      rw [hB']
      field_simp [hK,hPowerNe s]
    intro r
    rw [hB r,hNorm]
  refine ⟨M,?_,?_,hRead⟩
  · intro s hs hS
    have hP : AnalyticAt ℂ (fun z : ℂ => (Y : ℂ)^(1-z)) s := by
      simp_rw [hPower,Complex.exp_eq_exp_ℂ]
      have hi : AnalyticAt ℂ (fun z : ℂ => (1-z)*(Real.log Y : ℂ)) s :=
        (analyticAt_const.sub analyticAt_id).mul analyticAt_const
      exact (NormedSpace.exp_analytic (𝕂 := ℂ) ((1-s)*(Real.log Y : ℂ))).comp
        (f := fun z : ℂ => (1-z)*(Real.log Y : ℂ)) hi
    exact (((L.analyticAt (W s)).comp (hWA s hS)).div
      (bandOutgoingDenominator_analyticAt hY (by linarith))
      (bandOutgoingDenominator_ne_zero hY (by linarith))).div hP (hPowerNe s)
  · intro s hs
    let y : {y : ℝ // 0<y} := ⟨Y,hY⟩
    have hIni := original_initial_eisenstein_smooth_eigenfunction Γ C E hE j s hs
    have hLp := initial_eisenstein_minus_incoming_memLp Γ C E hE hArea j s hs hT
    have h₀ := hRead s (by linarith) (initial_eisenstein_parameter_resolvent Γ hG s hs) (E j s) hIni.1
      hIni.2 hLp 0
    have hCoord (t : ℝ) : logarithmicCuspPoint Y hY (0,t) = Cusps.upperPoint t y := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · simp [logarithmicCuspPoint,Cusps.upperPoint]
      · simp only [logarithmicCuspPoint,Cusps.upperPoint,Real.exp_zero,mul_one,y]
        change Y = ((t : ℂ)+(Y : ℂ)*Complex.I).im
        simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
          Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add]
    have hAvg : actualRadialCoefficient (actualLogCuspPullback Γ (E j s) (C.scaling i) Y hY) 0 0 =
        ∫ t : ℝ in Icc (0:ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) t y) := by
      unfold actualRadialCoefficient actualCircleCoefficient
      simp only [circleMode,Int.cast_zero,Complex.ofReal_zero,zero_mul,mul_zero,Complex.exp_zero,map_one,one_mul,
        intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc]
      simp only [actualLogCuspPullback,hCoord,Cusps.horocyclePoint]
    rw [hAvg,initial_eisenstein_constant_term Γ C i j E hE s hs y] at h₀
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,y] at h₀
    have he := add_left_cancel h₀
    exact (mul_left_cancel₀ (hPowerNe s) he).symm

#print axioms actual_outgoing_coefficient_band_readout
#print axioms exists_analytic_outgoing_scattering_entry

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
