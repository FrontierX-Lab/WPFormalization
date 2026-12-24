import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ParametricOutgoingMode
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingCuspGraph

/-! A square-integrable eigenfunction at a real subquarter energy has
only the outgoing power in its physical constant mode, at all heights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory
open scoped Topology ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.EisensteinResidualClassical

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

theorem actual_l2_outgoing_physical_constant_mode
    (u : ActualPDE.Surface Γ → ℂ) (i : Fin C.count) (s : ℂ) (hs : 1 / 2 < s.re)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hPDE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
      s * (1 - s) * u (OrbitSurface.projection Γ z))
    (hLp : MemLp u 2 (ActualPDE.surfaceArea Γ)) :
    ∃ B : ℂ, ∀ y : {y : ℝ // 0 < y},
      (∫ t in Icc (0 : ℝ) 1, u (Cusps.horocyclePoint Γ (C.scaling i) t y)) =
        B * (y.val : ℂ) ^ (1 - s) := by
  let P := C.scaling i
  let Y := C.height i
  have hY : 0 < Y := C.height_pos i
  let f := actualLogCuspPullback Γ u P Y hY
  have hc : Continuous u := continuous_of_zeroExtendedLift_continuousOn Γ hu.continuousOn
  have hLog : Continuous (logarithmicCuspPoint Y hY) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_snd.prodMk (continuous_const.mul (Real.continuous_exp.comp continuous_fst)))
  have hf : Continuous f := hc.comp ((OrbitSurface.continuous_projection Γ).comp
    ((isometry_smul ℍ P).continuous.comp hLog))
  obtain ⟨A, B, hMode⟩ := actual_complex_cusp_constant_mode_two_waves Γ C u i Y hY s
    (fun he => (not_lt_of_ge (by rw [he]; norm_num)) hs) (hu.of_le (by simp)) hPDE
  have hMass := actual_log_cusp_square_mass_of_continuous Γ u hc hLp P Y hY
    (original_atlas_strip_injOn Γ C i le_rfl)
  let v (r : ℝ) := cuspModeWeight Y r • actualRadialCoefficient f 0 r
  have hv : Continuous v :=
    (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).smul
      (continuous_actualCoefficientIntegral f hf 0)
  have hBound (r : ℝ) :
      ‖v r‖ ^ 2 ≤ (Y * Real.exp r)⁻¹ * ∫ t in Ico (0 : ℝ) 1, ‖f (r, t)‖ ^ 2 := by
    have hSum := (actualCircleCoefficients_parseval (fun t => f (r, t))
      (hf.comp (continuous_const.prodMk continuous_id))).mul_left ((Y * Real.exp r)⁻¹)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at hSum
    have hρ : 0 ≤ cuspModeWeight Y r := by unfold cuspModeWeight; positivity
    have hS : HasSum (fun m : ℤ => ‖cuspModeWeight Y r • actualRadialCoefficient f m r‖ ^ 2)
        ((Y * Real.exp r)⁻¹ * ∫ t in Ico (0 : ℝ) 1, ‖f (r, t)‖ ^ 2) := by
      simpa only [norm_smul, Real.norm_of_nonneg hρ, mul_pow, cusp_mode_weight_sq Y hY r,
        actualRadialCoefficient] using hSum
    rw [← hS.tsum_eq]
    exact hS.summable.le_tsum 0 (fun m _ => sq_nonneg _)
  have hvLp : IntegrableOn (fun r => ‖v r‖ ^ 2) (Ioi 0) :=
    hMass.1.mono' (hv.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hBound r)
  let c : ℂ := (Real.sqrt (1 / Y) : ℝ)
  have hV (r : ℝ) : v r =
      (c * A) * Complex.exp ((s - 1 / 2) * (r : ℂ)) +
        (c * B) * Complex.exp ((1 / 2 - s) * (r : ℂ)) := by
    have hW : (cuspModeWeight Y r : ℂ) = c * Complex.exp (-(1 / 2 : ℂ) * (r : ℂ)) := by
      unfold cuspModeWeight c
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    have hE₁ : Complex.exp ((s - 1 / 2) * (r : ℂ)) =
        Complex.exp (-(1 / 2 : ℂ) * (r : ℂ)) * Complex.exp (s * (r : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hE₂ : Complex.exp ((1 / 2 - s) * (r : ℂ)) =
        Complex.exp (-(1 / 2 : ℂ) * (r : ℂ)) * Complex.exp ((1 - s) * (r : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    change cuspModeWeight Y r • actualRadialCoefficient f 0 r = _
    rw [hMode r, Complex.real_smul, hW, hE₁, hE₂]
    ring
  have hInt : IntegrableOn (fun r : ℝ => ‖(c * A) * Complex.exp ((s - 1 / 2) * (r : ℂ)) +
      (c * B) * Complex.exp ((1 / 2 - s) * (r : ℂ))‖ ^ 2) (Ioi 0) :=
    hvLp.congr (Eventually.of_forall fun r => congrArg (fun w : ℂ => ‖w‖ ^ 2) (hV r))
  have hZ := complex_conjugated_incoming_coefficient_zero s (c * A) (c * B) hs hInt
  have hcZ : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_div_pos.mpr hY)).ne'
  have hA : A = 0 := (mul_eq_zero.mp hZ).resolve_left hcZ
  refine ⟨B / (Y : ℂ) ^ (1 - s), fun y => ?_⟩
  let r := Real.log (y.val / Y)
  have hR : Y * Real.exp r = y.val := by
    rw [Real.exp_log (div_pos y.property hY), mul_div_cancel₀ _ hY.ne']
  have hRead : (∫ t in Icc (0 : ℝ) 1, u (Cusps.horocyclePoint Γ P t y)) =
      actualRadialCoefficient f 0 r := by
    simp only [f, actualRadialCoefficient, actualCircleCoefficient, circleMode, Int.cast_zero,
      mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, map_one, one_mul,
      intervalIntegral.integral_of_le zero_le_one]
    rw [restrict_Ioc_eq_restrict_Icc]
    congr 1
    funext t
    unfold actualLogCuspPullback Cusps.horocyclePoint
    have hPoint : Cusps.upperPoint t y = logarithmicCuspPoint Y hY (r, t) := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [logarithmicCuspPoint, Cusps.upperPoint, hR]
    rw [hPoint]
  have hExp : (Real.exp r : ℂ) ^ (1 - s) = Complex.exp ((1 - s) * (r : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm]
  have hPower : (Y : ℂ) ^ (1 - s) * Complex.exp ((1 - s) * (r : ℂ)) =
      (y.val : ℂ) ^ (1 - s) := by
    rw [← hExp, ← Complex.mul_cpow_ofReal_nonneg hY.le (Real.exp_pos _).le, ← Complex.ofReal_mul, hR]
  have hYne : (Y : ℂ) ^ (1 - s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  rw [hRead, hMode r, hA, zero_mul, zero_add, ← hPower, ← mul_assoc, div_mul_cancel₀ _ hYne]

end WP.V5.Stage1.EisensteinResidualClassical
