import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLowerParameterDefect

/-! Actual lower flatness and local parameter constancy of the original connection matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveLowerActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayActual
open PainleveRayColumnActual PainleveVerticalActual PainleveCommonColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma actual_lower_phase_deformation_coefficient_bound {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (w : LowerDomain k x) :
    ‖deriv (fun z => actualPhaseInverse z w) x • branchCoefficient k x (actualPhaseInverse x w) +
        branchGaugeInv (actualPhaseInverse x w) * actualLaxB k (actualPhaseInverse x w) x *
          branchGauge (actualPhaseInverse x w)‖ ≤
      (branchDeformationBudget k x + 2 * ‖actualKapaevY k x‖) /
        ‖branchRoot (actualPhaseInverse x w)‖ := by
  let t := branchRoot (actualPhaseInverse x w)
  let a := deriv (fun z => actualPhaseInverse z w) x
  let p := 2 * t ^ 3 + x / (2 * t)
  have ht : 1 ≤ ‖t‖ :=
    (infinityTail_large (phaseInverse_annular_ready (lower_domain_size w)).2.1).1
  have ht0 : 0 < ‖t‖ := zero_lt_one.trans_le ht
  have ha := lowerPhaseParameter_deriv_mul hx w
  have hnorm := lowerPhaseParameter_deriv_norm hx w
  have hr := branchCoefficient_leading_remainder_bound k x ht
  have hc : ‖sigma3 - sigmaJ‖ ≤ 2 := by
    have hh := (norm_sub_le sigma3 sigmaJ).trans
      (add_le_add sigma_norm_bounds.2.1 sigma_norm_bounds.2.2)
    norm_num at hh ⊢
    exact hh
  have heq : a • branchCoefficient k x (actualPhaseInverse x w) +
        branchGaugeInv (actualPhaseInverse x w) * actualLaxB k (actualPhaseInverse x w) x *
          branchGauge (actualPhaseInverse x w) =
      a • (branchCoefficient k x (actualPhaseInverse x w) - p • sigma3) +
        (actualKapaevY k x / t) • (sigma3 - sigmaJ) := by
    have ha' : a * p = -t := ha
    rw [actual_deformation_gauge k x (slitPlane_ne_zero (lowerPhase_slit w))]
    simp only [smul_sub, smul_smul, ha']
    dsimp only [t]
    module
  rw [heq]
  apply (norm_add_le _ _).trans
  calc
    _ ≤ (1 / ‖t‖ ^ 2) * (branchDeformationBudget k x * ‖t‖) +
        (‖actualKapaevY k x‖ / ‖t‖) * 2 := by
      rw [norm_smul, norm_smul, norm_div]
      exact add_le_add (mul_le_mul hnorm hr (norm_nonneg _)
        (by positivity)) (mul_le_mul_of_nonneg_left hc (by positivity))
    _ = _ := by
      dsimp only [t]
      field_simp [ht0.ne']

lemma exists_actual_lower_normalized_defect_tail {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ ρ : ℝ, T < ρ →
      ‖actualLowerNormalizedDefect k x (-((ρ : ℂ) * I))‖ ≤ C * ρ ^ (-1 / 5 : ℝ) := by
  obtain ⟨K, T, hK, hT, hTail⟩ := exists_actual_lower_phase_parameter_derivative_tail hx
  let V := branchDeformationBudget k x + 2 * ‖actualKapaevY k x‖
  have hV : 0 < V := by
    dsimp [V]
    linarith [branchDeformationBudget_pos k x, norm_nonneg (actualKapaevY k x)]
  refine ⟨1 + 7 * K + 24 * V, T, by positivity, hT, ?_⟩
  intro ρ hρ
  have hρ0 := hT.trans hρ
  let w : LowerDomain k x := ⟨-((ρ : ℂ) * I), (hTail ρ hρ).1⟩
  have hw : ‖(w : ℂ)‖ = ρ := by
    change ‖-((ρ : ℂ) * I)‖ = ρ
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, abs_of_pos hρ0]
  let F := infinityF5 k x (actualPhaseInverse x w)
  let W := actualLowerMatrix k x w
  let FX := deriv (fun z => infinityF5 k z (actualPhaseInverse z w)) x
  let WX := deriv (fun z => lowerAmbient k z (actualLowerMatrix k z) w) x
  let P := deriv (fun z => actualPhaseInverse z w) x •
      branchCoefficient k x (actualPhaseInverse x w) +
    branchGaugeInv (actualPhaseInverse x w) * actualLaxB k (actualPhaseInverse x w) x *
      branchGauge (actualPhaseInverse x w)
  have hF : ‖F‖ ≤ 3 / 2 :=
    (infinityF5_tail_precision (phaseInverse_annular_ready (lower_domain_size w)).2.1).2.2
  have hW : ‖W‖ ≤ 2 :=
    ((actualLowerMatrix k x).norm_coe_le_norm w).trans (actualLowerMatrix_norm k x)
  have hFX : ‖FX‖ ≤ K * ρ ^ (-1 / 5 : ℝ) := (hTail ρ hρ).2.1
  have hWX : ‖WX‖ ≤ K * ρ ^ (-1 / 5 : ℝ) := (hTail ρ hρ).2.2
  have hP : ‖P‖ ≤ 2 * V * ρ ^ (-1 / 5 : ℝ) := by
    apply (actual_lower_phase_deformation_coefficient_bound hx w).trans
    rw [div_eq_mul_inv]
    have hi := lowerPhase_root_reciprocal w
    rw [hw] at hi
    convert! mul_le_mul_of_nonneg_left hi hV.le using 1; ring
  have hp1 : ‖FX * W‖ ≤ 4 * K * ρ ^ (-1 / 5 : ℝ) := by
    apply (mat2_norm_mul_le _ _).trans
    calc
      _ ≤ 2 * (K * ρ ^ (-1 / 5 : ℝ)) * 2 := by gcongr
      _ = _ := by ring
  have hp2 : ‖F * WX‖ ≤ 3 * K * ρ ^ (-1 / 5 : ℝ) := by
    apply (mat2_norm_mul_le _ _).trans
    calc
      _ ≤ 2 * (3 / 2) * (K * ρ ^ (-1 / 5 : ℝ)) := by gcongr
      _ = _ := by ring
  have hp3 : ‖P * F * W‖ ≤ 24 * V * ρ ^ (-1 / 5 : ℝ) := by
    apply (mat2_norm_mul_le _ _).trans
    calc
      _ ≤ 2 * (2 * ‖P‖ * ‖F‖) * ‖W‖ := by gcongr; exact mat2_norm_mul_le _ _
      _ ≤ 2 * (2 * (2 * V * ρ ^ (-1 / 5 : ℝ)) * (3 / 2)) * 2 := by gcongr
      _ = _ := by ring
  rw [show -((ρ : ℂ) * I) = (w : ℂ) from rfl, actualLowerNormalizedDefect_identity hx w]
  change ‖FX * W + F * WX - P * F * W‖ ≤ _
  calc
    _ ≤ (‖FX * W‖ + ‖F * WX‖) + ‖P * F * W‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (4 * K * ρ ^ (-1 / 5 : ℝ) + 3 * K * ρ ^ (-1 / 5 : ℝ)) +
        24 * V * ρ ^ (-1 / 5 : ℝ) := add_le_add (add_le_add hp1 hp2) hp3
    _ ≤ _ := by nlinarith [Real.rpow_nonneg hρ0.le (-1 / 5 : ℝ)]

lemma actualLowerMatrixInverse_norm (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    ‖actualLowerMatrixInverse k x w‖ ≤ 4 := by
  have hd := mat2_det_close_one (actualLowerMatrix_near_one k x w)
  have he := norm_sub_norm_le (1 : ℂ) (Matrix.det (actualLowerMatrix k x w))
  rw [norm_one, norm_sub_rev] at he
  have hdet : 1 / 2 ≤ ‖Matrix.det (actualLowerMatrix k x w)‖ := by linarith
  have hinv : ‖Matrix.det (actualLowerMatrix k x w)‖⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hdet)).mpr
    linarith
  rw [actualLowerMatrixInverse, norm_smul, norm_inv]
  calc
    _ ≤ 2 * ‖actualLowerMatrix k x w‖ :=
      mul_le_mul hinv (mat2_adjugate_norm_le _) (norm_nonneg _) (by norm_num)
    _ ≤ 2 * 2 := by
      gcongr
      exact ((actualLowerMatrix k x).norm_coe_le_norm w).trans (actualLowerMatrix_norm k x)
    _ = _ := by norm_num

def actualLowerFlatnessCoefficient (k : ℤ) (x : ℂ) : Mat2 :=
  actualLowerEntireMatrixInverse k x 0 *
    (deriv (actualLowerCoefficient k) x - actualLaxB k 0 x * actualLowerCoefficient k x)

lemma actualLowerFlatnessCoefficient_factor (k : ℤ) (x : ℂ) :
    actualLowerCoefficient k x * actualLowerFlatnessCoefficient k x =
      deriv (actualLowerCoefficient k) x - actualLaxB k 0 x * actualLowerCoefficient k x := by
  have hi := (actualLowerEntireMatrix_inverse k x 0).2
  rw [actualLowerEntireMatrix_zero] at hi
  simp only [actualLowerFlatnessCoefficient, ← mul_assoc, hi, one_mul]

lemma actualLowerNormalizedDefect_factor (k : ℤ) (x : ℂ) (w : LowerDomain k x) :
    actualLowerNormalizedDefect k x w = infinityF5 k x (actualPhaseInverse x w) *
      actualLowerMatrix k x w *
        (phaseDiagonal w * actualLowerFlatnessCoefficient k x * phaseDiagonal (-(w : ℂ))) := by
  have hi := (branchGauge_inverse (slitPlane_ne_zero (lowerPhase_slit w))).1
  calc
    _ = branchGaugeInv (actualPhaseInverse x w) *
        (actualLowerEntireMatrix k x (actualPhaseInverse x w) * actualLowerFlatnessCoefficient k
          x) *
          phaseDiagonal (-(w : ℂ)) := by
      simp only [actualLowerNormalizedDefect, actualLowerEntireMatrix,
        mul_assoc, actualLowerFlatnessCoefficient_factor]
    _ = _ := by
      rw [actualLowerEntireMatrix_matches, actualLowerPhaseMatrix, actualGF, lowerAmbient_apply]
      calc
        _ = (branchGaugeInv (actualPhaseInverse x w) * branchGauge (actualPhaseInverse x w)) *
            infinityF5 k x (actualPhaseInverse x w) * actualLowerMatrix k x w *
              (phaseDiagonal w * actualLowerFlatnessCoefficient k x * phaseDiagonal (-(w : ℂ))) :=
                by
          noncomm_ring
        _ = _ := by rw [hi, one_mul]

lemma actualLowerFlatnessCoefficient_imaginary_bound {k : ℤ} {x : ℂ} {ρ : ℝ}
    (hρ : verticalRadius k x < ρ) :
    ‖actualLowerFlatnessCoefficient k x‖ ≤ 48 *
      ‖actualLowerNormalizedDefect k x (-((ρ : ℂ) * I))‖ := by
  let w : LowerDomain k x := ⟨-((ρ : ℂ) * I), by simpa using hρ⟩
  let N := actualLowerNormalizedDefect k x w
  let FI := infinityF5Inv k x (actualPhaseInverse x w)
  let WI := actualLowerMatrixInverse k x w
  let P := phaseDiagonal w * actualLowerFlatnessCoefficient k x * phaseDiagonal (-(w : ℂ))
  have hN := actualLowerNormalizedDefect_factor k x w
  have hFI := infinityF5_inverse_tail (phaseInverse_annular_ready (lower_domain_size w)).2.1
  have hWI := actualLowerMatrix_inverse k x w
  have hEq : WI * FI * N = P := mat2_inverse_product_factor
    (F := infinityF5 k x (actualPhaseInverse x w)) (W := actualLowerMatrix k x w)
    (FI := FI) (WI := WI) (N := N) (P := P) hN hFI.1 hWI.1
  calc
    _ = ‖P‖ := by
      have hh := imaginaryPhase_conjugate_norm (-ρ) (actualLowerFlatnessCoefficient k x)
      simpa only [Complex.ofReal_neg, neg_mul] using hh.symm
    _ = ‖WI * FI * N‖ := congrArg norm hEq.symm
    _ ≤ 2 * ‖WI * FI‖ * ‖N‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * (2 * ‖WI‖ * ‖FI‖) * ‖N‖ := by gcongr; exact mat2_norm_mul_le _ _
    _ ≤ 2 * (2 * 4 * 3) * ‖N‖ := by
      gcongr
      · exact actualLowerMatrixInverse_norm k x w
      · exact hFI.2.2
    _ = _ := by ring

/-- A real nonempty infinity filter forces the SAME actual constant deformation defect to zero. -/
theorem actualLowerFlatnessCoefficient_zero {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) : actualLowerFlatnessCoefficient k x = 0 := by
  obtain ⟨C, T, _hC, hT, hN⟩ := exists_actual_lower_normalized_defect_tail hx
  have hlim : Tendsto (fun ρ : ℝ => 48 * C * ρ ^ (-1 / 5 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).const_mul (48 * C)
  have hBound : ∀ᶠ ρ : ℝ in atTop, ‖actualLowerFlatnessCoefficient k x‖ ≤
      48 * C * ρ ^ (-1 / 5 : ℝ) := by
    filter_upwards [eventually_gt_atTop (max T (verticalRadius k x))] with ρ hρ
    apply (actualLowerFlatnessCoefficient_imaginary_bound ((le_max_right _ _).trans_lt hρ)).trans
    have hh := mul_le_mul_of_nonneg_left (hN ρ ((le_max_left _ _).trans_lt hρ))
      (by norm_num : (0 : ℝ) ≤ 48)
    convert! hh using 1; ring
  exact norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hBound) (norm_nonneg _))

theorem actualLowerCoefficient_parameter_equation {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    deriv (actualLowerCoefficient k) x = actualLaxB k 0 x * actualLowerCoefficient k x := by
  have he := actualLowerFlatnessCoefficient_factor k x
  rw [actualLowerFlatnessCoefficient_zero hx, mul_zero] at he
  exact sub_eq_zero.mp he.symm

theorem actualLowerEntireMatrix_hasDerivAt_deformation {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasDerivAt (fun z => actualLowerEntireMatrix k z lam)
      (actualLaxB k lam x * actualLowerEntireMatrix k x lam) x := by
  have he := actualLowerEntireMatrix_parameter_hasDerivAt hx lam
  rw [actualLowerCoefficient_parameter_equation hx, sub_self, mul_zero, add_zero] at he
  exact he

/-- The SAME entire frame satisfies BOTH actual Lax equations, with det=-1 and its inverse. -/
theorem actual_same_lower_entire_lax_frame (k : ℤ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) :
    HasDerivAt (actualLowerCoefficient k)
      (actualLaxB k 0 x * actualLowerCoefficient k x) x ∧
    AnalyticOnNhd ℂ (actualLowerEntireMatrix k x) univ ∧ ∀ lam : ℂ,
      HasDerivAt (actualLowerEntireMatrix k x) (actualLaxA k lam x * actualLowerEntireMatrix k x
        lam) lam ∧
      HasDerivAt (fun z => actualLowerEntireMatrix k z lam)
        (actualLaxB k lam x * actualLowerEntireMatrix k x lam) x ∧
      Matrix.det (actualLowerEntireMatrix k x lam) = -1 ∧
      actualLowerEntireMatrixInverse k x lam * actualLowerEntireMatrix k x lam = 1 ∧
      actualLowerEntireMatrix k x lam * actualLowerEntireMatrixInverse k x lam = 1 := by
  refine ⟨?_, actualLowerEntireMatrix_entire k x, fun lam =>
    ⟨actualLowerEntireMatrix_hasDerivAt k x lam, actualLowerEntireMatrix_hasDerivAt_deformation hx
      lam,
      actualLowerEntireMatrix_det k x lam, actualLowerEntireMatrix_inverse k x lam⟩⟩
  rw [← actualLowerCoefficient_parameter_equation hx]
  exact (actualLowerCoefficient_parameter_analytic hx).differentiableAt.hasDerivAt

lemma actualLowerConnection_parameter_analytic {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) : AnalyticAt ℂ (actualLowerConnection k) x := by
  have hu : AnalyticAt ℂ (fun z => actualEntireMatrixInverse k z 0) x :=
    (analyticAt_mat2_adjugate (actualEntireMatrix_parameter_analytic hx 0)).neg
  exact analyticAt_mat2_mul hu (actualLowerEntireMatrix_parameter_analytic hx 0)

/-- Differentiate the actual coefficient identity and use the proved original inverse. -/
theorem actualLowerConnection_hasDerivAt_zero {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) : HasDerivAt (actualLowerConnection k) 0 x := by
  have hU : HasDerivAt (actualVerticalCoefficient k)
      (actualLaxB k 0 x * actualVerticalCoefficient k x) x := by
    rw [← actualVerticalCoefficient_parameter_equation hx]
    exact (actualVerticalCoefficient_parameter_analytic hx).differentiableAt.hasDerivAt
  have hL : HasDerivAt (actualLowerCoefficient k)
      (actualLaxB k 0 x * actualLowerCoefficient k x) x := by
    rw [← actualLowerCoefficient_parameter_equation hx]
    exact (actualLowerCoefficient_parameter_analytic hx).differentiableAt.hasDerivAt
  have hS := (actualLowerConnection_parameter_analytic hx).differentiableAt.hasDerivAt
  have hId (z : ℂ) : actualVerticalCoefficient k z * actualLowerConnection k z =
      actualLowerCoefficient k z := by
    simpa only [actualLowerEntireMatrix_zero, actualEntireMatrix_zero] using
      (actualLowerConnection_matches k z 0).symm
  have hNear : (fun z => actualLowerCoefficient k z) =ᶠ[𝓝 x]
      (fun z => actualVerticalCoefficient k z * actualLowerConnection k z) :=
    Eventually.of_forall fun z => (hId z).symm
  have hDer := (mat2_hasDerivAt_mul hU hS).congr_of_eventuallyEq hNear
  have heq := hDer.unique hL
  have hz : actualVerticalCoefficient k x * deriv (actualLowerConnection k) x = 0 := by
    rw [← hId x] at heq
    have hc : (actualLaxB k 0 x * actualVerticalCoefficient k x) * actualLowerConnection k x =
        actualLaxB k 0 x * (actualVerticalCoefficient k x * actualLowerConnection k x) :=
          mul_assoc _ _ _
    rw [hc] at heq
    exact add_left_cancel (by simpa only [add_zero] using heq)
  have hInv : actualEntireMatrixInverse k x 0 * actualVerticalCoefficient k x = 1 := by
    simpa only [actualEntireMatrix_zero] using (actualEntireMatrix_inverse k x 0).1
  have hzero := congrArg (fun M : Mat2 => actualEntireMatrixInverse k x 0 * M) hz
  rw [← mul_assoc, hInv, one_mul, mul_zero] at hzero
  exact hS.congr_deriv hzero

/-- The actual connection is constant on an internally supplied true regular-parameter ball. -/
theorem actualLowerConnection_locally_constant {k : ℤ} {x₀ : ℂ}
    (hx : x₀ ∈ actualKapaevRegularSet k) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ actualKapaevRegularSet k ∧
      ∀ x ∈ ball x₀ r, actualLowerConnection k x = actualLowerConnection k x₀ := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ((actualKapaevRegularSet_isOpen k).mem_nhds hx)
  have hDiff : DifferentiableOn ℂ (actualLowerConnection k) (ball x₀ r) :=
    fun x hx => (actualLowerConnection_hasDerivAt_zero (hsub hx)).differentiableAt
      |>.differentiableWithinAt
  have hZero : (ball x₀ r).EqOn (deriv (actualLowerConnection k)) 0 :=
    fun x hx => (actualLowerConnection_hasDerivAt_zero (hsub hx)).deriv
  refine ⟨r, hr, hsub, fun x hx => ?_⟩
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x₀ r).isPreconnected
    hDiff hZero hx (mem_ball_self hr)

theorem actualLowerConnectionEntry_locally_constant {k : ℤ} {x₀ : ℂ}
    (hx : x₀ ∈ actualKapaevRegularSet k) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ actualKapaevRegularSet k ∧
      ∀ x ∈ ball x₀ r, actualLowerConnectionEntry k x = actualLowerConnectionEntry k x₀ := by
  obtain ⟨r, hr, hsub, hS⟩ := actualLowerConnection_locally_constant hx
  exact ⟨r, hr, hsub, fun x hx => congrArg (fun M : Mat2 => M 1 0) (hS x hx)⟩

end WP.Analysis.PainleveLowerActual
