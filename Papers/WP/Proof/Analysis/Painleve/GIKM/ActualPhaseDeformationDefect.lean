import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualUniformParameterTail

/-! Actual moving-phase derivative chains and the normalized deformation defect. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma picardTerm_path_hasDerivAt {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    {g : ℂ → ℂ} {a : ℂ} (hg : HasDerivAt g a x) (n : ℕ) :
    HasDerivAt (fun z => picardTerm k z n (g z))
      (picardParameterTerm k x n (g x) + a • deriv (picardTerm k x n) (g x)) x := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have he : (fun z => picardTerm k z n (g z) i j) = fun z =>
      ∑ m ∈ Finset.range (3 * n + 1), (picardPolynomial k z n i j).coeff m * g z ^ m :=
    funext (fun z => picardTerm_fixed_range k z n (g z) i j)
  rw [he]
  have hd := HasDerivAt.fun_sum (u := Finset.range (3 * n + 1)) (fun m _ =>
    (picardPolynomial_coeff_analytic hx n m i j).differentiableAt.hasDerivAt.mul (hg.pow m))
  apply hd.congr_deriv
  simp only [picardTerm_spectral_deriv_fixed_range, picardParameterTerm, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.pow_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

lemma picardSpectralDerivative_hasSum (k : ℤ) (x lam : ℂ) :
    HasSum (fun n => deriv (picardTerm k x n) lam)
      (actualLaxA k lam x * actualSpectralPsi k x lam) := by
  have hTail : HasSum (fun n => deriv (picardTerm k x (n + 1)) lam)
      (actualLaxA k lam x * actualSpectralPsi k x lam) := by
    exact (picardTerm_mul_hasSum k x lam (actualLaxA k lam x)).congr_fun
      (fun n => (picardTerm_succ_hasDerivAt k x n lam).deriv)
  have hz : deriv (picardTerm k x 0) lam = 0 := by
    have he : picardTerm k x 0 = fun _ : ℂ => (1 : Mat2) :=
      funext (picardTerm_zero k x)
    rw [he, deriv_const]
  have hh := HasSum.zero_add (f := fun n => deriv (picardTerm k x n) lam) hTail
  simpa only [hz, zero_add] using hh

/-- A genuine chain rule for the old Psi, proved by its actual summable finite polynomials. -/
lemma actualSpectralPsi_path_hasDerivAt {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) :
    HasDerivAt (fun z => actualSpectralPsi k z (g z))
      (actualSpectralQ k x (g x) + deriv g x •
        (actualLaxA k (g x) x * actualSpectralPsi k x (g x))) x := by
  obtain ⟨r, B, hr, _hB, hReg, hCoeff⟩ := exists_actual_parameter_disc hx
  have hBall : ∀ᶠ z in 𝓝 x, z ∈ ball x (2 * r) := ball_mem_nhds x (by positivity)
  have hNorm := hg.continuousAt.norm.eventually_lt_const (lt_add_one ‖g x‖)
  obtain ⟨e, he, hs⟩ := Metric.mem_nhds_iff.mp
    (hBall.and (hg.eventually_analyticAt.and hNorm))
  let M : ℝ := ‖g x‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD := Complex.hasSum_deriv_of_summable_norm
    (spectral_real_majorant_summable (parameterBudget B M * M))
    (fun n z hz => (picardTerm_path_analytic
      (hReg (ball_subset_closedBall (hs hz).1)) (hs hz).2.1 n).differentiableAt
        |>.differentiableWithinAt) isOpen_ball
    (fun n z hz => picardTerm_uniform_majorant hM
      (hCoeff z (ball_subset_closedBall (hs hz).1)) n (hs hz).2.2.le)
    (mem_ball_self he)
  change HasSum (fun n => deriv (fun z => picardTerm k z n (g z)) x)
    (deriv (fun z => actualSpectralPsi k z (g z)) x) at hD
  have hS := (picardParameterTerm_hasSum hx (g x)).add
    ((picardSpectralDerivative_hasSum k x (g x)).const_smul (deriv g x))
  have hS' := hS.congr_fun (fun n =>
    (picardTerm_path_hasDerivAt hx hg.differentiableAt.hasDerivAt n).deriv)
  have hEq := hD.unique hS'
  rw [← hEq]
  exact (actualSpectralPsi_path_analytic hx hg).differentiableAt.hasDerivAt

lemma actualEntireMatrix_path_hasDerivAt {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) :
    HasDerivAt (fun z => actualEntireMatrix k z (g z))
      (deriv g x • (actualLaxA k (g x) x * actualEntireMatrix k x (g x)) +
        actualLaxB k (g x) x * actualEntireMatrix k x (g x) + actualSpectralPsi k x (g x) *
          (deriv (actualVerticalCoefficient k) x -
            actualLaxB k 0 x * actualVerticalCoefficient k x)) x := by
  have hQ : actualSpectralQ k x (g x) = actualLaxB k (g x) x * actualSpectralPsi k x (g x) -
      actualSpectralPsi k x (g x) * actualLaxB k 0 x :=
    (actualSpectralPsi_parameter_compatibility hx (g x)).deriv
  have hp := actualSpectralPsi_path_hasDerivAt hx hg
  rw [hQ] at hp
  have hc := (actualVerticalCoefficient_parameter_analytic hx).differentiableAt.hasDerivAt
  apply (mat2_hasDerivAt_mul hp hc).congr_deriv
  simp only [actualEntireMatrix]
  noncomm_ring

lemma phaseParameter_deriv_mul {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    (w : VerticalDomain k x) :
    deriv (fun z => actualPhaseInverse z w) x *
        (2 * branchRoot (actualPhaseInverse x w) ^ 3 +
          x / (2 * branchRoot (actualPhaseInverse x w))) =
      -branchRoot (actualPhaseInverse x w) := by
  have hl := phaseInverse_parameter_analytic (phaseInverse_annular_ready (vertical_domain_size w)).1
  have ht0 := branchRoot_ne_zero (slitPlane_ne_zero (verticalPhase_slit w))
  have ht := (branchRoot_hasDerivAt (verticalPhase_slit w)).scomp x hl.differentiableAt.hasDerivAt
  have hd := ((ht.pow 5).const_mul (4 / 5 : ℂ)).add ((hasDerivAt_id x).mul ht)
  have hTheta : HasDerivAt (fun z => infinityTheta z (actualPhaseInverse z w))
      (branchRoot (actualPhaseInverse x w) +
        (2 * branchRoot (actualPhaseInverse x w) ^ 3 +
          x / (2 * branchRoot (actualPhaseInverse x w))) *
            deriv (fun z => actualPhaseInverse z w) x) x := by
    convert! hd using 1
    · funext z
      exact infinityTheta_root_form z (actualPhaseInverse z w)
    · dsimp only [Function.comp_def, id_eq, smul_eq_mul]
      field_simp [ht0]
      ring
  have hNear : (fun z => infinityTheta z (actualPhaseInverse z w)) =ᶠ[𝓝 x]
      fun _ => (w : ℂ) := by
    filter_upwards [(verticalRadius_continuousAt hx).eventually_lt_const w.property] with z hz
    exact verticalPhase_theta (⟨w, hz⟩ : VerticalDomain k z)
  have he := (hTheta.congr_of_eventuallyEq hNear.symm).unique (hasDerivAt_const x (w : ℂ))
  linear_combination he

lemma phaseParameter_deriv_norm {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    (w : VerticalDomain k x) :
    ‖deriv (fun z => actualPhaseInverse z w) x‖ ≤
      1 / ‖branchRoot (actualPhaseInverse x w)‖ ^ 2 := by
  have hr := phaseInverse_annular_ready (vertical_domain_size w)
  have hs : (w : ℂ) ∈ slitPlane := Or.inr (vertical_domain_im w).ne'
  have hp := phaseTheta_derivative_lower_slit hs hr.1 hr.2.2.2
  rw [← actualPhaseInverse_root_slit hs hr.1] at hp
  have ht : 0 < ‖branchRoot (actualPhaseInverse x w)‖ :=
    norm_pos_iff.mpr (branchRoot_ne_zero (slitPlane_ne_zero (verticalPhase_slit w)))
  have he := congrArg norm (phaseParameter_deriv_mul hx w)
  simp only [norm_mul, norm_neg] at he
  have hh := mul_le_mul_of_nonneg_left hp (norm_nonneg (deriv (fun z => actualPhaseInverse z w) x))
  rw [he] at hh
  apply (le_div_iff₀ (pow_pos ht 2)).mpr
  apply (mul_le_mul_iff_right₀ ht).mp
  convert! hh using 1 <;> ring

lemma actual_deformation_gauge (k : ℤ) (x : ℂ) {lam : ℂ} (hlam : lam ≠ 0) :
    branchGaugeInv lam * actualLaxB k lam x * branchGauge lam =
      branchRoot lam • sigma3 + (actualKapaevY k x / branchRoot lam) • (sigma3 - sigmaJ) := by
  have hq := branchQuarter_ne_zero hlam
  have ht := branchQuarter_sq lam
  have hl : branchQuarter lam ^ 4 = lam := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, branchQuarter_sq, branchRoot_sq]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    dsimp only [branchGaugeInv, branchGauge, infinityUnit, actualLaxB, sigma3, sigmaJ]
    generalize hQ : branchQuarter lam = q at *
    rw [← ht, ← hl]
    simp
    field_simp [hq, sqrtTwo_ne_zero]
    ring_nf
    simp only [sqrtTwo_sq]

lemma normalized_phase_defect_algebra {a : ℂ} {GI G GD A B F FX W WX D DI Q H : Mat2}
    (hGI : GI * G = 1) (hD : D * DI = 1)
    (hGauge : GI * A * G - GI * GD = H)
    (hDer : a • (A * (G * F * W * D)) + B * (G * F * W * D) + Q =
      (((a • GD) * F + G * FX) * W + G * F * WX) * D) :
    GI * Q * DI = FX * W + F * WX - (a • H + GI * B * G) * F * W := by
  have hA : GI * (A * (G * F * W * D)) * DI = (GI * A * G) * F * W := by
    calc
      _ = ((GI * A * G) * F * W) * (D * DI) := by noncomm_ring
      _ = _ := by rw [hD, mul_one]
  have hB : GI * (B * (G * F * W * D)) * DI = (GI * B * G) * F * W := by
    calc
      _ = ((GI * B * G) * F * W) * (D * DI) := by noncomm_ring
      _ = _ := by rw [hD, mul_one]
  have hGD : GI * (GD * F * W * D) * DI = (GI * GD) * F * W := by
    calc
      _ = ((GI * GD) * F * W) * (D * DI) := by noncomm_ring
      _ = _ := by rw [hD, mul_one]
  have hFX : GI * (G * FX * W * D) * DI = FX * W := by
    calc
      _ = (GI * G) * FX * W * (D * DI) := by noncomm_ring
      _ = _ := by rw [hGI, hD, one_mul, mul_one]
  have hWX : GI * (G * F * WX * D) * DI = F * WX := by
    calc
      _ = (GI * G) * F * WX * (D * DI) := by noncomm_ring
      _ = _ := by rw [hGI, hD, one_mul, mul_one]
  have hNorm := congrArg (fun M : Mat2 => GI * M * DI) hDer
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at hNorm
  rw [hA, hB] at hNorm
  rw [hGD, hFX, hWX] at hNorm
  have hGA : GI * A * G = GI * GD + H := by rw [← hGauge]; noncomm_ring
  rw [hGA, add_mul, add_mul, smul_add] at hNorm
  apply eq_sub_iff_add_eq.mpr
  apply add_left_cancel (a := a • ((GI * GD) * F * W))
  calc
    _ = a • ((GI * GD) * F * W) + a • (H * F * W) +
        (GI * B * G) * F * W + GI * Q * DI := by
      simp only [add_mul, smul_mul_assoc]
      abel
    _ = _ := hNorm
    _ = _ := by abel

def actualNormalizedDeformationDefect (k : ℤ) (x w : ℂ) : Mat2 :=
  branchGaugeInv (actualPhaseInverse x w) *
    (actualSpectralPsi k x (actualPhaseInverse x w) *
      (deriv (actualVerticalCoefficient k) x - actualLaxB k 0 x * actualVerticalCoefficient k x)) *
        phaseDiagonal (-w)

lemma actualNormalizedDeformationDefect_identity {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (w : VerticalDomain k x) :
    actualNormalizedDeformationDefect k x w =
      deriv (fun z => infinityF5 k z (actualPhaseInverse z w)) x * actualVerticalMatrix k x w +
        infinityF5 k x (actualPhaseInverse x w) *
          deriv (fun z => verticalAmbient k z (actualVerticalMatrix k z) w) x -
        (deriv (fun z => actualPhaseInverse z w) x •
            branchCoefficient k x (actualPhaseInverse x w) +
          branchGaugeInv (actualPhaseInverse x w) * actualLaxB k (actualPhaseInverse x w) x *
            branchGauge (actualPhaseInverse x w)) *
          infinityF5 k x (actualPhaseInverse x w) * actualVerticalMatrix k x w := by
  have hl := phaseInverse_parameter_analytic (phaseInverse_annular_ready (vertical_domain_size w)).1
  have hG := (branchGauge_hasDerivAt (verticalPhase_slit w)).differentiableAt.hasDerivAt.scomp
    x hl.differentiableAt.hasDerivAt
  have hF := (infinityF5_path_analytic hx hl (verticalPhase_slit w)).differentiableAt.hasDerivAt
  have hW := (actualVerticalMatrix_parameter_analytic hx w.property).differentiableAt.hasDerivAt
  have hProd := mat2_hasDerivAt_mul (mat2_hasDerivAt_mul (mat2_hasDerivAt_mul hG hF) hW)
    (hasDerivAt_const x (phaseDiagonal w))
  have hY := actualEntireMatrix_path_hasDerivAt hx hl
  have hNear : (fun z => actualEntireMatrix k z (actualPhaseInverse z w)) =ᶠ[𝓝 x]
      fun z => actualPhaseMatrix k z w := by
    filter_upwards [(verticalRadius_continuousAt hx).eventually_lt_const w.property] with z hz
    exact actualEntireMatrix_matches k z ⟨w, hz⟩
  have hDer := (hY.congr_of_eventuallyEq hNear.symm).unique hProd
  have hMatch := actualEntireMatrix_matches k x w
  rw [hMatch, actualPhaseMatrix, actualGF, verticalAmbient_apply] at hDer
  simp only [Function.comp_def, mul_zero, add_zero] at hDer
  exact normalized_phase_defect_algebra
    (branchGauge_inverse (slitPlane_ne_zero (verticalPhase_slit w))).1
    (phaseDiagonal_inverse w).1 (actual_branch_gauge_coefficient k x (verticalPhase_slit w)) hDer

end WP.Analysis.PainleveVerticalActual

