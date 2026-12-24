import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualPhaseDeformationDefect

/-! The genuine normalized defect vanishes on a pure imaginary phase ray. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma sigma_norm_bounds : ‖sigma1‖ ≤ 1 ∧ ‖sigma3‖ ≤ 1 ∧ ‖sigmaJ‖ ≤ 1 := by
  constructor
  · apply (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [sigma1]
  constructor
  · apply (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [sigma3]
  · apply (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [sigmaJ]

def branchDeformationBudget (k : ℤ) (x : ℂ) : ℝ :=
  1 + ‖deriv (actualKapaevY k) x‖ + 2 * ‖actualKapaevY k x‖ + ‖x‖ +
    3 * ‖actualKapaevY k x‖ ^ 2

lemma branchDeformationBudget_pos (k : ℤ) (x : ℂ) : 0 < branchDeformationBudget k x := by
  unfold branchDeformationBudget
  positivity

lemma branchCoefficient_leading_remainder_bound (k : ℤ) (x : ℂ) {lam : ℂ}
    (ht : 1 ≤ ‖branchRoot lam‖) :
    ‖branchCoefficient k x lam -
        (2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3‖ ≤
      branchDeformationBudget k x * ‖branchRoot lam‖ := by
  let t := branchRoot lam
  let y := actualKapaevY k x
  let z := deriv (actualKapaevY k) x
  have ht0 : 0 < ‖t‖ := zero_lt_one.trans_le ht
  have heq : branchCoefficient k x lam - (2 * t ^ 3 + x / (2 * t)) • sigma3 =
      (-2 * y * t) • sigmaJ + (-z) • sigma1 + (y ^ 2 / t) • sigma3 -
        ((x + 2 * y ^ 2) / (2 * t)) • sigmaJ - (1 / (4 * t ^ 2)) • sigma1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [branchCoefficient, sigma1, sigma3, sigmaJ, t, y, z] <;> ring
  have hd1 : ‖y ^ 2 / t‖ ≤ ‖y‖ ^ 2 := by
    rw [norm_div, norm_pow]
    exact div_le_self (by positivity) ht
  have hd2 : ‖(x + 2 * y ^ 2) / (2 * t)‖ ≤ ‖x‖ + 2 * ‖y‖ ^ 2 := by
    rw [norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply (div_le_self (norm_nonneg _) (by linarith : 1 ≤ 2 * ‖t‖)).trans
    calc
      _ ≤ ‖x‖ + ‖(2 : ℂ) * y ^ 2‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hd3 : ‖(1 : ℂ) / (4 * t ^ 2)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
    apply (div_le_one (by positivity : 0 < 4 * ‖t‖ ^ 2)).mpr
    nlinarith
  have hS1 := sigma_norm_bounds.1
  have hS3 := sigma_norm_bounds.2.1
  have hSJ := sigma_norm_bounds.2.2
  rw [heq]
  calc
    _ ≤ ‖(-2 * y * t) • sigmaJ + (-z) • sigma1 + (y ^ 2 / t) • sigma3 -
          ((x + 2 * y ^ 2) / (2 * t)) • sigmaJ‖ + ‖((1 : ℂ) / (4 * t ^ 2)) • sigma1‖ :=
      norm_sub_le _ _
    _ ≤ (‖(-2 * y * t) • sigmaJ + (-z) • sigma1 + (y ^ 2 / t) • sigma3‖ +
          ‖((x + 2 * y ^ 2) / (2 * t)) • sigmaJ‖) +
          ‖((1 : ℂ) / (4 * t ^ 2)) • sigma1‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ((‖(-2 * y * t) • sigmaJ‖ + ‖(-z) • sigma1‖) + ‖(y ^ 2 / t) • sigma3‖) +
          ‖((x + 2 * y ^ 2) / (2 * t)) • sigmaJ‖ +
          ‖((1 : ℂ) / (4 * t ^ 2)) • sigma1‖ := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * ‖y‖ * ‖t‖ + ‖z‖ + ‖y‖ ^ 2 + (‖x‖ + 2 * ‖y‖ ^ 2) + 1 := by
      have hh1 : ‖(-2 * y * t) • sigmaJ‖ ≤ 2 * ‖y‖ * ‖t‖ := by
        rw [norm_smul]
        apply (mul_le_mul_of_nonneg_left hSJ (norm_nonneg _)).trans_eq
        rw [mul_one, norm_mul, norm_mul]
        norm_num
      have hh2 : ‖(-z) • sigma1‖ ≤ ‖z‖ := by
        rw [norm_smul]
        simpa only [mul_one, norm_neg] using
          mul_le_mul_of_nonneg_left hS1 (norm_nonneg (-z))
      have hh3 : ‖(y ^ 2 / t) • sigma3‖ ≤ ‖y‖ ^ 2 := by
        rw [norm_smul]
        have hh : ‖y ^ 2 / t‖ * ‖sigma3‖ ≤ ‖y ^ 2 / t‖ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hS3 (norm_nonneg (y ^ 2 / t))
        exact hh.trans hd1
      have hh4 : ‖((x + 2 * y ^ 2) / (2 * t)) • sigmaJ‖ ≤ ‖x‖ + 2 * ‖y‖ ^ 2 := by
        rw [norm_smul]
        have hh : ‖(x + 2 * y ^ 2) / (2 * t)‖ * ‖sigmaJ‖ ≤
            ‖(x + 2 * y ^ 2) / (2 * t)‖ := by
          simpa only [mul_one] using (mul_le_mul_of_nonneg_left hSJ
            (norm_nonneg ((x + 2 * y ^ 2) / (2 * t))))
        exact hh.trans hd2
      have hh5 : ‖((1 : ℂ) / (4 * t ^ 2)) • sigma1‖ ≤ 1 := by
        rw [norm_smul]
        have hh : ‖(1 : ℂ) / (4 * t ^ 2)‖ * ‖sigma1‖ ≤ ‖(1 : ℂ) / (4 * t ^ 2)‖ := by
          simpa only [mul_one] using (mul_le_mul_of_nonneg_left hS1
            (norm_nonneg ((1 : ℂ) / (4 * t ^ 2))))
        exact hh.trans hd3
      exact add_le_add (add_le_add (add_le_add (add_le_add hh1 hh2) hh3) hh4) hh5
    _ ≤ _ := by
      have hm : 1 + ‖z‖ + ‖x‖ + 3 * ‖y‖ ^ 2 ≤
          (1 + ‖z‖ + ‖x‖ + 3 * ‖y‖ ^ 2) * ‖t‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht
          (by positivity : 0 ≤ 1 + ‖z‖ + ‖x‖ + 3 * ‖y‖ ^ 2)
      change 2 * ‖y‖ * ‖t‖ + ‖z‖ + ‖y‖ ^ 2 + (‖x‖ + 2 * ‖y‖ ^ 2) + 1 ≤
        (1 + ‖z‖ + 2 * ‖y‖ + ‖x‖ + 3 * ‖y‖ ^ 2) * ‖t‖
      calc
        _ = 2 * ‖y‖ * ‖t‖ + (1 + ‖z‖ + ‖x‖ + 3 * ‖y‖ ^ 2) := by ring
        _ ≤ 2 * ‖y‖ * ‖t‖ + (1 + ‖z‖ + ‖x‖ + 3 * ‖y‖ ^ 2) * ‖t‖ :=
          add_le_add le_rfl hm
        _ = _ := by ring


lemma actual_phase_deformation_coefficient_bound {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (w : VerticalDomain k x) :
    ‖deriv (fun z => actualPhaseInverse z w) x • branchCoefficient k x (actualPhaseInverse x w) +
        branchGaugeInv (actualPhaseInverse x w) * actualLaxB k (actualPhaseInverse x w) x *
          branchGauge (actualPhaseInverse x w)‖ ≤
      (branchDeformationBudget k x + 2 * ‖actualKapaevY k x‖) /
        ‖branchRoot (actualPhaseInverse x w)‖ := by
  let t := branchRoot (actualPhaseInverse x w)
  let a := deriv (fun z => actualPhaseInverse z w) x
  let p := 2 * t ^ 3 + x / (2 * t)
  have ht : 1 ≤ ‖t‖ :=
    (infinityTail_large (phaseInverse_annular_ready (vertical_domain_size w)).2.1).1
  have ht0 : 0 < ‖t‖ := zero_lt_one.trans_le ht
  have ha := phaseParameter_deriv_mul hx w
  have hnorm := phaseParameter_deriv_norm hx w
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
    rw [actual_deformation_gauge k x (slitPlane_ne_zero (verticalPhase_slit w))]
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

lemma exists_actual_normalized_defect_tail {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ ρ : ℝ, T < ρ →
      ‖actualNormalizedDeformationDefect k x ((ρ : ℂ) * I)‖ ≤ C * ρ ^ (-1 / 5 : ℝ) := by
  obtain ⟨K, T, hK, hT, hTail⟩ := exists_actual_phase_parameter_derivative_tail hx
  let V := branchDeformationBudget k x + 2 * ‖actualKapaevY k x‖
  have hV : 0 < V := by
    dsimp [V]
    linarith [branchDeformationBudget_pos k x, norm_nonneg (actualKapaevY k x)]
  refine ⟨1 + 7 * K + 24 * V, T, by positivity, hT, ?_⟩
  intro ρ hρ
  have hρ0 := hT.trans hρ
  let w : VerticalDomain k x := ⟨(ρ : ℂ) * I, (hTail ρ hρ).1⟩
  have hw : ‖(w : ℂ)‖ = ρ := by
    change ‖(ρ : ℂ) * I‖ = ρ
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, abs_of_pos hρ0]
  let F := infinityF5 k x (actualPhaseInverse x w)
  let W := actualVerticalMatrix k x w
  let FX := deriv (fun z => infinityF5 k z (actualPhaseInverse z w)) x
  let WX := deriv (fun z => verticalAmbient k z (actualVerticalMatrix k z) w) x
  let P := deriv (fun z => actualPhaseInverse z w) x •
      branchCoefficient k x (actualPhaseInverse x w) +
    branchGaugeInv (actualPhaseInverse x w) * actualLaxB k (actualPhaseInverse x w) x *
      branchGauge (actualPhaseInverse x w)
  have hF : ‖F‖ ≤ 3 / 2 :=
    (infinityF5_tail_precision (phaseInverse_annular_ready (vertical_domain_size w)).2.1).2.2
  have hW : ‖W‖ ≤ 2 :=
    ((actualVerticalMatrix k x).norm_coe_le_norm w).trans (actualVerticalMatrix_norm k x)
  have hFX : ‖FX‖ ≤ K * ρ ^ (-1 / 5 : ℝ) := (hTail ρ hρ).2.1
  have hWX : ‖WX‖ ≤ K * ρ ^ (-1 / 5 : ℝ) := (hTail ρ hρ).2.2
  have hP : ‖P‖ ≤ 2 * V * ρ ^ (-1 / 5 : ℝ) := by
    apply (actual_phase_deformation_coefficient_bound hx w).trans
    rw [div_eq_mul_inv]
    have hi := verticalPhase_root_reciprocal w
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
  rw [show (ρ : ℂ) * I = (w : ℂ) from rfl, actualNormalizedDeformationDefect_identity hx w]
  change ‖FX * W + F * WX - P * F * W‖ ≤ _
  calc
    _ ≤ (‖FX * W‖ + ‖F * WX‖) + ‖P * F * W‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (4 * K * ρ ^ (-1 / 5 : ℝ) + 3 * K * ρ ^ (-1 / 5 : ℝ)) +
        24 * V * ρ ^ (-1 / 5 : ℝ) := add_le_add (add_le_add hp1 hp2) hp3
    _ ≤ _ := by nlinarith [Real.rpow_nonneg hρ0.le (-1 / 5 : ℝ)]

lemma actualVerticalMatrixInverse_norm (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    ‖actualVerticalMatrixInverse k x w‖ ≤ 4 := by
  have hd := mat2_det_close_one (actualVerticalMatrix_near_one k x w)
  have he := norm_sub_norm_le (1 : ℂ) (Matrix.det (actualVerticalMatrix k x w))
  rw [norm_one, norm_sub_rev] at he
  have hdet : 1 / 2 ≤ ‖Matrix.det (actualVerticalMatrix k x w)‖ := by linarith
  have hinv : ‖Matrix.det (actualVerticalMatrix k x w)‖⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hdet)).mpr
    linarith
  rw [actualVerticalMatrixInverse, norm_smul, norm_inv]
  calc
    _ ≤ 2 * ‖actualVerticalMatrix k x w‖ :=
      mul_le_mul hinv (mat2_adjugate_norm_le _) (norm_nonneg _) (by norm_num)
    _ ≤ 2 * 2 := by
      gcongr
      exact ((actualVerticalMatrix k x).norm_coe_le_norm w).trans (actualVerticalMatrix_norm k x)
    _ = _ := by norm_num

lemma imaginaryPhase_conjugate_norm (ρ : ℝ) (M : Mat2) :
    ‖phaseDiagonal ((ρ : ℂ) * I) * M * phaseDiagonal (-((ρ : ℂ) * I))‖ = ‖M‖ := by
  have hL : phaseDiagonal ((ρ : ℂ) * I) = verticalLeft (-ρ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseDiagonal, verticalLeft]
  have hR : phaseDiagonal (-((ρ : ℂ) * I)) = verticalRight (-ρ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseDiagonal, verticalRight]
  rw [hL, hR]
  exact verticalConjugate_norm (-ρ) M

def actualFlatnessCoefficient (k : ℤ) (x : ℂ) : Mat2 :=
  actualEntireMatrixInverse k x 0 *
    (deriv (actualVerticalCoefficient k) x - actualLaxB k 0 x * actualVerticalCoefficient k x)

lemma actualFlatnessCoefficient_factor (k : ℤ) (x : ℂ) :
    actualVerticalCoefficient k x * actualFlatnessCoefficient k x =
      deriv (actualVerticalCoefficient k) x - actualLaxB k 0 x * actualVerticalCoefficient k x := by
  have hi := (actualEntireMatrix_inverse k x 0).2
  rw [actualEntireMatrix_zero] at hi
  simp only [actualFlatnessCoefficient, ← mul_assoc, hi, one_mul]

lemma actualNormalizedDeformationDefect_factor (k : ℤ) (x : ℂ) (w : VerticalDomain k x) :
    actualNormalizedDeformationDefect k x w = infinityF5 k x (actualPhaseInverse x w) *
      actualVerticalMatrix k x w *
        (phaseDiagonal w * actualFlatnessCoefficient k x * phaseDiagonal (-(w : ℂ))) := by
  have hi := (branchGauge_inverse (slitPlane_ne_zero (verticalPhase_slit w))).1
  calc
    _ = branchGaugeInv (actualPhaseInverse x w) *
        (actualEntireMatrix k x (actualPhaseInverse x w) * actualFlatnessCoefficient k x) *
          phaseDiagonal (-(w : ℂ)) := by
      simp only [actualNormalizedDeformationDefect, actualEntireMatrix,
        mul_assoc, actualFlatnessCoefficient_factor]
    _ = _ := by
      rw [actualEntireMatrix_matches, actualPhaseMatrix, actualGF, verticalAmbient_apply]
      calc
        _ = (branchGaugeInv (actualPhaseInverse x w) * branchGauge (actualPhaseInverse x w)) *
            infinityF5 k x (actualPhaseInverse x w) * actualVerticalMatrix k x w *
              (phaseDiagonal w * actualFlatnessCoefficient k x * phaseDiagonal (-(w : ℂ))) := by
          noncomm_ring
        _ = _ := by rw [hi, one_mul]

lemma mat2_inverse_product_factor {F W FI WI N P : Mat2}
    (hN : N = F * W * P) (hF : FI * F = 1) (hW : WI * W = 1) : WI * FI * N = P := by
  rw [hN]
  calc
    _ = WI * (FI * F) * W * P := by noncomm_ring
    _ = P := by rw [hF, mul_one, hW, one_mul]

lemma actualFlatnessCoefficient_imaginary_bound {k : ℤ} {x : ℂ} {ρ : ℝ}
    (hρ : verticalRadius k x < ρ) :
    ‖actualFlatnessCoefficient k x‖ ≤ 48 *
      ‖actualNormalizedDeformationDefect k x ((ρ : ℂ) * I)‖ := by
  let w : VerticalDomain k x := ⟨(ρ : ℂ) * I, by simpa using hρ⟩
  let N := actualNormalizedDeformationDefect k x w
  let FI := infinityF5Inv k x (actualPhaseInverse x w)
  let WI := actualVerticalMatrixInverse k x w
  let P := phaseDiagonal w * actualFlatnessCoefficient k x * phaseDiagonal (-(w : ℂ))
  have hN := actualNormalizedDeformationDefect_factor k x w
  have hFI := infinityF5_inverse_tail (phaseInverse_annular_ready (vertical_domain_size w)).2.1
  have hWI := actualVerticalMatrix_inverse k x w
  have hEq : WI * FI * N = P := mat2_inverse_product_factor
    (F := infinityF5 k x (actualPhaseInverse x w)) (W := actualVerticalMatrix k x w)
    (FI := FI) (WI := WI) (N := N) (P := P) hN hFI.1 hWI.1
  calc
    _ = ‖P‖ := (imaginaryPhase_conjugate_norm ρ (actualFlatnessCoefficient k x)).symm
    _ = ‖WI * FI * N‖ := congrArg norm hEq.symm
    _ ≤ 2 * ‖WI * FI‖ * ‖N‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * (2 * ‖WI‖ * ‖FI‖) * ‖N‖ := by gcongr; exact mat2_norm_mul_le _ _
    _ ≤ 2 * (2 * 4 * 3) * ‖N‖ := by
      gcongr
      · exact actualVerticalMatrixInverse_norm k x w
      · exact hFI.2.2
    _ = _ := by ring

/-- A real nonempty infinity filter forces the SAME actual constant deformation defect to zero. -/
theorem actualFlatnessCoefficient_zero {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) : actualFlatnessCoefficient k x = 0 := by
  obtain ⟨C, T, _hC, hT, hN⟩ := exists_actual_normalized_defect_tail hx
  have hlim : Tendsto (fun ρ : ℝ => 48 * C * ρ ^ (-1 / 5 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).const_mul (48 * C)
  have hBound : ∀ᶠ ρ : ℝ in atTop, ‖actualFlatnessCoefficient k x‖ ≤
      48 * C * ρ ^ (-1 / 5 : ℝ) := by
    filter_upwards [eventually_gt_atTop (max T (verticalRadius k x))] with ρ hρ
    apply (actualFlatnessCoefficient_imaginary_bound ((le_max_right _ _).trans_lt hρ)).trans
    have hh := mul_le_mul_of_nonneg_left (hN ρ ((le_max_left _ _).trans_lt hρ))
      (by norm_num : (0 : ℝ) ≤ 48)
    convert! hh using 1; ring
  exact norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hBound) (norm_nonneg _))

theorem actualVerticalCoefficient_parameter_equation {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    deriv (actualVerticalCoefficient k) x = actualLaxB k 0 x * actualVerticalCoefficient k x := by
  have he := actualFlatnessCoefficient_factor k x
  rw [actualFlatnessCoefficient_zero hx, mul_zero] at he
  exact sub_eq_zero.mp he.symm

theorem actualEntireMatrix_hasDerivAt_deformation {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasDerivAt (fun z => actualEntireMatrix k z lam)
      (actualLaxB k lam x * actualEntireMatrix k x lam) x := by
  have he := actualEntireMatrix_parameter_hasDerivAt hx lam
  rw [actualVerticalCoefficient_parameter_equation hx, sub_self, mul_zero, add_zero] at he
  exact he

/-- The SAME entire frame satisfies BOTH actual Lax equations, with det=-1 and its inverse. -/
theorem actual_same_entire_lax_frame (k : ℤ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) :
    HasDerivAt (actualVerticalCoefficient k)
      (actualLaxB k 0 x * actualVerticalCoefficient k x) x ∧
    AnalyticOnNhd ℂ (actualEntireMatrix k x) univ ∧ ∀ lam : ℂ,
      HasDerivAt (actualEntireMatrix k x) (actualLaxA k lam x * actualEntireMatrix k x lam) lam ∧
      HasDerivAt (fun z => actualEntireMatrix k z lam)
        (actualLaxB k lam x * actualEntireMatrix k x lam) x ∧
      Matrix.det (actualEntireMatrix k x lam) = -1 ∧
      actualEntireMatrixInverse k x lam * actualEntireMatrix k x lam = 1 ∧
      actualEntireMatrix k x lam * actualEntireMatrixInverse k x lam = 1 := by
  refine ⟨?_, actualEntireMatrix_entire k x, fun lam =>
    ⟨actualEntireMatrix_hasDerivAt k x lam, actualEntireMatrix_hasDerivAt_deformation hx lam,
      actualEntireMatrix_det k x lam, actualEntireMatrix_inverse k x lam⟩⟩
  rw [← actualVerticalCoefficient_parameter_equation hx]
  exact (actualVerticalCoefficient_parameter_analytic hx).differentiableAt.hasDerivAt

end WP.Analysis.PainleveVerticalActual

