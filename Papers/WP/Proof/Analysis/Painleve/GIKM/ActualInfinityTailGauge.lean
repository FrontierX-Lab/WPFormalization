import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualInfinityLaurentResidual

/-! Actual tail invertibility and honest residual bounds in the original elementwise norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveInfinityActual
open Complex Set Filter Metric Matrix
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open scoped Topology Matrix.Norms.Elementwise

def infinityFBound (k : ℤ) (x : ℂ) : ℝ := ∑ i : Fin 5, ‖infinityFCoefficient k x i‖
def infinityEBound (k : ℤ) (x : ℂ) : ℝ := ∑ i : Fin 5, ‖infinityECoefficient k x i‖
def infinityTailRadius (k : ℤ) (x : ℂ) : ℝ := (8 * (infinityFBound k x + 1)) ^ 2

def infinityF5Inv (k : ℤ) (x lam : ℂ) : Mat2 :=
  (Matrix.det (infinityF5 k x lam))⁻¹ • Matrix.adjugate (infinityF5 k x lam)

def infinityR5 (k : ℤ) (x lam : ℂ) : Mat2 :=
  infinityF5Inv k x lam * infinityE5 k x lam

lemma infinityFBound_nonneg (k : ℤ) (x : ℂ) : 0 ≤ infinityFBound k x :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma infinityEBound_nonneg (k : ℤ) (x : ℂ) : 0 ≤ infinityEBound k x :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma branchRoot_norm_sq (lam : ℂ) : ‖branchRoot lam‖ ^ 2 = ‖lam‖ := by
  rw [← norm_pow, branchRoot_sq]

lemma infinityTail_large {k : ℤ} {x lam : ℂ}
    (hlam : infinityTailRadius k x ≤ ‖lam‖) :
    1 ≤ ‖branchRoot lam‖ ∧ 8 * (infinityFBound k x + 1) ≤ ‖branchRoot lam‖ := by
  have hb := infinityFBound_nonneg k x
  have ht := norm_nonneg (branchRoot lam)
  have he := branchRoot_norm_sq lam
  dsimp [infinityTailRadius] at hlam
  constructor <;> nlinarith

lemma infinityF5_sub_one_bound {k : ℤ} {x lam : ℂ} (ht : 1 ≤ ‖branchRoot lam‖) :
    ‖infinityF5 k x lam - 1‖ ≤ infinityFBound k x / ‖branchRoot lam‖ := by
  have hr : 0 < ‖branchRoot lam‖ := lt_of_lt_of_le zero_lt_one ht
  simp only [infinityF5, add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : Fin 5, ‖infinityFCoefficient k x i‖ / ‖branchRoot lam‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, norm_inv, norm_pow, inv_mul_eq_div]
      apply div_le_div_of_nonneg_left (norm_nonneg _) hr
      calc
        ‖branchRoot lam‖ = ‖branchRoot lam‖ * 1 := (mul_one _).symm
        _ ≤ ‖branchRoot lam‖ * ‖branchRoot lam‖ ^ i.val :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ ht) hr.le
        _ = _ := by rw [pow_succ]; ring
    _ = _ := by rw [← Finset.sum_div]; rfl

lemma infinityE5_tail_bound {k : ℤ} {x lam : ℂ} (hlam : lam ≠ 0)
    (ht : 1 ≤ ‖branchRoot lam‖) :
    ‖infinityE5 k x lam‖ ≤ infinityEBound k x / ‖branchRoot lam‖ ^ 3 := by
  have hr : 0 < ‖branchRoot lam‖ := lt_of_lt_of_le zero_lt_one ht
  rw [infinityE5_exact_laurent k x hlam]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : Fin 5, ‖infinityECoefficient k x i‖ / ‖branchRoot lam‖ ^ 3 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, norm_inv, norm_pow, inv_mul_eq_div]
      apply div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hr _)
      rw [pow_add]
      exact le_mul_of_one_le_left (pow_nonneg hr.le _) (one_le_pow₀ ht)
    _ = _ := by rw [← Finset.sum_div]; rfl

lemma mat2_det_close_one {F : Mat2} (hF : ‖F - 1‖ ≤ 1 / 8) :
    ‖Matrix.det F - 1‖ ≤ 1 / 2 := by
  let D := F - 1
  have h (i j : Fin 2) : ‖D i j‖ ≤ 1 / 8 :=
    (norm_le_pi_norm (D i) j).trans ((norm_le_pi_norm D i).trans hF)
  have he : Matrix.det F - 1 = D 0 0 + D 1 1 + D 0 0 * D 1 1 - D 0 1 * D 1 0 := by
    dsimp [D]
    simp [Matrix.det_fin_two]
    ring
  rw [he]
  calc
    _ ≤ ‖D 0 0 + D 1 1 + D 0 0 * D 1 1‖ + ‖D 0 1 * D 1 0‖ := norm_sub_le _ _
    _ ≤ ‖D 0 0 + D 1 1‖ + ‖D 0 0 * D 1 1‖ + ‖D 0 1 * D 1 0‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖D 0 0‖ + ‖D 1 1‖) + ‖D 0 0 * D 1 1‖ + ‖D 0 1 * D 1 0‖ :=
      add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ = (‖D 0 0‖ + ‖D 1 1‖) + ‖D 0 0‖ * ‖D 1 1‖ + ‖D 0 1‖ * ‖D 1 0‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ (1 / 8 + 1 / 8) + (1 / 8) * (1 / 8) + (1 / 8) * (1 / 8) := by
      gcongr <;> exact h _ _
    _ ≤ _ := by norm_num

lemma mat2_adjugate_norm_le (F : Mat2) : ‖Matrix.adjugate F‖ ≤ ‖F‖ := by
  rw [Matrix.adjugate_fin_two]
  apply (Matrix.norm_le_iff (norm_nonneg F)).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · change ‖F 1 1‖ ≤ ‖F‖
    exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm F _)
  · change ‖-F 0 1‖ ≤ ‖F‖
    rw [norm_neg]
    exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm F _)
  · change ‖-F 1 0‖ ≤ ‖F‖
    rw [norm_neg]
    exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm F _)
  · change ‖F 0 0‖ ≤ ‖F‖
    exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm F _)

/-- Both actual inverse identities and the uniform inverse norm follow from a TRUE tail estimate. -/
theorem infinityF5_inverse_tail {k : ℤ} {x lam : ℂ}
    (hlam : infinityTailRadius k x ≤ ‖lam‖) :
    infinityF5Inv k x lam * infinityF5 k x lam = 1 ∧
      infinityF5 k x lam * infinityF5Inv k x lam = 1 ∧ ‖infinityF5Inv k x lam‖ ≤ 3 := by
  obtain ⟨ht, hlarge⟩ := infinityTail_large hlam
  have hr : 0 < ‖branchRoot lam‖ := lt_of_lt_of_le zero_lt_one ht
  have hsmall : ‖infinityF5 k x lam - 1‖ ≤ 1 / 8 := by
    apply (infinityF5_sub_one_bound ht).trans
    apply (div_le_iff₀ hr).mpr
    linarith
  have hd := mat2_det_close_one hsmall
  have hlower : 1 / 2 ≤ ‖Matrix.det (infinityF5 k x lam)‖ := by
    have he := norm_sub_norm_le (1 : ℂ) (Matrix.det (infinityF5 k x lam))
    rw [norm_one, norm_sub_rev] at he
    linarith
  have hdet : Matrix.det (infinityF5 k x lam) ≠ 0 := by
    intro hz
    simp only [hz, norm_zero] at hlower
    norm_num at hlower
  have hnorm : ‖infinityF5 k x lam‖ ≤ 3 / 2 := by
    have he : infinityF5 k x lam = (infinityF5 k x lam - 1) + 1 := by abel
    calc
      _ = ‖(infinityF5 k x lam - 1) + 1‖ := congrArg norm he
      _ ≤ ‖infinityF5 k x lam - 1‖ + ‖(1 : Mat2)‖ := norm_add_le _ _
      _ ≤ 1 / 8 + 1 := add_le_add hsmall (by simp)
      _ ≤ _ := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [infinityF5Inv, smul_mul_assoc, Matrix.adjugate_mul, smul_smul]
    rw [inv_mul_cancel₀ hdet, one_smul]
  · simp only [infinityF5Inv, mul_smul_comm, Matrix.mul_adjugate, smul_smul]
    rw [inv_mul_cancel₀ hdet, one_smul]
  · rw [infinityF5Inv, norm_smul, norm_inv]
    have hInv : ‖Matrix.det (infinityF5 k x lam)‖⁻¹ ≤ 2 := by
      apply (inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hlower)).mpr
      linarith
    calc
      _ ≤ 2 * (3 / 2) := mul_le_mul hInv ((mat2_adjugate_norm_le _).trans hnorm)
        (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num

lemma branchRoot_norm_inv_cube (lam : ℂ) :
    (‖branchRoot lam‖ ^ 3)⁻¹ = ‖lam‖ ^ (-3 / 2 : ℝ) := by
  calc
    _ = ‖branchRoot lam‖ ^ (-3 : ℝ) := by
      rw [Real.rpow_neg (norm_nonneg _)]
      norm_num
    _ = (‖branchRoot lam‖ ^ 2) ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg _)]
      norm_num
    _ = _ := by rw [branchRoot_norm_sq]

/-- Fixed-x constants are actual finite coefficient norms, independent of lambda/angle. -/
theorem infinityR5_uniform_tail_bound {k : ℤ} {x lam : ℂ} (h0 : lam ≠ 0)
    (hlam : infinityTailRadius k x ≤ ‖lam‖) :
    ‖infinityR5 k x lam‖ ≤ (6 * infinityEBound k x) * ‖lam‖ ^ (-3 / 2 : ℝ) := by
  have ht := (infinityTail_large hlam).1
  have hi := (infinityF5_inverse_tail hlam).2.2
  have he := infinityE5_tail_bound (k := k) (x := x) h0 ht
  calc
    _ ≤ 2 * ‖infinityF5Inv k x lam‖ * ‖infinityE5 k x lam‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * 3 * (infinityEBound k x / ‖branchRoot lam‖ ^ 3) := by gcongr
    _ = (6 * infinityEBound k x) * (‖branchRoot lam‖ ^ 3)⁻¹ := by ring
    _ = _ := by rw [branchRoot_norm_inv_cube]

/-- A genuine fixed-x tail normal form, without a desired sector solution or bound input. -/
theorem exists_actual_infinity_tail (k : ℤ) {x : ℂ}
    (_hx : x ∈ actualKapaevRegularSet k) :
    ∃ R L : ℝ, 0 < R ∧ 0 ≤ L ∧ ∀ lam ∈ slitPlane, R ≤ ‖lam‖ →
      infinityF5Inv k x lam * infinityF5 k x lam = 1 ∧
      infinityF5 k x lam * infinityF5Inv k x lam = 1 ∧
      ‖infinityR5 k x lam‖ ≤ L * ‖lam‖ ^ (-3 / 2 : ℝ) := by
  refine ⟨infinityTailRadius k x, 6 * infinityEBound k x, ?_, ?_, ?_⟩
  · have hb := infinityFBound_nonneg k x
    dsimp [infinityTailRadius]
    positivity
  · exact mul_nonneg (by norm_num) (infinityEBound_nonneg k x)
  · intro lam hslit hlarge
    exact ⟨(infinityF5_inverse_tail hlarge).1,
      (infinityF5_inverse_tail hlarge).2.1,
      infinityR5_uniform_tail_bound (slitPlane_ne_zero hslit) hlarge⟩

lemma mat2_det_hasDerivAt {F : ℂ → Mat2} {D : Mat2} {lam : ℂ}
    (hF : HasDerivAt F D lam) :
    HasDerivAt (fun z => Matrix.det (F z))
      (D 0 0 * F lam 1 1 + F lam 0 0 * D 1 1 -
        (D 0 1 * F lam 1 0 + F lam 0 1 * D 1 0)) lam := by
  have h i j := hasDerivAt_pi.mp (hasDerivAt_pi.mp hF i) j
  convert! ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0)) using 1
  funext z
  exact Matrix.det_fin_two (F z)

lemma mat2_adjugate_hasDerivAt {F : ℂ → Mat2} {D : Mat2} {lam : ℂ}
    (hF : HasDerivAt F D lam) :
    HasDerivAt (fun z => Matrix.adjugate (F z)) (Matrix.adjugate D) lam := by
  simp only [Matrix.adjugate_fin_two]
  have h i j := hasDerivAt_pi.mp (hasDerivAt_pi.mp hF i) j
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun z => F z 1 1) (D 1 1) lam
    exact h 1 1
  · change HasDerivAt (fun z => -F z 0 1) (-D 0 1) lam
    exact (h 0 1).neg
  · change HasDerivAt (fun z => -F z 1 0) (-D 1 0) lam
    exact (h 1 0).neg
  · change HasDerivAt (fun z => F z 0 0) (D 0 0) lam
    exact h 0 0

lemma infinityF5Inv_inverse {k : ℤ} {x lam : ℂ}
    (hdet : Matrix.det (infinityF5 k x lam) ≠ 0) :
    infinityF5Inv k x lam * infinityF5 k x lam = 1 ∧
      infinityF5 k x lam * infinityF5Inv k x lam = 1 := by
  constructor
  · simp only [infinityF5Inv, smul_mul_assoc, Matrix.adjugate_mul, smul_smul]
    rw [inv_mul_cancel₀ hdet, one_smul]
  · simp only [infinityF5Inv, mul_smul_comm, Matrix.mul_adjugate, smul_smul]
    rw [inv_mul_cancel₀ hdet, one_smul]

lemma branchGaugeInv_differentiableAt {lam : ℂ} (hlam : lam ∈ slitPlane) :
    DifferentiableAt ℂ branchGaugeInv lam := by
  have hq := branchQuarter_hasDerivAt hlam
  have hi := hq.inv (branchQuarter_ne_zero (slitPlane_ne_zero hlam))
  have hd : HasDerivAt (fun z => !![(branchQuarter z)⁻¹, 0; 0, branchQuarter z])
      !![-(branchQuarter lam / (4 * lam)) / branchQuarter lam ^ 2, 0;
        0, branchQuarter lam / (4 * lam)] lam := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact hi
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hq
  have hp := mat2_hasDerivAt_mul (hasDerivAt_const lam infinityUnit) hd
  change DifferentiableAt ℂ (fun z => infinityUnit *
    !![(branchQuarter z)⁻¹, 0; 0, branchQuarter z]) lam
  exact hp.differentiableAt

/-- This is an actual transform of the OLD finite-normalized Psi, not a canonical infinity basis. -/
def actualInfinityZ (k : ℤ) (x lam : ℂ) : Mat2 :=
  infinityF5Inv k x lam * branchGaugeInv lam * actualSpectralPsi k x lam

lemma actualInfinityZ_differentiableAt {k : ℤ} {x lam : ℂ}
    (hslit : lam ∈ slitPlane) (hdet : Matrix.det (infinityF5 k x lam) ≠ 0) :
    DifferentiableAt ℂ (actualInfinityZ k x) lam := by
  have hF := infinityF5_hasDerivAt k x hslit
  have hd := mat2_det_hasDerivAt hF
  have hi := ((hd.inv hdet).smul (mat2_adjugate_hasDerivAt hF)).differentiableAt
  have hG := branchGaugeInv_differentiableAt hslit
  have hPsi := (actualSpectralPsi_hasDerivAt k x lam).differentiableAt
  exact (mat2_hasDerivAt_mul (mat2_hasDerivAt_mul hi.hasDerivAt hG.hasDerivAt)
    hPsi.hasDerivAt).differentiableAt

lemma actualInfinityZ_factorization {k : ℤ} {x lam : ℂ} (h0 : lam ≠ 0)
    (hdet : Matrix.det (infinityF5 k x lam) ≠ 0) :
    (branchGauge lam * infinityF5 k x lam) * actualInfinityZ k x lam =
      actualSpectralPsi k x lam := by
  have hF := (infinityF5Inv_inverse hdet).2
  have hG := (branchGauge_inverse h0).2
  calc
    _ = branchGauge lam * (infinityF5 k x lam * infinityF5Inv k x lam) *
        branchGaugeInv lam * actualSpectralPsi k x lam := by
      unfold actualInfinityZ
      noncomm_ring
    _ = _ := by rw [hF, mul_one, hG, one_mul]

/-- The SAME finite-normalized matrix has this actual transformed spectral equation. -/
theorem actualInfinityZ_hasDerivAt {k : ℤ} {x lam : ℂ} (hslit : lam ∈ slitPlane)
    (hdet : Matrix.det (infinityF5 k x lam) ≠ 0) :
    HasDerivAt (actualInfinityZ k x)
      (((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3 +
        infinityR5 k x lam) * actualInfinityZ k x lam) lam := by
  let H := fun z => branchGauge z * infinityF5 k x z
  let HD := deriv branchGauge lam * infinityF5 k x lam +
    branchGauge lam * infinityF5Derivative k x lam
  let D := (2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3
  have hH : HasDerivAt H HD lam := mat2_hasDerivAt_mul
    (branchGauge_hasDerivAt hslit).differentiableAt.hasDerivAt
    (infinityF5_hasDerivAt k x hslit)
  have hAG : actualLaxA k lam x * branchGauge lam = deriv branchGauge lam +
      branchGauge lam * branchCoefficient k x lam := by
    have hh := congrArg (fun M => branchGauge lam * M)
      (actual_branch_gauge_coefficient k x hslit)
    simp only [mul_sub, ← mul_assoc, (branchGauge_inverse (slitPlane_ne_zero hslit)).2,
      one_mul] at hh
    calc
      _ = (actualLaxA k lam x * branchGauge lam - deriv branchGauge lam) +
          deriv branchGauge lam := by abel
      _ = _ := by rw [hh]; abel
  have hFE : infinityF5 k x lam * infinityR5 k x lam = infinityE5 k x lam := by
    rw [infinityR5, ← mul_assoc, (infinityF5Inv_inverse hdet).2, one_mul]
  have hE : branchCoefficient k x lam * infinityF5 k x lam -
      infinityF5Derivative k x lam = infinityF5 k x lam * D + infinityE5 k x lam := by
    dsimp [D, infinityE5]
    abel
  have hNormal : actualLaxA k lam x * H lam = HD + H lam * (D + infinityR5 k x lam) := by
    calc
      _ = (deriv branchGauge lam + branchGauge lam * branchCoefficient k x lam) *
          infinityF5 k x lam := by dsimp [H]; rw [← mul_assoc, hAG]
      _ = HD + branchGauge lam *
          (branchCoefficient k x lam * infinityF5 k x lam - infinityF5Derivative k x lam) := by
        dsimp [HD]
        noncomm_ring
      _ = HD + branchGauge lam * (infinityF5 k x lam * D + infinityE5 k x lam) := by rw [hE]
      _ = HD + branchGauge lam *
          (infinityF5 k x lam * D + infinityF5 k x lam * infinityR5 k x lam) := by rw [hFE]
      _ = _ := by dsimp [H]; noncomm_ring
  have hZD := (actualInfinityZ_differentiableAt hslit hdet).hasDerivAt
  have heq : (fun z => H z * actualInfinityZ k x z) =ᶠ[𝓝 lam] actualSpectralPsi k x := by
    have hn := (mat2_det_hasDerivAt (infinityF5_hasDerivAt k x hslit)).continuousAt.eventually_ne
      hdet
    filter_upwards [hn, eventually_ne_nhds (slitPlane_ne_zero hslit)] with z hz hz0
    exact actualInfinityZ_factorization hz0 hz
  have hProd := mat2_hasDerivAt_mul hH hZD
  have hDer := hProd.unique ((actualSpectralPsi_hasDerivAt k x lam).congr_of_eventuallyEq heq)
  have hCancel : H lam * deriv (actualInfinityZ k x) lam =
      H lam * ((D + infinityR5 k x lam) * actualInfinityZ k x lam) := by
    apply add_left_cancel (a := HD * actualInfinityZ k x lam)
    calc
      _ = actualLaxA k lam x * actualSpectralPsi k x lam := hDer
      _ = _ := by
        rw [← actualInfinityZ_factorization (slitPlane_ne_zero hslit) hdet]
        change actualLaxA k lam x * (H lam * actualInfinityZ k x lam) = _
        rw [← mul_assoc, hNormal]
        noncomm_ring
  have hInv : (infinityF5Inv k x lam * branchGaugeInv lam) * H lam = 1 := by
    dsimp [H]
    rw [mul_assoc, ← mul_assoc (branchGaugeInv lam),
      (branchGauge_inverse (slitPlane_ne_zero hslit)).1, one_mul,
      (infinityF5Inv_inverse hdet).1]
  have hh := congrArg (fun M => (infinityF5Inv k x lam * branchGaugeInv lam) * M) hCancel
  apply hZD.congr_deriv
  simpa only [← mul_assoc, hInv, one_mul] using hh

def infinityExpMinus (x lam : ℂ) : Mat2 :=
  !![Complex.exp (-infinityTheta x lam), 0; 0, Complex.exp (infinityTheta x lam)]

/-- Still the OLD finite-I solution transformed: no infinity limit is built into this function. -/
def actualInfinityW (k : ℤ) (x lam : ℂ) : Mat2 :=
  actualInfinityZ k x lam * infinityExpMinus x lam

lemma infinityExpMinus_hasDerivAt (x : ℂ) {lam : ℂ} (hslit : lam ∈ slitPlane) :
    HasDerivAt (infinityExpMinus x)
      (-((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3) *
        infinityExpMinus x lam) lam := by
  have ht := infinityTheta_hasDerivAt x hslit
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · apply ht.neg.cexp.congr_deriv
    simp [infinityExpMinus, sigma3]
    ring
  · simpa [infinityExpMinus, sigma3] using (hasDerivAt_const lam (0 : ℂ))
  · simpa [infinityExpMinus, sigma3] using (hasDerivAt_const lam (0 : ℂ))
  · apply ht.cexp.congr_deriv
    simp [infinityExpMinus, sigma3]
    ring

/-- The essential theta COMMUTATOR is retained; small residual does not imply W tends to I. -/
theorem actualInfinityW_hasDerivAt {k : ℤ} {x lam : ℂ} (hslit : lam ∈ slitPlane)
    (hdet : Matrix.det (infinityF5 k x lam) ≠ 0) :
    HasDerivAt (actualInfinityW k x)
      (((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3) * actualInfinityW k x lam -
        actualInfinityW k x lam * ((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3) +
        infinityR5 k x lam * actualInfinityW k x lam) lam := by
  let D := (2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3
  have he : D * infinityExpMinus x lam = infinityExpMinus x lam * D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, infinityExpMinus, sigma3] <;> ring
  apply (mat2_hasDerivAt_mul (actualInfinityZ_hasDerivAt hslit hdet)
    (infinityExpMinus_hasDerivAt x hslit)).congr_deriv
  change ((D + infinityR5 k x lam) * actualInfinityZ k x lam) * infinityExpMinus x lam +
      actualInfinityZ k x lam * (-D * infinityExpMinus x lam) =
    D * (actualInfinityZ k x lam * infinityExpMinus x lam) -
      (actualInfinityZ k x lam * infinityExpMinus x lam) * D +
      infinityR5 k x lam * (actualInfinityZ k x lam * infinityExpMinus x lam)
  rw [neg_mul, he]
  noncomm_ring

/-- Large radius is INTERNALLY supplied from actual coefficients; no desired sector basis input. -/
theorem exists_actual_infinity_transformed_equation (k : ℤ) {x : ℂ}
    (_hx : x ∈ actualKapaevRegularSet k) :
    ∃ R L : ℝ, 0 < R ∧ 0 ≤ L ∧ ∀ lam ∈ slitPlane, R ≤ ‖lam‖ →
      HasDerivAt (actualInfinityW k x)
        (((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3) * actualInfinityW k x lam -
          actualInfinityW k x lam * ((2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) • sigma3) +
          infinityR5 k x lam * actualInfinityW k x lam) lam ∧
        ‖infinityR5 k x lam‖ ≤ L * ‖lam‖ ^ (-3 / 2 : ℝ) := by
  refine ⟨infinityTailRadius k x, 6 * infinityEBound k x, ?_, ?_, ?_⟩
  · have hb := infinityFBound_nonneg k x
    dsimp [infinityTailRadius]
    positivity
  · exact mul_nonneg (by norm_num) (infinityEBound_nonneg k x)
  · intro lam hslit hlarge
    have hd := congrArg Matrix.det (infinityF5_inverse_tail hlarge).2.1
    rw [Matrix.det_mul, Matrix.det_one] at hd
    have hdet : Matrix.det (infinityF5 k x lam) ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hd
      exact zero_ne_one hd
    exact ⟨actualInfinityW_hasDerivAt hslit hdet,
      infinityR5_uniform_tail_bound (slitPlane_ne_zero hslit) hlarge⟩

end WP.Analysis.PainleveInfinityActual
