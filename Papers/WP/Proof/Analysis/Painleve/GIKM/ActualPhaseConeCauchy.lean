import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualResidualDiagonalPrecision

/-! Actual Cauchy bounds on explicit strict phase subcones of the SAME original Omega. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

def phaseConeThreshold (k : ℤ) (x : ℂ) (η : ℝ) : ℝ :=
  max 1 (4 * (verticalRadius k x + 1) / η)

lemma phaseConeThreshold_pos (k : ℤ) (x : ℂ) (η : ℝ) : 0 < phaseConeThreshold k x η :=
  zero_lt_one.trans_le (le_max_left _ _)

lemma phaseCone_ball {k : ℤ} {x : ℂ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (w : VerticalDomain k x) (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (w : ℂ).im) :
    closedBall (w : ℂ) (η * ‖(w : ℂ)‖ / 4) ⊆ verticalHolomorphicDomain k x ∧
      ∀ u ∈ closedBall (w : ℂ) (η * ‖(w : ℂ)‖ / 4), ‖(w : ℂ)‖ / 2 ≤ ‖u‖ := by
  have hw1 : 1 ≤ ‖(w : ℂ)‖ := (le_max_left _ _).trans hT
  have hlarge : 4 * (verticalRadius k x + 1) ≤ η * ‖(w : ℂ)‖ := by
    have hd := (le_max_right _ _).trans hT
    exact (div_le_iff₀ hη).mp hd |>.trans_eq (mul_comm _ _)
  have hr : η * ‖(w : ℂ)‖ / 4 ≤ ‖(w : ℂ)‖ / 4 := by
    nlinarith [norm_nonneg (w : ℂ)]
  constructor
  · intro u hu
    have hdist : ‖u - (w : ℂ)‖ ≤ η * ‖(w : ℂ)‖ / 4 := by
      simpa only [mem_closedBall, dist_eq_norm] using hu
    have hi := (abs_im_le_norm (u - (w : ℂ))).trans hdist
    rw [Complex.sub_im] at hi
    have hR := (verticalRadius_bounds k x).1
    change verticalRadius k x < u.im
    linarith [neg_le_of_abs_le hi]
  · intro u hu
    have hdist : ‖(w : ℂ) - u‖ ≤ η * ‖(w : ℂ)‖ / 4 := by
      simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hu
    have hnorm := norm_sub_norm_le (w : ℂ) u
    linarith

lemma phaseCone_shift {k : ℤ} {x : ℂ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (w : VerticalDomain k x) (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (w : ℂ).im) {s : ℝ} (hs : 0 ≤ s) :
    phaseConeThreshold k x η ≤ ‖(verticalShift k x w s : ℂ)‖ ∧
      η * ‖(verticalShift k x w s : ℂ)‖ ≤ (verticalShift k x w s : ℂ).im := by
  rw [verticalShift_eq w hs]
  refine ⟨hT.trans (vertical_norm_lower (vertical_domain_im w).le hs).1, ?_⟩
  have hn := norm_add_le (w : ℂ) ((s : ℂ) * I)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    Complex.norm_I, mul_one] at hn
  have hp := mul_le_mul_of_nonneg_left hn hη.le
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero]
  nlinarith

lemma half_norm_rpow_bound {u : ℝ} (hu : 0 ≤ u) :
    (u / 2) ^ (-1 / 5 : ℝ) ≤ 2 * u ^ (-1 / 5 : ℝ) := by
  have htwo : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 5 : ℝ) ≤ 1)
  have he : (2 : ℝ) ^ (-1 / 5 : ℝ) = ((2 : ℝ) ^ (1 / 5 : ℝ))⁻¹ := by
    rw [show (-1 / 5 : ℝ) = -(1 / 5 : ℝ) by ring, Real.rpow_neg (by norm_num)]
  rw [Real.div_rpow hu (by norm_num), he, div_inv_eq_mul]
  nlinarith [Real.rpow_nonneg hu (-1 / 5 : ℝ)]

theorem actualVerticalMatrix_deriv_cone_bound {k : ℤ} {x : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : VerticalDomain k x)
    (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (w : ℂ).im) :
    ‖deriv (verticalAmbient k x (actualVerticalMatrix k x)) (w : ℂ)‖ ≤
      (192 * phaseResidualBound k x / η) * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) := by
  let f : ℂ → Mat2 := fun u => verticalAmbient k x (actualVerticalMatrix k x) u - 1
  let r : ℝ := η * ‖(w : ℂ)‖ / 4
  have hw1 : 1 ≤ ‖(w : ℂ)‖ := (le_max_left _ _).trans hT
  have hw0 : 0 < ‖(w : ℂ)‖ := zero_lt_one.trans_le hw1
  have hr : 0 < r := by dsimp [r]; positivity
  have hb := phaseCone_ball hη hη1 w hT hc
  have hhol : DifferentiableOn ℂ f (verticalHolomorphicDomain k x) :=
    (actualVerticalMatrix_holomorphic k x).sub (differentiableOn_const _)
  have hbound : ∀ u ∈ sphere (w : ℂ) r,
      ‖f u‖ ≤ 48 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
    intro u hu
    have hmem := hb.1 (sphere_subset_closedBall hu)
    let v : VerticalDomain k x := ⟨u, hmem⟩
    have hn := hb.2 u (sphere_subset_closedBall hu)
    change ‖verticalAmbient k x (actualVerticalMatrix k x) (v : ℂ) - 1‖ ≤ _
    rw [verticalAmbient_apply]
    calc
      _ ≤ 24 * phaseResidualBound k x * ‖u‖ ^ (-1 / 5 : ℝ) :=
        actualVerticalMatrix_tail_bound k x v
      _ ≤ 24 * phaseResidualBound k x * (‖(w : ℂ)‖ / 2) ^ (-1 / 5 : ℝ) := by
        apply mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hn (by norm_num))
        exact mul_nonneg (by norm_num) (phaseResidualBound_nonneg k x)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (half_norm_rpow_bound (norm_nonneg (w : ℂ)))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (phaseResidualBound_nonneg k x))
        convert! hh using 1; ring
  have hD := Complex.norm_cderiv_le hr hbound
  rw [Complex.cderiv_eq_deriv (verticalHolomorphicDomain_isOpen k x) hhol hr hb.1] at hD
  change ‖deriv (fun u => verticalAmbient k x (actualVerticalMatrix k x) u - 1) (w : ℂ)‖ ≤ _ at hD
  rw [deriv_sub_const] at hD
  apply hD.trans_eq
  have hp : ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) / ‖(w : ℂ)‖ =
      ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) := by
    calc
      _ = ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) / ‖(w : ℂ)‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖(w : ℂ)‖ ^ ((-1 / 5 : ℝ) - 1) := (Real.rpow_sub hw0 _ _).symm
      _ = _ := by congr 1; norm_num
  rw [← hp]
  dsimp [r]
  field_simp [hη.ne', hw0.ne']
  ring

def offDiagonalBudget (k : ℤ) (x : ℂ) (η : ℝ) : ℝ :=
  (96 / η + 2) * phaseResidualBound k x

lemma offDiagonalBudget_nonneg (k : ℤ) (x : ℂ) {η : ℝ} (hη : 0 < η) :
    0 ≤ offDiagonalBudget k x η := by
  have hL := phaseResidualBound_nonneg k x
  unfold offDiagonalBudget
  positivity

lemma sigma3_commutator_offdiagonal (M : Mat2) {i j : Fin 2} (hij : i ≠ j) :
    ‖(sigma3 * M - M * sigma3) i j‖ = 2 * ‖M i j‖ := by
  have he : (sigma3 * M - M * sigma3) i j =
      (if i = 0 then (2 : ℂ) else -2) * M i j := by
    fin_cases i <;> fin_cases j <;>
      simp_all [sigma3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  rw [he, norm_mul]
  split_ifs <;> norm_num

theorem actualVerticalMatrix_offdiagonal_cone_bound {k : ℤ} {x : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : VerticalDomain k x)
    (hT : phaseConeThreshold k x η ≤ ‖(w : ℂ)‖)
    (hc : η * ‖(w : ℂ)‖ ≤ (w : ℂ).im) {i j : Fin 2} (hij : i ≠ j) :
    ‖actualVerticalMatrix k x w i j‖ ≤
      offDiagonalBudget k x η * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) := by
  let D := deriv (verticalAmbient k x (actualVerticalMatrix k x)) (w : ℂ)
  let S := pulledPhaseResidual k x w * actualVerticalMatrix k x w
  have hD := actualVerticalMatrix_deriv_cone_bound hη hη1 w hT hc
  have hL := phaseResidualBound_nonneg k x
  have hR := pulledPhaseResidual_bound_slit (Or.inr (vertical_domain_im w).ne')
    (vertical_domain_size w)
  have hW : ‖actualVerticalMatrix k x w‖ ≤ 2 :=
    (actualVerticalMatrix k x).norm_coe_le_norm w |>.trans (actualVerticalMatrix_norm k x)
  have hS : ‖S‖ ≤ 4 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) := by
    calc
      _ ≤ 2 * ‖pulledPhaseResidual k x w‖ * ‖actualVerticalMatrix k x w‖ :=
        mat2_norm_mul_le _ _
      _ ≤ 2 * (phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) * 2 := by gcongr
      _ = _ := by ring
  have heq : (sigma3 * actualVerticalMatrix k x w - actualVerticalMatrix k x w * sigma3) i j =
      D i j - S i j := by
    have he := congrArg (fun M : Mat2 => M i j) (actualVerticalMatrix_hasDerivAt k x w).deriv
    simp only [Matrix.add_apply] at he
    exact eq_sub_of_add_eq he.symm
  have hn : 2 * ‖actualVerticalMatrix k x w i j‖ ≤
      (192 * phaseResidualBound k x / η) * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) +
        4 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) := by
    rw [← sigma3_commutator_offdiagonal _ hij, heq]
    apply (norm_sub_le _ _).trans
    exact add_le_add
      (((norm_le_pi_norm _ _).trans (norm_le_pi_norm D _)).trans hD)
      (((norm_le_pi_norm _ _).trans (norm_le_pi_norm S _)).trans hS)
  have hs : (192 * phaseResidualBound k x / η) * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) +
      4 * phaseResidualBound k x * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ) =
      2 * (offDiagonalBudget k x η * ‖(w : ℂ)‖ ^ (-6 / 5 : ℝ)) := by
    unfold offDiagonalBudget
    ring
  rw [hs] at hn
  linarith only [hn]

end WP.Analysis.PainleveVerticalActual
