import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedContourReconstruction

/-! The exact divided Lax frame is bounded near every finite contour junction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Metric Set PainleveKapaevActual PainleveInfinityActual
open PainleveVerticalActual PainleveSpectralActual
open scoped Matrix.Norms.Elementwise Topology

theorem norm_phaseDiagonal_le_exp_norm (v : ℂ) :
    ‖phaseDiagonal v‖ ≤ Real.exp ‖v‖ := by
  apply (Matrix.norm_le_iff (Real.exp_pos _).le).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [phaseDiagonal, Complex.norm_exp] using Real.exp_le_exp.mpr (Complex.re_le_norm v)
  · simpa [phaseDiagonal] using (Real.exp_pos ‖v‖).le
  · simpa [phaseDiagonal] using (Real.exp_pos ‖v‖).le
  · simpa [phaseDiagonal, Complex.norm_exp] using Real.exp_le_exp.mpr (Complex.re_le_norm (-v))

private theorem norm_kapaevG_on_disk {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : ‖z + 2 * (a : ℂ)‖ ≤ 4 * a) :
    ‖kapaevG a z‖ ≤ (4 / 5 : ℝ) * (1 + 4 * a) ^ 5 + 4 * a * (1 + 4 * a) ^ 3 := by
  let q := branchRoot (z + 2 * (a : ℂ))
  have hSq : ‖q‖ ^ 2 = ‖z + 2 * (a : ℂ)‖ := by
    rw [← norm_pow, branchRoot_sq]
  have hq : ‖q‖ ≤ 1 + 4 * a := by
    nlinarith [sq_nonneg (‖q‖ - 1), hSq, hz]
  rw [kapaevG_root_form]
  change ‖(4 / 5 : ℂ) * q ^ 5 - 4 * (a : ℂ) * q ^ 3‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_mul (4 * (a : ℂ)), norm_pow, norm_mul (4 : ℂ),
    norm_real, Real.norm_eq_abs, abs_of_pos ha]
  norm_num
  gcongr

private theorem exists_actualDeformedSpectralFrame_bound_on_compact {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, z ∉ kapaevDeformedSpectralContour a →
      ‖actualDeformedSpectralFrame a x z‖ ≤ C := by
  have hB (j : Fin 5) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      ‖actualCyclicUpperFrame (kapaevDeformedFrameIndex j) x z‖ ≤ C := by
    have hF : Continuous (actualCyclicUpperFrame (kapaevDeformedFrameIndex j) x) :=
      (show Differentiable ℂ (actualCyclicUpperFrame (kapaevDeformedFrameIndex j) x) from
        fun z => (actualCyclicUpperFrame_hasDerivAt _ hx z).differentiableAt).continuous
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩
  choose B hB₀ hB₁ using hB
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB₀ j), ?_⟩
  intro z hz hOff
  obtain ⟨j, hj⟩ := exists_kapaevDeformedSpectralSector_of_offContour ha hOff
  rw [actualDeformedSpectralFrame_eq ha x hj]
  exact (hB₁ j z hz).trans
    (Finset.single_le_sum (fun k _ => hB₀ k) (Finset.mem_univ j))

/-- Both sides of the divided frame are bounded on the original compact disk containing all junctions. -/
theorem exists_actualDividedCorrection_bound_on_junction_disk {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall (-2 * (a : ℂ)) (4 * a),
      z ∈ actualDividedOffSupport a ρ → ‖actualKapaevDeformedCorrection a ρ x z‖ ≤ C := by
  let K := closedBall (-2 * (a : ℂ)) (4 * a)
  have ha := h.positiveScale
  have hDisk (z : ℂ) (hz : z ∈ K) : ‖z + 2 * (a : ℂ)‖ ≤ 4 * a := by
    simpa only [K, mem_closedBall, dist_eq_norm, neg_mul, sub_neg_eq_add] using hz
  have hInner : ContinuousOn (actualDividedAiryBranch a x 0) K := by
    intro z hz
    exact (actualDividedAiryBranch_analyticAt ha hx 0
      ((hDisk z hz).trans_lt (by linarith))).continuousAt.continuousWithinAt
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hInner
  obtain ⟨D, hD, hDb⟩ := exists_actualDeformedSpectralFrame_bound_on_compact ha hx
    (K := K) hK
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)
  let B := (4 / 5 : ℝ) * (1 + 4 * a) ^ 5 + 4 * a * (1 + 4 * a) ^ 3
  let M := 8 * ‖U‖ * D * Real.exp B * (8 * ‖infinityUnit‖ * a)
  refine ⟨max C M, le_trans (by positivity : 0 ≤ M) (le_max_right _ _), ?_⟩
  intro z hz hOff
  have hS := actualDividedOffSupport_off_spectral hOff
  by_cases hi : ‖z + 2 * (a : ℂ)‖ < a * ρ
  · obtain ⟨j, hj⟩ := exists_airyCone_of_inside_offContour h hS hi
    have hzR : z.re < a := by
      have hzN := re_le_norm (z + 2 * (a : ℂ))
      norm_num [add_re, mul_re] at hzN
      have hScale : a * ρ ≤ a := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne ha.le
      linarith only [hzN, hi, hScale, ha]
    rw [actualDividedCircle_eq_inner_on_cone h hx hZero hzR hi j hj]
    exact (hC z hz).trans (le_max_left _ _)
  · have hI : 1 ≤ ‖z + 2 * (a : ℂ)‖ := h.physicalRadius.trans (le_of_not_gt hi)
    have hZ : z + 2 * (a : ℂ) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hI)
    have hInv := norm_branchGaugeInv_le_linear_radius hI
    have hI' : ‖branchGaugeInv (z + 2 * (a : ℂ))‖ ≤ 8 * ‖infinityUnit‖ * a := by
      refine hInv.trans ?_
      have h := mul_le_mul_of_nonneg_left (hDisk z hz)
        (show 0 ≤ 2 * ‖infinityUnit‖ by positivity)
      nlinarith only [h]
    have hPhase : ‖phaseDiagonal (-(kapaevG a z))‖ ≤ Real.exp B := by
      apply (norm_phaseDiagonal_le_exp_norm _).trans
      rw [norm_neg]
      exact Real.exp_le_exp.mpr (norm_kapaevG_on_disk ha (hDisk z hz))
    rw [actualKapaevDeformedCorrection, kapaevFiveComponentParametrix_eq_bare (le_of_not_gt hi),
      negative_adjugate_bareSaddle_eq hZ]
    change ‖U * actualDeformedSpectralFrame a x z *
      (phaseDiagonal (-(kapaevG a z)) * branchGaugeInv (z + 2 * (a : ℂ)))‖ ≤ max C M
    have hF := hDb z hz hS
    have hLeft : ‖U * actualDeformedSpectralFrame a x z‖ ≤ 2 * ‖U‖ * D :=
      (mat2_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hF (by positivity))
    have hRight : ‖phaseDiagonal (-(kapaevG a z)) * branchGaugeInv (z + 2 * (a : ℂ))‖ ≤
        2 * Real.exp B * (8 * ‖infinityUnit‖ * a) := by
      refine (mat2_norm_mul_le _ _).trans ?_
      gcongr
    refine (mat2_norm_mul_le _ _).trans (le_trans ?_ (le_max_right _ _))
    calc
      _ ≤ 2 * (2 * ‖U‖ * D) * (2 * Real.exp B * (8 * ‖infinityUnit‖ * a)) := by gcongr
      _ = M := by dsimp [M]; ring

end WP.Analysis.PainleveKapaevSaddleActual
