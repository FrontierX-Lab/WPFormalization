import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLowerParameterAnalyticity

/-! True common-x Cauchy tails and the exact lower moving-phase deformation defect. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveLowerActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayActual
open PainleveRayColumnActual PainleveVerticalActual PainleveCommonColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma lowerPhase_root_reciprocal {k : ℤ} {x : ℂ} (w : LowerDomain k x) :
    ‖branchRoot (actualPhaseInverse x w)‖⁻¹ ≤ 2 * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
  have hr := phaseInverse_annular_ready (lower_domain_size w)
  rw [actualPhaseInverse_root_slit (Or.inr (by have := lower_domain_im w; linarith)) hr.1]
  have hroot := (phaseRoot_norm_bounds hr.1).1
  have hw : 0 < ‖(w : ℂ)‖ :=
    (verticalRadius_bounds k x).1.trans_le
      (w.property.le.trans ((neg_le_abs _).trans (abs_im_le_norm _)))
  have hp : ‖(w : ℂ)‖ ^ (1 / 5 : ℝ) ≤ ‖phaseScale w‖ := by
    calc
      _ ≤ (5 / 4 * ‖(w : ℂ)‖) ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (by nlinarith [norm_nonneg (w : ℂ)]) (by norm_num)
      _ = _ := by simpa only [pow_one, Nat.cast_one] using (phaseScale_norm_power w 1).symm
  have hpos := Real.rpow_pos_of_pos hw (1 / 5 : ℝ)
  calc
    _ ≤ (‖(w : ℂ)‖ ^ (1 / 5 : ℝ) / 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    _ = _ := by
      rw [inv_div, show (-1 / 5 : ℝ) = -(1 / 5 : ℝ) by ring, Real.rpow_neg hw.le]
      rfl

/-- Genuine uniform x-circle domination; the original leading tail already suffices. -/
theorem exists_actual_lower_phase_parameter_derivative_tail {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    ∃ K T : ℝ, 0 < K ∧ 0 < T ∧ ∀ ρ : ℝ, T < ρ →
      verticalRadius k x < -(-((ρ : ℂ) * I)).im ∧
      ‖deriv (fun z => infinityF5 k z (actualPhaseInverse z (-((ρ : ℂ) * I)))) x‖ ≤
        K * ρ ^ (-1 / 5 : ℝ) ∧
      ‖deriv (fun z => lowerAmbient k z (actualLowerMatrix k z) (-((ρ : ℂ) * I))) x‖ ≤
        K * ρ ^ (-1 / 5 : ℝ) := by
  obtain ⟨r, R, M, hr, hR, hM, hReg, hBudget⟩ := exists_uniform_parameter_budgets hx
  refine ⟨26 * M / r, R, by positivity, hR, ?_⟩
  intro ρ hρ
  have hρ0 : 0 < ρ := hR.trans hρ
  let w : ℂ := -((ρ : ℂ) * I)
  have hwIm : -w.im = ρ := by simp [w]
  have hwNorm : ‖w‖ = ρ := by
    simp only [w, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos hρ0]
  have hmem (z : ℂ) (hz : z ∈ closedBall x (2 * r)) : verticalRadius k z < -w.im := by
    rw [hwIm]
    exact (hBudget z hz).1.trans hρ
  have hF : DifferentiableOn ℂ (fun z => infinityF5 k z (actualPhaseInverse z w))
      (ball x (2 * r)) := by
    intro z hz
    let v : LowerDomain k z := ⟨w, hmem z (ball_subset_closedBall hz)⟩
    exact (infinityF5_path_analytic (hReg (ball_subset_closedBall hz))
      (phaseInverse_parameter_analytic (phaseInverse_annular_ready (lower_domain_size v)).1)
      (lowerPhase_slit v)).differentiableAt.differentiableWithinAt
  have hW : DifferentiableOn ℂ
      (fun z => lowerAmbient k z (actualLowerMatrix k z) w) (ball x (2 * r)) := by
    intro z hz
    exact (actualLowerMatrix_parameter_analytic (hReg (ball_subset_closedBall hz))
      (hmem z (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt
  have hsmall : closedBall x r ⊆ ball x (2 * r) := closedBall_subset_ball (by linarith)
  have hdom (z : ℂ) (hz : z ∈ sphere x r) : z ∈ closedBall x (2 * r) :=
    ball_subset_closedBall (hsmall (sphere_subset_closedBall hz))
  have hbF : ∀ z ∈ sphere x r,
      ‖infinityF5 k z (actualPhaseInverse z w) - 1‖ ≤ 2 * M * ρ ^ (-1 / 5 : ℝ) := by
    intro z hz
    let v : LowerDomain k z := ⟨w, hmem z (hdom z hz)⟩
    have ht := (infinityTail_large (phaseInverse_annular_ready (lower_domain_size v)).2.1).1
    have hi := lowerPhase_root_reciprocal v
    rw [hwNorm] at hi
    apply (infinityF5_sub_one_bound ht).trans
    rw [div_eq_mul_inv]
    have hh := mul_le_mul (hBudget z (hdom z hz)).2.1 hi
      (inv_nonneg.mpr (norm_nonneg _)) hM.le
    convert! hh using 1; ring
  have hbW : ∀ z ∈ sphere x r,
      ‖lowerAmbient k z (actualLowerMatrix k z) w - 1‖ ≤
        24 * M * ρ ^ (-1 / 5 : ℝ) := by
    intro z hz
    let v : LowerDomain k z := ⟨w, hmem z (hdom z hz)⟩
    rw [show w = (v : ℂ) from rfl, lowerAmbient_apply]
    apply (actualLowerMatrix_tail_bound k z v).trans
    rw [hwNorm]
    gcongr
    exact (hBudget z (hdom z hz)).2.2
  have hFd := norm_deriv_le_of_near_one isOpen_ball hF hr hsmall hbF
  have hWd := norm_deriv_le_of_near_one isOpen_ball hW hr hsmall hbW
  refine ⟨hmem x (mem_closedBall_self (by positivity)), ?_, ?_⟩
  · apply hFd.trans
    apply (div_le_div_of_nonneg_right _ hr.le).trans_eq
      (by ring : 26 * M * ρ ^ (-1 / 5 : ℝ) / r = _)
    nlinarith [Real.rpow_nonneg hρ0.le (-1 / 5 : ℝ)]
  · apply hWd.trans
    apply (div_le_div_of_nonneg_right _ hr.le).trans_eq
      (by ring : 26 * M * ρ ^ (-1 / 5 : ℝ) / r = _)
    nlinarith [Real.rpow_nonneg hρ0.le (-1 / 5 : ℝ)]

lemma actualLowerEntireMatrix_path_hasDerivAt {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) :
    HasDerivAt (fun z => actualLowerEntireMatrix k z (g z))
      (deriv g x • (actualLaxA k (g x) x * actualLowerEntireMatrix k x (g x)) +
        actualLaxB k (g x) x * actualLowerEntireMatrix k x (g x) + actualSpectralPsi k x (g x) *
          (deriv (actualLowerCoefficient k) x -
            actualLaxB k 0 x * actualLowerCoefficient k x)) x := by
  have hQ : actualSpectralQ k x (g x) = actualLaxB k (g x) x * actualSpectralPsi k x (g x) -
      actualSpectralPsi k x (g x) * actualLaxB k 0 x :=
    (actualSpectralPsi_parameter_compatibility hx (g x)).deriv
  have hp := actualSpectralPsi_path_hasDerivAt hx hg
  rw [hQ] at hp
  have hc := (actualLowerCoefficient_parameter_analytic hx).differentiableAt.hasDerivAt
  apply (mat2_hasDerivAt_mul hp hc).congr_deriv
  simp only [actualLowerEntireMatrix]
  noncomm_ring

lemma lowerPhaseParameter_deriv_mul {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    (w : LowerDomain k x) :
    deriv (fun z => actualPhaseInverse z w) x *
        (2 * branchRoot (actualPhaseInverse x w) ^ 3 +
          x / (2 * branchRoot (actualPhaseInverse x w))) =
      -branchRoot (actualPhaseInverse x w) := by
  have hl := phaseInverse_parameter_analytic (phaseInverse_annular_ready (lower_domain_size w)).1
  have ht0 := branchRoot_ne_zero (slitPlane_ne_zero (lowerPhase_slit w))
  have ht := (branchRoot_hasDerivAt (lowerPhase_slit w)).scomp x hl.differentiableAt.hasDerivAt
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
    exact lowerPhase_theta (⟨w, hz⟩ : LowerDomain k z)
  have he := (hTheta.congr_of_eventuallyEq hNear.symm).unique (hasDerivAt_const x (w : ℂ))
  linear_combination he

lemma lowerPhaseParameter_deriv_norm {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k)
    (w : LowerDomain k x) :
    ‖deriv (fun z => actualPhaseInverse z w) x‖ ≤
      1 / ‖branchRoot (actualPhaseInverse x w)‖ ^ 2 := by
  have hr := phaseInverse_annular_ready (lower_domain_size w)
  have hs : (w : ℂ) ∈ slitPlane := Or.inr (by have := lower_domain_im w; linarith)
  have hp := phaseTheta_derivative_lower_slit hs hr.1 hr.2.2.2
  rw [← actualPhaseInverse_root_slit hs hr.1] at hp
  have ht : 0 < ‖branchRoot (actualPhaseInverse x w)‖ :=
    norm_pos_iff.mpr (branchRoot_ne_zero (slitPlane_ne_zero (lowerPhase_slit w)))
  have he := congrArg norm (lowerPhaseParameter_deriv_mul hx w)
  simp only [norm_mul, norm_neg] at he
  have hh := mul_le_mul_of_nonneg_left hp (norm_nonneg (deriv (fun z => actualPhaseInverse z w) x))
  rw [he] at hh
  apply (le_div_iff₀ (pow_pos ht 2)).mpr
  apply (mul_le_mul_iff_right₀ ht).mp
  convert! hh using 1 <;> ring


def actualLowerNormalizedDefect (k : ℤ) (x w : ℂ) : Mat2 :=
  branchGaugeInv (actualPhaseInverse x w) *
    (actualSpectralPsi k x (actualPhaseInverse x w) *
      (deriv (actualLowerCoefficient k) x - actualLaxB k 0 x * actualLowerCoefficient k x)) *
        phaseDiagonal (-w)

lemma actualLowerNormalizedDefect_identity {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (w : LowerDomain k x) :
    actualLowerNormalizedDefect k x w =
      deriv (fun z => infinityF5 k z (actualPhaseInverse z w)) x * actualLowerMatrix k x w +
        infinityF5 k x (actualPhaseInverse x w) *
          deriv (fun z => lowerAmbient k z (actualLowerMatrix k z) w) x -
        (deriv (fun z => actualPhaseInverse z w) x •
            branchCoefficient k x (actualPhaseInverse x w) +
          branchGaugeInv (actualPhaseInverse x w) * actualLaxB k (actualPhaseInverse x w) x *
            branchGauge (actualPhaseInverse x w)) *
          infinityF5 k x (actualPhaseInverse x w) * actualLowerMatrix k x w := by
  have hl := phaseInverse_parameter_analytic (phaseInverse_annular_ready (lower_domain_size w)).1
  have hG := (branchGauge_hasDerivAt (lowerPhase_slit w)).differentiableAt.hasDerivAt.scomp
    x hl.differentiableAt.hasDerivAt
  have hF := (infinityF5_path_analytic hx hl (lowerPhase_slit w)).differentiableAt.hasDerivAt
  have hW := (actualLowerMatrix_parameter_analytic hx w.property).differentiableAt.hasDerivAt
  have hProd := mat2_hasDerivAt_mul (mat2_hasDerivAt_mul (mat2_hasDerivAt_mul hG hF) hW)
    (hasDerivAt_const x (phaseDiagonal w))
  have hY := actualLowerEntireMatrix_path_hasDerivAt hx hl
  have hNear : (fun z => actualLowerEntireMatrix k z (actualPhaseInverse z w)) =ᶠ[𝓝 x]
      fun z => actualLowerPhaseMatrix k z w := by
    filter_upwards [(verticalRadius_continuousAt hx).eventually_lt_const w.property] with z hz
    exact actualLowerEntireMatrix_matches k z ⟨w, hz⟩
  have hDer := (hY.congr_of_eventuallyEq hNear.symm).unique hProd
  have hMatch := actualLowerEntireMatrix_matches k x w
  rw [hMatch, actualLowerPhaseMatrix, actualGF, lowerAmbient_apply] at hDer
  simp only [Function.comp_def, mul_zero, add_zero] at hDer
  exact normalized_phase_defect_algebra
    (branchGauge_inverse (slitPlane_ne_zero (lowerPhase_slit w))).1
    (phaseDiagonal_inverse w).1 (actual_branch_gauge_coefficient k x (lowerPhase_slit w)) hDer

end WP.Analysis.PainleveLowerActual
