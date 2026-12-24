import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSameEntireParameter

/-! True common-parameter leading tails, with Cauchy estimates at fixed phase. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveVerticalActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayColumnActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma verticalPhase_root_reciprocal {k : ℤ} {x : ℂ} (w : VerticalDomain k x) :
    ‖branchRoot (actualPhaseInverse x w)‖⁻¹ ≤ 2 * ‖(w : ℂ)‖ ^ (-1 / 5 : ℝ) := by
  have hr := phaseInverse_annular_ready (vertical_domain_size w)
  rw [actualPhaseInverse_root_slit (Or.inr (vertical_domain_im w).ne') hr.1]
  have hroot := (phaseRoot_norm_bounds hr.1).1
  have hw : 0 < ‖(w : ℂ)‖ :=
    (verticalRadius_bounds k x).1.trans_le
      (w.property.le.trans ((le_abs_self _).trans (abs_im_le_norm _)))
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

lemma exists_uniform_parameter_budgets {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) :
    ∃ r R M : ℝ, 0 < r ∧ 0 < R ∧ 0 < M ∧
      closedBall x (2 * r) ⊆ actualKapaevRegularSet k ∧
      ∀ z ∈ closedBall x (2 * r), verticalRadius k z < R ∧
        infinityFBound k z ≤ M ∧ phaseResidualBound k z ≤ M := by
  let R := verticalRadius k x + 1
  let M := 1 + infinityFBound k x + phaseResidualBound k x
  have hR : 0 < R := by dsimp [R]; linarith [(verticalRadius_bounds k x).1]
  have hM : 0 < M := by
    dsimp [M]
    linarith [infinityFBound_nonneg k x, phaseResidualBound_nonneg k x]
  have hF := (actualTailBounds_continuousAt hx).1
  have hL : ContinuousAt (phaseResidualBound k) x :=
    (actualTailBounds_continuousAt hx).2.const_mul 384
  have hFM : infinityFBound k x < M := by dsimp [M]; linarith [phaseResidualBound_nonneg k x]
  have hLM : phaseResidualBound k x < M := by dsimp [M]; linarith [infinityFBound_nonneg k x]
  have hReg : ∀ᶠ z in 𝓝 x, z ∈ actualKapaevRegularSet k :=
    (actualKapaevRegularSet_isOpen k).mem_nhds hx
  have hRad := (verticalRadius_continuousAt hx).eventually_lt_const
    (show verticalRadius k x < R by dsimp [R]; linarith)
  obtain ⟨e, he, hs⟩ := Metric.mem_nhds_iff.mp
    (hReg.and (hRad.and ((hF.eventually_lt_const hFM).and (hL.eventually_lt_const hLM))))
  let r : ℝ := e / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : closedBall x (2 * r) ⊆ ball x e :=
    closedBall_subset_ball (by dsimp [r]; linarith)
  refine ⟨r, R, M, hr, hR, hM, fun z hz => (hs (hsub hz)).1, ?_⟩
  intro z hz
  exact ⟨(hs (hsub hz)).2.1, (hs (hsub hz)).2.2.1.le, (hs (hsub hz)).2.2.2.le⟩

lemma norm_deriv_le_of_near_one {f : ℂ → Mat2} {U : Set ℂ} {x : ℂ} {r B : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hr : 0 < r)
    (hball : closedBall x r ⊆ U) (hb : ∀ z ∈ sphere x r, ‖f z - 1‖ ≤ B) :
    ‖deriv f x‖ ≤ B / r := by
  have hh := hf.sub (differentiableOn_const (c := (1 : Mat2)))
  change DifferentiableOn ℂ (fun z => f z - 1) U at hh
  have hc := Complex.norm_cderiv_le hr hb
  rw [Complex.cderiv_eq_deriv hU hh hr hball, deriv_sub_const] at hc
  exact hc

/-- Genuine uniform x-circle domination; the original leading tail already suffices. -/
theorem exists_actual_phase_parameter_derivative_tail {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    ∃ K T : ℝ, 0 < K ∧ 0 < T ∧ ∀ ρ : ℝ, T < ρ →
      verticalRadius k x < ((ρ : ℂ) * I).im ∧
      ‖deriv (fun z => infinityF5 k z (actualPhaseInverse z ((ρ : ℂ) * I))) x‖ ≤
        K * ρ ^ (-1 / 5 : ℝ) ∧
      ‖deriv (fun z => verticalAmbient k z (actualVerticalMatrix k z) ((ρ : ℂ) * I)) x‖ ≤
        K * ρ ^ (-1 / 5 : ℝ) := by
  obtain ⟨r, R, M, hr, hR, hM, hReg, hBudget⟩ := exists_uniform_parameter_budgets hx
  refine ⟨26 * M / r, R, by positivity, hR, ?_⟩
  intro ρ hρ
  have hρ0 : 0 < ρ := hR.trans hρ
  let w : ℂ := (ρ : ℂ) * I
  have hwIm : w.im = ρ := by simp [w]
  have hwNorm : ‖w‖ = ρ := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos hρ0]
  have hmem (z : ℂ) (hz : z ∈ closedBall x (2 * r)) : verticalRadius k z < w.im := by
    rw [hwIm]
    exact (hBudget z hz).1.trans hρ
  have hF : DifferentiableOn ℂ (fun z => infinityF5 k z (actualPhaseInverse z w))
      (ball x (2 * r)) := by
    intro z hz
    let v : VerticalDomain k z := ⟨w, hmem z (ball_subset_closedBall hz)⟩
    exact (infinityF5_path_analytic (hReg (ball_subset_closedBall hz))
      (phaseInverse_parameter_analytic (phaseInverse_annular_ready (vertical_domain_size v)).1)
      (verticalPhase_slit v)).differentiableAt.differentiableWithinAt
  have hW : DifferentiableOn ℂ
      (fun z => verticalAmbient k z (actualVerticalMatrix k z) w) (ball x (2 * r)) := by
    intro z hz
    exact (actualVerticalMatrix_parameter_analytic (hReg (ball_subset_closedBall hz))
      (hmem z (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt
  have hsmall : closedBall x r ⊆ ball x (2 * r) := closedBall_subset_ball (by linarith)
  have hdom (z : ℂ) (hz : z ∈ sphere x r) : z ∈ closedBall x (2 * r) :=
    ball_subset_closedBall (hsmall (sphere_subset_closedBall hz))
  have hbF : ∀ z ∈ sphere x r,
      ‖infinityF5 k z (actualPhaseInverse z w) - 1‖ ≤ 2 * M * ρ ^ (-1 / 5 : ℝ) := by
    intro z hz
    let v : VerticalDomain k z := ⟨w, hmem z (hdom z hz)⟩
    have ht := (infinityTail_large (phaseInverse_annular_ready (vertical_domain_size v)).2.1).1
    have hi := verticalPhase_root_reciprocal v
    rw [hwNorm] at hi
    apply (infinityF5_sub_one_bound ht).trans
    rw [div_eq_mul_inv]
    have hh := mul_le_mul (hBudget z (hdom z hz)).2.1 hi
      (inv_nonneg.mpr (norm_nonneg _)) hM.le
    convert! hh using 1; ring
  have hbW : ∀ z ∈ sphere x r,
      ‖verticalAmbient k z (actualVerticalMatrix k z) w - 1‖ ≤
        24 * M * ρ ^ (-1 / 5 : ℝ) := by
    intro z hz
    let v : VerticalDomain k z := ⟨w, hmem z (hdom z hz)⟩
    rw [show w = (v : ℂ) from rfl, verticalAmbient_apply]
    apply (actualVerticalMatrix_tail_bound k z v).trans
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

end WP.Analysis.PainleveVerticalActual
