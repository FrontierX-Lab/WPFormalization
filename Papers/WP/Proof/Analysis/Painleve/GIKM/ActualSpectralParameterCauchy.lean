import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralParameterPolynomial

/-! Actual local parameter discs give summable Cauchy bounds for the SAME Picard sequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveSpectralParameter
open Complex Set Filter Metric Matrix
open PainleveKapaevActual PainleveSpectralActual
open scoped Topology Matrix.Norms.Elementwise

lemma spectralCoefficient_analytic {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    AnalyticAt ℂ (spectralCoefficient k) x := by
  have hy := (actualKapaevY_analytic_iff k x).mpr hx
  have hv := hy.deriv
  apply AnalyticAt.pi
  intro a
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  fin_cases a <;> fin_cases i <;> fin_cases j
  · change AnalyticAt ℂ (fun z : ℂ => -deriv (actualKapaevY k) z) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => z + 2 * actualKapaevY k z ^ 2) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => -2 * actualKapaevY k z) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => deriv (actualKapaevY k) z) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => (0 : ℂ)) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => 2 * actualKapaevY k z) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => (2 : ℂ)) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => (0 : ℂ)) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => (0 : ℂ)) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => (2 : ℂ)) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => (0 : ℂ)) x
    fun_prop
  · change AnalyticAt ℂ (fun z : ℂ => (0 : ℂ)) x
    fun_prop

/-- A single actual closed disc bounds ALL three actual coefficient matrices. -/
theorem exists_actual_parameter_disc {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) :
    ∃ r B : ℝ, 0 < r ∧ 1 ≤ B ∧ closedBall x (2 * r) ⊆ actualKapaevRegularSet k ∧
      ∀ z ∈ closedBall x (2 * r), ∀ i : Fin 3, ‖spectralCoefficient k z i‖ ≤ B := by
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp (actualKapaevRegularSet_isOpen k) x hx
  let r := e / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hReg : closedBall x (2 * r) ⊆ actualKapaevRegularSet k := by
    apply Subset.trans (closedBall_subset_ball (by dsimp [r]; linarith)) hsub
  have hc : ContinuousOn (spectralCoefficient k) (closedBall x (2 * r)) :=
    fun z hz => (spectralCoefficient_analytic (hReg hz)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall x (2 * r)).exists_bound_of_continuousOn hc
  refine ⟨r, max B 1, hr, le_max_right _ _, hReg, ?_⟩
  intro z hz i
  exact (norm_le_pi_norm (spectralCoefficient k z) i).trans ((hB z hz).trans (le_max_left _ _))

/-- The factor TWO is the actual elementwise matrix-product cost. -/
def parameterBudget (B R : ℝ) : ℝ := 2 * B * (1 + R + R ^ 2)

lemma spectralBudget_le_parameterBudget {k : ℤ} {x : ℂ} {B R : ℝ} (hR : 0 ≤ R)
    (hB : ∀ i : Fin 3, ‖spectralCoefficient k x i‖ ≤ B) :
    spectralBudget k x R ≤ parameterBudget B R := by
  dsimp [spectralBudget, parameterBudget]
  calc
    _ ≤ 2 * (B + R * B + R ^ 2 * B) := by
      gcongr <;> exact hB _
    _ = _ := by ring

lemma picardTerm_uniform_majorant {k : ℤ} {x : ℂ} {B R : ℝ} (hR : 0 ≤ R)
    (hB : ∀ i : Fin 3, ‖spectralCoefficient k x i‖ ≤ B) (n : ℕ) {lam : ℂ}
    (hLam : ‖lam‖ ≤ R) :
    ‖picardTerm k x n lam‖ ≤ (parameterBudget B R * R) ^ n / (n.factorial : ℝ) := by
  apply (picardTerm_disc_majorant k x hR n hLam).trans
  gcongr
  · exact mul_nonneg (spectralBudget_nonneg k x hR) hR
  · exact spectralBudget_le_parameterBudget hR hB

/-- True Cauchy 2r-to-r estimate, uniform in x and lambda on the specified discs. -/
theorem picardParameterTerm_cauchy_bound {k : ℤ} {x : ℂ} {r B R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R)
    (hReg : closedBall x (2 * r) ⊆ actualKapaevRegularSet k)
    (hB : ∀ z ∈ closedBall x (2 * r), ∀ i : Fin 3, ‖spectralCoefficient k z i‖ ≤ B)
    {z : ℂ} (hz : z ∈ closedBall x r) (n : ℕ) {lam : ℂ} (hLam : ‖lam‖ ≤ R) :
    ‖picardParameterTerm k z n lam‖ ≤
      ((parameterBudget B R * R) ^ n / (n.factorial : ℝ)) / r := by
  have hsub : closedBall z r ⊆ closedBall x (2 * r) := by
    apply closedBall_subset_closedBall'
    have hd : dist z x ≤ r := mem_closedBall.mp hz
    linarith
  have hD := Complex.cderiv_eq_deriv (actualKapaevRegularSet_isOpen k)
    (picardTerm_analytic_parameter k n lam).differentiableOn hr (hsub.trans hReg)
  rw [(picardTerm_hasDerivAt_parameter (hReg (hsub (mem_closedBall_self hr.le))) n lam).deriv]
    at hD
  rw [← hD]
  apply Complex.norm_cderiv_le hr
  intro w hw
  exact picardTerm_uniform_majorant hR (hB w (hsub (sphere_subset_closedBall hw))) n hLam

/-- Q is literally the derivative of the PREVIOUSLY frozen Psi, not a replacement solution. -/
def actualSpectralQ (k : ℤ) (x lam : ℂ) : Mat2 :=
  deriv (fun z => actualSpectralPsi k z lam) x

lemma actualSpectralPsi_hasDerivAt_parameter {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasDerivAt (fun z => actualSpectralPsi k z lam) (actualSpectralQ k x lam) x := by
  obtain ⟨r, B, hr, _hB1, hReg, hB⟩ := exists_actual_parameter_disc hx
  have hDiff : DifferentiableOn ℂ (fun z => actualSpectralPsi k z lam) (ball x (2 * r)) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (spectral_real_majorant_summable (parameterBudget B ‖lam‖ * ‖lam‖))
      (fun n => (picardTerm_analytic_parameter k n lam).differentiableOn.mono
        ((ball_subset_closedBall).trans hReg)) isOpen_ball
    intro n z hz
    exact picardTerm_uniform_majorant (norm_nonneg lam) (hB z (ball_subset_closedBall hz)) n
      le_rfl
  exact (hDiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).hasDerivAt

lemma picardParameterTerm_hasSum {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasSum (fun n => picardParameterTerm k x n lam) (actualSpectralQ k x lam) := by
  obtain ⟨r, B, hr, _hB1, hReg, hB⟩ := exists_actual_parameter_disc hx
  have hs := Complex.hasSum_deriv_of_summable_norm
    (spectral_real_majorant_summable (parameterBudget B ‖lam‖ * ‖lam‖))
    (fun n => (picardTerm_analytic_parameter k n lam).differentiableOn.mono
      ((ball_subset_closedBall).trans hReg)) isOpen_ball
    (fun n z hz => picardTerm_uniform_majorant (norm_nonneg lam)
      (hB z (ball_subset_closedBall hz)) n le_rfl)
    (mem_ball_self (by positivity : 0 < 2 * r))
  change HasSum _ (actualSpectralQ k x lam) at hs
  exact hs.congr_fun (fun n => (picardTerm_hasDerivAt_parameter hx n lam).deriv.symm)

lemma mat2_mul_hasSum {f : ℕ → Mat2} {s : Mat2} (hs : HasSum f s) (A : Mat2) :
    HasSum (fun n => A * f n) (A * s) := by
  apply Pi.hasSum.mpr
  intro i
  apply Pi.hasSum.mpr
  intro j
  have h0 := (Pi.hasSum.mp (Pi.hasSum.mp hs 0) j).mul_left (A i 0)
  have h1 := (Pi.hasSum.mp (Pi.hasSum.mp hs 1) j).mul_left (A i 1)
  simpa only [Matrix.mul_apply, Fin.sum_univ_two] using h0.add h1

lemma actualSpectralQ_differentiable {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) : Differentiable ℂ (actualSpectralQ k x) := by
  intro lam
  obtain ⟨r, B, hr, _hB1, hReg, hB⟩ := exists_actual_parameter_disc hx
  let R := ‖lam‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hSumEq : (fun z => ∑' n, picardParameterTerm k x n z) = actualSpectralQ k x :=
    funext (fun z => (picardParameterTerm_hasSum hx z).tsum_eq)
  rw [← hSumEq]
  apply (Complex.differentiableOn_tsum_of_summable_norm (U := ball (0 : ℂ) R)
    ((spectral_real_majorant_summable (parameterBudget B R * R)).div_const r)
    (fun n => (picardParameterTerm_differentiable k x n).differentiableOn) isOpen_ball
    (fun n z hz => picardParameterTerm_cauchy_bound hr hR hReg hB
      (mem_closedBall_self hr.le) n (show ‖z‖ ≤ R from (show ‖z‖ < R by
        simpa only [mem_ball, dist_zero_right] using hz).le))).differentiableAt
  apply isOpen_ball.mem_nhds
  simpa only [mem_ball, dist_zero_right] using lt_add_one ‖lam‖

/-- The TRUE derivative of the SAME Psi satisfies the actual variational spectral equation. -/
theorem actualSpectralQ_hasDerivAt_spectral {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasDerivAt (actualSpectralQ k x)
      (deriv (fun z => actualLaxA k lam z) x * actualSpectralPsi k x lam +
        actualLaxA k lam x * actualSpectralQ k x lam) lam := by
  obtain ⟨r, B, hr, _hB1, hReg, hB⟩ := exists_actual_parameter_disc hx
  let R := ‖lam‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hLam : lam ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right] using lt_add_one ‖lam‖
  have hD := Complex.hasSum_deriv_of_summable_norm
    ((spectral_real_majorant_summable (parameterBudget B R * R)).div_const r)
    (fun n => (picardParameterTerm_differentiable k x n).differentiableOn) isOpen_ball
    (fun n z hz => picardParameterTerm_cauchy_bound hr hR hReg hB
      (mem_closedBall_self hr.le) n (show ‖z‖ ≤ R from (show ‖z‖ < R by
        simpa only [mem_ball, dist_zero_right] using hz).le)) hLam
  have hSumEq : (fun z => ∑' n, picardParameterTerm k x n z) = actualSpectralQ k x :=
    funext (fun z => (picardParameterTerm_hasSum hx z).tsum_eq)
  rw [hSumEq] at hD
  have hTail : HasSum (fun n => deriv (picardParameterTerm k x (n + 1)) lam)
      (deriv (fun z => actualLaxA k lam z) x * actualSpectralPsi k x lam +
        actualLaxA k lam x * actualSpectralQ k x lam) := by
    have he : (fun n => deriv (picardParameterTerm k x (n + 1)) lam) =
        fun n => deriv (fun z => actualLaxA k lam z) x * picardTerm k x n lam +
          actualLaxA k lam x * picardParameterTerm k x n lam :=
      funext (fun n => (picardParameterTerm_succ_hasDerivAt hx n lam).deriv)
    rw [he]
    exact (mat2_mul_hasSum (picardTerm_summable k x lam).hasSum
      (deriv (fun z => actualLaxA k lam z) x)).add
      (mat2_mul_hasSum (picardParameterTerm_hasSum hx lam) (actualLaxA k lam x))
  have hZero : deriv (picardParameterTerm k x 0) lam = 0 := by
    have he : picardParameterTerm k x 0 = fun _ : ℂ => (0 : Mat2) :=
      funext (fun z => picardParameterTerm_zero hx z)
    rw [he, deriv_const]
  have hTotal := HasSum.zero_add
    (f := fun n => deriv (picardParameterTerm k x n) lam) hTail
  rw [hZero, zero_add] at hTotal
  have he := hD.unique hTotal
  rw [← he]
  exact (actualSpectralQ_differentiable hx lam).hasDerivAt

lemma actualSpectralQ_zero (k : ℤ) (x : ℂ) : actualSpectralQ k x 0 = 0 := by
  have he : (fun z => actualSpectralPsi k z 0) = fun _ : ℂ => (1 : Mat2) :=
    funext (fun z => actualSpectralPsi_zero k z)
  unfold actualSpectralQ
  rw [he, deriv_const]

end WP.Analysis.PainleveSpectralParameter
