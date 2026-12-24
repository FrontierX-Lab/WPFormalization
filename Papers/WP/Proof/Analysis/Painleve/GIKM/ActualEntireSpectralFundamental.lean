import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralPicardBounds

/-! ONE actual entire spectral solution, normalized at zero and proved to have determinant one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveSpectralActual
open Complex Set Filter Metric Matrix
open PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

/-- This is one global sum, not radius-dependent selected solutions. -/
def actualSpectralPsi (k : ℤ) (x lam : ℂ) : Mat2 := ∑' n : ℕ, picardTerm k x n lam

lemma spectral_real_majorant_summable (a : ℝ) :
    Summable (fun n : ℕ => a ^ n / (n.factorial : ℝ)) :=
  (NormedSpace.expSeries_div_hasSum_exp a).summable

lemma picardTerm_disc_majorant (k : ℤ) (x : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) {lam : ℂ} (hLam : ‖lam‖ ≤ R) :
    ‖picardTerm k x n lam‖ ≤ (spectralBudget k x R * R) ^ n / (n.factorial : ℝ) := by
  apply (picardTerm_factorial_bound k x hR n lam hLam).trans
  rw [mul_pow]
  gcongr
  exact pow_nonneg (spectralBudget_nonneg k x hR) n

lemma picardTerm_summable (k : ℤ) (x lam : ℂ) : Summable (fun n => picardTerm k x n lam) := by
  apply Summable.of_norm_bounded (spectral_real_majorant_summable
    (spectralBudget k x ‖lam‖ * ‖lam‖))
  intro n
  exact picardTerm_disc_majorant k x (norm_nonneg lam) n le_rfl

lemma actualSpectralPsi_differentiableOn_ball (k : ℤ) (x : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    DifferentiableOn ℂ (actualSpectralPsi k x) (ball (0 : ℂ) R) := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    (spectral_real_majorant_summable (spectralBudget k x R * R))
    (fun n => (picardTerm_differentiable k x n).differentiableOn) isOpen_ball
  intro n lam hLam
  exact picardTerm_disc_majorant k x hR n
    (show ‖lam‖ ≤ R from (show ‖lam‖ < R by
      simpa only [mem_ball, dist_zero_right] using hLam).le)

lemma actualSpectralPsi_differentiable (k : ℤ) (x : ℂ) :
    Differentiable ℂ (actualSpectralPsi k x) := by
  intro lam
  have hR : 0 ≤ ‖lam‖ + 1 := by positivity
  apply (actualSpectralPsi_differentiableOn_ball k x hR).differentiableAt
  apply isOpen_ball.mem_nhds
  simpa only [mem_ball, dist_zero_right] using lt_add_one ‖lam‖

/-- The actual series is entire in lambda, for each fixed actual deformation parameter. -/
theorem actualSpectralPsi_entire (k : ℤ) (x : ℂ) :
    AnalyticOnNhd ℂ (actualSpectralPsi k x) univ :=
  (actualSpectralPsi_differentiable k x).differentiableOn.analyticOnNhd isOpen_univ

lemma actualSpectralPsi_zero (k : ℤ) (x : ℂ) : actualSpectralPsi k x 0 = 1 := by
  unfold actualSpectralPsi
  rw [tsum_eq_single 0]
  · exact picardTerm_zero k x 0
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact picardTerm_succ_at_zero k x n

/-- Left matrix multiplication commutes with this ACTUAL convergent series, entry by entry. -/
lemma picardTerm_mul_hasSum (k : ℤ) (x lam : ℂ) (A : Mat2) :
    HasSum (fun n => A * picardTerm k x n lam) (A * actualSpectralPsi k x lam) := by
  have hs := (picardTerm_summable k x lam).hasSum
  apply Pi.hasSum.mpr
  intro i
  apply Pi.hasSum.mpr
  intro j
  have h₀ := (Pi.hasSum.mp (Pi.hasSum.mp hs 0) j).mul_left (A i 0)
  have h₁ := (Pi.hasSum.mp (Pi.hasSum.mp hs 1) j).mul_left (A i 1)
  simpa only [actualSpectralPsi, Matrix.mul_apply, Fin.sum_univ_two] using h₀.add h₁

/-- The whole spectral ODE is proved from the locally uniformly convergent actual polynomials. -/
theorem actualSpectralPsi_hasDerivAt (k : ℤ) (x lam : ℂ) :
    HasDerivAt (actualSpectralPsi k x) (actualLaxA k lam x * actualSpectralPsi k x lam) lam := by
  let R := ‖lam‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hLam : lam ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right] using lt_add_one ‖lam‖
  have hD := Complex.hasSum_deriv_of_summable_norm
    (spectral_real_majorant_summable (spectralBudget k x R * R))
    (fun n => (picardTerm_differentiable k x n).differentiableOn) isOpen_ball
    (fun n z hz => picardTerm_disc_majorant k x hR n (by
      exact (show ‖z‖ < R by simpa only [mem_ball, dist_zero_right] using hz).le)) hLam
  have hTail : HasSum (fun n => deriv (picardTerm k x (n + 1)) lam)
      (actualLaxA k lam x * actualSpectralPsi k x lam) := by
    convert picardTerm_mul_hasSum k x lam (actualLaxA k lam x) using 1
    funext n
    exact (picardTerm_succ_hasDerivAt k x n lam).deriv
  have hZero : deriv (picardTerm k x 0) lam = 0 := by
    have he : picardTerm k x 0 = (fun _ : ℂ => (1 : Mat2)) :=
      funext (fun z => picardTerm_zero k x z)
    rw [he]
    exact deriv_const _ _
  have hTotal := HasSum.zero_add
    (f := fun n => deriv (picardTerm k x n) lam) hTail
  rw [hZero, zero_add] at hTotal
  have he : deriv (actualSpectralPsi k x) lam =
      actualLaxA k lam x * actualSpectralPsi k x lam := hD.unique hTotal
  rw [← he]
  exact (actualSpectralPsi_differentiable k x lam).hasDerivAt

/-- No determinant differentiation axiom or invertibility input is used. -/
lemma actualSpectralPsi_det_hasDerivAt (k : ℤ) (x lam : ℂ) :
    HasDerivAt (fun z => Matrix.det (actualSpectralPsi k x z)) 0 lam := by
  have hd := actualSpectralPsi_hasDerivAt k x lam
  have h (i j : Fin 2) : HasDerivAt (fun z => actualSpectralPsi k x z i j)
      ((actualLaxA k lam x * actualSpectralPsi k x lam) i j) lam :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  have hh : HasDerivAt (fun z => actualSpectralPsi k x z 0 0 * actualSpectralPsi k x z 1 1 -
      actualSpectralPsi k x z 0 1 * actualSpectralPsi k x z 1 0) 0 lam := by
    apply (((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))).congr_deriv
    simp [actualLaxA, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  simpa only [Matrix.det_fin_two] using hh

/-- The actual normalized fundamental matrix has determinant ONE on the WHOLE spectral plane. -/
theorem actualSpectralPsi_det_one (k : ℤ) (x lam : ℂ) :
    Matrix.det (actualSpectralPsi k x lam) = 1 := by
  have he := is_const_of_deriv_eq_zero
    (fun z => (actualSpectralPsi_det_hasDerivAt k x z).differentiableAt)
    (fun z => (actualSpectralPsi_det_hasDerivAt k x z).deriv) lam 0
  simpa only [actualSpectralPsi_zero, Matrix.det_one] using he

/-- A genuine realized fundamental matrix at every actual regular x; no spectral-data input. -/
theorem exists_actual_spectral_fundamental (k : ℤ) (x : actualKapaevRegularSet k) :
    ∃ Ψ : ℂ → Mat2, AnalyticOnNhd ℂ Ψ univ ∧ Ψ 0 = 1 ∧
      (∀ lam : ℂ, HasDerivAt Ψ (actualLaxA k lam x * Ψ lam) lam) ∧
      (∀ lam : ℂ, Matrix.det (Ψ lam) = 1) :=
  ⟨actualSpectralPsi k x, actualSpectralPsi_entire k x, actualSpectralPsi_zero k x,
    actualSpectralPsi_hasDerivAt k x, actualSpectralPsi_det_one k x⟩

end WP.Analysis.PainleveSpectralActual
