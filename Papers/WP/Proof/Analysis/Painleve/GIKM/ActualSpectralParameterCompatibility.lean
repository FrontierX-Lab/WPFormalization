import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralParameterCauchy

/-! The SAME normalized fundamental matrix has the corrected x-compatibility equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveSpectralParameter
open Complex Set Filter Metric Matrix
open PainleveKapaevActual PainleveSpectralActual
open scoped Topology Matrix.Norms.Elementwise

/-- Literal actual adjugate, with no chosen inverse or new fundamental solution. -/
def actualSpectralAdj (k : ℤ) (x lam : ℂ) : Mat2 :=
  !![actualSpectralPsi k x lam 1 1, -actualSpectralPsi k x lam 0 1;
    -actualSpectralPsi k x lam 1 0, actualSpectralPsi k x lam 0 0]

lemma actualSpectralAdj_eq_adjugate (k : ℤ) (x lam : ℂ) :
    actualSpectralAdj k x lam = Matrix.adjugate (actualSpectralPsi k x lam) := by
  rw [Matrix.adjugate_fin_two]
  rfl

lemma actualSpectralPsi_mul_adj (k : ℤ) (x lam : ℂ) :
    actualSpectralPsi k x lam * actualSpectralAdj k x lam = 1 := by
  rw [actualSpectralAdj_eq_adjugate, Matrix.mul_adjugate, actualSpectralPsi_det_one, one_smul]

lemma actualSpectralAdj_mul_psi (k : ℤ) (x lam : ℂ) :
    actualSpectralAdj k x lam * actualSpectralPsi k x lam = 1 := by
  rw [actualSpectralAdj_eq_adjugate, Matrix.adjugate_mul, actualSpectralPsi_det_one, one_smul]

lemma actualSpectralAdj_hasDerivAt (k : ℤ) (x lam : ℂ) :
    HasDerivAt (actualSpectralAdj k x) (-actualSpectralAdj k x lam * actualLaxA k lam x) lam := by
  have h (i j : Fin 2) := hasDerivAt_pi.mp
    (hasDerivAt_pi.mp (actualSpectralPsi_hasDerivAt k x lam) i) j
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · apply (h 1 1).congr_deriv
    simp [actualSpectralAdj, actualLaxA, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · apply (h 0 1).neg.congr_deriv
    simp [actualSpectralAdj, actualLaxA, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · apply (h 1 0).neg.congr_deriv
    simp [actualSpectralAdj, actualLaxA, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · apply (h 0 0).congr_deriv
    simp [actualSpectralAdj, actualLaxA, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Uniqueness is proved for the actual A by its actual det-one adjugate, not an ODE axiom. -/
theorem actualSpectral_zero_initial_unique (k : ℤ) (x : ℂ) {F : ℂ → Mat2}
    (hF : ∀ lam : ℂ, HasDerivAt F (actualLaxA k lam x * F lam) lam) (h0 : F 0 = 0) :
    ∀ lam : ℂ, F lam = 0 := by
  have hd (lam : ℂ) : HasDerivAt (fun z => actualSpectralAdj k x z * F z) 0 lam := by
    apply (mat2_hasDerivAt_mul (actualSpectralAdj_hasDerivAt k x lam) (hF lam)).congr_deriv
    simp only [neg_mul, mul_assoc, neg_add_cancel]
  intro lam
  have he := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) lam 0
  rw [h0, mul_zero] at he
  have hh := congrArg (fun m => actualSpectralPsi k x lam * m) he
  simpa only [← mul_assoc, actualSpectralPsi_mul_adj, one_mul, mul_zero] using hh

/-- The real compatibility defect uses the OLD Psi and its ACTUAL parameter derivative. -/
def actualSpectralV (k : ℤ) (x lam : ℂ) : Mat2 :=
  actualSpectralQ k x lam - actualLaxB k lam x * actualSpectralPsi k x lam +
    actualSpectralPsi k x lam * actualLaxB k 0 x

lemma actualSpectralV_zero (k : ℤ) (x : ℂ) : actualSpectralV k x 0 = 0 := by
  simp only [actualSpectralV, actualSpectralQ_zero, actualSpectralPsi_zero,
    mul_one, one_mul, zero_sub, neg_add_cancel]

lemma actualSpectralV_hasDerivAt {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasDerivAt (actualSpectralV k x) (actualLaxA k lam x * actualSpectralV k x lam) lam := by
  have hQ := actualSpectralQ_hasDerivAt_spectral hx lam
  have hB := (actualLaxB_hasDerivAt_lambda k x lam).differentiableAt.hasDerivAt
  have hPsi := actualSpectralPsi_hasDerivAt k x lam
  have hRight := mat2_hasDerivAt_mul hPsi (hasDerivAt_const lam (actualLaxB k 0 x))
  apply ((hQ.sub (mat2_hasDerivAt_mul hB hPsi)).add hRight).congr_deriv
  have hf := actualLax_flatness hx lam
  have hAx : deriv (fun z => actualLaxA k lam z) x =
      deriv (fun z => actualLaxB k z x) lam -
        actualLaxA k lam x * actualLaxB k lam x +
        actualLaxB k lam x * actualLaxA k lam x := by
    apply sub_eq_zero.mp
    calc
      _ = deriv (fun z => actualLaxA k lam z) x -
          deriv (fun z => actualLaxB k z x) lam +
            actualLaxA k lam x * actualLaxB k lam x -
            actualLaxB k lam x * actualLaxA k lam x := by abel
      _ = 0 := hf
  rw [hAx]
  simp only [actualSpectralV, mul_zero]
  noncomm_ring

/-- Correct x-equation for the SAME zero-normalized actual fundamental matrix. -/
theorem actualSpectralPsi_parameter_compatibility {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasDerivAt (fun z => actualSpectralPsi k z lam)
      (actualLaxB k lam x * actualSpectralPsi k x lam -
        actualSpectralPsi k x lam * actualLaxB k 0 x) x := by
  have hv := actualSpectral_zero_initial_unique k x
    (actualSpectralV_hasDerivAt hx) (actualSpectralV_zero k x) lam
  apply (actualSpectralPsi_hasDerivAt_parameter hx lam).congr_deriv
  unfold actualSpectralV at hv
  apply sub_eq_zero.mp
  calc
    _ = actualSpectralQ k x lam - actualLaxB k lam x * actualSpectralPsi k x lam +
        actualSpectralPsi k x lam * actualLaxB k 0 x := by abel
    _ = 0 := hv

/-- The genuine mixed derivative, supplied by differentiating the actual spectral equation. -/
theorem actualSpectralPsi_spectral_deriv_hasDerivAt_parameter {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (lam : ℂ) :
    HasDerivAt (fun z => deriv (actualSpectralPsi k z) lam)
      (deriv (fun z => actualLaxA k lam z) x * actualSpectralPsi k x lam +
        actualLaxA k lam x * actualSpectralQ k x lam) x := by
  have he : (fun z => deriv (actualSpectralPsi k z) lam) =
      fun z => actualLaxA k lam z * actualSpectralPsi k z lam :=
    funext (fun z => (actualSpectralPsi_hasDerivAt k z lam).deriv)
  rw [he]
  exact mat2_hasDerivAt_mul
    (actualLaxA_hasDerivAt_x hx lam).differentiableAt.hasDerivAt
    (actualSpectralPsi_hasDerivAt_parameter hx lam)

end WP.Analysis.PainleveSpectralParameter
