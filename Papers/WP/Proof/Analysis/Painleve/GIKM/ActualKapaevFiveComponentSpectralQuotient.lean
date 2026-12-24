import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentDirectionalCoefficient
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentCorrection

/-! The original spectral coefficient under matrix quotients and Hamiltonian shears. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveKapaevActual PainleveSpectralConeActual
open scoped Topology Matrix.Norms.Elementwise

/-- The analytic correction matrix obtained from the original five physical contour pieces. -/
def kapaevFiveComponentCorrectionMatrix (a ρ : ℝ) (f : KapaevFiveComponentMatrixDensity ρ)
    (z : ℂ) : Mat2 := 1 + Matrix.of (fun i j => kapaevFiveComponentCauchy a ρ (f i j) z)

def kapaevFiveComponentCorrectionCoefficient (a ρ : ℝ) (f : KapaevFiveComponentMatrixDensity ρ) : Mat2 :=
  fun i j => kapaevFiveComponentCauchyCoefficient a ρ (f i j)

private abbrev referenceRay (r : ℝ) := spectralConeRay r (Real.pi / 5)

theorem tendsto_kapaevFiveComponentCorrectionMatrix_referenceCos_coefficient {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentMatrixDensity ρ)
    (hθ : Real.cos θ = Real.cos (Real.pi / 5)) :
    Tendsto (fun r : ℝ => spectralConeRay r θ • (kapaevFiveComponentCorrectionMatrix a ρ f (spectralConeRay r θ) - 1))
      atTop (𝓝 (kapaevFiveComponentCorrectionCoefficient a ρ f)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [kapaevFiveComponentCorrectionMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, kapaevFiveComponentCorrectionCoefficient] using
    tendsto_kapaevFiveComponentCauchy_referenceCos_coefficient h (f i j) hθ

theorem tendsto_kapaevFiveComponentCorrectionMatrix_referenceRay_coefficient {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentMatrixDensity ρ) :
    Tendsto (fun r : ℝ => referenceRay r • (kapaevFiveComponentCorrectionMatrix a ρ f (referenceRay r) - 1))
      atTop (𝓝 (kapaevFiveComponentCorrectionCoefficient a ρ f)) :=
  tendsto_kapaevFiveComponentCorrectionMatrix_referenceCos_coefficient h f rfl

private lemma referenceRay_norm_tendsto : Tendsto (fun r : ℝ => ‖referenceRay r‖) atTop atTop := by
  apply tendsto_id.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact (spectralConeRay_norm hr (Real.pi / 5)).symm

theorem tendsto_kapaevFiveComponentCorrectionMatrix_referenceRay {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentMatrixDensity ρ) :
    Tendsto (fun r : ℝ => kapaevFiveComponentCorrectionMatrix a ρ f (referenceRay r)) atTop (𝓝 1) := by
  let P (r : ℝ) := kapaevFiveComponentCorrectionMatrix a ρ f (referenceRay r)
  have hP : Tendsto (fun r : ℝ => P r - 1) atTop (𝓝 0) := by
    have hlim := (PainleveInfinityActual.tendsto_branchRoot_inverse_of_tendsto_norm referenceRay_norm_tendsto).pow 2
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hlim
    have hi := hlim.smul (tendsto_kapaevFiveComponentCorrectionMatrix_referenceRay_coefficient h f)
    rw [zero_smul] at hi
    apply hi.congr'
    filter_upwards [referenceRay_norm_tendsto.eventually_gt_atTop 0] with r hr
    change (PainleveInfinityActual.branchRoot (referenceRay r))⁻¹ ^ 2 •
      (referenceRay r • (P r - 1)) = P r - 1
    rw [smul_smul, inv_pow, PainleveInfinityActual.branchRoot_sq,
      inv_mul_cancel₀ (norm_pos_iff.mp hr), one_smul]
  simpa only [sub_add_cancel, zero_add] using hP.add_const (1 : Mat2)

private lemma upperStokes_conj_entry (c : ℂ) (P : Mat2) :
    (upperStokes c * P * upperStokes (-c)) 0 0 = P 0 0 + c * P 1 0 := by
  simp [upperStokes, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma adjugate_continuous : Continuous (fun P : Mat2 => P.adjugate) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk] <;> fun_prop

/-- The exact first coefficient of the sheared quotient of two normalized matrices. -/
theorem tendsto_kapaevSpectralQuotient_diagonal (Z : ℝ → ℂ) (P Q : ℝ → Mat2) (C : Mat2)
    (c : ℂ) (hPQ : Tendsto (fun r => Z r • (P r - Q r)) atTop (𝓝 C))
    (hQLim : Tendsto Q atTop (𝓝 1)) (hDet : ∀ᶠ r in atTop, (Q r).det = 1) :
    Tendsto (fun r => Z r * ((upperStokes c * (P r * (Q r).adjugate) *
      upperStokes (-c)) 0 0 - 1)) atTop (𝓝 (C 0 0 + c * C 1 0)) := by
  have hQ : Tendsto (fun r : ℝ => (Q r).adjugate) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Matrix.adjugate_one] using
      (adjugate_continuous.tendsto (1 : Mat2)).comp hQLim
  have hQuot : Tendsto (fun r : ℝ => Z r • (P r * (Q r).adjugate - 1)) atTop (𝓝 C) := by
    have h₁ := hPQ.mul hQ
    rw [mul_one] at h₁
    apply h₁.congr'
    filter_upwards [hDet] with r hr
    rw [Matrix.smul_mul, sub_mul, Matrix.mul_adjugate, hr, one_smul]
  have hEntry (i j : Fin 2) : Tendsto
      (fun r : ℝ => (Z r • (P r * (Q r).adjugate - 1)) i j) atTop (𝓝 (C i j)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQuot i)) j
  apply ((hEntry 0 0).add ((hEntry 1 0).const_mul c)).congr
  intro r
  rw [upperStokes_conj_entry]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
  ring

/-- The common bare factor cancels, leaving the difference of oriented masses and the exact shear. -/
theorem tendsto_kapaevFiveComponentSpectralQuotient_diagonal {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f g : KapaevFiveComponentMatrixDensity ρ) (c : ℂ)
    (hDet : ∀ᶠ r : ℝ in atTop,
      (kapaevFiveComponentCorrectionMatrix a ρ g (referenceRay r)).det = 1) :
    Tendsto (fun r : ℝ => referenceRay r * ((upperStokes c *
      (kapaevFiveComponentCorrectionMatrix a ρ f (referenceRay r) *
        (kapaevFiveComponentCorrectionMatrix a ρ g (referenceRay r)).adjugate) *
      upperStokes (-c)) 0 0 - 1)) atTop
    (𝓝 ((kapaevFiveComponentCorrectionCoefficient a ρ f -
      kapaevFiveComponentCorrectionCoefficient a ρ g) 0 0 + c *
        (kapaevFiveComponentCorrectionCoefficient a ρ f -
          kapaevFiveComponentCorrectionCoefficient a ρ g) 1 0)) := by
  let P (r : ℝ) := kapaevFiveComponentCorrectionMatrix a ρ f (referenceRay r)
  let Q (r : ℝ) := kapaevFiveComponentCorrectionMatrix a ρ g (referenceRay r)
  let C := kapaevFiveComponentCorrectionCoefficient a ρ f - kapaevFiveComponentCorrectionCoefficient a ρ g
  have hPQ : Tendsto (fun r : ℝ => referenceRay r • (P r - Q r)) atTop (𝓝 C) := by
    have h₀ := (tendsto_kapaevFiveComponentCorrectionMatrix_referenceRay_coefficient h f).sub
      (tendsto_kapaevFiveComponentCorrectionMatrix_referenceRay_coefficient h g)
    apply h₀.congr
    intro r
    change referenceRay r • (P r - 1) - referenceRay r • (Q r - 1) = _
    rw [← smul_sub, sub_sub_sub_cancel_right]
  exact tendsto_kapaevSpectralQuotient_diagonal referenceRay P Q C c hPQ
    (tendsto_kapaevFiveComponentCorrectionMatrix_referenceRay h g) hDet

end WP.Analysis.PainleveKapaevSaddleActual
