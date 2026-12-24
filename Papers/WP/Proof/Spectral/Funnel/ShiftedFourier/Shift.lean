import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.Unscaled

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ShiftedFourier
open MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap

def exponentialTwist (g : ℝ → ℂ) (tau : ℝ) (u : ℝ) : ℂ :=
  g u * Complex.exp ((tau : ℂ) * (u : ℂ))

lemma transform_exponential_twist (g : ℝ → ℂ) (tau r : ℝ) :
    unscaledTransform (exponentialTwist g tau) (r : ℂ) =
      unscaledTransform g ((r : ℂ) + Complex.I * (tau : ℂ)) := by
  apply integral_congr_ae
  filter_upwards [] with u
  have he : -Complex.I * ((r : ℂ) + Complex.I * (tau : ℂ)) * (u : ℂ) =
      (tau : ℂ) * (u : ℂ) + -Complex.I * (r : ℂ) * (u : ℂ) := by
    ring_nf
    simp only [Complex.I_sq]
    ring
  dsimp [exponentialTwist]
  rw [he, Complex.exp_add]
  ring

/-- The source's shifted Fourier inversion, for EVERY shift tau and every
actual smooth compact test. It follows by a genuine exponential twist of
Mathlib Fourier inversion, not by assuming a contour-shift identity. -/
theorem smooth_compact_shifted_inversion (g : ℝ → ℂ)
    (hc : HasCompactSupport g) (hd : ContDiff ℝ (⊤ : ℕ∞) g) (tau u : ℝ) :
    Integrable (fun r : ℝ => unscaledTransform g ((r : ℂ) + Complex.I * (tau : ℂ))) ∧
      g u = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ r : ℝ, unscaledTransform g ((r : ℂ) + Complex.I * (tau : ℂ)) *
          Complex.exp (Complex.I * (r : ℂ) * (u : ℂ) - (tau : ℂ) * (u : ℂ))) := by
  let q : 𝓢(ℝ, ℂ) := (hc.mul_right).toSchwartzMap
    (hd.mul (by
      exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff) :
      ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => Complex.exp ((tau : ℂ) * (v : ℂ)))))
  have hq : (q : ℝ → ℂ) = exponentialTwist g tau := rfl
  obtain ⟨hi, hinv⟩ := schwartz_unscaled_inversion q u
  simp_rw [hq, transform_exponential_twist] at hi hinv
  refine ⟨hi, ?_⟩
  have he (r : ℝ) :
      unscaledTransform g ((r : ℂ) + Complex.I * (tau : ℂ)) *
        Complex.exp (Complex.I * (r : ℂ) * (u : ℂ) - (tau : ℂ) * (u : ℂ)) =
      (unscaledTransform g ((r : ℂ) + Complex.I * (tau : ℂ)) *
        Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) * Complex.exp (-(tau : ℂ) * (u : ℂ)) := by
    rw [show Complex.I * (r : ℂ) * (u : ℂ) - (tau : ℂ) * (u : ℂ) =
      Complex.I * (r : ℂ) * (u : ℂ) + (-(tau : ℂ) * (u : ℂ)) by ring, Complex.exp_add]
    ring
  simp_rw [he]
  rw [integral_mul_const, ← mul_assoc, hinv]
  change g u = (g u * Complex.exp ((tau : ℂ) * (u : ℂ))) *
    Complex.exp (-(tau : ℂ) * (u : ℂ))
  rw [mul_assoc, ← Complex.exp_add]
  simp only [show (tau : ℂ) * (u : ℂ) + -(tau : ℂ) * (u : ℂ) = 0 by ring,
    Complex.exp_zero, mul_one]

end WP.V5.Spectral.ShiftedFourier
