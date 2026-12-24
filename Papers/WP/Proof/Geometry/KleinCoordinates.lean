import Papers.WP.Proof.Geometry.SemiIdealGeodesics

noncomputable section
open scoped UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The actual Beltrami--Klein coordinate of a point of the original upper
half-plane, viewed as a Euclidean complex vector. -/
def kleinDenom (z : ℍ) : ℝ := z.re ^ 2 + z.im ^ 2 + 1

def klein (z : ℍ) : ℂ :=
  ⟨2 * z.re / kleinDenom z, (z.re ^ 2 + z.im ^ 2 - 1) / kleinDenom z⟩

def inverseKlein (w : ℂ) : ℂ :=
  ⟨w.re / (1 - w.im), Real.sqrt (1 - Complex.normSq w) / (1 - w.im)⟩

theorem kleinDenom_pos (z : ℍ) : 0 < kleinDenom z := by
  dsimp only [kleinDenom]
  positivity

theorem klein_normSq_identity (z : ℍ) :
    1 - Complex.normSq (klein z) = 4 * z.im ^ 2 / kleinDenom z ^ 2 := by
  simp only [klein, Complex.normSq_apply]
  dsimp only [kleinDenom]
  field_simp
  ring

theorem klein_norm_lt_one (z : ℍ) : ‖klein z‖ < 1 := by
  have hp : 0 < 4 * z.im ^ 2 / kleinDenom z ^ 2 := by
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos z.im_pos))
      (sq_pos_of_pos (kleinDenom_pos z))
  rw [← klein_normSq_identity, Complex.normSq_eq_norm_sq] at hp
  nlinarith [norm_nonneg (klein z)]

theorem klein_one_sub_im (z : ℍ) : 1 - (klein z).im = 2 / kleinDenom z := by
  dsimp only [klein]
  have hd := kleinDenom_pos z
  dsimp only [kleinDenom] at *
  field_simp
  ring

theorem inverseKlein_im_pos (w : ℂ) (hw : ‖w‖ < 1) : 0 < (inverseKlein w).im := by
  have hi : w.im < 1 := (Complex.im_le_norm w).trans_lt hw
  have hn : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hn)) (sub_pos.mpr hi)

theorem inverseKlein_klein (z : ℍ) : inverseKlein (klein z) = (z : ℂ) := by
  have hd := kleinDenom_pos z
  have hs : Real.sqrt (1 - Complex.normSq (klein z)) = 2 * z.im / kleinDenom z := by
    have hp : 0 < 2 * z.im / kleinDenom z := div_pos (mul_pos (by norm_num) z.im_pos) hd
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hp.le).mp
    rw [Real.sq_sqrt (by rw [klein_normSq_identity]; positivity), klein_normSq_identity]
    ring
  apply Complex.ext
  · change (klein z).re / (1 - (klein z).im) = z.re
    rw [klein_one_sub_im]
    change (2 * z.re / kleinDenom z) / (2 / kleinDenom z) = z.re
    field_simp
  · change Real.sqrt (1 - Complex.normSq (klein z)) / (1 - (klein z).im) = z.im
    rw [hs, klein_one_sub_im]
    field_simp

theorem klein_injective : Function.Injective klein := by
  intro z w he
  apply UpperHalfPlane.coe_injective
  rw [← inverseKlein_klein z, he, inverseKlein_klein w]

theorem continuous_klein : Continuous klein := by
  have h : Continuous (fun z : ℍ =>
      ((2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1) : ℝ) : ℂ) +
      (((z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1) : ℝ) : ℂ) * Complex.I) := by
    fun_prop (disch := intro z; positivity)
  convert h using 1
  funext z
  exact (Complex.re_add_im (klein z)).symm

end WP.Geometry.HyperbolicGaussBonnet
