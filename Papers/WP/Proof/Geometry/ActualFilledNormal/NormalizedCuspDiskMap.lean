import Papers.WP.Proof.Geometry.ActualFilledNormal.NormalizedCuspLift
import Papers.WP.Proof.Geometry.ActualCuspEuclideanArea.Derivative
import Papers.WP.Proof.Geometry.ActualFilledCapWeight.Radial

/-! In the actual cusp exponential coordinate the matched primitive unit
translations induce a unit rotation, possibly composed with conjugation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped UpperHalfPlane

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspDisk
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.CuspRelative

/-- The actual stock cap coefficient depends only on the complex radius,
including at its genuine filled center. -/
theorem original_centerWeight_eq_of_norm_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) :
    centerWeight z = centerWeight w := by
  unfold centerWeight
  congr 1
  have hr : ‖z/(capRadius:ℂ)‖ = ‖w/(capRadius:ℂ)‖ := by rw [norm_div,norm_div,h]
  have hz : (z/(capRadius:ℂ)) = 0 ↔ (w/(capRadius:ℂ)) = 0 := by
    rw [← norm_eq_zero,hr,norm_eq_zero]
  simp only [diskFactor,diskHeight,hz,hr]

/-- The period-one exponential coordinate transports with one fixed phase,
using complex conjugation when the original local lift reverses orientation. -/
theorem normal_cusp_lift_disk_coordinates (E : ℍ ≃ᵢ ℍ) (σ τ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hDeck : ∀ z : ℍ, E (σ +ᵥ z) = τ +ᵥ E z) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ((∀ z : ℍ, expDisk ((E z : ℍ) : ℂ) = c * expDisk (z : ℂ)) ∨
       (∀ z : ℍ, expDisk ((E z : ℍ) : ℂ) = c * (starRingEnd ℂ) (expDisk (z : ℂ)))) := by
  let h := (E UpperHalfPlane.I).re
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let c := Complex.exp (K * (h : ℂ))
  have hc : ‖c‖ = 1 := by
    rw [Complex.norm_exp]
    simp [K,Complex.mul_re, Complex.mul_im]
  have hTwo : (starRingEnd ℂ) 2 = 2 := map_natCast (starRingEnd ℂ) 2
  have hK : (starRingEnd ℂ) K = -K := by
    simp only [K,map_mul,hTwo,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  have hExpDisk (z : ℂ) : expDisk z = Complex.exp (K * z) := by
    simp only [expDisk,Function.Periodic.qParam,Complex.ofReal_one,div_one,K]
  have hProduct : σ*τ = 1 ∨ σ*τ = -1 := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  have hCoord := normal_cusp_lift_coordinates E σ τ hσ hτ hDeck
  refine ⟨c,hc,?_⟩
  rcases hProduct with hP | hP
  · left
    intro z
    have hZ : ((E z : ℍ) : ℂ) = (z : ℂ) + (h : ℂ) := by
      apply Complex.ext
      · simpa only [h,hP,one_mul,Complex.add_re,Complex.ofReal_re,UpperHalfPlane.coe_re] using (hCoord z).2
      · simpa only [Complex.add_im,Complex.ofReal_im,add_zero,UpperHalfPlane.coe_im] using (hCoord z).1
    rw [hExpDisk,hExpDisk,hZ,mul_add,Complex.exp_add,mul_comm]
  · right
    intro z
    have hZ : ((E z : ℍ) : ℂ) = -((starRingEnd ℂ) (z : ℂ)) + (h : ℂ) := by
      apply Complex.ext
      · simpa only [h,hP,neg_one_mul,Complex.add_re,Complex.neg_re,Complex.conj_re,
          Complex.ofReal_re,UpperHalfPlane.coe_re] using (hCoord z).2
      · simpa only [Complex.add_im,Complex.neg_im,Complex.conj_im,neg_neg,
          Complex.ofReal_im,add_zero,UpperHalfPlane.coe_im] using (hCoord z).1
    rw [hExpDisk,hExpDisk]
    have hExp : Complex.exp (K * -((starRingEnd ℂ) (z : ℂ))) =
        (starRingEnd ℂ) (Complex.exp (K * (z : ℂ))) := by
      rw [← Complex.exp_conj, map_mul]
      rw [hK, neg_mul, mul_neg]
    rw [hZ,mul_add,Complex.exp_add,hExp,mul_comm]

end WP.V5.Spectral.ActualFilledNormal
