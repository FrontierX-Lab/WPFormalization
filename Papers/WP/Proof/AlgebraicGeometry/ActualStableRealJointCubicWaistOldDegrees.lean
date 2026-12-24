import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldCompare

/-! One translated period on which the marks are closer together fixes both integers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set
open scoped Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

local notation "Ω" => (2 * (π : ℂ) * Complex.I)

theorem waist_degrees_equal {L R : ℝ} {A B z : ℂ} {f D G : ℂ → ℂ} {k m : ℤ}
    (hL : 0 < L) (hs : L < R) (hp : ∀ u ∈ ball (0 : ℂ) R, f (u + L) = f u)
    (hD : ContinuousOn D (ball 0 (2 * R)))
    (he : ∀ u ∈ ball (0 : ℂ) (2 * R), Complex.exp (D u) = f u - A)
    (hk : ∀ u ∈ ball (0 : ℂ) R, D (u + L) - D u = k * Ω)
    (hG : ContinuousOn G (ball 0 (2 * R)))
    (hf : ∀ u ∈ ball (0 : ℂ) (2 * R), Complex.exp (G u) = f u - B)
    (hm : ∀ u ∈ ball (0 : ℂ) R, G (u + L) - G u = m * Ω)
    (hz : z ∈ ball (0 : ℂ) R)
    (hd : ∀ s ∈ Icc (0 : ℝ) L, ‖B - A‖ < ‖f (z + s) - A‖) : m = k := by
  let j (s : ℝ) := z + (s : ℂ)
  have hc : Continuous j := continuous_const.add Complex.continuous_ofReal
  have hj : MapsTo j (Icc 0 L) (ball (0 : ℂ) (2 * R)) := by
    intro s ht
    have hl := norm_add_le z (s : ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg ht.1] at hl
    rw [mem_ball_zero_iff] at hz ⊢
    unfold j
    linarith [ht.2]
  have hu : f (j L) = f (j 0) := by simpa [j] using hp z hz
  have h := waist_same_increment (X := f ∘ j) hL.le hu hd (hD.comp hc.continuousOn hj)
    (fun s hs => he _ (hj hs)) (hG.comp hc.continuousOn hj) (fun s hs => hf _ (hj hs))
  simp only [Function.comp_apply,j,Complex.ofReal_zero,add_zero,hm _ hz,hk _ hz] at h
  have hn : Ω ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact_mod_cast (mul_right_cancel₀ hn h)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
