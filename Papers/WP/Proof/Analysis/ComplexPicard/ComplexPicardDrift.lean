import Papers.WP.Proof.Analysis.ComplexPicard.ComplexPicardExistence
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
namespace WP.Analysis.ComplexPicard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A uniform derivative drift bound gives a quantitative affine approximation
on a convex complex domain. This also applies to either component of a system. -/
theorem affine_drift_bound {u f : ℂ → E} {U : Set ℂ} {v : E} {ε : ℝ}
    (hU : Convex ℝ U) (hu : ∀ z ∈ U, HasDerivAt u (f z) z)
    (hnear : ∀ z ∈ U, ‖f z - v‖ ≤ ε) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    ‖u b - u a - (b - a) • v‖ ≤ ε * ‖b - a‖ := by
  let d : ℂ → E := fun z => u z - u a - (z - a) • v
  have hd : ∀ z ∈ U, HasDerivAt d (f z - v) z := by
    intro z hz
    have hs := ((hasDerivAt_id z).sub_const a).smul_const v
    convert ((hu z hz).sub_const (u a)).sub hs using 1
    · funext w
      rfl
    · simp
  have hbound : ∀ z ∈ U, ‖deriv d z‖ ≤ ε := by
    intro z hz
    rw [(hd z hz).deriv]
    exact hnear z hz
  have h := hU.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt) hbound ha hb
  have hda : d a = 0 := by simp [d]
  simpa only [hda, sub_zero] using h

end WP.Analysis.ComplexPicard
