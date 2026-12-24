import Papers.WP.Proof.Analysis.Painleve.PainleveMirrorAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace WP.Analysis.PainleveMirror

theorem hasDerivAt_energy {u v : ℂ → ℂ} {z : ℂ}
    (hu : HasDerivAt u (v z) z) (hv : HasDerivAt v (6 * u z ^ 2 - 6 * z) z) :
    HasDerivAt (fun w => energy w (u w) (v w)) (12 * u z) z := by
  have h := ((hv.pow 2).sub ((hu.pow 3).const_mul 4)).add
    (((hasDerivAt_id z).mul hu).const_mul 12)
  convert h using 1
  · funext w
    simp only [energy, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, id_eq]
    ring
  · norm_num
    ring

def solutionEnergy (u : ℂ → ℂ) (z : ℂ) : ℂ := energy z (u z) (deriv u z)

theorem hasDerivAt_solutionEnergy {u : ℂ → ℂ} {z : ℂ}
    (hu : AnalyticAt ℂ u z)
    (hode : deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) :
    HasDerivAt (solutionEnergy u) (12 * u z) z := by
  have hv := hu.deriv.differentiableAt.hasDerivAt
  rw [hode] at hv
  exact hasDerivAt_energy hu.differentiableAt.hasDerivAt hv

theorem solutionEnergy_deriv {u : ℂ → ℂ} {z : ℂ}
    (hu : AnalyticAt ℂ u z)
    (hode : deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) :
    deriv (solutionEnergy u) z = 12 * u z :=
  (hasDerivAt_solutionEnergy hu hode).deriv

/-- A value bound controls the energy change along every segment in a convex
domain. No assumption on the derivative's size is required. -/
theorem solutionEnergy_sub_bound {u : ℂ → ℂ} {U : Set ℂ} {M : ℝ}
    (hU : Convex ℝ U) (hu : AnalyticOnNhd ℂ u U)
    (hode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hbound : ∀ z ∈ U, ‖u z‖ ≤ M) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    ‖solutionEnergy u b - solutionEnergy u a‖ ≤ 12 * M * ‖b - a‖ := by
  apply hU.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hasDerivAt_solutionEnergy (hu z hz) (hode z hz)).differentiableAt)
    _ ha hb
  intro z hz
  rw [solutionEnergy_deriv (hu z hz) (hode z hz), norm_mul]
  norm_num
  exact hbound z hz

theorem solutionEnergy_bound {u : ℂ → ℂ} {U : Set ℂ} {M : ℝ}
    (hU : Convex ℝ U) (hu : AnalyticOnNhd ℂ u U)
    (hode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hbound : ∀ z ∈ U, ‖u z‖ ≤ M) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    ‖solutionEnergy u b‖ ≤ ‖solutionEnergy u a‖ + 12 * M * ‖b - a‖ := by
  have h := solutionEnergy_sub_bound hU hu hode hbound ha hb
  have ht := norm_le_norm_add_norm_sub (solutionEnergy u a) (solutionEnergy u b)
  rw [norm_sub_rev] at ht
  linarith

end WP.Analysis.PainleveMirror
