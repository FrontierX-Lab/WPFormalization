import Papers.WP.Proof.Volumes.PlanarLogarithmLower
import Papers.WP.Proof.Volumes.FixedGenusContraction

noncomputable section
open Filter
open scoped Topology
namespace WP.FixedGenus

lemma fixed_genus_logarithm_of_planar_coefficients (P : PsiTheory) (g : ℕ)
    (hcoeff : ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop,
      a/((n:ℝ)+2) ≤ realCoeff (universalV P) (n+1)*xCritical^(n+1)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, Stable g n →
      |Real.log (normalizedVolume P g n)+(n:ℝ)*Real.log (2*xCritical)| ≤
        C*Real.log ((n:ℝ)+1) := by
  obtain ⟨C₀,hC₀,N₀,hN₀⟩ := normalizedVolume_logarithm_lower_of_genus_zero P g
    (Real.log (2*xCritical)) (planar_exact_logarithm_lower_of_coefficients P hcoeff)
  obtain ⟨C₁,hC₁,N₁,hN₁⟩ := fixed_genus_normalized_volume_logarithm_upper P g
  refine ⟨C₀+C₁,add_pos hC₀ hC₁,max N₀ N₁,?_⟩
  intro n hn hs
  have hlo := hN₀ n ((le_max_left _ _).trans hn) hs
  have hhi := hN₁ n ((le_max_right _ _).trans hn) hs
  have hlog : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hC₀.le hlog,mul_nonneg hC₁.le hlog]

/-- The original fixed-genus logarithmic estimate for every PsiTheory.
The only deferred root is the pre-existing integrated first KdV equation,
used in the genuine comparison of volumes at equal complexity. -/
theorem fixed_genus_normalized_volume_logarithm_proved (P : PsiTheory) (g : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, Stable g n →
      |Real.log (normalizedVolume P g n)+(n:ℝ)*Real.log (2*xCritical)| ≤
        C*Real.log ((n:ℝ)+1) :=
  fixed_genus_logarithm_of_planar_coefficients P g (planar_coefficients_polynomial_lower P)

end WP.FixedGenus
