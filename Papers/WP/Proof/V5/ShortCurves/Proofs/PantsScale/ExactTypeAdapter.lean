import Papers.WP.Proof.V5.ShortCurves.Proofs.PantsScale.Complete
import Papers.WP.Proof.V5.ShortCurves.Definitions

noncomputable section
namespace WP.V5.Stage1.ShortPantsScale
open Filter
open scoped Topology

theorem pants_scale_comparison_and_endpoints_exactTypeAdapter :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g n : ℕ, 1 ≤ g → 2 ≤ n →
      c * (n : ℝ)^2 / ((g : ℝ)+n) ≤ WP.pantsScale g n ∧
      WP.pantsScale g n ≤ C * (n : ℝ)^2 / ((g : ℝ)+n)) ∧
    (∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop →
      Tendsto (fun g : ℕ => (n g : ℝ)/g) atTop (𝓝 0) →
      Tendsto (fun g : ℕ => WP.pantsScale g (n g)/
        ((n g : ℝ)^2/(32*Real.pi^2*g))) atTop (𝓝 1)) ∧
    (∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ)/g) atTop atTop →
      Tendsto (fun g : ℕ => WP.pantsScale g (n g)/
        (WP.xCritical*n g/(8*Real.pi^2))) atTop (𝓝 1)) := by
  exact pants_scale_comparison_and_endpoints_proved

end WP.V5.Stage1.ShortPantsScale
