import Papers.WP.Proof.V5.ShortCurves.Proofs.CuspAllocation.Complete
import Papers.WP.Proof.V5.ShortCurves.Definitions

noncomputable section
namespace WP.V5.Stage1.CuspAllocation
open Set Filter Asymptotics
open scoped Topology

theorem cusp_allocation_series_exactTypeAdapter :
    (fun z : ℝ => Task2.ShortCurves.unstableDiskCuspSeries z - z ^ 2 / 2) =O[𝓝[>] (0 : ℝ)]
      (fun z : ℝ => z ^ 3) ∧
    (fun z : ℝ => Task2.ShortCurves.unstableAnnulusCuspSeries z - z) =O[𝓝[>] (0 : ℝ)]
      (fun z : ℝ => z ^ 2) ∧
    (∀ h : ℕ, 1 ≤ h → ∀ z ∈ Ico (0 : ℝ) 1,
      (∑' q : ℕ, Real.Gamma ((h : ℝ) + q) / (q.factorial : ℝ) * z ^ q) =
        Real.Gamma (h : ℝ) * (1 - z) ^ (-(h : ℤ))) := by
  exact cusp_allocation_series_proved

end WP.V5.Stage1.CuspAllocation
