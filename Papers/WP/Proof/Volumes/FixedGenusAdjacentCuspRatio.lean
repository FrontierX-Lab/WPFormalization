import Papers.WP.Proof.Coefficients.V5FixedGenusRadius.RatioTest

/-! Genuine scalar input to the faithful HT proof: the adjacent-cusp volume
ratio with the original physical normalization, derived from the positive
fixed-genus cusp-volume limit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.HTStatementAudit
open WP.External WP.Task2.CoefficientsWindows Filter
open WP.V5.Stage1.FixedGenusTails WP.V5.Stage1.MarkedRadius
open scoped Topology

/-- The normalization identity uses actual geometric cusp volumes, and is
valid even if the next volume happens to be zero. The finite unstable prefix
is excluded only in this algebraic helper, not in the final limit. -/
lemma adjacent_coefficient_volume_identity (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ) (hn : 3 ≤ n) :
    (fixedGenusMarkedCoefficient P G g 0 n /
      fixedGenusMarkedCoefficient P G g 0 (n+1)) / (2 * Real.pi^2) =
      ((n : ℝ)+1) * cuspVolume G g n / cuspVolume G g (n+1) := by
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have hs1 : WP.Stable g (n+1) := by unfold WP.Stable; omega
  have hd : WP.dimension g (n+1) = WP.dimension g n + 1 := by
    unfold WP.dimension
    omega
  simp only [fixedGenusMarkedCoefficient, Nat.add_zero, ite_eq_left hs, ite_eq_left hs1]
  rw [hd, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  by_cases hV : cuspVolume G g (n+1) = 0
  · simp [hV]
  · have hb : (2 * Real.pi^2 : ℝ) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hV, hb, hf]
    ring

/-- EVERY fixed genus, including zero: the original adjacent-cusp ratio
has limit xc/(2π²). No uniformity in genus is asserted, and no density cap
or extra positivity hypothesis has been added. -/
theorem fixed_genus_adjacent_cusp_ratio (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ)+1) * cuspVolume G g n /
      cuspVolume G g (n+1)) atTop (𝓝 (WP.xCritical / (2 * Real.pi^2))) := by
  obtain ⟨B, hB, ht⟩ := fixed_genus_all_markings_common_constant P G g
  let a : ℕ → ℝ := fixedGenusMarkedCoefficient P G g 0
  have htail : Tendsto (fun n : ℕ => a n * WP.xCritical^n /
      Real.rpow ((n : ℝ)+1) ((5*(g : ℝ)-5)/2+0-1)) atTop (𝓝 B) := by
    simpa only [pow_zero, div_one, Nat.cast_zero] using ht 0
  have hratio : Tendsto (fun n : ℕ => a (n+1) / a n) atTop (𝓝 (1/WP.xCritical)) :=
    coefficient_ratio_of_power_tail a WP.xCritical ((5*(g : ℝ)-5)/2+0-1) B
      WP.Analysis.xCritical_pos_parameter hB htail
  have hnon : (1 / WP.xCritical : ℝ) ≠ 0 := by
    exact one_div_ne_zero WP.Analysis.xCritical_pos_parameter.ne'
  have hinv : Tendsto (fun n : ℕ => a n / a (n+1)) atTop (𝓝 WP.xCritical) := by
    simpa only [inv_div, inv_one, div_one] using hratio.inv₀ hnon
  have hfinal : Tendsto (fun n : ℕ => (a n / a (n+1)) / (2 * Real.pi^2)) atTop
      (𝓝 (WP.xCritical / (2 * Real.pi^2))) := hinv.div_const (2 * Real.pi^2)
  have heq : (fun n : ℕ => (a n / a (n+1)) / (2 * Real.pi^2)) =ᶠ[atTop]
      (fun n : ℕ => ((n : ℝ)+1) * cuspVolume G g n / cuspVolume G g (n+1)) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    exact adjacent_coefficient_volume_identity P G g n hn
  exact hfinal.congr' heq

end WP.V5.Stage1.HTStatementAudit
