import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeResidualIntegrability
import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistLeadingLimit
/-! Uniform positive reciprocal comparability, proved from the true tail
and the positive decreasing compact prefix of the actual profile. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

lemma actual_edge_profile_comparability :
    ∃ c C:ℝ,0 < c ∧ 0 < C ∧ ∀y:ℝ,0 ≤ y →
      c/(1+y) ≤ edgeProfile y ∧ edgeProfile y ≤ C/(1+y) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp actual_deficit_leading_limit).1 (1/2) (by norm_num))
  obtain ⟨C,hC,hUpper⟩ := actual_edge_profile_majorant
  let T := max N 3
  let Y := T^2
  have hT : 0 < T := (by norm_num : (0:ℝ) < 3).trans_le (le_max_right _ _)
  have hY : 0 ≤ Y := sq_nonneg T
  have hPY : 0 < edgeProfile Y := (edgeProfile_bounds Y hY).1
  let c := min (1/8:ℝ) (edgeProfile Y)
  have hc : 0 < c := lt_min (by norm_num) hPY
  refine ⟨c,C,hc,hC,?_⟩
  intro y hy
  refine ⟨?_,hUpper y hy⟩
  have hden : 0 < 1+y := by linarith
  apply (div_le_iff₀ hden).mpr
  by_cases hs:y ≤ Y
  · have hP := edgeProfile_strictAntiOn.antitoneOn hy hY hs
    have hcP : c ≤ edgeProfile y := (min_le_right _ _).trans hP
    have hp := (edgeProfile_bounds y hy).1
    nlinarith [mul_nonneg hp.le hy]
  · have hl : Y < y := lt_of_not_ge hs
    let w := sqrt (4+y)
    have hw2 : w^2=4+y := sq_sqrt (by linarith)
    have hwT : T ≤ w := le_sqrt_of_sq_le (by dsimp [Y] at hl;linarith)
    have hwN : N ≤ w := (le_max_left _ _).trans hwT
    have hLeading := hN w hwN
    have hP : 0 ≤ heckeDeficit w := sq_nonneg _
    have hc8 : c ≤ 1/8 := min_le_left _ _
    change c ≤ edgeProfile y*(1+y)
    change (1/2:ℝ) < w^2*edgeProfile y at hLeading
    change 0 ≤ edgeProfile y at hP
    rw [hw2] at hLeading
    nlinarith [mul_nonneg hP hy]

end WP.V5.Spectral.HeckeScalarProof
