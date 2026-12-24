import Papers.WP.Proof.Analysis.LinearMassBounds
import Papers.WP.Proof.Analysis.HarmonicGlobalLower

/-! The two bounds of (4.21) over the complete stable range. -/
noncomputable section
namespace WP
open Analysis

private lemma linearS₀_complexity_one (Y : ℝ) (hY : Y ∈ Set.Icc 0 y₀) (m : ℕ) :
    linearS₀ Y 1 m = theta Y m / harmonicCoeff Y 1 m := by
  unfold linearS₀
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
  · simp [linearQ, harmonicCoeff_eq_formal Y hY 0]
  intro l hl hne
  have hpos : m - l ≠ 0 := by
    have := Finset.mem_range.mp hl
    omega
  simp [linearQ, harmonicCoeff_eq_formal Y hY 0, hpos]

/-- Uniform in every stable state with at least one marking, including h=1. -/
theorem linear_mass_bounds_stable : ∃ C : ℝ, 0 < C ∧
    ∀ g : ℕ, ∀ d : List ℕ, Stable g d.length → 1 ≤ d.length →
    d.sum ≤ dimension g d.length → ∀ Y ∈ Set.Icc 0 y₀,
      linearS₀ Y (complexity g d.length) (deficit g d) ≤ C*Real.sqrt (complexity g d.length) ∧
      (6 ≤ 2*d.sum+d.length →
        linearS₀ Y (complexity g d.length) (deficit g d) ≤
          C*(complexity g d.length)/(2*(d.sum : ℝ)+d.length)) := by
  obtain ⟨B,hB,hlarge⟩ := linear_mass_bounds
  obtain ⟨b,hb,_,hsmall⟩ := harmonicCoeff_uniform_first_three
  obtain ⟨M,hM⟩ := theta_uniform_bound
  let C := max B (M / b)
  have hBC : B ≤ C := le_max_left _ _
  have hC := hB.trans_le hBC
  refine ⟨C,hC,?_⟩
  intro g d hs hn hd Y hY
  by_cases hh : 2 ≤ complexity g d.length
  · obtain ⟨h₁,h₂⟩ := hlarge g d hh hn hd Y hY
    refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hBC (Real.sqrt_nonneg _)), fun hL => ?_⟩
    exact (h₂ hL).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBC (Nat.cast_nonneg _)) (by positivity))
  have hone : complexity g d.length = 1 := by unfold Stable complexity at *; omega
  have hm : deficit g d ≤ 2 := by unfold complexity deficit dimension at *; omega
  have hL : 2*d.sum+d.length < 6 := by unfold complexity dimension at *; omega
  refine ⟨?_,fun h => False.elim ((not_le.mpr hL) h)⟩
  rw [hone, linearS₀_complexity_one Y hY, Nat.cast_one, Real.sqrt_one, mul_one]
  have hden := hsmall Y hY _ hm
  apply (div_le_iff₀ (hb.trans_le hden)).2
  exact (hM Y hY _).trans (((div_le_iff₀ hb).mp
    (show M / b ≤ C from le_max_right _ _)).trans (mul_le_mul_of_nonneg_left hden hC.le))

end WP
