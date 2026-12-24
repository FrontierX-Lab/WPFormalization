import Papers.WP.Proof.V5.ShortCurves.Definitions
import Papers.WP.Proof.Spectral.PantsScaleGrowth

/-! The full growing-genus lower bound for the actual source pants intensity
per Euler complexity. Constants are fixed before both g and n; no cusp cap is
added and the denominator is the signed real Euler expression. -/

noncomputable section
namespace WP.V5.Stage1.ShortTight

/-- Complete original scalar lower-bound target, from the proved actual
pants-scale estimate and elementary comparison on `g ≤ a n`. -/
theorem pants_intensity_per_complexity_lower_proved (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ g₀ : ℕ, ∀ g : ℕ, g₀ ≤ g →
      ∀ n : ℕ, (g : ℝ) ≤ a * n →
        c ≤ WP.pantsScale g n / (2 * (g : ℝ) + (n : ℝ) - 2) := by
  let c : ℝ := 1 / (64 * Real.pi ^ 2 * (a + 1) * (2 * a + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨g₀, hg₀⟩ := exists_nat_gt (2 * a + 2)
  refine ⟨c, hc, g₀, ?_⟩
  intro g hg n hgn
  have hgr : (2 * a + 2 : ℝ) < g :=
    hg₀.trans_le (by exact_mod_cast hg)
  have hg1 : 1 ≤ g := by
    by_contra h
    have hz : g = 0 := by omega
    subst g
    norm_num at hgr
    linarith
  have hn2 : 2 ≤ n := by
    by_contra h
    have hnr : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    have := mul_le_mul_of_nonneg_left hnr ha.le
    linarith
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hgpos : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hsum : 0 < (g : ℝ) + n := by positivity
  have hEuler : 0 < 2 * (g : ℝ) + n - 2 := by linarith
  have htop : 2 * (g : ℝ) + n - 2 ≤ (2 * a + 1) * n := by nlinarith
  have hsumup : (g : ℝ) + n ≤ (a + 1) * n := by nlinarith
  have hproduct := mul_le_mul htop hsumup hsum.le
    (by positivity : 0 ≤ (2 * a + 1) * (n : ℝ))
  have hC : 0 ≤ c * (64 * Real.pi ^ 2) := by positivity
  have hsmall : c * (2 * (g : ℝ) + n - 2) ≤
      (n : ℝ) ^ 2 / (64 * Real.pi ^ 2 * ((g : ℝ) + n)) := by
    apply (le_div_iff₀ (by positivity : 0 < 64 * Real.pi ^ 2 * ((g : ℝ) + n))).mpr
    calc
      _ = (c * (64 * Real.pi ^ 2)) *
          ((2 * (g : ℝ) + n - 2) * ((g : ℝ) + n)) := by ring
      _ ≤ (c * (64 * Real.pi ^ 2)) *
          (((2 * a + 1) * n) * ((a + 1) * n)) :=
        mul_le_mul_of_nonneg_left hproduct hC
      _ = (n : ℝ) ^ 2 := by
        dsimp [c]
        field_simp
  exact (le_div_iff₀ hEuler).mpr
    (hsmall.trans (WP.Spectral.pantsScale_lower g n hg1 hn2))

end WP.V5.Stage1.ShortTight
