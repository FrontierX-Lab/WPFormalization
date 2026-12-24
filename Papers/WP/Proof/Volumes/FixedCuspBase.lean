import Papers.WP.Proof.HigherOrder.IntroAbsoluteNumerical
import Papers.WP.Proof.Volumes.OriginNormalization

noncomputable section
namespace WP

lemma leadingVolume_zero_eq_fixedCuspLeadingScale_proved (g : ℕ) (hg : 2 ≤ g) :
    leadingVolume g 0 = fixedCuspLeadingScale g 0 := by
  have he : 2 * (g : ℝ) - 2 = ((2 * g - 3 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [leadingVolume, ite_true, he, Real.Gamma_nat_eq_factorial,
    fixedCuspLeadingScale, Nat.add_zero]

lemma leadingVolume_one_over_fixed_scale_error (g : ℕ) (hg : 2 ≤ g) :
    |leadingVolume g 1 / fixedCuspLeadingScale g 1 - 1| ≤ 1 / (g : ℝ) ∧
      1 ≤ leadingVolume g 1 / fixedCuspLeadingScale g 1 ∧
      leadingVolume g 1 / fixedCuspLeadingScale g 1 ≤ 2 := by
  rw [leadingVolume_one_over_fixed_scale g hg]
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  have hh : 0 < 2 * (g : ℝ) - 1 := by linarith
  have hx0 : 0 ≤ 1 / (2 * (g : ℝ) - 1) := by positivity
  have hx : 1 / (2 * (g : ℝ) - 1) ≤ 1 / (g : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) hg0
    linarith
  have hx1 : 1 / (g : ℝ) ≤ 1 := (div_le_one hg0).2 (by linarith)
  have hs0 := Real.sqrt_nonneg (1 + 1 / (2 * (g : ℝ) - 1))
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 1 / (2 * (g : ℝ) - 1) by positivity)
  have hs1 : 1 ≤ Real.sqrt (1 + 1 / (2 * (g : ℝ) - 1)) := by nlinarith
  have he : Real.sqrt (1 + 1 / (2 * (g : ℝ) - 1)) - 1 ≤
      1 / (2 * (g : ℝ) - 1) := by nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hs1)]
  exact ⟨he.trans hx, hs1, by linarith⟩

/-- The two small-cusp baselines come from the independent uniform canonical
expansion, without the deferred fixed-cusp asymptotic. -/
theorem fixed_cusp_zero_one_error_proved (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G,
      |volumeModel P g 0 / fixedCuspLeadingScale g 0 - 1| ≤ C / (g : ℝ) ∧
      |volumeModel P g 1 / fixedCuspLeadingScale g 1 - 1| ≤ C / (g : ℝ) := by
  obtain ⟨_, _, _, _, _, _, G, _, _, _, ⟨C, hC, herr⟩, _⟩ :=
    HigherOrder.intro_absolute_numerical_assembly P
  refine ⟨2 * C + 1, by positivity, max G 2, ?_⟩
  intro g hg
  have hgG : G ≤ g := (le_max_left _ _).trans hg
  have hg2 : 2 ≤ g := (le_max_right _ _).trans hg
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  constructor
  · have he := herr g hgG 0
    rw [leadingVolume_zero_eq_fixedCuspLeadingScale_proved g hg2] at he
    exact he.trans (div_le_div_of_nonneg_right (by linarith) hg0.le)
  · obtain ⟨heS, hS1, hS2⟩ := leadingVolume_one_over_fixed_scale_error g hg2
    have hS0 : 0 ≤ leadingVolume g 1 / fixedCuspLeadingScale g 1 := by linarith
    have hL : leadingVolume g 1 ≠ 0 := by
      intro he
      rw [he, zero_div] at hS1
      norm_num at hS1
    have hid : volumeModel P g 1 / fixedCuspLeadingScale g 1 - 1 =
        (volumeModel P g 1 / leadingVolume g 1 - 1) *
          (leadingVolume g 1 / fixedCuspLeadingScale g 1) +
          (leadingVolume g 1 / fixedCuspLeadingScale g 1 - 1) := by
      field_simp
      ring
    rw [hid]
    calc
      _ ≤ |volumeModel P g 1 / leadingVolume g 1 - 1| *
          (leadingVolume g 1 / fixedCuspLeadingScale g 1) +
          |leadingVolume g 1 / fixedCuspLeadingScale g 1 - 1| := by
        simpa only [abs_mul, abs_of_nonneg hS0] using abs_add_le
          ((volumeModel P g 1 / leadingVolume g 1 - 1) *
            (leadingVolume g 1 / fixedCuspLeadingScale g 1))
          (leadingVolume g 1 / fixedCuspLeadingScale g 1 - 1)
      _ ≤ (C / (g : ℝ)) * 2 + 1 / (g : ℝ) :=
        add_le_add (mul_le_mul (herr g hgG 1) hS2 hS0 (by positivity)) heS
      _ = (2 * C + 1) / (g : ℝ) := by ring

end WP
