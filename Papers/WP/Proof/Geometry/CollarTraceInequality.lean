import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic

noncomputable section

namespace WP.Geometry.HyperbolicCollar

/-- The positive nonelliptic trace branch is excluded by the two inequalities
which arise from disjointness of the two pairs of translated axes. -/
theorem trace_negative_branch (ca sa cb sb C : ℝ)
    (hca : 0 < ca) (hsa : 0 < sa) (hcb : 0 < cb) (hsb : 0 < sb)
    (ha : ca ^ 2 - sa ^ 2 = 1) (hb : cb ^ 2 - sb ^ 2 = 1)
    (hA : ca ≤ C * sa) (hB : cb ≤ C * sb)
    (htrace : 2 ≤ |2 * (ca * cb - C * sa * sb)|) :
    ca * cb - C * sa * sb ≤ -1 := by
  have hcas : sa < ca := by nlinarith
  have hcbs : sb < cb := by nlinarith
  have hlt : ca * cb - C * sa * sb < 1 := by
    rcases le_total ca cb with h | h
    · have h₁ := mul_le_mul_of_nonneg_right hA hsb.le
      have h₂ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hcbs.le)
      have h₃ := mul_pos hsb (sub_pos.mpr hcbs)
      nlinarith
    · have h₁ := mul_le_mul_of_nonneg_right hB hsa.le
      have h₂ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hcas.le)
      have h₃ := mul_pos hsa (sub_pos.mpr hcas)
      nlinarith
  rcases le_abs.mp htrace with h | h
  · linarith
  · linarith

/-- The resulting sharp algebraic lower bound, before identifying `C` with
the hyperbolic cosine of the distance between the axes. -/
theorem collar_ratio_le_of_trace (ca sa cb sb C : ℝ)
    (hca : 0 < ca) (hsa : 0 < sa) (hcb : 0 < cb) (hsb : 0 < sb)
    (ha : ca ^ 2 - sa ^ 2 = 1) (hb : cb ^ 2 - sb ^ 2 = 1)
    (hA : ca ≤ C * sa) (hB : cb ≤ C * sb)
    (htrace : 2 ≤ |2 * (ca * cb - C * sa * sb)|) :
    (1 + ca * cb) / (sa * sb) ≤ C := by
  rw [div_le_iff₀ (mul_pos hsa hsb)]
  have h := trace_negative_branch ca sa cb sb C hca hsa hcb hsb ha hb hA hB htrace
  nlinarith only [h]

theorem cosh_standard_width (a : ℝ) (ha : 0 < a) :
    Real.cosh (Real.arsinh (1 / Real.sinh (a / 2))) =
      Real.cosh (a / 2) / Real.sinh (a / 2) := by
  have hs : 0 < Real.sinh (a / 2) := Real.sinh_pos_iff.mpr (by linarith)
  apply mul_right_cancel₀ hs.ne'
  rw [div_mul_cancel₀ _ hs.ne']
  have hw := Real.cosh_sq_sub_sinh_sq (Real.arsinh (1 / Real.sinh (a / 2)))
  rw [Real.sinh_arsinh] at hw
  have he := Real.cosh_sq_sub_sinh_sq (a / 2)
  have hprod := congrArg (fun x : ℝ => x * Real.sinh (a / 2) ^ 2) hw
  have hcancel : (1 / Real.sinh (a / 2)) ^ 2 * Real.sinh (a / 2) ^ 2 = 1 := by
    field_simp
  have hpos := mul_pos (Real.cosh_pos (Real.arsinh (1 / Real.sinh (a / 2)))) hs
  have hc := Real.cosh_pos (a / 2)
  nlinarith only [hprod, hcancel, he, hpos, hc]

theorem cosh_standard_width_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.cosh (Real.arsinh (1 / Real.sinh (a / 2)) +
      Real.arsinh (1 / Real.sinh (b / 2))) =
      (1 + Real.cosh (a / 2) * Real.cosh (b / 2)) /
        (Real.sinh (a / 2) * Real.sinh (b / 2)) := by
  rw [Real.cosh_add, cosh_standard_width a ha, cosh_standard_width b hb,
    Real.sinh_arsinh, Real.sinh_arsinh]
  ring

/-- The numerical collar inequality in precisely the standard width
normalization. Geometric input is deliberately exposed here and is not
claimed to follow merely from the absence of elliptic elements. -/
theorem standard_width_add_le_of_trace (a b D : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hD : 0 ≤ D)
    (hA : Real.cosh (a / 2) ≤ Real.cosh D * Real.sinh (a / 2))
    (hB : Real.cosh (b / 2) ≤ Real.cosh D * Real.sinh (b / 2))
    (htrace : 2 ≤ |2 * (Real.cosh (a / 2) * Real.cosh (b / 2) -
      Real.cosh D * Real.sinh (a / 2) * Real.sinh (b / 2))|) :
    Real.arsinh (1 / Real.sinh (a / 2)) +
      Real.arsinh (1 / Real.sinh (b / 2)) ≤ D := by
  have hsa : 0 < Real.sinh (a / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hsb : 0 < Real.sinh (b / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hw : 0 ≤ Real.arsinh (1 / Real.sinh (a / 2)) +
      Real.arsinh (1 / Real.sinh (b / 2)) :=
    add_nonneg (Real.arsinh_nonneg_iff.mpr (one_div_nonneg.mpr hsa.le))
      (Real.arsinh_nonneg_iff.mpr (one_div_nonneg.mpr hsb.le))
  have h := collar_ratio_le_of_trace _ _ _ _ _ (Real.cosh_pos _) hsa
    (Real.cosh_pos _) hsb (Real.cosh_sq_sub_sinh_sq _) (Real.cosh_sq_sub_sinh_sq _)
    hA hB htrace
  rw [← cosh_standard_width_add a b ha hb, Real.cosh_le_cosh,
    abs_of_nonneg hw, abs_of_nonneg hD] at h
  exact h

end WP.Geometry.HyperbolicCollar
