import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set

namespace WP.Geometry.CircularSectors

/-- The ordinary closed nonnegative real cone in the actual complex plane. -/
def positiveCone (a b : ℂ) : Set ℂ :=
  {v | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ v = s • a + t • b}

/-- Normalized coordinates give both directions of the cone membership criterion. -/
theorem mem_positiveCone_one_iff (u v : ℂ) (hu : 0 < u.im) :
    v ∈ positiveCone 1 u ↔ 0 ≤ v.im ∧ 0 ≤ v.re * u.im - v.im * u.re := by
  constructor
  · rintro ⟨s, t, hs, ht, hv⟩
    have hre : v.re = s + t * u.re := by
      simpa only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
        using congrArg Complex.re hv
    have him : v.im = t * u.im := by
      simpa only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero,
        zero_add] using congrArg Complex.im hv
    refine ⟨by rw [him]; positivity, ?_⟩
    rw [hre, him]
    nlinarith [mul_nonneg hs hu.le]
  · rintro ⟨hvi, hcross⟩
    refine ⟨(v.re * u.im - v.im * u.re) / u.im, v.im / u.im,
      div_nonneg hcross hu.le, div_nonneg hvi hu.le, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero,
        zero_add]
      simp [hu.ne']

/-- Dividing by the actual nonzero initial ray rotates/scales the same cone. -/
theorem mem_positiveCone_div_iff (a b x : ℂ) (ha : a ≠ 0) :
    x ∈ positiveCone a b ↔ x / a ∈ positiveCone 1 (b / a) := by
  constructor
  · rintro ⟨s, t, hs, ht, hx⟩
    refine ⟨s, t, hs, ht, ?_⟩
    rw [hx]
    simp only [Complex.real_smul, add_div, mul_div_assoc, div_self ha, mul_one]
  · rintro ⟨s, t, hs, ht, hx⟩
    refine ⟨s, t, hs, ht, ?_⟩
    have he := congrArg (fun z : ℂ => z * a) hx
    simpa only [Complex.real_smul, div_mul_cancel₀ _ ha, add_mul, mul_one,
      mul_assoc, div_mul_cancel₀ _ ha] using he

end WP.Geometry.CircularSectors
