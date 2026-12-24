import Papers.WP.Proof.Geometry.ComplexConeCoordinates
import Mathlib.Analysis.Complex.Arg

noncomputable section
open Set Real

namespace WP.Geometry.CircularSectors

/-- The oriented determinant is the actual sine of the argument difference, with the
original positive Euclidean norm factors. -/
theorem cross_eq_norm_sin_sub (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    v.re * u.im - v.im * u.re = ‖v‖ * ‖u‖ * Real.sin (u.arg - v.arg) := by
  rw [Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hv, Complex.cos_arg hu]
  field_simp

/-- In the proper upper sector of width strictly below π, determinant and argument order
agree.  The nonzero condition is essential because arg 0 is normalized to zero. -/
theorem upper_arg_order_iff_cross (u v : ℂ) (hu : 0 < u.im) (hv : v ≠ 0)
    (hvi : 0 ≤ v.im) :
    v.arg ≤ u.arg ↔ 0 ≤ v.re * u.im - v.im * u.re := by
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz] at hu
    exact lt_irrefl 0 hu
  have huarg : 0 < u.arg := by
    have hn := Complex.arg_nonneg_iff.mpr hu.le
    have hne : u.arg ≠ 0 := by
      intro hz
      have hi := (Complex.arg_eq_zero_iff.mp hz).2
      linarith
    exact lt_of_le_of_ne hn (Ne.symm hne)
  have huargpi : u.arg < π := Complex.arg_lt_pi_iff.mpr (Or.inr hu.ne')
  have hvarg : 0 ≤ v.arg := Complex.arg_nonneg_iff.mpr hvi
  have hdelta_low : -π < u.arg - v.arg := by linarith [Complex.arg_le_pi v]
  have hdelta_high : u.arg - v.arg < π := by linarith
  have hnorm : 0 < ‖v‖ * ‖u‖ := mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hu0)
  rw [cross_eq_norm_sin_sub u v hu0 hv, mul_nonneg_iff_of_pos_left hnorm]
  constructor
  · intro harg
    exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr harg) hdelta_high.le
  · intro hsin
    by_contra! hneg
    exact (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hneg) hdelta_low).not_ge hsin

/-- Rotating/scaling by the initial ray gives a genuine circular sector.  Unlike a plain
principal-argument interval this definition also covers sectors crossing the global cut. -/
def properCircularSector (a b : ℂ) : Set ℂ :=
  {x | 0 ≤ (x / a).arg ∧ (x / a).arg ≤ (b / a).arg}

/-- Full two-way sector/cone compatibility in the original complex plane.  The endpoint
orientation is the actual positive imaginary part of b/a; no sector exclusion is assumed. -/
theorem mem_properCircularSector_iff_positiveCone (a b x : ℂ) (ha : a ≠ 0)
    (hx : x ≠ 0) (hba : 0 < (b / a).im) :
    x ∈ properCircularSector a b ↔ x ∈ positiveCone a b := by
  rw [mem_positiveCone_div_iff a b x ha, mem_positiveCone_one_iff _ _ hba]
  change (0 ≤ (x / a).arg ∧ (x / a).arg ≤ (b / a).arg) ↔ _
  constructor
  · intro h
    have hi := Complex.arg_nonneg_iff.mp h.1
    exact ⟨hi, (upper_arg_order_iff_cross _ _ hba (div_ne_zero hx ha) hi).mp h.2⟩
  · intro h
    exact ⟨Complex.arg_nonneg_iff.mpr h.1,
      (upper_arg_order_iff_cross _ _ hba (div_ne_zero hx ha) h.1).mpr h.2⟩

end WP.Geometry.CircularSectors
