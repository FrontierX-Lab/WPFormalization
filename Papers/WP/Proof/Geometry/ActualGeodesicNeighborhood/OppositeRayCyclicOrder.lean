import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The sign of the Klein determinant at a three-ray junction determines
the cyclic order without a restriction on the principal argument branch. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.GeodesicNeighborhood

/-- If the joining ray lies on the positive side of a directed line,
the line's forward ray, the joining ray and its backward ray occur in
that positive cyclic order. -/
theorem complex_opposite_rays_positive_cross_cyclic_order (x y : ℂ)
    (hCross : 0 < x.re * y.im - x.im * y.re) :
    (x.arg < y.arg ∧ y.arg < (-x).arg) ∨
    (y.arg < (-x).arg ∧ (-x).arg < x.arg) ∨
    ((-x).arg < x.arg ∧ x.arg < y.arg) := by
  have hx : x ≠ 0 := by
    intro h
    simp [h] at hCross
  have hy : y ≠ 0 := by
    intro h
    simp [h] at hCross
  have hSin : 0 < Real.sin (y.arg - x.arg) := by
    rw [Real.sin_sub,Complex.sin_arg,Complex.cos_arg hx,Complex.sin_arg,Complex.cos_arg hy,
      div_mul_div_comm,div_mul_div_comm,mul_comm ‖y‖ ‖x‖,← sub_div,
      mul_comm y.im x.re,mul_comm y.re x.im]
    exact div_pos hCross (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))
  have hUpper : y.arg - x.arg < Real.pi := by
    by_contra! h
    have hBound := Complex.neg_pi_lt_arg x
    have hNon := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ y.arg - x.arg - Real.pi by linarith)
      (show y.arg - x.arg - Real.pi ≤ Real.pi by linarith [Complex.arg_le_pi y])
    rw [Real.sin_sub_pi] at hNon
    linarith
  by_cases h₀ : x.arg ≤ 0
  · have hBack : (-x).arg = x.arg + Real.pi := by
      rcases lt_or_eq_of_le h₀ with h | h
      · exact Complex.arg_neg_eq_arg_add_pi_of_im_neg (Complex.arg_neg_iff.mp h)
      · obtain ⟨hRe,hIm⟩ := Complex.arg_eq_zero_iff.mp h
        have hRePos : 0 < x.re := lt_of_le_of_ne hRe (fun hZero =>
          hx (Complex.ext hZero.symm hIm))
        exact Complex.arg_neg_eq_arg_add_pi_iff.mpr (Or.inr ⟨hIm,hRePos⟩)
    refine Or.inl ⟨?_,by rw [hBack]; linarith⟩
    by_contra! h
    exact hSin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by linarith) (by linarith [Complex.neg_pi_lt_arg y]))
  · have hX : 0 < x.arg := lt_of_not_ge h₀
    have hBack : (-x).arg = x.arg - Real.pi := by
      apply Complex.arg_neg_eq_arg_sub_pi_iff.mpr
      rcases lt_or_eq_of_le (Complex.arg_nonneg_iff.mp hX.le) with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h.symm,?_⟩
        by_contra! hRe
        exact hX.ne' (Complex.arg_eq_zero_iff.mpr ⟨hRe,h.symm⟩)
    rcases lt_or_ge x.arg y.arg with h | h
    · exact Or.inr (Or.inr ⟨by rw [hBack]; linarith [Real.pi_pos],h⟩)
    · refine Or.inr (Or.inl ⟨?_,by rw [hBack]; linarith [Real.pi_pos]⟩)
      rw [hBack]
      by_contra! h'
      exact hSin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))

end WP.V5.Stage1.GeodesicNeighborhood
