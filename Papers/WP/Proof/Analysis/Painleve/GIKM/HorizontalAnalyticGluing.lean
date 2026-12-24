import Mathlib.Analysis.Complex.HasPrimitives

/-! Local Morera gluing along the straightened physical contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis
open Complex Set Filter MeasureTheory
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def horizontalBoundary (f : ℂ → E) (u v a b : ℝ) : E :=
  (∫ x in u..v, f (x + a * I)) - (∫ x in u..v, f (x + b * I)) +
    I • (∫ y in a..b, f (v + y * I)) - I • (∫ y in a..b, f (u + y * I))

private lemma zero_horizontalBoundary {U : Set ℂ} {f : ℂ → E}
    (hc : ContinuousOn f U) {u v a b : ℝ}
    (hU : [[u, v]] ×ℂ [[a, b]] ⊆ U)
    (hd : ∀ z ∈ Ioo (min u v) (max u v) ×ℂ Ioo (min a b) (max a b),
      DifferentiableAt ℂ f z) :
    horizontalBoundary f u v a b = 0 := by
  have H := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    (u + a * I) (v + b * I)
  have hd' : DifferentiableOn ℂ f
      (Ioo (min u v) (max u v) ×ℂ Ioo (min a b) (max a b)) :=
    fun z hz => (hd z hz).differentiableWithinAt
  simpa [horizontalBoundary] using H (by simpa using hc.mono hU) (by simpa using hd')

private lemma horizontalBoundary_add_adjacent {U : Set ℂ} {f : ℂ → E}
    (hc : ContinuousOn f U) {u v a b t : ℝ}
    (hab : a ≤ b) (hat : a ≤ t) (htb : t ≤ b)
    (hU : [[u, v]] ×ℂ [[a, b]] ⊆ U) :
    horizontalBoundary f u v a t + horizontalBoundary f u v t b =
      horizontalBoundary f u v a b := by
  have hVert (x : ℝ) (hx : x ∈ [[u, v]]) {r s : ℝ} (hr : a ≤ r) (hs : s ≤ b)
      (hrs : r ≤ s) : IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume r s := by
    apply ContinuousOn.intervalIntegrable
    apply hc.comp (by fun_prop)
    intro y hy
    apply hU
    rw [uIcc_of_le hrs] at hy
    simpa [mem_reProdIm, uIcc_of_le hab] using
      And.intro hx (And.intro (hr.trans hy.1) (hy.2.trans hs))
  have hu := intervalIntegral.integral_add_adjacent_intervals
    (hVert u left_mem_uIcc le_rfl htb hat) (hVert u left_mem_uIcc hat le_rfl htb)
  have hv := intervalIntegral.integral_add_adjacent_intervals
    (hVert v right_mem_uIcc le_rfl htb hat) (hVert v right_mem_uIcc hat le_rfl htb)
  simp only [horizontalBoundary, ← hu, ← hv, smul_add]
  abel

private lemma horizontalRectangle_isConservativeOn {U : Set ℂ} {f : ℂ → E} {c : ℝ}
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U, z.im ≠ c → DifferentiableAt ℂ f z)
    (z w : ℂ) (hzw : z.im ≤ w.im) (hU : Rectangle z w ⊆ U) :
    wedgeIntegral z w f = -wedgeIntegral w z f := by
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  change horizontalBoundary f z.re w.re z.im w.im = 0
  have hPart {a b : ℝ} (ha : z.im ≤ a) (hb : b ≤ w.im) (hab : a ≤ b)
      (hside : b ≤ c ∨ c ≤ a) :
      horizontalBoundary f z.re w.re a b = 0 := by
    have hsub : [[z.re, w.re]] ×ℂ [[a, b]] ⊆ U := by
      intro p hp
      apply hU
      rw [mem_reProdIm, uIcc_of_le hab] at hp
      rw [Rectangle, mem_reProdIm, uIcc_of_le hzw]
      exact ⟨hp.1, ha.trans hp.2.1, hp.2.2.trans hb⟩
    apply zero_horizontalBoundary hc hsub
    intro p hp
    rw [mem_reProdIm, min_eq_left hab, max_eq_right hab] at hp
    refine hd p (hsub ?_) ?_
    · change p.re ∈ [[z.re, w.re]] ∧ p.im ∈ [[a, b]]
      rw [uIcc_of_le hab]
      exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    · rcases hside with hs | hs
      · exact (hp.2.2.trans_le hs).ne
      · exact (hs.trans_lt hp.2.1).ne'
  by_cases hw : w.im ≤ c
  · exact hPart le_rfl le_rfl hzw (Or.inl hw)
  by_cases hz : c ≤ z.im
  · exact hPart le_rfl le_rfl hzw (Or.inr hz)
  have hzc := le_of_not_ge hz
  have hcw := le_of_not_ge hw
  rw [← horizontalBoundary_add_adjacent hc hzw hzc hcw hU,
    hPart le_rfl hcw hzc (Or.inl le_rfl), hPart hzc le_rfl hcw (Or.inr le_rfl), add_zero]

variable [CompleteSpace E]

/-- A continuous function holomorphic on both sides of a horizontal line glues holomorphically. -/
theorem differentiableOn_of_horizontal_gluing {U : Set ℂ} {f : ℂ → E} (hU : IsOpen U)
    (hc : ContinuousOn f U) (c : ℝ)
    (hd : ∀ z ∈ U, z.im ≠ c → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨?_, hc⟩
  intro z w hz
  rcases le_total z.im w.im with h | h
  · exact horizontalRectangle_isConservativeOn hc hd z w h hz
  · have hw : Rectangle w z ⊆ U := by simpa only [Rectangle, uIcc_comm] using hz
    have he := horizontalRectangle_isConservativeOn hc hd w z h hw
    rw [he, neg_neg]

end WP.Analysis
