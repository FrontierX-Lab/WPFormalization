import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedOffSupport
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedNegativeCutExtension

/-! The five actual supports meet only at the original contour junctions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix Metric Set
open scoped Topology

/-- The saddle point and the four intersections of the shifted rays with the matching circle. -/
def actualDividedJunctions (a ρ : ℝ) : Set ℂ :=
  {(a : ℂ), ((a * ρ - 2 * a : ℝ) : ℂ), ((-2 * a - a * ρ : ℝ) : ℂ),
    actualExteriorHolomorphicChart a true ((a * ρ / 2 : ℝ) : ℂ),
    actualExteriorHolomorphicChart a false ((a * ρ / 2 : ℝ) : ℂ)}

theorem finite_actualDividedJunctions (a ρ : ℝ) : (actualDividedJunctions a ρ).Finite := by
  unfold actualDividedJunctions
  exact (finite_singleton _).insert _ |>.insert _ |>.insert _ |>.insert _

private theorem saddle_real_parameter_of_on_real {a q : ℝ} (ha : 0 < a)
    (hq : (saddleContour a q).im = 0) : q = 0 := by
  apply (saddleContour_im_strictAnti ha).injective
  change (saddleContour a q).im = (saddleContour a 0).im
  rw [hq, saddleContour_zero, ofReal_im]

private theorem circle_real_le {a ρ : ℝ} {z : ℂ}
    (hz : z ∈ sphere (-2 * (a : ℂ)) (a * ρ)) :
    z.re ≤ a * ρ - 2 * a := by
  rw [mem_sphere, dist_eq_norm, show z - (-2 * (a : ℂ)) = z + 2 * (a : ℂ) by ring] at hz
  have hR := re_le_norm (z + 2 * (a : ℂ))
  rw [hz] at hR
  norm_num [add_re, mul_re] at hR
  linarith

private theorem exterior_real_imag (a t : ℝ) (upper : Bool) :
    (actualExteriorHolomorphicChart a upper (t : ℂ)).re = -2 * a - t ∧
      (actualExteriorHolomorphicChart a upper (t : ℂ)).im =
        (if upper then 1 else -1 : ℝ) * (Real.sqrt 3 * t) := by
  rw [actualExteriorHolomorphicChart_real]
  cases upper <;> simp [kapaevPhysicalUpperRay, kapaevPhysicalLowerRay]

private theorem positive_support_real {a ρ : ℝ} {z : ℂ}
    (h : z ∈ actualDividedPositiveSegmentSupport a ρ) : z.im = 0 := by
  obtain ⟨t, _, rfl⟩ := h
  exact ofReal_im t

/-- A point of the actual saddle can lie on the positive segment only at the saddle junction. -/
theorem actualDividedSaddle_positive_inter_eq_saddle {a ρ : ℝ} (ha : 0 < a)
    {z : ℂ} (hS : z ∈ range (saddleContour a)) (hP : z ∈ actualDividedPositiveSegmentSupport a ρ) :
    z = (a : ℂ) := by
  obtain ⟨q, rfl⟩ := hS
  have hq := saddle_real_parameter_of_on_real ha (positive_support_real hP)
  rw [hq, saddleContour_zero]

theorem notMem_actualDividedExteriorSupport_of_saddle {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {z : ℂ} (hz : z ∈ range (saddleContour a)) (upper : Bool) :
    z ∉ actualDividedExteriorSupport a ρ upper := by
  obtain ⟨q, rfl⟩ := hz
  rw [actualDividedExteriorSupport_eq_image]
  rintro ⟨t, ht, hEq⟩
  change actualExteriorHolomorphicChart a upper (t : ℂ) = saddleContour a q at hEq
  have hR := (exterior_real_imag a t upper).1
  rw [hEq] at hR
  have hLo := saddleContour_re_lower h.positiveScale q
  have ht₀ := (half_pos (mul_pos h.positiveScale h.positiveRadius)).trans_le ht
  linarith [h.positiveScale]

theorem notMem_actualDividedCircleSupport_of_saddle {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {z : ℂ} (hz : z ∈ range (saddleContour a)) :
    z ∉ sphere (-2 * (a : ℂ)) (a * ρ) := by
  obtain ⟨q, rfl⟩ := hz
  intro hz
  have hLo := saddleContour_re_lower h.positiveScale q
  have hR := circle_real_le hz
  have hScale : a * ρ ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
  linarith [h.positiveScale]

theorem actualDividedExteriorSupport_im_sign {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {z : ℂ} {upper : Bool} (hz : z ∈ actualDividedExteriorSupport a ρ upper) :
    0 < (if upper then 1 else -1 : ℝ) * z.im := by
  rw [actualDividedExteriorSupport_eq_image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  rw [(exterior_real_imag a t upper).2]
  have ht₀ := (half_pos (mul_pos h.positiveScale h.positiveRadius)).trans_le ht
  have hs := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) ht₀
  cases upper <;> simpa using hs

/-- The matching-circle intersection of either original exterior arm is its endpoint. -/
theorem actualDividedExterior_circle_inter_eq_endpoint {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {z : ℂ} {upper : Bool}
    (hE : z ∈ actualDividedExteriorSupport a ρ upper)
    (hC : z ∈ sphere (-2 * (a : ℂ)) (a * ρ)) :
    z = actualExteriorHolomorphicChart a upper ((a * ρ / 2 : ℝ) : ℂ) := by
  rw [actualDividedExteriorSupport_eq_image] at hE
  obtain ⟨t, ht, rfl⟩ := hE
  have ht₀ := (half_pos (mul_pos h.positiveScale h.positiveRadius)).trans_le ht
  rw [mem_sphere, dist_eq_norm] at hC
  change ‖actualExteriorDirection upper * (t : ℂ) - 2 * (a : ℂ) - (-2 * (a : ℂ))‖ =
    a * ρ at hC
  have hComp : actualExteriorDirection upper * (t : ℂ) - 2 * (a : ℂ) - (-2 * (a : ℂ)) =
      actualExteriorDirection upper * (t : ℂ) := by ring
  rw [hComp, norm_mul,
    norm_actualExteriorDirection, norm_real, Real.norm_eq_abs, abs_of_pos ht₀] at hC
  have hEq : t = a * ρ / 2 := by linarith
  rw [hEq]

/-- The positive segment starts at its only matching-circle point. -/
theorem actualDividedPositive_circle_inter_eq_endpoint {a ρ : ℝ}
    {z : ℂ}
    (hP : z ∈ actualDividedPositiveSegmentSupport a ρ)
    (hC : z ∈ sphere (-2 * (a : ℂ)) (a * ρ)) :
    z = ((a * ρ - 2 * a : ℝ) : ℂ) := by
  obtain ⟨t, ht, rfl⟩ := hP
  have hR := circle_real_le hC
  rw [ofReal_re] at hR
  exact congrArg Complex.ofReal (le_antisymm hR ht.1)

theorem actualDividedContour_support_pairwise_off_junction {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {z : ℂ} (hz : z ∉ actualDividedJunctions a ρ) :
    ∀ {k l : Fin 5}, k ≠ l →
      z ∈ (![range (saddleContour a), actualDividedPositiveSegmentSupport a ρ,
        sphere (-2 * (a : ℂ)) (a * ρ), actualDividedExteriorSupport a ρ true,
        actualDividedExteriorSupport a ρ false] : Fin 5 → Set ℂ) k →
      z ∉ (![range (saddleContour a), actualDividedPositiveSegmentSupport a ρ,
        sphere (-2 * (a : ℂ)) (a * ρ), actualDividedExteriorSupport a ρ true,
        actualDividedExteriorSupport a ρ false] : Fin 5 → Set ℂ) l := by
  have hS₁ (hS : z ∈ range (saddleContour a)) (hP : z ∈ actualDividedPositiveSegmentSupport a ρ) :
      False := hz (by simp [actualDividedJunctions, actualDividedSaddle_positive_inter_eq_saddle
        h.positiveScale hS hP])
  have hP₁ (hP : z ∈ actualDividedPositiveSegmentSupport a ρ)
      (hC : z ∈ sphere (-2 * (a : ℂ)) (a * ρ)) : False :=
    hz (by simp [actualDividedJunctions, actualDividedPositive_circle_inter_eq_endpoint hP hC])
  have hPE (hP : z ∈ actualDividedPositiveSegmentSupport a ρ) {b : Bool}
      (hE : z ∈ actualDividedExteriorSupport a ρ b) : False := by
    have hI := actualDividedExteriorSupport_im_sign h hE
    rw [positive_support_real hP, mul_zero] at hI
    exact (lt_irrefl _ hI)
  have hCE (hC : z ∈ sphere (-2 * (a : ℂ)) (a * ρ)) {b : Bool}
      (hE : z ∈ actualDividedExteriorSupport a ρ b) : False := by
    apply hz
    have hEq := actualDividedExterior_circle_inter_eq_endpoint h hE hC
    cases b <;> simp [actualDividedJunctions, hEq]
  have hE (hT : z ∈ actualDividedExteriorSupport a ρ true)
      (hF : z ∈ actualDividedExteriorSupport a ρ false) : False := by
    have h1 := actualDividedExteriorSupport_im_sign h hT
    have h2 := actualDividedExteriorSupport_im_sign h hF
    norm_num at h1 h2
    linarith
  intro k l hkl hK hL
  fin_cases k <;> fin_cases l <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk] at hK hL
  all_goals first | exact hkl rfl | exact hS₁ hK hL | exact hS₁ hL hK |
    exact notMem_actualDividedCircleSupport_of_saddle h hK hL |
    exact notMem_actualDividedCircleSupport_of_saddle h hL hK |
    exact notMem_actualDividedExteriorSupport_of_saddle h hK _ hL |
    exact notMem_actualDividedExteriorSupport_of_saddle h hL _ hK |
    exact hP₁ hK hL | exact hP₁ hL hK | exact hPE hK hL | exact hPE hL hK |
    exact hCE hK hL | exact hCE hL hK | exact hE hK hL | exact hE hL hK

end WP.Analysis.PainleveKapaevSaddleActual
