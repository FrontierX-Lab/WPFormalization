import Papers.WP.Proof.Geometry.SemiIdealRegion

noncomputable section
open scoped UpperHalfPlane ENNReal MatrixGroups Pointwise
open Set MeasureTheory

namespace WP.Geometry.HyperbolicGaussBonnet

theorem lintegral_exp_neg_positive :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-t))) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (Filter.Eventually.of_forall (fun t => (Real.exp_pos (-t)).le)), integral_exp_neg_Ioi_zero]
  simp only [ENNReal.ofReal_one]

theorem fan_density_integral (a b : ℝ) :
    (∫⁻ p : ℝ × ℝ in triangleParameters a b, ENNReal.ofReal (Real.exp (-p.2))) =
      ENNReal.ofReal (b - a) := by
  change (∫⁻ p : ℝ × ℝ in (Ioo a b) ×ˢ (Ioi 0),
    ENNReal.ofReal (Real.exp (-p.2)) ∂volume.prod volume) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_exp_neg_positive, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo, one_mul]

/-- The exact area of the actual semicircle/vertical-geodesic region.
The parameter endpoints 0 and pi are allowed, so ideal vertices require
no separate improper limit or omitted boundary hypothesis. -/
theorem volume_semiIdealTriangle (c R a b : ℝ) (hR : 0 < R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    volume (semiIdealTriangle c R a b) = ENNReal.ofReal (b - a) := by
  rw [UpperHalfPlane.volume_eq_lintegral, complex_image_semiIdealTriangle c R a b hR ha hab hb,
    ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_triangleParameters a b)
    (fun p _ => (hasFDerivAt_fanPair c R p).hasFDerivWithinAt)
    ((fanPair_injOn c R hR).mono (triangleParameters_subset a b ha hb))]
  calc
    _ = ∫⁻ p : ℝ × ℝ in triangleParameters a b, ENNReal.ofReal (Real.exp (-p.2)) := by
      apply setLIntegral_congr_fun (measurableSet_triangleParameters a b)
      intro p hp
      dsimp only
      rw [WP.Geometry.HyperbolicArea.density_eq_ofReal, ← ENNReal.ofReal_mul (abs_nonneg _)]
      exact congrArg ENNReal.ofReal
        (fanPair_density_jacobian c R hR p (triangleParameters_subset a b ha hb hp).1)
    _ = ENNReal.ofReal (b - a) := fan_density_integral a b

/-- The genuine ideal triangle with endpoints -1, 1, and infinity has area pi
for Mathlib's original Poincare measure. -/
theorem volume_standardIdealTriangle :
    volume {z : ℍ | -1 < z.re ∧ z.re < 1 ∧ 1 < z.re ^ 2 + z.im ^ 2} =
      ENNReal.ofReal Real.pi := by
  simpa only [semiIdealTriangle, Real.cos_pi, Real.cos_zero, one_mul, zero_add,
    sub_zero, one_pow] using
    volume_semiIdealTriangle 0 1 0 Real.pi (by norm_num) le_rfl Real.pi_pos.le le_rfl

/-- Translating or scaling the bounding semicircle leaves the ideal
triangle area unchanged, in the actual original upper-half-plane measure. -/
theorem volume_idealTriangle (c R : ℝ) (hR : 0 < R) :
    volume (semiIdealTriangle c R 0 Real.pi) = ENNReal.ofReal Real.pi := by
  simpa only [sub_zero] using volume_semiIdealTriangle c R 0 Real.pi hR le_rfl Real.pi_pos.le le_rfl

/-- The same area formula holds after every actual orientation-preserving
Mobius isometry; this uses the original invariant Poincare volume. -/
theorem volume_moebius_semiIdealTriangle (A : SL(2, ℝ)) (c R a b : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    volume ((fun z : ℍ => A • z) '' semiIdealTriangle c R a b) =
      ENNReal.ofReal (b - a) := by
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ A) • semiIdealTriangle c R a b) = _
  rw [measure_smul]
  exact volume_semiIdealTriangle c R a b hR ha hab hb

end WP.Geometry.HyperbolicGaussBonnet
