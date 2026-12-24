import Papers.WP.Proof.AlgebraicGeometry.ActualComplexRadialRestriction

/-! Radial restriction as an integral against Lebesgue measure in a holomorphic disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace Radial

variable {R : ℝ} (P : Profile R) {f : ℂ → ℝ}

private theorem polar_continuous : Continuous (fun p => Complex.polarCoord.symm p) := by
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

theorem mean (hf : HarmonicOnNhd f (closedBall 0 R)) :
    (∫ z, kernel P z * f z) = f 0 := by
  let F (p : ℝ × ℝ) := p.1 • (kernel P (Complex.polarCoord.symm p) * f (Complex.polarCoord.symm p))
  let A := Ioc (0 : ℝ) R
  let B := Ioo (-π) π
  have hi : IntegrableOn F (A ×ˢ B) ((volume : Measure ℝ).prod volume) := by
    let T := Icc (0 : ℝ) R ×ˢ Icc (-π) π
    have hc : Continuous (kernel P) :=
      (P.continuous.comp (continuous_norm.pow 2)).div_const _
    have ht : MapsTo (fun p => Complex.polarCoord.symm p) T (closedBall 0 R) := by
      intro p hp
      rw [mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1]
      exact hp.1.2
    have hs : ContinuousOn F T := continuous_fst.continuousOn.smul
      (((hc.comp polar_continuous).continuousOn).mul
        (hf.continuousOn.comp polar_continuous.continuousOn ht))
    exact (hs.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have he : (∫ z, kernel P z * f z) =
      ∫ r in A, ∫ θ in B, F (r, θ) := by
    rw [← Complex.integral_comp_polarCoord_symm, Measure.volume_eq_prod,
      ← setIntegral_prod F hi]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo)
    · exact prod_mono Ioc_subset_Ioi_self (Subset.refl _)
    · intro p hp
      have hp' : R < p.1 := lt_of_not_ge fun h => hp.2 ⟨⟨hp.1.1, h⟩, hp.1.2⟩
      have ha : R < ‖Complex.polarCoord.symm p‖ := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
        exact hp'
      simp only [outside P ha, zero_mul, smul_zero]
  rw [he]
  have hθ (r : ℝ) (hr : r ∈ A) :
      (∫ θ in B, F (r, θ)) = P.density (r ^ 2) * (2 * r) * f 0 := by
    have hh : HarmonicOnNhd f (closedBall 0 r) :=
      fun z hz => hf z (closedBall_subset_closedBall hr.2 hz)
    simp only [F, B, kernel, Complex.norm_polarCoord_symm, abs_of_pos hr.1, smul_eq_mul,
      integral_const_mul, angular hr.1.le hh]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioc hθ, integral_mul_const, mass, one_mul]

end Radial

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
