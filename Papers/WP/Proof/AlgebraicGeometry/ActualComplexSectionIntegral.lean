import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionStokes

/-! The first Chern integral across a transverse zero in a smooth complex coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open InnerProductSpace
open WP.Geometry.Cohomology ContinuousAlternatingMap MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial


variable {R : ℝ} (hR : 0 < R)

theorem unit_mass (P : Profile R) :
    Integrable (kernel P) ∧ (∫ z, kernel P z) = 1 := by
  constructor
  · have hc : Continuous (kernel P) :=
      (P.continuous.comp (continuous_norm.pow 2)).div_const _
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R)
    intro z hz
    rw [mem_closedBall,dist_zero_right,not_le] at hz
    exact outside P hz
  simpa using mean P (harmonicOnNhd_const (1 : ℝ))

include hR in
theorem integral_of_boundary {a : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ∀ z : ℂ, R < ‖z‖ → a z = -localForm R z) :
    Integrable (fun z => extDeriv a z ![1,Complex.I]) ∧
      (∫ z, extDeriv a z ![1,Complex.I]) = 1 := by
  have hl : ContDiff ℝ ∞ (localForm R) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact dc_smooth J ((trunc_smooth hR).comp (contDiff_id.norm_sq ℝ)).contDiffAt
  have hc : HasCompactSupport (a + localForm R) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R)
    intro z hz
    rw [mem_closedBall,dist_zero_right,not_le] at hz
    exact (congrArg (· + localForm R z) (hb z hz)).trans (neg_add_cancel _)
  obtain ⟨hi,hv⟩ := compact_stokes (ha.add hl) hc
  obtain ⟨hj,hw⟩ := unit_mass (cutoff hR)
  have he : (fun z => extDeriv a z ![1,Complex.I]) =
      fun z => extDeriv (a + localForm R) z ![1,Complex.I] + kernel (cutoff hR) z := by
    funext z
    rw [extDeriv_add (ha.differentiable (by simp) z) (hl.differentiable (by simp) z),
      ← zeroForm_coeff hR, zeroForm, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.neg_apply,add_neg_cancel_right]
  rw [he]
  exact ⟨hi.add hj,(integral_add hi hj).trans (by rw [hv,hw,zero_add])⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial
