import Papers.WP.Proof.Spectral.Classical.ActualAnnularDirichletQuarter
import Papers.WP.Proof.Spectral.Classical.ActualQuarterSpectrumLowerBound
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.HalfPlaneReducedResolvent
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialResolvent

/-! The actual complete elementary cyclic model has no pole in the
spectral right half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ActualOperator
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.Classical
open WP.V5.Spectral.ModelZeta WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable (H : Subgroup SL(2,ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]

/-- The literal complete cyclic quotient has genuine right-half-plane
inverses, also at real spectral parameters. -/
theorem actual_cyclic_model_isResolventAt
    (g : SL(2,ℝ)) (hH : H = Subgroup.zpowers g)
    (hG : GraphSingleValued (closedDifferentialGraph H)) (z : ℂ)
    (hz : z ∈ rightHalfPlane (1/2)) :
    IsResolventAt (laplacian H hG) (z*(1-z)) := by
  by_cases him : (z*(1-z)).im = 0
  · have hi : z.im = 0 := (right_spectral_parameter_real_iff z hz).mp him
    have hR : (1/2 : ℝ) < z.re := hz
    have he : (z.re : ℂ) = z := by
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [hi,Complex.ofReal_im]
    have hBeta : z.re*(1-z.re) < 1/4 := by
      nlinarith only [sq_pos_of_pos (sub_pos.mpr hR)]
    have hSpec : realSpectrum (laplacian H hG) ⊆ Ici (1/4 : ℝ) := by
      subst H
      exact actual_laplacian_realSpectrum_subset_quarter_of_compact (Subgroup.zpowers g) hG
        (actual_cyclic_compact_rayleigh_quarter g)
    have hNot : z.re*(1-z.re) ∉ realSpectrum (laplacian H hG) :=
      fun h => hBeta.not_ge (hSpec h)
    have h := not_not.mp hNot
    rw [← he,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul]
    exact h
  · exact actual_laplacian_has_nonreal_resolvent H hG _ him

/-- The exact complete model inverse is holomorphic across the entire
domain used by the original relative resolvent. -/
theorem actual_cyclic_model_resolvent_analyticOnNhd
    (g : SL(2,ℝ)) (hH : H = Subgroup.zpowers g)
    (hG : GraphSingleValued (closedDifferentialGraph H)) :
    AnalyticOnNhd ℂ (fun z => partialResolvent (laplacian H hG) (z*(1-z)))
      (rightHalfPlane (1/2)) := by
  intro z hz
  have hRes := actual_cyclic_model_isResolventAt H g hH hG z hz
  have hA : AnalyticAt ℂ (fun w : ℂ => w*(1-w)) z :=
    analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
  exact (partialResolvent_analyticAt (laplacian H hG) (z*(1-z)) hRes).comp
    (f := fun w : ℂ => w*(1-w)) hA

end WP.V5.Spectral.SchulzeExact
