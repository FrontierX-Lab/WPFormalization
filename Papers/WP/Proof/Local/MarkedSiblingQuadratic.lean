import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingMoment
import Batteries.Tactic.OpenPrivate

/-! A quadratic centered log moment bound for the actual right sibling count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open private rightSiblingCountReal rightSiblingCountReal_exp_mem_interior
  measurable_rightSiblingCountReal from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingMoment

theorem sibling_cgf_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℝ in 𝓝 0,
      cgf rightSiblingCountReal actualOrdinaryRightSiblingStepLaw v -
        v * actualOrdinaryRightSiblingMean ≤ C * v ^ 2 := by
  let μ := actualOrdinaryRightSiblingStepLaw
  have : IsProbabilityMeasure μ := actualOrdinaryRightSiblingStepLaw_probability
  obtain ⟨p,hp⟩ := analyticAt_cgf rightSiblingCountReal_exp_mem_interior
  have hd : p.coeff 1 = actualOrdinaryRightSiblingMean := by
    change p 1 (fun _ => 1) = _
    rw [← hp.hasDerivAt.deriv,deriv_cgf_zero rightSiblingCountReal_exp_mem_interior,
      probReal_univ,div_one]
    rfl
  obtain ⟨C,hC,hb⟩ := (hp.isBigO_sub_partialSum_pow 2).exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hb.bound] with v hv
  have he : p.partialSum 2 v = v * actualOrdinaryRightSiblingMean := by
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_one,
      hp.coeff_zero,cgf_zero,zero_add,p.apply_eq_prod_smul_coeff,hd]
    simp
  rw [zero_add,he,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg |v|),sq_abs] at hv
  exact (le_abs_self _).trans hv

end WP.V5.Brownian.BC.OrdinaryOffspring
