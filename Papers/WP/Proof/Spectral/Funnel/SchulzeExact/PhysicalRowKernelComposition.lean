import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The a.e. operator readout of the two measured model rows is the
pointwise contracted end kernel, with the same physical area. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem integrable_smul_l2_physical_row (μ : Measure X) (u : X → E)
    (hu : MemLp u 2 μ) (f : Lp ℂ 2 μ) :
    Integrable (fun x => (f x : ℂ) • u x) μ := by
  exact memLp_one_iff_integrable.mp ((Lp.memLp f).smul hu)

/-- The adjoint of original evaluation against a square-integrable
row is integration of that row against the true physical function. -/
theorem physical_row_adjoint_eq_integral
    (μ : Measure X) (u : X → E) (hu : MemLp u 2 μ)
    (K : E →L[ℂ] Lp ℂ 2 μ)
    (hK : ∀ v : E, K v =ᵐ[μ] fun x => inner ℂ (u x) v)
    (f : Lp ℂ 2 μ) :
    K.adjoint f = ∫ x, f x • u x ∂μ := by
  apply ext_inner_left ℂ
  intro v
  rw [← integral_inner (integrable_smul_l2_physical_row μ u hu f),
    ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hK v] with x hx
  rw [hx,inner_smul_right,RCLike.inner_apply,inner_conj_symm]

/-- The original separated two-cutoff operator acts by its contracted
kernel on the same noncompact cyclic physical model. -/
theorem physical_row_kernel_composition
    (μ : Measure X) (u v : X → E) (hv : MemLp v 2 μ)
    (K L : E →L[ℂ] Lp ℂ 2 μ) (M : E →L[ℂ] E)
    (hK : ∀ b : E, K b =ᵐ[μ] fun x => inner ℂ (u x) b)
    (hL : ∀ b : E, L b =ᵐ[μ] fun x => inner ℂ (v x) b)
    (f : Lp ℂ 2 μ) :
    K (M (L.adjoint f)) =ᵐ[μ] fun x =>
      ∫ y, inner ℂ (u x) (M (v y)) * f y ∂μ := by
  filter_upwards [hK (M (L.adjoint f))] with x hx
  rw [hx,physical_row_adjoint_eq_integral μ v hv L hL f]
  have hI := integrable_smul_l2_physical_row μ v hv f
  rw [← M.integral_comp_comm hI,
    ← integral_inner (M.integrable_comp hI)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [map_smul,inner_smul_right,mul_comm]

end WP.V5.Spectral.SchulzeExact
