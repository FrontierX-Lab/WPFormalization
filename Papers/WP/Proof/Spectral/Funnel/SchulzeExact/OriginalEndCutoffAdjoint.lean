import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalEndLocalTransport
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredEndCutoffOperator
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ClosedGraphTransport
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The adjoint of the actual bounded end cutoff is the literal
zero-extension of the conjugated multiplier through the measured end. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set InnerProductSpace
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.IsometricTransplant WP.V5.Stage1.LocalTrialTransport

/-- The public adjoint of the measured cutoff is exactly the original
zero-extended reverse transport of the conjugate cutoff. -/
theorem measured_end_cutoff_adjoint_readout
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [T2Space X] [T2Space Y]
    (μ : Measure X) (ν : Measure Y) (B : Set X) (C : Set Y) (hB : IsOpen B) (hC : IsOpen C)
    (E : B ≃ₜ C) (hMP : MeasurePreserving E (μ.comap Subtype.val) (ν.comap Subtype.val))
    (e : X → Y) (hE : ∀ x : B, (E x).val = e x.val)
    (χ : X → ℂ) (hχ : Measurable χ) (M : ℝ≥0) (hχBound : ∀ x ∈ B, ‖χ x‖ ≤ M)
    (hχOff : ∀ x ∉ B, χ x = 0)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ u : Lp ℂ 2 ν, T u =ᵐ[μ] fun x => χ x * u (e x))
    (v : X → ℂ) (hv : MemLp v 2 μ) :
    let f := transport E (fun x : B => star (χ x.val) * v x.val)
    ∃ hf : MemLp f 2 ν, T.adjoint (hv.toLp v) = hf.toLp f := by
  let g (x : X) := star (χ x) * v x
  let f := transport E (fun x : B => g x.val)
  have hgMeas : AEStronglyMeasurable g μ :=
    (Complex.continuous_conj.measurable.comp hχ).aestronglyMeasurable.mul hv.aestronglyMeasurable
  have hg (x : X) : ‖g x‖ ≤ (M : ℝ) * ‖v x‖ := by
    change ‖star (χ x) * v x‖ ≤ (M : ℝ) * ‖v x‖
    by_cases hx : x ∈ B
    · rw [norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_right (hχBound x hx) (norm_nonneg _)
    · rw [hχOff x hx,star_zero,zero_mul,norm_zero]
      positivity
  have hgLp : MemLp g 2 μ := hv.of_le_mul hgMeas (ae_of_all _ hg)
  let hf := memLp_open_transport hB hC E μ ν hMP g hgLp
  refine ⟨hf,?_⟩
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  have hLeft : (fun x => inner ℂ ((T u) x) ((hv.toLp v) x)) =ᵐ[μ]
      fun x => inner ℂ (χ x * u (e x)) (v x) := by
    filter_upwards [hT u,hv.coeFn_toLp] with x hTx hvx
    rw [hTx,hvx]
  have hRight : (fun y => inner ℂ (u y) ((hf.toLp f) y)) =ᵐ[ν]
      fun y => inner ℂ (u y) (f y) :=
    hf.coeFn_toLp.mono fun y hy => congrArg (inner ℂ (u y)) hy
  rw [integral_congr_ae hLeft,integral_congr_ae hRight]
  have hLB (x : X) (hx : x ∉ B) : inner ℂ (χ x * u (e x)) (v x) = 0 := by
    rw [hχOff x hx,zero_mul,inner_zero_left]
  have hRC (y : Y) (hy : y ∉ C) : inner ℂ (u y) (f y) = 0 := by
    rw [show f y = 0 from transport_off E _ hy,inner_zero_right]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hLB,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hRC,
    ← integral_subtype_comap hB.measurableSet,← integral_subtype_comap hC.measurableSet,
    ← hMP.integral_comp E.measurableEmbedding]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change inner ℂ (χ x.val * u (e x.val)) (v x.val) =
    inner ℂ (u (E x).val) (f (E x).val)
  have hFx : f (E x).val = g x.val := by
    change transport E (fun p : B => g p.val) (E x).val = g x.val
    rw [transport_on,E.symm_apply_apply]
  rw [hFx,hE]
  change inner ℂ (χ x.val • u (e x.val)) (v x.val) =
    inner ℂ (u (e x.val)) (star (χ x.val) • v x.val)
  rw [inner_smul_left,inner_smul_right]
  rfl

end WP.V5.Spectral.SchulzeExact
