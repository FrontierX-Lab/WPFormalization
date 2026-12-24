import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FixedCellKernelTransfer
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.WeightedMeasuredEndKernel

/-! The same measured cyclic Hilbert space embeds into the fixed full
signed period, with its literal active support also at zero waist. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

/-- The linear isometry to the fixed signed physical period reads
original functions on their active region and has no inactive mass. -/
theorem exists_actual_fixed_period_embedding {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (U : Set X) (hU : MeasurableSet U) (q : X → Y)
    (E : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict U)) (hESurj : Function.Surjective E)
    (hE : ∀ f : Lp ℂ 2 ν, E f =ᵐ[μ.restrict U] f ∘ q) :
    ∃ J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ,
      (∀ f : Lp ℂ 2 ν, J f =ᵐ[μ] U.indicator (f ∘ q)) ∧
      ∀ f : Lp ℂ 2 μ, (∀ᵐ x ∂μ, x ∉ U → f x = 0) →
        J (J.toContinuousLinearMap.adjoint f) = f := by
  obtain ⟨I,hI⟩ := exists_fixed_cell_zero_extension μ U hU
  let J := I.comp E
  refine ⟨J,?_,?_⟩
  · intro f
    have hEq := (ae_restrict_iff' hU).mp (hE f)
    filter_upwards [hI (E f),hEq] with x hx h
    change I (E f) x = _
    rw [hx]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU,indicator_of_mem hxU,h hxU]
    · rw [indicator_of_notMem hxU,indicator_of_notMem hxU]
  · intro f hf
    have hEI (u : Lp ℂ 2 (μ.restrict U)) : E (E.toContinuousLinearMap.adjoint u) = u := by
      obtain ⟨v,rfl⟩ := hESurj u
      have h := congrArg (fun M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν => M v) E.adjoint_comp_self
      change E.toContinuousLinearMap.adjoint (E v) = v at h
      rw [h]
    have hAdj : J.toContinuousLinearMap.adjoint =
        E.toContinuousLinearMap.adjoint.comp I.toContinuousLinearMap.adjoint := by
      rw [show J.toContinuousLinearMap = I.toContinuousLinearMap.comp E.toContinuousLinearMap from rfl,
        ContinuousLinearMap.adjoint_comp]
    rw [hAdj]
    change I (E (E.toContinuousLinearMap.adjoint (I.toContinuousLinearMap.adjoint f))) = f
    rw [hEI]
    exact fixed_cell_zero_extension_adjoint_recover μ U hU I hI f hf

/-- A physical compact compression transports the model signed kernel
to the fixed whole period by its genuine measured isometry. -/
theorem actual_fixed_period_compact_kernel_transport {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (U O : Set X) (hU : MeasurableSet U) (hO : MeasurableSet O) (hOU : O ⊆ U)
    (q : X → Y) (hq : MeasurePreserving q (μ.restrict U) ν)
    (J : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) (hJ : ∀ f : Lp ℂ 2 ν, J f =ᵐ[μ] U.indicator (f ∘ q))
    (C : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hC : C.adjoint = C)
    (hCR : ∀ f : Lp ℂ 2 μ, C f =ᵐ[μ] O.indicator f)
    (R W : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (hWAdj : W.adjoint = W)
    (ψ : Y → ℝ) (hW : ∀ f : Lp ℂ 2 ν, W f =ᵐ[ν] fun x => (ψ x : ℂ) * f x)
    (hOne : ∀ x ∈ O, ψ (q x) = 1) (K : Y → Y → ℂ)
    (hRow : ∀ x, MemLp (fun y => conj ((ψ x : ℂ) * K x y * (ψ y : ℂ))) 2 ν)
    (hA : ∀ f : Lp ℂ 2 ν, W (R (W f)) =ᵐ[ν]
      fun x => ∫ y, (ψ x : ℂ) * K x y * (ψ y : ℂ) * f y ∂ν) :
    ∀ f : Lp ℂ 2 μ, C (J (R (J.adjoint (C f)))) =ᵐ[μ]
      O.indicator (fun x => ∫ y in O, K (q x) (q y) * f y ∂μ) := by
  let θ (x : X) : ℝ := O.indicator (fun _ => 1) x
  let V := C.comp J
  have hθ (x : X) (hx : x ∉ U) : θ x = 0 := indicator_of_notMem (fun h => hx (hOU h)) _
  have hV : ∀ f : Lp ℂ 2 ν, V f =ᵐ[μ] fun x => (θ x : ℂ) * f (q x) := by
    intro f
    filter_upwards [hCR (J f),hJ f] with x hx hy
    change C (J f) x = _
    rw [hx]
    dsimp only [θ]
    by_cases h : x ∈ O
    · rw [indicator_of_mem h,indicator_of_mem h,hy,indicator_of_mem (hOU h),Function.comp_apply,
        Complex.ofReal_one,one_mul]
    · rw [indicator_of_notMem h,indicator_of_notMem h,Complex.ofReal_zero,zero_mul]
  have hVO (x : X) (hx : θ x ≠ 0) : ψ (q x) = 1 := by
    apply hOne x
    by_contra h
    exact hx (indicator_of_notMem h _)
  have hMP : MeasurePreserving q (μ.restrict U) (ν.restrict univ) := by
    rw [Measure.restrict_univ]
    exact hq
  intro f
  have hRead := weighted_measured_end_green_readout_of_compact_weight μ ν U univ hU q hMP θ hθ
    V hV R W hWAdj ψ hW hVO K hRow hA f
  have hAdj : V.adjoint = J.adjoint.comp C := by
    change (C.comp J).adjoint = _
    rw [ContinuousLinearMap.adjoint_comp,hC]
  rw [hAdj] at hRead
  change C (J (R (J.adjoint (C f)))) =ᵐ[μ] _ at hRead
  refine hRead.trans (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ O
  · rw [indicator_of_mem hx,← integral_indicator hO]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ O
      · simp only [θ,indicator_of_mem hx,indicator_of_mem hy,Complex.ofReal_one,one_mul,mul_one]
      · simp only [θ,indicator_of_mem hx,indicator_of_notMem hy,Complex.ofReal_zero,mul_zero,zero_mul]
  · rw [indicator_of_notMem hx]
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun _ => by
      simp only [θ,indicator_of_notMem hx,Complex.ofReal_zero,zero_mul,Pi.zero_apply]

/-- The physical indicator is the self-adjoint projection to the
actual measured set, using the genuine restriction and zero extension. -/
theorem exists_measured_indicator_projection {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (C : Set X) (hC : MeasurableSet C) :
    ∃ Q : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, Q.adjoint = Q ∧
      ∀ f : Lp ℂ 2 μ, Q f =ᵐ[μ] C.indicator f := by
  obtain ⟨I,hI⟩ := exists_fixed_cell_zero_extension μ C hC
  let J := I.toContinuousLinearMap
  let Q := J.comp J.adjoint
  have hQ : Q.adjoint = Q := by
    change (J.comp J.adjoint).adjoint = J.comp J.adjoint
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  refine ⟨Q,hQ,?_⟩
  intro f
  have hR := fixed_cell_zero_extension_adjoint_readout μ C hC I hI f
  rw [Filter.EventuallyEq,ae_restrict_iff' hC] at hR
  filter_upwards [hI (J.adjoint f),hR] with x hx hy
  change I (J.adjoint f) x = _
  rw [hx]
  by_cases hxC : x ∈ C
  · rw [indicator_of_mem hxC,indicator_of_mem hxC,hy hxC]
  · rw [indicator_of_notMem hxC,indicator_of_notMem hxC]

end WP.V5.Spectral.SchulzeExact
