import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredEndCutoffOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! An embedded end observation transports both variables of a genuine
original Green kernel, with the same physical weight and Hilbert adjoint. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

/-- The exact measured end cutoff transports a compact signed Green
kernel to the physical model with the original two exterior factors. -/
theorem weighted_measured_end_kernel_readout {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (B : Set X) (C : Set Y) (hB : MeasurableSet B)
    (q : X → Y) (hq : MeasurePreserving q (μ.restrict B) (ν.restrict C))
    (θ : X → ℝ) (hOff : ∀ x ∉ B, θ x = 0)
    (J : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hJ : ∀ f : Lp ℂ 2 ν, J f =ᵐ[μ] fun x => (θ x : ℂ) * f (q x))
    (A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (K : Y → Y → ℂ)
    (hRow : ∀ x, MemLp (fun y => conj (K x y)) 2 ν)
    (hA : ∀ f : Lp ℂ 2 ν, A f =ᵐ[ν] fun x => ∫ y, K x y * f y ∂ν) :
    ∀ f : Lp ℂ 2 μ, J (A (J.adjoint f)) =ᵐ[μ]
      fun x => ∫ y, (θ x : ℂ) * K (q x) (q y) * (θ y : ℂ) * f y ∂μ := by
  intro f
  have hQ : Measure.QuasiMeasurePreserving q (μ.restrict B) ν :=
    hq.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
  have hRead := (ae_restrict_iff' hB).mp (hQ.ae (hA (J.adjoint f)))
  filter_upwards [hJ (A (J.adjoint f)),hRead] with x hx hxR
  rw [hx]
  by_cases hxB : x ∈ B
  · rw [hxR hxB]
    let k := (hRow (q x)).toLp (fun y => conj (K (q x) y))
    have hN : (∫ y, K (q x) y * J.adjoint f y ∂ν) =
        ∫ y, K (q x) (q y) * (θ y : ℂ) * f y ∂μ := by
      calc
        _ = inner ℂ k (J.adjoint f) := by
          rw [MeasureTheory.L2.inner_def]
          apply integral_congr_ae
          filter_upwards [(hRow (q x)).coeFn_toLp] with y hy
          change k y = conj (K (q x) y) at hy
          rw [hy]
          simp [RCLike.inner_apply,mul_comm]
        _ = inner ℂ (J k) f := J.adjoint_inner_right k f
        _ = _ := by
          rw [MeasureTheory.L2.inner_def]
          apply integral_congr_ae
          have hK := (ae_restrict_iff' hB).mp (hQ.ae (hRow (q x)).coeFn_toLp)
          filter_upwards [hJ k,hK] with y hy hky
          rw [hy,RCLike.inner_apply]
          by_cases hyB : y ∈ B
          · have he : k (q y) = conj (K (q x) (q y)) := hky hyB
            rw [he,map_mul,Complex.conj_ofReal,Complex.conj_conj]
            ring
          · simp only [hOff y hyB,Complex.ofReal_zero,zero_mul,mul_zero,map_zero]
    rw [hN,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring
  · rw [hOff x hxB,Complex.ofReal_zero,zero_mul]
    symm
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun _ => by simp

/-- Compact observation allows the actual unweighted original kernel to
be read through the measured end, even for nonsmooth local indicators. -/
theorem weighted_measured_end_green_readout_of_compact_weight {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (B : Set X) (C : Set Y) (hB : MeasurableSet B)
    (q : X → Y) (hq : MeasurePreserving q (μ.restrict B) (ν.restrict C))
    (θ : X → ℝ) (hOff : ∀ x ∉ B, θ x = 0)
    (J : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hJ : ∀ f : Lp ℂ 2 ν, J f =ᵐ[μ] fun x => (θ x : ℂ) * f (q x))
    (R W : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (hWAdj : W.adjoint = W)
    (ψ : Y → ℝ) (hW : ∀ f : Lp ℂ 2 ν, W f =ᵐ[ν] fun x => (ψ x : ℂ) * f x)
    (hOne : ∀ x, θ x ≠ 0 → ψ (q x) = 1)
    (K : Y → Y → ℂ)
    (hRow : ∀ x, MemLp (fun y => conj ((ψ x : ℂ) * K x y * (ψ y : ℂ))) 2 ν)
    (hA : ∀ f : Lp ℂ 2 ν, W (R (W f)) =ᵐ[ν]
      fun x => ∫ y, (ψ x : ℂ) * K x y * (ψ y : ℂ) * f y ∂ν) :
    ∀ f : Lp ℂ 2 μ, J (R (J.adjoint f)) =ᵐ[μ]
      fun x => ∫ y, (θ x : ℂ) * K (q x) (q y) * (θ y : ℂ) * f y ∂μ := by
  have hQ : Measure.QuasiMeasurePreserving q (μ.restrict B) ν :=
    hq.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
  have hJW : J.comp W = J := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    have hF := (ae_restrict_iff' hB).mp (hQ.ae (hW f))
    filter_upwards [hJ (W f),hJ f,hF] with x hx hx' hw
    change J (W f) x = J f x
    rw [hx,hx']
    by_cases h : θ x = 0
    · rw [h,Complex.ofReal_zero,zero_mul,zero_mul]
    · have hxB : x ∈ B := by by_contra hn; exact h (hOff x hn)
      rw [hw hxB,hOne x h,Complex.ofReal_one,one_mul]
  have hWJ : W.comp J.adjoint = J.adjoint := by
    have h := congrArg (fun K : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ => K.adjoint) hJW
    rwa [ContinuousLinearMap.adjoint_comp,hWAdj] at h
  intro f
  have hp := weighted_measured_end_kernel_readout μ ν B C hB q hq θ hOff J hJ
    (W.comp (R.comp W)) (fun x y => (ψ x : ℂ) * K x y * (ψ y : ℂ)) hRow hA f
  change J (W (R (W (J.adjoint f)))) =ᵐ[μ] _ at hp
  have h₁ (u : Lp ℂ 2 ν) : J (W u) = J u := congrArg (fun M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ => M u) hJW
  have h₂ : W (J.adjoint f) = J.adjoint f :=
    congrArg (fun M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν => M f) hWJ
  rw [h₂,h₁] at hp
  refine hp.trans (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun y => ?_))
  by_cases hx : θ x = 0
  · simp only [hx,Complex.ofReal_zero,zero_mul]
  by_cases hy : θ y = 0
  · simp only [hy,Complex.ofReal_zero,mul_zero,zero_mul]
  simp only [hOne x hx,hOne y hy,Complex.ofReal_one,one_mul,mul_one]

end WP.V5.Spectral.SchulzeExact
