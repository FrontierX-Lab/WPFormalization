import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-! The literal normalized physical indicator reads the compressed
Green kernel as its average over the original finite area cell. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped ComplexConjugate ENNReal

namespace WP.V5.Spectral.SchulzeExact

variable {X : Type*} [MeasurableSpace X]

/-- The original normalized indicator of a single finite physical cell.
The surrounding physical period may have infinite area. -/
def physicalNormalizedCell (μ : Measure X) {s : Set X} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) : Lp ℂ 2 μ :=
  (((Real.sqrt (μ.real s))⁻¹ : ℝ) : ℂ) • indicatorConstLp 2 hs hμs (1 : ℂ)

/-- An exact compressed physical Green operator supplies the normalized
cell identity without assuming the whole cyclic measure is finite. -/
theorem physical_normalized_cell_kernel_pairing
    (μ : Measure X) (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (hs₀ : 0 < μ s)
    (C A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hCAdj : C.adjoint = C)
    (hC : ∀ f : Lp ℂ 2 μ, C f =ᵐ[μ] s.indicator f)
    (K : X → X → ℂ)
    (hA : ∀ f : Lp ℂ 2 μ, C (A (C f)) =ᵐ[μ]
      s.indicator (fun x => ∫ y in s, K x y * f y ∂μ)) :
    let u := physicalNormalizedCell μ hs hμs
    inner ℂ u (A u) = (μ.real s)⁻¹ • (∫ x in s, ∫ y in s, K x y ∂μ ∂μ) := by
  intro u
  let c : ℝ := (Real.sqrt (μ.real s))⁻¹
  let I : Lp ℂ 2 μ := indicatorConstLp 2 hs hμs (1 : ℂ)
  have hRaw : u =ᵐ[μ] fun x => (c : ℂ) * s.indicator (fun _ => 1) x := by
    have h := Lp.coeFn_smul (c : ℂ) I
    have hI : I =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [h,hI] with x hx hy
    change (((c : ℂ) • I : Lp ℂ 2 μ) : X → ℂ) x = _
    rw [hx,Pi.smul_apply,smul_eq_mul,hy]
  have hOn : ∀ᵐ x ∂μ.restrict s, u x = (c : ℂ) := by
    filter_upwards [hRaw.filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      ae_restrict_mem hs] with x hx hy
    rw [hx,indicator_of_mem hy,mul_one]
  have hFix : C u = u := by
    apply Lp.ext
    filter_upwards [hC u,hRaw] with x hx hy
    rw [hx,hy]
    by_cases h : x ∈ s
    · rw [indicator_of_mem h,hy]
    · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  have hPair : inner ℂ u (A u) = inner ℂ u (C (A (C u))) := by
    calc
      _ = inner ℂ (C u) (A (C u)) := by rw [hFix]
      _ = _ := by
        rw [← C.adjoint_inner_right, hCAdj]
  rw [hPair,MeasureTheory.L2.inner_def]
  have hOuter : (∫ x, inner ℂ (u x) (C (A (C u)) x) ∂μ) =
      ∫ x in s, inner ℂ (u x) (C (A (C u)) x) ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hA u] with x hx
    by_cases h : x ∈ s
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,hx,indicator_of_notMem h,inner_zero_right]
  rw [hOuter]
  have hRow (x : X) : (∫ y in s, K x y * u y ∂μ) =
      (c : ℂ) * ∫ y in s, K x y ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hOn] with y hy
    rw [hy,mul_comm]
  have hInner : (∫ x in s, inner ℂ (u x) (C (A (C u)) x) ∂μ) =
      ∫ x in s, (((c*c : ℝ) : ℂ) * ∫ y in s, K x y ∂μ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hOn,(hA u).filter_mono Measure.restrict_le_self.absolutelyContinuous.ae_le,
      ae_restrict_mem hs] with x hu hx hxS
    rw [hu,hx,indicator_of_mem hxS,hRow,RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  rw [hInner,integral_const_mul]
  have hR : 0 < μ.real s := ENNReal.toReal_pos hs₀.ne' hμs
  have hC' : c*c = (μ.real s)⁻¹ := by
    dsimp only [c]
    rw [← mul_inv,← pow_two,Real.sq_sqrt hR.le]
  rw [hC',Complex.real_smul]

end WP.V5.Spectral.SchulzeExact
