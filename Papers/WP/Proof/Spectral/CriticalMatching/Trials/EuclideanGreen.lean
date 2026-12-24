import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open Set MeasureTheory InnerProductSpace
open scoped Topology Laplacian ComplexConjugate ContDiff

namespace WP.V5.Task2.CriticalMoving.ActualOperator

private def directionalD (a : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ := fderiv ℝ f x a

private lemma partial_contDiff (a : ℂ) {f : ℂ → ℂ} {n m : ℕ∞ω}
    (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) : ContDiff ℝ m (directionalD a f) :=
  (hf.contDiff_fderiv_apply h).comp (contDiff_id.prodMk contDiff_const)

private lemma partial_partial (a : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (x : ℂ) :
    directionalD a (directionalD a f) x = iteratedFDeriv ℝ 2 f x ![a,a] := by
  let A : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ a
  have hF : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by decide)
  have h := A.hasFDerivAt.comp x ((hF.differentiable (by decide) x).hasFDerivAt)
  change fderiv ℝ (A ∘ fderiv ℝ f) x a = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, iteratedFDeriv_two_apply]
  rfl

private lemma partial_star (a : ℂ) {f : ℂ → ℂ} (h : Differentiable ℝ f) (x : ℂ) :
    directionalD a (fun z => conj (f z)) x = conj (directionalD a f x) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  have hF := L.hasFDerivAt.comp x (h x).hasFDerivAt
  change fderiv ℝ (L ∘ f) x a = _
  rw [hF.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma integral_partial_pair (a : ℂ) {f g : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hcomp : HasCompactSupport f) :
    (∫ x, conj (f x) * directionalD a (directionalD a g) x) =
      -(∫ x, conj (directionalD a f x) * directionalD a g x) := by
  let f₀ : ℂ → ℂ := fun x => conj (f x)
  let g₀ := directionalD a g
  let L : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  have hf₀ : ContDiff ℝ 1 f₀ := L.contDiff.comp hf
  have hg₀ : ContDiff ℝ 1 g₀ := partial_contDiff a hg (by decide)
  have hs₀ : HasCompactSupport f₀ := hcomp.comp_left (map_zero (starRingEnd ℂ))
  have hA : Integrable (fun x => directionalD a f₀ x * g₀ x) :=
    ((partial_contDiff (m := 0) a hf₀ (by decide)).continuous.mul hg₀.continuous).integrable_of_hasCompactSupport
      (hs₀.fderiv_apply ℝ a).mul_right
  have hB : Integrable (fun x => f₀ x * directionalD a g₀ x) :=
    (hf₀.continuous.mul (partial_contDiff (m := 0) a hg₀ (by decide)).continuous).integrable_of_hasCompactSupport
      hs₀.mul_right
  have hC : Integrable (fun x => f₀ x * g₀ x) :=
    (hf₀.continuous.mul hg₀.continuous).integrable_of_hasCompactSupport hs₀.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hA hB hC
    (fun x _ => hf₀.differentiable (by simp) x) (fun x _ => hg₀.differentiable (by simp) x)
  change (∫ x, f₀ x * directionalD a g₀ x) = -(∫ x, directionalD a f₀ x * g₀ x) at h
  simpa only [f₀,g₀,partial_star a (hf.differentiable (by simp))] using h

/-- The actual Euclidean Laplacian of a twice continuously differentiable function is continuous. -/
theorem continuous_euclidean_laplacian_of_contDiff_two {g : ℂ → ℂ}
    (hg : ContDiff ℝ 2 g) : Continuous (Δ g) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp_rw [← partial_partial 1 hg, ← partial_partial Complex.I hg]
  have h (a : ℂ) : Continuous (directionalD a (directionalD a g)) :=
    (partial_contDiff (m := 0) a (partial_contDiff (m := 1) a hg (by decide))
      (by decide)).continuous
  exact (h 1).add (h Complex.I)

theorem continuous_euclidean_laplacian_of_smooth {g : ℂ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : Continuous (Δ g) :=
  continuous_euclidean_laplacian_of_contDiff_two (hg.of_le (by simp))

/-- Green's identity with one derivative of the compact test and two of the second function. -/
theorem euclidean_compact_test_green_contDiff_one_two {f g : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hcomp : HasCompactSupport f) :
    (∫ x, conj (f x) * (-(Δ g x))) =
      ∫ x, conj (fderiv ℝ f x 1) * fderiv ℝ g x 1 +
        conj (fderiv ℝ f x Complex.I) * fderiv ℝ g x Complex.I := by
  have hi (a : ℂ) : Integrable (fun x => conj (f x) * directionalD a (directionalD a g) x) :=
    (Complex.continuous_conj.comp hf.continuous |>.mul
      (partial_contDiff (m := 0) a (partial_contDiff (m := 1) a hg (by decide)) (by decide)).continuous).integrable_of_hasCompactSupport
      (show HasCompactSupport ((conj ∘ f) * directionalD a (directionalD a g)) from
        (hcomp.comp_left (map_zero (starRingEnd ℂ))).mul_right)
  have hj (a : ℂ) : Integrable (fun x => conj (directionalD a f x) * directionalD a g x) :=
    (Complex.continuous_conj.comp (partial_contDiff (m := 0) a hf (by decide)).continuous |>.mul
      (partial_contDiff (m := 0) a hg (by decide)).continuous).integrable_of_hasCompactSupport
      (show HasCompactSupport ((conj ∘ directionalD a f) * directionalD a g) from
        ((hcomp.fderiv_apply ℝ a).comp_left (map_zero (starRingEnd ℂ))).mul_right)
  simp_rw [laplacian_eq_iteratedFDeriv_complexPlane, ← partial_partial 1 hg,
    ← partial_partial Complex.I hg, mul_neg, mul_add]
  rw [integral_neg, integral_add (hi 1) (hi Complex.I), integral_partial_pair 1 hf hg hcomp,
    integral_partial_pair Complex.I hf hg hcomp]
  change -(-_ + -_) = ∫ x, conj (directionalD 1 f x) * directionalD 1 g x +
    conj (directionalD Complex.I f x) * directionalD Complex.I g x
  rw [integral_add (hj 1) (hj Complex.I)]
  ring

/-- Green's identity for the actual Euclidean chart with a compact smooth test. -/
theorem euclidean_compact_test_green {f g : ℂ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hcomp : HasCompactSupport f) :
    (∫ x, conj (f x) * (-(Δ g x))) =
      ∫ x, conj (fderiv ℝ f x 1) * fderiv ℝ g x 1 +
        conj (fderiv ℝ f x Complex.I) * fderiv ℝ g x Complex.I :=
  euclidean_compact_test_green_contDiff_one_two (hf.of_le (by simp)) (hg.of_le (by simp)) hcomp

end WP.V5.Task2.CriticalMoving.ActualOperator
