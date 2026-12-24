import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGeometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A genuine holomorphic chart straightens the original nonlinear saddle. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set
open scoped Topology

private def saddleDPolynomial (z : ℂ) : ℂ :=
  1 + (8 / 3 : ℂ) * z ^ 2 + (16 / 5 : ℂ) * z ^ 4

private def saddleDExtension (z : ℂ) : ℂ := saddleDPolynomial z ^ (1 / 2 : ℂ)

private def saddlePBase (z : ℂ) : ℂ := z ^ 2 + 1 / 2 + saddleDExtension z / 2

private def saddlePExtension (z : ℂ) : ℂ := saddlePBase z ^ (1 / 2 : ℂ)

/-- The actual real-parameter saddle continued in its original parameter. -/
def saddleContourHolomorphic (a : ℝ) (z : ℂ) : ℂ :=
  3 * (a : ℂ) * (saddlePExtension z - z * I) ^ 2 - 2 * a

private lemma ofReal_sqrt_cpow (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow]
  simpa using ofReal_cpow hx (1 / 2 : ℝ)

private lemma saddleDPolynomial_real (q : ℝ) :
    saddleDPolynomial (q : ℂ) = ((1 + (8 / 3 : ℝ) * q ^ 2 + (16 / 5 : ℝ) * q ^ 4 : ℝ) : ℂ) := by
  simp [saddleDPolynomial]

private lemma saddleDExtension_real (q : ℝ) :
    saddleDExtension (q : ℂ) = (saddleD q : ℂ) := by
  rw [saddleDExtension, saddleDPolynomial_real, saddleD, ofReal_sqrt_cpow _ (by positivity)]

private lemma saddlePBase_real (q : ℝ) :
    saddlePBase (q : ℂ) = ((q ^ 2 + 1 / 2 + saddleD q / 2 : ℝ) : ℂ) := by
  simp [saddlePBase, saddleDExtension_real]

private lemma saddlePExtension_real (q : ℝ) :
    saddlePExtension (q : ℂ) = (saddleP q : ℂ) := by
  rw [saddlePExtension, saddlePBase_real, saddleP]
  exact (ofReal_sqrt_cpow _ (by have := saddleD_ge_one q; positivity)).symm

@[simp] theorem saddleContourHolomorphic_real (a q : ℝ) :
    saddleContourHolomorphic a (q : ℂ) = saddleContour a q := by
  rw [saddleContourHolomorphic, saddlePExtension_real, saddleContour, saddleV]

/-- Each original saddle point has a holomorphic continuation in the literal real parameter. -/
theorem saddleContourHolomorphic_analyticAt (a q : ℝ) :
    AnalyticAt ℂ (saddleContourHolomorphic a) (q : ℂ) := by
  have hDa : AnalyticAt ℂ saddleDPolynomial (q : ℂ) := by
    unfold saddleDPolynomial
    fun_prop
  have hDs : saddleDPolynomial (q : ℂ) ∈ slitPlane := by
    rw [saddleDPolynomial_real, ofReal_mem_slitPlane]
    positivity
  have hD : AnalyticAt ℂ saddleDExtension (q : ℂ) := hDa.cpow analyticAt_const hDs
  have hPa : AnalyticAt ℂ saddlePBase (q : ℂ) := by
    unfold saddlePBase
    fun_prop
  have hPs : saddlePBase (q : ℂ) ∈ slitPlane := by
    rw [saddlePBase_real, ofReal_mem_slitPlane]
    have := saddleD_ge_one q
    positivity
  have hP : AnalyticAt ℂ saddlePExtension (q : ℂ) := hPa.cpow analyticAt_const hPs
  unfold saddleContourHolomorphic
  fun_prop

/-- The derivative in the complex chart is the orientation used in the actual Cauchy integral. -/
theorem deriv_saddleContourHolomorphic (a q : ℝ) :
    deriv (saddleContourHolomorphic a) (q : ℂ) = saddleContourDeriv a q := by
  have h := (saddleContourHolomorphic_analyticAt a q).differentiableAt.hasDerivAt.comp_ofReal
  have h' : HasDerivAt (saddleContour a) (deriv (saddleContourHolomorphic a) (q : ℂ)) q :=
    HasDerivAt.congr_of_eventuallyEq h
      (Eventually.of_forall fun s => (saddleContourHolomorphic_real a s).symm)
  exact h'.unique (saddleContour_hasDerivAt a q)

/-- The inverse chart is analytic at every point of the physical saddle. -/
theorem exists_saddleContourHolomorphic_inverse {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ (saddleContour a q) ∧
      (ψ ∘ saddleContourHolomorphic a) =ᶠ[𝓝 (q : ℂ)] id ∧
      (saddleContourHolomorphic a ∘ ψ) =ᶠ[𝓝 (saddleContour a q)] id := by
  have hA := saddleContourHolomorphic_analyticAt a q
  have hn : deriv (saddleContourHolomorphic a) (q : ℂ) ≠ 0 := by
    rw [deriv_saddleContourHolomorphic]
    exact saddleContourDeriv_ne_zero ha q
  refine ⟨hA.hasStrictDerivAt.localInverse _ _ _ hn, ?_, ?_, ?_⟩
  · simpa only [saddleContourHolomorphic_real] using hA.analyticAt_localInverse hn
  · exact hA.hasStrictDerivAt.eventually_left_inverse hn
  · rw [← saddleContourHolomorphic_real]
    exact hA.hasStrictDerivAt.eventually_right_inverse hn

end WP.Analysis.PainleveKapaevSaddleActual
