import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleAnalytic

/-! Metric covariance for developing maps related by a Möbius transformation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative


open ComplexEtale


variable {d : ℕ}
local notation "B" => (Model d × ℂ)
local notation "K" => prodJ (Hermitian.J d)
variable {p : Model d × ℂ} {F : Model d × ℂ → Model d × ℂ}
    {f g : Model d × ℂ → ℝ} {c : Model d × ℂ → ℂ}

open WP.V5.Spectral.FilledWeightCocycle
open scoped UpperHalfPlane MatrixGroups

theorem mobius_derivative (P : SL(2, ℝ)) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (mobiusComplex P) z ∧
      1 / z.im ^ 2 = 1 / (mobiusComplex P z).im ^ 2 *
        Complex.normSq (deriv (mobiusComplex P) z) := by
  let w : ℍ := ⟨z,hz⟩
  have he : mobiusComplex P z = ↑(P • w) := by
    change mobiusComplex P w = _
    rw [mobiusComplex,UpperHalfPlane.ofComplex_apply]
  have hw : 1 / z.im ^ 2 = 1 / (mobiusComplex P z).im ^ 2 *
      Complex.normSq (deriv (mobiusComplex P) z) := by
    rw [he,Complex.normSq_eq_norm_sq]
    exact mobius_hyperbolic_weight P w
  refine ⟨differentiableAt_of_deriv_ne_zero (fun hn => ?_),hw⟩
  rw [hn,map_zero,mul_zero] at hw
  exact (one_div_ne_zero (pow_ne_zero 2 hz.ne')) hw

def PullMetric (a : ℝ) (g : ℂ → ℂ) (z : ℂ) : Prop :=
  0 < (g z).im ∧ DifferentiableAt ℂ g z ∧
    2 * Real.exp a * (g z).im ^ 2 = Complex.normSq (deriv g z)

theorem metric_covariance {a b : ℝ} {h k t : ℂ → ℂ} {z c : ℂ}
    (P : SL(2, ℝ)) (hf : PullMetric a h z) (hg : PullMetric b k (t z))
    (ht : HasDerivAt t c z) (he : h =ᶠ[𝓝 z] mobiusComplex P ∘ k ∘ t) :
    Real.exp a = Real.exp b * Complex.normSq c := by
  obtain ⟨hm,hq⟩ := mobius_derivative P hg.1
  have hd : deriv h z = deriv (mobiusComplex P) (k (t z)) * (deriv k (t z) * c) :=
    ((hm.hasDerivAt.comp z (hg.2.1.hasDerivAt.comp z ht)).congr_of_eventuallyEq he).deriv
  have ha := hf.2.2
  have hb := hg.2.2
  have ho : h z = mobiusComplex P (k (t z)) := he.self_of_nhds
  rw [← ho] at hq
  rw [hd,Complex.normSq_mul,Complex.normSq_mul,← hb] at ha
  have h₁ := pow_ne_zero 2 hf.1.ne'
  have h₂ := pow_ne_zero 2 hg.1.ne'
  rw [one_div ((h z).im ^ 2),← div_eq_inv_mul] at hq
  have hk := (div_eq_div_iff h₂ h₁).mp hq
  apply mul_left_cancel₀ h₁
  linear_combination ha / 2 - Real.exp b * Complex.normSq c * hk

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
