import Papers.WP.Proof.Geometry.ActualTrimmedVarianceRestriction.ActualTrimmedVarianceRestriction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average

/-! The actual complex Bochner average is a least-squares center, including
zero finite measures. Thus the genuine infimum variance already used for
restriction agrees with the original centered-average expression. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

theorem complex_average_minimizes_square_mass {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] (u : X → ℂ) (hu : MemLp u 2 mu) (c : ℂ) :
    (∫⁻ x, ENNReal.ofReal (‖u x - (⨍ y, u y ∂mu)‖ ^ 2) ∂mu) ≤
      ∫⁻ x, ENNReal.ofReal (‖u x - c‖ ^ 2) ∂mu := by
  let m := ⨍ y, u y ∂mu
  have hv : MemLp (fun x => u x - m) 2 mu := hu.sub (memLp_const m)
  have hc : MemLp (fun x => u x - c) 2 mu := hu.sub (memLp_const c)
  have hvI : Integrable (fun x => u x - m) mu := hv.integrable (by norm_num)
  have hvSq : Integrable (fun x => ‖u x - m‖ ^ 2) mu := hv.norm.integrable_sq
  have hcross : Integrable (fun x => 2 * inner ℝ (m - c) (u x - m)) mu :=
    (hvI.const_inner (m - c)).const_mul 2
  have hsum : Integrable (fun x =>
      ‖u x - m‖ ^ 2 + 2 * inner ℝ (m - c) (u x - m)) mu := hvSq.add hcross
  have hpoint (x : X) : ‖u x - c‖ ^ 2 =
      (‖u x - m‖ ^ 2 + 2 * inner ℝ (m - c) (u x - m)) + ‖m - c‖ ^ 2 := by
    rw [show u x - c = (u x - m) + (m - c) by abel, norm_add_sq_real,
      real_inner_comm (u x - m) (m - c)]
  have hidentity : (∫ x, ‖u x - c‖ ^ 2 ∂mu) =
      (∫ x, ‖u x - m‖ ^ 2 ∂mu) + mu.real univ * ‖m - c‖ ^ 2 := by
    simp_rw [hpoint]
    rw [integral_add hsum (integrable_const _), integral_add hvSq hcross,
      integral_const_mul, integral_inner hvI (m - c), integral_sub_average,
      inner_zero_right, mul_zero, add_zero, integral_const, smul_eq_mul]
  have hle : (∫ x, ‖u x - m‖ ^ 2 ∂mu) ≤ ∫ x, ‖u x - c‖ ^ 2 ∂mu := by
    rw [hidentity]
    exact le_add_of_nonneg_right (mul_nonneg (measureReal_nonneg) (sq_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal hvSq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hc.norm.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

theorem quotient_variance_eq_average_mass (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (C : Set ℍ)
    [IsFiniteMeasure (canonicalArea Gamma C)] (u : Space Gamma C → ℂ)
    (hu : MemLp u 2 (canonicalArea Gamma C)) :
    quotientLeastSquareVariance Gamma C u = quotientCenteredSquareMass Gamma C u
      (⨍ y, u y ∂canonicalArea Gamma C) := by
  apply le_antisymm
  · exact iInf_le _ _
  · exact le_iInf fun c => complex_average_minimizes_square_mass (canonicalArea Gamma C) u hu c

end WP.V5.Stage1.FermiCollar
