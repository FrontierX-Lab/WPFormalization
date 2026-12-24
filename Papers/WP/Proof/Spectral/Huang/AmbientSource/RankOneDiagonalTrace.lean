import Papers.WP.Proof.Spectral.Huang.AmbientSource.TraceClassSandwich
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute Hilbert diagonals for the rank-one representations used in J.6. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open InnerProductSpace ContinuousLinearMap
open scoped ENNReal

variable {E I J : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An absolutely summable rank-one series has the same trace in every Hilbert
basis. Its trace is the sum of the inner products of the rank-one vectors. -/
theorem rankOne_series_diagonal_trace (a b : I → E) (T : E →L[ℂ] E)
    (hN : Summable (fun i => ‖rankOne ℂ (a i) (b i)‖))
    (hT : HasSum (fun i => rankOne ℂ (a i) (b i)) T) (basis : HilbertBasis J ℂ E) :
    Summable (fun j => ‖inner ℂ (basis j) (T (basis j))‖) ∧
    HasSum (fun j => inner ℂ (basis j) (T (basis j))) (∑' i, inner ℂ (b i) (a i)) := by
  let entry (i : I) (j : J) := inner ℂ (b i) (basis j) * inner ℂ (basis j) (a i)
  have hRow (i : I) :
      Summable (fun j => ‖entry i j‖) ∧ ∑' j, ‖entry i j‖ ≤ ‖a i‖ * ‖b i‖ := by
    have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
      simpa using Real.HolderConjugate.two_two
    have h := lp.tsum_mul_le_mul_norm hpq (basis.repr (a i)) (basis.repr (b i))
    have he (j : J) : ‖entry i j‖ = ‖basis.repr (a i) j‖ * ‖basis.repr (b i) j‖ := by
      change ‖inner ℂ (b i) (basis j) * inner ℂ (basis j) (a i)‖ =
        ‖basis.repr (a i) j‖ * ‖basis.repr (b i) j‖
      simp only [norm_mul, basis.repr_apply_apply, norm_inner_symm (b i) (basis j), mul_comm]
    simpa only [he, LinearIsometryEquiv.norm_map] using h
  have hBoth : Summable (fun ij : I × J => ‖entry ij.1 ij.2‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    refine ⟨fun i => (hRow i).1, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      (fun i => (hRow i).2) ?_
    simpa only [norm_rankOne] using hN
  have hColumn (j : J) : HasSum (fun i => entry i j) (inner ℂ (basis j) (T (basis j))) := by
    have h := (innerSL ℂ (basis j)).hasSum (((ContinuousLinearMap.apply ℂ E) (basis j)).hasSum hT)
    simpa only [entry, comp_apply, apply_apply, innerSL_apply_apply, rankOne_apply,
      inner_smul_right] using h
  have hAbsRows := hBoth.prod_symm.prod
  have hAbs : Summable (fun j => ‖inner ℂ (basis j) (T (basis j))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hAbsRows
    rw [← (hColumn j).tsum_eq]
    exact norm_tsum_le_tsum_norm (hBoth.prod_symm.prod_factor j)
  refine ⟨hAbs, ?_⟩
  have hEq : (∑' j, inner ℂ (basis j) (T (basis j))) = ∑' i, inner ℂ (b i) (a i) := calc
    _ = ∑' j, ∑' i, entry i j := tsum_congr (fun j => (hColumn j).tsum_eq.symm)
    _ = ∑' i, ∑' j, entry i j := hBoth.of_norm.tsum_comm
    _ = _ := tsum_congr (fun i => basis.tsum_inner_mul_inner (b i) (a i))
  exact hEq ▸ hAbs.of_norm.hasSum

end WP.V5.AmbientSpectral
