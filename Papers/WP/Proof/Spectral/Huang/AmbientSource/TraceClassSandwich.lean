import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The rank-one trace-class representation for the operator sandwich in J.6.
The trace-class argument works for each bounded middle operator. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open ContinuousLinearMap InnerProductSpace
open scoped ENNReal

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem basis_sum_inner_norm_sq (basis : HilbertBasis ι ℂ E) (v : E) :
    (∑' j, ENNReal.ofReal (‖inner ℂ (basis j) v‖^2)) = ENNReal.ofReal (‖v‖^2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (basis.repr v)
  have hSum : HasSum (fun j => ‖inner ℂ (basis j) v‖^2) (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr_apply_apply,
      LinearIsometryEquiv.norm_map] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hSum.summable, hSum.tsum_eq]

private theorem summable_adjoint_basis_norm_sq (basis : HilbertBasis ι ℂ E)
    (S : E →L[ℂ] E) (hS : Summable (fun j => ‖S (basis j)‖^2)) :
    Summable (fun j => ‖S.adjoint (basis j)‖^2) := by
  have hEq : (∑' j, ENNReal.ofReal (‖S.adjoint (basis j)‖^2)) =
      ∑' j, ENNReal.ofReal (‖S (basis j)‖^2) := calc
    _ = ∑' j, ∑' k, ENNReal.ofReal (‖inner ℂ (basis k) (S.adjoint (basis j))‖^2) :=
      tsum_congr fun j => (basis_sum_inner_norm_sq basis _).symm
    _ = ∑' j, ∑' k, ENNReal.ofReal (‖inner ℂ (basis j) (S (basis k))‖^2) := by
      refine tsum_congr fun j => tsum_congr fun k => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    _ = ∑' k, ∑' j, ENNReal.ofReal (‖inner ℂ (basis j) (S (basis k))‖^2) :=
      ENNReal.tsum_comm
    _ = ∑' k, ENNReal.ofReal (‖S (basis k)‖^2) :=
      tsum_congr fun k => basis_sum_inner_norm_sq basis _
  have hFinite := hEq.trans_ne hS.tsum_ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hFinite

/-- If the original cutoff square-root operator has finite Hilbert–Schmidt
mass, its sandwich with a bounded multiplier is trace class, in the
absolutely summable rank-one representation of the trace class. -/
theorem hilbert_schmidt_sandwich_rankOne_series
    (basis : HilbertBasis ι ℂ E) (S V : E →L[ℂ] E)
    (hS : Summable (fun j => ‖S (basis j)‖^2)) :
    let A := fun j => rankOne ℂ (S.adjoint (V (basis j))) (S.adjoint (basis j))
    Summable (fun j => ‖A j‖) ∧ HasSum A (S.adjoint.comp (V.comp S)) := by
  dsimp only
  let B := V.adjoint.comp S
  let A (j : ι) := rankOne ℂ (S.adjoint (V (basis j))) (S.adjoint (basis j))
  have hB : Summable (fun j => ‖B (basis j)‖^2) := by
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
      (hS.mul_left (‖V.adjoint‖^2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (V.adjoint.le_opNorm (S (basis j))) _
  have hBS := summable_adjoint_basis_norm_sq basis B hB
  have hSS := summable_adjoint_basis_norm_sq basis S hS
  have hAdj (j : ι) : B.adjoint (basis j) = S.adjoint (V (basis j)) := by
    rw [show B = V.adjoint.comp S from rfl, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply]
  have hDom (j : ι) :
      ‖A j‖ ≤ (‖B.adjoint (basis j)‖^2 + ‖S.adjoint (basis j)‖^2) / 2 := by
    rw [hAdj, show ‖A j‖ = ‖S.adjoint (V (basis j))‖ * ‖S.adjoint (basis j)‖ by simp [A]]
    nlinarith only [sq_nonneg (‖S.adjoint (V (basis j))‖ - ‖S.adjoint (basis j)‖)]
  have hSummable : Summable (fun j => ‖A j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDom ((hBS.add hSS).div_const 2)
  refine ⟨hSummable,?_⟩
  have hSum := hSummable.of_norm.hasSum
  suffices hTarget : (∑' j, A j) = S.adjoint.comp (V.comp S) by
    rw [hTarget] at hSum
    exact hSum
  ext x
  let eval : (E →L[ℂ] E) →L[ℂ] E := (ContinuousLinearMap.apply ℂ E) x
  have hEval := eval.hasSum hSum
  let F := S.adjoint.comp V
  have hExpand := F.hasSum (basis.hasSum_repr (S x))
  have hExpand' : HasSum (fun j => A j x) (S.adjoint (V (S x))) := by
    simpa only [A,F,ContinuousLinearMap.comp_apply,map_smul,basis.repr_apply_apply,
      rankOne_apply,ContinuousLinearMap.adjoint_inner_left] using hExpand
  exact hEval.unique hExpand'

end WP.V5.AmbientSpectral
