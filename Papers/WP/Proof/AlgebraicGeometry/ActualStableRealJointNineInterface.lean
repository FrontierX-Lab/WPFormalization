import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineBridge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicGRR

/-! Two equivalent tests of the full geometric DVV field.
The two genus-four discrepancies also measure the degree on the nodal normalization. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

open Descendant WP.Analysis.DifferentialPolynomials

def residual (L : List ℤ) : ℝ :=
  (2 * (4 : ℝ) + L.length - 1) * geometricPsi 4 (0 :: L) - boundary geometricPsi 4 L

theorem residual_degree :
    10 * residual [9,3] - 9 * residual [9,2,2] = 1596672 * Cubic.toddDegree := by
  let P := topologicalPsiTheory
  have a := numerical_boundary P 4 (by decide) [9,3] (by norm_num)
  have b := numerical_boundary P 4 (by decide) [9,2,2] (by norm_num)
  obtain ⟨hl,hr⟩ := lower_pair P
  have h := upper_pair P
  obtain ⟨_,_,_,h44,_⟩ := OnePointTop.three_primitives P
  unfold defect at h hl hr
  norm_num [residual] at a b ⊢
  linarith only [a,b,h,hl,hr,h44,Cubic.todd_degree_defect]

theorem residual_iff :
    10 * residual [9,3] = 9 * residual [9,2,2] ↔ Cubic.FourFour := by
  rw [← sub_eq_zero,residual_degree,mul_eq_zero,or_iff_right (by norm_num),
    Cubic.degree_iff_four_four]

theorem actual_dvv_iff :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      Nine ∧ test 8 [2,2] ∧ FromFive := by
  rw [← higher_iff_ten,← Cutting.actual_boundary_from_three]
  constructor
  · intro h
    let P : PsiTheory := ⟨geometricPsi,geometricPsi_vanish,geometricPsi_symmetry,
      geometricPsi_base_zero,geometricPsi_base_one,geometricPsi_string,geometricPsi_dilaton,h⟩
    intro g m d hg hm hd _
    apply numerical_boundary P g hg ((m + 1) :: d)
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    exact (hd i hi).1
  intro h
  rw [geometricPsi_compare topologicalPsiTheory h]
  exact topologicalPsiTheory.dvv

theorem actual_dvv_iff_degree :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      Cubic.toddDegree = 0 ∧ Nine ∧ FromFive := by
  rw [actual_dvv_iff,← higher_iff_ten,higher_iff,Cubic.degree_iff_four_four]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic
