import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOperator
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBeta

/-! Normalize compact κ and ψ pairings in odd divided powers, including unstable indices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting


def lifted (g : ℕ) (L : List ℝ) : ℝ := L.prod * stable paired g L

def coeff (g : ℕ) {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  if WP.Stable g n ∧ ∑ i, d i ≤ WP.dimension g n then
    let m := WP.dimension g n - ∑ i, d i
    (∏ i, (WP.oddFactorial (d i) : ℝ)) * (2 * Real.pi ^ 2) ^ m *
      (mixedIntegral (cohomologyData g n) m d / m.factorial)
  else 0

theorem coeff_actual (g : ℕ) {n : ℕ} (d : Fin n → ℕ) (h : WP.Stable g n)
    (hd : d ∈ WP.degreeTuples g n) :
    coeff g d =
      let m := WP.dimension g n - ∑ i, d i
      (∏ i, (WP.oddFactorial (d i) : ℝ)) * (2 * Real.pi ^ 2) ^ m *
        (actualMixed h m d / m.factorial) := by
  rw [coeff,ite_eq_left ⟨h,(WP.mem_degreeTuples_iff _ _ _).mp hd⟩,
    cohomologyData_stable h]
  simp only [classesFromCusp_mixed]

theorem coeff_scale (g : ℕ) {n : ℕ} (d : Fin n → ℕ) :
    geometricBracket (cohomologyData g n) d = coeff g d * 4 ^ (∑ i, d i) := by
  unfold geometricBracket coeff
  split
  · dsimp only
    ring
  exact (zero_mul _).symm

def oddProduct {n : ℕ} (d : Fin n → ℕ) (L : Fin n → ℝ) :=
  ∏ i, M (2 * d i + 1) (L i)

theorem weighted_monomial {n : ℕ} (d : Fin n → ℕ) (L : Fin n → ℝ) :
    (∏ i, L i) * 4 ^ (∑ i, d i) *
      (∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) =
      oddProduct d L := by
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [M,pow_succ]
  field_simp

theorem weighted_value (g : ℕ) {n : ℕ} (L : Fin n → ℝ) :
    (∏ i, L i) * boundaryValue g n L =
      ∑ d ∈ WP.degreeTuples g n, coeff g d * oddProduct d L := by
  rw [boundaryValue,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_scale,← weighted_monomial]
  ring

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
