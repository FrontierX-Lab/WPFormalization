import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapProbe

/-! Coefficient extraction in arbitrary numbers of independent moment variables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

open JointCap

variable {d m n g : ℕ}

theorem fixed_monomial (p : ℕ) {r : ℕ} (hr : r ≤ d) :
    (∑ i : Fin (d + 1), fixedWeight p i * node i ^ r) =
      if r = p then 1 else 0 := by
  have h := fixed_weight_coeff (d := d) (Polynomial.X ^ r)
    (by simpa only [Polynomial.natDegree_X_pow] using hr) p
  simpa only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.coeff_X_pow,eq_comm] using h

def signed (p : ℕ) (i : Fin (d + 1)) : ℝ := orderWeight p * fixedWeight (p+1) i

theorem signed_power (p : ℕ) {r : ℕ} (hr : r + 1 ≤ d) :
    (∑ i : Fin (d + 1), signed p i * momentPower (r + 1) (node i)) =
      if r = p then (-1 : ℝ) ^ p else 0 := by
  simp only [signed,momentPower,← mul_div_assoc,mul_assoc,← Finset.sum_div,
    ← Finset.mul_sum, fixed_monomial (p+1) hr]
  by_cases h : r = p
  · subst r
    simp only [ite_true,orderWeight,mul_one]
    exact mul_div_cancel_right₀ _ (by positivity)
  simp [h]

def sample (d : ℕ) (k : Fin m → ℕ) (f : (Fin m → Fin (d + 1)) → ℝ) :=
  ∑ j, (∏ i, signed (k i) (j i)) * f j

theorem sample_monomial (k r : Fin m → ℕ) (hr : ∀ i, r i + 1 ≤ d) (c : ℝ) :
    sample d k (fun j => c * ∏ i, momentPower (r i + 1) (node (j i))) =
      c * ∏ i, if r i = k i then (-1 : ℝ) ^ k i else 0 := by
  simp_rw [← fun i => signed_power (k i) (hr i)]
  rw [Fintype.prod_sum,Finset.mul_sum,sample]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib,mul_left_comm]

theorem sample_sum {ι : Type} (k : Fin m → ℕ) (S : Finset ι)
    (f : ι → (Fin m → Fin (d + 1)) → ℝ) :
    sample d k (fun j => ∑ a ∈ S, f a j) = ∑ a ∈ S, sample d k (f a) := by
  simp only [sample,Finset.mul_sum]
  rw [Finset.sum_comm]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap
