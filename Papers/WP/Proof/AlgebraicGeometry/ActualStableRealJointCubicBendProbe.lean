import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendFlux
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakInterpolate

/-! Extract each homogeneous flux coefficient at strictly positive cut levels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Topology
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d


def positiveNode (r : ℝ) (i : Fin d) : ℝ := ((i.val : ℝ) + 1) * (r / d)

theorem positiveNode_bounds {r : ℝ} (hr : 0 < r) (i : Fin d) :
    0 < positiveNode r i ∧ r / d ≤ positiveNode r i ∧ positiveNode r i ≤ r := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast i.pos
  unfold positiveNode
  refine ⟨by positivity, le_mul_of_one_le_left (by positivity) (by simp),?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hd, mul_comm r]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hr.le

def probeWeight (r : ℝ) (j : ℕ) (i : Fin d) :=
  (Lagrange.basis Finset.univ (positiveNode r) i).coeff j / positiveNode r i

theorem probe_power {r : ℝ} (hr : 0 < r) (j k : ℕ) (hk : k < d) :
    (∑ i : Fin d, probeWeight r j i * positiveNode r i ^ (k+1)) =
      if j = k then 1 else 0 := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hi : Set.InjOn (positiveNode (d := d) r) (↑(Finset.univ : Finset (Fin d))) := by
    intro i _ l _ h
    exact Fin.ext (Nat.cast_injective (R := ℝ)
      (add_right_cancel (mul_right_cancel₀ (show r / d ≠ 0 by positivity) h)))
  have hh : ((Polynomial.X : Polynomial ℝ) ^ k).degree <
      ((Finset.univ : Finset (Fin d)).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr hk
  have e := congrArg (fun p : Polynomial ℝ => p.coeff j) (Lagrange.eq_interpolate hi hh)
  simp only [Lagrange.interpolate_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.coeff_X_pow] at e
  rw [e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (positiveNode_bounds hr i).1.ne'
  rw [probeWeight,pow_succ]
  field_simp

theorem probe_sum {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ) {j : ℕ} (hj : j < d) :
    (∑ i : Fin d, probeWeight r j i * ∑ k ∈ Finset.range d,
      positiveNode r i ^ (k+1) * c k) = c j := by
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  exact (Finset.sum_congr rfl (fun k h =>
    congrArg (· * c k) (probe_power hr j k (Finset.mem_range.mp h)))).trans
    (by simp [Finset.mem_range.mpr hj])

theorem probe_flux {r : ℝ} (hr : 0 < r) (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ)
    {j : ℕ} (hj : j < d) :
    (∑ i : Fin d, probeWeight r j i *
      flux Q (positiveNode r i • T) (positiveNode r i • θ) ξ) = bendCoeff Q T θ ξ j := by
  simp_rw [bend_flux]
  exact probe_sum hr _ hj

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
