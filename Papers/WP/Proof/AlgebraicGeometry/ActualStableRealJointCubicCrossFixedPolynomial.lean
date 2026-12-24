import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugePowerSample

/-! Polarization in the fixed curvature and the curvature of the active cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Polynomial
variable {d : ℕ}
local notation "V" => RealModel d


def fixedWeight (n : ℕ) (i : Fin (d + 1)) : ℝ :=
  (Lagrange.basis Finset.univ node i).coeff n

theorem fixed_weight_coeff (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (n : ℕ) :
    (∑ i : Fin (d + 1), fixedWeight n i * p.eval (node i)) = p.coeff n := by
  have hv : Set.InjOn (node (d := d)) (↑(Finset.univ : Finset (Fin (d + 1)))) := by
    intro i _ j _ h
    exact Fin.ext (Nat.cast_injective (R := ℝ) h)
  have hh : p.degree < ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    rw [Finset.card_univ,Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)
  conv_rhs => rw [Lagrange.eq_interpolate hv hh,Lagrange.interpolate_apply,finsetSum_coeff]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul,mul_comm]; rfl

theorem fixed_weight_volume (Q E : Alt d 2) (n : ℕ) :
    (∑ i : Fin (d + 1), fixedWeight n i * liouville (Q + node i • E)) =
      orderVolume Q E n := by
  refine Eq.trans ?_ (fixed_weight_coeff _ (volume_polynomial_line Q E).choose_spec.1 n)
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fixedWeight n i * ·) ((volume_polynomial_line Q E).choose_spec.2 (node i))

theorem fixed_weight_bend (Q E : Alt d 2) (θ : Alt d 1) (ξ : V →L[ℝ] ℝ) (n : ℕ) :
    (∑ i : Fin (d + 1), fixedWeight n i * flux (Q + node i • E) 0 θ ξ) =
      ((n : ℝ) + 1) * bendCoeff Q E θ ξ n := by
  rw [bendCoeff_stationary,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stationaryWeight,fixedWeight,← mul_assoc,mul_comm ((n : ℝ) + 1),
    div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

def fixedVolume (Q E T : Alt d 2) (n k : ℕ) : ℝ :=
  ∑ i : Fin (d + 1), fixedWeight n i * orderVolume (Q + node i • E) T k

def fixedBend (Q E T : Alt d 2) (θ : Alt d 1) (ξ : V →L[ℝ] ℝ) (n k : ℕ) : ℝ :=
  ∑ i : Fin (d + 1), fixedWeight n i * bendCoeff (Q + node i • E) T θ ξ k

theorem fixed_volume_zero (Q E T : Alt d 2) (n : ℕ) :
    fixedVolume Q E T n 0 = orderVolume Q E n := by
  simp only [fixedVolume,orderVolume_zero,fixed_weight_volume]

theorem fixed_bend_zero (Q E T : Alt d 2) (θ : Alt d 1) (ξ : V →L[ℝ] ℝ) (n : ℕ) :
    fixedBend Q E T θ ξ n 0 = ((n : ℝ) + 1) * bendCoeff Q E θ ξ n := by
  simp only [fixedBend,bendCoeff_zero,fixed_weight_bend]

theorem fixed_volume_swap (Q E T : Alt d 2) (n k : ℕ) :
    fixedVolume Q E T n k = fixedVolume Q T E k n := by
  simp only [fixedVolume,← fixed_weight_volume,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_right_comm Q,mul_left_comm]

theorem fixed_bend_swap (Q E T : Alt d 2) (θ : Alt d 1) (ξ : V →L[ℝ] ℝ) (n k : ℕ) :
    ((k : ℝ) + 1) * fixedBend Q E T θ ξ n k =
      ((n : ℝ) + 1) * fixedBend Q T E θ ξ k n := by
  simp only [fixedBend,Finset.mul_sum,mul_left_comm ((k : ℝ) + 1) (fixedWeight n _),
    mul_left_comm ((n : ℝ) + 1) (fixedWeight k _),← fixed_weight_bend]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_right_comm Q,mul_left_comm]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
