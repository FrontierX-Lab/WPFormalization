import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogControlled

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



open Poincare Boundary Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {ρ : RealModel d → ℝ}

variable {T : RealModel d → ℝ} {R : ℝ} {Q A B P : Alt d 2}

def coefficientMass (d : ℕ) :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ‖radialWeight i j‖

def totalCost (d : ℕ) (R : ℝ) := R + d * R + d * R

theorem node_limit (i : Fin (d + 1)) : ‖node i‖ ≤ (d : ℝ) := by
  rw [node,Real.norm_of_nonneg (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ i.isLt

theorem sample_control (hT : ∀ u, 0 ≤ T u) (hR : 0 ≤ R)
    (hQ : Controlled T R Q) (hA : Controlled T R A) (hB : Controlled T R B)
    (i j : Fin (d + 1)) :
    Controlled T (totalCost d R) (Q + node i • A + node j • B) := by
  exact (hQ.add ((hA.smul _).mono hT (mul_le_mul_of_nonneg_right (node_limit i) hR))).add
    ((hB.smul _).mono hT (mul_le_mul_of_nonneg_right (node_limit j) hR))

theorem mass_bound (hT : ∀ u, 0 ≤ T u) (hR : 0 ≤ R)
    (hQ : Controlled T R Q) (hA : Controlled T R A) (hB : Controlled T R B)
    (hr : ∀ u v, P ![J u, J v] = P ![u, v])
    (hp : ∀ u, totalCost d R * T u ≤ P ![u, J u]) :
    ‖localizedMass Q A B‖ ≤ coefficientMass d * (densityConstant d * liouville P) := by
  have he : ∀ u, 0 ≤ P ![u, J u] := fun u =>
    (mul_nonneg (show 0 ≤ totalCost d R by unfold totalCost; positivity) (hT u)).trans (hp u)
  rw [localizedMass,coefficientMass,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left (density_bound he hr fun u v => ?_) (norm_nonneg _)
  refine (sample_control hT hR hQ hA hB i j u v).trans ?_
  rw [mul_add]
  exact add_le_add (hp u) (hp v)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
