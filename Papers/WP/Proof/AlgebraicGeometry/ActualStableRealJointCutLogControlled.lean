import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleRadialPotential
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMeasuredEnergy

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

def Controlled (T : E → ℝ) (R : ℝ) (Q : Alt d 2) :=
  ∀ u v, 2 * ‖Q ![u,v]‖ ≤ R * (T u + T v)

variable {T : RealModel d → ℝ} {R B : ℝ} {Q A : Alt d 2}

theorem Controlled.add (h : Controlled T R Q) (h' : Controlled T B A) :
    Controlled T (R + B) (Q + A) := by
  intro u v
  rw [ContinuousAlternatingMap.add_apply,add_mul]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two).trans
    (by rw [mul_add]; exact add_le_add (h u v) (h' u v))

theorem Controlled.mono (h : Controlled T R Q) (ht : ∀ u, 0 ≤ T u) (hb : R ≤ B) :
    Controlled T B Q := fun u v =>
  (h u v).trans (mul_le_mul_of_nonneg_right hb (add_nonneg (ht u) (ht v)))

theorem Controlled.smul (h : Controlled T R Q) (b : ℝ) :
    Controlled T (‖b‖ * R) (b • Q) := by
  intro u v
  rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul,norm_mul,
    mul_left_comm,mul_assoc ‖b‖]
  exact mul_le_mul_of_nonneg_left (h u v) (norm_nonneg _)

theorem Controlled.bounded (ht : ∀ u, ‖u‖ ^ 2 ≤ T u) (hQ : ‖Q‖ ≤ R) :
    Controlled T R Q := by
  have hp := (norm_nonneg _).trans hQ
  exact fun u v => (alternating_bound hQ hp u v).trans
    (mul_le_mul_of_nonneg_left (add_le_add (ht u) (ht v)) hp)

theorem Controlled.radial (ht : ∀ u, ‖u‖ ^ 2 ≤ T u) {q : E →L[ℝ] ℝ}
    (hq : ∀ u, ‖q u‖ ^ 2 ≤ T u) {η : Alt d 1} (hη : ‖η‖ ≤ R) :
    Controlled T (1 + R ^ 2) (realModelOneWedge q η) := by
  refine wedge_product_bound (Q := 1) (T := T) (fun u => by rw [one_mul]; exact hq u) ?_
  intro u
  have h := pow_le_pow_left₀ (norm_nonneg _) (linear_bound hη u) 2
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ht u) (sq_nonneg _))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
