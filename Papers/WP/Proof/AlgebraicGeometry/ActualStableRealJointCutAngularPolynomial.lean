import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleInner

/-! Localize a single curvature factor in a mixed volume by finite interpolation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem volume_polynomial_line (Q T : Alt d 2) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t : ℝ,
      liouville (Q + t • T) = p.eval t := by
  let e := Pi.basisFun ℝ (Fin (2 * d))
  let w := ContinuousAlternatingMap.apply ℝ E ℝ e
  obtain ⟨p,hp,h⟩ := power_polynomial Q T d (((d.factorial : ℝ)⁻¹) • w)
  refine ⟨p,hp,fun t => ?_⟩
  rw [← h,liouville,_root_.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem slot_smooth (i : Fin (d + 1)) : Differentiable ℝ (slot i) :=
  Polynomial.differentiable _

theorem interpolate_deriv {f : ℝ → ℝ} (h : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
    ∀ t, f t = p.eval t) :
    deriv f 0 = ∑ i : Fin (d + 1), deriv (slot i) 0 * f (node i) := by
  have he : f = fun t => ∑ i : Fin (d + 1), slot i t * f (node i) :=
    funext (interpolate h)
  conv_lhs => rw [he]
  exact (HasDerivAt.fun_sum (u := Finset.univ)
    (fun (i : Fin (d + 1)) _ => ((slot_smooth i 0).hasDerivAt.mul_const (f (node i))))).deriv

def radialWeight (i j : Fin (d + 1)) :=
  (∫ x in (0 : ℝ)..1, slot i x) * deriv (slot j) 0

def localizedMass (Q A T : Alt d 2) :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), radialWeight i j *
    liouville (Q + node i • A + node j • T)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
