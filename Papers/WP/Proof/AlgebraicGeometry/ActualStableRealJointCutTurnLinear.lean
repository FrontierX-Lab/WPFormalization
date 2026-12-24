import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafAngular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutJointFN

/-! Invariant connections on the finite-dimensional length and twist chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory Set
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open ComplexEtale Boundary
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

variable {d : ℕ}
local notation "V" => RealModel d

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set (RealModel d)}

theorem period_smooth (B : V × ℝ → W) (ho : IsOpen U)
    (h : ∀ x ∈ U, ∀ t : ℝ, ContDiffAt ℝ ∞ B (x, t)) :
    ContDiffOn ℝ ∞ (fun p => ∫ s in (0 : ℝ)..1, B (p, s)) U := by
  let G := fun z : V × ℝ => B (z.1, z.2 / (2 * π))
  have hs : OnCircle G U := by
    intro x hx t _
    exact (h x hx _).comp (x,t) (f := fun z : V × ℝ => (z.1, z.2 / (2 * π))) (by fun_prop)
  have hp : 2 * π ≠ 0 := by positivity
  refine (contDiffOn_const (c := (2 * π)⁻¹) |>.smul (angular_integral ho hs)).congr ?_
  intro p _
  change _ = (2 * π)⁻¹ • (∫ t in (0 : ℝ)..2 * π, B (p, t / (2 * π)))
  rw [intervalIntegral.integral_comp_div (fun s => B (p,s)) hp,
    zero_div, div_self hp, inv_smul_smul₀ hp]

def linearTurn (A : V →L[ℝ] V) (t : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + t • A

variable {A : RealModel d →L[ℝ] RealModel d}

theorem turn_read (A : V →L[ℝ] V) (t : ℝ) (x : V) :
    linearTurn A t x = x + t • A x := rfl

theorem turn_sum (h : ∀ v, A (A v) = 0) (s t : ℝ) (x : V) :
    linearTurn A s (linearTurn A t x) = linearTurn A (s+t) x := by
  simp [turn_read,map_add,map_smul,h,add_smul,add_assoc,add_comm]

theorem turn_speed (h : ∀ v, A (A v) = 0) (s : ℝ) (x : V) :
    A (linearTurn A s x) = linearTurn A s (A x) := by
  simp [turn_read,map_add,map_smul,h]

theorem turn_deriv (A : V →L[ℝ] V) (v : V) :
    HasDerivAt (fun t => linearTurn A t v) (A v) 0 := by
  simpa only [turn_read, one_smul] using
    (((hasDerivAt_id' (0 : ℝ)).smul_const (A v)).const_add v)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
