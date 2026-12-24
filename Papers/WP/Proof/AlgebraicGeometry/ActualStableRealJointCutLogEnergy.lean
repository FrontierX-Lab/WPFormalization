import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogMassBound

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



open Boundary Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real
variable {g n : ℕ} {hr : 2 < 2 * g + n} {i : Index (families hr)}
    {N : Scalar hr 0} {x : RealModel (WP.dimension g n)}
    {ρ : RealModel (WP.dimension g n) → ℝ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀
local notation "J" => SmoothCurves.rotation d₀

def energy (N : Scalar hr 0) (i : Index (families hr))
    (ρ : V → ℝ) (x : V) :=
  axisMass (N.value i) (normal ρ x) x

theorem energy_control (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x) (ρ : V → ℝ) :
    (∀ u, ‖u‖ ^ 2 ≤ energy N i ρ x u) ∧
    (∀ u, ‖normal ρ x u‖ ^ 2 ≤ energy N i ρ x u) ∧
    Controlled (energy N i ρ x) 1 (N.metrics.curvature 0 i x) := by
  have h := mass_axis hx hp (normal ρ x)
  refine ⟨fun u => (h u).1,fun u => ?_,fun u v => ?_⟩
  · rw [Real.norm_eq_abs,sq_abs,← show dir u (normal ρ x) x = normal ρ x u by
      rw [dir,ContinuousLinearMap.fderiv]]
    exact (h u).2.1
  rw [one_mul,N.curvature_apply i hx]
  exact (semipositive_diagonal hx hp u v).trans (add_le_add (h u).2.2.2 (h v).2.2.2)

theorem energy_trace (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x)
    {M D : ℝ} (hm : 0 ≤ M) (hd : ‖N.value i x‖ ≤ D)
    {s : V → ℝ} {B : ℝ} (hs : DominatedAt ρ x s B) (u : V) :
    let f := combined D M (N.value i) s
    planeTrace f u (J u) x ≤ 0 ∧ M * energy N i ρ x u ≤ extDeriv (dc J f) x ![u, J u] := by
  intro f
  have ht := combined_trace (h := normal ρ x) hm (N.smooth i x hx) hs.2.1 hd u
    (trace_nonpositive hx hp u) (by
      rw [show dir u (normal ρ x) x = normal ρ x u by
        rw [dir,ContinuousLinearMap.fderiv]]
      exact hs.2.2 u)
  have hn := (sq_nonneg _).trans ((energy_control hx hp ρ).1 u)
  refine ⟨ht.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hn),?_⟩
  rw [scalar_trace (combined_smooth (N.smooth i x hx) hs.2.1 D M)]
  refine le_trans ?_ (mul_le_mul_of_nonpos_left ht (show -(4 * π)⁻¹ ≤ 0 by
    exact neg_nonpos.mpr (by positivity)))
  unfold energy
  apply le_of_eq
  field_simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
