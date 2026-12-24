import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiPullbackEnergy
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets
import Papers.WP.Proof.Geometry.HyperbolicAxis

/-! The same real function on the existing actual orbit surface, pulled back
through the genuine Fermi chart. A real deck dilation supplies period one.
The proved collar estimate is still the explicit coordinate integral; no H1
trace/gluing or quotient-form change-of-variables theorem is presumed. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

def quotientRealPlaneLift (u : ActualPDE.Surface Γ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (ClassicalTargets.planeLift Γ (fun x => (u x : ℂ)) p).re

def quotientFermiPullback (u : ActualPDE.Surface Γ → ℝ) (ell : ℝ) (p : ℝ × ℝ) : ℝ :=
  u (OrbitSurface.projection Γ (fermiPoint p.1 (ell * p.2)))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem quotientRealPlaneLift_fermi (u : ActualPDE.Surface Γ → ℝ)
    (ell : ℝ) (p : ℝ × ℝ) :
    quotientRealPlaneLift Γ u (fermiPlane ell p) = quotientFermiPullback Γ u ell p := by
  unfold quotientRealPlaneLift ClassicalTargets.planeLift ActualPDE.zeroExtendedLift
  change (if hp : 0 < (fermiPoint p.1 (ell * p.2)).im then
    (u (OrbitSurface.projection Γ
      ⟨((fermiPoint p.1 (ell * p.2)) : ℂ), hp⟩) : ℂ) else 0).re = _
  rw [dite_eq_left (fermiPoint p.1 (ell * p.2)).im_pos]
  rfl

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem quotientFermiPullback_period_one (u : ActualPDE.Surface Γ → ℝ)
    (ell : ℝ) (hdeck : Axial.diagonal ell ∈ Γ) (r theta : ℝ) :
    quotientFermiPullback Γ u ell (r, theta + 1) = quotientFermiPullback Γ u ell (r, theta) := by
  unfold quotientFermiPullback
  dsimp only
  rw [fermiPoint_period_one, ← Axial.diagonal_smul]
  change u (OrbitSurface.projection Γ
    ((⟨Axial.diagonal ell, hdeck⟩ : Γ) • fermiPoint r (ell * theta))) = _
  rw [OrbitSurface.projection_smul]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem actual_quotient_collar_energy_bound (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (quotientRealPlaneLift Γ u) {p | 0 < p.2})
    (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R) :
    conductance ell R *
      (angularAverage (quotientFermiPullback Γ u ell) R -
        angularAverage (quotientFermiPullback Γ u ell) (-R)) ^ 2 ≤
      actualFermiDirichletEnergy (quotientRealPlaneLift Γ u) ell R := by
  have h := actual_fermi_angular_average_energy_bound (quotientRealPlaneLift Γ u)
    hu ell R hell hR
  have heq : (fun p => quotientRealPlaneLift Γ u (fermiPlane ell p)) =
      quotientFermiPullback Γ u ell := funext (quotientRealPlaneLift_fermi Γ u ell)
  rwa [heq] at h

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Physical period-one quotient data and the actual-function energy estimate
hold together; no periodic model is substituted for the original function. -/
theorem actual_cyclic_collar_function_and_energy (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (quotientRealPlaneLift Γ u) {p | 0 < p.2})
    (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R) (hdeck : Axial.diagonal ell ∈ Γ) :
    (∀ r theta, quotientFermiPullback Γ u ell (r, theta + 1) =
      quotientFermiPullback Γ u ell (r, theta)) ∧
    conductance ell R *
      (angularAverage (quotientFermiPullback Γ u ell) R -
        angularAverage (quotientFermiPullback Γ u ell) (-R)) ^ 2 ≤
      actualFermiDirichletEnergy (quotientRealPlaneLift Γ u) ell R :=
  ⟨quotientFermiPullback_period_one Γ u ell hdeck,
    actual_quotient_collar_energy_bound Γ u hu ell R hell hR⟩

end WP.V5.Stage1.FermiCollar
