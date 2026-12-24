import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.InverseLength
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Equation (N.3) on the common measured WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking MeasureTheory
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.AnnularMean WP.V5.Stage1.SphereMean

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "MI₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

set_option maxHeartbeats 3000000 in
-- The actual cut and slice providers reduce through the same measured family.
/-- The inverse collar moment (N.3), uniformly up to the unit length cutoff. -/
theorem actual_joint_sphere_inverse_collar_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      Integrable (fun X : (G₀).Moduli 0 n (fun _ => 0) =>
        actualSimpleSum ((A₀).model 0 n X) δ (fun L => L⁻¹)) (wpProbability G₀ 0 n) ∧
      (∫ X, actualSimpleSum ((A₀).model 0 n X) δ (fun L => L⁻¹) ∂wpProbability G₀ 0 n)
        ≤ C * δ * n := by
  exact actual_sphere_inverse_waist_bound T₀ MI₀ A₀
    (actual_wp_ambient_complete_of_cohomological_comparison I₀ h₀) W₀ J₀ 1 zero_le_one

end WP.V5.GenuineChildCut
