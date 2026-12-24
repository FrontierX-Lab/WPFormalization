import Papers.WP.Proof.Spectral.Joint.RankedRealization
import Papers.WP.Proof.Spectral.Cusps.PantsCanonicalRanked

/-! Realize the spectrum and its ordered orthonormal basis on the same WP surfaces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.AmbientSpectral

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1

private theorem stable_for_actual_point (g n : ℕ) (X : (G₀).Moduli g n (fun _ => 0)) :
    Stable g n := by
  by_contra h
  let _ := actualWPModuli_isEmpty_of_not_stable g n (fun _ => 0) h
  exact isEmptyElim (show actualWPModuli g n (fun _ => 0) from X)

set_option maxHeartbeats 2600000 in
-- Identify the ranked operator, source atlas and moduli on the same zero face.
/-- The original PDE, orthonormality, finite counting and completeness on the WP family. -/
def actualJointSpectralRealization :
    AmbientSpectralRealization A₀ actualJointSpectralGeometry :=
  rankedRealization W₀ γ₀ stable_for_actual_point actualJointSpectralGeometry
    (fun _ _ X j => actualJointSpectralGeometry_value X j)

end WP.V5.GenuineChildCut
