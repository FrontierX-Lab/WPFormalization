import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalTopology
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalChartMap

/-! The actual projective line chart is a global coordinate off infinity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n) (C : StableMarkedCurveFamily G₀ 0 n)
variable [Smooth C.prestable.projection]

namespace Sphere


open Physical.Holonomy.Goldman.Periods.Filling

def plane : Physical.Holonomy.Goldman.Periods.Filling.punctured (loc hr C true 0)
    ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ where
  toFun x := read hr C false x
  invFun z := ⟨loc hr C false z, loc_ne hr C z⟩
  left_inv := by
    intro x
    obtain ⟨z, hz⟩ := (loc_range hr C false x.val).mpr x.property
    apply Subtype.ext
    change loc hr C false (read hr C false x) = x.val
    rw [hz, read_loc]
  right_inv := read_loc hr C false
  contMDiff_toFun := by
    intro x
    apply (contMDiffAt_subtype_iff (f := read hr C false)).mpr
    obtain ⟨z, hz⟩ := (loc_range hr C false x.val).mpr x.property
    rw [hz]
    exact read_analytic _ _ _ _
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    exact loc_analytic hr C false

end Sphere

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
