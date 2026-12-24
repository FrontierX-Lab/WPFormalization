import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceGauss
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreTotalArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAuxiliary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalModuli

/-! Analytic uniformization of every smooth stable marked complex curve in its algebraic genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.V5.Local.WPSource WP.Topology.StandardOrientable

variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)
    [Smooth C.prestable.projection]

/-- Compare the algebraic degree with the actual finite area of an auxiliary three-ended surface. -/
theorem singular_euler :
    singularEuler (Surface hr C) = (2 : ℤ) - 2 * (g : ℤ) := by
  obtain ⟨p, b, ρ, K, _, _, _⟩ := three_ends hr C
  obtain ⟨S, hS⟩ := Genus.degree_area ρ K
  have he := ((total_disk_area hr C S K (finite_area ρ)).trans (image_area ρ))
  have hh := (hS.symm.trans he)
  rw [← singularEuler_homeomorph K.toHomeomorph] at hh
  have hi := mul_right_cancel₀ Real.pi_ne_zero hh
  have hr' : (singularEuler (Surface hr C) : ℝ) = (2 : ℝ) - 2 * (g : ℝ) := by linarith
  exact_mod_cast hr'

/-- All labels are matched by one biholomorphism with the actual marked image. -/
theorem uniformizes : UniformizesCurves hr :=
  (uniformizes_iff_euler hr).mpr fun Y _ => singular_euler hr Y

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
