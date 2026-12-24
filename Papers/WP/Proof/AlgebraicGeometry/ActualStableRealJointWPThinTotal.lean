import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMass

/-! Uniform total mass on every smooth fibre and the contribution of bounded ratios. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

open Relative

variable (D : Patch (forget hr) R)
local notation "A₀" => Deligne.Adjunction.atlas R
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A₀) q)
local notation "d₀" => dimension_succ hr
attribute [local instance] finiteType
open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open scoped UpperHalfPlane MatrixGroups
variable (A : Band hr R)
local notation "u" => A.read ∘ parametrization hr D.disk

open Extension

open WP.Topology.StandardOrientable WP.V5.Local.WPSource

theorem mass_nonneg (z : ℂ) : 0 ≤ mass U R S k z :=
  mul_nonneg (nonnegative R S k z) (Real.exp_pos _).le

theorem mass_sum :
    (∑ k, ∫ z, mass U R S k z) = ((n : ℝ) - (2 - 2 * (g : ℝ))) * π := by
  let J := develop hr U R
  have he := (total_disk_area hr R S J (finite_area (U R).choose)).trans
    (image_area (U R).choose)
  rw [← singularEuler_homeomorph J.toHomeomorph, singular_euler hr R] at he
  push_cast at he
  exact he

theorem regular_contribution {b B : ℝ} {z : ℂ}
    (hl : -B ≤ fibreRatio μ (S.patch k) U z)
    (hu : fibreRatio μ (S.patch k) U z ≤ b) :
    entropy μ U R S k z ≤ max b B * mass U R S k z := by
  have h : |fibreRatio μ (S.patch k) U z| ≤ max b B :=
    abs_le.mpr ⟨(neg_le_neg (le_max_right b B)).trans hl,hu.trans (le_max_left _ _)⟩
  rw [entropy,mass,mul_left_comm]
  exact mul_le_mul_of_nonneg_right h (mass_nonneg U R S k z)

def on_compact (K : Set (source hr).Orbits) (b : ℝ) :=
  ∀ (j : Index (families (stable_succ hr))) (z : Model (WP.dimension g (n + 1)))
    (hz : z ∈ (source hr j).coordinates.domain),
    (source hr).orbit ⟨j,z,hz⟩ ∈ K →
    Smooth ((source hr).curve j z).prestable.projection →
    Real.log (hyperbolicSquare hr U j z) - Real.log (μ.normSq j z) ≤ b

theorem compact_ratio {K : Set (source hr).Orbits} {b : ℝ} (hc : on_compact μ U K b)
    (x : Surface hr R) (hx : site R x ∈ K) (ho : ∀ i, x ≠ Surface.marked hr i) :
    ratio μ U R x ≤ b := by
  let E := (centered_patch R x).choose
  have he : E.disk.point 0 = x.point := (centered_patch R x).choose_spec
  have hs := (patch_valid E (mem_ball_self E.disk.pos)
    (fun i hi => ho i (Surface.ext (he.symm.trans hi)))).2
  rw [ContinuousLinearEquiv.apply_symm_apply] at hs
  exact hc E.i (E.a 0) (E.lands 0) hx hs

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
