import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinSeparate

/-! A compact core avoids the degeneration and receives all boundary circles. -/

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

open Extension
open ComplexEtale.Sheet
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat Sheet.ModelAt.affine Sheet.ModelAt.immersion
variable {T : Scheme.{0}} {F : StableMarkedCurveFamily T g n} {s : Point T}
local notation "p" => F.prestable.projection
local notation "o" => IsLocalRing.closedPoint ℂ

def Deep {t : Point T} (A : ∀ z : Special F t, ModelAt F z.val)
    (V : ∀ z, Set (Point (A z).W)) (r : Special F t → ℝ) (w : Point F.prestable.curve) :=
  (∃ z u, inside (A z) (V z) (r z) u ∧ u ≫ (A z).j = w) ∧
    ∀ z, ∀ u ∈ V z, u ≫ (A z).j = w → ¬ Edge (A z) (r z) u

theorem deep_near {t : Point T} [Finite (Special F t)] (A : ∀ z : Special F t, ModelAt F z.val)
    (V : ∀ z, Set (Point (A z).W)) (r : Special F t → ℝ)
    (D : ∀ z, Window (A z) (V z)) (he : ∀ z, Excludes A z (V z))
    (hd : ∀ z, 0 < r z) (x : Special F t) :
    ∀ᶠ u in around (A x).m, Deep A V r (u ≫ (A x).j) := by
  have h₁ : ∀ᶠ u in around (A x).m, ∀ z, z ≠ x → ∀ v ∈ V z,
      v ≫ (A z).j ≠ u ≫ (A x).j := by
    rw [eventually_all]
    intro z
    by_cases hn : z = x
    · exact Eventually.of_forall fun _ h' => (h' hn).elim
    exact (he z x hn).mono fun _ h' _ => h'
  filter_upwards [h₁,inside_near A x (D x) (hd x)] with u hu hi
  refine ⟨⟨x,u,hi,rfl⟩,?_⟩
  intro z v hv h
  by_cases hn : z = x
  · subst z
    have h₀ := (cancel_mono (A x).j).mp h
    subst v
    exact not_or.mpr ⟨hi.2.1.ne,hi.2.2.ne⟩
  exact (hu z hn _ hv h).elim

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
