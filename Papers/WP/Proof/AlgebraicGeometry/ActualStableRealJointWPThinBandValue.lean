import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinWindow

/-! Realization and unique recovery of a chosen coordinate on any smooth comparison. -/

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

variable {x : Point F.prestable.curve} (M : ModelAt F x)
local notation "X₀" => M.pair.X
local notation "Y₀" => M.pair.Y
local notation "t₀" => M.pair.parameter
local notation "b₀" => M.j ≫ F.prestable.projection
local notation "A₀" => Point M.W

variable {R} (H : Over R F s) (V : Set (Point M.W)) (b : Bool) (r : ℝ)

def Represents (w : ℂ) (a : Surface hr R) :=
  ∃ u ∈ V, u ≫ M.j = a.point ≫ H.u ∧ axis M b u = w

def band (hr : 2 < 2 * g + n) : Band hr R where
  value w := by
    let _ := Surface.connected hr R
    exact Classical.epsilon (Represents M H V b w)
  read a := by
    let _ : Nonempty (Point M.W) := ⟨M.m⟩
    exact axis M b (Classical.epsilon fun u => u ≫ M.j = a.point ≫ H.u)
  level := Real.log (r * Real.exp 1)

omit [Smooth R.prestable.projection] in
theorem on_base {u : A₀} {a : Surface hr R} (h : u ≫ M.j = a.point ≫ H.u) :
    u ≫ b₀ = s := by
  rw [← Category.assoc,h,H.base]

variable {V b r}

theorem realize (D : Window M V) (hb : t₀ s = 0 → b = false)
    {u : A₀} {a : Surface hr R} (hu : u ∈ V) (h : u ≫ M.j = a.point ≫ H.u) :
    (band M H V b r hr).value (axis M b u) = a ∧
      (band M H V b r hr).read a = axis M b u := by
  let _ := Surface.connected hr R
  let B := band M H V b r hr
  have ha : Represents M H V b (axis M b u) (B.value (axis M b u)) :=
    Classical.epsilon_spec (show ∃ a, Represents M H V b (axis M b u) a from ⟨a,u,hu,h,rfl⟩)
  obtain ⟨v,hv,he,he'⟩ := ha
  have eq := same_axis M D hv hu (on_base M H he) (on_base M H h) H.smooth hb he'
  refine ⟨H.injective (he.symm.trans ((congrArg (fun y : A₀ => y ≫ M.j) eq).trans h)),?_⟩
  let _ : Nonempty (Point M.W) := ⟨M.m⟩
  have h' := Classical.epsilon_spec (show ∃ y : A₀, y ≫ M.j = a.point ≫ H.u from ⟨u,h⟩)
  exact congrArg (axis M b) ((cancel_mono M.j).mp (h'.trans h.symm))

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
