import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBandValue
import Papers.WP.Proof.Local.V5Uniformization

/-! Local inverse and nonzero derivative in every ordinary analytic disk. -/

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

variable {V b r}

theorem disk_regular (D : Window M V) (hb : t₀ s = 0 → b = false)
    {u : A₀} {a : Surface hr R} (hu : u ∈ V) (h : u ≫ M.j = a.point ≫ H.u) :
    disk_read R (band M H V b r hr) (axis M b u) := by
  let B := band M H V b r hr
  obtain ⟨hv,hr'⟩ := realize M H (r := r) D hb hu h
  refine ⟨by rw [hv,hr'],?_⟩
  intro E z hz he
  rw [hv] at he
  obtain ⟨l,hl,hl'⟩ := ((disk_plot E hz).post H.u).lift M.j
    (v := u) (by rw [he,h])
  have h₀ : l z = u := (cancel_mono M.j).mp (hl'.self_of_nhds.trans (by rw [he,h]))
  have ht : Tendsto l (𝓝 z) (around (l z)) :=
    tendsto_around.mpr fun t => (hl.self_of_nhds t).continuousAt
  rw [h₀] at ht
  have hh : ∀ᶠ w in 𝓝 z, B.value (axis M b (l w)) = parametrization hr E w ∧
      B.read (parametrization hr E w) = axis M b (l w) ∧ w ∈ ball (0 : ℂ) E.r := by
    filter_upwards [ht.eventually (D.near u hu),hl',isOpen_ball.eventually_mem hz]
      with w hw hw' hw₀
    exact (and_assoc.mp <| And.intro (realize M H D hb hw (a := parametrization hr E w)
      (by rw [param_point hr E hw₀,hw'])) hw₀)
  have ha : AnalyticAt ℂ (axis M b ∘ l) z := by
    have hg := (D.good u hu).2.2.1 l z h₀ hl
    cases b
    · exact hg.1
    exact hg.2
  have ha' : AnalyticAt ℂ (B.read ∘ parametrization hr E) z :=
    ha.congr (hh.mono fun _ hw => hw.2.1.symm)
  have hg : ∀ᶠ w in 𝓝 z, B.value (B.read (parametrization hr E w)) = parametrization hr E w ∧
      w ∈ ball (0 : ℂ) E.r := by
    filter_upwards [hh] with w hw
    exact ⟨by rw [hw.2.1,hw.1],hw.2.2⟩
  refine ⟨ha',?_,hg.mono fun _ hw => hw.1⟩
  apply Uniformization.deriv_ne_zero_of_injOn ha' hg
  intro x hx y hy hxy
  apply E.inj (ball_subset_closedBall hx.2) (ball_subset_closedBall hy.2)
  rw [← param_point hr E hx.2,← param_point hr E hy.2,← hx.1,← hy.1]
  exact congrArg (fun t => (B.value t).point) hxy

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
