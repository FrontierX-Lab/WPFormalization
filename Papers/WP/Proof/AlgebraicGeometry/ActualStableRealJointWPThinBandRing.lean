import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBandPoint

/-! The uniform annulus is a genuine metric ring chart with both edge circles controlled. -/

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

def Edge (u : A₀) := ‖X₀ u‖ = r ∨ ‖Y₀ u‖ = r

def inside (u : A₀) := u ∈ V ∧ ‖X₀ u‖ < r ∧ ‖Y₀ u‖ < r

def Borders (K : Set (source hr).Orbits) :=
  ∀ a : Surface hr R, ∀ u ∈ V, u ≫ M.j = a.point ≫ H.u →
    site R a ∉ activeCurvature hr μ ∧ (Edge M r u → site R a ∈ K)

variable {V b r} {K : Set (source hr).Orbits}

omit [Smooth R.prestable.projection] in
theorem ring_point {w : ℂ} (hd : 0 < r) (hw : w ∈ ringSet r (t₀ s)) :
    ‖w‖ < r * Real.exp 1 ∧ ‖t₀ s / w‖ < r * Real.exp 1 ∧ (w = 0 → t₀ s = 0) := by
  have h : ‖t₀ s‖ ≤ r * ‖w‖ := hw.2
  have hr' : r < r * Real.exp 1 := lt_mul_of_one_lt_right hd (Real.one_lt_exp_iff.mpr one_pos)
  refine ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw.1) hr',?_,?_⟩
  · by_cases hw' : w = 0
    · simpa [hw'] using hd.trans hr'
    rw [norm_div]
    exact lt_of_le_of_lt ((div_le_iff₀ (norm_pos_iff.mpr hw')).mpr h) hr'
  intro hw'
  rw [hw',norm_zero,mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

theorem band_ring (D : Window M V) (hb : t₀ s = 0 → b = false) (hd : 0 < r)
    (h : Filled M V r s) (hg : Borders μ M H V r K) :
    let B := band M H V b r hr
    RingChart μ R B r (t₀ s) ∧
      ∀ w ∈ ringSet r (t₀ s), ‖w‖ = r ∨ ‖t₀ s / w‖ = r → site R (B.value w) ∈ K := by
  intro B
  have hh (w) (hw : w ∈ ringSet r (t₀ s)) :
      site R (B.value w) ∉ activeCurvature hr μ ∧
      (‖w‖ = r ∨ ‖t₀ s / w‖ = r → site R (B.value w) ∈ K) := by
    obtain ⟨h₁,h₂,h₃⟩ := ring_point M hd hw
    obtain ⟨u,hu,he,ha,hc⟩ := band_point M H (hr := hr) D hb h w h₁ h₂ h₃
    refine ⟨(hg _ _ hu he).1,fun ht => (hg _ _ hu he).2 ?_⟩
    have hx : ‖axis M b u‖ = r ∨ ‖axis M (!b) u‖ = r := by rw [ha,hc]; exact ht
    cases b
    · exact hx
    exact hx.symm
  refine ⟨⟨hd,rfl,?_,?_,fun w hw => (hh w hw).1⟩,fun w hw => (hh w hw).2⟩
  · intro w hw
    obtain ⟨h₁,h₂⟩ := band_read M H (hr := hr) D hb h w hw.2.1 hw.2.2
      (fun he => (hw.1 he).elim)
    exact ⟨h₁,fun i hi => hw.1 (h₂.mpr ⟨i,hi⟩)⟩
  intro h₀
  have h₁ : ‖(0 : ℂ)‖ < r * Real.exp 1 := by rw [norm_zero]; positivity
  have h₂ := band_read M H (hr := hr) D hb h 0 h₁ (by rw [div_zero]; exact h₁) (fun _ => h₀)
  exact ⟨h₂.1,h₂.2.mp rfl⟩

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
