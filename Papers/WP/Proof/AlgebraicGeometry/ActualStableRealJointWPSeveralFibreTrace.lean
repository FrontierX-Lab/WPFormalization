import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralResidualCancel

/-! The genuine marked genus-zero self-intersection integrates to the deformation trace. -/

noncomputable section
set_option autoImplicit false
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
namespace Drop.Several

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {qₙ : ℕ}
local notation "h₄" => (Surface.Sphere.Universal.stable_count qₙ)
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedSphereMetric h₄)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 ((qₙ + 3) + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (Surface.Sphere.Universal.stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (Surface.Sphere.Universal.stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (Surface.Sphere.Universal.stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (Surface.Sphere.Universal.stable_count qₙ)) ((domains
      (Surface.Sphere.Universal.stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)


open Physical.Liouville.Puncture
local notation "J₄" => Hermitian.J d₄
local notation "φ₄" => leafLog N₄ hx S k
local notation "F₄" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "o" => (x, (0 : ℂ))
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)


local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k


local notation "K" => prodJ (Hermitian.J d₄)
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "w₄" j:max => leafWeight N₄ hx S j
local notation "sq₄" j:max b:max c:max z:max =>
  twoTwo (hessian K (w₄ j)) (hessian K (w₄ j)) (hor b) (hor c) A₄ B₄ (x, z)


theorem fourth_weighted_differential (u v : Model d₄) (hz : z ≠ 0) :
    2 * π ^ 2 * ((wt₅) z * (sq₄ k u v z)) =
      (wt₅) z * (tr₅ u v z) + 4 * π * ((wt₅) z * Plane.dd (F₄ u v) z) := by
  by_cases h : (wt₅) z = 0
  · simp [h]
  have ht := S.weight_inner k (subset_tsupport _ h)
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le ht)
  have he := fourth_differential hx S k ht
    (fun t hp => hz ((S.patch k).isolated z hd t hp)) u v
  rw [mul_left_comm, he, mul_add, mul_left_comm ((wt₅) z) (4 * π)]
  rfl

theorem fourth_integrable_square (u v : Model d₄) :
    Integrable (fun z => (wt₅) z * (sq₄ k u v z)) := by
  have ha := fourth_integrable_trace hx S k u v
  have hb := (fourth_residual_laplacian hx S k u v).const_mul (4 * π)
  refine ((ha.add hb).const_mul ((2 * π ^ 2)⁻¹)).congr ?_
  filter_upwards [no_origin] with z hz
  rw [Pi.add_apply, ← fourth_weighted_differential hx S k u v hz]
  exact inv_mul_cancel_left₀ (by positivity) _

theorem fourth_integral_square (u v : Model d₄) :
    2 * π ^ 2 * (∫ z, (wt₅) z * (sq₄ k u v z)) =
      (∫ z, (wt₅) z * (tr₅ u v z)) +
      4 * π * (∫ z, (wt₅) z * Plane.dd (F₄ u v) z) := by
  have ha := fourth_integrable_trace hx S k u v
  have hb := (fourth_residual_laplacian hx S k u v).const_mul (4 * π)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ha hb]
  exact integral_congr_ae (no_origin.mono fun _ h => fourth_weighted_differential hx S k u v h)

theorem fourth_fibre_trace (u v : Model d₄) :
    2 * π ^ 2 * (∑ j, ∫ z, S.weight j j z * (sq₄ j u v z)) =
      ∑ j, ∫ z, S.weight j j z * traceWedge
        (deformation J₄ (leafLog N₄ hx S j) u (x,z))
        (deformation J₄ (leafLog N₄ hx S j) v (x,z)) := by
  rw [Finset.mul_sum]
  simp_rw [fourth_integral_square hx S _ u v]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, fourth_vanishing_residual hx S u v,
    mul_zero (4 * π : ℝ), add_zero]

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
