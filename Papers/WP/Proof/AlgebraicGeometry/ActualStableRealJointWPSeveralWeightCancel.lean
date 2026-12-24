import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafWeightTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourResidual


/-! The isolated marks contribute no defects to the partition identity. -/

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

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight N₄ hx S l
local notation "φ₁" => leafLog N₄ hx S l


omit [Smooth ((domains (Surface.Sphere.Universal.stable_count qₙ)).curve i x).prestable.projection]
  in
theorem fourth_weight_cancel (F : Fin S.size → ℂ → ℝ)
    (hi : ∀ j, IntegrableOn (F j) (tsupport (S.weight j j)))
    (he : ∀ a b, ∀ w ∈ ((S.disk a).small.change (S.disk b).small).source,
      (∀ t, (S.disk a).point w ≠ (Y).prestable.marks t) →
        F a w = F b (((S.disk a).small.change (S.disk b).small) w)) :
    (∑ a, ∫ w, F a w * Plane.dd (S.weight a a) w) = 0 := by
  refine weight_cancel S.cover F hi ?_
  intro a b
  have hn : ∀ᵐ w : ℂ, w ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with w hw hz
  apply he a b w hz
  intro t h
  exact hw ((S.patch a).isolated w
    (ball_subset_closedBall (ball_subset_ball (S.disk a).small_lt.le hz.1)) t h)

theorem fourth_residual_cancel (u v : Model d₄)
    (hi : ∀ j, IntegrableOn (Relative.restrict x
      (residual J₄ (leafLog N₄ hx S j) u v)) (tsupport (S.weight j j))) :
    (∑ j, ∫ w, residual J₄ (leafLog N₄ hx S j) u v (x, w) *
      Plane.dd (S.weight j j) w) = 0 := by
  exact fourth_weight_cancel S _ hi fun a b _ hz ho => fourth_residual hx S a b hz ho u v

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
