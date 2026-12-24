import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureMoving
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureContract

/-! The fourth mark after a change to a slice centred at the base point. -/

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
open Physical.Liouville Moving.FibreIntegral Metric Surface.Sphere.Universal
variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 (qₙ + 4)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_count qₙ)) ((domains (stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

theorem sphere_point [Smooth ((domains h₄).curve i y).prestable.projection]
    {w : ℂ} {u : ℂ}
    (E : Disk (Y').prestable.projection)
    (hp : Patch.observes (j := i) (forget h₄) (D).i ((L) (y, z)) y ((H) (y, z)))
    (ho : offSection hx S k (y, z))
    (hz : w ∈ ball 0 E.r) (he : (H) (y, z) = E.point w ≫ pullback.fst pr ((coords).point y))
    (hu : ∃ _ : Smooth (G(y, z)).prestable.projection,
      Surface.marked h₅ (3 : Fin (qₙ + 4)) = loc h₅ (G(y, z)) false u) :
    MovesMark (T := Y') (E.point w) u := by
  obtain ⟨hG, hu⟩ := hu
  have hm : ∀ r, E.point w ≠ (Y').prestable.marks r := by
    intro r hr'
    apply ho r
    rw [he, hr']
    exact pullback.lift_fst _ _ _
  obtain ⟨f, hf⟩ := sphere_retained E hp hz he hm
  exact ⟨G(y, z), hG, f, hu, hf⟩

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
