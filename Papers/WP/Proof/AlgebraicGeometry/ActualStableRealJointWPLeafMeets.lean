import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafCentred

/-! Matching the moving cusp to its marked centred disk. -/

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
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre Physical.Liouville
  Moving.FibreIntegral Metric

local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)
local notation "Q₁" => domains hr₁

variable {hr} (N : InteriorSource hr) (U : UniformizesCurves hr)
    {i : Index (families hr)} {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains hr) i x
local notation "Y'" => Pieces.curve (domains hr) i y
local notation "B" => Model d₀ × ℂ
local notation "coords" => FramedChart.coordinates (domains hr i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "Z" => (ver (Model d₀) 1, ver (Model d₀) Complex.I)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₀ hx D₀ (atlas hr) (atlas hr₁)
local notation "H" => Patch.familyPoint (D) R₀ hx D₀ (atlas hr) (atlas hr₁)

theorem meets_mark (hy : y ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i y).prestable.projection]
    (h : S.RegularSlice R₀ hx D₀ (atlas hr) (atlas hr₁) y)
    (T : Forget.Fibre.System (forget hr) ((domains hr).curve i y))
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (t : Fin n) (ht : (H) (y, z) = (coords).point y ≫ (oldMark) t) :
    ∃ r, z ∈ (h.sliceChange hy T k r).source ∧
      (T.disk r).point (h.sliceChange hy T k r z) = (Y').prestable.marks t := by
  have hu := (T.complete_centre R₀ hy D₀ (atlas hr) (atlas hr₁)).2
    ⟨(h.disk k).point z, h.on_ground k hz⟩ (h.ground k hz).1
  obtain ⟨r, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu.symm ▸ one_ne_zero)
  obtain ⟨w, hw, hw', _⟩ :=
    ((T.regular_centre R₀ hy D₀ (atlas hr) (atlas hr₁)).disk r).visible_in hn
  have hs : z ∈ (h.sliceChange hy T k r).source := ⟨hz, w, hw, hw'⟩
  obtain ⟨hz', he⟩ := h.transfer hy T k r hs
  have hm : (Y').prestable.marks t ≫ pullback.fst (base).prestable.projection ((coords).point y) =
      (coords).point y ≫ (oldMark) t := pullback.lift_fst _ _ _
  have hb := ball_subset_closedBall (ball_subset_ball (T.disk r).small_lt.le hz')
  exact ⟨r, hs, pullback.hom_ext (he.symm.trans (ht.trans hm.symm))
    (((T.disk r).ground_eq hb).trans ((Y').prestable.section_eq t).symm)⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
