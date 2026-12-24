import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickAbsoluteRaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinUniformEntropy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickGlobal

/-! A uniform bound for the fibre term of the actual hyperbolic potential. -/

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


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable (U : UniformizesCurves hr)


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Extension Metric
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {h : 2 < 2 * g + n} (V₀ : UniformizesCurves h) (M : SourceMetric h)
local notation "Q₀" => source h
variable (hf : FlatAtSites h (specialSites h) M)
include hf in
theorem active_away : Disjoint (activeCurvature h M) (specialSites h) := by
  rw [disjoint_left]
  intro v hv hs
  obtain ⟨⟨j,y,hy⟩,rfl⟩ := (Q₀).orbit_surjective v
  obtain ⟨hr₀,ht⟩ := active_regular h hf j hy hv
  rcases hs with hn | hM
  · exact ((forget h).mem_nodeLocus j hy).mp hn hr₀
  obtain ⟨t,ht'⟩ := mem_iUnion.mp hM
  exact ht t (((forget h).zero_iff h j t hy).mpr
    (((forget h).mem_retainedSite t j hy).mp ht'))

include hf in
theorem marked_active_ratio :
    ∃ b : ℝ, 0 ≤ b ∧
      ∀ {C : StableMarkedCurveFamily k₀ g n}
        [Smooth C.prestable.projection] (D : Patch (forget h) C) {z : ℂ},
        z ∈ ball (0 : ℂ) D.disk.r → (∀ j, D.disk.point z ≠ C.prestable.marks j) →
        (Q₀).orbit ⟨D.i, D.a z, D.lands z⟩ ∈ activeCurvature h M →
        |fibreRatio M D V₀ z| ≤ b := by
  obtain ⟨b,hb,hb'⟩ := regular_upper V₀ M _ (active_compact h M)
    (active_away M hf)
  obtain ⟨c,_,hc⟩ := ratio_lower M V₀
  refine ⟨max b c,hb.trans (le_max_left _ _),?_⟩
  intro C _ D z hz ho hu
  have hs := (patch_valid D hz ho).2
  rw [ContinuousLinearEquiv.apply_symm_apply] at hs
  exact abs_le.mpr ⟨(neg_le_neg (le_max_right b c)).trans (hc D hz ho),
    (hb' _ _ (D.lands z) hu hs).trans (le_max_left _ _)⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
