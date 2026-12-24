import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreNativeValue

/-! One family of compactly supported weights along every nearby fibre. -/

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

local notation "FibreBase" => Model d₀ × ℂ
local notation "Upper" => domains hr₁
open Metric

variable (hx : x ∈ smoothOpen hr i)
  (S : Forget.Fibre.System (forget hr) ((domains hr).curve i (complexify _ x)))
local notation "C" => motion S R₀ (And.left hx) D₀ (atlas hr) (atlas hr₁)
local notation "L" a:max =>
  Patch.sheet (System.patch S a) R₀ (And.left hx) D₀ (atlas hr) (atlas hr₁)
local notation "pos" a:max => Patch.i (System.patch S a)

def sliceWeights (y : Model d₀) : Partition (Fin S.size) := by
  let _ := hx.2
  refine ⟨S.diagonalWeight R₀ hx.1 D₀ (atlas hr) (atlas hr₁) y, fun k => ?_, fun k => ?_⟩
  · exact ((C).smooth k k).continuous.comp (continuous_const.prodMk continuous_id)
  have hk := ((C).compact k k).image continuous_snd
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hk.isClosed
  intro z hz
  exact ⟨(y, z), subset_tsupport _ hz, rfl⟩

def weightedKernel (k : Fin S.size) (p : FibreBase) : ℝ := by
  let _ := hx.2
  exact (C).weight k k p * sliceKernel μ N (pos k) (L k) p

theorem weighted_centre (k : Fin S.size) (z : ℂ) :
    weightedKernel μ N hx S k (c₀ x, z) = interiorDensity μ N hx S k z := rfl

theorem weighted_read (k : Fin S.size) (y : Model d₀) (z : ℂ) :
    letI := hx.2
    weightedKernel μ N hx S k (y, z) =
      (sliceWeights hx S y).wt k z * sliceKernel μ N (pos k) (L k) (y, z) := rfl

theorem weight_smooth (k : Fin S.size) :
    letI := hx.2
    ContDiff ℝ ∞ ((C).weight k k) := by
  let _ := hx.2
  exact (C).smooth k k

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
