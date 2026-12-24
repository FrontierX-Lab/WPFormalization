import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricPuncturedChanges

/-! The interior integral is intrinsic even when the smooth approximants fail to be dominated. -/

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

theorem interior_integral_iso (hx : x ∈ smoothOpen hr i) (S : Sys)
    {l : Idx} {y : V} (hy : y ∈ smoothOpen hr l)
    (T : Forget.Fibre.System (forget hr) ((domains hr).curve l (c₀ y)))
    (α : (domains hr).curve l (c₀ y) ⟶ (Y))
    (hs : ∀ k, Integrable (interiorDensity μ N hx S k))
    (ht : ∀ k, Integrable (interiorDensity μ N hy T k)) :
    (∑ k, ∫ z, interiorDensity μ N hx S k z) = ∑ k, ∫ z, interiorDensity μ N hy T k z := by
  let _ := hx.2
  let _ := hy.2
  refine S.punctured T α _ _ hs ht ?_ ?_ ?_
  · intro k z h
    rw [← S.family_weight R₀ hx.1 D₀ (atlas hr) (atlas hr₁)]
    exact left_ne_zero_of_mul h
  · intro k z h
    rw [← T.family_weight R₀ hy.1 D₀ (atlas hr) (atlas hr₁)]
    exact left_ne_zero_of_mul h
  intro k r z hz hn hn'
  obtain ⟨j, hj, hj'⟩ := ((variation_stable μ N hx S k hn).and
    (variation_stable μ N hy T r hn')).exists
  rw [← hj, ← hj']
  exact S.isomorphic_variation T α R₀ hx.1 hy.1 D₀ (atlas hr) (atlas hr₁) μ
    (approximation N j) k r z hz

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
