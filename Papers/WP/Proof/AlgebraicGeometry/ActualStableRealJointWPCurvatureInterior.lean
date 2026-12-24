import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceNativeSmooth

/-! Full curvature of the hyperbolic interior potential for every smooth metric atlas. -/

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


open Surface Relative Origin

theorem interior_curvature (hx : x ∈ smoothOpen hr i) (U : UniformizesCurves hr)
    (hN : ∀ b z, z ∈ valid hr₁ b → N.normSq b z = hyperbolicSquare hr U b z) :
    letI := hx.2
    ∃ (S : Sys) (A : Relative.Curvature
        (S.familyCover R₀ hx.1 D₀ (atlas hr) (atlas hr₁))),
      S.Framed R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ A ∧
      let C := S.familyCover R₀ hx.1 D₀ (atlas hr) (atlas hr₁)
      ∀ u v : V, (∀ k, Integrable (C.square A (c₀ u) (c₀ v) k)) ∧
        hessian (SmoothCurves.rotation d₀) (interiorValue μ N hW i) u v x =
          2 * π ^ 2 * ((∑ k, ∫ z, C.square A (c₀ u) (c₀ v) k z) +
            ∑ k, hessian (Hermitian.J d₀) (push (weightedKernel μ N hx S k))
              (c₀ u) (c₀ v) (c₀ x)) := by
  exact simultaneous_split μ N hW hx U hN (fun T => native_patch_smooth μ N U hx T hN)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
