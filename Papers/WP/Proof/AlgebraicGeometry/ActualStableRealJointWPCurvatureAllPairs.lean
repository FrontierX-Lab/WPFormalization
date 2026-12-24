import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreExact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureInterior
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalScalar

/-! Simultaneous excision and cancellation for the full marked sphere form. -/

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


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density
open Forget.Fibre Physical.Liouville Surface Surface.Sphere Surface.Sphere.Universal Relative Origin
open Extension

variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "c₄" => complexify (WP.dimension 0 (qₙ + 3))
local notation "J₄" => Hermitian.J (WP.dimension 0 (qₙ + 3))
local notation "V₄" => RealModel (WP.dimension 0 (qₙ + 3))
local notation "ν₄" => markedSphereMetric h₄

variable (μ : SourceMetric (stable_count qₙ)) {W : NormalWindows (frames (stable_count qₙ))}
    (hW : AdaptedWindows W) {i : Index (families (stable_count qₙ))}
    {p : RealModel (WP.dimension 0 (qₙ + 3))} (hp : p ∈ smoothOpen (stable_count qₙ) i)

local notation "Fₙ" => interiorValue μ ν₄ hW
local notation "Y₄" => Pieces.curve (domains h₄) i (c₄ p)
local notation "U" a:max => familyCover a (comparisons h₄) (And.left hp)
  (dimension_succ h₄) (atlas h₄) (atlas h₅)
local notation "j₄" => SmoothCurves.rotation d₄

theorem sphere_split :
    letI := hp.2
    ∃ S : Forget.Fibre.System (forget h₄) (Y₄), ∀ a b : V₄,
      hessian j₄ (Fₙ i) a b p =
        2 * π ^ 2 * ∑ k, ∫ z, nativeSquare hp.1 S k (c₄ a) (c₄ b) z := by
  let _ := hp.2
  obtain ⟨S,A,hA,he⟩ := interior_curvature μ ν₄ hW hp (genusZero_uniformizes h₄)
    (fun _ _ _ => rfl)
  refine ⟨S,fun a b => ?_⟩
  obtain ⟨hi,hr⟩ := he a b
  have hc :
      (∑ k, hessian J₄ (push (weightedKernel μ ν₄ hp S k)) (c₄ a) (c₄ b) (c₄ p)) =
      (∑ k, ∫ z, nativeSquare hp.1 S k (c₄ a) (c₄ b) z) -
        ∑ k, ∫ z, (U S).square A (c₄ a) (c₄ b) k z :=
    excision_exact hp.1 S μ A (c₄ a) (c₄ b) hA hi
  rw [hr,hc]
  ring

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
