import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceTrace

/-! The exact Levi comparison with the full-fibre trace in the real four-point chart. -/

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


open Surface Surface.Sphere
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "c₄" => complexify (WP.dimension 0 4)

variable (m : SourceMetric h₄) {j : Index (families h₄)} {v : RealModel (WP.dimension 0 4)}
    (hv : v ∈ smoothOpen h₄ j)
    (T : Forget.Fibre.System (forget h₄) ((domains h₄).curve j (complexify _ v)))


open Relative Origin
variable {W₄ : NormalWindows (frames h₄)} (hW₄ : AdaptedWindows W₄)
local notation "e₀" => c₄ (horizontal 1)
local notation "r₀" => c₄ (SmoothCurves.rotation 1 (horizontal 1))
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U" a:max => familyCover a (comparisons h₄) (And.left hv)
  (dimension_succ h₄) (atlas h₄) (atlas h₅)
local notation "H" => Hermitian.J (WP.dimension 0 4)

theorem four_levi :
    letI := hv.2
    ∃ (S : Forget.Fibre.System (forget h₄) ((domains h₄).curve j (c₄ v)))
      (A : Relative.Curvature (U S)),
      S.Framed (comparisons h₄) hv.1 (dimension_succ h₄) (atlas h₄) (atlas h₅) m A ∧
      (∀ k, Integrable ((U S).square A e₀ r₀ k)) ∧
      leviCoefficient (interiorValue m fourMetric hW₄ j) v =
        nativeTrace hv.1 S e₀ r₀ +
          2 * π ^ 2 * ((∑ k, ∫ z, (U S).square A e₀ r₀ k z) +
            (∑ k, hessian H (push (weightedKernel m fourMetric hv S k)) e₀ r₀ (c₄ v)) -
            ∑ k, ∫ z, nativeSquare hv.1 S k e₀ r₀ z) := by
  let _ := hv.2
  obtain ⟨S, A, hA, hi, he⟩ := levi_split m fourMetric hW₄ hv (genusZero_uniformizes h₄)
    (fun _ _ _ => rfl) (four_patch_smooth m hv)
  refine ⟨S, A, hA, hi, ?_⟩
  rw [he, ← native_trace, mul_sub, add_sub_cancel]
  rfl

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
