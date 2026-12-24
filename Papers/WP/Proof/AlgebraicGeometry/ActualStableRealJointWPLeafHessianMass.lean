import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafDiagonalMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMixedBound

/-! Integrability of the off-diagonal residual Laplacian and the mixed trace. -/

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

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 4
local notation "d₅" => WP.dimension 0 5
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families h₄)} {x y : Model d₄}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget h₄) ((domains h₄).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog fourMetric hx S k
local notation "w₄" => leafWeight fourMetric hx S k



open Puncture
local notation "R₅" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k

theorem fourth_hessian_mass (u v : Model d₄)
    (hf : ∀ b c, ∀ z ∈ tsupport (wt₅), z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (R₅ b c) y)
    (hi : ∀ b c, ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * (R₅ b c) z)
      (ball (0 : ℂ) r))
    (ht : ∀ b c, Integrable (fun z => (wt₅) z * (Real.exp (φ₄ (x, z)) * (R₅ b c) z))) :
    Integrable (fun z => (wt₅) z * Plane.dd (R₅ u v) z) := by
  have hd (b : Model d₄) := (fourth_diagonal_mass hx S k b (hf _ _) (hi _ _) (ht _ _)).2
  have hg := (((ht u v).const_mul (-4)).add ((hd u).add (hd v))).const_mul ((4 * π)⁻¹)
  refine upper_green ⟨S.weight_smooth k k, S.weight_compact k⟩ (hf u v) (hi u v) hg ?_
  intro z hn
  rw [le_inv_mul_iff₀ (by positivity), fourth_weighted_mass hx S k u v hn]
  simp only [Pi.add_apply, sub_eq_add_neg]
  exact add_le_add_right (fourth_trace_bound hx S k u v hn) _

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
