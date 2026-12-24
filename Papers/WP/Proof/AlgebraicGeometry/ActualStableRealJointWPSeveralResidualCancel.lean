import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralResidualWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralHessianMass

/-! The total residual Laplacian vanishes on each marked genus-zero fibre. -/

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


open Physical.Liouville.Puncture
local notation "J₄" => Hermitian.J d₄
local notation "φ₄" => leafLog N₄ hx S k
local notation "F₄" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "o" => (x, (0 : ℂ))
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)


local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k


theorem fourth_residual_laplacian (u v : Model d₄) :
    Integrable (fun z => (wt₅) z * Plane.dd (F₄ u v) z) := by
  exact fourth_hessian_mass hx S k u v
    (fun b c z hz hn => (fourth_off_residual hx S k b c z hz hn).mono fun _ h => h.1)
    (fun b c => (fourth_local_mass hx S k b c).1) (fourth_weighted_residual hx S k)

theorem fourth_integrable_trace (u v : Model d₄) :
    Integrable (fun z => (wt₅) z * (tr₅ u v z)) :=
  fourth_trace_mass hx S k u v (fourth_weighted_residual hx S k u v)
    (fourth_residual_laplacian hx S k u v)

theorem fourth_vanishing_residual (u v : Model d₄) :
    (∑ j, ∫ w, S.weight j j w * Plane.dd
      (Relative.restrict x (residual J₄ (leafLog N₄ hx S j) u v)) w) = 0 := by
  refine Eq.trans ?_ (fourth_vanishing_weight hx S u v)
  refine Finset.sum_congr rfl ?_
  intro j _
  exact green_off ⟨S.weight_smooth j j, S.weight_compact j⟩
    (fun w hw hn => (fourth_off_residual hx S j u v w hw hn).mono fun _ h => h.1)
    (fourth_local_mass hx S j u v).1 (fourth_residual_laplacian hx S j u v)

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
