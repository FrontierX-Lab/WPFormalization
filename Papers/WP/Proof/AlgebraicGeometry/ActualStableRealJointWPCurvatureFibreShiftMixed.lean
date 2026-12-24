import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourShift

/-! Mixed Hessian products are invariant under translating a marked section. -/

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

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog (markedSphereMetric h₄) hx S k
local notation "w₄" => leafWeight (markedSphereMetric h₄) hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight (markedSphereMetric h₄) hx S l
local notation "φ₁" => leafLog (markedSphereMetric h₄) hx S l

open Relative
variable (σ : Model (WP.dimension 0 (qₙ + 3)) → ℂ)

theorem shift_mixed (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0) {a b c d : B → ℝ}
    (hf : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (he' : c =ᶠ[𝓝 (x, z)] d ∘ (fourth_shift σ ha h₀).F)
    (he : a =ᶠ[𝓝 (x, z)] b ∘ (fourth_shift σ ha h₀).F) (u v : Model d₄) :
    twoTwo (hessian K a) (hessian K c) (hor u) (hor v) A₄ B₄ (x, z) =
      twoTwo (hessian K b) (hessian K d) (hor u) (hor v) A₄ B₄ (x, z) := by
  let T := fourth_shift σ ha h₀
  have hz : z ∈ T.coord.source := Set.mem_univ _
  have h (r s : B) : coefficients (extDeriv (dc K c)) r s (x, z) =
      coefficients (extDeriv (dc K d)) (fderiv ℝ T.F (x, z) r)
        (fderiv ℝ T.F (x, z) s) (T.F (x, z)) := by
    rw [read_hessian K hc, read_hessian K hd]
    exact Relative.pull he' hc hd (T.smooth z hz) (T.linear z hz) r s
  have hh := T.wedge_change hz hf hg he h u v
  have hdet : (ContinuousLinearMap.id ℝ ℂ).det = 1 := LinearMap.det_id
  rw [show ⇑T.coord = id from rfl, fderiv_id, hdet, abs_one, one_mul,
    Relative.wedge, Relative.wedge, read_hessian K hc, read_hessian K hd] at hh
  exact hh

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
