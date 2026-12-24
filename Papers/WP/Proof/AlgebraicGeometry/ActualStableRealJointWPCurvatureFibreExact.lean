import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreExcisionData
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreFull

/-! Pass to the simultaneous excision limit for the full smooth fibre. -/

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

variable (m : SourceMetric (stable_count qₙ))
local notation "m₄" => logMetric m (Patch.i (D)) ∘ (L)
local notation "F₀" a:max => frameDiff hx S a m

open Relative

variable (A : Relative.Curvature (S.familyCover
      (comparisons (stable_count qₙ)) hx (dimension_succ (stable_count qₙ))
      (atlas (stable_count qₙ)) (atlas (stable_count (qₙ + 1)))))
    (f : Relative.Field (S.familyCover
      (comparisons (stable_count qₙ)) hx (dimension_succ (stable_count qₙ))
      (atlas (stable_count qₙ)) (atlas (stable_count (qₙ + 1)))))

local notation "dK" => sliceKernel m (markedSphereMetric h₄) (Patch.i (D)) (L)
local notation "wgt" => Relative.Cover.weight (χ₄) k k


variable (g' : Relative.Field (S.familyCover
      (comparisons (stable_count qₙ)) hx (dimension_succ (stable_count qₙ))
      (atlas (stable_count qₙ)) (atlas (stable_count (qₙ + 1)))))
local notation "A'" => corrected hx S A g'


local notation "C₀" => S.motion R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "d₁" => Relative.Cover.term (χ₄) f A k
local notation "d₂" => Relative.Cover.term (χ₄) f (A') k

variable (u v : Model (WP.dimension 0 (qₙ + 3)))

local notation "wt" a:max => Relative.Cover.weight (χ₄) a a
local notation "sh" a:max => Patch.sheet (System.patch S a) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "kr" a:max =>
  sliceKernel m (markedSphereMetric h₄) (Patch.i (System.patch S a)) (sh a)
local notation "sq" a:max => Relative.Cover.square (χ₄) A u v a

theorem excision_exact
    (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A)
    (hi : ∀ a, Integrable (sq a)) :
    (∑ a, hessian J₄ (FibreIntegral.push (wt a * kr a)) u v x) =
      (∑ a, ∫ z, nativeSquare hx S a u v z) - ∑ a, ∫ z, (sq a) z := by
  choose q hq hp hl hr using fun a => excision_data hx S a m A u v hA (hi a)
  have hc : ∀ᶠ n in atTop, ∀ a, MarkClip S a (q a n) := eventually_all.mpr hq
  have hd : Tendsto (fun n : ℕ => 3 * n + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have he := tendsto_finsetSum Finset.univ (fun a _ => hl a)
  have hf := tendsto_finsetSum Finset.univ (fun a _ => hr a)
  rw [Finset.sum_sub_distrib] at hf
  refine tendsto_nhds_unique (he.congr' ?_) hf
  filter_upwards [hc, hd.eventually hc] with n hn hn'
  exact clipped_sum hx S m A u v (fun a => q a n) (fun a => q a (3 * n + 2)) hA
    hn hn' (fun a => hp a n)

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
