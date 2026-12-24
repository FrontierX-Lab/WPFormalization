import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreCentredError

/-! Support and exact marked-centre expression for the integration error. -/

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

open Physical.Liouville.Puncture
variable (σ : Model (WP.dimension 0 (qₙ + 3)) → ℂ)
local notation "cut" n:max => (fun p : B => annulus ((n : ℝ) + 1) (Prod.snd p))
local notation "o" => (x, (0 : ℂ))
local notation "T" => Slice.shift σ

theorem error_away (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ z, z ∉ closedBall (0 : ℂ) r →
      clipError hx S k m u v (Slice.mask σ n) z = 0 := by
  filter_upwards [Slice.mask_one ha.continuousAt h₀ (r := (S.disk k).r) hr] with n hn
  intro z hz
  by_cases hs : (x, z) ∈ tsupport wgt
  · have hb := (C₀).inner k hs
    have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hb)
    have he := hn z hd (fun h => hz (ball_subset_closedBall h))
    rw [clipError, Slice.defect_one he, mul_zero]
  have hw : wgt (x, z) = S.weight k k z :=
    S.family_weight R₄ hx D₄ (atlas h₄) (atlas h₅) k k z
  have hu : wgt (x, z) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hs).self_of_nhds
  rw [clipError, ← hw, hu, zero_mul]

theorem error_centre (t : Fin (qₙ + 3)) (hm : (S.disk k).point 0 = (Y).prestable.marks t)
    (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0)
    (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A) :
    ∃ R > 0, ∀ r > 0, r ≤ R → ∀ᶠ n in atTop,
      clipError hx S k m u v (Slice.mask σ n) =ᵐ[volume.restrict (closedBall (0 : ℂ) r)]
        centredError hx S k m u v σ n := by
  have hc := (S.weight_one k hm).and
    (isOpen_ball.eventually_mem (mem_ball_self (x := (0 : ℂ)) (S.disk k).small.pos))
  obtain ⟨R, hR, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hc
  refine ⟨R, hR, fun r _ hr => ?_⟩
  filter_upwards [moving_mark_clip S k t hm ha h₀] with n hn
  filter_upwards [disk_ae r] with z hz
  have hw := h (closedBall_subset_closedBall hr hz.1)
  exact error_shift hx S k m A u v σ ha h₀ hA hn hw.1 hw.2 hz.2

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
