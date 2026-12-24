import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreIdentity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreShiftGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreMarkClip
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourError

/-! Read the excision error in the marked section coordinate. -/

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

def centredError (n : ℕ) (z : ℂ) :=
  Slice.defect K (cut n) (F₀ k ∘ T) ((m₄) ∘ T) (w₄ ∘ T) (hor u) (hor v) A₄ B₄ (x, z)

theorem error_shift (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0)
    (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A)
    {n : ℕ} (hq : MarkClip S k (Slice.mask σ n))
    (hw : S.weight k k z = 1) (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) (hn : z ≠ 0) :
    clipError hx S k m u v (Slice.mask σ n) z = centredError hx S k m u v σ n z := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ho (t) (ht : (S.disk k).point z = (Y).prestable.marks t) : False :=
    hn ((S.patch k).isolated z hd t ht)
  have hm := (reference_near hx S k m A hA hd).mono fun _ hp => hp.1
  have hu := (frame_near hx S k m hz ho).mono fun _ hp => hp.1
  have ht := frame_smooth hx S k m hd ho
  have hs := (hq.1 z hd).and ht
  have hr : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (Slice.mask σ n * F₀ k) p :=
    hs.mono fun _ hp => hp.1.mul hp.2
  have he : cut n * (F₀ k ∘ T) = (Slice.mask σ n * F₀ k) ∘ T := by
    funext p
    simp [Slice.mask, Slice.shift]
  have hc : Slice.mask σ n (x, z) = (cut n) (x, z) := by simp [Slice.mask, h₀]
  rw [clipError, hw, one_mul, centredError]
  unfold Slice.defect Slice.mix
  rw [he, hc, shift_local σ ha h₀ hr hm, shift_local σ ha h₀ hr hu,
    shift_local σ ha h₀ ht hm, shift_local σ ha h₀ ht hu]

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
