import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusPush
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceDefect
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSlicePaired

/-! The two fibre integrals used in the stable curve Levi comparison. -/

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
namespace Drop.Genus

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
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
local notation "φ₄" => leafLog (markedMetric h₄) hx S k
local notation "w₄" => leafWeight (markedMetric h₄) hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight (markedMetric h₄) hx S l
local notation "φ₁" => leafLog (markedMetric h₄) hx S l

section
variable (u v : Model (WP.dimension g n))

def nativeSquare (z : ℂ) : ℝ :=
  S.weight k k z *
    twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z)

def nativeTrace : ℝ :=
  ∑ j, ∫ z, S.weight j j z * traceWedge
    (deformation J₄ (leafLog (markedMetric h₄) hx S j) u (x, z))
    (deformation J₄ (leafLog (markedMetric h₄) hx S j) v (x, z))

end

/- Read the two smooth mixed wedges on the punctured fibre. -/
section
variable (m : SourceMetric hr)
local notation "m₄" => logMetric m (Patch.i (D)) ∘ (L)
local notation "F₀" a:max => frameDiff hx S a m

open Relative

variable (A : Relative.Curvature (S.familyCover
      (comparisons hr) hx (dimension_succ hr)
      (atlas hr) (atlas (stable_succ hr))))
    (f : Relative.Field (S.familyCover
      (comparisons hr) hx (dimension_succ hr)
      (atlas hr) (atlas (stable_succ hr))))

local notation "dK" => sliceKernel m (markedMetric h₄) (Patch.i (D)) (L)
local notation "wgt" => Relative.Cover.weight (χ₄) k k


variable (g' : Relative.Field (S.familyCover
      (comparisons hr) hx (dimension_succ hr)
      (atlas hr) (atlas (stable_succ hr))))
local notation "A'" => corrected hx S A g'


local notation "C₀" => S.motion R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "d₁" => Relative.Cover.term (χ₄) f A k
local notation "d₂" => Relative.Cover.term (χ₄) f (A') k

variable (u v : Model (WP.dimension g n))
local notation "M" a:max b:max => Slice.mix K a b (hor u) (hor v) A₄ B₄ (x, z)
local notation "P₄" => Relative.wedge J₄ (Relative.Field.val f k)
  (Relative.Curvature.form A k) u v (x, z)
local notation "P₅" => Relative.wedge J₄ (Relative.Field.val f k)
  (Relative.Curvature.form (A') k) u v (x, z)

theorem clipped_wedge {q : B → ℝ}
    (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t)
    (hf : f.val k =ᶠ[𝓝 (x, z)] q * F₀ k)
    (hg : (q =ᶠ[𝓝 (x, z)] 0) ∨ g'.val k =ᶠ[𝓝 (x, z)] F₀ k) :
    P₄ + P₅ = M (q * F₀ k) (m₄) + M (q * F₀ k) w₄ := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ht := (reference_near hx S k m A hA hd).self_of_nhds
  have hu := (frame_near hx S k m hz ho).self_of_nhds
  change twoTwo (hessian K (f.val k)) (coefficients (A.form k)) _ _ _ _ _ +
    twoTwo (hessian K (f.val k)) (coefficients ((A').form k)) _ _ _ _ _ = _
  rcases hg with h | h
  · have he : q * F₀ k =ᶠ[𝓝 (x, z)] 0 :=
      (h.mul EventuallyEq.rfl).trans (EventuallyEq.of_eq (zero_mul _))
    rw [Slice.mixed_zero he, Slice.mixed_zero he]
    have hn (a b : B) : hessian K (f.val k) a b (x, z) = 0 := by
      have hd' (d : B) : dir d (0 : B → ℝ) = 0 := by
        funext y
        simp [dir]
      rw [Relative.congr K (hf.trans he)]
      simp [hessian, hd']
    simp [twoTwo, hn]
  have hc := corrected_at hx S k m A g' hu.1 ht.2.1 h
  simp only [Slice.mix, twoTwo, Relative.congr K hf, ht.2.1, hc]

end

/- The pointwise square difference and its excision error. -/
section
variable (m : SourceMetric hr)
local notation "m₄" => logMetric m (Patch.i (D)) ∘ (L)
local notation "F₀" a:max => frameDiff hx S a m

open Relative

variable (A : Relative.Curvature (S.familyCover
      (comparisons hr) hx (dimension_succ hr)
      (atlas hr) (atlas (stable_succ hr))))
    (f : Relative.Field (S.familyCover
      (comparisons hr) hx (dimension_succ hr)
      (atlas hr) (atlas (stable_succ hr))))

local notation "dK" => sliceKernel m (markedMetric h₄) (Patch.i (D)) (L)
local notation "wgt" => Relative.Cover.weight (χ₄) k k


variable (g' : Relative.Field (S.familyCover
      (comparisons hr) hx (dimension_succ hr)
      (atlas hr) (atlas (stable_succ hr))))
local notation "A'" => corrected hx S A g'


local notation "C₀" => S.motion R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "d₁" => Relative.Cover.term (χ₄) f A k
local notation "d₂" => Relative.Cover.term (χ₄) f (A') k

variable (u v : Model (WP.dimension g n))
local notation "M" a:max b:max => Slice.mix K a b (hor u) (hor v) A₄ B₄ (x, z)
local notation "P₄" => Relative.wedge J₄ (Relative.Field.val f k)
  (Relative.Curvature.form A k) u v (x, z)
local notation "P₅" => Relative.wedge J₄ (Relative.Field.val f k)
  (Relative.Curvature.form (A') k) u v (x, z)

def clipError (q : B → ℝ) (z : ℂ) : ℝ :=
  S.weight k k z * Slice.defect K q (F₀ k) (m₄) w₄ (hor u) (hor v) A₄ B₄ (x, z)

theorem clipped_identity {q : B → ℝ}
    (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A)
    (hf : ∀ z, z ∈ closedBall (0 : ℂ) (S.disk k).r →
      f.val k =ᶠ[𝓝 (x, z)] q * F₀ k)
    (hg : ∀ z, z ∈ closedBall (0 : ℂ) (S.disk k).r →
      (q =ᶠ[𝓝 (x, z)] 0) ∨ g'.val k =ᶠ[𝓝 (x, z)] F₀ k)
    (hz : z ≠ 0) :
    wgt (x, z) * (P₄ + P₅) =
      q (x, z) * (nativeSquare hx S k u v z - (χ₄).square A u v k z) +
        clipError hx S k m u v q z := by
  have hw : wgt (x, z) = S.weight k k z :=
    S.family_weight R₄ hx D₄ (atlas h₄) (atlas h₅) k k z
  by_cases hs : (x, z) ∈ tsupport wgt
  · have hb := (C₀).inner k hs
    have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hb)
    have ho (t) (ht : (S.disk k).point z = (Y).prestable.marks t) : False :=
      hz ((S.patch k).isolated z hd t ht)
    have ht := (reference_near hx S k m A hA hd).self_of_nhds
    have hr := (frame_smooth hx S k m hd ho).self_of_nhds
    have he : w₄ =ᶠ[𝓝 (x, z)] (m₄) + F₀ k := by
      filter_upwards with p
      change w₄ p = (m₄) p + (w₄ p - (m₄) p)
      ring
    have hs' : (χ₄).square A u v k z = wgt (x, z) * M (m₄) (m₄) := by
      rw [Cover.square, ← read_wedge]
      simp only [Slice.mix, twoTwo, ht.2.1]
    rw [clipped_wedge hx S k m A f g' u v hA hb ho (hf z hd) (hg z hd), hs',
      Slice.squares ht.1 hr he, hw, nativeSquare, clipError]
    unfold Slice.mix
    ring
  have hu : wgt (x, z) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hs).self_of_nhds
  simp [nativeSquare, Cover.square, clipError, ← hw, hu]

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
