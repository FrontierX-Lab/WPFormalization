import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusIdentity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusClips
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusControl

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

local notation "wt" a:max => Relative.Cover.weight (χ₄) a a
local notation "sh" a:max => Patch.sheet (System.patch S a) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "kr" a:max =>
  sliceKernel m (markedMetric h₄) (Patch.i (System.patch S a)) (sh a)
local notation "sq" a:max => Relative.Cover.square (χ₄) A u v a

open Physical.Liouville.Puncture
variable (σ : Model (WP.dimension g n) → ℂ)
local notation "cut" n:max => (fun p : B => annulus ((n : ℝ) + 1) (Prod.snd p))
local notation "o" => (x, (0 : ℂ))
local notation "T" => Slice.shift σ

section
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

end

/- Support and exact marked-centre expression for the integration error. -/
section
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

theorem error_centre (t : Fin n) (hm : (S.disk k).point 0 = (Y).prestable.marks t)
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

end

/- The actual error tends to zero on the entire fibre plane. -/
section
theorem error_integral_limit (t : Fin n) (hm : (S.disk k).point 0 = (Y).prestable.marks t)
    (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0)
    (he : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t)
    (ho : ∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p)
    (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A) :
    (∀ᶠ n in atTop, Integrable (clipError hx S k m u v (Slice.mask σ n))) ∧
    Tendsto (fun n => ∫ z, clipError hx S k m u v (Slice.mask σ n) z) atTop (𝓝 0) := by
  obtain ⟨R, hR, hc⟩ := error_centre hx S k m A u v σ t hm ha h₀ hA
  obtain ⟨s, hs, h⟩ := fibre_error hx S k m t σ ha h₀ he ho u v
  let r := min R s
  have hr := lt_min hR hs
  have hz := error_away hx S k m u v σ ha h₀ hr
  have hd := hc r hr (min_le_left _ _)
  have hh :
      (∀ n, IntegrableOn (centredError hx S k m u v σ n) (closedBall (0 : ℂ) r)) ∧
      Tendsto (fun n => ∫ z in closedBall (0 : ℂ) r, centredError hx S k m u v σ n z)
        atTop (𝓝 0) := h r hr (min_le_right _ _)
  constructor
  · filter_upwards [hz, hd] with n hn he'
    have hi : IntegrableOn (clipError hx S k m u v (Slice.mask σ n)) (closedBall (0 : ℂ) r) :=
      Integrable.congr (hh.1 n) he'.symm
    exact hi.integrable_of_forall_notMem_eq_zero hn
  apply hh.2.congr'
  filter_upwards [hz, hd] with n hn he'
  exact (integral_congr_ae he'.symm).trans (setIntegral_eq_integral_of_forall_compl_eq_zero hn)

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
