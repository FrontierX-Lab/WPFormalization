import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusFields

/-! The corrected smooth curvature agrees with the native one off the inner disk. -/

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

section
def flipped : Relative.Field (χ₄) where
  val a := -(f.val a)
  smooth a := (f.smooth a).neg
  agree a b w h := (f.agree a b w h).neg

def corrected : Relative.Curvature (χ₄) := Curvature.correction complex_square A
  (flipped hx S f)

theorem corrected_at {p : B} (hw : ContDiffAt ℝ ∞ w₄ p)
    (hA : ∀ b c, coefficients (A.form k) b c p = hessian K (m₄) b c p)
    (hf : f.val k =ᶠ[𝓝 p] F₀ k) (b c : B) :
    coefficients ((corrected hx S A f).form k) b c p = hessian K w₄ b c p := by
  let g := (flipped hx S f).val k
  have he : w₄ + g =ᶠ[𝓝 p] (m₄) := by
    filter_upwards [hf] with y hy
    change w₄ y + -f.val k y = _
    rw [hy, frameDiff]
    ring
  have h := Relative.congr K he b c
  rw [Slice.hessian_add K hw ((flipped hx S f).smooth k).contDiffAt] at h
  rw [corrected, Curvature.correction_eq]
  change coefficients (A.form k) b c p - hessian K g b c p = _
  rw [hA, ← h, add_sub_cancel_right]

end

/- Compare the two vertical curvatures in the original kernel on a regular germ. -/
section
local notation "dK" => sliceKernel m (markedMetric h₄) (Patch.i (D)) (L)
local notation "wgt" => Relative.Cover.weight (χ₄) k k


theorem reference_near (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A)
    (hz : z ∈ closedBall (0 : ℂ) (S.disk k).r) :
    ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (m₄) p ∧
      (∀ b c, coefficients (A.form k) b c p = hessian K (m₄) b c p) ∧
        readMetric m (D).i (L) p A₄ B₄ = hessian K (m₄) A₄ B₄ p := by
  obtain ⟨g, hg, ht, he⟩ := hA
  obtain ⟨hl, ha⟩ := (D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hz
  filter_upwards [hl.eventually_analyticAt, ha, (ht k z hz).eventuallyEq_nhds] with p h h' hq
  have hs := (log_smooth m h'.1).comp p (h.contDiffAt.restrict_scalars ℝ)
  refine ⟨hs, ?_, (read_as_hessian m h h'.1 hs EventuallyEq.rfl _ _).symm⟩
  rw [he]
  exact Relative.congr K hq

theorem frame_near (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ w₄ p ∧
      dK p = (F₀ k) p * (readMetric m (D).i (L) p A₄ B₄ + hessian K w₄ A₄ B₄ p) := by
  obtain ⟨hl, hv, _⟩ := fibre_sheet hx S k hz ho
  have hw : ∀ᶠ y in 𝓝 ((L) (x, z)),
      ContDiffAt ℝ ∞ (fun t => Real.log ((markedMetric h₄).normSq (D).i t)) y := by
    filter_upwards [(valid_open h₅ _).eventually_mem hv] with y hy
    exact (((markedMetric h₄).smooth _).contDiffAt ((valid_open h₅ _).mem_nhds hy)).log
      ((markedMetric h₄).positive _ _ hy).ne'
  filter_upwards [hl.eventually_analyticAt, hl.continuousAt.eventually hw.eventually_nhds,
    leaf_weight_smooth (markedMetric h₄) hx S k hl hv] with p hp hq hs
  refine ⟨hs, congrArg (fun t => (F₀ k) p * (readMetric m (D).i (L) p A₄ B₄ + t)) ?_⟩
  symm
  apply Relative.local_pull (F := (L)) (J := K) (I := Hermitian.J d₅)
    (g := fun t => Real.log ((markedMetric h₄).normSq (D).i t))
    (f := w₄) EventuallyEq.rfl hs hq
    (hp.eventually_analyticAt.mono fun _ h => h.contDiffAt.restrict_scalars ℝ)
  filter_upwards [hp.eventually_analyticAt] with y hy v
  rw [hy.differentiableAt.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ (L) y) Complex.I v

end

/- Recover the original kernel where the relative cutoff is supported. -/
section
local notation "dK" => sliceKernel m (markedMetric h₄) (Patch.i (D)) (L)
local notation "wgt" => Relative.Cover.weight (χ₄) k k
local notation "J" => Hermitian.J d₄

variable (g' : Relative.Field (S.familyCover
      (comparisons hr) hx (dimension_succ hr)
      (atlas hr) (atlas (stable_succ hr))))
local notation "A'" => corrected hx S A g'

theorem clipped_term {q : B → ℝ} (hq : MarkClip S k q)
    (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (hf : f.val k =ᶠ[𝓝 (x, z)] q * F₀ k)
    (hg : (q =ᶠ[𝓝 (x, z)] 0) ∨ g'.val k =ᶠ[𝓝 (x, z)] F₀ k) :
    (χ₄).term f A k + (χ₄).term f (A') k =ᶠ[𝓝 (x, z)] q * (wgt * dK) := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  by_cases h : q =ᶠ[𝓝 (x, z)] 0
  · filter_upwards [hf, h] with p hp h'
    have hv : q p = 0 := h'
    simp only [Cover.term, Pi.add_apply, Pi.mul_apply, show f.val k p = _ from hp,
      hv, zero_mul, mul_zero, add_zero]
  have ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t := by
    intro t ht
    have hn := (S.patch k).isolated z hd t ht
    subst z
    exact h (hq.2.1 t ht)
  filter_upwards [hf, (hg.resolve_left h).eventuallyEq_nhds,
    reference_near hx S k m A hA hd, frame_near hx S k m hz ho] with p hp h' ht hu
  have he := corrected_at hx S k m A g' hu.1 ht.2.1 h' A₄ B₄
  change wgt p * f.val k p * coefficients (A.form k) A₄ B₄ p +
    wgt p * f.val k p * coefficients ((A').form k) A₄ B₄ p = q p * (wgt p * dK p)
  rw [he, ht.2.1, hu.2, ht.2.2, show f.val k p = _ from hp, Pi.mul_apply]
  ring

end

/- Comparison on the whole plane using compactness of the weights. -/
section
local notation "dK" => sliceKernel m (markedMetric h₄) (Patch.i (D)) (L)
local notation "wgt" => Relative.Cover.weight (χ₄) k k


variable (g' : Relative.Field (S.familyCover
      (comparisons hr) hx (dimension_succ hr)
      (atlas hr) (atlas (stable_succ hr))))
local notation "A'" => corrected hx S A g'


local notation "C₀" => S.motion R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "d₁" => Relative.Cover.term (χ₄) f A k
local notation "d₂" => Relative.Cover.term (χ₄) f (A') k

theorem clipped_push {q : B → ℝ} (hq : MarkClip S k q)
    (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A)
    (hf : ∀ z, z ∈ closedBall (0 : ℂ) (S.disk k).r →
      f.val k =ᶠ[𝓝 (x, z)] q * F₀ k)
    (hg : ∀ z, z ∈ closedBall (0 : ℂ) (S.disk k).r →
      (q =ᶠ[𝓝 (x, z)] 0) ∨ g'.val k =ᶠ[𝓝 (x, z)] F₀ k) :
    push (d₁ + d₂) =ᶠ[𝓝 x] push (q * (wgt * dK)) := by
  have h (z : ℂ) : d₁ + d₂ =ᶠ[𝓝 (x, z)] q * (wgt * dK) := by
    by_cases hs : (x, z) ∈ tsupport wgt
    · have hb := (C₀).inner k hs
      have hc := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hb)
      exact clipped_term hx S k m A f g' hq hA hb (hf z hc) (hg z hc)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with p hp
    simp only [Cover.term, Pi.add_apply, Pi.mul_apply, show wgt p = 0 from hp,
      zero_mul, mul_zero, add_zero]
  let s := Prod.snd '' tsupport wgt
  have hc : IsCompact s := ((C₀).compact k k).image continuous_snd
  filter_upwards [compact_germ hc (p := fun p => (d₁ + d₂) p = (q * (wgt * dK)) p)
    (fun z _ => h z)] with y hy
  unfold FibreIntegral.push
  apply integral_congr_ae
  filter_upwards with z
  by_cases hs : z ∈ s
  · exact (hy z hs).self_of_nhds
  have hu : wgt (y, z) = 0 := by
    by_contra hn
    exact hs ⟨(y, z), subset_tsupport _ hn, rfl⟩
  simp only [Cover.term, Pi.add_apply, Pi.mul_apply, hu, zero_mul, mul_zero, add_zero]

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
