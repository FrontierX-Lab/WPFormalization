import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusError
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceAnnulusLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceNested
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusIdentity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusFields

/-! Choose the nested cutoffs with both limits on each chart. -/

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

section
theorem excision_data
    (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A) (hi : Integrable (sq k)) :
    ∃ q : ℕ → B → ℝ,
      (∀ᶠ n in atTop, MarkClip S k (q n)) ∧
      (∀ n z, (q n =ᶠ[𝓝 (x, z)] 0) ∨ (q (3 * n + 2) =ᶠ[𝓝 (x, z)] 1)) ∧
      Tendsto (fun n => hessian J₄ (FibreIntegral.push (q n * (wgt * dK))) u v x)
        atTop (𝓝 (hessian J₄ (FibreIntegral.push (wgt * dK)) u v x)) ∧
      Tendsto (fun n => ∫ z, q n (x, z) * (nativeSquare hx S k u v z - (sq k) z) +
        clipError hx S k m u v (q n) z) atTop
          (𝓝 ((∫ z, nativeSquare hx S k u v z) - ∫ z, (sq k) z)) := by
  have hu : Integrable (nativeSquare hx S k u v) := fibre_integrable_square hx S k u v
  by_cases hm : ∃ t, (S.disk k).point 0 = (Y).prestable.marks t
  · obtain ⟨t, ht⟩ := hm
    obtain ⟨σ, ha, hz, he, ho⟩ := leaf_section hx S k t ht
    refine ⟨Slice.mask σ, moving_mark_clip S k t ht ha hz,
      Slice.mask_pair ha.continuousAt, fibre_mask_limit hx S k m t σ ha hz he ho u v, ?_⟩
    obtain ⟨hc, hl⟩ := error_integral_limit hx S k m A u v σ t ht ha hz he ho hA
    have h := Slice.annulus_square_limit hu hi hc hl
    apply h.congr'
    filter_upwards with n
    simp only [Slice.mask, hz, sub_zero]
  push Not at hm
  refine ⟨fun _ => 1, Eventually.of_forall (fun _ => ordinary_mark_clip S k hm),
    fun _ _ => Or.inr EventuallyEq.rfl, ?_, ?_⟩
  · simp only [one_mul]
    exact tendsto_const_nhds
  have he (z : ℂ) : clipError hx S k m u v 1 z = 0 := by
    rw [clipError, Slice.defect_one (q := 1) EventuallyEq.rfl, mul_zero]
  simp only [Pi.one_apply, one_mul, he, add_zero, integral_sub hu hi]
  exact tendsto_const_nhds

end

/- Global excision formula for the original smooth fibre. -/
section
theorem clipped_sum (q r : Fin S.size → B → ℝ)
    (hA : S.Framed R₄ hx D₄ (atlas h₄) (atlas h₅) m A)
    (hq : ∀ a, MarkClip S a (q a)) (hr : ∀ a, MarkClip S a (r a))
    (hp : ∀ a z, (q a =ᶠ[𝓝 (x, z)] 0) ∨ (r a =ᶠ[𝓝 (x, z)] 1)) :
    ∑ a, hessian J₄ (FibreIntegral.push (q a * (wt a * kr a))) u v x =
      ∑ a, ∫ z, q a (x, z) * (nativeSquare hx S a u v z - (sq a) z) +
        clipError hx S a m u v (q a) z := by
  obtain ⟨s, hs⟩ := clipped_field hx S m q hq
  obtain ⟨t, ht⟩ := clipped_field hx S m r hr
  have hg (a z) (hz : z ∈ closedBall (0 : ℂ) (S.disk a).r) :
      q a =ᶠ[𝓝 (x, z)] 0 ∨ t.val a =ᶠ[𝓝 (x, z)] F₀ a := by
    rcases hp a z with h | h
    · exact Or.inl h
    exact Or.inr ((ht a z hz).trans ((h.mul EventuallyEq.rfl).trans
      (EventuallyEq.of_eq (one_mul _))))
  refine Eq.trans ?_ ((Slice.paired_push (χ₄) s A (corrected hx S A t) u v).trans ?_)
  · apply Finset.sum_congr rfl
    intro a _
    exact (Relative.congr J₄ (clipped_push hx S a m A s t (hq a) hA (hs a) (hg a)) u v).symm
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (0 : ℂ))
  filter_upwards [hn] with z hz
  exact clipped_identity hx S a m A s t u v hA (hs a) (hg a) hz

end

/- Pass to the simultaneous excision limit for the full smooth fibre. -/
section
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

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
