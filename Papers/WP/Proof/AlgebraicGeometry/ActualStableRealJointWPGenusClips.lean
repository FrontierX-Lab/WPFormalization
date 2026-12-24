import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusIdentity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusResidual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusFields
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceMovingClip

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
open Relative
variable (σ : Model (WP.dimension g n) → ℂ)

theorem shift_mixed (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0) {a b c d : B → ℝ}
    (hf : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (he' : c =ᶠ[𝓝 (x, z)] d ∘ (fibre_shift σ ha h₀).F)
    (he : a =ᶠ[𝓝 (x, z)] b ∘ (fibre_shift σ ha h₀).F) (u v : Model d₄) :
    twoTwo (hessian K a) (hessian K c) (hor u) (hor v) A₄ B₄ (x, z) =
      twoTwo (hessian K b) (hessian K d) (hor u) (hor v) A₄ B₄ (x, z) := by
  let T := fibre_shift σ ha h₀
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

end

/- Translate mixed Hessian products using only smooth germs on the punctured disk. -/
section
open Relative

theorem shift_local (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0)
    {b d : B → ℝ} (hb : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ b p)
    (hd : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ d p) (u v : Model d₄) :
    twoTwo (hessian K (b ∘ Slice.shift σ)) (hessian K (d ∘ Slice.shift σ))
      (hor u) (hor v) A₄ B₄ (x, z) =
      twoTwo (hessian K b) (hessian K d) (hor u) (hor v) A₄ B₄ (x, z) := by
  let T := fibre_shift σ ha h₀
  have hF : T.F (x, z) = (x, z) := T.fibre z (Set.mem_univ _)
  have hs := T.smooth z (Set.mem_univ _)
  have ht := hs.self_of_nhds.continuousAt.tendsto
  rw [hF] at ht
  obtain ⟨b', hb', eb⟩ := extend_germ hb
  obtain ⟨d', hd', ed⟩ := extend_germ hd
  have h {f : B → ℝ} (hf : ContDiff ℝ ∞ f) :
      ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (f ∘ T.F) p :=
    hs.mono fun p hp => hf.contDiffAt.comp p hp
  obtain ⟨a, ha', ea⟩ := extend_germ (h hb')
  obtain ⟨c, hc', ec⟩ := extend_germ (h hd')
  have e₁ : a =ᶠ[𝓝 (x, z)] b ∘ Slice.shift σ := ea.trans (eb.comp_tendsto ht)
  have e₂ : c =ᶠ[𝓝 (x, z)] d ∘ Slice.shift σ := ec.trans (ed.comp_tendsto ht)
  have he := shift_mixed σ ha h₀ ha' hb' hc' hd' ec ea u v
  simp only [twoTwo, total_germ e₁, total_germ e₂, total_germ eb, total_germ ed] at he
  exact he

end

/- Every moving section admits compatible cutoff functions at all sufficiently large indices. -/
section
omit [Smooth ((domains hr).curve i x).prestable.projection] in
theorem moving_mark_clip (t : Fin n) (hm : (S.disk k).point 0 = (Y).prestable.marks t)
    {σ : Model d₄ → ℂ} (ha : AnalyticAt ℂ σ x) (hz : σ x = 0) :
    ∀ᶠ n in atTop, MarkClip S k (Slice.mask σ n) := by
  obtain ⟨s, hs, h⟩ := Metric.mem_nhds_iff.mp (mark_alone S k t hm)
  filter_upwards [Slice.mask_one ha.continuousAt hz (r := (S.disk k).r) hs] with n hn
  refine ⟨?_, fun _ _ => Slice.mask_zero ha.continuousAt hz n, ?_⟩
  · intro z _
    filter_upwards [(continuous_fst.tendsto (x, z)).eventually
      ha.eventually_analyticAt] with p hp
    have hd : ContDiffAt ℝ ∞ σ p.1 := hp.contDiffAt.restrict_scalars ℝ
    exact (Puncture.annulus_smooth (a := (n : ℝ) + 1) (by positivity)).contDiffAt.comp p
      (contDiffAt_snd.sub (hd.comp p contDiffAt_fst))
  intro l hl z h'
  exact hn z (ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le h'.1))
    (fun h₀ => h h₀ l hl.symm h')

omit [Smooth ((domains hr).curve i x).prestable.projection] in
theorem ordinary_mark_clip (hm : ∀ t, (S.disk k).point 0 ≠ (Y).prestable.marks t) :
    MarkClip S k 1 :=
  ⟨fun _ _ => Eventually.of_forall fun _ => contDiffAt_const,
    fun t ht => (hm t ht).elim, fun _ _ _ _ => EventuallyEq.rfl⟩

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
