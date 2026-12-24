import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMarkedCorrection

/-! Joint smoothness of the upper logarithmic norm after removing the entire cusp term. -/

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
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre Physical.Liouville
  Moving.FibreIntegral Metric

local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)
local notation "Q₁" => domains hr₁

variable {hr} (N : InteriorSource hr) (U : UniformizesCurves hr)
    {i : Index (families hr)} {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains hr) i x
local notation "Y'" => Pieces.curve (domains hr) i y
local notation "B" => Model d₀ × ℂ
local notation "coords" => FramedChart.coordinates (domains hr i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "Z" => (ver (Model d₀) 1, ver (Model d₀) Complex.I)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₀ hx D₀ (atlas hr) (atlas hr₁)
local notation "H" => Patch.familyPoint (D) R₀ hx D₀ (atlas hr) (atlas hr₁)

variable (σ : Model (WP.dimension g n) → ℂ)
    (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (ho : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ σ p.1 → offSection hx S k p)
local notation "centre" => (x, (0 : ℂ))
local notation "reg" => centredLog N hx S k σ

open InnerProductSpace
include ha hz ho in
theorem marked_correction_near (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr
  U i z)
    (t : Fin n) (ht : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t) :
    ∀ᶠ y in 𝓝 x, HarmonicAt (fun w => leafCorrection (leafWeight N hx S k) σ (y, w)) 0 := by
  have h₀ : (0 : ℂ) ∈ closedBall 0 (S.disk k).r := mem_closedBall_self (S.disk k).pos.le
  have hm := S.regular_slices R₀ hx D₀ (atlas hr) (atlas hr₁)
  have h₁ := (D).observes_near R₀ hx D₀ (atlas hr) (atlas hr₁) h₀
  have h₂ := ((D).sheet_near R₀ hx D₀ (atlas hr) (atlas hr₁) h₀).1
  have hy := ha.continuousAt.tendsto
  rw [hz] at hy
  have hg : Tendsto (fun y => (y, σ y)) (𝓝 x) (𝓝 (centre)) := tendsto_id.prodMk_nhds hy
  filter_upwards [ht, hm, Patch.smooth_near hx inferInstance, hg.eventually ho.eventually_nhds,
    hg.eventually h₁.eventually_nhds, hg.eventually h₂.eventually_analyticAt,
    hy.eventually (ball_mem_nhds _ (S.disk k).small.pos)] with y ht' hm' hs ho' hp hl hb
  let _ := hs.2
  refine marked_correction N U hx S k hN hs.1 hm' hb t ht' hl hp ?_ σ rfl
  have hu : Tendsto (fun w => (y, w)) (𝓝[≠] (σ y)) (𝓝 (y, σ y)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, hu.eventually ho'] with w hw hw'
  exact hw' hw

include ha hz ho in
theorem correction_off (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z) :
    ∀ᶠ p in 𝓝 (centre), p.2 ≠ 0 → ContDiffAt ℝ ∞ (leafCorrection (leafWeight N hx S k) σ) p ∧
      HarmonicAt (fun w => leafCorrection (leafWeight N hx S k) σ (p.1, w)) p.2 := by
  let F := fun p : B => (p.1, σ p.1 + p.2)
  have hf : AnalyticAt ℂ F (centre) := analyticAt_fst.prod ((ha.comp analyticAt_fst).add
    analyticAt_snd)
  have ht : Tendsto F (𝓝 (centre)) (𝓝 (centre)) := by
    have he := hf.continuousAt.tendsto
    rwa [show F (centre) = (centre) from Prod.ext rfl (by change σ x + 0 = 0; rw [hz, add_zero])]
      at he
  have h₀ : (0 : ℂ) ∈ ball 0 (S.disk k).small.r := mem_ball_self (S.disk k).small.pos
  have he := ht.eventually (((leaf_regular N U hx S k hN h₀).and ho).eventually_nhds)
  have hh := (continuous_fst.tendsto (centre)).eventually ha.eventually_analyticAt
  filter_upwards [he, hf.eventually_analyticAt, hh] with p hp hs ht' hn
  have hu : ∀ᶠ q in 𝓝 p, q.2 ≠ 0 :=
    (continuous_snd.tendsto p).eventually (isOpen_compl_singleton.eventually_mem
      (show p.2 ∈ ({0} : Set ℂ)ᶜ from hn))
  have hn' : (F p).2 ≠ σ (F p).1 := fun h => hn (add_left_cancel (h.trans (add_zero _).symm))
  have hi : ∀ᶠ q in 𝓝 (F p), q.2 ≠ σ q.1 :=
    by
      have hq : ContinuousAt (fun q : B => q.2 - σ q.1) (F p) :=
        continuous_snd.continuousAt.sub ((show ContinuousAt σ (F p).1 from ht'.continuousAt).comp
          (continuous_fst.continuousAt (x := F p)))
      filter_upwards [hq.eventually_ne (sub_ne_zero.mpr hn')] with q ht''
      exact sub_ne_zero.mp ht''
  have hg := (hp.and hi).mono fun _ h => h.1.1 (h.1.2 h.2)
  have hw := hg.mono fun _ h => h.1
  have hf' := hg.self_of_nhds
  refine ⟨?_, corrected_ordinary σ p.1 hn hw hf'.2⟩
  have h₁ := (local_leaf_metric hw hf'.2).1
  have hu' : ContDiffAt ℝ ∞ (fun q : B => 2 * Real.log ‖q.2‖) p :=
    contDiffAt_const.mul ((contDiffAt_snd.norm ℝ hn).log (norm_ne_zero_iff.mpr hn))
  apply (((hf'.1.add h₁).comp p (hs.contDiffAt.restrict_scalars ℝ)).add hu').congr_of_eventuallyEq
  filter_upwards [hu] with q hq
  rw [leafCorrection, fillCentre, ite_eq_right hq]
  rfl

include ha hz ho in
theorem correction_smooth (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (t : Fin n) (ht : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t) :
    ∀ᶠ p in 𝓝 (centre), ContDiffAt ℝ ∞ (leafCorrection (leafWeight N hx S k) σ) p := by
  have h₁ := marked_correction_near N U hx S k σ ha hz ho hN t ht
  have h₂ := correction_off N U hx S k σ ha hz ho hN
  have h₃ : ∀ᶠ p in 𝓝 (centre),
      HarmonicAt (fun w => leafCorrection (leafWeight N hx S k) σ (p.1, w)) p.2 := by
    filter_upwards [(continuous_fst.tendsto (centre)).eventually h₁, h₂] with p hp hq
    by_cases hp' : p.2 = 0
    · rw [hp']
      exact hp
    exact (hq hp').2
  filter_upwards [h₃.eventually_nhds, h₂.eventually_nhds] with p hp hq
  by_cases he : p.2 = 0
  · have hh : p = (p.1, (0 : ℂ)) := Prod.ext rfl he
    rw [hh] at hp hq ⊢
    exact smooth_harmonic_family hp (hq.mono fun _ h he' => (h he').1)
  exact (hq.self_of_nhds he).1

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
