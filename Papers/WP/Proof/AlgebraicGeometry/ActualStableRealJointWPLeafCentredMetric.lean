import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafTranslated

/-! Smooth log-area and developing charts off the translated origin. -/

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

include ha hz ho in
theorem centred_metric (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z) :
    ∀ᶠ p in 𝓝 (centre), p.2 ≠ 0 → ContDiffAt ℝ ∞ (reg) p ∧
      ∃ b : ℂ → ℂ, ∀ᶠ w in 𝓝 p.2, AnalyticAt ℂ b w ∧ PullMetric ((reg) (p.1, w)) b w := by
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
  obtain ⟨h₁, b, h₂⟩ := local_leaf_metric (hg.mono fun _ h => h.1) hg.self_of_nhds.2
  constructor
  · apply (h₁.comp p (hs.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
    filter_upwards [hu] with q hq
    rw [centredLog, ite_eq_right hq]
    rfl
  let δ := fun w => σ p.1 + w
  have hd (w) : AnalyticAt ℂ δ w := analyticAt_const.add analyticAt_id
  refine ⟨b ∘ δ, ?_⟩
  filter_upwards [(hd p.2).continuousAt.eventually h₂, isOpen_compl_singleton.eventually_mem
    (show p.2 ∈ ({0} : Set ℂ)ᶜ from hn)] with w hw hw'
  obtain ⟨hb, h₃, h₄, h₅⟩ := hw
  refine ⟨hb.comp (hd w), h₃, (hb.comp (hd w)).differentiableAt, ?_⟩
  have hd' : deriv δ w = 1 := ((hasDerivAt_id' w).const_add (σ p.1)).deriv
  rw [centredLog, ite_eq_right (show w ≠ 0 from hw'), deriv_comp w h₄ (hd w).differentiableAt,
    hd', mul_one]
  exact h₅

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
