import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafCorrectionSmooth

/-! The complete singular part of the norm ratio at moving old markings. -/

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

variable (μ : SourceMetric hr)

def centredRatio (p : B) :=
  leafWeight N hx S k (p.1, σ p.1 + p.2) - logMetric μ (D).i ((L) (p.1, σ p.1 + p.2))

include ha hz ho in
theorem centred_ratio (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (t : Fin n) (ht : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t) :
    ∃ f : B → ℝ, ∀ᶠ p in 𝓝 (centre), ContDiffAt ℝ ∞ f p ∧ (p.2 ≠ 0 →
      centredRatio N hx S k σ μ p = -(reg) p - 2 * Real.log ‖p.2‖ + f p) := by
  let F := fun p : B => (p.1, σ p.1 + p.2)
  have hf : AnalyticAt ℂ F (centre) := analyticAt_fst.prod ((ha.comp analyticAt_fst).add
    analyticAt_snd)
  have ht' : Tendsto F (𝓝 (centre)) (𝓝 (centre)) := by
    have he := hf.continuousAt.tendsto
    rwa [show F (centre) = (centre) from Prod.ext rfl (by change σ x + 0 = 0; rw [hz, add_zero])]
      at he
  let g := logMetric μ (D).i ∘ (L) ∘ F
  have h₀ : (0 : ℂ) ∈ closedBall 0 (S.disk k).r := mem_closedBall_self (S.disk k).pos.le
  obtain ⟨hl, hp⟩ := (D).sheet_near R₀ hx D₀ (atlas hr) (atlas hr₁) h₀
  have hg : ∀ᶠ p in 𝓝 (centre), ContDiffAt ℝ ∞ g p := by
    filter_upwards [hf.eventually_analyticAt, ht'.eventually hl.eventually_analyticAt,
      ht'.eventually hp] with p hs hs' hi
    exact (log_smooth μ hi.1).comp p ((hs'.comp hs).contDiffAt.restrict_scalars ℝ)
  refine ⟨leafCorrection (leafWeight N hx S k) σ - g, ?_⟩
  filter_upwards [hg, correction_smooth N U hx S k σ ha hz ho hN t ht] with p hp' hq
  refine ⟨hq.sub hp', ?_⟩
  intro hn
  rw [centredRatio, centredLog, ite_eq_right hn, Pi.sub_apply, leafCorrection,
    fillCentre, ite_eq_right hn]
  unfold leafLog g F
  simp only [Function.comp_apply]
  ring

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
