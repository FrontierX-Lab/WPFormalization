import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowLocal

/-! A smooth radial taper preserving analytic parameter dependence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open MeasureTheory
local notation "𝔻₀" => ball (0 : ℂ) 1
variable {x : E} {H : E → ℂ → ℂ} {S T : Set ℂ}


variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
variable {χ : ℂ → ℂ} {z : ℂ}

def taper (χ : ℂ → ℂ) (f : E → ℂ → ℂ) (y : E) (w : ℂ) :=
  w + χ w * (f y w - w)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem taper_smooth (hc : ContDiff ℝ ∞ χ) (hf : ContDiffAt ℝ 1 (Function.uncurry H) (x, z)) :
    ContDiffAt ℝ 1 (Function.uncurry (taper χ H)) (x, z) := by
  have h : ContDiffAt ℝ 1 (fun p : E × ℂ => χ p.2) (x, z) :=
    (hc.contDiffAt.of_le (by simp)).comp (x, z) contDiffAt_snd
  exact contDiffAt_snd.add (h.mul (hf.sub contDiffAt_snd))

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem working_taper (P : E →L[ℂ] F) (b : ℂ → F) (f : F → ℂ)
    (ha : AnalyticAt ℂ f (P x + b z)) (hb : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 b w)
    (h₀ : ∀ᶠ w in 𝓝 z, offset P b f x w = w) (hc : ContDiff ℝ ∞ χ)
    (he : ∀ᶠ q : E × ℂ in 𝓝 (x, z), ∃ B : ℂ → ℂ,
      AnalyticAt ℂ B (taper χ (offset P b f) q.1 q.2) ∧
      H q.1 =ᶠ[𝓝 q.2] B ∘ taper χ (offset P b f) q.1) :
    ∃ U ∈ 𝓝 z, ∀ S : Set ℂ, MeasurableSet S → S ⊆ U → Working x H S := by
  let L : E →L[ℂ] F × ℂ × ℂ := P.prod 0
  let u := fun w : ℂ => (b w, w, χ w)
  let B := fun p : F × ℂ × ℂ => p.2.1 + p.2.2 * (f p.1 - p.2.1)
  have hl : offset L u B = taper χ (offset P b f) := by
    funext y w; simp [offset, L, B, u, taper]
  apply working_local L u B
  · have ha' : AnalyticAt ℂ f (L x + u z).1 := ha
    have hu : AnalyticAt ℂ (fun p : F × ℂ × ℂ => p.2.1) (L x + u z) :=
      analyticAt_fst.comp analyticAt_snd
    have hv : AnalyticAt ℂ (fun p : F × ℂ × ℂ => p.2.2) (L x + u z) :=
      analyticAt_snd.comp analyticAt_snd
    exact hu.add (hv.mul ((ha'.comp analyticAt_fst).sub hu))
  · filter_upwards [hb] with w hw
    exact hw.prodMk (contDiffAt_id.prodMk (hc.contDiffAt.of_le (by simp)))
  · rw [hl]
    filter_upwards [h₀] with w hw
    simp [taper, hw]
  rwa [hl]

end WP.Analysis.PlanarRegularity.Beltrami
