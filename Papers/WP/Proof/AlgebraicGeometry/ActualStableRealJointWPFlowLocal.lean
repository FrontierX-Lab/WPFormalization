import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathOne
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCompact

/-! Coefficients for postcomposition by variable holomorphic germs. -/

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


variable (P : E →L[ℂ] F) (b : ℂ → F) (f : F → ℂ)

theorem working_local {z : ℂ} (ha : AnalyticAt ℂ f (P x + b z))
    (hb : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 b w) (h₀ : ∀ᶠ w in 𝓝 z, offset P b f x w = w)
    (he : ∀ᶠ q : E × ℂ in 𝓝 (x, z), ∃ B : ℂ → ℂ, AnalyticAt ℂ B (offset P b f q.1 q.2) ∧
      H q.1 =ᶠ[𝓝 q.2] B ∘ offset P b f q.1) :
    ∃ U ∈ 𝓝 z, ∀ S : Set ℂ, MeasurableSet S → S ⊆ U → Working x H S := by
  obtain ⟨r,hr,Φ,hΦ,hp⟩ := coefficient P b f ha hb h₀
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (he.and hp)
  refine ⟨_,inter_mem hV (closedBall_mem_nhds z hr),?_⟩
  intro S hS hs
  apply working_patch (G := id) hS (fun w _ => ⟨analyticAt_id, by simp⟩)
    (fun _ hw => (hs hw).2) hΦ (f := offset P b f)
  filter_upwards [hU] with y hy w hw
  obtain ⟨hh,ht⟩ := h (show (y,w) ∈ U ×ˢ V from ⟨hy,(hs hw).1⟩)
  obtain ⟨h₁,h₂,h₃⟩ := ht (hs hw).2
  exact ⟨h₁,h₂,h₃,hh⟩

end WP.Analysis.PlanarRegularity.Beltrami
