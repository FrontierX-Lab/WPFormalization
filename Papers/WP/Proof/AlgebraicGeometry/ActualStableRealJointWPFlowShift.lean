import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowAdjust

/-! Realizing the local removal of a Beltrami coefficient on an ordinary chart. -/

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


variable {a : ℂ} {r : ℝ} {χ : ℂ → ℂ} {J : E → ℂ ≃ₜ ℂ}
local notation "T₀" => adjustmentSupport a r

def shifted (H : E → ℂ → ℂ) (J : E → ℂ ≃ₜ ℂ) (y : E) := H y ∘ J y

def Post (H f : E → ℂ → ℂ) (q : E × ℂ) : Prop :=
  ∃ B : ℂ → ℂ, AnalyticAt ℂ B (f q.1 q.2) ∧ H q.1 =ᶠ[𝓝 q.2] B ∘ f q.1

omit [NormedSpace ℂ E] in
theorem shift_post {f : E → ℂ → ℂ}
    (hr : 0 < r) (he : ∀ᶠ y in 𝓝 x, ∀ t ∈ ball a (r / 2), Post H f (y, t))
    (hj : ∀ᶠ y in 𝓝 x, (∀ z ∉ T₀, J y z = z) ∧
      ∀ z ∈ ball a (r / 2), f y (J y z) = taper χ f y z) :
    ∀ z ∈ ball a (r / 2), ∀ᶠ q : E × ℂ in 𝓝 (x, z),
      Post (shifted H J) (taper χ f) q := by
  intro z hz
  filter_upwards [continuousAt_fst.eventually he, continuousAt_fst.eventually hj,
    continuousAt_snd.eventually (isOpen_ball.eventually_mem hz)] with q hq hq' hq''
  have ht : J q.1 q.2 ∈ ball a (r / 2) := by
    by_cases hw : q.2 ∈ T₀
    · exact closedBall_subset_ball (by linarith : r / 4 < r / 2)
        ((support_invariant hq'.1 q.2).mp hw)
    rwa [hq'.1 _ hw]
  obtain ⟨B, hB, hB'⟩ := hq _ ht
  refine ⟨B, ?_, ?_⟩
  · rw [← hq'.2 _ hq'']; exact hB
  filter_upwards [isOpen_ball.eventually_mem hq'',
    (J q.1).continuous.continuousAt.eventually hB'] with w hw hw'
  exact hw'.trans (congrArg B (hq'.2 _ hw))

theorem working_shift (h : Working x H 𝔻₀) (hr : 0 < r) (ht : T₀ ⊆ 𝔻₀)
    (P : E →L[ℂ] F) (b : ℂ → F) (f : F → ℂ)
    (ha : ∀ z ∈ ball a (r / 2), AnalyticAt ℂ f (P x + b z))
    (hb : ∀ z ∈ ball a (r / 2), ContDiffAt ℝ 1 b z)
    (h₀ : ∀ z ∈ ball a (r / 2), offset P b f x z = z) (hc : ContDiff ℝ ∞ χ)
    (hj : ∀ᶠ y in 𝓝 x, ∀ z ∉ T₀, J y z = z)
    (he : ∀ z ∈ ball a (r / 2), ∀ᶠ q : E × ℂ in 𝓝 (x, z),
      Post (shifted H J) (taper χ (offset P b f)) q) : Working x (shifted H J) 𝔻₀ := by
  have hk : IsCompact T₀ := isCompact_closedBall _ _
  have h₁ : Working x (shifted H J) T₀ := by
    apply paste_compact hk
    intro z hz
    have hh : z ∈ ball a (r / 2) := closedBall_subset_ball (by linarith : r / 4 < r / 2) hz
    have ho := isOpen_ball.eventually_mem hh
    exact working_taper P b f (ha _ hh) (ho.mono hb) (ho.mono h₀) hc (he _ hh)
  have h₂ : Working x (shifted H J) (𝔻₀ \ T₀) := by
    apply h.restrict (measurableSet_ball.diff hk.measurableSet) sdiff_subset
    filter_upwards [hj] with y hy z hz
    filter_upwards [hk.isClosed.isOpen_compl.eventually_mem hz.2] with w hw
    exact congrArg (H y) (hy _ hw)
  have hu := h₁.combine h₂ (disjoint_left.mpr fun _ h₃ h₄ => h₄.2 h₃)
  have he' : T₀ ∪ (𝔻₀ \ T₀) = 𝔻₀ := by
    ext z
    rw [mem_union, Set.mem_sdiff]
    exact ⟨fun hz => hz.elim (fun hw => ht hw) And.left,
      fun hz => or_iff_not_imp_left.mpr (fun hw => ⟨hz, hw⟩)⟩
  rwa [he'] at hu

end WP.Analysis.PlanarRegularity.Beltrami
