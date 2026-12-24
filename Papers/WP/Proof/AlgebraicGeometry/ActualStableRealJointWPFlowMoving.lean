import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowInner
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowRecover

/-! Local smoothness of a centered solution in an analytically moving chart. -/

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

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
variable (P : E →L[ℂ] F) (b : ℂ → F) (f : F → ℂ)

theorem Centered.smooth_moving (h : Centered x H) (hw : Working x H 𝔻₀) (hz : a ∈ 𝔻₀)
    (ha : AnalyticAt ℂ f (P x + b a)) (hb : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ b t)
    (h₀ : ∀ᶠ t in 𝓝 a, offset P b f x t = t)
    (he : ∀ᶠ q in 𝓝 (x, a), Post H (offset P b f) q) :
    ∀ᶠ q in 𝓝 (x, a), ContDiffAt ℝ ∞ (Function.uncurry H) q := by
  by_cases h₁ : a = 0
  · subst a; exact h.smooth
  have hd : ∀ᶠ q : E × ℂ in 𝓝 (x, a), AnalyticAt ℂ f (P q.1 + b q.2) :=
    ((P.continuous.continuousAt.comp (f := Prod.fst) (x := (x, a)) continuousAt_fst).add
      (hb.self_of_nhds.continuousAt.comp (f := Prod.snd)
        (x := (x, a)) continuousAt_snd)).eventually ha.eventually_analyticAt
  have hf : ∀ᶠ q in 𝓝 (x, a), ContDiffAt ℝ ∞ (Function.uncurry (offset P b f)) q := by
    filter_upwards [hd, continuousAt_snd.eventually hb] with q hq hq'
    exact (hq.contDiffAt.restrict_scalars ℝ).comp q
      (f := fun p : E × ℂ => P p.1 + b p.2)
      (((P.restrictScalars ℝ).contDiff.contDiffAt.comp q contDiffAt_fst).add
        (hq'.comp q contDiffAt_snd))
  obtain ⟨U, hU, V, hV, hq⟩ := mem_nhds_prod_iff.mp (he.and (hd.and hf))
  have ht : ∀ᶠ t in 𝓝 a, t ∈ V ∧ t ∈ 𝔻₀ ∧ t ≠ 0 ∧
      ContDiffAt ℝ ∞ b t ∧ offset P b f x t = t :=
    (show ∀ᶠ t in 𝓝 a, t ∈ V from hV).and ((isOpen_ball.eventually_mem hz).and
      ((eventually_ne_nhds h₁).and (hb.and h₀)))
  obtain ⟨s, hs, hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  have h₂ := fun t (ht' : t ∈ closedBall a s) =>
    hq (show (x, t) ∈ U ×ˢ V from ⟨mem_of_mem_nhds hU, (hs' ht').1⟩)
  have h₃ (t) (ht' : t ∈ closedBall a s) :
      ContDiffAt ℝ 1 (Function.uncurry (offset P b f)) (x, t) :=
    (h₂ t ht').2.2.of_le (by simp)
  have h₄ := fun t (ht' : t ∈ closedBall a s) => (hs' ht').2.2.2.2
  obtain ⟨ξ, e, hξ, hv, hj⟩ := adjust hs h₃ h₄
  have hs₀ : adjustmentSupport a s ⊆ closedBall a s :=
    closedBall_subset_closedBall (by linarith)
  have hs₁ : adjustmentSupport a s ⊆ 𝔻₀ := fun _ ht' => (hs' (hs₀ ht')).2.1
  have hs₂ : 0 ∉ adjustmentSupport a s := fun ht' => (hs' (hs₀ ht')).2.2.1 rfl
  have hs₃ : ball a (s / 2) ⊆ closedBall a s := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (half_lt_self hs).le)
  have hpost := shift_post (H := H) hs (f := offset P b f)
    ((show ∀ᶠ y in 𝓝 x, y ∈ U from hU).mono fun y hy t ht' =>
      (hq (show (y, t) ∈ U ×ˢ V from ⟨hy, (hs' (hs₃ ht')).1⟩)).1) hj
  have hj' := hj.mono fun _ he' => he'.1
  have hw' := working_shift hw hs hs₁ P b f (fun t ht' => (h₂ t (hs₃ ht')).2.1)
    (fun _ ht' => (hs' (hs₃ ht')).2.2.2.1.of_le (by simp))
    (fun _ ht' => (hs' (hs₃ ht')).2.2.2.2) hξ hj' hpost
  exact recover_shift (h.shift hs₁ hs₂ hj') hw' hz hs hj (inner_injective hs h₃ h₄)
    hv h₀.self_of_nhds hf (hpost a (mem_ball_self (half_pos hs)))

end WP.Analysis.PlanarRegularity.Beltrami
