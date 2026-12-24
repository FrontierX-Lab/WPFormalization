import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceLocalize

/-! Integrate a moving marked disk together with its exterior. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Slice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E} {f w : E × ℂ → ℝ}

theorem punctured {σ : E → ℂ} {R : ℝ}
    (hσ : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ σ y) (hz : σ a = 0) (hR : 0 < R)
    (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w)
    (hf : ∀ z : ℂ, z ≠ 0 → ∀ᶠ p in 𝓝 (a, z), ContDiffAt ℝ ∞ (w * f) p)
    (hi : Inner a f σ R) : SmoothIntegral a (w * f) := by
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp hσ
  let r := min s R
  have hr := lt_min hs hR
  obtain ⟨ψ, hp, _, hd, _, he⟩ := cutoff (ball_mem_nhds (0 : ℂ) hr)
  have h₁ := inner_part hr (min_le_right s R)
    (fun _ hy => hs' (closedBall_subset_closedBall (min_le_left s R) hy)) hw hi ψ hd hp
  let g := fun p : E × ℂ => (1 - ψ (p.2 - σ p.1)) * (w * f) p
  have h₂ : SmoothIntegral a g := by
    apply regular (HasCompactSupport.mul_left (HasCompactSupport.mul_right hk))
    intro z
    by_cases h : z = 0
    · subst z
      have ht : Tendsto (fun p : E × ℂ => p.2 - σ p.1) (𝓝 (a, 0)) (𝓝 0) := by
        have hq : ContinuousAt (fun p : E × ℂ => p.2 - σ p.1) (a, 0) :=
          continuousAt_snd.sub (hσ.self_of_nhds.continuousAt.comp continuousAt_fst)
        have ht' := hq.tendsto
        change Tendsto _ _ (𝓝 ((0 : ℂ) - σ a)) at ht'
        rw [hz, sub_zero] at ht'
        exact ht'
      filter_upwards [(ht.eventually he).eventually_nhds] with p hp'
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hp'] with q hq
      change ψ (q.2 - σ q.1) = 1 at hq
      change g q = 0
      simp only [g, hq, sub_self, zero_mul]
    filter_upwards [hf z h, continuous_fst.continuousAt.eventually hσ] with p hu hv
    exact (contDiffAt_const.sub (hd.contDiffAt.comp p
      (contDiffAt_snd.sub (hv.comp p contDiffAt_fst)))).mul hu
  have h₃ : localPart σ ψ (w * f) + g = w * f := by
    funext p
    simp only [Pi.add_apply, localPart, g]
    ring
  exact h₃ ▸ h₁.add h₂

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
