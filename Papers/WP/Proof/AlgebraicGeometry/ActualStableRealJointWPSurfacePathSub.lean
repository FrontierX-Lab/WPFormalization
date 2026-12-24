import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathSeries

/-! Holomorphic substitution uniformly on sufficiently small compact patches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

variable [CompleteSpace F] {u : E} {f : E → F}

theorem substitution (h : AnalyticAt ℂ f u) :
    ∃ r : ℝ, 0 < r ∧ ∀ (K : Type) [TopologicalSpace K] [CompactSpace K],
      ∃ Φ : C(K, E) → C(K, F), ∀ b : C(K, E), (∀ s, b s ∈ ball u r) →
        AnalyticAt ℂ Φ b ∧ ∀ s, Φ b s = f (b s) := by
  obtain ⟨p,d,hp⟩ := h
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp.r_pos
  refine ⟨r,ENNReal.ofReal_pos.mp hr,?_⟩
  intro K hK hc
  let Q := operatorSeries K p
  let a : C(K,E) := ContinuousMap.const K u
  let Φ := fun b => Q.sum (b - a)
  have hQ : d ≤ Q.radius := hp.r_le.trans (radius_operator K p)
  have hΦ : HasFPowerSeriesOnBall Φ Q a d := by
    refine ⟨hQ,hp.r_pos,?_⟩
    intro b hb
    unfold Φ
    rw [add_sub_cancel_left]
    exact Q.hasSum (Metric.eball_subset_eball hQ hb)
  refine ⟨Φ,?_⟩
  intro b hb
  have h₀ (s : K) : ‖(b - a) s‖ < r := by
    simpa only [mem_ball,dist_eq_norm,ContinuousMap.sub_apply, a, ContinuousMap.const_apply]
      using hb s
  have hm : b - a ∈ Metric.eball (0 : C(K,E)) d := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_lt_iff _
      (ENNReal.ofReal_pos.mp hr)).mpr h₀).le).trans_lt hr'
  refine ⟨hΦ.analyticAt_of_mem (by simpa only [Metric.mem_eball,
    edist_dist,dist_eq_norm,sub_zero] using hm),?_⟩
  intro s
  have hf : (b - a) s ∈ Metric.eball (0 : E) d := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_le_ofReal (h₀ s).le).trans_lt hr'
  have h₁ := (ContinuousMap.evalCLM ℂ s).hasSum (Q.hasSum (Metric.eball_subset_eball hQ hm))
  have h₂ := hp.hasSum hf
  rw [show u + (b - a) s = b s by simp [a]] at h₂
  exact h₁.unique h₂

end WP.Analysis.PlanarRegularity.Beltrami
