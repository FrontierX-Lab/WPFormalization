import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathSub

/-! Uniform control on compact disks for affine parameter variation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

variable [CompleteSpace F] {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {x : D} {z : ℂ} {f : E → F} {b : ℂ → E}

theorem patch_substitute (P : D →L[ℂ] E) (h : AnalyticAt ℂ f (P x + b z))
    (hb : ∀ᶠ w in 𝓝 z, ContinuousAt b w) :
    ∃ r : ℝ, 0 < r ∧ ∃ Φ : D → C(↥(closedBall z r), F), AnalyticAt ℂ Φ x ∧
      ∀ᶠ y in 𝓝 x, ∀ w : ↥(closedBall z r), Φ y w = f (P y + b w) := by
  obtain ⟨d,hd,hΦ⟩ := substitution h
  obtain ⟨r,hr,hm⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hb.and
    ((continuousAt_const (y := P x)).add hb.self_of_nhds |>.eventually (ball_mem_nhds _ hd)))
  let K' := ↥(closedBall z r)
  let B : C(K', E) := ⟨fun w => b w, continuous_iff_continuousAt.mpr fun w =>
    (hm w.property).1.comp continuousAt_subtype_val⟩
  let G := fun y => ContinuousMap.const K' (P y) + B
  have hG : AnalyticAt ℂ G x :=
    ((ContinuousLinearMap.const ℂ K' : E →L[ℂ] C(K', E)).analyticAt _
      |>.comp (P.analyticAt _)).add
      analyticAt_const
  have hc : ∀ᶠ y in 𝓝 x, ∀ w : K', G y w ∈ ball (P x + b z) d := by
    have hc' : ∀ᶠ y in 𝓝 x, ∀ w ∈ (univ : Set K'), G y w ∈ ball (P x + b z) d := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro w _
      have hv : ContinuousAt (fun q : D × K' => G q.1 q.2) (x,w) :=
        (P.continuous.continuousAt.comp continuousAt_fst).add
          (B.continuous.continuousAt.comp continuousAt_snd)
      exact hv.eventually (isOpen_ball.eventually_mem
        (show G x w ∈ ball (P x + b z) d from (hm w.property).2))
    exact hc'.mono fun _ hy w => hy w (mem_univ _)
  obtain ⟨Φ,hf⟩ := hΦ K'
  exact ⟨r,hr,Φ ∘ G,(hf _ hc.self_of_nhds).1.comp hG, hc.mono fun _ hy => (hf _ hy).2⟩

end WP.Analysis.PlanarRegularity.Beltrami
