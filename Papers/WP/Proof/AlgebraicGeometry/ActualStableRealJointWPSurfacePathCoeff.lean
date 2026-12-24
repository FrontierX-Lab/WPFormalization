import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathRatio

/-! A uniformly bounded analytic Beltrami coefficient for a single moving coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (P : D →L[ℂ] E) (b : ℂ → E) (f : E → ℂ) {x : D} {z : ℂ}

theorem coefficient (ha : AnalyticAt ℂ f (P x + b z))
    (hb : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 b w)
    (h₀ : ∀ᶠ w in 𝓝 z, offset P b f x w = w) :
    ∃ r : ℝ, 0 < r ∧ ∃ Φ : D → C(↥(closedBall z r), ℂ), AnalyticAt ℂ Φ x ∧
      ∀ᶠ q : D × ℂ in 𝓝 (x, z), ∀ h : q.2 ∈ closedBall z r,
        Φ x ⟨q.2, h⟩ = 0 ∧ ContDiffAt ℝ 1 (offset P b f q.1) q.2 ∧
        dbar (offset P b f q.1) q.2 = Φ q.1 ⟨q.2, h⟩ * dz (offset P b f q.1) q.2 := by
  have hd : denominator f (lock P x + jet b z) ≠ 0 := by
    rw [← (offset_diff P b f ha (hb.self_of_nhds.differentiableAt one_ne_zero)).1]
    have hm : offset P b f x =ᶠ[𝓝 z] id := h₀
    rw [dz,hm.fderiv_eq]
    simp
  have hq := quotient_analytic (q := lock P x + jet b z) ha hd
  obtain ⟨r,hr,Φ,hΦ,hp⟩ := patch_substitute (lock P) (b := jet b) hq (hb.mono
    fun _ ht => jet_cont ht)
  have hk : ∀ᶠ q : D × ℂ in 𝓝 (x,z),
      AnalyticAt ℂ f (P q.1 + b q.2) ∧ denominator f (lock P q.1 + jet b q.2) ≠ 0 := by
    have hJ : ContinuousAt (jet b) z := jet_cont (b := b) hb.self_of_nhds
    have ht : ContinuousAt (fun q : D × ℂ => lock P q.1 + jet b q.2) (x,z) :=
      ((lock P).continuous.continuousAt.comp continuousAt_fst).add
        (hJ.comp (f := Prod.snd) (x := (x,z)) continuousAt_snd)
    exact ht.eventually (((continuousAt_fst (p := lock P x + jet b z)).eventually
      ha.eventually_analyticAt).and
        ((denominator_cont f ha).eventually_ne hd))
  refine ⟨r,hr,Φ,hΦ,?_⟩
  filter_upwards [hk, continuousAt_snd.eventually hb, continuousAt_fst.eventually hp,
    continuousAt_snd.eventually (eventually_eventually_nhds.mpr h₀),
    continuousAt_snd.eventually (continuousAt_const.prodMk continuousAt_id |>.eventually hk)]
    with q hq hb' hφ h₀' hq'
  intro ht
  obtain ⟨hm, hn⟩ := offset_diff P b f hq.1 (hb'.differentiableAt one_ne_zero)
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.self_of_nhds _]
    change quotient f (lock P x + jet b q.2) = 0
    rw [← (offset_diff P b f (w := q.2) hq'.1 (hb'.differentiableAt one_ne_zero)).2]
    have h : offset P b f x =ᶠ[𝓝 q.2] id := h₀'
    simp [dbar,h.fderiv_eq]
  · exact (hq.1.contDiffAt.restrict_scalars ℝ).comp q.2 (contDiffAt_const.add hb')
  · rw [hφ _, ← hn]
    exact (div_mul_cancel₀ _ (hm.symm ▸ hq.2)).symm

end WP.Analysis.PlanarRegularity.Beltrami
