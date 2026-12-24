import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLevelGraph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A tangent-aligned regular level gives an arbitrarily flat graph in
its local Fermi parameters. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set
open scoped Topology ContDiff NNReal

/-- Tangency of the angular direction forces zero slope at the center.
Consequently the graph has arbitrarily small radial Lipschitz constant and
its longitudinal Fermi factor is arbitrarily close to one nearby. -/
theorem exists_flat_regular_radial_level_graph
    (u : ℝ × ℝ → ℝ) (hu : ContDiffAt ℝ 1 u (0, 0))
    (hrad : 0 < fderiv ℝ u (0, 0) (1, 0))
    (htan : fderiv ℝ u (0, 0) (0, 1) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (g : ℝ → ℝ) (δ R : ℝ), 0 < δ ∧ 0 < R ∧ Continuous g ∧ g 0 = 0 ∧
      LipschitzOnWith (Real.toNNReal η) g (Metric.closedBall 0 δ) ∧
      (∀ t ∈ Metric.closedBall 0 δ, Real.cosh (g t) ≤ 1 + η) ∧
      ∀ t ∈ Metric.closedBall 0 δ, ∀ r ∈ Metric.ball (0 : ℝ) R,
        (u (r + g t, t) = u (0, 0) ↔ r = 0) ∧
        (u (0, 0) < u (r + g t, t) ↔ 0 < r) := by
  let E := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let f := u ∘ E
  have hf : ContDiffAt ℝ 1 f (0, 0) := hu.comp (0, 0) E.contDiff.contDiffAt
  have hpos : 0 < fderiv ℝ f (0, 0) (0, 1) := by
    have hd := hu.differentiableAt_one.hasFDerivAt.comp (0, 0) E.toContinuousLinearMap.hasFDerivAt
    have he : fderiv ℝ f (0, 0) (0, 1) = fderiv ℝ u (0, 0) (1, 0) :=
      DFunLike.congr_fun hd.fderiv _
    rwa [he]
  obtain ⟨g, d, R, hd, hR, hg, hgdiff, hg0, hgraph⟩ :=
    exists_regular_level_graph_tube f 0 0 hf hpos
  have hside (t : ℝ) (ht : t ∈ Metric.ball 0 d) (r : ℝ) (hr : r ∈ Metric.ball 0 R) :
      (u (r + g t, t) = u (0, 0) ↔ r = 0) ∧
      (u (0, 0) < u (r + g t, t) ↔ 0 < r) := by
    have hswap (r t : ℝ) : f (t, r) = u (r, t) := rfl
    simpa only [hswap, add_comm] using hgraph t ht r hr
  have hlevel : (fun t => u (g t, t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => u (0, 0) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with t ht
    simpa only [zero_add] using (hside t ht 0 (Metric.mem_ball_self hR)).1.mpr rfl
  have hug : ContDiffAt ℝ 1 u (g 0, 0) := by rwa [hg0]
  have hparam : HasDerivAt (fun t : ℝ => (g t, t)) (deriv g 0, 1) 0 :=
    hgdiff.differentiableAt_one.hasDerivAt.prodMk (hasDerivAt_id (0 : ℝ))
  have hder : HasDerivAt (fun t : ℝ => u (g t, t))
      (fderiv ℝ u (g 0, 0) (deriv g 0, 1)) 0 :=
    hug.differentiableAt_one.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (g t, t)) 0 hparam
  have hval : fderiv ℝ u (g 0, 0) (deriv g 0, 1) = 0 :=
    (hder.congr_of_eventuallyEq hlevel.symm).unique (hasDerivAt_const 0 (u (0, 0)))
  have hv : ((deriv g 0, 1) : ℝ × ℝ) = deriv g 0 • ((1, 0) : ℝ × ℝ) + (0, 1) := by
    ext <;> simp
  have hz : deriv g 0 = 0 := by
    rw [hg0, hv, map_add, map_smul, htan, add_zero, smul_eq_mul] at hval
    exact (mul_eq_zero.mp hval).resolve_right hrad.ne'
  have hderCont : ContinuousAt (fun t => ‖deriv g t‖) 0 := by
    simp only [← fderiv_apply_one_eq_deriv]
    exact ((hgdiff.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).norm
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ‖deriv g t‖ < η :=
    hderCont.eventually (Iio_mem_nhds (by simpa only [hz, norm_zero] using hη))
  have hcosh : ∀ᶠ t in 𝓝 (0 : ℝ), Real.cosh (g t) < 1 + η := by
    have hc : ContinuousAt (fun t => Real.cosh (g t)) 0 :=
      Real.continuous_cosh.continuousAt.comp hg.continuousAt
    have hzero : Real.cosh (g 0) < 1 + η := by rw [hg0, Real.cosh_zero]; linarith
    exact hc.eventually (Iio_mem_nhds hzero)
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t :=
    (hgdiff.eventually (by simp)).mono fun _ h => h.differentiableAt_one
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Metric.ball 0 d := Metric.ball_mem_nhds _ hd
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (hevent.and (hdiff.and (hsmall.and hcosh)))
  have hnear : Metric.closedBall (0 : ℝ) (δ / 2) ⊆ Metric.ball 0 δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ)
  refine ⟨g, δ / 2, R, half_pos hδ, hR, hg, hg0, ?_, ?_, ?_⟩
  · apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_deriv_le
      (fun t ht => (hδsub (hnear ht)).2.1)
    intro t ht
    change ‖deriv g t‖ ≤ (Real.toNNReal η : ℝ)
    rw [Real.coe_toNNReal _ hη.le]
    exact (hδsub (hnear ht)).2.2.1.le
  · exact fun t ht => (hδsub (hnear ht)).2.2.2.le
  · exact fun t ht => hside t (hδsub (hnear ht)).1

end WP.Spectral.RelativeGeodesic
