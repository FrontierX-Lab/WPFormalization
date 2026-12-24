import Papers.WP.Proof.Local.RadialPointClock
import Batteries.Tactic.OpenPrivate

/-! The exchange involution preserves the entire uniform empirical measure on the graph. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open SignedPlaneTree OddBridge LimitComparison Boltzmann

open private uniform_push from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePointClockLaw

theorem clockRadius_exchange (n : ℕ) {x y : Input n} (he : Exchanges (Nat.succ_pos n) x y) :
    (volume : Measure I).map (clockRadius n x x.2.1) =
      (volume : Measure I).map (clockRadius n y none) := by
  obtain ⟨g, _, hg, _⟩ := he
  let h := Nat.succ_pos n
  let s : x.1.Point ≃ y.1.Point :=
    ⟨send h g, send h g.symm, send_inverse h g, send_inverse h g.symm⟩
  let a := pointIndexEquiv h x.1.1
  let b := pointIndexEquiv h y.1.1
  let e := a.trans (s.trans b.symm)
  let f (i : Fin (n+3)) := graphD n x (a i) x.2.1
  let k (i : Fin (n+3)) := graphD n y (b i) none
  have hk : f = k ∘ e := by
    funext i
    have hb : b (e i) = send h g (a i) := b.apply_symm_apply _
    change graphD n x (a i) x.2.1 = graphD n y (b (e i)) none
    rw [hb, ← hg]
    exact congrArg (fun z : ℕ => scale (n+1) * (z : ℝ)) (send_dist h g (a i) x.2.1).symm
  change (volume : Measure I).map (f ∘ uniformRank (n+2)) =
    (volume : Measure I).map (k ∘ uniformRank (n+2))
  rw [← Measure.map_map (measurable_of_countable f) (measurable_uniformRank _),
    ← Measure.map_map (measurable_of_countable k) (measurable_uniformRank _),
    uniformRank_map, PMF.toMeasure_map _ _ (measurable_of_countable _),
    PMF.toMeasure_map _ _ (measurable_of_countable _), hk, ← PMF.map_comp, uniform_push]

/-- Pass equality of empirical distributions to the limiting clock, using only the
almost everywhere convergence of the two observations on that clock. -/
theorem map_clock_limit {f g : ℕ → I → ℝ} {F G : I → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hF : Measurable F) (hG : Measurable G)
    (he : ∀ n, (volume : Measure I).map (f n) = (volume : Measure I).map (g n))
    (hl : ∀ t : I, t ≠ 0 → Tendsto (fun n => f n t) atTop (𝓝 (F t)) ∧
        Tendsto (fun n => g n t) atTop (𝓝 (G t))) :
    (volume : Measure I).map F = (volume : Measure I).map G := by
  have h (a : ℕ → I → ℝ) (A : I → ℝ) (ha : ∀ n, Measurable (a n))
      (hA : Measurable A) (ht : ∀ t : I, t ≠ 0 → Tendsto (fun n => a n t) atTop (𝓝 (A t))) :
      Tendsto (fun n => unitTimeLaw.map (a n)) atTop (𝓝 (unitTimeLaw.map A)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro u
    simp only [ProbabilityMeasure.toMeasure_map, integral_map (ha _).aemeasurable
      u.continuous.measurable.aestronglyMeasurable,
      integral_map hA.aemeasurable u.continuous.measurable.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖u‖)
      (fun n => (u.continuous.measurable.comp (ha n)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun t => u.norm_coe_le_norm _) ?_
    have hn : ∀ᵐ t : I ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton _
    exact hn.mono fun t hne => (u.continuous.tendsto _).comp (ht t hne)
  have e (n : ℕ) : unitTimeLaw.map (f n) = unitTimeLaw.map (g n) := Subtype.ext (he n)
  have h₁ := h f F hf hF fun t ht => (hl t ht).1
  simp_rw [e] at h₁
  exact congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique h₁ (h g G hg hG fun t ht => (hl t ht).2))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
