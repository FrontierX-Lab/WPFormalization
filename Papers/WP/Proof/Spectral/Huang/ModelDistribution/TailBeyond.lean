import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.Tail

/-! The actual tail cutoff may be chosen beyond ANY prescribed physical
waist. This strengthens the genuine word-tail producer; no tail bound field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelDistribution
open MeasureTheory Set Complex Metric Filter ModelZeta FunnelLaplace FunnelCompact FunnelWaistBorel ZetaSplit
open WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.ActualOrientedPrimitive WP.V5.Spectral.PrimitiveBlocks
open scoped _root_.Topology

theorem actual_large_waist_tail_beyond (a : ℝ) (ha : 1 / 2 < a) (Smin : ℝ) :
    ∃ S : ℝ, Smin ≤ S ∧ 0 < S ∧
      AnalyticOnNhd ℂ (tailRemainder S) (rightHalfPlane a) ∧
      ∀ z : ℂ, a ≤ z.re → IntegrableOn
        (fun s => (waistWeight s : ℂ) * complexOrbital (laplaceTest z) s) (Ioi S) := by
  obtain ⟨t, S0, C, ht, _hta, hS0, hC, hb0⟩ := actual_complex_long_waist_bound a ha
  let S : ℝ := max S0 Smin
  have hSS : S0 ≤ S := le_max_left _ _
  have hSmin : Smin ≤ S := le_max_right _ _
  have hS : 0 < S := hS0.trans_le hSS
  have hb (s : Waist) (hs : S ≤ s.val) (z : ℂ) (hz : a ≤ z.re) :=
    hb0 s (hSS.trans hs) z hz
  have habs (s : Waist) (hs : S ≤ s.val) (z : ℂ) (hz : a ≤ z.re) := (hb s hs z hz).1
  have hmass (s : Waist) (hs : S ≤ s.val) : Summable (actualOrientedDirichletTerm a s) := by
    have hh := habs s hs (a : ℂ) (by simp)
    simpa only [actual_complex_dirichlet_norm, Complex.ofReal_re] using hh
  have horb (s : Waist) (hs : S ≤ s.val) :
      AnalyticOnNhd ℂ (fun z => complexOrbital (laplaceTest z) s.val) (rightHalfPlane a) := by
    have he : EqOn (fun z => complexOrbital (laplaceTest z) s.val)
        (actualDirichletSeries s) (rightHalfPlane a) :=
      fun z hz => (dirichlet_eq_orbital_of_absolute s z (habs s hs z (le_of_lt hz))).symm
    exact (analyticOnNhd_congr (rightHalfPlane_isOpen a) he).2
      (dirichlet_analytic_of_absolute_boundary s a (hmass s hs))
  have hd (s : ℝ) : AnalyticOnNhd ℂ (fun z => tailIntegrand S z s) (rightHalfPlane a) := by
    by_cases hs : S < s
    · have he : (fun z => tailIntegrand S z s) =
          (fun z => (waistWeight s : ℂ) * complexOrbital (laplaceTest z) s) := by
        funext z
        exact ite_eq_left hs
      rw [he]
      exact analyticOnNhd_const.mul (horb ⟨s, hS.trans hs⟩ hs.le)
    · have he : (fun z => tailIntegrand S z s) = (fun _ : ℂ => 0) := by
        funext z
        exact ite_eq_right hs
      rw [he]
      exact analyticOnNhd_const
  let Q : ℝ → ℝ := fun s => waistWeight s * C * Real.exp (-t * s)
  have hQ : Integrable Q (volume.restrict (Ioi S)) := exp_weight_integrable S C t hS.le ht hC.le
  have hbound : ∀ᵐ s ∂(volume.restrict (Ioi S)), ∀ z : ℂ, a ≤ z.re →
      ‖tailIntegrand S z s‖ ≤ Q s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro z hz
    change S < s at hs
    have hs0 := hS.trans hs
    have hw0 := waistWeight_nonneg hs0.le
    rw [tailIntegrand, ite_eq_left hs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hw0]
    have hh := (norm_tsum_le_tsum_norm (habs ⟨s, hs0⟩ hs.le z hz)).trans (hb ⟨s, hs0⟩ hs.le z hz).2
    change ‖actualDirichletSeries ⟨s, hs0⟩ z‖ ≤ C * Real.exp (-t * s) at hh
    rw [dirichlet_eq_orbital_of_absolute ⟨s, hs0⟩ z (habs ⟨s, hs0⟩ hs.le z hz)] at hh
    exact (mul_le_mul_of_nonneg_left hh hw0).trans_eq (by dsimp [Q]; ring)
  refine ⟨S, hSmin, hS, ?_, ?_⟩
  · apply analytic_integral_of_local_majorant (volume.restrict (Ioi S)) (tailIntegrand S)
      (rightHalfPlane a) (rightHalfPlane_isOpen a)
      (fun z => (tail_integrand_measurable S z).aestronglyMeasurable.restrict) hd
    intro z hz
    change a < z.re at hz
    let r : ℝ := (z.re - a) / 4
    have hr : 0 < r := by dsimp [r]; linarith
    have hK : closedBall z (2 * r) ⊆ rightHalfPlane a := by
      intro q hq
      have hh := IntegratedAnalytic.re_lower_of_dist_le (mem_closedBall.mp hq)
      change a < q.re
      dsimp [r] at hh
      linarith
    refine ⟨r, hr, hK, Q, hQ, ?_⟩
    exact hbound.mono (fun s hs => fun q hq => hs q (le_of_lt (hK hq)))
  · intro z hz
    have hh : IntegrableOn (tailIntegrand S z) (Ioi S) :=
      hQ.mono' (tail_integrand_measurable S z).aestronglyMeasurable.restrict
        (hbound.mono (fun s hs => hs z hz))
    apply hh.congr_fun _ measurableSet_Ioi
    intro s hs
    exact ite_eq_left hs

end WP.V5.Spectral.ModelDistribution
