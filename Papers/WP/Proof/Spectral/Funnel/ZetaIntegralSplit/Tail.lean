import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.LocalIntegral
import Papers.WP.Proof.Spectral.Funnel.LaplaceIntegrability.Weighted

/-! Actual all-class/all-repetition LARGE-waist continuation. Absolute
summability is proved from the actual cyclic-word tail, even below Re=1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ZetaSplit
open MeasureTheory Set Complex Metric Filter ModelZeta FunnelLaplace FunnelCompact FunnelWaistBorel
open WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.ActualOrientedPrimitive WP.V5.Spectral.PrimitiveBlocks
open scoped _root_.Topology

/-- Pure regrouping AFTER true absolute convergence; no Re>1 restriction
is inserted into the actual geometric summands. -/
lemma dirichlet_eq_orbital_of_absolute (s : Waist) (z : ℂ)
    (hsum : Summable (fun p => ‖actualComplexDirichletTerm z s p‖)) :
    actualDirichletSeries s z = complexOrbital (laplaceTest z) s.val := by
  let _ := WP.V5.Spectral.FunnelPingPongProof.twoParabolicSLGroup_free _
    (WP.V5.Spectral.FunnelPingPongProof.source_waist_parameter_gt_two s.val s.property)
  calc
    _ = ∑' a : Primitive (actualFunnelGroup s), ∑' n : ℕ, actualComplexDirichletTerm z s (a,n) :=
      hsum.of_norm.tsum_prod
    _ = ∑' a : Primitive (actualFunnelGroup s), ∑' n : ℕ,
        orientedRepetition (actualFunnelGroup s) (laplaceTest z) a n := by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro n
      rw [actual_complex_term_eq_orbital_laplace]
      dsimp [orientedRepetition, laplaceTest]
      push_cast
      ring
    _ = _ := by dsimp only [complexOrbital]; rw [dite_eq_left s.property]

lemma dirichlet_analytic_of_absolute_boundary (s : Waist) (a : ℝ)
    (hsum : Summable (actualOrientedDirichletTerm a s)) :
    AnalyticOnNhd ℂ (actualDirichletSeries s) (rightHalfPlane a) := by
  have hd := Complex.differentiableOn_tsum_of_summable_norm hsum
    (fun p => fun z _ => (actual_complex_term_analytic s p z).differentiableAt.differentiableWithinAt)
    (rightHalfPlane_isOpen a)
    (fun p z hz => by
      rw [actual_complex_dirichlet_norm]
      exact actual_oriented_term_antitone s p (le_of_lt hz))
  exact hd.analyticOnNhd (rightHalfPlane_isOpen a)

def tailIntegrand (S : ℝ) (z : ℂ) (s : ℝ) : ℂ :=
  if S < s then (waistWeight s : ℂ) * complexOrbital (laplaceTest z) s else 0

def tailRemainder (S : ℝ) (z : ℂ) : ℂ :=
  ∫ s in Ioi S, tailIntegrand S z s

lemma tail_integrand_measurable (S : ℝ) (z : ℂ) : Measurable (tailIntegrand S z) := by
  exact Measurable.ite measurableSet_Ioi
    ((Complex.continuous_ofReal.comp waistWeight_continuous).measurable.mul
      (original_laplace_orbital_measurable z)) measurable_const

/-- The cutoff is DERIVED from the actual primitive word bound. Above it,
the true orbital tail is holomorphic on ANY prescribed Re z>a>1/2 and
is absolutely integrable in physical waist. No tail/holomorphy field. -/
theorem actual_large_waist_tail_analytic (a : ℝ) (ha : 1 / 2 < a) :
    ∃ S : ℝ, 0 < S ∧
      AnalyticOnNhd ℂ (tailRemainder S) (rightHalfPlane a) ∧
      ∀ z : ℂ, a ≤ z.re → IntegrableOn
        (fun s => (waistWeight s : ℂ) * complexOrbital (laplaceTest z) s) (Ioi S) := by
  obtain ⟨t, S, C, ht, _hta, hS, hC, hb⟩ := actual_complex_long_waist_bound a ha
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
  refine ⟨S, hS, ?_, ?_⟩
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

end WP.V5.Spectral.ZetaSplit
