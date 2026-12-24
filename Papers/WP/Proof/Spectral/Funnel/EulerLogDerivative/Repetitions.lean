import Papers.WP.Proof.Spectral.Funnel.EulerLogDerivative.Derivative

/-! Honest all-primitive/all-positive-repetition reindexing, followed by the
proved two-sheet oriented primitive equivalence. Every sum is absolutely
convergent BEFORE it is regrouped. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.EulerDerivative
open WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral ModelZeta FunnelCompact PrimitiveBlocks Set Filter Complex
open scoped UpperHalfPlane _root_.Topology

def repetitionTerm (s : Waist) (z : ℂ) (p : EulerIndex s) : ℂ :=
  2 * ((Classes.length (actualFunnelGroup s) p.1 : ℂ) *
    Complex.exp (-z * ((p.2 + 1 : ℕ) : ℂ) * (Classes.length (actualFunnelGroup s) p.1 : ℂ)) /
    (1 - Complex.exp (-(((p.2 + 1 : ℕ) : ℂ) * (Classes.length (actualFunnelGroup s) p.1 : ℂ)))))

lemma repetition_term_norm (s : Waist) (z : ℂ) (p : EulerIndex s) :
    ‖repetitionTerm s z p‖ = actualDirichletTerm z.re s p := by
  unfold repetitionTerm
  rw [norm_mul, norm_ofNat, WaistLog.source_term_norm _ (Classes.length_pos _ p.1)]
  unfold actualDirichletTerm positiveRepetitionTerm
  ring

lemma repetition_absolutely_convergent (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    Summable (fun p => ‖repetitionTerm s z p‖) := by
  obtain ⟨C, _hC, hb⟩ := actual_dirichlet_compact_log_bound s.val z.re s.property hz
  simp_rw [repetition_term_norm]
  exact (hb s le_rfl).1

lemma primitive_row_reindex (s : Waist) (z : ℂ) (hz : 1 < z.re)
    (p : Classes.Primitive (actualFunnelGroup s)) :
    2 * (∑' j : ℕ, logDeriv (baseFactor s (p, j)) z) =
      ∑' n : ℕ, repetitionTerm s z (p, n) := by
  let x := Classes.length (actualFunnelGroup s) p
  have hx : 0 < x := Classes.length_pos _ p
  have hz0 : z ∈ rightHalfPlane 0 := by change 0 < z.re; linarith
  calc
    _ = logDeriv (waistFactor x) z := by
      rw [waist_logDeriv_eq_tsum x hx z hz0]
      congr 1
      apply tsum_congr
      intro j
      exact waist_base_factor_logDeriv x j z
    _ = waistLogSeries x z := waist_logDeriv_eq_source_series x hx z hz0
    _ = _ := by
      unfold waistLogSeries
      rw [← tsum_mul_left]
      rfl

/-- The actual squared unoriented Euler product has the ORIGINAL all-nu
geometric logarithmic derivative; all pair sums are genuinely summable. -/
theorem actual_euler_logDeriv_eq_repetitions (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    logDeriv (actualEulerProduct s) z = ∑' p : EulerIndex s, repetitionTerm s z p := by
  rw [actual_euler_logDeriv_eq_pair_sum s z hz,
    (base_logDeriv_summable s z hz).tsum_prod, ← tsum_mul_left]
  rw [((repetition_absolutely_convergent s z hz).of_norm).tsum_prod]
  exact tsum_congr (fun p => primitive_row_reindex s z hz p)

lemma oriented_term_eq_half (s : Waist) (z : ℂ)
    (p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ) :
    actualComplexDirichletTerm z s p =
      repetitionTerm s z (WP.Geometry.ActualOrientedPrimitive.forget (actualFunnelGroup s) p.1, p.2) / 2 := by
  unfold actualComplexDirichletTerm repetitionTerm
  dsimp only [WP.Geometry.ActualOrientedPrimitive.length]
  ring

/-- The true ORIENTED primitive convention restores the factor2 in the
squared unoriented Euler product, retaining every positive repetition. -/
theorem actual_euler_logDeriv_eq_dirichlet (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    logDeriv (actualEulerProduct s) z = actualDirichletSeries s z := by
  let : IsCancelSMul (actualFunnelGroup s) ℍ :=
    FunnelPingPongProof.twoParabolicSLGroup_free _
      (FunnelPingPongProof.source_waist_parameter_gt_two s.val s.property)
  rw [actual_euler_logDeriv_eq_repetitions s z hz]
  unfold actualDirichletSeries
  simp_rw [oriented_term_eq_half]
  exact (WP.Geometry.ActualOrientedPrimitive.tsum_half_forget_eq (actualFunnelGroup s)
    (repetitionTerm s z) (repetition_absolutely_convergent s z hz)).symm

end WP.V5.Spectral.EulerDerivative
