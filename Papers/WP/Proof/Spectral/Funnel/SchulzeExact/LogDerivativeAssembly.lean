import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.JointPrimitive
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Targets
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Build the normalized zeta and its nonvanishing small-spectrum
regularizer by integrating the regular part of the logarithmic derivative. -/

noncomputable section
namespace WP.V5.Spectral.SchulzeExact
open Set WP.V5.Spectral.ModelZeta
open scoped _root_.Topology NNReal MatrixGroups UpperHalfPlane

private def rightDomain (c : ℝ) : Set (ℝ≥0 × ℂ) := {p | p.2 ∈ rightHalfPlane c}

private theorem rightHalfPlane_mono {a b : ℝ} (h : a ≤ b) :
    rightHalfPlane b ⊆ rightHalfPlane a := fun _ hz => h.trans_lt hz

/-- Fix the value at two and solve the scalar logarithmic derivative
equation on the full half-plane, with joint continuity in the parameter. -/
theorem exists_joint_log_derivative_extension (L f : ℝ≥0 → ℂ → ℂ)
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) (rightHalfPlane (1 / 2)))
    (hLjoint : ContinuousOn (fun p : ℝ≥0 × ℂ => L p.1 p.2) (rightDomain (1 / 2)))
    (hAnchor : Continuous (fun s => f s 2)) (hAnchorNZ : ∀ s, f s 2 ≠ 0)
    (hf : ∀ s z, z ∈ rightHalfPlane 1 → HasDerivAt (f s) (L s z * f s z) z) :
    ∃ R : ℝ≥0 → ℂ → ℂ,
      ContinuousOn (fun p : ℝ≥0 × ℂ => R p.1 p.2) (rightDomain (1 / 2)) ∧
      (∀ s, AnalyticOnNhd ℂ (R s) (rightHalfPlane (1 / 2))) ∧
      (∀ s z, R s z ≠ 0) ∧
      (∀ s, EqOn (R s) (f s) (rightHalfPlane 1)) := by
  let A := segmentPrimitive 2 L
  let R (s : ℝ≥0) (z : ℂ) := f s 2 * Complex.exp (A s z)
  have hTwo : (2 : ℂ) ∈ rightHalfPlane 1 := by change (1 : ℝ) < 2; norm_num
  have hTwo' := rightHalfPlane_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) hTwo
  have hA (s : ℝ≥0) (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2)) :
      HasDerivAt (A s) (L s z) z :=
    segmentPrimitive_hasDerivAt (1 / 2) 2 hTwo' L s (hL s).differentiableOn hz
  refine ⟨R, (hAnchor.comp continuous_fst).continuousOn.mul
    (Complex.continuous_exp.comp_continuousOn
      (segmentPrimitive_joint_continuous (1 / 2) 2 hTwo' L hLjoint)), ?_, ?_, ?_⟩
  · intro s
    have hAd : DifferentiableOn ℂ (A s) (rightHalfPlane (1 / 2)) :=
      fun z hz => (hA s z hz).differentiableAt.differentiableWithinAt
    exact ((Complex.differentiable_exp.comp_differentiableOn hAd).const_mul _).analyticOnNhd
      (rightHalfPlane_isOpen _)
  · exact fun s z => mul_ne_zero (hAnchorNZ s) (Complex.exp_ne_zero _)
  · intro s
    let Q (z : ℂ) := f s z * Complex.exp (-A s z)
    have hQ (z : ℂ) (hz : z ∈ rightHalfPlane 1) : HasDerivAt Q 0 z := by
      have hAz := hA s z (rightHalfPlane_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) hz)
      have he := (Complex.hasDerivAt_exp (-A s z)).comp z hAz.neg
      have hD := (hf s z hz).mul he
      change HasDerivAt Q (L s z * f s z * Complex.exp (-A s z)
        + f s z * (Complex.exp (-A s z) * -L s z)) z at hD
      convert hD using 1
      ring
    obtain ⟨k,hk⟩ := (rightHalfPlane_isOpen 1).exists_is_const_of_deriv_eq_zero
      (convex_halfSpace_re_gt 1).isPreconnected
      (fun z hz => (hQ z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hQ z hz).deriv)
    have hK : f s 2 = k := by
      simpa only [Q,A,segmentPrimitive_self,neg_zero,Complex.exp_zero,mul_one] using hk 2 hTwo
    intro z hz
    have hEq : f s z * Complex.exp (-A s z) = f s 2 := (hk z hz).trans hK.symm
    calc
      R s z = (f s z * Complex.exp (-A s z)) * Complex.exp (A s z) := by rw [hEq]
      _ = f s z := by rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

private theorem sourceEdgeFactor_analytic (s : ℝ≥0) :
    AnalyticOnNhd ℂ (sourceEdgeFactor s) (rightHalfPlane (1 / 2)) := by
  by_cases hs : s = 0
  · rw [show sourceEdgeFactor s = fun _ => (1 : ℂ) from funext fun z => by
      simp only [sourceEdgeFactor,hs,ite_true]]
    exact analyticOnNhd_const
  have hp : 0 < (s : ℝ) := lt_of_le_of_ne s.property (fun h => hs (Subtype.ext h.symm))
  rw [show sourceEdgeFactor s = waistFactor s.val from funext fun z => by
    simp [sourceEdgeFactor,hs]]
  exact (((waist_factor_differentiableOn (s : ℝ) hp).mono
      (rightHalfPlane_mono (by norm_num : (0 : ℝ) ≤ 1 / 2))).analyticOnNhd
        (rightHalfPlane_isOpen _))

private theorem sourceEdgeFactor_nonzero (s : ℝ≥0) {z : ℂ}
    (hz : z ∈ rightHalfPlane (1 / 2)) : sourceEdgeFactor s z ≠ 0 := by
  by_cases hs : s = 0
  · simp [sourceEdgeFactor,hs]
  have hp : 0 < (s : ℝ) := lt_of_le_of_ne s.property (fun h => hs (Subtype.ext h.symm))
  simpa only [sourceEdgeFactor,hs,ite_false] using waist_factor_ne_zero _ hp z
    (rightHalfPlane_mono (by norm_num : (0 : ℝ) ≤ 1 / 2) hz)

private theorem norm_bounds_on_compact (R : ℝ≥0 → ℂ → ℂ)
    (hR : ContinuousOn (fun p : ℝ≥0 × ℂ => R p.1 p.2) (rightDomain (1 / 2)))
    (hNZ : ∀ s z, R s z ≠ 0)
    (S : ℝ) (hS : 0 < S) (K : Set ℂ) (hK : IsCompact K)
    (hKsub : K ⊆ rightHalfPlane (1 / 2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℝ≥0, (s : ℝ) ≤ S → ∀ z ∈ K,
      c ≤ ‖R s z‖ ∧ ‖R s z‖ ≤ C := by
  by_cases hn : K.Nonempty
  · let W := Metric.closedBall (0 : ℝ≥0) S ×ˢ K
    have hWC : IsCompact W := (isCompact_closedBall _ _).prod hK
    have hWN : W.Nonempty := ⟨(0,hn.choose),
      ⟨Metric.mem_closedBall_self hS.le,hn.choose_spec⟩⟩
    have hWsub : W ⊆ rightDomain (1 / 2) := fun _ h => hKsub h.2
    obtain ⟨lo,_,hlo⟩ := hWC.exists_isMinOn hWN (hR.norm.mono hWsub)
    obtain ⟨hi,_,hhi⟩ := hWC.exists_isMaxOn hWN (hR.norm.mono hWsub)
    refine ⟨‖R lo.1 lo.2‖,‖R hi.1 hi.2‖,norm_pos_iff.mpr (hNZ _ _),
      norm_pos_iff.mpr (hNZ _ _), ?_⟩
    intro s hs z hz
    have hBall : s ∈ Metric.closedBall (0 : ℝ≥0) S := by
      rw [Metric.mem_closedBall,NNReal.dist_eq,NNReal.coe_zero,sub_zero]
      exact (abs_le.mpr ⟨by linarith only [hS,s.property],hs⟩ : |(s : ℝ)| ≤ S)
    have hm : (s,z) ∈ W := ⟨hBall,hz⟩
    exact ⟨hlo hm,hhi hm⟩
  · refine ⟨1,1,one_pos,one_pos,?_⟩
    exact fun _ _ z hz => (hn ⟨z,hz⟩).elim

/-- Integration of the regularized trace data produces both exact Schulze
targets. The small polynomial is built from the original operator. -/
theorem schulze_targets_of_regularized_log_derivative
    (F : NormalSourceFamily) (L : ℝ≥0 → ℂ → ℂ)
    (hFinite : fullSmallSpectrumFinite F)
    (hP : ∀ s, AnalyticOnNhd ℂ (fullSmallSpectralPolynomial F s) (rightHalfPlane (1 / 2)))
    (hPjoint : ContinuousOn (fun p : ℝ≥0 × ℂ => fullSmallSpectralPolynomial F p.1 p.2)
      (rightDomain (1 / 2)))
    (hPNZ : ∀ s z, z ∈ rightHalfPlane 1 → fullSmallSpectralPolynomial F s z ≠ 0)
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) (rightHalfPlane (1 / 2)))
    (hLjoint : ContinuousOn (fun p : ℝ≥0 × ℂ => L p.1 p.2) (rightDomain (1 / 2)))
    (hAnchor : Continuous (fun s => actualEulerProduct s 2 /
      (sourceEdgeFactor s 2 * fullSmallSpectralPolynomial F s 2)))
    (hAnchorNZ : ∀ s, actualEulerProduct s 2 ≠ 0)
    (hDeriv : ∀ s z, z ∈ rightHalfPlane 1 →
      HasDerivAt (fun w => actualEulerProduct s w /
        (sourceEdgeFactor s w * fullSmallSpectralPolynomial F s w))
        (L s z * (actualEulerProduct s z /
          (sourceEdgeFactor s z * fullSmallSpectralPolynomial F s z))) z) :
    JointNormalizedContinuityTarget ∧ FullSmallRegularizationTarget F := by
  let P := fullSmallSpectralPolynomial F
  let f (s : ℝ≥0) (z : ℂ) := actualEulerProduct s z / (sourceEdgeFactor s z * P s z)
  have hTwo : (2 : ℂ) ∈ rightHalfPlane 1 := by change (1 : ℝ) < 2; norm_num
  have hTwo' := rightHalfPlane_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) hTwo
  have hAnchorNZ' (s : ℝ≥0) : f s 2 ≠ 0 :=
    div_ne_zero (hAnchorNZ s) (mul_ne_zero (sourceEdgeFactor_nonzero s hTwo') (hPNZ s 2 hTwo))
  obtain ⟨R,hRjoint,hR,hRNZ,hEq⟩ :=
    exists_joint_log_derivative_extension L f hL hLjoint hAnchor hAnchorNZ' hDeriv
  let Z (s : ℝ≥0) (z : ℂ) := sourceEdgeFactor s z * P s z * R s z
  have hZ : ActualContinuation Z := by
    intro s
    refine ⟨((sourceEdgeFactor_analytic s).mul (hP s)).mul (hR s),?_⟩
    intro z hz
    have hz' := rightHalfPlane_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) hz
    have hn := mul_ne_zero (sourceEdgeFactor_nonzero s hz') (hPNZ s z hz)
    change (sourceEdgeFactor s z * P s z) * R s z = _
    rw [hEq s hz]
    exact mul_div_cancel₀ _ hn
  constructor
  · refine ⟨Z,hZ,?_⟩
    apply (hPjoint.mul hRjoint).congr
    intro p hp
    have hD := sourceEdgeFactor_nonzero p.1 (show p.2 ∈ rightHalfPlane (1 / 2) from hp)
    change Z p.1 p.2 / sourceEdgeFactor p.1 p.2 = P p.1 p.2 * R p.1 p.2
    dsimp only [Z]
    rw [mul_assoc,mul_comm (sourceEdgeFactor p.1 p.2),mul_div_cancel_right₀ _ hD]
  · intro Z' hZ'
    have hZZ (s : ℝ≥0) : EqOn (Z' s) (Z s) (rightHalfPlane (1 / 2)) := by
      apply (hZ' s).1.eqOn_of_preconnected_of_eventuallyEq (hZ s).1
        (convex_halfSpace_re_gt (1 / 2)).isPreconnected hTwo'
      filter_upwards [(rightHalfPlane_isOpen 1).mem_nhds hTwo] with w hw
      exact ((hZ' s).2 w hw).trans ((hZ s).2 w hw).symm
    exact ⟨hFinite,R,fun s => ⟨hR s, fun z hz => ⟨hRNZ s z,hZZ s hz⟩⟩,
      norm_bounds_on_compact R hRjoint hRNZ⟩

end WP.V5.Spectral.SchulzeExact
