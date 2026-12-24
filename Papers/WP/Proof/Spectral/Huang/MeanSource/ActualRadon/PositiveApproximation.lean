import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Approximation
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.DetectorCount

/-! Positive polynomial approximants and their geometric trace on the original source. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.AmbientSpectral CriticalMeanProof DetectorProof HuangContinuous
open Set Filter MeasureTheory Polynomial
open scoped _root_.Topology CStarAlgebra InnerProductSpace

theorem exists_nonnegative_smooth_polynomial_approximation (b : HuangBump) (m : ℕ)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (hPos : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ ξ x) :
    ∃ a : SmoothPolynomialApproximation b m ξ,
      ∀ Q x, x ∈ Icc 0 (huangMultiplierA b) → 0 ≤ (Polynomial.X * a.polynomial Q).eval x := by
  obtain ⟨a⟩ := ActualMeanCorrection.actual_smooth_polynomial_approximation b m ξ hξ
  obtain ⟨R₀, _, hR₀⟩ := a.rapid 0
  let K := max R₀ (a.error 0)
  have hK : 0 ≤ K := (a.error_nonneg 0).trans (le_max_right _ _)
  have hErr (Q : ℕ) : a.error Q ≤ K := by
    cases Q with
    | zero => exact le_max_right _ _
    | succ Q =>
      have hh : a.error (Q+1) ≤ R₀ := by
        simpa only [pow_zero, div_one] using hR₀ (Q+1) (by omega)
      exact hh.trans (le_max_left _ _)
  obtain ⟨D, _, hD⟩ := a.rapid 1
  have htErr : Tendsto a.error atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall a.error_nonneg) _ (tendsto_const_div_atTop_nhds_zero_nat D)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with Q hQ
    simpa only [pow_one] using hD Q hQ
  refine ⟨{
    polynomial := fun Q => a.polynomial Q + C (a.error Q)
    error := fun Q => 2 * a.error Q
    jetError := fun Q => a.jetError Q + a.error Q
    normBound := a.normBound + K
    normBound_nonneg := add_nonneg a.normBound_nonneg hK
    degree := ?_
    norm := ?_
    error_nonneg := fun Q => mul_nonneg (by norm_num) (a.error_nonneg Q)
    sup_error := ?_
    jet_error := ?_
    jet_tendsto := by simpa only [add_zero] using a.jet_tendsto.add htErr
    rapid := ?_
  }, ?_⟩
  · intro Q hQ
    rw [mul_add]
    apply (natDegree_add_le _ _).trans
    exact max_le (a.degree Q hQ) (natDegree_mul_le.trans (by simpa only [natDegree_X,natDegree_C,add_zero]))
  · intro Q
    refine ⟨add_nonneg a.normBound_nonneg hK, fun x hx => ?_⟩
    rw [eval_add,eval_C]
    exact (abs_add_le _ _).trans (add_le_add ((a.norm Q).2 x hx)
      (by rw [abs_of_nonneg (a.error_nonneg Q)]; exact hErr Q))
  · intro Q x hx
    rw [eval_add,eval_C,add_sub_right_comm]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (a.error_nonneg Q),two_mul]
      exact add_le_add (a.sup_error Q x hx) le_rfl)
  · intro Q
    refine ⟨add_nonneg (a.jet_error Q).1 (a.error_nonneg Q), ?_⟩
    intro j hj x hx
    have he : (fun x : ℝ => (a.polynomial Q + C (a.error Q)).eval x - ξ x) =
        fun x => a.error Q + ((a.polynomial Q).eval x - ξ x) := by
      funext y
      rw [eval_add,eval_C]
      ring
    rw [he]
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero]
      exact (abs_add_le _ _).trans (by
        rw [abs_of_nonneg (a.error_nonneg Q),add_comm]
        simpa only [iteratedDeriv_zero] using add_le_add_left ((a.jet_error Q).2 0 hj x hx) (a.error Q))
    | succ j =>
      rw [iteratedDeriv_const_add (by omega) (a.error Q)]
      exact ((a.jet_error Q).2 (j+1) hj x hx).trans (le_add_of_nonneg_right (a.error_nonneg Q))
  · intro k
    obtain ⟨R,hR,hr⟩ := a.rapid k
    refine ⟨2*R,by linarith,fun Q hQ => ?_⟩
    exact (mul_le_mul_of_nonneg_left (hr Q hQ) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · intro Q x hx
    change 0 ≤ (Polynomial.X * (a.polynomial Q + C (a.error Q))).eval x
    rw [eval_mul,eval_X,eval_add,eval_C]
    exact mul_nonneg hx.1 (by
      have hLower := (abs_le.mp (a.sup_error Q x hx)).1
      linarith [hPos x hx])

theorem actual_removed_trace_nonnegative_of_polynomial {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (g n Q : ℕ) (hs : WP.Stable g n) (hn : 1 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (b : HuangBump) (p : Polynomial ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hp : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X*p).eval x) :
    0 ≤ actualRemovedTrace A B W g n hs X b Q p L := by
  obtain ⟨_,basis,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (A.ambient.model g n X).surface.area)
  have hFull := actualHuangPolynomial_hasSum_full_diagonal A.ambient B W g n hs X hn b p L Q hL hp basis
  let Y := truncationHeight L Q
  let hY := truncationHeight_ge_one L Q hL
  let T := actualHuangPolynomial A.ambient B W g n hs X hn b p
  let χ := actualTruncationCutoff A.ambient B W g n hs X Y hY
  let c := sourceNormalizedConstant A.ambient g n X
  let Z := 1-InnerProductSpace.rankOne ℂ c c
  obtain ⟨U,hU,hSquare,_⟩ := actual_huang_polynomial_sqrt A.ambient B W g n hs X hn b p hp
  have hSelf : IsSelfAdjoint T := by
    change IsSelfAdjoint (actualHuangPolynomial A.ambient B W g n hs X hn b p)
    rw [← hSquare]
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    change (U.comp U).adjoint = U.comp U
    rw [ContinuousLinearMap.adjoint_comp,hU.adjoint_eq]
  have hχ := actualTruncationCutoff_selfAdjoint A.ambient B W g n hs X Y hY
  have hRemoved := actual_huang_removed_polynomial_diagonal A.ambient B W g n hs X hn b L Q
    p hL hY basis hFull
  have hSum := Complex.hasSum_re hRemoved
  simp only [Complex.ofReal_re] at hSum
  change 0 ≤ WP.V5.AmbientSpectral.actualRemovedTrace A.ambient B W g n hs X b Q p L
  rw [← hSum.tsum_eq]
  apply tsum_nonneg
  intro i
  change 0 ≤ (inner ℂ (basis i) (χ (T (Z (χ (basis i)))))).re
  have hc := sourceNormalizedConstant_norm A.ambient B g n X hs
  have hComp := selfAdjoint_inner_constant_complement T hSelf c (χ (basis i)) hc
    (((Polynomial.X*p).eval (huangMultiplierA b) : ℝ) : ℂ)
    (actualHuangPolynomial_constant A.ambient B W g n hs X hn b p)
  rw [← ContinuousLinearMap.adjoint_inner_left χ,hχ.adjoint_eq,hComp]
  change 0 ≤ (inner ℂ (Z (χ (basis i)))
    (actualHuangPolynomial A.ambient B W g n hs X hn b p (Z (χ (basis i))))).re
  rw [← hSquare]
  change 0 ≤ (inner ℂ (Z (χ (basis i))) (U (U (Z (χ (basis i)))))).re
  rw [← ContinuousLinearMap.adjoint_inner_left U,hU.adjoint_eq]
  exact inner_self_nonneg (𝕜 := ℂ)

end WP.V5.Spectral.NormalSourceMean
