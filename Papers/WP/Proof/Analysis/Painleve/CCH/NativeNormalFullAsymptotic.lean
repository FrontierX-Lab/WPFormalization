import Papers.WP.Proof.Analysis.Painleve.CCH.NativeNormalRemainder

/-! The exact original normal lift of every original NativeSmall solution has
its unique normalized formal normal expansion on each closed right cone,
with all derivatives. No classification or parameter limit is asserted. -/
noncomputable section
namespace WP.Analysis.PainleveNativeNormalAsymptotic
open WP.External.PainleveAnalytic PainleveNativeParameter PainleveNativeAsymptotic

lemma nativeNormalLift_cone_analytic (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h)
    (i : Fin 2) : ConeAnalytic (fun z => nativeNormalLift h z i) := by
  intro c hc hc1
  obtain ⟨R,hR,ha⟩ := nativeSmall_cone_analytic s h hn c hc hc1
  refine ⟨max R 1,lt_max_of_lt_left hR,?_⟩
  intro z hz hcone
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz1)
  have hq : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz1
  have hd : (16 : ℂ) + (z⁻¹)^2 ≠ 0 := by
    apply norm_pos_iff.mp
    have := piNormal_denominator_norm_lower z⁻¹ hq
    linarith
  exact analyticAt_pi_iff.mp
    (nativeNormalLift_analyticAt h z hz0 hd (ha z ((le_max_left _ _).trans hz) hcone)) i

lemma normalPolynomial_cone_analytic (N : ℕ) (i : Fin 2) :
    ConeAnalytic (fun z => normalPolynomial N z i) := by
  intro c _hc _hc1
  refine ⟨1,zero_lt_one,?_⟩
  intro z hz _hcone
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  unfold normalPolynomial
  apply Finset.analyticAt_fun_sum
  intro n _hn
  exact analyticAt_const.div (analyticAt_id.pow n) (pow_ne_zero n hz0)

/-- The same actual lift, with coefficients proved to satisfy the original
normal ODE and the original normalization, for every original NativeSmall. -/
theorem nativeSmall_normal_full_cone_asymptotic (s : Side) (h : ℂ → ℂ)
    (hn : NativeSmall s h) (N : ℕ) (i : Fin 2) :
    ConeDecay (N + 1) (fun z => nativeNormalLift h z i - normalPolynomial N z i) := by
  convert (normalLift_polynomial_error s h hn N i).add (normalJet_taylor_error N i) using 1
  funext z
  ring

theorem nativeSmall_normal_full_cone_derivative_asymptotic (s : Side) (h : ℂ → ℂ)
    (hn : NativeSmall s h) (N j : ℕ) (i : Fin 2) :
    ConeDecay (N + 1 + j)
      (iteratedDeriv j (fun z => nativeNormalLift h z i - normalPolynomial N z i)) :=
  (nativeSmall_normal_full_cone_asymptotic s h hn N i).iteratedDeriv
    ((nativeNormalLift_cone_analytic s h hn i).sub (normalPolynomial_cone_analytic N i)) j

/-- The full closed angular cone, with a single C and R for both original
normal components, and every fixed Taylor and differentiation order. -/
theorem nativeSmall_normal_full_derivative_asymptotic (s : Side) (h : ℂ → ℂ)
    (hn : NativeSmall s h) (N j : ℕ) (ε : ℝ) (hε : 0 < ε) (hεpi : ε < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t → |φ| ≤ Real.pi / 2 - ε →
      ∀ i : Fin 2,
        ‖iteratedDeriv j (fun z => nativeNormalLift h z i - normalPolynomial N z i)
          (ray φ t)‖ ≤ C * Real.rpow t (-((N + 1 + j : ℕ) : ℝ)) := by
  obtain ⟨C,R,hC,hR,hb⟩ :=
    (nativeSmall_normal_full_cone_derivative_asymptotic s h hn N j 0).right_sector ε hε hεpi
  obtain ⟨D,S,hD,hS,hd⟩ :=
    (nativeSmall_normal_full_cone_derivative_asymptotic s h hn N j 1).right_sector ε hε hεpi
  refine ⟨C + D,max R S,by positivity,lt_max_of_lt_left hR,?_⟩
  intro t φ ht hφ i
  have hnonneg : 0 ≤ Real.rpow t (-((N + 1 + j : ℕ) : ℝ)) :=
    Real.rpow_nonneg (hR.le.trans ((le_max_left _ _).trans ht)) _
  fin_cases i
  · exact (hb t φ ((le_max_left _ _).trans ht) hφ).trans
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + D) hnonneg)
  · exact (hd t φ ((le_max_right _ _).trans ht) hφ).trans
      (mul_le_mul_of_nonneg_right (by linarith : D ≤ C + D) hnonneg)

/-- Literal coefficients, with no replacement of the actual original lift. -/
theorem nativeSmall_normal_full_original_derivative_asymptotic (s : Side) (h : ℂ → ℂ)
    (hn : NativeSmall s h) (N j : ℕ) (ε : ℝ) (hε : 0 < ε) (hεpi : ε < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t → |φ| ≤ Real.pi / 2 - ε →
      ∀ i : Fin 2,
        ‖iteratedDeriv j (fun z => nativeNormalLift h z i -
          ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n (borelNormalFormal i) / z ^ n)
          (ray φ t)‖ ≤ C * Real.rpow t (-((N + 1 + j : ℕ) : ℝ)) :=
  nativeSmall_normal_full_derivative_asymptotic s h hn N j ε hε hεpi

end WP.Analysis.PainleveNativeNormalAsymptotic
