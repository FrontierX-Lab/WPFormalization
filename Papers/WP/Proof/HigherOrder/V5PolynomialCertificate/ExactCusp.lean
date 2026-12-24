import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.ExactDescent

/-! The cusp moment is spent before the coefficient shift is normalized.
This retains the source C1 exactly rather than absorbing an extra exp(6). -/
set_option maxHeartbeats 3000000
noncomputable section
namespace WP.V5.PolynomialCertificate
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining
open PowerSeries

theorem cusp_shift_coefficient_fine_bound (M j p : ℕ) (hM : 1 ≤ M)
    (hj : 1 ≤ j) (_hp : 1 ≤ p) (profiles : List ℕ → ComplexCanonical.Series)
    (e : WP.HigherOrder.Series) (he : ∀ i, 0 ≤ PowerSeries.coeff i e)
    (hprofile : ∀ i ≤ j, ∀ d : List ℕ, 1 ≤ d.length →
      ‖PowerSeries.coeff i (profiles d)‖ ≤
        profileOrderWeight (M : ℝ) i d^(2*i)*PowerSeries.coeff i e) (l : ℕ) :
    ‖PowerSeries.coeff j (ComplexCanonical.complexityShift (-1)
        (profiles ((l+1)::List.replicate p 0)))‖ ≤
    ∑ i ∈ Finset.range (j+1),
      ((scalarOrderWeight (M : ℝ) j p+((l+1 : ℕ) : ℝ)+1)^(2*i)*PowerSeries.coeff i e)*
        (scalarOrderWeight (M : ℝ) j p^(2*(j-i))/((j-i).factorial : ℝ)) := by
  let S := scalarOrderWeight (M : ℝ) j p
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hSj : (j : ℝ) ≤ S := by
    dsimp [S, scalarOrderWeight]
    nlinarith [mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg (α:=ℝ) j)]
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hSj
  rw [ComplexCanonical.complexityShift, ComplexCanonical.shiftVariable,
    complex_shift_coeff_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hij : i ≤ j := by have := Finset.mem_range.mp hi; omega
  have hweight : profileOrderWeight (M : ℝ) i ((l+1)::List.replicate p 0) ≤
      S+((l+1 : ℕ) : ℝ)+1 := by
    simp only [profileOrderWeight, List.sum_cons, List.sum_replicate, nsmul_zero,
      add_zero, List.length_cons, List.length_replicate, Nat.cast_add, Nat.cast_one]
    dsimp only [S, scalarOrderWeight]
    nlinarith [mul_le_mul_of_nonneg_left
      (show (i : ℝ) ≤ j by exact_mod_cast hij) hM0]
  have hprof := (hprofile i hij ((l+1)::List.replicate p 0) (by simp)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by unfold profileOrderWeight; positivity) hweight _) (he i))
  rw [norm_mul]
  exact mul_le_mul hprof
    (complex_inverse_linear_pow_coeff_normalized (-1) S i (j-i) j (by omega)
      (by norm_num; exact_mod_cast hj) hSj) (norm_nonneg _)
    (mul_nonneg (by positivity) (he i))

theorem cuspSeries_exact_moment_bound (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
    (C1 : ℝ) (_hC1 : 0 ≤ C1) (hmom : PolynomialMomentControl Ω M C1)
    (z : ℂ) (hz : z ∈ Ω) (j p : ℕ) (hj : 1 ≤ j) (hp : 1 ≤ p)
    (profiles : List ℕ → ComplexCanonical.Series) (e : WP.HigherOrder.Series)
    (he : ∀ i, 0 ≤ PowerSeries.coeff i e)
    (hprofile : ∀ i ≤ j, ∀ d : List ℕ, 1 ≤ d.length →
      ‖PowerSeries.coeff i (profiles d)‖ ≤
        profileOrderWeight (M : ℝ) i d^(2*i)*PowerSeries.coeff i e) :
    ‖PowerSeries.coeff j (ComplexCanonical.cuspSeries kernelReferenceRoot z profiles p)‖ ≤
      ‖(ComplexCanonical.kernelA kernelReferenceRoot z)⁻¹‖ * C1 *
        scalarOrderWeight (M : ℝ) j p^(2*j) * PowerSeries.coeff j ((PowerSeries.exp ℝ)*e) := by
  let S := scalarOrderWeight (M : ℝ) j p
  let f : ℕ → ℝ := fun l =>
    ‖WP.Analysis.complexDilatonCoefficient kernelReferenceRoot (l+1) z‖
  let a : ℕ → ℝ := fun i => PowerSeries.coeff i e*S^(2*(j-i))/((j-i).factorial : ℝ)
  let g : ℕ → ℕ → ℝ := fun l i => f l*(S+((l+1 : ℕ) : ℝ)+1)^(2*i)*a i
  let v : ℕ → ℂ := fun l => ComplexCanonical.bCoeff kernelReferenceRoot z (l+1)*
    PowerSeries.coeff j (ComplexCanonical.complexityShift (-1)
      (profiles ((l+1)::List.replicate p 0)))
  have hS : 1 ≤ S := by
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    dsimp only [S, scalarOrderWeight]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) j)]
  have hMj : (M : ℝ)*j ≤ S := by
    dsimp [S, scalarOrderWeight]
    linarith [Nat.cast_nonneg (α:=ℝ) p]
  have ha (i : ℕ) : 0 ≤ a i := by
    dsimp [a]
    exact div_nonneg (mul_nonneg (he i) (pow_nonneg (by linarith) _)) (by positivity)
  have hm (i : ℕ) (hi : i ∈ Finset.range (j+1)) :=
    hmom z hz j (2*i) (by have := Finset.mem_range.mp hi; omega) S hS hMj
  have hsum (i : ℕ) (hi : i ∈ Finset.range (j+1)) : Summable (fun l => g l i) :=
    (hm i hi).2.1.mul_right (a i)
  have hs : Summable (fun l => ∑ i ∈ Finset.range (j+1), g l i) :=
    summable_sum hsum
  have hpoint (l : ℕ) : ‖v l‖ ≤ ∑ i ∈ Finset.range (j+1), g l i := by
    dsimp only [v]
    rw [norm_mul]
    have hh := mul_le_mul_of_nonneg_left
      (cusp_shift_coefficient_fine_bound M j p hM hj hp profiles e he hprofile l)
      (norm_nonneg (ComplexCanonical.bCoeff kernelReferenceRoot z (l+1)))
    apply hh.trans_eq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [g, f, a, S, ComplexCanonical.bCoeff]
    ring
  have hnorm : Summable (fun l => ‖v l‖) :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) hpoint hs
  have hbound : ‖∑' l, v l‖ ≤ C1*S^(2*j)*PowerSeries.coeff j ((PowerSeries.exp ℝ)*e) := by
    calc
      _ ≤ ∑' l, ‖v l‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' l, ∑ i ∈ Finset.range (j+1), g l i := hnorm.tsum_le_tsum hpoint hs
      _ = ∑ i ∈ Finset.range (j+1), ∑' l, g l i := Summable.tsum_finsetSum hsum
      _ ≤ ∑ i ∈ Finset.range (j+1), C1*S^(2*i)*a i := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp only [g]
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (hm i hi).2.2.2 (ha i)
      _ = _ := by
        have hmk : PowerSeries.mk (fun i => PowerSeries.coeff i e) = e := by ext i; simp
        have hconv := exp_series_convolution_coeff (fun i => PowerSeries.coeff i e) j
        rw [hmk] at hconv
        rw [hconv, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hij : i ≤ j := by have := Finset.mem_range.mp hi; omega
        dsimp only [a]
        have hpow : S^(2*i)*S^(2*(j-i)) = S^(2*j) := by rw [← pow_add]; congr 1; omega
        calc
          _ = C1*(S^(2*i)*S^(2*(j-i)))*PowerSeries.coeff i e/((j-i).factorial : ℝ) := by ring
          _ = _ := by rw [hpow]; ring
  simp only [ComplexCanonical.cuspSeries, PowerSeries.coeff_C_mul,
    ComplexCanonical.coefficientSum, PowerSeries.coeff_mk, norm_mul]
  calc
    _ ≤ ‖(ComplexCanonical.kernelA kernelReferenceRoot z)⁻¹‖ *
        (C1*S^(2*j)*PowerSeries.coeff j ((PowerSeries.exp ℝ)*e)) :=
      mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = _ := by dsimp [S]; ring

theorem kernelNormInf_le_norm (Ω : Set ℂ) (z : ℂ) (hz : z ∈ Ω) :
    kernelNormInf Ω ≤ ‖ComplexCanonical.kernelA kernelReferenceRoot z‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact norm_nonneg _
  · exact ⟨z, hz, rfl⟩

theorem kernel_inverse_norm_le (Ω : Set ℂ) (hinf : 0 < kernelNormInf Ω)
    (z : ℂ) (hz : z ∈ Ω) :
    ‖(ComplexCanonical.kernelA kernelReferenceRoot z)⁻¹‖ ≤ (kernelNormInf Ω)⁻¹ := by
  have hle := kernelNormInf_le_norm Ω z hz
  rw [norm_inv]
  exact (inv_le_inv₀ (hinf.trans_le hle) hinf).mpr hle

theorem actual_cusp_coefficient_step (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (j p : ℕ) :
    ComplexCanonical.cuspCoefficient P R z p (j+1) = PowerSeries.coeff (j+1)
      (ComplexCanonical.cuspSeries R z
        (fun d => (ComplexCanonical.hierarchyJet P R z (j+1)).profile d) p) := by
  simp [ComplexCanonical.cuspCoefficient, ComplexCanonical.hierarchyJet,
    ComplexCanonical.nextJet, ComplexCanonical.setCoeff]

/-- The second literal FE-maj-C inequality for the actual suprema, with
the fixed source b2 = C1 / inf |A|, with no extra numerical factor. -/
theorem actual_cusp_inequality (P : PsiTheory) (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
    (C1 : ℝ) (hC1 : 0 ≤ C1) (hmom : PolynomialMomentControl Ω M C1)
    (hinf : 0 < kernelNormInf Ω)
    (a : FourSeries) (ha : RepresentsCoefficientSup P Ω M a) :
    ∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j (a .cusp) ≤ PowerSeries.coeff j
      (PowerSeries.C (C1/kernelNormInf Ω)*formalExp 1*a .profile) := by
  have he : ∀ i, 0 ≤ PowerSeries.coeff i (a .profile) := fun i => (ha .profile i).2.1
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hE := coeff_mul_nonneg exp_coeff_nonneg he (k+1)
  have hbound (p : ℕ) (hp : 1 ≤ p) (z : ℂ) (hz : z ∈ Ω) :
      ‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p (k+1)‖ /
        scalarOrderWeight (M : ℝ) (k+1) p^(2*(k+1)) ≤
      C1/kernelNormInf Ω*PowerSeries.coeff (k+1) ((PowerSeries.exp ℝ)*a .profile) := by
    have hprof (i : ℕ) (hi : i ≤ k+1) (d : List ℕ) (hd : 1 ≤ d.length) :
        ‖PowerSeries.coeff i ((ComplexCanonical.hierarchyJet P kernelReferenceRoot z (k+1)).profile d)‖ ≤
        profileOrderWeight (M : ℝ) i d^(2*i)*PowerSeries.coeff i (a .profile) := by
      rw [ComplexCanonical.hierarchy_profile_stable P _ z d (k+1) i hi]
      exact profile_norm_le_representative P Ω M a ha i d hd z hz
    have hb := cuspSeries_exact_moment_bound Ω M hM C1 hC1 hmom z hz
      (k+1) p (by omega) hp
      (fun d => (ComplexCanonical.hierarchyJet P kernelReferenceRoot z (k+1)).profile d)
      (a .profile) he hprof
    rw [← actual_cusp_coefficient_step] at hb
    have hinv := kernel_inverse_norm_le Ω hinf z hz
    have hnon : 0 ≤ C1*scalarOrderWeight (M : ℝ) (k+1) p^(2*(k+1))*
        PowerSeries.coeff (k+1) ((PowerSeries.exp ℝ)*a .profile) := by
      exact mul_nonneg (mul_nonneg hC1 (by unfold scalarOrderWeight; positivity)) hE
    have hb' := hb.trans (by
      convert mul_le_mul_of_nonneg_right hinv hnon using 1
      ring)
    apply (div_le_iff₀ (by
      have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      unfold scalarOrderWeight
      positivity)).mpr
    convert hb' using 1
    rw [div_eq_mul_inv]
    ring
  have hraw : rawCoefficientSup P Ω M (k+1) .cusp ≤
      ENNReal.ofReal (C1/kernelNormInf Ω*
        PowerSeries.coeff (k+1) ((PowerSeries.exp ℝ)*a .profile)) :=
    iSup_le fun p => iSup_le fun hp => iSup_le fun z => iSup_le fun hz =>
      ENNReal.ofReal_le_ofReal (hbound p hp z hz)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw
  rw [← (ha .cusp (k+1)).2.2, ENNReal.toReal_ofReal (ha .cusp (k+1)).2.1,
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hC1 hinf.le) hE)] at hreal
  simpa only [formalExp_one, mul_assoc, PowerSeries.coeff_C_mul] using hreal

end WP.V5.PolynomialCertificate
