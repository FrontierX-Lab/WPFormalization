import Papers.WP.Proof.Analysis.Painleve.CCH.NativeNormalPolynomialJets

/-! Actual inverse-coordinate jets, bounded original matrix action, and
local analytic Taylor remainders for the fixed normal-vector polynomials. -/
noncomputable section
namespace WP.Analysis.PainleveNativeNormalAsymptotic
open Filter Set Metric PainleveBorel PainleveNativeParameter PainleveNativeAsymptotic
open scoped Topology

lemma scalarTrunc_succ (N : ℕ) (q : ℂ) :
    scalarTrunc (N + 1) q = scalarTrunc N q + scalarFormalCoeff (N + 1) * q ^ (N + 1) :=
  Finset.sum_range_succ _ _

lemma scalarFormalCoeff_succ (n : ℕ) :
    scalarFormalCoeff (n + 1) = (coefficient n : ℂ) * (n.factorial : ℂ) := by
  simp only [scalarFormalCoeff, Nat.add_sub_cancel, integratedCoefficient]
  push_cast
  rfl

lemma scalarTrunc_inverse (N : ℕ) (z : ℂ) :
    scalarTrunc N z⁻¹ = nativeTaylorPolynomial N z := by
  induction N with
  | zero => simp [scalarTrunc, scalarFormalCoeff, integratedCoefficient_zero,
      nativeTaylorPolynomial]
  | succ N ih =>
    rw [scalarTrunc_succ, ih, scalarFormalCoeff_succ, inv_pow]
    exact (Finset.sum_range_succ _ N).symm

lemma scalarTrunc_inverse_deriv (N : ℕ) (z : ℂ) (hz : z ≠ 0) :
    deriv (nativeTaylorPolynomial N) z = -(z⁻¹ ^ 2 * deriv (scalarTrunc N) z⁻¹) := by
  have hq : HasDerivAt (fun w : ℂ => w⁻¹) (-(z⁻¹) ^ 2) z := by
    simpa only [inv_pow] using hasDerivAt_inv hz
  have hd := ((scalarTrunc_analyticAt N z⁻¹).differentiableAt.hasDerivAt.comp z hq).deriv
  have he : (fun w => scalarTrunc N w⁻¹) = nativeTaylorPolynomial N :=
    funext (scalarTrunc_inverse N)
  dsimp only [Function.comp_def] at hd
  rw [he] at hd
  rw [hd]
  ring

lemma normalJet_inverse (N : ℕ) (z : ℂ) (hz : z ≠ 0) :
    normalJet N z⁻¹ = nativeNormalLift (nativeTaylorPolynomial N) z := by
  unfold normalJet nativeNormalLift
  rw [scalarTrunc_inverse, ← scalarTrunc_inverse_deriv N z hz]

lemma inverse_entry_norm {q : ℂ} (hq : ‖q‖ ≤ 1) (i k : Fin 2) :
    ‖piNormalInverse q i k‖ ≤ 2 := by
  have hd := piNormal_denominator_norm_lower q hq
  obtain ⟨hm,hp⟩ := piNormal_four_norm_bounds q hq
  have hb (a : ℂ) (ha : ‖a‖ ≤ 5) : ‖4 * a / (16 + q ^ 2)‖ ≤ 2 := by
    rw [norm_div, norm_mul]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by linarith : 0 < ‖(16 : ℂ) + q ^ 2‖)).mpr
    linarith
  fin_cases i <;> fin_cases k
  · simpa [piNormalInverse] using hb (4 - q) hm
  · simpa [piNormalInverse, neg_mul, neg_div] using hb (4 + q) hp
  · simpa [piNormalInverse] using hb (4 + q) hp
  · simpa [piNormalInverse] using hb (4 - q) hm

lemma normalLift_difference_bound (h f : ℂ → ℂ) (z : ℂ) (hz : 1 ≤ ‖z‖) (i : Fin 2) :
    ‖nativeNormalLift h z i - nativeNormalLift f z i‖ ≤
      2 * (‖h z - f z‖ + ‖deriv h z - deriv f z‖) := by
  have hq : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz
  have he : nativeNormalLift h z i - nativeNormalLift f z i =
      piNormalInverse z⁻¹ i 0 * (h z - f z) +
        piNormalInverse z⁻¹ i 1 * (deriv h z - deriv f z) := by
    simp only [nativeNormalLift, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [he]
  calc
    _ ≤ ‖piNormalInverse z⁻¹ i 0‖ * ‖h z - f z‖ +
        ‖piNormalInverse z⁻¹ i 1‖ * ‖deriv h z - deriv f z‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ 2 * ‖h z - f z‖ + 2 * ‖deriv h z - deriv f z‖ := by
      exact add_le_add (mul_le_mul_of_nonneg_right (inverse_entry_norm hq i 0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (inverse_entry_norm hq i 1) (norm_nonneg _))
    _ = _ := by ring

theorem normalLift_polynomial_error (s : WP.External.PainleveAnalytic.Side) (h : ℂ → ℂ)
    (hn : WP.External.PainleveAnalytic.NativeSmall s h) (N : ℕ) (i : Fin 2) :
    ConeDecay (N + 1) (fun z => nativeNormalLift h z i - normalJet N z⁻¹ i) := by
  have hb := nativeSmall_full_cone_asymptotic s h hn N
  have hd := (nativeSmall_full_cone_derivative_asymptotic s h hn N 1).weaken
    (show N + 1 ≤ N + 1 + 1 by omega)
  have ha := nativeSmall_cone_analytic s h hn
  have hp := nativeTaylorPolynomial_cone_analytic N
  intro c hc hc1
  obtain ⟨C,R,hC,hR,hb⟩ := hb c hc hc1
  obtain ⟨D,S,hD,_hS,hd⟩ := hd c hc hc1
  obtain ⟨T,_hT,ha⟩ := ha c hc hc1
  obtain ⟨U,_hU,hp⟩ := hp c hc hc1
  refine ⟨2 * (C + D),max (max R S) (max T (max U 1)),by positivity,
    lt_max_of_lt_left (lt_max_of_lt_left hR),?_⟩
  intro z hz hzcone
  have hzR := (le_max_left _ _).trans ((le_max_left _ _).trans hz)
  have hzS := (le_max_right _ _).trans ((le_max_left _ _).trans hz)
  have hzT := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
  have hzU := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hz))
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hz))
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz1)
  have hder : iteratedDeriv 1 (fun w => h w - nativeTaylorPolynomial N w) z =
      deriv h z - deriv (nativeTaylorPolynomial N) z := by
    rw [iteratedDeriv_one, deriv_fun_sub (ha z hzT hzcone).differentiableAt
      (hp z hzU hzcone).differentiableAt]
  have hd' := hd z hzS hzcone
  rw [hder] at hd'
  dsimp only
  rw [normalJet_inverse N z hz0]
  calc
    _ ≤ 2 * (‖h z - nativeTaylorPolynomial N z‖ +
        ‖deriv h z - deriv (nativeTaylorPolynomial N) z‖) :=
      normalLift_difference_bound h (nativeTaylorPolynomial N) z hz1 i
    _ ≤ 2 * (C / ‖z‖ ^ (N + 1) + D / ‖z‖ ^ (N + 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hb z hzR hzcone) hd') (by norm_num)
    _ = _ := by ring

lemma analytic_taylor_remainder (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (M : ℕ) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ q : ℂ, ‖q‖ < r →
      ‖f q - (∑ n ∈ Finset.range M, WP.coeff f n * q ^ n)‖ ≤ C * ‖q‖ ^ M := by
  have hb := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow M
  obtain ⟨C,hC,hb⟩ := Asymptotics.isBigO_iff'.mp hb
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨C,r,hC,hr,?_⟩
  intro q hq
  have hh := hball (show q ∈ ball (0 : ℂ) r by simpa using hq)
  simpa only [zero_add, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, WP.coeff,
    Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg q) M)] using hh

def normalPolynomial (N : ℕ) (z : ℂ) (i : Fin 2) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n (borelNormalFormal i) / z ^ n

theorem normalJet_taylor_error (N : ℕ) (i : Fin 2) :
    ConeDecay (N + 1) (fun z => normalJet N z⁻¹ i - normalPolynomial N z i) := by
  obtain ⟨C,r,hC,hr,hb⟩ := analytic_taylor_remainder (fun q => normalJet N q i)
    (normalJet_analyticAt N i) (N + 1)
  intro c _hc _hc1
  refine ⟨C,1 / r + 1,hC,by positivity,?_⟩
  intro z hz _hzcone
  have hzpos : 0 < ‖z‖ := by linarith [div_pos zero_lt_one hr]
  have hq : ‖z⁻¹‖ < r := by
    rw [norm_inv, ← one_div]
    apply (div_lt_iff₀ hzpos).mpr
    have hh : 1 / r < ‖z‖ := by linarith
    have hh' := (div_lt_iff₀ hr).mp hh
    simpa only [one_div, mul_comm] using hh'
  have hh := hb z⁻¹ hq
  have he : (∑ n ∈ Finset.range (N + 1), WP.coeff (fun q => normalJet N q i) n *
      (z⁻¹) ^ n) = normalPolynomial N z i := by
    unfold normalPolynomial
    apply Finset.sum_congr rfl
    intro n hn
    rw [normalJet_coefficient N n (by have := Finset.mem_range.mp hn; omega) i,
      inv_pow, div_eq_mul_inv]
  rw [he] at hh
  refine hh.trans_eq ?_
  rw [norm_inv, inv_pow, div_eq_mul_inv]

end WP.Analysis.PainleveNativeNormalAsymptotic
