import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.GenusBounds
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.ActualSupremum

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem genusExactMajorant_eq_finiteLoss (N : ℕ) (B : ℝ) (c g : WP.HigherOrder.Series) :
    genusExactMajorant N B c g = finiteLossSeries 1 N B c g (PowerSeries.exp ℝ) := by
  unfold genusExactMajorant finiteLossSeries
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> ring

theorem genusExactMajorant_domination (N : ℕ) (B b : ℝ) (hB : 0 ≤ B) (hb : 2*B ≤ b)
    (c g : WP.HigherOrder.Series)
    (hc : ∀ n, 0 ≤ PowerSeries.coeff n c) (hg : ∀ n, 0 ≤ PowerSeries.coeff n g)
    (hc0 : PowerSeries.coeff 0 c = 1) (hg0 : PowerSeries.coeff 0 g = 1) :
    PowerSeries.coeff N (genusExactMajorant N B c g) ≤ PowerSeries.coeff N
      ((PowerSeries.exp ℝ)*coefficientLoss b c g*(1-coefficientLoss b c g)⁻¹) := by
  rw [genusExactMajorant_eq_finiteLoss]
  simpa only [pow_one] using exact_finite_loss_tail_bound 1 N (Or.inl rfl) B b hB hb
    c g (PowerSeries.exp ℝ) hc hg exp_coeff_nonneg hc0 hg0

theorem actual_high_genus_coefficient_step (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (j p : ℕ) (hp : 2 ≤ p) :
    ComplexCanonical.genusCoefficient P R z p (j+1) = PowerSeries.coeff (j+1)
      (ComplexCanonical.genusSeries P R z (ComplexCanonical.hierarchyJet P R z j)
        (fun d => (ComplexCanonical.hierarchyJet P R z (j+1)).profile d) (j+1) p) := by
  have hp0 : p≠0 := by omega
  have hp1 : p≠1 := by omega
  simp [ComplexCanonical.genusCoefficient, ComplexCanonical.hierarchyJet,
    ComplexCanonical.nextJet, ComplexCanonical.setCoeff, hp0, hp1]

def genusSourceConstant (M : ℕ) (C0 Amax : ℝ) : ℝ :=
  max (Real.exp (2/(M : ℝ))) (max 3 (2*(C0*Amax)))

theorem actual_genus_inequality (P : PsiTheory) (Ω : Set ℂ) (ρ C0 Amax : ℝ)
    (hk : PolynomialKernelControl P Ω ρ C0 Amax) (M : ℕ) (hM : 1 ≤ M)
    (a : FourSeries) (ha : RepresentsCoefficientSup P Ω M a)
    (hconst : ∀ row, PowerSeries.constantCoeff (a row) = 1) :
    let b3 := genusSourceConstant M C0 Amax
    0 < b3 ∧ ∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j (a .genus) ≤ PowerSeries.coeff j
      (PowerSeries.C b3*a .profile + PowerSeries.C b3*formalExp 1*
        coefficientLoss b3 (a .cusp) (barGenus a)*(1-coefficientLoss b3 (a .cusp) (barGenus a))⁻¹) := by
  let b := genusSourceConstant M C0 Amax
  have hbe : Real.exp (2/(M : ℝ)) ≤ b := le_max_left _ _
  have hb3 : 3 ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hbB : 2*(C0*Amax) ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hb : 0 < b := (Real.exp_pos _).trans_le hbe
  have hC0 : 0 < C0 := hk.2.2.2.2.2.1
  have hAmax : 0 < Amax := hk.2.2.2.2.2.2.2.1
  have he : ∀ n, 0 ≤ PowerSeries.coeff n (a .profile) := fun n => (ha .profile n).2.1
  have hc : ∀ n, 0 ≤ PowerSeries.coeff n (a .cusp) := fun n => (ha .cusp n).2.1
  have hg := barGenus_nonnegative P Ω M a ha
  have hc0 : PowerSeries.coeff 0 (a .cusp) = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, hconst]
  have hg0 : PowerSeries.coeff 0 (barGenus a) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, barGenus_constant a hconst]
  let Q := coefficientLoss b (a .cusp) (barGenus a)
  have hQ0 : constantCoeff Q = 0 := by simp [Q, coefficientLoss]
  have hQ : ∀ n, 0 ≤ PowerSeries.coeff n Q := by
    have h := coefficient_nonnegative_C_X_mul b hb.le ((a .cusp)^2*(barGenus a)^2)
      (coeff_mul_nonneg (coeff_pow_nonneg hc 2) (coeff_pow_nonneg hg 2))
    simpa only [Q, coefficientLoss, mul_assoc] using h
  have htail := coeff_mul_nonneg (coeff_mul_nonneg exp_coeff_nonneg hQ)
    (geometric_inverse_nonnegative Q hQ0 hQ)
  refine ⟨hb, ?_⟩
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  let target := PowerSeries.C b*a .profile + PowerSeries.C b*(PowerSeries.exp ℝ)*Q*(1-Q)⁻¹
  have htpos : 0 ≤ PowerSeries.coeff (k+1) target := by
    have h := add_nonneg (mul_nonneg hb.le (he (k+1))) (mul_nonneg hb.le (htail (k+1)))
    simpa only [target, map_add, mul_assoc, PowerSeries.coeff_C_mul] using h
  have hcoeff : PowerSeries.coeff (k+1)
      (PowerSeries.C (Real.exp (2/(M : ℝ)))*a .profile + PowerSeries.C 3*
        genusExactMajorant (k+1) (C0*Amax) (a .cusp) (barGenus a)) ≤ PowerSeries.coeff (k+1) target := by
    have hloss := genusExactMajorant_domination (k+1) (C0*Amax) b
      (mul_nonneg hC0.le hAmax.le) hbB (a .cusp) (barGenus a) hc hg hc0 hg0
    have hfst := mul_le_mul_of_nonneg_right hbe (he (k+1))
    have hsnd := (mul_le_mul_of_nonneg_left hloss (by norm_num : (0:ℝ)≤3)).trans
      (mul_le_mul_of_nonneg_right hb3 (htail (k+1)))
    simpa only [target, Q, map_add, mul_assoc, PowerSeries.coeff_C_mul] using add_le_add hfst hsnd
  have hbound (p : ℕ) (hp : 2 ≤ p) (z : ℂ) (hz : z ∈ Ω) :
      ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p (k+1)‖ /
        scalarOrderWeight (M : ℝ) (k+1) p^(2*(k+1)) ≤ PowerSeries.coeff (k+1) target := by
    have hpr (d : List ℕ) (hd : 1 ≤ d.length) :
        ‖PowerSeries.coeff (k+1) ((ComplexCanonical.hierarchyJet P kernelReferenceRoot z (k+1)).profile d)‖ ≤
        profileOrderWeight (M : ℝ) (k+1) d^(2*(k+1))*PowerSeries.coeff (k+1) (a .profile) := by
      simpa only [ComplexCanonical.profileCoefficient] using
        profile_norm_le_representative P Ω M a ha (k+1) d hd z hz
    have hcu (i : ℕ) (hi : i ≤ k+1-1) (p : ℕ) (hp : 1 ≤ p) :
        ‖PowerSeries.coeff i ((ComplexCanonical.hierarchyJet P kernelReferenceRoot z k).cusp p)‖ ≤
        scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i (a .cusp) := by
      rw [ComplexCanonical.hierarchy_cusp_stable P _ z p k i (by omega)]
      exact cusp_norm_le_representative P Ω M a ha i p hp z hz
    have hge (i : ℕ) (hi : i ≤ k+1-1) (p : ℕ) (hp : 1 ≤ p) :
        ‖PowerSeries.coeff i ((ComplexCanonical.hierarchyJet P kernelReferenceRoot z k).genus p)‖ ≤
        scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i (barGenus a) := by
      rw [ComplexCanonical.hierarchy_genus_stable P _ z p k i (by omega)]
      exact genus_norm_le_bar P Ω M a ha i p hp z hz
    have hsmall (g : ℕ) (d : List ℕ) (hs : Stable g d.length) :
        ‖ComplexCanonical.smallW P kernelReferenceRoot z g d‖ ≤
        Real.Gamma (complexity g d.length : ℝ)*C0^(complexity g d.length) := by
      exact (hk.2.2.2.2.2.2.2.2.2.2.2 g d hs z hz).trans_eq (mul_comm _ _)
    have hbnd := genusSeries_exact_norm_majorant P kernelReferenceRoot z
      (ComplexCanonical.hierarchyJet P kernelReferenceRoot z k)
      (fun d => (ComplexCanonical.hierarchyJet P kernelReferenceRoot z (k+1)).profile d)
      (M : ℝ) (by exact_mod_cast hM) (k+1) p hp Amax C0 hAmax.le
      (hk.2.2.2.2.2.2.2.2.1 z hz) hC0.le hsmall
      (a .profile) (a .cusp) (barGenus a) he hc hg hpr hcu hge
    rw [← actual_high_genus_coefficient_step P kernelReferenceRoot z k p hp] at hbnd
    apply (div_le_iff₀ (by
      have : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
      unfold scalarOrderWeight
      positivity)).mpr
    exact (hbnd.trans (mul_le_mul_of_nonneg_left hcoeff
      (by unfold scalarOrderWeight; positivity))).trans_eq (mul_comm _ _)
  have hraw : rawCoefficientSup P Ω M (k+1) .genus ≤ ENNReal.ofReal (PowerSeries.coeff (k+1) target) :=
    iSup_le fun p => iSup_le fun hp => iSup_le fun z => iSup_le fun hz =>
      ENNReal.ofReal_le_ofReal (hbound p hp z hz)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw
  rw [← (ha .genus (k+1)).2.2, ENNReal.toReal_ofReal (ha .genus (k+1)).2.1,
    ENNReal.toReal_ofReal htpos] at hreal
  simpa only [target, Q, b, formalExp_one] using hreal

end WP.V5.PolynomialCertificate.Completion
