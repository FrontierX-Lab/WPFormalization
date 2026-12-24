import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.ProfileBounds

set_option maxHeartbeats 5000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem separatingExactMajorant_eq_finiteLoss (N : ℕ) (B : ℝ) (e c g : WP.HigherOrder.Series) :
    separatingExactMajorant N B e c g = finiteLossSeries 2 N B c g ((PowerSeries.exp ℝ)*e) := by
  unfold separatingExactMajorant finiteLossSeries
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> ring

theorem separatingExactMajorant_domination (N : ℕ) (B b : ℝ) (hB : 0 ≤ B) (hb : 2*B ≤ b)
    (e c g : WP.HigherOrder.Series)
    (he : ∀ n, 0 ≤ PowerSeries.coeff n e) (hc : ∀ n, 0 ≤ PowerSeries.coeff n c)
    (hg : ∀ n, 0 ≤ PowerSeries.coeff n g)
    (hc0 : PowerSeries.coeff 0 c = 1) (hg0 : PowerSeries.coeff 0 g = 1) :
    PowerSeries.coeff N (separatingExactMajorant N B e c g) ≤ PowerSeries.coeff N
      ((PowerSeries.exp ℝ)*e*(coefficientLoss b c g)^2*(1-coefficientLoss b c g)⁻¹) := by
  rw [separatingExactMajorant_eq_finiteLoss]
  exact exact_finite_loss_tail_bound 2 N (Or.inr rfl) B b hB hb c g ((PowerSeries.exp ℝ)*e)
    hc hg (coeff_mul_nonneg exp_coeff_nonneg he) hc0 hg0

theorem actual_profile_coefficient_step (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (j : ℕ) (d : List ℕ) :
    ComplexCanonical.profileCoefficient P R z d (j+1) =
      ComplexCanonical.profileAtOrder P R z (ComplexCanonical.hierarchyJet P R z j) (j+1) d := by
  simp [ComplexCanonical.profileCoefficient, ComplexCanonical.hierarchyJet,
    ComplexCanonical.nextJet, ComplexCanonical.setCoeff]

def profileSourceConstant (C1 C0 Amax : ℝ) : ℝ :=
  max 1 (max (4*C1*Amax) (max C1 (2*((max 1 C0)*Amax))))

theorem actual_profile_inequality (P : PsiTheory) (Ω : Set ℂ) (ρ C0 Amax : ℝ)
    (hk : PolynomialKernelControl P Ω ρ C0 Amax) (M : ℕ) (hM : 1 ≤ M)
    (C1 : ℝ) (hC1 : 0 ≤ C1) (hmom : PolynomialMomentControl Ω M C1)
    (a : FourSeries) (ha : RepresentsCoefficientSup P Ω M a)
    (hconst : ∀ row, PowerSeries.constantCoeff (a row) = 1) :
    let b1 := profileSourceConstant C1 C0 Amax
    0 < b1 ∧ ∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j (a .profile) ≤ PowerSeries.coeff j
      (PowerSeries.C b1*formalExp 1*a .profile*(PowerSeries.X*a .cusp*barGenus a +
        (coefficientLoss b1 (a .cusp) (barGenus a))^2*(1-coefficientLoss b1 (a .cusp) (barGenus a))⁻¹)) := by
  let b := profileSourceConstant C1 C0 Amax
  let T := max 1 C0
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hbL : 4*C1*Amax ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hbC : C1 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hbB : 2*(T*Amax) ≤ b :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := by linarith
  have hCT : C0 ≤ T := le_max_right _ _
  have hC0 : 0 < C0 := hk.2.2.2.2.2.1
  have hAmax : 0 < Amax := hk.2.2.2.2.2.2.2.1
  have he : ∀ n, 0 ≤ PowerSeries.coeff n (a .profile) := fun n => (ha .profile n).2.1
  have hc : ∀ n, 0 ≤ PowerSeries.coeff n (a .cusp) := fun n => (ha .cusp n).2.1
  have hg := barGenus_nonnegative P Ω M a ha
  have hgc := barGenus_constant a hconst
  have hc0 : PowerSeries.coeff 0 (a .cusp) = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, hconst]
  have hg0 : PowerSeries.coeff 0 (barGenus a) = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, hgc]
  let Q := coefficientLoss b (a .cusp) (barGenus a)
  let L := (PowerSeries.exp ℝ)*(a .cusp*barGenus a*a .profile)
  let loss := (PowerSeries.exp ℝ)*a .profile*Q^2*(1-Q)⁻¹
  let target := PowerSeries.C b*(PowerSeries.exp ℝ)*a .profile*
    (PowerSeries.X*a .cusp*barGenus a+Q^2*(1-Q)⁻¹)
  have hQ0 : constantCoeff Q = 0 := by simp [Q,coefficientLoss]
  have hQ : ∀ n, 0 ≤ PowerSeries.coeff n Q := by
    have h := coefficient_nonnegative_C_X_mul b hb.le ((a .cusp)^2*(barGenus a)^2)
      (coeff_mul_nonneg (coeff_pow_nonneg hc 2) (coeff_pow_nonneg hg 2))
    simpa only [Q,coefficientLoss,mul_assoc] using h
  have hL : ∀ n, 0 ≤ PowerSeries.coeff n L := coeff_mul_nonneg exp_coeff_nonneg
    (coeff_mul_nonneg (coeff_mul_nonneg hc hg) he)
  have hloss : ∀ n, 0 ≤ PowerSeries.coeff n loss :=
    coeff_mul_nonneg (coeff_mul_nonneg (coeff_mul_nonneg exp_coeff_nonneg he) (coeff_pow_nonneg hQ 2))
      (geometric_inverse_nonnegative Q hQ0 hQ)
  have htarget : target = PowerSeries.C b*(PowerSeries.X*L)+PowerSeries.C b*loss := by
    dsimp [target,L,loss]
    ring
  refine ⟨hb, ?_⟩
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have htpos : 0 ≤ PowerSeries.coeff (k+1) target := by
    rw [htarget,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul]
    exact add_nonneg (mul_nonneg hb.le (hL k)) (mul_nonneg hb.le (hloss (k+1)))
  have hbound (d : List ℕ) (hd : 1 ≤ d.length) (z : ℂ) (hz : z ∈ Ω) :
      ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d (k+1)‖ /
        profileOrderWeight (M : ℝ) (k+1) d^(2*(k+1)) ≤ PowerSeries.coeff (k+1) target := by
    have hpr (i : ℕ) (hi : i ≤ k) (v : List ℕ) (hv : 1 ≤ v.length) :
        ‖PowerSeries.coeff i ((ComplexCanonical.hierarchyJet P kernelReferenceRoot z k).profile v)‖ ≤
        profileOrderWeight (M : ℝ) i v^(2*i)*PowerSeries.coeff i (a .profile) := by
      rw [ComplexCanonical.hierarchy_profile_stable P _ z v k i hi]
      exact profile_norm_le_representative P Ω M a ha i v hv z hz
    have hcu (i : ℕ) (hi : i ≤ k) (p : ℕ) (hp : 1 ≤ p) :
        ‖PowerSeries.coeff i ((ComplexCanonical.hierarchyJet P kernelReferenceRoot z k).cusp p)‖ ≤
        scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i (a .cusp) := by
      rw [ComplexCanonical.hierarchy_cusp_stable P _ z p k i hi]
      exact cusp_norm_le_representative P Ω M a ha i p hp z hz
    have hge (i : ℕ) (hi : i ≤ k) (p : ℕ) (hp : 1 ≤ p) :
        ‖PowerSeries.coeff i ((ComplexCanonical.hierarchyJet P kernelReferenceRoot z k).genus p)‖ ≤
        scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i (barGenus a) := by
      rw [ComplexCanonical.hierarchy_genus_stable P _ z p k i hi]
      exact genus_norm_le_bar P Ω M a ha i p hp z hz
    have hsmall (u : ℕ) (v : List ℕ) (hs : Stable u v.length) :
        ‖ComplexCanonical.smallW P kernelReferenceRoot z u v‖ ≤
        Real.Gamma (complexity u v.length : ℝ)*T^(complexity u v.length) := by
      calc
        _ ≤ C0^(complexity u v.length)*Real.Gamma (complexity u v.length : ℝ) :=
          hk.2.2.2.2.2.2.2.2.2.2.2 u v hs z hz
        _ ≤ T^(complexity u v.length)*Real.Gamma (complexity u v.length : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0.le hCT _)
            (Real.Gamma_nonneg_of_nonneg (by positivity))
        _ = _ := mul_comm _ _
    have hAz := hk.2.2.2.2.2.2.2.2.1 z hz
    have hp := profileAtOrder_exact_norm_bound Ω M hM C1 Amax hC1 hAmax.le hmom z hz hAz k
      (ComplexCanonical.hierarchyJet P kernelReferenceRoot z k) (a .profile) (a .cusp) (barGenus a)
      he hc hg hgc ((ComplexCanonical.hierarchy_unit_constants P kernelReferenceRoot z k).2.1)
      ((ComplexCanonical.hierarchy_unit_constants P kernelReferenceRoot z k).2.2)
      hpr hcu hge P T hT hsmall d hd
    rw [← actual_profile_coefficient_step] at hp
    have hbZ : 2*(T*‖ComplexCanonical.kernelA kernelReferenceRoot z‖) ≤ b :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAz hT0) (by norm_num : (0:ℝ)≤2)).trans hbB
    have hsep := separatingExactMajorant_domination (k+1) (T*‖ComplexCanonical.kernelA kernelReferenceRoot z‖) b
      (mul_nonneg hT0 (norm_nonneg _)) hbZ (a .profile) (a .cusp) (barGenus a) he hc hg hc0 hg0
    have hfst := mul_le_mul_of_nonneg_right hbL (hL k)
    have hsnd := (mul_le_mul_of_nonneg_left hsep hC1).trans
      (mul_le_mul_of_nonneg_right hbC (hloss (k+1)))
    have hcft : (4*C1*Amax)*PowerSeries.coeff k L +
        C1*PowerSeries.coeff (k+1) (separatingExactMajorant (k+1)
          (T*‖ComplexCanonical.kernelA kernelReferenceRoot z‖) (a .profile) (a .cusp) (barGenus a)) ≤
        PowerSeries.coeff (k+1) target := by
      rw [htarget,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul]
      exact add_le_add hfst hsnd
    have hden : 0 < profileOrderWeight (M : ℝ) (k+1) d^(2*(k+1)) := by
      have : (0:ℝ)<d.length := by exact_mod_cast (by omega : 0<d.length)
      unfold profileOrderWeight
      positivity
    apply (div_le_iff₀ hden).mpr
    exact (hp.trans (mul_le_mul_of_nonneg_left hcft hden.le)).trans_eq (mul_comm _ _)
  have hraw : rawCoefficientSup P Ω M (k+1) .profile ≤ ENNReal.ofReal (PowerSeries.coeff (k+1) target) :=
    iSup_le fun d => iSup_le fun hd => iSup_le fun z => iSup_le fun hz =>
      ENNReal.ofReal_le_ofReal (hbound d hd z hz)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw
  rw [← (ha .profile (k+1)).2.2, ENNReal.toReal_ofReal (ha .profile (k+1)).2.1,
    ENNReal.toReal_ofReal htpos] at hreal
  simpa only [target,Q,b,formalExp_one] using hreal

end WP.V5.PolynomialCertificate.Completion
