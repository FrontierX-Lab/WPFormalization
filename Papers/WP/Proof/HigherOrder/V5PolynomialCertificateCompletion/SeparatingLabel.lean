import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.SeparatingTerm

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.HigherOrder.ComplexCanonical WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem separating_label_exact_norm_bound (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
    (C1 : ℝ) (hC1 : 0 ≤ C1) (hmom : PolynomialMomentControl Ω M C1)
    (z : ℂ) (hz : z ∈ Ω) (K : ℕ) (F : ComplexCanonical.HierarchyJet)
    (e c g : WP.HigherOrder.Series)
    (he : ∀ i, 0 ≤ PowerSeries.coeff i e) (hc : ∀ i, 0 ≤ PowerSeries.coeff i c)
    (hg : ∀ i, 0 ≤ PowerSeries.coeff i g)
    (hc0 : ∀ p, constantCoeff (F.cusp p) = 1) (hg0 : ∀ p, constantCoeff (F.genus p) = 1)
    (hprofile : ∀ i ≤ K-1, ∀ v : List ℕ, 1 ≤ v.length →
      ‖PowerSeries.coeff i (F.profile v)‖ ≤ profileOrderWeight (M : ℝ) i v^(2*i)*PowerSeries.coeff i e)
    (hcusp : ∀ i ≤ K-1, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.cusp p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i c)
    (hgenus : ∀ i ≤ K-1, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.genus p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i g)
    (P : PsiTheory) (T : ℝ) (hT : 1 ≤ T)
    (hsmall : ∀ u : ℕ, ∀ v : List ℕ, Stable u v.length →
      ‖ComplexCanonical.smallW P kernelReferenceRoot z u v‖ ≤
        Real.Gamma (complexity u v.length : ℝ)*T^(complexity u v.length))
    (u s t : ℕ) (d : List ℕ) (hst : Stable u (s+1)) (hr : 2 ≤ 2*u+s)
    (hrK : 2*u+s ≤ K) (n : ℕ) (hn : n+(2*u+s) ≤ K) :
    (∑ I ∈ Finset.powersetCard s (Finset.range d.length),
      ‖PowerSeries.coeff (n+(2*u+s))
        (ComplexCanonical.separatingConfiguration P kernelReferenceRoot z F u t d I)‖) ≤
      C1*(T*‖kernelA kernelReferenceRoot z‖)^(2*u+s)*
        profileOrderWeight (M : ℝ) K (t::d)^(2*n+(2*u+s)+1)*
        PowerSeries.coeff n ((PowerSeries.exp ℝ)*(c^(2*u+s)*g^u*e)) := by
  let r := 2*u+s
  let S := profileOrderWeight (M : ℝ) K (t::d)
  let Bc := Real.Gamma ((r-1 : ℕ) : ℝ)*T^(r-1)
  let Q := PowerSeries.coeff n ((PowerSeries.exp ℝ)*(c^r*g^u*e))
  have hGamma : 0 ≤ Real.Gamma ((r-1 : ℕ) : ℝ) :=
    (Real.Gamma_pos_of_pos (by exact_mod_cast (show 0<r-1 by dsimp [r]; omega))).le
  have hT0 : 0 ≤ T := by linarith
  have hBc : 0 ≤ Bc := mul_nonneg hGamma (pow_nonneg hT0 _)
  have hS0 : 0 ≤ S := by dsimp [S,profileOrderWeight]; positivity
  have hQ : 0 ≤ Q := coeff_mul_nonneg exp_coeff_nonneg
    (coeff_mul_nonneg (coeff_mul_nonneg (coeff_pow_nonneg hc r) (coeff_pow_nonneg hg u)) he) n
  have hpoint (I : Finset ℕ) (hI : I ∈ Finset.powersetCard s (Finset.range d.length)) :
      ‖PowerSeries.coeff (n+r) (ComplexCanonical.separatingConfiguration P kernelReferenceRoot z F u t d I)‖ ≤
      C1*Bc*‖kernelA kernelReferenceRoot z‖^r*S^(2*n+1)*Q := by
    obtain ⟨hIs,hIc⟩ := Finset.mem_powersetCard.mp hI
    have hb := separating_term_exact_norm_bound Ω M hM C1 hmom z hz K F e c g he hc hg hc0 hg0
      hprofile hcusp hgenus P u t d I hIs (by simpa only [hIc] using hr)
      (by simpa only [hIc] using hrK) Bc hBc (by
        intro v
        have hbs := smallW_selected_gamma_bound P kernelReferenceRoot z T hsmall u d I hIs
          (by simpa only [hIc] using hst) v
        simpa only [hIc] using hbs) n (by simpa only [hIc] using hn)
    simpa only [ComplexCanonical.separatingConfiguration, hIc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      using hb
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hcountS : ((d.length+r : ℕ) : ℝ) ≤ S := by
    have hm := mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg (α:=ℝ) K)
    have hrR : (r : ℝ) ≤ K := by exact_mod_cast hrK
    dsimp [S,profileOrderWeight]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α:=ℝ) (t::d).sum]
  have hcount : (d.length.choose s : ℝ)*Bc ≤ (T*S)^r := by
    have hb := small_component_label_norm_bound d.length r s (by dsimp [r]; omega) (by dsimp [r]; omega)
      T S hT hcountS Bc (by rw [Real.norm_eq_abs, abs_of_nonneg hBc])
    simpa only [Real.norm_eq_abs, abs_of_nonneg hBc] using hb
  calc
    _ ≤ ∑ I ∈ Finset.powersetCard s (Finset.range d.length), C1*Bc*‖kernelA kernelReferenceRoot z‖^r*S^(2*n+1)*Q :=
      Finset.sum_le_sum hpoint
    _ = (d.length.choose s : ℝ)*(C1*Bc*‖kernelA kernelReferenceRoot z‖^r*S^(2*n+1)*Q) := by
      simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
    _ = (C1*‖kernelA kernelReferenceRoot z‖^r*S^(2*n+1)*Q)*((d.length.choose s : ℝ)*Bc) := by ring
    _ ≤ (C1*‖kernelA kernelReferenceRoot z‖^r*S^(2*n+1)*Q)*(T*S)^r :=
      mul_le_mul_of_nonneg_left hcount
        (mul_nonneg (mul_nonneg (mul_nonneg hC1 (by positivity)) (pow_nonneg hS0 _)) hQ)
    _ = _ := by
      dsimp only [S,Q,r]
      rw [show 2*n+(2*u+s)+1=(2*n+1)+(2*u+s) by omega, pow_add, mul_pow, mul_pow]
      ring

end WP.V5.PolynomialCertificate.Completion
