import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.SeparatingLabel

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.HigherOrder.ComplexCanonical WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

def separatingExactMajorant (K:ℕ) (B:ℝ) (e g a:WP.HigherOrder.Series) : WP.HigherOrder.Series :=
  ∑j∈Finset.range (K+1),∑s∈Finset.range (K+1),
    if 2 ≤ 2*j+s ∧ 2*j+s ≤ K then
      PowerSeries.C (B^(2*j+s))*(PowerSeries.X^(2*j+s)*
        ((PowerSeries.exp ℝ)*(g^(2*j+s)*a^j*e)))
    else 0
lemma separatingExactMajorant_coeff (K:ℕ) (B:ℝ) (e g a:WP.HigherOrder.Series) :
    PowerSeries.coeff K (separatingExactMajorant K B e g a)=
      ∑j∈Finset.range (K+1),∑s∈Finset.range (K+1),
        if 2 ≤ 2*j+s ∧ 2*j+s ≤ K then B^(2*j+s)*
          PowerSeries.coeff (K-(2*j+s)) ((PowerSeries.exp ℝ)*(g^(2*j+s)*a^j*e)) else 0 := by
  simp only[separatingExactMajorant,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs with h
  · rw[PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',ite_eq_left h.2]
  · simp
theorem separatingSeries_exact_norm_bound (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
    (C1 : ℝ) (hC1 : 0 ≤ C1) (hmom : PolynomialMomentControl Ω M C1)
    (z : ℂ) (hz : z ∈ Ω) (K : ℕ) (F : ComplexCanonical.HierarchyJet)
    (e g a : WP.HigherOrder.Series)
    (he : ∀ i, 0 ≤ PowerSeries.coeff i e) (hg : ∀ i, 0 ≤ PowerSeries.coeff i g)
    (ha : ∀ i, 0 ≤ PowerSeries.coeff i a)
    (hc0 : ∀ p, constantCoeff (F.cusp p) = 1) (ha0 : ∀ p, constantCoeff (F.genus p) = 1)
    (hprofile : ∀ i ≤ K-1, ∀ v : List ℕ, 1 ≤ v.length →
      ‖PowerSeries.coeff i (F.profile v)‖ ≤ profileOrderWeight (M : ℝ) i v^(2*i)*PowerSeries.coeff i e)
    (hcusp : ∀ i ≤ K-1, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.cusp p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i g)
    (hgenus : ∀ i ≤ K-1, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.genus p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i a)
    (P : PsiTheory) (T : ℝ) (hT : 1 ≤ T)
    (hsmall : ∀ u : ℕ, ∀ v : List ℕ, Stable u v.length →
      ‖ComplexCanonical.smallW P kernelReferenceRoot z u v‖ ≤
        Real.Gamma (complexity u v.length : ℝ)*T^(complexity u v.length))
    (t : ℕ) (d : List ℕ) :
    ‖PowerSeries.coeff K (ComplexCanonical.separatingSeries P kernelReferenceRoot z F K t d)‖ ≤
      C1*profileOrderWeight (M : ℝ) K (t::d)^(2*K-1)*
        PowerSeries.coeff K (separatingExactMajorant K (T*‖ComplexCanonical.kernelA kernelReferenceRoot z‖) e g a) := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  let S:=profileOrderWeight M K (t::d)
  let B:=T*‖ComplexCanonical.kernelA kernelReferenceRoot z‖
  have hB:0 ≤ B:=mul_nonneg (by linarith) (norm_nonneg _)
  have hS1:1 ≤ S:=by
    have hMK:0 ≤ M*(K:ℝ):=by positivity
    dsimp[S,profileOrderWeight]
    simp only[Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_nonneg (α:=ℝ) (t::d).sum,Nat.cast_nonneg (α:=ℝ) d.length]
  have hS0:0 ≤ S:=by linarith
  have hQ (j s:ℕ) : 0 ≤ PowerSeries.coeff (K-(2*j+s))
      ((PowerSeries.exp ℝ)*(g^(2*j+s)*a^j*e)) :=
    coeff_mul_nonneg exp_coeff_nonneg (coeff_mul_nonneg
      (coeff_mul_nonneg (coeff_pow_nonneg hg (2*j+s)) (coeff_pow_nonneg ha j)) he) _
  have hterm (j s:ℕ) :
      ‖PowerSeries.coeff K (if Stable j (s+1) ∧ 2 ≤ 2*j+s ∧ 2*j+s ≤ K then
        ∑I∈Finset.powersetCard s (Finset.range d.length),ComplexCanonical.separatingConfiguration P kernelReferenceRoot z F j t d I else 0)‖ ≤
      C1*S^(2*K-1)*(if 2 ≤ 2*j+s ∧ 2*j+s ≤ K then B^(2*j+s)*
        PowerSeries.coeff (K-(2*j+s)) ((PowerSeries.exp ℝ)*(g^(2*j+s)*a^j*e)) else 0):=by
    by_cases h:Stable j (s+1) ∧ 2 ≤ 2*j+s ∧ 2*j+s ≤ K
    · rw[ite_eq_left h,ite_eq_left h.2,map_sum]
      have hb:=separating_label_exact_norm_bound Ω M hM C1 hC1 hmom z hz K F e g a
        he hg ha hc0 ha0 hprofile hcusp hgenus P T hT hsmall
        j s t d h.1 h.2.1 h.2.2 (K-(2*j+s)) (by omega)
      rw[Nat.sub_add_cancel h.2.2] at hb
      apply ((norm_sum_le _ _).trans hb).trans
      have hp:S^(2*(K-(2*j+s))+(2*j+s)+1) ≤ S^(2*K-1):=
        pow_le_pow_right₀ hS1 (by omega)
      have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
        (mul_nonneg hC1 (pow_nonneg hB (2*j+s)))) (hQ j s)
      convert! hh using 1; dsimp only[S,B]; ring
    · rw[ite_eq_right h,map_zero,norm_zero]
      have hi:0 ≤ (if 2 ≤ 2*j+s ∧ 2*j+s ≤ K then B^(2*j+s)*
          PowerSeries.coeff (K-(2*j+s)) ((PowerSeries.exp ℝ)*(g^(2*j+s)*a^j*e)) else 0):=by
        split_ifs
        · exact mul_nonneg (pow_nonneg hB _) (hQ j s)
        · exact le_rfl
      exact mul_nonneg (mul_nonneg hC1 (pow_nonneg hS0 _)) hi
  rw[separatingSeries_sum_by_card]
  simp only[map_sum]
  calc
    _ ≤ ∑j∈Finset.range (K+1),‖∑s∈Finset.range (K+1),PowerSeries.coeff K
        (if Stable j (s+1) ∧ 2 ≤ 2*j+s ∧ 2*j+s ≤ K then
          ∑I∈Finset.powersetCard s (Finset.range d.length),ComplexCanonical.separatingConfiguration P kernelReferenceRoot z F j t d I else 0)‖:=
      norm_sum_le _ _
    _ ≤ ∑j∈Finset.range (K+1),∑s∈Finset.range (K+1),‖PowerSeries.coeff K
        (if Stable j (s+1) ∧ 2 ≤ 2*j+s ∧ 2*j+s ≤ K then
          ∑I∈Finset.powersetCard s (Finset.range d.length),ComplexCanonical.separatingConfiguration P kernelReferenceRoot z F j t d I else 0)‖:=
      Finset.sum_le_sum (fun j hj=>norm_sum_le _ _)
    _ ≤ ∑j∈Finset.range (K+1),∑s∈Finset.range (K+1),C1*S^(2*K-1)*
        (if 2 ≤ 2*j+s ∧ 2*j+s ≤ K then B^(2*j+s)*
          PowerSeries.coeff (K-(2*j+s)) ((PowerSeries.exp ℝ)*(g^(2*j+s)*a^j*e)) else 0):=
      Finset.sum_le_sum (fun j hj=>Finset.sum_le_sum (fun s hs=>hterm j s))
    _ = _:=by rw[separatingExactMajorant_coeff];simp only[Finset.mul_sum];rfl
end WP.V5.PolynomialCertificate.Completion
