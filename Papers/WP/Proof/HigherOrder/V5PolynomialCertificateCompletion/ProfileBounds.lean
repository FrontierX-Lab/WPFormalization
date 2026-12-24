import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.ProfilePath

set_option maxHeartbeats 5000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.HigherOrder.ComplexCanonical WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem profileAtOrder_exact_norm_bound (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
    (C1 Amax : ℝ) (hC1 : 0 ≤ C1) (hAmax : 0 ≤ Amax)
    (hmom : PolynomialMomentControl Ω M C1) (z : ℂ) (hz : z ∈ Ω)
    (hA : ‖kernelA kernelReferenceRoot z‖ ≤ Amax) (j : ℕ)
    (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series)
    (he : ∀ i, 0 ≤ PowerSeries.coeff i e) (hc : ∀ i, 0 ≤ PowerSeries.coeff i c)
    (hg : ∀ i, 0 ≤ PowerSeries.coeff i g) (hgc : constantCoeff g = 1)
    (hc0 : ∀ p, constantCoeff (F.cusp p) = 1) (hg0 : ∀ p, constantCoeff (F.genus p) = 1)
    (hprofile : ∀ i ≤ j, ∀ v : List ℕ, 1 ≤ v.length →
      ‖PowerSeries.coeff i (F.profile v)‖ ≤ profileOrderWeight (M : ℝ) i v^(2*i)*PowerSeries.coeff i e)
    (hcusp : ∀ i ≤ j, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.cusp p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i c)
    (hgenus : ∀ i ≤ j, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.genus p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i g)
    (P : PsiTheory) (T : ℝ) (hT : 1 ≤ T)
    (hsmall : ∀ u : ℕ, ∀ v : List ℕ, Stable u v.length →
      ‖ComplexCanonical.smallW P kernelReferenceRoot z u v‖ ≤
        Real.Gamma (complexity u v.length : ℝ)*T^(complexity u v.length))
    (d : List ℕ) (hd : 1 ≤ d.length) :
    ‖ComplexCanonical.profileAtOrder P kernelReferenceRoot z F (j+1) d‖ ≤
      profileOrderWeight (M : ℝ) (j+1) d^(2*(j+1))*
        ((4*C1*Amax)*PowerSeries.coeff j ((PowerSeries.exp ℝ)*(c*g*e)) +
          C1*PowerSeries.coeff (j+1) (separatingExactMajorant (j+1)
            (T*‖kernelA kernelReferenceRoot z‖) e c g)) := by
  let S := profileOrderWeight (M : ℝ) (j+1) d
  let Q := PowerSeries.coeff (j+1) (separatingExactMajorant (j+1)
    (T*‖kernelA kernelReferenceRoot z‖) e c g)
  have hS1 : 1 ≤ S := by
    have hlen : (1 : ℝ) ≤ d.length := by exact_mod_cast hd
    dsimp [S,profileOrderWeight]
    nlinarith [Nat.cast_nonneg (α:=ℝ) d.sum,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) (j+1))]
  have hS0 : 0 ≤ S := by linarith
  have hB : 0 ≤ T*‖kernelA kernelReferenceRoot z‖ := mul_nonneg (by linarith) (norm_nonneg _)
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    rw [separatingExactMajorant_coeff]
    apply Finset.sum_nonneg
    intro u hu
    apply Finset.sum_nonneg
    intro s hs
    split_ifs
    · exact mul_nonneg (pow_nonneg hB _) (coeff_mul_nonneg exp_coeff_nonneg
        (coeff_mul_nonneg (coeff_mul_nonneg (coeff_pow_nonneg hc _) (coeff_pow_nonneg hg _)) he) _)
    · exact le_rfl
  have hterm (i : ℕ) (hi : i ∈ Finset.range d.length) (t : ℕ) (ht : t ∈ Finset.range d[i]!) :
      ‖PowerSeries.coeff (j+1) (ComplexCanonical.separatingSeries P kernelReferenceRoot z F (j+1)
        ((WP.HigherOrder.beforeCoordinate d i t)[i]!) ((WP.HigherOrder.beforeCoordinate d i t).eraseIdx i))‖ ≤
      C1*S^(2*(j+1)-1)*Q := by
    let v := WP.HigherOrder.beforeCoordinate d i t
    have hiv : i<v.length := by simpa only [v,beforeCoordinate_length] using Finset.mem_range.mp hi
    have hb := separatingSeries_exact_norm_bound Ω M hM C1 hC1 hmom z hz (j+1) F e c g he hc hg hc0 hg0
      (by intro n hn w hw; exact hprofile n (by omega) w hw)
      (by intro n hn p hp; exact hcusp n (by omega) p hp)
      (by intro n hn p hp; exact hgenus n (by omega) p hp)
      P T hT hsmall (v[i]!) (v.eraseIdx i)
    rw [coordinate_parent_order_weight (M : ℝ) (j+1) v i hiv] at hb
    have hvs : (v.sum : ℝ) ≤ d.sum := by
      exact_mod_cast beforeCoordinate_sum_le d i t (Finset.mem_range.mp hi) (Finset.mem_range.mp ht).le
    have hw : profileOrderWeight (M : ℝ) (j+1) v ≤ S := by
      dsimp only [profileOrderWeight,S]
      rw [show v.length=d.length from beforeCoordinate_length d i t]
      linarith
    have hw0 : 0 ≤ profileOrderWeight (M : ℝ) (j+1) v := by unfold profileOrderWeight; positivity
    apply hb.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw _) hC1) hQ
  have hsum : (∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
      ‖PowerSeries.coeff (j+1) (ComplexCanonical.separatingSeries P kernelReferenceRoot z F (j+1)
        ((WP.HigherOrder.beforeCoordinate d i t)[i]!) ((WP.HigherOrder.beforeCoordinate d i t).eraseIdx i))‖) ≤
      C1*S^(2*j+2)*Q := by
    calc
      _ ≤ ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!, C1*S^(2*(j+1)-1)*Q :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun t ht => hterm i hi t ht))
      _ = (d.sum : ℝ)*(C1*S^(2*(j+1)-1)*Q) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← Finset.sum_mul, sum_range_getElem]
        have hs : (d.map (fun n : ℕ => (n : ℝ))).sum = (d.sum : ℝ) :=
          (map_list_sum (Nat.castAddMonoidHom ℝ) d).symm
        exact congrArg (fun x : ℝ => x*(C1*S^(2*(j+1)-1)*Q)) hs
      _ ≤ S*(C1*S^(2*(j+1)-1)*Q) := mul_le_mul_of_nonneg_right
        (canonical_path_count_le_order_weight (M : ℝ) (Nat.cast_nonneg M) (j+1) d)
        (mul_nonneg (mul_nonneg hC1 (pow_nonneg hS0 _)) hQ)
      _ = C1*S^((2*(j+1)-1)+1)*Q := by rw [pow_succ]; ring
      _ = _ := by rw [show (2*(j+1)-1)+1=2*j+2 by omega]
  have hp := profileAtOrder_linear_plus_separating_exact Ω M hM C1 Amax hC1 hAmax hmom z hz hA j
    F e c g he hc hg hgc hc0 hg0 hprofile hcusp hgenus P d
  apply (hp.trans (add_le_add le_rfl hsum)).trans_eq
  rw [show 2*(j+1)=2*j+2 by omega]
  dsimp [S,Q]
  ring

end WP.V5.PolynomialCertificate.Completion
