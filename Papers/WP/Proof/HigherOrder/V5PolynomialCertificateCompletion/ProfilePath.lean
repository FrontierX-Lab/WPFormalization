import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.LinearBounds

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.HigherOrder.ComplexCanonical WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem profileAtOrder_linear_plus_separating_exact (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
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
    (P : PsiTheory) (d : List ℕ) :
    ‖ComplexCanonical.profileAtOrder P kernelReferenceRoot z F (j+1) d‖ ≤
      (4*C1*Amax)*profileOrderWeight (M : ℝ) (j+1) d^(2*j+2)*
        PowerSeries.coeff j ((PowerSeries.exp ℝ)*(c*g*e)) +
      ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
        ‖PowerSeries.coeff (j+1) (ComplexCanonical.separatingSeries P kernelReferenceRoot z F (j+1)
          ((WP.HigherOrder.beforeCoordinate d i t)[i]!) ((WP.HigherOrder.beforeCoordinate d i t).eraseIdx i))‖ := by
  let B := 4*C1*Amax
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hC1) hAmax
  have hlinear := linearSeries_exact_norm_bound Ω M hM C1 Amax hC1 hAmax hmom z hz hA j
    F e c g he hc hg hgc hc0 hg0 hprofile hcusp hgenus
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  let S:=profileOrderWeight M (j+1) d
  let Q:=PowerSeries.coeff j ((PowerSeries.exp ℝ)*(c*g*e))
  have hS:0≤S:=by dsimp[S,profileOrderWeight];positivity
  have hQ : 0 ≤ Q := coeff_mul_nonneg exp_coeff_nonneg
    (coeff_mul_nonneg (coeff_mul_nonneg hc hg) he) j
  have hterm (i:ℕ) (hi:i∈Finset.range d.length) (t:ℕ) (ht:t∈Finset.range d[i]!) :
      ‖ComplexCanonical.adjacentCoefficient P kernelReferenceRoot z F (j+1) i (WP.HigherOrder.beforeCoordinate d i t)‖≤
        B*S^(2*j+1)*Q+
          ‖PowerSeries.coeff (j+1) (ComplexCanonical.separatingSeries P kernelReferenceRoot z F (j+1)
            ((WP.HigherOrder.beforeCoordinate d i t)[i]!) ((WP.HigherOrder.beforeCoordinate d i t).eraseIdx i))‖ := by
    let v:=WP.HigherOrder.beforeCoordinate d i t
    have hiv:i<v.length:=by simpa only[v,beforeCoordinate_length] using Finset.mem_range.mp hi
    have hlin:=hlinear (v[i]!) (v.eraseIdx i)
    rw[coordinate_parent_order_weight M (j+1) v i hiv] at hlin
    have hvs:(v.sum:ℝ)≤d.sum:=by exact_mod_cast beforeCoordinate_sum_le d i t (Finset.mem_range.mp hi) (Finset.mem_range.mp ht).le
    have hvw:profileOrderWeight M (j+1) v≤S:=by
      dsimp only[profileOrderWeight,S]
      rw[show v.length=d.length from beforeCoordinate_length d i t]
      linarith
    have hvw0:0≤profileOrderWeight M (j+1) v:=by unfold profileOrderWeight;positivity
    have hlin':‖PowerSeries.coeff (j+1) (ComplexCanonical.mergerSeries kernelReferenceRoot z F (v[i]!) (v.eraseIdx i)+
        ComplexCanonical.nonseparatingSeries kernelReferenceRoot z F (v[i]!) (v.eraseIdx i))‖≤B*S^(2*j+1)*Q:=
      hlin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hvw0 hvw _) hB) hQ)
    dsimp only[ComplexCanonical.adjacentCoefficient]
    rw[norm_neg,map_add]
    exact (norm_add_le _ _).trans (add_le_add_left hlin' _)
  have hlookup:(∑i∈Finset.range d.length,(d[i]!:ℝ))=(d.sum:ℝ):=by
    rw[sum_range_getElem]
    exact (map_list_sum (Nat.castAddMonoidHom ℝ) d).symm
  calc ‖ComplexCanonical.profileAtOrder P kernelReferenceRoot z F (j+1) d‖
      ≤ ∑i∈Finset.range d.length,∑t∈Finset.range d[i]!,
          ‖ComplexCanonical.adjacentCoefficient P kernelReferenceRoot z F (j+1) i (WP.HigherOrder.beforeCoordinate d i t)‖:=by
        unfold ComplexCanonical.profileAtOrder
        exact (norm_sum_le _ _).trans
          (Finset.sum_le_sum (fun i hi=>norm_sum_le _ _))
    _ ≤ ∑i∈Finset.range d.length,∑t∈Finset.range d[i]!,
        (B*S^(2*j+1)*Q+‖PowerSeries.coeff (j+1) (ComplexCanonical.separatingSeries P kernelReferenceRoot z F (j+1)
          ((WP.HigherOrder.beforeCoordinate d i t)[i]!) ((WP.HigherOrder.beforeCoordinate d i t).eraseIdx i))‖):=
        Finset.sum_le_sum (fun i hi=>Finset.sum_le_sum (fun t ht=>hterm i hi t ht))
    _ = (d.sum:ℝ)*(B*S^(2*j+1)*Q)+
        ∑i∈Finset.range d.length,∑t∈Finset.range d[i]!,
          ‖PowerSeries.coeff (j+1) (ComplexCanonical.separatingSeries P kernelReferenceRoot z F (j+1)
            ((WP.HigherOrder.beforeCoordinate d i t)[i]!) ((WP.HigherOrder.beforeCoordinate d i t).eraseIdx i))‖ :=by
        simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        rw[←Finset.sum_mul,hlookup]
    _ ≤ _ :=by
      apply add_le_add_left
      have hh:=mul_le_mul_of_nonneg_right
        (canonical_path_count_le_order_weight M hM0 (j+1) d)
        (mul_nonneg (mul_nonneg hB (pow_nonneg hS (2*j+1))) hQ)
      convert! hh using 1; dsimp[S,Q]; simp only[show 2*j+2=(2*j+1)+1 by omega,pow_succ]; ring
end WP.V5.PolynomialCertificate.Completion
