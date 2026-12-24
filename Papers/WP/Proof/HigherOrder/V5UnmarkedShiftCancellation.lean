import Papers.WP.Proof.HigherOrder.CuspRemainderIdentity

/-! The actual child-complexity substitution and the original parent shift
cancel as formal power series. No asymptotic estimate is an input. -/
noncomputable section
open Set PowerSeries
namespace WP.HigherOrder.V5
lemma subst_inverse_of_constant_ne_zero (f b : Series)
    (hb : constantCoeff b = 0) (hf : constantCoeff f ≠ 0) :
    (f⁻¹).subst b = (f.subst b)⁻¹ := by
  have hsub : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero' hb
  have hfb : constantCoeff (f.subst b) ≠ 0 := by
    change MvPowerSeries.constantCoeff (f.subst b) ≠ 0
    simpa only [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hb,
      Algebra.algebraMap_self, RingHom.id_apply] using hf
  apply (PowerSeries.eq_inv_iff_mul_eq_one hfb).2
  rw [←PowerSeries.coe_substAlgHom hsub,←map_mul,PowerSeries.inv_mul_cancel f hf,map_one]

lemma shiftVariable_neg_one_subst_one :
    (shiftVariable (-1)).subst (shiftVariable 1) = (PowerSeries.X : Series) := by
  let b : Series := shiftVariable 1
  have hb : constantCoeff b = 0 := shiftVariable_constant 1
  have hsub : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero' hb
  have hden : constantCoeff (1-PowerSeries.X : Series) ≠ 0 := by simp
  have hprod : (1+b)*(1-PowerSeries.X) = (1:Series) := by
    dsimp only [b,shiftVariable]
    have he := PowerSeries.inv_mul_cancel (1-PowerSeries.X : Series) hden
    calc
      ((1:Series)+PowerSeries.X*(1-C 1*PowerSeries.X)⁻¹)*(1-PowerSeries.X) =
        (1-PowerSeries.X)+PowerSeries.X*((1-PowerSeries.X)⁻¹*(1-PowerSeries.X)) := by
          simp only [map_one,one_mul]; ring
      _ = 1 := by rw [he]; ring
  have hbone : constantCoeff (1+b) ≠ 0 := by simp [hb]
  have hinv : (1+b)⁻¹ = (1-PowerSeries.X : Series) := by
    calc
      (1+b)⁻¹ = (1+b)⁻¹*((1+b)*(1-PowerSeries.X)) := by rw [hprod,mul_one]
      _ = 1-PowerSeries.X := by rw [←mul_assoc,PowerSeries.inv_mul_cancel _ hbone,one_mul]
  have hrewrite : (1-C (-1)*PowerSeries.X : Series) = 1+PowerSeries.X := by simp
  change (PowerSeries.X*(1-C (-1)*PowerSeries.X)⁻¹ : Series).subst b = PowerSeries.X
  rw [PowerSeries.subst_mul hsub,PowerSeries.subst_X hsub,hrewrite,
    subst_inverse_of_constant_ne_zero _ b hb (by simp)]
  have hplus : (1+PowerSeries.X : Series).subst b = 1+b := by
    rw [←PowerSeries.coe_substAlgHom hsub,map_add,map_one,PowerSeries.substAlgHom_X]
  rw [hplus,hinv]
  dsimp only [b,shiftVariable]
  simp only [map_one,one_mul]
  rw [mul_assoc,PowerSeries.inv_mul_cancel _ hden,mul_one]

lemma complexityShift_one_neg_one (f : Series) :
    complexityShift 1 (complexityShift (-1) f) = f := by
  unfold complexityShift
  rw [PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' (shiftVariable_constant (-1)))
    (PowerSeries.HasSubst.of_constantCoeff_zero' (shiftVariable_constant 1)),
    shiftVariable_neg_one_subst_one]
  exact PowerSeries.X_subst f

lemma complexityShift_coefficientSum (c : ℝ) (f : ℕ → Series)
    (hf : ∀ i, Summable (fun l => PowerSeries.coeff i (f l))) :
    complexityShift c (coefficientSum f) = coefficientSum (fun l => complexityShift c (f l)) := by
  ext n
  simp only [complexityShift_coeff_sum,coefficientSum_coeff]
  have hs : ∀ i ∈ Finset.range (n+1), Summable (fun l : ℕ =>
      PowerSeries.coeff i (f l)*PowerSeries.coeff (n-i) (((1-C c*PowerSeries.X : Series)⁻¹)^i)) :=
    fun i hi => (hf i).mul_right _
  rw [Summable.tsum_finsetSum hs]
  apply Finset.sum_congr rfl
  intro i hi
  exact (tsum_mul_right).symm

end WP.HigherOrder.V5
