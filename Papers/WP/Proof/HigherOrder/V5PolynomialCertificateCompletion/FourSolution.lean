import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.FourSubstitution
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.ScalarAnalytic
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.PositiveComparison

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open WP.Majorant WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining PowerSeries

def tailFour (a : FourSeries) : Fin 4 → PowerSeries ℝ :=
  ![a .profile-1,a .cusp-1,a .genus-1,a .descent-1]

theorem unitFour_tailFour (a : FourSeries) : unitFour (tailFour a)=a := by
  funext row
  cases row <;> simp [unitFour,tailFour,rowIndex]

theorem tailFour_zero (a : FourSeries) (ha : ∀ row,constantCoeff (a row)=1) : WP.zeroConstant (tailFour a) := by
  intro i
  fin_cases i <;> simp [tailFour,PowerSeries.coeff_zero_eq_constantCoeff,ha]

theorem unitFour_positive (U : Fin 4 → PowerSeries ℝ) (hU : ∀ i n, 0 ≤ PowerSeries.coeff n (U i)) :
    ∀ row, psPositive (unitFour U row) := fun _row => psPositive_add psPositive_one (hU _)

theorem unitFour_geometric (U : Fin 4 → PowerSeries ℝ) (hU0 : WP.zeroConstant U)
    (hU : ∀ i n, 0 ≤ PowerSeries.coeff n (U i)) (C B : ℝ) (hC : 0<C) (hB : 0<B)
    (hb : ∀ i n, PowerSeries.coeff n (U i) ≤ C*B^n) :
    ∀ row n, ‖PowerSeries.coeff n (unitFour U row)‖ ≤ (C+1)*B^n := by
  intro row n
  rw [Real.norm_eq_abs,abs_of_nonneg (unitFour_positive U hU row n)]
  by_cases hn : n=0
  · subst n
    simp only [unitFour,map_add,pow_zero,mul_one]
    rw [hU0 (rowIndex row)]
    norm_num
    linarith
  · simp only [unitFour,map_add,PowerSeries.coeff_one,ite_eq_right hn,zero_add]
    exact (hb _ n).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hB.le n))

theorem unitFour_genus_le_descent (b : ℝ) (hb : 1 ≤ b)
    (U : Fin 4 → PowerSeries ℝ) (hU0 : WP.zeroConstant U)
    (hU : ∀ i n, 0 ≤ PowerSeries.coeff n (U i))
    (hsys : CoefficientFourSystem b (unitFour U)) :
    ∀ n, PowerSeries.coeff n (unitFour U .genus) ≤ PowerSeries.coeff n (unitFour U .descent) := by
  let E := unitFour U
  have hC : psPositive (E .cusp) := unitFour_positive U hU .cusp
  have hH : psPositive (E .genus) := unitFour_positive U hU .genus
  have hd : (2 : PowerSeries ℝ)-E .cusp=1-U 1 := by dsimp [E,unitFour,rowIndex]; ring
  have hR : psPositive ((2-E .cusp)⁻¹) := by
    rw [hd]
    exact geometric_inverse_nonnegative (U 1) (by simpa only [← PowerSeries.coeff_zero_eq_constantCoeff] using hU0 1) (hU 1)
  have hT : psPositive (formalExp 1) := by rw [formalExp_one]; exact exp_coeff_nonneg
  have hK : psPositive (formalExp 1*E .cusp*(2-E .cusp)⁻¹) := psPositive_mul (psPositive_mul hT hC) hR
  have hK0 : constantCoeff (formalExp 1*E .cusp*(2-E .cusp)⁻¹)=1 := by
    rw [hd,formalExp_one]
    have hU01 : constantCoeff (U 1)=0 := by simpa only [← PowerSeries.coeff_zero_eq_constantCoeff] using hU0 1
    change constantCoeff ((exp ℝ)*unitFour U .cusp*(1-U 1)⁻¹)=1
    simp [hsys.1 .cusp,hU01,PowerSeries.constantCoeff_inv]

  have hHK : psLe (E .genus) (formalExp 1*E .genus*E .cusp*(2-E .cusp)⁻¹) := by
    have hh := psLe_mul hH psPositive_one (psLe_refl (E .genus)) (psLe_one_of_unit hK hK0)
    simpa only [mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using hh
  intro n
  by_cases hn : n=0
  · subst n
    simp only [PowerSeries.coeff_zero_eq_constantCoeff,hsys.1,le_refl]
  · have hG := congrArg (PowerSeries.coeff n) hsys.2.2.2.2
    simp only [map_add,PowerSeries.coeff_one,ite_eq_right hn,zero_add,PowerSeries.coeff_C_mul,map_sub,sub_zero] at hG
    rw [hG]
    have hprod := psPositive_mul (psPositive_mul (psPositive_mul hT hH) hC) hR n
    exact (hHK n).trans (le_mul_of_one_le_left hprod hb)

theorem exact_four_solution (b : ℝ) (hb : 1 ≤ b) :
    ∃ star : FourSeries, CoefficientFourSystem b star ∧
      (∀ other, CoefficientFourSystem b other → other=star) ∧
      FourSeriesAnalyticNearZero star ∧
      (∀ row n, 0 ≤ PowerSeries.coeff n (star row)) ∧
      (∃ C B : ℝ, 0<C ∧ 0<B ∧ ∀ row n, PowerSeries.coeff n (star row) ≤ C*B^n) ∧
      ∀ n, PowerSeries.coeff n (star .genus) ≤ PowerSeries.coeff n (star .descent) := by
  obtain ⟨r,hr,hconv⟩ := exactFourMap_convergent b hb
  obtain ⟨U,hU0,hfixed,hunique,hU,C,ρ,hC,hρ,hbound,_hsum,_hdom⟩ :=
    analytic_majorant_proof 4 (exactFourMap b) (exactFourMap_positive b (by linarith))
      (exactFourMap_zero b) (exactFourMap_triangular b) ⟨r,hr,hconv⟩
  have hsys := (unitFour_system_iff b U hU0).2 hfixed
  have hbnd := unitFour_geometric U hU0 hU C ρ⁻¹ hC (inv_pos.mpr hρ) hbound
  refine ⟨unitFour U,hsys,?_,?_,unitFour_positive U hU,?_,unitFour_genus_le_descent b hb U hU0 hU hsys⟩
  · intro other hother
    have hz := tailFour_zero other hother.1
    have hfix : WP.formalFixedPoint (exactFourMap b) (tailFour other) := by
      apply (unitFour_system_iff b (tailFour other) hz).1
      rw [unitFour_tailFour]
      exact hother
    have he := hunique (tailFour other) hz hfix
    rw [← unitFour_tailFour other,he]
  · refine ⟨(ρ⁻¹)⁻¹,inv_pos.mpr (inv_pos.mpr hρ),?_⟩
    intro row
    exact geometric_series_analytic _ (C+1) ρ⁻¹ (by linarith) (inv_pos.mpr hρ) (hbnd row)
  · exact ⟨C+1,ρ⁻¹,by linarith,inv_pos.mpr hρ,fun row n => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbnd row n)⟩

end WP.V5.PolynomialCertificate.Completion
