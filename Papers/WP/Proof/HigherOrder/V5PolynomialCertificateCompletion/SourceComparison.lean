import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.FourSolution
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.PositiveComparison
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.ActualSupremum

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open WP.HigherOrder WP.Majorant WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem loss_positive (b : ℝ) (hb : 0 ≤ b) (C G : PowerSeries ℝ)
    (hC : psPositive C) (hG : psPositive G) : psPositive (coefficientLoss b C G) :=
  psPositive_mul (psPositive_mul (psPositive_mul (psPositive_C b hb) psPositive_X)
    (psPositive_pow hC 2)) (psPositive_pow hG 2)

theorem loss_zero (b : ℝ) (C G : PowerSeries ℝ) : constantCoeff (coefficientLoss b C G)=0 := by
  simp [coefficientLoss]

theorem loss_parameter_mono {b B : ℝ} (hb : 0 ≤ b) (hle : b ≤ B)
    (C G : PowerSeries ℝ) (hC : psPositive C) (hG : psPositive G) :
    psLe (coefficientLoss b C G) (coefficientLoss B C G) :=
  psLe_mul (psPositive_mul (psPositive_mul (psPositive_C b hb) psPositive_X) (psPositive_pow hC 2))
    (psPositive_pow hG 2)
    (psLe_mul (psPositive_mul (psPositive_C b hb) psPositive_X) (psPositive_pow hC 2)
      (psLe_mul (psPositive_C b hb) psPositive_X (psLe_C hle) (psLe_refl _)) (psLe_refl _)) (psLe_refl _)

theorem loss_tail_parameter_mono {b B : ℝ} (hb : 0 ≤ b) (hle : b ≤ B)
    (C G : PowerSeries ℝ) (hC : psPositive C) (hG : psPositive G) (k : ℕ) :
    psLe ((coefficientLoss b C G)^k*(1-coefficientLoss b C G)⁻¹)
      ((coefficientLoss B C G)^k*(1-coefficientLoss B C G)⁻¹) := by
  have hQ := loss_positive b hb C G hC hG
  have hR := loss_positive B (hb.trans hle) C G hC hG
  have hleQ := loss_parameter_mono hb hle C G hC hG
  exact psLe_mul (psPositive_pow hQ k) (geometric_inverse_nonnegative _ (loss_zero b C G) hQ)
    (psLe_pow hQ hleQ k) (psLe_geometric_inverse hQ hR (loss_zero b C G) (loss_zero B C G) hleQ)

theorem barGenus_positive (a : FourSeries) (ha : ∀ row, psPositive (a row)) : psPositive (barGenus a) := by
  intro n
  simp only [barGenus,PowerSeries.coeff_mk]
  exact (ha .genus n).trans (le_max_left _ _)

theorem positive_unit_tail (f : PowerSeries ℝ) (hf : psPositive f) (hf0 : constantCoeff f=1) :
    psPositive (f-1) := by
  intro n
  by_cases hn : n=0
  · subst n
    simp only [map_sub,PowerSeries.coeff_zero_eq_constantCoeff,hf0,map_one,sub_self,le_refl]
  · simpa only [map_sub,PowerSeries.coeff_one,ite_eq_right hn,sub_zero] using hf n

theorem unit_cusp_inverse_positive (c : PowerSeries ℝ) (hc : psPositive c) (hc0 : constantCoeff c=1) :
    psPositive ((2-c)⁻¹) := by
  have hd : (2 : PowerSeries ℝ)-c=1-(c-1) := by ring
  rw [hd]
  exact geometric_inverse_nonnegative _ (by simp [hc0]) (positive_unit_tail c hc hc0)

theorem genus_le_descent_majorant (H c : PowerSeries ℝ) (hH : psPositive H) (hc : psPositive c)
    (hc0 : constantCoeff c=1) : psLe H (formalExp 1*H*c*(2-c)⁻¹) := by
  have hT : psPositive (formalExp 1) := by rw [formalExp_one]; exact exp_coeff_nonneg
  have hK := psPositive_mul (psPositive_mul hT hc) (unit_cusp_inverse_positive c hc hc0)
  have hK0 : constantCoeff (formalExp 1*c*(2-c)⁻¹)=1 := by
    rw [formalExp_one]
    have htwo : constantCoeff (2 : PowerSeries ℝ)=(2 : ℝ) := map_ofNat constantCoeff 2
    norm_num [hc0,PowerSeries.constantCoeff_inv,htwo]
  have hh := psLe_mul hH psPositive_one (psLe_refl H) (psLe_one_of_unit hK hK0)
  simpa only [mul_one,mul_assoc,mul_left_comm,mul_comm] using hh

def barFour (a : FourSeries) : FourSeries
  | .profile => a .profile | .cusp => a .cusp | .genus => a .genus | .descent => barGenus a

theorem barFour_constant (a : FourSeries) (ha : ∀ row, constantCoeff (a row)=1) :
    ∀ row, constantCoeff (barFour a row)=1 := by
  intro row
  cases row
  · exact ha .profile
  · exact ha .cusp
  · exact ha .genus
  · change constantCoeff (barGenus a)=1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [barGenus,PowerSeries.coeff_mk,PowerSeries.coeff_zero_eq_constantCoeff,ha,max_self]

theorem fourMajorantBase_bounds (b1 b2 b3 b4 : ℝ) :
    1 ≤ fourMajorantBase b1 b2 b3 b4 ∧ b1 ≤ fourMajorantBase b1 b2 b3 b4 ∧
      b2 ≤ fourMajorantBase b1 b2 b3 b4 ∧ b3 ≤ fourMajorantBase b1 b2 b3 b4 ∧ b4 ≤ fourMajorantBase b1 b2 b3 b4 := by
  unfold fourMajorantBase
  constructor
  · exact le_max_left _ _
  constructor
  · exact (le_max_left _ _).trans (le_max_right _ _)
  constructor
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  constructor
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem four_inequalities_enlarged (a : FourSeries) (ha : ∀ row, psPositive (a row))
    (ha0 : ∀ row, constantCoeff (a row)=1) (b1 b2 b3 b4 : ℝ)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4)
    (hfour : CoefficientFourInequalities a b1 b2 b3 b4) :
    ∀ i j, 1 ≤ j → PowerSeries.coeff j (tailFour (barFour a) i) ≤
      PowerSeries.coeff j (fourTailExpression (fourMajorantBase b1 b2 b3 b4) (barFour a) i) := by
  let b := fourMajorantBase b1 b2 b3 b4
  obtain ⟨hb,hb1b,hb2b,hb3b,hb4b⟩ := fourMajorantBase_bounds b1 b2 b3 b4
  have hT : psPositive (formalExp 1) := by rw [formalExp_one]; exact exp_coeff_nonneg
  have hG := barGenus_positive a ha
  have hQ1 := loss_positive b1 hb1 (a .cusp) (barGenus a) (ha .cusp) hG
  have hQ3 := loss_positive b3 hb3 (a .cusp) (barGenus a) (ha .cusp) hG
  have hI1 := geometric_inverse_nonnegative _ (loss_zero b1 (a .cusp) (barGenus a)) hQ1
  have hI3 := geometric_inverse_nonnegative _ (loss_zero b3 (a .cusp) (barGenus a)) hQ3
  have hE : psLe (C b1*formalExp 1*a .profile*(PowerSeries.X*a .cusp*barGenus a+
      (coefficientLoss b1 (a .cusp) (barGenus a))^2*(1-coefficientLoss b1 (a .cusp) (barGenus a))⁻¹))
      (fourTailExpression b (barFour a) 0) := by
    exact psLe_mul (psPositive_mul (psPositive_mul (psPositive_C b1 hb1) hT) (ha .profile))
      (psPositive_add (psPositive_mul (psPositive_mul psPositive_X (ha .cusp)) hG)
        (psPositive_mul (psPositive_pow hQ1 2) hI1))
      (psLe_mul (psPositive_mul (psPositive_C b1 hb1) hT) (ha .profile)
        (psLe_mul (psPositive_C b1 hb1) hT (psLe_C hb1b) (psLe_refl _)) (psLe_refl _))
      (psLe_add (psLe_refl _) (loss_tail_parameter_mono hb1 hb1b _ _ (ha .cusp) hG 2))
  have hC : psLe (C b2*formalExp 1*a .profile) (C b*formalExp 1*a .profile) :=
    psLe_mul (psPositive_mul (psPositive_C b2 hb2) hT) (ha .profile)
      (psLe_mul (psPositive_C b2 hb2) hT (psLe_C hb2b) (psLe_refl _)) (psLe_refl _)
  have hH : psLe (C b3*a .profile+C b3*formalExp 1*
      coefficientLoss b3 (a .cusp) (barGenus a)*(1-coefficientLoss b3 (a .cusp) (barGenus a))⁻¹)
      (C b*a .profile+C b*formalExp 1*coefficientLoss b (a .cusp) (barGenus a)*
        (1-coefficientLoss b (a .cusp) (barGenus a))⁻¹) := by
    apply psLe_add (psLe_mul (psPositive_C b3 hb3) (ha .profile) (psLe_C hb3b) (psLe_refl _))
    have hh := psLe_mul (psPositive_mul (psPositive_C b3 hb3) hT) (psPositive_mul hQ3 hI3)
      (psLe_mul (psPositive_C b3 hb3) hT (psLe_C hb3b) (psLe_refl _))
      (by simpa only [pow_one] using loss_tail_parameter_mono hb3 hb3b _ _ (ha .cusp) hG 1)
    simpa only [mul_assoc] using hh
  have hDpos := psPositive_mul (psPositive_mul (psPositive_mul hT (ha .genus)) (ha .cusp))
    (unit_cusp_inverse_positive _ (ha .cusp) (ha0 .cusp))
  have hD := psLe_mul (psPositive_C b4 hb4) hDpos (psLe_C hb4b) (psLe_refl _)
  have hη := genus_le_descent_majorant (a .genus) (a .cusp) (ha .genus) (ha .cusp) (ha0 .cusp)
  intro i j hj
  have hj0 : j ≠ 0 := by omega
  obtain ⟨hEj,hCj,hHj,hDj⟩ := hfour j hj
  fin_cases i
  · simpa only [tailFour,barFour,Matrix.cons_val,Fin.reduceFinMk,map_sub,PowerSeries.coeff_one,ite_eq_right hj0,sub_zero]
      using hEj.trans (hE j)
  · have hh := hCj.trans (hC j)
    simpa only [fourTailExpression,tailFour,barFour,Matrix.cons_val,Fin.reduceFinMk,map_sub,
      PowerSeries.coeff_one,ite_eq_right hj0,sub_zero,PowerSeries.coeff_C_mul,mul_assoc] using hh
  · have hh := hHj.trans (hH j)
    simpa only [fourTailExpression,tailFour,barFour,Matrix.cons_val,Fin.reduceFinMk,map_add,map_sub,
      PowerSeries.coeff_one,ite_eq_right hj0,sub_zero,PowerSeries.coeff_C_mul,mul_assoc] using hh
  · have hζ : PowerSeries.coeff j (a .descent) ≤ b*PowerSeries.coeff j
        (formalExp 1*a .genus*a .cusp*(2-a .cusp)⁻¹) := by
      have hdj : PowerSeries.coeff j (C b4*formalExp 1*a .genus*a .cusp*(2-a .cusp)⁻¹) ≤
          PowerSeries.coeff j (C b*formalExp 1*a .genus*a .cusp*(2-a .cusp)⁻¹) := by
        simpa only [mul_assoc] using hD j
      simpa only [mul_assoc,PowerSeries.coeff_C_mul] using hDj.trans hdj
    have hη' := (hη j).trans (le_mul_of_one_le_left (hDpos j) hb)
    have hh := max_le hη' hζ
    simpa only [fourTailExpression,tailFour,barFour,barGenus,PowerSeries.coeff_mk,Matrix.cons_val,Fin.reduceFinMk,
      map_sub,PowerSeries.coeff_one,ite_eq_right hj0,sub_zero,PowerSeries.coeff_C_mul,mul_assoc] using hh

end WP.V5.PolynomialCertificate.Completion
