import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.FourMap
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.MVSubstitution
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.ExactDescent

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open WP.Majorant WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem mvSubstitution_exp (U : Fin 4 → PowerSeries ℝ) (hU) :
    mvSubstitution U hU mvExp = PowerSeries.exp ℝ := by
  unfold mvSubstitution mvExp
  rw [MvPowerSeries.substAlgHom_apply, PowerSeries.subst_toMvPowerSeries (MvPowerSeries.hasSubst_of_constantCoeff_zero (a := argumentSeries U)
    (by intro s; change PowerSeries.constantCoeff (argumentSeries U s)=0; rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact argumentSeries_zero U hU s))]
  exact PowerSeries.X_subst _

theorem mvSubstitution_var (U : Fin 4 → PowerSeries ℝ) (hU) (i : Fin 4) :
    mvSubstitution U hU (mvVar i) = U i := mvSubstitution_X U hU (some i)

theorem mvSubstitution_unit (U : Fin 4 → PowerSeries ℝ) (hU) (i : Fin 4) :
    mvSubstitution U hU (mvUnit i) = 1+U i := by
  rw [mvUnit,map_add,map_one,mvSubstitution_var]

theorem mvSubstitution_loss (U : Fin 4 → PowerSeries ℝ) (hU) (b : ℝ) :
    mvSubstitution U hU (mvLoss b) = coefficientLoss b (1+U 1) (1+U 3) := by
  simp only [mvLoss,map_mul,map_pow,mvSubstitution_C,mvSubstitution_unit,mvSubstitution_X,
    argumentSeries,coefficientLoss]

def rowIndex : FourRow → Fin 4
  | .profile => 0 | .cusp => 1 | .genus => 2 | .descent => 3
def unitFour (U : Fin 4 → PowerSeries ℝ) : FourSeries := fun row => 1+U (rowIndex row)

def fourTailExpression (b : ℝ) (a : FourSeries) : Fin 4 → PowerSeries ℝ := ![
  C b*formalExp 1*a .profile*(PowerSeries.X*a .cusp*a .descent+
    (coefficientLoss b (a .cusp) (a .descent))^2*(1-coefficientLoss b (a .cusp) (a .descent))⁻¹),
  C b*(formalExp 1*a .profile-1),
  C b*(a .profile-1)+C b*formalExp 1*coefficientLoss b (a .cusp) (a .descent)*
    (1-coefficientLoss b (a .cusp) (a .descent))⁻¹,
  C b*(formalExp 1*a .genus*a .cusp*(2-a .cusp)⁻¹-1)]

theorem rational_unit_expansion (T h v : PowerSeries ℝ) (hv : PowerSeries.coeff 0 v=0) :
    (T-1)+T*h+2*T*v*(1+h)*(1-v)⁻¹ = T*(1+h)*(1+v)*(1-v)⁻¹-1 := by
  have hinv := PowerSeries.mul_inv_cancel (1-v) (by
    rw [map_sub,map_one,← coeff_zero_eq_constantCoeff,hv]; norm_num)
  linear_combination -T*(1+h)*hinv

theorem mvSubstitution_fourMap (b : ℝ) (U : Fin 4 → PowerSeries ℝ) (hU) (i : Fin 4) :
    mvSubstitution U hU (exactFourMap b i) = fourTailExpression b (unitFour U) i := by
  have hQ : MvPowerSeries.constantCoeff (1-mvLoss b)=1 := by simp [mvLoss_zero]
  have hV : MvPowerSeries.constantCoeff (1-mvVar 1)=1 := by simp [mvVar]
  fin_cases i
  · simp only [exactFourMap,fourTailExpression,Matrix.cons_val_zero, Fin.reduceFinMk, map_mul,map_add,map_pow,map_sub,map_one,
      mvSubstitution_C,mvSubstitution_exp,mvSubstitution_unit,mvSubstitution_X,argumentSeries,
      mvSubstitution_inverse U hU _ hQ,mvSubstitution_loss,unitFour,rowIndex,formalExp_one]
  · simp only [exactFourMap,fourTailExpression,Fin.reduceFinMk, Matrix.cons_val, map_mul,map_add,map_sub,map_one,
      mvSubstitution_C,mvSubstitution_exp,mvSubstitution_var,unitFour,rowIndex,formalExp_one]
    ring
  · simp only [exactFourMap,fourTailExpression,Fin.reduceFinMk, Matrix.cons_val, map_mul,map_add,map_sub,map_one,
      mvSubstitution_C,mvSubstitution_exp,mvSubstitution_inverse U hU _ hQ,mvSubstitution_var,mvSubstitution_loss,unitFour,rowIndex,formalExp_one]
    ring
  · simp only [exactFourMap,fourTailExpression,Fin.reduceFinMk, Matrix.cons_val, map_mul,map_add,map_sub,map_one,
      mvSubstitution_C,mvSubstitution_exp,mvSubstitution_unit,mvSubstitution_var,
      mvSubstitution_inverse U hU _ hV,unitFour,rowIndex,formalExp_one]
    have hden : (2 : PowerSeries ℝ)-(1+U 1)=1-U 1 := by ring
    rw [hden]
    change C b*(((PowerSeries.exp ℝ)-1)+(PowerSeries.exp ℝ)*U 2+C 2*(PowerSeries.exp ℝ)*U 1*(1+U 2)*(1-U 1)⁻¹)=_
    rw [show C (2 : ℝ)=(2 : PowerSeries ℝ) from map_ofNat C 2]
    rw [rational_unit_expansion _ _ _ (hU 1)]

theorem unitFour_system_iff (b : ℝ) (U : Fin 4 → PowerSeries ℝ)
    (hU : ∀ i, PowerSeries.coeff 0 (U i)=0) :
    CoefficientFourSystem b (unitFour U) ↔ WP.formalFixedPoint (exactFourMap b) U := by
  have heval (i) := mvSubstitution_fourMap b U hU i
  constructor
  · rintro ⟨_hconst,hE,hC,hH,hG⟩
    have hseries (i : Fin 4) : U i=fourTailExpression b (unitFour U) i := by
      fin_cases i
      · exact add_left_cancel hE
      · exact add_left_cancel hC
      · apply add_left_cancel (a := (1 : PowerSeries ℝ))
        simpa only [unitFour,rowIndex,fourTailExpression,Matrix.cons_val,Fin.reduceFinMk,add_assoc] using hH
      · exact add_left_cancel hG
    intro i j
    rw [← mvSubstitution_coeff (exactFourMap b i) U hU j,heval,← hseries i]
  · intro hfixed
    have hseries (i) : U i=fourTailExpression b (unitFour U) i := by
      ext j
      rw [hfixed i j,← mvSubstitution_coeff (exactFourMap b i) U hU j,heval]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro row
      simp only [unitFour,map_add,map_one,← coeff_zero_eq_constantCoeff,hU,add_zero]
    · simpa only [unitFour,rowIndex,fourTailExpression,Matrix.cons_val,Fin.reduceFinMk] using congrArg (fun f : PowerSeries ℝ => 1+f) (hseries 0)
    · simpa only [unitFour,rowIndex,fourTailExpression,Matrix.cons_val,Fin.reduceFinMk] using congrArg (fun f : PowerSeries ℝ => 1+f) (hseries 1)
    · simpa only [fourTailExpression,unitFour,rowIndex,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val,Fin.reduceFinMk,add_assoc]
        using congrArg (fun f : PowerSeries ℝ => 1+f) (hseries 2)
    · simpa only [unitFour,rowIndex,fourTailExpression,Matrix.cons_val,Fin.reduceFinMk] using congrArg (fun f : PowerSeries ℝ => 1+f) (hseries 3)

end WP.V5.PolynomialCertificate.Completion
