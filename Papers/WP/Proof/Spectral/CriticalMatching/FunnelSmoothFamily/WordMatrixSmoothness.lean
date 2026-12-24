import Papers.WP.Proof.Spectral.Funnel.PingPong.FreeParabolicRepresentation

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups
namespace WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelWordProof

theorem sourceGenerator_entry_smooth (b : Bool) (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun w : ℝ => sourceGenerator w b i j) := by
  cases b
  all_goals simp only [sourceGenerator,Bool.false_eq_true,↓reduceIte]
  all_goals delta parabolicA parabolicB
  all_goals fin_cases i <;> fin_cases j <;> norm_num
  all_goals fun_prop

theorem sourceLetter_entry_smooth (p : Bool×Bool) (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun w : ℝ => sourceLetter w p i j) := by
  rcases p with ⟨b,c⟩
  cases c <;> cases b
  all_goals simp only [sourceLetter,sourceGenerator,Bool.false_eq_true,↓reduceIte,parabolicA_zpow,parabolicB_zpow]
  all_goals delta parabolicA parabolicB
  all_goals fin_cases i <;> fin_cases j <;> norm_num
  all_goals fun_prop

/-- Every fixed word of the ORIGINAL representation has smooth actual
matrix entries. This is not a metric trivialization or surface transport. -/
theorem sourceWord_entry_smooth (l : List (Bool×Bool)) (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun w : ℝ => sourceWord w l i j) := by
  induction l generalizing i j with
  | nil => simp only [sourceWord,List.map_nil,List.prod_nil]; fun_prop
  | cons p l ih =>
    simp only [sourceWord,List.map_cons,List.prod_cons,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply,Fin.sum_univ_two]
    exact ((sourceLetter_entry_smooth p i 0).mul (ih 0 j)).add
      ((sourceLetter_entry_smooth p i 1).mul (ih 1 j))

theorem sourceHom_entry_smooth (a : FreeGroup Bool) (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun w : ℝ => sourceHom w a i j) := by
  simp_rw [sourceHom_toWord]
  exact sourceWord_entry_smooth a.toWord i j

/-- The literal physical-waist parametrization of every original word,
not an arbitrary representation-valued function. -/
theorem physical_word_entry_smooth (a : FreeGroup Bool) (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun s : ℝ => sourceHom (2*Real.cosh (s/4)) a i j) := by
  exact (sourceHom_entry_smooth a i j).comp (by fun_prop)

end WP.V5.Stage1.FunnelSmoothFamily
