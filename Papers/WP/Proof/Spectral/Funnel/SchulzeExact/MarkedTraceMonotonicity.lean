import Papers.WP.Proof.Spectral.Funnel.PingPong.FreeParabolicRepresentation
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedTraceMatrixCore

/-! The monotone cyclic trace calculation applies to the literal A/B words
of the original source group, including the parabolic endpoint. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

open FreeGroup WP.V5.Task2.CriticalMoving MarkedTrace
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWordProof

private theorem sourceLetter_val (w : ℝ) (p : Letter) :
    (sourceLetter w p).val = matrixLetter w p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b
  all_goals
    simp only [sourceLetter,sourceGenerator,Bool.false_eq_true,↓reduceIte,parabolicA_zpow,
      parabolicB_zpow,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [matrixLetter,parabolicA,parabolicB]

private theorem sourceWord_val (w : ℝ) (L : List Letter) :
    (sourceWord w L).val = matrixWord w L := by
  induction L with
  | nil => simp [sourceWord,matrixWord,Matrix.SpecialLinearGroup.coe_one]
  | cons p l ih =>
    rw [sourceWord_cons,Matrix.SpecialLinearGroup.coe_mul,sourceLetter_val,ih] <;> rfl

private theorem sourceHom_trace_of_cyclic_representative (w : ℝ) (g : FreeGroup Bool) :
    Matrix.trace (sourceHom w g).val =
      Matrix.trace (sourceWord w (reduceCyclically g.toWord)).val := by
  let L := reduceCyclically g.toWord
  let q := FreeGroup.mk (reduceCyclically.conjugator g.toWord)
  have hWord : q * FreeGroup.mk L * q⁻¹ = g := by
    dsimp only [q,L]
    rw [inv_mk,mul_mk,mul_mk,reduceCyclically.conj_conjugator_reduceCyclically,FreeGroup.mk_toWord]
  have hM := congrArg (sourceHom w) hWord
  change (sourceHom w) (q * FreeGroup.mk L * q⁻¹) = sourceHom w g at hM
  rw [_root_.map_mul (sourceHom w),_root_.map_mul (sourceHom w),_root_.map_inv (sourceHom w),sourceHom_mk w L] at hM
  rw [← hM,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_mul_cycle,
    ← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one,one_mul]

/-- The absolute trace of every word in the literal A/B generators is
nondecreasing on the full width interval, including its parabolic endpoint. -/
theorem sourceHom_abs_trace_monotone (u w : ℝ) (hu : 2 ≤ u) (huw : u ≤ w) (g : FreeGroup Bool) :
    |Matrix.trace (sourceHom u g).val| ≤ |Matrix.trace (sourceHom w g).val| := by
  rw [sourceHom_trace_of_cyclic_representative,sourceHom_trace_of_cyclic_representative]
  rw [sourceWord_val,sourceWord_val]
  exact matrixWord_abs_trace_monotone u w hu huw _
    (reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord)

end WP.V5.Spectral.SchulzeExact
