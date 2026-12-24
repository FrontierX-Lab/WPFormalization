import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedTraceMonotonicity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPinchingClass

/-! On the original two-parabolic group, every hyperbolic word has period at least s/2. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups NNReal
namespace WP.V5.Spectral.SchulzeExact
open FreeGroup WP.V5.Task2.CriticalMoving MarkedTrace
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWordProof
open WP.V5.Spectral.FunnelWaistBorel WP.Geometry.HyperbolicModel.Axial.Classification

open private transition transitionProduct transition_nonneg transitionProduct_nonneg
  trace_transitionProduct from Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedTraceMatrixCore
open private sourceWord_val sourceHom_trace_of_cyclic_representative from
  Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedTraceMonotonicity

set_option maxHeartbeats 1200000 in
-- Compare the two diagonal entries of the nonnegative 2 by 2 transition product.
private theorem trace_product_alternative (w : ℝ) (hw : 2 ≤ w) (q : Letter) (l : List Letter) :
    let N := transitionProduct w q l
    1 ≤ N 0 0 ∧ 1 ≤ N 1 1 ∧
      ((N 0 0 = 1 ∧ N 1 1 = 1 ∧ N 1 0 = 0) ∨ w - 1 ≤ N 0 0) := by
  induction l with
  | nil => norm_num [transitionProduct]
  | cons p l ih =>
    let N := transitionProduct w q l
    let M := transition w p (l.headD q)
    obtain ⟨h00, h11, hor⟩ := ih
    have h10 : 0 ≤ N 1 0 := transitionProduct_nonneg w hw q l 1 0
    have h01 : 0 ≤ N 0 1 := transitionProduct_nonneg w hw q l 0 1
    have hp : 0 ≤ M 0 1 * N 1 0 :=
      mul_nonneg (transition_nonneg w hw _ _ 0 1) h10
    have hq : 0 ≤ M 1 0 * N 0 1 :=
      mul_nonneg (transition_nonneg w hw _ _ 1 0) h01
    change 1 ≤ N 0 0 at h00
    change 1 ≤ N 1 1 at h11
    have hm : M 1 1 = 1 := by simp [M, transition]; split <;> rfl
    have ht : 1 ≤ (M * N) 1 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hm, one_mul]
      exact le_add_of_nonneg_of_le hq h11
    refine ⟨?_, ht, ?_⟩
    · change 1 ≤ (M * N) 0 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hm0 : 1 ≤ M 0 0 := by
        dsimp only [M, transition]
        split
        · exact le_rfl
        · change 1 ≤ w - 1
          linarith
      exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hm0 h00) hp
    · by_cases h : p.1 = (l.headD q).1
      · rcases hor with ⟨ha, hb, hc⟩ | ha
        · left
          simp [transitionProduct, transition, h, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc]
        · right
          change w - 1 ≤ (M * N) 0 0
          rw [Matrix.mul_apply, Fin.sum_univ_two,
            show M 0 0 = 1 by simp [M, transition, h], one_mul]
          exact le_add_of_le_of_nonneg ha hp
      · right
        change w - 1 ≤ (M * N) 0 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, show M 0 0 = w - 1 by
          dsimp only [M, transition]
          split
          · contradiction
          · rfl]
        exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by linarith) h00) hp

theorem original_hyperbolic_word_trace_ge_width (w : ℝ) (hw : 2 ≤ w) (g : FreeGroup Bool)
    (h : 2 < |Matrix.trace (sourceHom w g).val|) : w ≤ |Matrix.trace (sourceHom w g).val| := by
  rw [sourceHom_trace_of_cyclic_representative, sourceWord_val] at h ⊢
  have hr := reduceCyclically.isCyclicallyReduced (FreeGroup.isReduced_toWord (x := g))
  cases he : reduceCyclically g.toWord with
  | nil =>
    rw [he] at h
    norm_num [matrixWord, Matrix.trace, Fin.sum_univ_two] at h
  | cons p l =>
    rw [he] at hr h
    rw [← trace_transitionProduct w hw p l hr, Matrix.trace, Fin.sum_univ_two] at h ⊢
    obtain ⟨_, h11, hor⟩ := trace_product_alternative w hw p (p :: l)
    simp only [Matrix.diag_apply] at h ⊢
    rcases hor with ⟨ha, hb, _⟩ | ha <;> linarith

theorem original_active_class_waist_bound (s : ℝ≥0) (C : WordClass) (h : Active (s : ℝ) C) :
    (s : ℝ) ≤ 2 * classLength (s : ℝ) C := by
  let v := |Matrix.trace (wordMatrix (s : ℝ) (classWord C)).val|
  have ht : 2 * Real.cosh ((s : ℝ) / 4) ≤ v :=
    original_hyperbolic_word_trace_ge_width _ (sourceParameter_le s) (classWord C) h.2
  have hv : 2 < v := h.2
  have he := (Real.arcosh_le_arcosh (Real.cosh_pos ((s : ℝ) / 4))
    (show 0 < v / 2 by linarith)).mpr (by linarith)
  rw [Real.arcosh_cosh (by positivity)] at he
  change (s : ℝ) ≤ 2 * (2 * Real.arcosh (v / 2))
  linarith

end WP.V5.Spectral.SchulzeExact
