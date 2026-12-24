import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingMeasuredNegativeCoefficients
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedBounds

/-! The original signed Green band coefficients determine the moving
pole matrix and the same reduced graph has a compact spectral majorant. -/

noncomputable section
set_option autoImplicit false

open Set Filter InnerProductSpace
open scoped Topology NNReal UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.ModelZeta
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Spectral.FunnelEnergyProof

/-- The residue of the same original closed graph has continuous
physical compact-band coefficients even when the model opens. -/
theorem continuous_actual_pole_coefficient_from_signed_green
    {T : Type*} [TopologicalSpace T] (s : T → ℝ≥0) (hs : Continuous s)
    (u v : ∀ t : T, normalSourceHilbert literalNormalSourceFamily (s t))
    (M : ℝ) (hM₀ : 0 ≤ M) (hM : ∀ t, ‖u t‖ * ‖v t‖ ≤ M)
    (hPair : Continuous (fun t => inner ℂ (u t) (v t)))
    (hSigned : ∀ r w : ℝ, 1 < r → 1 < w → Continuous (fun t =>
      let A := normalSourceOperator literalNormalSourceFamily (s t)
      inner ℂ (u t) (partialResolvent A ((r : ℂ) * (1 - (r : ℂ))) (v t) -
        partialResolvent A ((w : ℂ) * (1 - (w : ℂ))) (v t)))) :
    Continuous (fun t => inner ℂ (u t) (normalSourcePoleProjection literalNormalSourceFamily (s t)
      (v t))) := by
  let F := literalNormalSourceFamily
  let w : RightSpectralParameter := ⟨2,by norm_num [rightHalfPlane]⟩
  let d (t : T) : ℂ := (modelEnergy (s t).val : ℂ) - w.val * (1 - w.val)
  have hD : Continuous d :=
    (Complex.continuous_ofReal.comp ((literal_modelEnergy_continuous.comp continuous_subtype_val).comp hs)).sub
      continuous_const
  have hNegative := continuous_actual_negative_coefficient_from_signed_green s u v
    M hM₀ hM hSigned 2 (by norm_num)
  have hQ := (continuous_actual_reduced_coefficient_from_signed_green s hs u v M hM₀ hM hPair hSigned).comp
    (continuous_id.prodMk (show Continuous (fun _ : T => w) from continuous_const))
  have hCont := hD.mul (hNegative.sub hQ)
  apply hCont.congr
  intro t
  have hW : w.val * (1 - w.val) = (-2 : ℂ) := by norm_num [w]
  have hμ : 0 ≤ modelEnergy (s t).val := by
    rcases lt_or_eq_of_le (s t).property with hp | he
    · exact (modelEnergy_positive _ hp).le
    · rw [← he,modelEnergy_at_zero]
  have hNe : w.val * (1 - w.val) ≠ (modelEnergy (s t).val : ℂ) := by
    rw [hW]
    intro h
    have h' := congrArg Complex.re h
    norm_num at h'
    have he : (0 : ℝ) ≤ -2 := hμ.trans_eq h'.symm
    norm_num at he
  have hEq := ((normalSourceReducedResolvent_spec F (s t)).2.2.2.2 w.val w.property hNe).2
  change d t * (inner ℂ (u t) (partialResolvent (normalSourceOperator F (s t))
    (w.val * (1-w.val)) (v t)) - inner ℂ (u t) (normalSourceReducedResolvent F (s t) w.val (v t))) = _
  rw [hEq,add_apply,inner_add_right,add_sub_cancel_right,
    smul_apply,inner_smul_right,← mul_assoc,
    show (modelEnergy (s t).val : ℂ) - w.val * (1-w.val) = d t from rfl,
    mul_inv_cancel₀ (sub_ne_zero.mpr hNe.symm),one_mul]

end WP.V5.Spectral.SchulzeExact
