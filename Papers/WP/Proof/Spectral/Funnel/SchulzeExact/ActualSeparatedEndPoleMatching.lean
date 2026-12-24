import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedData

/-! The factorized end comparison has the exact residue of the original
waist Laplacian, localized by the two actual end restrictions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set ContinuousLinearMap
open scoped NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.ModelZeta
open WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next

private abbrev SpectralPoint := {z : ℂ // z ∈ rightHalfPlane (1 / 2)}

private theorem spectral_image_ne_real (z : SpectralPoint) (hz : z.val.im ≠ 0) (v : ℝ) :
    z.val * (1 - z.val) ≠ (v : ℂ) := by
  intro he
  have hImag := congrArg Complex.im he
  have hRe : (1 / 2 : ℝ) < z.val.re := z.property
  have hf : 1 - 2 * z.val.re ≠ 0 := by linarith
  apply mul_ne_zero hz hf
  simp only [Complex.mul_im,Complex.sub_im,Complex.sub_re,Complex.one_im,
    Complex.one_re,Complex.ofReal_im] at hImag
  linear_combination hImag

private theorem sandwich_shift {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (R Q P : H →L[ℂ] H) (L : H →L[ℂ] E) (U : E →L[ℂ] H)
    {a : ℂ} (ha : a ≠ 0) (hR : R = a⁻¹ • P + Q) :
    a • L.comp (R.comp U) = L.comp (P.comp U) + a • L.comp (Q.comp U) := by
  rw [hR,add_comp,comp_add,smul_comp,comp_smul,smul_add,smul_smul,mul_inv_cancel₀ ha,one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Clearing the pole on the dense nonreal arguments identifies the
original localized eigenprojection with the residue of the two end factors.
The comparison model has its own pole-free continuous resolvent. -/
theorem actual_separated_end_pole_operator_eq (F : NormalSourceFamily) (s : ℝ≥0)
    (p : SpectralPoint) (hp : p.val * (1 - p.val) = (modelEnergy s.val : ℂ))
    (L : normalSourceHilbert F s →L[ℂ] E) (U : E →L[ℂ] normalSourceHilbert F s)
    (K : SpectralPoint → normalSourceHilbert F s →L[ℂ] E)
    (V : SpectralPoint → E →L[ℂ] normalSourceHilbert F s)
    (S : SpectralPoint → E →L[ℂ] E) (hK : Continuous K) (hV : Continuous V)
    (hS : Continuous S)
    (hFactor : ∀ z : SpectralPoint, z.val.im ≠ 0 →
      let R := partialResolvent (normalSourceOperator F s) (z.val * (1 - z.val))
      L.comp (R.comp U) - S z = (K z).comp (R.comp (V z))) :
    L.comp ((normalSourcePoleProjection F s).comp U) =
      (K p).comp ((normalSourcePoleProjection F s).comp (V p)) := by
  let P := normalSourcePoleProjection F s
  let Q (z : SpectralPoint) := normalSourceReducedResolvent F s z.val
  let δ (z : SpectralPoint) : ℂ := (modelEnergy s.val : ℂ) - z.val * (1 - z.val)
  let A (z : SpectralPoint) := L.comp (P.comp U) + δ z • (L.comp ((Q z).comp U) - S z)
  let B (z : SpectralPoint) := (K z).comp (P.comp (V z)) + δ z • (K z).comp ((Q z).comp (V z))
  have hSpec := normalSourceReducedResolvent_spec F s
  have hQ : Continuous Q := hSpec.2.2.2.1.continuousOn.domRestrict
  have hδ : Continuous δ := continuous_const.sub
    (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))
  have hA : Continuous A := continuous_const.add
    (hδ.smul ((continuous_const.clm_comp (hQ.clm_comp continuous_const)).sub hS))
  have hB : Continuous B := (hK.clm_comp (continuous_const.clm_comp hV)).add
    (hδ.smul (hK.clm_comp (hQ.clm_comp hV)))
  have hEq : EqOn A B {z : SpectralPoint | z.val.im ≠ 0} := by
    intro z hz
    have hz' : z.val.im ≠ 0 := hz
    have hNe := spectral_image_ne_real z hz' (modelEnergy s.val)
    have hδz : δ z ≠ 0 := sub_ne_zero.mpr hNe.symm
    have hR := (hSpec.2.2.2.2 z.val z.property hNe).2
    let R := partialResolvent (normalSourceOperator F s) (z.val * (1 - z.val))
    have hScaled := congrArg (fun Fz : E →L[ℂ] E => δ z • Fz) (hFactor z hz')
    change δ z • (L.comp (R.comp U) - S z) = δ z • (K z).comp (R.comp (V z)) at hScaled
    rw [smul_sub,sandwich_shift R (Q z) P L U hδz hR,
      sandwich_shift R (Q z) P (K z) (V z) hδz hR] at hScaled
    change A z = B z
    simp only [A,B,smul_sub]
    rw [← add_sub_assoc]
    exact hScaled
  have hMatch := hEq.closure hA hB (rightSpectralParameter_nonreal_dense p)
  have hδp : δ p = 0 := by
    dsimp only [δ]
    rw [hp,sub_self]
  simpa only [A,B,hδp,zero_smul,add_zero] using hMatch

end WP.V5.Spectral.SchulzeExact
