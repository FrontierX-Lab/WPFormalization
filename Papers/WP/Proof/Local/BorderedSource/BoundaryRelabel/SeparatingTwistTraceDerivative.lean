import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.AxialTwistTraceReciprocity
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The exact SL holonomy of a word alternating across a separating cuff
has two trace-insertion terms, with opposite crossing signs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Filter
open scoped MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (diagonal_val diagonal_inv)

private def twiceCrossingHolonomy (U V : SL(2,ℝ)) (t : ℝ) : SL(2,ℝ) :=
  U * diagonal t * V * (diagonal t)⁻¹

theorem trace_twiceCrossingHolonomy (U V : SL(2,ℝ)) (t : ℝ) :
    Matrix.trace (twiceCrossingHolonomy U V t).val =
      U 0 0 * V 0 0 + U 1 1 * V 1 1 +
        Real.exp (-t) * (U 0 1 * V 1 0) + Real.exp t * (U 1 0 * V 0 1) := by
  rw [twiceCrossingHolonomy,diagonal_inv,Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,
    diagonal_val,diagonal_val,Matrix.trace_fin_two]
  simp [Matrix.mul_apply,Fin.sum_univ_two]
  have h₁ : (Real.exp (t/2))⁻¹ = Real.exp (-(t/2)) := (Real.exp_neg _).symm
  have h₂ : (Real.exp (-t/2))⁻¹ = Real.exp (-(-t/2)) := (Real.exp_neg _).symm
  rw [h₁,h₂]
  have h₃ : -(-t/2) = t/2 := by ring
  have h₄ : -(t/2) = -t/2 := by ring
  rw [h₃,h₄]
  have ha : Real.exp (t/2) * Real.exp (-t/2) = 1 := by
    rw [← Real.exp_add,show t/2 + -t/2=0 by ring,Real.exp_zero]
  have hb : Real.exp (t/2) * Real.exp (t/2) = Real.exp t := by
    rw [← Real.exp_add,show t/2 + t/2=t by ring]
  have hc : Real.exp (-t/2) * Real.exp (-t/2) = Real.exp (-t) := by
    rw [← Real.exp_add,show -t/2 + -t/2 = -t by ring]
  change _ = U.val 0 0*V.val 0 0+U.val 1 1*V.val 1 1 +
    Real.exp (-t)*(U.val 0 1*V.val 1 0)+Real.exp t*(U.val 1 0*V.val 0 1)
  linear_combination
    (U.val 0 0*V.val 0 0+U.val 1 1*V.val 1 1)*ha +
    (U.val 1 0*V.val 0 1)*hb + (U.val 0 1*V.val 1 0)*hc

theorem hasDerivAt_trace_twiceCrossingHolonomy (U V : SL(2,ℝ)) :
    HasDerivAt (fun t : ℝ => Matrix.trace (twiceCrossingHolonomy U V t).val)
      (U 1 0 * V 0 1 - U 0 1 * V 1 0) 0 := by
  have hPos : HasDerivAt Real.exp 1 0 := by simpa only [Real.exp_zero] using Real.hasDerivAt_exp 0
  have hNeg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    have hp : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
    convert hp.exp using 1
    norm_num
  have h := ((hasDerivAt_const 0 (U 0 0 * V 0 0 + U 1 1 * V 1 1)).add
    (hNeg.mul_const (U 0 1 * V 1 0))).add (hPos.mul_const (U 1 0 * V 0 1))
  rw [funext (trace_twiceCrossingHolonomy U V)]
  convert h using 1
  ring

/-- The physical length derivative for the alternating, doubly-crossing
word uses its actual absolute trace, with the original SL sign retained
exactly once. -/
theorem hasDerivAt_translationLength_twiceCrossingHolonomy (U V : SL(2,ℝ))
    (h : 2 < |Matrix.trace (U*V : SL(2,ℝ)).val|) :
    HasDerivAt (fun t : ℝ => translationLength (twiceCrossingHolonomy U V t))
      (((SignType.sign (Matrix.trace (U*V : SL(2,ℝ)).val) : ℝ) *
        (U 1 0 * V 0 1 - U 0 1 * V 1 0)) /
          Real.sinh (translationLength (U*V) / 2)) 0 := by
  let tr (t : ℝ) := Matrix.trace (twiceCrossingHolonomy U V t).val
  have hZero : diagonal 0 = 1 := by
    apply Subtype.ext
    rw [diagonal_val,Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hTr0 : tr 0 = Matrix.trace (U*V : SL(2,ℝ)).val := by
    change Matrix.trace (U * diagonal 0 * V * (diagonal 0)⁻¹ : SL(2,ℝ)).val = _
    rw [hZero,mul_one,inv_one,mul_one]
  have hPositive : 2 < |tr 0| := by rwa [hTr0]
  have hTr := hasDerivAt_trace_twiceCrossingHolonomy U V
  change HasDerivAt tr _ 0 at hTr
  have hNZ : tr 0 ≠ 0 := by
    intro h0
    norm_num [h0] at hPositive
  have habs := (hasDerivAt_abs hNZ).comp 0 hTr
  have hAr : 1 < |tr 0|/2 := by linarith
  have hProfile := ((Real.hasDerivAt_arcosh hAr).comp 0 (habs.div_const 2)).const_mul 2
  have hEq : (fun t : ℝ => translationLength (twiceCrossingHolonomy U V t)) =ᶠ[𝓝 0]
      (fun t => 2 * Real.arcosh (|tr t|/2)) := by
    have hOpen : ∀ᶠ t in 𝓝 (0:ℝ), 2 < |tr t| :=
      hTr.continuousAt.abs.eventually (isOpen_Ioi.mem_nhds hPositive)
    filter_upwards [hOpen] with t ht
    exact translationLength_eq_arcosh _ ht
  have hHalf : |tr 0| / 2 = Real.cosh (translationLength (U*V) / 2) := by
    rw [hTr0,abs_trace_eq_cosh_translationLength _ h]
    ring
  have hSin : 0 < Real.sinh (translationLength (U*V) / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (translationLength_pos _ h))
  have hRoot : √((|tr 0|/2)^2-1) = Real.sinh (translationLength (U*V) / 2) := by
    rw [hHalf,show Real.cosh (translationLength (U*V)/2)^2 - 1 =
      Real.sinh (translationLength (U*V)/2)^2 by
        linarith only [Real.cosh_sq_sub_sinh_sq (translationLength (U*V)/2)],
      Real.sqrt_sq_eq_abs,abs_of_pos hSin]
  have hd := hProfile.congr_of_eventuallyEq hEq
  convert hd using 1
  rw [hRoot,hTr0]
  field_simp

#print axioms hasDerivAt_translationLength_twiceCrossingHolonomy

end WP.V5.BoundaryRelabelProposal
