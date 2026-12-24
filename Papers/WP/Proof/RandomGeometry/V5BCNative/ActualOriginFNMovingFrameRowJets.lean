import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCuspJetsFromHolonomy

/-! The exact physical cusp and log-lambda jets are local in the
deformation parameter and can be moved through a varying axial frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology MatrixGroups

namespace WP.V5.Brownian.BC

/-- Finite axial poles and physical lower-row scales have the genuine
log-lambda derivative as soon as their nondegeneracy holds locally. -/
theorem actual_origin_fn_local_log_lambda_jets_in_axial_frame
    (A C : ℝ → SL(2, ℝ)) (dx dy ux uy : ℝ)
    (hA : ∀ᶠ t in 𝓝 0, A t 1 0 ≠ 0) (hC : ∀ᶠ t in 𝓝 0, C t 1 0 ≠ 0)
    (hNe : actualOriginCuspRowPosition (A 0) ≠ actualOriginCuspRowPosition (C 0))
    (hX : HasDerivAt (fun t => actualOriginCuspRowPosition (A t)) dx 0)
    (hY : HasDerivAt (fun t => actualOriginCuspRowPosition (C t)) dy 0)
    (hU : HasDerivAt (fun t => actualOriginCuspRowLogScale (A t)) ux 0)
    (hV : HasDerivAt (fun t => actualOriginCuspRowLogScale (C t)) uy 0) :
    HasDerivAt (fun t => Real.log (actualOriginPhysicalLambda (A t) (C t)))
      (actualOriginFiniteLogLambdaVariation (actualOriginCuspRowPosition (A 0))
        (actualOriginCuspRowPosition (C 0)) dx dy ux uy) 0 := by
  let X (t : ℝ) := actualOriginCuspRowPosition (A t)
  let Y (t : ℝ) := actualOriginCuspRowPosition (C t)
  let f (t : ℝ) := Y t - X t
  have hf : HasDerivAt f (dy-dx) 0 := hY.sub hX
  have hf₀ : f 0 ≠ 0 := sub_ne_zero.mpr hNe.symm
  have hEq : ∀ᶠ t in 𝓝 0,
      (fun t => actualOriginCuspRowLogScale (A t) + actualOriginCuspRowLogScale (C t) +
        Real.log (f t)) t = Real.log (actualOriginPhysicalLambda (A t) (C t)) := by
    filter_upwards [hA,hC,hf.continuousAt.eventually_ne hf₀] with t hAt hCt hFt
    have hRead : actualOriginPhysicalLambda (A t) (C t) =
        |A t 1 0| * |C t 1 0| * |f t| := by
      unfold actualOriginPhysicalLambda
      rw [←abs_mul,←abs_mul,←abs_neg (A t 1 0 * C t 1 0 * f t)]
      congr 1
      dsimp only [f,X,Y,actualOriginCuspRowPosition]
      field_simp [hAt,hCt]
      ring
    rw [hRead,Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hAt) (abs_ne_zero.mpr hCt))
      (abs_ne_zero.mpr hFt),Real.log_mul (abs_ne_zero.mpr hAt) (abs_ne_zero.mpr hCt),
      Real.log_abs (f t)]
    rfl
  have hEq' : (fun t => Real.log (actualOriginPhysicalLambda (A t) (C t))) =ᶠ[𝓝 0]
      (fun t => actualOriginCuspRowLogScale (A t) + actualOriginCuspRowLogScale (C t) +
        Real.log (f t)) := hEq.mono fun _ h => h.symm
  have h := ((hU.add hV).add (hf.log hf₀)).congr_of_eventuallyEq hEq'
  exact h

/-- The actual lower-row scale and pole are differentiable in a moving
physical frame, without differentiating a chosen frame for the cusp. -/
theorem actual_origin_fn_cusp_jets_in_moving_frame
    (A E : ℝ → SL(2, ℝ)) (dx du : ℝ)
    (hA : ∀ᶠ t in 𝓝 0, A t 1 0 ≠ 0)
    (hX : HasDerivAt (fun t => actualOriginCuspRowPosition (A t)) dx 0)
    (hU : HasDerivAt (fun t => actualOriginCuspRowLogScale (A t)) du 0)
    (hE : ∀ i j, DifferentiableAt ℝ (fun t => E t i j) 0) (hE₀ : E 0 = 1) :
    ∃ dx' du' : ℝ,
      HasDerivAt (fun t => actualOriginCuspRowPosition (A t * E t)) dx' 0 ∧
      HasDerivAt (fun t => actualOriginCuspRowLogScale (A t * E t)) du' 0 := by
  let x (t : ℝ) := actualOriginCuspRowPosition (A t)
  let u (t : ℝ) := actualOriginCuspRowLogScale (A t)
  let c (t : ℝ) := E t 0 0 - x t * E t 1 0
  let d (t : ℝ) := E t 0 1 - x t * E t 1 1
  have hc : DifferentiableAt ℝ c 0 := (hE 0 0).sub (hX.differentiableAt.mul (hE 1 0))
  have hd : DifferentiableAt ℝ d 0 := (hE 0 1).sub (hX.differentiableAt.mul (hE 1 1))
  have hc₀ : c 0 ≠ 0 := by
    dsimp only [c]
    rw [hE₀]
    simp [Matrix.SpecialLinearGroup.coe_one]
  have hC : ∀ᶠ t in 𝓝 0, c t ≠ 0 := hc.continuousAt.eventually_ne hc₀
  have hRead : ∀ᶠ t in 𝓝 0,
      -(d t / c t) = actualOriginCuspRowPosition (A t * E t) ∧
      u t + Real.log (c t) = actualOriginCuspRowLogScale (A t * E t) := by
    filter_upwards [hA,hC] with t ht hct
    have hEntries (j : Fin 2) : (A t * E t) 1 j = (A t 1 0) * (E t 0 j - x t * E t 1 j) := by
      simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
        x,actualOriginCuspRowPosition]
      field_simp [ht]
      ring
    constructor
    · unfold actualOriginCuspRowPosition
      rw [hEntries 0,hEntries 1]
      change -(d t / c t) = -((A t 1 0*d t)/(A t 1 0*c t))
      rw [mul_div_mul_left _ _ ht]
    · unfold actualOriginCuspRowLogScale
      rw [hEntries 0]
      change u t + Real.log (c t) = Real.log |A t 1 0*c t|
      rw [abs_mul,Real.log_mul (abs_ne_zero.mpr ht) (abs_ne_zero.mpr hct),Real.log_abs (c t)]
      rfl
  exact ⟨_,_,((hd.hasDerivAt.div hc.hasDerivAt hc₀).neg).congr_of_eventuallyEq
    (hRead.mono fun _ h => h.1.symm), (hU.add (hc.hasDerivAt.log hc₀)).congr_of_eventuallyEq
    (hRead.mono fun _ h => h.2.symm)⟩

end WP.V5.Brownian.BC
