import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNTwistRowDerivative

/-! In the same varying physical cuff frame, the genuine deck period
acts on both the boundary positions and the row log-scales. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups

namespace WP.V5.Brownian.BC

open WP.Geometry.HyperbolicModel.Axial

/-- The finite real pole of a genuine physical cusp row. -/
def actualOriginCuspRowPosition (A : SL(2, ℝ)) : ℝ := -(A 1 1 / A 1 0)

/-- The logarithm of the physical lower-row scale in the chosen frame. -/
def actualOriginCuspRowLogScale (A : SL(2, ℝ)) : ℝ := Real.log |A 1 0|

/-- The exact physical log lambda's first derivative on a varying shape
is the sum of its two row log-scales and its finite-pole variation. -/
theorem actual_origin_fn_log_lambda_jets_in_axial_frame
    (A C : ℝ → SL(2, ℝ)) (dx dy ux uy : ℝ)
    (hA : ∀ t, A t 1 0 ≠ 0) (hC : ∀ t, C t 1 0 ≠ 0)
    (hNe : ∀ t, actualOriginCuspRowPosition (A t) ≠ actualOriginCuspRowPosition (C t))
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
  have hF (t : ℝ) : f t ≠ 0 := sub_ne_zero.mpr (Ne.symm (hNe t))
  have hRead (t : ℝ) : actualOriginPhysicalLambda (A t) (C t) =
      |A t 1 0| * |C t 1 0| * |f t| := by
    unfold actualOriginPhysicalLambda
    rw [←abs_mul,←abs_mul,←abs_neg (A t 1 0 * C t 1 0 * f t)]
    congr 1
    dsimp only [f,X,Y,actualOriginCuspRowPosition]
    field_simp [hA t,hC t]
    ring
  have hEq (t : ℝ) : Real.log (actualOriginPhysicalLambda (A t) (C t)) =
      actualOriginCuspRowLogScale (A t) + actualOriginCuspRowLogScale (C t) + Real.log (f t) := by
    rw [hRead,Real.log_mul (mul_ne_zero (abs_ne_zero.mpr (hA t)) (abs_ne_zero.mpr (hC t)))
      (abs_ne_zero.mpr (hF t)),Real.log_mul (abs_ne_zero.mpr (hA t)) (abs_ne_zero.mpr (hC t)),
      Real.log_abs (f t)]
    rfl
  simp_rw [hEq]
  have hf : HasDerivAt f (dy-dx) 0 := hY.sub hX
  have hLog := (Real.hasDerivAt_log (hF 0)).comp 0 hf
  have h := (hU.add hV).add hLog
  change HasDerivAt (fun t => actualOriginCuspRowLogScale (A t) +
    actualOriginCuspRowLogScale (C t) + Real.log (f t)) _ 0 at h
  simpa only [actualOriginFiniteLogLambdaVariation,f,X,Y,div_eq_mul_inv,mul_comm] using h

/-- The actual period endpoint derivatives obey the chain rule with the
same geometric cutoff length and the same cusp normalization. -/
theorem actual_origin_fn_period_endpoint_jets
    (A : ℝ → SL(2, ℝ)) (L : ℝ → ℝ) (dx du dl : ℝ)
    (hA : ∀ t, A t 1 0 ≠ 0)
    (hX : HasDerivAt (fun t => actualOriginCuspRowPosition (A t)) dx 0)
    (hU : HasDerivAt (fun t => actualOriginCuspRowLogScale (A t)) du 0)
    (hL : HasDerivAt L dl 0) :
    let B (t : ℝ) := A t * (diagonal (L t))⁻¹
    let R := Real.exp (L 0)
    let x := actualOriginCuspRowPosition (A 0)
    HasDerivAt (fun t => actualOriginCuspRowPosition (B t)) (R*dx + R*dl*x) 0 ∧
      HasDerivAt (fun t => actualOriginCuspRowLogScale (B t)) (du-dl/2) 0 := by
  intro B R x
  have hRead (t : ℝ) :
      actualOriginCuspRowPosition (B t) = Real.exp (L t)*actualOriginCuspRowPosition (A t) ∧
        actualOriginCuspRowLogScale (B t) = actualOriginCuspRowLogScale (A t) - (L t)/2 :=
    actual_origin_twist_period_cusp_row (A t) (L t) (hA t)
  constructor
  · have hEq : (fun t => actualOriginCuspRowPosition (B t)) =
        (fun t => Real.exp (L t)*actualOriginCuspRowPosition (A t)) :=
      funext fun t => (hRead t).1
    rw [hEq]
    convert hL.exp.mul hX using 1
    dsimp only [R,x]
    ring
  · rw [show (fun t => actualOriginCuspRowLogScale (B t)) =
        (fun t => actualOriginCuspRowLogScale (A t) - (L t)/2) from funext fun t => (hRead t).2]
    exact hU.sub (hL.div_const 2)

/-- The primitive of two actual marked crossing rows changes by half
the derivative of the same physical cuff length at its period endpoint. -/
theorem actual_origin_fn_period_primitive_of_endpoint_jets
    (A C : ℝ → SL(2, ℝ)) (L : ℝ → ℝ)
    (dx dy ux uy dx' dy' ux' uy' dl : ℝ)
    (hA : ∀ t, A t 1 0 ≠ 0) (hC : ∀ t, C t 1 0 ≠ 0)
    (hX : HasDerivAt (fun t => actualOriginCuspRowPosition (A t)) dx 0)
    (hY : HasDerivAt (fun t => actualOriginCuspRowPosition (C t)) dy 0)
    (hU : HasDerivAt (fun t => actualOriginCuspRowLogScale (A t)) ux 0)
    (hV : HasDerivAt (fun t => actualOriginCuspRowLogScale (C t)) uy 0)
    (hL : HasDerivAt L dl 0)
    (hX' : HasDerivAt (fun t => actualOriginCuspRowPosition (A t * (diagonal (L t))⁻¹)) dx' 0)
    (hY' : HasDerivAt (fun t => actualOriginCuspRowPosition (C t * (diagonal (L t))⁻¹)) dy' 0)
    (hU' : HasDerivAt (fun t => actualOriginCuspRowLogScale (A t * (diagonal (L t))⁻¹)) ux' 0)
    (hV' : HasDerivAt (fun t => actualOriginCuspRowLogScale (C t * (diagonal (L t))⁻¹)) uy' 0)
    (hXY : actualOriginCuspRowPosition (A 0) < actualOriginCuspRowPosition (C 0)) :
    let x := actualOriginCuspRowPosition (A 0)
    let y := actualOriginCuspRowPosition (C 0)
    let x' := actualOriginCuspRowPosition (A 0 * (diagonal (L 0))⁻¹)
    let y' := actualOriginCuspRowPosition (C 0 * (diagonal (L 0))⁻¹)
    actualOriginTwistStripPrimitive x' y' dx' dy' ux' uy' =
      actualOriginTwistStripPrimitive x y dx dy ux uy + dl/2 := by
  intro x y x' y'
  obtain ⟨hDa,hUa⟩ := actual_origin_fn_period_endpoint_jets A L dx ux dl hA hX hU hL
  obtain ⟨hDc,hUc⟩ := actual_origin_fn_period_endpoint_jets C L dy uy dl hC hY hV hL
  have hx : x' = Real.exp (L 0)*x := (actual_origin_twist_period_cusp_row (A 0) (L 0) (hA 0)).1
  have hy : y' = Real.exp (L 0)*y := (actual_origin_twist_period_cusp_row (C 0) (L 0) (hC 0)).1
  rw [hx,hy,hX'.unique hDa,hY'.unique hDc,hU'.unique hUa,hV'.unique hUc]
  exact actual_origin_twist_strip_primitive_under_period x y dx dy ux uy
    (Real.exp (L 0)) dl hXY (Real.exp_pos _)

end WP.V5.Brownian.BC
