import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPeriodEndpointJets
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginIntrinsicLambdaRatios

/-! The first derivatives of the actual geometric corner rows give the
physical contact primitive for either cyclic crossing arrangement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups

namespace WP.V5.Brownian.BC

/-- Changing the first corner of an original physical triangle by a
cyclic rotation leaves its alternating log-lambda readout unchanged. -/
theorem actual_origin_cyclic_log_lambda_pair_rotate (u v : Fin 3 → ℝ) (k : Fin 3) :
    actualOriginCyclicLogLambdaPair (fun j => u (j+k)) (fun j => v (j+k)) =
      actualOriginCyclicLogLambdaPair u v := by
  fin_cases k
  · rfl
  · change (-2 : ℝ) * ((u 1*v 2-u 2*v 1) + (u 2*v 0-u 0*v 2) + (u 0*v 1-u 1*v 0)) = _
    unfold actualOriginCyclicLogLambdaPair
    ring
  · change (-2 : ℝ) * ((u 2*v 0-u 0*v 2) + (u 0*v 1-u 1*v 0) + (u 1*v 2-u 2*v 1)) = _
    unfold actualOriginCyclicLogLambdaPair
    ring

/-- The local primitive difference is the actual physical alternating
log-lambda readout on both possible true axial crossing arrangements,
with all three tangent edge readouts derived from the same cusp rows. -/
theorem actual_origin_fn_tile_primitive_of_axial_row_jets
    (A : Fin 3 → ℝ → SL(2, ℝ)) (x dx u v : Fin 3 → ℝ)
    (hA : ∀ j t, A j t 1 0 ≠ 0)
    (hN : ∀ a b : Fin 3, a ≠ b → ∀ t,
      actualOriginCuspRowPosition (A a t) ≠ actualOriginCuspRowPosition (A b t))
    (hX₀ : ∀ j, actualOriginCuspRowPosition (A j 0) = x j)
    (hX : ∀ j, HasDerivAt (fun t => actualOriginCuspRowPosition (A j t)) (dx j) 0)
    (hU : ∀ j, HasDerivAt (fun t => actualOriginCuspRowLogScale (A j t)) (u j) 0)
    (hV : ∀ j, HasDerivAt
      (fun t => Real.log (actualOriginPhysicalLambda (A j t) (A (j+1) t))) (v j) 0)
    (h₁ : x 0 < x 1) (h₂ : x 1 < x 2) :
    let C (a b : Fin 3) := actualOriginCrossingTwistRate (x a) (x b)
    let P (a b : Fin 3) := actualOriginTwistStripPrimitive (x a) (x b) (dx a) (dx b) (u a) (u b)
    actualOriginCyclicLogLambdaPair ![C 0 1,0,C 0 2] v = 2*(P 0 1-P 0 2) ∧
      actualOriginCyclicLogLambdaPair ![0,C 1 2,C 0 2] v = 2*(P 1 2-P 0 2) := by
  intro C P
  let T (a b : Fin 3) :=
    actualOriginFiniteLogLambdaVariation (x a) (x b) (dx a) (dx b) (u a) (u b)
  have ht (a b : Fin 3) (hne : a ≠ b) :
      HasDerivAt (fun t => Real.log (actualOriginPhysicalLambda (A a t) (A b t))) (T a b) 0 := by
    have h := actual_origin_fn_log_lambda_jets_in_axial_frame (A a) (A b) (dx a) (dx b)
      (u a) (u b) (hA a) (hA b) (hN a b hne) (hX a) (hX b) (hU a) (hU b)
    simpa only [hX₀,T] using h
  have hv₀ : v 0 = T 0 1 := (hV 0).unique (ht 0 1 (by decide))
  have hv₁ : v 1 = T 1 2 := (hV 1).unique (ht 1 2 (by decide))
  have hv₂ : v 2 = T 0 2 := by
    have h := hV 2
    change HasDerivAt (fun t => Real.log (actualOriginPhysicalLambda (A 2 t) (A 0 t))) (v 2) 0 at h
    have hEq : (fun t => Real.log (actualOriginPhysicalLambda (A 2 t) (A 0 t))) =
        (fun t => Real.log (actualOriginPhysicalLambda (A 0 t) (A 2 t))) :=
      funext fun t => congrArg Real.log (actual_origin_physical_lambda_comm (A 2 t) (A 0 t))
    rw [hEq] at h
    exact h.unique (ht 0 2 (by decide))
  have hv : v = ![T 0 1,T 1 2,T 0 2] := by
    funext j
    fin_cases j
    · exact hv₀
    · exact hv₁
    · exact hv₂
  rw [hv]
  constructor
  · exact actual_origin_twist_strip_one_negative (x 0) (x 1) (x 2) (dx 0) (dx 1) (dx 2)
      (u 0) (u 1) (u 2) h₁ h₂
  · have hMove := actual_origin_cyclic_log_lambda_pair_rotate
      ![0,C 1 2,C 0 2] ![T 0 1,T 1 2,T 0 2] 2
    change actualOriginCyclicLogLambdaPair ![C 0 2,0,C 1 2] ![T 0 2,T 0 1,T 1 2] = _ at hMove
    rw [←hMove]
    exact actual_origin_twist_strip_two_negative (x 0) (x 1) (x 2) (dx 0) (dx 1) (dx 2)
      (u 0) (u 1) (u 2) h₁ h₂

end WP.V5.Brownian.BC
