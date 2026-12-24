import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialWallReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPhysicalTilePrimitive

/-! Contracting the cyclic physical log-lambda differential at a tile
reduces the cooriented wall coefficients to the actual entry and exit
primitives, with the same sign for both opposite-side arrangements. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups

namespace WP.V5.Brownian.BC

/-- One true cuff wall has zero contribution along a same-side arc
and the common oriented rate along either traversal of a crossing. -/
def actualOriginCoorientedCrossingRate (ε x y : ℝ) : ℝ :=
  if x * y < 0 then ε * actualOriginCrossingTwistRate (min x y) (max x y) else 0

private theorem actual_origin_crossing_rate_of_negative_positive (ε x y : ℝ)
    (hx : x < 0) (hy : 0 < y) :
    actualOriginCoorientedCrossingRate ε x y = ε * actualOriginCrossingTwistRate x y := by
  rw [actualOriginCoorientedCrossingRate,ite_eq_left (mul_neg_of_neg_of_pos hx hy),
    min_eq_left (hx.trans hy).le,max_eq_right (hx.trans hy).le]

private theorem actual_origin_crossing_rate_swap (ε x y : ℝ) :
    actualOriginCoorientedCrossingRate ε x y = actualOriginCoorientedCrossingRate ε y x := by
  simp only [actualOriginCoorientedCrossingRate,mul_comm x y,min_comm x y,max_comm x y]

private theorem actual_origin_cyclic_log_lambda_pair_smul (ε : ℝ) (u v : Fin 3 → ℝ) :
    actualOriginCyclicLogLambdaPair (fun j => ε * u j) v =
      ε * actualOriginCyclicLogLambdaPair u v := by
  unfold actualOriginCyclicLogLambdaPair
  ring

/-- The original side derivatives on one physical tile have the exact
cooriented contact primitive. The formula takes the two genuine signed
crossing arrangements from the three real axial poles, and uses the same
orientation coefficient for both. -/
theorem actual_origin_fn_contact_contraction_of_axial_jets
    (A : Fin 3 → ℝ → SL(2, ℝ)) (x dx u v w : Fin 3 → ℝ) (ε : ℝ)
    (hA : ∀ j t, A j t 1 0 ≠ 0)
    (hN : ∀ a b : Fin 3, a ≠ b → ∀ t,
      actualOriginCuspRowPosition (A a t) ≠ actualOriginCuspRowPosition (A b t))
    (hX₀ : ∀ j, actualOriginCuspRowPosition (A j 0) = x j)
    (hX : ∀ j, HasDerivAt (fun t => actualOriginCuspRowPosition (A j t)) (dx j) 0)
    (hU : ∀ j, HasDerivAt (fun t => actualOriginCuspRowLogScale (A j t)) (u j) 0)
    (hV : ∀ j, HasDerivAt
      (fun t => Real.log (actualOriginPhysicalLambda (A j t) (A (j+1) t))) (v j) 0)
    (hWall : ∀ j, w j = actualOriginCoorientedCrossingRate ε (x j) (x (j+1)))
    (h₁ : x 0 < x 1) (h₂ : x 1 < x 2) (h₀ : x 0 < 0) (h₃ : 0 < x 2) :
    let P (a b : Fin 3) := actualOriginTwistStripPrimitive (x a) (x b) (dx a) (dx b) (u a) (u b)
    (0 < x 1 → actualOriginCyclicLogLambdaPair w v = ε * (2 * (P 0 1 - P 0 2))) ∧
      (x 1 < 0 → actualOriginCyclicLogLambdaPair w v = ε * (2 * (P 1 2 - P 0 2))) := by
  intro P
  let C (a b : Fin 3) := actualOriginCrossingTwistRate (x a) (x b)
  obtain ⟨hFirst,hSecond⟩ := actual_origin_fn_tile_primitive_of_axial_row_jets
    A x dx u v hA hN hX₀ hX hU hV h₁ h₂
  have hExit : w 2 = ε * C 0 2 := by
    rw [hWall]
    change actualOriginCoorientedCrossingRate ε (x 2) (x 0) = _
    rw [actual_origin_crossing_rate_swap ε (x 2) (x 0),
      actual_origin_crossing_rate_of_negative_positive ε _ _ h₀ h₃]
  constructor
  · intro hPos
    have hW : w = fun j => ε * ![C 0 1, 0, C 0 2] j := by
      funext j
      fin_cases j
      · change w 0 = ε * C 0 1
        rw [hWall]
        exact actual_origin_crossing_rate_of_negative_positive ε _ _ h₀ hPos
      · change w 1 = ε * 0
        rw [hWall]
        change actualOriginCoorientedCrossingRate ε (x 1) (x 2) = _
        simp [actualOriginCoorientedCrossingRate, (mul_pos hPos h₃).not_gt]
      · exact hExit
    rw [hW,actual_origin_cyclic_log_lambda_pair_smul,hFirst]
  · intro hNeg
    have hW : w = fun j => ε * ![0,C 1 2,C 0 2] j := by
      funext j
      fin_cases j
      · change w 0 = ε * 0
        rw [hWall]
        change actualOriginCoorientedCrossingRate ε (x 0) (x 1) = _
        simp [actualOriginCoorientedCrossingRate, (mul_pos_of_neg_of_neg h₀ hNeg).not_gt]
      · change w 1 = ε * C 1 2
        rw [hWall]
        exact actual_origin_crossing_rate_of_negative_positive ε _ _ hNeg h₃
      · exact hExit
    rw [hW,actual_origin_cyclic_log_lambda_pair_smul,hSecond]

end WP.V5.Brownian.BC
