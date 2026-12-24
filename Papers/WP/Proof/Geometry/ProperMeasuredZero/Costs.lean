import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions

/-! Elementary properties of the literal proper, possibly nonlength, costs.
Only the established compact finite-measure metric facts and the proved
proper-cost measurability/integrability are used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.MeasuredGeometry.ProperZero
open Set MeasureTheory Filter
open scoped NNReal

private theorem capped_subadd {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ a+b) : min 1 c ≤ min 1 a + min 1 b := by
  by_cases hA : 1 ≤ a
  · rw [min_eq_left hA]
    exact (min_le_left _ _).trans (by linarith [le_min zero_le_one hb])
  by_cases hB : 1 ≤ b
  · rw [min_eq_left hB]
    exact (min_le_left _ _).trans (by linarith [le_min zero_le_one ha])
  rw [min_eq_right (le_of_not_ge hA), min_eq_right (le_of_not_ge hB)]
  exact (min_le_right _ _).trans hc

private theorem capped_exp_zero_iff (f : ℝ≥0 → ℝ) (hf : Measurable f)
    (hn : ∀ r, 0 ≤ f r) :
    (∫ r : ℝ in Ioi 0, Real.exp (-r) * min 1 (f r.toNNReal)) = 0 ↔
      ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), f r.toNNReal = 0 := by
  have hi := ProperCosts.capped_exp_integrable f hf hn
  rw [integral_eq_zero_iff_of_nonneg (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun (r : ℝ) => mul_nonneg (Real.exp_pos (-r)).le (le_min zero_le_one (hn r.toNNReal))) hi]
  apply eventually_congr
  filter_upwards [] with r
  change Real.exp (-r) * min 1 (f r.toNNReal) = 0 ↔ f r.toNNReal = 0
  rw [mul_eq_zero, or_iff_right (Real.exp_ne_zero _)]
  constructor
  · intro hz
    by_cases h : f r.toNNReal ≤ 1
    · simpa only [min_eq_right h] using hz
    · rw [min_eq_left (le_of_not_ge h)] at hz
      norm_num at hz
  · intro hz
    simp only [hz, min_eq_right zero_le_one]

 theorem localGHP_nonneg (X Y : ProperPointedMeasured) : 0 ≤ localGHP X Y := by
  apply integral_nonneg
  intro r
  exact mul_nonneg (Real.exp_pos _).le (le_min zero_le_one
    (Classical.compact_finite_rooted_ghp (X.closedBall r.toNNReal)
      (Y.closedBall r.toNNReal) (X.closedBall r.toNNReal)).1)

 theorem localGP_nonneg (X Y : ProperPointedMeasured) : 0 ≤ localGP X Y := by
  apply integral_nonneg
  intro r
  exact mul_nonneg (Real.exp_pos _).le (le_min zero_le_one
    (Classical.compact_finite_rooted_gp (X.closedBall r.toNNReal)
      (Y.closedBall r.toNNReal) (X.closedBall r.toNNReal)).1)

 theorem localGHP_symm (X Y : ProperPointedMeasured) : localGHP X Y = localGHP Y X := by
  unfold localGHP
  congr 1
  funext r
  have he := (Classical.compact_finite_rooted_ghp (X.closedBall r.toNNReal)
    (Y.closedBall r.toNNReal) (X.closedBall r.toNNReal)).2.1
  change compactGHP (closedBallSpace X.toPointedMeasured r.toNNReal)
    (closedBallSpace Y.toPointedMeasured r.toNNReal) = _ at he
  simpa only [ProperPointedMeasured.closedBall] using congrArg (fun d : ℝ => Real.exp (-r) * min 1 d) he

 theorem localGP_symm (X Y : ProperPointedMeasured) : localGP X Y = localGP Y X := by
  unfold localGP
  congr 1
  funext r
  have he := (Classical.compact_finite_rooted_gp (X.closedBall r.toNNReal)
    (Y.closedBall r.toNNReal) (X.closedBall r.toNNReal)).2.1
  change compactGP (closedBallSpace X.toPointedMeasured r.toNNReal)
    (closedBallSpace Y.toPointedMeasured r.toNNReal) = _ at he
  simpa only [ProperPointedMeasured.closedBall] using congrArg (fun d : ℝ => Real.exp (-r) * min 1 d) he

 theorem localGHP_triangle (X Y Z : ProperPointedMeasured) :
    localGHP X Z ≤ localGHP X Y + localGHP Y Z := by
  unfold localGHP
  rw [← integral_add (ProperCosts.ball_ghp_integrable X Y) (ProperCosts.ball_ghp_integrable Y Z)]
  apply integral_mono (ProperCosts.ball_ghp_integrable X Z)
    ((ProperCosts.ball_ghp_integrable X Y).add (ProperCosts.ball_ghp_integrable Y Z))
  intro r
  dsimp only [Pi.add_apply]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply capped_subadd
  · exact (Classical.compact_finite_rooted_ghp (X.closedBall r.toNNReal)
      (Y.closedBall r.toNNReal) (Z.closedBall r.toNNReal)).1
  · exact (Classical.compact_finite_rooted_ghp (Y.closedBall r.toNNReal)
      (Z.closedBall r.toNNReal) (X.closedBall r.toNNReal)).1
  · exact (Classical.compact_finite_rooted_ghp (X.closedBall r.toNNReal)
      (Y.closedBall r.toNNReal) (Z.closedBall r.toNNReal)).2.2.1

 theorem localGP_triangle (X Y Z : ProperPointedMeasured) :
    localGP X Z ≤ localGP X Y + localGP Y Z := by
  unfold localGP
  rw [← integral_add (ProperCosts.ball_gp_integrable X Y) (ProperCosts.ball_gp_integrable Y Z)]
  apply integral_mono (ProperCosts.ball_gp_integrable X Z)
    ((ProperCosts.ball_gp_integrable X Y).add (ProperCosts.ball_gp_integrable Y Z))
  intro r
  dsimp only [Pi.add_apply]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply capped_subadd
  · exact (Classical.compact_finite_rooted_gp (X.closedBall r.toNNReal)
      (Y.closedBall r.toNNReal) (Z.closedBall r.toNNReal)).1
  · exact (Classical.compact_finite_rooted_gp (Y.closedBall r.toNNReal)
      (Z.closedBall r.toNNReal) (X.closedBall r.toNNReal)).1
  · exact (Classical.compact_finite_rooted_gp (X.closedBall r.toNNReal)
      (Y.closedBall r.toNNReal) (Z.closedBall r.toNNReal)).2.2.1

/-- The exact unresolved global reconstruction is isolated AFTER this proved
ballwise equivalence; it is not supplied as a new assumption or field here. -/
 theorem localGHP_zero_iff_ae_ball_isometry (X Y : ProperPointedMeasured) :
    localGHP X Y = 0 ↔
      ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), RootedMeasuredIsometry
        (closedBallSpace X.toPointedMeasured r.toNNReal)
        (closedBallSpace Y.toPointedMeasured r.toNNReal) := by
  rw [localGHP, capped_exp_zero_iff _ (ProperCosts.ball_ghp_measurable X Y)
    (fun r => (Classical.compact_finite_rooted_ghp (X.closedBall r) (Y.closedBall r)
      (X.closedBall r)).1)]
  exact eventually_congr (Filter.Eventually.of_forall (fun r =>
    (Classical.compact_finite_rooted_ghp (X.closedBall r.toNNReal)
      (Y.closedBall r.toNNReal) (X.closedBall r.toNNReal)).2.2.2))

 theorem localGP_zero_iff_ae_ball_support_isometry (X Y : ProperPointedMeasured) :
    localGP X Y = 0 ↔
      ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), RootedSupportIsometry
        (closedBallSpace X.toPointedMeasured r.toNNReal)
        (closedBallSpace Y.toPointedMeasured r.toNNReal) := by
  rw [localGP, capped_exp_zero_iff _ (ProperCosts.ball_gp_measurable X Y)
    (fun r => (Classical.compact_finite_rooted_gp (X.closedBall r) (Y.closedBall r)
      (X.closedBall r)).1)]
  exact eventually_congr (Filter.Eventually.of_forall (fun r =>
    (Classical.compact_finite_rooted_gp (X.closedBall r.toNNReal)
      (Y.closedBall r.toNNReal) (X.closedBall r.toNNReal)).2.2.2))

end WP.V5.MeasuredGeometry.ProperZero
