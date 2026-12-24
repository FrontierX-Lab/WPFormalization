import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.LocalizedProperSource

/-! The expectation comparison in §21.1 for the two literal whole proper
laws. A common measured ball and the exact truncation telescope control a
bounded local Lipschitz test on the same coupling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set MeasureTheory Filter Metric WP.V5.MeasuredGeometry
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding
open WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal

/-- Equal genuine measured r-balls give the original truncation error for
the two proper classes. -/
theorem localGHPDistance_le_of_measuredBall_eq (x y : ProperGHP) (r : ℝ≥0)
    (he : measuredBall x r = measuredBall y r) : localGHPDistance x y ≤ 2 * Real.exp (-(r : ℝ)) := by
  let _ : MetricSpace ProperGHP := properClassMetric
  have hBound (z : ProperGHP) : dist z (compactToProperClass (measuredBall z r)) ≤
      Real.exp (-(r:ℝ)) := by
    refine Quot.inductionOn z ?_
    intro Z
    change localGHPDistance (toProperGHP Z) (compactToProperClass (measuredBall (toProperGHP Z) r)) ≤ _
    rw [measuredBall_mk_proved]
    change localGHPDistance (toProperGHP Z) (compactToProperClass (toCompactGHP (Z.closedBall r))) ≤ _
    rw [compactToProperClass_mk,ProperZero.properGHP_representative_inf_eq]
    exact (ProperTruncation.localGHP_ball_truncation_proved Z r).1
  have hY : dist (compactToProperClass (measuredBall x r)) y ≤ Real.exp (-(r:ℝ)) := by
    rw [he,dist_comm]
    exact hBound y
  change dist x y ≤ _
  calc
    dist x y ≤ dist x (compactToProperClass (measuredBall x r)) +
        dist (compactToProperClass (measuredBall x r)) y := dist_triangle _ _ _
    _ ≤ Real.exp (-(r:ℝ)) + Real.exp (-(r:ℝ)) := add_le_add (hBound x) hY
    _ = _ := by ring

/-- The two whole proper-space marginals satisfy the bounded Lipschitz test
estimate on the common-ball coupling of (Y.14). -/
theorem local_test_integral_gap_of_common_ball_coupling
    (Q : Measure (ProperGHP × ProperGHP)) [IsProbabilityMeasure Q]
    (r ε : ℝ≥0)
    (hCoupled : 1-(ε:ℝ≥0∞) ≤ Q {xy | measuredBall xy.1 r = measuredBall xy.2 r})
    (G : ProperGHP → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ x, |G x| ≤ M) (hLip : ∀ x y, |G x-G y| ≤ localGHPDistance x y) :
    |(∫ x, G x ∂ Q.map Prod.fst) - ∫ x, G x ∂ Q.map Prod.snd| ≤
      2 * Real.exp (-(r:ℝ)) + 2 * M * (ε : ℝ) := by
  let _ : MetricSpace ProperGHP := properClassMetric
  let δ := 2 * Real.exp (-(r:ℝ))
  have hG : Measurable G := by
    have h : LipschitzWith 1 G := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq,NNReal.coe_one,one_mul]
      change |G x-G y| ≤ localGHPDistance x y
      exact hLip x y
    exact h.continuous.measurable
  let A : Set (ProperGHP × ProperGHP) := {xy | |G xy.1 - G xy.2| ≤ δ}
  have hA : MeasurableSet A := measurableSet_le
    (((hG.comp measurable_fst).sub (hG.comp measurable_snd)).abs) measurable_const
  have hMass : 1-(ε:ℝ≥0∞) ≤ Q A :=
    hCoupled.trans (measure_mono fun xy he =>
      (hLip xy.1 xy.2).trans (localGHPDistance_le_of_measuredBall_eq xy.1 xy.2 r he))
  have hFail : Q Aᶜ ≤ (ε:ℝ≥0∞) := by
    rw [measure_compl hA (measure_ne_top _ _),measure_univ]
    exact tsub_le_iff_tsub_le.mpr hMass
  have hI₁ : Integrable (fun xy => G xy.1) Q :=
    Integrable.of_bound (hG.comp measurable_fst).aestronglyMeasurable M
      (Eventually.of_forall fun xy => by simpa only [Real.norm_eq_abs] using hBound xy.1)
  have hI₂ : Integrable (fun xy => G xy.2) Q :=
    Integrable.of_bound (hG.comp measurable_snd).aestronglyMeasurable M
      (Eventually.of_forall fun xy => by simpa only [Real.norm_eq_abs] using hBound xy.2)
  let B (xy : ProperGHP × ProperGHP) := Aᶜ.indicator (fun _ => 2*M) xy
  have hB : Integrable B Q := (integrable_const _).indicator hA.compl
  have hLe (xy : ProperGHP × ProperGHP) : |G xy.1-G xy.2| ≤ δ + B xy := by
    by_cases hx : xy ∈ A
    · have hb : B xy = 0 := indicator_of_notMem (by simpa using hx) _
      rw [hb,add_zero]
      exact hx
    · have hb : B xy = 2*M := indicator_of_mem hx _
      rw [hb]
      have hAbs := abs_sub (G xy.1) (G xy.2)
      have hδ : 0 ≤ δ := by dsimp [δ]; positivity
      linarith [hAbs,hBound xy.1,hBound xy.2]
  rw [integral_map measurable_fst.aemeasurable hG.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hG.aestronglyMeasurable,
    ← integral_sub hI₁ hI₂]
  calc
    _ ≤ ∫ xy, |G xy.1-G xy.2| ∂ Q := abs_integral_le_integral_abs
    _ ≤ ∫ xy, δ + B xy ∂ Q := integral_mono (hI₁.sub hI₂).abs ((integrable_const _).add hB) hLe
    _ = δ + 2*M * (Q Aᶜ).toReal := by
      rw [integral_add (integrable_const _) hB,integral_const]
      simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
      change δ + (∫ xy, Aᶜ.indicator (fun _ => 2*M) xy ∂Q) = _
      rw [integral_indicator hA.compl, setIntegral_const]
      simp only [Measure.real,smul_eq_mul]
      ring
    _ ≤ _ := by
      have hTail : (Q Aᶜ).toReal ≤ (ε : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hFail
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTail (show 0 ≤ 2*M by positivity))

end WP.V5.Brownian.TangentCoding
