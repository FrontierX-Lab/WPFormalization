import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySeries

/-! The genuine planar Phi double derivative and first-derivative primitive,
including x=0, together with the proved nonnegative endpoint majorant. -/

noncomputable section
namespace WP.V5.Stage1.ShortPlanarIdentity
open Set
open scoped Topology

lemma planar_second_inverse (P : PsiTheory) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) :
    ((iteratedDeriv 2 (Phi P 0)) (x : ℂ)).re = inverseY x := by
  simpa only [PositiveConvolution.planarInverse, Complex.ofReal_re] using
    congrArg Complex.re (PositiveConvolution.planarInverse_ofReal P x hx)

lemma planar_first_hasDerivAt (P : PsiTheory) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) :
    HasDerivAt (markedF P 0 1) (inverseY x) x := by
  have hn : ‖(x : ℂ)‖ < xCritical := by
    rw [Complex.norm_of_nonneg hx.1]
    exact hx.2
  have ha : AnalyticAt ℂ (iteratedDeriv 1 (Phi P 0)) (x : ℂ) := by
    simpa only [iteratedDeriv_eq_iterate] using
      (Phi_analyticAt_open_disk P 0 (x : ℂ) hn).iterated_deriv 1
  have hd := ha.differentiableAt.hasDerivAt.real_of_complex
  change HasDerivAt (markedF P 0 1)
    (deriv (iteratedDeriv 1 (Phi P 0)) (x : ℂ)).re x at hd
  rw [← iteratedDeriv_succ, planar_second_inverse P x hx] at hd
  exact hd

lemma planar_first_integral (P : PsiTheory) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) :
    markedF P 0 1 x = ∫ y : ℝ in (0)..x, inverseY y := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (markedF P 0 1) (inverseY t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    exact planar_first_hasDerivAt P t ⟨ht.1, ht.2.trans_lt hx.2⟩
  have hi : IntervalIntegrable inverseY MeasureTheory.volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    exact (Analysis.inverseY_analyticAt_interior t ⟨ht.1, ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hz : markedF P 0 1 0 = 0 := by
    simp only [markedF, Complex.ofReal_zero, PositiveConvolution.Phi_iteratedDeriv_zero]
    norm_num [shifted, Stable]
  rw [hz, sub_zero] at he
  exact he.symm

/-- Complete original planar identity and endpoint coefficient summability. -/
theorem planar_genus_zero_identity_proved (P : PsiTheory) :
    (∀ x ∈ Ico (0 : ℝ) xCritical,
      ((iteratedDeriv 2 (Phi P 0)) (x : ℂ)).re = inverseY x ∧
      markedF P 0 1 x = ∫ y : ℝ in (0)..x, inverseY y) ∧
    Summable (fun k : ℕ => RandomGeometry.generalPlanarTypeWeight P k xCritical) := by
  exact ⟨fun x hx => ⟨planar_second_inverse P x hx, planar_first_integral P x hx⟩,
    RandomGeometry.general_planar_type_weight_summable P xCritical
      ⟨Analysis.xCritical_pos_parameter.le, le_rfl⟩⟩

end WP.V5.Stage1.ShortPlanarIdentity
