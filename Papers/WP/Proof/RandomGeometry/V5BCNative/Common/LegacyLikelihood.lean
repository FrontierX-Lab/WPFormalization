import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.AngleSpine
import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCFullPrefixPushforward

/-! Read-only reuse of the frozen actual-cell likelihood proof. Identities with
the current finite coefficients and Bessel functions are proved, rather than
assuming old models were already jointly realized. The old prefix coproduct is
retained; its identification with the new Markov cylinders is a separate task. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common
open MeasureTheory Set
open scoped ENNReal

/-- Exact same child-type cells, including the old null boundary convention. -/
theorem legacy_admissible (θ : ℝ) (s : Shape) (x : Coordinates s) :
    WP.V5.BC.Admissible θ s x ↔ Admissible θ s x := by
  induction s generalizing θ with
  | nil => rfl
  | node v l r hl hr =>
    cases v
    have hf : WP.V5.BC.firstAngles l r x = firstAngles l r x := rfl
    have hL : WP.V5.BC.leftCoordinates l r x = leftCoordinates l r x := by
      funext i
      apply congrArg x
      apply Fin.ext
      rfl
    have hR : WP.V5.BC.rightCoordinates l r x = rightCoordinates l r x := by
      funext i
      apply congrArg x
      apply Fin.ext
      rfl
    simp only [WP.V5.BC.Admissible, Admissible]
    rw [hf, hL, hR, hl, hr]

theorem legacy_cellMeasure (θ : ℝ) (s : Shape) :
    WP.V5.BC.cellMeasure θ s = cellMeasure θ s := by
  unfold WP.V5.BC.cellMeasure cellMeasure
  congr 1
  ext x
  exact legacy_admissible θ s x

theorem legacy_treeCoefficient (N : ℕ) (θ : ℝ) :
    WP.V5.BC.treeCoefficient N θ = treeCoefficient N θ := by
  simp only [WP.V5.BC.treeCoefficient, treeCoefficient, legacy_cellMeasure]

theorem legacy_H (θ : ℝ) : WP.V5.BC.criticalH θ = H θ := by
  simpa [H, J0] using WP.V5.BC.criticalH_eq_J0 θ

theorem legacy_F (θ : ℝ) : WP.V5.BC.criticalF θ = Fcrit θ := by
  by_cases hθ : θ = 0
  · subst θ
    rw [WP.V5.BC.criticalF_zero, WP.V5.BC.criticalZ_eq_firstJ0]
    simp [Fcrit]
  · rw [Fcrit, if_neg hθ]
    simpa [J1] using WP.V5.BC.criticalF_eq_J1 θ hθ

theorem legacy_xi : WP.V5.BC.criticalXi = xiCrit := by
  simpa [xiCrit, J1] using WP.V5.BC.criticalXi_eq_J1

theorem legacy_uniformTip (s : Shape) :
    (WP.V5.BC.uniformTip s).toMeasure = uniformTip s := by
  classical
  ext A hA
  rw [WP.V5.BC.uniformTip, PMF.toMeasure_uniformOfFintype_apply _ hA]
  simp only [Fintype.card_fin, uniformTip, Measure.smul_apply, smul_eq_mul]
  rw [Measure.count_apply hA]
  rw [← Set.coe_fintypeCard]
  simp only [ENat.toENNReal_coe, div_eq_mul_inv]
  ac_rfl

/-- Thus the old actual sampled WHOLE marked-tree law is the current literal
fixed-size marked-cell law, without a probability-model parameter. -/
theorem legacy_finiteMarkedTreeLaw (θ : ℝ) (N : ℕ) :
    WP.V5.BC.finiteMarkedTreeLaw θ N = fixedSizeMarkedTreeMeasure θ N := by
  unfold WP.V5.BC.finiteMarkedTreeLaw fixedSizeMarkedTreeMeasure
  rw [legacy_treeCoefficient]
  congr 1
  apply congrArg Measure.sum
  funext s
  split_ifs
  · rw [legacy_cellMeasure, legacy_uniformTip]
  · rfl

/-- Reuses the already proved cell/mark pushforward and exact RN equality.
The infinite measure here is still the explicitly multiplied local-density
measure; NO Markov probability identification is asserted by this theorem. -/
theorem exact_RN_on_legacy_prefix (θ : ℝ) (N h : ℕ) :
    (fixedSizeMarkedTreeMeasure θ N).map (WP.V5.BC.fullPrefixCode h) =
      ((WP.V5.BC.infinitePrefixMeasure θ h).withDensity
        (WP.V5.BC.prefixLikelihoodOnSpace θ N h)).map Sum.inr +
      WP.V5.BC.finiteCemeteryMass θ N h • Measure.dirac (Sum.inl ()) := by
  rw [← legacy_finiteMarkedTreeLaw]
  exact WP.V5.BC.finiteMarkedTreeLaw_prefix_RN θ N h

end WP.V5.Brownian.BC.Common
