import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeLabelKernel

/-! The original continuous plane labels descend to all lifetime-tree
fibres almost surely and are rooted at zero. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory

namespace WP.V5.Brownian.TangentCoding

private theorem planeSnakeLabelKernel_ae_pair_of_treeSame (X : PlaneSnakeHolderLifetime) (s t : ℝ)
    (hSame : planeTreeSame X.val s t) : ∀ᵐ Z : C(ℝ, ℝ) ∂planeSnakeLabelKernel X, Z s = Z t := by
  obtain ⟨hG, hMean, hCov⟩ := planeSnakeLabelKernel_moments X
  have hs := (hG.hasGaussianLaw_eval s).memLp_two
  have ht := (hG.hasGaussianLaw_eval t).memLp_two
  have hDiff := hG.hasGaussianLaw_fun_sub (s := s) (t := t)
  have hLaw : HasLaw (fun Z : C(ℝ, ℝ) => Z s - Z t) (Measure.dirac 0) (planeSnakeLabelKernel X) := by
    refine ⟨hDiff.aemeasurable, ?_⟩
    have hVar : Var[fun Z : C(ℝ, ℝ) => Z s - Z t; planeSnakeLabelKernel X] = 0 := by
      rw [← covariance_self hDiff.aemeasurable, covariance_fun_sub_fun_sub hs ht hs ht,
        covariance_comm (fun Z : C(ℝ, ℝ) => Z t) (fun Z => Z s), hCov, hCov, hCov,
        planeLifetimeCovariance_self, planeLifetimeCovariance_self]
      change X.val s + X.val t - 2 * planeLifetimeCovariance X.val s t = 0 at hSame
      linarith only [hSame]
    rw [hDiff.map_eq_gaussianReal, integral_sub (hG.hasGaussianLaw_eval s).integrable
      (hG.hasGaussianLaw_eval t).integrable, hMean, hMean, sub_self, hVar, Real.toNNReal_zero,
      gaussianReal_zero_var]
  filter_upwards [hLaw.ae_eq_of_dirac] with Z hZ
  exact sub_eq_zero.mp hZ

theorem planeSnakeLabelKernel_ae_treeLabels (X : PlaneSnakeHolderLifetime) :
    ∀ᵐ Z : C(ℝ, ℝ) ∂planeSnakeLabelKernel X, ∀ s t : ℝ, planeTreeSame X.val s t → Z s = Z t := by
  let pairs := {p : ℝ × ℝ // planeTreeSame X.val p.1 p.2}
  obtain ⟨D, hCountable, hDense⟩ := TopologicalSpace.exists_countable_dense pairs
  have hEq (p : pairs) : ∀ᵐ Z : C(ℝ, ℝ) ∂planeSnakeLabelKernel X, Z p.val.1 = Z p.val.2 :=
    planeSnakeLabelKernel_ae_pair_of_treeSame X p.val.1 p.val.2 p.property
  filter_upwards [(ae_ball_iff hCountable).mpr (fun p _ => hEq p)] with Z hZ
  have hClosed : IsClosed {p : pairs | Z p.val.1 = Z p.val.2} := isClosed_eq (by fun_prop) (by fun_prop)
  intro s t hSame
  exact closure_minimal hZ hClosed (hDense (⟨(s, t), hSame⟩ : pairs))

theorem planeSnakeLabelKernel_ae_root_label (X : PlaneSnakeHolderLifetime) :
    ∀ᵐ Z : C(ℝ, ℝ) ∂planeSnakeLabelKernel X, Z 0 = 0 := by
  obtain ⟨hG, hMean, hCov⟩ := planeSnakeLabelKernel_moments X
  have hEval := hG.hasGaussianLaw_eval 0
  apply HasLaw.ae_eq_of_dirac
  refine ⟨hEval.aemeasurable, ?_⟩
  rw [hEval.map_eq_gaussianReal, hMean, ← covariance_self hEval.aemeasurable, hCov,
    planeLifetimeCovariance_self, X.property.2.1, Real.toNNReal_zero, gaussianReal_zero_var]

end WP.V5.Brownian.TangentCoding
