import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteAncestorCuts
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeTreeLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.GaussianWindowLaw

/-! The real Gaussian labels of the original finite ancestor line have
the standard Brownian finite-dimensional distributions in lifetime height. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

/-- The covariance between two original ancestor readouts is the lesser
of their two heights. -/
theorem finiteAncestorLeft_covariance {T H : ℝ} (hT : 0 < T) (e : C(ℝ, ℝ))
    (hStart : e 0 = 0) (hEnd : e T = 0) (hMid : H < e (T / 2)) (s t : Icc 0 H) :
    finiteLifetimeCovariance e (finiteAncestorLeft T e s) (finiteAncestorLeft T e t) = min (s : ℝ) t := by
  have hOrder (x y : Icc 0 H) (hxy : (x : ℝ) ≤ y) :
      finiteLifetimeCovariance e (finiteAncestorLeft T e x) (finiteAncestorLeft T e y) = x := by
    obtain ⟨_, _, hX, _, _, hRX, hAbove⟩ :=
      finiteAncestorCut_spec T hT e hStart hEnd x.property.1 (x.property.2.trans_lt hMid)
    obtain ⟨_, _, _, _, hLY, _, _⟩ :=
      finiteAncestorCut_spec T hT e hStart hEnd y.property.1 (y.property.2.trans_lt hMid)
    have hLeft := (finiteAncestorCut_nested T hT e hStart hEnd x.property.1 hxy
      (y.property.2.trans_lt hMid)).1
    let l := finiteAncestorLeft T e x
    let r := finiteAncestorLeft T e y
    change sInf (e '' uIcc l r) = (x : ℝ)
    rw [uIcc_of_le hLeft]
    have hNonempty : (e '' Icc l r).Nonempty := ⟨x, l, ⟨le_rfl, hLeft⟩, hX⟩
    refine le_antisymm (csInf_le (isCompact_Icc.image e.continuous).bddBelow ?_) (le_csInf hNonempty ?_)
    · exact ⟨l, ⟨le_rfl, hLeft⟩, hX⟩
    · rintro _ ⟨u, hu, rfl⟩
      rcases lt_or_eq_of_le hu.1 with hlu | hlu
      · exact (hAbove u ⟨hlu, hu.2.trans_lt (hLY.trans hRX)⟩).le
      · rw [← hlu, hX]
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · rw [min_eq_left h, hOrder s t h]
  · calc
      _ = finiteLifetimeCovariance e (finiteAncestorLeft T e t) (finiteAncestorLeft T e s) := by
        change sInf (e '' uIcc (finiteAncestorLeft T e s) (finiteAncestorLeft T e t)) =
          sInf (e '' uIcc (finiteAncestorLeft T e t) (finiteAncestorLeft T e s))
        rw [uIcc_comm]
      _ = _ := (hOrder t s h).trans (min_eq_right h).symm

/-- Conditionally on the actual excursion, the original ancestor labels
at every finite set of heights have the same law as standard Brownian motion. -/
theorem finiteAncestorLabels_hasLaw_wiener {T H : ℝ} (hT : 0 < T) (e : FiniteSnakeHolderLifetime T)
    (hStart : e.val 0 = 0) (hEnd : e.val T = 0) (hMid : H < e.val (T / 2))
    (J : Finset (Icc 0 H)) :
    HasLaw (fun z : C(ℝ, ℝ) => J.restrict (fun h => z (finiteAncestorLeft T e.val h)))
      (standardWienerPathLaw.toMeasure.map (fun B : C(ℝ≥0, ℝ) => J.restrict (fun h => B (h : ℝ).toNNReal)))
      (finiteSnakeRealLabelKernel hT.le e) := by
  have hTimeMem (h : Icc 0 H) : finiteAncestorLeft T e.val h ∈ Icc 0 T := by
    obtain ⟨hLeft, _, _, _, _, _, _⟩ := finiteAncestorCut_spec T hT e.val hStart hEnd h.property.1
      (h.property.2.trans_lt hMid)
    exact ⟨hLeft.1, hLeft.2.trans (by linarith)⟩
  let readTime (h : Icc 0 H) : Icc 0 T := ⟨finiteAncestorLeft T e.val h, hTimeMem h⟩
  let height (h : Icc 0 H) : ℝ≥0 := (h : ℝ).toNNReal
  obtain ⟨hG, hMean, hCov⟩ := finiteSnakeRealLabelKernel_moments hT.le e
  have hW := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  refine ⟨(measurable_pi_iff.mpr fun h => ContinuousMap.measurable_eval _).aemeasurable, ?_⟩
  refine gaussian_finite_law_eq_of_moments (finiteSnakeRealLabelKernel hT.le e) standardWienerPathLaw.toMeasure
    (fun (h : Icc 0 H) (z : C(ℝ, ℝ)) => z (finiteAncestorLeft T e.val h))
    (fun h (B : C(ℝ≥0, ℝ)) => B (height h)) ?_ ?_ ?_ ?_ J
  · exact hG.comp_right readTime
  · exact hW.isGaussianProcess.comp_right height
  · intro h
    rw [hW.integral_eval]
    exact hMean _ (hTimeMem h)
  · intro s t
    rw [hCov _ (hTimeMem s) _ (hTimeMem t),
      hW.covariance_fun_eval, finiteAncestorLeft_covariance hT e.val hStart hEnd hMid]
    simp only [NNReal.coe_min, height, Real.coe_toNNReal _ s.property.1, Real.coe_toNNReal _ t.property.1]

/-- Under the exact dilated finite snake law, the original three
low-ancestor tests imply the finite support and chain formula of Lemma 5(i). -/
theorem scaledFiniteSnakeLaw_ae_finiteCLG_localization (Λ : ℝ) (hΛ : 0 < Λ)
    {A B C : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hBC : B ≤ C) (r : ℝ≥0) (hr : 0 < r) :
    let T := Λ ^ 4
    let hT : 0 ≤ T := pow_nonneg hΛ.le 4
    ∀ᵐ w : C(ℝ, ℝ) × C(ℝ, ℝ) ∂(finiteSnakeLifetimeLabelLaw hT (scaledExcursionRadialBridgeLaw Λ)).toMeasure,
      C < w.1 (T / 2) →
      (∃ x ∈ Icc 0 A, w.2 (finiteAncestorLeft T w.1 x) ≤ -10 * (r : ℝ)) →
      (∃ x ∈ Icc A B, w.2 (finiteAncestorLeft T w.1 x) ≤ -10 * (r : ℝ)) →
      (∃ x ∈ Icc B C, w.2 (finiteAncestorLeft T w.1 x) ≤ -10 * (r : ℝ)) →
      let a := finiteAncestorLeft T w.1 A
      let b := finiteAncestorRight T w.1 A
      let c := finiteAncestorLeft T w.1 B
      let d := finiteAncestorRight T w.1 B
      let p := realFiniteCodeProjection T hT w.1 w.2
      0 ≤ a ∧ a ≤ c ∧ c < d ∧ d ≤ b ∧ b ≤ T ∧
        (∀ t ∈ Icc 0 T, p t ∈ closedBall (p 0) r → t ∈ finiteEndWindows T a b) ∧
        ∀ s t : finiteEndWindows T c d, (s : ℝ) ∈ finiteEndWindows T a b → (t : ℝ) ∈ finiteEndWindows T a b →
          p s ∈ closedBall (p 0) r → p t ∈ closedBall (p 0) r →
          dist (p s) (p t) = (finiteWindowChainEDistance T c d w.1 w.2 s t).toReal := by
  intro T hT
  filter_upwards [scaledFiniteSnakeLaw_ae_treeLabels Λ hΛ, scaledFiniteSnakeLaw_ae_root_coordinates Λ hΛ]
    with w hTree hRoot
  intro hMid hLow₁ hLow₂ hLow₃
  exact finiteCLG_localization_of_ancestor_label_bounds (pow_pos hΛ 4) hA hAB hBC w.1 w.2 hRoot.1
    hRoot.2.1 hMid hRoot.2.2.1 hTree r hr hLow₁ hLow₂ hLow₃

end WP.V5.Brownian.TangentCoding
