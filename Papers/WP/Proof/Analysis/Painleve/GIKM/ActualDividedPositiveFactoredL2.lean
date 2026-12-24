import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedPositiveSegmentCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveAiryTailDensity

/-! The original finite positive density in its analytic half-phase space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex MeasureTheory Set PainleveKapaevActual

/-- The actual trace difference divided by the complex positive half phase. -/
def actualDividedPositiveFactoredEntry (a ρ : ℝ) (x : ℂ) (i j : Fin 2) (s : ℝ) : ℂ :=
  let z := kapaevPositiveAiryTailPoint a ρ s
  (actualDividedSaddleBranch a x (-1) z i j - actualDividedSaddleBranch a x 2 z i j) /
    kapaevPositiveAiryTailHalfPhase a ρ s

theorem actualDividedPositiveFactoredEntry_restore (a ρ : ℝ) (x : ℂ) (i j : Fin 2) (s : ℝ) :
    let z := kapaevPositiveAiryTailPoint a ρ s
    kapaevPositiveAiryTailHalfPhase a ρ s * actualDividedPositiveFactoredEntry a ρ x i j s =
      actualDividedSaddleBranch a x (-1) z i j - actualDividedSaddleBranch a x 2 z i j := by
  dsimp only [actualDividedPositiveFactoredEntry, kapaevPositiveAiryTailHalfPhase]
  field_simp [Complex.exp_ne_zero]

/-- The actual positive trace difference lies in the original finite segment L² space. -/
theorem memLp_actualDividedPositiveFactoredEntry {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (i j : Fin 2) :
    MemLp (actualDividedPositiveFactoredEntry a ρ x i j) 2 (kapaevPositiveAiryTailMeasure ρ) := by
  let Z := kapaevPositiveAiryTailPoint a ρ
  let f := actualDividedPositiveFactoredEntry a ρ x i j
  let S := Icc 0 (3 - ρ)
  have hZ : Continuous Z := by unfold Z kapaevPositiveAiryTailPoint; fun_prop
  have hSlit (s : ℝ) (hs : s ∈ S) : Z s + 2 * (a : ℂ) ∈ slitPlane := by
    left
    rw [show Z s + 2 * (a : ℂ) = ((a * (ρ + s) : ℝ) : ℂ) by
      unfold Z; rw [kapaevPositiveAiryTailPoint_eq]; ring, ofReal_re]
    exact mul_pos h.positiveScale (add_pos_of_pos_of_nonneg h.positiveRadius hs.1)
  have hBranch (k : ℤ) : ContinuousOn (fun s => actualDividedSaddleBranch a x k (Z s) i j) S := by
    intro s hs
    have hB := analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx k (hSlit s hs)) i) j
    exact (hB.continuousAt.comp hZ.continuousAt).continuousWithinAt
  have hHalf : ContinuousOn (kapaevPositiveAiryTailHalfPhase a ρ) S := by
    intro s hs
    exact (((kapaevG_hasDerivAt_saddle a (hSlit s hs)).continuousAt.cexp).comp
      hZ.continuousAt).continuousWithinAt
  have hF : ContinuousOn f S :=
    ((hBranch (-1)).sub (hBranch 2)).div hHalf fun _ _ => Complex.exp_ne_zero _
  have hO : ContinuousOn f (Ioo (0 : ℝ) (3 - ρ)) := hF.mono Ioo_subset_Icc_self
  have hM : AEStronglyMeasurable f (kapaevPositiveAiryTailMeasure ρ) :=
    (hO.locallyIntegrableOn measurableSet_Ioo).aestronglyMeasurable
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  exact MemLp.of_bound hM B ((ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
    hB s (Ioo_subset_Icc_self hs))

end WP.Analysis.PainleveKapaevSaddleActual
