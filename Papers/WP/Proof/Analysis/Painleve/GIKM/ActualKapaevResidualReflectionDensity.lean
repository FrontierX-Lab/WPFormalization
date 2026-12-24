import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevResidualReflectionMatrices

/-! The reflected residual density has the other original saddle multiplier. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter Matrix MeasureTheory Set PainleveKapaevActual
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

theorem exteriorResidual_eq_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) (i j : Fin 2) :
    (∀ᵐ s ∂rayMeasure, (kapaevFiveComponentResidualDensity h σ i j).1.1.2.1 s =
      kapaevPhysicalExteriorHalfJump a 1 (ρ + s) 0 (kapaevExteriorStokesResidual I) i j) ∧
    (∀ᵐ s ∂rayMeasure, (kapaevFiveComponentResidualDensity h σ i j).1.1.2.2 s =
      kapaevPhysicalExteriorHalfJump a (-1) (ρ + s) 0 (kapaevExteriorStokesResidual I) i j) := by
  exact ⟨kapaevExteriorResidualDensity_ae h.large (by norm_num) h.positiveRadius h.physicalRadius
      0 (kapaevExteriorStokesResidual I) i j,
    kapaevExteriorResidualDensity_ae h.large (by norm_num) h.positiveRadius h.physicalRadius
      0 (kapaevExteriorStokesResidual I) i j⟩

/-- The original full phase-factored residual at multiplier (i) reflects to multiplier zero. -/
theorem kapaevFiveComponentResidualDensity_reflect {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (i j : Fin 2) :
    kapaevFiveComponentReflectedDensity (kapaevFiveComponentResidualDensity h I i j) =
      kapaevFiveComponentResidualDensity h 0 i j := by
  let f := kapaevFiveComponentResidualDensity h I i j
  let z := kapaevFiveComponentResidualDensity h 0 i j
  let g := kapaevFiveComponentReflectedDensity f
  have hAngular := (Measure.measurePreserving_neg angularMeasure).quasiMeasurePreserving
  have hReal := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have hCircle : g.1.1.1 = z.1.1.1 := by
    apply Lp.ext
    filter_upwards [kapaevFiveComponentReflectedDensity_circle_ae f,
      kapaevStraightCircleResidualDensity_ae h i j,
      hAngular.ae (kapaevStraightCircleResidualDensity_ae h i j),
      kapaevStraightCircleResidualEntry_conj_ae h i j] with θ hG hZ hF hC
    change g.1.1.1 θ = z.1.1.1 θ
    change f.1.1.1 (-θ) = _ at hF
    change z.1.1.1 θ = _ at hZ
    rw [show g.1.1.1 θ = conj (f.1.1.1 (-θ)) from hG, hF, hC, conj_conj, hZ]
  have hSaddle : g.1.2 = z.1.2 := by
    apply Lp.ext
    filter_upwards [kapaevFiveComponentReflectedDensity_saddle_ae f,
      kapaevSplitSaddleResidualDensity_ae h.large 0 i j,
      hReal.ae (kapaevSplitSaddleResidualDensity_ae h.large I i j),
      Measure.ae_ne (volume : Measure ℝ) 0] with q hG hZ hF hq
    change g.1.2 q = z.1.2 q
    change f.1.2 (-q) = _ at hF
    change z.1.2 q = _ at hZ
    have hCoef : conj (if -q < 0 then I - I else I) = if q < 0 then -I else 0 := by
      rcases lt_or_gt_of_ne hq with hq | hq
      · simp only [ite_eq_right (by linarith : ¬ -q < 0), ite_eq_left hq, conj_I]
      · simp only [ite_eq_left (by linarith : -q < 0), ite_eq_right hq.not_gt, sub_self, map_zero]
    have hMat := congrArg (fun T : Mat2 => T i j) (kapaevVariableSaddleMatrix_conj h.positiveScale q)
    rw [show g.1.2 q = conj (f.1.2 (-q)) from hG, hF, hZ]
    unfold kapaevVariableSaddleResidualEntry
    simp only [map_mul, map_div₀, map_ofNat, hCoef, kapaevSaddleHalfPhase_conj h.positiveScale,
      conj_conj, Matrix.map_apply] at *
    rw [hMat, zero_sub]
  have hExtPlus : g.1.1.2.1 = z.1.1.2.1 := by
    apply Lp.ext
    filter_upwards [kapaevFiveComponentReflectedDensity_leftPositive_ae f, (exteriorResidual_eq_ae h I i j).2,
      (exteriorResidual_eq_ae h 0 i j).1,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))]
      with s hG hF hZ hs
    change f.1.1.2.2 s = _ at hF
    change z.1.1.2.1 s = _ at hZ
    change g.1.1.2.1 s = z.1.1.2.1 s
    rw [show g.1.1.2.1 s = -conj (f.1.1.2.2 s) from hG, hF, hZ]
    have hM := congrArg (fun T : Mat2 => T i j)
      (kapaevOriginalExteriorHalfJump_reflect h.positiveScale (add_pos h.positiveRadius hs))
    simpa only [Matrix.map_apply, Matrix.neg_apply, neg_neg] using congrArg Neg.neg hM
  have hExtMinus : g.1.1.2.2 = z.1.1.2.2 := by
    apply Lp.ext
    filter_upwards [kapaevFiveComponentReflectedDensity_leftNegative_ae f, (exteriorResidual_eq_ae h I i j).1,
      (exteriorResidual_eq_ae h 0 i j).2,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))]
      with s hG hF hZ hs
    change f.1.1.2.1 s = _ at hF
    change z.1.1.2.2 s = _ at hZ
    change g.1.1.2.2 s = z.1.1.2.2 s
    rw [show g.1.1.2.2 s = -conj (f.1.1.2.1 s) from hG, hF, hZ]
    have hM := congrArg (fun T : Mat2 => conj (T i j))
      (kapaevOriginalExteriorHalfJump_reflect h.positiveScale (add_pos h.positiveRadius hs))
    simpa only [Matrix.map_apply, Matrix.neg_apply, map_neg, conj_conj] using hM.symm
  have hPositive : g.2 = z.2 := by
    apply Lp.ext
    filter_upwards [kapaevFiveComponentReflectedDensity_positive_ae f,
      kapaevPositiveAiryTailResidualDensity_ae h i j,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0 : ℝ)) (b := 3 - ρ))]
      with s hG hF hs
    change f.2 s = _ at hF
    have hZ : z.2 s = kapaevPositiveAiryTailResidualEntry a ρ i j s := hF
    change g.2 s = z.2 s
    rw [show g.2 s = -conj (f.2 s) from hG, hF, hZ]
    have hJ := congrArg (fun T : Mat2 => T i j) (kapaevOriginalPositiveHalfJump_reflect h hs).1
    simpa only [Matrix.map_apply, Matrix.neg_apply, Matrix.of_apply, neg_neg] using congrArg Neg.neg hJ
  exact Prod.ext (Prod.ext (Prod.ext hCircle (Prod.ext hExtPlus hExtMinus)) hSaddle) hPositive

end WP.Analysis.PainleveKapaevSaddleActual
