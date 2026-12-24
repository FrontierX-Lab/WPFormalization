import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorHolomorphicSides
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorJumpIntegrable
import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalHalfLineCauchySubtraction

/-! Subtracting the complete physical exterior Cauchy integral removes the original
jump in the ambient spectral variable at any nonjunction point of either ray. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Set PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

/-- The original additive exterior jump in the original horizontal radial coordinate. -/
def actualExteriorAdditiveEntry (a : ℝ) (x : ℂ) (upper : Bool) (i j : Fin 2) (t : ℝ) : ℂ :=
  (if upper then actualDividedUpperExteriorAdditiveJump a x t else
    actualDividedLowerExteriorAdditiveJump a x t) i j

/-- Full exterior Cauchy integral with the true affine derivative and the true circle cutoff. -/
def actualDividedExteriorCauchy (a ρ : ℝ) (x : ℂ) (upper : Bool) (i j : Fin 2) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ t in Ici (a*ρ/2),
    actualExteriorDirection upper * actualExteriorAdditiveEntry a x upper i j t /
      (actualExteriorHolomorphicChart a upper (t : ℂ) - z)

/-- Pulling the literal oriented integral into the exterior chart cancels exactly the affine slope. -/
theorem actualDividedExteriorCauchy_eq_chart (a ρ : ℝ) (x : ℂ) (upper : Bool)
    (i j : Fin 2) (z : ℂ) :
    actualDividedExteriorCauchy a ρ x upper i j z =
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ t in Ici (a*ρ/2),
        actualExteriorAdditiveEntry a x upper i j t /
          ((t : ℂ) - actualExteriorHolomorphicInverse a upper z) := by
  unfold actualDividedExteriorCauchy
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have hEq : actualExteriorHolomorphicChart a upper (t : ℂ) - z =
      actualExteriorDirection upper * ((t : ℂ) - actualExteriorHolomorphicInverse a upper z) := by
    conv_lhs => rw [←actualExteriorHolomorphicChart_inverse a upper z]
    unfold actualExteriorHolomorphicChart
    ring
  rw [hEq,mul_div_mul_left _ _ (actualExteriorDirection_ne_zero upper)]

private theorem exteriorChart_shift_slit (a : ℝ) (upper : Bool) {q : ℝ} (hq : 0 < q) :
    actualExteriorHolomorphicChart a upper (q : ℂ) + 2*(a : ℂ) ∈ slitPlane := by
  right
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h := mul_ne_zero hs.ne' hq.ne'
  rw [actualExteriorHolomorphicChart_real]
  cases upper <;> simpa [kapaevPhysicalUpperRay,kapaevPhysicalLowerRay,Complex.add_im,Complex.mul_im] using h

/-- In the original spectral variable the whole positively oriented exterior
Cauchy integral cancels the actual physical jump through each interior point. -/
theorem actual_divided_exterior_ambient_subtraction_germ {a ρ q : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (hq : a*ρ/2 < q) (upper : Bool) (i j : Fin 2) :
    let φ := actualExteriorHolomorphicChart a upper
    let ψ := actualExteriorHolomorphicInverse a upper
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (φ (q : ℂ)) ∧
      ∀ᶠ z in 𝓝 (φ (q : ℂ)), (ψ z).im ≠ 0 →
        actualKapaevDeformedCorrection a ρ x z i j -
          actualDividedExteriorCauchy a ρ x upper i j z = E z := by
  let φ := actualExteriorHolomorphicChart a upper
  let ψ := actualExteriorHolomorphicInverse a upper
  let A (w : ℂ) := actualDividedSaddleBranch a x (if upper then -2 else 2) (φ w) i j
  let B (w : ℂ) := actualDividedSaddleBranch a x (if upper then -1 else 3) (φ w) i j
  let f := actualExteriorAdditiveEntry a x upper i j
  have hr : 0 < a*ρ/2 := half_pos (mul_pos h.positiveScale h.positiveRadius)
  have hq₁ : 0 < q := hr.trans hq
  have hSlit := exteriorChart_shift_slit a upper hq₁
  have hφ : AnalyticAt ℂ φ (q : ℂ) := actualExteriorHolomorphicChart_analytic a upper _
  have hBranches (k : ℤ) : AnalyticAt ℂ
      (fun z => actualDividedSaddleBranch a x k (φ z) i j) (q : ℂ) := by
    have hB' := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
      (actualDividedSaddleBranch_analyticAt hx k hSlit) i) j
    exact hB'.comp hφ
  have hA : AnalyticAt ℂ A (q : ℂ) := hBranches _
  have hB : AnalyticAt ℂ B (q : ℂ) := hBranches _
  have hf : IntegrableOn f (Ici (a*ρ/2)) :=
    actual_divided_exterior_jump_integrableOn h.positiveScale hr hx hZero upper i j
  have hTrace : ∀ᶠ t : ℝ in 𝓝 q, f t = A (t : ℂ) - B (t : ℂ) := by
    apply Eventually.of_forall
    intro t
    dsimp only [f,A,B,φ,actualExteriorAdditiveEntry]
    rw [actualExteriorHolomorphicChart_real]
    cases upper <;> rfl
  obtain ⟨E,hE,hC⟩ := halfLine_cauchy_subtraction_germ hq hA hB hf hTrace
  have hC' : ∀ᶠ w in 𝓝 (q : ℂ),
      (0 < w.im → A w - actualDividedExteriorCauchy a ρ x upper i j (φ w) = E w) ∧
        (w.im < 0 → B w - actualDividedExteriorCauchy a ρ x upper i j (φ w) = E w) := by
    simpa only [actualDividedExteriorCauchy_eq_chart,φ,actualExteriorHolomorphicInverse_chart] using hC
  have hSides := eventually_actualDividedExterior_eq_holomorphic_sides h hq x upper
  have hψ : AnalyticAt ℂ ψ (φ (q : ℂ)) := actualExteriorHolomorphicInverse_analytic a upper _
  have hZ : ψ (φ (q : ℂ)) = (q : ℂ) := actualExteriorHolomorphicInverse_chart a upper _
  have hψT : Tendsto ψ (𝓝 (φ (q : ℂ))) (𝓝 (q : ℂ)) := by
    simpa only [hZ] using hψ.continuousAt.tendsto
  refine ⟨E ∘ ψ,hE.comp_of_eq hψ hZ,?_⟩
  filter_upwards [hψT.eventually hC',hψT.eventually hSides] with z hz hSide hIm
  have hRec : φ (ψ z) = z := actualExteriorHolomorphicChart_inverse a upper z
  rcases lt_or_gt_of_ne hIm with hneg | hpos
  · have h := congrArg (fun M : Mat2 => M i j) (hSide.2 hneg)
    change actualKapaevDeformedCorrection a ρ x (φ (ψ z)) i j = B (ψ z) at h
    rw [hRec] at h
    simpa only [hRec, h, Function.comp_apply] using hz.2 hneg
  · have h := congrArg (fun M : Mat2 => M i j) (hSide.1 hpos)
    change actualKapaevDeformedCorrection a ρ x (φ (ψ z)) i j = A (ψ z) at h
    rw [hRec] at h
    simpa only [hRec, h, Function.comp_apply] using hz.1 hpos

end WP.Analysis.PainleveKapaevSaddleActual
