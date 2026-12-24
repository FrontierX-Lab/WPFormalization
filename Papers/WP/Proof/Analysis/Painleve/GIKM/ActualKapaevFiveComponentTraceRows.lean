import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveTailCrossValues

/-! The exact analytic cross terms in the five physical boundary rows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory Set PainleveCauchyActual

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

theorem kapaevFiveComponentBoundary_circle_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    ((kapaevFiveComponentBoundary h upper f).1.1.1 : AddCircle (1 : ℝ) → ℂ) =ᵐ[angularMeasure]
      fun θ => (kapaevMixedCauchyBoundary h upper f.1).1.1 θ +
        kapaevPositiveTailCauchy a ρ f.2 (kapaevMatchingCircle a (a * ρ) θ) :=
  (Lp.coeFn_add _ _).trans ((EventuallyEq.rfl : _ =ᵐ[angularMeasure] _).add
    (kapaevPositiveTailCircleOperator_analytic_ae h f.2))

theorem kapaevFiveComponentBoundary_leftPositive_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    ((kapaevFiveComponentBoundary h upper f).1.1.2.1 : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => (kapaevMixedCauchyBoundary h upper f.1).1.2.1 s +
        kapaevPositiveTailCauchy a ρ f.2 (kapaevAiryScaledLeftRay a 1 (ρ + s)) :=
  (Lp.coeFn_add _ _).trans ((EventuallyEq.rfl : _ =ᵐ[rayMeasure] _).add
    (kapaevPositiveTailExteriorOperator_analytic_ae h (ε := 1) (by norm_num) f.2))

theorem kapaevFiveComponentBoundary_leftNegative_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    ((kapaevFiveComponentBoundary h upper f).1.1.2.2 : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => (kapaevMixedCauchyBoundary h upper f.1).1.2.2 s +
        kapaevPositiveTailCauchy a ρ f.2 (kapaevAiryScaledLeftRay a (-1) (ρ + s)) :=
  (Lp.coeFn_add _ _).trans ((EventuallyEq.rfl : _ =ᵐ[rayMeasure] _).add
    (kapaevPositiveTailExteriorOperator_analytic_ae h (ε := -1) (by norm_num) f.2))

theorem kapaevFiveComponentBoundary_saddle_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    ((kapaevFiveComponentBoundary h upper f).1.2 : ℝ → ℂ) =ᵐ[volume]
      fun q => (kapaevMixedCauchyBoundary h upper f.1).2 q +
        kapaevPositiveTailCauchy a ρ f.2 (saddleContour a q) :=
  (Lp.coeFn_add _ _).trans ((EventuallyEq.rfl : _ =ᵐ[volume] _).add
    (kapaevPositiveTailSaddleOperator_analytic_ae h f.2))

/-- The new positive row consists of its own trace and the other four analytic values. -/
theorem kapaevFiveComponentBoundary_positive_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    let p := kapaevPositiveTailPhysicalDensity h f.2
    let own := if upper then upperRestrictedLineCauchyProjection measurableSet_Ioo p
      else lowerRestrictedLineCauchyProjection measurableSet_Ioo p
    ((kapaevFiveComponentBoundary h upper f).2 : ℝ → ℂ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
      fun s => own s + kapaevMixedPhysicalCauchy a ρ f.1 (kapaevPositiveAiryTailPoint a ρ s) := by
  intro p own
  let g := kapaevMixedPhysicalDensity h f.1
  let C := kapaevCirclePositiveTailOperator h.positiveScale h.positiveRadius g.1.1
  let EPos := kapaevExteriorPositiveTailOperator h.positiveScale (ε := 1) (by norm_num)
    h.positiveRadius g.1.2.1
  let ENeg := kapaevExteriorPositiveTailOperator h.positiveScale (ε := -1) (by norm_num)
    h.positiveRadius g.1.2.2
  let S := cauchyFactor⁻¹ • kapaevSaddlePositiveTailOperator h f.1.2
  let R := restrictPositiveTail ρ
  let X := cauchyFactor⁻¹ • R EPos
  let Y := cauchyFactor⁻¹ • R ENeg
  let Z := R C
  have hRow : (kapaevFiveComponentBoundary h upper f).2 =
      own + (R (C + cauchyFactor⁻¹ • (EPos + ENeg)) + S) := rfl
  rw [hRow, map_add, map_smul, map_add, smul_add]
  change ((own + ((Z + (X + Y)) + S) : KapaevPositiveAiryTailL2 ρ) : ℝ → ℂ) =ᵐ[_] _
  have hC := kapaevCirclePositiveTailOperator_analytic_ae h f.1
  have hX := kapaevExteriorPositiveTailOperator_analytic_ae h (ε := 1) (by norm_num)
    (kapaevMixedPhysicalDensity_rayPos_ae h f.1)
  have hY := kapaevExteriorPositiveTailOperator_analytic_ae h (ε := -1) (by norm_num)
    (kapaevMixedPhysicalDensity_rayNeg_ae h f.1)
  have hS := kapaevSaddlePositiveTailOperator_analytic_ae h f.1
  filter_upwards [hC, hX, hY, hS, Lp.coeFn_add own ((Z + (X + Y)) + S),
    Lp.coeFn_add (Z + (X + Y)) S, Lp.coeFn_add Z (X + Y), Lp.coeFn_add X Y]
    with s hCs hXs hYs hSs h₁ h₂ h₃ h₄
  change Z s = _ at hCs
  change X s = _ at hXs
  change Y s = _ at hYs
  change S s = _ at hSs
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, Pi.add_apply, h₄, Pi.add_apply, hCs, hXs, hYs, hSs,
    kapaevMixedPhysicalCauchy_eq_traced_sum]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
