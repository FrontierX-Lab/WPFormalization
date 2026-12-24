import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentBoundary
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCircleCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedContourAffine
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorFactoredL2
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorCauchyGerm
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedPositiveFactoredL2
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleFactoredL2

/-! Assemble the actual divided-frame jumps in their original five contour spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Complex MeasureTheory Set PainleveCauchyActual PainleveKapaevActual

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- The actual exterior radius in the physical horizontal coordinate. -/
def actualExteriorRadius (a ρ s : ℝ) : ℝ := a / 2 * s + a * ρ / 2

theorem actualExteriorRadius_eq (a ρ s : ℝ) : actualExteriorRadius a ρ s = a * (ρ + s) / 2 := by
  unfold actualExteriorRadius
  ring

theorem preimage_actualExteriorRadius_Ioi {a : ℝ} (ha : 0 < a) (ρ : ℝ) :
    actualExteriorRadius a ρ ⁻¹' Ioi (a * ρ / 2) = Ioi 0 := by
  ext s
  have hb : 0 < a / 2 := by positivity
  change a * ρ / 2 < a / 2 * s + a * ρ / 2 ↔ 0 < s
  rw [lt_add_iff_pos_left, mul_pos_iff_of_pos_left hb]

/-- The true phase-factored exterior jump in the original dimensionless variable. -/
def actualDividedScaledExteriorEntry (a ρ : ℝ) (x : ℂ) (upper : Bool) (i j : Fin 2) (s : ℝ) : ℂ :=
  actualDividedExteriorFactoredEntry a x upper i j (actualExteriorRadius a ρ s)

theorem actualDividedScaledExteriorEntry_restore (a ρ : ℝ) (x : ℂ) (upper : Bool)
    (i j : Fin 2) (s : ℝ) :
    kapaevExteriorHalfPhase a (if upper then 1 else -1) (ρ + s) *
      actualDividedScaledExteriorEntry a ρ x upper i j s =
    actualExteriorAdditiveEntry a x upper i j (actualExteriorRadius a ρ s) := by
  unfold kapaevExteriorHalfPhase actualDividedScaledExteriorEntry
  have h := actualDividedExteriorFactoredEntry_restore a x upper i j (actualExteriorRadius a ρ s)
  rw [actualExteriorRadius_eq] at h ⊢
  cases upper
  · rw [if_neg Bool.false_ne_true, ← kapaev_lowerPhysicalRay_eq_scaled]
    exact h
  · rw [if_pos rfl, ← kapaev_upperPhysicalRay_eq_scaled]
    exact h

theorem memLp_actualDividedScaledExteriorEntry {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (upper : Bool) (i j : Fin 2) : MemLp (actualDividedScaledExteriorEntry a ρ x upper i j) 2
      rayMeasure := by
  have hb : 0 < a / 2 := by have := h.positiveScale; positivity
  have hr : 0 < a * ρ / 2 := by have := h.positiveScale; have := h.positiveRadius; positivity
  have hF := memLpOn_actualDividedExteriorFactoredEntry h.positiveScale hr hx hZero upper i j
  rw [← restrict_Ioi_eq_restrict_Ici] at hF
  have hA := memLp_comp_restricted_affine hb (a * ρ / 2) measurableSet_Ioi hF
  change MemLp (actualDividedScaledExteriorEntry a ρ x upper i j) 2
    (volume.restrict (actualExteriorRadius a ρ ⁻¹' Ioi (a * ρ / 2))) at hA
  rwa [preimage_actualExteriorRadius_Ioi h.positiveScale] at hA

/-- The original additive jumps, with exactly the phases and measures of the fixed-point equation. -/
def actualDividedFiveComponentDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (i j : Fin 2) : KapaevFiveComponentDensity ρ :=
  ⟨⟨⟨(memLp_actualDividedCircleAdditiveJump h hx i j).toLp _,
    (memLp_actualDividedScaledExteriorEntry h hx hZero true i j).toLp _,
    (memLp_actualDividedScaledExteriorEntry h hx hZero false i j).toLp _⟩,
    (memLp_actualDividedSaddleFactoredEntry h.positiveScale hx hZero i j).toLp _⟩,
    (memLp_actualDividedPositiveFactoredEntry h hx i j).toLp _⟩

end WP.Analysis.PainleveKapaevSaddleActual
