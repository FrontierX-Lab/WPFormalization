import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMatchingCircleSectors
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevExteriorJumpDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedCauchy

/-! The original physical matching-circle residual with its literal almost-everywhere entries. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Matrix Filter MeasureTheory Set ActualAiry
open PainleveKapaevActual PainleveInfinityActual PainleveCauchyActual
open scoped Matrix.Norms.Elementwise

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

private def normalizedAiryRBorel (z : ℂ) : Mat2 := by
  classical
  exact normalizedAiryDomain.piecewise normalizedAiryR (fun _ => 0) z

private lemma normalizedAiryRBorel_measurable : Measurable normalizedAiryRBorel := by
  classical
  unfold normalizedAiryRBorel
  exact normalizedAiryR_analytic.continuousOn.measurable_piecewise continuousOn_const
    normalizedAiryDomain_isOpen.measurableSet

private def normalizedAiryRNormBorel (z : ℂ) : Mat2 :=
  (1 / (Real.sqrt 2 : ℂ)) • airyQ *
    Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)] * normalizedAiryRBorel z *
      Matrix.diagonal ![exp (airySaddlePhase z), exp (-airySaddlePhase z)]

private lemma normalizedAiryRNormBorel_eq {z : ℂ} (hz : z ∈ normalizedAiryDomain) :
    normalizedAiryRNormBorel z = normalizedAiryRNorm z := by
  classical
  simp only [normalizedAiryRNormBorel, normalizedAiryRNorm, normalizedAiryRBorel,
    Set.piecewise, hz, ite_true]

set_option maxHeartbeats 600000 in
-- Each entry is a finite sum of products of the original phase and gauge entries.
private lemma normalizedAiryRNormBorel_entry_measurable (i j : Fin 2) :
    Measurable (fun z => normalizedAiryRNormBorel z i j) := by
  have hR (p q : Fin 2) : Measurable (fun z => normalizedAiryRBorel z p q) :=
    (measurable_pi_apply q).comp ((measurable_pi_apply p).comp normalizedAiryRBorel_measurable)
  have hFront (i j : Fin 2) : Measurable (fun z : ℂ =>
      (Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)] : Mat2) i j) := by
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hBack (i j : Fin 2) : Measurable (fun z : ℂ =>
      (Matrix.diagonal ![exp (airySaddlePhase z), exp (-airySaddlePhase z)] : Mat2) i j) := by
    fin_cases i <;> fin_cases j <;> simp [airySaddlePhase] <;> fun_prop
  simp only [normalizedAiryRNormBorel, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- The original matching-circle jump with its identity part removed. -/
def kapaevCircleResidualEntry (a ρ : ℝ) (σ : ℂ) (i j : Fin 2) (θ : AddCircle (1 : ℝ)) : ℂ :=
  (kapaevAirySaddlePhysicalMatch a σ (kapaevMatchingCircleDisplacement (a * ρ) θ) - 1) i j

private def kapaevCircleResidualEntryBorel (a ρ : ℝ) (σ : ℂ) (i j : Fin 2)
    (θ : AddCircle (1 : ℝ)) : ℂ :=
  let u := kapaevMatchingCircleDisplacement (a * ρ) θ
  (kapaevSaddleOuterGauge a σ u * normalizedAiryRNormBorel (kapaevAiryCoordinate a u) *
    kapaevSaddleOuterGaugeInv a σ u - 1) i j

private lemma kapaevCircleResidualEntryBorel_measurable {a ρ : ℝ} (ha : 0 < a)
    (σ : ℂ) (i j : Fin 2) : Measurable (kapaevCircleResidualEntryBorel a ρ σ i j) := by
  have hF := (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
  have hU : Measurable (kapaevMatchingCircleDisplacement (a * ρ)) := by
    unfold kapaevMatchingCircleDisplacement
    fun_prop
  have hZ := measurable_kapaevAiryCoordinate a
  have hR (p q : Fin 2) := normalizedAiryRNormBorel_entry_measurable p q
  have hP (p q : Fin 2) := measurable_kapaevSaddleOuterGauge_entry ha σ p q
  have hQ (p q : Fin 2) := measurable_kapaevSaddleOuterGaugeInv_entry ha σ p q
  change Measurable (fun θ => kapaevCircleResidualEntryBorel a ρ σ i j θ)
  simp only [kapaevCircleResidualEntryBorel, Matrix.sub_apply, Matrix.mul_apply]
  fun_prop

private lemma kapaevCircleResidualEntryBorel_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) (i j : Fin 2) : kapaevCircleResidualEntry a ρ σ i j =ᵐ[angularMeasure]
      kapaevCircleResidualEntryBorel a ρ σ i j := by
  have hR : 0 < a * ρ := mul_pos h.positiveScale h.positiveRadius
  filter_upwards [ae_kapaevMatchingCircleDisplacement_sector h.positiveScale hR] with θ hGood
  let u := kapaevMatchingCircleDisplacement (a * ρ) θ
  have hu : ‖u‖ = a * ρ := norm_kapaevMatchingCircleDisplacement hR.le θ
  have ha : 0 < a := h.positiveScale
  have hD : ‖u‖ ≤ a := calc
    _ = a * ρ := hu
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left h.radiusLeOne ha.le
    _ = _ := mul_one _
  have hζ : kapaevAiryCoordinate a u ≠ 0 := by
    intro hz
    have hDom : kapaevAiryCoordinate a u ∈ normalizedAiryDomain := hGood.2
    rw [hz] at hDom
    exact hDom ⟨1, 0, le_rfl, by simp [airyRayPoint]⟩
  change (kapaevAirySaddlePhysicalMatch a σ u - 1) i j =
    (kapaevSaddleOuterGauge a σ u * normalizedAiryRNormBorel (kapaevAiryCoordinate a u) *
      kapaevSaddleOuterGaugeInv a σ u - 1) i j
  rw [kapaevAirySaddlePhysicalMatch_eq ha σ hGood.1,
    kapaevAirySaddleNormalizedLocalModel_eq ha,
    kapaevAiryNormalizedLocalR_eq ha hGood.1 (by linarith only [hD, ha]) hζ,
    normalizedAiryRNormBorel_eq (z := kapaevAiryCoordinate a u) hGood.2]

/-- The actual matching circle has a uniform inverse-physical-radius residual bound. -/
theorem exists_norm_kapaevCircleResidualEntry_le (σ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a ρ : ℝ}, KapaevMixedContourScale a ρ → ∀ i j : Fin 2,
      ∀ᵐ θ ∂angularMeasure, ‖kapaevCircleResidualEntry a ρ σ i j θ‖ ≤ C / (a * ρ) := by
  obtain ⟨C, hC, hNorm⟩ := exists_norm_kapaevAirySaddlePhysicalMatch_sub_one_le σ
  refine ⟨C, hC, ?_⟩
  intro a ρ h i j
  have hR : 0 < a * ρ := mul_pos h.positiveScale h.positiveRadius
  filter_upwards [ae_kapaevMatchingCircleDisplacement_sector h.positiveScale hR] with θ hGood
  let u := kapaevMatchingCircleDisplacement (a * ρ) θ
  have hu : ‖u‖ = a * ρ := norm_kapaevMatchingCircleDisplacement hR.le θ
  have hD : ‖u‖ ≤ a := calc
    _ = a * ρ := hu
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
    _ = _ := mul_one _
  change ‖(kapaevAirySaddlePhysicalMatch a σ u - 1) i j‖ ≤ C / (a * ρ)
  have hOne : 1 ≤ ‖u‖ := by rw [hu]; exact h.physicalRadius
  have hEntry := Matrix.norm_entry_le_entrywise_sup_norm
    (kapaevAirySaddlePhysicalMatch a σ u - 1) (i := i) (j := j)
  exact hEntry.trans ((hNorm h.large hGood.1 hOne hD hGood.2).trans_eq (by rw [hu]))

/-- The literal original circle residual is square-integrable in the angular measure. -/
theorem kapaevCircleResidualEntry_memLp {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) (i j : Fin 2) : MemLp (kapaevCircleResidualEntry a ρ σ i j) 2 angularMeasure := by
  obtain ⟨C, _, hNorm⟩ := exists_norm_kapaevCircleResidualEntry_le σ
  have hm : AEStronglyMeasurable (kapaevCircleResidualEntryBorel a ρ σ i j) angularMeasure :=
    (kapaevCircleResidualEntryBorel_measurable h.positiveScale σ i j).aestronglyMeasurable
  exact MemLp.of_bound (hm.congr (kapaevCircleResidualEntryBorel_ae h σ i j).symm)
    (C / (a * ρ)) (hNorm h i j)

/-- The actual circle residual matrix in its original angular L² space. -/
def kapaevCircleResidualDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (σ : ℂ) :
    Fin 2 → Fin 2 → CircleCauchyL2 :=
  fun i j => (kapaevCircleResidualEntry_memLp h σ i j).toLp _

/-- The circle density has the original physical matching entries almost everywhere. -/
theorem kapaevCircleResidualDensity_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) (i j : Fin 2) :
    (kapaevCircleResidualDensity h σ i j : AddCircle (1 : ℝ) → ℂ) =ᵐ[angularMeasure]
      kapaevCircleResidualEntry a ρ σ i j :=
  (kapaevCircleResidualEntry_memLp h σ i j).coeFn_toLp

end WP.Analysis.PainleveKapaevSaddleActual
