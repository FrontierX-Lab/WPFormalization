import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevStraightAiryMatchBound

/-! The inverse matching density for the Airy frame on the straight physical rays. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter Matrix MeasureTheory
open PainleveKapaevActual PainleveInfinityActual PainleveCauchyActual PainleveVerticalActual
open scoped Matrix.Norms.Elementwise

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

/-- The same straight matching matrix has measurable physical entries. -/
theorem measurable_kapaevStraightAiryMatch_entry {a : ℝ} (ha : 0 < a) (i j : Fin 2) :
    Measurable (fun u => kapaevStraightAiryMatch a u i j) := by
  have hL (k l : Fin 2) := measurable_kapaevStraightAiryLocalR_entry a k l
  have hG : Measurable (fun u : ℂ => kapaevG a (u - 2 * (a : ℂ))) := by
    unfold kapaevG
    fun_prop
  have hD (i j : Fin 2) : Measurable (fun u : ℂ =>
      phaseDiagonal (-kapaevG a (u - 2 * (a : ℂ))) i j) := by
    fin_cases i <;> fin_cases j <;> simp only [phaseDiagonal, neg_neg] <;> fun_prop
  have hI (k l : Fin 2) : Measurable (fun u => branchGaugeInv u k l) := by
    simpa only [kapaevSaddleOuterGaugeInv, zero_div, zero_mul, zero_smul, sub_zero, mul_one] using
      measurable_kapaevSaddleOuterGaugeInv_entry ha 0 k l
  unfold kapaevStraightAiryMatch
  simp only [Matrix.mul_apply]
  fun_prop

/-- The inverse straight match minus the identity on the original angular measure. -/
def kapaevStraightCircleResidualEntry (a ρ : ℝ) (i j : Fin 2) (θ : AddCircle (1 : ℝ)) : ℂ :=
  ((kapaevStraightAiryMatch a (kapaevMatchingCircleDisplacement (a * ρ) θ)).adjugate - 1) i j

private lemma measurable_kapaevStraightCircleResidualEntry {a ρ : ℝ} (ha : 0 < a) (i j : Fin 2) :
    Measurable (kapaevStraightCircleResidualEntry a ρ i j) := by
  have hF := (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
  have hU : Measurable (kapaevMatchingCircleDisplacement (a * ρ)) := by
    unfold kapaevMatchingCircleDisplacement
    fun_prop
  have hM (i j : Fin 2) := (measurable_kapaevStraightAiryMatch_entry ha i j).comp hU
  unfold kapaevStraightCircleResidualEntry
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.adjugate_fin_two, Matrix.sub_apply, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one] <;> fun_prop

/-- The inverse residual has the matching matrix's inverse scale and radius bound. -/
theorem exists_norm_kapaevStraightCircleResidualEntry_scale_radius_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a ρ : ℝ}, KapaevMixedContourScale a ρ → ∀ i j : Fin 2,
      ∀ᵐ θ ∂angularMeasure, ‖kapaevStraightCircleResidualEntry a ρ i j θ‖ ≤ C / (a * (a * ρ)) := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_kapaevStraightAiryMatch_scale_radius_le
  refine ⟨C, hC, ?_⟩
  intro a ρ h i j
  have hR := mul_pos h.positiveScale h.positiveRadius
  filter_upwards [ae_kapaevMatchingCircleDisplacement_sector h.positiveScale hR,
    ae_kapaevMatchingCircleDisplacement_straight_sector hR] with θ hGood hStraight
  let u := kapaevMatchingCircleDisplacement (a * ρ) θ
  have hu : ‖u‖ = a * ρ := norm_kapaevMatchingCircleDisplacement hR.le θ
  have hOne : 1 ≤ ‖u‖ := by rw [hu]; exact h.physicalRadius
  have hDisk : ‖u‖ ≤ a := calc
    _ = a * ρ := hu
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
    _ = _ := mul_one _
  change ‖((kapaevStraightAiryMatch a u).adjugate - 1) i j‖ ≤ _
  exact (norm_kapaevAdjugateSubOne_entry_le (kapaevStraightAiryMatch a u) i j).trans
    ((hBound h.large hGood.1 hOne hDisk hStraight hGood.2).trans_eq (by rw [hu]))

/-- The inverse residual has the same uniform inverse-radius bound as the matching matrix. -/
theorem exists_norm_kapaevStraightCircleResidualEntry_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a ρ : ℝ}, KapaevMixedContourScale a ρ → ∀ i j : Fin 2,
      ∀ᵐ θ ∂angularMeasure, ‖kapaevStraightCircleResidualEntry a ρ i j θ‖ ≤ C / (a * ρ) := by
  obtain ⟨C, hC, h⟩ := exists_norm_kapaevStraightCircleResidualEntry_scale_radius_le
  refine ⟨C, hC, fun ha i j => (h ha i j).mono fun _ ht => ht.trans ?_⟩
  exact div_le_div_of_nonneg_left hC (mul_pos ha.positiveScale ha.positiveRadius)
    (le_mul_of_one_le_left (mul_nonneg ha.positiveScale.le ha.positiveRadius.le) ha.large)

private lemma kapaevStraightCircleResidualEntry_memLp {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (i j : Fin 2) : MemLp (kapaevStraightCircleResidualEntry a ρ i j) 2 angularMeasure := by
  obtain ⟨C, _, hC⟩ := exists_norm_kapaevStraightCircleResidualEntry_le
  exact MemLp.of_bound
    (measurable_kapaevStraightCircleResidualEntry h.positiveScale i j).aestronglyMeasurable
    (C / (a * ρ)) (hC h i j)

def kapaevStraightCircleResidualDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    Fin 2 → Fin 2 → CircleCauchyL2 :=
  fun i j => (kapaevStraightCircleResidualEntry_memLp h i j).toLp _

theorem kapaevStraightCircleResidualDensity_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (i j : Fin 2) :
    (kapaevStraightCircleResidualDensity h i j : AddCircle (1 : ℝ) → ℂ) =ᵐ[angularMeasure]
      kapaevStraightCircleResidualEntry a ρ i j :=
  (kapaevStraightCircleResidualEntry_memLp h i j).coeFn_toLp

end WP.Analysis.PainleveKapaevSaddleActual
