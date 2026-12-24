import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPhysicalExteriorJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.CrossRayCauchyOperator

/-! The original conjugated exterior residual as a bounded matrix density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Set
open PainleveKapaevActual PainleveInfinityActual PainleveCauchyActual
open scoped Matrix.Norms.Elementwise

private lemma measurable_actualSaddleCauchy {a : ℝ} (ha : 0 < a) : Measurable (actualSaddleCauchy a) := by
  have hS := (saddleContour_continuous a).measurable
  have hI : Measurable (actualSaddleIntegrand a) := by
    change Measurable (fun q => actualSaddleIntegrand a q)
    simp_rw [actualSaddleIntegrand_eq ha]
    have hC := saddleCore_continuous.measurable
    have hD := (saddleContourDeriv_continuous a).measurable
    fun_prop
  have hF : Measurable (fun p : ℂ × ℝ => actualSaddleIntegrand a p.2 / (saddleContour a p.2 - p.1)) :=
    (hI.comp measurable_snd).div ((hS.comp measurable_snd).sub measurable_fst)
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_branchGauge_entry (i j : Fin 2) :
    Measurable (fun u => branchGauge u i j) := by
  have hQuarter : Measurable branchQuarter := by unfold branchQuarter; fun_prop
  fin_cases i <;> fin_cases j <;>
    simp only [branchGauge, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop

private lemma measurable_branchGaugeInv_entry (i j : Fin 2) :
    Measurable (fun u => branchGaugeInv u i j) := by
  have hQuarter : Measurable branchQuarter := by unfold branchQuarter; fun_prop
  fin_cases i <;> fin_cases j <;>
    simp only [branchGaugeInv, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop

lemma measurable_kapaevSaddleOuterGauge_entry {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) :
    Measurable (fun u => kapaevSaddleOuterGauge a σ u i j) := by
  have hC := measurable_actualSaddleCauchy ha
  have hG (k : Fin 2) := measurable_branchGauge_entry k j
  simp only [kapaevSaddleOuterGauge, actualSaddleModel, Matrix.mul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  fun_prop

lemma measurable_kapaevSaddleOuterGaugeInv_entry {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) :
    Measurable (fun u => kapaevSaddleOuterGaugeInv a σ u i j) := by
  have hC := measurable_actualSaddleCauchy ha
  have hG (k : Fin 2) := measurable_branchGaugeInv_entry i k
  simp only [kapaevSaddleOuterGaugeInv, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- The residual exterior matrix jump uses the original matching radius and physical gauge. -/
def kapaevExteriorResidualEntry (a ε ρ : ℝ) (σ : ℂ) (D : Mat2) (i j : Fin 2) (s : ℝ) : ℂ :=
  kapaevPhysicalExteriorHalfJump a ε (ρ + s) σ D i j

/-- Each original residual entry is measurable in the excess radius. -/
theorem measurable_kapaevExteriorResidualEntry {a : ℝ} (ha : 0 < a) (ε ρ : ℝ) (σ : ℂ)
    (D : Mat2) (i j : Fin 2) : Measurable (kapaevExteriorResidualEntry a ε ρ σ D i j) := by
  have hP (k l : Fin 2) := measurable_kapaevSaddleOuterGauge_entry ha σ k l
  have hQ (k l : Fin 2) := measurable_kapaevSaddleOuterGaugeInv_entry ha σ k l
  have hU : Measurable (kapaevExteriorDisplacement a ε) := by
    unfold kapaevExteriorDisplacement kapaevAiryScaledLeftRay
    fun_prop
  have hPhase : Measurable (kapaevExteriorHalfPhase a ε) := by
    unfold kapaevExteriorHalfPhase kapaevAiryScaledLeftRay kapaevG
    fun_prop
  change Measurable (fun s => kapaevPhysicalExteriorHalfJump a ε (ρ + s) σ D i j)
  simp only [kapaevPhysicalExteriorHalfJump, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  fun_prop

/-- The literal matrix entries decay exponentially in their original real excess radius. -/
theorem exists_norm_kapaevExteriorResidualEntry_le (σ : ℂ) (D : Mat2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a ε ρ : ℝ}, 1 ≤ a → ε ^ 2 = 1 → 0 < ρ → 1 ≤ a * ρ →
      ∀ i j : Fin 2, ∀ s > 0, ‖kapaevExteriorResidualEntry a ε ρ σ D i j s‖ ≤
        C * Real.exp (-4 * a) * Real.exp (-(1 / 5 : ℝ) * s) := by
  obtain ⟨C, hC, h⟩ := exists_norm_kapaevPhysicalExteriorHalfJump_le σ D
  refine ⟨C, hC, ?_⟩
  intro a ε ρ ha hε hρ hTail i j s hs
  have hA : 0 < a := by linarith only [ha]
  have hRad := hTail.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs.le) hA.le)
  have hS : s ≤ a * (ρ + s) := calc
    _ ≤ a * s := le_mul_of_one_le_left hs.le ha
    _ ≤ _ := by nlinarith only [mul_nonneg hA.le hρ.le]
  exact ((Matrix.norm_entry_le_entrywise_sup_norm
    (kapaevPhysicalExteriorHalfJump a ε (ρ + s) σ D) (i := i) (j := j)).trans
      (h ha hε (by positivity) hRad)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hS])) (by positivity))

/-- All original residual jump entries are square-integrable on the actual exterior ray. -/
theorem kapaevExteriorResidualEntry_memLp {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) (σ : ℂ) (D : Mat2) (i j : Fin 2) :
    MemLp (kapaevExteriorResidualEntry a ε ρ σ D i j) 2 (volume.restrict (Ioi 0)) := by
  have hA : 0 < a := by linarith only [ha]
  obtain ⟨C, hC, hNorm⟩ := exists_norm_kapaevExteriorResidualEntry_le σ D
  let A := C * Real.exp (-4 * a)
  have hM := measurable_kapaevExteriorResidualEntry hA ε ρ σ D i j
  apply (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr
  have hInt := (integrableOn_exp_mul_Ioi (a := -(2 / 5 : ℝ)) (by norm_num) 0).const_mul (A ^ 2)
  apply hInt.mono' ((hM.norm.pow_const (2 : ℕ)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hNorm ha hε hρ hTail i j s hs) 2).trans_eq ?_
  change (A * Real.exp (-(1 / 5 : ℝ) * s)) ^ 2 = _
  rw [mul_pow, pow_two (Real.exp (-(1 / 5 : ℝ) * s)), ← Real.exp_add]
  congr 2
  ring

/-- The original residual phase-weighted exterior jump as an L² matrix density. -/
def kapaevExteriorResidualDensity {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) (σ : ℂ) (D : Mat2) : Fin 2 → Fin 2 → CauchyHalfRayL2 :=
  fun i j => (kapaevExteriorResidualEntry_memLp ha hε hρ hTail σ D i j).toLp _

/-- The L² residual has the literal original matrix entries. -/
theorem kapaevExteriorResidualDensity_ae {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) (σ : ℂ) (D : Mat2) (i j : Fin 2) :
    (kapaevExteriorResidualDensity ha hε hρ hTail σ D i j : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      kapaevExteriorResidualEntry a ε ρ σ D i j :=
  (kapaevExteriorResidualEntry_memLp ha hε hρ hTail σ D i j).coeFn_toLp

end WP.Analysis.PainleveKapaevSaddleActual
