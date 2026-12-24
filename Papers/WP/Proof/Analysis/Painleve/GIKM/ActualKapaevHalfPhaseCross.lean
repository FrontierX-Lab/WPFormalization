import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevHalfPhase
import Papers.WP.Proof.Analysis.Painleve.GIKM.BoundedContourKernel
import Papers.WP.Proof.Analysis.Painleve.GIKM.CrossRayCauchyOperator

/-! Bounded literal cross-contour operators with one factor of the original complex phase. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex MeasureTheory Set Filter PainleveCauchyActual
open scoped ENNReal

private abbrev SaddleL2 := Lp ℂ 2 (volume : Measure ℝ)
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- The literal half-phase Cauchy kernel from an original exterior ray to the saddle. -/
def kapaevExteriorSaddleHalfKernel (a ε ρ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) /
    (kapaevAiryScaledLeftRay a ε (ρ + p.2) - saddleContour a p.1) *
      kapaevExteriorHalfPhase a ε (ρ + p.2)

/-- The literal half-phase Cauchy kernel from the saddle to an original exterior ray. -/
def kapaevSaddleExteriorHalfKernel (a ε ρ : ℝ) (p : ℝ × ℝ) : ℂ :=
  saddleContourDeriv a p.2 / (saddleContour a p.2 - kapaevAiryScaledLeftRay a ε (ρ + p.1)) *
    kapaevSaddleHalfPhase a p.2

private lemma measurable_kapaevExteriorSaddleHalfKernel (a ε ρ : ℝ) :
    Measurable (kapaevExteriorSaddleHalfKernel a ε ρ) := by
  have hS := (saddleContour_continuous a).measurable
  unfold kapaevExteriorSaddleHalfKernel kapaevExteriorHalfPhase kapaevAiryScaledLeftRay kapaevG
  fun_prop

private lemma measurable_kapaevSaddleExteriorHalfKernel (a ε ρ : ℝ) :
    Measurable (kapaevSaddleExteriorHalfKernel a ε ρ) := by
  have hS := (saddleContour_continuous a).measurable
  have hD := (saddleContourDeriv_continuous a).measurable
  unfold kapaevSaddleExteriorHalfKernel kapaevSaddleHalfPhase kapaevAiryScaledLeftRay kapaevG
  fun_prop

private lemma halfRadius_le_saddleSquare (q s ρ : ℝ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) :
    (1 + |q| + s) / 2 ≤ 1 + q ^ 2 + (ρ + s) := by
  nlinarith only [sq_nonneg (|q| - 1 / 4), sq_abs q, hs, hρ]

private lemma norm_kapaevExteriorSaddleHalfKernel_le {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) (q s : ℝ) (hs : 0 < s) :
    ‖kapaevExteriorSaddleHalfKernel a ε ρ (q, s)‖ ≤
      4 * Real.exp (-4 * a) / (1 + |q| + |s|) := by
  have hr : 0 ≤ ρ + s := by positivity
  have hT := hTail.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs.le) ha.le)
  have hE : ‖kapaevExteriorHalfPhase a ε (ρ + s)‖ ≤ Real.exp (-4 * a) :=
    (norm_kapaevExteriorHalfPhase_le ha hε hr hT).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ha.le hr])))
  have hD : (2 : ℝ) / (1 + q ^ 2 + (ρ + s)) ≤ 4 / (1 + |q| + s) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [halfRadius_le_saddleSquare q s ρ hs.le hρ.le]
  unfold kapaevExteriorSaddleHalfKernel
  dsimp only
  rw [norm_mul, abs_of_pos hs]
  refine (mul_le_mul ((norm_kapaevAiryLeftRay_to_saddle_kernel_le ha hε hr q).trans hD)
    hE (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

private lemma norm_kapaevSaddleExteriorHalfKernel_le {a ε ρ : ℝ} (ha : 1 ≤ a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (s q : ℝ) (hs : 0 < s) :
    ‖kapaevSaddleExteriorHalfKernel a ε ρ (s, q)‖ ≤
      720 * Real.exp (-(24 / 5 : ℝ) * saddleScale a) / (1 + |s| + |q|) := by
  have hA : 0 < a := by linarith only [ha]
  have hr : 0 ≤ ρ + s := by positivity
  let E := Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  let d := 1 + q ^ 2 + (ρ + s)
  have hd : 0 < d := by positivity
  have hNum := norm_kapaevSaddleHalfPhase_one_add_abs_le ha q
  have hD : (1 + s + |q|) / 2 ≤ d := by
    dsimp only [d]
    linarith only [halfRadius_le_saddleSquare q s ρ hs.le hρ.le]
  unfold kapaevSaddleExteriorHalfKernel
  dsimp only
  rw [abs_of_pos hs, norm_mul]
  calc
    _ ≤ (180 * (1 + |q|) / d) * ‖kapaevSaddleHalfPhase a q‖ :=
      mul_le_mul_of_nonneg_right (norm_saddle_to_kapaevAiryLeftRay_kernel_le hA hε hr q)
        (norm_nonneg _)
    _ = 180 * ((1 + |q|) * ‖kapaevSaddleHalfPhase a q‖) / d := by ring
    _ ≤ (360 * E) / d := by
      apply div_le_div_of_nonneg_right _ hd.le
      dsimp only [E]
      linarith only [hNum]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hd (by positivity)).mpr
      change 360 * E * (1 + s + |q|) ≤ 720 * E * d
      have hE : 0 ≤ E := (Real.exp_pos _).le
      nlinarith only [mul_le_mul_of_nonneg_left hD hE]

private lemma inverseCombinedContourKernel_data {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {μ ν : Measure ℝ} (hμ : volume.restrict S = μ)
    (hν : volume.restrict T = ν) {K : ℝ × ℝ → ℂ} (hK : Measurable K) {A : ℝ} (hA : 0 ≤ A)
    (hB : ∀ s ∈ S, ∀ t ∈ T, ‖K (s, t)‖ ≤ A / (1 + |s| + |t|)) (f : Lp ℂ 2 ν) :
    (∀ᵐ s ∂μ, Integrable (fun t => K (s, t) * f t) ν) ∧
      MemLp (contourKernelIntegral ν K f) 2 μ ∧
      eLpNorm (contourKernelIntegral ν K f) 2 μ ≤
        ENNReal.ofReal (2 * A * Real.pi) * eLpNorm f 2 ν := by
  have hf : MemLp (f : ℝ → ℂ) 2 (volume.restrict T) := hν.symm ▸ Lp.memLp f
  have h := inverse_combined_radius_kernel_memLp_on hS hT hK
    (Lp.stronglyMeasurable f).measurable hf hA hB
  simp only [IntegrableOn, hμ, hν] at h
  exact h

private def inverseCombinedContourKernelCLM {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {μ ν : Measure ℝ} (hμ : volume.restrict S = μ)
    (hν : volume.restrict T = ν) {K : ℝ × ℝ → ℂ} (hK : Measurable K) {A : ℝ} (hA : 0 ≤ A)
    (hB : ∀ s ∈ S, ∀ t ∈ T, ‖K (s, t)‖ ≤ A / (1 + |s| + |t|)) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  boundedContourKernelCLM (K := K) (C := 2 * A * Real.pi)
    (fun f => (inverseCombinedContourKernel_data hS hT hμ hν hK hA hB f).1)
    (fun f => (inverseCombinedContourKernel_data hS hT hμ hν hK hA hB f).2) (by positivity)

abbrev exteriorHalfPhaseCrossBound (a : ℝ) := 2 * (4 * Real.exp (-4 * a)) * Real.pi
abbrev saddleHalfPhaseCrossBound (a : ℝ) :=
  2 * (720 * Real.exp (-(24 / 5 : ℝ) * saddleScale a)) * Real.pi

/-- The half-weighted original exterior-to-saddle Cauchy operator. -/
def kapaevExteriorSaddleHalfOperator {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) : CauchyHalfRayL2 →L[ℂ] SaddleL2 :=
  inverseCombinedContourKernelCLM (S := univ) (T := Ioi 0)
    (K := kapaevExteriorSaddleHalfKernel a ε ρ) (A := 4 * Real.exp (-4 * a))
    MeasurableSet.univ measurableSet_Ioi Measure.restrict_univ rfl
    (measurable_kapaevExteriorSaddleHalfKernel a ε ρ) (by positivity)
    (fun q _ s hs => norm_kapaevExteriorSaddleHalfKernel_le ha hε hρ hTail q s hs)

/-- The half-weighted original saddle-to-exterior Cauchy operator. -/
def kapaevSaddleExteriorHalfOperator {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) : SaddleL2 →L[ℂ] CauchyHalfRayL2 :=
  inverseCombinedContourKernelCLM (S := Ioi 0) (T := univ)
    (K := kapaevSaddleExteriorHalfKernel a ε ρ)
    (A := 720 * Real.exp (-(24 / 5 : ℝ) * saddleScale a))
    measurableSet_Ioi MeasurableSet.univ rfl Measure.restrict_univ
    (measurable_kapaevSaddleExteriorHalfKernel a ε ρ) (by positivity)
    (fun s hs q _ => norm_kapaevSaddleExteriorHalfKernel_le ha hε hρ s q hs)

/-- The half-weighted exterior-to-saddle operator evaluates to its literal integral. -/
theorem kapaevExteriorSaddleHalfOperator_ae {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) (f : CauchyHalfRayL2) :
    (kapaevExteriorSaddleHalfOperator ha hε hρ hTail f : ℝ → ℂ) =ᵐ[(volume : Measure ℝ)]
      contourKernelIntegral rayMeasure (kapaevExteriorSaddleHalfKernel a ε ρ) f := by
  unfold kapaevExteriorSaddleHalfOperator inverseCombinedContourKernelCLM
  exact boundedContourKernelCLM_ae _ _ _ f

/-- The half-weighted saddle-to-exterior operator evaluates to its literal integral. -/
theorem kapaevSaddleExteriorHalfOperator_ae {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (f : SaddleL2) :
    (kapaevSaddleExteriorHalfOperator ha hε hρ f : ℝ → ℂ) =ᵐ[rayMeasure]
      contourKernelIntegral volume (kapaevSaddleExteriorHalfKernel a ε ρ) f := by
  unfold kapaevSaddleExteriorHalfOperator inverseCombinedContourKernelCLM
  exact boundedContourKernelCLM_ae _ _ _ f

/-- The half-weighted exterior-to-saddle operator has the original exterior exponential bound. -/
theorem norm_kapaevExteriorSaddleHalfOperator_le {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) :
    ‖kapaevExteriorSaddleHalfOperator ha hε hρ hTail‖ ≤ exteriorHalfPhaseCrossBound a := by
  unfold kapaevExteriorSaddleHalfOperator inverseCombinedContourKernelCLM
  exact norm_boundedContourKernelCLM_le _ _ _

/-- The half-weighted saddle-to-exterior operator retains the original saddle exponential bound. -/
theorem norm_kapaevSaddleExteriorHalfOperator_le {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) : ‖kapaevSaddleExteriorHalfOperator ha hε hρ‖ ≤ saddleHalfPhaseCrossBound a := by
  unfold kapaevSaddleExteriorHalfOperator inverseCombinedContourKernelCLM
  exact norm_boundedContourKernelCLM_le _ _ _

end WP.Analysis.PainleveKapaevSaddleActual
