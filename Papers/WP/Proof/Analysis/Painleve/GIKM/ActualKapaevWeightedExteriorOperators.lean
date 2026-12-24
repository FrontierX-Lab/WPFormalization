import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleAiryCrossL2
import Papers.WP.Proof.Analysis.Painleve.GIKM.BoundedContourKernel
import Papers.WP.Proof.Analysis.Painleve.GIKM.CrossRayCauchyOperator

/-! The original exterior-ray/saddle Cauchy operators with their physical jump weights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex MeasureTheory Set Filter PainleveCauchyActual
open scoped ENNReal

private abbrev SaddleL2 := Lp ℂ 2 (volume : Measure ℝ)
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)
private abbrev exteriorKernelBound (a : ℝ) := 4 * Real.exp (-8 * a)
private abbrev saddleKernelBound (a : ℝ) := 720 * Real.exp (-(48 / 5 : ℝ) * saddleScale a)
private abbrev exteriorOperatorBound (a : ℝ) := 2 * exteriorKernelBound a * Real.pi
private abbrev saddleOperatorBound (a : ℝ) := 2 * saddleKernelBound a * Real.pi

/-- The exterior source has the actual radius equal to the matching radius plus the excess. -/
def kapaevExteriorSaddleWeightedKernel (a ε ρ : ℝ) (p : ℝ × ℝ) : ℂ :=
  exteriorToSaddleWeighted a ε ρ (p.1, ρ + p.2)

/-- The same translated radius gives the actual exterior target of the saddle integral. -/
def kapaevSaddleExteriorWeightedKernel (a ε ρ : ℝ) (p : ℝ × ℝ) : ℂ :=
  saddleToExteriorWeighted a ε (ρ + p.1, p.2)

/-- On the actual exterior domain the kernel uses the literal physical point and jump. -/
theorem kapaevExteriorSaddleWeightedKernel_eq {a ε ρ q t : ℝ} (ht : 0 ≤ t) :
    kapaevExteriorSaddleWeightedKernel a ε ρ (q, t) =
      ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) /
        (kapaevAiryScaledLeftRay a ε (ρ + t) - saddleContour a q) *
      Complex.exp (-2 * kapaevG a (kapaevAiryScaledLeftRay a ε (ρ + t))) := by
  rw [kapaevExteriorSaddleWeightedKernel, exteriorToSaddleWeighted]
  rw [indicator_of_mem (show (q, ρ + t) ∈ Prod.snd ⁻¹' Ici ρ from le_add_of_nonneg_right ht)]

/-- The reverse kernel is the literal saddle Cauchy factor times the original saddle phase. -/
theorem kapaevSaddleExteriorWeightedKernel_eq {a ε ρ t q : ℝ} (ht : 0 ≤ ρ + t) :
    kapaevSaddleExteriorWeightedKernel a ε ρ (t, q) =
      saddleContourDeriv a q / (saddleContour a q - kapaevAiryScaledLeftRay a ε (ρ + t)) *
        saddleJumpExponential a q := by
  simp only [kapaevSaddleExteriorWeightedKernel, saddleToExteriorWeighted, abs_of_nonneg ht]

private lemma measurable_kapaevExteriorSaddleWeightedKernel (a ε ρ : ℝ) :
    Measurable (kapaevExteriorSaddleWeightedKernel a ε ρ) :=
  (exteriorToSaddleWeighted_measurable a ε ρ).comp
    (measurable_fst.prodMk (measurable_const.add measurable_snd))

private lemma measurable_kapaevSaddleExteriorWeightedKernel (a ε ρ : ℝ) :
    Measurable (kapaevSaddleExteriorWeightedKernel a ε ρ) :=
  (saddleToExteriorWeighted_measurable a ε).comp
    ((measurable_const.add measurable_fst).prodMk measurable_snd)

private lemma norm_kapaevExteriorSaddleWeightedKernel_le {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) (q t : ℝ) (ht : 0 < t) :
    ‖kapaevExteriorSaddleWeightedKernel a ε ρ (q, t)‖ ≤
      exteriorKernelBound a / (1 + |q| + |t|) := by
  refine (norm_exteriorToSaddleWeighted_le ha hε hρ hTail q (ρ + t)).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [abs_of_pos ht, abs_of_pos (add_pos hρ ht)]
  linarith only [hρ]

private lemma norm_kapaevSaddleExteriorWeightedKernel_le {a ε ρ : ℝ} (ha : 1 ≤ a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (t q : ℝ) (ht : 0 < t) :
    ‖kapaevSaddleExteriorWeightedKernel a ε ρ (t, q)‖ ≤ saddleKernelBound a / (1 + |t| + |q|) := by
  refine (norm_saddleToExteriorWeighted_le ha hε (ρ + t) q).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [abs_of_pos ht, abs_of_pos (add_pos hρ ht)]
  linarith only [hρ]

private lemma kapaevExteriorSaddleWeightedKernel_memLp {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) (f : CauchyHalfRayL2) :
    (∀ᵐ q ∂(volume : Measure ℝ), IntegrableOn
      (fun t => kapaevExteriorSaddleWeightedKernel a ε ρ (q, t) * f t) (Ioi 0)) ∧
    (MemLp (contourKernelIntegral rayMeasure
      (kapaevExteriorSaddleWeightedKernel a ε ρ) f) 2 volume ∧
      eLpNorm (contourKernelIntegral rayMeasure
        (kapaevExteriorSaddleWeightedKernel a ε ρ) f) 2 volume ≤
        ENNReal.ofReal (exteriorOperatorBound a) * eLpNorm f 2 rayMeasure) := by
  have h := inverse_combined_radius_kernel_memLp_on (S := univ) (T := Ioi 0)
    (K := kapaevExteriorSaddleWeightedKernel a ε ρ) (A := exteriorKernelBound a)
    MeasurableSet.univ measurableSet_Ioi (measurable_kapaevExteriorSaddleWeightedKernel a ε ρ)
    (Lp.stronglyMeasurable f).measurable (Lp.memLp f) (by positivity)
    (fun q _ t ht => norm_kapaevExteriorSaddleWeightedKernel_le ha hε hρ hTail q t ht)
  simp only [Measure.restrict_univ] at h
  exact h

private lemma kapaevSaddleExteriorWeightedKernel_memLp {a ε ρ : ℝ} (ha : 1 ≤ a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (f : SaddleL2) :
    (∀ᵐ t ∂rayMeasure,
      Integrable (fun q => kapaevSaddleExteriorWeightedKernel a ε ρ (t, q) * f q)) ∧
    (MemLp (contourKernelIntegral volume
      (kapaevSaddleExteriorWeightedKernel a ε ρ) f) 2 rayMeasure ∧
      eLpNorm (contourKernelIntegral volume
        (kapaevSaddleExteriorWeightedKernel a ε ρ) f) 2 rayMeasure ≤
        ENNReal.ofReal (saddleOperatorBound a) * eLpNorm f 2 volume) := by
  have hf : MemLp (f : ℝ → ℂ) 2 (volume.restrict univ) := by
    simpa only [Measure.restrict_univ] using Lp.memLp f
  have h := inverse_combined_radius_kernel_memLp_on (S := Ioi 0) (T := univ)
    (K := kapaevSaddleExteriorWeightedKernel a ε ρ) (A := saddleKernelBound a)
    measurableSet_Ioi MeasurableSet.univ (measurable_kapaevSaddleExteriorWeightedKernel a ε ρ)
    (Lp.stronglyMeasurable f).measurable hf (by positivity)
    (fun t ht q _ => norm_kapaevSaddleExteriorWeightedKernel_le ha hε hρ t q ht)
  simp only [Measure.restrict_univ, integrableOn_univ] at h
  exact h

/-- The original weighted exterior-to-saddle Cauchy integral as a bounded operator. -/
def kapaevExteriorSaddleWeightedOperator {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) : CauchyHalfRayL2 →L[ℂ] SaddleL2 :=
  boundedContourKernelCLM (K := kapaevExteriorSaddleWeightedKernel a ε ρ)
    (C := exteriorOperatorBound a)
    (fun f => (kapaevExteriorSaddleWeightedKernel_memLp ha hε hρ hTail f).1)
    (fun f => (kapaevExteriorSaddleWeightedKernel_memLp ha hε hρ hTail f).2) (by positivity)

/-- The original weighted saddle-to-exterior Cauchy integral as a bounded operator. -/
def kapaevSaddleExteriorWeightedOperator {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) : SaddleL2 →L[ℂ] CauchyHalfRayL2 :=
  boundedContourKernelCLM (K := kapaevSaddleExteriorWeightedKernel a ε ρ)
    (C := saddleOperatorBound a) (fun f => (kapaevSaddleExteriorWeightedKernel_memLp ha hε hρ f).1)
    (fun f => (kapaevSaddleExteriorWeightedKernel_memLp ha hε hρ f).2) (by positivity)

/-- The weighted exterior-to-saddle operator is given by the original integral almost everywhere. -/
theorem kapaevExteriorSaddleWeightedOperator_ae {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) (f : CauchyHalfRayL2) :
    (kapaevExteriorSaddleWeightedOperator ha hε hρ hTail f : ℝ → ℂ) =ᵐ[(volume : Measure ℝ)]
      contourKernelIntegral rayMeasure (kapaevExteriorSaddleWeightedKernel a ε ρ) f :=
  boundedContourKernelCLM_ae _ _ _ f

/-- The weighted saddle-to-exterior operator is given by the original integral almost everywhere. -/
theorem kapaevSaddleExteriorWeightedOperator_ae {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (f : SaddleL2) :
    (kapaevSaddleExteriorWeightedOperator ha hε hρ f : ℝ → ℂ) =ᵐ[rayMeasure]
      contourKernelIntegral volume (kapaevSaddleExteriorWeightedKernel a ε ρ) f :=
  boundedContourKernelCLM_ae _ _ _ f

/-- The physical left-ray exponential gives the matching operator norm bound. -/
theorem norm_kapaevExteriorSaddleWeightedOperator_le {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) :
    ‖kapaevExteriorSaddleWeightedOperator ha hε hρ hTail‖ ≤ exteriorOperatorBound a :=
  norm_boundedContourKernelCLM_le _ _ _

/-- The actual saddle Gaussian gives the reverse operator norm bound. -/
theorem norm_kapaevSaddleExteriorWeightedOperator_le {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) : ‖kapaevSaddleExteriorWeightedOperator ha hε hρ‖ ≤ saddleOperatorBound a :=
  norm_boundedContourKernelCLM_le _ _ _

end WP.Analysis.PainleveKapaevSaddleActual
