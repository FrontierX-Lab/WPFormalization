import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleSaddleCrossL2
import Papers.WP.Proof.Analysis.Painleve.GIKM.ProductBoundContourKernel

/-! Bounded Cauchy operators between the disjoint original matching circle and saddle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle MeasureTheory PainleveCauchyActual

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev SaddleL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The normalized angular density includes the actual circle tangent. -/
def kapaevCircleSaddleKernel (a R : ℝ) (p : ℝ × AddCircle (1 : ℝ)) : ℂ :=
  ((R : ℂ) * fourier 1 p.2) / (kapaevMatchingCircle a R p.2 - saddleContour a p.1)

/-- The reverse kernel includes the actual saddle tangent. -/
def kapaevSaddleCircleKernel (a R : ℝ) (p : AddCircle (1 : ℝ) × ℝ) : ℂ :=
  saddleContourDeriv a p.2 / (saddleContour a p.2 - kapaevMatchingCircle a R p.1)

private lemma measurable_kapaevCircleSaddleKernel (a R : ℝ) :
    Measurable (kapaevCircleSaddleKernel a R) := by
  have hF := (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
  have hS := (saddleContour_continuous a).measurable
  unfold kapaevCircleSaddleKernel kapaevMatchingCircle circleCauchyPoint
  fun_prop

private lemma measurable_kapaevSaddleCircleKernel (a R : ℝ) :
    Measurable (kapaevSaddleCircleKernel a R) := by
  have hF := (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
  have hS := (saddleContour_continuous a).measurable
  have hD := (saddleContourDeriv_continuous a).measurable
  unfold kapaevSaddleCircleKernel kapaevMatchingCircle circleCauchyPoint
  fun_prop

private abbrev unitAngularMajorant := fun _ : AddCircle (1 : ℝ) => (1 : ℝ)
private abbrev circleSaddleMajorant := fun q : ℝ => 2 * (1 + q ^ 2)⁻¹
private abbrev saddleCircleMajorant := fun q : ℝ => 360 * (1 + |q|)⁻¹
private abbrev circleSaddleOperatorBound := productContourBound volume angularMeasure
  circleSaddleMajorant unitAngularMajorant
private abbrev saddleCircleOperatorBound := productContourBound angularMeasure volume
  unitAngularMajorant saddleCircleMajorant

/-- The uniform bound for the original circle-to-saddle operator. -/
abbrev kapaevCircleSaddleUniformBound := circleSaddleOperatorBound

/-- The uniform bound for the original saddle-to-circle operator. -/
abbrev kapaevSaddleCircleUniformBound := saddleCircleOperatorBound

private lemma unitAngularMajorant_memLp : MemLp unitAngularMajorant 2 angularMeasure :=
  memLp_const 1

/-- The bounded circle-to-saddle operator uses the original geometric separation. -/
def kapaevCircleSaddleOperator {a R : ℝ} (ha : 0 < a) (hR₀ : 0 ≤ R) (hR : R ≤ a) :
    CircleCauchyL2 →L[ℂ] SaddleL2 := by
  refine productBoundContourKernelCLM (measurable_kapaevCircleSaddleKernel a R)
    (memLp_inverse_add_sq.const_mul 2) unitAngularMajorant_memLp (fun q θ => ?_)
  have h := norm_kapaevMatchingCircle_to_saddle_kernel_le ha hR₀ hR θ q
  rw [div_eq_mul_inv (2 : ℝ) (1 + q ^ 2)] at h
  simpa only [kapaevCircleSaddleKernel, circleSaddleMajorant, unitAngularMajorant,
    Real.norm_eq_abs, abs_one, mul_one,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (1 + q ^ 2)⁻¹)] using h

/-- The bounded saddle-to-circle operator uses the original geometric separation. -/
def kapaevSaddleCircleOperator {a R : ℝ} (ha : 0 < a) (hR₀ : 0 ≤ R) (hR : R ≤ a) :
    SaddleL2 →L[ℂ] CircleCauchyL2 := by
  refine productBoundContourKernelCLM (measurable_kapaevSaddleCircleKernel a R)
    unitAngularMajorant_memLp (memLp_inverse_add_abs.const_mul 360) (fun θ q => ?_)
  have h := norm_saddle_to_kapaevMatchingCircle_kernel_le ha hR₀ hR θ q
  rw [div_eq_mul_inv (360 : ℝ) (1 + |q|)] at h
  simpa only [kapaevSaddleCircleKernel, saddleCircleMajorant, unitAngularMajorant,
    Real.norm_eq_abs, abs_one, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ 360 * (1 + |q|)⁻¹)] using h

/-- Almost-everywhere equality with the original circle-to-saddle Bochner integral. -/
theorem kapaevCircleSaddleOperator_ae {a R : ℝ} (ha : 0 < a) (hR₀ : 0 ≤ R) (hR : R ≤ a)
    (f : CircleCauchyL2) :
    (kapaevCircleSaddleOperator ha hR₀ hR f : ℝ → ℂ) =ᵐ[(volume : Measure ℝ)]
      contourKernelIntegral angularMeasure (kapaevCircleSaddleKernel a R) f :=
  productBoundContourKernelCLM_ae _ _ _ _ f

/-- Almost-everywhere equality with the original saddle-to-circle Bochner integral. -/
theorem kapaevSaddleCircleOperator_ae {a R : ℝ} (ha : 0 < a) (hR₀ : 0 ≤ R) (hR : R ≤ a)
    (f : SaddleL2) :
    (kapaevSaddleCircleOperator ha hR₀ hR f : AddCircle (1 : ℝ) → ℂ) =ᵐ[angularMeasure]
      contourKernelIntegral volume (kapaevSaddleCircleKernel a R) f :=
  productBoundContourKernelCLM_ae _ _ _ _ f

/-- The quantitative original scale-independent bound in the angular-to-saddle direction. -/
theorem norm_kapaevCircleSaddleOperator_le {a R : ℝ} (ha : 0 < a) (hR₀ : 0 ≤ R) (hR : R ≤ a) :
    ‖kapaevCircleSaddleOperator ha hR₀ hR‖ ≤ circleSaddleOperatorBound :=
  norm_productBoundContourKernelCLM_le _ _ _ _

/-- The quantitative original scale-independent bound in the saddle-to-angular direction. -/
theorem norm_kapaevSaddleCircleOperator_le {a R : ℝ} (ha : 0 < a) (hR₀ : 0 ≤ R) (hR : R ≤ a) :
    ‖kapaevSaddleCircleOperator ha hR₀ hR‖ ≤ saddleCircleOperatorBound :=
  norm_productBoundContourKernelCLM_le _ _ _ _

end WP.Analysis.PainleveKapaevSaddleActual
