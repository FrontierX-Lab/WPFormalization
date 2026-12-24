import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideFixedContribution

/-! The measure comparison uses the original angle volume with the
weighted multiplicity of its actual charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common Common.Followup FiniteUniformRootMark MeasureTheory Set
open scoped ENNReal

/-- The weighted volume of countably many true chart images is exactly
their pointwise multiplicity integrated against the original measure. -/
theorem weighted_chart_volume_eq_of_density {α I : Type*} [MeasurableSpace α] [Countable I]
    (μ : Measure α) (U : Set α) (hU : MeasurableSet U)
    (S : I → Set α) (hS : ∀ i, MeasurableSet (S i)) (w : I → ℝ≥0∞)
    (h : (fun x => ∑' i, (S i).indicator (fun _ => w i) x) =ᵐ[μ] U.indicator 1) :
    Measure.sum (fun i => w i • μ.restrict (S i)) = μ.restrict U := by
  let f (i : I) := (S i).indicator (fun _ => w i)
  have hf (i : I) : Measurable (f i) := measurable_const.indicator (hS i)
  have hEq : (∑' i, f i) =ᵐ[μ] U.indicator 1 := by
    filter_upwards [h] with x hx
    rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)]
    exact hx
  calc
    Measure.sum (fun i => w i • μ.restrict (S i)) = Measure.sum (fun i => μ.withDensity (f i)) := by
      congr 1
      funext i
      rw [withDensity_indicator (hS i),withDensity_const]
    _ = μ.withDensity (∑' i, f i) := (withDensity_tsum hf).symm
    _ = μ.restrict U := (withDensity_congr_ae hEq).trans (withDensity_indicator_one hU)

/-- Two normalized measures coincide when an exact chart calculation
makes one a single scalar multiple of the other. -/
theorem probability_eq_of_smul {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ≥0∞) (h : μ = c • ν) :
    μ = ν := by
  have hc := congrArg (fun (m : Measure α) => m univ) h
  rw [measure_univ,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at hc
  rw [h,← hc,one_smul]

private theorem markMeasure_count_sum (s : Shape) :
    markMeasure s = (2*s.numLeaves : ℝ≥0∞)⁻¹ •
      Measure.sum (fun i : Index s => attachCornerPoint i) := by
  unfold markMeasure uniformIndex
  have h : Measurable (fun i : Index s => attachCornerPoint i) := measurable_of_countable _
  rw [Measure.bind_smul _ _ h.aemeasurable]
  congr 1
  change (Measure.sum (fun i : Index s => Measure.dirac i)).bind attachCornerPoint = _
  rw [Measure.bind_sum _ _ h.aemeasurable]
  congr 1
  funext i
  exact Measure.dirac_bind h i

private theorem fixedShape_attachMark_product (θ : ℝ) (s : Shape) :
    ((cellMeasure θ s).map (Sigma.mk s : Coordinates s → FiniteTree)).bind attachMark =
      ((cellMeasure θ s).prod (markMeasure s)).map (Sigma.mk s) := by
  let μ := cellMeasure θ s
  let ν := markMeasure s
  let := markMeasure_probability s
  let f (x : Coordinates s) : FiniteTree := ⟨s,x⟩
  let F (z : Coordinates s × Mark s) : MarkedCode := ⟨s,z⟩
  have hf : Measurable f := WP.V5.BC.measurable_sigma_inclusion s
  have hF : Measurable F := WP.V5.BC.measurable_sigma_inclusion s
  ext A hA
  rw [Measure.bind_apply hA measurable_attachMark.aemeasurable,Measure.map_apply hF hA,
    Measure.prod_apply (hF hA)]
  have hEval : Measurable (fun t : FiniteTree => attachMark t A) :=
    (Measure.measurable_coe hA).comp measurable_attachMark
  change (∫⁻ t, attachMark t A ∂μ.map f) = _
  rw [lintegral_map hEval hf]
  apply lintegral_congr
  intro x
  let g (m : Mark s) : MarkedCode := ⟨s,x,m⟩
  have hg : Measurable g := hF.comp (measurable_const.prodMk measurable_id)
  change (ν.map g) A = _
  rw [Measure.map_apply hg hA]
  rfl

/-- The original marked code law written using exactly the same
angular-volume and corner/triangle kernels as the finite forest charts. -/
theorem markedCodeLaw_zero_count_shape_sum (N : ℕ) :
    markedCodeLaw 0 N = (treeCoefficient N 0)⁻¹ •
      Measure.sum (fun s : Shape => if s.numLeaves = N then
        (2*N : ℝ≥0∞)⁻¹ •
          Measure.sum (fun i : Index s =>
            ((cellMeasure 0 s).prod (attachCornerPoint i)).map (Sigma.mk s))
        else 0) := by
  unfold markedCodeLaw fixedSizeTreeMeasure
  rw [Measure.bind_smul _ _ measurable_attachMark.aemeasurable,
    Measure.bind_sum _ _ measurable_attachMark.aemeasurable]
  congr 2
  funext s
  split_ifs with hs
  · let (i : Index s) := attachCornerPoint_probability i
    rw [fixedShape_attachMark_product,markMeasure_count_sum,hs,Measure.prod_smul_right,
      Measure.map_smul _ (WP.V5.BC.measurable_sigma_inclusion s).aemeasurable,
      Measure.prod_sum_right,Measure.map_sum (WP.V5.BC.measurable_sigma_inclusion s).aemeasurable]
  · exact Measure.bind_zero_left _

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
