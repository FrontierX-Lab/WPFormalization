import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.PrefixSplit

/-! Exact cone product at any fixed index, before any first-cut summation.
The child root is in the WHOLE future and is restricted to its incoming cone. -/
noncomputable section
namespace WP.V5.Brownian.BC.FixedCutProduct
open Common Common.Followup RootCone SourceTail MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.TerminalDictionary
open scoped ENNReal ProbabilityTheory

def terminalCone (h : ℕ) (φ : SpineType) : Set (PrefixData (h+1) × Trajectory) :=
  {q | continuationType (q.1 (Fin.last h)) ≤ φ.val ∧ q.2∈trajectoryCone φ.val}

def terminalConeWeight (h : ℕ) (φ : SpineType) (p : PrefixData (h+1)) : ℝ≥0∞ :=
  continuationConeWeight φ (p (Fin.last h))

def cutPrefixMeasure (h : ℕ) (θ φ : SpineType) : Measure (PrefixData (h+1)) :=
  (prefixMeasure (h+1) θ.val).withDensity (terminalConeWeight h φ)

lemma measurableSet_terminalCone (h : ℕ) (φ : SpineType) : MeasurableSet (terminalCone h φ) := by
  have hp : Measurable (fun q : PrefixData (h+1) × Trajectory => q.1 (Fin.last h)) :=
    (measurable_pi_apply _).comp measurable_fst
  exact (measurableSet_le (measurable_snd.fst.snd.comp hp) measurable_const).inter
    ((measurableSet_trajectoryCone φ.val).preimage measurable_snd)

lemma measurable_terminalConeWeight (h : ℕ) (φ : SpineType) : Measurable (terminalConeWeight h φ) :=
  (measurable_continuationConeWeight φ).comp (measurable_pi_apply _)

lemma prefix_last_continuation_valid (h : ℕ) (θ : SpineType) (T : ClassicalSpineSource θ) :
    ∀ᵐ p ∂prefixMeasure (h+1) θ.val,continuationType (p (Fin.last h))∈Ico 0 Real.pi := by
  rw [←T.cylinders (h+1)]
  apply (ae_map_iff (Common.measurable_spinePrefix θ (h+1)).aemeasurable
    ((measurableSet_Ico.preimage measurable_snd.fst.snd).preimage (measurable_pi_apply _))).mpr
  apply ae_of_all
  intro ω
  have hs := ω.property h
  change 0≤continuationType (ω.val h) ∧ continuationType (ω.val h)<Real.pi
  exact ⟨le_of_lt hs.2.1,by linarith [hs.1,hs.2.2.2.1]⟩

/-- The exact unnormalized conditional product at deterministic edge h.
No earliest-cut or independently sampled-root claim is hidden in this type. -/
theorem source_fixed_cone_product (S : SourceFamily) (h : ℕ) (θ φ : SpineType)
    (T : ClassicalSpineSource θ) :
    ((sourceTrajectoryLaw θ T).map (splitAt (h+1))).restrict (terminalCone h φ) =
      (cutPrefixMeasure h θ φ).prod (sourceTrajectoryLaw φ (S φ)) := by
  have hp : IsProbabilityMeasure (prefixMeasure (h+1) θ.val) := prefixMeasure_probability θ T _
  let : SFinite (prefixMeasure (h+1) θ.val) := probability_sfinite _ hp
  have hν : IsProbabilityMeasure (sourceTrajectoryLaw φ (S φ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S φ).isProbability
  rw [source_split_joint S h θ T,orderedPrefixKernel_eq_actual]
  ext B hB
  rw [Measure.restrict_apply hB,
    Measure.compProd_apply (hB.inter (measurableSet_terminalCone h φ)),
    Measure.prod_apply hB,cutPrefixMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_terminalConeWeight h φ)
      (measurable_measure_prodMk_left hB)]
  apply lintegral_congr_ae
  filter_upwards [prefix_last_continuation_valid h θ T] with p hs
  have hv : (validAngle (continuationType (p (Fin.last h)))).val=
      continuationType (p (Fin.last h)) := congrArg Subtype.val (validAngle_of_valid _ hs)
  change continuationKernel S (p (Fin.last h)) (Prod.mk p ⁻¹' (B∩terminalCone h φ)) =
    terminalConeWeight h φ p * sourceTrajectoryLaw φ (S φ) (Prod.mk p ⁻¹' B)
  by_cases hc : continuationType (p (Fin.last h))≤φ.val
  · have hle : (validAngle (continuationType (p (Fin.last h)))).val≤φ.val := by rw [hv];exact hc
    have hr := source_root_restriction S (validAngle (continuationType (p (Fin.last h)))) φ hle
    have hmB : MeasurableSet (Prod.mk p ⁻¹' B) := measurable_prodMk_left hB
    have he := congrArg (fun μ : Measure Trajectory => μ (Prod.mk p ⁻¹' B)) hr
    rw [Measure.restrict_apply hmB,Measure.smul_apply,smul_eq_mul] at he
    change (sourceTrajectoryLaw _ (S _)) (Prod.mk p ⁻¹' (B∩terminalCone h φ)) = _
    rw [terminalConeWeight,continuationConeWeight,ite_eq_left hc]
    convert he using 1
    congr 1
    ext ω
    change (((p,ω)∈B ∧ (continuationType (p (Fin.last h))≤φ.val ∧ ω∈trajectoryCone φ.val))) ↔ _
    simp only [hc,true_and,mem_inter_iff,mem_preimage]
  · rw [terminalConeWeight,continuationConeWeight,ite_eq_right hc,zero_mul]
    have he : Prod.mk p ⁻¹' (B∩terminalCone h φ)=∅ := by
      ext ω
      change (((p,ω)∈B ∧ (continuationType (p (Fin.last h))≤φ.val ∧ ω∈trajectoryCone φ.val))) ↔ False
      simp only [hc,false_and,and_false]
    rw [he,measure_empty]

end WP.V5.Brownian.BC.FixedCutProduct
