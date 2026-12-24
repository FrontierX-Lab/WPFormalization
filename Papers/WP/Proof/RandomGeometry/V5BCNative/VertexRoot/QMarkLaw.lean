import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.StarCarrier

/-! Probability and support computations on the literal native q. These
are proved measure identities; no actual root probability/RN is a Source field. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

def emptyRootSeeds : Set RootBlobSeed := {d | associatedCount d.1 = 0}

theorem measurable_emptyRootSeeds : MeasurableSet emptyRootSeeds := by
  have hm : Measurable (fun d : RootBlobSeed => associatedCount d.1) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    change Measurable (fun _ : Coordinates p.shape => associatedCount p)
    exact measurable_const
  exact hm (measurableSet_singleton 0)

theorem biasedRootPatchMeasure_empty : biasedRootPatchMeasure emptyRootSeeds = 0 := by
  rw [biasedRootPatchMeasure, withDensity_apply _ measurable_emptyRootSeeds]
  calc
    (∫⁻ d in emptyRootSeeds, ENNReal.ofReal (rootBias d.1) ∂rootPatchMeasure) =
        ∫⁻ _ in emptyRootSeeds, (0 : ℝ≥0∞) ∂rootPatchMeasure := by
      apply setLIntegral_congr_fun measurable_emptyRootSeeds
      intro d hd
      change associatedCount d.1 = 0 at hd
      simp only [rootBias, hd, Nat.cast_zero, zero_div, ENNReal.ofReal_zero]
    _ = 0 := lintegral_zero

theorem rootPatchQ_empty : rootPatchQ emptyRootSeeds = 0 := by
  rw [rootPatchQ, Measure.smul_apply, biasedRootPatchMeasure_empty, smul_zero]

theorem rootPatchQ_ae_interior : ∀ᵐ d ∂rootPatchQ, 0 < associatedCount d.1 := by
  rw [ae_iff]
  have he : {d : RootBlobSeed | ¬ 0 < associatedCount d.1} = emptyRootSeeds := by
    ext d
    simp only [Set.mem_setOf_eq, emptyRootSeeds, Nat.not_lt, Nat.le_zero]
  rw [he, rootPatchQ_empty]

def forgetRootMark : RootDecoration → RootBlobSeed := fun d => ⟨d.1,d.2.1⟩

theorem measurable_forgetRootMark : Measurable forgetRootMark := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  exact (WP.V5.BC.measurable_sigma_inclusion p).comp measurable_fst

theorem attachRootMark_forget (d : RootBlobSeed) (hd : 0 < associatedCount d.1) :
    (attachRootMark d).map forgetRootMark = Measure.dirac d := by
  have hm : Measurable (fun m : PatchRootMark d.1 => (⟨d.1,(d.2,m)⟩ : RootDecoration)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp (measurable_const.prodMk measurable_id)
  rw [attachRootMark, Measure.map_map measurable_forgetRootMark hm]
  change (patchRootMarkMeasure d.1).map (fun _ => d) = _
  rw [Measure.map_const, patchRootMarkMeasure_mass, uniformInterior_mass, if_neg hd.ne', one_smul]

theorem rootDecorationQ_forget : rootDecorationQ.map forgetRootMark = rootPatchQ := by
  ext A hA
  rw [Measure.map_apply measurable_forgetRootMark hA, rootDecorationQ,
    Measure.bind_apply (measurable_forgetRootMark hA) measurable_attachRootMark.aemeasurable]
  change (∫⁻ d, attachRootMark d (forgetRootMark ⁻¹' A) ∂rootPatchQ) = _
  rw [← lintegral_indicator_one hA]
  apply lintegral_congr_ae
  filter_upwards [rootPatchQ_ae_interior] with d hd
  rw [← Measure.map_apply measurable_forgetRootMark hA, attachRootMark_forget d hd]
  rw [Measure.dirac_apply' _ hA]

theorem rootDecorationQ_probability (h0 : biasedRootPatchMeasure univ ≠ 0)
    (ht : biasedRootPatchMeasure univ ≠ ∞) : IsProbabilityMeasure rootDecorationQ := by
  letI := rootPatchQ_probability h0 ht
  letI : IsProbabilityMeasure (rootDecorationQ.map forgetRootMark) := by
    rw [rootDecorationQ_forget]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map measurable_forgetRootMark.aemeasurable

theorem expectedChildren_ge_one [IsProbabilityMeasure rootDecorationQ] : 1 ≤ expectedChildren := by
  calc
    1 = ∫⁻ _ : RootDecoration, (1 : ℝ≥0∞) ∂rootDecorationQ := by simp
    _ ≤ expectedChildren := by
      apply lintegral_mono
      intro d
      change (1 : ℝ≥0∞) ≤ (blackPorts d.1 : ℝ≥0∞)
      exact_mod_cast (Nat.succ_le_iff.mpr (blackPorts_pos d.1))

theorem sizeBiasedRootQ_probability (h0 : expectedChildren ≠ 0) (ht : expectedChildren ≠ ∞) :
    IsProbabilityMeasure sizeBiasedRootQ := by
  constructor
  rw [sizeBiasedRootQ, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel h0 ht

end WP.V5.Brownian.BC.VertexRoot
