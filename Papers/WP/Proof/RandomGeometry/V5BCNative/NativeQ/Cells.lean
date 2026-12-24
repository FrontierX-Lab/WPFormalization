import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.MeasureKernels

/-! Literal native q cell masses. In particular the actual one-red nil cell
proves positive raw biased-root mass. Finiteness and BC/WP law identification
remain distinct obligations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.NativeQ
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

theorem measurableSet_patchShape (p : PatchShape) :
    MeasurableSet {d : RootBlobSeed | d.1 = p} := by
  have hm : Measurable (fun d : RootBlobSeed => d.1) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro r
    exact measurable_const
  exact hm (measurableSet_singleton p)

theorem rootPatchMeasure_shape_mass (p : PatchShape) :
    rootPatchMeasure {d | d.1 = p} = patchWeight p * patchAngularVolume p := by
  classical
  have hm := measurableSet_patchShape p
  have hc (r : PatchShape) : ((patchCellMeasure r).map (fun x => (⟨r,x⟩ : RootBlobSeed))) {d | d.1 = p} =
      if r = p then patchAngularVolume p else 0 := by
    rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion r) hm]
    by_cases h : r = p
    · subst r
      simp [patchAngularVolume]
    · simp [h]
  rw [rootPatchMeasure,Measure.sum_apply _ hm]
  simp_rw [Measure.smul_apply,smul_eq_mul,hc]
  simp

theorem biasedRootPatchMeasure_shape_mass (p : PatchShape) :
    biasedRootPatchMeasure {d | d.1 = p} =
      ENNReal.ofReal (rootBias p) * (patchWeight p * patchAngularVolume p) := by
  have hm := measurableSet_patchShape p
  rw [biasedRootPatchMeasure,withDensity_apply _ hm]
  calc
    (∫⁻ d in {d : RootBlobSeed | d.1 = p}, ENNReal.ofReal (rootBias d.1) ∂rootPatchMeasure) =
        ∫⁻ _ in {d : RootBlobSeed | d.1 = p}, ENNReal.ofReal (rootBias p) ∂rootPatchMeasure := by
      apply setLIntegral_congr_fun hm
      intro d hd
      change d.1 = p at hd
      change ENNReal.ofReal (rootBias d.1) = ENNReal.ofReal (rootBias p)
      rw [hd]
    _ = ENNReal.ofReal (rootBias p) * rootPatchMeasure {d | d.1 = p} := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    _ = _ := by rw [rootPatchMeasure_shape_mass]

theorem ordinaryQ_pos : 0 < ordinaryQ := by
  rw [ordinaryQ,← legacy_F]
  exact WP.V5.BC.criticalF_pos _ (by constructor <;> linarith [Real.pi_pos])

theorem patchWeight_pos (p : PatchShape) : 0 < patchWeight p := by
  unfold patchWeight
  apply ENNReal.ofReal_pos.mpr
  exact mul_pos (pow_pos (by rw [← legacy_xi]; exact WP.V5.BC.criticalXi_pos) _)
    (zpow_pos ordinaryQ_pos _)

theorem rootBias_pos_of_associated (p : PatchShape) (hp : 0 < associatedCount p) :
    0 < rootBias p := by
  unfold rootBias
  apply div_pos
  · exact_mod_cast hp
  · exact_mod_cast (by have := totalDegree_ge_two p; omega : 0 < VertexRoot.totalDegree p)

theorem trivial_red_shape_mass_pos (r : LeafIndex .nil) :
    0 < biasedRootPatchMeasure {d : RootBlobSeed | d.1 = (⟨.nil,some r⟩ : PatchShape)} := by
  rw [biasedRootPatchMeasure_shape_mass,trivial_red_blob_volume,mul_one]
  apply bot_lt_iff_ne_bot.mpr
  apply mul_ne_zero
  · apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    apply rootBias_pos_of_associated
    rw [associatedCount_eq]
    simp [redBit]
  · exact ne_of_gt (patchWeight_pos _)

theorem raw_biased_mass_pos : 0 < biasedRootPatchMeasure univ := by
  exact lt_of_lt_of_le (trivial_red_shape_mass_pos (Sum.inl ())) (measure_mono (subset_univ _))

theorem raw_biased_mass_ne_zero : biasedRootPatchMeasure univ ≠ 0 := ne_of_gt raw_biased_mass_pos

end WP.V5.Brownian.BC.NativeQ
