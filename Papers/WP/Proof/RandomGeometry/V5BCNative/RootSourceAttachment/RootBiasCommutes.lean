import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.QMarkLaw

/-! The actual Kesten size bias commutes with the bounded root-area bias,
while retaining the original root vertex, cyclic corner and triangle point. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.RootSourceAttachment

open VertexRoot

private theorem rootMarked_sizeBias (μ : Measure RootBlobSeed) :
    (μ.withDensity (fun d => (blackPorts d.1 : ℝ≥0∞))).bind attachRootMark =
      (μ.bind attachRootMark).withDensity (fun d => (blackPorts d.1 : ℝ≥0∞)) := by
  have hK : Measurable (fun d : RootBlobSeed => (blackPorts d.1 : ℝ≥0∞)) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    change Measurable (fun _ : Coordinates p.shape => (blackPorts p : ℝ≥0∞))
    exact measurable_const
  ext A hA
  have hApp : Measurable (fun d : RootBlobSeed => (attachRootMark d) A) :=
    (Measure.measurable_coe hA).comp measurable_attachRootMark
  rw [Measure.bind_apply hA measurable_attachRootMark.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hK hApp,
    withDensity_apply _ hA, ← lintegral_indicator hA,
    Measure.lintegral_bind measurable_attachRootMark.aemeasurable
      (measurable_rootDecorationK.indicator hA).aemeasurable]
  refine lintegral_congr fun d => ?_
  let f (m : PatchRootMark d.1) : RootDecoration := ⟨d.1, (d.2, m)⟩
  have hf : Measurable f := (WP.V5.BC.measurable_sigma_inclusion d.1).comp
    (measurable_const.prodMk measurable_id)
  change (blackPorts d.1 : ℝ≥0∞) * ((patchRootMarkMeasure d.1).map f) A =
    ∫⁻ u, A.indicator (fun v : RootDecoration => (blackPorts v.1 : ℝ≥0∞)) u
      ∂(patchRootMarkMeasure d.1).map f
  rw [Measure.map_apply hf hA, lintegral_map (measurable_rootDecorationK.indicator hA) hf]
  have hF : (fun m => A.indicator (fun v : RootDecoration => (blackPorts v.1 : ℝ≥0∞)) (f m)) =
      (f ⁻¹' A).indicator (fun _ => (blackPorts d.1 : ℝ≥0∞)) := by
    funext m
    rfl
  rw [hF, lintegral_indicator_const (hf hA)]

/-- Applying the actual child-count bias first and the actual area bias
second gives precisely the same normalized root seed and full root marks
as applying the child-count bias to the original `q`. -/
theorem actual_root_area_Kesten_bias_commute :
    sizeBiasedRootQ = expectedChildren⁻¹ • (biasedRootPatchMeasure Set.univ)⁻¹ •
      (((rootPatchMeasure.withDensity (fun d => (blackPorts d.1 : ℝ≥0∞))).withDensity
        (fun d => ENNReal.ofReal (rootBias d.1))).bind attachRootMark) := by
  rw [sizeBiasedRootQ, rootDecorationQ, rootPatchQ,
    Measure.bind_smul _ _ measurable_attachRootMark.aemeasurable, withDensity_smul_measure,
    ← rootMarked_sizeBias, biasedRootPatchMeasure]
  have hK : Measurable (fun d : RootBlobSeed => (blackPorts d.1 : ℝ≥0∞)) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    change Measurable (fun _ : Coordinates p.shape => (blackPorts p : ℝ≥0∞))
    exact measurable_const
  rw [← withDensity_mul _ measurable_rootBias hK, ← withDensity_mul _ hK measurable_rootBias, mul_comm]

end WP.V5.Brownian.BC.RootSourceAttachment
