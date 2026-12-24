import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapJointBorel
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Joint measurability of the original fixed-cuff integral in the
physical outer edge length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.GenuineChildCut WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

private def positiveCapFace (k : ℕ) (L : Ioi (0 : ℝ)) :
    LengthFace (k+1) (oneWaistFace k) :=
  oneWaistLengthFace k ⟨fun _ => L.val,fun _ => L.property⟩

private theorem measurable_positiveCapFace (k : ℕ) : Measurable (positiveCapFace k) := by
  unfold positiveCapFace
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change Measurable (fun L : Ioi (0 : ℝ) =>
      (Fin.append (fun _ : Fin k => (0:ℝ)) (fun _ : Fin 1 => L.val)) (Fin.castAdd 1 j))
    simp only [Fin.append_left]
    exact measurable_const
  · intro j
    change Measurable (fun L : Ioi (0 : ℝ) =>
      (Fin.append (fun _ : Fin k => (0:ℝ)) (fun _ : Fin 1 => L.val)) (Fin.natAdd k j))
    simp only [Fin.append_right]
    exact measurable_subtype_coe

/-- The outer length marginal of the actual cap attachment moment is
Borel under the original varying-length WP source. -/
theorem measurable_original_fixed_cap_attachment_moment
    (N : ClassicalBorderedWPSource W M) (hCap : ClosedPlanarBoundaryCapping)
    (k : ℕ) (hs : Stable 0 (k+1)) (d : ℝ)
    (J : JointBorderedTypeSource (N.slices.typeSource 0 (k+1) hs) (oneWaistFace k)) :
    Measurable (fun L : Ioi (0 : ℝ) =>
      ∫⁻ X, nativeFixedCapAttachmentMajorant M k hs L.val L.property d X
        ∂G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L.val))) := by
  let ref := (W.typeData 0 (k+1) hs).referencePeripheral
  let D := N.slices.typeSource 0 (k+1) hs
  obtain ⟨f,hf,hSlice⟩ := exists_original_fixed_cap_attachment_majorant_total_borel N hCap k hs d
  let face := positiveCapFace k
  have hFace : Measurable face := measurable_positiveCapFace k
  have hJoint : Measurable (fun L : Ioi (0 : ℝ) => ∫⁻ Y, f Y ∂J.kernel (face L)) :=
    (hf.lintegral_kernel (κ := J.kernel)).comp hFace
  have hEq (L : Ioi (0 : ℝ)) :
      (∫⁻ Y, f Y ∂J.kernel (face L)) =
        ∫⁻ X, nativeFixedCapAttachmentMajorant M k hs L.val L.property d X
          ∂G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L.val)) := by
    let l := face L
    let e := D.toOriginal l.val l.nonnegative
    let weight := nativeFixedCapAttachmentMajorant M k hs L.val L.property d
    have hPhysical (X : BorderedWP.Moduli ref l.val) :
        f (moduliSlice ref l X) = weight (e X) := by
      induction X using Quot.inductionOn with
      | h ρ => exact hSlice L.val L.property ρ
    have hWeightEq : weight = f ∘ moduliSlice ref l ∘ e.symm := by
      funext X
      exact (congrArg weight (e.apply_symm_apply X)).symm.trans
        (hPhysical (e.symm X)).symm
    have hWeight : Measurable weight := by
      rw [hWeightEq]
      exact (hf.comp (measurable_moduliSlice ref l)).comp e.symm.measurable
    calc
      _ = ∫⁻ X, f (moduliSlice ref l X) ∂D.family.measure l.val l.nonnegative := by
        change (∫⁻ Y, f Y ∂J.kernel l) = _
        rw [JointBorderedTypeSource.kernel_at]
        exact lintegral_map hf (measurable_moduliSlice ref l)
      _ = ∫⁻ X, weight (e X) ∂D.family.measure l.val l.nonnegative :=
        lintegral_congr hPhysical
      _ = _ := D.source_lintegral l.val l.nonnegative weight hWeight
  exact (funext hEq) ▸ hJoint


/-- Normalizing each literal WP slice retains Borel dependence on its
positive physical length. -/
theorem measurable_original_fixed_cap_normalized_attachment_moment
    (N : ClassicalBorderedWPSource W M) (hCap : ClosedPlanarBoundaryCapping)
    (k : ℕ) (hs : Stable 0 (k+1)) (d : ℝ)
    (J : JointBorderedTypeSource (N.slices.typeSource 0 (k+1) hs) (oneWaistFace k)) :
    Measurable (fun L : Ioi (0 : ℝ) =>
      let μ := G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L.val))
      ∫⁻ X, nativeFixedCapAttachmentMajorant M k hs L.val L.property d X ∂(μ univ)⁻¹ • μ) := by
  let D := N.slices.typeSource 0 (k+1) hs
  let mass (L : Ioi (0 : ℝ)) :=
    G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L.val)) univ
  let face := positiveCapFace k
  have hMassEq (L : Ioi (0 : ℝ)) : J.kernel (face L) univ = mass L := by
    let l := face L
    change J.kernel l univ = _
    rw [JointBorderedTypeSource.kernel_at,Measure.map_apply (measurable_moduliSlice _ l) MeasurableSet.univ,
      preimage_univ]
    have h := (D.measure_preserving l.val l.nonnegative).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ] at h
    change D.family.measure l.val l.nonnegative univ = G.wpMeasure 0 (k+1) l.val univ
    exact h
  have hMass : Measurable mass := by
    rw [←funext hMassEq]
    exact (J.kernel.measurable_coe MeasurableSet.univ).comp (measurable_positiveCapFace k)
  have hMoment := measurable_original_fixed_cap_attachment_moment N hCap k hs d J
  simp only [lintegral_smul_measure,smul_eq_mul]
  exact hMass.inv.mul hMoment

end WP.V5.Stage1.PruningAttachment
