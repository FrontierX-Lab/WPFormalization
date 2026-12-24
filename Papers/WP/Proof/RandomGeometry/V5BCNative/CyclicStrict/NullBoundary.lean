import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.HeadCut

/-! Exact zero mass of the right-angle incoming-root boundary in the actual
angle arrays, before and after the fixed measure-preserving cyclic map. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem volume_sum_eq_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {ab | ab.1+ab.2=c} = 0 := by
  rw [Measure.volume_eq_prod]
  apply Measure.measure_prod_null_of_ae_null
  · exact measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  · filter_upwards [] with a
    have hset : (Prod.mk a ⁻¹' {ab : ℝ × ℝ | ab.1+ab.2=c}) = {c-a} := by
      ext b
      simp only [mem_preimage,mem_ofPred_eq,mem_singleton_iff]
      constructor <;> intro h <;> linarith
    simp [hset]

theorem angleVolume_ae_root_nonright (s : Shape) :
    ∀ᵐ x ∂angleVolume s, rootOpposite s x ≠ Real.pi/2 := by
  cases s with
  | nil =>
    filter_upwards [] with x
    simp only [rootOpposite_nil]
    linarith [Real.pi_pos]
  | node u l r =>
    cases u
    have h : ∀ᵐ ab : ℝ × ℝ ∂volume, ab.1+ab.2 ≠ Real.pi/2 := by
      simpa only [ae_iff,not_not] using volume_sum_eq_zero (Real.pi/2)
    have hp := (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin (BinaryTree.node () l r).numNodes => (volume : Measure (ℝ × ℝ)))
      ⟨0,by simp only [BinaryTree.numNodes]; omega⟩).ae h
    filter_upwards [hp] with x hx
    have hx' : (firstAngles l r x).1 + (firstAngles l r x).2 ≠ Real.pi/2 := hx
    intro heq
    apply hx'
    dsimp only [rootOpposite] at heq
    linarith

theorem measurable_rootOpposite (s : Shape) : Measurable (rootOpposite s) := by
  cases s with
  | nil => exact measurable_const
  | node u l r => cases u; unfold rootOpposite firstAngles; fun_prop

theorem measurable_rootOppositeSeed :
    Measurable (fun d : RootBlobSeed => rootOpposite d.1.shape d.2) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  exact measurable_rootOpposite p.shape

theorem rootAngleReference_ae_nonright :
    ∀ᵐ d ∂rootAngleReference, rootOpposite d.1.shape d.2 ≠ Real.pi/2 := by
  apply Measure.ae_sum_iff.mpr
  intro p
  apply (ae_map_iff (WP.V5.BC.measurable_sigma_inclusion p).aemeasurable
    (measurableSet_eq_fun measurable_rootOppositeSeed measurable_const).compl).mpr
  exact angleVolume_ae_root_nonright p.shape

set_option maxHeartbeats 800000 in
theorem rootAngleReference_ae_successor_nonright :
    ∀ᵐ d ∂rootAngleReference,
      rootOpposite (successorRootBlob d).1.shape (successorRootBlob d).2 ≠ Real.pi/2 :=
  successorRootBlob_reference_measurePreserving.quasiMeasurePreserving.ae
    rootAngleReference_ae_nonright

/-- The actual weighted restricted cell measure is absolutely continuous
with respect to the same unrestricted angle-reference measure. This
statement does not require its total mass to be finite. -/
theorem rootPatch_ae_of_reference {P : RootBlobSeed → Prop}
    (hP : MeasurableSet {d | P d}) (h : ∀ᵐ d ∂rootAngleReference, P d) :
    ∀ᵐ d ∂rootPatchMeasure, P d := by
  apply Measure.ae_sum_iff.mpr
  intro p
  apply Measure.ae_smul_measure
  apply (ae_map_iff (WP.V5.BC.measurable_sigma_inclusion p).aemeasurable hP).mpr
  apply Measure.absolutelyContinuous_restrict.ae_le
  exact (ae_map_iff (WP.V5.BC.measurable_sigma_inclusion p).aemeasurable hP).mp
    (Measure.ae_sum_iff.mp h p)

theorem rootPatch_ae_successor_nonright :
    ∀ᵐ d ∂rootPatchMeasure,
      rootOpposite (successorRootBlob d).1.shape (successorRootBlob d).2 ≠ Real.pi/2 := by
  apply rootPatch_ae_of_reference
  · exact ((measurableSet_eq_fun measurable_rootOppositeSeed measurable_const).compl).preimage
      measurable_successorRootBlob
  · exact rootAngleReference_ae_successor_nonright

end WP.V5.Brownian.BC.CyclicReroot
