import Papers.WP.Proof.Spectral.Joint.MeasurableCoreNorms
import Papers.WP.Proof.Spectral.Joint.MeasurableCoreWindow
import Papers.WP.Proof.Spectral.Joint.MeasurableCoreRank

/-! Countable Borel tests on the graph of the actual Laplacian. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.Representation
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}

namespace MeasurableCore
open PartialSpectral ActualOperator

variable {F : LiftedFamily group} (R : MeasurableCore F)


theorem graph_samples (Y : Ω) : closure (range (R.sample Y)) =
    ((laplacian _ (F.graph Y)).graph : Set _) := by
  rw [laplacian_graph]
  exact R.closure_eq Y

include R in
theorem multiplicity_measurable :
    Measurable (fun p : Ω × ℝ => multiplicity (laplacian _ (F.graph p.1)) p.2) := by
  unfold PartialSpectral.multiplicity extendedDimension
  apply Measurable.iSup
  intro n
  let s := {p : Ω × ℝ | ∃ v : Fin n → ActualOperator.H (F.lift p.1).group,
    LinearIndependent ℂ v ∧ ∀ i, v i ∈ eigenspace (laplacian _ (F.graph p.1)) p.2}
  have hm : MeasurableSet s := by
    have he : s = ⋃ j : Fin n → ℕ, ⋃ k : ℕ, ⋂ d : ℕ, ⋂ m : ℕ, {p : Ω × ℝ |
        let c := TopologicalSpace.denseSeq (Fin n → ℂ) d
        ‖c‖ ≤ (k : ℝ) * ‖(∑ i, c i • (R.sample p.1 (j i)).1) -
          ((R.sample p.1 m).2 - (p.2 : ℂ) • (R.sample p.1 m).1)‖} := by
      ext p
      simp only [s, mem_ofPred_eq, mem_iUnion, mem_iInter]
      exact graph_rank_iff _ (laplacian_selfAdjoint _ (F.graph p.1)) (R.sample p.1)
        (R.graph_samples p.1) p.2 n
    rw [he]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
      MeasurableSet.iInter fun d => MeasurableSet.iInter fun m =>
        measurableSet_le measurable_const
          (measurable_const.mul (R.measurable_difference_norm j _ m))
  convert (show Measurable (fun _ : Ω × ℝ => (n : ℝ≥0∞)) from measurable_const).indicator hm using 1
  funext x
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h]
    exact iSup_pos h
  · rw [Set.indicator_of_notMem h]
    exact iSup_neg h

def positiveSpectrum (F : LiftedFamily group) (Y : Ω) : Set ℝ :=
  realSpectrum (laplacian _ (F.graph Y)) ∩ Ioi 0

theorem residual_measurable_fixed (m : ℕ) (x : ℝ) :
    Measurable (fun Y => ‖(R.sample Y m).2 - (x : ℂ) • (R.sample Y m).1‖) := by
  simpa only [Function.comp_def] using (R.measurable_residual_norm m).comp
    (show Measurable (fun Y : Ω => (Y, x)) from measurable_id.prodMk measurable_const)

include R in
theorem window_measurable (a b : ℝ) (ha : 0 < a) :
    MeasurableSet {Y | ∃ x ∈ positiveSpectrum F Y, x ∈ Icc a b} := by
  by_cases h : (Icc a b).Nonempty
  · let : Nonempty (Icc a b) := h.to_subtype
    let u := TopologicalSpace.denseSeq (Icc a b)
    have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq _
    have he : {Y | ∃ x ∈ positiveSpectrum F Y, x ∈ Icc a b} =
        ⋂ k : ℕ, ⋃ d : ℕ, ⋃ m : ℕ, {Y |
          ‖(R.sample Y m).2 - ((u d).val : ℂ) • (R.sample Y m).1‖ <
            (1 / ((k : ℝ) + 1)) * ‖(R.sample Y m).1‖} := by
      ext Y
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      rw [← graph_window_iff _ (laplacian_selfAdjoint _ (F.graph Y))
        (laplacian_isClosed _ (F.graph Y)) (R.sample Y) (R.graph_samples Y)
        (Icc a b) isCompact_Icc u hu]
      constructor
      · rintro ⟨x, hx, hx'⟩
        exact ⟨x, hx', hx.1⟩
      · rintro ⟨x, hx, hs⟩
        exact ⟨x, ⟨hs, ha.trans_le hx.1⟩, hx⟩
    rw [he]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun d =>
      MeasurableSet.iUnion fun m => measurableSet_lt
        (R.residual_measurable_fixed m (u d).val)
        (measurable_const.mul (R.measurable_input_norm m))
  · have he : {Y | ∃ x ∈ positiveSpectrum F Y, x ∈ Icc a b} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x, _, hx⟩
      exact h ⟨x, hx⟩
    rw [he]
    exact MeasurableSet.empty

end MeasurableCore
end WP.V5.Task2.CriticalMoving.Joint
