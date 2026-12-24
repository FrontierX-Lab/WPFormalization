import Papers.WP.Proof.Spectral.Joint.MeasurableCoreProjected
import Papers.WP.Proof.Spectral.Joint.MeasurableCoreTests

/-! A rank test for a family of projected vectors known only through its
pairings against the countable core. This works also for an empty family. -/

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


theorem measurable_norm_of_pairings (w : ∀ p : Ω × ℝ, ActualOperator.H (F.lift p.1).group)
    (hw : ∀ i, Measurable (fun p => inner ℂ (w p) (R.sample p.1 i).1)) :
    Measurable (fun p => ‖w p‖) := by
  apply measurable_of_Iic
  intro b
  have he : (fun p => ‖w p‖) ⁻¹' Iic b = { _p : Ω × ℝ | 0 ≤ b} ∩
      ⋂ i : ℕ, {p : Ω × ℝ | ‖inner ℂ (w p) (R.sample p.1 i).1‖ ≤ b * ‖(R.sample p.1 i).1‖} := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact norm_le_iff_dense _ (graph_input_dense _ (laplacian_selfAdjoint _ (F.graph p.1)) _
      (R.graph_samples p.1)) (w p) b
  rw [he]
  exact (measurableSet_le measurable_const measurable_const).inter
    (MeasurableSet.iInter fun i => measurableSet_le (hw i).norm
      (measurable_const.mul ((R.measurable_input_norm i).comp measurable_fst)))

variable {ι : Type*} (w : ∀ X, ι → ActualOperator.H (F.lift X).group)
  (hw : ∀ j i, Measurable (fun X => inner ℂ (w X j) (R.sample X i).1))

include hw in
theorem measurable_projected_test {n : ℕ} (j : Fin n → ι) (c : Fin n → ℂ) (m : ℕ) :
    Measurable (fun p : Ω × ℝ =>
      ‖(∑ i, c i • w p.1 (j i)) -
        ((R.sample p.1 m).2 - (p.2 : ℂ) • (R.sample p.1 m).1)‖) := by
  apply R.measurable_norm_of_pairings
  intro i
  simp only [inner_sub_left, sum_inner, inner_smul_left]
  have hc : Measurable (fun p : Ω × ℝ => (p.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_snd
  refine Measurable.sub (Finset.measurable_sum _ fun z _ => ?_) ?_
  · exact measurable_const.mul ((hw (j z) i).comp measurable_fst)
  · exact ((R.gram m i false true).comp measurable_fst).sub
      ((Complex.continuous_conj.measurable.comp hc).mul
        ((R.gram m i true true).comp measurable_fst))

include hw in
theorem measurable_projected_multiplicity [Countable ι] :
    Measurable (fun p : Ω × ℝ => extendedDimension
      (projectedSpan (laplacian _ (F.graph p.1)) (laplacian_selfAdjoint _ (F.graph p.1))
        p.2 (w p.1))) := by
  unfold extendedDimension
  apply Measurable.iSup
  intro n
  let s := {p : Ω × ℝ | ∃ v : Fin n → ActualOperator.H (F.lift p.1).group,
    LinearIndependent ℂ v ∧ ∀ i, v i ∈ projectedSpan (laplacian _ (F.graph p.1))
      (laplacian_selfAdjoint _ (F.graph p.1)) p.2 (w p.1)}
  have hm : MeasurableSet s := by
    have he : s = ⋃ j : Fin n → ι, ⋃ k : ℕ, ⋂ d : ℕ, ⋂ m : ℕ, {p : Ω × ℝ |
        let c := TopologicalSpace.denseSeq (Fin n → ℂ) d
        ‖c‖ ≤ (k : ℝ) * ‖(∑ i, c i • w p.1 (j i)) -
          ((R.sample p.1 m).2 - (p.2 : ℂ) • (R.sample p.1 m).1)‖} := by
      ext p
      simp only [s, mem_ofPred_eq, mem_iUnion, mem_iInter]
      exact projected_rank_iff _ (laplacian_selfAdjoint _ (F.graph p.1)) (R.sample p.1)
        (R.graph_samples p.1) p.2 (w p.1) n
    rw [he]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
      MeasurableSet.iInter fun d => MeasurableSet.iInter fun m =>
        measurableSet_le measurable_const
          (measurable_const.mul (R.measurable_projected_test w hw j _ m))
  convert (show Measurable (fun _ : Ω × ℝ => (n : ℝ≥0∞)) from measurable_const).indicator hm using 1
  funext x
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h]
    exact iSup_pos h
  · rw [Set.indicator_of_notMem h]
    exact iSup_neg h

end MeasurableCore
end WP.V5.Task2.CriticalMoving.Joint
