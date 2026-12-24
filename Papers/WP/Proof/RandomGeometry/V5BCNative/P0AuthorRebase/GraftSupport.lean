import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorPort
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftRepresents
import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.MeasurableCells

/-! Measurable assembly on the full patch and independent leaf inputs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open CyclicReroot SourceConstruction

def seedTrajectory (z : sourceSeed) : Trajectory :=
  assemble z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.val

theorem measurable_seedTrajectory : Measurable seedTrajectory := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  have hm : Measurable (fun z : LeafNodeIndex s × Coordinates s ×
      (LeafNodeIndex s → FiniteTree) × Spine (Real.pi / 2) =>
        assemble s z.2.1 z.1 z.2.2.1 z.2.2.2.val) := by
    apply measurable_from_prod_countable_right
    intro i
    exact (measurable_assemble s i).comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk
        (measurable_subtype_coe.comp measurable_snd.snd)))
  exact hm.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

def goodInput (z : sourceSeed) : Prop :=
  BlobPatchCell (redPatch z.1) z.2.1 ∧ ∀ j : LeafNodeIndex z.1,
    StrictAdmissible (Real.pi / 2) (z.2.2.2.1 j).1 (z.2.2.2.1 j).2

theorem measurableSet_goodInput : MeasurableSet {z | goodInput z} := by
  apply measurableSet_setOfPred.mpr
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  have h : Measurable (fun f : LeafNodeIndex s → FiniteTree =>
      ∀ j, StrictAdmissible (Real.pi / 2) (f j).1 (f j).2) := by
    apply Measurable.forall
    intro j
    exact (measurableSet_finiteStrict (Real.pi / 2)).mem.comp (measurable_pi_apply j)
  exact ((measurableSet_blobPatchCell (redPatch s)).mem.comp measurable_fst).and
    (h.comp measurable_snd.snd.fst)

theorem sourceSeedLaw_good (S : ClassicalSpineSource FixedCutProduct.halfType) :
    ∀ᵐ z ∂sourceSeedLaw S, goodInput z := by
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ FixedCutProduct.halfType.property
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.mpr
  intro s
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.mpr
  intro i
  have hm := (measurable_sourceSeed_tuple s i) measurableSet_goodInput
  apply (ae_map_iff (measurable_sourceSeed_tuple s i).aemeasurable measurableSet_goodInput).mpr
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [ae_restrict_mem (measurableSet_blobPatchCell (redPatch s))] with x hx
  apply (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hm)).mpr
  have h : ∀ᵐ f ∂Measure.pi (fun _ : LeafNodeIndex s => criticalTreeMeasure (Real.pi / 2)),
      ∀ j, StrictAdmissible (Real.pi / 2) (f j).1 (f j).2 := by
    apply ae_all_iff.mpr
    intro j
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : LeafNodeIndex s => criticalTreeMeasure (Real.pi / 2)) (i := j)).eventually
      (criticalTreeMeasure_ae_strict _)
  exact h.mono fun _ hf => ae_of_all _ fun _ => ⟨hx,hf⟩

end WP.V5.Brownian.BC.P0AuthorRebase
