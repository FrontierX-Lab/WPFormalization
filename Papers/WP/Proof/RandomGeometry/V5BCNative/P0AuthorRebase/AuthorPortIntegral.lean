import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorPort
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorAttach
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.RawReindex

/-! Each fixed leaf contributes the prescribed attached law after forgetting its unused input. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common P0RootProposal MeasureTheory Set VertexRoot RootForestAddresses
open scoped ENNReal

theorem lintegral_attachAt_leaf (S : ClassicalSpineSource FixedCutProduct.halfType)
    (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s) (F : RootInfiniteSeed → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ z, F z ∂attachAt S ⟨incomingRedPatch s,x⟩ ((blackNodeEquiv s).symm i)) =
      ∫⁻ f, ∫⁻ v, F (graftSeed s x i f v) ∂S.probability
        ∂(Measure.pi (fun _ : LeafNodeIndex s => criticalTreeMeasure (Real.pi / 2))) := by
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ FixedCutProduct.halfType.property
  let p := incomingRedPatch s
  let I := (blackNodeEquiv s).symm i
  have hm : Measurable (fun z : (OtherBlackPort p I → FiniteTree) ×
      Spine FixedCutProduct.halfType.val => (⟨p,x,I,z⟩ : RootInfiniteSeed)) :=
    (measurable_port_tuple p I).comp (measurable_const.prodMk measurable_id)
  have hp := (port_forget_preserving s i).prod (MeasurePreserving.id S.probability)
  refine (lintegral_map hF hm).trans ?_
  have h := hF.comp hm
  exact (congrArg (fun μ => ∫⁻ z, (F ∘ _) z ∂μ) hp.map_eq.symm).trans
    ((lintegral_map h hp.measurable).trans
      (lintegral_prod _ (h.comp hp.measurable).aemeasurable))

theorem lintegral_attach_leaf_sum (S : ClassicalSpineSource FixedCutProduct.halfType)
    (s : Shape) (x : Coordinates s) (F : RootInfiniteSeed → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂attach S ⟨redPatch s,x⟩) = (s.numLeaves : ℝ≥0∞)⁻¹ *
      ∑ i : LeafNodeIndex s, ∫⁻ z, F z
        ∂attachAt S ⟨incomingRedPatch s,x⟩ ((blackNodeEquiv s).symm i) := by
  let d : RootBlobSeed := ⟨redPatch s,x⟩
  have hm : Measurable (attachAt S d) := measurable_of_countable _
  change (∫⁻ z, F z ∂attach S d) = _
  rw [attach, Measure.lintegral_bind hm.aemeasurable hF.aemeasurable,
    P0RootProposal.uniformBlackPort, lintegral_smul_measure, lintegral_count,
    tsum_fintype, smul_eq_mul, show blackPorts d.1 = s.numLeaves from redPatch_blackPorts s]
  exact congrArg ((s.numLeaves : ℝ≥0∞)⁻¹ * ·)
    ((blackNodeEquiv s).symm.sum_comp (fun I => ∫⁻ z, F z ∂attachAt S d I)).symm

end WP.V5.Brownian.BC.P0AuthorRebase
