import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorSeed
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.ActualTreeProbabilities

/-! Testing the full input measure against nonnegative measurable functions. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common P0RootProposal MeasureTheory Set VertexRoot RootForestAddresses
open scoped ENNReal

theorem measurable_sourceSeed_tuple (s : Shape) (i : LeafNodeIndex s) :
    Measurable (fun q :
        Coordinates s × (LeafNodeIndex s → FiniteTree) × Spine FixedCutProduct.halfType.val =>
      (⟨s,q.1,i,q.2⟩ : sourceSeed)) :=
  (WP.V5.BC.measurable_sigma_inclusion s).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

theorem lintegral_sourceSeedLaw (S : ClassicalSpineSource FixedCutProduct.halfType)
    (F : sourceSeed → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂sourceSeedLaw S) = (authorRootRaw univ)⁻¹ *
      ∑' s : Shape, ENNReal.ofReal ordinaryQ ^ s.numLeaves *
        ∑ i : LeafNodeIndex s, ∫⁻ x, ∫⁻ f, ∫⁻ v, F ⟨s,x,i,f,v⟩ ∂S.probability
          ∂(Measure.pi (fun _ : LeafNodeIndex s => criticalTreeMeasure (Real.pi / 2)))
          ∂patchCellMeasure (redPatch s) := by
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ FixedCutProduct.halfType.property
  rw [sourceSeedLaw, lintegral_smul_measure, lintegral_sum_measure]
  congr 1
  apply tsum_congr
  intro s
  rw [lintegral_smul_measure, lintegral_sum_measure, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hm := hF.comp (measurable_sourceSeed_tuple s i)
  refine (lintegral_map hF (measurable_sourceSeed_tuple s i)).trans ?_
  refine (lintegral_prod _ hm.aemeasurable).trans ?_
  apply lintegral_congr
  intro x
  exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable

end WP.V5.Brownian.BC.P0AuthorRebase
