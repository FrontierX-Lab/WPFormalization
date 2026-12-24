import Papers.WP.Proof.RandomGeometry.V5BCNative.QuotientLocalSmooth.Native
import Papers.WP.Proof.RandomGeometry.V5BCNative.CoherentRootRealization.Physical

/-! The ambient open partial homeomorphism is constructed from the SAME
actual open-subset isometry, with its exact source, target and point graph. -/
noncomputable section
open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff
namespace WP.V5.Brownian.BC.SmoothNativeBalls

lemma open_subset_isometry_partial {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Nonempty U] [Nonempty V] (e : U ≃ᵢ V) :
    ∃ P : OpenPartialHomeomorph X Y, P.source=U ∧ P.target=V ∧
      ∀ z : U,P z.val=(e z).val := by
  let iU := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  let iV := hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V → Y)
  let P := (iU.symm.trans e.toHomeomorph.toOpenPartialHomeomorph).trans iV
  have hs : P.source=U := by
    simp only [P,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_source,iU,iV,
      IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ,Subtype.range_coe]
  have ht : P.target=V := by
    simp only [P,OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,
      Homeomorph.toOpenPartialHomeomorph_target,iU,iV,
      IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ,Subtype.range_coe]
  refine ⟨P,hs,ht,?_⟩
  intro z
  have hz : iU.symm z.val=z :=
    hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv
  change iV (e (iU.symm z.val))=(e z).val
  rw [hz]
  rfl

end WP.V5.Brownian.BC.SmoothNativeBalls
