import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorAffineSections
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationSmoothLocus

/-! The actual original nodal curve is the pushout of the actual
normalization and reduced singular scheme over the genuine
normalized conductor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The actual original nodal scheme is the conductor pushout of its
true normalization and its original reduced singular locus. -/
theorem actualNodalNormalizedConductor_isPushout
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (hNodal : AtWorstNodal q) {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) :
    IsPushout
      (pullback.fst (actualGenericStalkCoproductMap X).fromNormalization (actualNodalSingularι q))
      (pullback.snd (actualGenericStalkCoproductMap X).fromNormalization (actualNodalSingularι q))
      (actualGenericStalkCoproductMap X).fromNormalization (actualNodalSingularι q) := by
  let f := (actualGenericStalkCoproductMap X).fromNormalization
  let g := actualNodalSingularι q
  let _ : IsFinite f := actualGenericStalkNormalization_isFinite q e
  let _ : Surjective f := actualGenericStalkNormalization_surjective q e
  apply actualFiniteConductor_schemeIsPushout_of_sections _ _ _ _ (IsPullback.of_hasPullback f g)
  · exact actualGenericStalkNormalization_injOn_off_singular q
  · exact actualNodalNormalizedConductor_sectionPullback q hNodal

end WP.AlgebraicGeometry.MarkedCurves
