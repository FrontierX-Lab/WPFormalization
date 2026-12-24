import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularConductorLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedEtaleCharts

/-! The true reduced singular locus of the original curve pulls back
to the true original node-origin fibre on every actual common étale
node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private instance nodeOriginSection_closed : IsClosedImmersion (nodeOriginSection K) := by
  change IsClosedImmersion (Spec.map (CommRingCat.ofHom (nodeResidue K).toRingHom))
  apply IsClosedImmersion.spec_of_surjective
  intro x
  exact ⟨algebraMap K (CoordinateRing K) x, (nodeResidue K).commutes x⟩

private theorem nodeOriginSection_range : Set.range (nodeOriginSection K) = {nodeOrigin K} := by
  have : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint K), nodeOriginSection_closedPoint]
    exact Set.mem_singleton _
  · intro hx
    exact ⟨IsLocalRing.closedPoint K, (nodeOriginSection_closedPoint K).trans hx.symm⟩

variable {K} {X U : Scheme.{0}} [IsLocallyNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
  (i : U ⟶ X) [Etale i] (j : U ⟶ NodeModel K) [Etale j] (h : i ≫ q = j ≫ nodeGround K)

include h in
private theorem actualNodalSingular_etaleNodeOrigin_existsIso :
    ∃ e : pullback i (actualNodalSingularι q) ≅ pullback j (nodeOriginSection K),
      e.hom ≫ pullback.fst j (nodeOriginSection K) = pullback.fst i (actualNodalSingularι q) := by
  let D := actualNodalSingularι q
  let o := nodeOriginSection K
  let _ : IsLocallyNoetherian (actualNodalSingularScheme q) :=
    LocallyOfFiniteType.isLocallyNoetherian D
  let _ : IsReduced (pullback i D) := WP.AlgebraicGeometry.actualEtale_isReduced (pullback.snd i D)
  let _ : IsReduced (pullback j o) :=
    WP.AlgebraicGeometry.actualEtaleOverField_isReduced (pullback.snd j o)
  apply reducedClosedImmersion_exists_iso_of_range_eq
  rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst,
    actualNodalSingularι_range, nodeOriginSection_range]
  ext x
  exact actualEtaleSplitNodeChart_not_smoothAt_iff q i j h x

/-- The exact common étale node comparison of the genuine original
reduced singular locus with the true original origin fibre. -/
def actualNodalSingular_etaleNodeOriginIso :
    pullback i (actualNodalSingularι q) ≅ pullback j (nodeOriginSection K) :=
  (actualNodalSingular_etaleNodeOrigin_existsIso q i j h).choose

/-- The preceding comparison retains the actual closed projections
to the identical original common étale chart. -/
theorem actualNodalSingular_etaleNodeOriginIso_over :
    (actualNodalSingular_etaleNodeOriginIso q i j h).hom ≫ pullback.fst j (nodeOriginSection K) =
      pullback.fst i (actualNodalSingularι q) :=
  (actualNodalSingular_etaleNodeOrigin_existsIso q i j h).choose_spec

end WP.AlgebraicGeometry.MarkedCurves
