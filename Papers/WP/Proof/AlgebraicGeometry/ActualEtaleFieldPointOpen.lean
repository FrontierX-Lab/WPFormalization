import Papers.WP.Proof.AlgebraicGeometry.ActualReducedEtaleCharts
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Limits

/-! The actual single field chart at a point of an étale scheme over a field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

private theorem actualEtaleSpecField_discrete {K : Type} [Field K] {A : CommRingCat.{0}}
    (f : Spec A ⟶ Spec (CommRingCat.of K)) [Etale f] : DiscreteTopology (Spec A) := by
  let a := Spec.preimage f
  have ha : a.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (Spec.map_preimage f ▸ inferInstanceAs (Etale f))
  let : Algebra K A := a.hom.toAlgebra
  let : Algebra.Etale K A := ha
  let : Module.Finite K A := Algebra.FormallyUnramified.finite_of_free K A
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  exact inferInstance

/-- A point of an actual étale scheme over a field admits a literal open
single-field neighbourhood whose coefficient map is still étale. -/
theorem actualEtaleFieldScheme_fieldOpenAt {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) [Etale f] (x : X) :
    ∃ (L : Type) (_ : Field L) (i : Spec (CommRingCat.of L) ⟶ X)
      (_ : IsOpenImmersion i) (z : Spec (CommRingCat.of L)), i z = x ∧ Etale (i ≫ f) := by
  obtain ⟨j, y, rfl⟩ := X.affineCover.exists_eq x
  let : DiscreteTopology (X.affineCover.X j) :=
    actualEtaleSpecField_discrete (X.affineCover.f j ≫ f)
  let a := X.affineCover.f j
  have hOpen : IsOpen ({a y} : Set X) := by
    rw [← Set.image_singleton]
    exact a.isOpenEmbedding.isOpenMap _ (isOpen_discrete _)
  let U : X.Opens := ⟨{a y}, hOpen⟩
  let u : U := ⟨a y, rfl⟩
  let : Nonempty U := ⟨u⟩
  let : Subsingleton U := Set.subsingleton_singleton.coe_sort
  let : Nonempty U.toScheme := ⟨u⟩
  let : Subsingleton U.toScheme := Set.subsingleton_singleton.coe_sort
  let : AlgebraicGeometry.IsReduced X := actualEtaleOverField_isReduced f
  let : AlgebraicGeometry.IsReduced U.toScheme := inferInstance
  let : IrreducibleSpace U.toScheme := (irreducibleSpace_def ↥U.toScheme).mpr
    ⟨Set.univ_nonempty, (Set.subsingleton_univ_iff.mpr (inferInstance : Subsingleton U.toScheme)).isPreirreducible⟩
  let : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced U.toScheme
  let L := Γ(U.toScheme, ⊤)
  let : Field L := (isField_of_isIntegral_of_subsingleton U.toScheme).toField
  let i := U.toScheme.isoSpec.inv ≫ U.ι
  let z := U.toScheme.isoSpec.hom u
  refine ⟨L, inferInstance, i, inferInstance, z, ?_, inferInstance⟩
  change (U.toScheme.isoSpec.hom ≫ U.toScheme.isoSpec.inv ≫ U.ι) u = a y
  rw [Iso.hom_inv_id_assoc]
  rfl

end WP.AlgebraicGeometry
