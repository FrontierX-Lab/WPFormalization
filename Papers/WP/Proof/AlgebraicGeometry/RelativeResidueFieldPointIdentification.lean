import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks

/-! A field point which is surjective on stalks is the actual residue-field point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace WP.AlgebraicGeometry

variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- A field point surjective on stalks induces an isomorphism from the actual residue field onto its defining field. -/
def residueFieldPointEquiv (r : Spec (CommRingCat.of K) ⟶ X) [SurjectiveOnStalks r] :
    X.residueField (r (closedPoint K)) ≃+* K := by
  let p := Scheme.stalkClosedPointTo r
  have hp : Function.Surjective p.hom :=
    (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (CommRingCat.of K)).hom).2.comp
      (r.stalkMap_surjective (closedPoint K))
  let e := X.descResidueField p
  refine RingEquiv.ofBijective e.hom ⟨RingHom.injective _, ?_⟩
  intro k
  obtain ⟨a, ha⟩ := hp k
  refine ⟨X.residue _ a, ?_⟩
  have he := congrArg (fun f => f.hom a) (X.residue_descResidueField p)
  exact he.trans ha

/-- This field isomorphism identifies the given actual field point with the canonical residue-field morphism. -/
theorem residueFieldPointEquiv_comp (r : Spec (CommRingCat.of K) ⟶ X) [SurjectiveOnStalks r] :
    Spec.map (residueFieldPointEquiv r).toCommRingCatIso.hom ≫ X.fromSpecResidueField (r (closedPoint K)) = r :=
  Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X r

end WP.AlgebraicGeometry
