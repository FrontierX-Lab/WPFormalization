import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAffineChart
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeAffineLineRestriction

/-! The affine presentation of each original curve chart retains its exact
ground-ring map and its actual coefficient line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalAffineChart

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} {x : X}

/-- The actual ground-ring action given by the chart projection. -/
@[instance_reducible]
def groundAlgebra : (L : ActualRelativeCanonicalAffineChart p x) → Algebra R L.ring
  | .smooth _ r _ _ _ _ _ _ => r.toAlgebra
  | .nodal _ _ N => N.groundA

/-- Its projection to the original base is the map of this same ground-ring action. -/
theorem toOriginal_ground (L : ActualRelativeCanonicalAffineChart p x) :
    letI := L.groundAlgebra
    L.toOriginal ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R L.ring)) := by
  cases L with
  | smooth _ _ _ _ _ _ h _ => exact h
  | nodal _ _ N => exact N.ground_eq

/-- The actual relative affine line over the retained ring action. -/
def groundedLine (L : ActualRelativeCanonicalAffineChart p x) :
    letI := L.groundAlgebra
    ActualRelativeAffineCanonicalLine R L.ring := by
  cases L with
  | smooth A r u z hz hu hg hs =>
    letI : Algebra R A := r.toAlgebra
    exact @ActualRelativeAffineCanonicalLine.smooth R A _ _ r.toAlgebra (hg ▸ hs)
  | nodal _ c N =>
    exact @ActualRelativeAffineCanonicalLine.nodal R N.A _ N.ringA N.groundA
      c.coeff N.B c.coeffRing N.ringB N.groundB N.coverAlgebra N.groundTower N.coverEtale
      N.coverFaithfullyFlat N.chartMaps

/-- The grounded coefficient module reads the same original canonical line. -/
theorem groundedLine_sheaf (L : ActualRelativeCanonicalAffineChart p x) :
    letI := L.groundAlgebra
    L.groundedLine.sheaf = L.line := by
  cases L <;> rfl

variable {T : CommRingCat.{0}} (L : ActualRelativeCanonicalAffineChart p x)
  (j : Spec T ⟶ X) (k : Spec T ⟶ Spec L.ring) (hk : k ≫ L.toOriginal = j)

/-- The actual affine restriction map to the chosen curve chart. -/
@[instance_reducible]
def overlapAlgebra : Algebra L.ring T := (Spec.preimage k).hom.toAlgebra

/-- Its scalar map is the actual affine map of schemes. -/
theorem overlapAlgebra_SpecMap :
    letI := L.overlapAlgebra k
    Spec.map (CommRingCat.ofHom (algebraMap L.ring T)) = k :=
  Spec.map_preimage _

include hk in
/-- The two actual ground compositions agree in the original affine rectangle. -/
theorem overlapAlgebra_groundTower :
    letI := L.groundAlgebra
    letI := L.overlapAlgebra k
    letI : Algebra R T := (Spec.preimage (j ≫ p)).hom.toAlgebra
    IsScalarTower R L.ring T := by
  let := L.groundAlgebra
  let := L.overlapAlgebra k
  let f := Spec.preimage (j ≫ p)
  let : Algebra R T := f.hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  have h : f = CommRingCat.ofHom ((algebraMap L.ring T).comp (algebraMap R L.ring)) := by
    apply Spec.map_injective
    change Spec.map f = Spec.map (CommRingCat.ofHom (algebraMap R L.ring) ≫ Spec.preimage k)
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, ← L.toOriginal_ground, ← Category.assoc, hk]
  exact congrArg CommRingCat.Hom.hom h

/-- The actual étale affine restriction gives the corresponding étale algebra. -/
theorem overlapAlgebra_etale [Etale k] :
    letI := L.overlapAlgebra k
    Algebra.Etale L.ring T :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    ((L.overlapAlgebra_SpecMap k).symm ▸ (inferInstance : Etale k))

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalAffineChart
