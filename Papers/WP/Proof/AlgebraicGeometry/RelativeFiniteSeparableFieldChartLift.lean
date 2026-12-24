import Papers.WP.Proof.AlgebraicGeometry.RelativeStandardEtaleSchemeLift
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.PrimitiveElement

/-! Realizing finite separable residue field extensions by actual étale affine neighborhoods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe w

namespace WP.AlgebraicGeometry

variable (K L : Type w) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- A finite separable field extension is given by an actual standard étale polynomial presentation. -/
def finiteSeparableStandardEtalePresentation : StandardEtalePresentation K L := by
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  let f := minpoly K pb.gen
  let P : StandardEtalePair K := {
    f := f
    monic_f := minpoly.monic (Algebra.IsSeparable.isIntegral K pb.gen)
    g := derivative f
    cond := ⟨1, 0, 1, by rw [mul_one, mul_zero, add_zero, pow_one]⟩
  }
  have ha : aeval pb.gen f = 0 := minpoly.aeval K pb.gen
  have h : P.HasMap pb.gen := ⟨ha, isUnit_iff_ne_zero.mpr
    ((Algebra.IsSeparable.isSeparable K pb.gen).aeval_derivative_ne_zero ha)⟩
  let e : P.Ring ≃ₐ[K] L := AlgEquiv.ofAlgHom (P.lift pb.gen h) (pb.lift P.X P.hasMap_X.1)
    (pb.algHom_ext (by
      change P.lift pb.gen h (pb.lift P.X P.hasMap_X.1 pb.gen) = pb.gen
      rw [pb.lift_gen, P.lift_X]))
    (P.hom_ext (by
      change pb.lift P.X P.hasMap_X.1 (P.lift pb.gen h P.X) = P.X
      rw [P.lift_X, pb.lift_gen]))
  exact ⟨P, pb.gen, h, e.bijective⟩

/-- The primitive-element presentation localizes at the derivative of its defining polynomial. -/
theorem finiteSeparableStandardEtalePresentation_g :
    (finiteSeparableStandardEtalePresentation K L).g = derivative (finiteSeparableStandardEtalePresentation K L).f :=
  rfl

variable (R : Type w) [CommRing R] [Algebra R K]

/-- The finite separable extension of a closed field point occurs on a genuine étale affine chart. -/
theorem finiteSeparableFieldPointEtaleLift (h : Function.Surjective (algebraMap R K)) :
    ∃ (Q : StandardEtalePair R) (i : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of Q.Ring)),
      Etale (Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring))) ∧
      IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
  standardEtaleSchemeChart_lift h (finiteSeparableStandardEtalePresentation K L)

/-- A scheme map surjective on stalks induces an isomorphism of the corresponding residue fields. -/
def residueEquivOfSurjectiveOnStalks {X Y : Scheme.{w}} (i : X ⟶ Y) [SurjectiveOnStalks i]
    (x : X) : Y.residueField (i x) ≃+* X.residueField x := by
  have h : Function.Surjective (Y.residue (i x) ≫ i.residueFieldMap x) := by
    rw [Scheme.residue_residueFieldMap i x]
    exact IsLocalRing.residue_surjective.comp (i.stalkMap_surjective x)
  have hs : Function.Surjective (i.residueFieldMap x) := by
    intro r
    obtain ⟨a, ha⟩ := h r
    exact ⟨Y.residue (i x) a, ha⟩
  exact RingEquiv.ofBijective (i.residueFieldMap x).hom ⟨(i.residueFieldMap x).hom.injective, hs⟩

/-- The lifted étale chart has a point over the actual closed point with the prescribed residue field. -/
theorem finiteSeparableClosedPointResidueLift [IsLocalRing R] [IsLocalHom (algebraMap R K)]
    (h : Function.Surjective (algebraMap R K)) :
    ∃ (Q : StandardEtalePair R) (x : Spec (CommRingCat.of Q.Ring)),
      Etale (Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring))) ∧
      Spec.map (CommRingCat.ofHom (algebraMap R Q.Ring)) x = IsLocalRing.closedPoint R ∧
      Nonempty ((Spec (CommRingCat.of Q.Ring)).residueField x ≃+* L) := by
  obtain ⟨Q, i, hEt, hp⟩ := finiteSeparableFieldPointEtaleLift K L R h
  let t : Spec (CommRingCat.of L) := IsLocalRing.closedPoint L
  have hClosed : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    IsClosedImmersion.spec_of_surjective _ h
  let : IsClosedImmersion i := MorphismProperty.of_isPullback hp.flip hClosed
  let eL : (Spec (CommRingCat.of L)).residueField t ≃+* L :=
    (Scheme.Spec.residueFieldIso (CommRingCat.of L) t).commRingCatIsoToRingEquiv.trans
      t.asIdeal.algEquivResidueFieldOfField.symm.toRingEquiv
  refine ⟨Q, i t, hEt, ?_, ⟨(residueEquivOfSurjectiveOnStalks i t).trans eL⟩⟩
  have h' := congrArg (fun g : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R) => g t) hp.w
  simpa only [Scheme.Hom.comp_apply, Spec.map_apply, CommRingCat.hom_ofHom, t, IsLocalRing.comap_closedPoint] using h'

end WP.AlgebraicGeometry
