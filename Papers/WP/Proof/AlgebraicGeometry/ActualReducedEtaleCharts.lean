import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Reducedness on genuine étale and smooth scheme charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- An étale morphism over a field has a reduced actual source scheme. -/
theorem actualEtaleOverField_isReduced {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) [Etale f] : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures @AlgebraicGeometry.IsReduced.of_openCover X X.affineCover
  intro j
  let p := X.affineCover.f j ≫ f
  let g := Spec.preimage p
  have hp : Spec.map g = p := Spec.map_preimage p
  have hg : g.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (hp ▸ inferInstanceAs (Etale p))
  let : Algebra K _ := g.hom.toAlgebra
  let : Algebra.Etale K _ := hg
  exact (affine_isReduced_iff _).mpr (Algebra.FormallyUnramified.isReduced_of_field K _)

/-- Every actual field-base change of an étale morphism is reduced. -/
theorem actualEtale_geometricallyReduced {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] :
    GeometricallyReduced f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ g
  exact actualEtaleOverField_isReduced (pullback.snd f g)

/-- An étale source over an actual reduced locally noetherian scheme is reduced. -/
theorem actualEtale_isReduced {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f]
    [AlgebraicGeometry.IsReduced Y] [IsLocallyNoetherian Y] : AlgebraicGeometry.IsReduced X := by
  let : GeometricallyReduced f := actualEtale_geometricallyReduced f
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f

/-- A smooth source over an actual reduced locally noetherian scheme is reduced. -/
theorem actualSmooth_isReduced {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f]
    [AlgebraicGeometry.IsReduced Y] [IsLocallyNoetherian Y] : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures @AlgebraicGeometry.isReduced_of_isReduced_stalk X
  intro x
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨n, g, _, hg⟩ := h.exists_etale_mvPolynomial
  let P := MvPolynomial (Fin n) Γ(Y, U)
  let Z := Spec (CommRingCat.of P)
  let : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let : AlgebraicGeometry.IsReduced Z := inferInstance
  let : IsLocallyNoetherian Z := inferInstance
  let a := Spec.map (CommRingCat.ofHom g)
  let : Etale a := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hg
  let : AlgebraicGeometry.IsReduced (Spec Γ(X, V)) := actualEtale_isReduced a
  let : AlgebraicGeometry.IsReduced V.toScheme := isReduced_of_isOpenImmersion hV.isoSpec.hom
  let v : V.toScheme := ⟨x, hx⟩
  exact isReduced_of_injective (V.ι.stalkMap v).hom
    (asIso (V.ι.stalkMap v)).commRingCatIsoToRingEquiv.injective

/-- Reducedness of the actual original stalk descends from a lifted point of
a flat source chart whose stalk is reduced. -/
theorem actualReducedStalk_of_flatChart {X Z : Scheme.{0}} (j : Z ⟶ X) [Flat j] (z : Z)
    [_root_.IsReduced (Z.presheaf.stalk z)] : _root_.IsReduced (X.presheaf.stalk (j z)) := by
  let g := (j.stalkMap z).hom
  let : Algebra (X.presheaf.stalk (j z)) (Z.presheaf.stalk z) := g.toAlgebra
  let : Module.Flat (X.presheaf.stalk (j z)) (Z.presheaf.stalk z) := Flat.stalkMap j z
  let : IsLocalHom (algebraMap (X.presheaf.stalk (j z)) (Z.presheaf.stalk z)) := j.toLRSHom.prop z
  let : Module.FaithfullyFlat (X.presheaf.stalk (j z)) (Z.presheaf.stalk z) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact isReduced_of_injective g (FaithfulSMul.algebraMap_injective _ _)

end WP.AlgebraicGeometry
