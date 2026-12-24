import Papers.WP.Proof.AlgebraicGeometry.ActualStableLocalAffineNode

/-! Pointed localization on the coefficient scheme before lifting the relative node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.AffineLift

open WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing

open NodeSectionExpansion

variable {A R B C : Type} [CommRing A] [CommRing R] [CommRing B] [CommRing C]
    {X Y S T : Scheme.{0}}

theorem node_chart [Algebra A R] (hu : Function.Surjective (algebraMap A R))
    [Algebra R B] (hb : Etale (Spec.algebraMap R B))
    {c : B} (a : X ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing B c))) [Etale a]
    (x : X) : At (Spec.algebraMap A R)
      (a ≫ relativeAffineNodeProjection c ≫ Spec.algebraMap R B) x := by
  let : Algebra.Etale R B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hb)
  let y := relativeAffineNodeProjection c (a x)
  obtain ⟨g, Q, i, _, he, h, y', hy⟩ :=
    etaleAffineChartLiftAtPoint (R := A) (S := R) (T := B) hu y
  let f := algebraMap B (Localization.Away g)
  let t := sp f
  let k := sp (NodeTensor.coefficientChange f c)
  let p := relativeAffineNodeProjection (f c)
  let : IsOpenImmersion t := IsOpenImmersion.of_isLocalization g
  have H : IsPullback k p (relativeAffineNodeProjection c) t :=
    NodeTensor.coefficientChange_isPullback f c
  let : IsOpenImmersion k := MorphismProperty.of_isPullback H.flip inferInstance
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback H (a x) y' hy.symm
  obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := k) x z hz.symm
  let b := pullback.snd a k
  have ht : t ≫ Spec.algebraMap R B = Spec.algebraMap R (Localization.Away g) := by
    change sp f ≫ sp (algebraMap R B) = sp _
    rw [← sp_comp, IsScalarTower.algebraMap_eq R B (Localization.Away g)]
  let : IsClosedImmersion (Spec.algebraMap A R) := IsClosedImmersion.spec_of_surjective _ hu
  apply covers (pullback.fst a k) w hw
  rw [← Category.assoc, pullback.condition, Category.assoc, ← Category.assoc k, H.w,
    Category.assoc, ht]
  exact node_lift h b w

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.AffineLift
