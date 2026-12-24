import Papers.WP.Proof.AlgebraicGeometry.ActualStableLocalAffineLift

/-! Lifting a relative node over an affine flat lift of its coefficient ring. -/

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

theorem onto (f : A →+* R) [IsClosedImmersion (sp f)] : Function.Surjective f := by
  let X := Spec (CommRingCat.of A)
  let i := CommRingCat.ofHom f
  let u := Scheme.ΓSpecIso (CommRingCat.of A)
  let v := Scheme.ΓSpecIso (CommRingCat.of R)
  have h : Function.Surjective (sp f).appTop.hom :=
    (isClosedImmersion_iff_isAffineHom.mp inferInstance).2 ⊤ (isAffineOpen_top X)
  intro r
  obtain ⟨b, hb⟩ := h (v.inv r)
  refine ⟨u.hom b, ?_⟩
  have e : (sp f).appTop ≫ v.hom = u.hom ≫ i := Scheme.ΓSpecIso_naturality _
  have he := ConcreteCategory.congr_hom e b
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at he
  change (sp f).appTop b = v.inv r at hb
  rw [hb, ← CommRingCat.comp_apply, v.inv_hom_id] at he
  exact he.symm

theorem node_flat (a : A) : Flat (relativeAffineNodeProjection a) := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap A (NodeTensor.CoordinateRing A a))))
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  let : Module.Free A (NodeTensor.CoordinateRing A a) :=
    Module.Free.of_basis (NodeLaurent.nodeBasis A a)
  infer_instance

theorem node_lift {u : S ⟶ T} [IsClosedImmersion u]
    {q : Spec (CommRingCat.of R) ⟶ S} {p : Spec (CommRingCat.of A) ⟶ T} [Flat p]
    {i : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A)} (h : IsPullback i q p u)
    {c : R} (a : X ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing R c))) [Etale a]
    (x : X) : At u (a ≫ relativeAffineNodeProjection c ≫ q) x := by
  let f := (Spec.preimage i).hom
  have hf : sp f = i := Spec.map_preimage _
  let : IsClosedImmersion (sp f) := by
    rw [hf]
    exact MorphismProperty.of_isPullback h.flip inferInstance
  obtain ⟨d, hd⟩ := onto f c
  let l := NodeTensor.coefficientChangeAt f d c hd
  have he : IsPullback (sp l) (relativeAffineNodeProjection c) (relativeAffineNodeProjection d) i :=
    hf ▸ NodeTensor.coefficientChangeAt_isPullback f d c hd
  let : IsClosedImmersion i := hf ▸ inferInstanceAs (IsClosedImmersion (sp f))
  let : IsClosedImmersion (sp l) := MorphismProperty.of_isPullback he.flip inferInstance
  let : Flat (relativeAffineNodeProjection d) := node_flat d
  exact over_spec (onto l) (he.paste_vert h) a x

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.AffineLift
