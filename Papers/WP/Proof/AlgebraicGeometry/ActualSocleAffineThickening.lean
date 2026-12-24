import Papers.WP.Proof.AlgebraicGeometry.ActualSocleCoverKernel

/-! Affineness lifts along a one-dimensional square-zero thickening. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.SocleCover

variable {X Y Z : Scheme.{0}} {U V W : X.Opens} {A : Type} [CommRing A]

open FourChart.LocalNode

theorem cut_closed (e : A) : IsClosedImmersion (cut e) :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mk_surjective (I := Ideal.span {e}))

variable [IsLocalRing A] {e : A} (he : e ≠ 0) (hs : e * e = 0)
  (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0)
  {q : X ⟶ Spec (CommRingCat.of A)} [Flat q] [LocallyOfFiniteType q] [IsSeparated q]
  {i : Z ⟶ X} {r : Z ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
  (h : IsPullback i r q (cut e))

include he hs hm h in
theorem affine_thickening [IsAffine Z] : IsAffine X := by
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let 𝔪 := IsLocalRing.maximalIdeal A
  have hle : Ideal.span {e} ≤ 𝔪 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟩
    intro u
    exact he (u.mul_right_cancel (hs.trans (zero_mul e).symm))
  let f := Spec.map (quotient 𝔪)
  let l := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hle))
  have hl : l ≫ cut e = f := by
    unfold l cut f
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Ideal.Quotient.factor_comp_mk hle))
  let Y := pullback q f
  let j := pullback.fst q f
  let s := pullback.snd q f
  have hy : IsPullback j s q f := IsPullback.of_hasPullback _ _
  let : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip (cut_closed e)
  let : Surjective i :=
    MorphismProperty.of_isPullback h.flip (show Surjective (cut e) from ⟨onto_cut hs⟩)
  let : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mk_surjective (I := 𝔪))
  let : IsClosedImmersion j := MorphismProperty.of_isPullback hy.flip inferInstance
  have hw : j ≫ q = (s ≫ l) ≫ cut e := by rw [Category.assoc, hl, hy.w]
  let v := h.lift j (s ≫ l) hw
  let : IsClosedImmersion (v ≫ i) := by rwa [show v ≫ i = j from h.lift_fst _ _ hw]
  let : IsClosedImmersion v := IsClosedImmersion.of_comp v i
  let : IsAffine Y := isAffine_of_isAffineHom v
  apply affine_of_socle_equations q i j (scalars q ⊤ e)
  · intro U hU d
    rw [scalar_res, closed_equation q i (Ideal.span {e}) h hU, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton]
  · intro U hU d
    rw [scalar_res, closed_equation q j 𝔪 hy hU]
    exact socle_equation _ (flat_scalars q hU) e he hm d

include he hs hm h in
theorem affine_open_thickening (ha : IsAffineOpen (i ⁻¹ᵁ U)) : IsAffineOpen U := by
  let : IsAffine (i ⁻¹ᵁ U).toScheme := ha
  exact affine_thickening he hs hm ((isPullback_morphismRestrict i U).paste_vert h)

end WP.AlgebraicGeometry.MarkedCurves.SocleCover
