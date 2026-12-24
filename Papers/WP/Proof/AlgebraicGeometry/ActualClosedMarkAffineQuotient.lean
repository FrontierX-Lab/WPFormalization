import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIdealDualRelativeProj

/-! The affine ring of the original closed marking is its true quotient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsClosedImmersion j] (U : X.affineOpens)

private abbrev V := j ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev T := Γ(Y, V j U)
private abbrev I := j.ker.ideal U

private def quotientRead : A U ⧸ I j U →+* T j U :=
  Ideal.Quotient.lift (I j U) (j.app U.val).hom (by
    intro a ha
    change a ∈ j.ker.ideal U at ha
    rw [j.ker_apply U] at ha
    exact RingHom.mem_ker.mp ha)

private theorem quotientRead_mk (a : A U) :
    quotientRead j U (Ideal.Quotient.mk (I j U) a) = j.app U.val a :=
  Ideal.Quotient.lift_mk _ _ _

/-- The scheme-theoretic mark on an affine chart has the original quotient ring,
with the actual evaluation map on the original functions. -/
def actualClosedMarkAffineQuotient : (A U ⧸ I j U) ≃+* T j U := by
  refine RingEquiv.ofBijective (quotientRead j U) ⟨?_, ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [quotientRead_mk] at hz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change a ∈ j.ker.ideal U
    rw [j.ker_apply U]
    exact RingHom.mem_ker.mpr hz
  · intro t
    obtain ⟨a, ha⟩ := (isClosedImmersion_iff_isAffineHom.mp inferInstance).2 U.val U.property t
    exact ⟨Ideal.Quotient.mk (I j U) a, (quotientRead_mk j U a).trans ha⟩

@[simp]
theorem actualClosedMarkAffineQuotient_mk (a : A U) :
    actualClosedMarkAffineQuotient j U (Ideal.Quotient.mk (I j U) a) = j.app U.val a :=
  quotientRead_mk j U a

/-- The literal affine restriction of the original closed marking, viewed as the
spectrum of its quotient of the original function ring. -/
def actualClosedMarkAffineQuotientIso :
    (V j U).toScheme ≅ Spec (CommRingCat.of (A U ⧸ I j U)) :=
  (U.property.preimage j).isoSpec ≪≫ Scheme.Spec.mapIso (actualClosedMarkAffineQuotient j U).toCommRingCatIso.op

/-- The quotient comparison retains the original closed marking as a morphism of schemes. -/
theorem actualClosedMarkAffineQuotientIso_original :
    (actualClosedMarkAffineQuotientIso j U).hom ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I j U))) ≫ U.property.fromSpec =
      (V j U).ι ≫ j := by
  let e := (actualClosedMarkAffineQuotient j U).toCommRingCatIso
  let h : CommRingCat.of (A U) ⟶ CommRingCat.of (A U ⧸ I j U) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (I j U))
  have he : h ≫ e.hom = j.app U.val :=
    CommRingCat.hom_ext (RingHom.ext (actualClosedMarkAffineQuotient_mk j U))
  change ((U.property.preimage j).isoSpec.hom ≫ Spec.map e.hom) ≫
    Spec.map h ≫ U.property.fromSpec = _
  rw [Category.assoc, ← Category.assoc (Spec.map e.hom), ← Spec.map_comp, he,
    ← Category.assoc, (U.property.preimage j).isoSpec_hom, Scheme.Opens.toSpecΓ_naturality,
    Category.assoc, IsAffineOpen.toSpecΓ_fromSpec, morphismRestrict_ι]

end WP.AlgebraicGeometry.MarkedCurves
