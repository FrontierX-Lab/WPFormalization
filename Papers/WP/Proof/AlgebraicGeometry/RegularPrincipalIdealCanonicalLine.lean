import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMark
import Mathlib.RingTheory.Ideal.IsPrincipal

/-! The actual canonical marking quotient is a line for a regular principal
ideal, with its original quotient coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (I : Ideal R) (a : R)
  (h : I = Ideal.span {a}) (ha : a ∈ nonZeroDivisorsRight R)

private abbrev D := Module.Dual R I

private def principalIdealFree : R ≃ₗ[R] I :=
  (LinearEquiv.ofInjective (LinearMap.toSpanSingleton R R a)
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton_eq_bot_iff.mpr ha))).trans
      (LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton (R := R) (M := R) a).trans h.symm))

private def principalDualFree : D I ≃ₗ[R] R :=
  (LinearEquiv.congrLeft R R (principalIdealFree I a h ha).symm).trans (LinearMap.ringLmapEquivSelf R R R)

private theorem principalDualFree_coefficient (r : R) :
    principalDualFree I a h ha (idealDualCoefficientInclusion I r) = r * a := by
  change r * (1 * a) = r * a
  rw [one_mul]

private def principalDualLineMap : D I →ₗ[R] (R ⧸ I) :=
  (Algebra.linearMap R (R ⧸ I)).comp (principalDualFree I a h ha).toLinearMap

private theorem principalDualLineMap_surjective : Function.Surjective (principalDualLineMap I a h ha) :=
  Ideal.Quotient.mk_surjective.comp (principalDualFree I a h ha).surjective

private theorem principalDualLineMap_ker :
    (principalDualLineMap I a h ha).ker = (idealDualCoefficientInclusion I).range := by
  apply le_antisymm
  · intro F hF
    have hI : principalDualFree I a h ha F ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hF)
    have hSpan : principalDualFree I a h ha F ∈ Ideal.span {a} :=
      (congrArg (fun J : Ideal R => principalDualFree I a h ha F ∈ J) h).mp hI
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hSpan
    refine ⟨r, (principalDualFree I a h ha).injective ?_⟩
    rw [principalDualFree_coefficient, hr, mul_comm]
  · rintro _ ⟨r, rfl⟩
    apply LinearMap.mem_ker.mpr
    change Ideal.Quotient.mk I (principalDualFree I a h ha (idealDualCoefficientInclusion I r)) = 0
    rw [principalDualFree_coefficient, Ideal.Quotient.eq_zero_iff_mem, h, Ideal.mem_span_singleton]
    exact dvd_mul_left _ _

/-- The canonical dual quotient of the original regular principal ideal is
free of rank one on the actual original marking scheme. -/
def regularPrincipalIdealCanonicalLine : IdealDualCoefficientCokernel I ≃ₗ[R ⧸ I] R ⧸ I := by
  let e := (Submodule.quotEquivOfEq _ _ (principalDualLineMap_ker I a h ha).symm).trans
    ((principalDualLineMap I a h ha).quotKerEquivOfSurjective (principalDualLineMap_surjective I a h ha))
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro r x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  change e ((Ideal.Quotient.mk I s) • x) = (Ideal.Quotient.mk I s) • e x
  rw [idealDualCoefficientCokernel_quotient_smul, e.map_smul]
  rfl

end WP.AlgebraicGeometry
