import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjRankOne
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjRestriction

/-! A quotient of the original module onto the marking line gives the
canonical section of the actual intrinsic Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {R B M L : Type} [CommRing R] [CommRing B]
  [AddCommMonoid M] [Module R M] [AddCommMonoid L] [Module B L]
  (f : R →+* B) (l : M →ₛₗ[f] L) (hl : Function.Surjective l) (e : L ≃ₗ[B] B)

include hl in
private theorem lineImageSpan : Submodule.span B (Set.range l) = ⊤ := by
  rw [Set.range_eq_univ.mpr hl, Submodule.span_univ]

/-- The original quotient to a marking line selects the actual point of the
projectivization over its original coefficient scheme. -/
def intrinsicSymmetricProjQuotientSection : Spec (CommRingCat.of B) ⟶ intrinsicSymmetricProj R M := by
  let : IsIso (intrinsicSymmetricProj_toBase B L) := intrinsicSymmetricProj_toBase_isIso_of_rankOne e
  exact inv (intrinsicSymmetricProj_toBase B L) ≫ intrinsicSymmetricProjRestriction f l (lineImageSpan f l hl)

/-- The canonical quotient section projects to its original base map. -/
theorem intrinsicSymmetricProjQuotientSection_over :
    intrinsicSymmetricProjQuotientSection f l hl e ≫ intrinsicSymmetricProj_toBase R M =
      Spec.map (CommRingCat.ofHom f) := by
  unfold intrinsicSymmetricProjQuotientSection
  rw [Category.assoc, intrinsicSymmetricProjRestriction_over]
  simp

/-- The selected section is intrinsic to the original quotient, independently
of the trivialization used for the marking line. -/
theorem intrinsicSymmetricProjQuotientSection_independent (e' : L ≃ₗ[B] B) :
    intrinsicSymmetricProjQuotientSection f l hl e = intrinsicSymmetricProjQuotientSection f l hl e' := by
  unfold intrinsicSymmetricProjQuotientSection
  rfl

end WP.AlgebraicGeometry
