import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjQuotientSection

/-! Where a generator reads as a unit on the marked line, its actual
quotient section is contained in the corresponding projective basic open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open AlgebraicGeometry CategoryTheory WP.Geometry

namespace WP.AlgebraicGeometry

private abbrev G := symmetricPresentationGrading
local instance quotientSectionBasicOpenGrading (R M : Type) [CommRing R] [AddCommMonoid M] [Module R M] :
    GradedAlgebra (G R M) := symmetricPresentation_gradedAlgebra R M

/-- A unit-valued generator of an original free line spans every fibre
of its actual projectivization. -/
theorem intrinsicSymmetricProj_rankOne_basicOpen_eq_top
    {B L : Type} [CommRing B] [AddCommMonoid L] [Module B L]
    (e : L ≃ₗ[B] B) (s : L) (h : IsUnit (e s)) :
    Proj.basicOpen (G B L) (symmetricPresentationGenerator B L s) = ⊤ := by
  apply top_unique
  intro x _
  rw [Proj.mem_basicOpen]
  intro hs
  have hSpan : (HomogeneousIdeal.irrelevant (G B L)).toIdeal ≤ x.asHomogeneousIdeal.toIdeal := by
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro n hn y hy
    have hOne {z : SymmetricPresentation B L} (hz : z ∈ G B L 1) : z ∈ x.asHomogeneousIdeal.toIdeal := by
      rw [show G B L 1 = LinearMap.range (symmetricPresentationGenerator B L) from
        symmetricPresentation_degreeOne B L] at hz
      obtain ⟨l, rfl⟩ := hz
      let u := h.unit
      have hL : l = (e l * ↑u⁻¹ : B) • s := by
        apply e.injective
        rw [e.map_smul, smul_eq_mul, ← h.unit_spec, mul_assoc, Units.inv_mul, mul_one]
      rw [hL, LinearMap.map_smul]
      exact (Algebra.smul_def (e l * ↑u⁻¹) (symmetricPresentationGenerator B L s)).symm ▸
        x.asHomogeneousIdeal.toIdeal.mul_mem_left _ hs
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [show G B L (k + 1) = G B L 1 ^ (k + 1) from
      polynomialQuotient_component_pow (symmetricLinearityIdeal B L) _, Submodule.pow_succ] at hy
    exact Submodule.mul_induction_on' (fun _ _ _ hz => x.asHomogeneousIdeal.toIdeal.mul_mem_left _ (hOne hz))
      (fun _ _ _ _ h₁ h₂ => x.asHomogeneousIdeal.toIdeal.add_mem h₁ h₂) hy
  exact x.not_irrelevant_le hSpan

/-- The actual original quotient section lies in a projective basic open
whenever that generator becomes a unit on the trivialized marking line. -/
theorem intrinsicSymmetricProjQuotientSection_basicOpen_eq_top
    {R B M L : Type} [CommRing R] [CommRing B] [AddCommMonoid M] [Module R M]
    [AddCommMonoid L] [Module B L] (f : R →+* B) (l : M →ₛₗ[f] L)
    (hl : Function.Surjective l) (e : L ≃ₗ[B] B) (m : M) (h : IsUnit (e (l m))) :
    intrinsicSymmetricProjQuotientSection f l hl e ⁻¹ᵁ
      Proj.basicOpen (G R M) (symmetricPresentationGenerator R M m) = ⊤ := by
  let : IsIso (intrinsicSymmetricProj_toBase B L) := intrinsicSymmetricProj_toBase_isIso_of_rankOne e
  let hs : Submodule.span B (Set.range l) = ⊤ := by rw [Set.range_eq_univ.mpr hl, Submodule.span_univ]
  change inv (intrinsicSymmetricProj_toBase B L) ⁻¹ᵁ
    (intrinsicSymmetricProjRestriction f l hs ⁻¹ᵁ Proj.basicOpen (G R M) (symmetricPresentationGenerator R M m)) = ⊤
  rw [intrinsicSymmetricProjRestriction, Proj.map_preimage_basicOpen]
  have hw : symmetricProjGradedRestriction f l (symmetricPresentationGenerator R M m) =
      symmetricPresentationGenerator B L (l m) := symmetricPresentationSemilinear_generator f l m
  rw [hw, intrinsicSymmetricProj_rankOne_basicOpen_eq_top e (l m) h]
  rfl

end WP.AlgebraicGeometry
