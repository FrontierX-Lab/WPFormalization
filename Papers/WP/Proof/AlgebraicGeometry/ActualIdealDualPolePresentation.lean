import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleDualGenerator

/-! A presentation of the whole ideal dual by a coefficient and a pole.
It identifies maps out of the dual by the two values and their equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B : Type} [CommRing A] [CommRing B]
    (I : Ideal A) (τ : Module.Dual A I)
    (e : IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I)
    (hu : IsUnit (e (idealDualCanonicalQuotient I τ)))
    (hi : Function.Injective (idealDualCoefficientInclusion I))

private abbrev c := idealDualCoefficientInclusion I

/-- Each element of the retained ideal gives the indicated exact relation. -/
theorem actualIdealDualPole_relation (x : I) : c I (τ x) = x.val • τ := by
  ext z
  change τ x * z.val = x.val * τ z
  have h : z.val • x = x.val • z := Subtype.ext (mul_comm _ _)
  rw [mul_comm, ← smul_eq_mul, ← map_smul, h, map_smul, smul_eq_mul]

include hu hi in
/-- There are no extra relations between the two generators, even over
the original nonreduced ground ring. -/
theorem actualIdealDualPole_relations_iff (r u : A) :
    c I r + u • τ = 0 ↔ ∃ x : I, u = x.val ∧ r + τ x = 0 := by
  constructor
  · intro h
    have hc : idealDualCanonicalQuotient I (c I r) = 0 := by
      change Submodule.Quotient.mk (c I r) = (0 : IdealDualCoefficientCokernel I)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨r,rfl⟩
    have hz := congrArg (fun z => e (idealDualCanonicalQuotient I z)) h
    rw [map_add, hc, zero_add, map_smulₛₗ, map_smul, smul_eq_mul, map_zero, map_zero] at hz
    have hu₀ : Ideal.Quotient.mk I u = 0 := hu.mul_left_eq_zero.mp hz
    let x : I := ⟨u,Ideal.Quotient.eq_zero_iff_mem.mp hu₀⟩
    refine ⟨x,rfl,hi ?_⟩
    change c I (r + τ x) = c I 0
    rw [map_add, map_zero, actualIdealDualPole_relation]
    exact h
  · rintro ⟨x,rfl,hx⟩
    rw [← actualIdealDualPole_relation, ← map_add, hx, map_zero]

variable (φ : A →+* B) (α β : B)
    (he : ∀ x : I, φ (τ x) * α = φ x.val * β)

include hu hi he in
/-- The two evaluation equations suffice to define a genuine semilinear
functional on the ideal dual in any coefficient ring. -/
theorem actualIdealDualPole_exists_semilinear :
    ∃ l : Module.Dual A I →ₛₗ[φ] B, (∀ r : A, l (c I r) = φ r * α) ∧ l τ = β := by
  choose r u H using actualIdealDual_generated_by_pole I τ e hu
  let L := fun η => φ (r η) * α + φ (u η) * β
  have hL (η : Module.Dual A I) (a b : A) (h : η = c I a + b • τ) :
      L η = φ a * α + φ b * β := by
    have hz : c I (r η - a) + (u η - b) • τ = 0 := by
      rw [map_sub, sub_smul, sub_add_sub_comm, ← h]
      exact sub_eq_zero.mpr (H η).symm
    obtain ⟨x,hx,hx'⟩ := (actualIdealDualPole_relations_iff I τ e hu hi _ _).mp hz
    apply sub_eq_zero.mp
    unfold L
    rw [← sub_add_sub_comm, ← sub_mul, ← sub_mul, ← map_sub, ← map_sub,
      hx, ← he, ← add_mul, ← map_add, hx', map_zero, zero_mul]
  let l : Module.Dual A I →ₛₗ[φ] B := {
    toFun := L
    map_add' := by
      intro x y
      rw [hL (x + y) (r x + r y) (u x + u y) (by
        rw [map_add, add_smul, add_add_add_comm, ← H x, ← H y])]
      unfold L
      rw [map_add, map_add, add_mul, add_mul, add_add_add_comm]
    map_smul' := by
      intro a x
      rw [hL (a • x) (a * r x) (a * u x) (by
        rw [← smul_eq_mul a (r x), map_smul, mul_smul, ← smul_add, ← H x])]
      unfold L
      rw [map_mul, map_mul, smul_eq_mul, mul_add, mul_assoc, mul_assoc] }
  refine ⟨l,fun a => ?_,?_⟩
  · change L (c I a) = _
    rw [hL _ a 0 (by rw [zero_smul, add_zero]), map_zero, zero_mul, add_zero]
  · change L τ = _
    rw [hL _ 0 1 (by rw [map_zero, zero_add, one_smul]), map_zero, map_one, zero_mul,
      one_mul, zero_add]

end WP.AlgebraicGeometry.MarkedCurves
