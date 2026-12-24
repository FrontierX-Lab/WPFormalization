import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveBaseChangeAffine

/-! The original short cubic scalar morphisms compose on the actual projective scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  (A B : R)

private abbrev a := algebraMap R S A
private abbrev b := algebraMap R S B

/-- The algebra on the final base given by the actual composite scalar map. -/
abbrev actualWeierstrassCompositeAlgebra : Algebra R T :=
  ((algebraMap S T).comp (algebraMap R S)).toAlgebra

/-- Applying the original homogeneous scalar map twice is the original composite map. -/
theorem projectiveRingScalarMap_comp_actual :
    let _ : Algebra R T := actualWeierstrassCompositeAlgebra R S T
    (projectiveRingScalarMap S T (a R S A) (b R S B)).comp (projectiveRingScalarMap R S A B) =
      projectiveRingScalarMap R T A B := by
  let : Algebra R T := actualWeierstrassCompositeAlgebra R S T
  change (projectiveRingScalarMap S T (a R S A) (b R S B)).comp
      (projectiveRingScalarMap R S A B) = projectiveRingScalarMap R T A B
  apply GradedRingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [GradedRingHom.comp_apply, projectiveRingScalarMap_mk R S A B p,
    projectiveRingScalarMap_mk S T (a R S A) (b R S B) (MvPolynomial.map (algebraMap R S) p)]
  have h := congrArg (Ideal.Quotient.mk (equationIdeal T (algebraMap R T A) (algebraMap R T B)))
    (MvPolynomial.map_map (algebraMap R S) (algebraMap S T) p)
  exact h.trans (projectiveRingScalarMap_mk R T A B p).symm

/-- The projective scalar projection composed with another scalar projection is the original
projection for the actual composite algebra map. -/
theorem projectiveCurveScalarMorphism_comp_actual :
    let _ : Algebra R T := actualWeierstrassCompositeAlgebra R S T
    projectiveCurveScalarMorphism S T (a R S A) (b R S B) ≫
        projectiveCurveScalarMorphism R S A B = projectiveCurveScalarMorphism R T A B := by
  let : Algebra R T := actualWeierstrassCompositeAlgebra R S T
  change projectiveCurveScalarMorphism S T (a R S A) (b R S B) ≫
      projectiveCurveScalarMorphism R S A B = projectiveCurveScalarMorphism R T A B
  obtain ⟨h₁, e₁⟩ := projectiveCurveBaseChange_toSource R S A B
  obtain ⟨h₂, e₂⟩ := projectiveCurveBaseChange_toSource S T (a R S A) (b R S B)
  obtain ⟨h₃, e₃⟩ := projectiveCurveBaseChange_toSource R T A B
  change projectiveCurveScalarMorphism S T (a R S A) (b R S B) = _ at e₂
  change projectiveCurveScalarMorphism R S A B = _ at e₁
  change projectiveCurveScalarMorphism R T A B = _ at e₃
  rw [e₂, e₁, e₃, ← Proj.map_comp]
  let f := (projectiveRingScalarMap S T (a R S A) (b R S B)).comp (projectiveRingScalarMap R S A B)
  let hf := HomogeneousIdeal.irrelevant_le_map_comp h₁ h₂
  let H := grading T (algebraMap R T A) (algebraMap R T B)
  have hTransport (g : grading R A B →+*ᵍ H) (hfg : f = g)
      (hg : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant (grading R A B)).map g) :
      Proj.map f hf = Proj.map g hg := by
    subst g
    rfl
  exact hTransport _ (projectiveRingScalarMap_comp_actual R S T A B) h₃

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
