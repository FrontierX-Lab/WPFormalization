import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteClosedSubschemeCycle

/-! The affine quotient charts of an actual ideal subscheme compute its global
finite cut cycle via the lengths of their actual local quotient rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Set

namespace WP.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X Z : Scheme.{u}}

/-- A closed immersion induces residue extensions of degree one. -/
theorem actualResidueDegree_closedImmersion (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) :
    i.residueDegree z = 1 := by
  let F := X.residueField (i z)
  let E := Z.residueField z
  let g := i.residueFieldMap z
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := Z.presheaf.stalk z) a
    obtain ⟨c, hc⟩ := i.stalkMap_surjective z b
    refine ⟨X.residue (i z) c, ?_⟩
    change g (X.residue (i z) c) = Z.residue z b
    rw [← hc]
    exact congrArg (fun k : X.presheaf.stalk (i z) ⟶ CommRingCat.of E => k c)
      (Scheme.residue_residueFieldMap i z)
  let : Algebra F E := g.hom.toAlgebra
  let e : F ≃ₐ[F] E := AlgEquiv.ofBijective (Algebra.ofId F E) ⟨g.hom.injective, hg⟩
  change Module.finrank F E = 1
  rw [← e.toLinearEquiv.finrank_eq, CommSemiring.finrank_self]

/-- At the image of a point of the actual closed subscheme, its global cycle
coefficient is precisely the length of the subscheme's structure-sheaf stalk. -/
theorem actualFiniteClosedSubschemeCycle_apply (i : Z ⟶ X) [IsClosedImmersion i]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)] (z : Z) :
    actualFiniteClosedSubschemeCycle i p (i z) = actualFiniteSchemeFundamentalCycle (i ≫ p) z := by
  classical
  have hpre : i ⁻¹' {i z} = {z} := by
    ext x
    exact i.isClosedEmbedding.injective.eq_iff
  change AlgebraicCycle.map i (fun _ => ()) (fun _ => ())
    (actualFiniteSchemeFundamentalCycle (i ≫ p)) (i z) = _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, hpre, finsum_mem_singleton]
  simp only [AlgebraicCycle.mapCoeff, ite_true, actualResidueDegree_closedImmersion i z,
    Nat.cast_one, mul_one]

/-- The cut's coefficient on an actual affine chart is its local quotient length.
For a Cartier ideal, the quotient ideal in this formula is the actual principal
ideal of the equation in that chart. -/
theorem actualIdealSheafCutCycle_affineChart_apply (I : X.IdealSheafData)
    (p : X ⟶ Spec (CommRingCat.of K)) [IsFinite (I.subschemeι ≫ p)] (U : X.affineOpens)
    (z : Spec (CommRingCat.of (Γ(X, U) ⧸ I.ideal U))) :
    actualFiniteClosedSubschemeCycle I.subschemeι p (I.subschemeι (I.subschemeCover.f U z)) =
      ((Module.length (Localization.AtPrime z.asIdeal)
        (Localization.AtPrime z.asIdeal)).toNat : ℤ) := by
  let j := I.subschemeCover.f U
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (I.subschemeCover.f U))
  let : IsClosedImmersion j :=
    actualFiniteSchemeOpen_isClosedImmersion (I.subschemeι ≫ p) j
  rw [actualFiniteClosedSubschemeCycle_apply,
    ← actualFiniteSchemeFundamentalCycle_open_coefficient (I.subschemeι ≫ p) j z,
    actualFiniteSchemeFundamentalCycle_apply]
  let R := (Spec (CommRingCat.of (Γ(X, U) ⧸ I.ideal U))).presheaf.stalk z
  let S := Localization.AtPrime z.asIdeal
  let e := Spec.stalkIso (CommRingCat.of (Γ(X, U) ⧸ I.ideal U)) z
  let : Algebra R S := e.hom.hom.toAlgebra
  have he : Function.Bijective (algebraMap R S) := ConcreteCategory.bijective_of_isIso e.hom
  let q : R ≃ₐ[R] S := AlgEquiv.ofBijective (Algebra.ofId R S) he
  exact congrArg (fun n : ENat => (n.toNat : ℤ))
    (q.toLinearEquiv.length_eq.trans (Module.length_eq_of_surjective he.surjective))

end WP.AlgebraicGeometry
