import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFieldCycleDegree

/-! The local Artin length cycle of a zero-dimensional Cartier cut is unchanged
under the actual isomorphism of affine presentations and a change of unit frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Set

namespace WP.AlgebraicGeometry

universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

private theorem localRingLength_equiv {C D : Type u} [CommRing C] [CommRing D]
    (e : C ≃+* D) : Module.length C C = Module.length D D := by
  let : Algebra C D := e.toRingHom.toAlgebra
  let a : C ≃ₐ[C] D := AlgEquiv.ofBijective (Algebra.ofId C D) e.bijective
  exact a.toLinearEquiv.length_eq.trans (Module.length_eq_of_surjective e.surjective)

private theorem residueDegree_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (x : X) :
    f.residueDegree x = 1 := by
  let F := Y.residueField (f x)
  let E := X.residueField x
  let g := f.residueFieldMap x
  let : Algebra F E := g.hom.toAlgebra
  let i : F ≃ₐ[F] E := AlgEquiv.ofBijective (Algebra.ofId F E)
    (ConcreteCategory.bijective_of_isIso g)
  change Module.finrank F E = 1
  rw [← i.toLinearEquiv.finrank_eq, CommSemiring.finrank_self]

/-- The actual residue-local ring of the cut is identified under an affine isomorphism.
Thus its length, and hence the actual cycle coefficient, is preserved pointwise. -/
theorem actualFiniteFieldFundamentalCycle_affineIso_coefficient
    [Module.Finite K A] [Module.Finite K B] (e : A ≃ₐ[K] B)
    (x : Spec (CommRingCat.of B)) :
    actualFiniteFieldFundamentalCycle K B x =
      actualFiniteFieldFundamentalCycle K A (Spec.map (CommRingCat.ofHom e.toRingHom) x) := by
  let f := Spec.map (CommRingCat.ofHom e.toRingHom)
  let : IsIso f := by
    change IsIso (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom
    infer_instance
  let s := (Spec.stalkIso (CommRingCat.of A) (f x)).symm ≪≫
    asIso (f.stalkMap x) ≪≫ Spec.stalkIso (CommRingCat.of B) x
  exact congrArg (fun n : ENat => (n.toNat : ℤ))
    (localRingLength_equiv s.commRingCatIsoToRingEquiv).symm

/-- The actual pushforward along an affine coordinate isomorphism carries the canonical
length-weighted zero-cycle to the canonical cycle of the target. -/
theorem actualFiniteFieldFundamentalCycle_affineIso_pushforward [Module.Finite K A]
    [Module.Finite K B] (e : A ≃ₐ[K] B) :
    let f := (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom
    actualProperCyclePushforward f (actualFiniteFieldFundamentalCycle K B) =
      actualFiniteFieldFundamentalCycle K A := by
  classical
  dsimp only
  let f := (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom
  let : IsIso f := inferInstance
  have hinj : Function.Injective f := f.homeomorph.injective
  have hsurj : Function.Surjective f := f.homeomorph.surjective
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  change AlgebraicCycle.map f (fun _ => ()) (fun _ => ())
    (actualFiniteFieldFundamentalCycle K B) (f x) = _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  have hpre : f ⁻¹' {f x} = {x} := by
    ext z
    exact hinj.eq_iff
  rw [hpre, finsum_mem_singleton]
  simp only [AlgebraicCycle.mapCoeff, ite_true, residueDegree_iso f x, Nat.cast_one, mul_one]
  exact actualFiniteFieldFundamentalCycle_affineIso_coefficient e x

/-- An affine coordinate change taking one principal equation to a unit times the other
induces the quotient isomorphism of their actual Cartier cuts. -/
def actualAffineCartierCutUnitEquiv (e : A ≃ₐ[K] B) (a : A) (b : B) (u : Bˣ)
    (h : e a = b * u) : (A ⧸ Ideal.span {a}) ≃ₐ[K] (B ⧸ Ideal.span {b}) :=
  Ideal.quotientEquivAlg _ _ e (by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {b} = Ideal.span {e a}
    rw [h, Ideal.span_singleton_mul_right_unit u.isUnit])

/-- The quotient isomorphism commutes with both closed Cartier embeddings in the
original affine schemes. -/
theorem actualAffineCartierCutUnitEquiv_over (e : A ≃ₐ[K] B) (a : A) (b : B) (u : Bˣ)
    (h : e a = b * u) :
    Spec.map (CommRingCat.ofHom (actualAffineCartierCutUnitEquiv e a b u h).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a}))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b}))) ≫
      Spec.map (CommRingCat.ofHom e.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext x
  rfl

/-- The actual unit-change quotient equivalence identifies the fundamental cycles of
the two schemes, with all their local nonreduced multiplicities. -/
theorem actualAffineCartierCutUnitEquiv_cycle (e : A ≃ₐ[K] B) (a : A) (b : B) (u : Bˣ)
    (h : e a = b * u) [Module.Finite K (A ⧸ Ideal.span {a})]
    [Module.Finite K (B ⧸ Ideal.span {b})] :
    let f := (Scheme.Spec.mapIso
      (actualAffineCartierCutUnitEquiv e a b u h).toRingEquiv.toCommRingCatIso.op).hom
    actualProperCyclePushforward f (actualFiniteFieldFundamentalCycle K (B ⧸ Ideal.span {b})) =
      actualFiniteFieldFundamentalCycle K (A ⧸ Ideal.span {a}) :=
  actualFiniteFieldFundamentalCycle_affineIso_pushforward
    (actualAffineCartierCutUnitEquiv e a b u h)

end WP.AlgebraicGeometry
