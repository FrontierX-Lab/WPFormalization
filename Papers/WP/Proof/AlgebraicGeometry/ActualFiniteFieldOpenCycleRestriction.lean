import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFieldCycleDegree
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Local finite-scheme cycles restrict to actual affine opens. The coefficient is
the length of the same stalk on the open, including nilpotent multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Set

namespace WP.AlgebraicGeometry

universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- The image of an open affine inclusion into a finite field scheme is also closed. -/
theorem actualFiniteFieldAffineOpen_isClosedImmersion [Module.Finite K A] (e : A →ₐ[K] B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom e.toRingHom))] :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  let f := Spec.map (CommRingCat.ofHom e.toRingHom)
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  have h : IsClosed (Set.range f) := by
    change IsClosed (Set.range f : Set (PrimeSpectrum A))
    exact isClosed_discrete _
  exact IsClosedImmersion.of_isPreimmersion f h

/-- Its coordinate algebra is finite over the field, so the open has a canonical
length-weighted fundamental cycle whenever the ambient affine scheme has one. -/
theorem actualFiniteFieldAffineOpen_finite [Module.Finite K A] (e : A →ₐ[K] B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom e.toRingHom))] : Module.Finite K B := by
  let f := Spec.map (CommRingCat.ofHom e.toRingHom)
  let : IsClosedImmersion f := actualFiniteFieldAffineOpen_isClosedImmersion e
  have hf : e.toRingHom.Finite := (IsFinite.SpecMap_iff (CommRingCat.ofHom e.toRingHom)).mp
    (inferInstance : IsFinite f)
  have hcomp : algebraMap K B = e.toRingHom.comp (algebraMap K A) :=
    RingHom.ext fun k => (e.commutes k).symm
  apply RingHom.finite_algebraMap.mp
  rw [hcomp]
  exact hf.comp (RingHom.finite_algebraMap.mpr inferInstance)

/-- The coefficient on an actual affine open of the finite scheme is the length
of its original stalk, carried along the actual open-immersion stalk isomorphism. -/
theorem actualFiniteFieldFundamentalCycle_affineOpen_coefficient [Module.Finite K A]
    [Module.Finite K B] (e : A →ₐ[K] B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom e.toRingHom))]
    (x : Spec (CommRingCat.of B)) :
    actualFiniteFieldFundamentalCycle K B x =
      actualFiniteFieldFundamentalCycle K A (Spec.map (CommRingCat.ofHom e.toRingHom) x) := by
  let f := Spec.map (CommRingCat.ofHom e.toRingHom)
  let s := (Spec.stalkIso (CommRingCat.of A) (f x)).symm ≪≫
    asIso (f.stalkMap x) ≪≫ Spec.stalkIso (CommRingCat.of B) x
  let L := Localization.AtPrime (f x).asIdeal
  let M := Localization.AtPrime x.asIdeal
  let : Algebra L M := s.hom.hom.toAlgebra
  have hbij : Function.Bijective (algebraMap L M) := ConcreteCategory.bijective_of_isIso s.hom
  let j : L ≃ₐ[L] M := AlgEquiv.ofBijective (Algebra.ofId L M) hbij
  exact congrArg (fun n : ENat => (n.toNat : ℤ))
    (j.toLinearEquiv.length_eq.trans (Module.length_eq_of_surjective hbij.surjective)).symm

private theorem residueDegree_open {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) : f.residueDegree x = 1 := by
  let F := Y.residueField (f x)
  let E := X.residueField x
  let g := f.residueFieldMap x
  let : Algebra F E := g.hom.toAlgebra
  let i : F ≃ₐ[F] E := AlgEquiv.ofBijective (Algebra.ofId F E)
    (ConcreteCategory.bijective_of_isIso g)
  change Module.finrank F E = 1
  rw [← i.toLinearEquiv.finrank_eq, CommSemiring.finrank_self]

/-- The actual proper pushforward from the affine open is the Mathlib restriction of
the ambient fundamental cycle to its image. It gives zero outside the image. -/
theorem actualFiniteFieldFundamentalCycle_affineOpen_restrict [Module.Finite K A]
    [Module.Finite K B] (e : A →ₐ[K] B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom e.toRingHom))]
    (y : Spec (CommRingCat.of A)) :
    let f := Spec.map (CommRingCat.ofHom e.toRingHom)
    letI : IsClosedImmersion f := actualFiniteFieldAffineOpen_isClosedImmersion e
    actualProperCyclePushforward f (actualFiniteFieldFundamentalCycle K B) y =
      (actualFiniteFieldFundamentalCycle K A).restrict (subset_univ (Set.range f)) y := by
  classical
  dsimp only
  let f := Spec.map (CommRingCat.ofHom e.toRingHom)
  let : IsClosedImmersion f := actualFiniteFieldAffineOpen_isClosedImmersion e
  have hinj := f.isOpenEmbedding.injective
  change AlgebraicCycle.map f (fun _ => ()) (fun _ => ())
    (actualFiniteFieldFundamentalCycle K B) y =
      (actualFiniteFieldFundamentalCycle K A).restrict (subset_univ (Set.range f)) y
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    have hpre : f ⁻¹' {f x} = {x} := by
      ext z
      exact hinj.eq_iff
    rw [hpre, finsum_mem_singleton]
    simp only [AlgebraicCycle.mapCoeff, ite_true, residueDegree_open f x, Nat.cast_one, mul_one]
    have hs : f x ∈ Set.range f := ⟨x, rfl⟩
    rw [Function.locallyFinsuppWithin.restrict_eqOn (actualFiniteFieldFundamentalCycle K A)
      (subset_univ (Set.range f)) hs]
    exact actualFiniteFieldFundamentalCycle_affineOpen_coefficient e x
  · have hpre : f ⁻¹' {y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy ⟨x, hx⟩
    rw [hpre, finsum_mem_empty]
    exact (Function.locallyFinsuppWithin.restrict_eqOn_compl (actualFiniteFieldFundamentalCycle K A)
      (subset_univ (Set.range f)) hy).symm

end WP.AlgebraicGeometry
