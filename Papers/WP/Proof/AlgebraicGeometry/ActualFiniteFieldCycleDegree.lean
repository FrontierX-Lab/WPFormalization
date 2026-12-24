import Papers.WP.Proof.AlgebraicGeometry.ActualProperCycleDegree
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! The fundamental cycle of a finite scheme over a field has its actual scheme degree.
Each point carries the length of its local Artin ring, including nilpotent multiplicity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

namespace WP.AlgebraicGeometry

universe u
variable (K A : Type u) [Field K] [CommRing A] [Algebra K A]

/-- The scheme map of the given ground-field algebra. -/
def actualAffineFieldMap : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

instance actualAffineFieldMap_isFinite [Module.Finite K A] :
    IsFinite (actualAffineFieldMap K A) := by
  rw [actualAffineFieldMap, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

private def fieldResidueEquiv (y : Spec (CommRingCat.of K)) :
    K ≃+* (Spec (CommRingCat.of K)).residueField y :=
  y.asIdeal.algEquivResidueFieldOfField.toRingEquiv.trans
    (Scheme.Spec.residueFieldIso (CommRingCat.of K) y).symm.commRingCatIsoToRingEquiv

/-- The residue degree of the genuine affine scheme map is the degree of the actual
residue field of its prime ideal over the ground field. -/
theorem actualAffineFieldMap_residueDegree (x : Spec (CommRingCat.of A)) :
    (actualAffineFieldMap K A).residueDegree x = Module.finrank K x.asIdeal.ResidueField := by
  let f := actualAffineFieldMap K A
  let y := f x
  let E := (Spec (CommRingCat.of K)).residueField y
  let F := (Spec (CommRingCat.of A)).residueField x
  let L := x.asIdeal.ResidueField
  let e := fieldResidueEquiv K y
  let j := (Scheme.Spec.residueFieldIso (CommRingCat.of A) x).commRingCatIsoToRingEquiv
  let : Algebra K E := e.toRingHom.toAlgebra
  let : Algebra E F := (f.residueFieldMap x).hom.toAlgebra
  let : Algebra K F := (j.symm.toRingHom.comp (algebraMap K L)).toAlgebra
  have hbase : CommRingCat.ofHom e.toRingHom =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (Spec (CommRingCat.of K)).Γevaluation y := by
    change CommRingCat.ofHom (algebraMap K y.asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (CommRingCat.of K) y).inv = _
    exact Scheme.Spec.algebraMap_residueFieldIso_inv _ _
  have hcomp : CommRingCat.ofHom e.toRingHom ≫ f.residueFieldMap x =
      CommRingCat.ofHom (algebraMap K L) ≫
        (Scheme.Spec.residueFieldIso (CommRingCat.of A) x).inv := by
    rw [hbase, Category.assoc, Scheme.Γevaluation_naturality]
    change (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (Spec.map _).appTop ≫ _ = _
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc (CommRingCat.ofHom (algebraMap K A))]
    have hev : CommRingCat.ofHom (algebraMap A L) ≫
        (Scheme.Spec.residueFieldIso (CommRingCat.of A) x).inv =
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          (Spec (CommRingCat.of A)).Γevaluation x :=
      Scheme.Spec.algebraMap_residueFieldIso_inv _ _
    rw [← hev, ← Category.assoc]
    rfl
  let : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hcomp).symm
  let eₐ : K ≃ₐ[K] E := AlgEquiv.ofBijective (Algebra.ofId K E) e.bijective
  have hE : Module.finrank K E = 1 := by
    rw [← eₐ.toLinearEquiv.finrank_eq, CommSemiring.finrank_self]
  let jₐ : F ≃ₐ[K] L := AlgEquiv.ofBijective
    { __ := j.toRingHom
      commutes' := fun k => by
        change j (j.symm (algebraMap K L k)) = algebraMap K L k
        exact j.apply_symm_apply _ }
    j.bijective
  have ht := Module.finrank_mul_finrank K E F
  rw [hE, one_mul, jₐ.toLinearEquiv.finrank_eq] at ht
  exact ht

private theorem localLength_mul_residueRank (x : PrimeSpectrum A) [Module.Finite K A] :
    (Module.length (Localization.AtPrime x.asIdeal) (Localization.AtPrime x.asIdeal)).toNat *
      Module.finrank K x.asIdeal.ResidueField =
        Module.finrank K (Localization.AtPrime x.asIdeal) := by
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  let B := Localization.AtPrime x.asIdeal
  let k := IsLocalRing.ResidueField K
  let l := IsLocalRing.ResidueField B
  let : Module.Finite K B := Module.Finite.of_surjective (Algebra.algHom K A B).toLinearMap
    (IsArtinianRing.localization_surjective x.asIdeal.primeCompl B)
  let : IsLocalHom (algebraMap K B) := by
    constructor
    intro a ha
    refine isUnit_iff_ne_zero.mpr (fun h0 => ?_)
    subst a
    simp at ha
  let : Module.Finite k l := inferInstance
  let kₐ : K ≃ₐ[K] k := AlgEquiv.ofBijective (Algebra.ofId K k)
    ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩
  have hk : Module.finrank K k = 1 := by
    rw [← kₐ.toLinearEquiv.finrank_eq, CommSemiring.finrank_self]
  have ht := Module.finrank_mul_finrank K k l
  rw [hk, one_mul] at ht
  change (Module.length B B).toNat * Module.finrank K l = Module.finrank K B
  have hlen := IsLocalRing.length_restrictScalars K B B
  rw [Module.length_eq_finrank K B, Module.length_eq_finrank k l] at hlen
  simpa only [← ht, ENat.toNat_mul, ENat.toNat_natCast] using (congrArg ENat.toNat hlen).symm

/-- The actual fundamental cycle of a finite affine scheme over the field, weighted by
the length of the local ring at each point. -/
def actualFiniteFieldFundamentalCycle [Module.Finite K A] :
    AlgebraicCycle (Spec (CommRingCat.of A)) ℤ where
  toFun x := (Module.length (Localization.AtPrime x.asIdeal)
    (Localization.AtPrime x.asIdeal)).toNat
  supportWithinDomain' := by simp
  supportLocallyFiniteWithinDomain' y _ := by
    let : IsArtinianRing A := IsArtinianRing.of_finite K A
    let : Finite (Spec (CommRingCat.of A)) := inferInstanceAs (Finite (PrimeSpectrum A))
    exact ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩

/-- The degree of the actual fundamental cycle, including nonreduced multiplicities, is
the dimension of the finite coordinate algebra over the ground field. -/
theorem actualFiniteFieldFundamentalCycle_degree [Module.Finite K A] :
    actualProperCycleDegree (actualAffineFieldMap K A) (actualFiniteFieldFundamentalCycle K A) =
      (Module.finrank K A : ℤ) := by
  classical
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  let : Fintype (PrimeSpectrum A) := Fintype.ofFinite (PrimeSpectrum A)
  let : Fintype (Spec (CommRingCat.of A)) := inferInstanceAs (Fintype (PrimeSpectrum A))
  let f := actualAffineFieldMap K A
  change AlgebraicCycle.map f (fun _ => ()) (fun _ => ())
    (actualFiniteFieldFundamentalCycle K A) default = _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  have hm : f ⁻¹' {(default : Spec (CommRingCat.of K))} = Set.univ := by
    ext x
    simp [Subsingleton.elim (f x) default]
  rw [hm, finsum_mem_univ, finsum_eq_sum_of_fintype]
  simp only [AlgebraicCycle.mapCoeff, ite_true]
  rw [IsArtinianRing.finrank_eq_sum_primeSpectrum A K, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (Module.length (Localization.AtPrime x.asIdeal)
    (Localization.AtPrime x.asIdeal)).toNat * (f.residueDegree x : ℤ) = _
  rw [show f.residueDegree x = _ from actualAffineFieldMap_residueDegree K A x]
  exact_mod_cast localLength_mul_residueRank K A x

/-- A finite scheme over the field has discrete underlying spectrum, so its fundamental
cycle is supported on closed points. -/
theorem actualFiniteFieldFundamentalCycle_closed_support [Module.Finite K A] :
    ∀ x ∈ Function.support (actualFiniteFieldFundamentalCycle K A),
      IsClosed ({x} : Set (Spec (CommRingCat.of A))) := by
  intro x _
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  change IsClosed ({x} : Set (PrimeSpectrum A))
  exact isClosed_discrete _

variable {X Y : Scheme.{u}}

/-- The finite scheme's intrinsic rank is the degree of the local-length fundamental
cycle transported from its canonical affine presentation. -/
theorem exists_actualFiniteSchemeFundamentalCycle (f : X ⟶ Spec (CommRingCat.of K))
    [IsFinite f] [Flat f] (y : Spec (CommRingCat.of K)) :
    ∃ c : AlgebraicCycle X ℤ, (∀ x ∈ Function.support c, IsClosed ({x} : Set X)) ∧
      actualProperCycleDegree f c = (f.finrank y : ℤ) := by
  let : IsAffine X := isAffine_of_isAffineHom f
  let B := Γ(X, ⊤)
  let r : CommRingCat.of K ⟶ B := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  let : Algebra K B := r.hom.toAlgebra
  have hr : r.hom.Finite := f.finite_appTop.comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).surjective)
  let : Module.Finite K B := hr
  let q := actualAffineFieldMap K B
  have hq : X.isoSpec.inv ≫ f = q := by
    rw [← Scheme.isoSpec_inv_naturality f, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  let c := actualFiniteFieldFundamentalCycle K B
  refine ⟨actualProperCyclePushforward X.isoSpec.inv c, ?_, ?_⟩
  · exact actualProperCyclePushforward_closed_support X.isoSpec.inv c
      (actualFiniteFieldFundamentalCycle_closed_support K B)
  · have hdegree (p p' : Spec B ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsProper p']
        (h : p = p') : actualProperCycleDegree p c = actualProperCycleDegree p' c := by
      subst p'
      rfl
    rw [actualProperCycleDegree_pushforward, hdegree _ _ hq,
      actualFiniteFieldFundamentalCycle_degree]
    have hqrank : q.finrank y = Module.finrank K B := by
      change (Spec.map (CommRingCat.ofHom (algebraMap K B))).finrank y = _
      rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
      rfl
    rw [← hqrank, ← hq, Scheme.Hom.finrank_comp_left_of_isIso]

/-- The actual scheme fibre of a finite flat map has the same zero-cycle degree as the
map's rank at the base point, also when the fibre is nonreduced. -/
theorem exists_actualFiniteFlatFibreFundamentalCycle (f : X ⟶ Y) [IsFinite f] [Flat f] (y : Y) :
    ∃ c : AlgebraicCycle (pullback f (Y.fromSpecResidueField y)) ℤ,
      (∀ x ∈ Function.support c, IsClosed ({x} : Set _)) ∧
        @actualProperCycleDegree _ (Y.residueField y) _
          (pullback.snd f (Y.fromSpecResidueField y))
          (MorphismProperty.pullback_snd (P := @IsProper) f _ (inferInstance : IsProper f)) c =
          (f.finrank y : ℤ) := by
  obtain ⟨c, hc, hd⟩ := exists_actualFiniteSchemeFundamentalCycle (Y.residueField y)
    (pullback.snd f (Y.fromSpecResidueField y)) default
  refine ⟨c, hc, ?_⟩
  rw [hd, Scheme.Hom.finrank_pullback_snd, Scheme.fromSpecResidueField_apply]

end WP.AlgebraicGeometry
