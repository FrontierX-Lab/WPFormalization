import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedDiagonalTangent
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineDiagonalSplitting
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismSheafCongr
import Mathlib.RingTheory.Etale.Pi

/-! Geometric diagonal of the genuine marked family groupoid when
represented by an affine scheme of finite type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {g n : ℕ}
  (F G : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n)

private abbrev test (B : Type) [CommRing B] [Algebra K B] := Over.mk (Spec.algebraMap K B)

private def affinePoint (B : Type) [CommRing B] [Algebra K B] :
    (A →ₐ[K] B) ≃ (test (K := K) B ⟶ test (K := K) A) :=
  Spec.homEquivAlgHom.symm.trans
    { toFun := fun t => Over.homMk t.val t.prop
      invFun := fun t => ⟨t.left, Over.w t⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Over.OverMorphism.ext rfl }

private theorem affinePoint_comp {B C : Type} [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (f : B →ₐ[K] C) (a : A →ₐ[K] B) :
    affinePoint C (f.comp a) = affinePoint C f ≫ affinePoint B a := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (a.toRingHom) ≫ CommRingCat.ofHom f.toRingHom) = _
  exact Spec.map_comp _ _

private def automorphisms
    (E : (actualStableMarkedIsomorphismZariskiSheaf F F).obj.RepresentableBy (test (K := K) A))
    (B : Type) [CommRing B] [Algebra K B] :
    (A →ₐ[K] B) ≃ actualMarkedAffineAutomorphisms F B :=
  (affinePoint B).trans E.homEquiv

private theorem automorphisms_map
    (E : (actualStableMarkedIsomorphismZariskiSheaf F F).obj.RepresentableBy (test (K := K) A))
    (B C : Type) [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (r : A →ₐ[K] B) :
    automorphisms F E C (f.comp r) =
      actualMarkedAffineAutomorphisms_map F f (automorphisms F E B r) := by
  change E.homEquiv (affinePoint C (f.comp r)) = _
  rw [affinePoint_comp]
  exact E.homEquiv_comp (affinePoint C f) (affinePoint B r)

private def fromPoint
    (E : (actualStableMarkedIsomorphismZariskiSheaf F G).obj.RepresentableBy (test (K := K) A))
    (p : A →ₐ[K] K) : F ≅ G := by
  have a : cartesianStableFamily F (Spec.algebraMap K K) ⟶
      cartesianStableFamily G (Spec.algebraMap K K) := E.homEquiv (affinePoint K p)
  rw [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] at a
  exact (cartesianStableFamilyIdentity.app F).symm ≪≫
    (Groupoid.isoEquivHom _ _).symm a ≪≫ cartesianStableFamilyIdentity.app G

variable [CharZero K] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- An affine finite-type representative of the geometric marked
isomorphism functor is finite étale. A rational point identifies it
with the automorphisms of the first family. The empty case is included. -/
theorem actualStableMarkedGeometricDiagonal_finite_etale
    (E : (actualStableMarkedIsomorphismZariskiSheaf F G).obj.RepresentableBy (test (K := K) A)) :
    IsFinite (Spec.algebraMap K A) ∧ Etale (Spec.algebraMap K A) := by
  have h : Finite (A →ₐ[K] K) ∧
      Function.Injective (fun a : A →ₐ[K] K[ε] => (fstHom K K K).comp a) := by
    by_cases hp : Nonempty (A →ₐ[K] K)
    · obtain ⟨p⟩ := hp
      let e := fromPoint F G E p
      let D := E.ofIso (actualStableMarkedIsomorphismZariskiSheaf_congr (Iso.refl F) e.symm)
      let : Finite (actualMarkedAffineAutomorphisms F K) := F.stable K (Spec.algebraMap K K)
      exact ⟨Finite.of_injective _ (automorphisms F D K).injective,
        actualStableMarkedAffineAutomorphism_reduction_injective F
          (automorphisms F D) (automorphisms_map F D)⟩
    · let : IsEmpty (A →ₐ[K] K) := not_nonempty_iff.mp hp
      exact ⟨inferInstance, fun x _ _ => isEmptyElim ((fstHom K K K).comp x)⟩
  let := h.1
  let f : A →ₐ[K] ((A →ₐ[K] K) → K) := AlgHom.pi fun p => p
  let e := AlgEquiv.ofBijective f (actualFiniteAffineDiagonal_evaluation_bijective h.2)
  have hf : Module.Finite K A := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have he : Algebra.Etale K A := Algebra.Etale.of_equiv e.symm
  exact ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hf),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr he)⟩

end WP.AlgebraicGeometry.MarkedCurves
