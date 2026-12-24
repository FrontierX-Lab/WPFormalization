import Papers.WP.Proof.AlgebraicGeometry.ActualBranchRegularLineSmooth

/-! Descent of smoothness from the field factors of a normalized line algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial IsLocalRing

variable {K R C : Type} [Field K] [CharZero K] [CommRing R] [CommRing C]
    [Algebra K R] [Algebra R C] [Algebra K C] [IsScalarTower K R C] [Algebra.FiniteType K R]

theorem product_smooth {I : Type} [Finite I] (D : I → Type)
    [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)] [∀ i, IsDedekindDomain (D i)]
    [∀ i, Module.Finite R (D i)] (e : C ≃ₐ[R] ∀ i, D i)
    (he : ∀ i, Function.Injective (algebraMap R (D i)))
    (f : K[X] →ₐ[K] R) (hf : Function.Injective f) :
    SmoothOfRelativeDimension 1 (Spec.algebraMap K C) := by
  let T (i : I) := CommRingCat.of (D i)
  let w := Spec.map e.toRingEquiv.toCommRingCatIso.hom
  have : IsIso w := inferInstanceAs (IsIso (Spec.map e.toRingEquiv.toCommRingCatIso.hom))
  let P : MorphismProperty Scheme.{0} := @SmoothOfRelativeDimension 1
  apply (MorphismProperty.cancel_left_of_respectsIso P w _).mp
  apply (MorphismProperty.cancel_left_of_respectsIso P (sigmaSpec T) _).mp
  apply IsZariskiLocalAtSource.of_openCover (P := P) (sigmaOpenCover fun i => Spec (T i))
  intro i
  change I at i
  change P (Sigma.ι (fun i => Spec (T i)) i ≫ sigmaSpec T ≫ w ≫ Spec.algebraMap K C)
  rw [← Category.assoc, ι_sigmaSpec]
  let _ := ((algebraMap R (D i)).comp (algebraMap K R)).toAlgebra
  have : IsScalarTower K R (D i) := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType K (D i) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have h : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j => ↥(T j)) i)) ≫
      w ≫ Spec.algebraMap K C = Spec.algebraMap K (D i) := by
    unfold w Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change e (algebraMap K C x) i = algebraMap R (D i) (algebraMap K R x)
    rw [IsScalarTower.algebraMap_apply K R C, e.commutes]
    rfl
  rw [h]
  exact dedekind_smooth ((IsScalarTower.toAlgHom K R (D i)).comp f) ((he i).comp hf)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
