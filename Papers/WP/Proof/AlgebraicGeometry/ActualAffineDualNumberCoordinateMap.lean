import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDualNumberScalarChange
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Read the original affine infinitesimal automorphism in its actual
coordinate ring, preserving both reduction and the literal rational marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

private abbrev S (B : Type) [CommRing B] := Spec (CommRingCat.of B)
private abbrev baseCoefficient := actualDualNumberCoefficientMap (Algebra.ofId K A)
private abbrev base := Spec.map (CommRingCat.ofHom (baseCoefficient (K := K) (A := A)).toRingHom)
private abbrev zero := Spec.map (CommRingCat.ofHom (fstHom A A A).toRingHom)

variable (f : S A[ε] ⟶ S A[ε])
  (hBase : f ≫ base (K := K) (A := A) = base (K := K) (A := A))

include hBase in
private theorem preimage_comp_base :
    CommRingCat.ofHom (baseCoefficient (K := K) (A := A)).toRingHom ≫ Spec.preimage f =
      CommRingCat.ofHom (baseCoefficient (K := K) (A := A)).toRingHom := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage]
  exact hBase

include hBase in
/-- The actual ring map of a dual-number affine morphism over its original
infinitesimal base, regarded as an algebra map over the original ground. -/
def actualAffineDualNumberCoordinateMap : A[ε] →ₐ[K] A[ε] where
  toRingHom := (Spec.preimage f).hom
  commutes' k := by
    let c := baseCoefficient (K := K) (A := A)
    have h := ConcreteCategory.congr_hom (preimage_comp_base f hBase) (algebraMap K K[ε] k)
    change (Spec.preimage f).hom (c (algebraMap K K[ε] k)) = c (algebraMap K K[ε] k) at h
    rw [c.commutes] at h
    exact h

/-- The coordinate description uses the literal spectrum map. -/
theorem actualAffineDualNumberCoordinateMap_spec :
    Spec.map (CommRingCat.ofHom (actualAffineDualNumberCoordinateMap f hBase).toRingHom) = f :=
  Spec.map_preimage f

/-- The induced original coordinate map fixes the actual infinitesimal base
variable, including at algebras with zero divisors. -/
theorem actualAffineDualNumberCoordinateMap_eps :
    actualAffineDualNumberCoordinateMap f hBase (ε : A[ε]) = ε := by
  let c := baseCoefficient (K := K) (A := A)
  have h := ConcreteCategory.congr_hom (preimage_comp_base f hBase) (ε : K[ε])
  change actualAffineDualNumberCoordinateMap f hBase (c ε) = c ε at h
  have hc : c ε = (ε : A[ε]) := by
    change actualDualNumberCoefficientMap (Algebra.ofId K A) (ε : K[ε]) = (ε : A[ε])
    rw [actualDualNumberCoefficientMap, DualNumber.lift_apply_eps]
  rwa [hc] at h

/-- If the original affine morphism reduces to the identity, its ring map
reduces to the identity after the actual square-zero quotient. -/
theorem actualAffineDualNumberCoordinateMap_reduction
    (h : zero (A := A) ≫ f = zero) (a : A[ε]) :
    (actualAffineDualNumberCoordinateMap f hBase a).fst = a.fst := by
  have hR : Spec.preimage f ≫ CommRingCat.ofHom (fstHom A A A).toRingHom =
      CommRingCat.ofHom (fstHom A A A).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact h
  exact ConcreteCategory.congr_hom hR a

/-- Fixing the actual extended marked section is exactly fixing its
dual-number evaluation on the original affine algebra. -/
theorem actualAffineDualNumberCoordinateMap_fixes_mark
    (p : A →ₐ[K] K)
    (h : Spec.map (CommRingCat.ofHom (actualDualNumberCoefficientMap p).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom (actualDualNumberCoefficientMap p).toRingHom)) (a : A[ε]) :
    actualDualNumberCoefficientMap p (actualAffineDualNumberCoordinateMap f hBase a) =
      actualDualNumberCoefficientMap p a := by
  have hR : Spec.preimage f ≫ CommRingCat.ofHom (actualDualNumberCoefficientMap p).toRingHom =
      CommRingCat.ofHom (actualDualNumberCoefficientMap p).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact h
  exact ConcreteCategory.congr_hom hR a


/-- Fixed actual marks annihilate the affine first-order displacement on
every original coefficient. -/
theorem actualAffineDualNumberCoordinateMap_displacement_at_mark
    (p : A →ₐ[K] K)
    (h : Spec.map (CommRingCat.ofHom (actualDualNumberCoefficientMap p).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom (actualDualNumberCoefficientMap p).toRingHom)) (a : A) :
    p ((actualAffineDualNumberCoordinateMap f hBase (inl a)).snd) = 0 := by
  have hRead (x : A[ε]) : (actualDualNumberCoefficientMap p x).snd = p x.snd := by
    rw [actualDualNumberCoefficientMap, DualNumber.lift_apply_apply, snd_add, DualNumber.snd_mul]
    simp
  have hFix := actualAffineDualNumberCoordinateMap_fixes_mark f hBase p h (inl a)
  have h' := congrArg (fun x : K[ε] => x.snd) hFix
  rwa [hRead, hRead, snd_inl, map_zero] at h'

end WP.AlgebraicGeometry.MarkedCurves
