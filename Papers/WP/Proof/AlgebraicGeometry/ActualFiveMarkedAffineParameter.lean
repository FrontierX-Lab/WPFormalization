import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedStableTwoConic

/-! The affine two-parameter family at a three-component rational curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FiveChart

variable (K : Type) [Field K]

abbrev Plane := MvPolynomial (Fin 2) K

def delta : Plane K := (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) *
    (MvPolynomial.X 0 * MvPolynomial.X 1 - 1)

abbrev Ring := Localization.Away (delta K)

abbrev Parameter := Spec (CommRingCat.of (Ring K))

def coord (i : Fin 2) : Ring K := algebraMap (Plane K) (Ring K) (MvPolynomial.X i)

def polynomial (i : Fin 2) : Polynomial K →+* Ring K := (Polynomial.aeval (coord K i)).toRingHom

theorem coefficient (i : Fin 2) :
    RelativeP1.coefficientMap K (Ring K) (polynomial K i) = algebraMap K (Ring K) :=
  RingHom.ext (fun r => (Polynomial.aeval (coord K i) : Polynomial K →ₐ[K] Ring K).commutes r)

theorem parameter_eq (i : Fin 2) :
    BaseChange.scalarValue K (Ring K) (polynomial K i) = coord K i :=
  Polynomial.aeval_X _

theorem units : IsUnit (coord K 0 - 1) ∧ IsUnit (coord K 1 - 1) ∧
    IsUnit (coord K 0 * coord K 1 - 1) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Ring K) (delta K)
  simp only [delta, map_mul, map_sub, map_one, IsUnit.mul_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def family : StableMarkedCurveFamily (Parameter K) 0 5 :=
  ConicContraction.stable K (Ring K) (polynomial K 0) (polynomial K 1)
    ((coefficient K 1).trans (coefficient K 0).symm)
    (by rw [parameter_eq]; exact (units K).1)
    (by rw [parameter_eq]; exact (units K).2.1)
    (by rw [parameter_eq, parameter_eq]; exact (units K).2.2)

def inclusion : Parameter K ⟶ Spec (CommRingCat.of (Plane K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Plane K) (Ring K)))

instance inclusion_open : IsOpenImmersion (inclusion K) :=
  IsOpenImmersion.of_isLocalization (delta K)

def ground : Parameter K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (Ring K)))

theorem smooth : SmoothOfRelativeDimension 2 (ground K) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap K (Plane K)))
  have hg : SmoothOfRelativeDimension 2 g := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)).mpr
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 2).mpr inferInstance)
  have he : ground K = inclusion K ≫ g := by
    rw [ground, inclusion, show g = _ from rfl, ← Spec.map_comp]
    congr 1
  rw [he]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 2) (inclusion K ≫ g))

def model : StableMarkedFamilyOver (Spec (CommRingCat.of K)) 0 5 where
  base := Parameter K
  noetherian := by
    have := smooth K
    have : Smooth (ground K) := SmoothOfRelativeDimension.smooth 2 _
    exact LocallyOfFiniteType.isLocallyNoetherian (ground K)
  ground := ground K
  family := family K

end WP.AlgebraicGeometry.MarkedCurves.FiveChart
