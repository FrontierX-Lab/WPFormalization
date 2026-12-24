import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-! The positive line of the fixed absolute projective plane and its two
specified complementary sections. -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.ProjectiveConicO1 WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.GlobalConormal

variable (K : Type) [CommRing K]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev grade := MvPolynomial.homogeneousSubmodule (Fin 3) K

/-- The fixed plane is the actual projective spectrum of the homogeneous polynomial ring. -/
abbrev absoluteLogarithmicPlane := Proj (grade K)

/-- The three actual degree-one projective coordinate charts cover the plane. -/
theorem absoluteLogarithmicPlane_cover :
    (⨆ i : Fin 3, coordinateOpen (grade K) MvPolynomial.X i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn a ha
  change a.IsHomogeneous n at ha
  classical
  rw [← Set.image_univ]
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hd : ∑ i, m i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact ha (MvPolynomial.mem_support_iff.mp hm)
  by_contra h
  push Not at h
  have hm0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
  simp only [hm0, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at hd
  omega

/-- The positive line on the actual absolute projective plane. -/
abbrev absoluteLogarithmicPlanePositive : (absoluteLogarithmicPlane K).Modules :=
  positiveSheaf (grade K) MvPolynomial.X (MvPolynomial.isHomogeneous_X K)

theorem absoluteLogarithmicPlanePositive_locallyFree :
    (absoluteLogarithmicPlanePositive K).IsLocallyFree :=
  positiveSheaf_locallyFree (grade K) MvPolynomial.X _ (absoluteLogarithmicPlane_cover K)

/-- The actual homogeneous coordinates as global unit-to-positive-line arrows. -/
def absoluteLogarithmicPlaneCoordinate (i : Fin 3) :
    SheafOfModules.unit (absoluteLogarithmicPlane K).ringCatSheaf ⟶
      absoluteLogarithmicPlanePositive K :=
  globalHomEquiv (absoluteLogarithmicPlane K) _ _
    ((unitSectionEquiv (absoluteLogarithmicPlane K) (absoluteLogarithmicPlanePositive K) ⊤).symm
      (homogeneousSection (grade K) MvPolynomial.X (MvPolynomial.isHomogeneous_X K) i))

/-- The genuine two sections whose common zero is the fixed pencil point. -/
def absoluteLogarithmicPlaneComplementarySection (b : Bool) :
    SheafOfModules.unit (absoluteLogarithmicPlane K).ringCatSheaf ⟶
      absoluteLogarithmicPlanePositive K :=
  let s := homogeneousSection (grade K) MvPolynomial.X (MvPolynomial.isHomogeneous_X K)
  let v := if b then s 0 - s 2 else -s 1
  globalHomEquiv (absoluteLogarithmicPlane K) _ _
    ((unitSectionEquiv (absoluteLogarithmicPlane K) (absoluteLogarithmicPlanePositive K) ⊤).symm v)

end WP.Geometry.GlobalConormal
