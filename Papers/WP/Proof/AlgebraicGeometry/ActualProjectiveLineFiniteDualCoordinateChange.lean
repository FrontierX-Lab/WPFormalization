import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineLaurentCotangent

/-! On an actual source chart over the original Laurent overlap, the
two choices of line differential give the cotangent transition on
the genuine finite-dual comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra LaurentPolynomial KaehlerDifferential
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry

section FramedModule

variable {C L M : Type} [CommRing C]
  [AddCommGroup L] [Module C L] [AddCommGroup M] [Module C M]

/-- A frame map into a framed line is determined by a genuine section
whose coefficient in the domain frame is regular. -/
theorem actualFramedLineMap_eq_of_regularCoefficient
    (F : C ≃ₗ[C] L) (G : C ≃ₗ[C] M) (a : C) (ha : IsRegular a)
    (f g : L →ₗ[C] M) (h : f (F a) = g (F a)) : f = g := by
  have hFrame (s : C) : F s = s • F 1 := by
    rw [← F.map_smul, smul_eq_mul, mul_one]
  rw [hFrame, map_smul, map_smul] at h
  have hOne : f (F 1) = g (F 1) := by
    apply G.symm.injective
    apply ha.left
    simpa only [map_smul, smul_eq_mul] using congrArg G.symm h
  apply LinearMap.ext
  intro x
  obtain ⟨s, rfl⟩ := F.surjective x
  rw [hFrame, map_smul, map_smul, hOne]

end FramedModule

variable (K C : Type) [Field K] [CommRing C]
  [Algebra K C] [Algebra (LaurentPolynomial K) C] [IsScalarTower K (LaurentPolynomial K) C]

private abbrev lineCoordinate (d : ℤ) := algebraMap (LaurentPolynomial K) C (T d)

/-- On any genuine affine source over the Laurent overlap, the original
two coordinate functions have the same inverse-coordinate relation
on actual Kähler differentials. -/
theorem actualProjectiveLineLaurentSourceCotangent_inverse :
    D K C (lineCoordinate K C (-1)) =
      -(lineCoordinate K C (-2) • D K C (lineCoordinate K C 1)) := by
  let j := KaehlerDifferential.map K K (LaurentPolynomial K) C
  have h := congrArg j (actualProjectiveLineLaurentCotangent_inverse K)
  have hD (d : ℤ) : j (D K (LaurentPolynomial K) (T d)) =
      D K C (lineCoordinate K C d) :=
    KaehlerDifferential.map_D K K (LaurentPolynomial K) C (T d)
  rw [map_neg, map_smul, hD, hD] at h
  simpa only [algebraMap_smul] using h

variable {K C}
  {L M : Type} [AddCommGroup L] [Module C L] [AddCommGroup M] [Module C M]

set_option maxRecDepth 2500 in
/-- The two actual finite-dual comparisons on the common source
differ by the exact line cotangent transition when both take their
corresponding original line differential to the genuine negative trace. -/
theorem actualProjectiveLineFiniteDualComparison_coordinateChange
    (μ : Ω[C⁄K] →ₗ[C] L) (F : C ≃ₗ[C] M) (trace : M)
    (hReg : IsRegular (F.symm (-trace))) (p q : L ≃ₗ[C] M)
    (hp : p (μ (D K C (lineCoordinate K C 1))) = -trace)
    (hq : q (μ (D K C (lineCoordinate K C (-1)))) = -trace) :
    p.toLinearMap = -(lineCoordinate K C (-2)) • q.toLinearMap := by
  let G := F.trans q.symm
  let z := F.symm (-trace)
  apply actualFramedLineMap_eq_of_regularCoefficient G F z hReg
  have hG : G z = μ (D K C (lineCoordinate K C (-1))) := by
    apply q.injective
    change q (q.symm (F (F.symm (-trace)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hq]
  rw [hG]
  change p (μ (D K C (lineCoordinate K C (-1)))) =
    -(lineCoordinate K C (-2)) • q (μ (D K C (lineCoordinate K C (-1))))
  rw [hq, actualProjectiveLineLaurentSourceCotangent_inverse, map_neg, map_smul,
    map_neg, map_smul, hp, neg_smul]

end WP.AlgebraicGeometry
