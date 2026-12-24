import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCechBases

/-! The restriction maps of the actual two charts in Laurent coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Module
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R)

private abbrev W := OverlapLaurentRing R A B
private abbrev x := AdjoinRoot.root (overlapLaurentPolynomial R A B)
private abbrev t (n : ℤ) := algebraMap (LaurentPolynomial R) (W R A B) (LaurentPolynomial.T n)

def affineMonicRestriction : AffineOverYRing R A B →ₐ[R] W R A B where
  toRingHom := (cechOverlapLaurentEquiv R A B).toRingHom.comp
    ((affineIntoMarkOverlap R A B).comp (affineOverYEquiv R A B).symm.toRingHom)
  commutes' r := by
    change cechOverlapLaurentEquiv R A B (affineIntoMarkOverlap R A B
      ((affineOverYEquiv R A B).symm (algebraMap R (AffineOverYRing R A B) r))) = _
    rw [← affineOverYEquiv_ground R A B r, RingEquiv.symm_apply_apply,
      cechOverlapLaurentEquiv_ground]

def markedMonicRestriction : yChartAlgebra A B →ₐ[R] W R A B where
  toRingHom := (cechOverlapLaurentEquiv R A B).toRingHom.comp
    ((markIntoAffineOverlap R A B).comp (yChartEquiv R A B).symm.toRingHom)
  commutes' r := by
    change cechOverlapLaurentEquiv R A B (markIntoAffineOverlap R A B
      ((yChartEquiv R A B).symm (algebraMap R (yChartAlgebra A B) r))) = _
    rw [← yChartEquiv_ground R A B r, RingEquiv.symm_apply_apply, markAffineOverlap_ground,
      cechOverlapLaurentEquiv_ground]

private theorem affineMonicRestriction_x :
    affineMonicRestriction R A B (AdjoinRoot.root (affineOverYPolynomial R A B)) = x R A B := by
  change cechOverlapLaurentEquiv R A B (affineIntoMarkOverlap R A B
    ((affineOverYEquiv R A B).symm (AdjoinRoot.root (affineOverYPolynomial R A B)))) = _
  have h : affineOverYEquiv R A B (chartCoordinate R A B 2 0) = AdjoinRoot.root
    (affineOverYPolynomial R A B) :=
    affineOverYEquiv_coordinate R A B 0
  rw [← h, RingEquiv.symm_apply_apply, cechOverlapLaurentEquiv_affine_x]

private theorem affineMonicRestriction_y :
    affineMonicRestriction R A B (AdjoinRoot.of (affineOverYPolynomial R A B) (Polynomial.X :
      Polynomial R)) =
      t R A B 1 := by
  change cechOverlapLaurentEquiv R A B (affineIntoMarkOverlap R A B
    ((affineOverYEquiv R A B).symm (AdjoinRoot.of (affineOverYPolynomial R A B) (Polynomial.X :
      Polynomial R)))) = _
  have h : affineOverYEquiv R A B (chartCoordinate R A B 2 1) =
      AdjoinRoot.of (affineOverYPolynomial R A B) (Polynomial.X : Polynomial R) :=
    affineOverYEquiv_coordinate R A B 1
  rw [← h, RingEquiv.symm_apply_apply, cechOverlapLaurentEquiv_affine_y]

private theorem markedMonicRestriction_x :
    markedMonicRestriction R A B (AdjoinRoot.root (yChartPolynomial A B)) = t R A B (-1) * x R
      A B := by
  change cechOverlapLaurentEquiv R A B (markIntoAffineOverlap R A B
    ((yChartEquiv R A B).symm (AdjoinRoot.root (yChartPolynomial A B)))) = _
  have h : yChartEquiv R A B (chartCoordinate R A B 1 0) = AdjoinRoot.root (yChartPolynomial A B) :=
    yChartEquiv_evaluate_coordinate R A B 0
  rw [← h, RingEquiv.symm_apply_apply, cechOverlapLaurentEquiv_marked_x]

private theorem markedMonicRestriction_z :
    markedMonicRestriction R A B (AdjoinRoot.of (yChartPolynomial A B) (Polynomial.X :
      Polynomial R)) = t R A B (-1) := by
  change cechOverlapLaurentEquiv R A B (markIntoAffineOverlap R A B
    ((yChartEquiv R A B).symm (AdjoinRoot.of (yChartPolynomial A B) (Polynomial.X : Polynomial
      R)))) = _
  have h : yChartEquiv R A B (chartCoordinate R A B 1 2) =
      AdjoinRoot.of (yChartPolynomial A B) (Polynomial.X : Polynomial R) :=
        yChartEquiv_evaluate_coordinate R A B 2
  rw [← h, RingEquiv.symm_apply_apply, cechOverlapLaurentEquiv_marked_z]

private theorem laurentCoordinate_pow (a : ℤ) (n : ℕ) : t R A B a ^ n = t R A B (a * n) := by
  induction n with
  | zero => simp [t, LaurentPolynomial.T_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← map_mul, ← LaurentPolynomial.T_add]
    exact congrArg (t R A B) (by simp only [Int.natCast_succ, mul_add, mul_one])

variable [Nontrivial R]

private theorem affineMonicRestriction_basis (i : Fin 3) (j : ℕ) :
    affineMonicRestriction R A B (affineOverYMonomialBasis R A B (i,j)) =
      overlapLaurentMonomialBasis R A B (i,j) := by
  rw [affineOverYMonomialBasis_apply, map_mul, map_pow, map_pow, affineMonicRestriction_y,
    affineMonicRestriction_x, laurentCoordinate_pow, one_mul, overlapLaurentMonomialBasis_apply]

private theorem markedMonicRestriction_basis (i : Fin 3) (j : ℕ) :
    markedMonicRestriction R A B (markedMonomialBasis R A B (i,j)) =
      overlapLaurentMonomialBasis R A B (i, -((i.val : ℕ) : ℤ) - j) := by
  rw [markedMonomialBasis_apply, map_mul, map_pow, map_pow, markedMonicRestriction_z,
    markedMonicRestriction_x,
    mul_pow, laurentCoordinate_pow, laurentCoordinate_pow, ← mul_assoc, ← map_mul, ←
      LaurentPolynomial.T_add,
    overlapLaurentMonomialBasis_apply]
  rw [show (-1 : ℤ) * (j : ℤ) + (-1 : ℤ) * (i.val : ℤ) = -((i.val : ℕ) : ℤ) - j by omega]

private def affineIndex (p : Fin 3 × ℕ) : CechLaurentIndex := (p.1, p.2)
private def markedIndex (p : Fin 3 × ℕ) : CechLaurentIndex := (p.1, -((p.1.val : ℕ) : ℤ) - p.2)

private theorem affineIndex_range : Set.range affineIndex = affineCechWeights := by
  ext p
  rcases p with ⟨i, j⟩
  constructor
  · rintro ⟨⟨k, n⟩, h⟩
    rw [← h]
    exact Int.natCast_nonneg n
  · intro hp
    exact ⟨(i, j.toNat), Prod.ext rfl (Int.toNat_of_nonneg hp)⟩

private theorem markedIndex_range : Set.range markedIndex = markedCechWeights := by
  ext p
  rcases p with ⟨i, j⟩
  constructor
  · rintro ⟨⟨k, n⟩, h⟩
    rw [← h]
    change -((k.val : ℕ) : ℤ) - n ≤ -((k.val : ℕ) : ℤ)
    omega
  · intro hp
    change j ≤ -((i.val : ℕ) : ℤ) at hp
    refine ⟨(i, (-((i.val : ℕ) : ℤ) - j).toNat), Prod.ext rfl ?_⟩
    change -((i.val : ℕ) : ℤ) - ((-((i.val : ℕ) : ℤ) - j).toNat : ℤ) = j
    rw [Int.toNat_of_nonneg (by omega)]
    ring

omit [Nontrivial R] in
private theorem range_of_basis_coordinates {M : Type*} [AddCommMonoid M] [Module R M]
    (b : Basis (Fin 3 × ℕ) R M) (f : M →ₗ[R] CechLaurentCoefficients R) (k : Fin 3 × ℕ →
      CechLaurentIndex)
    (hk : ∀ j, f (b j) = Finsupp.single (k j) 1) :
    f.range = Finsupp.supported R R (Set.range k) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Finsupp.supported_eq_span_single]
  have h : (f : M → CechLaurentCoefficients R) ∘ (b : Fin 3 × ℕ → M) =
      (fun i => Finsupp.single i (1 : R)) ∘ k := funext hk
  rw [← Set.range_comp, ← Set.range_comp, h]

def affineCechCoefficients : AffineOverYRing R A B →ₗ[R] CechLaurentCoefficients R :=
  (overlapLaurentMonomialBasis R A B).repr.toLinearMap.comp (affineMonicRestriction R A
    B).toLinearMap

def markedCechCoefficients : yChartAlgebra A B →ₗ[R] CechLaurentCoefficients R :=
  (overlapLaurentMonomialBasis R A B).repr.toLinearMap.comp (markedMonicRestriction R A
    B).toLinearMap

theorem affineCechCoefficients_range : (affineCechCoefficients R A B).range =
  affineCechSubmodule R := by
  change _ = Finsupp.supported R R affineCechWeights
  rw [← affineIndex_range]
  apply range_of_basis_coordinates R (affineOverYMonomialBasis R A B)
  rintro ⟨i,j⟩
  change (overlapLaurentMonomialBasis R A B).repr
    (affineMonicRestriction R A B (affineOverYMonomialBasis R A B (i,j))) = _
  rw [affineMonicRestriction_basis]
  exact Basis.repr_self _ _

theorem markedCechCoefficients_range : (markedCechCoefficients R A B).range =
  markedCechSubmodule R := by
  change _ = Finsupp.supported R R markedCechWeights
  rw [← markedIndex_range]
  apply range_of_basis_coordinates R (markedMonomialBasis R A B)
  rintro ⟨i,j⟩
  change (overlapLaurentMonomialBasis R A B).repr
    (markedMonicRestriction R A B (markedMonomialBasis R A B (i,j))) = _
  rw [markedMonicRestriction_basis]
  exact Basis.repr_self _ _

/-- The ordered Čech difference of the two actual affine chart restrictions. -/
def shortCubicCechDifference : AffineOverYRing R A B × yChartAlgebra A B →ₗ[R]
  CechLaurentCoefficients R :=
  (affineCechCoefficients R A B).coprod (-markedCechCoefficients R A B)

theorem shortCubicCechDifference_range : (shortCubicCechDifference R A B).range =
    affineCechSubmodule R ⊔ markedCechSubmodule R := by
  rw [shortCubicCechDifference, LinearMap.range_coprod, LinearMap.range_neg,
    affineCechCoefficients_range, markedCechCoefficients_range]

/-- The actual chart difference has cokernel generated by the Laurent coefficient of `X²/Y`. -/
def shortCubicCechCokernelEquiv :
    (CechLaurentCoefficients R ⧸ (shortCubicCechDifference R A B).range) ≃ₗ[R] R :=
  (Submodule.quotEquivOfEq _ _ (shortCubicCechDifference_range R A B)).trans
    (cechLaurentQuotientEquiv R)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
