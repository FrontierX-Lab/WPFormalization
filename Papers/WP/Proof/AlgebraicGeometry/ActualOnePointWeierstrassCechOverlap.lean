import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineOverY
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedAffineOverlap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.BaseChange

/-! The actual overlap of the two short-cubic charts as a monic Laurent algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra HomogeneousLocalization
open scoped TensorProduct WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R)

private abbrev P := Polynomial R
private abbrev L := LaurentPolynomial R
private abbrev C := AffineOverYRing R A B
private abbrev T := L R ⊗[P R] C R A B
private abbrev F := chartRing R A B 2
private abbrev W := markAffineOverlapRing R A B

/-- Inverting `Y` in the finite chart extends the cubic coefficients to Laurent polynomials. -/
def overlapLaurentPolynomial := (affineOverYPolynomial R A B).map (algebraMap (P R) (L R))

abbrev OverlapLaurentRing := AdjoinRoot (overlapLaurentPolynomial R A B)

private abbrev coeffEquiv : L R ⊗[P R] P R ≃ₐ[L R] L R :=
  Algebra.TensorProduct.rid (P R) (L R) (L R)

private def overlapTensorPolynomial := (affineOverYPolynomial R A B).map
  (Algebra.TensorProduct.includeRight (R := P R) (A := L R)).toRingHom

private theorem overlapTensorPolynomial_map :
    (overlapTensorPolynomial R A B).map (coeffEquiv R).toRingHom =
      overlapLaurentPolynomial R A B := by
  unfold overlapTensorPolynomial overlapLaurentPolynomial
  rw [Polynomial.map_map]
  apply congrArg (fun f => (affineOverYPolynomial R A B).map f)
  apply RingHom.ext
  intro t
  change coeffEquiv R ((1 : L R) ⊗ₜ[P R] t) = algebraMap (P R) (L R) t
  rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]

private theorem overlapTensorPolynomial_associated :
    Associated ((overlapTensorPolynomial R A B).map (coeffEquiv R).toRingHom)
      (overlapLaurentPolynomial R A B) :=
  Associated.of_eq (overlapTensorPolynomial_map R A B)

set_option maxHeartbeats 1200000 in
-- The two presentations carry the actual iterated coefficient algebras.
private def tensorToOverlapLaurent : T R A B ≃ₐ[L R] OverlapLaurentRing R A B :=
  (AdjoinRoot.tensorAlgEquiv (R := P R) (T := L R) (affineOverYPolynomial R A B)
    (overlapTensorPolynomial R A B) rfl).trans
      (AdjoinRoot.mapAlgEquiv (coeffEquiv R) (overlapTensorPolynomial R A B)
        (overlapLaurentPolynomial R A B) (overlapTensorPolynomial_associated R A B))

private abbrev originalY := chartCoordinate R A B 2 1
private abbrev monicY := AdjoinRoot.of (affineOverYPolynomial R A B) (Polynomial.X : P R)

private local instance : Algebra (F R A B) (W R A B) := (affineIntoMarkOverlap R A B).toAlgebra

private local instance : IsLocalization.Away (originalY R A B) (W R A B) := by
  have h := Away.isLocalization_mul
    (variableClass_degree_one R A B 2) (variableClass_degree_one R A B 1)
    (x := markAffineOverlapElement R A B) (mul_comm _ _) Nat.one_ne_zero
  unfold originalY chartCoordinate
  simpa only [Away.isLocalizationElem, pow_one] using h

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private local instance : IsLocalization.Away (monicY R A B) (T R A B) := by
  have h := IsLocalization.tensorRight (R := P R) (S := C R A B) (A := L R)
    (Submonoid.powers (Polynomial.X : P R))
  simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers,
    AdjoinRoot.algebraMap_eq] using h

private theorem originalY_toMonic : affineOverYEquiv R A B (originalY R A B) = monicY R A B :=
  affineOverYEquiv_coordinate R A B 1

private theorem overlapLocalizationPowers :
    (Submonoid.powers (originalY R A B)).map (affineOverYEquiv R A B).toMonoidHom =
      Submonoid.powers (monicY R A B) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (originalY_toMonic R A B)

/-- The genuine `Y/Z` overlap is the original monic cubic after inverting `Y`. -/
def cechOverlapLaurentEquiv : W R A B ≃+* OverlapLaurentRing R A B :=
  (IsLocalization.ringEquivOfRingEquiv (W R A B) (T R A B) (affineOverYEquiv R A B)
    (overlapLocalizationPowers R A B)).trans (tensorToOverlapLaurent R A B).toRingEquiv

private theorem tensorToOverlapLaurent_root :
    tensorToOverlapLaurent R A B
      ((1 : L R) ⊗ₜ[P R] AdjoinRoot.root (affineOverYPolynomial R A B)) =
      AdjoinRoot.root (overlapLaurentPolynomial R A B) := by
  simp only [tensorToOverlapLaurent, AlgEquiv.trans_apply,
    AdjoinRoot.tensorAlgEquiv_root, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

private theorem tensorToOverlapLaurent_base (t : P R) :
    tensorToOverlapLaurent R A B
      ((1 : L R) ⊗ₜ[P R] AdjoinRoot.of (affineOverYPolynomial R A B) t) =
      AdjoinRoot.of (overlapLaurentPolynomial R A B) (algebraMap (P R) (L R) t) := by
  simp only [tensorToOverlapLaurent, AlgEquiv.trans_apply,
    AdjoinRoot.tensorAlgEquiv_of, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_of]
  apply congrArg (AdjoinRoot.of (overlapLaurentPolynomial R A B))
  change Algebra.TensorProduct.rid (P R) (L R) (L R)
    ((1 : L R) ⊗ₜ[P R] t) = algebraMap (P R) (L R) t
  rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]

theorem cechOverlapLaurentEquiv_affine_x :
    cechOverlapLaurentEquiv R A B (affineIntoMarkOverlap R A B (chartCoordinate R A B 2 0)) =
      AdjoinRoot.root (overlapLaurentPolynomial R A B) := by
  change tensorToOverlapLaurent R A B
    (IsLocalization.ringEquivOfRingEquiv (W R A B) (T R A B) (affineOverYEquiv R A B)
      (overlapLocalizationPowers R A B)
      (algebraMap (F R A B) (W R A B) (chartCoordinate R A B 2 0))) = _
  rw [IsLocalization.ringEquivOfRingEquiv_eq, affineOverYEquiv_coordinate]
  exact tensorToOverlapLaurent_root R A B

theorem cechOverlapLaurentEquiv_affine_y :
    cechOverlapLaurentEquiv R A B (affineIntoMarkOverlap R A B (chartCoordinate R A B 2 1)) =
      algebraMap (L R) (OverlapLaurentRing R A B) (LaurentPolynomial.T 1) := by
  change tensorToOverlapLaurent R A B
    (IsLocalization.ringEquivOfRingEquiv (W R A B) (T R A B) (affineOverYEquiv R A B)
      (overlapLocalizationPowers R A B)
      (algebraMap (F R A B) (W R A B) (chartCoordinate R A B 2 1))) = _
  rw [IsLocalization.ringEquivOfRingEquiv_eq, originalY_toMonic]
  change tensorToOverlapLaurent R A B ((1 : L R) ⊗ₜ[P R] monicY R A B) = _
  have h := tensorToOverlapLaurent_base R A B (Polynomial.X : P R)
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X] at h
  exact h

theorem cechOverlapLaurentEquiv_ground (r : R) :
    cechOverlapLaurentEquiv R A B (affineIntoMarkOverlap R A B (chartGround R A B 2 r)) =
      algebraMap R (OverlapLaurentRing R A B) r := by
  change tensorToOverlapLaurent R A B
    (IsLocalization.ringEquivOfRingEquiv (W R A B) (T R A B) (affineOverYEquiv R A B)
      (overlapLocalizationPowers R A B)
      (algebraMap (F R A B) (W R A B) (chartGround R A B 2 r))) = _
  rw [IsLocalization.ringEquivOfRingEquiv_eq, affineOverYEquiv_ground]
  change tensorToOverlapLaurent R A B ((1 : L R) ⊗ₜ[P R]
    AdjoinRoot.of (affineOverYPolynomial R A B) (Polynomial.C r)) = _
  have h := tensorToOverlapLaurent_base R A B (Polynomial.C r)
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C] at h
  exact h

theorem markAffineOverlap_ground (r : R) :
    markIntoAffineOverlap R A B (chartGround R A B 1 r) =
      affineIntoMarkOverlap R A B (chartGround R A B 2 r) := by
  unfold chartGround markIntoAffineOverlap affineIntoMarkOverlap
  simp only [RingHom.comp_apply, awayMap_fromZeroRingHom]

private abbrev markX := markIntoAffineOverlap R A B (chartCoordinate R A B 1 0)
private abbrev markZ := markIntoAffineOverlap R A B (chartCoordinate R A B 1 2)
private abbrev affineX := affineIntoMarkOverlap R A B (chartCoordinate R A B 2 0)
private abbrev affineY := affineIntoMarkOverlap R A B (originalY R A B)

private theorem overlap_y_z : affineY R A B * markZ R A B = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [affineY, originalY, markZ, affineIntoMarkOverlap, markIntoAffineOverlap,
    chartCoordinate, val_mul, val_one, awayMap_mk, Away.val_mk, Localization.mk_mul, pow_one]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one, markAffineOverlapElement]
  ring

private theorem overlap_y_marked_x : affineY R A B * markX R A B = affineX R A B := by
  apply HomogeneousLocalization.val_injective
  simp only [affineY, originalY, markX, affineX, affineIntoMarkOverlap, markIntoAffineOverlap,
    chartCoordinate, val_mul, awayMap_mk, Away.val_mk, Localization.mk_mul, pow_one]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, markAffineOverlapElement]
  ring

private abbrev t (n : ℤ) := algebraMap (L R) (OverlapLaurentRing R A B) (LaurentPolynomial.T n)

private theorem inverse_laurent_coordinate : t R A B 1 * t R A B (-1) = 1 := by
  rw [← map_mul, ← LaurentPolynomial.T_add, show (1 : ℤ) + (-1) = 0 by decide,
    LaurentPolynomial.T_zero, map_one]

theorem cechOverlapLaurentEquiv_marked_z :
    cechOverlapLaurentEquiv R A B (markZ R A B) = t R A B (-1) := by
  have h := congrArg (cechOverlapLaurentEquiv R A B) (overlap_y_z R A B)
  rw [map_mul, map_one, cechOverlapLaurentEquiv_affine_y] at h
  calc
    _ = (t R A B 1 * t R A B (-1)) * cechOverlapLaurentEquiv R A B (markZ R A B) := by
      rw [inverse_laurent_coordinate, one_mul]
    _ = _ := by rw [mul_assoc, mul_left_comm (t R A B 1) (t R A B (-1)), h, mul_one]

theorem cechOverlapLaurentEquiv_marked_x :
    cechOverlapLaurentEquiv R A B (markX R A B) =
      t R A B (-1) * AdjoinRoot.root (overlapLaurentPolynomial R A B) := by
  have h := congrArg (cechOverlapLaurentEquiv R A B) (overlap_y_marked_x R A B)
  rw [map_mul, cechOverlapLaurentEquiv_affine_y, cechOverlapLaurentEquiv_affine_x] at h
  calc
    _ = (t R A B 1 * t R A B (-1)) * cechOverlapLaurentEquiv R A B (markX R A B) := by
      rw [inverse_laurent_coordinate, one_mul]
    _ = _ := by rw [mul_assoc, mul_left_comm (t R A B 1) (t R A B (-1)), h]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
