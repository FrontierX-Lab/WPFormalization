import Papers.WP.Proof.AlgebraicGeometry.ActualPencilLaurentBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilLaurentWeights

/-! The actual overlap of the two affine charts, with its two restriction maps,
in Laurent coordinates over the ground field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame

open Laurent

private theorem right_value {T : Type} [CommRing T] (u : Tˣ) (x y : T) (d n : ℕ)
    (h : x = u.val ^ d * y) :
    y * (↑(u⁻¹) : T) ^ n = x * (↑(u ^ (-(d : ℤ) - n)) : T) := by
  rw [h, sub_eq_add_neg, zpow_add, Units.val_mul, zpow_neg, zpow_neg, zpow_natCast,
    zpow_natCast, ← Units.val_pow_eq_pow_val u d, mul_comm _ y, mul_assoc,
    ← mul_assoc (↑(u ^ d) : T), Units.mul_inv, one_mul,
    ← inv_pow, Units.val_pow_eq_pow_val]

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    {C : Coordinates X} {m r : ℕ} (B : AffineFrame q C (weight m r) none)

local notation "U" => C.U
local notation "V" => C.V
local notation "W" => C.U ⊓ C.V
local notation "a" => affineGroundRestriction q (inf_le_left : W ≤ U)
local notation "b" => affineGroundRestriction q (inf_le_right : W ≤ V)

include B in
theorem restrictions :
    Function.Injective (left U V) ∧ Function.Injective (right U V) := by
  let _ : Algebra K Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
  let _ : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  obtain ⟨c, hc⟩ := B.basisU
  obtain ⟨d, hd⟩ := B.basisV
  refine ⟨restriction_injective c hc a ?_, restriction_injective d hd b ?_⟩
  · exact C.affineU.isLocalization_of_eq_basicOpen C.g (homOfLE inf_le_left) C.basicU.symm
  · exact C.affineV.isLocalization_of_eq_basicOpen C.f (homOfLE inf_le_right)
      ((inf_comm U V).trans C.basicV.symm)

include B in
/-- The two restriction maps identify with the positive and shifted negative
Laurent ranges. The unit corresponds to the degree-zero constant coefficient. -/
theorem laurent :
    letI : Algebra K Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
    ∃ w : Γ(X, W) ≃ₗ[K] Coeff m r K, w 1 = Finsupp.single (none, 0) 1 ∧
      (∀ z, z ∈ Plus m r K ↔ ∃ x, w (left U V x) = z) ∧
      (∀ z, z ∈ Minus m r K ↔ ∃ y, w (right U V y) = z) := by
  let _ : Algebra K Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
  let _ : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  obtain ⟨c, hc⟩ := B.basisU
  obtain ⟨d, hd⟩ := B.basisV
  let u : Γ(X, W)ˣ := ⟨left U V C.g, right U V C.f, C.reciprocal,
    (mul_comm _ _).trans C.reciprocal⟩
  obtain ⟨l, hl⟩ := laurent_basis c hc a u rfl
    (C.affineU.isLocalization_of_eq_basicOpen C.g (homOfLE inf_le_left) C.basicU.symm)
  refine ⟨l.repr, ?_, ?_, ?_⟩
  · have h : l (none, 0) = 1 := by rw [hl, B.unitU, map_one, zpow_zero, Units.val_one, one_mul]
    rw [← h, Basis.repr_self]
  · have h := range_of_basis c (l.repr.toLinearMap.comp (a).toLinearMap) (up m r) (by
      rintro ⟨i, n⟩
      change l.repr (a (c (i, n))) = Finsupp.single (i, (n : ℤ)) 1
      rw [hc, map_mul, map_pow, ← show l (i, (n : ℤ)) = a (B.x i) * a C.g ^ n by
        rw [hl, zpow_natCast, Units.val_pow_eq_pow_val]; rfl]
      exact Basis.repr_self _ _)
    intro z
    rw [Plus, ← h]
    rfl
  · have h := range_of_basis d (l.repr.toLinearMap.comp (b).toLinearMap) (down m r) (by
      rintro ⟨i, n⟩
      change l.repr (b (d (i, n))) = Finsupp.single (i, -(weight m r i : ℤ) - n) 1
      rw [hd, map_mul, map_pow,
        show b (B.y i) * b C.f ^ n = l (i, -(weight m r i : ℤ) - n) by
          rw [hl]
          exact right_value u _ _ _ _ (B.match_on i)]
      exact Basis.repr_self _ _)
    intro z
    rw [Minus, ← h]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame
