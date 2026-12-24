import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFundamentalPairing
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPrimitiveColumn

/-! Reduction of weighted fourth and sixth degree coordinates to the punctured plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

theorem normalize_short (V : Type) [CommRing V] [IsDomain V] [ValuationRing V]
    {L : Type} [Field L] [Algebra V L] [IsFractionRing V L] [IsAlgClosed L]
    (A B : L) (h : A ≠ 0 ∨ B ≠ 0) :
    ∃ (u : Lˣ) (a b : V), (a = 1 ∨ b = 1) ∧
      (u : L) ^ 4 * A = algebraMap V L a ∧ (u : L) ^ 6 * B = algebraMap V L b := by
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq A (show 0 < 4 by decide)
  obtain ⟨y,rfl⟩ := IsAlgClosed.exists_pow_nat_eq B (show 0 < 6 by decide)
  let c : Bool → L := fun i => if i then y else x
  have hn : ∃ i, c i ≠ 0 := by
    rcases h with h|h
    · exact ⟨false, fun hx => h (by rw [show x = 0 from hx]; simp)⟩
    · exact ⟨true, fun hy => h (by rw [show y = 0 from hy]; simp)⟩
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j,t,hj,ht,he⟩ := actualValuationColumn_normalize V c i hi
  let u : Lˣ := (Units.mk0 (c j) hj)⁻¹
  have eq (k) : (u : L) * c k = algebraMap V L (t k) := by
    rw [← he k, mul_left_comm]
    change _ * ((c j)⁻¹ * c j) = _
    rw [inv_mul_cancel₀ hj, mul_one]
  refine ⟨u, t false ^ 4, t true ^ 6, ?_, ?_, ?_⟩
  · cases j
    · exact Or.inl (by rw [ht, one_pow])
    · exact Or.inr (by rw [ht, one_pow])
  · rw [← mul_pow, map_pow, ← eq false]
    rfl
  · rw [← mul_pow, map_pow, ← eq true]
    rfl


end WP.AlgebraicGeometry.MarkedCurves.StableReal
