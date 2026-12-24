import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTrivialInertia

/-! The ring of elements bounded under every Galois embedding. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover



variable {F L : Type} [Field F] [Field L] [Algebra F L]

local notation "G" => L ≃ₐ[F] L

variable (F) (W : ValuationSubring L)

def boundedRing : Subring L where
  carrier := {x | ∀ σ : G, σ x ∈ W}
  zero_mem' σ := by rw [map_zero]; exact W.zero_mem
  one_mem' σ := by rw [map_one]; exact W.one_mem
  add_mem' {x y} hx hy σ := by rw [map_add]; exact W.add_mem _ _ (hx σ) (hy σ)
  mul_mem' {x y} hx hy σ := by rw [map_mul]; exact W.mul_mem _ _ (hx σ) (hy σ)
  neg_mem' {x} hx σ := by rw [map_neg]; exact W.neg_mem _ (hx σ)

variable {F}

theorem bounded_mem {x : L} (hx : x ∈ boundedRing F W) : x ∈ W := hx 1

theorem bounded_action {x : L} (hx : x ∈ boundedRing F W) (σ : G) :
    σ x ∈ boundedRing F W := fun τ => hx (τ * σ)

def residue_action (σ : G) : boundedRing F W →+* IsLocalRing.ResidueField W :=
  (IsLocalRing.residue W).comp
    ((σ.toRingEquiv.toRingHom.comp (boundedRing F W).subtype).codRestrict W
      (fun x => x.property σ))

theorem same_residue (σ τ : G) (x : boundedRing F W) :
    residue_action W σ x = residue_action W τ x ↔ W.valuation (σ x.val - τ x.val) < 1 := by
  let a : W := ⟨σ x.val, x.property σ⟩
  let b : W := ⟨τ x.val, x.property τ⟩
  change (IsLocalRing.residue W) a = (IsLocalRing.residue W) b ↔ _
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff]
  rfl

theorem natural_unit [CharZero (IsLocalRing.ResidueField W)] (n : ℕ) (hn : n ≠ 0) :
    W.valuation (n : L) = 1 := by
  have h : IsUnit (n : W) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact Nat.cast_ne_zero.mpr hn
  simpa using (W.valuation_eq_one_iff _).mp h

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
