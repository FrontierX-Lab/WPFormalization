import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Quotient
import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionQuotientPowers

/-! Each actual target-stalk reduction is invariant under completing the coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R B : Type*} [CommRing R] [CommRing B] [IsLocalRing R] [IsLocalRing B]
  [IsNoetherianRing R] [Algebra R B] [IsLocalHom (algebraMap R B)]

local notation "Rc" => AdicCompletion (maximalIdeal R) R

omit [IsNoetherianRing R] in
private theorem originalBasePow_maps_into_target (n : ℕ) :
    maximalIdeal R ^ n ≤ (maximalIdeal B ^ n).comap (algebraMap R B) := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono (map_maximalIdeal_le (algebraMap R B)) n

private theorem completeBaseChangeLevel_bijective (n : ℕ) : Function.Bijective
    (Algebra.TensorProduct.includeRight (R := R) (A := Rc) (B := B ⧸ maximalIdeal B ^ n)) := by
  let Q := B ⧸ maximalIdeal B ^ n
  let left : Rc →ₐ[R] Rc ⊗[R] Q := Algebra.TensorProduct.includeLeft
  let right : Q →ₐ[R] Rc ⊗[R] Q := Algebra.TensorProduct.includeRight
  let red : Rc →ₐ[R] Q := (Ideal.quotientMapₐ (maximalIdeal B ^ n) (Algebra.ofId R B)
    (originalBasePow_maps_into_target n)).comp (AdicCompletion.evalₐ (maximalIdeal R) n)
  let lft : Rc ⊗[R] Q →ₐ[R] Q := Algebra.TensorProduct.lift red (AlgHom.id R Q) (fun _ _ => Commute.all _ _)
  refine ⟨?_, ?_⟩
  · have h : Function.LeftInverse lft right := fun q => by
      change Algebra.TensorProduct.lift red (AlgHom.id R Q) _ (1 ⊗ₜ[R] q) = q
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    exact h.injective
  · have hkill : (maximalIdeal Rc ^ n).map left.toRingHom ≤ ⊥ := by
      rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, Ideal.map_map]
      change (maximalIdeal R ^ n).map (Algebra.TensorProduct.includeLeftRingHom.comp (algebraMap R Rc)) ≤ ⊥
      rw [Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change right (algebraMap R Q r) = 0
      have hz : Ideal.Quotient.mk (maximalIdeal B ^ n) (algebraMap R B r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (originalBasePow_maps_into_target (R := R) (B := B) n hr)
      rw [IsScalarTower.algebraMap_apply R B Q, Ideal.Quotient.algebraMap_eq, hz, _root_.map_zero]
    have hrepr (a : Rc) : ∃ r : R, left a = right (algebraMap R Q r) := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n a)
      have hd : a - algebraMap R Rc r ∈ maximalIdeal Rc ^ n := by
        rw [← localCompletion_eval_kernel R n]
        change AdicCompletion.evalₐ (maximalIdeal R) n (a - AdicCompletion.of (maximalIdeal R) R r) = 0
        rw [map_sub, AdicCompletion.evalₐ_of, hr, sub_self]
      have hz : left (a - algebraMap R Rc r) = 0 := Ideal.mem_bot.mp (hkill (Ideal.mem_map_of_mem _ hd))
      refine ⟨r, ?_⟩
      rw [map_sub] at hz
      exact (sub_eq_zero.mp hz).trans ((left.commutes r).trans (right.commutes r).symm)
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨r, hr⟩ := hrepr a
      refine ⟨algebraMap R Q r * b, ?_⟩
      rw [map_mul, ← hr]
      simp [left, Algebra.TensorProduct.tmul_mul_tmul]
    | add w₁ w₂ h₁ h₂ =>
      obtain ⟨a, rfl⟩ := h₁
      obtain ⟨b, rfl⟩ := h₂
      exact ⟨a + b, map_add right a b⟩

/-- Reducing the actual tensor base change at any target maximal-ideal power gives the original reduction. -/
def completeBaseChangeLevelEquiv (n : ℕ) :
    ((Rc ⊗[R] B) ⧸ (maximalIdeal B ^ n).map
      (Algebra.TensorProduct.includeRight (R := R) (A := Rc) (B := B)).toRingHom) ≃ₐ[R]
      B ⧸ maximalIdeal B ^ n :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := R) R B Rc (maximalIdeal B ^ n)).symm.trans
    (AlgEquiv.ofBijective _ (completeBaseChangeLevel_bijective (R := R) (B := B) n)).symm

/-- The identification at each power sends every original target coefficient to the same residue class. -/
theorem completeBaseChangeLevelEquiv_symm_mk (n : ℕ) (b : B) :
    (completeBaseChangeLevelEquiv (R := R) (B := B) n).symm (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ ((Algebra.TensorProduct.includeRight (R := R) (A := Rc) (B := B)) b) := rfl

end WP.AlgebraicGeometry
