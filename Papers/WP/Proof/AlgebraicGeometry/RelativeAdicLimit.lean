import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.Ring

/-! Convergence in smaller ideals of a Noetherian complete local ring. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing

namespace WP.AlgebraicGeometry

variable {R : Type*} [CommRing R]

private theorem mem_ideal_of_zero_in_all_quotient_powers [IsLocalRing R] [IsNoetherianRing R]
    (K : Ideal R) (hK : K ≤ maximalIdeal R) (z : R)
    (hz : ∀ n : ℕ, ∃ δ ∈ maximalIdeal R ^ n, Ideal.Quotient.mk K z = Ideal.Quotient.mk K δ) : z ∈ K := by
  let q := Ideal.Quotient.mk K
  let : Nontrivial (R ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hK)
  let : IsLocalRing (R ⧸ K) := .of_surjective' q Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal R).map q = maximalIdeal (R ⧸ K) :=
    map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal (R ⧸ K)) (R ⧸ K))
  intro n
  obtain ⟨δ, hδ, heq⟩ := hz n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← hmap, ← Ideal.map_pow, heq]
  exact Ideal.mem_map_of_mem q hδ

/-- Completeness of the maximal-ideal topology on a Noetherian local ring gives adic completeness for every smaller ideal. -/
theorem adicComplete_of_le_localMaximalIdeal [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (I : Ideal R) (hI : I ≤ maximalIdeal R) : IsAdicComplete I R := by
  let : IsHausdorff I R := IsHausdorff.of_isLocalRing I R (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
  refine { prec' := ?_ }
  intro x hx
  have hxMax {m n : ℕ} (hmn : m ≤ n) :
      x m ≡ x n [SMOD (maximalIdeal R ^ m • (⊤ : Submodule R R))] := by
    have hmn' := hx hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hmn' ⊢
    exact Ideal.pow_right_mono hI m hmn'
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal R) R) hxMax
  refine ⟨y, fun n => ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  by_cases hn : n = 0
  · simp [hn]
  apply mem_ideal_of_zero_in_all_quotient_powers (I ^ n) ((Ideal.pow_le_self hn).trans hI)
  intro k
  let m := max n k
  have hnm := hx (le_max_left n k)
  have hm := hy m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hnm hm
  have hq : Ideal.Quotient.mk (I ^ n) (x n) = Ideal.Quotient.mk (I ^ n) (x m) :=
    Ideal.Quotient.eq.mpr hnm
  refine ⟨x m - y, Ideal.pow_le_pow_right (le_max_right n k) hm, ?_⟩
  simp only [map_sub, hq]

/-- A sequence with successive differences in the indexed ideal powers has an adic limit with the same congruences. -/
theorem adicLimit_of_successive_sub_mem (I : Ideal R) [IsPrecomplete I R] (x : ℕ → R)
    (hx : ∀ n, x (n + 1) - x n ∈ I ^ n) : ∃ y, ∀ n, y - x n ∈ I ^ n := by
  have hcompat {i j : ℕ} (hij : i ≤ j) : x i ≡ x j [SMOD (I ^ i • (⊤ : Submodule R R))] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij hprev =>
      rw [← sub_add_sub_cancel (x i) (x j) (x (j + 1))]
      exact (I ^ i).add_mem hprev (Ideal.pow_le_pow_right hij (sub_mem_comm_iff.mp (hx j)))
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I R) hcompat
  refine ⟨y, fun n => ?_⟩
  have hn := hy n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn
  exact sub_mem_comm_iff.mp hn

end WP.AlgebraicGeometry
