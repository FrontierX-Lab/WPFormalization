import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! An actual Laurent chart detects high pole coefficients by evaluating at the mark. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R M L : Type*} [CommRing R] [CommRing M] [CommRing L]
  [Algebra R M] [Algebra R L] {ι : Type*}

/-- If a finite Laurent expression has a representative after multiplication
by the given power of the marked parameter, all higher polar coefficients vanish.
The ground ring can have zero divisors. -/
theorem actualMarkedLaurent_coeff_zero_of_pole_le
    (j : M →ₐ[R] L) (hj : Function.Injective j) (ε : M →ₐ[R] R)
    (t : M) (ht : ε t = 0)
    (s : ι → L) (a : ι → M) (weight : ι → ℕ) (hw : Function.Injective weight)
    (hScale : ∀ i, j t ^ weight i * s i = j (a i)) (hLead : ∀ i, ε (a i) = 1)
    (c : ι →₀ R) (n : ℕ)
    (h : ∃ z : M, j z = j t ^ n * ∑ i ∈ c.support, algebraMap R L (c i) * s i)
    (i : ι) (hi : n < weight i) : c i = 0 := by
  classical
  by_contra hci
  have hi' : i ∈ c.support := Finsupp.mem_support_iff.mpr hci
  obtain ⟨m, hm, hmax⟩ := c.support.exists_max_image weight ⟨i, hi'⟩
  have hn : n < weight m := hi.trans_le (hmax i hi')
  obtain ⟨z, hz⟩ := h
  let b (k : ι) : M := t ^ (weight m - weight k) * (algebraMap R M (c k) * a k)
  let v := ∑ k ∈ c.support, b k
  have hV : j v = j t ^ weight m * ∑ k ∈ c.support, algebraMap R L (c k) * s k := by
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    calc
      j (b k) = j t ^ (weight m - weight k) * (algebraMap R L (c k) * (j t ^ weight k * s k)) := by
        dsimp only [b]
        rw [map_mul, map_mul, map_pow, j.commutes, hScale]
      _ = (j t ^ (weight m - weight k) * j t ^ weight k) * (algebraMap R L (c k) * s k) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (hmax k hk)]
  have he : v = t ^ (weight m - n) * z := by
    apply hj
    rw [hV, map_mul, map_pow, hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn.le]
  have hRead : ε v = c m := by
    rw [map_sum, Finset.sum_eq_single m]
    · simp only [b, Nat.sub_self, pow_zero, one_mul, map_mul, ε.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, hLead, mul_one]
    · intro k hk hkm
      have hlt := lt_of_le_of_ne (hmax k hk) (fun heq => hkm (hw heq))
      dsimp only [b]
      rw [map_mul, map_pow, ht, zero_pow (Nat.sub_ne_zero_of_lt hlt), zero_mul]
    · exact fun h => (h hm).elim
  have hZero : ε v = 0 := by
    rw [he, map_mul, map_pow, ht, zero_pow (Nat.sub_ne_zero_of_lt hn), zero_mul]
  exact (Finsupp.mem_support_iff.mp hm) (hRead.symm.trans hZero)

end WP.AlgebraicGeometry.MarkedCurves
