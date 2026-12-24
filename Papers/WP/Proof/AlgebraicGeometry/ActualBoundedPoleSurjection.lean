import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedPoleRanks

/-! All simultaneous leading coefficients occur above twice the obstruction dimension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

variable {K A B D M : Type} [Field K] [CommRing A] [CommRing B] [CommRing D]
    [Algebra K A] [Algebra K D] [AddCommGroup M] [Module K M] [Module.Finite K M]
    (r : A →ₐ[K] D) (s : B →+* D) (t : A)

variable (v : Dˣ) (hv : (v : D) = r t) (l : D →ₗ[K] M)
    (hl : ∀ z, l z = 0 → ∃ (a : A) (b : B), s b - r a = z)

include hv hl in
theorem full_of_stationary (n : ℕ)
    (h : finrank K (LinearMap.range (principal r v l (n + 1))) ≤
      finrank K (LinearMap.range (principal r v l n))) :
    Full r s t (n + 1) := by
  intro a
  have he := Submodule.eq_of_le_of_finrank_le (principal_mono r t v hv l n) h
  have ha : principal r v l (n + 1) a ∈ LinearMap.range (principal r v l n) := by
    rw [he]
    exact LinearMap.mem_range_self _ _
  obtain ⟨c, hc⟩ := ha
  let z := (↑v⁻¹ : D) ^ (n + 1) * r a - (↑v⁻¹ : D) ^ n * r c
  have hz : l z = 0 := by
    unfold z
    rw [map_sub]
    exact sub_eq_zero.mpr hc.symm
  obtain ⟨u, f, hf⟩ := hl z hz
  have ht (k : ℕ) : r t ^ k * (↑v⁻¹ : D) ^ k = 1 := by
    rw [← mul_pow, ← hv, Units.mul_inv, one_pow]
  have ht' : r t ^ (n + 1) * (↑v⁻¹ : D) ^ n = r t := by
    rw [pow_succ', mul_assoc, ht, mul_one]
  refine ⟨t ^ n * u - c, f, ?_⟩
  rw [sub_eq_iff_eq_add.mp hf, mul_add]
  unfold z
  rw [mul_sub, ← mul_assoc, ht, one_mul, ← mul_assoc, ht']
  simp only [map_add, map_mul, map_sub, map_pow, pow_succ]
  ring

include hv hl in
theorem full_high (d : ℕ) (hd : 2 * finrank K M + 2 ≤ d) : Full r s t d := by
  let a (k : ℕ) := finrank K (LinearMap.range (principal r v l k))
  have ha (k) : a k ≤ a (k + 1) := Submodule.finrank_mono (principal_mono r t v hv l k)
  have hb (k) : a k ≤ finrank K M := Submodule.finrank_le _
  obtain ⟨i, j, hij, hi, hj⟩ := gap_pair a ha hb (n := d - 2) (by omega)
  rw [show d = i + 1 + (j + 1) by omega]
  exact Full.add r s t (full_of_stationary r s t v hv l hl i hi)
    (full_of_stationary r s t v hv l hl j hj)

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
