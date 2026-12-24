import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralStableBranchedCover

/-! Fibre ideals in the relative normalization over a valuation ring are radical. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {R C B : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing C] [CommRing B]

theorem one_factor (g : R →+* C) (p : Ideal R) {x : C} (hx : x ∈ p.map g) :
    ∃ a ∈ p, ∃ z, x = g a * z := by
  let J : Ideal C := {
    carrier := {x | ∃ a ∈ p, ∃ z, x = g a * z}
    zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, ha, y, rfl⟩ ⟨b, hb, z, rfl⟩
      obtain ⟨c, hc | hc⟩ := ValuationRing.cond a b
      · exact ⟨a, ha, y + g c * z, by rw [← hc, map_mul, mul_add, mul_assoc]⟩
      exact ⟨b, hb, g c * y + z, by rw [← hc, map_mul, mul_add, mul_assoc]⟩
    smul_mem' := by
      rintro c _ ⟨a, ha, y, rfl⟩
      exact ⟨a, ha, c * y, mul_left_comm _ _ _⟩ }
  have ht : p.map g ≤ J :=
    Ideal.map_le_iff_le_comap.mpr fun a ha => show g a ∈ J from ⟨a, ha, 1, (mul_one _).symm⟩
  exact ht hx

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]

include K in
theorem valuation_root (a : R) {n : ℕ} (hn : 0 < n) : ∃ b : R, b ^ n = a := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R K a) hn
  have h : _root_.IsIntegral R x := .of_pow hn (by rw [hx]; exact isIntegral_algebraMap)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  exact ⟨b, IsFractionRing.injective R K (by rw [map_pow, hb, hx])⟩

include K in
/-- Root closure inside the generic algebra suffices, even for a nondiscrete valuation. -/
theorem radical_map [IsReduced C] (g : R →+* C) (i : C →+* B) (hi : Function.Injective i)
    (hu : ∀ b : R, b ≠ 0 → IsUnit (i (g b)))
    (hs : ∀ y : B, ∀ n : ℕ, 0 < n → y ^ n ∈ Set.range i → y ∈ Set.range i)
    (p : Ideal R) [hp : p.IsPrime] : (p.map g).IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  by_cases hn' : n = 0
  · rw [hn', pow_zero] at hn
    exact (mul_one x) ▸ (p.map g).mul_mem_left x hn
  obtain ⟨a, ha, z, hz⟩ := one_factor g p hn
  by_cases ha' : a = 0
  · rw [ha', map_zero, zero_mul] at hz
    rw [IsNilpotent.eq_zero (show IsNilpotent x from ⟨n, hz⟩)]
    exact zero_mem _
  obtain ⟨b, hb⟩ := valuation_root K a (Nat.pos_of_ne_zero hn')
  have hb' : b ≠ 0 := fun h => ha' (hb.symm.trans (by rw [h, zero_pow hn']))
  obtain ⟨c, hc⟩ := (hu b hb').exists_right_inv
  have he : (i x * c) ^ n = i z := by
    rw [mul_pow, ← map_pow, hz, ← hb, map_mul, map_pow, map_pow, mul_right_comm,
      ← mul_pow, hc, one_pow, one_mul]
  obtain ⟨w, hw⟩ := hs (i x * c) n (Nat.pos_of_ne_zero hn') ⟨z, he.symm⟩
  have he' : x = g b * w := hi (by rw [map_mul, hw, mul_left_comm, hc, mul_one])
  rw [he']
  exact (p.map g).mul_mem_right _ (Ideal.mem_map_of_mem _ (hp.mem_of_pow_mem n (hb ▸ ha)))

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
