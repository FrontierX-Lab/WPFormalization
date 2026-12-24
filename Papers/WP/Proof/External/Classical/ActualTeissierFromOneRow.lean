import Papers.WP.Proof.External.Classical.ActualDegreeRowInsertion

/-! A single degree row controls every ordered pair in the closed cone.
After inserting the other factors only the determinant of a binary form remains. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations

variable {A : Type} [CommRing A] [Algebra ℝ A] (I : A →ₗ[ℝ] ℝ) (x y : A)

private theorem polar (z : A) (r s t u : ℝ) :
    I (z * ((r • x + s • y) * (t • x + u • y))) =
      r * t * I (z * (x * x)) + (r * u + s * t) * I (z * (x * y)) +
        s * u * I (z * (y * y)) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
    map_smul, smul_eq_mul, mul_comm y x]
  ring

theorem degreeRow_binary {z a b : A} (ha : twoClassCone x y a) (hb : twoClassCone x y b)
    (h : MixedMinors 2 (degreeRow I x y z 2)) :
    I (z * (a * a)) * I (z * (b * b)) ≤ I (z * (a * b)) ^ 2 := by
  have hm : I (z * (x * x)) * I (z * (y * y)) ≤ I (z * (x * y)) ^ 2 := by
    simpa [degreeRow, sq] using h 0 1 (by decide) (by decide)
  obtain ⟨r, s, _, _, rfl⟩ := ha
  obtain ⟨t, u, _, _, rfl⟩ := hb
  rw [polar, polar, polar]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (r * u - s * t))]

theorem teissier_of_degreeRow {d : ℕ}
    (h : MixedMinors d (fun k => I (x ^ (d - k) * y ^ k))) {a b : A}
    (ha : twoClassCone x y a) (hb : twoClassCone x y b)
    (k : ℕ) (hk : 1 ≤ k) (hd : k < d) :
    I (a ^ (d - (k - 1)) * b ^ (k - 1)) * I (a ^ (d - (k + 1)) * b ^ (k + 1)) ≤
      I (a ^ (d - k) * b ^ k) ^ 2 := by
  let z := a ^ (d - (k + 1)) * b ^ (k - 1)
  have hm : MixedMinors 2 (degreeRow I x y z 2) := by
    apply degreeRow_insert_pow I x y hb
    rw [← one_mul (a ^ (d - (k + 1)))]
    apply degreeRow_insert_pow I x y ha
    rw [show 2 + (k - 1) + (d - (k + 1)) = d by omega]
    unfold degreeRow
    simpa only [one_mul] using h
  have hv := degreeRow_binary I x y ha hb hm
  have he : z * (a * a) = a ^ (d - (k - 1)) * b ^ (k - 1) := by
    unfold z
    rw [show d - (k - 1) = d - (k + 1) + 2 by omega, pow_add]
    ring
  have hf : z * (b * b) = a ^ (d - (k + 1)) * b ^ (k + 1) := by
    unfold z
    rw [mul_assoc, ← sq, ← pow_add, show k - 1 + 2 = k + 1 by omega]
  have hg : z * (a * b) = a ^ (d - k) * b ^ k := by
    unfold z
    rw [mul_mul_mul_comm, ← pow_succ, ← pow_succ,
      show d - (k + 1) + 1 = d - k by omega, show k - 1 + 1 = k by omega]
  rwa [he, hf, hg] at hv

end WP.NefFoundations
