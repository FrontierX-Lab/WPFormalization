import Papers.WP.Proof.External.Classical.ActualMixedDegreeMinors

/-! Insert any number of additional cone factors while retaining the
two-by-two inequalities for the original generators. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations

variable {A : Type} [CommRing A] [Algebra ℝ A] (I : A →ₗ[ℝ] ℝ) (x y : A)

def degreeRow (z : A) (d k : ℕ) : ℝ := I (z * (x ^ (d - k) * y ^ k))

theorem degreeRow_insert {z a : A} {d : ℕ} (ha : twoClassCone x y a)
    (h : MixedMinors (d + 1) (degreeRow I x y z (d + 1))) :
    MixedMinors d (degreeRow I x y (z * a) d) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := ha
  have step (i : ℕ) (hi : i ≤ d) :
      degreeRow I x y (z * (u • x + v • y)) d i =
        u * degreeRow I x y z (d + 1) i + v * degreeRow I x y z (d + 1) (i + 1) := by
    unfold degreeRow
    rw [show d + 1 - i = d - i + 1 by omega, show d + 1 - (i + 1) = d - i by omega,
      pow_succ x, pow_succ y, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    congr 2 <;> congr 1 <;> ring
  intro i j hij hj
  rw [step i (by omega), step (j + 1) (by omega), step (i + 1) (by omega), step j (by omega)]
  exact h.combine hu hv i j hij hj

theorem degreeRow_insert_pow {z a : A} {d : ℕ} (ha : twoClassCone x y a)
    (n : ℕ) (h : MixedMinors (d + n) (degreeRow I x y z (d + n))) :
    MixedMinors d (degreeRow I x y (z * a ^ n) d) := by
  induction n generalizing d with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    apply degreeRow_insert I x y ha
    exact ih (d := d + 1) (by rw [show d + 1 + n = d + (n + 1) by omega]; exact h)

end WP.NefFoundations
