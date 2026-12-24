import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceSquareDivisor
/-! Divisibility of trace functionals on a normal affine curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Free R B]

variable [IsDomain R] [Algebra ℚ R] {d : R}
variable [IsDedekindDomain B]

theorem remove_power (hd : d ≠ 0) (f : Dual R B) (n : ℕ) (x : B)
    (hx : Algebra.traceForm R B x = d ^ n • f) :
    ∃ y, Algebra.traceForm R B y = d • f := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_smul] at hx
    exact ⟨d • x, by rw [map_smul,hx]⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨x, by simpa using hx⟩
    | succ k =>
      have hp : ∀ b, d ^ 2 ∣ Algebra.trace R B (x * b) := by
        intro b
        rw [← Algebra.traceForm_apply, hx, LinearMap.smul_apply, smul_eq_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
      obtain ⟨z,hz⟩ := square_divisor hd x hp
      rw [← Algebra.smul_def] at hz
      rw [hz, map_smul, pow_succ', mul_smul] at hx
      exact ih z (smul_right_injective (Dual R B) hd hx)

theorem away_bound (hd : d ≠ 0) (h : Clears (Localization.Away d)
    ((1 : Localization.Away d) ⊗ₜ[R] (1 : B))) : Clears R (algebraMap R B d) := by
  intro f
  have hinj := IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  obtain ⟨⟨a,⟨n,rfl⟩⟩,x,hx⟩ := generic_trace (Submonoid.powers d) hinj h f
  have e : f.comp (LinearMap.mulLeft R (1 : B)) = f :=
    LinearMap.ext fun y => congrArg f (one_mul y)
  rw [e] at hx
  obtain ⟨y,hy⟩ := remove_power hd f n x hx
  refine ⟨y,fun z => ?_⟩
  rw [← Algebra.traceForm_apply, hy, ← Algebra.smul_def, map_smul]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
