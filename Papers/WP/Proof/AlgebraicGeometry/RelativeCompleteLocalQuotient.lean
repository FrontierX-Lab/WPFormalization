import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicLimit

/-! A proper quotient of a Noetherian complete local ring is complete for its actual maximal ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing

namespace WP.AlgebraicGeometry

/-- Quotient completeness follows by lifting successive adic differences in the actual maximal-ideal powers. -/
theorem completeLocalQuotient_isAdicComplete {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (J : Ideal R) [IsLocalRing (R ⧸ J)] :
    IsAdicComplete (maximalIdeal (R ⧸ J)) (R ⧸ J) := by
  classical
  refine { prec' := ?_ }
  intro x hx
  let q := Ideal.Quotient.mk J
  have hmap : (maximalIdeal R).map q = maximalIdeal (R ⧸ J) :=
    map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective
  have hdiff (n : ℕ) : x (n + 1) - x n ∈ (maximalIdeal R ^ n).map q := by
    rw [Ideal.map_pow, hmap]
    have h := hx (Nat.le_succ n)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
    exact sub_mem_comm_iff.mp h
  have hlift (n : ℕ) : ∃ d ∈ maximalIdeal R ^ n, q d = x (n + 1) - x n := by
    exact (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp (hdiff n)
  choose δ hδ hqδ using hlift
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x 0)
  let y : ℕ → R := fun n => Nat.rec r (fun n a => a + δ n) n
  have hy (n : ℕ) : q (y n) = x n := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      change q (y n + δ n) = _
      rw [map_add, ih, hqδ, add_sub_cancel]
  have hyStep (n : ℕ) : y (n + 1) - y n ∈ maximalIdeal R ^ n := by
    change y n + δ n - y n ∈ _
    rw [add_sub_cancel_left]
    exact hδ n
  obtain ⟨L, hL⟩ := adicLimit_of_successive_sub_mem (maximalIdeal R) y hyStep
  refine ⟨q L, fun n => ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← hy n, ← map_sub, ← hmap, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem q (sub_mem_comm_iff.mp (hL n))

end WP.AlgebraicGeometry
