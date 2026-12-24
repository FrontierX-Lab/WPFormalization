import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTiltLevels

/-! Summation over root heights removes the hard wall. Every labelled tree
is counted for at least R+1 different shifts at which all vertices near its
own minimum are in the tilted window. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

private theorem telescoping (R N : ℕ) (hN : R ≤ N) :
    (∑ x ∈ Finset.Ico R N, 4 / (((x : ℝ) + 2) * (x + 3))) ≤ 4 / (R + 2 : ℝ) := by
  let q (x : ℕ) : ℝ := -(4 / ((x : ℝ) + 2))
  calc
    _ = ∑ x ∈ Finset.Ico R N, (q (x + 1) - q x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold q
      push_cast
      field_simp
      ring
    _ = q N - q R := Finset.sum_Ico_sub q hN
    _ ≤ _ := by unfold q; linarith [show 0 ≤ 4 / ((N : ℝ) + 2) by positivity]

theorem occupancy_excess (F : Finset Forest) (R : ℕ) :
    (∑ t ∈ F, gain t R) ≤ 4 / (((R : ℝ) + 2) * (R + 1)) := by
  let N := F.sup (fun t => start t R) + R + 1
  let q (x : ℕ) (t : Forest) := mass (tilt (3 * R)) t x - mass atom t x
  have h (t : Forest) (ht : t ∈ F) :
      gain t R * ((R : ℝ) + 1) ≤ ∑ x ∈ Finset.Ico R N, q x t := by
    have h₁ : start t R ≤ F.sup (fun u => start u R) := Finset.le_sup (f := fun u => start u R) ht
    have hs : Finset.Icc (start t R) (start t R + R) ⊆ Finset.Ico R N := by
      intro x hx
      have h₀ : R ≤ start t R := Nat.le_add_left _ _
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_Ico]
      unfold N
      omega
    calc
      _ = ∑ _x ∈ Finset.Icc (start t R) (start t R + R), gain t R := by
        rw [Finset.sum_const, Nat.card_Icc, show start t R + R + 1 - start t R = R + 1 by omega,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
      _ ≤ ∑ x ∈ Finset.Icc (start t R) (start t R + R), q x t :=
        Finset.sum_le_sum fun x hx => gain_le t R x hx
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ =>
        sub_nonneg.mpr (mass_bounds (3 * R) t x).2
  rw [div_mul_eq_div_div, le_div_iff₀ (by positivity), Finset.sum_mul]
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun x _ => family_excess (3 * R) F x).trans
    (telescoping R N (by unfold N; omega))

theorem occupancy_tail (F : Finset Forest) (R u : ℕ) :
    (weight (3 * R) ^ u - 1) *
      (∑ t ∈ F with u ≤ occupancy t R, (1 : ℝ) / 12 ^ t.numNodes) ≤
        4 / (((R : ℝ) + 2) * (R + 1)) := by
  rw [Finset.mul_sum]
  apply le_trans _ (occupancy_excess (F.filter fun t => u ≤ occupancy t R) R)
  refine Finset.sum_le_sum fun t ht => ?_
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    (pow_le_pow_right₀ (weight_ge _) (Finset.mem_filter.mp ht).2) _) (by positivity)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
