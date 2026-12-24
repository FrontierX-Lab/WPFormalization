import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldRegion
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallAssembly

/-! At a spine label y use walls with half-width KR between y/2 and 3y/4.
The upper edge of the protected interval is below the stopping level. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def pattern (K R : ℕ) : List ℤ := wallPattern K R (1024 * K + 2)

def success (K : ℕ) (y : ℤ) (t : Forest) : Prop :=
  ∃ R : ℕ, 2 ≤ R ∧ y ≤ 2 * ((K : ℤ) * R) ∧ 4 * ((K : ℤ) * R) ≤ 3 * y ∧
    Ascent K R (5000 * band K R) (pattern K R) 0 t

def failure (K : ℕ) (y : ℤ) (t : Forest) : Prop := ¬success K y t

variable {K : ℕ} {y : ℤ}

theorem pattern_size (K R : ℕ) : (pattern K R).length = (1024 * K + 2) * groupSize K :=
  wallPattern_length _ _ _

theorem residual_width (hK : 0 < K) (hy : 4 * (K : ℤ) ≤ y) :
    ∃ R : ℕ, 2 ≤ R ∧ y ≤ 2 * ((K : ℤ) * R) ∧ 4 * ((K : ℤ) * R) ≤ 3 * y := by
  let q := y / (2 * K)
  have hp : 0 < 2 * (K : ℤ) := by positivity
  have hl : q * (2 * K) ≤ y := Int.ediv_mul_le _ hp.ne'
  have hu : y < (q + 1) * (2 * K) := by
    have h := Int.emod_lt_of_pos y hp
    have h' := Int.emod_add_mul_ediv y (2 * K)
    rw [mul_comm (2 * (K : ℤ)) (y / (2 * K))] at h'
    rw [add_mul, one_mul]
    unfold q
    omega
  have ht : 2 ≤ q := by
    by_contra! hh
    have hw := mul_le_mul_of_nonneg_right (show q + 1 ≤ 2 by omega) hp.le
    omega
  refine ⟨(q + 1).toNat, by omega, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (by omega)]
    linarith only [hu]
  rw [Int.toNat_of_nonneg (by omega)]
  linarith only [hy, hl]

theorem success_mass (hK : 10 ^ 100 ≤ K) (hy : 4 * (K : ℤ) ≤ y) :
    ∃ F : Finset Forest, (∀ t ∈ F, success K y t) ∧
      bonus ((1024 * K + 2) * groupSize K) / (12 * (y : ℝ)) ^ 2 ≤ ∑ t ∈ F, treeWeight t := by
  obtain ⟨R, hr, hl, hu⟩ := residual_width (by omega) hy
  have h : 0 < band K R := by
    unfold band
    have : 0 < K := by omega
    positivity
  have hd : (K : ℤ) * R ≤ 5000 * band K R := by
    unfold band at *
    rw [mul_assoc] at h ⊢
    omega
  obtain ⟨F, hf, hh⟩ := assembly_mass hK (by omega) hd le_rfl (pattern K R)
    (wallPattern_legal _ _ _)
  refine ⟨F, fun t ht => ⟨R, hr, hl, hu, hf t ht⟩, ?_⟩
  rw [pattern_size] at hh
  refine le_trans ?_ hh
  have hle : (band K R : ℝ) ≤ 12 * y := by
    exact_mod_cast (show band K R ≤ 12 * y by unfold band; rw [mul_assoc]; omega)
  exact div_le_div_of_nonneg_left (bonus_pos _).le (by positivity)
    (pow_le_pow_left₀ (by positivity) hle _)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
