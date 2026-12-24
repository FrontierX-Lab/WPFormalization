import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeClipTransfer

/-! Stopping the minimum in a window of one eighth the band costs at most one extra factor. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {K R : ℕ} {D x : ℤ}

theorem hit_trim {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : u + 1 ≤ 50000 * v) :
    hitMass (u + v) ≤ (1 - chance) * hitMass u := by
  have h₁ : (0 : ℝ) ≤ u := by exact_mod_cast hu
  have h₂ : (0 : ℝ) ≤ v := by exact_mod_cast hv
  have h₃ : (u : ℝ) + 1 ≤ 50000 * v := by exact_mod_cast hh
  have hr := mul_le_mul
    (show (u : ℝ) + 1 ≤ (1 - chance) * (u + (v : ℝ) + 1) by
      unfold chance
      linarith)
    (show (u : ℝ) + 2 ≤ u + (v : ℝ) + 2 by linarith)
    (by positivity) (mul_nonneg (by norm_num [chance]) (by positivity))
  rw [hit_formula (by omega), hit_formula hu]
  push_cast
  field_simp
  linarith only [hr]

theorem clipped_base (hh : 1024 ≤ band K R) (hd : 0 ≤ D) (hA : D ≤ 5000 * band K R)
    (hl : 3 * band K R ≤ x) (hr : x ≤ 5 * band K R) :
    chance * hitMass (D + 5 * band K R) ≤ chainMass K R D [] x := by
  let L := -D - 2 * K * (R : ℤ)
  have hv : 0 < 2 * (K : ℤ) * R := by unfold band at hh; rw [mul_assoc] at hh ⊢; omega
  have hm : x + D + 1 ≤ 50000 * (2 * K * (R : ℤ)) := by
    unfold band at *
    rw [mul_assoc] at hh hA hl hr
    rw [mul_assoc 2]
    omega
  have hs := hit_trim (show 0 ≤ x + D by omega) hv.le hm
  have he : hitMass (x - -D) ≤ chainMass K R D [] x + hitMass (x - L) := by
    rw [← amount_hit, ← amount_hit, chainMass, amount_disjoint
      (show ∀ t, bandChain K R D [] x t → ¬floorLabel t x ≤ L from
        fun _ ht => ht.2.not_ge)]
    apply amount_mono
    intro t ht
    rcases le_or_gt (floorLabel t x) L with h | h
    · exact Or.inr h
    exact Or.inl ⟨Chain.base ht, h⟩
  rw [sub_neg_eq_add, show x - L = x + D + 2 * K * (R : ℤ) by unfold L; omega] at he
  have hb := mul_le_mul_of_nonneg_left
    (hit_ge (show 0 ≤ x + D by omega) (show x + D ≤ D + 5 * band K R by omega))
    chance_pos.le
  linarith only [hs, he, hb]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
