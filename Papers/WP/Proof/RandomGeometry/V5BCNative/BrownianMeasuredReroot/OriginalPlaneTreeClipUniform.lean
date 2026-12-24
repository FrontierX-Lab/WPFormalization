import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeClipScale

/-! The error and critical-mass prefactor are independent of the scale and the chosen heights. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Filter

theorem trim_uniform {K : ℕ} (hK : 10 ^ 100 ≤ K) :
    ∃ (B : ℕ) (ε : ℝ), 0 < ε ∧ ∀ᶠ R : ℕ in atTop, ∀ (D : ℤ) (H Q : ℕ),
      2000 * band K R ≤ D → D ≤ 5000 * band K R →
      K * R ≤ Q → Q ≤ H → (H : ℤ) ≤ band K R →
      ∃ F : Finset Forest, (∀ v ∈ F, -D - 2 * K * R < floorLabel v 0 ∧
        ReverseTree H Q B D v) ∧
        ε / (band K R : ℝ) ^ 2 ≤ ∑ v ∈ F, treeWeight v := by
  let G := 1024 * K
  let n := (G + 2) * groupSize K + 1
  refine ⟨8 * (margin n + 1), payment n, payment_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop (margin n + 2)] with R hR
  intro D H Q hd ha hq hq' hh
  have hK' : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hT : margin n + 2 ≤ K * R := hR.trans (Nat.le_mul_of_pos_left R hK')
  have hu : 2 * H ≤ G * (R / 2) := by
    have hp := Nat.mul_le_mul_left K (show R ≤ 3 * (R / 2) by omega)
    rw [mul_left_comm] at hp
    unfold G
    rw [mul_assoc]
    unfold band at hh
    rw [mul_assoc] at hh
    omega
  exact trim_reverse_mass hK (by omega) (by unfold G; positivity) hd ha hh hu hq hq' hT

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
