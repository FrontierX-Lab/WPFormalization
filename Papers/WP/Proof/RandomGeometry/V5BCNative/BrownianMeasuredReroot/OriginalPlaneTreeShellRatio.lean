import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShellDepth

/-! Uniform bounds for the two label tails, relative to the probability
of a hit. The error shrinks again when the observation scale increases. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def charge (x H : ℤ) : ℝ := 256 * (x : ℝ) ^ 2 / H ^ 2

variable {x y H : ℤ}

theorem hit_positive (hx : 0 ≤ x) : 0 < hitMass x := by
  rw [hit_formula hx]
  positivity

theorem charge_nonneg (x H : ℤ) : 0 ≤ charge x H := by unfold charge; positivity

theorem charge_le (hy : 0 < y) (hx : 32 * y ≤ x) : charge y x ≤ 1 / 4 := by
  have hp : 0 < x := by omega
  have he : 32 * (y : ℝ) ≤ x := by exact_mod_cast hx
  rw [charge, div_le_iff₀ (by positivity)]
  nlinarith only [sq_le_sq₀ (by positivity : 0 ≤ 32 * (y : ℝ)) (by positivity : 0 ≤ (x : ℝ))
    |>.mpr he]

theorem charge_step (hy : 0 < y) (hx : 2 * y ≤ x) (H : ℤ) :
    charge y H ≤ charge x H / 4 := by
  have hp : 0 < x := by omega
  have he : 2 * (y : ℝ) ≤ x := by exact_mod_cast hx
  rw [charge, charge, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [sq_le_sq₀ (by positivity : 0 ≤ 2 * (y : ℝ)) (by positivity : 0 ≤ (x : ℝ))
    |>.mpr he]

private theorem tail_le {z : ℤ} (hH : 0 < H) (hz : H ≤ 2 * z) :
    hitMass z ≤ 16 / (H : ℝ) ^ 2 := by
  have hp : 0 < z := by omega
  have he : (H : ℝ) ≤ 2 * z := by exact_mod_cast hz
  rw [hit_formula hp.le, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp' : 0 < (z : ℝ) := by exact_mod_cast hp
  nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (H : ℝ)) (by positivity : 0 ≤ 2 * (z : ℝ))
    |>.mpr he]

theorem outside_le (hx : 0 < x) (hH : 2 * x ≤ H) :
    amount (fun t => ¬within x H t) ≤ charge x H / 4 * hitMass x := by
  have hp : 0 < H := by omega
  refine (amount_outside x H).trans ((add_le_add
    (tail_le hp (by omega : H ≤ 2 * (x + H))) (tail_le hp (by omega : H ≤ 2 * (-x + H)))).trans ?_)
  rw [charge, hit_formula hx.le]
  have he : 1 ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  field_simp
  nlinarith

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
