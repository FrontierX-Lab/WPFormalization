import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLandingPlate
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTruncatedBarrier

/-! Insert a designated side branch with a uniform positive
conditional probability, then apply the nested shell estimate. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def success (right : Bool) (y : ℤ) (W : ℤ → Forest → Prop) :=
  Planted right y W (inside (hit y) y (32 * y)) (32 * y)

def fraction (b : ℝ) := min (gain b) 1

theorem fraction_pos {b : ℝ} (hb : 0 < b) : 0 < fraction b := lt_min (gain_pos hb) zero_lt_one

theorem extension_le (right : Bool) {y x : ℤ} {P : Forest → Prop} (hy : 0 ≤ y) (hx : y ≤ x)
    (hp : ∀ t, P t → hit y t) : amount (extension right y x P) ≤ amount P := by
  have hu : mass (valid right y x) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (hit_positive hy)
    rw [valid_mass right hy hx, one_mul]
    exact hit_antitone hy hx
  rw [extension_mass right x hp]
  exact mul_le_of_le_one_left (amount_nonneg _) hu

theorem success_chance (right : Bool) {y : ℤ} {W : ℤ → Forest → Prop} {b : ℝ}
    (hy : 1024 ≤ y) (hb : 0 < b) (hw : reserveRate W y b) :
    chance right y (32 * y) (success right y W) (fraction b) := by
  intro P hp ht
  have he := extension_le right (by omega : 0 ≤ y) (by omega : y ≤ 32 * y) hp
  refine (mul_le_mul (min_le_left _ _) he (amount_nonneg _) (gain_pos hb).le).trans ?_
  refine (reserved_lower right hy hb.le hw hp).trans (amount_mono ?_)
  intro t h
  exact ⟨h.extend, h.mono fun u hu => ⟨hp u hu, ht u hu⟩⟩

theorem uniform_decay (right : Bool) {Y : ℕ → ℤ} {W : ℕ → ℤ → Forest → Prop}
    {k : ℕ} {x : ℤ} {b : ℝ}
    (hy : ∀ i, 1024 ≤ Y i) (hx : ∀ i, Y (i + 1) = 32 * Y i)
    (hx' : Y k ≤ x) (hb : 0 < b) (hw : ∀ i < k, reserveRate (W i) (Y i) b) :
    amount (misses right Y (fun i => success right (Y i) (W i)) k x) ≤
      (1 - fraction b / 2) ^ k * hitMass x := by
  refine missing_mass (fraction_pos hb).le (min_le_right _ _)
    (fun i => lt_of_lt_of_le (by norm_num) (hy i)) (fun i => (hx i).ge) hx' ?_
  intro i hi
  rw [hx i]
  exact success_chance right (hy i) hb (hw i hi)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
