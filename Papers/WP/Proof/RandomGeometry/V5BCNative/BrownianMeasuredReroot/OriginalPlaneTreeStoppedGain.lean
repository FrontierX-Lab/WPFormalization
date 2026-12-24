import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStoppedBarrierStep

/-! Each new band contracts the probability of passing all previous ones.
No independence of the bands is needed. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {B x : ℤ} {p η : ℝ} {k : ℕ}

theorem stopped_barrier (Q : ℤ → Forest → Prop)
    (hB : 0 < B) (hp : 0 ≤ p) (hp' : p ≤ 1) (hη : 0 ≤ η)
    (hQ : ∀ y, 2 * layer B k < y → y ≤ 4 * layer B k → ∀ n,
      restrictedTotal (Q y) n ≤ 2 - 12 * p / (y : ℝ) ^ 2)
    (h : ∀ z, 2 * layer B k ≤ z → ∀ n, stoppedMass Q B k n z ≤ η * hitMass z)
    (n : ℕ) (hx : 2 * layer B k ≤ x) (hx' : x ≤ 4 * layer B k) :
    stoppedMass Q B (k + 1) n x ≤ η * layerBarrier p (layer B k) x := by
  have hb := layer_pos hB k
  induction n generalizing x with
  | zero =>
    simpa [stoppedMass, restrictedTotal, trees] using
      mul_nonneg hη (layerBarrier_nonneg hp hb hx)
  | succ n ih =>
    rcases hx.eq_or_lt with rfl | h₁
    · exact (stopped_drop Q B k _ _).trans ((h _ hx _).trans
        (mul_le_mul_of_nonneg_left (layerBarrier_left hp hb) hη))
    rcases hx'.eq_or_lt with rfl | h₂
    · exact (stopped_drop Q B k _ _).trans ((h _ hx _).trans
        (mul_le_mul_of_nonneg_left (layerBarrier_right hp hb) hη))
    have he : localTest Q (layer B k) x = Q x := by
      funext t
      simp [localTest, hx']
    have hw := hQ x h₁ hx' n
    apply stopped_advance Q _ hB h₁ hη (le_of_eq (congrArg (fun u => restrictedTotal u n) he))
      (layerBarrier_step hb hp hp' h₁ (restricted_nonneg _ _) hw)
    intro i
    apply ih <;> unfold offspring <;> omega

theorem stopped_above (Q : ℤ → Forest → Prop) (hB : 0 < B) (hη : 0 ≤ η)
    (h : ∀ n, stoppedMass Q B (k + 1) n (3 * layer B k) ≤ η * hitMass (3 * layer B k))
    (n : ℕ) (hx : 3 * layer B k ≤ x) :
    stoppedMass Q B (k + 1) n x ≤ η * hitMass x := by
  have hb := layer_pos hB k
  induction n generalizing x with
  | zero =>
    simpa [stoppedMass, restrictedTotal, trees] using mul_nonneg hη (hit_nonneg x)
  | succ n ih =>
    rcases hx.eq_or_lt with rfl | ht
    · exact h _
    refine stopped_advance Q hitMass hB (by omega) hη (restricted_total_le_two _ _) ?_ ?_
    · linarith only [hit_harmonic (show 0 < x by omega)]
    intro i
    apply ih
    unfold offspring
    omega

theorem stopped_decay (Q : ℤ → Forest → Prop) (hB : 0 < B) (hp : 0 < p) (hp' : p ≤ 1)
    (hQ : ∀ i < k, ∀ y, 2 * layer B i < y → y ≤ 4 * layer B i → ∀ n,
      restrictedTotal (Q y) n ≤ 2 - 12 * p / (y : ℝ) ^ 2)
    (n : ℕ) (hx : 3 * layer B k ≤ 2 * x) :
    stoppedMass Q B k n x ≤ layerRate p ^ k * hitMass x := by
  have hρ := (layerRate_bounds hp).1
  induction k generalizing x n with
  | zero => simpa only [pow_zero, one_mul] using stopped_hit Q B 0 n x
  | succ k ih =>
    have hb := layer_pos hB k
    rw [layer_succ] at hx
    refine stopped_above Q hB (by positivity) ?_ n (by omega)
    intro m
    have hh (z : ℤ) (hz : 2 * layer B k ≤ z) (n : ℕ) :
        stoppedMass Q B k n z ≤ layerRate p ^ k * hitMass z :=
      ih (fun i hi => hQ _ (by omega)) n (by omega)
    refine (stopped_barrier Q hB hp.le hp' (pow_nonneg hρ.le k)
      (hQ k (Nat.lt_succ_self _)) hh m (by omega) (by omega)).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (layerBarrier_center hp.le hb) (by positivity)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
