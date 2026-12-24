import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStoppedBarrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStoppedStep

/-! The correction has zero discrete second difference. Thus it preserves
the upper bound of the one-step recursion. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {b B x : ℤ} {p w η : ℝ} {k n : ℕ}

theorem layerBarrier_step (hb : 0 < b) (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 2 * b < x)
    (h₀ : 0 ≤ w) (hw : w ≤ 2 - 12 * p / (x : ℝ) ^ 2) :
    ((∑ i : Fin 3, layerBarrier p b (offspring x i)) * w +
      (∑ i : Fin 3, base (offspring x i - 1)) * layerBarrier p b x) / 12 ≤ layerBarrier p b x := by
  have hw' := hw.trans (sub_le_self _ (by positivity))
  have hh : (∑ i : Fin 3, base (offspring x i - 1)) ≤ 6 := by
    have h (i : Fin 3) : base (offspring x i - 1) ≤ 2 :=
      (cap_bounds _).1.trans (cap_bounds _).2
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans ?_
    norm_num
  have he : (∑ i : Fin 3, ((offspring x i : ℝ) - 2 * b) * layerSlope p b) =
      3 * (((x : ℝ) - 2 * b) * layerSlope p b) := by
    simp [Fin.sum_univ_succ, offspring]
    ring
  have hc : 0 ≤ ((x : ℝ) - 2 * b) * layerSlope p b :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hx.le)) (layerSlope_nonneg hp hb)
  have ht := barrier_step (show 0 ≤ 2 * b by omega) hp hp' (show 0 < x by omega) h₀ hw
  unfold layerBarrier
  rw [Finset.sum_add_distrib, he]
  linarith only [ht, mul_le_mul_of_nonneg_right hw' hc, mul_le_mul_of_nonneg_right hh hc]

theorem stopped_advance (Q : ℤ → Forest → Prop) (f : ℤ → ℝ)
    (hB : 0 < B) (hx : 2 * layer B k < x) (hη : 0 ≤ η)
    (hw : restrictedTotal (localTest Q (layer B k) x) n ≤ w)
    (hs : ((∑ i : Fin 3, f (offspring x i)) * w +
      (∑ i : Fin 3, base (offspring x i - 1)) * f x) / 12 ≤ f x)
    (h : ∀ i : Fin 3, stoppedMass Q B (k + 1) n (offspring x i) ≤ η * f (offspring x i)) :
    stoppedMass Q B (k + 1) (n + 1) x ≤ η * f x := by
  have he : stoppedMass Q B (k + 1) n x ≤ η * f x := by simpa [offspring] using h 1
  have hh (i : Fin 3) := le_trans (restricted_nonneg _ _) (h i)
  have hu := mul_le_mul (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i) hw
    (restricted_nonneg _ _) (Finset.sum_nonneg fun i _ => hh i)
  have hv := mul_le_mul (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    restricted_floor (offspring x i) n) he (restricted_nonneg _ _)
    (Finset.sum_nonneg fun _ _ => base_nonneg _)
  refine (stopped_step Q hB hx n).trans
    ((div_le_div_of_nonneg_right (add_le_add hu hv) (by norm_num)).trans ?_)
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hs hη]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
