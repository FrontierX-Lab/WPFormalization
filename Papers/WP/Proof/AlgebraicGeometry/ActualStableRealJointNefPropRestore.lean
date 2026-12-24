import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropGenus

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "K₀" => Bessel.K 0

def recoverAt (n k : ℕ) (u : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (n - k + 1), PowerSeries.coeff j ((K₀)⁻¹) * u (k + j)

theorem recover_F {g n k : ℕ} (hn : n ≤ 3 * g) (hk : k ≤ n) (f : ℕ → ℝ)
    (hf : ∀ i, n < i → f i = 0) : f k = recoverAt n k (F g f) := by
  let u := fun i => f (n - i)
  have he : f k = act ((K₀)⁻¹) (act (K₀) u) (n - k) := by
    rw [act_mul,Bessel.K_inv_mul,act_one]
    exact congrArg f (by omega : k = n - (n - k))
  rw [he,act,recoverAt]
  apply Finset.sum_congr rfl
  intro j hj
  have ht := Finset.mem_range.mp hj
  unfold u
  rw [jetF_act hn hf (by omega : n - k - j ≤ n),show n - (n - k - j) = k + j by omega]

variable (P : PsiTheory) {g i v : ℕ}

theorem q_from_W (hi : i ≤ 3 * g - 2) :
    q P g i = recoverAt (3 * g - 2) i (W P g) :=
  recover_F (by omega) hi _ fun _ h => q_high P h

theorem Y_from_G (ht : i + v ≤ 3 * g - 1) :
    Y P g i v = recoverAt (3 * g - 1 - v) i (fun a =>
      2 * G P g a v + (2 * ((a : ℝ) + v) - 1) * W P g (a + v - 1) +
        2 * drift P g (a + v - 1)) := by
  have he (a : ℕ) : 2 * G P g a v + (2 * ((a : ℝ) + v) - 1) * W P g (a + v - 1) +
      2 * drift P g (a + v - 1) = pair P g a v := by
    rw [G]
    ring
  simp_rw [he]
  exact recover_F (g := g) (n := 3 * g - 1 - v) (by omega) (by omega)
    (fun a => Y P g a v) fun a ha => Y_vanish P (by omega)

theorem two_point_from_Y (ht : i + v ≤ 3 * g - 1) :
    normalized P g [i,v] 0 = recoverAt (3 * g - 1 - i) v (Y P g i) :=
  recover_F (g := g) (n := 3 * g - 1 - i) (by omega) (by omega)
    (fun b => normalized P g [i,b] 0)
    fun b hb => normalized_excess P g [i,b] 0 (by simp [dimension]; omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
