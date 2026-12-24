import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropAverage

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

theorem act_linear (A : PowerSeries ℝ) (f g : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    act A (fun i => f i - c * g i) n = act A f n - c * act A g n := by
  simp only [act,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def residual (P : PsiTheory) (g n : ℕ) :=
  act (1 - Bessel.D) (L P g) n - (C₀) * R P g n

variable (P : PsiTheory) {g k m : ℕ}

theorem K_cancel : (K₂) * (1 - Bessel.D) = K₀ := by
  rw [Bessel.D,sub_sub_cancel,mul_left_comm,Bessel.K_mul_inv,mul_one]

theorem residual_eq (hg : 2 ≤ g) (he : k + m + 1 = 3 * g - 2) :
    act (K₂) (residual P g) m = (Real.pi ^ 2 / 15) * avg P g k m := by
  unfold residual
  rw [act_linear,act_mul,K_cancel,projected_eq P hg he,add_sub_cancel_left]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
