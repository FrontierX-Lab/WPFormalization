import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselQuotient

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

def act (A : PowerSeries ℝ) (f : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range (m + 1), cf j A * f (m - j)

theorem act_eq (A : PowerSeries ℝ) (f : ℕ → ℝ) (m : ℕ) :
    act A f m = cf m (A * PowerSeries.mk f) := by
  simp only [Bessel.cf_mul,PowerSeries.coeff_mk,act]

theorem act_mul (A B : PowerSeries ℝ) (f : ℕ → ℝ) :
    act A (act B f) = act (A * B) f := by
  have h : PowerSeries.mk (act B f) = B * PowerSeries.mk f := by
    ext j
    rw [PowerSeries.coeff_mk,act_eq]
  funext j
  rw [act_eq,h,act_eq,mul_assoc]

theorem act_one (f : ℕ → ℝ) : act 1 f = f := by
  funext j
  rw [act_eq,one_mul,PowerSeries.coeff_mk]

theorem act_sub (A B : PowerSeries ℝ) (f : ℕ → ℝ) :
    act (A - B) f = act A f - act B f := by
  funext j
  rw [act_eq,sub_mul,map_sub,Pi.sub_apply,act_eq,act_eq]

theorem act_bound (A : PowerSeries ℝ) {f g : ℕ → ℝ} {m : ℕ}
    (hp : ∀ j, 0 ≤ cf j A) {b : ℝ} (h : ∀ i, i ≤ m → f i ≤ b * g i) :
    act A f m ≤ b * act A g m := by
  rw [act,act,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h _ (Nat.sub_le _ _)) (hp j)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
