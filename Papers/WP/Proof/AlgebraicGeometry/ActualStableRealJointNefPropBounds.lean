import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropRecover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropError

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

variable (P : PsiTheory) {g k m : ℕ} {a b : ℝ}

theorem residual_bounds (hg : 2 ≤ g) (he : k + m + 1 = 3 * g - 2)
    (h : Box P g k a b) :
    a * (Real.pi ^ 2 / 15) * row P g m ≤ residual P g m ∧
      residual P g m ≤ b * (Real.pi ^ 2 / 15) * row P g m := by
  apply recover
  intro i hi
  let t := k + (m - i)
  have ht : t + i + 1 = 3 * g - 2 := by omega
  have h' : Box P g t a b := fun j v hj hv hh => h j v (by omega) hv hh
  obtain ⟨hl,hu⟩ := avg_bounds P ht h'
  rw [residual_eq P hg ht]
  have hp : 0 ≤ Real.pi ^ 2 / 15 := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hp]
  linarith only [mul_le_mul_of_nonneg_left hu hp]

theorem error_bounds (hg : 2 ≤ g) (he : k + m + 1 = 3 * g - 2)
    (h : Box P g k a b) :
    error (row P g) Bessel.d (C₀) (3 * g - 2) (m + 1) ∈
      Set.Icc (a * (Real.pi ^ 2 / 15)) (b * (Real.pi ^ 2 / 15)) := by
  rw [residual_error P hg (by omega),Set.mem_Icc,le_div_iff₀ (row_positive P hg _),
    div_le_iff₀ (row_positive P hg _)]
  exact residual_bounds P hg he h

open WP.External WP.Analysis.DifferentialPolynomials

theorem original_of_box
    (r : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (h : ∀ g : ℕ, 4 ≤ g → Box topologicalPsiTheory g 4 (-0.10) 0.24) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) := by
  apply original_bessel r
  rintro g hg (_|m) hj hu
  · omega
  let k := 3 * g - 2 - (m + 1)
  have hk : k + m + 1 = 3 * g - 2 := by omega
  exact error_bounds _ (by omega) hk (a := -0.10) (b := 0.24)
    (fun i v hi hv ht => h g hg i v (by omega) hv ht)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
