import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutConstants

/-! A finite coefficient formula with no residual logarithmic integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

def coeff (k : ℕ) : ℝ :=
  k.factorial * ((2 : ℝ) ^ (k+1) - 1) * evenZeta (k/2)

theorem coeff_even {k : ℕ} (hk : Even k) : moment k 0 = coeff k := by
  obtain ⟨i,rfl⟩ := hk
  rw [← two_mul,even_origin,coeff]
  rw [show 2*i/2 = i by omega]

def anti (n : ℕ) (a : ℝ) :=
  main n a + ∑ k ∈ Finset.range (n+1), coeff k *
    ((a ^ (n-k) - (-a) ^ (n-k)) * n.choose k)

theorem anti_odd {n : ℕ} (hn : Odd n) (a : ℝ) : oddPart n a = anti n a := by
  unfold oddPart tail anti
  rw [add_sub_assoc,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : Even k
  · rw [coeff_even h]
    ring
  have hh : Even (n-k) := by
    rw [Nat.even_iff] at h ⊢
    rw [Nat.odd_iff] at hn
    omega
  rw [hh.neg_pow]
  ring

def closedValue (n : ℕ) (x y : ℝ) := (anti n (x+y) + anti n (x-y)) / x

theorem closed_value {n : ℕ} (hn : Odd n) (x y : ℝ) :
    value n x y = closedValue n x y := by
  rw [value,closedValue,anti_odd hn,anti_odd hn]

theorem one_checked (x y : ℝ) (hx : 0 < x) :
    closedValue 1 x y = x^2 / 6 + y^2 / 2 + 2 * Real.pi ^ 2 / 3 := by
  rw [← closed_value odd_one,← evaluate odd_one hx]
  simpa only [pow_one] using fourMarkedNormalizedGap_firstMoment x y

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
