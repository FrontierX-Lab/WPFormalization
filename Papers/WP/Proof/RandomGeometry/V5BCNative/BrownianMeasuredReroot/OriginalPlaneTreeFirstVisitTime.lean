import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDyckContour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! The uniform vertex's first-visit time is controlled by the exact
original Dyck height. This is the finite counting identity behind
passage from uniform vertices to uniform contour times. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep

/-- Height of the original plane contour after a specified prefix. -/
def planeDyckPrefixHeight (w : DyckWord) (i : ℕ) : ℕ :=
  (w.toList.take i).count U - (w.toList.take i).count D

private theorem count_steps (l : List DyckStep) : l.count U + l.count D = l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    cases d
    · simp
      omega
    · simp
      omega

/-- If the first (k) upwards visits have occurred by rank (i),
then (i) is (2k) minus the true height at that rank. -/
theorem planeDyckPrefixRank_eq (w : DyckWord) (i : ℕ) (hi : i ≤ w.toList.length) :
    i + planeDyckPrefixHeight w i = 2 * (w.toList.take i).count U := by
  have hSum := count_steps (w.toList.take i)
  rw [List.length_take,Nat.min_eq_left hi] at hSum
  have hDyck := w.count_D_le_count_U i
  unfold planeDyckPrefixHeight
  omega

/-- At a first-visit rank the normalized contour time differs from
the corresponding normalized vertex rank by at most the height term
and the one-vertex normalization term. -/
theorem planeDyck_firstVisit_timeError (w : DyckWord) (i k : ℕ)
    (hi : i ≤ w.toList.length) (hk : (w.toList.take i).count U = k)
    (hk' : k ≤ w.semilength) (hN : 0 < w.semilength) :
    |(i : ℝ) / (2 * w.semilength) - (k : ℝ) / (w.semilength + 1)| ≤
      (planeDyckPrefixHeight w i : ℝ) / (2 * w.semilength) + 1 / (w.semilength + 1) := by
  let n : ℝ := w.semilength
  let h : ℝ := planeDyckPrefixHeight w i
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast hN
  have hh : 0 ≤ h := by
    dsimp only [h]
    positivity
  have hkR : (k : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast hk'
  have hk₀ : 0 ≤ (k : ℝ) := by positivity
  have he := planeDyckPrefixRank_eq w i hi
  rw [hk] at he
  have heR : (i : ℝ) + h = 2 * (k : ℝ) := by
    dsimp only [h]
    exact_mod_cast he
  have hAlgebra :
      (i : ℝ) / (2*n) - (k : ℝ) / (n+1) = (k : ℝ) / (n*(n+1)) - h / (2*n) := by
    have hn' : n ≠ 0 := hn.ne'
    have hp : n+1 ≠ 0 := by positivity
    have hi' : (i : ℝ) = 2*(k : ℝ)-h := by linarith only [heR]
    rw [hi']
    field_simp [hn',hp]
    ring
  have hA₀ : 0 ≤ (k : ℝ) / (n*(n+1)) := by positivity
  have hA : (k : ℝ) / (n*(n+1)) ≤ 1 / (n+1) := by
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (div_le_iff₀ hn).mpr (by simpa using hkR)
  have hB₀ : 0 ≤ h / (2*n) := by positivity
  change |(i : ℝ) / (2*n) - (k : ℝ)/(n+1)| ≤ h/(2*n) + 1/(n+1)
  rw [hAlgebra]
  have h1 : 0 ≤ (1 : ℝ) / (n+1) := by positivity
  exact abs_le.mpr ⟨by linarith only [hA₀,h1],by linarith only [hA,hB₀]⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
