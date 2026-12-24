import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVEndpoint

/-! The merge, handle and two ordered splittings at the second power. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

def jetSeparating (P : PsiTheory) (g u : ℕ) :=
  ∑ j ∈ Finset.range (g + 1),
    (q P j 0 * rawJetB P (g - j) u + rawJetB P j u * q P (g - j) 0)

theorem child_two_mark (P : PsiTheory) {g : ℕ} (hg : 1 ≤ g) (u : ℕ) :
    normalizedChildren P g 2 [u] 0 =
      (2 * (u : ℝ) + 1) * q P g (u + 1) +
      1 / 2 * rawJetC P (g - 1) u + 1 / 2 * jetSeparating P g u := by
  have hb (j) : normalized P j [0,u] 0 = rawJetB P j u :=
    normalized_perm P j (List.Perm.swap u 0 []) 0
  have hc : normalized P (g - 1) [0,0,u] 0 = rawJetC P (g - 1) u :=
    normalized_perm P _
      ((List.Perm.cons 0 (List.Perm.swap u 0 [])).trans (List.Perm.swap u 0 [0])) 0
  rw [normalizedChildren_as_normInt]
  norm_num [normInt, show g ≠ 0 by omega,
    show 1 ≤ (2 : ℤ) + u by omega, show ((2 : ℤ) + u).toNat - 1 = u + 1 by omega,
    show ({0} : Finset ℕ).powerset = {∅,{0}} by decide,
    selected, Finset.range_one, q, hb, hc, jetSeparating]

theorem projected_two_mark (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) (u : ℕ) :
    F g (fun v => normalized P g [u,v] 0) 2 =
      (2 * (u : ℝ) + 1) * q P g (u + 1) +
      1 / 2 * rawJetC P (g - 1) u + 1 / 2 * jetSeparating P g u := by
  by_cases hu : u + 2 ≤ 3 * g - 1
  · rw [projected P hg hu]
    exact child_two_mark P (by omega) u
  have hx : jetSeparating P g u = 0 := by
    unfold jetSeparating
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    have h₀ : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
    have hh : q P j 0 * rawJetB P (g - j) u = 0 := by
      by_cases hz : j = 0
      · rw [hz, h₀, zero_mul]
      rw [rawJetB_excess P (g - j) u (by omega), mul_zero]
    rw [hh, zero_add]
    by_cases hz : g - j = 0
    · rw [hz, h₀, mul_zero]
    rw [rawJetB_excess P j u (by omega), zero_mul]
  rw [hx, rawJetC_excess P (g - 1) u (by omega), q,
    normalized_excess P g [u + 1] 0 (by simp [dimension]; omega)]
  simp only [mul_zero, add_zero]
  unfold F
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  rw [normalized_excess P g _ 0 (by simp [dimension]; omega), mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
