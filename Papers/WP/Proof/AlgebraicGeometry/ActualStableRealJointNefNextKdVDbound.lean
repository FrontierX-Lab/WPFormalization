import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVPositive

/-! Two-sided bounds for the projected third derivative by a projected first derivative. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

theorem projected_product_nonneg (P : PsiTheory) (g i : ℕ) :
    0 ≤ F g (jetProduct P g) (i - 1) := by
  simp only [F, jetProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro h _
  have hp := projectedB_nonneg P (g - h) i
  unfold projectedB at hp
  rw [← jetF_reduce (g := g) (by omega)
    (fun k hk => rawJetB_excess P (g - h) k (by omega))] at hp
  have hh := mul_nonneg
    (normalized_nonneg_nonempty P h [0,0] (by simp) 0 ⟨le_rfl,y₀_pos.le⟩) hp
  simp only [F, Finset.mul_sum] at hh
  apply le_trans hh
  apply Finset.sum_le_sum
  intro j _
  unfold rawJetB
  exact le_of_eq (by ring)

theorem projectedD_upper (P : PsiTheory) (g i : ℕ) (hi : 2 ≤ i) :
    projectedD P g i ≤ 24 * projectedB P g (i + 1) := by
  by_cases hg : g = 0
  · rw [projectedD_excess P (by omega), projectedB_excess P (by omega), mul_zero]
  have he : projectedD P g i =
      24 * projectedB P g (i + 1) -
      12 * F g (fun k => normalized P g [k,1] 0) (i - 1) -
      12 * F g (jetProduct P g) (i - 1) := by
    simp only [projectedD, projectedB, F, rawJetD_reduced, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show i - 1 + j + 1 = i + 1 - 1 + j by omega]
    ring
  rw [he]
  have hp : 0 ≤ F g (fun k => normalized P g [k,1] 0) (i - 1) :=
    projected_descendant_nonneg P (g := g) (h := g) [1] _
      (by simp [complexity]; omega) (by simp [dimension])
  linarith only [hp, projected_product_nonneg P g i]

theorem projectedD_lower (P : PsiTheory) (g i : ℕ) (hi : 2 ≤ i) :
    -(12 * projectedB P g (i + 1)) ≤ projectedD P g i := by
  by_cases hg : g = 0
  · rw [projectedD_excess P (by omega), projectedB_excess P (by omega), mul_zero, neg_zero]
  have he : projectedD P g i = 24 * F g (jetProduct P g) (i - 1) -
      12 * projectedB P g (i + 1) +
      6 * F g (fun k => normalized P (g - 1) [k,0,0,0] 0) (i - 1) := by
    simp only [projectedD, projectedB, F, rawJetD_positive_terms, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ite_eq_right hg]
    apply Finset.sum_congr rfl
    intro j _
    rw [show i - 1 + j + 1 = i + 1 - 1 + j by omega]
    ring
  rw [he]
  have hp : 0 ≤ F g (fun k => normalized P (g - 1) [k,0,0,0] 0) (i - 1) :=
    projected_descendant_nonneg P (g := g) (h := g - 1) [0,0,0] _
      (by simp [complexity]) (by simp [dimension]; omega)
  linarith only [hp, projected_product_nonneg P g i]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
