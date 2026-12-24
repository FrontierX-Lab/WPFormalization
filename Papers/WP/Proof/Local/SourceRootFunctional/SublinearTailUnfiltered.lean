import Papers.WP.Proof.Local.SourceRootFunctional.SublinearTail

/-! The unfiltered label sum and the fixed-carrier scale of Appendix S. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.RootFunctional

open Finset Filter WP.External WP.V5.Task2.CriticalMoving
open scoped Asymptotics BigOperators Classical Topology

universe u v

/-- The sum of feasible full factorial indices leaves exactly the base deficit.
Each full index is nonnegative, so their maximum leaves at least this deficit. -/
theorem baseDeficit_le_labelledDeficit (D : ComplementaryAllocation) (m : Fin D.blocks →₀ ℕ)
    (hm : m ∈ finsuppAntidiag univ (D.n - D.carrierCusps))
    (hs : ∀ i, Stable (D.genus i) (D.degree i + m i)) :
    D.baseDeficit ≤ labelledDeficit D m := by
  let f (i : Fin D.blocks) : ℤ := D.topologicalIndex i + (m i : ℤ) - 1
  have hnonneg (i : Fin D.blocks) : 0 ≤ f i := by
    have hi := hs i
    unfold Stable at hi
    dsimp [f, ComplementaryAllocation.topologicalIndex]
    omega
  have hSlots : (∑ i, (D.degree i : ℤ)) + 2 * D.selfPairs = D.slots := by
    exact_mod_cast D.slot_budget
  have hCusps : (∑ i, (m i : ℤ)) + D.carrierCusps = D.n := by
    have ha : D.carrierCusps ≤ D.n := by have h := D.cusp_budget; omega
    have h : (∑ i, m i) + D.carrierCusps = D.n := by
      rw [(mem_finsuppAntidiag.mp hm).1, Nat.sub_add_cancel ha]
    exact_mod_cast h
  have hsum : (∑ i, f i) = 2 * (D.g : ℤ) + D.n - 3 - D.baseDeficit := by
    simp only [f, ComplementaryAllocation.topologicalIndex, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [D.genus_budget]
    unfold ComplementaryAllocation.baseDeficit ComplementaryAllocation.carrierComplexity
    omega
  unfold labelledDeficit
  apply le_sub_comm.mpr
  apply Finset.max'_le
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  rw [← hsum]
  exact Finset.single_le_sum (fun k _ => hnonneg k) hi

private theorem one_le_baseDeficit (D : ComplementaryAllocation) : 1 ≤ D.baseDeficit := by
  have hCarrier := D.carrier_stable
  have hBlocks := D.root.isLt
  unfold ComplementaryAllocation.baseDeficit ComplementaryAllocation.carrierComplexity
  omega

theorem labelledDeficit_nonneg (D : ComplementaryAllocation) (m : Fin D.blocks →₀ ℕ)
    (hm : m ∈ finsuppAntidiag univ (D.n - D.carrierCusps))
    (hs : ∀ i, Stable (D.genus i) (D.degree i + m i)) :
    0 ≤ labelledDeficit D m :=
  (zero_le_one.trans (one_le_baseDeficit D)).trans (baseDeficit_le_labelledDeficit D m hm hs)

/-- A threshold at most the base deficit keeps every stable label allocation
with its original WP weight. -/
theorem sublinearTailWeight_of_le_baseDeficit (D : ComplementaryAllocation) (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (r : ℕ) (hr : (r : ℤ) ≤ D.baseDeficit) :
    sublinearTailWeight D P G r =
      ∑ m ∈ finsuppAntidiag univ (D.n - D.carrierCusps),
        if ∀ i, Stable (D.genus i) (D.degree i + m i) then
          ((D.n.factorial : ℝ) /
            ((D.carrierCusps.factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))) *
            (cuspVolume G D.carrierGenus (D.carrierCusps + D.slots) *
              ∏ i, cuspVolume G (D.genus i) (D.degree i + m i)) / cuspVolume G D.g D.n
        else 0 := by
  unfold sublinearTailWeight
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hs : ∀ i, Stable (D.genus i) (D.degree i + m i)
  · rw [ite_eq_left ⟨hs, hr.trans (baseDeficit_le_labelledDeficit D m hm hs)⟩, ite_eq_left hs]
  · rw [ite_eq_right (fun h => hs h.1), ite_eq_right hs]

/-- At threshold zero, (S.7) is the full fixed-carrier sum. -/
theorem sublinearTailWeight_zero (D : ComplementaryAllocation) (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    sublinearTailWeight D P G 0 =
      ∑ m ∈ finsuppAntidiag univ (D.n - D.carrierCusps),
        if ∀ i, Stable (D.genus i) (D.degree i + m i) then
          ((D.n.factorial : ℝ) /
            ((D.carrierCusps.factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))) *
            (cuspVolume G D.carrierGenus (D.carrierCusps + D.slots) *
              ∏ i, cuspVolume G (D.genus i) (D.degree i + m i)) / cuspVolume G D.g D.n
        else 0 :=
  sublinearTailWeight_of_le_baseDeficit D P G 0 (zero_le_one.trans (one_le_baseDeficit D))

/-- Threshold one still gives the full fixed-carrier sum. -/
theorem sublinearTailWeight_one_eq_zero (D : ComplementaryAllocation) (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) :
    sublinearTailWeight D P G 1 = sublinearTailWeight D P G 0 := by
  rw [sublinearTailWeight_of_le_baseDeficit D P G 1 (one_le_baseDeficit D),
    sublinearTailWeight_zero]

/-- For fixed carrier complexity at least two, the remaining power of the
density makes the expression in (S.12) little-o of the microscopic scale. -/
theorem sublinear_fixed_carrier_scale_isLittleO {ι : Type*} {l : Filter ι}
    (g n : ι → ℕ) (m : ℕ) (hm : 2 ≤ m)
    (hDensity : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) l (𝓝 0)) :
    (fun i => ((n i : ℝ) ^ 2 / (g i : ℝ)) * ((n i : ℝ) / (g i : ℝ)) ^ (m - 1))
      =o[l] (fun i => (n i : ℝ) ^ 2 / (g i : ℝ)) := by
  have hPow : Tendsto (fun i => ((n i : ℝ) / (g i : ℝ)) ^ (m - 1)) l (𝓝 0) := by
    simpa only [zero_pow (show m - 1 ≠ 0 by omega)] using hDensity.pow (m - 1)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hPow.eventually (Metric.ball_mem_nhds (0 : ℝ) hc)] with i hi
  rw [dist_zero_right] at hi
  rw [norm_mul, mul_comm c]
  exact mul_le_mul_of_nonneg_left hi.le (norm_nonneg _)

end WP.V5.RootFunctional
