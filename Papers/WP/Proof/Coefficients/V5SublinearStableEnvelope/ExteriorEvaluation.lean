import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.AllocationEvaluation
import Papers.WP.Proof.Local.SourceRootFunctional.SublinearTail

/-! Actual evaluation of the normalized exterior factors and carrier
factor in Appendix S. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace WP.V5.Stage1.SublinearEnvelope

open Set Finset WP.Analysis WP.Geometry WP.External WP.V5.DenseGeometry
open WP.V5.Stage1.GraphCoefficient WP.V5.RootFunctional WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

private lemma forced_cusps_of_stable (D : ComplementaryAllocation) {i : Fin D.blocks}
    (hi : i ∈ D.stableVertices) : forcedCusps D i = 0 := by
  have ht := (mem_filter.mp hi).2
  have hOne : i ∉ D.oneLeaves := by
    intro h
    obtain ⟨hg, hp⟩ := (mem_filter.mp h).2
    simp [topologicalIndex, hg, hp] at ht
  have hTwo : i ∉ D.twoVertices := by
    intro h
    obtain ⟨hg, hp⟩ := (mem_filter.mp h).2
    simp [topologicalIndex, hg, hp] at ht
  simp [forcedCusps, hOne, hTwo]

private lemma forced_unstable_le (D : ComplementaryAllocation) (P : PsiTheory)
    {i : Fin D.blocks} (hi : i ∉ D.stableVertices)
    {y C : ℝ} (hy : 0 < y)
    (h₁ : markedF P 0 1 y ≤ C * y ^ 2) (h₂ : markedF P 0 2 y ≤ C * y) :
    markedF P (D.genus i) (D.degree i) y / y ^ forcedCusps D i ≤ C := by
  have hv : ¬ 1 ≤ D.topologicalIndex i := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hp := D.degree_pos i
  unfold topologicalIndex at hv
  obtain ⟨hg, hdeg | hdeg⟩ : D.genus i = 0 ∧ (D.degree i = 1 ∨ D.degree i = 2) := by omega
  · simpa [forcedCusps, ComplementaryAllocation.oneLeaves, ComplementaryAllocation.twoVertices,
      hg, hdeg] using (div_le_iff₀ (pow_pos hy 2)).mpr h₁
  · simpa [forcedCusps, ComplementaryAllocation.oneLeaves, ComplementaryAllocation.twoVertices,
      hg, hdeg] using (div_le_iff₀ hy).mpr h₂

/-- Root and exterior evaluations divided by the actual parent. Each
unstable factor is divided by its exact forced cusp power. The shift cost
for operating at y is restricted to the exterior stable complexity. -/
theorem allocation_exterior_evaluation_bound (P : PsiTheory) (a : ℝ)
    (ha : a ∈ Ico 0 xCritical) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ (D : ComplementaryAllocation),
      D.carrierComplexity.toNat + 2 ≤ D.g → ∀ x y : ℝ,
      x ∈ Icc 0 a → y ∈ Icc 0 a → 0 < x → 0 < y →
      (markedF P (D.genus D.root) (D.degree D.root) x *
        (∏ i ∈ univ.erase D.root,
          markedF P (D.genus i) (D.degree i) y / y ^ forcedCusps D i)) /
        markedF P D.g 1 x ≤
        C ^ (3 * (D.carrierComplexity.toNat + D.blocks) + D.stableVertices.card + 2 +
          (if y = x then 0 else 5 * (D.outsideTopology.toNat + (D.stableVertices.card - 1))) +
          D.blocks) * Real.sqrt (D.stableVertices.card : ℝ) *
        ((∏ i ∈ D.stableVertices, ((complexity (D.genus i) (D.degree i) - 1).factorial : ℝ)) /
          ((2 * D.g - 2).factorial : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hstable⟩ := allocation_stable_evaluation_bound P a ha
  obtain ⟨U, hU, hunstable⟩ := unstable_factor_bounds P a ha
  let C := max C₀ U
  have hC : 4 ≤ C := hC₀.trans (le_max_left _ _)
  have hC₁ : 1 ≤ C := by linarith
  have hCpos : 0 < C := by linarith
  refine ⟨C, hC, ?_⟩
  intro D hg x y hx hy hx0 hy0
  let s := (univ : Finset (Fin D.blocks)).erase D.root
  let E := 3 * (D.carrierComplexity.toNat + D.blocks) + D.stableVertices.card + 2 +
    (if y = x then 0 else 5 * (D.outsideTopology.toNat + (D.stableVertices.card - 1)))
  let A (i : Fin D.blocks) := markedF P (D.genus i) (D.degree i) y
  have hxC : x ∈ Ioo 0 xCritical := ⟨hx0, hx.2.trans_lt ha.2⟩
  have hyC : y ∈ Ioo 0 xCritical := ⟨hy0, hy.2.trans_lt ha.2⟩
  have hA (i : Fin D.blocks) : 0 ≤ A i :=
    (marked_real_positive P _ _ (D.degree_pos i) _ hyC).le
  have hRoot : 0 ≤ markedF P (D.genus D.root) (D.degree D.root) x :=
    (marked_real_positive P _ _ (D.degree_pos _) _ hxC).le
  have hParent : 0 < markedF P D.g 1 x := marked_real_positive P _ _ (by omega) _ hxC
  have hOutProd :
      (∏ i ∈ s, A i / y ^ forcedCusps D i) ≤
        C ^ D.blocks * ∏ i ∈ D.stableVertices.erase D.root, A i := by
    have hpoint (i : Fin D.blocks) :
        A i / y ^ forcedCusps D i ≤ C * (if i ∈ D.stableVertices then A i else 1) := by
      by_cases hs : i ∈ D.stableVertices
      · rw [ite_eq_left hs, forced_cusps_of_stable D hs, pow_zero, div_one]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC₁ (hA i)
      · simp only [hs, ite_false, mul_one]
        exact (forced_unstable_le D P hs hy0 (hunstable y hy).1.2 (hunstable y hy).2.2).trans
          (le_max_right _ _)
    have hS : s.filter (fun i => i ∈ D.stableVertices) = D.stableVertices.erase D.root := by
      ext i
      simp [s, and_comm]
    calc
      _ ≤ ∏ i ∈ s, C * (if i ∈ D.stableVertices then A i else 1) :=
        prod_le_prod₀ (fun i _ => div_nonneg (hA i) (pow_nonneg hy0.le _)) (fun i _ => hpoint i)
      _ = C ^ s.card * ∏ i ∈ D.stableVertices.erase D.root, A i := by
        rw [prod_mul_distrib, prod_const, ← prod_filter, hS]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hC₁ ((Finset.card_le_card (subset_univ s)).trans_eq (by simp)))
        (prod_nonneg fun i _ => hA i)
  let B (i : Fin D.blocks) :=
    markedF P (D.genus i) (D.degree i) (if i = D.root then x else y)
  have hroot_mem : D.root ∈ D.stableVertices := mem_filter.mpr
    ⟨mem_univ _, D.root_stable_before_cusps⟩
  have hMix : markedF P (D.genus D.root) (D.degree D.root) x *
      (∏ i ∈ D.stableVertices.erase D.root, A i) = ∏ i ∈ D.stableVertices, B i := by
    rw [← prod_erase_mul D.stableVertices B hroot_mem]
    have hOutside : (∏ i ∈ D.stableVertices.erase D.root, B i) =
        ∏ i ∈ D.stableVertices.erase D.root, A i := by
      apply prod_congr rfl
      intro i hi
      simp [B, A, ne_of_mem_erase hi]
    rw [hOutside]
    simp [B, mul_comm]
  let T := (∏ i ∈ D.stableVertices, ((complexity (D.genus i) (D.degree i) - 1).factorial : ℝ)) /
    ((2 * D.g - 2).factorial : ℝ)
  have hT : 0 ≤ T := div_nonneg (prod_nonneg (fun _ _ => by positivity)) (by positivity)
  have hPower :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith : 0 ≤ C₀) (le_max_left C₀ U) E) (Real.sqrt_nonneg (D.stableVertices.card : ℝ))
  change (markedF P (D.genus D.root) (D.degree D.root) x *
    ∏ i ∈ s, A i / y ^ forcedCusps D i) / markedF P D.g 1 x ≤
      C ^ (E + D.blocks) * Real.sqrt (D.stableVertices.card : ℝ) * T
  calc
    _ ≤ (markedF P (D.genus D.root) (D.degree D.root) x *
        (C ^ D.blocks * ∏ i ∈ D.stableVertices.erase D.root, A i)) / markedF P D.g 1 x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hOutProd hRoot) hParent.le
    _ = C ^ D.blocks * ((∏ i ∈ D.stableVertices, B i) / markedF P D.g 1 x) := by
      rw [← hMix]
      ring
    _ ≤ C ^ D.blocks * (C₀ ^ E * Real.sqrt (D.stableVertices.card : ℝ) * T) :=
      mul_le_mul_of_nonneg_left (hstable D hg x y hx hy hx0 hy0) (by positivity)
    _ ≤ C ^ D.blocks * (C ^ E * Real.sqrt (D.stableVertices.card : ℝ) * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPower hT) (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- The geometric carrier factor of (S.7), with its exact WP volume,
is bounded by the factorial evaluation at zero. -/
theorem wp_carrier_prefactor_bound (P : PsiTheory) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : WeilPeterssonGeometry P) (D : ComplementaryAllocation),
      ((2 * Real.pi ^ 2) ^ ((D.selfPairs : ℤ) - D.slots) / (D.carrierCusps.factorial : ℝ)) *
        (cuspVolume G D.carrierGenus (D.carrierCusps + D.slots) /
          (2 * Real.pi ^ 2) ^ dimension D.carrierGenus (D.carrierCusps + D.slots)) ≤
        C ^ (D.carrierComplexity.toNat + 1) * ((D.carrierComplexity.toNat - 1).factorial : ℝ) := by
  obtain ⟨C, hC, hvolume⟩ := normalized_volume_factorial_bound P
  refine ⟨C, hC, ?_⟩
  intro G D
  have hs : Stable D.carrierGenus (D.carrierCusps + D.slots) := by
    have h := D.carrier_stable
    unfold Stable
    omega
  have hc : complexity D.carrierGenus (D.carrierCusps + D.slots) = D.carrierComplexity.toNat := by
    unfold complexity carrierComplexity
    omega
  have hslots : (D.selfPairs : ℤ) ≤ D.slots := by
    have h := D.slot_budget
    omega
  have hp : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by
    have h := Real.pi_gt_three
    nlinarith
  have hcoef : (2 * Real.pi ^ 2) ^ ((D.selfPairs : ℤ) - D.slots) /
      (D.carrierCusps.factorial : ℝ) ≤ 1 :=
    (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos D.carrierCusps)).trans
      (zpow_le_one_of_nonpos₀ hp (sub_nonpos.mpr hslots))
  have hV : 0 ≤ cuspVolume G D.carrierGenus (D.carrierCusps + D.slots) /
      (2 * Real.pi ^ 2) ^ dimension D.carrierGenus (D.carrierCusps + D.slots) := by
    unfold cuspVolume wpVolume
    positivity
  refine (mul_le_of_le_one_left hV hcoef).trans ?_
  rw [cuspVolume_eq_volumeModel P G _ _ hs]
  simpa only [physicalP, hc] using hvolume D.carrierGenus (D.carrierCusps + D.slots) hs

end WP.V5.Stage1.SublinearEnvelope
