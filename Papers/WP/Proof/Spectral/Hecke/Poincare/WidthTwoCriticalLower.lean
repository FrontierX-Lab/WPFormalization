import Papers.WP.Proof.Spectral.Hecke.Poincare.WidthTwoInducedWeights
import Papers.WP.Proof.Spectral.Hecke.Poincare.WidthTwoInducedMass
import Papers.WP.Proof.Spectral.Hecke.Poincare.HeckeInteriorPressure

/-! Arbitrarily fine, length-conserving induced intervals at width two
produce finite divergent word families. The same finite families persist
when the width increases slightly. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter Set
open scoped Topology

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving

private theorem exists_finite_widthTwo_family {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    ∃ (n : ℕ) (_hn : 0 < n) (B : Finset (BlockLevel n)),
      1 < ∑ b ∈ B, conePoincareWeight 2 s (flattenBlocks b.val) := by
  let a := (16:ℝ)^(-s)
  let q := (9:ℝ)^(1-s)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
  have hGrowth := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (2/a)
  obtain ⟨n,hn,hTime⟩ := ((eventually_gt_atTop (0:ℕ)).and hGrowth).exists
  have hG : 2 < a*q^n := by
    have h := (div_lt_iff₀ ha).mp hTime
    rwa [mul_comm] at h
  have hMass : HasSum (fun b : BlockLevel n => widthTwoLength b.val) 1 := by
    simpa only [widthTwoLength,one_mul,coneIntervalLength_one] using hasSum_blockLevel_length 1 PositiveConeMap.one n
  obtain ⟨B,hB⟩ := (hMass.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))).exists
  have hB' : (1/2:ℝ) < ∑ b ∈ B, widthTwoLength b.val := hB
  have hP : a*q^n * (∑ b ∈ B, widthTwoLength b.val) ≤
      ∑ b ∈ B, conePoincareWeight 2 s (flattenBlocks b.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    have hne : b.val ≠ [] := by
      intro h
      have h₀ := b.property
      rw [h,List.length_nil] at h₀
      omega
    have h := widthTwoWeight_ge_length hs hs₁ b.val hne
    rwa [b.property] at h
  refine ⟨n,hn,B,?_⟩
  calc
    1 = 2*(1/2:ℝ) := by norm_num
    _ < 2*(∑ b ∈ B, widthTwoLength b.val) := mul_lt_mul_of_pos_left hB' two_pos
    _ ≤ a*q^n * (∑ b ∈ B, widthTwoLength b.val) := mul_le_mul_of_nonneg_right hG.le (by linarith)
    _ ≤ _ := hP

theorem hecke_exponent_widthTwo (s : ℝ) (hs : 0 ≤ s) (hs₁ : s < 1) :
    s ≤ heckeExponent 2 := by
  obtain ⟨n,hn,B,hB⟩ := exists_finite_widthTwo_family hs hs₁
  exact heckeExponent_ge_of_not_converges (hecke_convergence_nonempty (le_refl (2:ℝ)))
    (not_poincare_of_finite_induced_block_sum (le_refl (2:ℝ)) hs hn B hB)

theorem heckeExponent_two_eq_one : heckeExponent 2 = 1 := by
  refine le_antisymm (hecke_exponent_le_one (le_refl (2:ℝ))) ?_
  by_contra! h
  have hm : max (1/2:ℝ) (heckeExponent 2) < 1 := max_lt_iff.2 ⟨by norm_num,h⟩
  obtain ⟨s,hs,hs₁⟩ := exists_between hm
  have hs' : (1/2:ℝ) < s := (le_max_left _ _).trans_lt hs
  exact ((le_max_right _ _).trans_lt hs).not_ge (hecke_exponent_widthTwo s (by linarith) hs₁)

private theorem widthTwo_family_persists {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    ∀ᶠ w in 𝓝[Ici (2:ℝ)] 2, s ≤ heckeExponent w := by
  obtain ⟨n,hn,B,hB⟩ := exists_finite_widthTwo_family hs hs₁
  let W (w : ℝ) (b : BlockLevel n) := conePoincareWeight w s (flattenBlocks b.val)
  have hCont (b : BlockLevel n) : ContinuousAt (fun w : ℝ => W w b) 2 :=
    (continuous_wordSize (flattenBlocks b.val)).continuousAt.rpow_const
      (Or.inl (wordSize_pos (le_refl (2:ℝ)) _).ne')
  have hTotal (T : Finset (BlockLevel n)) : ContinuousAt (fun w : ℝ => ∑ b ∈ T, W w b) 2 := by
    classical
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousAt_const
    | @insert b T hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hCont b).add ih
  have hDom : ∀ᶠ w : ℝ in 𝓝[Ici (2:ℝ)] 2, 2 ≤ w := self_mem_nhdsWithin
  have hE : ∀ᶠ w : ℝ in 𝓝[Ici (2:ℝ)] 2, 1 < ∑ b ∈ B, W w b :=
    ((hTotal B).eventually (lt_mem_nhds hB)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hDom,hE] with w hw hL
  exact heckeExponent_ge_of_not_converges (hecke_convergence_nonempty hw)
    (not_poincare_of_finite_induced_block_sum hw hs hn B hL)

theorem heckeExponent_continuousWithinAt_two :
    ContinuousWithinAt heckeExponent (Ici (2:ℝ)) 2 := by
  change Tendsto heckeExponent (𝓝[Ici (2:ℝ)] 2) (𝓝 (heckeExponent 2))
  rw [heckeExponent_two_eq_one]
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨s,hs,hs₁⟩ := exists_between (max_lt_iff.2 ⟨ha,show (1/2:ℝ) < 1 by norm_num⟩)
    have hs' : 1/2 < s := (le_max_right _ _).trans_lt hs
    filter_upwards [widthTwo_family_persists (show 0 ≤ s by linarith) hs₁] with w hw
    exact ((le_max_left _ _).trans_lt hs).trans_le hw
  · intro a ha
    filter_upwards [self_mem_nhdsWithin (a := (2:ℝ)) (s := Ici 2)] with w hw
    have hw' : 2 ≤ w := hw
    exact (hecke_exponent_le_one hw').trans_lt ha

#print axioms heckeExponent_two_eq_one
#print axioms heckeExponent_continuousWithinAt_two

end WP.V5.Spectral.HeckePoincareProof
