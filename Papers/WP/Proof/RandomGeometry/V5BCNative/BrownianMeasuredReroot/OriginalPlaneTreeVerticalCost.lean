import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVerticalSafe

/-! No measurability of the events is required. Every fixed tail
intersection has outer measure zero, which suffices to let the fine mesh
shrink. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison Boltzmann
variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}

theorem ae_limited (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    (A : ℝ) {b : ℝ} (hb : 1 / 2 < b) :
    ∀ᵐ p ∂observedLaw μ, ∀ᶠ j : ℕ in atTop, limited p A j (b ^ j) := by
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := ha₀.trans hab
  have ha₁ : a / b < 1 := (div_lt_one hb₀).mpr hab
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
    (ae_mesh_projection hφ hμ ha)] with p hp
  obtain ⟨C, _, hC⟩ := hp (4 * A)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ha₁).const_mul C
  rw [mul_zero] at ht
  filter_upwards [hC, ht.eventually (gt_mem_nhds zero_lt_one)] with j hj he s t hd
  refine (hj s t hd).trans ?_
  change C * (a / b) ^ j < 1 at he
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at he
  exact he.le

private theorem ae_no_tail (ν : Measure Observation) [IsFiniteMeasure ν]
    (E : ℕ → Set Observation) {K c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (he : ∀ᶠ j in atTop, ν.real (E j) ≤ K * c ^ j) :
    ∀ᵐ p ∂ν, ¬∀ᶠ j in atTop, p ∈ E j := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').const_mul K
  rw [mul_zero] at ht
  have hh : ∀ᵐ p ∂ν, ∀ N : ℕ, p ∉ ⋂ j ≥ N, E j := by
    apply ae_all_iff.mpr
    intro N
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq]
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
    filter_upwards [he, eventually_ge_atTop N] with j hj hj'
    exact (measureReal_mono (iInter₂_subset j hj')).trans hj
  filter_upwards [hh] with p hp hh'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh'
  exact hp N (mem_iInter₂.mpr hN)

theorem ae_vertical_layer (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {A R T τ K c : ℝ} {k : ℕ} (hA : 0 < A) (hτ : 0 < τ) (hτ' : τ < 2)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ᶠ j : ℕ in atTop, ∃ B : ℕ, ∀ᶠ l in atTop, ∀ᶠ n in atTop,
      empirical (φ n) {x | verticalFailure A k j B (T * τ ^ j) l (φ n) x} ≤ K * c ^ j) :
    ∀ᵐ p ∂observedLaw μ, A⁻¹ < p.1.2 (0, p.2) → p.1.2 (0, p.2) < A → limited p A k R →
      dist (proj p.1 0) (proj p.1 p.2) ≤ p.1.2 (0, p.2) + 2 * R := by
  have hlt : 1 / 2 < 1 / τ := one_div_lt_one_div_of_lt hτ hτ'
  obtain ⟨b, hb, hb'⟩ := exists_between hlt
  have hb₀ : 0 < b := by linarith
  have htb : τ * b < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hτ).mp hb'
  let E := fun j : ℕ => largeDifference A k j (T * τ ^ j) R (b ^ j)
  have he : ∀ᶠ j in atTop, (observedLaw μ).real (E j) ≤ K * c ^ j := by
    filter_upwards [h] with j hj
    obtain ⟨B, hB⟩ := hj
    exact largeDifference_bound hφ hμ hA (by positivity) (by positivity) hB
  filter_upwards [ae_no_tail _ E hc hc' he, ae_limited hφ hμ A hb] with p hp hl hd hd' hR
  by_contra! hbad
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) htb).const_mul T
  rw [mul_zero] at ht
  have h₀ := tendsto_const_nhds (x := p.1.2 (0, p.2) + 2 * R) |>.add ht
  rw [add_zero] at h₀
  apply hp
  filter_upwards [hl, h₀.eventually (gt_mem_nhds hbad)] with j hj hcost
  refine ⟨hd, hd', hR, hj, ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact hcost

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
