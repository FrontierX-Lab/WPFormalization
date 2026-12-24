import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalApply
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalExpectation

/-! First take the fine mesh limit at fixed coarse scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open Mark

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

private theorem scale_layer {k j : ℕ} (hk : 1 ≤ k) (hj : k ≤ j)
    {a d : ℝ} (ha : 0 < a) (he : (((2 ^ j : ℕ) : ℝ) + 1) * a = d) :
    (2 : ℕ) ^ (j - k) + 2 ^ (j - k) ≤ 2 ^ j + 1 ∧
      ((2 ^ (j - k) : ℕ) : ℝ) * a ≤ d / 2 ^ k := by
  have he' : (2 : ℕ) ^ (j - k) * 2 ^ k = 2 ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  constructor
  · have h : (2 : ℕ) ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (show (0 : ℕ) < 2 by decide) hk)
    rw [← mul_two]
    exact (Nat.mul_le_mul_left _ h).trans (he'.le.trans (Nat.le_succ _))
  · rw [le_div_iff₀ (by positivity), mul_right_comm, ← he]
    have hp : ((2 ^ (j - k) : ℕ) : ℝ) * 2 ^ k = ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast he'
    rw [hp]
    linarith

theorem ae_layer (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {A : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {K c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ᶠ j : ℕ in atTop, localMass (observedLaw μ) A k j ≤ K * (2 * c) ^ j) :
    ∀ᵐ ω : Observed ∂observedLaw μ, let d := ω.1.2 ((0 : I), ω.2)
      A⁻¹ ≤ d → d ≤ A → 0 < d → ∀ R : ℝ,
      (∀ x y : I, ω.1.2 (x, y) ≤ d / 2 ^ k → dist (proj ω.1 x) (proj ω.1 y) ≤ R) →
      dist (proj ω.1 (0 : I)) (proj ω.1 ω.2) ≤ d + 2 * R := by
  obtain ⟨b, hb, ht⟩ := choose_mesh_rate hc hc'
  have hb' : 0 < b := by linarith
  have hcost : Tendsto (fun j : ℕ => (1 + localMass (observedLaw μ) A k j) * b ^ j)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (ht K)
    · filter_upwards with j
      exact mul_nonneg (add_nonneg zero_le_one
        (Finset.sum_nonneg fun _ _ => measureReal_nonneg)) (by positivity)
    · filter_upwards [h] with j hj
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb'.le _)
      push_cast
      rw [show (2 : ℝ) ^ j * (K * c ^ j) = K * (2 * c) ^ j by rw [mul_pow]; ring]
      exact add_le_add_right hj _
  obtain ⟨ψ, hs, he⟩ := ae_local_cost (observedLaw μ) A k hb'.le hcost
  filter_upwards [he,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_mesh_projection hφ hμ hb),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_interior_bound hφ hμ)] with ω hω hmod hgeom
  intro d h₀ h₁ hd R hcap
  obtain ⟨C, hC, hmesh⟩ := hmod d
  have hlt := tendsto_const_nhds (x := d + 2 * R) |>.add (hω.mul_const (3 * C))
  rw [zero_mul, add_zero] at hlt
  apply ge_of_tendsto hlt
  filter_upwards [hs.tendsto_atTop.eventually hmesh,
    hs.tendsto_atTop.eventually (eventually_ge_atTop k)] with j hj hj'
  let n : ℕ := 2 ^ ψ j
  let a := d / ((n : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have hstep (x y : I) (hxy : ω.1.2 (x, y) ≤ a) :
      dist (proj ω.1 x) (proj ω.1 y) ≤ C * b ^ ψ j := by
    apply hj x y
    apply hxy.trans
    unfold a n
    push_cast
    exact div_le_div_of_nonneg_left hd.le (by positivity) (by linarith)
  have heq : ((n : ℝ) + 1) * a = d := mul_div_cancel₀ _ (by positivity)
  obtain ⟨hsize, hlead⟩ := scale_layer hk hj' ha heq
  refine (hgeom ω.2 A k (ψ j) a _ R hsize h₀ h₁ heq ha (by positivity) hstep
    (fun x y hxy => hcap x y (hxy.trans hlead))).trans ?_
  exact le_of_eq (by unfold d; ring)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
