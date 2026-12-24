import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepExpectation

/-! Reduction of the original distance equality to the aggregate number
of interior mesh positions with no return of a descending radial segment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open Mark

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

theorem ae_projection_eq_of_missed_mass (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {b : ℝ} (hb : 1 / 2 < b)
    (h : Tendsto (fun j : ℕ => (1 + missedMass (observedLaw μ) (2 ^ j)) * b ^ j)
      atTop (𝓝 0)) :
    ∀ᵐ ω : Observed ∂observedLaw μ,
      dist (proj ω.1 (0 : I)) (proj ω.1 ω.2) = ω.1.2 ((0 : I), ω.2) := by
  have hb' : 0 < b := by linarith
  obtain ⟨ψ, hs, he⟩ := ae_exception_cost (observedLaw μ) hb'.le h
  filter_upwards [he,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_mesh_projection hφ hμ hb),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_sweep_bound hφ hμ),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_triple_geometry hφ hμ),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_projection_zero hφ hμ),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (ae_geodesic_mesh hφ hμ)] with ω hω hmod hgeom hg hz hm
  apply le_antisymm _ (hg.2.1 0 ω.2)
  let d := ω.1.2 ((0 : I), ω.2)
  by_cases hd : 0 < d
  · obtain ⟨C, hC, hmesh⟩ := hmod d
    have ht := tendsto_const_nhds (x := d) |>.add (hω.mul_const (3 * C))
    rw [zero_mul, add_zero] at ht
    apply ge_of_tendsto ht
    filter_upwards [hs.tendsto_atTop.eventually hmesh] with j hj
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
    refine (hgeom ω.2 n a _ heq ha (by positivity) hstep).trans ?_
    exact le_of_eq (by unfold d n; ring)
  · change dist (proj ω.1 (0 : I)) (proj ω.1 ω.2) ≤ d
    rw [(hz _ _).mp (le_of_not_gt hd), dist_self]
    obtain ⟨_, a, _, _, ha, he, _⟩ := hm 0 ω.2 0
    exact le_trans (mul_nonneg (show (0 : ℝ) ≤ ((0 : ℕ) : ℝ) + 1 by norm_num) ha) he.le

theorem ae_projection_eq_of_geometric (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {K c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ᶠ j : ℕ in atTop, missedMass (observedLaw μ) (2 ^ j) ≤ K * (2 * c) ^ j) :
    ∀ᵐ ω : Observed ∂observedLaw μ,
      dist (proj ω.1 (0 : I)) (proj ω.1 ω.2) = ω.1.2 ((0 : I), ω.2) := by
  obtain ⟨b, hb, ht⟩ := choose_mesh_rate hc hc'
  have hb' : 0 < b := by linarith
  apply ae_projection_eq_of_missed_mass hφ hμ hb
  refine squeeze_zero' ?_ ?_ (ht K)
  · filter_upwards with j
    exact mul_nonneg (add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => measureReal_nonneg)) (by positivity)
  · filter_upwards [h] with j hj
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb'.le _)
    push_cast
    rw [show (2 : ℝ) ^ j * (K * c ^ j) = K * (2 * c) ^ j by rw [mul_pow]; ring]
    exact add_le_add_right hj _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
