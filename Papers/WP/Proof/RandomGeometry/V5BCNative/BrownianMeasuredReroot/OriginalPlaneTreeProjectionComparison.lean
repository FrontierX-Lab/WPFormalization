import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMeshProjection

/-! The law needed here is the joint subsequential limit with one independent
uniform clock. The exceptional sets need no measurability assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding Mark

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

abbrev Observed := Boltzmann.Triple × I

abbrev observedLaw (μ : ProbabilityMeasure Boltzmann.Triple) : Measure Observed :=
  μ.toMeasure.prod (volume : Measure I)

def Covered (ω : Observed) (j : ℕ) (bad : ℕ → Set Observed) : Prop :=
  0 < ω.1.2 ((0 : I), ω.2) → ∃ x a, Mesh ω.1 0 ω.2 (2 ^ j) x a ∧
    ∀ i < 2 ^ j, ω ∉ bad i → Radial (proj ω.1 ∘ x) (ω.1.1.2 ∘ x) a i

set_option maxHeartbeats 350000 in
-- Elaborating the varying quotient metric and the zero distance case together.
theorem ae_projection_eq_of_coverage (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {bad : ℕ → ℕ → Set Observed} {K c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hp : ∀ j : ℕ, ∀ i < 2 ^ j, (observedLaw μ).real (bad j i) ≤ K * c ^ j)
    (hm : ∀ᵐ ω : Observed ∂observedLaw μ, ∀ᶠ j in atTop, Covered ω j (bad j)) :
    ∀ᵐ ω : Observed ∂observedLaw μ,
      dist (proj ω.1 (0 : I)) (proj ω.1 ω.2) = ω.1.2 ((0 : I), ω.2) := by
  obtain ⟨b, hb, ht⟩ := choose_mesh_rate hc hc'
  have hb' : 0 < b := by linarith
  suffices ∀ᵐ ω : Observed ∂observedLaw μ,
      dist (proj ω.1 (0 : I)) (proj ω.1 ω.2) ≤ ω.1.2 ((0 : I), ω.2) by
    filter_upwards [this,
      (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
        (ae_triple_geometry hφ hμ)] with ω h hg
    exact le_antisymm h (hg.2.1 0 ω.2)
  let S (j i : ℕ) := toMeasurable (observedLaw μ) (bad j i)
  have hS (j i : ℕ) (hi : i < 2 ^ j) : (observedLaw μ).real (S j i) ≤ K * c ^ j := by
    unfold S
    rw [measureReal_def, measure_toMeasurable]
    exact hp j i hi
  refine ae_dist_le_of_radial (μ := observedLaw μ)
    (N := fun j => 2 ^ j) (B := fun j => b ^ j) (bad := S)
    (X := fun ω : Observed => FiniteCodeSpace 1 (head ω.1.1.1) (head ω.1.1.2))
    (fun ω => proj ω.1 (0 : I)) (fun ω => proj ω.1 ω.2) (fun ω => ω.1.2 ((0 : I), ω.2))
    (fun _ => by positivity) (fun _ _ _ => measurableSet_toMeasurable _ _) hS (ht K) ?_
  filter_upwards [hm, (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
        (ae_short_mesh hφ hμ hb),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
        (ae_projection_zero hφ hμ)] with ω h hmesh hz
  by_cases hd : 0 < ω.1.2 ((0 : I), ω.2)
  · obtain ⟨C, hC, hstep⟩ := (hmesh 0 ω.2).2
    refine ⟨C, hC.le, ?_⟩
    filter_upwards [hstep, h] with j hj hcj
    obtain ⟨x, a, hx, hr⟩ := hcj hd
    refine ⟨proj ω.1 ∘ x, ω.1.1.2 ∘ x, a, congrArg (proj ω.1) hx.1,
      congrArg (proj ω.1) hx.2.1,
      hx.2.2.1, hx.2.2.2.1.le, hj x a hx, ?_⟩
    exact fun i hi hsi => hr i hi (fun hbi => hsi (subset_toMeasurable _ _ hbi))
  · have he := (hz 0 ω.2).mp (le_of_not_gt hd)
    obtain ⟨x, a, hx⟩ := (hmesh 0 ω.2).1 0
    have hd' : 0 ≤ ω.1.2 ((0 : I), ω.2) := hx.2.2.2.1 ▸ mul_nonneg (by positivity) hx.2.2.1
    refine ⟨0, le_rfl, Eventually.of_forall fun j =>
      ⟨fun _ => proj ω.1 (0 : I), fun i => (i : ℝ), 0, rfl, he, le_rfl, ?_, ?_, ?_⟩⟩
    · simpa using hd'
    · simp
    · intro i _ _
      exact Or.inl ⟨by simp, le_of_eq (dist_self _)⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
