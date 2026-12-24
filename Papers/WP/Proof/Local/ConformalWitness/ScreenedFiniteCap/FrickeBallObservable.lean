import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeWindowCorrespondence
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CompactBallDeck
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.BallCountFactor
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.ScreenTV

/-! The exact rooted count for the retained Fricke screen descends to
actual compact pointed balls at the paper's radius D + L + 2. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.Factorial WP.V5.Stage1
open WP.V5.MeasuredGeometry

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

/-- Root-in-retained-cap part of (X.1). The actual complete side's
geometric moduli test is intrinsic and has the specified uniform
retained diameter. -/
theorem rooted_fricke_count_has_Borel_ball_observable
    (C : QuotientClassicalGeometry)
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (hIntrinsic : FrickeScreenIntrinsic S Z σ)
    (k : ℕ) (d L t D : ℝ) (ht : 0 ≤ t) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D)
    (r : ℝ≥0) (hr : (r : ℝ) = D + L + 2) :
    ∃ (M : ℕ) (N : CompactGHP → ℕ), Measurable N ∧ (∀ x, N x ≤ M) ∧
      ∀ Γ, N (quotientBall C Γ r) =
        rootFrickeScreenedWaistCount S Z σ k d L t (2 * D + L) Γ := by
  obtain ⟨M, hM⟩ := uniform_rootFrickeScreenedWaistCount_bound S Z σ (2 * D + L) (by positivity)
  refine ⟨M, boundedCount_factors_through_quotientBall C r M _
    (measurable_rootFrickeScreenedWaistCount S Z σ b hb hσ k d L t (2 * D + L))
    (hM k d L t) ?_⟩
  intro Γ Δ hQ
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : DiscreteTopology (Deck Δ) := Δ.property.1
  let lΓ := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lΔ := CoherentLift.classicalLift Δ.val.group Δ.property.2
  let j := retainedCapWindow D L
  have hr' : 0 < (r : ℝ) := by linarith only [hr, hD, hL]
  have hj : (j : ℝ) < 2 * (r : ℝ) := by
    rw [hr]
    exact retainedCapWindow_lt_twice_radius D L hD hL
  obtain ⟨E, hE, hConj⟩ := compact_quotientBall_recognizes_fullWindow C Γ Δ lΓ lΔ r hr' j hj hQ
  let Γ' := fullWindowSurface Γ j
  let Δ' := fullWindowSurface Δ j
  let lΓ' := CoherentLift.restrictLift lΓ Γ'.val.group (fullWindowSurface_le Γ j)
  let lΔ' := CoherentLift.restrictLift lΔ Δ'.val.group (fullWindowSurface_le Δ j)
  have h₁ := rooted_fricke_count_eq_short_window S Z σ Γ lΓ k d L t D ht hD hL hBound
  have h₂ := rooted_fricke_count_eq_short_window S Z σ Δ lΔ k d L t D ht hD hL hBound
  exact h₁.trans ((rootFrickeScreenedWaistCount_eq_of_full_pointed_conjugacy S Z σ
    hIntrinsic k d L t (2 * D + L) hConj hE lΓ' lΔ').trans h₂.symm)

/-- The exact bounded count transfers in expectation under the original
total-variation convergence of pointed measured ball laws. -/
theorem rooted_fricke_count_mean_tendsto_of_ball_tv
    (C : QuotientClassicalGeometry)
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (hIntrinsic : FrickeScreenIntrinsic S Z σ)
    (k : ℕ) (d L t D : ℝ) (ht : 0 ≤ t) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D)
    (r : ℝ≥0) (hr : (r : ℝ) = D + L + 2)
    (μ : Measure SurfaceGroup) (ν : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (ν i)]
    (hTV : Tendsto (fun i => totalVariationDistance ((ν i).map (fun Γ => quotientBall C Γ r))
      (μ.map (fun Γ => quotientBall C Γ r))) atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ Γ, (rootFrickeScreenedWaistCount S Z σ k d L t (2 * D + L) Γ : ℝ≥0∞)
      ∂ν i) atTop (𝓝 (∫⁻ Γ,
        (rootFrickeScreenedWaistCount S Z σ k d L t (2 * D + L) Γ : ℝ≥0∞) ∂μ)) := by
  obtain ⟨M, N, hN, hM, hEq⟩ := rooted_fricke_count_has_Borel_ball_observable S Z σ
    C b hb hσ hIntrinsic k d L t D ht hD hL hBound r hr
  let Q (Γ : SurfaceGroup) := quotientBall C Γ r
  let : IsFiniteMeasure (μ.map Q) := Measure.isFiniteMeasure_map μ Q
  let (i : ℕ) : IsFiniteMeasure ((ν i).map Q) := Measure.isFiniteMeasure_map (ν i) Q
  let h := WP.V5.Local.ConformalWitness.BadCapMultiplicity.bounded_count_mean_tendsto_of_totalVariation
    N hN M hM (μ.map Q) (fun i => (ν i).map Q) hTV
  have hN' : Measurable (fun p => (N p : ℝ≥0∞)) :=
    (measurable_of_countable fun k : ℕ => (k : ℝ≥0∞)).comp hN
  have hQ : Measurable Q := measurable_quotientBall C r
  simp only [lintegral_map hN' hQ, Q, hEq] at h
  exact h

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
