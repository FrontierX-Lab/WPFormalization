import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSampleDensity

/-! Uniformly small changes of parameters make the finite sampling coefficients small. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery


open Set MeasureTheory
variable {κ X : Type} [Finite κ] [MeasurableSpace X] {ν : Measure X}

theorem sample_small {J : Type} [Finite J] {δ : ℕ → κ → ℝ}
    (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ)))
    (r : J → (κ → ℝ) → ℝ) (hr : ∀ j, Continuous (r j))
    {ε b : ℝ} (he : 0 < ε) (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ c : κ → ℝ, (∀ i, c i ∈ Icc 0 (δ n i)) →
      (∀ i, c i ∈ Icc 0 b) ∧ ∀ j, ‖r j c - r j 0‖ ≤ ε := by
  let _ := Fintype.ofFinite κ
  have ht : Tendsto δ atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => (hδ i).mono_right nhdsWithin_le_nhds
  have hu : ∀ᶠ n in atTop, ∀ i, δ n i < b :=
    eventually_all.mpr fun i => ((hδ i).mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hb)
  have hv : ∀ᶠ n in atTop, ∀ j, ∀ c : κ → ℝ, (∀ i, c i ∈ Icc 0 (δ n i)) →
      ‖r j c - r j 0‖ ≤ ε := by
    apply eventually_all.mpr
    intro j
    obtain ⟨η, hp, hη⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt (r j) 0 from (hr j).continuousAt) ε he
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hp)] with n hn c hc
    have h : dist c 0 ≤ dist (δ n) 0 := by
      rw [dist_zero_right, dist_zero_right]
      apply pi_norm_le_iff_of_nonneg (norm_nonneg _)|>.mpr
      intro i
      rw [Real.norm_of_nonneg (hc i).1]
      have hδ' : δ n i ≤ ‖δ n i‖ := le_abs_self _
      exact (hc i).2.trans (hδ'.trans (norm_le_pi_norm (δ n) i))
    rw [← dist_eq_norm]
    exact (hη (lt_of_le_of_lt h hn)).le
  filter_upwards [hu, hv] with n hn hn' c hc
  exact ⟨fun i => ⟨(hc i).1, (hc i).2.trans (hn i).le⟩, fun j => hn' j c hc⟩

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
