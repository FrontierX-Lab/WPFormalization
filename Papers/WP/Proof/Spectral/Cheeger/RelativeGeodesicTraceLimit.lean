import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicThinStrip
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual angular trace on an inner parallel approaches the waist
trace when the waist meets the old frontier in an angular null set. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology

def stripAngularTrace {X : Type*} (φ : ℝ × ℝ → X) (D : Set X) (t : ℝ) : Set ℝ :=
  Ico 0 1 ∩ (fun θ => φ (t, θ)) ⁻¹' D

/-- Convergence of the length of the actual moving inner trace. The
null-frontier condition holds, for example, for finite transverse
intersections with the waist. -/
theorem tendsto_fermiParallelTraceLength_moving_of_measurable_sections
    {X : Type*} [TopologicalSpace X]
    (φ : ℝ × ℝ → X) (hφ : Continuous φ) (D : Set X)
    (hSections : ∀ r : ℝ, MeasurableSet ((fun θ => φ (r, θ)) ⁻¹' D))
    (hNull : volume (stripAngularTrace φ (frontier D) 0) = 0)
    (ell : ℝ) (hell : 0 ≤ ell) (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun j => fermiParallelTraceLength ell (τ j) (stripAngularTrace φ D (τ j)))
      atTop (𝓝 (ell * volume.real (stripAngularTrace φ D 0))) := by
  let I := Ico (0 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  let T (r : ℝ) := (fun θ => φ (r, θ)) ⁻¹' D
  let u (r : ℝ) := (T r).indicator (fun _ : ℝ => (1 : ℝ))
  have hT (r : ℝ) : MeasurableSet (T r) := hSections r
  have hF : MeasurableSet ((fun θ : ℝ => φ (0, θ)) ⁻¹' frontier D) :=
    (isClosed_frontier.preimage (hφ.comp (continuous_const.prodMk continuous_id))).measurableSet
  have hgood : ∀ᵐ θ ∂μ, φ (0, θ) ∉ frontier D := by
    rw [ae_iff]
    simp only [not_not]
    change μ ((fun θ : ℝ => φ (0, θ)) ⁻¹' frontier D) = 0
    rw [Measure.restrict_apply hF, inter_comm]
    exact hNull
  have hlim : ∀ᵐ θ ∂μ, Tendsto (fun j => u (τ j) θ) atTop (𝓝 (u 0 θ)) := by
    filter_upwards [hgood] with θ hθ
    have hc : Continuous (fun r : ℝ => φ (r, θ)) :=
      hφ.comp (continuous_id.prodMk continuous_const)
    have harg := (hc.continuousAt (x := (0 : ℝ))).tendsto.comp hτ
    refine tendsto_const_nhds.congr' ?_
    by_cases hyes : φ (0, θ) ∈ interior D
    · filter_upwards [harg.eventually (isOpen_interior.mem_nhds hyes)] with j hj
      have hin : φ (τ j, θ) ∈ D := interior_subset hj
      simp [u, T, hin, interior_subset hyes]
    · have hn : φ (0, θ) ∉ closure D := by
        intro hcl
        exact hθ ⟨hcl, hyes⟩
      filter_upwards [harg.eventually (isClosed_closure.isOpen_compl.mem_nhds hn)] with j hj
      have hout : φ (τ j, θ) ∉ D := fun h => hj (subset_closure h)
      have hwaist : φ (0, θ) ∉ D := fun h => hn (subset_closure h)
      simp [u, T, hout, hwaist]
  have hInt (r : ℝ) : (∫ θ, u r θ ∂μ) = volume.real (stripAngularTrace φ D r) := by
    change (∫ θ, (T r).indicator (fun _ : ℝ => (1 : ℝ)) θ ∂volume.restrict I) = _
    rw [integral_indicator (hT r), integral_const, measureReal_def,
      Measure.restrict_restrict (hT r), Measure.restrict_apply_univ, smul_eq_mul, mul_one,
      inter_comm]
    rfl
  have hOne : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
    let : IsFiniteMeasure μ := ⟨by
      rw [show μ univ = 1 by simp [μ, I, Real.volume_Ico]]
      exact ENNReal.one_lt_top⟩
    exact integrable_const 1
  have hbound (j : ℕ) : ∀ᵐ θ ∂μ, ‖u (τ j) θ‖ ≤ (1 : ℝ) := by
    filter_upwards with θ
    by_cases h : θ ∈ T (τ j) <;> simp [u, h]
  have hmeasure : Tendsto (fun j => ∫ θ, u (τ j) θ ∂μ) atTop (𝓝 (∫ θ, u 0 θ ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
      (fun j => (measurable_const.indicator (hT (τ j))).aestronglyMeasurable)
      hOne hbound hlim
  simp_rw [hInt] at hmeasure
  have hweight : Tendsto (fun j => ell * Real.cosh (τ j)) atTop (𝓝 ell) := by
    have hh : Continuous (fun r : ℝ => ell * Real.cosh r) := by fun_prop
    change Tendsto ((fun r : ℝ => ell * Real.cosh r) ∘ τ) atTop (𝓝 ell)
    simpa only [Real.cosh_zero, mul_one] using
      (hh.continuousAt (x := (0 : ℝ))).tendsto.comp hτ
  simpa only [fermiParallelTraceLength_eq ell _ hell] using hweight.mul hmeasure

/-- The open-side trace is a measurable-section instance. -/
theorem tendsto_fermiParallelTraceLength_moving {X : Type*} [TopologicalSpace X]
    (φ : ℝ × ℝ → X) (hφ : Continuous φ) (D : Set X) (hD : IsOpen D)
    (hNull : volume (stripAngularTrace φ (frontier D) 0) = 0)
    (ell : ℝ) (hell : 0 ≤ ell) (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun j => fermiParallelTraceLength ell (τ j) (stripAngularTrace φ D (τ j)))
      atTop (𝓝 (ell * volume.real (stripAngularTrace φ D 0))) := by
  exact tendsto_fermiParallelTraceLength_moving_of_measurable_sections φ hφ D
    (fun _ => (hD.preimage (hφ.comp (continuous_const.prodMk continuous_id))).measurableSet)
    hNull ell hell τ hτ

/-- The actual seam traces after filling and emptying a strip tend to the
respective original waist traces. Closing the original side changes only
the angular null subset on the old frontier at the waist. -/
theorem tendsto_fermiParallelTraceLength_surgery_seams {X : Type*} [TopologicalSpace X]
    (φ : ℝ × ℝ → X) (hφ : Continuous φ) (D : Set X) (hD : IsOpen D)
    (hNull : volume (stripAngularTrace φ (frontier D) 0) = 0)
    (ell : ℝ) (hell : 0 ≤ ell) (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun j => fermiParallelTraceLength ell (τ j) (stripAngularTrace φ Dᶜ (τ j)))
        atTop (𝓝 (ell * volume.real (stripAngularTrace φ Dᶜ 0))) ∧
      Tendsto (fun j => fermiParallelTraceLength ell (τ j) (stripAngularTrace φ (closure D) (τ j)))
        atTop (𝓝 (ell * volume.real (stripAngularTrace φ D 0))) := by
  have hClosed (A : Set X) (hA : IsClosed A) (r : ℝ) :
      MeasurableSet ((fun θ => φ (r, θ)) ⁻¹' A) :=
    (hA.preimage (hφ.comp (continuous_const.prodMk continuous_id))).measurableSet
  refine ⟨tendsto_fermiParallelTraceLength_moving_of_measurable_sections φ hφ Dᶜ
    (hClosed Dᶜ hD.isClosed_compl) (by rwa [frontier_compl]) ell hell τ hτ, ?_⟩
  let U := stripAngularTrace φ D 0
  let V := stripAngularTrace φ (closure D) 0
  have hUV : U ⊆ V := fun _ ht => ⟨ht.1, subset_closure ht.2⟩
  have hdiff : V \ U ⊆ stripAngularTrace φ (frontier D) 0 := by
    intro θ hθ
    refine ⟨hθ.1.1, hθ.1.2, ?_⟩
    intro hi
    have hd : φ (0, θ) ∈ D := interior_subset hi
    exact hθ.2 ⟨hθ.1.1, hd⟩
  have hdiff0 : volume (V \ U) = 0 := measure_mono_null hdiff hNull
  have hU : MeasurableSet U := measurableSet_Ico.inter
    (hD.preimage (hφ.comp (continuous_const.prodMk continuous_id))).measurableSet
  have hmeasure : volume V = volume U := by
    have hu := measure_union (μ := volume) (s₁ := V \ U) disjoint_sdiff_left hU
    rwa [sdiff_union_of_subset hUV, hdiff0, zero_add] at hu
  have hClosedNull : volume (stripAngularTrace φ (frontier (closure D)) 0) = 0 := by
    refine measure_mono_null ?_ hNull
    intro θ hθ
    refine ⟨hθ.1, ?_, fun hi => hθ.2.2 (interior_mono subset_closure hi)⟩
    simpa only [closure_closure] using hθ.2.1
  have hLim := tendsto_fermiParallelTraceLength_moving_of_measurable_sections φ hφ (closure D)
    (hClosed (closure D) isClosed_closure) hClosedNull ell hell τ hτ
  change Tendsto _ atTop (𝓝 (ell * volume.real V)) at hLim
  change Tendsto _ atTop (𝓝 (ell * volume.real U))
  rwa [measureReal_def, hmeasure] at hLim

end WP.Spectral.RelativeGeodesic
