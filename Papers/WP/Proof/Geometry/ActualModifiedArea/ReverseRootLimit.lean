import Papers.WP.Proof.Geometry.ActualModifiedArea.ReverseRootMean

/-! Converse absolute continuity of actual weak old and new WP root
limits, from the physical short-waist error on the original surfaces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

universe u v w z y

namespace WP.V5.Spectral.ModifiedArea

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.ShortCollarSelection

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)
  {Ω : Type y} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

variable (hs : ∀ k : ℕ, WP.Stable 0 (k+3))
    (S : ∀ (k : ℕ) (X : G.Moduli 0 (k+3) (fun _ => 0)), FilledWPSphere W (hs k) X → Ω)
    (hS : ∀ k, MeasurableFilledState W (hs k) (S k))
    (hOld : ∀ k, AEMeasurable (oldFilledRootKernel W (hs k) (S k)) (wpProbability G 0 (k+3)))
    (hNew : ∀ k, AEMeasurable (newFilledRootKernel W (hs k) (S k)) (wpProbability G 0 (k+3)))

/-- The native old- and new-area laws satisfy both absolute-continuity
directions once their weak limits along the same sequence exist. -/
theorem wp_filled_root_weak_mutually_absolutelyContinuous
    (index : ℕ → ℕ) (ν μ : ProbabilityMeasure Ω)
    (hν : Tendsto (wpOldRootProbability W hs S hS hOld ∘ index) atTop (𝓝 ν))
    (hμ : Tendsto (wpNewRootProbability W T MI Slices hs S hS hNew ∘ index) atTop (𝓝 μ)) :
    (ν : Measure Ω) ≪ (μ : Measure Ω) ∧ (μ : Measure Ω) ≪ (ν : Measure Ω) := by
  refine ⟨wp_filled_root_weak_absolute_continuity_along W T MI Slices hs S hS hOld hNew
    index ν μ hν hμ,?_⟩
  apply WP.V5.RootMeasure.absolute_continuity_of_weak_limit_domination
    (wpNewRootProbability W T MI Slices hs S hS hNew ∘ index)
    (wpOldRootProbability W hs S hS hOld ∘ index)
    μ ν hμ hν
  intro ε hε
  obtain ⟨E,hE,hDom⟩ := wp_new_filled_root_test_domination W T MI Slices
  have hε' : 0 < (ε:ℝ) := hε
  let t := min collarDelta ((ε:ℝ)/E)
  have ht : 0 < t := lt_min collarDelta_positive (div_pos hε' hE)
  have hδ : t ≤ collarDelta := min_le_left _ _
  have hErr : E*t ≤ ε := by
    calc
      _ ≤ E*((ε:ℝ)/E) := mul_le_mul_of_nonneg_left (min_le_right _ _) hE.le
      _ = _ := by field_simp
  obtain ⟨K,hK,hBound⟩ := hDom t ht hδ
  let b : NNReal := ⟨K,hK.le⟩
  refine ⟨b,?_⟩
  intro f hf
  apply Eventually.of_forall
  intro j
  let k := index j
  let g (x : Ω) : ℝ≥0∞ := (f x : ℝ≥0∞)
  have hg : Measurable g := (ENNReal.continuous_coe.comp f.continuous).measurable
  have hu (x : Ω) : g x ≤ 1 := by
    change (f x:ℝ≥0∞) ≤ 1
    exact_mod_cast hf x
  have h := hBound (k+3) (by omega) (hs k) (fun X p => g (S k X p)) (fun _ _ => hu _)
  have hOldInt := old_filled_root_law_lintegral W (hs k) (S k) (hS k) (hOld k) g hg
  have hNewInt := new_filled_root_law_lintegral W (hs k) (S k) (hS k) (hNew k) g hg
  rw [← hOldInt,← hNewInt] at h
  have hcoef : ENNReal.ofReal K = (b : ℝ≥0∞) := by
    change ENNReal.ofReal (b:ℝ) = (b:ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  have hErr' : ENNReal.ofReal (E*t) ≤ (ε : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hErr
  rw [hcoef] at h
  exact h.trans (add_le_add le_rfl hErr')

include T MI Slices hNew in
/-- Both absolute-continuity directions for the same actual subsequential
weak limits, with their original normalization produced in the theorem. -/
theorem wp_filled_root_weak_mutually_absolutelyContinuous_with_probability_witness
    (index : ℕ → ℕ) (ν μ : ProbabilityMeasure Ω)
    (hν : Tendsto (wpOldRootProbability W hs S hS hOld ∘ index) atTop (𝓝 ν)) :
    ∃ hMass : ∀ k, IsProbabilityMeasure (newFilledRootLaw W (hs k) (S k)),
      Tendsto (wpNewRootProbabilityWithMass W hs S hMass ∘ index) atTop (𝓝 μ) →
        (ν : Measure Ω) ≪ (μ : Measure Ω) ∧ (μ : Measure Ω) ≪ (ν : Measure Ω) :=
  ⟨wp_new_root_mass_is_probability W T MI Slices hs S hS hNew,
    wp_filled_root_weak_mutually_absolutelyContinuous W T MI Slices hs S hS hOld hNew index ν μ hν⟩

end WP.V5.Spectral.ModifiedArea
