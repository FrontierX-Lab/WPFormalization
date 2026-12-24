import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootLaw
import Papers.WP.Proof.RandomGeometry.V5RootWeakDomination

/-! Consume the actual finite root laws in the simultaneous weak-limit
step of Appendix N.2. Measurable pointed observation and convergence of
these two actual sequences are separate geometric inputs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

universe u v w z y

namespace WP.V5.Spectral.ModifiedArea
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)
  {Ω : Type y} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private lemma exists_cusp_depth_for_error {E ε : ℝ} (hE : 0 < E) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 ≤ τ ∧ E*Real.exp (-τ) ≤ ε := by
  let τ := max 0 (Real.log (E/ε))
  refine ⟨τ,le_max_left _ _,?_⟩
  have hτ : Real.log (E/ε) ≤ τ := le_max_right _ _
  calc
    _ ≤ E*Real.exp (-Real.log (E/ε)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hτ)) hE.le
    _ = _ := by
      rw [Real.exp_neg,Real.exp_log (div_pos hE hε)]
      field_simp [hE.ne',hε.ne']

variable (hs : ∀ k : ℕ, WP.Stable 0 (k+3))
    (S : ∀ (k : ℕ) (X : G.Moduli 0 (k+3) (fun _ => 0)), FilledWPSphere W (hs k) X → Ω)
    (hS : ∀ k, MeasurableFilledState W (hs k) (S k))
    (hOld : ∀ k, AEMeasurable (oldFilledRootKernel W (hs k) (S k)) (wpProbability G 0 (k+3)))
    (hNew : ∀ k, AEMeasurable (newFilledRootKernel W (hs k) (S k)) (wpProbability G 0 (k+3)))

/-- The sequence of exact normalized old-area root laws, starting at the
three-cusp sphere and using the genuine filled fibers. -/
def wpOldRootProbability (k : ℕ) : ProbabilityMeasure Ω :=
  ⟨oldFilledRootLaw W (hs k) (S k),
    old_filled_root_law_isProbabilityMeasure W (hs k) (S k) (hS k) (by omega) (hOld k)⟩

/-- The corresponding exact area-biased root laws, using the same state
function as the preceding sequence. -/
def wpNewRootProbability (k : ℕ) : ProbabilityMeasure Ω :=
  ⟨newFilledRootLaw W (hs k) (S k),
    new_filled_root_law_isProbabilityMeasure W (hs k) (S k) (hS k) T MI Slices (by omega) (hNew k)⟩

/-- The same normalized new-area root law with its mass-one witness. -/
def wpNewRootProbabilityWithMass
    (hMass : ∀ k, IsProbabilityMeasure (newFilledRootLaw W (hs k) (S k)))
    (k : ℕ) : ProbabilityMeasure Ω :=
  ⟨newFilledRootLaw W (hs k) (S k), hMass k⟩

include T MI Slices hS hNew in
/-- The actual new-root normalization has mass one on every WP sphere. -/
theorem wp_new_root_mass_is_probability (k : ℕ) :
    IsProbabilityMeasure (newFilledRootLaw W (hs k) (S k)) :=
  (wpNewRootProbability W T MI Slices hs S hS hNew k).property

/-- Absolute continuity of simultaneous subsequential limits of the original old-
and new-area-root WP mixtures. No supplied finite domination, root
change, or assumed compatibility between different filled surfaces. -/
theorem wp_filled_root_weak_absolute_continuity_along
    (index : ℕ → ℕ) (ν μ : ProbabilityMeasure Ω)
    (hν : Tendsto (wpOldRootProbability W hs S hS hOld ∘ index) atTop (𝓝 ν))
    (hμ : Tendsto (wpNewRootProbability W T MI Slices hs S hS hNew ∘ index) atTop (𝓝 μ)) :
    (ν : Measure Ω) ≪ (μ : Measure Ω) := by
  apply WP.V5.RootMeasure.absolute_continuity_of_weak_limit_domination
    (wpOldRootProbability W hs S hS hOld ∘ index)
    (wpNewRootProbability W T MI Slices hs S hS hNew ∘ index)
    ν μ hν hμ
  intro ε hε
  obtain ⟨E,hE,hDom⟩ := wp_filled_root_law_domination (Ω:=Ω) W T MI Slices
  have hε' : (0:ℝ) < ε := hε
  obtain ⟨τ,hτ,hErr⟩ := exists_cusp_depth_for_error hE hε'
  obtain ⟨B,hB,hBound⟩ := hDom τ hτ
  let b : NNReal := ⟨B,hB.le⟩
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
  have h := hBound (k+3) (by omega) (hs k) (S k) (hS k) (hOld k) (hNew k) g hg hu
  have hcoef : ENNReal.ofReal B = (b : ℝ≥0∞) := by
    change ENNReal.ofReal (b:ℝ) = (b:ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  have hErr' : ENNReal.ofReal (E*Real.exp (-τ)) ≤ (ε : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hErr
  rw [hcoef] at h
  exact h.trans (add_le_add le_rfl hErr')

/-- Absolute continuity of simultaneous limits of the original old-
and new-area-root WP mixtures. No supplied finite domination, root
change, or assumed compatibility between different filled surfaces. -/
theorem wp_filled_root_weak_absolute_continuity
    (ν μ : ProbabilityMeasure Ω)
    (hν : Tendsto (wpOldRootProbability W hs S hS hOld) atTop (𝓝 ν))
    (hμ : Tendsto (wpNewRootProbability W T MI Slices hs S hS hNew) atTop (𝓝 μ)) :
    (ν : Measure Ω) ≪ (μ : Measure Ω) :=
  wp_filled_root_weak_absolute_continuity_along W T MI Slices hs S hS hOld hNew id ν μ hν hμ

include T MI Slices hNew in
/-- Absolute continuity of the actual weak root limits along the same
subsequence, with the original new-area mass-one proof supplied internally. -/
theorem wp_filled_root_weak_absolute_continuity_along_with_probability_witness
    (index : ℕ → ℕ) (ν μ : ProbabilityMeasure Ω)
    (hν : Tendsto (wpOldRootProbability W hs S hS hOld ∘ index) atTop (𝓝 ν)) :
    ∃ hMass : ∀ k, IsProbabilityMeasure (newFilledRootLaw W (hs k) (S k)),
      Tendsto (wpNewRootProbabilityWithMass W hs S hMass ∘ index) atTop (𝓝 μ) →
        (ν : Measure Ω) ≪ (μ : Measure Ω) :=
  ⟨wp_new_root_mass_is_probability W T MI Slices hs S hS hNew,
    wp_filled_root_weak_absolute_continuity_along W T MI Slices hs S hS hOld hNew index ν μ hν⟩

include T MI Slices hNew in
/-- Absolute continuity of the full original old- and new-area sequences
when their actual weak limits exist. -/
theorem wp_filled_root_weak_absolute_continuity_with_probability_witness
    (ν μ : ProbabilityMeasure Ω)
    (hν : Tendsto (wpOldRootProbability W hs S hS hOld) atTop (𝓝 ν)) :
    ∃ hMass : ∀ k, IsProbabilityMeasure (newFilledRootLaw W (hs k) (S k)),
      Tendsto (wpNewRootProbabilityWithMass W hs S hMass) atTop (𝓝 μ) →
        (ν : Measure Ω) ≪ (μ : Measure Ω) :=
  ⟨wp_new_root_mass_is_probability W T MI Slices hs S hS hNew,
    wp_filled_root_weak_absolute_continuity W T MI Slices hs S hS hOld hNew ν μ hν⟩

end WP.V5.Spectral.ModifiedArea
