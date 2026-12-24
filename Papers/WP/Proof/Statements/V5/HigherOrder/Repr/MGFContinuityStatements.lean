import Mathlib
import VersoBlueprint.Attribute
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A generic real-law mgf continuity statement. Tightness and uniform
integrability are explicit analytic hypotheses; the paper must prove them for
its own coefficient laws. This declaration does not supply those paper bounds. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace WP.V5.Task2.HigherOrder.Repr

/-- The actual moment-generating integral of a Borel probability measure on R. -/
def lawMGF (μ : ProbabilityMeasure ℝ) (u : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (u*x) ∂(μ : Measure ℝ)

/-- The explicit two-sided exponential Markov tail bound used to obtain tightness.
Constants are fixed before n and before the tail threshold. -/
def UniformExponentialLawTails (μ : ℕ → ProbabilityMeasure ℝ) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ n : ℕ, ∀ T : ℝ, 0 ≤ T →
    (μ n : Measure ℝ) {x : ℝ | T < |x|} ≤ ENNReal.ofReal (C*Real.exp (-a*T))

/-- Uniform integrability for exp(u*x) under the varying laws, on a stated real
neighborhood. Integrability is included so total Bochner integrals cannot hide
an undefined/nonintegrable exponential moment. -/
def UniformLawExponentialIntegrability (μ : ℕ → ProbabilityMeasure ℝ) (R : ℝ) : Prop :=
  (∀ n : ℕ, ∀ u : ℝ, |u| < R →
    Integrable (fun x : ℝ => Real.exp (u*x)) (μ n : Measure ℝ)) ∧
  (∀ u : ℝ, |u| < R → ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ n : ℕ,
      (∫ x in {x : ℝ | A < Real.exp (u*x)}, Real.exp (u*x) ∂(μ n : Measure ℝ)) ≤ ε)

private theorem isTight_of_uniform_exponential_tails
    {μ : ℕ → ProbabilityMeasure ℝ} (h : UniformExponentialLawTails μ) :
    IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ range μ} := by
  obtain ⟨a, C, ha, -, htail⟩ := h
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hexp : Tendsto (fun T : ℝ => Real.exp (-a * T)) atTop (𝓝 0) := by
    simpa only [neg_mul, Function.comp_def, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  have hdecay : Tendsto (fun T : ℝ => ENNReal.ofReal (C * Real.exp (-a * T))) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto (C * 0)).comp (hexp.const_mul C)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hdecay.eventually (Iio_mem_nhds hε))
  let T := max N 0
  have hT : 0 ≤ T := le_max_right _ _
  use Icc (-T) T, isCompact_Icc
  rintro _ ⟨ν, ⟨n, rfl⟩, rfl⟩
  have hsets : (Icc (-T) T)ᶜ = {x : ℝ | T < |x|} := by
    ext x
    change (¬ (-T ≤ x ∧ x ≤ T)) ↔ T < |x|
    rw [← not_le, abs_le]
  rw [hsets]
  exact (htail n T hT).trans (le_of_lt (hN T (le_max_left _ _)))

private theorem identify_mgf_of_weak_limit {μ : ℕ → ProbabilityMeasure ℝ}
    {ν μ₀ : ProbabilityMeasure ℝ} {r R : ℝ} (hrR : r < R)
    (hconv : ∀ u : ℝ, |u| < r → Tendsto (fun n => lawMGF (μ n) u)
      atTop (𝓝 (lawMGF μ₀ u)))
    (hUI : UniformLawExponentialIntegrability μ R)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (hweak : Tendsto (μ ∘ ns) atTop (𝓝 ν))
    {u : ℝ} (hu : |u| < r)
    (h₀Int : Integrable (fun x : ℝ => Real.exp (u*x)) (μ₀ : Measure ℝ)) :
    Integrable (fun x : ℝ => Real.exp (u*x)) (ν : Measure ℝ) ∧ lawMGF ν u = lawMGF μ₀ u := by
  let f : ℝ → ℝ := fun x => Real.exp (u*x)
  have hfc : Continuous f := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hfn : 0 ≤ f := fun x => (Real.exp_pos _).le
  have huR := hu.trans hrR
  have hInt (n : ℕ) : Integrable f (μ (ns n) : Measure ℝ) := hUI.1 _ u huR
  have hconv' : Tendsto (fun n => ∫ x, f x ∂(μ (ns n) : Measure ℝ)) atTop
      (𝓝 (lawMGF μ₀ u)) := (hconv u hu).comp hns.tendsto_atTop
  have hconvENN : Tendsto (fun n => ENNReal.ofReal (∫ x, f x ∂(μ (ns n) : Measure ℝ))) atTop
      (𝓝 (ENNReal.ofReal (lawMGF μ₀ u))) :=
    (ENNReal.continuous_ofReal.tendsto (lawMGF μ₀ u)).comp hconv'
  -- The nonnegative continuous integrand gives the lower bound and limit integrability.
  have hFat := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hfc hfn (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG)
  have hfunctions :
      (fun n => ∫⁻ x, ENNReal.ofReal (f x) ∂(μ (ns n) : Measure ℝ)) =
      fun n => ENNReal.ofReal (∫ x, f x ∂(μ (ns n) : Measure ℝ)) :=
    funext fun n => (ofReal_integral_eq_lintegral_ofReal (hInt n) (Eventually.of_forall hfn)).symm
  change (∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure ℝ)) ≤ atTop.liminf
    (fun n => ∫⁻ x, ENNReal.ofReal (f x) ∂(μ (ns n) : Measure ℝ)) at hFat
  rw [hfunctions, hconvENN.liminf_eq] at hFat
  have hlintegral₀ : ENNReal.ofReal (lawMGF μ₀ u) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂(μ₀ : Measure ℝ) :=
    ofReal_integral_eq_lintegral_ofReal h₀Int (Eventually.of_forall hfn)
  have hνInt : Integrable f (ν : Measure ℝ) := by
    refine ⟨hfc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hfn)).2 ?_⟩
    rw [hlintegral₀] at hFat
    exact hFat.trans_lt ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall hfn)).1 h₀Int.2)
  refine ⟨hνInt, le_antisymm ?_ ?_⟩
  · change (∫ x, f x ∂(ν : Measure ℝ)) ≤ lawMGF μ₀ u
    rw [← ofReal_integral_eq_lintegral_ofReal hνInt (Eventually.of_forall hfn)] at hFat
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hfn : 0 ≤ lawMGF μ₀ u)).mp hFat
  · change lawMGF μ₀ u ≤ ∫ x, f x ∂(ν : Measure ℝ)
    by_contra! hlt
    let ε := (lawMGF μ₀ u - ∫ x, f x ∂(ν : Measure ℝ)) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
    obtain ⟨A, hA, htail⟩ := hUI.2 u huR ε hε
    let F : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => min (f x) A) (hfc.min continuous_const) A fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hfn x) hA.le)]
        exact min_le_right _ _
    have hFInt (τ : ProbabilityMeasure ℝ) : Integrable F (τ : Measure ℝ) :=
      BoundedContinuousFunction.integrable (τ : Measure ℝ) F
    have hF_le (x : ℝ) : F x ≤ f x := min_le_left _ _
    -- The error of the bounded continuous truncation is controlled by the given tail integral.
    have hsmall (n : ℕ) :
        (∫ x, f x ∂(μ (ns n) : Measure ℝ)) - (∫ x, F x ∂(μ (ns n) : Measure ℝ)) ≤ ε := by
      let S := {x | A < f x}
      have hS : MeasurableSet S := measurableSet_lt measurable_const hfc.measurable
      rw [← integral_sub (hInt n) (hFInt (μ (ns n)))]
      calc
        (∫ x, f x - F x ∂(μ (ns n) : Measure ℝ)) ≤
            (∫ x, S.indicator f x ∂(μ (ns n) : Measure ℝ)) := by
          apply integral_mono ((hInt n).sub (hFInt (μ (ns n)))) ((hInt n).indicator hS)
          intro x
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx]
            exact sub_le_self _ (le_min (hfn x) hA.le)
          · rw [Set.indicator_of_notMem hx]
            have hx' : f x ≤ A := le_of_not_gt hx
            change f x - min (f x) A ≤ 0
            rw [min_eq_left hx', sub_self]
        _ = ∫ x in S, f x ∂(μ (ns n) : Measure ℝ) := integral_indicator hS
        _ ≤ ε := htail (ns n)
    have hweakF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak F
    have hweakdiff := hconv'.sub hweakF
    have hνbound := le_of_tendsto hweakdiff (Eventually.of_forall hsmall)
    have hdom := integral_mono (μ := (ν : Measure ℝ)) (hFInt ν) hνInt hF_le
    dsimp [ε] at hνbound
    linarith

/-- MGF convergence is on the smaller neighborhood; uniform integrability is on
the strictly larger neighborhood. Weak convergence uses Mathlib's actual weak
topology on ProbabilityMeasure. MGF identification of the limiting law remains
an explicit classical uniqueness condition, not an assumed paper conclusion. -/
theorem mgf_continuity_with_explicit_conditions
    (μ : ℕ → ProbabilityMeasure ℝ) (μ₀ : ProbabilityMeasure ℝ)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (hfinite : ∀ u : ℝ, |u| < r →
      Integrable (fun x : ℝ => Real.exp (u*x)) (μ₀ : Measure ℝ))
    (hconv : ∀ u : ℝ, |u| < r →
      Tendsto (fun n => lawMGF (μ n) u) atTop (𝓝 (lawMGF μ₀ u)))
    (htight : UniformExponentialLawTails μ)
    (hUI : UniformLawExponentialIntegrability μ R)
    (hunique : ∀ ν : ProbabilityMeasure ℝ,
      (∀ u : ℝ, |u| < r →
        Integrable (fun x : ℝ => Real.exp (u*x)) (ν : Measure ℝ) ∧
        lawMGF ν u = lawMGF μ₀ u) → ν = μ₀) :
    Tendsto μ atTop (𝓝 μ₀) ∧
    (∀ (ns : ℕ → ℕ) (ν : ProbabilityMeasure ℝ), StrictMono ns →
      Tendsto (μ ∘ ns) atTop (𝓝 ν) →
      ∀ u : ℝ, |u| < r →
        Integrable (fun x : ℝ => Real.exp (u*x)) (ν : Measure ℝ) ∧
        lawMGF ν u = lawMGF μ₀ u) := by
  have hidentify (ns : ℕ → ℕ) (ν : ProbabilityMeasure ℝ) (hns : StrictMono ns)
      (hweak : Tendsto (μ ∘ ns) atTop (𝓝 ν)) (u : ℝ) (hu : |u| < r) :=
    identify_mgf_of_weak_limit hrR hconv hUI hns hweak hu (hfinite u hu)
  refine ⟨?_, hidentify⟩
  have hcompact := isCompact_closure_of_isTightMeasureSet (isTight_of_uniform_exponential_tails htight)
  rw [tendsto_def]
  intro S hS
  by_contra hbad
  obtain ⟨ns, hns, hnsS⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨ν, _, ms, hms, hweak⟩ := hcompact.tendsto_subseq
    (x := μ ∘ ns) fun n => subset_closure ⟨ns n, rfl⟩
  have hν : ν = μ₀ := hunique ν (hidentify (ns ∘ ms) ν (hns.comp hms) hweak)
  rw [hν] at hweak
  have hmem := hweak.eventually hS
  obtain ⟨n, hn⟩ := hmem.exists
  exact hnsS (ms n) hn

end WP.V5.Task2.HigherOrder.Repr
