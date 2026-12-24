import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutProfileIntegral

/-! Joint smooth truncation at a finite family of length thresholds. -/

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

open MeasureTheory Set

variable {κ X : Type} [Fintype κ] [MeasurableSpace X] {ν : Measure X}
    {μ : κ → X → ℝ} {v : X → ℝ}

def retained (a : κ → ℝ) (μ : κ → X → ℝ) := {x | ∀ i, a i ≤ μ i x}

def mask (a δ : κ → ℝ) (μ : κ → X → ℝ) (x : X) := ∏ i, factor (a i) (δ i) (μ i x)

omit [Fintype κ] in
theorem retained_measurable [Finite κ] (hμ : ∀ i, Measurable (μ i)) (a : κ → ℝ) :
    MeasurableSet (retained a μ) := by
  rw [retained, ofPred_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_le measurable_const (hμ i))

theorem mask_measurable (hμ : ∀ i, Measurable (μ i)) (a δ : κ → ℝ) :
    Measurable (mask a δ μ) := by
  apply Finset.measurable_prod
  exact fun i _ => (factor_continuous _ _).measurable.comp (hμ i)

omit [MeasurableSpace X] in
theorem mask_bound (a : κ → ℝ) (μ : κ → X → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ x, ‖mask a δ μ x‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := factor_bound
  refine ⟨∏ _i : κ, B, Finset.prod_nonneg (fun _ _ => zero_le_one.trans hB), fun δ x => ?_⟩
  rw [mask, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _ _)

theorem mask_integrable (hμ : ∀ i, Measurable (μ i))
    (hv : Integrable v ν) (a δ : κ → ℝ) :
    Integrable (fun x => mask a δ μ x * v x) ν := by
  obtain ⟨B, _, h⟩ := mask_bound a μ
  refine (hv.norm.const_mul B).mono'
    ((mask_measurable hμ a δ).aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)

variable {δ : ℕ → κ → ℝ}

omit [MeasurableSpace X] in
theorem mask_limit (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ)))
    (a : κ → ℝ) (μ : κ → X → ℝ) (x : X) :
    Tendsto (fun n => mask a (δ n) μ x) atTop
      (𝓝 ((retained a μ).indicator (fun _ => (1 : ℝ)) x)) := by
  let f := fun i => if a i ≤ μ i x then (1 : ℝ) else 0
  have h : ∏ i, f i = (retained a μ).indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ retained a μ
    · rw [indicator_of_mem hx]
      exact Finset.prod_eq_one fun i _ => by simp [f, hx i]
    rw [indicator_of_notMem hx]
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])
  rw [← h]
  exact tendsto_finsetProd _ fun i _ => (factor_limit _ _).comp (hδ i)

theorem mask_integral (hμ : ∀ i, Measurable (μ i))
    (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ)))
    (hv : Integrable v ν) (a : κ → ℝ) :
    Tendsto (fun n => ∫ x, mask a (δ n) μ x * v x ∂ν) atTop
      (𝓝 (∫ x in retained a μ, v x ∂ν)) := by
  obtain ⟨B, _, h⟩ := mask_bound a μ
  rw [← integral_indicator (retained_measurable hμ a)]
  refine tendsto_integral_of_dominated_convergence (fun x => B * ‖v x‖)
    (fun n => (mask_integrable hμ hv a (δ n)).aestronglyMeasurable)
    (hv.norm.const_mul B) ?_ ?_
  · intro n
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)
  filter_upwards with x
  have hx := (mask_limit hδ a μ x).mul_const (v x)
  by_cases he : x ∈ retained a μ
  · simpa only [indicator_of_mem he, one_mul] using hx
  simpa only [indicator_of_notMem he, zero_mul] using hx

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
