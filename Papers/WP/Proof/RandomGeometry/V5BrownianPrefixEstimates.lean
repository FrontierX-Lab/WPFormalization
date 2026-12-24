import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
New deterministic/probabilistic steps from v5 Appendix S.
These lemmas do not assume independence and do not assert existence of the BC coupling.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WP.V5.BrownianPrefix

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Truncate before applying Markov: no independence among the side trees is used. -/
theorem sum_tail_le_truncation (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ι → Ω → ℝ) (x : ℝ) (hx : 0 < x)
    (hZ : ∀ i ω, 0 ≤ Z i ω)
    (hint : ∀ i, Integrable ({ω | Z i ω ≤ x}.indicator (Z i)) μ) :
    μ.real {ω | x < ∑ i, Z i ω} ≤
      (∑ i, μ.real {ω | x < Z i ω}) +
        (∑ i, ∫ ω, {ω | Z i ω ≤ x}.indicator (Z i) ω ∂μ) / x := by
  classical
  let W : ι → Ω → ℝ := fun i ↦ {ω | Z i ω ≤ x}.indicator (Z i)
  have hW : ∀ i ω, 0 ≤ W i ω := by
    intro i ω
    exact indicator_nonneg (fun ω _ ↦ hZ i ω) ω
  have hiW : Integrable (fun ω ↦ ∑ i, W i ω) μ :=
    integrable_finsetSum _ (fun i _ ↦ hint i)
  have hsub : {ω | x < ∑ i, Z i ω} ⊆
      (⋃ i, {ω | x < Z i ω}) ∪ {ω | x ≤ ∑ i, W i ω} := by
    intro ω hω
    by_cases hlarge : ∃ i, x < Z i ω
    · exact Or.inl (mem_iUnion.mpr hlarge)
    · right
      have heq : ∀ i, W i ω = Z i ω := by
        intro i
        simp only [W, Set.indicator_of_mem
          (show ω ∈ {ω | Z i ω ≤ x} from not_lt.mp (fun h ↦ hlarge ⟨i, h⟩))]
      have hω' : x < ∑ i, Z i ω := hω
      simpa only [mem_ofPred_eq, heq] using hω'.le
  have hmarkov : μ.real {ω | x ≤ ∑ i, W i ω} ≤
      (∫ ω, ∑ i, W i ω ∂μ) / x := by
    apply (le_div_iff₀ hx).mpr
    rw [mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun ω ↦ Finset.sum_nonneg fun i _ ↦ hW i ω) hiW x
  calc
    μ.real {ω | x < ∑ i, Z i ω} ≤
        μ.real ((⋃ i, {ω | x < Z i ω}) ∪ {ω | x ≤ ∑ i, W i ω}) :=
      measureReal_mono hsub
    _ ≤ μ.real (⋃ i, {ω | x < Z i ω}) + μ.real {ω | x ≤ ∑ i, W i ω} :=
      measureReal_union_le _ _
    _ ≤ (∑ i, μ.real {ω | x < Z i ω}) +
        (∫ ω, ∑ i, W i ω ∂μ) / x :=
      add_le_add (measureReal_iUnion_fintype_le _) hmarkov
    _ = _ := by rw [integral_finsetSum _ (fun i _ ↦ hint i)]

/-- Equation (bp-prefix-mass), with the constant made explicit as `2*C`.
The one-variable tail and truncated moment inputs are exactly the BC coefficient bounds. -/
theorem sum_tail_le_sqrt (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ι → Ω → ℝ) (x C : ℝ) (hx : 0 < x)
    (hZ : ∀ i ω, 0 ≤ Z i ω)
    (hint : ∀ i, Integrable ({ω | Z i ω ≤ x}.indicator (Z i)) μ)
    (htail : ∀ i, μ.real {ω | x < Z i ω} ≤ C / Real.sqrt x)
    (hmoment : ∀ i, (∫ ω, {ω | Z i ω ≤ x}.indicator (Z i) ω ∂μ) ≤
      C * Real.sqrt x) :
    μ.real {ω | x < ∑ i, Z i ω} ≤ 2 * C * Fintype.card ι / Real.sqrt x := by
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  calc
    μ.real {ω | x < ∑ i, Z i ω} ≤
        (∑ i, μ.real {ω | x < Z i ω}) +
          (∑ i, ∫ ω, {ω | Z i ω ≤ x}.indicator (Z i) ω ∂μ) / x :=
      sum_tail_le_truncation μ Z x hx hZ hint
    _ ≤ (∑ _i : ι, C / Real.sqrt x) + (∑ _i : ι, C * Real.sqrt x) / x := by
      gcongr with i
      · exact htail i
      · exact hmoment i
    _ = 2 * C * Fintype.card ι / Real.sqrt x := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hsqrt.ne', hx.ne']
      rw [Real.sq_sqrt hx.le]
      ring

end WP.V5.BrownianPrefix
