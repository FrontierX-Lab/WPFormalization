import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPartitionPoleMass
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedData

/-! The original square partition counts the low-mode mass in the very
same fundamental domain as the compact and end Green traces. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

/-- The compact and end masses of the same actual original Hilbert
vector add to its squared norm in the original fundamental domain. -/
theorem original_green_partition_mode_mass
    {ι : Type*} [Fintype ι] (s : ℝ≥0)
    (core : ActualPDE.Surface (sourceGroup s) → ℝ)
    (ends : ι → ActualPDE.Surface (sourceGroup s) → ℝ)
    (hCore : Measurable core) (hEnds : ∀ i, Measurable (ends i))
    (hSq : ∀ q, core q ^ 2 + ∑ i, ends i q ^ 2 = 1)
    (u : normalSourceHilbert literalNormalSourceFamily s) :
    let Γ := sourceGroup s
    let D := OrbitSurface.fundamentalDomain Γ
    let π := OrbitSurface.projection Γ
    (∫ x in D, core (π x) ^ 2 * ‖u (π x)‖ ^ 2) +
      (∑ i, ∫ x in D, ends i (π x) ^ 2 * ‖u (π x)‖ ^ 2) = ‖u‖ ^ 2 := by
  classical
  let Γ := sourceGroup s
  let Q := ActualPDE.Surface Γ
  let D := OrbitSurface.fundamentalDomain Γ
  let π := OrbitSurface.projection Γ
  let μ := ActualPDE.surfaceArea Γ
  let ν := (volume : Measure ℍ).restrict D
  let B (q : Q) := ‖u q‖ ^ 2
  let L (q : Q) := core q ^ 2
  let E (i : ι) (q : Q) := ends i q ^ 2
  have hπ : MeasurePreserving π ν μ :=
    ⟨OrbitSurface.measurable_projection Γ,
      (OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)).symm⟩
  have hB : Integrable B μ := (Lp.memLp u).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hNorm : ‖u‖ ^ 2 = ∫ q, B q ∂μ := by
    simpa only [B,sub_zero] using norm_L2_sub_sq_eq_integral u 0 u (fun _ => 0)
      Filter.EventuallyEq.rfl (Lp.coeFn_zero ℂ 2 μ)
  have hLB (q : Q) : ‖L q‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (core q))]
    have hOther : 0 ≤ ∑ i, ends i q ^ 2 := by positivity
    linarith only [hOther,hSq q]
  have hEB (i : ι) (q : Q) : ‖E i q‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (ends i q))]
    have hBelow : ends i q ^ 2 ≤ ∑ j, ends j q ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (ends j q)) (Finset.mem_univ i)
    linarith only [hBelow,sq_nonneg (core q),hSq q]
  have hLI : Integrable (fun x => L (π x) * B (π x)) ν :=
    hπ.integrable_comp_of_integrable
      (hB.bdd_mul (hCore.pow_const 2).aestronglyMeasurable (ae_of_all _ hLB))
  have hEI (i : ι) : Integrable (fun x => E i (π x) * B (π x)) ν :=
    hπ.integrable_comp_of_integrable
      (hB.bdd_mul ((hEnds i).pow_const 2).aestronglyMeasurable (ae_of_all _ (hEB i)))
  change (∫ x, L (π x) * B (π x) ∂ν) + (∑ i, ∫ x, E i (π x) * B (π x) ∂ν) = _
  calc
    _ = ∫ x, L (π x) * B (π x) + ∑ i, E i (π x) * B (π x) ∂ν := by
      rw [integral_add hLI (integrable_finsetSum _ (fun i _ => hEI i)),
        integral_finsetSum _ (fun i _ => hEI i)]
    _ = ∫ x, B (π x) ∂ν := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change L (π x) * B (π x) + (∑ i, E i (π x) * B (π x)) = B (π x)
      rw [← Finset.sum_mul,← add_mul,show L (π x) + ∑ i, E i (π x) = 1 from hSq _,one_mul]
    _ = _ := by
      rw [hNorm,← hπ.map_eq]
      exact (integral_map hπ.measurable.aemeasurable hB.aestronglyMeasurable).symm

end WP.V5.Spectral.SchulzeExact
