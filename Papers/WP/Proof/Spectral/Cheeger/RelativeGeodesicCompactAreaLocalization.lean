import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Linarith

/-! Area change under a compactly supported homeomorphism localizes to a
finite family of scalar weights on its original support. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace WP.Spectral.RelativeGeodesic

/-- The movement of a side changes its area only on the compact support.
A finite partition equal to one on that support splits the change into
actual integrals of the original weights and their transported values. -/
theorem area_change_eq_sum_original_localized_integrals
    {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (A : X ≃ₜ X) (D K : Set X)
    (hD : MeasurableSet D) (hFixed : ∀ x ∉ K, A x = x)
    (weight : ι → X → ℝ) (hUnity : ∀ x ∈ K, ∑ i : ι, weight i x = 1)
    (hW : ∀ i, Integrable (weight i) μ) (hAW : ∀ i, Integrable (weight i ∘ A.symm) μ) :
    μ.real (A '' D) - μ.real D = ∑ i : ι,
      ((∫ x in A '' D, weight i (A.symm x) ∂μ) - ∫ x in D, weight i x ∂μ) := by
  let E := A '' D
  have hEmeas : MeasurableSet E := by
    change MeasurableSet (A '' D)
    rw [A.image_eq_preimage_symm]
    exact hD.preimage A.symm.continuous.measurable
  have hFixInv (x : X) (hx : x ∉ K) : A.symm x = x := A.symm_apply_eq.mpr (hFixed x hx).symm
  have hMemInv (x : X) (hx : x ∈ K) : A.symm x ∈ K := by
    by_contra h
    have he : A.symm x = x := (hFixed _ h).symm.trans (A.apply_symm_apply x)
    exact h (he.symm ▸ hx)
  let W (x : X) := ∑ i : ι, weight i x
  let V (x : X) := ∑ i : ι, weight i (A.symm x)
  have hInd : E.indicator (fun x => 1 - V x) = D.indicator (fun x => 1 - W x) := by
    funext x
    by_cases hx : x ∈ K
    · have hv : V x = 1 := hUnity _ (hMemInv x hx)
      have hw : W x = 1 := hUnity _ hx
      change E.indicator (fun x => 1 - V x) x = D.indicator (fun x => 1 - W x) x
      by_cases he : x ∈ E <;> by_cases hd : x ∈ D <;> simp [he,hd,hv,hw]
    · have hInv := hFixInv x hx
      have hIn : x ∈ E ↔ x ∈ D := by
        change x ∈ A '' D ↔ x ∈ D
        rw [A.image_eq_preimage_symm,Set.mem_preimage,hInv]
      have hv : V x = W x := by simp only [V,W,hInv]
      change E.indicator (fun x => 1 - V x) x = D.indicator (fun x => 1 - W x) x
      by_cases hd : x ∈ D
      · rw [Set.indicator_of_mem (hIn.mpr hd),Set.indicator_of_mem hd,hv]
      · rw [Set.indicator_of_notMem (fun h => hd (hIn.mp h)),Set.indicator_of_notMem hd]
  have hEq : (∫ x in E, (1 - V x) ∂μ) = (∫ x in D, (1 - W x) ∂μ) := by
    rw [← integral_indicator hEmeas,← integral_indicator hD,hInd]
  have hConst (S : Set X) : (∫ x in S, (1 : ℝ) ∂μ) = μ.real S := by
    simp only [integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ]
  have hVSummed : Integrable V μ := integrable_finsetSum _ (fun i _ => hAW i)
  have hWSummed : Integrable W μ := integrable_finsetSum _ (fun i _ => hW i)
  rw [integral_sub (integrable_const 1) hVSummed.integrableOn,
    integral_sub (integrable_const 1) hWSummed.integrableOn,hConst,hConst] at hEq
  have hIntA : (∫ x in E, V x ∂μ) = ∑ i : ι, ∫ x in E, weight i (A.symm x) ∂μ :=
    integral_finsetSum _ (fun i _ => (hAW i).integrableOn)
  have hInt : (∫ x in D, W x ∂μ) = ∑ i : ι, ∫ x in D, weight i x ∂μ :=
    integral_finsetSum _ (fun i _ => (hW i).integrableOn)
  rw [hIntA,hInt] at hEq
  change μ.real E - μ.real D = ∑ i : ι,
    ((∫ x in E, weight i (A.symm x) ∂μ) - ∫ x in D, weight i x ∂μ)
  rw [Finset.sum_sub_distrib]
  linarith only [hEq]

end WP.Spectral.RelativeGeodesic
