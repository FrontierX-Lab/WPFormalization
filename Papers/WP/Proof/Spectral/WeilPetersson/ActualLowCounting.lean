import Papers.WP.Proof.Spectral.CriticalMatching.CuspidalDomination
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

/-! Finite counting measures on the original lift, with both cusp subspaces
and the physical scaling taken on that same surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set MeasureTheory PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

private theorem actual_energy_finite :
    IsFiniteMeasure (ActualOperator.lowEnergyMeasure Γ hG) := by
  have h : {e : ActualOperator.LowEnergy | e.val ≤ (1/4 : ℝ)} = univ :=
    eq_univ_of_forall fun e => e.property.2.le
  exact ⟨h ▸ actualLowMeasure_window_lt_top Γ hG (1/4)⟩

private theorem subspace_integer
    (V : ℝ → Submodule ℂ (ActualPDE.L2Space Γ))
    (hV : ∀ e : ActualOperator.LowEnergy, V e.val ≤
      eigenspace (ActualOperator.laplacian Γ hG) e.val)
    (μ : Measure ActualOperator.LowEnergy)
    (hμ : μ = Measure.sum fun e : ActualOperator.LowEnergy =>
      if 0 < e.val then extendedDimension (V e.val) • Measure.dirac e else 0) :
    ∀ B : Set ActualOperator.LowEnergy, MeasurableSet B → ∃ k : ℕ, μ B = (k : ℝ≥0∞) := by
  classical
  intro B hB
  let hf := actualWindowEnergies_finite Γ hG (1/4)
  let A := ActualOperator.laplacian Γ hG
  let _ (e : ActualOperator.LowEnergy) : FiniteDimensional ℂ (eigenspace A e.val) :=
    ActualOperator.finite_area_eigenspaces Γ hG e.val
  let _ (e : ActualOperator.LowEnergy) : FiniteDimensional ℂ (V e.val) :=
    Submodule.finiteDimensional_of_le (hV e)
  refine ⟨∑ e ∈ hf.toFinset, if e ∈ B then Module.finrank ℂ (V e.val) else 0, ?_⟩
  rw [hμ, Measure.sum_apply _ hB, Nat.cast_sum]
  refine (tsum_eq_sum (s := hf.toFinset) fun e he => ?_).trans ?_
  · by_cases hp : 0 < e.val
    · have hnone : ¬ IsEigenvalue A e.val := fun heig =>
        he (hf.mem_toFinset.mpr ⟨hp, e.property.2.le, heig⟩)
      have hz : extendedDimension (V e.val) = 0 :=
        nonpos_iff_eq_zero.mp ((extendedDimension_mono (hV e)).trans
          (multiplicity_eq_zero_of_not_eigenvalue _ _ hnone).le)
      rw [ite_eq_left hp, hz, zero_smul]
      rfl
    · rw [ite_eq_right hp]
      rfl
  · apply Finset.sum_congr rfl
    intro e he
    have hp := (hf.mem_toFinset.mp he).1
    rw [ite_eq_left hp, Measure.smul_apply, extendedDimension_eq_finrank, Measure.dirac_apply' _ hB]
    by_cases h : e ∈ B <;> simp [h]

local instance : LocallyCompactSpace ActualOperator.LowEnergy :=
  isLocallyClosed_Ico.locallyCompactSpace

private theorem subspace_counting
    (V : ℝ → Submodule ℂ (ActualPDE.L2Space Γ))
    (hV : ∀ e : ActualOperator.LowEnergy, V e.val ≤
      eigenspace (ActualOperator.laplacian Γ hG) e.val)
    (μ : Measure ActualOperator.LowEnergy)
    (hμ : μ = Measure.sum fun e : ActualOperator.LowEnergy =>
      if 0 < e.val then extendedDimension (V e.val) • Measure.dirac e else 0)
    (hle : μ ≤ ActualOperator.lowEnergyMeasure Γ hG) :
    CountingCertificate ActualOperator.LowEnergy μ := by
  let _ := actual_energy_finite Γ hG
  let _ : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (hle univ) (measure_lt_top _ _)⟩
  exact ⟨inferInstance, inferInstance, fun B hB _ => subspace_integer Γ hG V hV μ hμ B hB⟩

theorem actual_low_counting :
    CountingCertificate ActualOperator.LowEnergy (ActualOperator.lowEnergyMeasure Γ hG) :=
  subspace_counting Γ hG (eigenspace (ActualOperator.laplacian Γ hG))
    (fun _ => le_rfl) _ rfl le_rfl

theorem actual_residual_counting (C : Cusps.CuspAtlas Γ) :
    CountingCertificate ActualOperator.LowEnergy (Cusps.residualLowMeasure C hG) := by
  refine subspace_counting Γ hG (Cusps.residualEigenspace C hG)
    ?_ _ rfl (residualLowMeasure_le_total Γ C hG)
  intro e
  rw [Cusps.residualEigenspace, ite_eq_left (And.intro e.property.1 e.property.2)]
  exact inf_le_left

theorem actual_cuspidal_counting (C : Cusps.CuspAtlas Γ) :
    CountingCertificate ActualOperator.LowEnergy (Cusps.cuspidalLowMeasure C hG) :=
  subspace_counting Γ hG (Cusps.cuspidalEigenspace C hG)
    (fun _ => inf_le_left) _ rfl (cuspidalLowMeasure_le_total Γ C hG)

theorem actual_scaled_counting (a : ℝ) (ha : 0 ≤ a) :
    CountingCertificate ℝ≥0 ((ActualOperator.lowEnergyMeasure Γ hG).map (scaleEnergy a ha)) := by
  let _ := actual_energy_finite Γ hG
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro B hB _
  have hm : Measurable (scaleEnergy a ha) :=
    (measurable_const.mul measurable_subtype_coe).subtype_mk
  rw [Measure.map_apply hm hB]
  exact subspace_integer Γ hG (eigenspace (ActualOperator.laplacian Γ hG))
    (fun _ => le_rfl) _ rfl _ (hm hB)

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)

theorem source_low_counting (g n : ℕ) (hs : WP.Stable g n) :
    LowCountingCertificate (literalFamily W hGraph g n hs) :=
  fun X => actual_low_counting (sourceLift W g n hs X).group (hGraph g n hs X)

theorem source_scaled_counting (g n : ℕ) (hs : WP.Stable g n) :
    ScaledCountingCertificate (literalFamily W hGraph g n hs) P g n :=
  fun X => actual_scaled_counting (sourceLift W g n hs X).group (hGraph g n hs X)
    _ (supercriticalScale_nonnegative P g n)

theorem source_cusp_counting (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    CountingCertificate _ (Cusps.residualLowMeasure
      ((literalCuspData W hGraph).atlas g n hs X) (hGraph g n hs X)) ∧
    CountingCertificate _ (Cusps.cuspidalLowMeasure
      ((literalCuspData W hGraph).atlas g n hs X) (hGraph g n hs X)) ∧
    ∀ ε : ℝ, cuspWindowCount B (literalFamily W hGraph) (literalCuspData W hGraph)
      g n hs ε X < ⊤ := by
  let Δ := (sourceLift W g n hs X).group
  let D := (literalCuspData W hGraph).atlas g n hs X
  have h := hGraph g n hs X
  refine ⟨actual_residual_counting Δ h D, actual_cuspidal_counting Δ h D, fun ε => ?_⟩
  let _ := actual_energy_finite Δ h
  exact lt_of_le_of_lt (cuspidalLowMeasure_le_total Δ D h _) (measure_lt_top _ _)

end WP.V5.Task2.CriticalMoving.Wrappers
