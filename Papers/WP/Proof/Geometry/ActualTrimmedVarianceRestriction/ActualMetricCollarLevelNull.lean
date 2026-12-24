import Papers.WP.Proof.Geometry.ActualGlobalTrialEnergy.ActualFiniteCutNeumannTrial
import Mathlib.Analysis.SpecificLimits.Basic

/-! The true subcollar area formula has continuous radius dependence; hence
an actual metric-distance level inside the standard simple collar is null.
No boundary-nullity or Neumann statement is assumed for the trimmed mask. -/

noncomputable section

open Set MeasureTheory Metric Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar PrimitiveAxisBridge FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

theorem actual_simple_subcollar_level_null (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (R : ℝ)
    (hR : R + 1 ≤ Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    OrbitSurface.area Gamma
      {p | infDist p (OrbitSurface.projection Gamma '' range (hyperbolicAxis gamma hgamma)) = R}
        = 0 := by
  let d := fun p : OrbitSurface Gamma =>
    infDist p (OrbitSurface.projection Gamma '' range (hyperbolicAxis gamma hgamma))
  let mu := OrbitSurface.area Gamma
  let S := {p | d p < R}
  let T := {p | d p = R}
  have hR0 : R ≤ Real.arsinh (1 / Real.sinh (translationLength gamma / 2)) := by
    linarith
  have hS : mu S = ENNReal.ofReal (2 * translationLength gamma * Real.sinh R) :=
    actual_simple_subcollar_area Gamma f hf F hF gamma hend hgamma R hR0
  have hT : MeasurableSet T :=
    (isClosed_eq (continuous_infDist_pt _) continuous_const).measurableSet
  have hdis : Disjoint S T := disjoint_left.mpr fun _ hs ht => (ne_of_lt hs) ht
  have hle (n : ℕ) : mu (S ∪ T) ≤
      ENNReal.ofReal (2 * translationLength gamma * Real.sinh (R + 1 / ((n : ℝ) + 1))) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hsub : S ∪ T ⊆ {p | d p < R + 1 / ((n : ℝ) + 1)} := by
      intro p hp
      rcases hp with hp | hp
      · exact hp.trans (lt_add_of_pos_right R (one_div_pos.mpr hn))
      · exact hp.trans_lt (lt_add_of_pos_right R (one_div_pos.mpr hn))
    have hwidth : R + 1 / ((n : ℝ) + 1) ≤
        Real.arsinh (1 / Real.sinh (translationLength gamma / 2)) := by
      have hfrac : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr (by linarith)
      linarith
    exact (measure_mono hsub).trans_eq
      (actual_simple_subcollar_area Gamma f hf F hF gamma hend hgamma _ hwidth)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal
      (2 * translationLength gamma * Real.sinh (R + 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (ENNReal.ofReal (2 * translationLength gamma * Real.sinh R))) := by
    apply ENNReal.tendsto_ofReal
    apply Tendsto.const_mul
    apply Real.continuous_sinh.continuousAt.tendsto.comp
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbound := ge_of_tendsto ht (Filter.Eventually.of_forall hle)
  rw [measure_union hdis hT, hS] at hbound
  exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    (by simpa only [add_zero] using hbound)) bot_le

end WP.V5.Stage1.FermiCollar
