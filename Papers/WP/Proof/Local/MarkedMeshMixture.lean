import Papers.WP.Proof.Local.MarkedCycleTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit

/-! Convert the exact countable bridge mixture into a single integral over marked words. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open private wordLength measurable_wordLength from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit

local instance meshMixSpace : MeasurableSpace C(I, ℝ) := borel _
local instance meshMixBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem arity_mix (p : ProbabilityMeasure C(I, ℝ)) {N : ℕ} (hn : 0 < N)
    (S : Set C(I, ℝ)) (hS : MeasurableSet S) :
    ChildLaw.conditionedChild N (originalOrdinaryTreeArityPath ⁻¹' S) =
      ∫⁻ t, (actualMarkedBridgeCycleArityProbability p (wordLength t) (-1, N)).toMeasure S
        ∂ChildLaw.conditionedChild N := by
  let F (n : ℕ) := (actualMarkedBridgeCycleArityProbability p n (-1, N)).toMeasure S
  change _ = ∫⁻ t, F (wordLength t) ∂ChildLaw.conditionedChild N
  rw [← Measure.map_apply measurable_originalOrdinaryTreeArityPath hS,
    originalOrdinaryTreeArityPath_conditionedChild_mixture p N hn,Measure.sum_apply _ hS,
    ← lintegral_map (measurable_of_countable F) measurable_wordLength,lintegral_countable']
  apply tsum_congr
  intro n
  rw [Measure.map_apply measurable_wordLength (measurableSet_singleton _),mul_comm]
  rfl

theorem residual_box {B : ℝ} (hB : 0 ≤ B) :
    IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (-B) B) ∧
      (Icc (-1:ℝ) 1 ×ˢ Icc (-B) B).Nonempty :=
  ⟨isCompact_Icc.prod isCompact_Icc,⟨(0,0),by simp [hB]⟩⟩

theorem scaled_in_box {n : ℕ} (hn : 0 < n) (l : ℤ) {B : ℝ}
    (hb : |(actualMarkedBridgeScaledEndpoint n (-1, l)).2| ≤ B) :
    actualMarkedBridgeScaledEndpoint n (-1, l) ∈ Icc (-1:ℝ) 1 ×ˢ Icc (-B) B := by
  refine ⟨?_,abs_le.mp hb⟩
  have ha : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hi := inv_le_one_of_one_le₀ ha
  simp only [actualMarkedBridgeScaledEndpoint,Prod.smul_fst,smul_eq_mul,
    Int.cast_neg,Int.cast_one,mul_neg,mul_one,mem_Icc]
  exact ⟨neg_le_neg hi,(neg_nonpos.mpr (by positivity)).trans zero_le_one⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
