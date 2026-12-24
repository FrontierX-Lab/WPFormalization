import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCovariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A continuous family on an open chart remains continuous at its points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


theorem continuousAt_open_one {Z E : Type*} [TopologicalSpace Z] [TopologicalSpace E]
    {O : Set Z} (ho : IsOpen O) {F : Z → E} {f : O → E} (hf : Continuous f)
    (h : ∀ z : O, F z.val = f z) (z : O) : ContinuousAt F z.val := by
  have e : F ∘ (Subtype.val : O → Z) = f := funext h
  rw [ContinuousAt,← ho.isOpenEmbedding_subtypeVal.map_nhds_eq,tendsto_map'_iff,e,h]
  exact hf.continuousAt

theorem continuousAt_open_snd {Z E : Type*} [TopologicalSpace Z] [TopologicalSpace E]
    {O : Set Z} (ho : IsOpen O) {F : Z → ℝ → E} {f : O → ℝ → E}
    (hf : Continuous (uncurry f)) (h : ∀ z : O, F z.val = f z)
    (z : O) (a : ℝ) : ContinuousAt (uncurry F) (z.val,a) := by
  let p := Prod.map (Subtype.val : O → Z) (id : ℝ → ℝ)
  have hp : Topology.IsOpenEmbedding p :=
    ho.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id
  have e : uncurry F ∘ p = uncurry f := funext fun w => congrFun (h w.1) w.2
  change Tendsto (uncurry F) (𝓝 (p (z,a))) (𝓝 ((uncurry F ∘ p) (z,a)))
  rw [← hp.map_nhds_eq,tendsto_map'_iff,e]
  exact hf.continuousAt

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
