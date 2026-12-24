import Papers.WP.Proof.Local.MarkedCycleModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeConditionedArityTightness

/-! Transfer the actual bridge mesh estimate through the good rotation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

open private actual_terminal conditioned_ae_endpoint from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeUncenteredCycleLimit

local instance arityPairSpace : MeasurableSpace C(I, ℝ) := borel _
local instance arityPairBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem bridge_cycle_pair {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ × ℕ)
    (he : (actualMarkedWordSum x).1 = -1) :
    CyclePair (actualMarkedWordArityPath x)
      (actualMarkedWordArityPath (actualMarkedBridgeSelectGoodWord hn x))
      (actualMarkedBridgeArityGridTime (actualMarkedBridgeGoodRotation hn x).isLt.le) := by
  refine ⟨actualMarkedWordArityPath_zero _,actualMarkedWordArityPath_zero _,?_,
    actualMarkedBridgeRotateWord_circular_path _ _ he⟩
  exact (actual_terminal hn x he).trans (actual_terminal hn _ (by
    rw [actualMarkedBridgeSelectGoodWord,actualMarkedBridgeRotateWord_sum,he])).symm

theorem mesh_closed (L : ℝ) : IsClosed (actualMarkedArityMeshBounded L) := by
  have he : actualMarkedArityMeshBounded L =
      ⋂ k : ℕ, ⋂ i : ℕ, ⋂ _ : i < 32^k, {f : C(I, ℝ) |
        |f (actualMarkedArityMesh k (i+1)) - f (actualMarkedArityMesh k i)| ≤ L * (1/2:ℝ)^k} := by
    ext f
    simp only [actualMarkedArityMeshBounded,mem_ofPred_eq,mem_iInter]
  rw [he]
  exact isClosed_iInter fun k => isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem mesh_cycle_bound (p : ProbabilityMeasure C(I, ℝ))
    {n : ℕ} (hn : 0 < n) (z : ℤ × ℤ) (hp : 0 < actualMarkedBridgePointMass n z)
    (hz : z.1 = -1) {L : ℝ} (hL : 0 ≤ L) :
    (actualMarkedBridgeCycleArityProbability p n z).toMeasure
      (actualMarkedArityMeshBounded (130 * L))ᶜ ≤
    actualMarkedBridgeArityPathLaw n z (closure (anchoredArityMeshBounded L))ᶜ := by
  rw [actualMarkedBridgeCycleArityProbability_toMeasure p hn z hp hz,
    actualMarkedBridgeArityPathLaw,Measure.map_apply (measurable_of_countable _)
      (mesh_closed _).measurableSet.compl,
    Measure.map_apply (measurable_of_countable _) isClosed_closure.measurableSet.compl]
  apply measure_mono_ae
  filter_upwards [conditioned_ae_endpoint n z] with x hx
  intro h
  by_contra! hf
  have hc : closure (anchoredArityMeshBounded L) ⊆ actualMarkedArityMeshBounded L :=
    closure_minimal (fun _ h' => h'.2) (mesh_closed _)
  exact h ((bridge_cycle_pair hn x (by rw [hx,hz])).mesh hL (hc (not_not.mp hf)))

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
