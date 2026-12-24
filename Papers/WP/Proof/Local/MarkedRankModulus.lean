import Papers.WP.Proof.Local.MarkedRankMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourHeightWeakTransfer
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit

/-! Uniform control over all preorder intervals via the arity path law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

local instance rankModSpace : MeasurableSpace C(I, ℝ) := borel _
local instance rankModBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

/-- The entire preorder grid, including the last vertex, approximates
the continuous path simultaneously on every subinterval. -/
theorem rank_min_modulus (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (ChildLaw.conditionedChild (n+1)).real
      {t | ∃ x y : I, ε < |sampledMin (ordinaryMarkedWordReadout t) x y
        (originalOrdinaryTreeArityPath t) -
          intervalMin x y (originalOrdinaryTreeArityPath t)|} < η := by
  have weak := originalOrdinaryLeafConditionedArity_weak_limit
    (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure C(I, ℝ))
  obtain ⟨δ,hδ,ht⟩ := weak_contour_uniform_modulus _ _ weak ε η hε hη
  filter_upwards [ht,(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (ge_mem_nhds hδ)] with n hn hn'
  let μ := ChildLaw.conditionedChild (n+1)
  let A := {f : C(I, ℝ) | ∃ s t : I, dist s t ≤ δ ∧ ε ≤ dist (f s) (f t)}
  have : IsProbabilityMeasure μ := ChildLaw.conditionedChild_probability _ (Nat.succ_pos _)
  change (μ.map originalOrdinaryTreeArityPath).real A < η at hn
  refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (le_trans
    (measure_mono_ae ?_) (Measure.le_map_apply
      (measurable_originalOrdinaryTreeArityPath.aemeasurable (μ := μ)) A))) hn
  filter_upwards [length_ge_leaves (n+1)] with t ht'
  rintro ⟨x,y,hxy⟩
  by_contra ha
  refine (not_le.mpr hxy) (min_approx (by omega) x y _ ε ?_)
  intro u v huv
  have hlen : (n : ℝ) + 1 ≤ (ordinaryMarkedWordReadout t).length := by exact_mod_cast ht'
  by_contra! h
  exact ha ⟨u,v,huv.trans ((one_div_le_one_div_of_le (by positivity) hlen).trans hn'),h.le⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
