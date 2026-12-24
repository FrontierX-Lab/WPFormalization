import Papers.WP.Proof.Local.MarkedMeshResidual

/-! High probability mesh control in the genuine conditioned child. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open private conditioned_leaf_count conditioned_wordLength_ge scaled_endpoint_eq_residual from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit

local instance meshTightSpace : MeasurableSpace C(I, ℝ) := borel _
local instance meshTightBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

def residualTail (B : ℝ) : Set FiniteTree :=
  {t | B ≤ |originalOrdinaryMarkedScaledRedResidual t|}

theorem arity_tight_mesh {B : ℝ} (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℕ in atTop,
      (ChildLaw.conditionedChild N).real
        (originalOrdinaryTreeArityPath ⁻¹' (actualMarkedArityMeshBounded L)ᶜ) ≤
        ε + (ChildLaw.conditionedChild N).real (residualTail B) := by
  let p : ProbabilityMeasure C(I, ℝ) := ⟨Measure.dirac 0, inferInstance⟩
  obtain ⟨hK,hne⟩ := residual_box hB
  obtain ⟨L,hL,hc⟩ := cycle_mesh_tight p hK hne ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp hc
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop M] with N hn hm
  let μ := ChildLaw.conditionedChild N
  have : IsProbabilityMeasure μ := ChildLaw.conditionedChild_probability _ hn
  let S := (actualMarkedArityMeshBounded L)ᶜ
  have ht : MeasurableSet (residualTail B) :=
    measurableSet_le measurable_const measurable_originalOrdinaryMarkedScaledRedResidual.abs
  let F (t : FiniteTree) :=
    (actualMarkedBridgeCycleArityProbability p (ordinaryMarkedWordReadout t).length
      (-1, (N : ℤ))).toMeasure S
  have hF : (∫⁻ t, F t ∂μ) ≤ ENNReal.ofReal ε + μ (residualTail B) := by
    have hI : (∫⁻ t, ENNReal.ofReal ε + (residualTail B).indicator 1 t ∂μ) =
        ENNReal.ofReal ε + μ (residualTail B) := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_indicator_one ht]
    rw [← hI]
    apply lintegral_mono_ae
    filter_upwards [conditioned_leaf_count N,conditioned_wordLength_ge N] with t h₁ h₂
    by_cases hb : t ∈ residualTail B
    · rw [indicator_of_mem hb,Pi.one_apply]
      exact (prob_le_one (μ := (actualMarkedBridgeCycleArityProbability p
        (ordinaryMarkedWordReadout t).length (-1, (N : ℤ))).toMeasure)).trans
          (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_notMem hb,add_zero]
    have he := scaled_endpoint_eq_residual N t h₁
    have hh := scaled_in_box (hn.trans_le h₂) (N : ℤ)
      (he ▸ (show |originalOrdinaryMarkedScaledRedResidual t| ≤ B from
        le_of_not_ge hb))
    exact hM _ (hm.trans h₂) _ hh rfl
  unfold Measure.real
  rw [arity_mix p hn _ (mesh_closed L).measurableSet.compl]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,measure_ne_top μ _⟩) hF).trans ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top μ _),ENNReal.toReal_ofReal hε.le]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
