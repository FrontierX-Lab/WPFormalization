import Papers.WP.Proof.Local.OriginalCloseSet

/-! The error estimate survives size-biased selection in the original conditioned forest. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open OrdinaryOffspring.MarkedSpatialShape
open StarFactor ChildLaw NativeLawClosure

def treeRead (k : ℕ) (d : FiniteForestSeed) :=
  markedRead id finiteEmptyTree (jointCode (k+2) d)

theorem measurable_treeRead (k : ℕ) : Measurable (treeRead k) :=
  (measurable_markedRead measurable_id _).comp (measurable_jointCode _)

theorem selected_high {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, (finiteConditionedForestLaw (k+2)).real
      (treeRead k ⁻¹' goodChild v)ᶜ ≤ 2 * δ := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (goodChild_high hv hδ)
  filter_upwards [large_side_live δ hδ,eventually_ge_atTop (2*a)] with k hk hn
  let P := finiteConditionedForestLaw (k+2)
  let := markedForest_prob k
  let b := ENNReal.ofReal (1 - δ)
  have hg := measurableSet_goodChild v
  have hl : b * b ≤ P (treeRead k ⁻¹' goodChild v) := by
    have ht := markedRead_lower (k+2) measurable_id finiteEmptyTree hg b
      (fun m hm => ha m (by omega))
    rw [recordedJointLaw,Measure.map_apply (measurable_jointCode _)
      ((measurable_markedRead measurable_id _) hg)] at ht
    exact (mul_le_mul_right hk b).trans ht
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) hl
  rw [ENNReal.toReal_mul] at hh
  have hu : P.real univ = 1 := by simp [P,measureReal_def]
  have hb : 1 - δ ≤ b.toReal := by
    rcases le_total (1-δ) 0 with h|h
    · exact h.trans ENNReal.toReal_nonneg
    · exact (ENNReal.toReal_ofReal h).symm.le
  rw [measureReal_compl (measurable_treeRead k hg),hu]
  change b.toReal * b.toReal ≤ P.real _ at hh
  nlinarith [sq_nonneg (b.toReal - 1)]

end WP.V5.Brownian.BC.SelectedChildJoint
