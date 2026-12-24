import Papers.WP.Proof.Local.MarkedPhysicalRank

/-! A shared high probability event for the entry and exit clocks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def entryFailure (r : ℝ) : Set FiniteTree :=
  {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ (i : ℕ) (_ : i < (ordinaryMarkedWordReadout t).length) (q : List (List Bool)),
      (actualOrdinaryPreorderPortPaths u)[i]? = some q ∧
      r ≤ |actualOrdinaryPhysicalEntryTime t q.flatten -
        (i : ℝ) / (ordinaryMarkedWordReadout t).length|}

def exitFailure (r : ℝ) : Set FiniteTree :=
  {t | ∃ (v u : OrdinaryExplorationTree) (i : ℕ) (q : List (List Bool))
    (b c : Word), v.val.val = t ∧
    (actualOrdinaryPreorderPortPaths v)[i]? = some q ∧
    treeAfter (WP.V5.Brownian.BC.decode t.1 t.2) q.flatten =
      some (WP.V5.Brownian.BC.decode u.val.val.1 u.val.val.2) ∧
    b.length = i ∧ ordinaryMarkedWordReadout t =
      b ++ ordinaryMarkedWordReadout u.val.val ++ c ∧
    r ≤ |actualOrdinaryPhysicalExitTime t q.flatten -
      ((i + (ordinaryMarkedWordReadout u.val.val).length : ℕ) : ℝ) /
        (ordinaryMarkedWordReadout t).length|}

theorem physicalClock_high {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ChildLaw.conditionedChild N (entryFailure r ∪ exitFailure r) ≤
      ENNReal.ofReal δ := by
  let p := originalHalfTypePhysicalContourExcursionProbability
  have h₁ := originalHalfType_fixedLeaf_uniform_physical_entry_clock_vanishes p r hr
  have h₂ := originalHalfType_fixedLeaf_uniform_physical_exit_clock_vanishes p r hr
  have hh := gt_mem_nhds (half_pos hδ)
  filter_upwards [eventually_gt_atTop 0,h₁.eventually hh,h₂.eventually hh] with N hn ha hb
  have := ChildLaw.conditionedChild_probability N hn
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
  exact (measureReal_union_le _ _).trans ((add_le_add ha.le hb.le).trans (add_halves δ).le)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
