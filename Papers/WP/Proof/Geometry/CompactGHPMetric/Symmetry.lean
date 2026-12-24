import Papers.WP.Proof.Geometry.CompactGHPMetric.Transport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory

namespace WP.V5.MeasuredGeometry

private theorem compatible_sum_costs_swap (X Y : CompactPointedMeasured)
    (m : MetricSpace (Y ⊕ X)) (hm : CompatibleSumMetric Y.toPointedMeasured X.toPointedMeasured m) :
    ∃ m' : MetricSpace (X ⊕ Y), CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m' ∧
      commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m' =
        commonAmbientGHPCost Y.toPointedMeasured X.toPointedMeasured m ∧
      commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m' =
        commonAmbientGPCost Y.toPointedMeasured X.toPointedMeasured m := by
  let _ : MetricSpace (Y ⊕ X) := m
  let _ : TopologicalSpace (Y ⊕ X) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (Y ⊕ X) := @borel (Y ⊕ X) instTopologicalSpaceSum
  let _ : BorelSpace (Y ⊕ X) :=
    ⟨congrArg (fun u => @borel (Y ⊕ X) u) (compact_compatible_sum_topology Y X m hm).symm⟩
  let e : X ⊕ Y ≃ Y ⊕ X := Equiv.sumComm X Y
  let m' : MetricSpace (X ⊕ Y) := MetricSpace.induced e e.injective m
  let _ : MetricSpace (X ⊕ Y) := m'
  have hE : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  have hm' : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m' := by
    constructor <;> apply Isometry.of_dist_eq
    · exact hm.2.dist_eq
    · exact hm.1.dist_eq
  have h' := common_ambient_costs_eq_of_isometry X Y m' hm' e hE
  refine ⟨m', hm', ?_, ?_⟩
  · change _ = ambientCompactGHPCost Y X Sum.inl Sum.inr
    rw [h'.1]
    change ambientCompactGHPCost X Y Sum.inr Sum.inl = _
    unfold ambientCompactGHPCost
    rw [dist_comm,hausdorffDist_comm,levyProkhorovDist_comm]
  · change _ = ambientCompactGPCost Y X Sum.inl Sum.inr
    rw [h'.2]
    change ambientCompactGPCost X Y Sum.inr Sum.inl = _
    unfold ambientCompactGPCost
    rw [dist_comm,levyProkhorovDist_comm]

private theorem compact_ghp_le_swap (X Y : CompactPointedMeasured) :
    compactGHP X.toPointedMeasured Y.toPointedMeasured ≤
      compactGHP Y.toPointedMeasured X.toPointedMeasured := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨_,⟨m,hm,rfl⟩,hb⟩ := (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow Y X)
    (CompactMeasuredComparison.ghp_cost_set_nonempty Y X)).mp (lt_add_of_pos_right _ hε)
  obtain ⟨m',hm',hSwap,_⟩ := compatible_sum_costs_swap X Y m hm
  have h := csInf_le (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y)
    (show commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m' ∈ _ from ⟨m',hm',rfl⟩)
  rw [hSwap] at h
  exact h.trans hb.le

theorem compact_ghp_symm (X Y : CompactPointedMeasured) :
    compactGHP X.toPointedMeasured Y.toPointedMeasured =
      compactGHP Y.toPointedMeasured X.toPointedMeasured :=
  le_antisymm (compact_ghp_le_swap X Y) (compact_ghp_le_swap Y X)

private theorem compact_gp_le_swap (X Y : CompactPointedMeasured) :
    compactGP X.toPointedMeasured Y.toPointedMeasured ≤
      compactGP Y.toPointedMeasured X.toPointedMeasured := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨_,⟨m,hm,rfl⟩,hb⟩ := (csInf_lt_iff (CompactMeasuredComparison.gp_cost_set_bddBelow Y X)
    (CompactMeasuredComparison.gp_cost_set_nonempty Y X)).mp (lt_add_of_pos_right _ hε)
  obtain ⟨m',hm',_,hSwap⟩ := compatible_sum_costs_swap X Y m hm
  have h := csInf_le (CompactMeasuredComparison.gp_cost_set_bddBelow X Y)
    (show commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m' ∈ _ from ⟨m',hm',rfl⟩)
  rw [hSwap] at h
  exact h.trans hb.le

theorem compact_gp_symm (X Y : CompactPointedMeasured) :
    compactGP X.toPointedMeasured Y.toPointedMeasured =
      compactGP Y.toPointedMeasured X.toPointedMeasured :=
  le_antisymm (compact_gp_le_swap X Y) (compact_gp_le_swap Y X)

end WP.V5.MeasuredGeometry
