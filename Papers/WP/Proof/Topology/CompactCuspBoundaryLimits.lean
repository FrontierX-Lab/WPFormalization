import Papers.WP.Proof.Geometry.ActualFiniteCutCellularEuler
import Papers.WP.Proof.Geometry.ActualSingleCuspPushIn

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Topology.CompactBoundaryLimits

/-- Finite closed images of one genuine compact buffer retain every limiting endpoint. -/
theorem lift_finite_closed_levels {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Finite ι] (A : Set X) (hA : IsCompact A) (f : X → Y) (hf : Continuous f)
    (height : ι → X → ℝ) (hh : ∀ i, Continuous (height i)) (level : ι → ℝ)
    (S : Set Y) (hS : S ⊆ ⋃ i, f '' (A ∩ {x | level i < height i x}))
    (p : Y) (hp : p ∈ closure S) :
    ∃ i, ∃ x ∈ A, level i ≤ height i x ∧ f x = p := by
  have hc : IsClosed (⋃ i, f '' (A ∩ {x | level i ≤ height i x})) := by
    apply isClosed_iUnion_of_finite
    intro i
    exact ((hA.inter_right (isClosed_le continuous_const (hh i))).image hf).isClosed
  have hs : S ⊆ ⋃ i, f '' (A ∩ {x | level i ≤ height i x}) := by
    intro y hy
    obtain ⟨i, x, ⟨hxA, hx⟩, rfl⟩ := mem_iUnion.mp (hS hy)
    exact mem_iUnion.mpr ⟨i, x, ⟨hxA, le_of_lt (show level i < height i x from hx)⟩, rfl⟩
  obtain ⟨i, x, ⟨hxA, hx⟩, hxp⟩ := mem_iUnion.mp (closure_minimal hs hc hp)
  exact ⟨i, x, hxA, hx, hxp⟩

theorem frontier_in_closure_remove_closed {X : Type} [TopologicalSpace X]
    (S T : Set X) (hT : IsClosed T) (p : X) (hp : p ∈ closure S) (hnot : p ∉ T) :
    p ∈ closure (S \ T) := by
  rw [_root_.mem_closure_iff] at hp ⊢
  intro U hU hpU
  obtain ⟨x, ⟨hxU, hxT⟩, hxS⟩ := hp (U ∩ Tᶜ) (hU.inter hT.isOpen_compl) ⟨hpU, hnot⟩
  exact ⟨x, hxU, hxS, hxT⟩

end WP.Topology.CompactBoundaryLimits

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A strictly deeper original closed cusp lies in the original shallower open cusp. -/
theorem class_closed_deeper_subset (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hb : b < 1 / 4) (c : ParabolicCuspClass Γ) :
    closure (cuspClassRegionAt Γ a c) ⊆ cuspClassRegionAt Γ b c := by
  rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
  exact PushIn.innerClosedTail_subset_outer Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) a b ha hab hb

/-- Finiteness of actual cusp classes suffices; no finite area of the whole Γ quotient is used. -/
theorem class_frontier_not_closure_deeper [Finite (ParabolicCuspClass Γ)]
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1 / 4)
    (c : ParabolicCuspClass Γ) (p : OrbitSurface Γ)
    (hp : p ∈ frontier (cuspClassRegionAt Γ b c)) :
    p ∉ closure (parabolicThinPart Γ a) := by
  have hpc := hp
  rw [(isOpen_cuspClassRegionAt Γ b c).frontier_eq] at hpc
  rw [parabolicThinPart_eq_cuspClassRegions, closure_iUnion_of_finite]
  intro hh
  obtain ⟨d, hd⟩ := mem_iUnion.mp hh
  by_cases hdc : d = c
  · subst d
    exact hpc.2 (class_closed_deeper_subset Γ a b ha hab hb c hd)
  · have hpcq := closure_cuspClassRegionAt_subset_quarter Γ b (ha.trans hab) hb c hpc.1
    have hpdq := closure_cuspClassRegionAt_subset_quarter Γ a ha (hab.trans hb) d hd
    exact disjoint_left.mp (cuspClassQuarterRegions_pairwiseDisjoint Γ (Ne.symm hdc)) hpcq hpdq

theorem class_frontier_approached_from_buffer [Finite (ParabolicCuspClass Γ)]
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1 / 4)
    (c : ParabolicCuspClass Γ) (p : OrbitSurface Γ)
    (hp : p ∈ frontier (cuspClassRegionAt Γ b c)) :
    p ∈ closure (cuspClassRegionAt Γ b c \ closure (parabolicThinPart Γ a)) :=
  WP.Topology.CompactBoundaryLimits.frontier_in_closure_remove_closed _ _ isClosed_closure p
    (frontier_subset_closure hp) (class_frontier_not_closure_deeper Γ a b ha hab hb c p hp)

end WP.Geometry.HyperbolicCusps
