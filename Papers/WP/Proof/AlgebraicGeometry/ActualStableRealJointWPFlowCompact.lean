import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowRestrict

/-! Local coefficients suffice on a compact planar region. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open MeasureTheory
local notation "𝔻₀" => ball (0 : ℂ) 1
variable {x : E} {H : E → ℂ → ℂ} {S T : Set ℂ}


theorem paste_compact (ht : IsCompact T)
    (h : ∀ u ∈ T, ∃ U ∈ 𝓝 u, ∀ S : Set ℂ, MeasurableSet S → S ⊆ U → Working x H S) :
    Working x H T := by
  let good := fun t : Set ℂ => ∃ U : Set ℂ, t ⊆ U ∧ IsOpen U ∧
    ∀ S : Set ℂ, MeasurableSet S → S ⊆ U → Working x H S
  have hu : good T := by
    refine ht.induction_on (p := good) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,isOpen_empty,fun S _ hs =>
        (show S = ∅ from Set.eq_empty_of_forall_notMem fun _ he => hs he).symm ▸ Working.empty⟩
    · rintro s t hst ⟨U,ht,ho,hU⟩
      exact ⟨U,hst.trans ht,ho,hU⟩
    · rintro s t ⟨U,hs,ho,hU⟩ ⟨V,ht,hp,hV⟩
      refine ⟨U ∪ V, union_subset_union hs ht, ho.union hp, ?_⟩
      intro S hS hG
      have ha := hU (S ∩ U) (hS.inter ho.measurableSet) inter_subset_right
      have hb := hV (S \ U) (hS.diff ho.measurableSet)
        (fun _ hz => (hG hz.1).resolve_left hz.2)
      have hc := ha.combine hb (disjoint_left.mpr fun _ ha' hb' => hb'.2 ha'.2)
      rwa [Set.inter_union_sdiff] at hc
    · intro u hu'
      obtain ⟨U,hU,hf⟩ := h u hu'
      obtain ⟨V,hV,ho,hu⟩ := _root_.mem_nhds_iff.mp hU
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu), V, Subset.rfl, ho,
        fun S hs ht => hf S hs (ht.trans hV)⟩
  obtain ⟨U,hU,_,h'⟩ := hu
  exact h' T ht.measurableSet hU

end WP.Analysis.PlanarRegularity.Beltrami
