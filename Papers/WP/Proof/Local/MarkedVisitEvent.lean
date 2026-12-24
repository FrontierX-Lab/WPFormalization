import Papers.WP.Proof.Local.MarkedVisitCompare

/-! Simultaneous approximation at all genuine physical visits, under the conditioned child law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

open private ae_originalHalfType_exploration from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalContourWeakLimit
open private conditioned_leaf_count from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit

def visitGood (N : ℕ) (r v : ℝ) : Set FiniteTree :=
  {t | t.1.numLeaves = N ∧ visitControl N v t ∧
    ∀ x y : I, dist x y ≤ r → |rankSample N t x - rankSample N t y| ≤ v}

theorem original_child_visit_high {δ v : ℝ} (hδ : 0 < δ) (hv : 0 < v) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop, ChildLaw.conditionedChild N (visitGood N r v)ᶜ ≤
      ENNReal.ofReal δ := by
  have h₁ := half_pos hδ
  have h₂ := half_pos h₁
  obtain ⟨r,hr,h⟩ := child_physical_boundary_control (half_pos hv) h₁
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,child_uniform_patch_control h₂,
    child_visit_cut_vanishes.eventually (gt_mem_nhds h₂),visitDecay _ _ (half_pos hv) hr]
      with N hn ha hb hc hd
  obtain ⟨G,hg,hm⟩ := ha
  have := ChildLaw.conditionedChild_probability N hn
  have he : ChildLaw.conditionedChild N (originalContourSmallAngleEvent (visitCut N)) ≤
      ENNReal.ofReal (δ / 2 / 2) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) h₂.le).mpr hc.le
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hg ((measure_union_le _ _).trans (add_le_add hb he))).trans ?_))
  · have hu : ∀ᵐ t ∂ChildLaw.conditionedChild N,
        ∃ u : OrdinaryExplorationTree, u.val.val = t := by
      cases N with
      | zero => omega
      | succ n => exact ae_originalHalfType_exploration n
    filter_upwards [conditioned_leaf_count N,hu] with t hl ht
    obtain ⟨u,rfl⟩ := ht
    intro hh
    by_cases hx : u.val.val ∈ G
    · obtain ⟨_,hc',hs⟩ := hm _ hx
      by_cases hp : patchControl N u.val.val
      · refine Or.inr (Or.inr ?_)
        by_contra hf
        exact hh ⟨hl,visitCompare hn u hl hp hf hc' hd.1 hd.2,
          fun _ _ hx => (hs _ _ hx).trans (half_le_self hv.le)⟩
      exact Or.inr (Or.inl hp)
    exact Or.inl hx
  rw [← ENNReal.ofReal_add h₂.le h₂.le,add_halves,
    ← ENNReal.ofReal_add h₁.le h₁.le,add_halves]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
