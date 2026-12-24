import Papers.WP.Proof.Local.MarkedPatchRadius
import Papers.WP.Proof.Local.MarkedBlockSize

/-! Conditional probability of uniform patch control. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem child_uniform_patch_control {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ChildLaw.conditionedChild N {t | ¬ patchControl N t} ≤ ENNReal.ofReal δ := by
  have h := half_pos hδ
  obtain ⟨K,Q,L,_,_,_,he⟩ := validMesh_high _ h
  filter_upwards [eventually_gt_atTop 0,he,
    (degreeOverflow_vanishes (blockCount Q)).eventually (gt_mem_nhds h)] with N hn ha hb
  have := ChildLaw.conditionedChild_probability N hn
  have hh : ChildLaw.conditionedChild N (degreeOverflow (blockCount Q) N) ≤
      ENNReal.ofReal (δ / 2) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) h.le).mpr hb.le
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add ha hh).trans ?_))
  · intro t ht
    by_cases hm : t ∈ validMesh K Q L N
    · refine Or.inr ?_
      by_contra hc
      exact ht (patchControl_of_degree ((length_bound hm).trans
        (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne'))) hc)
    exact Or.inl hm
  rw [← ENNReal.ofReal_add h.le h.le, add_halves]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
