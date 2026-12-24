import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueSheets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Open cover by regular branches of the actual projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Lift

variable {G : Type} [Group G] {D : Set ℂ}
    {δ : G → ℂ → ℂ} {p : ℂ → ℂ} {J : G → ℂ → ℝ}

theorem Sheets.image_open (h : Sheets D δ p) {s : Set ℂ} (hs : IsOpen s) (hd : s ⊆ D) :
    IsOpen (p '' s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨ha, hn⟩ := h.regular z (hd hz)
  rw [← ha.hasStrictDerivAt.map_nhds_eq hn]
  exact image_mem_map (hs.mem_nhds hz)

theorem Sheets.cover (h : Sheets D δ p) :
    ∃ V : D → Set ℂ, (∀ i, IsOpen (V i) ∧ V i ⊆ D ∧ InjOn p (V i)) ∧
      p '' D ⊆ ⋃ i, p '' V i := by
  have e (z : D) : ∃ s : Set ℂ, z.val ∈ s ∧ IsOpen s ∧ s ⊆ D ∧ InjOn p s := by
    obtain ⟨ha, hn⟩ := h.regular z z.property
    have hf := (ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hn)
    let f := hf.toOpenPartialHomeomorph p
    exact ⟨D ∩ f.source, ⟨z.property, hf.mem_toOpenPartialHomeomorph_source⟩,
      h.openSet.inter f.open_source, inter_subset_left, f.injOn.mono inter_subset_right⟩
  choose V hV using e
  refine ⟨V, fun i => (hV i).2, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact mem_iUnion.mpr ⟨⟨y, hy⟩, y, (hV ⟨y, hy⟩).1, rfl⟩

end Lift
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
