import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingTranslate

/-! Move a point inside any connected open while preserving its analytic germ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

open Function WP.Topology.SurfaceMarkedPointMotion
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
variable [IsManifold 𝓘(ℂ) ∞ M]

theorem move (U : Set M) (hu : IsOpen U) (hc : IsPreconnected U)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ f : M ≃ₜ M, Supported U f ∧ Regular f x ∧ f x = y := by
  let A := {z : M | z ∈ U ∧ ∃ e : M ≃ₜ M, Supported U e ∧ Regular e x ∧ e x = z}
  have ha : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz, e, he, hr, rfl⟩
    filter_upwards [hu.eventually_mem hz, move_near U hu _ hz] with t ht he'
    obtain ⟨f, hf, hs, hw⟩ := he'
    exact ⟨ht, e.trans f, he.trans hf, hr.trans hs, hw⟩
  have hb : IsOpen (U \ A) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz, hn⟩
    filter_upwards [hu.eventually_mem hz, move_near U hu _ hz] with t ht he'
    obtain ⟨f, hf, hs, rfl⟩ := he'
    refine ⟨ht, ?_⟩
    rintro ⟨_, e, he, hr, hw⟩
    exact hn ⟨hz, e.trans f.symm, he.trans hf.symm, hr.trans (hw.symm ▸ hs.symm),
      (congrArg f.symm hw).trans (f.symm_apply_apply z)⟩
  have hsub : U ⊆ A ∪ (U \ A) := by
    intro z hz
    by_cases h : z ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hd : Disjoint A (U \ A) := disjoint_left.mpr fun _ h h' => h'.2 h
  rcases hc.subset_or_subset ha hb hd hsub with h | h
  · exact (h hy).2
  exact ((h hx).2 ⟨hx, Homeomorph.refl M, ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩,
    regular_fixed (Eventually.of_forall fun _ => rfl), rfl⟩).elim

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
