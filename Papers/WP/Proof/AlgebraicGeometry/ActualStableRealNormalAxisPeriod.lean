import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalActive

/-! The period of a boundary frame equals the period of its primitive geometric axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable [DiscreteTopology G] [IsCancelSMul G ℍ]

omit [DiscreteTopology G] in
theorem subset_shifts {a b : ℝ → ℍ} (ha : Isometry a) (hb : Isometry b)
    (he : range a = range b) : shifts G a ≤ shifts G b := by
  rintro r ⟨g, hg⟩
  have h₀ (t : ℝ) : (g : SL(2, ℝ)) • b t ∈ range b := by
    obtain ⟨s, hs⟩ := (show b t ∈ range a from he.symm ▸ mem_range_self t)
    rw [← he, ← hs, hg]
    exact mem_range_self _
  obtain ⟨u, hu⟩ := shift_of_line_preserved G _ hb g h₀
  obtain ⟨s, hs⟩ := (show b 0 ∈ range a from he.symm ▸ mem_range_self 0)
  have hd : dist (a s) ((g : SL(2, ℝ)) • a s) =
      dist (b 0) ((g : SL(2, ℝ)) • b 0) := by rw [hs]
  rw [hg, hu, ha.dist_eq, hb.dist_eq, Real.dist_eq, Real.dist_eq,
    show s - (s + r) = -r by ring, zero_add, zero_sub, abs_neg, abs_neg] at hd
  have h : u ∈ shifts G b := ⟨g, hu⟩
  rcases abs_eq_abs.mp hd with e|e
  · exact e.symm ▸ h
  exact e.symm ▸ (shifts G b).neg_mem h

theorem native_period (a : WP.External.HyperbolicPacking.PrimitiveAxis (DeckGroup G) univ)
    (he : range a.axis = i.val) : period o ho i G a.period := by
  have h := he.trans (wallFrame_spec U o ho i).1.symm
  have hs := le_antisymm (subset_shifts (G := G) (isometry_conjugateAxis _) a.isometry h.symm)
    (subset_shifts a.isometry (isometry_conjugateAxis _) h)
  refine ⟨a.period_pos, hs.trans ?_⟩
  ext r
  rw [← periodic_iff_mem_shifts G a.axis a.isometry.continuous r,
    primitiveAxis_periodic_iff, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, eq_comm (a := r)]

end WP.Geometry.HyperbolicGaps.Normal
