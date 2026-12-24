import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPair

/-! Realize the second wall in an aligned frame with its primitive, oriented deck motion. -/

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

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)
    {j : BoundaryWall U} {y : ℝ} (hy : period o ho j G y)

omit [IsCancelSMul G ℍ] in
include hG hc hv hb hx hy in
theorem link_exists (hn : i ≠ j) :
    ∃ P, same (link o ho i j) P ∧ aligned P := by
  let P := link o ho i j
  let G' := conjugatedGroup G (wallFrame U o ho i)
  let _ : DiscreteTopology G' := conjugatedGroup_discrete _ _
  have hd : diagonal x ∈ G' ∨ -diagonal x ∈ G' := by
    obtain ⟨g, _, hg⟩ := shift_fix hG o ho i hx 1
    rw [Int.cast_one, one_mul] at hg
    rcases hg with h|h
    · exact Or.inl (h ▸ matrix_in o ho i g)
    exact Or.inr (h ▸ matrix_in o ho i g)
  have he : peripheral P y ∈ G' ∨ -(peripheral P y) ∈ G' := by
    obtain ⟨g, _, hg, _⟩ := frame_period hG o ho i (j := j) (P := P) (Or.inl rfl) hy
    rcases hg with h|h
    · exact Or.inl (h ▸ matrix_in o ho i g)
    exact Or.inr (h ▸ matrix_in o ho i g)
  have hp (t : ℝ) : 0 < (P • axis t).re := link_positive o ho i hc hv hb hn t
  have hq : 0 < (P⁻¹ • axis 0).re := by
    rw [show P⁻¹ = _ from link_inv o ho i j]
    exact link_positive o ho j hc hv hb hn.symm 0
  have hh : Disjoint (range axis) (range (conjugateAxis P)) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨t, rfl⟩
    exact (hp t).ne' ((mem_range_axis_iff _).mp hz)
  have h₀ := frameSeparation_abs_gt_one G' x (-y) hx.1.ne' (neg_ne_zero.mpr hy.1.ne') hd P he hh
  rcases aligned_or_neg P h₀ (hp 0) hq with h|h
  · exact ⟨_, Or.inl rfl, h⟩
  exact ⟨_, Or.inr (neg_neg _).symm, h⟩

include hG hc hv hb hx hy in
theorem peripheral_aligned (hn : i ≠ j) {P : SL(2, ℝ)}
    (hp : same (link o ho i j) P) (hP : aligned P) :
    aligned (peripheral P y) := by
  obtain ⟨g, hg, he, hg'⟩ := frame_period hG o ho i hp hy
  have hn' : i ≠ move hG g i :=
    (root_free hG o ho j hb hg' (neg_ne_zero.mpr hy.1.ne') i hn.symm).symm
  obtain ⟨A, hA, ha⟩ := matrix_aligned hG o ho i hc hv hb hx g hn'
  rcases hA.symm.trans he with e|e
  · exact e ▸ ha
  have hf := ha.2.2.1
  rw [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] at hf
  exact False.elim ((neg_pos.mp hf).not_ge (peripheral_col_pos hP hy.1).le)

end WP.Geometry.HyperbolicGaps.Normal
