import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBalanced

/-! Every exposed gap admits a first contact on the wall itself. -/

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

include hx in
omit [DiscreteTopology G] in
theorem balanced_target {g : G} {A : SL(2, ℝ)} (ha : same (matrix o ho i g) A)
    {s : ℝ} (hs : balanced A s) {k : G} (hk : move hG k i = move hG g i) :
    ¬ returns (matrix o ho i k) s := by
  obtain ⟨p,hp⟩ := fix_shift hG o ho i hx (g⁻¹ * k)
    (by rw [move_mul, hk, move_inv])
  have ht := ha.mul hp
  rw [← matrix_mul, mul_inv_cancel_left] at ht
  rw [ht.returns]
  refine (hs.slides (p * x)).no_return ?_
  have ht' := matrix_trace o ho i k
  have hu : |tau (slide A (p * x))| = |tau (matrix o ho i k)| := by
    rcases ht with r|r
    · rw [r]; rfl
    rw [r]
    simp only [slide,tau,Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,← neg_add,abs_neg]
  intro h
  rw [h, abs_zero] at hu
  linarith

include hc hv hb hx in
theorem clean_contact {j : BoundaryWall U} (hj : active (event hG o ho i) j) :
    ∃ s, first (event hG o ho i) j s ∧ ∀ k : G, move hG k i = j →
      ¬ returns (matrix o ho i k) s := by
  by_cases h : incoming hG i j
  · obtain ⟨g,rfl⟩ := h
    have hn := awake.ne hG o ho i ⟨_,hj⟩
    obtain ⟨A,ha,hA⟩ := matrix_aligned hG o ho i hc hv hb hx g hn
    obtain ⟨s,hs⟩ := exists_balanced hA
    refine ⟨s,?_,fun k hk => balanced_target hG o ho i hx ha hs hk⟩
    have he := (direct_shadow hG o ho i hc hv g ha hA s).mpr (hs.direct_ray hA)
    have hm : s ∈ gap hG o ho i ⟨_,hj⟩ := by
      rw [gap, wall_region_eq hG o ho i hc hv hb _ hn]
      exact Or.inl he
    rw [gap_eq hG o ho i hc hv hb hx] at hm
    exact hm
  exact ⟨_,hj.choose_spec,fun k hk => (h ⟨k,hk⟩).elim⟩

end WP.Geometry.HyperbolicGaps.Normal
