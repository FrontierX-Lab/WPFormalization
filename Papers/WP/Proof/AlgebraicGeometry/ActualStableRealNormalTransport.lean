import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalStabilizer

/-! Identify each transported direct shadow with the ideal interval of its actual deck word. -/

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

theorem matrix_in (g : G) : matrix o ho i g ∈ conjugatedGroup G (wallFrame U o ho i) := by
  rw [mem_conjugatedGroup, matrix]
  simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  exact g.property

theorem matrix_aligned [DiscreteTopology G] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x) (g : G) (hn : i ≠ move hG g i) :
    ∃ A : SL(2, ℝ), same (matrix o ho i g) A ∧ aligned A := by
  let P := wallFrame U o ho i
  let G' := conjugatedGroup G P
  let _ : DiscreteTopology G' := conjugatedGroup_discrete G P
  have hd : diagonal x ∈ G' ∨ -diagonal x ∈ G' := by
    obtain ⟨k, _, hk⟩ := shift_fix hG o ho i hx 1
    rw [Int.cast_one, one_mul] at hk
    rcases hk with h|h
    · exact Or.inl (h ▸ matrix_in o ho i k)
    exact Or.inr (h ▸ matrix_in o ho i k)
  have hdis : Disjoint (range axis) (range (conjugateAxis (matrix o ho i g))) := by
    apply disjoint_conjugated_axes
    rw [wallTranslate_frame_axis G U hG o ho g i, (wallFrame_spec U o ho i).1,
      (wallFrame_spec U o ho _).1]
    exact boundaryWall_disjoint U hb i _ hn
  have hh := aligned_signed G' x hx.1.ne' hd _ (matrix_in o ho i g) hdis
    (matrix_positive hG o ho i hc hv hb g hn 0) (by
      rw [matrix_inv]
      exact matrix_positive hG o ho i hc hv hb g⁻¹ (inverse_target hG g i i hn.symm) 0)
  rcases hh with h|h
  · exact ⟨_, Or.inl rfl, h⟩
  exact ⟨_, Or.inr (neg_neg _).symm, h⟩

theorem framed_side (hv : GeodesicallyConvex U) (g : G)
    {A : SL(2, ℝ)} (ha : same (matrix o ho i g) A) (z : ℍ) :
    wallFrame U o ho i • z ∈ wallOutside U o ho (move hG g i) ↔ (A⁻¹ • z).re < 0 := by
  let w := wallFrame U o ho i • z
  have he := wallOutside_covariant G U hG hv o ho g i ((g : SL(2, ℝ))⁻¹ • w)
  rw [smul_inv_smul] at he
  have h₀ : (matrix o ho i g)⁻¹ • z = A⁻¹ • z := by
    rw [eq_inv_smul_iff, ← ha.applied, smul_inv_smul]
  rw [← h₀, matrix_inv, matrix, mul_smul, mul_smul]
  exact he

theorem direct_shadow (hc : IsClosed U) (hv : GeodesicallyConvex U) (g : G)
    {A : SL(2, ℝ)} (ha : same (matrix o ho i g) A) (hA : aligned A)
    (s : ℝ) : s ∈ shadow o ho i (move hG g i) ↔ direct A s := by
  rw [direct_iff hA]
  constructor
  · intro h
    obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop (0 : ℝ)).and (shadow_end o ho i _ h)).exists
    apply enters _ s t ht _ ((framed_side hG o ho i hv g ha _).mp ht')
    apply le_of_not_gt
    intro he
    have hs := (framed_side hG o ho i hv g ha _).mpr he
    exact Set.disjoint_left.mp (wallOutside_disjoint_domain U hv o ho _) hs
      (hc.frontier_subset (i.property.choose_spec.2 (ray_begin o ho i s)))
  intro h
  obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop (0 : ℝ)).and (reaches A⁻¹ s h)).exists
  exact shadow_mem o ho i _ hc hv ht ((framed_side hG o ho i hv g ha _).mpr ht')

end WP.Geometry.HyperbolicGaps.Normal
