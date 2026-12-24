import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTranslate

/-! The chosen active wall labels are an exact section of the primitive cuff orbit. -/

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

include hc hv hb hx in
theorem normalize_gap (j : awake hG o ho i) :
    ∃ (u : G) (hu : move hG u i = i) (a : ℝ)
      (he : same (matrix o ho i u) (diagonal a)),
      sInf (gap hG o ho i (carry hG o ho i hu he j)) ∈ Ico 0 x := by
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hx.1 (sInf (gap hG o ho i j)) 0
  rw [zero_add, zsmul_eq_mul] at hk
  obtain ⟨g, hg, he⟩ := shift_fix hG o ho i hx k
  refine ⟨g, hg, _, he, ?_⟩
  rw [carry_gap, inf_translate (gap_nonempty hG o ho i j) (gap_bdd hG o ho i hc hv hb hx j)]
  exact hk

include hc hv hb hx in
theorem normalized_unique (j k : representatives hG o ho i x)
    {u : G} (hu : move hG u i = i)
    (he : move hG u j.val.val = k.val.val) : j = k := by
  obtain ⟨m, hm⟩ := fix_shift hG o ho i hx u hu
  have h : carry hG o ho i hu hm j.val = k.val := Subtype.ext he
  have hs : sInf (gap hG o ho i (carry hG o ho i hu hm j.val)) ∈ Ico 0 x :=
    h.symm ▸ k.property
  rw [carry_gap, inf_translate (gap_nonempty hG o ho i j.val)
    (gap_bdd hG o ho i hc hv hb hx j.val)] at hs
  have h₀ : m = 0 := (existsUnique_add_zsmul_mem_Ico hx.1 (sInf (gap hG o ho i j.val)) 0).unique
    (by rw [zero_add, zsmul_eq_mul]; exact hs)
    (by rw [zero_add, zero_smul, add_zero]; exact j.property)
  have hg := carry_gap hG o ho i hu hm j.val
  rw [h, h₀, Int.cast_zero, zero_mul] at hg
  simp only [add_zero, image_id'] at hg
  apply Subtype.ext
  apply (gap_disjoint hG o ho i hc hv hb hx).eq
  rw [hg]
  exact Set.not_disjoint_iff.mpr (by
    obtain ⟨s, t⟩ := gap_nonempty hG o ho i j.val
    exact ⟨s, t, t⟩)

include hc hv hb hx in
theorem common_translate (j k : representatives hG o ho i x)
    {u v : G} (hu : move hG u i = i) (hv' : move hG v i = i)
    (he : move hG u j.val.val = move hG v k.val.val) : j = k := by
  refine normalized_unique hG o ho i hc hv hb hx j k (u := v⁻¹ * u) ?_ ?_
  · rw [move_mul, hu]
    simpa only [hv'] using move_inv hG v i
  rw [move_mul, he, move_inv]

end WP.Geometry.HyperbolicGaps.Normal
