import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalGapOrbit

/-! Select one geometric label per active cuff orbit by its left endpoint. -/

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

abbrev representatives (x : ℝ) :=
  {j : awake hG o ho i // sInf (gap hG o ho i j) ∈ Ico 0 x}

def strip {x : ℝ} (p : representatives hG o ho i x × ℤ) : Set ℝ :=
  Ico 0 x ∩ (fun s => s + p.2 * x) ⁻¹' gap hG o ho i p.1.val

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
  (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
  {x : ℝ} (hx : period o ho i G x)

include hc hv hb hx in
theorem strip_cover {s : ℝ} (hs : s ∈ Ico 0 x) (j : awake hG o ho i)
    (hj : s ∈ gap hG o ho i j) : ∃ p : representatives hG o ho i x × ℤ, s ∈ strip hG o ho i p := by
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hx.1 (sInf (gap hG o ho i j)) 0
  rw [zero_add, zsmul_eq_mul] at hk
  obtain ⟨l, hl⟩ := shift_gap hG o ho i hx j k
  have hm : sInf (gap hG o ho i l) ∈ Ico 0 x := by
    rw [hl, inf_translate (gap_nonempty hG o ho i j) (gap_bdd hG o ho i hc hv hb hx j)]
    exact hk
  refine ⟨(⟨l, hm⟩, k), hs, ?_⟩
  change s + k * x ∈ gap hG o ho i l
  rw [hl]
  exact mem_image_of_mem _ hj

include hc hv hb hx in
theorem strip_disjoint :
    Pairwise (fun p q : representatives hG o ho i x × ℤ =>
      Disjoint (strip hG o ho i p) (strip hG o ho i q)) := by
  rintro ⟨j, a⟩ ⟨k, b⟩ hn
  apply Set.disjoint_left.mpr
  rintro s ⟨_, hs⟩ ⟨_, ht⟩
  change s + a * x ∈ gap hG o ho i j.val at hs
  change s + b * x ∈ gap hG o ho i k.val at ht
  obtain ⟨l, hl⟩ := shift_gap hG o ho i hx j.val (b - a)
  have h : s + b * x ∈ gap hG o ho i l := by
    rw [hl]
    exact ⟨s + a * x, hs, by push_cast; ring⟩
  have he : l = k.val :=
    (gap_disjoint hG o ho i hc hv hb hx).eq (not_disjoint_iff.mpr ⟨_, h, ht⟩)
  have hm : sInf (gap hG o ho i l) ∈ Ico 0 x := he.symm ▸ k.property
  rw [hl, inf_translate (gap_nonempty hG o ho i j.val)
    (gap_bdd hG o ho i hc hv hb hx j.val)] at hm
  have hu := existsUnique_add_zsmul_mem_Ico hx.1 (sInf (gap hG o ho i j.val)) 0
  have h₀ : b - a = 0 := hu.unique
    (by rw [zero_add, zsmul_eq_mul]; exact hm)
    (by rw [zero_add, zero_smul, add_zero]; exact j.property)
  have h' := sub_eq_zero.mp h₀
  subst b
  exact hn (Prod.ext (Subtype.ext
    ((gap_disjoint hG o ho i hc hv hb hx).eq (not_disjoint_iff.mpr ⟨_, hs, ht⟩))) rfl)

end WP.Geometry.HyperbolicGaps.Normal
