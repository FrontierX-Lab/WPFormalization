import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSwitchUnique

/-! The two neighbors of an exit are the images under either primitive shift. -/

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


namespace OrderTrace


variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)

include hc hv hb hx in
theorem sides_exit (j : awake hG o ho i) (hj : ¬ incoming hG i j.val)
    {y : ℝ} (hy : period o ho j.val G y) : ∃ g : G, Negative o ho j.val g ∧
      ∃ r l : awake hG o ho i, follows hG o ho i j r ∧ follows hG o ho i l j ∧
        move hG g i = r.val ∧ move hG g⁻¹ i = l.val := by
  obtain ⟨P,hp,hP,r,l,hr,hl,_⟩ := triplet hG o ho i hc hv hb hx j hj hy
  have h := (only_shadow hG o ho i hc hv hb j hj).trans (link_shadow o ho i hp hP hy.1)
  have h' := hl.2.2
  rw [opposite_tip hr.1] at h'
  obtain ⟨g,_,hg,hg'⟩ := frame_period hG o ho i hp hy
  obtain ⟨k,hk,hk'⟩ := opposite_word hG o ho i hx hg
  obtain ⟨a,ha,ha'⟩ := hr.2.1
  obtain ⟨b,hb,hb'⟩ := hl.2.1
  refine ⟨g,⟨y,hy,hg'⟩,r,l,⟨_,_,_,h,hr.2.2⟩,⟨_,_,_,h',h⟩,?_,?_⟩
  · rwa [element_of_same o ho i (hg.trans ha'.symm)]
  rw [← hk,element_of_same o ho i (hk'.trans hb'.symm)]
  exact hb

include hc hv hb hx in
theorem borders_iff_run (j r : awake hG o ho i) (hj : ¬ incoming hG i j.val)
    {y : ℝ} (hy : period o ho j.val G y) :
    (∃ e, borders hG o ho i e j r) ↔ ∃ g : G, Runs o ho j.val g ∧ move hG g i = r.val := by
  obtain ⟨g,hg,t,l,ht,hl,he,hf⟩ := sides_exit hG o ho i hc hv hb hx j hj hy
  have h := negative_runs o ho _ hg
  constructor
  · rintro ⟨e,h'⟩
    cases e
    · have hy := unique_before hG o ho i hc hv hb hx hl h'
      exact ⟨g⁻¹,runs_inv o ho _ h,hy ▸ hf⟩
    have hy := unique_after hG o ho i hc hv hb hx ht h'
    exact ⟨g,h,hy ▸ he⟩
  rintro ⟨v,hv,hh⟩
  rcases runs_equal hv h with rfl|e
  · have hy : t = r := Subtype.ext (he.symm.trans hh)
    exact ⟨true,hy ▸ ht⟩
  rw [e] at hh
  have hy : l = r := Subtype.ext (hf.symm.trans hh)
  exact ⟨false,hy ▸ hl⟩

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
