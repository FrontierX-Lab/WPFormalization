import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalNeighborsExit

/-! The part removed from the return terms is detected without choosing a gap representative. -/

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

def Touch (B : BoundaryWall U) : Prop :=
  ∃ j : awake hG o ho i, ¬ incoming hG i j.val ∧ ∃ g : G, Runs o ho j.val g ∧ move hG g i = B

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem carry_borders {u : G} (hu : move hG u i = i) {a : ℝ}
    (he : same (matrix o ho i u) (diagonal a)) {j k : awake hG o ho i} {e : Bool}
    (h : borders hG o ho i e j k) :
    borders hG o ho i e (carry hG o ho i hu he j) (carry hG o ho i hu he k) := by
  cases e <;> exact carry_follows hG o ho i hu he h

include hc hv hb hx in
theorem borders_unique {j k r : awake hG o ho i} {e : Bool}
    (hk : borders hG o ho i e j k) (hr : borders hG o ho i e j r) : k = r := by
  cases e
  · exact unique_before hG o ho i hc hv hb hx hk hr
  exact unique_after hG o ho i hc hv hb hx hk hr

variable (hp : ∀ j : BoundaryWall U, ∃ y, period o ho j G y)
    (R : exits hG o ho i x → Bool → representatives hG o ho i x)
    (hR : ∀ j e, incident hG o ho i j e (R j e))

include hc hv hb hx hR hp in
theorem touch_of_incident (j : exits hG o ho i x) (e : Bool) :
    Touch hG o ho i (R j e).val.val := by
  obtain ⟨_,u,hu,a,he,h⟩ := hR j e
  let k := carry hG o ho i hu he j.val.val
  have hk : ¬ incoming hG i k.val := fun hh => j.property ((move_incoming hG i u _).mp hh)
  obtain ⟨y,hy⟩ := hp k.val
  exact ⟨k,hk,(borders_iff_run hG o ho i hc hv hb hx k _ hk hy).mp ⟨e,h⟩⟩

include hc hv hb hx hR hp in
theorem incident_of_touch (r : representatives hG o ho i x) (hr : Touch hG o ho i r.val.val) :
    ∃ j e, R j e = r := by
  obtain ⟨j,hj,hg⟩ := hr
  obtain ⟨y,hy⟩ := hp j.val
  obtain ⟨e,h⟩ := (borders_iff_run hG o ho i hc hv hb hx j r.val hj hy).mpr hg
  obtain ⟨v,hv',a,ha,hv''⟩ := normalize_gap hG o ho i hc hv hb hx j
  let k : exits hG o ho i x := ⟨⟨_,hv''⟩,fun hh => hj ((move_incoming hG i v _).mp hh)⟩
  obtain ⟨_,u,hu,b,hb',h'⟩ := hR k e
  have hh := carry_borders hG o ho i hu hb' (carry_borders hG o ho i hv' ha h)
  have he := borders_unique hG o ho i hc hv hb hx hh h'
  refine ⟨k,e,(normalized_unique hG o ho i hc hv hb hx r (R k e) (u := u * v) ?_ ?_).symm⟩
  · rw [move_mul,hv',hu]
  rw [move_mul]
  exact congrArg Subtype.val he

include hc hv hb hx hR hp in
theorem residual_iff (r : representatives hG o ho i x) :
    r ∉ range (bundled hG o ho i R) ↔ incoming hG i r.val.val ∧ ¬ Touch hG o ho i r.val.val := by
  constructor
  · refine fun h => ⟨by_contra fun h' => h ⟨(⟨r,h'⟩,none),rfl⟩,?_⟩
    intro ht
    obtain ⟨j,e,he⟩ := incident_of_touch hG o ho i hc hv hb hx hp R hR r ht
    exact h ⟨(j,some e),he⟩
  rintro ⟨h,h'⟩ ⟨⟨j,_|e⟩,rfl⟩
  · exact j.property h
  exact h' (touch_of_incident hG o ho i hc hv hb hx hp R hR j e)

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
