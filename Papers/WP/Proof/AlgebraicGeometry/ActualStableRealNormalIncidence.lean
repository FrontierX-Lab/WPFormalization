import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSection

/-! Both directed incidences of each direct exit are distinct even modulo the cuff. -/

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

abbrev exits (x : ℝ) := {j : representatives hG o ho i x // ¬ incoming hG i j.val.val}

def borders (e : Bool) (j r : awake hG o ho i) : Prop :=
  if e then follows hG o ho i j r else follows hG o ho i r j

def incident (j : exits hG o ho i x) (e : Bool) (r : representatives hG o ho i x) : Prop :=
  incoming hG i r.val.val ∧
    ∃ (u : G) (hu : move hG u i = i) (a : ℝ) (he : same (matrix o ho i u) (diagonal a)),
      borders hG o ho i e (carry hG o ho i hu he j.val.val) r.val

include hc hv hb hx in
theorem incidence_unique (hN : nonpants G o ho i x)
    (hp : ∀ j : BoundaryWall U, ∃ y, period o ho j G y)
    {j k : exits hG o ho i x} {r : representatives hG o ho i x} {a b : Bool}
    (h : incident hG o ho i j a r) (e : incident hG o ho i k b r) : j = k ∧ a = b := by
  obtain ⟨_, u, hu, p, he, hj⟩ := h
  obtain ⟨_, v, hv', q, hf, hk⟩ := e
  let s := carry hG o ho i hu he j.val.val
  let t := carry hG o ho i hv' hf k.val.val
  have hs : ¬ incoming hG i s.val := fun h =>
    j.property ((move_incoming hG i u j.val.val.val).mp h)
  have ht : ¬ incoming hG i t.val := fun h =>
    k.property ((move_incoming hG i v k.val.val.val).mp h)
  obtain ⟨y, hy⟩ := hp s.val
  obtain ⟨z, hz⟩ := hp t.val
  have hs' (h : s = t) : j = k := Subtype.ext (common_translate hG o ho i hc hv hb hx
    j.val k.val hu hv' (congrArg Subtype.val h))
  cases a <;> cases b
  · exact ⟨hs' (unique_after hG o ho i hc hv hb hx hj hk), rfl⟩
  · exact False.elim (no_shared hG o ho i hc hv hb hx hN ht hs hz hy hk hj)
  · exact False.elim (no_shared hG o ho i hc hv hb hx hN hs ht hy hz hj hk)
  exact ⟨hs' (unique_before hG o ho i hc hv hb hx hj hk), rfl⟩

end WP.Geometry.HyperbolicGaps.Normal
