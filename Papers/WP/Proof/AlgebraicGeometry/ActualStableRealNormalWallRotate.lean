import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWallCycle

/-! Cyclic order around the core and symmetry of simple chords. -/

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


variable [DiscreteTopology G] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)
include hG hc hv hb hx in
theorem cyclic_wall {j k : BoundaryWall U} (hj : i ≠ j) (hk : i ≠ k) (hne : j ≠ k)
    {y z : ℝ} (hy : period o ho j G y) (hz : period o ho k G z)
    {a b c : G} (ha : same (matrix o ho i a) (diagonal (-x)))
    (hb' : same (matrix o ho j b) (diagonal (-y)))
    (hc' : same (matrix o ho k c) (diagonal (-z))) :
    0 < cyclic a.val b.val c.val ↔ beforeWall o ho i j k := by
  obtain ⟨P,hP,hp⟩ := link_exists hG o ho i hc hv hb hx hy hj
  obtain ⟨Q,hQ,hq⟩ := link_exists hG o ho i hc hv hb hx hz hk
  obtain ⟨s,hs⟩ := exists_balanced hp
  obtain ⟨t,ht⟩ := exists_balanced hq
  have haP : same P P := Or.inl rfl
  have haQ : same Q Q := Or.inl rfl
  have he : same (matrix o ho i b) (peripheral P y) :=
    (frame_link o ho i hP b).trans ((haP.mul hb').mul haP.inv)
  have hf : same (matrix o ho i c) (peripheral Q z) :=
    (frame_link o ho i hQ c).trans ((haQ.mul hc').mul haQ.inv)
  have ht' := cyclic_conj a.val b.val c.val (wallFrame U o ho i)⁻¹
  rw [inv_inv] at ht'
  change cyclic (matrix o ho i a) (matrix o ho i b) (matrix o ho i c) = _ at ht'
  rw [← ht', cyclic_same ha he hf, cyclic_pos hx.1 hy.1 hz.1 hp hq hs ht,
    before_test o ho i hc hv hb hne (shadow_frame o ho i hP hp hs)
      (shadow_frame o ho i hQ hq ht)]


include hG in
omit [DiscreteTopology G] in
theorem negative_exists {x : ℝ} (hx : period o ho i G x) :
    ∃ a : G, same (matrix o ho i a) (diagonal (-x)) := by
  obtain ⟨a,_,ha⟩ := shift_fix hG o ho i hx (-1)
  rw [Int.cast_neg,Int.cast_one,neg_one_mul] at ha
  exact ⟨a,ha⟩

include hG hc hv hb hx in
theorem before_rotate {j k : BoundaryWall U} (hj : i ≠ j) (hk : i ≠ k) (hne : j ≠ k)
    {y z : ℝ} (hy : period o ho j G y) (hz : period o ho k G z) :
    beforeWall o ho i j k ↔ beforeWall o ho j k i := by
  obtain ⟨a,ha⟩ := negative_exists hG o ho i hx
  obtain ⟨b,hb'⟩ := negative_exists hG o ho j hy
  obtain ⟨c,hc'⟩ := negative_exists hG o ho k hz
  rw [← cyclic_wall hG o ho i hc hv hb hx hj hk hne hy hz ha hb' hc',
    ← cyclic_wall hG o ho j hc hv hb hy hne hj.symm hk.symm hz hx hb' hc' ha,
    cyclic_rotate a.val b.val c.val]

include hc hv hb hx in
theorem uncrossed_reverse {j : BoundaryWall U} {y : ℝ} (hy : period o ho j G y)
    (hp : ∀ k : BoundaryWall U, ∃ z, period o ho k G z)
    (h : uncrossed hG o ho i j) : uncrossed hG o ho j i := by
  refine ⟨h.1.symm,?_⟩
  intro g hj hi hj' hi'
  obtain ⟨u,hu⟩ := hp (move hG g i)
  obtain ⟨v,hv'⟩ := hp (move hG g j)
  rw [← before_rotate hG o ho i hc hv hb hx h.1 hj'.symm hj hy hv',
    ← before_rotate hG o ho i hc hv hb hx h.1 hi'.symm hi hy hu,
    before_flip o ho i hc hv hb hj'.symm h.1 hj.symm,
    before_flip o ho i hc hv hb hi'.symm h.1 hi.symm,not_iff_not]
  exact (h.2 g hi'.symm hj'.symm hi.symm hj.symm).symm

include hc hv hb hx in
theorem reverse_active [IsCancelSMul G ℍ] {j : BoundaryWall U} {y : ℝ} (hy : period o ho j G y)
    (hp : ∀ k : BoundaryWall U, ∃ z, period o ho k G z)
    (h : active (event hG o ho i) j) : active (event hG o ho j) i :=
  (active_iff_uncrossed hG o ho j hc hv hb hy i).mpr
    (uncrossed_reverse hG o ho i hc hv hb hx hy hp
      ((active_iff_uncrossed hG o ho i hc hv hb hx j).mp h))

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
