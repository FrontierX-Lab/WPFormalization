import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderMatrix

/-! Ordered shadows of arbitrary walls measured by the trace of their primitive shifts. -/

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


theorem triple_same {A B C X Y Z : SL(2, ℝ)}
    (h : same A X) (k : same B Y) (j : same C Z) : triple A B C = triple X Y Z := by
  rcases h with a|a <;> rcases k with b|b <;> rcases j with c|c <;>
    simp only [a,b,c,first_neg,second_neg,third_neg]

theorem in_frame (a b c : G) :
    triple a.val b.val c.val =
      triple (matrix o ho i a) (matrix o ho i b) (matrix o ho i c) := by
  have h := conjugate a.val b.val c.val (wallFrame U o ho i)⁻¹
  rw [inv_inv] at h
  exact h.symm

theorem shadow_frame {j : BoundaryWall U} {P : SL(2, ℝ)} {s : ℝ}
    (hP : same (link o ho i j) P) (ha : aligned P) (hs : balanced P s) :
    s ∈ shadow o ho i j := by
  have he := (direct_iff ha s).mp (hs.direct_ray ha)
  change polynomial (link o ho j i) (Real.exp s) < 0
  rw [← link_inv]
  rcases hP.inv with h|h
  · rwa [h]
  rw [h]
  simpa only [polynomial, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_mul,
    ← neg_add, mul_neg, neg_neg] using he

variable [DiscreteTopology G] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)

include hG hc hv hb hx in
theorem framed_positive {j k : BoundaryWall U} (hj : i ≠ j) (hk : i ≠ k) (hne : j ≠ k)
    {y z : ℝ} (hy : period o ho j G y) (hz : period o ho k G z)
    {a b c : G} (ha : same (matrix o ho i a) (diagonal x))
    (hb' : same (matrix o ho j b) (diagonal (-y)))
    (hc' : same (matrix o ho k c) (diagonal (-z))) :
    0 < triple a.val b.val c.val ↔ beforeWall o ho i j k := by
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
  rw [in_frame o ho i, triple_same ha he hf, triple_pos hx.1 hy.1 hz.1 hp hq hs ht,
    before_test o ho i hc hv hb hne (shadow_frame o ho i hP hp hs)
      (shadow_frame o ho i hQ hq ht)]

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
