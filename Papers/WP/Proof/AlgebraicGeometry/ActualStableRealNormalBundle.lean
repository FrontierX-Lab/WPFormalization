import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalIncidence

/-! The full exterior gap on normalized labels is the sum of exactly three active intervals. -/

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
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.GenuineChildCut
open scoped ENNReal

include hc hv hb hx in
theorem normalized_incidence (j : exits hG o ho i x) (e : Bool)
    {r : awake hG o ho i} (hr : incoming hG i r.val)
    (h : borders hG o ho i e j.val.val r) :
    ∃ k : representatives hG o ho i x, incident hG o ho i j e k ∧
      volume (gap hG o ho i k.val) = volume (gap hG o ho i r) := by
  obtain ⟨u, hu, a, he, ht⟩ := normalize_gap hG o ho i hc hv hb hx r
  refine ⟨⟨_, ht⟩, ⟨(move_incoming hG i u r.val).mpr hr, u, hu, a, he, ?_⟩,
    carry_volume hG o ho i hu he r⟩
  cases e <;> simp only [borders, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact carry_follows hG o ho i hu he h
  exact carry_follows hG o ho i hu he h

include hc hv hb hx in
theorem exterior_bundle (j : exits hG o ho i x) {y : ℝ}
    (hy : period o ho j.val.val.val G y) :
    ∃ (P : SL(2, ℝ)) (R : Bool → representatives hG o ho i x),
    same (link o ho i j.val.val.val) P ∧ aligned P ∧ neighbors (peripheral P y) x ∧
    (∀ e, incident hG o ho i j e (R e)) ∧
    volume (gap hG o ho i j.val.val) + volume (gap hG o ho i (R true).val) +
      volume (gap hG o ho i (R false).val) =
        ENNReal.ofReal (fourMarkedBoundaryGap x y (traceLength (slide (peripheral P y) (-x)))) := by
  obtain ⟨P, hp, hP, r, l, hr, hl, he⟩ :=
    triplet hG o ho i hc hv hb hx j.val.val j.property hy
  have hj := (only_shadow hG o ho i hc hv hb j.val.val j.property).trans
    (link_shadow o ho i hp hP hy.1)
  have h' := hl.2.2
  rw [opposite_tip hr.1] at h'
  obtain ⟨a, ha, _⟩ := hr.2.1
  obtain ⟨b, hb', _⟩ := hl.2.1
  obtain ⟨s, hs, es⟩ := normalized_incidence hG o ho i hc hv hb hx j true
    (r := r) ⟨a, ha⟩ (show follows hG o ho i j.val.val r from ⟨_, _, _, hj, hr.2.2⟩)
  obtain ⟨t, ht, et⟩ := normalized_incidence hG o ho i hc hv hb hx j false
    (r := l) ⟨b, hb'⟩ (show follows hG o ho i l j.val.val from ⟨_, _, _, h', hj⟩)
  refine ⟨P, (fun e => if e then s else t), hp, hP, hr.1, ?_, ?_⟩
  · rintro (_|_)
    · exact ht
    exact hs
  rw [← es, ← et] at he
  exact he

end WP.Geometry.HyperbolicGaps.Normal
