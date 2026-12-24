import Papers.WP.Proof.Geometry.ActualPhysicalEdgeSides.SourceGerm
import Papers.WP.Proof.Geometry.ActualNativeFaceMetric.NativeOrbit
import Papers.WP.Proof.Geometry.ActualDartMetric.NativeSide
import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.NativeGraph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PhysicalSides
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.NativeFaceMetric

/-- The actual partial projection is continuous ON its real domain;
no arbitrary outside-domain value is used. -/
theorem source_projection_continuousOn_domain (S : QuotientSurface.{u}) :
    ContinuousOn S.project S.domain := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h:LipschitzWith 1 (fun z:S.domain=>S.project z.val):=
    LipschitzWith.of_dist_le_mul (fun z w=>by
      simp only [NNReal.coe_one,one_mul]
      rw [S.quotient_distance z z.property w w.property]
      change _≤dist z.val w.val
      have hb:BddBelow (range (fun d:S.Γ=>dist z.val (d.val w.val))):=by
        refine ⟨0,?_⟩
        rintro _ ⟨d,rfl⟩
        exact dist_nonneg
      simpa using csInf_le hb (mem_range_self (f:=fun d:S.Γ=>dist z.val (d.val w.val)) 1))
  exact h.continuous

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s,¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon

/-- Inside the true core interior, the native graph is exactly the
original embedded graph under the actual projection triangle. -/
theorem native_graph_preimage_interior_iff (w : ℍ)
    (hw : w ∈ interior (Q).model.surface.domain) :
    (Q).model.surface.project w ∈ nativeGraph B hc l s z hz N hN hNon ↔
      B.surface.project w ∈ N.support := by
  have hpI:(Q).model.surface.project w∈intrinsicInterior (Q).model:=⟨w,hw,rfl⟩
  have hp:=CorePI1.actualPiecePoint_project B hc l s z hz N hN hNon w (interior_subset hw)
  constructor
  · rintro ⟨p,hp0⟩
    have he:=congrArg (Q).point hp0
    rw [CorePI1.actualCarrierPoint_ambient,hp] at he
    exact he ▸ p.property
  · intro hwN
    refine ⟨⟨B.surface.project w,hwN⟩,?_⟩
    apply (Q).interior_injective
      (CorePI1.actualCarrierPoint_interior B hc l s z hz N hN hNon _) hpI
    exact (CorePI1.actualCarrierPoint_ambient B hc l s z hz N hN hNon _).trans hp.symm

/-- Every actual regular original edge lift INSIDE the same true core
has an exact single-line native-graph germ, with the entire ball retained
inside the core. The interior premise is geometric and is discharged for
the actual catalogue lift in the following source. -/
theorem regular_edge_native_line_germ
    (e : N.Edge) (a : PrimitiveAxis B.surface.Γ B.surface.domain)
    (hcurve : ∀ t,N.curve e t=B.surface.project (a.axis t))
    (t : ℝ) (ht : t∈Ioo (N.start e) (N.finish e))
    (hxI : a.axis t∈interior (Q).model.surface.domain) :
    ∃ r>0,ball (a.axis t) r ⊆ interior (Q).model.surface.domain ∧
      ball (a.axis t) r ∩ ((Q).model.surface.project ⁻¹' nativeGraph B hc l s z hz N hN hNon)=
        ball (a.axis t) r ∩ range a.axis := by
  obtain ⟨rho,hrho,hgerm⟩:=regular_edge_source_line_germ B.surface hc l N e a hcurve t ht
  obtain ⟨eps,heps,hC⟩:=Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxI)
  let r:=min rho eps
  have hr:0<r:=lt_min hrho heps
  have hB:ball (a.axis t) r⊆interior (Q).model.surface.domain:=
    (ball_subset_ball (min_le_right _ _)).trans hC
  refine ⟨r,hr,hB,?_⟩
  ext w
  constructor
  · rintro ⟨hwB,hwG⟩
    have hwN:=(native_graph_preimage_interior_iff B hc l s z hz N hN hNon w (hB hwB)).mp hwG
    exact ⟨hwB,(hgerm.subset ⟨ball_subset_ball (min_le_left _ _) hwB,hwN⟩).2⟩
  · rintro ⟨hwB,hwA⟩
    have hwN:=(hgerm.symm.subset ⟨ball_subset_ball (min_le_left _ _) hwB,hwA⟩).2
    exact ⟨hwB,(native_graph_preimage_interior_iff B hc l s z hz N hN hNon w (hB hwB)).mpr hwN⟩

end WP.V5.Stage1.PhysicalSides
