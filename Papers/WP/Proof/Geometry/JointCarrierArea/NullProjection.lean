import Papers.WP.Proof.Geometry.ClosedConvexGeodesicDomainBoundary
import Papers.WP.Proof.Geometry.CoherentSL.Primitive
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
set_option autoImplicit false
universe u
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.JointCarrierArea
open Set MeasureTheory WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Joint

/-- Actual local Poincare area sends every upstairs null measurable set to
an ambient null set. No global injectivity, finite carrier, or area budget is
assumed. A countable family of the ORIGINAL local-area balls suffices. -/
theorem source_project_null (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (K : Set ℍ) (hK : MeasurableSet K) (hzero : volume K = 0) :
    S.area (S.project '' K) = 0 := by
  classical
  have hl (z : ℍ) : z ∈ interior S.domain := by simp [hc]
  choose r hr hsub hi harea using fun z : ℍ => S.local_area z (hl z)
  let U (z : ℍ) := Metric.ball z (r z)
  obtain ⟨T,hT,hcover⟩ := (isLindelof_univ : IsLindelof (univ : Set ℍ)).elim_countable_subcover
    U (fun z => Metric.isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z,Metric.mem_ball_self (hr z)⟩)
  have hz (z : ℍ) : S.area (S.project '' (K ∩ U z)) = 0 := by
    rw [harea z (K ∩ U z) inter_subset_right (hK.inter Metric.isOpen_ball.measurableSet)]
    exact measure_mono_null inter_subset_left hzero
  have hcover' : S.project '' K ⊆ ⋃ z ∈ T, S.project '' (K ∩ U z) := by
    rintro p ⟨z,hzK,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (mem_univ z))
    obtain ⟨hiT,hzU⟩ := mem_iUnion.mp hi
    exact mem_iUnion₂.mpr ⟨i,hiT,mem_image_of_mem _ ⟨hzK,hzU⟩⟩
  exact measure_mono_null hcover' ((measure_biUnion_null_iff hT).mpr (fun z _ => hz z))

/-- The same null-image result for a partial convex source, restricted to
its TRUE interior, where the original local-area axiom applies. -/
theorem source_project_null_interior (S : QuotientSurface.{u})
    (K : Set ℍ) (hK : MeasurableSet K) (hzero : volume K = 0)
    (hKI : K ⊆ interior S.domain) : S.area (S.project '' K) = 0 := by
  classical
  choose r hr hsub hi harea using fun z : K => S.local_area z.val (hKI z.property)
  let U (z : K) := Metric.ball z.val (r z)
  obtain ⟨T,hT,hcover⟩ := (HereditarilyLindelofSpace.isLindelof K).elim_countable_subcover
    U (fun z => Metric.isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (hr ⟨z,hz⟩)⟩)
  have hn (z : K) : S.area (S.project '' (K ∩ U z)) = 0 := by
    rw [harea z (K ∩ U z) inter_subset_right (hK.inter Metric.isOpen_ball.measurableSet)]
    exact measure_mono_null inter_subset_left hzero
  have hcover' : S.project '' K ⊆ ⋃ z ∈ T, S.project '' (K ∩ U z) := by
    rintro p ⟨z,hzK,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hzK)
    obtain ⟨hiT,hzU⟩ := mem_iUnion.mp hi
    exact mem_iUnion₂.mpr ⟨i,hiT,mem_image_of_mem _ ⟨hzK,hzU⟩⟩
  exact measure_mono_null hcover' ((measure_biUnion_null_iff hT).mpr (fun z _ => hn z))

/-- Orientation-preserving actual deck geometry alone gives the true axial
nullity; no additional choice of a source lift is needed. -/
theorem primitive_axis_volume_zero_without_lift (S : QuotientSurface.{u})
    (a : PrimitiveAxis S.Γ S.domain) : volume (range a.axis) = 0 := by
  obtain ⟨M,hM⟩ := S.orientation_preserving a.deck
  have ht (t : ℝ) : M • a.axis t = a.axis (t+a.period) :=
    (hM _).symm.trans (a.translates t)
  have hm := Axial.AxisClassification.hyperbolic_of_positive_axis M a.axis a.isometry
    a.period a.period_pos ht
  have he := Axial.Uniqueness.range_axis_eq M hm a.axis a.isometry a.period a.period_pos ht
  rw [he]
  exact ConvexDomain.volume_conjugateAxis _

/-- Every original primitive geodesic axis has zero Poincare area upstairs,
using its TRUE SL lift and the already-proved axis uniqueness. -/
theorem primitive_axis_volume_zero (S : QuotientSurface.{u})
    (l : SL2Lift (sourceDeck S)) (a : PrimitiveAxis S.Γ S.domain) :
    volume (range a.axis) = 0 := by
  let _ : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l
  let u := CoherentLift.axisToSL S l a
  let g := (PrimitiveAxisBridge.deckEquiv l.group).symm u.deck
  have hd : u.deck = PrimitiveAxisBridge.deckEquiv l.group g :=
    ((PrimitiveAxisBridge.deckEquiv l.group).apply_symm_apply u.deck).symm
  have hg := PrimitiveAxisBridge.representedAxis_hyperbolic l.group u g hd
  have he := PrimitiveAxisBridge.representedAxis_range_eq l.group u g hg hd
  change range a.axis = range (Axial.Classification.hyperbolicAxis g hg) at he
  rw [he]
  exact ConvexDomain.volume_conjugateAxis _

/-- Same source and actual primitive axis; ambient area is not replaced by
an arbitrary length model. Simplicity and nonempty graph are unnecessary. -/
theorem primitive_projected_area_zero (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (l : SL2Lift (sourceDeck S)) (a : PrimitiveAxis S.Γ S.domain) :
    S.area (S.project '' range a.axis) = 0 := by
  apply source_project_null S hc _
    a.isometry.isClosedEmbedding.isClosed_range.measurableSet
  exact primitive_axis_volume_zero S l a

end WP.V5.Stage1.JointCarrierArea
