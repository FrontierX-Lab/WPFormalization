import Papers.WP.Proof.Critical.ActualTupleCut.NativeNoncrossing
import Papers.WP.Proof.Critical.ActualTupleCut.ForeignContact
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Catalogue
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Support
import Papers.WP.Proof.Local.ClusterHulls.ProjectedHulls
import Papers.WP.Proof.Local.ClusterHulls.ForeignTraces
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Period
import Papers.WP.Proof.Critical.ActualTupleCut.TraceCatalogue
import Papers.WP.Proof.Critical.ShortConfigurationRecordingSupportingSelected
import Papers.WP.Proof.Critical.ShortConfigurationActualTuples
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! Cross-carrier boundary noncrossing on the SAME original source. The
native physical side classes are retained; only distinct ambient shadows
are required disjoint. No weak cut component is identified. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v wLevel qLevel
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.ActualTupleCut
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain Axial
open WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry
open WP.Critical.ShortConfiguration
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
  (s : Finset B.curves.Primitive) (z : ℍ) (hz : B.surface.project z∈carrier B s)
  (t : Finset B.curves.Primitive) (w : ℍ) (hw : B.surface.project w∈carrier B t)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "D" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l t w hw)
local notation "G1" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local notation "G2" => SL2Lift.group (CarrierNative.inheritedLift B hc l t w hw)
local instance : DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
local instance : DiscreteTopology G1:=CarrierNative.inheritedLift_discrete B hc l s z hz
local instance : IsCancelSMul G1 ℍ:=CarrierNative.inheritedLift_free B hc l s z hz
local instance : DiscreteTopology G2:=CarrierNative.inheritedLift_discrete B hc l t w hw
local instance : IsCancelSMul G2 ℍ:=CarrierNative.inheritedLift_free B hc l t w hw

theorem native_boundary_cuts_disjoint (o : ℍ) (ho : o∈interior C)
    (p : ℍ) (hp : p∈interior D)
    (hC : LocallyGeodesicBoundary C) (hD : LocallyGeodesicBoundary D)
    (hB1 : IsCompact (boundary G1 C)) (hB2 : IsCompact (boundary G2 D))
    (hdis : Disjoint (B.surface.project '' interior C) (B.surface.project '' interior D))
    (c : Classes.Primitive l.group)
    (hc' : c∈CoreAmbientCut.ambientBoundaryCut B hc l s z hz o ho hC hB1)
    (d : Classes.Primitive l.group)
    (hd' : d∈CoreAmbientCut.ambientBoundaryCut B hc l t w hw p hp hD hB2)
    (hne : c≠d) : Disjoint (Classes.trace l.group c) (Classes.trace l.group d) := by
  obtain ⟨c0,hc0,rfl⟩:=Finset.mem_image.mp hc'
  obtain ⟨d0,hd0,rfl⟩:=Finset.mem_image.mp hd'
  let u:=BoundaryPrimitive.promoteNativeAxis B hc l s z hz o ho (Classes.representative G1 c0)
  let v:=BoundaryPrimitive.promoteNativeAxis B hc l t w hw p hp (Classes.representative G2 d0)
  have hSL : Disjoint (OrbitSurface.projection l.group '' interior C)
      (OrbitSurface.projection l.group '' interior D) := by
    apply Set.disjoint_left.mpr
    rintro q ⟨x,hx,hxq⟩ ⟨y,hy,hyq⟩
    apply Set.disjoint_left.mp hdis ⟨x,hx,rfl⟩
    refine ⟨y,hy,?_⟩
    exact congrArg (CoherentLift.sourceIsometry B.surface hc l) (hyq.trans hxq.symm)
  have hu : range u.axis⊆C:=
    (CoreAmbientCut.native_boundary_axis_frontier B hc l s z hz hC hB1 c0 hc0).trans
      (CoreCover.coreDomain_closed _).frontier_subset
  have hv : range v.axis⊆D:=
    (CoreAmbientCut.native_boundary_axis_frontier B hc l t w hw hD hB2 d0 hd0).trans
      (CoreCover.coreDomain_closed _).frontier_subset
  exact primitive_traces_disjoint_of_projected_convex_interiors l.group C D
    (CoreCover.coreDomain_convex _) (CoreCover.coreDomain_convex _) ⟨o,ho⟩ ⟨p,hp⟩
    hSL u v hu hv hne

/-- Distinct connected original graph catalogues give the required actual
projected-core separation by the proved support hull dictionary. The caller
does not supply boundary noncrossing or a desired cut classification. -/
theorem separate_catalogues_native_boundary_cuts_disjoint
    (Ns : WP.Critical.ShortConfiguration.EmbeddedNetwork.{u,0} B.surface.Point)
    [PreconnectedSpace Ns.support] (hNs : Ns.support=carrier B s)
    (hNonS : 2 ≤ s.card ∨ ∃γ∈s,¬WP.External.ShortFillingGeometry.SimpleTrace B γ)
    (Nt : WP.Critical.ShortConfiguration.EmbeddedNetwork.{u,0} B.surface.Point)
    [PreconnectedSpace Nt.support] (hNt : Nt.support=carrier B t)
    (hNonT : 2 ≤ t.card ∨ ∃γ∈t,¬WP.External.ShortFillingGeometry.SimpleTrace B γ)
    (hcarrier : Disjoint (carrier B s) (carrier B t))
    (o : ℍ) (ho : o∈interior C) (p : ℍ) (hp : p∈interior D)
    (hC : LocallyGeodesicBoundary C) (hD : LocallyGeodesicBoundary D)
    (hB1 : IsCompact (boundary G1 C)) (hB2 : IsCompact (boundary G2 D))
    (c : Classes.Primitive l.group)
    (hc' : c∈CoreAmbientCut.ambientBoundaryCut B hc l s z hz o ho hC hB1)
    (d : Classes.Primitive l.group)
    (hd' : d∈CoreAmbientCut.ambientBoundaryCut B hc l t w hw p hp hD hB2)
    (hne : c≠d) : Disjoint (Classes.trace l.group c) (Classes.trace l.group d) := by
  let Ps:=CoreAmbientCut.actualSupportingPieceData B hc l s z hz Ns hNs hNonS
  let Pt:=CoreAmbientCut.actualSupportingPieceData B hc l t w hw Nt hNt hNonT
  have hdis:=ClusterHulls.supporting_interiors_disjoint B hc s t Ps Pt hcarrier
  change Disjoint
    ((CoreAmbientCut.actualCorePiece B hc l s z hz Ns hNs hNonS).point ''
      WP.External.ShortFillingGeometry.intrinsicInterior
        (CoreAmbientCut.actualCorePiece B hc l s z hz Ns hNs hNonS).model)
    ((CoreAmbientCut.actualCorePiece B hc l t w hw Nt hNt hNonT).point ''
      WP.External.ShortFillingGeometry.intrinsicInterior
        (CoreAmbientCut.actualCorePiece B hc l t w hw Nt hNt hNonT).model) at hdis
  rw [CoreAmbientCut.actualCorePiece_image,CoreAmbientCut.actualCorePiece_image] at hdis
  exact native_boundary_cuts_disjoint B hc l s z hz t w hw o ho p hp hC hD hB1 hB2
    hdis c hc' d hd' hne

/-- A foreign primitive avoiding the SAME projected core interior cannot
cross its true boundary catalogue. Equality with a boundary shadow is
permitted; this is exactly the deduplication alternative for isolated curves. -/
theorem foreign_native_trace_disjoint_boundary_cut (o : ℍ) (ho : o∈interior C)
    (hC : LocallyGeodesicBoundary C) (hB : IsCompact (boundary G1 C))
    (c : Classes.Primitive l.group)
    (hc' : c∈CoreAmbientCut.ambientBoundaryCut B hc l s z hz o ho hC hB)
    (d : Classes.Primitive l.group)
    (havoid : Disjoint (Classes.trace l.group d) (OrbitSurface.projection l.group '' interior C))
    (hne : c≠d) : Disjoint (Classes.trace l.group c) (Classes.trace l.group d) := by
  obtain ⟨c0,hc0,rfl⟩:=Finset.mem_image.mp hc'
  let u:=BoundaryPrimitive.promoteNativeAxis B hc l s z hz o ho (Classes.representative G1 c0)
  let v:=Classes.representative l.group d
  have hu : range u.axis⊆C:=
    (CoreAmbientCut.native_boundary_axis_frontier B hc l s z hz hC hB c0 hc0).trans
      (CoreCover.coreDomain_closed _).frontier_subset
  change Disjoint (Classes.trace l.group (Classes.classOf l.group u)) (Classes.trace l.group d)
  rw [Classes.trace_classOf]
  apply Set.disjoint_left.mpr
  rintro q ⟨x,⟨r,rfl⟩,hr⟩ ⟨y,⟨t0,rfl⟩,ht⟩
  obtain ⟨a,ha⟩:=(OrbitSurface.projection_eq_iff l.group _ _).mp (ht.trans hr.symm)
  let A : SL(2,ℝ):=a
  obtain ⟨P,hP⟩:=PrimitiveNetwork.raw_axis_frame l.group u
  obtain ⟨Q,hQ⟩:=PrimitiveNetwork.raw_axis_frame l.group v
  have hPS : range (conjugateAxis P)⊆C:=hP ▸ hu
  have hdis : Disjoint (interior C) (range (conjugateAxis (A*Q))) := by
    apply Set.disjoint_left.mpr
    rintro q0 hq0 ⟨v0,rfl⟩
    apply Set.disjoint_left.mp havoid ?_ ⟨conjugateAxis (A*Q) v0,hq0,rfl⟩
    refine ⟨conjugateAxis Q v0,hQ.symm ▸ mem_range_self v0,?_⟩
    simpa only [conjugateAxis,mul_smul,A,Subgroup.smul_def] using
      (OrbitSurface.projection_smul l.group a (conjugateAxis Q v0)).symm
  obtain ⟨r',hr'⟩:=hP ▸ mem_range_self (f:=u.axis) r
  obtain ⟨t',ht'⟩:=hQ ▸ mem_range_self (f:=v.axis) t0
  have hcontact : conjugateAxis (A*Q) t'=conjugateAxis P r' := by
    have hh : a • conjugateAxis Q t'=conjugateAxis P r' := by
      rw [hr',ht']
      exact ha
    simpa only [conjugateAxis,mul_smul,A,Subgroup.smul_def] using hh
  have heq:=lines_eq_of_contact_avoids_interior C (CoreCover.coreDomain_convex _)
    ⟨o,ho⟩ P (A*Q) hPS hdis r' t' hcontact
  have hclass : Classes.classOf l.group u=Classes.classOf l.group v := by
    apply CoreAmbientCut.class_eq_of_translated_axis l.group u v a
    intro q0 hq0
    obtain ⟨v0,hv0⟩:=hQ ▸ hq0
    rw [hP,heq]
    refine ⟨v0,?_⟩
    simpa only [conjugateAxis,mul_smul,A,Subgroup.smul_def] using
      congrArg (fun q : ℍ=>a • q) hv0
  exact hne (hclass.trans (Classes.class_representative l.group d))

/-- The physical original catalogue transport of the cross-native theorem.
All formal sides remain in their source pieces; this only compares the
deduplicated ambient class catalogues. -/
theorem source_core_boundary_catalogues_disjoint
    (Ns : WP.Critical.ShortConfiguration.EmbeddedNetwork.{u,0} B.surface.Point)
    [PreconnectedSpace Ns.support] (hNs : Ns.support=carrier B s)
    (hNonS : 2 ≤ s.card ∨ ∃γ∈s,¬SimpleTrace B γ)
    (Nt : WP.Critical.ShortConfiguration.EmbeddedNetwork.{u,0} B.surface.Point)
    [PreconnectedSpace Nt.support] (hNt : Nt.support=carrier B t)
    (hNonT : 2 ≤ t.card ∨ ∃γ∈t,¬SimpleTrace B γ)
    (hcarrier : Disjoint (carrier B s) (carrier B t))
    (o : ℍ) (ho : o∈interior C) (p : ℍ) (hp : p∈interior D)
    (hC : LocallyGeodesicBoundary C) (hD : LocallyGeodesicBoundary D)
    (hB1 : IsCompact (boundary G1 C)) (hB2 : IsCompact (boundary G2 D))
    (γ : B.curves.Primitive)
    (hγ : γ∈WP.V5.CarrierCut.boundaryCatalogue B
      (CoreAmbientCut.sourceCorePiece B hc l s z hz o ho hC hB1))
    (δ : B.curves.Primitive)
    (hδ : δ∈WP.V5.CarrierCut.boundaryCatalogue B
      (CoreAmbientCut.sourceCorePiece B hc l t w hw p hp hD hB2))
    (hne : γ≠δ) : Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  rw [source_core_piece_boundary_catalogue B hc l s z hz o ho hC hB1] at hγ
  rw [source_core_piece_boundary_catalogue B hc l t w hw p hp hD hB2] at hδ
  obtain ⟨c,hc',rfl⟩:=Finset.mem_image.mp hγ
  obtain ⟨d,hd',rfl⟩:=Finset.mem_image.mp hδ
  have hcd : c≠d:=fun he=>hne (congrArg _ he)
  have hd:=separate_catalogues_native_boundary_cuts_disjoint B hc l s z hz t w hw
    Ns hNs hNonS Nt hNt hNonT hcarrier o ho p hp hC hD hB1 hB2 c hc' d hd' hcd
  have hec:=CoherentLift.primitiveEquiv_trace B.surface hc B.curves l
    ((CoherentLift.primitiveEquiv B.surface hc B.curves l).symm c)
  have hed:=CoherentLift.primitiveEquiv_trace B.surface hc B.curves l
    ((CoherentLift.primitiveEquiv B.surface hc B.curves l).symm d)
  simp only [Equiv.apply_symm_apply] at hec hed
  rw [←hec,←hed]
  apply Set.disjoint_left.mpr
  rintro q ⟨x,hx,hxq⟩ ⟨y,hy,hyq⟩
  have he:=(CoherentLift.sourceIsometry B.surface hc l).injective (hxq.trans hyq.symm)
  exact Set.disjoint_left.mp hd hx (he ▸ hy)

/-- Exact computed-creator specialization. The normal geodesic-boundary
and compactness data are taken from this actual constructor, not asserted
for a weak same-image replacement. -/
theorem actual_core_boundary_catalogues_disjoint
    (Ns : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace Ns.support]
    (hNs : Ns.support=carrier B s) (hNonS : 2 ≤ s.card ∨ ∃γ∈s,¬SimpleTrace B γ)
    (Nt : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace Nt.support]
    (hNt : Nt.support=carrier B t) (hNonT : 2 ≤ t.card ∨ ∃γ∈t,¬SimpleTrace B γ)
    (hcarrier : Disjoint (carrier B s) (carrier B t))
    (γ : B.curves.Primitive)
    (hγ : γ∈WP.V5.CarrierCut.boundaryCatalogue B
      (CoreAmbientCut.actualCorePiece B hc l s z hz Ns hNs hNonS))
    (δ : B.curves.Primitive)
    (hδ : δ∈WP.V5.CarrierCut.boundaryCatalogue B
      (CoreAmbientCut.actualCorePiece B hc l t w hw Nt hNt hNonT))
    (hne : γ≠δ) : Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  unfold CoreAmbientCut.actualCorePiece at hγ hδ
  exact source_core_boundary_catalogues_disjoint B hc l s z hz t w hw
    Ns hNs hNonS Nt hNt hNonT hcarrier _ _ _ _ _ _ _ _ γ hγ δ hδ hne

/-- Full physical original foreign-trace transport, retaining equality as
the permitted common boundary-shadow case. -/
theorem source_foreign_primitive_disjoint_boundary (o : ℍ) (ho : o∈interior C)
    (hC : LocallyGeodesicBoundary C) (hB : IsCompact (boundary G1 C))
    (γ : B.curves.Primitive)
    (hγ : γ∈WP.V5.CarrierCut.boundaryCatalogue B
      (CoreAmbientCut.sourceCorePiece B hc l s z hz o ho hC hB))
    (δ : B.curves.Primitive)
    (havoid : Disjoint (B.curves.trace δ) (B.surface.project '' interior C))
    (hne : γ≠δ) : Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  rw [source_core_piece_boundary_catalogue B hc l s z hz o ho hC hB] at hγ
  obtain ⟨c,hc',rfl⟩:=Finset.mem_image.mp hγ
  let e:=CoherentLift.primitiveEquiv B.surface hc B.curves l
  let E:=CoherentLift.sourceIsometry B.surface hc l
  have hn : c≠e δ := by
    intro he
    apply hne
    exact (congrArg e.symm he).trans (e.symm_apply_apply δ)
  have havoidSL : Disjoint (Classes.trace l.group (e δ))
      (OrbitSurface.projection l.group '' interior C) := by
    apply Set.disjoint_left.mpr
    rintro q hq ⟨y,hy,hyq⟩
    have hqδ : E q∈B.curves.trace δ := by
      rw [←CoherentLift.primitiveEquiv_trace B.surface hc B.curves l δ]
      exact ⟨q,hq,rfl⟩
    exact Set.disjoint_left.mp havoid hqδ ⟨y,hy,congrArg E hyq⟩
  have hd:=foreign_native_trace_disjoint_boundary_cut B hc l s z hz o ho hC hB c hc' (e δ) havoidSL hn
  have hec:=CoherentLift.primitiveEquiv_trace B.surface hc B.curves l (e.symm c)
  have hed:=CoherentLift.primitiveEquiv_trace B.surface hc B.curves l δ
  dsimp only [e] at hec
  simp only [Equiv.apply_symm_apply] at hec
  rw [←hec,←hed]
  apply Set.disjoint_left.mpr
  rintro q ⟨x,hx,hxq⟩ ⟨y,hy,hyq⟩
  have he:=E.injective (hxq.trans hyq.symm)
  exact Set.disjoint_left.mp hd hx (he ▸ hy)

theorem actual_core_foreign_primitive_disjoint_boundary
    (Ns : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace Ns.support]
    (hNs : Ns.support=carrier B s) (hNonS : 2 ≤ s.card ∨ ∃γ∈s,¬SimpleTrace B γ)
    (γ : B.curves.Primitive)
    (hγ : γ∈WP.V5.CarrierCut.boundaryCatalogue B
      (CoreAmbientCut.actualCorePiece B hc l s z hz Ns hNs hNonS))
    (δ : B.curves.Primitive)
    (havoid : Disjoint (B.curves.trace δ)
      ((CoreAmbientCut.actualCorePiece B hc l s z hz Ns hNs hNonS).point ''
        intrinsicInterior (CoreAmbientCut.actualCorePiece B hc l s z hz Ns hNs hNonS).model))
    (hne : γ≠δ) : Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  rw [CoreAmbientCut.actualCorePiece_image] at havoid
  unfold CoreAmbientCut.actualCorePiece at hγ
  exact source_foreign_primitive_disjoint_boundary B hc l s z hz _ _ _ _ γ hγ δ havoid hne

/-- The actual finite-intersection cluster partition supplies the native
cross-carrier hypothesis. No cross-boundary conclusion is an input field. -/
theorem active_boundary_catalogues_disjoint {r : ℕ} (Γ : Fin r→B.curves.Primitive)
    (hi : Function.Injective Γ) (a b : ActiveCurveCluster B Γ) (hab : a≠b)
    (γ : B.curves.Primitive)
    (hγ : γ∈WP.V5.CarrierCut.boundaryCatalogue B
      (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece)
    (δ : B.curves.Primitive)
    (hδ : δ∈WP.V5.CarrierCut.boundaryCatalogue B
      (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece)
    (hne : γ≠δ) : Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  let sa:=clusterPrimitives B Γ a.val
  let sb:=clusterPrimitives B Γ b.val
  have hsa : sa.Nonempty:=clusterPrimitives_nonempty B Γ a.val
  have hsb : sb.Nonempty:=clusterPrimitives_nonempty B Γ b.val
  have hNonA : 2 ≤ sa.card ∨ ∃γ∈sa,¬SimpleTrace B γ:=
    Or.inl (by rw [clusterPrimitives_card B Γ hi];exact a.property)
  have hNonB : 2 ≤ sb.card ∨ ∃γ∈sb,¬SimpleTrace B γ:=
    Or.inl (by rw [clusterPrimitives_card B Γ hi];exact b.property)
  let Na:=FinitePrimitive.catalogueNetwork B hc l sa
  let Nb:=FinitePrimitive.catalogueNetwork B hc l sb
  let : PreconnectedSpace Na.support:=FinitePrimitive.catalogueNetwork_preconnected B hc l sa
    (clusterPrimitives_preconnected B Γ a.val)
  let : PreconnectedSpace Nb.support:=FinitePrimitive.catalogueNetwork_preconnected B hc l sb
    (clusterPrimitives_preconnected B Γ b.val)
  have hcar : Disjoint (carrier B sa) (carrier B sb) := by
    rw [clusterPrimitives_carrier B Γ a.val,clusterPrimitives_carrier B Γ b.val]
    exact WP.FiniteIntersectionClusters.carrier_disjoint (traceFamily B Γ)
      (fun he=>hab (Subtype.ext he))
  change γ∈WP.V5.CarrierCut.boundaryCatalogue B
    (CoreAmbientCut.actualCorePiece B hc l sa (FinitePrimitive.catalogueBasepoint B sa hsa)
      (FinitePrimitive.catalogueBasepoint_mem B sa hsa) Na
      (FinitePrimitive.catalogueNetwork_support B hc l sa) hNonA) at hγ
  change δ∈WP.V5.CarrierCut.boundaryCatalogue B
    (CoreAmbientCut.actualCorePiece B hc l sb (FinitePrimitive.catalogueBasepoint B sb hsb)
      (FinitePrimitive.catalogueBasepoint_mem B sb hsb) Nb
      (FinitePrimitive.catalogueNetwork_support B hc l sb) hNonB) at hδ
  exact actual_core_boundary_catalogues_disjoint B hc l sa (FinitePrimitive.catalogueBasepoint B sa hsa)
    (FinitePrimitive.catalogueBasepoint_mem B sa hsa) sb (FinitePrimitive.catalogueBasepoint B sb hsb)
    (FinitePrimitive.catalogueBasepoint_mem B sb hsb) Na (FinitePrimitive.catalogueNetwork_support B hc l sa)
    hNonA Nb (FinitePrimitive.catalogueNetwork_support B hc l sb) hNonB hcar γ hγ δ hδ hne

theorem isolated_trace_disjoint_active_carrier {r : ℕ} (Γ : Fin r→B.curves.Primitive)
    (a : ActiveCurveCluster B Γ) (i : Fin r) (hi : i∈isolatedIndices B Γ) :
    Disjoint (B.curves.trace (Γ i)) (carrier B (clusterPrimitives B Γ a.val)) := by
  apply Set.disjoint_left.mpr
  rintro p hpi hp
  obtain ⟨δ,hδ,hpδ⟩:=Set.mem_iUnion₂.mp hp
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hδ
  have hji : j≠i := by
    intro he
    exact active_cluster_member_not_isolated B Γ a j hj (he.symm ▸ hi)
  exact Set.disjoint_left.mp ((Finset.mem_filter.mp hi).2 j hji) hpi hpδ

theorem active_boundary_isolated_disjoint {r : ℕ} (Γ : Fin r→B.curves.Primitive)
    (hi : Function.Injective Γ) (a : ActiveCurveCluster B Γ)
    (γ : B.curves.Primitive)
    (hγ : γ∈WP.V5.CarrierCut.boundaryCatalogue B
      (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece)
    (i : Fin r) (hiso : i∈isolatedIndices B Γ) (hne : γ≠Γ i) :
    Disjoint (B.curves.trace γ) (B.curves.trace (Γ i)) := by
  let sa:=clusterPrimitives B Γ a.val
  have hsa : sa.Nonempty:=clusterPrimitives_nonempty B Γ a.val
  have hNonA : 2 ≤ sa.card ∨ ∃γ∈sa,¬SimpleTrace B γ:=
    Or.inl (by rw [clusterPrimitives_card B Γ hi];exact a.property)
  let Na:=FinitePrimitive.catalogueNetwork B hc l sa
  let : PreconnectedSpace Na.support:=FinitePrimitive.catalogueNetwork_preconnected B hc l sa
    (clusterPrimitives_preconnected B Γ a.val)
  have hav:=ClusterHulls.foreign_trace_avoids_support B hc sa
    (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a) (Γ i)
    (isolated_trace_disjoint_active_carrier B Γ a i hiso)
  change γ∈WP.V5.CarrierCut.boundaryCatalogue B
    (CoreAmbientCut.actualCorePiece B hc l sa (FinitePrimitive.catalogueBasepoint B sa hsa)
      (FinitePrimitive.catalogueBasepoint_mem B sa hsa) Na
      (FinitePrimitive.catalogueNetwork_support B hc l sa) hNonA) at hγ
  change Disjoint (B.curves.trace (Γ i))
    ((CoreAmbientCut.actualCorePiece B hc l sa (FinitePrimitive.catalogueBasepoint B sa hsa)
      (FinitePrimitive.catalogueBasepoint_mem B sa hsa) Na
      (FinitePrimitive.catalogueNetwork_support B hc l sa) hNonA).point ''
        intrinsicInterior (CoreAmbientCut.actualCorePiece B hc l sa (FinitePrimitive.catalogueBasepoint B sa hsa)
          (FinitePrimitive.catalogueBasepoint_mem B sa hsa) Na
          (FinitePrimitive.catalogueNetwork_support B hc l sa) hNonA).model) at hav
  exact actual_core_foreign_primitive_disjoint_boundary B hc l sa (FinitePrimitive.catalogueBasepoint B sa hsa)
    (FinitePrimitive.catalogueBasepoint_mem B sa hsa) Na (FinitePrimitive.catalogueNetwork_support B hc l sa)
    hNonA γ hγ (Γ i) hav hne

/-- ALL original cluster sides and isolated tuple curves form one genuine
disjoint ambient catalogue. Shared ambient shadows are identified only by
equality of their primitive class, with every formal side retained upstream. -/
theorem globalCatalogue_disjoint {r : ℕ} (Γ : Fin r→B.curves.Primitive)
    (hi : Function.Injective Γ)
    (γ : B.curves.Primitive) (hγ : γ∈globalCatalogue B hc l Γ hi)
    (δ : B.curves.Primitive) (hδ : δ∈globalCatalogue B hc l Γ hi)
    (hne : γ≠δ) : Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  rcases (globalCatalogue_mem_iff B hc l Γ hi γ).mp hγ with ⟨a,j,rfl⟩|⟨i,hi',rfl⟩
  · have hγ' : (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece.primitiveProjection
        ((activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece.boundary.curve j)∈
        WP.V5.CarrierCut.boundaryCatalogue B
          (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece :=
      Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rcases (globalCatalogue_mem_iff B hc l Γ hi δ).mp hδ with ⟨b,k,rfl⟩|⟨i,hi',rfl⟩
    · have hδ' : (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece.primitiveProjection
          ((activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece.boundary.curve k)∈
          WP.V5.CarrierCut.boundaryCatalogue B
            (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece :=
        Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      by_cases hab : a=b
      · subst b
        exact (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).boundary.disjoint j k hne
      · exact active_boundary_catalogues_disjoint B hc l Γ hi a b hab _ hγ' _ hδ' hne
    · exact active_boundary_isolated_disjoint B hc l Γ hi a _ hγ' i hi' hne
  · rcases (globalCatalogue_mem_iff B hc l Γ hi δ).mp hδ with ⟨b,k,rfl⟩|⟨j,hj,rfl⟩
    · have hδ' : (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece.primitiveProjection
          ((activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece.boundary.curve k)∈
          WP.V5.CarrierCut.boundaryCatalogue B
            (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece :=
        Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      exact (active_boundary_isolated_disjoint B hc l Γ hi b _ hδ' i hi' hne.symm).symm
    · exact (Finset.mem_filter.mp hi').2 j (fun he=>hne (congrArg Γ he).symm)

theorem boundary_catalogue_avoids_own_interior (Q : IntrinsicPiece B)
    (RQ : IntrinsicRegionData B Q) (γ : B.curves.Primitive)
    (hγ : γ∈WP.V5.CarrierCut.boundaryCatalogue B Q) :
    Disjoint (B.curves.trace γ) (Q.point '' intrinsicInterior Q.model) := by
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hγ
  apply Set.disjoint_left.mpr
  intro p hp hU
  have hf : p∈frontier (Q.point '' intrinsicInterior Q.model) := by
    rw [RQ.frontier_image]
    exact Set.mem_iUnion.mpr ⟨j,hp⟩
  exact hf.2 (Q.image_open.interior_eq.symm ▸ hU)

theorem boundary_catalogue_avoids_disjoint_interior (Q R : IntrinsicPiece B)
    (RQ : IntrinsicRegionData B Q)
    (hdis : Disjoint (Q.point '' intrinsicInterior Q.model) (R.point '' intrinsicInterior R.model))
    (γ : B.curves.Primitive) (hγ : γ∈WP.V5.CarrierCut.boundaryCatalogue B Q) :
    Disjoint (B.curves.trace γ) (R.point '' intrinsicInterior R.model) := by
  have hs : Q.point '' intrinsicInterior Q.model⊆(R.point '' intrinsicInterior R.model)ᶜ:=
    fun _ hq hr=>Set.disjoint_left.mp hdis hq hr
  have hcl : closure (Q.point '' intrinsicInterior Q.model)⊆(R.point '' intrinsicInterior R.model)ᶜ:=
    closure_minimal hs R.image_open.isClosed_compl
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hγ
  apply Set.disjoint_left.mpr
  intro p hp hR
  have hf : p∈frontier (Q.point '' intrinsicInterior Q.model) := by
    rw [RQ.frontier_image]
    exact Set.mem_iUnion.mpr ⟨j,hp⟩
  exact hcl hf.1 hR

theorem active_boundary_avoids_active_interior {r : ℕ} (Γ : Fin r→B.curves.Primitive)
    (hi : Function.Injective Γ) (a b : ActiveCurveCluster B Γ)
    (γ : B.curves.Primitive)
    (hγ : γ∈WP.V5.CarrierCut.boundaryCatalogue B
      (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece) :
    Disjoint (B.curves.trace γ)
      ((activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece.point ''
        intrinsicInterior (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece.model) := by
  by_cases hab : b=a
  · subst b
    exact boundary_catalogue_avoids_own_interior B _
      (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).region γ hγ
  · have hcar : Disjoint (carrier B (clusterPrimitives B Γ b.val))
        (carrier B (clusterPrimitives B Γ a.val)) := by
      rw [clusterPrimitives_carrier B Γ b.val,clusterPrimitives_carrier B Γ a.val]
      exact WP.FiniteIntersectionClusters.carrier_disjoint (traceFamily B Γ)
        (fun he=>hab (Subtype.ext he))
    have hdis:=ClusterHulls.supporting_interiors_disjoint B hc _ _
      (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b)
      (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a) hcar
    exact boundary_catalogue_avoids_disjoint_interior B _ _
      (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).region hdis γ hγ

/-- The SAME actual open support avoids every edge of the ONE union
catalogue, including isolated curves. This supplies whole-component
identification after cutting, not merely a numerical allocation. -/
theorem active_support_avoids_global_catalogue {r : ℕ} (Γ : Fin r→B.curves.Primitive)
    (hi : Function.Injective Γ) (a : ActiveCurveCluster B Γ) :
    (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece.point ''
      intrinsicInterior (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece.model⊆
        {p | ∀δ∈globalCatalogue B hc l Γ hi,p∉B.curves.trace δ} := by
  intro p hp δ hδ hpd
  rcases (globalCatalogue_mem_iff B hc l Γ hi δ).mp hδ with ⟨b,j,rfl⟩|⟨i,hi',rfl⟩
  · have hb : (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece.primitiveProjection
        ((activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece.boundary.curve j)∈
        WP.V5.CarrierCut.boundaryCatalogue B
          (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece :=
      Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact Set.disjoint_left.mp (active_boundary_avoids_active_interior B hc l Γ hi a b _ hb) hpd hp
  · have hav:=ClusterHulls.foreign_trace_avoids_support B hc (clusterPrimitives B Γ a.val)
      (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a) (Γ i)
      (isolated_trace_disjoint_active_carrier B Γ a i hi')
    exact Set.disjoint_left.mp hav hpd hp

include hc in
/-- Nonempty support with smaller ACTUAL Euler/area than the ambient surface
has nonempty physical boundary. No nonempty-slot field is assumed. -/
theorem supporting_boundaries_pos_of_euler_lt
    (F : Finset B.curves.Primitive) (hF : F.Nonempty)
    (S : SupportingPieceData B F)
    (hsmall : (S.piece.model.negativeEuler:ℝ)<(B.negativeEuler:ℝ)) :
    0<S.piece.model.boundaries := by
  have hproper : S.piece.point '' intrinsicInterior S.piece.model≠univ := by
    intro he
    have harea : B.surface.area univ=S.piece.model.surface.area univ:=by
      rw [←S.region.area_image,he]
    have hn:=negativeEuler_eq_of_area_eq B S.piece.model harea
    exact (ne_of_lt hsmall) (congrArg (fun m : ℕ=>(m:ℝ)) hn.symm)
  have hsurj : Function.Surjective B.surface.project := by
    intro p
    obtain ⟨z0,_,hz0⟩:=B.surface.surjective_on_domain p
    exact ⟨z0,hz0⟩
  have hconn : IsPreconnected (univ : Set B.surface.Point) := by
    rw [←hsurj.range_eq]
    exact isPreconnected_range (B.surface.continuous_project hc)
  let : PreconnectedSpace B.surface.Point:=preconnectedSpace_iff_univ.mpr hconn
  have hne : (S.piece.point '' intrinsicInterior S.piece.model).Nonempty := by
    obtain ⟨γ,hγ⟩:=hF
    obtain ⟨p,hp⟩:=primitive_trace_nonempty B γ
    exact ⟨p,S.contains γ hγ hp⟩
  by_contra hn
  have hz0 : S.piece.model.boundaries=0:=by omega
  have hf : frontier (S.piece.point '' intrinsicInterior S.piece.model)=∅ := by
    rw [S.region.frontier_image]
    ext p
    simp [hz0]
  exact hproper ((isClopen_iff_frontier_eq_empty.mpr hf).eq_univ hne)

theorem active_support_euler_le {r : ℕ} (Γ : Fin r→B.curves.Primitive)
    (hi : Function.Injective Γ) (L : ℝ) (hshort : ∀i,B.curves.length (Γ i)≤L)
    (a : ActiveCurveCluster B Γ) :
    ((activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece.model.negativeEuler:ℝ)≤
      (r:ℝ)*L/Real.pi := by
  have he:=active_support_euler_sum_le B hc l Γ hi (FinitePrimitive.originalSupportingPieces B hc l) L hshort
  have hsum : (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece.model.negativeEuler≤
      ∑b : ActiveCurveCluster B Γ,
        (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece.model.negativeEuler :=
    Finset.single_le_sum (f:=fun b : ActiveCurveCluster B Γ=>
      (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece.model.negativeEuler)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)
  apply (le_div_iff₀ Real.pi_pos).mpr
  have hsumR : ((activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece.model.negativeEuler:ℝ)≤
      ((∑b : ActiveCurveCluster B Γ,
        (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi b).piece.model.negativeEuler:ℕ):ℝ) :=
    by exact_mod_cast hsum
  exact (mul_le_mul_of_nonneg_right hsumR Real.pi_pos.le).trans (by simpa only [mul_comm] using he)

theorem globalCatalogue_nonempty {r : ℕ} (Γ : Fin r→B.curves.Primitive)
    (hi : Function.Injective Γ) (L : ℝ) (hshort : ∀i,B.curves.length (Γ i)≤L)
    (hintersect : ∃i,i∉isolatedIndices B Γ)
    (hlarge : (r:ℝ)*L/Real.pi<(B.negativeEuler:ℝ)) :
    (globalCatalogue B hc l Γ hi).Nonempty := by
  obtain ⟨i,hi'⟩:=hintersect
  let a:=activeClusterOfNonisolated B Γ i hi'
  have ha:=supporting_boundaries_pos_of_euler_lt B hc (clusterPrimitives B Γ a.val)
    (clusterPrimitives_nonempty B Γ a.val)
    (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a)
    ((active_support_euler_le B hc l Γ hi L hshort a).trans_lt hlarge)
  let j : Fin (activeClusterSupport B Γ hc (FinitePrimitive.originalSupportingPieces B hc l) hi a).piece.model.boundaries:=⟨0,ha⟩
  refine ⟨_,(globalCatalogue_mem_iff B hc l Γ hi _).mpr (Or.inl ⟨a,j,rfl⟩)⟩

/-- Original T-orbit recording, from the ACTUAL union of all original
cluster boundaries and isolated curves. Cuts and their normal companions
may be arbitrary supplied actual realizations of this same physical cut;
only physical component/area equality is used, never a metric or tag guess. -/
theorem exists_original_tuple_selected_cut
    {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
    {H : WP.External.HyperbolicCurveGeometry.{u,v,wLevel} G}
    (A : AmbientRealization H) (T : WP.External.MulticurveTopology.{u,v,wLevel,qLevel} G H)
    (AC : AmbientCurveCompatibility A T) {g n r : ℕ} (X : G.Moduli g n (fun _=>0))
    (γ : Fin r→H.Primitive g n X) (hi : Function.Injective γ) (hs : ∀i,H.simple (γ i))
    (L : ℝ) (hshort : ∀i,H.length (γ i)≤L)
    (hintersect : ¬∀i j,i≠j→T.disjoint (γ i) (γ j))
    (hlarge : (r:ℝ)*L/Real.pi<((A.model g n X).negativeEuler:ℝ)) :
    ∃k : ℕ,1≤k ∧ k≤Nat.ceil ((r:ℝ)*L/Real.pi+3*r) ∧
      ∃κ : Fin k→H.Primitive g n X,∃o : T.Orbit g n k,∃hκ : T.orbitMem o X κ,
        (∑e,H.length (κ e))≤3*(r:ℝ)*L ∧
        ∀R : CutComponentRealization A T o X κ hκ,
          ∀_AR : ∀c,IntrinsicRegionData (A.model g n X) (R.piece c),
          ∀_BR : ∀c,WP.External.ShortIntrinsicBoundaryGeometry.IntrinsicBoundaryData (A.model g n X) (R.piece c),
          ∃select : ActiveCurveCluster (A.model g n X) (actualAmbientTuple A X γ)→Fin (T.cut o).components,
            (supportingSelectedSet select).Nonempty ∧ (supportingSelectedSet select).card≤r ∧
            (∀c∈supportingSelectedSet select,((R.piece c).model.negativeEuler:ℝ)≤(r:ℝ)*L/Real.pi) ∧
            (∀i,(∃e,κ e=γ i) ∨ ∃c∈supportingSelectedSet select,
              (A.model g n X).curves.trace (A.primitiveEquiv g n X (γ i))⊆
                (R.piece c).point '' intrinsicInterior (R.piece c).model) ∧
            (∀c∈supportingSelectedSet select,∃i,
              (A.model g n X).curves.trace (A.primitiveEquiv g n X (γ i))⊆
                (R.piece c).point '' intrinsicInterior (R.piece c).model) := by
  classical
  let B0:=A.model g n X
  let hc0:=AC.complete_domain g n X
  let l0:=CoherentLift.chosenSourceLift B0.surface
  let Γ:=actualAmbientTuple A X γ
  have hΓi : Function.Injective Γ:=actualAmbientTuple_injective A X γ hi
  have hΓs : ∀i,SimpleTrace B0 (Γ i):=actualAmbientTuple_simple A AC X γ hs
  have hΓL : ∀i,B0.curves.length (Γ i)≤L:=actualAmbientTuple_short A X γ L hshort
  let F:=globalCatalogue B0 hc0 l0 Γ hΓi
  have hFpos : 1≤F.card:=Finset.card_pos.mpr
    (globalCatalogue_nonempty B0 hc0 l0 Γ hΓi L hΓL
      (actual_intersecting_tuple_nonisolated A AC X γ hi hintersect) hlarge)
  obtain ⟨κ,o,hκ,hlen,hcover⟩:=exists_actual_cut_of_geodesics A T AC X F
    (globalCatalogue_simple B0 hc0 l0 Γ hΓi hΓs)
    (fun δ hδ η hη hne=>globalCatalogue_disjoint B0 hc0 l0 Γ hΓi δ hδ η hη hne)
  refine ⟨F.card,hFpos,globalCatalogue_card_le B0 hc0 l0 Γ hΓi L hΓL,κ,o,hκ,
    hlen.trans_le (globalCatalogue_period_sum_le B0 hc0 l0 Γ hΓi L hΓL),?_⟩
  intro R AR BR
  let sf:=fun a : ActiveCurveCluster B0 Γ=>clusterPrimitives B0 Γ a.val
  let S:=fun a : ActiveCurveCluster B0 Γ=>activeClusterSupport B0 Γ hc0
    (FinitePrimitive.originalSupportingPieces B0 hc0 l0) hΓi a
  have hav : ∀a,carrier B0 (sf a)⊆cutComplement A κ := by
    intro a p hp e he
    have hU:=supporting_carrier_subset_image (S a) hp
    exact active_support_avoids_global_catalogue B0 hc0 l0 Γ hΓi a hU _
      ((hcover _).mpr ⟨e,rfl⟩) he
  have hfront : ∀a,frontier ((S a).piece.point '' intrinsicInterior (S a).piece.model)⊆
      ⋃e,B0.curves.trace (A.primitiveEquiv g n X (κ e)) := by
    intro a p hp
    rw [(S a).region.frontier_image] at hp
    obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hp
    have hm : (S a).piece.primitiveProjection ((S a).piece.boundary.curve j)∈F:=
      (globalCatalogue_mem_iff B0 hc0 l0 Γ hΓi _).mpr (Or.inl ⟨a,j,rfl⟩)
    obtain ⟨e,he⟩:=(hcover _).mp hm
    exact Set.mem_iUnion.mpr ⟨e,he ▸ hj⟩
  obtain ⟨select,himages,hcard,hK,hcoords⟩:=exists_supporting_selected_indices_of_frontier
    sf S (fun a=>clusterPrimitives_nonempty B0 Γ a.val) R AR BR
    (fun a=>clusterPrimitives_preconnected B0 Γ a.val) hav hfront ((r:ℝ)*L/Real.pi)
    (fun a=>active_support_euler_le B0 hc0 l0 Γ hΓi L hΓL a)
  have hselected : (supportingSelectedSet select).Nonempty := by
    obtain ⟨i,hi'⟩:=actual_intersecting_tuple_nonisolated A AC X γ hi hintersect
    exact ⟨select (activeClusterOfNonisolated B0 Γ i hi'),
      Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  refine ⟨select,hselected,hcard.trans (ActiveCurveCluster.card_le B0 Γ),hK,?_,?_⟩
  · intro i
    by_cases hiso : i∈isolatedIndices B0 Γ
    · obtain ⟨e,he⟩:=(hcover _).mp ((globalCatalogue_mem_iff B0 hc0 l0 Γ hΓi _).mpr
        (Or.inr ⟨i,hiso,rfl⟩))
      exact Or.inl ⟨e,(A.primitiveEquiv g n X).injective he⟩
    · exact Or.inr (hcoords (Γ i) ⟨activeClusterOfNonisolated B0 Γ i hiso,
        supporting_trace_subset_carrier _ _ (mem_active_cluster_of_nonisolated B0 Γ i hiso)⟩)
  · intro c hc'
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hc'
    obtain ⟨i,hi'⟩:=WP.FiniteIntersectionClusters.members_nonempty (traceFamily B0 Γ) a.val
    refine ⟨i,?_⟩
    rw [←himages a]
    exact (S a).contains (Γ i) (Finset.mem_image.mpr ⟨i,hi',rfl⟩)

end WP.V5.Stage1.ActualTupleCut
