import Papers.WP.Proof.Geometry.ActualFrontierSheetFlags.Vertices
import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.NativePoints
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.LocalMetric
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.NativeRegion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SheetFlags
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFrontier
open WP.V5.Stage1.PhysicalSides

/-- Same-side uniqueness in the COMPLETE actual component stabilizer
quotient. Distinct H2 lifts belonging to the same quotient class are never
counted as separate sheets. -/
theorem component_model_same_flag_eq
    (Γ:Subgroup SL(2,ℝ)) [IsCancelSMul Γ ℍ]
    (U:Set (OrbitSurface Γ)) (base:ℍ) (H:(ℝ×ℝ)≃ₜℍ) (t r:ℝ) (hr:0<r) (b:Bool)
    (gamma delta:Γ)
    (hg:∀v∈sideBox t r b,gamma • H v∈connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) base)
    (hd:∀v∈sideBox t r b,delta • H v∈connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) base) :
    OrbitSurface.projection (componentGroup Γ U base) (gamma • H (t,0))=
      OrbitSurface.projection (componentGroup Γ U base) (delta • H (t,0)):=by
  let V:=componentGroup Γ U base
  let v:=sideProbe t r b
  have hv:v∈sideBox t r b:=sideProbe_mem t r hr b
  have he:OrbitSurface.projection V (gamma • H v)=OrbitSurface.projection V (delta • H v):=
    (component_projection_eq_iff Γ U base _ _ (hg v hv) (hd v hv)).mpr
      ((OrbitSurface.projection_smul Γ gamma _).trans (OrbitSurface.projection_smul Γ delta _).symm)
  obtain ⟨eta,heta⟩:=(OrbitSurface.projection_eq_iff V _ _).mp he
  let etaG:Γ:=⟨eta.val,componentGroup_le Γ U base eta.property⟩
  have hact:(etaG*gamma) • H v=delta • H v:=by
    simpa only [mul_smul,Subgroup.smul_def,etaG] using heta
  have hgd:etaG*gamma=delta:=IsCancelSMul.right_cancel (etaG*gamma) delta (H v) hact
  have hcenter:delta • H (t,0)=eta • (gamma • H (t,0)):=by
    rw [←hgd,mul_smul]
    rfl
  rw [hcenter]
  exact (OrbitSurface.projection_smul V eta _).symm

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface)) (s:Finset B.curves.Primitive)
  (z:ℍ) (hz:B.surface.project z∈carrier B s)
local notation "N" => catalogueNetwork B hc l s
variable [hConn:PreconnectedSpace (catalogueNetwork B hc l s).support]
  (hNon:2 ≤ s.card ∨ ∃gamma∈s,¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "K" => FiniteCut.pieceGroup l.group
  (CorePI1.actualBoundaryCut B hc l s z hz N (catalogueNetwork_support B hc l s) hNon) z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "G" => nativeGraph B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "C" => graphFaces B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
include hConn

/-- A point of the ORIGINAL component, chosen solely through the genuine
connected-component quotient. -/
def faceNativeBase (c:C):(Q).model.surface.Point:=
  ((ConnectedComponents.surjective_coe c).choose).val

theorem faceNativeBase_mem (c:C):faceNativeBase B hc l s z hz hNon c∈
    graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c:=
  ⟨(ConnectedComponents.surjective_coe c).choose,(ConnectedComponents.surjective_coe c).choose_spec,rfl⟩

def faceLiftBase (c:C):ℍ:=
  (OrbitSurface.projection_surjective K (J (faceNativeBase B hc l s z hz hNon c))).choose

theorem faceLiftBase_projection (c:C):OrbitSurface.projection K (faceLiftBase B hc l s z hz hNon c)=
    J (faceNativeBase B hc l s z hz hNon c):=
  (OrbitSurface.projection_surjective K (J (faceNativeBase B hc l s z hz hNon c))).choose_spec

def actualFaceImage (c:C):Set (OrbitSurface K):=
  J '' graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c

def actualFaceLift (c:C):Set ℍ:=
  connectedComponentIn (OrbitSurface.projection K ⁻¹' actualFaceImage B hc l s z hz hNon c)
    (faceLiftBase B hc l s z hz hNon c)

def actualFaceGroup (c:C):Subgroup SL(2,ℝ):=
  componentGroup K (actualFaceImage B hc l s z hz hNon c) (faceLiftBase B hc l s z hz hNon c)

def actualFaceModelRegion (c:C):Set (OrbitSurface (actualFaceGroup B hc l s z hz hNon c)):=
  OrbitSurface.projection (actualFaceGroup B hc l s z hz hNon c) '' actualFaceLift B hc l s z hz hNon c

/-- All ACTUAL component-quotient frontier sheets. Physical cuff frontier
points remain in this carrier, as well as points over the original graph. -/
abbrev ActualModelSheets:Type u:=
  Σc:C,{q:OrbitSurface (actualFaceGroup B hc l s z hz hNon c) //
    q∈frontier (actualFaceModelRegion B hc l s z hz hNon c)}

def modelSheetRepresentative (d:ActualModelSheets B hc l s z hz hNon):ℍ:=
  (OrbitSurface.projection_surjective (actualFaceGroup B hc l s z hz hNon d.1) d.2.val).choose

theorem modelSheetRepresentative_spec (d:ActualModelSheets B hc l s z hz hNon):
    OrbitSurface.projection (actualFaceGroup B hc l s z hz hNon d.1)
      (modelSheetRepresentative B hc l s z hz hNon d)=d.2.val:=
  (OrbitSurface.projection_surjective (actualFaceGroup B hc l s z hz hNon d.1) d.2.val).choose_spec

/-- The original native point of the actual quotient frontier sheet.
The representative-independence is PROVED below, not assumed as data. -/
def modelSheetNativePoint (d:ActualModelSheets B hc l s z hz hNon):(Q).model.surface.Point:=
  (Q).model.surface.project (modelSheetRepresentative B hc l s z hz hNon d)

theorem modelSheetRepresentative_frontier (d:ActualModelSheets B hc l s z hz hNon):
    modelSheetRepresentative B hc l s z hz hNon d∈frontier (actualFaceLift B hc l s z hz hNon d.1):=by
  let _ :DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ :IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  have hpre:=preimage_frontier (actualFaceGroup B hc l s z hz hNon d.1)
    (actualFaceLift B hc l s z hz hNon d.1)
    (componentGroup_invariant K (actualFaceImage B hc l s z hz hNon d.1) (faceLiftBase B hc l s z hz hNon d.1))
  rw [←hpre]
  change OrbitSurface.projection (actualFaceGroup B hc l s z hz hNon d.1)
    (modelSheetRepresentative B hc l s z hz hNon d)∈frontier (actualFaceModelRegion B hc l s z hz hNon d.1)
  rw [modelSheetRepresentative_spec]
  exact d.2.property

theorem modelSheetRepresentative_domain (d:ActualModelSheets B hc l s z hz hNon):
    modelSheetRepresentative B hc l s z hz hNon d∈(Q).model.surface.domain:=by
  let _ :DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ :IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  apply (actual_frontier_representative_native B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
    d.1 (faceLiftBase B hc l s z hz hNon d.1) (modelSheetRepresentative B hc l s z hz hNon d) ?_).1
  change OrbitSurface.projection (actualFaceGroup B hc l s z hz hNon d.1)
    (modelSheetRepresentative B hc l s z hz hNon d)∈frontier (actualFaceModelRegion B hc l s z hz hNon d.1)
  rw [modelSheetRepresentative_spec]
  exact d.2.property

theorem modelSheetNativePoint_of_representative (d:ActualModelSheets B hc l s z hz hNon) (w:ℍ)
    (hw:OrbitSurface.projection (actualFaceGroup B hc l s z hz hNon d.1) w=d.2.val):
    (Q).model.surface.project w=modelSheetNativePoint B hc l s z hz hNon d:=by
  let _ :DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ :IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  apply actual_frontier_native_projection_unique B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
    d.1 (faceLiftBase B hc l s z hz hNon d.1) w (modelSheetRepresentative B hc l s z hz hNon d)
  · change OrbitSurface.projection (actualFaceGroup B hc l s z hz hNon d.1) w∈
      frontier (actualFaceModelRegion B hc l s z hz hNon d.1)
    rw [hw]
    exact d.2.property
  · exact hw.trans (modelSheetRepresentative_spec B hc l s z hz hNon d).symm

/-- ALL actual face-model frontier sheets, including annular/cusp models:
over any nonvertex GRAPH point there are at most TWO quotient points.
The physical-cuff frontier remains in ActualModelSheets and is excluded
only by the explicit graph condition here, not silently deleted. -/
theorem actual_all_face_graph_fibre_at_most_two
    (a b c:ActualModelSheets B hc l s z hz hNon)
    (hab:modelSheetNativePoint B hc l s z hz hNon a=modelSheetNativePoint B hc l s z hz hNon b)
    (hac:modelSheetNativePoint B hc l s z hz hNon a=modelSheetNativePoint B hc l s z hz hNon c)
    (hp:modelSheetNativePoint B hc l s z hz hNon a∈G)
    (hn:(Q).point (modelSheetNativePoint B hc l s z hz hNon a)∉(N).vertices):
    a=b ∨ a=c ∨ b=c:=by
  let _ :DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ :IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  let p:=modelSheetNativePoint B hc l s z hz hNon a
  obtain ⟨t,r,H,labels,hr,hcenter,hC,hF,hzero,hlabels⟩:=actual_regular_native_tube B hc l s z hz hNon p hp hn
  let F:ℝ×ℝ → (Q).model.surface.Point:=fun v=>(Q).model.surface.project (H v)
  have hproj:∀v∈fullBox t r,OrbitSurface.projection K (H v)=J (F v):=by
    intro v hv
    exact (CorePI1.actualFullOrbitMap_project B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
      _ (interior_subset (hC v hv))).symm
  have assign (d:ActualModelSheets B hc l s z hz hNon) (hd:modelSheetNativePoint B hc l s z hz hNon d=p):
      ∃(b:Bool)(gamma:K),gamma • H (t,0)=modelSheetRepresentative B hc l s z hz hNon d ∧
        d.1=labels b ∧ ∀v∈sideBox t r b,gamma • H v∈actualFaceLift B hc l s z hz hNon d.1:=by
    apply component_frontier_occupies_physical_flag K J
      (actual_full_orbit_isometry B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).injective
      G F H t r hr hproj hzero labels hlabels d.1 (faceLiftBase B hc l s z hz hNon d.1)
      (modelSheetRepresentative B hc l s z hz hNon d)
      (modelSheetRepresentative_frontier B hc l s z hz hNon d)
    exact (CorePI1.actualFullOrbitMap_project B hc l s z hz N (catalogueNetwork_support B hc l s) hNon _
      (modelSheetRepresentative_domain B hc l s z hz hNon d)).symm.trans (congrArg J (hd.trans hcenter.symm))
  have pairEq (d e:ActualModelSheets B hc l s z hz hNon) (flag:Bool) (g k:K)
      (hg:g • H (t,0)=modelSheetRepresentative B hc l s z hz hNon d)
      (hk:k • H (t,0)=modelSheetRepresentative B hc l s z hz hNon e)
      (hdf:d.1=labels flag) (hef:e.1=labels flag)
      (hgd:∀v∈sideBox t r flag,g • H v∈actualFaceLift B hc l s z hz hNon d.1)
      (hke:∀v∈sideBox t r flag,k • H v∈actualFaceLift B hc l s z hz hNon e.1):d=e:=by
    have hde:d.1=e.1:=hdf.trans hef.symm
    rcases d with ⟨dc,dq⟩
    rcases e with ⟨ec,eq⟩
    change dc=ec at hde
    cases hde
    have hq:=component_model_same_flag_eq K (actualFaceImage B hc l s z hz hNon dc)
      (faceLiftBase B hc l s z hz hNon dc) H t r hr flag g k hgd hke
    have hdq:=modelSheetRepresentative_spec B hc l s z hz hNon ⟨dc,dq⟩
    have heq:=modelSheetRepresentative_spec B hc l s z hz hNon ⟨dc,eq⟩
    have hv:dq.val=eq.val:=hdq.symm.trans
      ((congrArg (OrbitSurface.projection (actualFaceGroup B hc l s z hz hNon dc)) hg).symm.trans
        (hq.trans ((congrArg (OrbitSurface.projection (actualFaceGroup B hc l s z hz hNon dc)) hk).trans heq)))
    exact congrArg (Sigma.mk dc) (Subtype.ext hv)
  obtain ⟨ba,ga,hga,hfa,hra⟩:=assign a rfl
  obtain ⟨bb,gb,hgb,hfb,hrb⟩:=assign b hab.symm
  obtain ⟨bc,gc,hgc,hfc,hrc⟩:=assign c hac.symm
  have hbool:ba=bb ∨ ba=bc ∨ bb=bc:=by cases ba <;> cases bb <;> cases bc <;> simp
  rcases hbool with he|he|he
  · subst bb
    exact Or.inl (pairEq a b ba ga gb hga hgb hfa hfb hra hrb)
  · subst bc
    exact Or.inr (Or.inl (pairEq a c ba ga gc hga hgc hfa hfc hra hrc))
  · subst bc
    exact Or.inr (Or.inr (pairEq b c bb gb gc hgb hgc hfb hfc hrb hrc))

/-- The actual native map commutes with the original subgroup quotient
inclusion on every frontier point, including physical cuff points. -/
theorem modelSheetNativePoint_triangle (d:ActualModelSheets B hc l s z hz hNon):
    J (modelSheetNativePoint B hc l s z hz hNon d)=
      SubgroupLoops.inclusion (actualFaceGroup B hc l s z hz hNon d.1) K
        (componentGroup_le K (actualFaceImage B hc l s z hz hNon d.1)
          (faceLiftBase B hc l s z hz hNon d.1)) d.2.val:=by
  let _ :DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ :IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  exact (CorePI1.actualFullOrbitMap_project B hc l s z hz N (catalogueNetwork_support B hc l s) hNon _
    (modelSheetRepresentative_domain B hc l s z hz hNon d)).trans
      (congrArg (SubgroupLoops.inclusion (actualFaceGroup B hc l s z hz hNon d.1) K
        (componentGroup_le K (actualFaceImage B hc l s z hz hNon d.1)
          (faceLiftBase B hc l s z hz hNon d.1)))
        (modelSheetRepresentative_spec B hc l s z hz hNon d))

/-- Representative choice does not obstruct actual topology: each native
frontier map is continuous through its true quotient inclusion and J. -/
theorem model_face_frontier_native_continuous (c:C):
    Continuous (fun q:frontier (actualFaceModelRegion B hc l s z hz hNon c)=>
      modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩):=by
  let _ :DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ :IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  apply (actual_full_orbit_isometry B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).isEmbedding.continuous_iff.mpr
  have he:(fun q:frontier (actualFaceModelRegion B hc l s z hz hNon c)=>
      J (modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩))=
      (SubgroupLoops.inclusion (actualFaceGroup B hc l s z hz hNon c) K
        (componentGroup_le K (actualFaceImage B hc l s z hz hNon c)
          (faceLiftBase B hc l s z hz hNon c))) ∘ Subtype.val:=
    funext (fun q=>modelSheetNativePoint_triangle B hc l s z hz hNon ⟨c,q⟩)
  change Continuous (fun q:frontier (actualFaceModelRegion B hc l s z hz hNon c)=>
    J (modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩))
  rw [he]
  exact (SubgroupLoops.inclusion _ K _).continuous.comp continuous_subtype_val

theorem modelSheetNativePoint_continuous:
    Continuous (modelSheetNativePoint B hc l s z hz hNon):=
  continuous_sigma (fun c=>model_face_frontier_native_continuous B hc l s z hz hNon c)

/-- Each actual model's vertex-frontier exception is countable in its
OWN complete quotient. No vertex valence or finite-sheet premise is used. -/
theorem actual_model_vertex_frontier_countable (c:C):
    {q:OrbitSurface (actualFaceGroup B hc l s z hz hNon c)|
      ∃hq:q∈frontier (actualFaceModelRegion B hc l s z hz hNon c),
        modelSheetNativePoint B hc l s z hz hNon ⟨c,⟨q,hq⟩⟩∈nativeVertices B hc l s z hz hNon}.Countable:=by
  let _ :DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ :IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  let T:Set (OrbitSurface K):=J '' nativeVertices B hc l s z hz hNon
  have hT:T.Finite:=(nativeVertices_finite B hc l s z hz hNon).image J
  apply (finite_inclusion_preimage_countable K (actualFaceGroup B hc l s z hz hNon c)
    (componentGroup_le K (actualFaceImage B hc l s z hz hNon c) (faceLiftBase B hc l s z hz hNon c)) T hT).mono
  rintro q ⟨hq,hqv⟩
  refine ⟨modelSheetNativePoint B hc l s z hz hNon ⟨c,⟨q,hq⟩⟩,hqv,?_⟩
  exact modelSheetNativePoint_triangle B hc l s z hz hNon ⟨c,⟨q,hq⟩⟩

local instance nativeLift_discrete:DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
local instance nativeLift_free:IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
local instance faceGroup_discrete (c:C):DiscreteTopology (actualFaceGroup B hc l s z hz hNon c):=
  SubgroupLoops.discrete_of_le _ K
    (componentGroup_le K (actualFaceImage B hc l s z hz hNon c) (faceLiftBase B hc l s z hz hNon c))
local instance faceGroup_free (c:C):IsCancelSMul (actualFaceGroup B hc l s z hz hNon c) ℍ:=
  SubgroupLoops.free_of_le _ K
    (componentGroup_le K (actualFaceImage B hc l s z hz hNon c) (faceLiftBase B hc l s z hz hNon c))

/-- The actual exceptional vertex sheets have H1 ZERO in every model.
The finite-vertex exclusion in the fibre theorem is thus a true null
exception, not a hidden valence restriction. -/
theorem actual_model_vertex_frontier_hausdorff_one_zero (c:C):
    (Measure.hausdorffMeasure 1:Measure (OrbitSurface (actualFaceGroup B hc l s z hz hNon c)))
      {q|∃hq:q∈frontier (actualFaceModelRegion B hc l s z hz hNon c),
        modelSheetNativePoint B hc l s z hz hNon ⟨c,⟨q,hq⟩⟩∈nativeVertices B hc l s z hz hNon}=0:=by
  let _ :=Measure.nullSingletonClass_hausdorff (OrbitSurface (actualFaceGroup B hc l s z hz hNon c))
    (show (0:ℝ)<1 by norm_num)
  exact (actual_model_vertex_frontier_countable B hc l s z hz hNon c).measure_zero _

/-- The native sheet map has the actual local metric property needed by
Hausdorff gluing, on each TRUE frontier model. No global isometry or new
metric field is assumed. -/
theorem model_face_frontier_native_local_isometry (c:C)
    (q:frontier (actualFaceModelRegion B hc l s z hz hNon c)) :
    ∃r>0,Isometry (fun v:Metric.ball q r=>
      modelSheetNativePoint B hc l s z hz hNon ⟨c,v.val⟩):=by
  obtain ⟨r,hr,hi⟩:=inclusion_local_isometry (actualFaceGroup B hc l s z hz hNon c) K
    (componentGroup_le K (actualFaceImage B hc l s z hz hNon c) (faceLiftBase B hc l s z hz hNon c)) q.val
  refine ⟨r,hr,Isometry.of_dist_eq ?_⟩
  intro v w
  have hJdist:=(actual_full_orbit_isometry B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).dist_eq
    (modelSheetNativePoint B hc l s z hz hNon ⟨c,v.val⟩)
    (modelSheetNativePoint B hc l s z hz hNon ⟨c,w.val⟩)
  rw [modelSheetNativePoint_triangle,modelSheetNativePoint_triangle] at hJdist
  exact hJdist.symm.trans (hi.dist_eq ⟨v.val.val,v.property⟩ ⟨w.val.val,w.property⟩)

/-- Exact fibre ENat cardinality bound for the actual native map, without
any incoming finite-fibre or sheet-assignment hypothesis. -/
theorem actual_all_face_graph_fibre_encard_le_two (p:(Q).model.surface.Point)
    (hp:p∈G) (hn:(Q).point p∉(N).vertices):
    ((modelSheetNativePoint B hc l s z hz hNon) ⁻¹' {p}).encard≤2:=by
  apply encard_le_two_of_no_three
  intro a ha b hb c hc0
  change modelSheetNativePoint B hc l s z hz hNon a=p at ha
  change modelSheetNativePoint B hc l s z hz hNon b=p at hb
  change modelSheetNativePoint B hc l s z hz hNon c=p at hc0
  exact actual_all_face_graph_fibre_at_most_two B hc l s z hz hNon a b c
    (ha.trans hb.symm) (ha.trans hc0.symm) (ha.symm ▸ hp) (ha.symm ▸ hn)

/-- The same vertex exception is H1-null for the actual FRONTIER SUBTYPE
metric used as a sheet source, as well as for the ambient model metric. -/
theorem actual_model_vertex_sheet_hausdorff_one_zero (c:C):
    (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      {q|modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩∈nativeVertices B hc l s z hz hNon}=0:=by
  have hcount:{q:frontier (actualFaceModelRegion B hc l s z hz hNon c)|
      modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩∈nativeVertices B hc l s z hz hNon}.Countable:=by
    apply ((actual_model_vertex_frontier_countable B hc l s z hz hNon c).preimage
      Subtype.val_injective).mono
    intro q hq
    exact ⟨q.property,hq⟩
  let _ :=Measure.nullSingletonClass_hausdorff (frontier (actualFaceModelRegion B hc l s z hz hNon c))
    (show (0:ℝ)<1 by norm_num)
  exact hcount.measure_zero _

/-- Every actual face image, including physical-boundary faces, is path
connected from the proved native local path connectedness. No cylindrical
classification or additional source interface is needed. -/
theorem actualFaceImage_pathConnected (c:C):PathConnectedSpace (actualFaceImage B hc l s z hz hNon c):=by
  let O:Set (Q).model.surface.Point:=Gᶜ
  obtain ⟨q,hq⟩:=(ConnectedComponents.surjective_coe c)
  have hreg:graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c=
      connectedComponentIn O q.val:=by
    rw [←hq]
    exact component_fibre_mk O q.val q.property
  have hconn:IsConnected (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c):=by
    rw [hreg]
    exact isConnected_connectedComponentIn_iff.mpr q.property
  let _ :LocallyPathConnectedSpace (Q).model.surface.Point:=
    actual_native_locallyPathConnected B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
  let _ :ConnectedSpace (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c):=
    isConnected_iff_connectedSpace.mp hconn
  let _ :LocallyPathConnectedSpace (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c):=
    (actual_native_face_region_open B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c).locallyPathConnectedSpace
  let _ :PathConnectedSpace (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c):=
    PathConnectedSpace.of_locallyPathConnectedSpace
  let e:graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c≃ₜ
      actualFaceImage B hc l s z hz hNon c:=
    (actual_full_orbit_isometry B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).isEmbedding.homeomorphImage _
  exact e.pathConnectedSpace

/-- The chosen canonical model covers the WHOLE same face and has its
actual area. In particular the model is not an arbitrary subregion with
an artificially small frontier. The complete quotient itself may have
infinite area; only this actual face region has finite area. -/
theorem actualFaceModelRegion_cover_area (c:C):
    MeasurableSet (actualFaceModelRegion B hc l s z hz hNon c) ∧
      OrbitSurface.area (actualFaceGroup B hc l s z hz hNon c) (actualFaceModelRegion B hc l s z hz hNon c)=
        (Q).model.surface.area (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c) ∧
      OrbitSurface.area (actualFaceGroup B hc l s z hz hNon c) (actualFaceModelRegion B hc l s z hz hNon c)≠⊤ ∧
      SubgroupLoops.inclusion (actualFaceGroup B hc l s z hz hNon c) K
        (componentGroup_le K (actualFaceImage B hc l s z hz hNon c) (faceLiftBase B hc l s z hz hNon c)) ''
          actualFaceModelRegion B hc l s z hz hNon c=actualFaceImage B hc l s z hz hNon c:=by
  let U:=actualFaceImage B hc l s z hz hNon c
  let base:=faceLiftBase B hc l s z hz hNon c
  let _ :PathConnectedSpace U:=actualFaceImage_pathConnected B hc l s z hz hNon c
  have hx:OrbitSurface.projection K base∈U:=by
    exact ⟨faceNativeBase B hc l s z hz hNon c,faceNativeBase_mem B hc l s z hz hNon c,
      (faceLiftBase_projection B hc l s z hz hNon c).symm⟩
  have hU:MeasurableSet U:=
    (actual_native_full_orbit_closedEmbedding B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).measurableEmbedding.measurableSet_image.mpr
      (actual_native_face_region_measurable B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c)
  have ha:OrbitSurface.area (actualFaceGroup B hc l s z hz hNon c) (actualFaceModelRegion B hc l s z hz hNon c)=
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c):=
    (component_area_eq_region K U hU base hx).trans
      (actual_native_area_eq_orbit_image B hc l s z hz N (catalogueNetwork_support B hc l s) hNon _).symm
  refine ⟨component_quotient_image_measurableSet K U hU base hx,ha,?_,inclusion_image_component_eq_region K U base hx⟩
  rw [ha]
  exact ne_top_of_le_ne_top (Q).model.surface.finite_area (measure_mono (subset_univ _))

end WP.V5.Stage1.SheetFlags
