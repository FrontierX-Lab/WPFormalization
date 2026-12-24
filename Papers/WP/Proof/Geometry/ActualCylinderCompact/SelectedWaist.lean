import Papers.WP.Proof.Geometry.ActualCylinderCompact.ActualCuff
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.NativeOpen
import Papers.WP.Proof.Critical.PantsClusterDomain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CylinderCompact
open Set _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric
open WP.V5.Stage1.NativeCusp

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "D" => FiniteCut.pieceDomain l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- Positive-height points of the actual half-closed cylinder are genuine
intrinsic interior points. Planar IOD applies to its TRUE open exponential
subcylinder; no homeomorphism is promoted to a metric isometry. -/
theorem actual_boundary_cylinder_positive_height_interior
    (C:Set (Q).model.surface.Point) (e:(LoopCircle × Ici (0:ℝ))≃ₜC)
    (p:C) (hp:0<(e.symm p).2.val):p.val∈intrinsicInterior (Q).model:=by
  let a:LoopCircle × ℝ → LoopCircle × Ici (0:ℝ):=fun q=>⟨q.1,⟨Real.exp q.2,(Real.exp_pos _).le⟩⟩
  have ha:Continuous a:=continuous_fst.prodMk ((Real.continuous_exp.comp continuous_snd).subtype_mk _)
  have hai:Function.Injective a:=by
    intro q r h
    apply Prod.ext
    · exact congrArg (fun t:LoopCircle × Ici (0:ℝ)=>t.1) h
    · exact Real.exp_injective (congrArg (fun t:LoopCircle × Ici (0:ℝ)=>t.2.val) h)
  let f:LoopCircle × ℝ → (Q).model.surface.Point:=fun q=>(e (a q)).val
  let i:LoopCircle × ℝ → OrbitSurface K:=fun q=>J (f q)
  have hi:Continuous i:=(actual_full_orbit_isometry B hc l s z hz N hN hNon).continuous.comp
    (continuous_subtype_val.comp (e.continuous.comp ha))
  have hii:Function.Injective i:=(actual_full_orbit_isometry B hc l s z hz N hN hNon).injective.comp
    (Subtype.val_injective.comp (e.injective.comp hai))
  let :ChartedSpace (ℝ × ℝ) ℂ:=Complex.equivRealProdCLM.symm.toHomeomorph.chartedSpace
  let :ChartedSpace (ℝ × ℝ) (OrbitSurface K):=ChartedSpace.comp (ℝ × ℝ) ℂ (OrbitSurface K)
  have ho:IsOpenMap i:=cylinder_inclusion_isOpenMap (Homeomorph.refl _) i hi hii
  have hro:IsOpen (range i):=by simpa only [image_univ] using ho univ isOpen_univ
  have hrs:range i⊆imageDomain K D:=by
    rintro y ⟨q,rfl⟩
    exact actual_full_orbit_mem_domain B hc l s z hz N hN hNon (f q)
  have hri:range i⊆interior (imageDomain K D):=interior_maximal hrs hro
  let q:LoopCircle × ℝ:=((e.symm p).1,Real.log (e.symm p).2.val)
  have he:a q=e.symm p:=by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact Real.exp_log hp
  have hip:J p.val∈range i:=by
    refine ⟨q,?_⟩
    change J (e (a q)).val=J p.val
    rw [he,e.apply_symm_apply]
  have hh:p.val∈J ⁻¹' interior (imageDomain K D):=hri hip
  rwa [RNRegion.actualFullOrbitMap_preimage_interior B hc l s z hz N hN hNon] at hh

/-- Every actual physical boundary point belonging to the same cylinder
has radial coordinate zero. Other physical cuffs cannot be hidden inside
a positive-height planar subchart. -/
theorem actual_boundary_cylinder_physical_point_height_zero
    (C:Set (Q).model.surface.Point) (e:(LoopCircle × Ici (0:ℝ))≃ₜC)
    (p:C) (hp:p.val∈intrinsicBoundary (Q).model):(e.symm p).2.val=0:=by
  by_contra hn
  have hpos:0<(e.symm p).2.val:=lt_of_le_of_ne (e.symm p).2.property (Ne.symm hn)
  exact Set.disjoint_left.mp (WP.Critical.PantsCluster.intrinsic_interior_disjoint_boundary (Q).model)
    (actual_boundary_cylinder_positive_height_interior B hc l s z hz N hN hNon C e p hpos) hp

/-- The original zero-circle identification, combined with true intrinsic
boundary recognition, gives the SELECTED physical cuff, not any cuff. -/
theorem actual_boundary_cylinder_physical_point_selected_cuff
    (C:Set (Q).model.surface.Point) (e:(LoopCircle × Ici (0:ℝ))≃ₜC)
    (j:Fin (Q).model.boundaries)
    (hj:range (fun v:LoopCircle=>(e (v,⟨0,by simp⟩)).val)=
      (Q).model.curves.trace ((Q).boundary.curve j))
    (p:C) (hp:p.val∈intrinsicBoundary (Q).model):
    p.val∈(Q).model.curves.trace ((Q).boundary.curve j):=by
  rw [←hj]
  refine ⟨(e.symm p).1,?_⟩
  have hr:(⟨0,by simp⟩:Ici (0:ℝ))=(e.symm p).2:=by
    apply Subtype.ext
    exact (actual_boundary_cylinder_physical_point_height_zero B hc l s z hz N hN hNon C e p hp).symm
  rw [hr]
  exact congrArg Subtype.val (e.apply_symm_apply p)

/-- Native physical slots are retained: a physical cuff meeting this
cylinder must be the selected zero-circle slot, by true native disjointness. -/
theorem actual_boundary_cylinder_slot_unique
    (C:Set (Q).model.surface.Point) (e:(LoopCircle × Ici (0:ℝ))≃ₜC)
    (j:Fin (Q).model.boundaries)
    (hj:range (fun v:LoopCircle=>(e (v,⟨0,by simp⟩)).val)=
      (Q).model.curves.trace ((Q).boundary.curve j))
    (j':Fin (Q).model.boundaries) (p:C)
    (hp:p.val∈(Q).model.curves.trace ((Q).boundary.curve j')):j'=j:=by
  have hb:p.val∈intrinsicBoundary (Q).model:=by
    rw [←(Q).boundary.cover]
    exact mem_iUnion.mpr ⟨j',hp⟩
  have hs:=actual_boundary_cylinder_physical_point_selected_cuff B hc l s z hz N hN hNon C e j hj p hb
  by_contra hn
  exact Set.disjoint_left.mp ((Q).boundary.disjoint j' j hn) hp hs

end WP.V5.Stage1.CylinderCompact
