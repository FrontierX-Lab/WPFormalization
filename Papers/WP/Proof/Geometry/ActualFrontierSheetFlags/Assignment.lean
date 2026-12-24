import Papers.WP.Proof.Geometry.ActualFrontierSheetFlags.HalfLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SheetFlags
open WP.Geometry.HyperbolicModel WP.V5.Stage1.PhysicalSides

/-- Every true frontier sheet occupies one WHOLE physical half-box.
Actual closure gives the first meeting, actual component labels identify
its face, and covering uniqueness gives the entire original side. -/
theorem frontier_occupies_physical_flag
    (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {X:Type u} [TopologicalSpace X] (J:C(X,OrbitSurface Γ)) (hJ:Function.Injective J)
    (G:Set X) (F:ℝ×ℝ → X) (H:(ℝ×ℝ)≃ₜℍ) (t r:ℝ) (hr:0<r)
    (hF:ContinuousOn F (fullBox t r))
    (hp:∀v∈fullBox t r,OrbitSurface.projection Γ (H v)=J (F v))
    (hzero:∀v∈fullBox t r,F v∈G ↔ v.2=0)
    (labels:Bool → ConnectedComponents {p:X //p∉G})
    (hlabels:∀b:Bool,∀v∈sideBox t r b,∃h:F v∉G,
      ConnectedComponents.mk (⟨F v,h⟩:{p:X //p∉G})=labels b)
    (c:ConnectedComponents {p:X //p∉G}) (L:C(componentRegion G c,ℍ))
    (hL:∀p,OrbitSurface.projection Γ (L p)=J p.val)
    (x:ℍ) (hx:x∈frontier (range L))
    (hxp:OrbitSurface.projection Γ x=J (F (t,0))) :
    ∃(b:Bool)(gamma:Γ),gamma • H (t,0)=x ∧ c=labels b ∧
      ∀v∈sideBox t r b,gamma • H v∈range L:=by
  obtain ⟨gamma,hgamma⟩:=(OrbitSurface.projection_eq_iff Γ (H (t,0)) x).mp
    ((hp (t,0) (fullBox_center t r hr)).trans hxp.symm)
  let U:Set ℍ:=(Homeomorph.smul gamma) '' (H '' fullBox t r)
  have hU:IsOpen U:=(Homeomorph.smul gamma).isOpenMap _ (H.isOpenMap _ (fullBox_open t r))
  have hxU:x∈U:=⟨H (t,0),⟨(t,0),fullBox_center t r hr,rfl⟩,hgamma⟩
  obtain ⟨y,hyU,hyL⟩:=mem_closure_iff.mp hx.1 U hU hxU
  obtain ⟨w,⟨v,hv,hvw⟩,hwy⟩:=hyU
  have hgy:gamma • H v=y:=(congrArg (fun w:ℍ=>gamma • w) hvw).trans hwy
  have hvL:gamma • H v∈range L:=hgy.symm ▸ hyL
  obtain ⟨p,hpv⟩:=hvL
  have hpF:p.val=F v:=hJ ((hL p).symm.trans
    ((congrArg (OrbitSurface.projection Γ) hpv).trans
      ((OrbitSurface.projection_smul Γ gamma _).trans (hp v hv))))
  have hmem:F v∈componentRegion G c:=hpF ▸ p.property
  have hnot:F v∉G:=by
    obtain ⟨q,_hq,hqF⟩:=hmem
    exact hqF ▸ q.property
  have hvn:v.2≠0:=fun h=>hnot ((hzero v hv).mpr h)
  obtain ⟨b,hvb⟩:=nonzero_fullBox_side t r v hv hvn
  obtain ⟨hbG,hbc⟩:=hlabels b v hvb
  have hmemB:F v∈componentRegion G (labels b):=⟨⟨F v,hbG⟩,hbc,rfl⟩
  have hcb:c=labels b:=componentRegion_disjoint G c (labels b) (F v) hmem hmemB
  have hs:∀w∈sideBox t r b,F w∈componentRegion G c:=by
    intro w hw
    rw [hcb]
    obtain ⟨hg,hc⟩:=hlabels b w hw
    exact ⟨⟨F w,hg⟩,hc,rfl⟩
  have hEq:=half_box_lift_eq_section Γ J hJ G c F H t r b
    (hF.mono (sideBox_subset_full t r b)) hs
    (fun w hw=>hp w (sideBox_subset_full t r b hw)) L hL gamma v hvb ⟨p,hpv⟩
  refine ⟨b,gamma,hgamma,hcb,fun w hw=>?_⟩
  exact ⟨⟨F w,hs w hw⟩,(hEq ⟨w,hw⟩).symm⟩

/-- The same physical-flag assignment for the TRUE lifted component,
rather than a chosen simply connected section. This applies to all
component stabilizer quotients, including the actual cylindrical cases. -/
theorem component_frontier_occupies_physical_flag
    (Γ:Subgroup SL(2,ℝ)) {X:Type u} [TopologicalSpace X]
    (J:C(X,OrbitSurface Γ)) (hJ:Function.Injective J)
    (G:Set X) (F:ℝ×ℝ → X) (H:(ℝ×ℝ)≃ₜℍ) (t r:ℝ) (hr:0<r)
    (hp:∀v∈fullBox t r,OrbitSurface.projection Γ (H v)=J (F v))
    (hzero:∀v∈fullBox t r,F v∈G ↔ v.2=0)
    (labels:Bool → ConnectedComponents {p:X //p∉G})
    (hlabels:∀b:Bool,∀v∈sideBox t r b,∃h:F v∉G,
      ConnectedComponents.mk (⟨F v,h⟩:{p:X //p∉G})=labels b)
    (c:ConnectedComponents {p:X //p∉G}) (base w:ℍ)
    (hw:w∈frontier (connectedComponentIn
      (OrbitSurface.projection Γ ⁻¹' (J '' componentRegion G c)) base))
    (hwp:OrbitSurface.projection Γ w=J (F (t,0))) :
    ∃(b:Bool)(gamma:Γ),gamma • H (t,0)=w ∧ c=labels b ∧
      ∀v∈sideBox t r b,gamma • H v∈connectedComponentIn
        (OrbitSurface.projection Γ ⁻¹' (J '' componentRegion G c)) base:=by
  let U:=J '' componentRegion G c
  let W:=connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) base
  obtain ⟨gamma,hgamma⟩:=(OrbitSurface.projection_eq_iff Γ (H (t,0)) w).mp
    ((hp (t,0) (fullBox_center t r hr)).trans hwp.symm)
  let V:Set ℍ:=(Homeomorph.smul gamma) '' (H '' fullBox t r)
  have hV:IsOpen V:=(Homeomorph.smul gamma).isOpenMap _ (H.isOpenMap _ (fullBox_open t r))
  have hwV:w∈V:=⟨H (t,0),⟨(t,0),fullBox_center t r hr,rfl⟩,hgamma⟩
  obtain ⟨y,hyV,hyW⟩:=mem_closure_iff.mp hw.1 V hV hwV
  obtain ⟨z,⟨v,hv,hvz⟩,hzy⟩:=hyV
  have hgy:gamma • H v=y:=(congrArg (fun z:ℍ=>gamma • z) hvz).trans hzy
  have hvW:gamma • H v∈W:=hgy.symm ▸ hyW
  obtain ⟨p,hpc,hpeq⟩:=connectedComponentIn_subset (OrbitSurface.projection Γ ⁻¹' U) base hvW
  have hpF:p=F v:=hJ (hpeq.trans ((OrbitSurface.projection_smul Γ gamma _).trans (hp v hv)))
  have hvface:F v∈componentRegion G c:=hpF ▸ hpc
  have hvG:F v∉G:=by obtain ⟨q,_hq,hqF⟩:=hvface;exact hqF ▸ q.property
  have hvn:v.2≠0:=fun h=>hvG ((hzero v hv).mpr h)
  obtain ⟨b,hvb⟩:=nonzero_fullBox_side t r v hv hvn
  obtain ⟨hvnot,hvlabel⟩:=hlabels b v hvb
  have hcb:c=labels b:=componentRegion_disjoint G c (labels b) (F v)
    hvface ⟨⟨F v,hvnot⟩,hvlabel,rfl⟩
  have hside:∀z∈sideBox t r b,F z∈componentRegion G c:=by
    intro z hz
    rw [hcb]
    obtain ⟨hzG,hzc⟩:=hlabels b z hz
    exact ⟨⟨F z,hzG⟩,hzc,rfl⟩
  have hpre:IsPreconnected ((fun z:ℝ×ℝ=>gamma • H z) '' sideBox t r b):=
    (sideBox_preconnected t r b).image _
      ((Homeomorph.smul gamma).continuous.comp H.continuous).continuousOn
  have hsub:((fun z:ℝ×ℝ=>gamma • H z) '' sideBox t r b) ⊆ OrbitSurface.projection Γ ⁻¹' U:=by
    rintro q ⟨z,hz,rfl⟩
    refine ⟨F z,hside z hz,?_⟩
    exact ((OrbitSurface.projection_smul Γ gamma _).trans (hp z (sideBox_subset_full t r b hz))).symm
  have hwhole:=hpre.subset_connectedComponentIn (show gamma • H v∈
    ((fun z:ℝ×ℝ=>gamma • H z) '' sideBox t r b) from ⟨v,hvb,rfl⟩) hsub
  rw [←connectedComponentIn_eq hvW] at hwhole
  exact ⟨b,gamma,hgamma,hcb,fun z hz=>hwhole ⟨z,hz,rfl⟩⟩

end WP.V5.Stage1.SheetFlags
