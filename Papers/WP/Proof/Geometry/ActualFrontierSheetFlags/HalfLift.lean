import Papers.WP.Proof.Geometry.ActualFrontierSheetFlags.Types

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SheetFlags
open WP.Geometry.HyperbolicModel WP.V5.Stage1.PhysicalSides

/-- The literal actual complement-component fibre. -/
def componentRegion {X:Type u} [TopologicalSpace X] (G:Set X)
    (c:ConnectedComponents {p:X //p∉G}) :Set X:=
  Subtype.val '' ((ConnectedComponents.mk : {p:X //p∉G} → ConnectedComponents {p:X //p∉G}) ⁻¹' {c})

theorem componentRegion_disjoint {X:Type u} [TopologicalSpace X] (G:Set X)
    (c d:ConnectedComponents {p:X //p∉G}) (p:X)
    (hc:p∈componentRegion G c) (hd:p∈componentRegion G d):c=d:=by
  obtain ⟨q,hq,hqp⟩:=hc
  obtain ⟨r,hr,hrp⟩:=hd
  have hqr:q=r:=Subtype.ext (hqp.trans hrp.symm)
  exact hq.symm.trans ((congrArg ConnectedComponents.mk hqr).trans hr)

/-- An actual deck-translated physical half-box and the actual face
section are the SAME lift if they meet once. No metric or boundary
extension is an assumption; this is genuine covering uniqueness on the
connected ORIGINAL physical side. -/
theorem half_box_lift_eq_section
    (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {X:Type u} [TopologicalSpace X] (J:C(X,OrbitSurface Γ)) (hJ:Function.Injective J)
    (G:Set X) (c:ConnectedComponents {p:X //p∉G})
    (F:ℝ×ℝ → X) (H:(ℝ×ℝ)≃ₜℍ) (t r:ℝ) (b:Bool)
    (hF:ContinuousOn F (sideBox t r b))
    (hc:∀v∈sideBox t r b,F v∈componentRegion G c)
    (hp:∀v∈sideBox t r b,OrbitSurface.projection Γ (H v)=J (F v))
    (L:C(componentRegion G c,ℍ))
    (hL:∀p,OrbitSurface.projection Γ (L p)=J p.val)
    (gamma:Γ) (v0:ℝ×ℝ) (hv0:v0∈sideBox t r b)
    (hvL:gamma • H v0∈range L) :
    ∀v:sideBox t r b,gamma • H v.val=L ⟨F v.val,hc v.val v.property⟩:=by
  let _ :PreconnectedSpace (sideBox t r b):=
    isPreconnected_iff_preconnectedSpace.mp (sideBox_preconnected t r b)
  let f:C(sideBox t r b,ℍ):=⟨fun v=>gamma • H v.val,
    (Homeomorph.smul gamma).continuous.comp (H.continuous.comp continuous_subtype_val)⟩
  let a:C(sideBox t r b,componentRegion G c):=⟨fun v=>⟨F v.val,hc v.val v.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp hF).subtype_mk _⟩
  let g:C(sideBox t r b,ℍ):=L.comp a
  have he:OrbitSurface.projection Γ ∘ f=OrbitSurface.projection Γ ∘ g:=by
    funext v
    exact (OrbitSurface.projection_smul Γ gamma _).trans ((hp v.val v.property).trans (hL (a v)).symm)
  obtain ⟨p,hp0⟩:=hvL
  have hpF:p.val=F v0:=hJ ((hL p).symm.trans
    ((congrArg (OrbitSurface.projection Γ) hp0).trans
      ((OrbitSurface.projection_smul Γ gamma _).trans (hp v0 hv0))))
  have hpA:p=a ⟨v0,hv0⟩:=Subtype.ext hpF
  have hfg:f ⟨v0,hv0⟩=g ⟨v0,hv0⟩:=hp0.symm.trans (congrArg L hpA)
  have hEq:=(Loops.projection_isQuotientCoveringMap Γ).isCoveringMap.eq_of_comp_eq
    f.continuous g.continuous he ⟨v0,hv0⟩ hfg
  exact fun v=>congrFun hEq v

end WP.V5.Stage1.SheetFlags
