import Papers.WP.Proof.Local.RecordSheet.Components

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.RecordSheet
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F : Finset (Classes.Primitive l.group)) (z : ℍ)

/-- Every actual lift of the SAME source image selects a genuine original
SL deck translate of the preassigned native cut component. -/
theorem actual_image_component_is_deck_translate (y : ℍ)
    (hy : B.surface.project y∈sourceImage B hc l F z) :
    ∃d : l.group,(fun x : ℍ=>d•x) '' cutComponent l.group F z=
      connectedComponentIn (B.surface.project ⁻¹' sourceImage B hc l F z) y :=by
  have hyp:=hy
  rw [sourceImage_eq B hc l F z] at hyp
  obtain ⟨w,hw,he⟩:=hyp
  have hpi : OrbitSurface.projection l.group w=OrbitSurface.projection l.group y:=by
    apply (sourceIsometry B.surface hc l).injective
    simpa only [CoherentLift.sourceIsometry_projection] using he
  obtain ⟨d,hd⟩:=(OrbitSurface.projection_eq_iff l.group w y).mp hpi
  refine ⟨d,?_⟩
  have hCz : cutComponent l.group F z=cutComponent l.group F w:=cutComponent_eq_of_mem l.group F z w hw
  have hIm : (fun x : ℍ=>d•x) '' cutComponent l.group F z=cutComponent l.group F y:=by
    rw [hCz,image_cutComponent l.group F d w (cutComponent_subset l.group F z hw),hd]
  rw [hIm]
  have hCy : cutComponent l.group F y⊆B.surface.project ⁻¹' sourceImage B hc l F z:=by
    intro x hx
    rw [←hIm] at hx
    obtain ⟨v,hv,rfl⟩:=hx
    change B.surface.project (d•v)∈sourceImage B hc l F z
    have hp : B.surface.project (d•v)=B.surface.project v:=by
      have he:=congrArg (CoherentLift.sourceIsometry B.surface hc l)
        (OrbitSurface.projection_smul l.group d v)
      simpa only [CoherentLift.sourceIsometry_projection] using he
    rw [hp,sourceImage_eq B hc l F z]
    exact ⟨v,hv,rfl⟩
  apply le_antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_cutComponent l.group F y (sourceImage_preimage_cutOpen B hc l F z hy)) hCy
  · exact connectedComponentIn_mono y (sourceImage_preimage_cutOpen B hc l F z)

/-- The SAME original SL deck element transports the complete CLOSED
native core domain to the selected physical support sheet. -/
theorem actual_image_closed_sheet_is_deck_translate (y : ℍ)
    (hy : B.surface.project y∈sourceImage B hc l F z) :
    ∃d : l.group,(fun x : ℍ=>d•x) '' pieceDomain l.group F z=
      closure (connectedComponentIn (B.surface.project ⁻¹' sourceImage B hc l F z) y) :=by
  obtain ⟨d,hd⟩:=actual_image_component_is_deck_translate B hc l F z y hy
  refine ⟨d,?_⟩
  change (fun x : ℍ=>d•x) '' closure (cutComponent l.group F z)=_
  exact ((IsometryEquiv.constSMul (d : SL(2,ℝ))).toHomeomorph.image_closure _).trans
    (congrArg closure hd)

/-- The genuine original deck transporter also identifies the actual
component stabilizer, with its full conjugation and no normalizer shortcut. -/
theorem actual_image_component_stabilizer (y : ℍ)
    (hy : B.surface.project y∈sourceImage B hc l F z) :
    ∃d : l.group,
      (fun x : ℍ=>d•x) '' cutComponent l.group F z=
        connectedComponentIn (B.surface.project ⁻¹' sourceImage B hc l F z) y ∧
      ∀a : l.group,
        a • connectedComponentIn (B.surface.project ⁻¹' sourceImage B hc l F z) y=
          connectedComponentIn (B.surface.project ⁻¹' sourceImage B hc l F z) y ↔
        d⁻¹*a*d∈pieceStabilizer l.group F z :=by
  obtain ⟨d,hd⟩:=actual_image_component_is_deck_translate B hc l F z y hy
  refine ⟨d,hd,?_⟩
  intro a
  rw [←hd]
  change a•(d•cutComponent l.group F z)=d•cutComponent l.group F z ↔
    (d⁻¹*a*d)•cutComponent l.group F z=cutComponent l.group F z
  constructor
  · intro ha
    calc
      _=d⁻¹•(a•(d•cutComponent l.group F z)):=by rw [mul_smul,mul_smul]
      _=d⁻¹•(d•cutComponent l.group F z):=congrArg (fun S : Set ℍ=>d⁻¹•S) ha
      _=_:=inv_smul_smul d _
  · intro ha
    have he:=congrArg (fun S : Set ℍ=>d•S) ha
    simpa only [smul_smul,←mul_assoc,mul_inv_cancel,one_mul] using he

end WP.V5.Stage1.RecordSheet
