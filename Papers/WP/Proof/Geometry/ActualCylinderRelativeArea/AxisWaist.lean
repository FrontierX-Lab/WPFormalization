import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.AxisMember
import Papers.WP.Proof.Geometry.ActualCylinderCompact.Generator
import Papers.WP.Proof.Geometry.ActualNativeCuffFlux.AxisWaist
import Papers.WP.Proof.Geometry.PowerAxisRange

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CylinderArea
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.V5.Stage1.CyclicMetric
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CylinderCompact WP.V5.Stage1.CuffFlux

/-- An original primitive cuff lift in the ACTUAL region component has
its conjugated positive period inside the computed cyclic subgroup. Exact
nonzero-power axis uniqueness therefore puts that SAME lift on the actual
normalized waist, rather than merely on some native cuff after projection. -/
theorem translated_axis_in_cyclic_component_normalized_waist
    (Gamma:Subgroup SL(2,ℝ)) [IsCancelSMul Gamma ℍ]
    (U:Set (OrbitSurface Gamma)) (x:ℍ)
    (u:PrimitiveAxis (DeckGroup Gamma) univ) (a:Gamma)
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|)
    (hgroup:componentGroup Gamma U x=Subgroup.zpowers g)
    (hU:∀r:ℝ,OrbitSurface.projection Gamma (u.axis r)∈U)
    (t:ℝ) (ht:a • u.axis t∈connectedComponentIn (OrbitSurface.projection Gamma ⁻¹' U) x):
    (normalizedPoint g hg (a • u.axis t)).re=0:=by
  let e:SL(2,ℝ):=((a*(deckEquiv Gamma).symm u.deck*a⁻¹:Gamma):SL(2,ℝ))
  let line:ℝ → ℍ:=fun r=>a • u.axis r
  have ha:Isometry line:=(isometry_smul ℍ (a:SL(2,ℝ))).comp u.isometry
  have hetrans:∀r:ℝ,e • line r=line (r+u.period):=fun r=>translated_axis_deck_translates Gamma u a r
  have he:2 < |Matrix.trace e.val|:=AxisClassification.hyperbolic_of_positive_axis e line ha u.period u.period_pos hetrans
  have hm:e∈Subgroup.zpowers g:=by
    rw [←hgroup]
    exact translated_axis_deck_mem_componentGroup Gamma U x u a hU t ht
  obtain ⟨n,hn⟩:=Subgroup.mem_zpowers_iff.mp hm
  have haxes:range (hyperbolicAxis e he)=range (hyperbolicAxis g hg):=
    WP.Geometry.HyperbolicCollar.range_hyperbolicAxis_eq_of_zpow e g he hg n hn.symm
  have hline:range line=range (hyperbolicAxis e he):=range_axis_eq e he line ha u.period u.period_pos hetrans
  have hw:line t∈range (hyperbolicAxis g hg):=haxes ▸ hline ▸ mem_range_self t
  obtain ⟨r,hr⟩:=hw
  have hh:=congrArg Prod.fst (coordinates_actual_hyperbolicAxis g hg r)
  change (normalizedPoint g hg (hyperbolicAxis g hg r)).re/
    (normalizedPoint g hg (hyperbolicAxis g hg r)).im=0 at hh
  have hzero:(normalizedPoint g hg (hyperbolicAxis g hg r)).re=0:=
    (div_eq_zero_iff.mp hh).resolve_right (normalizedPoint g hg (hyperbolicAxis g hg r)).im_ne_zero
  change (normalizedPoint g hg (line t)).re=0
  rwa [←hr]

end WP.V5.Stage1.CylinderArea
