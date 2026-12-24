import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.ComponentClosure
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentGroup
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveAxis

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CylinderArea
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.V5.Stage1.CyclicMetric
open WP.External.HyperbolicPacking

/-- A WHOLE translated primitive axis lying over U and meeting the actual
component belongs wholly to that same component, with no open-U premise. -/
theorem translated_axis_range_subset_component
    (Gamma:Subgroup SL(2,ℝ)) (U:Set (OrbitSurface Gamma)) (x:ℍ)
    (u:PrimitiveAxis (DeckGroup Gamma) univ) (a:Gamma)
    (hU:∀t:ℝ,OrbitSurface.projection Gamma (u.axis t)∈U)
    (t:ℝ) (ht:a • u.axis t∈connectedComponentIn (OrbitSurface.projection Gamma ⁻¹' U) x):
    range (fun r:ℝ=>a • u.axis r)⊆connectedComponentIn (OrbitSurface.projection Gamma ⁻¹' U) x:=by
  have hp:IsPreconnected (range (fun r:ℝ=>a • u.axis r)):=
    isPreconnected_range ((isometry_smul ℍ (a:SL(2,ℝ))).continuous.comp u.isometry.continuous)
  have hs:range (fun r:ℝ=>a • u.axis r)⊆OrbitSurface.projection Gamma ⁻¹' U:=by
    rintro p ⟨r,rfl⟩
    change OrbitSurface.projection Gamma (a • u.axis r)∈U
    rw [OrbitSurface.projection_smul]
    exact hU r
  have h:=hp.subset_connectedComponentIn (mem_range_self t) hs
  rwa [←connectedComponentIn_eq ht] at h

/-- The translated original primitive has its original positive period. -/
theorem translated_axis_deck_translates
    (Gamma:Subgroup SL(2,ℝ)) [IsCancelSMul Gamma ℍ]
    (u:PrimitiveAxis (DeckGroup Gamma) univ) (a:Gamma) (r:ℝ):
    (a*(deckEquiv Gamma).symm u.deck*a⁻¹:Gamma) • (a • u.axis r)=a • u.axis (r+u.period):=by
  have hd:((deckEquiv Gamma).symm u.deck) • u.axis r=u.axis (r+u.period):=by
    have h:=u.translates r
    rw [show u.deck=deckEquiv Gamma ((deckEquiv Gamma).symm u.deck) from
      ((deckEquiv Gamma).apply_symm_apply u.deck).symm,deckEquiv_apply] at h
    exact h
  simp only [mul_smul,inv_smul_smul,hd]

/-- Its ACTUAL conjugated primitive deck period belongs to the computed
component group. This is a derived return criterion, not a root-closure
or period-membership assumption. -/
theorem translated_axis_deck_mem_componentGroup
    (Gamma:Subgroup SL(2,ℝ)) [IsCancelSMul Gamma ℍ] (U:Set (OrbitSurface Gamma)) (x:ℍ)
    (u:PrimitiveAxis (DeckGroup Gamma) univ) (a:Gamma)
    (hU:∀t:ℝ,OrbitSurface.projection Gamma (u.axis t)∈U)
    (t:ℝ) (ht:a • u.axis t∈connectedComponentIn (OrbitSurface.projection Gamma ⁻¹' U) x):
    ((a*(deckEquiv Gamma).symm u.deck*a⁻¹:Gamma):SL(2,ℝ))∈componentGroup Gamma U x:=by
  let delta:Gamma:=(deckEquiv Gamma).symm u.deck
  let e:Gamma:=a*delta*a⁻¹
  have htrans (r:ℝ):e • (a • u.axis r)=a • u.axis (r+u.period):=by
    have hd:delta • u.axis r=u.axis (r+u.period):=by
      have h:=u.translates r
      rw [show u.deck=deckEquiv Gamma delta from ((deckEquiv Gamma).apply_symm_apply u.deck).symm,
        deckEquiv_apply] at h
      exact h
    simp only [e,mul_smul,inv_smul_smul,hd]
  have hline:=translated_axis_range_subset_component Gamma U x u a hU t ht
  have he:e∈MulAction.stabilizer Gamma
      (connectedComponentIn (OrbitSurface.projection Gamma ⁻¹' U) x):=
    mem_component_stabilizer_of_point Gamma U x e (a • u.axis t) ht
      (by rw [htrans];exact hline (mem_range_self _))
  exact Subgroup.mem_map.mpr ⟨e,he,rfl⟩

end WP.V5.Stage1.CylinderArea
