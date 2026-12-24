import Papers.WP.Proof.Local.FullSupportStabilizer.CoreContainment

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.FullSupportStabilizer
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.ClusterHulls WP.V5.Stage1

/-- Paper-useful literal full-support criterion: a genuine native lifted
graph component fills the SAME nonannular core exactly when its actual
setwise stabilizer is the WHOLE deck group. All statements refer to actual
components/actions, not individual conjugacy or an assigned carrier field. -/
theorem native_hull_eq_core_iff_full_stabilizer (Gamma : SurfaceGroup)
    (l : SL2Lift (Deck Gamma)) (F : Finset (Classes.Primitive l.group))
    (x : ℍ) (hx : x ∈ upstairsCut l.group F)
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty) :
    closedGeodesicHull (connectedComponentIn (upstairsCut l.group F) x) =
        CoreCover.coreDomain Gamma.val.group ↔
      ∀ g : l.group, (fun z : ℍ => g • z) '' connectedComponentIn (upstairsCut l.group F) x =
        connectedComponentIn (upstairsCut l.group F) x := by
  let := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := CoherentLift.lift_free (Deck Gamma) l
  let := CoherentLift.lift_discrete (Deck Gamma) l
  let C := connectedComponentIn (upstairsCut l.group F) x
  constructor
  · intro hFull g
    by_contra hNot
    have hNe : C ≠ connectedComponentIn (upstairsCut l.group F) (g • x) := by
      intro hSame
      exact hNot ((nativeComponent_image l.group F x hx g).trans hSame.symm)
    have hDisj := HullComponents.distinct_component_hull_interiors_disjoint
      l.group F x (g • x) hNe
    have hOther : closedGeodesicHull (connectedComponentIn (upstairsCut l.group F) (g • x)) =
        CoreCover.coreDomain Gamma.val.group := by
      rw [← nativeComponent_image l.group F x hx g]
      let e : ℍ ≃ᵢ ℍ := IsometryEquiv.constSMul (g : SL(2,ℝ))
      change closedGeodesicHull (e '' C) = _
      rw [hull_image e C]
      change (fun z : ℍ => g • z) '' closedGeodesicHull C = _
      rw [hFull,nativeCore_image Gamma l g]
    rw [hFull,hOther] at hDisj
    exact hInt.ne_empty (disjoint_self.mp hDisj)
  · intro hStab
    apply Subset.antisymm (nativeComponent_hull_subset_core Gamma l F x)
    have hCnonempty : C.Nonempty := ⟨x,mem_connectedComponentIn hx⟩
    have hcClosed : IsClosed (closedGeodesicHull C) := isClosed_sInter (fun K hK => hK.1)
    have hcConvex : geodesicallyConvex (closedGeodesicHull C) := by
      intro a ha s t hs ht r hr
      rw [closedGeodesicHull,mem_sInter]
      intro K hK
      exact hK.2.1 a ha s t ((mem_sInter.mp hs) K hK) ((mem_sInter.mp ht) K hK) r hr
    apply CoreCover.coreDomain_subset_invariant_convex Gamma.val.group
      (closedGeodesicHull C) hcClosed hcConvex
      (hCnonempty.mono (CoreCover.hull_contains C))
    intro b z hz
    let g := l.equivalence.symm b
    let e : ℍ ≃ᵢ ℍ := IsometryEquiv.constSMul (g : SL(2,ℝ))
    have hHull : (fun w : ℍ => g • w) '' closedGeodesicHull C = closedGeodesicHull C := by
      change e '' closedGeodesicHull C = _
      rw [← hull_image e C]
      exact congrArg closedGeodesicHull (hStab g)
    have hz' : g • z ∈ closedGeodesicHull C := hHull.subset ⟨z,hz,rfl⟩
    have hb : (l.equivalence g : PSL2) = (b : PSL2) :=
      congrArg Subtype.val (l.equivalence.apply_symm_apply b)
    change (b : PSL2) • z ∈ closedGeodesicHull C
    rw [← hb,CoherentLift.lift_action (Deck Gamma) l g]
    exact hz'

/-- The same criterion as equality of the literal setwise stabilizer subgroup,
not a newly supplied full-support/stabilizer field. -/
theorem native_hull_eq_core_iff_stabilizer_eq_top (Gamma : SurfaceGroup)
    (l : SL2Lift (Deck Gamma)) (F : Finset (Classes.Primitive l.group))
    (x : ℍ) (hx : x ∈ upstairsCut l.group F)
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty) :
    closedGeodesicHull (connectedComponentIn (upstairsCut l.group F) x) =
        CoreCover.coreDomain Gamma.val.group ↔
      MulAction.stabilizer l.group (connectedComponentIn (upstairsCut l.group F) x) = ⊤ := by
  rw [native_hull_eq_core_iff_full_stabilizer Gamma l F x hx hInt,Subgroup.eq_top_iff']
  rfl

end WP.V5.Local.FullSupportStabilizer
