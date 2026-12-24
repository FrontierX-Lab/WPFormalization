import Papers.WP.Proof.Local.FullSupportStabilizer.ComponentMove
import Papers.WP.Proof.Local.CoreMarking.CoreInvariance
import Papers.WP.Proof.Geometry.CoherentSL.Lift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FullSupportStabilizer
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.External.HyperbolicPacking
open WP.External.ShortSupportingPieceGeometry WP.V5.Stage1

/-- Every actual native primitive axis belongs to the literal SAME-group
PSL convex core. No finite-area assertion about the complete cover. -/
theorem nativeAxis_range_subset_core (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (c : Classes.Primitive l.group) :
    range (Classes.representative l.group c).axis ⊆ CoreCover.coreDomain Gamma.val.group := by
  let := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := CoherentLift.lift_free (Deck Gamma) l
  let u := Classes.representative l.group c
  let q := (deckEquiv l.group).symm u.deck
  have ht (t : ℝ) : (l.equivalence q : PSL2) • u.axis t = u.axis (t+u.period) := by
    rw [CoherentLift.lift_action (Deck Gamma) l q]
    have he := u.translates t
    rw [show u.deck = deckEquiv l.group q from ((deckEquiv l.group).apply_symm_apply u.deck).symm,
      deckEquiv_apply] at he
    exact he
  have ha : IsAxial (l.equivalence q : PSL2) := ⟨u.axis,u.isometry,u.period,u.period_pos,ht⟩
  have hcore := CoreCover.axisSet_subset_core Gamma.val.group
    (l.equivalence q) (l.equivalence q).property ha
  rw [axisSet_eq_range _ u.axis u.isometry u.period u.period_pos ht] at hcore
  exact hcore

theorem native_smul_core (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (g : l.group) (z : ℍ) (hz : z ∈ CoreCover.coreDomain Gamma.val.group) :
    g • z ∈ CoreCover.coreDomain Gamma.val.group := by
  change (g : SL(2,ℝ)) • z ∈ CoreCover.coreDomain Gamma.val.group
  rw [← CoherentLift.lift_action (Deck Gamma) l g]
  exact (CoreMarking.coreDomain_smul Gamma (l.equivalence g)).subset ⟨z,hz,rfl⟩

theorem nativeCore_image (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) (g : l.group) :
    (fun z : ℍ => g • z) '' CoreCover.coreDomain Gamma.val.group = CoreCover.coreDomain Gamma.val.group := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact native_smul_core Gamma l g w hw
  · intro hz
    exact ⟨g⁻¹ • z,native_smul_core Gamma l g⁻¹ z hz,smul_inv_smul g z⟩

/-- The whole actual finite lifted graph, including every deck translate,
lies in the SAME actual core. No simplicity or disjointness is imposed. -/
theorem nativeGraph_subset_core (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (F : Finset (Classes.Primitive l.group)) :
    upstairsCut l.group F ⊆ CoreCover.coreDomain Gamma.val.group := by
  rw [upstairsCut_eq_union]
  intro z hz
  obtain ⟨L,hz⟩ := mem_iUnion.mp hz
  obtain ⟨hLF,hzL⟩ := mem_iUnion.mp hz
  obtain ⟨c,_hc,g,rfl⟩ := hLF
  obtain ⟨t,rfl⟩ := (mem_axisLift l.group c g z).mp hzL
  exact native_smul_core Gamma l g _
    (nativeAxis_range_subset_core Gamma l c (mem_range_self t))

theorem nativeComponent_hull_subset_core (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (F : Finset (Classes.Primitive l.group)) (x : ℍ) :
    closedGeodesicHull (connectedComponentIn (upstairsCut l.group F) x) ⊆
      CoreCover.coreDomain Gamma.val.group :=
  CoreCover.hull_minimal _ _ (CoreCover.coreDomain_closed Gamma.val.group)
    (CoreCover.coreDomain_convex Gamma.val.group)
    ((connectedComponentIn_subset _ _).trans (nativeGraph_subset_core Gamma l F))

end WP.V5.Local.FullSupportStabilizer
