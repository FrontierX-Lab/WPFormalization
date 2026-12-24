import Papers.WP.Proof.Local.GenuineCutModuli.OriginalIdealTrinionReference
import Papers.WP.Proof.Local.BorderedSource.OrientedCofiniteQuotientLift
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGenus
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CofiniteAmbient
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelInfiniteArea

/-! The literal ideal trinion supplies the actual complete reference
pants used by the geometry-first finite WP charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.BorderedSource

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.CoreCover WP.V5.Local.MarkedReference WP.V5.BoundaryRelabelProposal
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.NativeQuotient WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.NativePantsCatalogue
open WP.Geometry.HyperbolicModel ConvexDomain WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

/-- A finite-area lifted quotient of a noncyclic group leaves no actual
funnel exterior in its closed convex core. -/
private theorem actual_finite_lift_core_eq_univ (G : Subgroup PSL2)
    [DiscreteTopology G] [IsCancelSMul G ℍ] (l : SL2Lift G)
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hCyc : ¬ IsCyclic G) (hArea : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) :
    coreDomain G = univ := by
  let C := coreDomain G
  obtain ⟨⟨o,ho⟩,hGeo,_,hBoundary⟩ :=
    WP.V5.Stage1.FGCore.original_core_geometry_of_cofinite_ambient G l hCyc hArea
  have hI := WP.V5.Stage1.FGCore.core_invariant G l
  have hB : IsCompact (boundary l.group C) :=
    WP.V5.Stage1.CompactCoreBoundary.boundary_compact_of_projected_frontier l.group C
      hI (coreDomain_closed G) hBoundary
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  have h := WP.V5.Local.ConformalWitness.AnchoredHull.actual_core_exterior_component_area_eq_top
    l.group C hI (coreDomain_closed G) (coreDomain_convex G) hGeo hB o ho x hx
  have hLe : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
      (connectedComponentIn (imageDomain l.group C)ᶜ
        (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group x)) ≤
      WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ := measure_mono (subset_univ _)
  rw [h] at hLe
  exact hArea (top_le_iff.mp hLe)

/-- With no cutting curves in type (0,3), the actual connected quotient
is the one original component of the reference pants. -/
private theorem exists_reference_pants03_of_actual_homeomorphism
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) [ConnectedSpace (OrbitSurface R.val)]
    (hTop : OrbitSurface R.val ≃ₜ PantsInterior) : Nonempty (ReferencePants R P 0) := by
  have hEmpty (i : Fin (pantsDimension 0 3)) : False := by
    have hi := i.isLt
    norm_num [pantsDimension] at hi
  let a : Fin (pantsDimension 0 3) → PSLAxis R.val := fun i => (hEmpty i).elim
  have hU : surfaceCutComplement a = univ := by
    apply eq_univ_of_forall
    intro x i
    exact (hEmpty i).elim
  let e : SurfaceCutPoint a ≃ₜ OrbitSurface R.val :=
    (Homeomorph.setCongr hU).trans (Homeomorph.Set.univ _)
  let _ : ConnectedSpace (SurfaceCutPoint a) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  let _ : Unique (SurfaceCutComponent a) :=
    ⟨⟨ConnectedComponents.mk (e.symm (root R.val))⟩,fun _ => Subsingleton.elim _ _⟩
  have hOne : 2 * 0 + 3 - 2 = 1 := by decide
  let E : SurfaceCutComponent a ≃ Fin (2 * 0 + 3 - 2) :=
    (Equiv.ofUnique _ (Fin 1)).trans (finCongr hOne.symm)
  refine ⟨{
    stable := by decide
    axis := a
    simple := fun i => (hEmpty i).elim
    disjoint := fun i => (hEmpty i).elim
    componentCount := E
    componentTopology := ?_
    sides := fun i => (hEmpty i).elim
    presentation := fun i => (hEmpty i).elim }⟩
  intro c
  have hC : {q : SurfaceCutPoint a | ConnectedComponents.mk q = c} = univ :=
    eq_univ_of_forall fun _ => Subsingleton.elim _ _
  exact ⟨(Homeomorph.setCongr hC).trans ((Homeomorph.Set.univ _).trans (e.trans hTop))⟩

set_option maxHeartbeats 1600000 in
-- The exact cusp, PSL, and core identifications reduce dependent quotient data.
/-- The genuine ideal reflection double supplies a complete cofinite
reference with the actual three cusp labels and its original pants type. -/
theorem exists_actual_ideal_trinion_reference_pants :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3), Nonempty (ReferencePants R P 0) := by
  have hF : WP.Geometry.HyperbolicModel.OrbitSurface.area idealTrinionDeck univ ≠ ⊤ := by
    rw [idealTrinionDeck_area]
    exact ENNReal.ofReal_ne_top
  obtain ⟨f,β,hβ,_⟩ := idealTrinion_marked_cusp_catalogue hF
  let T := effectiveReflectionPantsSurface idealTrinionDeck f
  let l : SL2Lift (Deck T) := effectiveReflectionDeck_lift idealTrinionDeck
  let _ : DiscreteTopology l.group := idealTrinionDeck_discrete
  let _ : IsCancelSMul l.group ℍ := idealTrinionDeck_free
  have ha : area T univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [← original_lift_area_univ T l]
    exact idealTrinionDeck_area
  let R : CofiniteSurfaceGroup := ⟨T,by
    unfold IsCofinite
    rw [ha]
    exact ⟨by positivity,ENNReal.ofReal_ne_top⟩⟩
  choose b hb hClass using hβ
  obtain ⟨P,_⟩ := exists_peripheralSystem_of_cusp_representatives T l 3 β b
    (fun i => (hClass i).symm)
  let G := effectiveReflectionDeck idealTrinionDeck
  let _ : DiscreteTopology G := effectiveReflectionDeck_discrete idealTrinionDeck
  let _ : IsCancelSMul G ℍ := effectiveReflectionDeck_free idealTrinionDeck
  have hCyc : ¬ IsCyclic G := fun h => hF
    (WP.V5.Stage1.CyclicMetric.area_univ_top_of_cyclic l.group (l.equivalence.isCyclic.mpr h))
  have hCore : coreDomain G = univ := actual_finite_lift_core_eq_univ G l hCyc hF
  have hBound : boundary idealTrinionDeck (coreDomain (effectiveReflectionDeck idealTrinionDeck)) = ∅ := by
    rw [hCore]
    simp [boundary,imageDomain_univ]
  have hc : Nat.card (ParabolicCuspClass idealTrinionDeck) +
      Nat.card (ConnectedComponents
        (boundary idealTrinionDeck (coreDomain (effectiveReflectionDeck idealTrinionDeck)))) = 3 := by
    have hCard := (Nat.card_congr β).symm.trans (Nat.card_fin 3)
    rw [hBound,hCard]
    refine (congrArg (fun k : ℕ => 3 + k) (@Nat.card_of_isEmpty _ ⟨?_⟩)).trans (add_zero 3)
    intro c
    obtain ⟨p,_⟩ := ConnectedComponents.surjective_coe c
    exact p.property
  obtain ⟨hNative⟩ := effectiveReflectionDeck_complete_pants_topology idealTrinionDeck f hc
  let e : WP.Geometry.HyperbolicModel.OrbitSurface idealTrinionDeck ≃ₜ OrbitSurface R.val :=
    liftHomeomorph T l
  let _ : ConnectedSpace ℍ := horizontalCoordinates.symm.surjective.connectedSpace
    horizontalCoordinates.symm.continuous
  let _ : ConnectedSpace (WP.Geometry.HyperbolicModel.OrbitSurface idealTrinionDeck) :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective idealTrinionDeck).connectedSpace
      (WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection idealTrinionDeck)
  let _ : ConnectedSpace (OrbitSurface R.val) := e.surjective.connectedSpace e.continuous
  exact ⟨R,P,exists_reference_pants03_of_actual_homeomorphism R P (e.symm.trans hNative)⟩

end WP.V5.Local.BorderedSource
