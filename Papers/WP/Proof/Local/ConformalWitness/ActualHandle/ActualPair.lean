import Papers.WP.Proof.External.CompactOrientedSubsurfaceClassification
import Papers.WP.Proof.Local.ConformalWitness.ActualHandle.SpineEuler
import Papers.WP.Proof.Local.ConformalWitness.OneBoundaryAtlas.ActualAtlas
import Papers.WP.Proof.Local.ConformalWitness.Neighborhoods.NativeLift
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The ONE approved generic ordinary classifier is consumed only AFTER
constructing the SAME actual compact connected D's half-atlas/boundary.
OWN actual Euler and boundary circle then force genus1 on that homeomorphism. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ActualHandle

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Local.ConformalWitness.Neighborhoods WP.V5.Local.ConformalWitness.OneBoundaryAtlas
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1 WP.V5.Stage1.NeighborhoodTransport WP.Topology

/-- A SAME-region genuine PairModel, full boundary circle and actual Euler
minus1 force its parameters. No genus is introduced by numerical definition. -/
theorem pair_parameters_one {X : Type} [MetricSpace X] (N : EmbeddedNetwork.{0,0} X)
    (D : NeighborhoodData N) (hcard : Nat.card (D.rotation.BoundaryCycle N) = 1)
    (hEuler : StandardOrientable.singularEuler D.region = -1) {g b : ℕ}
    (E : StandardOrientable.PairModel D.region {p | p.val ∈ frontier D.region} g b) :
    g = 1 ∧ b = 1 := by
  have hc : Nat.card (ConnectedComponents (AddCircle (1 : ℝ))) = 1 := by
    exact Nat.card_unique
  have hf := Nat.card_congr (StandardOrientable.componentsEquiv
    (boundaryCircleHomeomorph N D hcard))
  have hb : b = 1 := E.boundary_components_card.symm.trans (hf.symm.trans hc)
  have he := E.singular_euler
  rw [hEuler, hb] at he
  exact ⟨by omega, hb⟩

/-- Every SAME actual one-vertex/two-edge collared neighborhood produced by
the original alternating screen has a genuine genus1/boundary1 PairModel.
All manifold/connectedness/Euler/boundary inputs are internally proved. -/
theorem actual_rose_pairModel (Gamma : SurfaceGroup) (a : Fin 2 → PSL2) :
    letI := nativeMetric Gamma
    ∀ (N : EmbeddedNetwork.{0,0} (OrbitSurface Gamma))
      (_hN : N.support = ⋃ i : Fin 2, range (projectedSegment Gamma (a i)))
      (D : NeighborhoodData N) (_hv : N.vertices = {root Gamma})
      (_he : Nat.card N.Edge = 2) (_hcard : Nat.card (D.rotation.BoundaryCycle N) = 1)
      (_hC : StrongTrace.SpineCollars D),
      Nonempty (StandardOrientable.PairModel D.region {p | p.val ∈ frontier D.region} 1 1) := by
  let := nativeMetric Gamma
  intro N hN D hv he hcard hC
  let := actualRegion_pathConnected Gamma a N hN D
  let l : SL2Lift (Deck Gamma) := CoherentLift.classicalLift (Deck Gamma) Gamma.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Gamma) l
  let : IsCancelSMul l.group ℍ := CoherentLift.classicalLift_free (Deck Gamma) Gamma.property.2
  let e := nativeLiftIsometry Gamma l
  let M := mapNetwork e.symm N
  let D0 := mapNeighborhood e.symm N D
  let phi := imageHomeomorph e.symm D.region
  let : PathConnectedSpace D0.region := phi.pathConnectedSpace
  have hcard0 : Nat.card (D0.rotation.BoundaryCycle M) = 1 := hcard
  have hC0 : StrongTrace.SpineCollars D0 := StrongTrace.map_spineCollars e.symm N D hC
  let C0 := actualRegionChartedSpace M D0 hcard0 hC0
  let := C0
  have hM0 := actualRegionIsManifoldZero M D0 hcard0 hC0
  have hB0 := actualRegion_boundary M D0 hcard0 hC0
  obtain ⟨g, b, ⟨E0⟩⟩ :=
    OrdinaryCompactClassification.compact_subsurface_classification l.group D0.region D0.compact hM0
  have hF (p : D.region) : (phi p).val ∈ frontier D0.region ↔ p.val ∈ frontier D.region := by
    change e.symm p.val ∈ frontier (e.symm '' D.region) ↔ p.val ∈ frontier D.region
    rw [← isometry_image_frontier]
    exact e.symm.injective.mem_set_image
  let E : StandardOrientable.PairModel D.region {p | p.val ∈ frontier D.region} g b :=
    { homeomorph := phi.trans E0.homeomorph
      mem_boundary_iff p := by
        have hh := E0.mem_boundary_iff (phi p)
        have hBp := congrArg (fun S : Set D0.region => phi p ∈ S) hB0
        exact (hF p).symm.trans ((Iff.of_eq hBp).symm.trans hh) }
  have hEuler := rose_region_singularEuler N D (root Gamma) hv he
  obtain ⟨hg, hb⟩ := pair_parameters_one N D hcard hEuler E
  subst g
  subst b
  exact ⟨E⟩

end WP.V5.Local.ConformalWitness.ActualHandle
