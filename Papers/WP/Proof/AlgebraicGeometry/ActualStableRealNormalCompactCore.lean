import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTrapped
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceMarkedCuffAtlas
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedCuffHalfplanes
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.AxialCoreMeet
import Papers.WP.Proof.Local.CoreEndsDictionary.Parabolic

/-! Compact lifts of the actual core for a marked representation with positive labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))

theorem core_compact (hL : ∀ i, 0 < L i) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z ∈ C, ∃ F : SL(2, ℝ),
      F • z ∈ K ∧ ∀ w ∈ C, F • w ∈ C := by
  let G := Deck Γ
  let l := classicalLift G (Γ).property.2
  let _ : DiscreteTopology G := (Γ).property.1
  let _ : IsCancelSMul G ℍ := native_free_of_torsionFree G (Γ).property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete G (Γ).property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free G (Γ).property.2
  have hFG := WP.V5.SignedWPPointGap.markedImage_fg_of_reference P L ρ
    (WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated R.val
      R.property.2)
  have hNC := WP.V5.SignedWPPointGap.markedImage_noncyclic_of_reference P L ρ
    (deck_not_isCyclic_of_finite_area R.val R.property.2)
  have ht : IsCompact (imageDomain l.group C \ parabolicThinPart l.group (1 / 8)) := by
    obtain ⟨z, r, _, hK, _, hReg, hPath, _, hCharts⟩ :=
      original_compact_regular_subsurface G l hFG hNC
    let K := closedBall (OrbitSurface.projection l.group z) r
    have hCuffs := actual_compact_regular_frontier_has_simple_cuffs K hK hCharts
    exact original_core_compact_truncation_of_regular_boundary_cuffs G l hNC
      K hK hReg hPath hCharts hCuffs
  let T := imageDomain l.group C \ parabolicThinPart l.group (1 / 8)
  let K := dirichletLift l.group UpperHalfPlane.I T
  refine ⟨K, isCompact_dirichletLift _ _ _ ht, fun z hz => ?_⟩
  have hm : OrbitSurface.projection l.group z ∈ T := by
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro ⟨w, _, a, ha, ha', _⟩
    have hp := (lift_parabolic_iff Γ l a ha).mpr ha'
    obtain ⟨b, hb⟩ := (show (l.equivalence a : PSL2) ∈ ρ.val.hom.range from
      (l.equivalence a).property)
    rw [← hb] at hp
    obtain ⟨i, _, _, hi, _⟩ := (ρ.property.cusps b).mp hp
    exact (hL i).ne' hi
  have he := projection_image_dirichletLift l.group UpperHalfPlane.I T
  obtain ⟨w, hw, hw'⟩ := (show OrbitSurface.projection l.group z ∈
    OrbitSurface.projection l.group '' K from he.symm ▸ hm)
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff l.group z w).mp hw'.symm
  refine ⟨a, ha.symm ▸ hw, fun u hu => ?_⟩
  change ((a : SL(2, ℝ)) : PSL2) • u ∈ C
  rw [l.projects]
  exact WP.V5.Stage1.CarrierHull.hull_map_mem (axialUnion G)
    (fun z => (l.equivalence a : PSL2) • z) (isometry_smul ℍ _) (axialUnion_invariant G _) hu

end WP.Geometry.HyperbolicGaps.Normal
