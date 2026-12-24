import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningTerminalAxis
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceCuffTransport
import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferencePantsExtendSimpleCut
import Papers.WP.Proof.Local.DisjointCarriers.ActualStableReferencePants
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedFNFromRawTwists
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceMixedLengthSections
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceRawPhysicalTwists
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutHigherIntersection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualStraightenedMarkingWP

/-! A measured reference pants system adapted to the terminal waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.Brownian.BC.Geometry
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

/-- A based simple waist on a marked image can be included as the
first based cuff of an actual reference pants system. -/
theorem opening_reference_adapt_simple_axis {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P 0)
    (j : Fin (pantsDimension 0 n)) {Λ : SurfaceGroup} (ρ : MarkedRepresentation P)
    (E : Deck R.val ≃* Deck Λ) (hE : ∀ d, ρ.val.hom d = (E d : PSL2))
    (a : PSLAxis Λ) (hSimple : InjOn (projection Λ ∘ a.axis) (Ico 0 a.period)) :
    ∃ B : ReferencePants R P 0, E (B.axis j).deck = a.deck := by
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  have hInv (g : Deck Λ) (z : ℍ) :
      F.symm ((g : PSL2) • z) = (E.symm g : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,hF,hE,E.apply_symm_apply,F.apply_symm_apply]
  have hA := WP.V5.Local.CuspLabels.axis_isAxial a
  have hB : IsAxial (E.symm a.deck : PSL2) := by
    by_contra hn
    have hne : (E.symm a.deck : PSL2) ≠ 1 := by
      intro he
      have hh : E.symm a.deck = E.symm 1 := by
        apply Subtype.ext
        rw [map_one]
        exact he
      exact axial_ne_one hA (congrArg Subtype.val (E.symm.injective hh))
    have hPar := (parabolic_iff_not_axial_of_deck R.val _ (E.symm a.deck).property hne).mpr hn
    have h := (ρ.property.typePreserving (E.symm a.deck)).mpr hPar
    rw [hE,E.apply_symm_apply] at h
    exact parabolic_not_axial h hA
  let A : Fin 1 → PSLAxis Λ := fun _ => a
  have hs : IsSimpleCut Λ A :=
    ⟨fun _ => hSimple,fun u v h => (h (Subsingleton.elim u v)).elim⟩
  obtain ⟨b,hb,hb'⟩ := exists_geometrically_transported_simple_axes Λ R.val A hs E.symm F.symm
    hInv (fun _ => hB)
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let ι : Fin 1 ↪ Fin (pantsDimension 0 n) := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨B,hB,_⟩ := exists_actual_reference_pants_extending_simple_cut R l P D b hb' ι
  refine ⟨B,?_⟩
  change E (B.axis (ι 0)).deck = a.deck
  rw [hB,hb,E.apply_symm_apply]

open WP.V5.Stage1.DisjointCarriers

/-- Every planar fixed length vector admits physical coordinates on any given pants. -/
theorem opening_all_marked_charts {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P 0)
    {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) :
    Nonempty (BorderedWP.ClassicalFNCoordinates D L) := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨R₃,P₃,D₃,_⟩ := exists_actual_reference_pants_with_cuff_lengths 0 3 (by decide)
    ⟨fun _ => 1, fun _ => zero_lt_one⟩ (fun _ => 0)
  exact exists_actual_fixed_FN_coordinates_of_raw_twists_and_length_sections l D R₃ P₃ D₃ L hL
    (actual_reference_mixed_slice_retains_raw_physical_twist D)
    (actual_reference_mixed_length_sections D hL)

/-- All actual planar fixed-boundary physical charts give exactly
the same measure on marked classes, including mixed cusp and cuff data. -/
theorem opening_marked_chart_measure {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {D E : ReferencePants R P 0}
    {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i)
    (F : BorderedWP.ClassicalFNCoordinates D L) (G : BorderedWP.ClassicalFNCoordinates E L) :
    BorderedWP.markedFNMeasure F = BorderedWP.markedFNMeasure G := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  have hChart (K : ReferencePants R P 0) : Nonempty (MeasurablePhysicalFNCoordinates K L) :=
    (opening_all_marked_charts K hL).map .ofClassical
  have hPath := actual_reference_geometric_pants_paths_lift l hChart
    (actual_geometric_reference_pants_paths l D E) (.ofClassical F) (.ofClassical G)
  exact actual_unordered_pants_path_preserves_marked_measure l hPath

/-- The nonroot terminal word can serve as one fixed pants coordinate
on every slice. Both its based holonomy and the original measure are retained. -/
theorem opening_terminal_marked_chart {R : CofiniteSurfaceGroup} {s : Shape}
    {P : PeripheralSystem R.val (s.numLeaves + 2)}
    (D : ReferencePants R P 0)
    {L : Fin (s.numLeaves + 2) → ℝ} (hL : ∀ i, 0 ≤ L i)
    (F : BorderedWP.ClassicalFNCoordinates D L)
    (x : Coordinates s) (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (X : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (hN : 2 ≤ s.numLeaves)
    (ρ : MarkedRepresentation P)
    (E : Deck R.val ≃* Deck (openingOldReference X.val).val)
    (hE : ∀ d, ρ.val.hom d = (E d : PSL2)) :
    ∃ (B : ReferencePants R P 0) (j : Fin (pantsDimension 0 (s.numLeaves + 2)))
      (G : BorderedWP.ClassicalFNCoordinates B L),
      E (B.axis j).deck = actualFiniteShapeWordEquiv x X.val (actualFiniteShapeTerminalWord s) ∧
      (∀ (d : ℝ) (hd : 0 ≤ d), (openingFoldRepresentation X.val d hd).hom (E (B.axis j).deck) =
        (E (B.axis j).deck : PSL2)) ∧
      BorderedWP.markedFNMeasure F = BorderedWP.markedFNMeasure G := by
  obtain ⟨a,ha,hFix,hS⟩ := opening_simple_terminal_axis x hx X hN
  let j : Fin (pantsDimension 0 (s.numLeaves + 2)) := ⟨0,by unfold pantsDimension; omega⟩
  obtain ⟨B,hB⟩ := opening_reference_adapt_simple_axis D j ρ E hE a hS
  obtain ⟨G⟩ := opening_all_marked_charts B hL
  refine ⟨B,j,G,hB.trans ha,?_,opening_marked_chart_measure hL F G⟩
  rw [hB]
  exact hFix

end WP.V5.Brownian.BC.FiniteForestGeometry
