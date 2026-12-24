import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningIntrinsicExclusion
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeRootBoundary

/-! The original pruning root admits a measured native realization for
which the intrinsic Q.2 cut exclusion follows at the stated ratio. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.External WP.V5.CommonBoundary WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicRegionGeometry
open scoped BigOperators ENNReal

universe u v w z

/-- An intrinsic cut satisfies the small ratio test exactly when its length
is at most `u` times each side area. This formulation also treats an empty
family of eligible common-boundary cuts. -/
def ExcludesSmallInternalCommonBoundary {B : BorderedGeometry.{u, w}}
    (R : IntrinsicPiece B) (u : ℝ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ β : Fin m → R.model.curves.Primitive,
    (∀ e, SimpleTrace R.model (β e)) →
    (∀ e j, e ≠ j → Disjoint (R.model.curves.trace (β e)) (R.model.curves.trace (β j))) →
    (∀ e, R.model.curves.trace (β e) ⊆ intrinsicInterior R.model) →
    Nat.card (ConnectedComponents (internalPruningComplement R β)) = 2 →
    (∀ e c, R.model.curves.trace (β e) ⊆ frontier (internalPruningSide R β c)) →
    (∀ c : ConnectedComponents (internalPruningComplement R β),
      (∑ e, R.model.curves.length (β e)) ≤
        u * (R.model.surface.area (internalPruningSide R β c)).toReal) →
    False

/-- Choose the canonical measured piece on the same open region. On that
piece all internal common-boundary cuts at ratio at most `u` are excluded,
with the two areas evaluated in the intrinsic model. -/
theorem exists_native_pruning_root_without_small_internal_cut
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} (hg : 1 ≤ g)
    {pruning : Fin r → H.Primitive g n X} {o : T.Orbit g n r} (ho : T.orbitMem o X pruning)
    (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (side e)) (hroot : ∀ e, root ∉ side e)
    {K u δ : ℝ} (hu : 0 ≤ u) (hδ : 2 * Real.pi * u * K < δ)
    (hcover : ∀ γ, γ ∈ pruningWaists X δ → γ ∈ range pruning)
    (hshort : ∀ e, H.length (pruning e) ≤ δ)
    (hQ₁ : X ∉ physicalCommonBoundaryCompetingEvent A g n u)
    (hQ₄ : X ∉ qLongWaistEvent H g n K u) :
    ∃ R : IntrinsicPiece (A.model g n X),
      R.point '' intrinsicInterior R.model = pruningPieceInterior (Cuts.cut o X pruning ho) root ∧
      IntrinsicRegionData (A.model g n X) R ∧
      _root_.Topology.IsClosedEmbedding R.point ∧
      (∀ j, R.model.curves.length (R.boundary.curve j) ≤ δ) ∧
      ExcludesSmallInternalCommonBoundary R u := by
  obtain ⟨R, himage, hEmb, hmeasure, hregion, _, hboundary⟩ :=
    exists_native_pruning_root_boundary_le A T AC Cuts ho root (fun e => ⟨side e, hside e⟩) hshort
  refine ⟨R, himage, hregion, hEmb, hboundary, ?_⟩
  intro m hm β hs hd hint htwo hfront harea
  have hrange := WP.V5.Stage1.CutNeighborhood.intrinsic_point_range_eq_closure_interior R hregion
  apply no_cut_on_pruning_representation_of_ambient_area_bounds A T AC Cuts hg hm ho
    root side hside hroot hu hδ hcover hQ₁ hQ₄ R hEmb himage hrange β hs hd hint htwo hfront
  intro c
  refine (harea c).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ (hmeasure _)) hu)
  apply ne_of_lt
  calc
    _ ≤ (A.model g n X).surface.area univ := MeasureTheory.measure_mono (subset_univ _)
    _ < ∞ := by rw [(A.model g n X).gauss_bonnet]; exact ENNReal.ofReal_lt_top

end WP.V5.EndpointCuts
