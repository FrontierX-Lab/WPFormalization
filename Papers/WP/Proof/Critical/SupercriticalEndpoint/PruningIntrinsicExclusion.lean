import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningInternalSidesTopology
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningInternalSidesEmbedding
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRootExclusion

/-! Exclude an actual intrinsic root cut when the length bounds are expressed
using the areas of its two side images in the original surface. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.External WP.V5.CommonBoundary WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open scoped BigOperators

universe u v w z

/-- The fill-back argument uses only the exact open and closed images of
a closed embedded representation of the pruning root. -/
theorem no_cut_on_pruning_representation_of_ambient_area_bounds
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {g n r m : ℕ} {X : G.Moduli g n (fun _ => 0)} (hg : 1 ≤ g) (hm : 0 < m)
    {pruning : Fin r → H.Primitive g n X} {o : T.Orbit g n r} (ho : T.orbitMem o X pruning)
    (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (side e)) (hroot : ∀ e, root ∉ side e)
    {K u δ : ℝ} (hu : 0 ≤ u) (hδ : 2 * Real.pi * u * K < δ)
    (hcover : ∀ γ, γ ∈ pruningWaists X δ → γ ∈ range pruning)
    (hQ₁ : X ∉ physicalCommonBoundaryCompetingEvent A g n u)
    (hQ₄ : X ∉ qLongWaistEvent H g n K u)
    (R : IntrinsicPiece (A.model g n X)) (hEmb : _root_.Topology.IsClosedEmbedding R.point)
    (himage : R.point '' intrinsicInterior R.model =
      pruningPieceInterior (Cuts.cut o X pruning ho) root)
    (hrange : range R.point = closure (R.point '' intrinsicInterior R.model)) :
    ∀ β : Fin m → R.model.curves.Primitive,
      (∀ e, SimpleTrace R.model (β e)) →
      (∀ e j, e ≠ j → Disjoint (R.model.curves.trace (β e)) (R.model.curves.trace (β j))) →
      (∀ e, R.model.curves.trace (β e) ⊆ intrinsicInterior R.model) →
      Nat.card (ConnectedComponents (internalPruningComplement R β)) = 2 →
      (∀ e c, R.model.curves.trace (β e) ⊆ frontier (internalPruningSide R β c)) →
      (∀ c : ConnectedComponents (internalPruningComplement R β),
        (∑ e, R.model.curves.length (β e)) ≤
          u * ((A.model g n X).surface.area (R.point '' internalPruningSide R β c)).toReal) →
      False := by
  intro β hs hd hint htwo hfront harea
  let f := internalPruningProjection A R β
  obtain ⟨hi, hsimple, hdis, hInternal, hlength⟩ :=
    internalPruningProjection_geometry A R β hs hd hint
  obtain ⟨c, d, _, hsplit, hcl, hcr, hclc, hcrc, hcdis, hcfront⟩ :=
    closed_embedded_internal_pruning_sides A R β hEmb htwo hfront
  rw [hrange, himage] at hsplit
  have hintSource e : pruningTrace A f e ⊆
      pruningPieceInterior (Cuts.cut o X pruning ho) root := (hInternal e).trans himage.le
  apply no_internal_root_partition_of_pruning_exclusions A T AC Cuts hg hm ho root side hside hroot
    f hu hδ hcover hi hsimple hdis hintSource hsplit hcl hcr hclc hcrc hcdis hcfront _ _ hQ₁ hQ₄
  · rw [hlength]
    exact harea c
  · rw [hlength]
    exact harea d

theorem no_intrinsic_root_cut_of_ambient_area_bounds
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {g n r m : ℕ} {X : G.Moduli g n (fun _ => 0)} (hg : 1 ≤ g) (hm : 0 < m)
    {pruning : Fin r → H.Primitive g n X} {o : T.Orbit g n r} (ho : T.orbitMem o X pruning)
    (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (side e)) (hroot : ∀ e, root ∉ side e)
    {K u δ : ℝ} (hu : 0 ≤ u) (hδ : 2 * Real.pi * u * K < δ)
    (hcover : ∀ γ, γ ∈ pruningWaists X δ → γ ∈ range pruning)
    (hQ₁ : X ∉ physicalCommonBoundaryCompetingEvent A g n u)
    (hQ₄ : X ∉ qLongWaistEvent H g n K u) :
    let R := (Cuts.cut o X pruning ho).piece root
    ∀ β : Fin m → R.model.curves.Primitive,
      (∀ e, SimpleTrace R.model (β e)) →
      (∀ e j, e ≠ j → Disjoint (R.model.curves.trace (β e)) (R.model.curves.trace (β j))) →
      (∀ e, R.model.curves.trace (β e) ⊆ intrinsicInterior R.model) →
      Nat.card (ConnectedComponents (internalPruningComplement R β)) = 2 →
      (∀ e c, R.model.curves.trace (β e) ⊆ frontier (internalPruningSide R β c)) →
      (∀ c : ConnectedComponents (internalPruningComplement R β),
        (∑ e, R.model.curves.length (β e)) ≤
          u * ((A.model g n X).surface.area (R.point '' internalPruningSide R β c)).toReal) →
      False := by
  let R := (Cuts.cut o X pruning ho).piece root
  have hcuts (e : Fin r) : ∃ U, (T.cut o).IsSide e U := ⟨side e, hside e⟩
  exact no_cut_on_pruning_representation_of_ambient_area_bounds A T AC Cuts hg hm ho
    root side hside hroot hu hδ hcover hQ₁ hQ₄ R
    (planar_cut_piece_closed_embedding A T AC Cuts ho root hcuts) rfl
    (planar_cut_piece_closed_carrier_injective A T AC Cuts ho root hcuts).2

end WP.V5.EndpointCuts
