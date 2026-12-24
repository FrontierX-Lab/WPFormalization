import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionCoordinateLocalIso
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionAffineCover

/-! The actual whole contraction is an isomorphism above the original coordinate opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

private theorem chartOpenPullback {M L H E A U V : Scheme}
    (oL : M ⟶ L) (oH : M ⟶ H) (l : L ⟶ E) (r : H ⟶ E)
    (f : E ⟶ A) (a : V ⟶ H) (b : U ⟶ A) (e : V ⟶ U)
    [IsOpenImmersion r] [IsOpenImmersion a] [IsOpenImmersion b]
    (hOverlap : oL ≫ l = oH ≫ r)
    (hCover : ∀ x : E, x ∈ Set.range l ∨ x ∈ Set.range r)
    (hComm : (a ≫ r) ≫ f = e ≫ b)
    (hR : ∀ q : H, f (r q) ∈ Set.range b ↔ q ∈ Set.range a)
    (hL : ∀ q : L, f (l q) ∈ Set.range b → q ∈ Set.range oL) :
    IsPullback e (a ≫ r) b f := by
  apply IsOpenImmersion.isPullback e (a ≫ r) b f hComm
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro x
  change f x ∈ Set.range b ↔ x ∈ Set.range (a ≫ r)
  constructor
  · intro hx
    have hRight : x ∈ Set.range r := by
      rcases hCover x with ⟨y, rfl⟩ | hr
      · obtain ⟨z, hz⟩ := hL y hx
        refine ⟨oH z, ?_⟩
        change (oH ≫ r) z = l y
        rw [← hOverlap, Scheme.Hom.comp_apply, hz]
      · exact hr
    obtain ⟨y, rfl⟩ := hRight
    obtain ⟨z, rfl⟩ := (hR y).mp hx
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact (hR (a z)).mpr ⟨z, rfl⟩

variable {B : Type} [CommRing B]

/-- The principal open of the original node specified by the selected affine coordinate. -/
def coordinateOpen (h : B) (right : Bool) :
    Spec (CommRingCat.of (BranchLocalization h right)) ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing B h)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (NodeTensor.CoordinateRing B h) (BranchLocalization h right)))

instance (h : B) (right : Bool) : IsOpenImmersion (coordinateOpen h right) :=
  IsOpenImmersion.of_isLocalization (branchCoordinate h right)

theorem coordinateOpen_range (h : B) (right : Bool) :
    Set.range (coordinateOpen h right) =
      (PrimeSpectrum.basicOpen (branchCoordinate h right) : Set (PrimeSpectrum (NodeTensor.CoordinateRing B h))) :=
  PrimeSpectrum.localization_away_comap_range _ _

variable (u v : B)

/-- Over the original x-coordinate open, the whole expansion is the actual right affine chart,
with the original localized contraction an isomorphism. -/
theorem contraction_onX_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (rightContractionXLocalEquiv u v).toRingHom))
      (coordinateOpen u false ≫ expandedNodeRightChart u v)
      (coordinateOpen (u * v) false) (contraction u v) := by
  apply chartOpenPullback (expandedNodeOverlapToChart v false) (expandedNodeOverlapToChart u true)
    (expandedNodeLeftChart u v) (expandedNodeRightChart u v) _ _ _ _
    (expandedNodeCharts_overlap u v) (expandedNodeCharts_cover u v)
  · rw [Category.assoc, expandedNodeRightChart_contract]
    unfold coordinateOpen
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun x => (rightContractionXLocalEquiv_map u v x).symm)
  · intro q
    rw [coordinateOpen_range, coordinateOpen_range, ← Scheme.Hom.comp_apply, expandedNodeRightChart_contract]
    change contractRight u v (branchCoordinate (u * v) false) ∉ q.asIdeal ↔ branchCoordinate u false ∉ q.asIdeal
    rw [(contractionChart_branchCoordinates u v).2.2.1]
  · intro q
    rw [coordinateOpen_range, expandedNodeOverlapToChart_range, ← Scheme.Hom.comp_apply, expandedNodeLeftChart_contract]
    change contractLeft u v (branchCoordinate (u * v) false) ∉ q.asIdeal → branchCoordinate v false ∉ q.asIdeal
    rw [(contractionChart_branchCoordinates u v).1]
    exact fun hn h => hn (q.asIdeal.mul_mem_left _ h)

/-- Over the original y-coordinate open, the whole expansion is the actual left affine chart,
with the original localized contraction an isomorphism. -/
theorem contraction_onY_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (leftContractionYLocalEquiv u v).toRingHom))
      (coordinateOpen v true ≫ expandedNodeLeftChart u v)
      (coordinateOpen (u * v) true) (contraction u v) := by
  apply chartOpenPullback (expandedNodeOverlapToChart u true) (expandedNodeOverlapToChart v false)
    (expandedNodeRightChart u v) (expandedNodeLeftChart u v) _ _ _ _
    (expandedNodeCharts_overlap u v).symm (fun x => (expandedNodeCharts_cover u v x).symm)
  · rw [Category.assoc, expandedNodeLeftChart_contract]
    unfold coordinateOpen
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun x => (leftContractionYLocalEquiv_map u v x).symm)
  · intro q
    rw [coordinateOpen_range, coordinateOpen_range, ← Scheme.Hom.comp_apply, expandedNodeLeftChart_contract]
    change contractLeft u v (branchCoordinate (u * v) true) ∉ q.asIdeal ↔ branchCoordinate v true ∉ q.asIdeal
    rw [(contractionChart_branchCoordinates u v).2.1]
  · intro q
    rw [coordinateOpen_range, expandedNodeOverlapToChart_range, ← Scheme.Hom.comp_apply, expandedNodeRightChart_contract]
    change contractRight u v (branchCoordinate (u * v) true) ∉ q.asIdeal → branchCoordinate u true ∉ q.asIdeal
    rw [(contractionChart_branchCoordinates u v).2.2.2]
    exact fun hn h => hn (q.asIdeal.mul_mem_left _ h)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
