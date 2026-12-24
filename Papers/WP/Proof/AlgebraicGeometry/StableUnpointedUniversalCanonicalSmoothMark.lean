import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalCanonicalMark
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSectionClosedFibreChart
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNodalCanonicalMarkSmoothAt
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSmoothCanonicalMarkSmoothAt
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothSectionFromClosedAffineBase

/-! The genuine canonical section of the whole original universal curve lies in its smooth locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev W := pullback (p F) (p F)
private abbrev σ := pullback.diagonal (p F)
private abbrev q := pullback.snd (p F) (p F)
private abbrev q' := stableUnpointedUniversalDiagonalProj_toNewPoint F
private abbrev mark := stableUnpointedUniversalCanonicalMark F
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F

local instance : IsProper (p F) := F.prestable.proper
local instance : IsLocallyNoetherian (C F) := LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance : IsLocallyNoetherian (W F) := LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance : (C F).IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance : (W F).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from (C F)) := inferInstance
  rwa [terminal.comp_from] at h
local instance : LocallyOfFinitePresentation (q' F) :=
  stableUnpointedUniversalMarkedProjection_locallyOfFinitePresentation F

/-- The canonical section lies in the smooth locus over every closed point
of every original affine chart, including those whose original mark is nodal. -/
theorem stableUnpointedUniversalCanonicalMark_mem_smoothLocus_at_closed
    {R : CommRingCat.{0}} (v : Spec R ⟶ C F) [IsOpenImmersion v]
    (x : Spec R) (hx : x.asIdeal.IsMaximal) : mark F (v x) ∈ (q' F).smoothLocus := by
  let : LocallyOfFinitePresentation (actualIdealDualRelativeProj_toBase (σ F).ker ≫ q F) :=
    stableUnpointedUniversalMarkedProjection_locallyOfFinitePresentation F
  let G := cartesianStableFamily F (p F)
  let : Flat (q F) := G.prestable.flat
  let : LocallyOfFinitePresentation (q F) := G.prestable.lfp
  have hNodal : ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ C F),
      AtWorstNodal (pullback.snd (q F) t) := by
    intro K _ t
    exact (G.prestable.geometricFibres K t).nodal
  let y := v x
  let z := mark F y
  have hz : q' F z = y := by
    change (mark F ≫ q' F) y = y
    rw [stableUnpointedUniversalCanonicalMark_section]
    rfl
  have hc : c F z = σ F y := congrArg (fun t : C F ⟶ W F => t y)
    (stableUnpointedUniversalCanonicalMark_contracts F)
  obtain ⟨r, hr, hr'⟩ := Scheme.Pullback.exists_preimage_pullback (f := q' F) (g := v) z x hz
  have hrm : ((pullback.snd (q' F) v) r).asIdeal.IsMaximal := hr' ▸ hx
  obtain ⟨O, hyO, ⟨eO⟩⟩ := stableUnpointedUniversalDiagonal_lineNeighbourhood_exists F y
  have hSupp : c F (pullback.fst (q' F) v r) ∈ ((σ F).ker.support : Set (W F)) := by
    rw [hr, hc, Scheme.Hom.support_ker, (σ F).isClosedEmbedding.isClosed_range.closure_eq]
    exact ⟨y, rfl⟩
  have ho : c F (pullback.fst (q' F) v r) ∈ O.val := by rwa [hr, hc]
  obtain ⟨U, hU, m, hm, t, ht, hOriginal, hType, hSub⟩ :=
    actualOriginalSection_closedFibreChart_subordinate (q F) (σ F) (pullback.diagonal_snd (p F))
      hNodal v r hrm hSupp O.val ho
  let : m.IsMaximal := hm
  have hOriginal' : c F z = σ F ((U.property.preimage (σ F)).fromSpec ⟨m, inferInstance⟩) := by
    exact (congrArg (fun u => c F u) hr).symm.trans hOriginal
  have hy : (U.property.preimage (σ F)).fromSpec ⟨m, inferInstance⟩ = y :=
    (σ F).isClosedEmbedding.injective (hOriginal'.symm.trans hc)
  rcases hType with hSmooth | hNode
  · exact actualOriginalSmoothProj_mem_smoothLocus (q F) (σ F) (pullback.diagonal_snd (p F))
      U hU m t hSmooth ht z hOriginal'
  · let e := actualClosedMarkLineRestrict (σ F) (show U ≤ O from hSub) eO
    have hMark := stableUnpointedUniversalCanonicalMark_restrict F U e
    have hResult := actualOriginalNodalCanonicalMark_mem_smoothLocus (q F) (σ F)
      (pullback.diagonal_snd (p F)) U hU (mark F) e hMark m t (Classical.choice hNode) ht
    rw [hy] at hResult
    exact hResult

/-- The whole original canonical marking has an actual smooth open
neighbourhood in the entire universal diagonal expansion. -/
def stableUnpointedUniversalCanonicalSmoothNeighbourhood :
    SmoothSectionNeighbourhood (q' F) (mark F) :=
  actualSmoothSectionNeighbourhood_of_closedAffineBase (q' F) (mark F)
    (fun v _ x hx => stableUnpointedUniversalCanonicalMark_mem_smoothLocus_at_closed F v x hx)

end WP.AlgebraicGeometry.MarkedCurves
