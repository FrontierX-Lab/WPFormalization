import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionLineCover
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalDiagonalCotangent

/-! The actual new section over every point of the original unpointed family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev W := pullback (p F) (p F)
private abbrev σ := pullback.diagonal (p F)
private abbrev q := pullback.snd (p F) (p F)
private abbrev A (U : (W F).affineOpens) := Γ(W F, U.val)
private abbrev I (U : (W F).affineOpens) := (σ F).ker.ideal U

omit [S.IsSeparated] in
/-- The original universal diagonal has actual marking line neighbourhoods
from the smooth and nodal charts of its genuine field fibres. -/
theorem stableUnpointedUniversalDiagonal_lineNeighbourhood_exists (y : C F) :
    ∃ U : (W F).affineOpens, σ F y ∈ U.val ∧
      Nonempty (IdealDualCoefficientCokernel (I F U) ≃ₗ[A F U ⧸ I F U] A F U ⧸ I F U) := by
  let := F.prestable.proper
  let G := cartesianStableFamily F (p F)
  let : Flat (q F) := G.prestable.flat
  let : LocallyOfFinitePresentation (q F) := G.prestable.lfp
  let : IsLocallyNoetherian (C F) := LocallyOfFiniteType.isLocallyNoetherian (p F)
  let : IsLocallyNoetherian (W F) := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let : IsClosedImmersion (σ F) := inferInstanceAs (IsClosedImmersion (pullback.diagonal (p F)))
  have hN : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ C F),
      AtWorstNodal (pullback.snd (q F) v) := by
    intro K _ v
    exact (G.prestable.geometricFibres K v).nodal
  exact actualNodalSection_lineNeighbourhood_exists (q F) (σ F) (pullback.diagonal_snd (p F)) hN y

omit [S.IsSeparated] in
private def canonicalAffineMarkChart (y : C F) : (W F).affineOpens :=
  Classical.choose (stableUnpointedUniversalDiagonal_lineNeighbourhood_exists F y)

omit [S.IsSeparated] in
private theorem canonicalAffineMarkChart_covers (y : C F) : ∃ z,
    σ F y ∈ (canonicalAffineMarkChart F z).val :=
  ⟨y, (Classical.choose_spec (stableUnpointedUniversalDiagonal_lineNeighbourhood_exists F y)).1⟩

omit [S.IsSeparated] in
private def canonicalAffineMarkLine (y : C F) :
    IdealDualCoefficientCokernel (I F (canonicalAffineMarkChart F y)) ≃ₗ[
      A F (canonicalAffineMarkChart F y) ⧸ I F (canonicalAffineMarkChart F y)]
      A F (canonicalAffineMarkChart F y) ⧸ I F (canonicalAffineMarkChart F y) :=
  Classical.choice (Classical.choose_spec (stableUnpointedUniversalDiagonal_lineNeighbourhood_exists F y)).2

/-- The actual new mark is defined over the whole original curve of choices of a point. -/
def stableUnpointedUniversalCanonicalMark : C F ⟶ stableUnpointedUniversalDiagonalProj F :=
  stableUnpointedUniversalDiagonalMark F (canonicalAffineMarkChart F)
    (canonicalAffineMarkChart_covers F) (canonicalAffineMarkLine F)

/-- The new mark contracts to the original tautological diagonal. -/
theorem stableUnpointedUniversalCanonicalMark_contracts :
    stableUnpointedUniversalCanonicalMark F ≫ stableUnpointedUniversalDiagonalProj_toProduct F = σ F :=
  stableUnpointedUniversalDiagonalMark_contracts F _ _ _

/-- The new mark is an actual section of the proper expansion over the whole original curve. -/
theorem stableUnpointedUniversalCanonicalMark_section :
    stableUnpointedUniversalCanonicalMark F ≫ stableUnpointedUniversalDiagonalProj_toNewPoint F = 𝟙 _ :=
  stableUnpointedUniversalDiagonalMark_section F _ _ _

/-- This actual universal marked section is closed in the proper diagonal expansion. -/
theorem stableUnpointedUniversalCanonicalMark_isClosedImmersion :
    IsClosedImmersion (stableUnpointedUniversalCanonicalMark F) :=
  stableUnpointedUniversalDiagonalMark_isClosedImmersion F _ _ _

/-- The actual global marked cotangent sheaf is the conormal of this closed
universal section on the same original curve. -/
def stableUnpointedUniversalCanonicalCotangent : (C F).Modules :=
  conormal (stableUnpointedUniversalCanonicalMark F)

section
local instance : IsProper (p F) := F.prestable.proper
local instance : IsLocallyNoetherian (C F) := LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance : IsLocallyNoetherian (W F) := LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance : (W F).IsSeparated := by
  constructor
  let q := q F ≫ p F
  have h : IsSeparated (q ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h

/-- On any actual affine marking line chart, the whole original mark
restricts to that chart's canonical quotient. -/
theorem stableUnpointedUniversalCanonicalMark_restrict (U : (W F).affineOpens)
    (e : IdealDualCoefficientCokernel (I F U) ≃ₗ[A F U ⧸ I F U] A F U ⧸ I F U) :
    ((σ F) ⁻¹ᵁ U.val).ι ≫ stableUnpointedUniversalCanonicalMark F =
      actualClosedMarkToAffineProj (σ F) U e ≫ colimit.ι (actualAffineIdealDualProjDiagram (σ F).ker) U := by
  exact actualClosedMarkGlobalLift_restrict (σ F) (canonicalAffineMarkChart F)
    (canonicalAffineMarkChart_covers F) (canonicalAffineMarkLine F) U e

end

end WP.AlgebraicGeometry.MarkedCurves
