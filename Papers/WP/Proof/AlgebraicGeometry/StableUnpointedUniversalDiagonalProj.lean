import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIdealDualRelativeProj
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalSmoothMark

/-! The literal relative Proj of the diagonal ideal dual of an original
unpointed stable family over its actual universal point base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev W := pullback (p F) (p F)

local instance unpointedDiagonalProperBase : IsProper (p F) := F.prestable.proper
local instance unpointedDiagonalCurveNoetherian : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance unpointedDiagonalProductNoetherian : IsLocallyNoetherian (W F) :=
  LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (p F) (p F))
local instance unpointedDiagonalProductSeparated : (W F).IsSeparated := by
  constructor
  let q := pullback.snd (p F) (p F) ≫ p F
  have h : IsSeparated (q ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h

/-- The global projective spectrum of the true diagonal ideal dual on the
original Cartesian double of the family. -/
abbrev stableUnpointedUniversalDiagonalProj : Scheme :=
  actualMarkedIdealDualRelativeProj (pullback.diagonal (p F))

/-- The original gluing projection to the literal Cartesian double. -/
def stableUnpointedUniversalDiagonalProj_toProduct :
    stableUnpointedUniversalDiagonalProj F ⟶ W F :=
  actualMarkedIdealDualRelativeProj_toBase (pullback.diagonal (p F))

/-- Its projection over the actual scheme of choices of a new point. -/
def stableUnpointedUniversalDiagonalProj_toNewPoint :
    stableUnpointedUniversalDiagonalProj F ⟶ C F :=
  stableUnpointedUniversalDiagonalProj_toProduct F ≫ pullback.snd (p F) (p F)

theorem stableUnpointedUniversalDiagonalProj_toNewPoint_isProper :
    IsProper (stableUnpointedUniversalDiagonalProj_toNewPoint F) := by
  let : IsProper (stableUnpointedUniversalDiagonalProj_toProduct F) :=
    actualMarkedIdealDualRelativeProj_toBase_isProper (pullback.diagonal (p F))
  change IsProper (stableUnpointedUniversalDiagonalProj_toProduct F ≫ pullback.snd (p F) (p F))
  infer_instance

omit [IsLocallyNoetherian S] [S.IsSeparated] in
/-- The original diagonal ideal is exactly the kernel of the diagonal map on
each actual affine chart of the Cartesian double. -/
theorem stableUnpointedUniversalDiagonalProj_ideal (i : (W F).affineOpens) :
    (pullback.diagonal (p F)).ker.ideal i = RingHom.ker ((pullback.diagonal (p F)).app i.val).hom :=
  actualMarkedDefiningIdeal_eq_kernel (pullback.diagonal (p F)) i

end WP.AlgebraicGeometry.MarkedCurves
