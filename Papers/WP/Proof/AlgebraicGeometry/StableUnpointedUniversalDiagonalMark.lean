import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalDiagonalProj
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkGlobalLift

/-! The canonical global marking on the original universal diagonal projectivization. -/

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
private abbrev σ := pullback.diagonal (p F)

local instance stableUniversalMarkProperBase : IsProper (p F) := F.prestable.proper
local instance stableUniversalMarkCurveNoetherian : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance stableUniversalMarkProductNoetherian : IsLocallyNoetherian (W F) :=
  LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (p F) (p F))
local instance stableUniversalMarkProductSeparated : (W F).IsSeparated := by
  constructor
  let q := pullback.snd (p F) (p F) ≫ p F
  have h : IsSeparated (q ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h

private abbrev RingOn (U : (W F).affineOpens) := Γ(W F, U.val)
private abbrev IdealOn (U : (W F).affineOpens) := (σ F).ker.ideal U

variable {J : Type} (U : J → (W F).affineOpens)
  (hU : ∀ y : C F, ∃ i, σ F y ∈ (U i).val)
  (E : ∀ i, IdealDualCoefficientCokernel (IdealOn F (U i)) ≃ₗ[RingOn F (U i) ⧸ IdealOn F (U i)]
    RingOn F (U i) ⧸ IdealOn F (U i))

/-- The local affine line quotients give the genuine new mark on the original
unpointed family's universal diagonal expansion. -/
def stableUnpointedUniversalDiagonalMark : C F ⟶ stableUnpointedUniversalDiagonalProj F :=
  actualClosedMarkGlobalLift (σ F) U hU E

/-- The new mark contracts through the original forgetful projection to the true diagonal. -/
theorem stableUnpointedUniversalDiagonalMark_contracts :
    stableUnpointedUniversalDiagonalMark F U hU E ≫ stableUnpointedUniversalDiagonalProj_toProduct F =
      σ F :=
  actualClosedMarkGlobalLift_contracts (σ F) U hU E

/-- The new mark is a section over the original scheme of choices of a point. -/
theorem stableUnpointedUniversalDiagonalMark_section :
    stableUnpointedUniversalDiagonalMark F U hU E ≫ stableUnpointedUniversalDiagonalProj_toNewPoint F =
      𝟙 _ := by
  rw [stableUnpointedUniversalDiagonalProj_toNewPoint, ← Category.assoc,
    stableUnpointedUniversalDiagonalMark_contracts, pullback.diagonal_snd]

end WP.AlgebraicGeometry.MarkedCurves
