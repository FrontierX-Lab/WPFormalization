import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualTerminalIsotopyInput
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualStraighteningArclength
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutClosingProof

/-! The original M.1 and M.2 estimators now use the actual terminal
motions and the original arclength of their curves. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.Classical

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z

include hf hs hd hz in
/-- Both original straightening estimates follow from signed transport
on the actual cut. The terminal placement, actual walls and arclength are
supplied by the original proofs. -/
theorem finiteCut_straightening_of_actual_arclength_and_signed_transport
    (hTransport : SignedCutTransport Γ C) : FiniteCutStraightening Δ hf F hs hd z hz :=
  finiteCut_straightening_of_terminal_placement Δ hf F hs hd z hz
    (finiteCut_terminalIsotopyInput_actual Δ hf F hs hd z hz) hTransport
    (straighteningArclength_actual Γ C)

include hf hs hd hz in
/-- Lemma M.1 on the original cut with the proved terminal placement
and arclength, using the remaining local classical arguments. -/
theorem finiteCut_m1_of_actual_arclength_and_terminal_isotopy
    (hSard : ScalarPlanarSard) (hTube : NeatProperArcTube Γ C)
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hTransport : SignedCutTransport Γ C) : FiniteCutLemmaM1 Δ hf F hs hd z hz :=
  finiteCut_m1_of_terminal_isotopy Δ hf F hs hd z hz hSard hTube hLevels
    (finiteCut_terminalIsotopyInput_actual Δ hf F hs hd z hz) hTransport
    (straighteningArclength_actual Γ C)

end WP.Spectral.RelativeGeodesic
