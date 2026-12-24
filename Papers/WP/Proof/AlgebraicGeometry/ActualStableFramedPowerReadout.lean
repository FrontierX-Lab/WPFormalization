import Papers.WP.Proof.AlgebraicGeometry.ActualNonzeroSpecialPower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricReduction

/-! Read a section of the original stable logarithmic power at a Gauss centre. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

variable {R : Type} [CommRing R] {g n d : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

abbrev chart (i : Fin (frames F).size) := ((frames F).opens i).val

abbrev coefficient (i j : Fin (frames F).size) : Γ(X, chart F i ⊓ chart F j) :=
  actualOpenFrameTransition (chart F) (frames F).frame i j

abbrev power := actualZariskiLinePowerSections (chart F) (coefficient F)

def pack (s : power F d) : ringOf F :=
  DirectSum.of (power F) d s

theorem of_piece {y : ringOf F} (hy : y ∈ actualStablePowerPiece F d) :
    ∃ s : power F d, pack F s = y := by
  change y ∈ actualAffineSectionRing_grade q (chart F) (coefficient F) d at hy
  rw [actualAffineSectionRing_grade_eq_range] at hy
  obtain ⟨s, hs⟩ := hy
  exact ⟨s, hs⟩

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
