import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPowerFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteProjectivePowerReadoutCore
import Mathlib.RingTheory.LocalRing.Module

/-! Local presentations directly from universal section modules and flatness. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
private abbrev charts (i : Fin (A).size) := ((A).opens i).val
private abbrev transitions (i j : Fin (A).size) : Γ(F.prestable.curve, charts F i ⊓ charts F j) :=
  actualOpenFrameTransition (charts F) (A).frame i j
private abbrev sections (d : ℕ) :=
  actualAffinePowerSections F.prestable.projection (charts F) (transitions F) d

/-- One bound works for the actual universal projectors on a local base. -/
theorem actualLocalProjectivePresentations (hr : 2 < 2 * g + n) :
    ∃ m, ActualStablePowerPresentations F m := by
  obtain ⟨l,hl⟩ := exists_actualStableComplexLogarithmicPower_localUniversalSections F A hr
  obtain ⟨k,hk⟩ := exists_actualStableComplexPower_finite F A hr
  refine ⟨max l k, ?_⟩
  intro d hd
  obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp hd
  let _ : Module.Finite R (sections F d) := hk d hd₂
  let _ : Module.Flat R (sections F d) := (hl d hd₁).1
  let _ : Module.Free R (sections F d) := Module.free_of_flat_of_isLocalRing
  exact exists_actualStablePowerIdempotent_of_canonicalUniversalSections F d (hl d hd₁).2

end WP.AlgebraicGeometry.MarkedCurves
