import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMirrorTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorStabilizer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPairLaw

/-! Choose the required reflected marked sheet above a given moduli point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => stable_succ h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "β" => Deck (Subtype.val R₁)

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]
    (B : Lift h C) [Smooth B.source.prestable.projection]
local notation "C₁" => Lift.source B

variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
  {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
  (e : UniformizedBy (stable_succ h) B.source ρ) (f : UniformizedBy h C τ)

open Physical Physical.Surgery
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "X₀" => BorderedWP.MarkedClass P₁ 0

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Reflection Developing.Mirror
local notation "J₀" => Fin (WP.dimension g (n + 1))
variable (s : MulAut (Deck (actualWPReference g (n + 1) (stable_succ h)).val))
    (he : ∀ i, IsConj ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)⁻¹
      (s ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)))
    (κ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0 →
      BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable (T : ℍ ≃ₜ ℍ) (ht : ∀ (a : Deck (actualWPReference g (n + 1) (stable_succ h)).val) z,
    T ((a : PSL2) • z) = (s a : PSL2) • T z)

include he hk ht in
theorem mirror_witness {Y : StableMarkedCurveFamily k₀ g (n + 1)}
    [Smooth Y.prestable.projection] (v : Raw) (hv : UniformizedBy h₁ Y v) (x : X₀)
    (hx : toModuli (κ v) = forgetMarking (P₁) 0 x) :
    ∃ σ : Raw, UniformizedBy h₁ Y σ ∧ toMarkedClass (κ σ) = x := by
  let C := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  obtain ⟨b, hb⟩ := (C.orbit_fibres _ _).mp
    (show forgetMarking (P₁) 0 (toMarkedClass (κ v)) = forgetMarking (P₁) 0 x from hx)
  obtain ⟨A, ha⟩ := mirror_action (P₁) C s T ht he κ hk
  obtain ⟨d, rfl⟩ := A.surjective b
  obtain ⟨σ, hσ⟩ := Quot.exists_rep (C.action.smul d (toMarkedClass v))
  change toMarkedClass σ = _ at hσ
  have hm : toModuli v = toModuli σ :=
    (C.orbit_fibres (toMarkedClass v) (toMarkedClass σ)).mpr ⟨d, hσ.symm⟩
  obtain ⟨g, hg⟩ := (actual_moduli_iff h₁ v σ).mp hm
  refine ⟨σ, ⟨hv.choose.trans g, fun i => ?_⟩, ?_⟩
  · change g (hv.choose (marked h₁ i)) = _
    rw [hv.choose_spec, hg]
  · rw [← classReflection_mk s κ hk, hσ, ha]
    exact hb

theorem undo_turn (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n) (a : ℝ)
    (x y : X₀) (he : y = pairTurn h₁ 0 t.succ a x) :
    x = pairTurn h₁ 0 t.succ (-a) y ∧
      pairMoment 0 t.succ (forgetMarking (P₁) 0 y) =
        pairMoment 0 t.succ (forgetMarking (P₁) 0 x) := by
  have hp : (0 : Fin (n + 1)) ≠ t.succ := (Fin.succ_ne_zero t).symm
  subst y
  rw [← pairTurn_add h₁ hs hp, add_neg_cancel, pairTurn_zero h₁ hs hp, pairTurn_moment h₁ hs hp]
  exact ⟨rfl, rfl⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
