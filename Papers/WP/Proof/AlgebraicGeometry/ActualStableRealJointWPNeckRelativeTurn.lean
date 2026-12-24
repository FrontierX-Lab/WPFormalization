import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMirrorWitness

/-! A uniformized single deletion transfers a compact subset of either retained universal cover. -/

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

def Avoiding (τ : BorderedWP.MarkedRepresentation P₀ 0) (ρ : Raw) (K : Set ℍ) : Prop :=
  ∃ (Y : StableMarkedCurveFamily k₀ g n) (_ : Smooth Y.prestable.projection)
    (N : Lift h Y) (_ : Smooth N.source.prestable.projection)
    (_ : UniformizedBy h₁ N.source ρ) (u : UniformizedBy h Y τ),
      ∀ z ∈ K, oldChart h u z ≠ omittedMark h N

def Related (τ υ : BorderedWP.MarkedRepresentation P₀ 0) (K : Set ℍ) : Prop :=
  ∃ ψ : γ ≃* γ, (∀ i, ∃ d : γ, ψ ((P₀).generator i) = d * (P₀).generator i * d⁻¹) ∧
      Transfers h τ υ ψ K ∧ Transfers h υ τ ψ.symm K

include he hk ht in
theorem related_of_turn (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
    (τ υ : BorderedWP.MarkedRepresentation P₀ 0) (p q : Raw) {K : Set ℍ}
    {r δ : ℝ} (hr : r ∈ Ioo 0 1) (hK : K ⊆ readSet r) (hd : 0 < δ)
    (hu : Avoiding h τ p (readSet r)) (hv : Avoiding h υ q (readSet r))
    (hg : CentreGap h τ (readSet r) δ) (hj : CentreGap h υ (readSet r) δ)
    (hm : pairMoment 0 t.succ (toModuli (κ p)) < min (δ ^ 2 / 2) (turnRadius ^ 2 / 2))
    (a : ℝ) (ha : toModuli (κ q) =
      forgetMarking (P₁) 0 (pairTurn h₁ 0 t.succ a (toMarkedClass (κ p)))) :
    Related h τ υ K := by
  obtain ⟨Y, hY, N, hN, ep, fp, hp⟩ := hu
  obtain ⟨Z, hZ, M, hM, eq, fq, hq⟩ := hv
  obtain ⟨σ, eσ, hσ⟩ := mirror_witness h s he κ hk T ht q eq _ ha
  obtain ⟨ψ, hp', he', hf'⟩ := bidirectional_signed h N ep fp M eσ fq
  obtain ⟨hi, hmi⟩ := undo_turn h hs t a _ _ hσ
  refine ⟨ψ, hp', he' K ?_, hf' K ?_⟩
  · exact mirrored_transfer h N ep fp s he κ hk hs t σ a hσ hr hK hp hd hg hm
  · rw [BorderedWP.forgetMarking_rep, BorderedWP.forgetMarking_rep] at hmi
    exact mirrored_transfer h M eσ fq s he κ hk hs t p (-a) hi hr hK hq hd hj (hmi.trans_lt hm)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
