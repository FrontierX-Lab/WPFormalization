import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTransferWords
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyJoint

/-! Transferred disk maps with the image of their centre in a fixed compact set. -/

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
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0

def BasedTransfers (τ υ : BorderedWP.MarkedRepresentation P₀ 0) (ψ : γ ≃* γ) (K D : Set ℍ) : Prop :=
  ∃ (r : ℝ) (U : ℍ → ℍ), r ∈ Ioo 0 1 ∧ K ⊆ readSet r ∧
    U UpperHalfPlane.I ∈ D ∧ (∀ z ∈ readSet r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ U z) ∧
    ∀ a : γ, ∀ z ∈ readSet r, τ.val.hom a • z ∈ readSet r →
      U (τ.val.hom a • z) = υ.val.hom (ψ a) • U z


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
