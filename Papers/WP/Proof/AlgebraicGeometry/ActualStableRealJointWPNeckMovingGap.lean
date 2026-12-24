import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTransferModuli
import Papers.WP.Proof.Geometry.CompactConvexNoParabolic

/-! In varying retained markings no nonidentity word moves a compact disk arbitrarily little. -/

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

open WP.Geometry.HyperbolicDirichlet Axial Axial.Classification Axial.AxisClassification
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
variable {Γ Λ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
local notation "o" => UpperHalfPlane.I

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)

variable {I : Type} (l : Ultrafilter I) {u : I →
    BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (hu : Tendsto u (l : Filter I) (𝓝 τ))
local notation "L" => (l : Filter I)

def CentreGap (τ : Raw) (K : Set ℍ) (δ : ℝ) : Prop :=
  ∀ z ∈ K, ∀ a : γ, a ≠ 1 → δ ≤ dist z (τ.val.hom a • z)

include hu in
theorem moving_gap {K : Set ℍ} (hk : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in L, CentreGap h (u j) K δ := by
  classical
  obtain ⟨ε, he, hp⟩ := ConvexDomain.compact_uniform_displacement_gap (Δ τ) K hk o
  refine ⟨ε / 2, half_pos he, ?_⟩
  by_contra! hf
  unfold CentreGap at hf
  push Not at hf
  let P (j : I) (w : ℍ × γ) := w.1 ∈ K ∧ w.2 ≠ 1 ∧
    dist w.1 ((u j).val.hom w.2 • w.1) < ε / 2
  let w (j : I) := Classical.epsilon (P j)
  have hw : ∀ᶠ j in L, P j (w j) := by
    filter_upwards [hf] with j hj
    obtain ⟨z, hz, a, ha, h⟩ := hj
    exact Classical.epsilon_spec (p := P j) ⟨(z, a), hz, ha, h⟩
  obtain ⟨x, hx, hz⟩ := compact_limit l hk (hw.mono fun _ hj => hj.1)
  obtain ⟨a, ha⟩ := word_stable h l hu hz (fun j => (w j).2) (hw.mono fun _ hj => hj.2.2.le)
  have hne : a ≠ 1 := by
    obtain ⟨j, hj, rfl⟩ := (hw.and ha).exists
    exact hj.2.1
  have hlt : ε / 2 < dist x ((lift τ a : SL₂) • x) :=
    (half_lt_self he).trans_le (hp x hx _ (fun ht => hne
      ((lift τ).injective (ht.trans (map_one _).symm))))
  have hs := (disp_limit l hu _ a hz).eventually (lt_mem_nhds hlt)
  obtain ⟨j, hj, rfl, ht⟩ := (hw.and (ha.and hs)).exists
  rw [lift_smul] at ht
  exact ht.not_ge hj.2.2.le


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
