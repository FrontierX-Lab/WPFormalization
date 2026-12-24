import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMomentNearby

/-! A common physical pants chart and locally uniform inactive gap for all selected cusp pairs. -/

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
variable {g n : ℕ} (h : 2 < 2 * g + n)

local notation "h₁" => stable_succ h
local notation "P₀" => actualWPPeripheral g n h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "β" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
local notation "β₀" => Deck (Subtype.val (actualWPReference g n h))
local notation "S₁" => (Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl))
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
open Leading.Fixed.Trinion.Walk WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource

local notation "h₂" => stable_succ (stable_succ h)
local notation "P₂" => actualWPPeripheral g (n + 2) h₂
local notation "β₂" => Deck (Subtype.val (actualWPReference g (n + 2) h₂))

open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift
open Physical Physical.Surgery ShortExit
local notation "R₂" => actualWPReference g (n + 2) h₂
local notation "d₂" => WP.dimension g (n + 2)
local notation "S₂" => (Leading.Fixed.mk g (n + 2) h₂ 0 (fun _ => le_rfl))
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 2) (stable_succ (stable_succ h))) 0)
variable {κ : Type} [Finite κ]

theorem pair_coordinates (p q : κ → Fin (n + 2)) (hp : ∀ i, p i ≠ q i)
    (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    {R : ℝ} (hr : 0 < R) (hr' : R ≤ 1 / 2) (hm : R ≤ bound) :
    ∃ (D : ReferencePants (R₂) (P₂) g) (T : Finset κ) (I : T ↪ Fin d₂),
      Nonempty (ClassicalFNCoordinates D 0) ∧
      ∀ᶠ σ in 𝓝 ρ, (∀ i : T, cuff D (I i) (toMarkedClass σ) ^ 2 / 2 =
        pairMoment (p i) (q i) (toModuli σ)) ∧ ∀ i, i ∉ T →
        (R / 2) ^ 2 / 2 ≤ pairMoment (p i) (q i) (toModuli σ) := by
  classical
  let _ := Fintype.ofFinite κ
  let T := Finset.univ.filter fun i => pairMoment (p i) (q i) (toModuli ρ) < R ^ 2 / 2
  have ht (i : κ) : i ∈ T ↔ pairMoment (p i) (q i) (toModuli ρ) < R ^ 2 / 2 := by simp [T]
  obtain ⟨D,I,hF,hI⟩ := active_pants h ρ (fun i : T => p i) (fun i : T => q i)
    (fun i => hp i) (fun i j hij => hd _ _ (Subtype.val_injective.ne hij)) hr hr' hm
    (fun i => (ht i).mp i.property)
  refine ⟨D,T,I,hF,hI.and (eventually_all.mpr fun i => ?_)⟩
  by_cases hi : i ∈ T
  · exact Eventually.of_forall fun _ hn => (hn hi).elim
  have hu : (R / 2) ^ 2 / 2 < R ^ 2 / 2 := by nlinarith [sq_pos_of_pos hr]
  have hv := hu.trans_le (not_lt.mp (mt (ht i).mpr hi))
  exact (moment_nearby h₁ ρ (p i) (q i) (hp i) hr hr' hm hu.le hv).mono
    (fun _ hh _ => hh)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
