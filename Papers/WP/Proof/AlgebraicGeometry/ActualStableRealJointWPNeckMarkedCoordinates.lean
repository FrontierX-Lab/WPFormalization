import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPairCoordinates
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.MarkedFrickeConjugation

/-! The common FN chart persists on a neighbourhood in the actual marked-class quotient. -/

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

local notation "R₀" => actualWPReference g n h

theorem marked_pair_coordinates (hs : 2 < 2 * g + (n - 2))
    (x : BorderedWP.MarkedClass (P₀) 0) (p q : κ → Fin n) (hp : ∀ i, p i ≠ q i)
    (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j)
    {R : ℝ} (hr : 0 < R) (hr' : R ≤ 1 / 2) (hm : R ≤ bound) :
    ∃ (D : ReferencePants (R₀) (P₀) g) (T : Finset κ) (I : T ↪ Fin (WP.dimension g n)),
      Nonempty (ClassicalFNCoordinates D 0) ∧
      ∀ᶠ y in 𝓝 x, (∀ i : T, cuff D (I i) y ^ 2 / 2 =
        pairMoment (p i) (q i) (forgetMarking (P₀) 0 y)) ∧ ∀ i, i ∉ T →
        (R / 2) ^ 2 / 2 ≤ pairMoment (p i) (q i) (forgetMarking (P₀) 0 y) := by
  by_cases hk : n < 2
  · let D := actualWPPants g n h
    have he (i : κ) : False := hp i (Fin.ext (by have := (p i).isLt; have := (q i).isLt; omega))
    let T : Finset κ := ∅
    let I : T ↪ Fin (WP.dimension g n) :=
      ⟨(fun i => (he i).elim),fun i _ _ => (he i).elim⟩
    exact ⟨D,T,I,⟨actualWPStableFN g n h 0 (fun _ => le_rfl)⟩,
      Eventually.of_forall fun _ => ⟨fun i => (he i).elim,fun i => (he i).elim⟩⟩
  obtain ⟨m,hm'⟩ : ∃ m : ℕ, n = m + 2 := ⟨n-2,by omega⟩
  subst n
  have h' : 2 < 2 * g + m := by omega
  obtain ⟨σ,hσ⟩ := Quot.exists_rep x
  change toMarkedClass σ = x at hσ
  obtain ⟨D,T,I,hF,hI⟩ := pair_coordinates h' σ p q hp hd hr hr' hm
  refine ⟨D,T,I,hF,?_⟩
  rw [← hσ]
  apply Filter.mem_of_superset (isOpenMap_toMarkedClass.image_mem_nhds hI)
  rintro _ ⟨z,hz,rfl⟩
  exact hz


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
