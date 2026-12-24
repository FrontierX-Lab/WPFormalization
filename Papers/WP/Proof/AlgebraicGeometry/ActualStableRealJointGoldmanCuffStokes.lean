import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSkew

/-! Wolpert contraction and commuting cuffs for every regular family, allowing cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


variable {j : Fin (WP.dimension g n)} {ρ : BorderedWP.MarkedRepresentation P L}
    {U T X Y : Deck G.val → Mat} {a b : Deck G.val → ℝ → Mat}
    {B H : Deck G.val → Deck G.val → Square → Mat}

local notation "τ" => Goldman.tangent F

theorem turn_ends (ρ : Raw) (k : Fin d₀) (R : Cut D j)
    (hp : ∀ g ∈ ends R, Peripheral P g) :
    ∃ X, EndCondition ρ (ends R) (τ ρ k) X := by
  have hh (g : Word) : ∃ Z, g ∈ ends R → τ ρ k g = cob ρ Z g := by
    by_cases h : g ∈ ends R
    · obtain ⟨Z,hZ⟩ := peripheral_jet (hp g h) (tangent_along F ρ k g)
      rw [turn_zero] at hZ
      exact ⟨Z,fun _ => hZ⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose X hX using hh
  exact ⟨X,hX⟩

theorem turn_caps (ρ : Raw) (k : Fin d₀) (R : Cut D j)
    (hp : ∀ g ∈ ends R, Peripheral P g) :
    ∃ K, Caps ρ (τ ρ k) R (segment (τ ρ k)) K := by
  obtain ⟨X,hX⟩ := turn_ends F ρ k R hp
  exact ⟨_,fill_caps (straight (tangent_cocycle F ρ k)) hX⟩

theorem capped_contraction {R : Cut D j} (A : SL₂)
    (hA : NormalizesImageAxis ρ.val (D.axis j).deck A)
    (hc : Cocycle ρ U) (hu : pathData ρ U a B) (ht : pathData ρ (τ ρ j) b H)
    {I K : Word → Square → Mat} (hi : Caps ρ U R a I) (hk : Caps ρ (τ ρ j) R b K) :
    capped R B H I K = trace (U (D.axis j).deck) (generator A) := by
  obtain ⟨hy,hq⟩ := capped_pairing R hu ht hi hk
  have hx := (capped_pairing R ht hu hk hi).1
  have hz : τ ρ j + cob ρ 0 = τ ρ j := by
    have he : cob ρ 0 = 0 := by ext g; simp [cob]
    rw [he,add_zero]
  have hs := contraction F R hc hx A hA 0 (Y := fun g => K g (1,0)) (by rw [hz]; exact hy)
  rwa [hz,← hq] at hs

theorem cuff_stokes (hu : Regular u x) (v : V) (R : Cut D j)
    (hp : ∀ g ∈ ends R, Peripheral P g) :
    ∃ I K, Caps (u x) (velocity hu v) R (segment (velocity hu v)) I ∧
      Caps (u x) (τ (u x) j) R (segment (τ (u x) j)) K ∧
      capped R (simplex (u x) (velocity hu v)) (simplex (u x) (τ (u x) j)) I K =
        fderiv ℝ (cuff D j ∘ (Z₀)) x v := by
  obtain ⟨I,hi⟩ := peripheral_caps hu R hp v
  obtain ⟨K,hk⟩ := turn_caps F (u x) j R hp
  obtain ⟨A,_,hA⟩ := hu.axis F j
  have hc := velocity_cocycle hu v
  refine ⟨I,K,hi,hk,?_⟩
  rw [capped_contraction F _ hA.self_of_nhds hc (straight hc)
    (straight (tangent_cocycle F _ j)) hi hk,velocity_cuff F hu v _ _ hA.self_of_nhds]

theorem turn_stationary (ρ : Raw) (k j : Fin d₀) :
    ∃ A, NormalizesImageAxis ρ.val (D.axis j).deck A ∧
      trace (τ ρ k (D.axis j).deck) (generator A) = 0 := by
  have hu := turn_regular F ρ k
  obtain ⟨A,_,ha⟩ := hu.axis F j
  have hA := ha.self_of_nhds
  have hh := velocity_cuff F hu 1 j _ hA
  rw [turn_zero] at hA
  have he : cuff D j ∘ BorderedWP.toMarkedClass ∘ Holonomy.turn F ρ k =
      Function.const ℝ (cuff D j (toMarkedClass ρ)) := funext fun t =>
    (Origin.moved F (turn_moves F ρ k t)).2.1 j
  rw [he,fderiv_const] at hh
  exact ⟨A 0,hA,hh⟩

theorem cuff_twists_zero (ρ : Raw) (k : Fin d₀) {R : Cut D j}
    {I K : Word → Square → Mat} (hi : Caps ρ (τ ρ k) R (segment (τ ρ k)) I)
    (hk : Caps ρ (τ ρ j) R (segment (τ ρ j)) K) :
    capped R (simplex ρ (τ ρ k)) (simplex ρ (τ ρ j)) I K = 0 := by
  obtain ⟨A,hA,hh⟩ := turn_stationary F ρ k j
  have hc := tangent_cocycle F ρ k
  rw [capped_contraction F _ hA hc (straight hc) (straight (tangent_cocycle F _ j)) hi hk]
  exact hh

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
