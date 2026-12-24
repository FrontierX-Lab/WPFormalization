import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPeripheral

/-! Straight representatives, existence of caps and independence of their choice. -/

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

def segment (U : Co) (g : Word) (t : ℝ) := t • U g

def simplex (ρ : Raw) (U : Co) (g k : Word) (p : Square) :=
  p.1 • (U g + p.2 • act (ρ.val.hom g) (U k))

theorem straight (h : Cocycle ρ U) : pathData ρ U (segment U) (simplex ρ U) := by
  constructor
  · intro g
    refine ⟨?_,by simp [segment],by simp [segment]⟩
    unfold segment
    fun_prop
  intro g k
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold simplex
    fun_prop
  · funext t
    simp [simplex,segment]
  · funext t
    simp [simplex,segment,move,map_smul]
  · funext t
    simp [simplex,segment,h g k]
  funext t
  simp [simplex]

def Caps (ρ : Raw) (U : Co) (R : Cut D j) (a : Word → ℝ → Mat)
    (I : Word → Square → Mat) :=
  ∀ g ∈ ends R, CapData (ρ.val.hom g) (U g) (a g) (I g)

theorem fill_caps {R : Cut D j} (hu : pathData ρ U a B) (hx : EndCondition ρ (ends R) U X) :
    Caps ρ U R a (fun g => cap (X g) (a g)) := by
  intro g hg
  exact conical (hu.1 g).1 (hu.1 g).2.1 (hu.1 g).2.2 (hx g hg)

theorem capped_independent {R : Cut D j} (hu : pathData ρ U a B) (ht : pathData ρ T b H)
    {I K : Word → Square → Mat} (hi : Caps ρ U R a I) (hk : Caps ρ T R b K)
    (hy : EndCondition ρ (ends R) T Y) :
    capped R B H I K = pairing R ρ U T Y := by
  obtain ⟨h₁,h₂⟩ := capped_pairing R hu ht hi hk
  rw [h₂,pairing,pairing]
  apply congrArg (fun z => interior ρ U T R - z)
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  exact primitive_independent ρ U T g _ _ _ (cap_end (hi g hg)) (h₁ g hg) (hy g hg)

theorem peripheral_caps (hu : Regular u x) (R : Cut D j)
    (hp : ∀ g ∈ ends R, Peripheral P g) (v : V) :
    ∃ I, Caps (u x) (velocity hu v) R (segment (velocity hu v)) I := by
  obtain ⟨X,hX⟩ := peripheral_ends hu v R hp
  exact ⟨_,fill_caps (straight (velocity_cocycle hu v)) hX⟩

theorem capped_explicit (R : Cut D j) (hu : Cocycle ρ U) (ht : Cocycle ρ T)
    (hx : EndCondition ρ (ends R) U X) (hy : EndCondition ρ (ends R) T Y) :
    pairing R ρ U T Y = capped R (simplex ρ U) (simplex ρ T)
      (fun g => cap (X g) (segment U g)) (fun g => cap (Y g) (segment T g)) :=
  (capped_independent (straight hu) (straight ht) (fill_caps (straight hu) hx)
    (fill_caps (straight ht) hy) hy).symm

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
