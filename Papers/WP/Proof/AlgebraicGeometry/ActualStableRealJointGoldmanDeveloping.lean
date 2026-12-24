import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCellAtlas

/-! Normalized primitives and closed-cell boundary data from a developing differential. -/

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


def Developing (D : ReferencePants G P g) (φ : S.Index → Model d₀ × ℂ → ℝ)
    (hu : Regular u x) : Prop :=
  ∃ (U : Set ℂ) (o : ℂ) (δ : Word → ℂ → ℂ) (γ : Word → ℝ → ℂ)
    (T : Word → Word → Square → ℂ) (Ω : V → ℂ → ℂ →L[ℝ] Mat),
    Regions U o δ γ T ∧
    (∀ v, ContDiffOn ℝ ∞ (Ω v) U ∧
      (∀ y ∈ U, Parallel (Ω v) (c₀ x) (basePair J₀ (c₀ v)) y) ∧
      (∀ g y, y ∈ U → ∀ w, Ω v (δ g y) (fderiv ℝ (δ g) y w) =
        act ((u x).val.hom g) (Ω v y w)) ∧
      (∀ g, period (Ω v) (γ g) = velocity hu v g)) ∧
    ∀ j : Fin d₀, ∃ (R : Cut D j) (s : ℝ),
      s * s = 1 ∧ ends R = [] ∧ CellAtlas S φ R s T Ω

theorem cells_of_developing (h : Developing S D φ hu) : ClosedCells S D φ hu := by
  obtain ⟨U,o,δ,γ,T,Ω,hrg,hω,hc⟩ := h
  choose H h₀ hs hd using fun v =>
    primitive_exists hrg.1 hrg.2.1 (hω v).1 (hω v).2.1 o
  refine ⟨fun v g => H v ∘ γ g,fun v g k => H v ∘ T g k,
    fun v => normalized _ _ hrg (hs v) (hd v) (h₀ v)
      (hω v).2.2.1 (hω v).2.2.2,fun l => ?_⟩
  obtain ⟨R,s,ha,he,ht⟩ := hc l
  refine ⟨R,s,ha,he,tiling_of_atlas S hd ?_ ht⟩
  intro a b
  obtain ⟨hs,hm,_⟩ := hrg.2.2.2.2.2 a b
  exact ⟨hs,hm⟩
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
