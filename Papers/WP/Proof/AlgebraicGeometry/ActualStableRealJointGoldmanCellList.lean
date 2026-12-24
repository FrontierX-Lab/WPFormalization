import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFlowLift

/-! The actual list of cells for a cut, with both terms of the nonseparating strip. -/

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


open scoped UpperHalfPlane

variable {j : Fin (WP.dimension g n)}

def cells : Cut D j → Chain G
  | .inl R => R.left.chain ++ R.right.chain
  | .inr R =>
    let a := (D.axis j).deck
    let k := R.seam.stableLetter
    R.body.chain ++ [(1, a, k),(-1, k, returnEdge a k)]

theorem cells_total (R : Cut D j) (f : Word → Word → ℝ) :
    total f R = evaluate (cells R) f := by
  rcases R with R|R
  · simp [cells,total,evaluate]
  simp [cells,total,evaluate,strip]
  ring

theorem cells_sum (R : Cut D j) (f : Word → Word → ℝ) :
    total f R = ∑ k : Fin (cells R).length, ((cells R).get k).1 *
      f ((cells R).get k).2.1 ((cells R).get k).2.2 := by
  rw [cells_total,evaluate]
  have he := List.map_ofFn (f := (cells R).get)
    (g := fun t => t.1 * f t.2.1 t.2.2)
  rw [List.ofFn_get] at he
  rw [he,List.sum_ofFn]
  rfl

def Polygon {ι : Type} [Fintype ι] (W : ι → ℂ → ℝ) (Valid : ι → ℂ → (ℂ → ℂ) → Prop)
    (R : Cut D j) (s : ℝ) (ρ : Raw) (o : ℍ) : Prop :=
  let d := (cells R).length
  let B := fun k : Fin d => fan o (deckMap ρ) ((cells R).get k).2.1 ((cells R).get k).2.2
  ∃ (t : ℕ) (U : Fin d → ι → Fin t → Set ℂ) (q : Fin d → ι → Fin t → ℂ → ℂ)
    (σ : Fin d → ι → Fin t → ℝ),
    (∀ k l r, signed (U k l r) (q k l r) (σ k l r) ∧
      ∀ p ∈ U k l r, ∃ h : ℂ → ℂ,
        q k l r =ᶠ[𝓝 p] h ∘ B k ∘ Complex.measurableEquivRealProd ∧
          Valid l (B k (Complex.measurableEquivRealProd p)) h) ∧
    (∀ k, ∀ᵐ z : ℂ,
      (∑ l, ∑ r, localMass (U k l r) (q k l r) (W l) z =
        domain.indicator (fun _ => (1 : ℝ)) z) ∨
      rankDrop (B k) (Complex.measurableEquivRealProd z)) ∧
    (∀ l, ∀ᵐ z : ℂ, W l z ≠ 0 →
      ∑ k, ∑ r, ((cells R).get k).1 * oriented (U k l r) (q k l r) (σ k l r) z = s)

theorem tiling_of_polygon {Valid : S.Index → ℂ → (ℂ → ℂ) → Prop}
    {R : Cut D j} {s : ℝ} {ρ : Raw} {o : ℍ}
    (h : letI := S.finite; Polygon (wt S) Valid R s ρ o) :
    ChartTiling S Valid R s ρ o := by
  let _ := S.finite
  obtain ⟨t,U,q,σ,h₁,h₂,h₃⟩ := h
  exact ⟨(cells R).length,t,fun k => ((cells R).get k).2.1,fun k => ((cells R).get k).2.2,
    fun k => ((cells R).get k).1,U,q,σ,cells_sum R,h₁,h₂,h₃⟩
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
