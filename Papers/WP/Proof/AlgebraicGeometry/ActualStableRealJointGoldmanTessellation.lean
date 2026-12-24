import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPatch

/-! One lifted atlas controls all changes of marking on the upper half-plane. -/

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

def Tessellation (φ : S.Index → Model d₀ × ℂ → ℝ)
    {j : Fin d₀} (R : Cut D j) (s : ℝ)
    (ρ : Raw) (o : ℍ) (Z : V → ℂ → Mat) : Prop :=
  let T := fan o (deckMap ρ)
  letI := S.finite
  ∃ (d t : ℕ) (a b : Fin d → Word) (c : Fin d → ℝ)
    (U : Fin d → S.Index → Fin t → Set ℂ) (q : Fin d → S.Index → Fin t → ℂ → ℂ)
    (σ : Fin d → S.Index → Fin t → ℝ),
    (∀ f, total f R = ∑ k, c k * f (a k) (b k)) ∧
    (∀ k l r, signed (U k l r) (q k l r) (σ k l r) ∧
      ∀ p ∈ U k l r, ∃ h : ℂ → ℂ,
        let B := T (a k) (b k)
        q k l r =ᶠ[𝓝 p] h ∘ B ∘ Complex.measurableEquivRealProd ∧
          Patch S φ Z l (B (Complex.measurableEquivRealProd p)) h) ∧
    (∀ k, ∀ᵐ z : ℂ,
      (∑ l, ∑ r, localMass (U k l r) (q k l r) (wt S l) z =
        domain.indicator (fun _ => (1 : ℝ)) z) ∨
      rankDrop (T (a k) (b k)) (Complex.measurableEquivRealProd z)) ∧
    (∀ l, ∀ᵐ z : ℂ, wt S l z ≠ 0 →
      ∑ k, ∑ r, c k * oriented (U k l r) (q k l r) (σ k l r) z = s)


variable {Z : RealModel (WP.dimension g n) → ℂ → Mat} {o : ℍ}

theorem tessellation_atlas {j : Fin d₀} {R : Cut D j} {s : ℝ} {ρ : Raw}
    (h : Tessellation S φ R s ρ o Z) :
    CellAtlas S φ R s (fan o (deckMap ρ)) (fun v => fderiv ℝ (Z v)) := by
  let _ := S.finite
  obtain ⟨d,t,a,b,c,U,q,σ,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨d,t,a,b,c,U,q,σ,h₁,?_,h₃,h₄⟩
  intro k l r
  refine ⟨(h₂ k l r).1,?_⟩
  intro p hp
  obtain ⟨h,he,hh⟩ := (h₂ k l r).2 p hp
  exact patch_pullback S ((marked_regions ρ o).2.2.2.2.2 (a k) (b k)).1 he hh

theorem all_markings (a : M.geometricAut)
    (hZ : ∀ v, ContDiffOn ℝ ∞ (Z v) half ∧ Variation u x v half (deckMap (u x)) (Z v))
    (ht : ∀ j : Fin d₀, ∃ (R : Cut D j) (s : ℝ),
      s * s = 1 ∧ ends R = [] ∧ Tessellation S φ R s (moved C a u x) o Z) :
    EquivariantAtlas S D φ (moved C a u) := by
  let ρ := moved C a u x
  let δ := deckMap ρ
  refine ⟨half,o,δ,chord o δ,fan o δ,Z,marked_regions ρ o,
    fun v => ⟨(hZ v).1,remark a (hZ v).2⟩,fun j => ?_⟩
  obtain ⟨R,s,hs,he,ha⟩ := ht j
  exact ⟨R,s,hs,he,tessellation_atlas S ha⟩
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
