import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanHalfPlane

/-! One family of frame variations works simultaneously for every change of marking. -/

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

variable {Z : RealModel (WP.dimension g n) → ℂ → Mat}

theorem remark {v : V} (a : M.geometricAut)
    (h : Variation u x v half (deckMap (u x)) (Z v)) :
    Variation (moved C a u) x v half (deckMap (moved C a u x)) (Z v) := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨A,hA,fun g => he (a.val.symm g)⟩

def Patch (φ : S.Index → Model d₀ × ℂ → ℝ) (Z : V → ℂ → Mat)
    (l : S.Index) (p : ℂ) (q : ℂ → ℂ) : Prop :=
  DifferentiableAt ℝ q p ∧ ∃ m : PSL2, ∀ v w, fderiv ℝ (Z v) p w =
    act m (deformation J₀ (φ l) (c₀ v) (c₀ x, q p) (fderiv ℝ q p w))

theorem patch_develops
    (hZ : ∀ v, ContDiffOn ℝ ∞ (Z v) half ∧ Variation u x v half (deckMap (u x)) (Z v))
    (h : ∀ p ∈ half, ∃ l q, 0 < wt S l (q p) ∧ Patch S φ Z l p q) :
    Lifted S φ u := by
  intro v
  refine ⟨half,UpperHalfPlane.I,deckMap (u x),Z v,(hZ v).2,
    half_convex,half_open,UpperHalfPlane.I.im_pos,fun a => mobius_mem _,
    (hZ v).1.differentiableOn (by simp),?_⟩
  intro y hy
  obtain ⟨l,q,hw,_,m,he⟩ := h y hy
  exact ⟨l,q y,m,fderiv ℝ q y,hw,he v⟩

theorem patch_pullback {l : S.Index} {q h : ℂ → ℂ} {T : Square → ℂ} {p : ℂ}
    (ht : ContDiff ℝ ∞ T) (he : q =ᶠ[𝓝 p] h ∘ T ∘ Complex.measurableEquivRealProd)
    (hp : Patch S φ Z l (T (Complex.measurableEquivRealProd p)) h) :
    ∃ m : PSL2, ∀ v w, fderiv ℝ (Z v) (T (Complex.measurableEquivRealProd p))
      (fderiv ℝ T (Complex.measurableEquivRealProd p) (Complex.measurableEquivRealProd w)) =
      act m (deformation J₀ (φ l) (c₀ v) (c₀ x, q p) (fderiv ℝ q p w)) := by
  obtain ⟨hh,m,hm⟩ := hp
  let A : ℂ →L[ℝ] Square := Complex.reCLM.prod Complex.imCLM
  have hT := ((ht.differentiable (by simp) (A p)).hasFDerivAt).comp p A.hasFDerivAt
  have hq := (hh.hasFDerivAt.comp p hT).congr_of_eventuallyEq he
  refine ⟨m,fun v w => ?_⟩
  rw [he.self_of_nhds,hq.fderiv]
  exact hm v _
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
