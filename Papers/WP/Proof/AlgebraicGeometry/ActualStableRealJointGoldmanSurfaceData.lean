import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCellList

/-! Raw developing data and the polygons of the actual marked representation. -/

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

def FibreFrames {ι : Type} [Fintype ι] (D : ReferencePants G P g)
    (C : InversePrecompositionAction P L M) (u : V → Raw)
    (K : Relative.Cover ι J₀ (c₀ x)) (φ : ι → Model d₀ × ℂ → ℝ) : Prop :=
  let W := fun l z => K.weight l l (c₀ x, z)
  ∃ (U : V → ℂ → ℝ → PSL2) (Valid : ι → ℂ → (ℂ → ℂ) → Prop),
    (∀ v a y, y ∈ half → ∀ᶠ t : ℝ in 𝓝 0,
      U v (deckMap (u x) a y) t = (u (x + t • v)).val.hom a * U v y t) ∧
    (∀ l p q, Valid l p q → locus K l (q p) ∧ DifferentiableAt ℝ q p ∧
      ∃ m : PSL2, ∀ v, ∃ A : ℝ × ℂ → SL₂, LocalFrame (U v) p A ∧ proj (A (0, p)) = m ∧
        HorizontalFlow J₀ (φ l) (c₀ v) (c₀ x) q p A) ∧
    (∀ p ∈ half, ∃ l q, 0 < W l (q p) ∧ Valid l p q) ∧
    ∀ a : M.geometricAut, ∃ o : ℍ, ∀ j : Fin d₀, ∃ (R : Cut D j) (s : ℝ),
      s * s = 1 ∧ ends R = [] ∧ Polygon W Valid R s (moved C a u x) o

theorem uniformizing_of_fibre
    (h : letI := S.finite; Hyperbolic S.curvature φ)
    (hf : letI := S.finite; FibreFrames D C u S.cover φ) : Uniformizing S D C φ u := by
  let _ := S.finite
  obtain ⟨U,V',he,hl,hp,ht⟩ := hf
  refine uniformizing_of_flow S h he hl hp ?_
  intro a
  obtain ⟨o,ho⟩ := ht a
  refine ⟨o,fun j => ?_⟩
  obtain ⟨R,s,hs,he,hr⟩ := ho j
  exact ⟨R,s,hs,he,tiling_of_polygon S hr⟩

def SurfaceData (D : ReferencePants G P g) (C : InversePrecompositionAction P L M)
    (u : V → Raw) (x : V) (w : Model d₀ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (K : Relative.Cover ι J₀ (c₀ x))
    (φ : ι → Model d₀ × ℂ → ℝ) (a : ι → Model d₀ × ℂ → ℂ)
    (σ τ : Relative.Field K) (c : Model d₀ → ℂ)
    (hs : ∀ i, ContDiff ℝ ∞ (φ i))
    (h : ∀ i z, locus K i z → Physical.Liouville.Charts (φ i) (a i) (c₀ x, z))
    (he : ∀ i j z, z ∈ (K.change i j).coord.source →
      Overlap (K.change i j).F (a i) (a j) (c₀ x, z)),
    (∀ i z, (c₀ x, z) ∈ tsupport (K.weight i i) →
      FrameMetric (φ i) (σ.val i) (c₀ x, z) ∨ FrameMetric (φ i) (τ.val i) (c₀ x, z)) ∧
    AnalyticAt ℂ c (c₀ x) ∧ c (c₀ x) ≠ 0 ∧
    (∀ᶠ y in 𝓝 (c₀ x),
      pairingWeight hs h he σ τ y = w y + Real.log (Complex.normSq (c y))) ∧
    (∀ i z, 0 ≤ K.weight i i (c₀ x, z)) ∧ FibreFrames D C u K φ

theorem surface_realization {w : Model d₀ → ℝ} (h : SurfaceData D C u x w) :
    PairingRealization w (c₀ x) := by
  obtain ⟨ι,t,K,φ,a,σ,τ,c,hs,h,he,hp,hc,hn,hw,hq,_⟩ := h
  exact ⟨ι,t,K,φ,a,σ,τ,c,hs,h,he,hp,hc,hn,hw,hq⟩

theorem surface_symbol (h : SurfaceData D C u x (Physical.Liouville.weight N i)) :
    ∃ (T : Relative.Symbol (Physical.Liouville.weight N i) (c₀ x))
      (ψ : T.Index → Model d₀ × ℂ → ℝ),
      (letI := T.finite; Hyperbolic T.curvature ψ) ∧
      (∀ l p, 0 ≤ wt T l p) ∧ Uniformizing T D C ψ u := by
  obtain ⟨ι,t,K,φ,a,σ,τ,c,hs,ha,he,hp,hc,hn,hw,hq,hf⟩ := h
  let _ := t
  have ht := transition_of_charts ha he
  let T := metricSymbol (h := Physical.Liouville.weight N i) hs ht (metric_sections hp) hc hn hw
  have hg := canonical_hyperbolic Relative.complex_square hs ht
    (fun i z hz => metric_of_chart (ha i z hz))
  exact ⟨T,φ,hg,hq,uniformizing_of_fibre T hg hf⟩
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
