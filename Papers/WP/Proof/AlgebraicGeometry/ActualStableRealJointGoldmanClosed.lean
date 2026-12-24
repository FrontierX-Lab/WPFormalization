import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTiling

/-! Produce the physical Goldman agreement and positivity from a closed cut surface. -/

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


def ClosedCells (D : ReferencePants G P g) (φ : S.Index → Model d₀ × ℂ → ℝ)
    (hu : Regular u x) : Prop :=
  ∃ (p : V → Word → ℝ → Mat) (B : V → Word → Word → Square → Mat),
    (∀ v, pathData (u x) (velocity hu v) (p v) (B v)) ∧
    ∀ j : Fin d₀, ∃ (R : Cut D j) (s : ℝ),
      s * s = 1 ∧ ends R = [] ∧ Tiling S φ R s B

theorem periods (h : letI := S.finite; Hyperbolic S.curvature φ)
    (hc : ClosedCells S D φ hu) : PeriodCover S D φ hu := by
  obtain ⟨p,B,hp,hc⟩ := hc
  refine ⟨p,B,hp,fun j => ?_⟩
  obtain ⟨R,s,hs,he,ht⟩ := hc j
  refine ⟨R,s,hs,fun w => ⟨0,?_,fun v => ?_⟩⟩
  · simp [EndCondition,he]
  have hB (v : V) (a b : Word) := ((hp v).2 a b).1
  rw [relativeFlux,he,List.map_nil,List.sum_nil,sub_zero,compare S h hB ht,← mul_assoc,hs,one_mul]

def ClosedLaw (hr : 2 < 2 * g + n) (D : ReferencePants G P g)
    (J : Identification g C) (N : Scalar hr L) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw, ∀ᶠ z in 𝓝 y,
    ∃ h : Smooth ((domains hr).curve i (complexify _ z)).prestable.projection,
      J.proj ((domains hr).curve i (complexify _ z)) h =
        forgetMarking P L (toMarkedClass (u z)) ∧
      𝓝 (toMarkedClass (u z)) ≤ Filter.map (BorderedWP.toMarkedClass ∘ u) (𝓝 z) ∧
      ∃ (hu : Regular u z)
        (S : Relative.Symbol (Physical.Liouville.weight N i) (c₀ z))
        (φ : S.Index → Model d₀ × ℂ → ℝ),
          (letI := S.finite; Hyperbolic S.curvature φ) ∧ detected S φ ∧
          ∀ a : M.geometricAut, ClosedCells S D φ (regular_moved C a hu)

variable {J : Identification g C}

theorem actual (h : ClosedLaw hr D J N) :
    LocalLaw hr D J N ∧ ∀ i, ∀ x ∈ smoothOpen hr i, N.Positive i x := by
  constructor
  · intro l y hy
    obtain ⟨v,hv⟩ := h l y hy
    refine ⟨v,?_⟩
    filter_upwards [hv,(smooth_open hr l).eventually_mem hy] with z hz hs
    obtain ⟨g,hg,ho,hv,S,φ,he,_,hc⟩ := hz
    exact ⟨g,hg,ho,hv,fun a j => agreement S hs he (periods S he (hc a)) j⟩
  intro l y hy
  obtain ⟨v,hv⟩ := h l y hy
  obtain ⟨_,_,_,_,S,φ,he,hd,_⟩ := hv.self_of_nhds
  exact levi_positive S hy he hd

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
