import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEquivariance

/-! Frame variations on the lifted compact surface suffice for Goldman comparison. -/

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

def FrameLaw (hr : 2 < 2 * g + n) (D : ReferencePants G P g)
    (J : Identification g C) (N : Scalar hr L) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw, ∀ᶠ z in 𝓝 y,
    ∃ h : Smooth ((domains hr).curve i (complexify _ z)).prestable.projection,
      J.proj ((domains hr).curve i (complexify _ z)) h =
        forgetMarking P L (toMarkedClass (u z)) ∧
      𝓝 (toMarkedClass (u z)) ≤ Filter.map (BorderedWP.toMarkedClass ∘ u) (𝓝 z) ∧
      Regular u z ∧
      ∃ (S : Relative.Symbol (Physical.Liouville.weight N i) (c₀ z))
        (φ : S.Index → Model d₀ × ℂ → ℝ),
          (letI := S.finite; Hyperbolic S.curvature φ) ∧ detected S φ ∧
          ∀ a : M.geometricAut, EquivariantAtlas S D φ (moved C a u)

variable {J : Identification g C}

theorem local_frames (h : FrameLaw hr D J N) :
    LocalLaw hr D J N ∧ ∀ i, ∀ x ∈ smoothOpen hr i, N.Positive i x := by
  constructor
  · intro l y hy
    obtain ⟨v,hv⟩ := h l y hy
    refine ⟨v,?_⟩
    filter_upwards [hv,(smooth_open hr l).eventually_mem hy] with z hz hs
    obtain ⟨g,hg,ho,hv,S,φ,he,_,hc⟩ := hz
    exact ⟨g,hg,ho,hv,fun a => agreement_of_variation S hs he (hc a)⟩
  intro l y hy
  obtain ⟨v,hv⟩ := h l y hy
  obtain ⟨_,_,_,_,S,φ,he,hd,_⟩ := hv.self_of_nhds
  exact levi_positive S hy he hd

variable (hr)

def FrameComparison (L : Fin n → ℝ) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (J : Identification g C) (N : Scalar hr L),
    FrameLaw hr (actualWPPants g n hr) J N ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → N.Controlled i p

theorem goldman_of_frames {L : Fin n → ℝ} (h : FrameComparison hr L) :
    GoldmanComparison hr L := by
  obtain ⟨J,N,hc,hb⟩ := h
  obtain ⟨hl,hp⟩ := local_frames hc
  exact ⟨J,N,hl,hp,hb⟩
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
