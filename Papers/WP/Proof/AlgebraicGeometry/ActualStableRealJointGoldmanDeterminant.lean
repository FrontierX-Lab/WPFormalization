import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSurfaceData

/-! Direct comparison from determinant norms, developing maps, and horizontal flows. -/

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


def FamilyData (hr : 2 < 2 * g + n) (D : ReferencePants G P g)
    (J : Identification g C) (W : Index (families hr) → Model d₀ → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw, ∀ᶠ z in 𝓝 y,
    ∃ h : Smooth ((domains hr).curve i (complexify _ z)).prestable.projection,
      J.proj ((domains hr).curve i (complexify _ z)) h =
        forgetMarking P L (toMarkedClass (u z)) ∧
      𝓝 (toMarkedClass (u z)) ≤ Filter.map (BorderedWP.toMarkedClass ∘ u) (𝓝 z) ∧
      Regular u z ∧ LengthChart u z ∧ SurfaceData D C u z (Real.log ∘ W i)

variable {J : Identification g C}
    {W : Index (families hr) → Model (WP.dimension g n) → ℝ}

theorem family_norm (h : FamilyData hr D J W) : NormRealization hr W := by
  intro l y hy
  obtain ⟨v,hv⟩ := h l y hy
  obtain ⟨_,_,_,_,_,hs⟩ := hv.self_of_nhds
  exact surface_realization hs

theorem family_law {C : InversePrecompositionAction P (fun _ => 0) M}
    {J : Identification g C} (hn : DeterminantNorm hr W) (h : FamilyData hr D J W) :
    UniformizingLaw hr D J (realizedScalar hn (family_norm h)) := by
  let N := realizedScalar hn (family_norm h)
  have he (i) : Physical.Liouville.weight N i = Real.log ∘ W i :=
    scalar_weight hn (realized_symbols (family_norm h)) i
  intro l y hy
  obtain ⟨v,hv⟩ := h l y hy
  refine ⟨v,?_⟩
  filter_upwards [hv] with z hz
  obtain ⟨q,hq,ho,hr',hl,hs⟩ := hz
  refine ⟨q,hq,ho,hr',hl,?_⟩
  rw [← he] at hs
  exact surface_symbol hs

def DeterminantComparison (hr : 2 < 2 * g + n) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P (fun _ => 0) M
  ∃ (W : Index (families hr) → Model d₀ → ℝ) (J : Identification g C)
    (hn : DeterminantNorm hr W) (h : FamilyData hr (actualWPPants g n hr) J W),
    ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
      (realizedScalar hn (family_norm h)).Controlled i p

theorem goldman_of_determinant (h : DeterminantComparison hr) :
    GoldmanComparison hr (fun _ => 0) := by
  obtain ⟨W,J,hn,hf,hb⟩ := h
  exact goldman_of_uniformizing hr ⟨J,_,family_law hn hf,hb⟩

theorem positive_determinant
    (closed : ∀ (g : ℕ) (hs : WP.Stable g 0),
      0 < WP.dimension g 0 → DeterminantComparison hs)
    (marked : ∀ (g n : ℕ) (L : Fin (n + 1) → ℝ) (hs : WP.Stable g (n + 1)),
      (∀ i, 0 ≤ L i) → 0 < WP.dimension g (n + 1) → GoldmanComparison hs L) :
    PositiveApproximation := by
  refine positive_uniformizing ?_ marked
  intro g hs hd
  obtain ⟨W,J,hn,hf,hb⟩ := closed g hs hd
  exact ⟨J,_,family_law hn hf,hb⟩
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
