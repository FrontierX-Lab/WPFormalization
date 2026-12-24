import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvillePaired

/-! Determinant comparison using only values of the norm near the divisor. -/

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


open Pieces.Moving
open scoped Real

def SupportBounds (hr : 2 < 2 * g + n) (i : Index (families hr)) (p : V)
    (W : Model d₀ → ℝ) : Prop :=
  ∀ E : Poincare.Coordinates (smoothOpen hr i) p,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i →
      ∀ v, Paired (fun z => 2 * π ^ 2 * Real.log (W (c₀ z))) x (E.frame x v)
        (B * ‖v‖) (B * ‖v‖ ^ 2)

theorem controlled_of_support {W : Index (families hr) → Model d₀ → ℝ}
    (hn : DeterminantNorm hr W) (hw : NormRealization hr W) {p : V}
    (hp : ∀ x ∈ smoothOpen hr i, (realizedScalar hn hw).Positive i x)
    (hs : SupportBounds hr i p (W i)) : (realizedScalar hn hw).Controlled i p := by
  intro E
  obtain ⟨B,hB,he⟩ := hs E
  refine ⟨(4 * π)⁻¹ * (2 * B),by positivity,?_⟩
  filter_upwards [he] with z hz
  intro hu
  have hb (v) := paired_point (N := realizedScalar hn hw) hu hB (norm_nonneg v)
    (u := E.frame z v) (hz hu v)
  exact ⟨fun v => (hb v).1,levi_bound hu (hp z hu) (A := E.frame z) (fun v => (hb v).2)⟩

def SupportComparison (hr : 2 < 2 * g + n) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P (fun _ => 0) M
  ∃ (W : Index (families hr) → Model d₀ → ℝ) (J : Identification g C),
    DeterminantNorm hr W ∧ FamilyData hr (actualWPPants g n hr) J W ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → SupportBounds hr i p (W i)

theorem determinant_of_support (h : SupportComparison hr) : DeterminantComparison hr := by
  obtain ⟨W,J,hn,hf,hb⟩ := h
  have hp := (local_frames (frame_law_of_uniformizing (family_law hn hf))).2
  exact ⟨W,J,hn,hf,fun i p hq hs => controlled_of_support hn (family_norm hf) (hp i)
    (hb i p hq hs)⟩

theorem goldman_of_support (h : SupportComparison hr) : GoldmanComparison hr (fun _ => 0) :=
  goldman_of_determinant (determinant_of_support h)

theorem positive_support
    (closed : ∀ (g : ℕ) (hs : WP.Stable g 0),
      0 < WP.dimension g 0 → SupportComparison hs)
    (marked : ∀ (g n : ℕ) (L : Fin (n + 1) → ℝ) (hs : WP.Stable g (n + 1)),
      (∀ i, 0 ≤ L i) → 0 < WP.dimension g (n + 1) → GoldmanComparison hs L) :
    PositiveApproximation :=
  positive_determinant (fun g hs hd => determinant_of_support (closed g hs hd)) marked

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
