import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleBidisc

/-! Assembly with finitely many oscillation estimates in each adapted boundary frame. -/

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


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


local notation "M₀" => BorderedWP.Moduli P L
variable {J : Identification g C} {H : BorderedWP.Moduli P L → ℝ}


def PolarizedComparison (hr : 2 < 2 * g + n) (L : Fin n → ℝ) (hL : ∀ k, 0 ≤ L k) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  let F := actualWPStableFN g n hr L hL
  ∃ (J : Identification g C) (H : BorderedWP.Moduli P L → ℝ),
    IntegralAtlas hr F J H ∧
    (∀ i, ∀ x ∈ smoothOpen hr i, StrictCap (corrected hr J H i) x) ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
        PolarizedBoundary hr i p (corrected hr J H i)

theorem holonomy_of_polarized {hL : ∀ k, 0 ≤ L k} (h : PolarizedComparison hr L hL) :
    HolonomyComparison hr L := by
  obtain ⟨J,H,hg,hp,hb⟩ := h
  let F := actualWPStableFN g n hr L hL
  have ha := action_of_integral F hg
  let N := actionScalar F ha
  have hs (i) (x) (hx : x ∈ smoothOpen hr i) : N.Positive i x := positive_of_cap hx (hp i x hx)
  exact ⟨J,N,action_chart F ha hp,hs,fun i p hq hn =>
    controlled_polar (hs i) (hb i p hq hn)⟩

theorem positive_polarized (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n)
    (hL : ∀ i, 0 ≤ L i), 0 < WP.dimension g n → PolarizedComparison hs L hL) :
    PositiveApproximation :=
  positive_holonomy fun g n L hs hL hd => holonomy_of_polarized (h g n L hs hL hd)

open scoped Real

def DeterminantDiscs (hr : 2 < 2 * g + n) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P (fun _ => 0) M
  ∃ (W : Index (families hr) → Model d₀ → ℝ) (J : Identification g C),
    DeterminantNorm hr W ∧ TestedFamily hr (actualWPPants g n hr) J W ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
        PolarizedBoundary hr i p (fun x => 2 * π ^ 2 * Real.log (W i (c₀ x)))

theorem determinant_of_discs (hd : 0 < d₀) (h : DeterminantDiscs hr) :
    DeterminantComparison hr := by
  obtain ⟨W,J,hn,ht,hb⟩ := h
  let F := actualWPStableFN g n hr (fun _ => 0) (fun _ => le_rfl)
  have hf := family_of_test F hd ht
  have hp := (local_frames (frame_law_of_uniformizing (family_law hn hf))).2
  exact ⟨W,J,hn,hf,fun i p hq hs => controlled_polar (hp i) (hb i p hq hs)⟩

theorem positive_bidisc
    (closed : ∀ (g : ℕ) (hs : WP.Stable g 0), 0 < WP.dimension g 0 → DeterminantDiscs hs)
    (marked : ∀ (g n : ℕ) (L : Fin (n + 1) → ℝ) (hs : WP.Stable g (n + 1))
      (hL : ∀ i, 0 ≤ L i), 0 < WP.dimension g (n + 1) → PolarizedComparison hs L hL) :
    PositiveApproximation := by
  apply positive_holonomy
  intro g n L hs hL hd
  cases n with
  | zero =>
    apply holonomy_of_goldman hs L hL
    rw [show L = (fun _ => 0) from funext (fun i => Fin.elim0 i)]
    exact goldman_of_determinant (determinant_of_discs hd (closed g hs hd))
  | succ n => exact holonomy_of_polarized (marked g n L hs hL hd)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
