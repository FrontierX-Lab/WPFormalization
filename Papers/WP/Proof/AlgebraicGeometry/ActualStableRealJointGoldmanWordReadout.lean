import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEntryWindow

/-! Build measured period data directly from projective observations of supported words. -/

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


local notation "up" => ((0,1,0,1) : Slot)
variable {Q R : Pair P L}


def WordReadout (D : ReferencePants G P g) (f : V → ℝ) (m : V → X₀) (x : V) : Prop :=
  ∃ (a b : I₀ → Pair P L) (s t : I₀ → Z → ℂ) (q : Model d₀ → ℂ),
    (∀ j, Around D j (a j) (b j)) ∧
    (∀ j, AnalyticAt ℂ (s j) (Δ x)) ∧ (∀ j, AnalyticAt ℂ (t j) (Δ x)) ∧
    AnalyticAt ℂ q (Δ x).2 ∧
    ∀ᶠ y in 𝓝 x, RealPeriods (measurements D m)
      (fun j => axialDistance (a j) (b j) ∘ m) y ∧
      (∀ j, s j (Δ y) = (axisSquare (a j) (m y) : ℂ) ∧
        t j (Δ y) = (upperSquare (a j) (b j) (m y) : ℂ)) ∧
      f y = 4 * Real.pi * (actionIntegral (Δ x).1 (fun j => complexLength (s j))
        (fun j => complexAngle (t j)) q (Δ y)).im

theorem measured_words {f : V → ℝ} (h : WordReadout D f m x) :
    ∃ T, RealReadout f (measurements D m) T x ∧ Aligned F m (angles T) x := by
  obtain ⟨a,b,s,t,q,ha,hs,ht,hq,he⟩ := h
  obtain ⟨U,W,hu,ho,hw,hx,h₁,h₂,h₃⟩ := entry_window F ha hs ht hq he.self_of_nhds.2.1
  refine ⟨fun j => complexAngle (t j),?_,axis_angles F ha
    (he.mono fun _ hy j => (hy.2.1 j).2)⟩
  refine ⟨U,W,(Δ x).1,fun j => complexLength (s j),q,hu,ho,hw,hx.1,hx,h₁,h₂,h₃,?_⟩
  filter_upwards [he,eventually_eventually_nhds.mpr he] with y hy hy'
  refine ⟨real_periods_congr hy.1 ?_,fun j => ⟨?_,?_⟩,hy.2.2⟩
  · filter_upwards [hy'] with z hz
    intro j
    exact (congrArg Complex.re (angle_value (ha j).1.1 (hz.2.1 j).2)).trans
      (Complex.ofReal_re _)
  · exact length_value F (ha j).1.2.1 (hy.2.1 j).1
  exact (congrArg Complex.im (angle_value (ha j).1.1 (hy.2.1 j).2)).trans
    (Complex.ofReal_im _)

def WordAtlas (hr : 2 < 2 * g + n) (D : ReferencePants G P g)
    (J : Identification g C) (w : Index (families hr) → V → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw,
    (∀ᶠ z in 𝓝 y, Regular u z ∧ ∃ h, J.proj ((domains hr).curve i (c₀ z)) h =
      forgetMarking P L (toMarkedClass (u z))) ∧
      ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 y,
        WordReadout D (w i) (BorderedWP.move P L C b ∘ BorderedWP.toMarkedClass ∘ u) z

theorem measured_of_words {w : Idx → V → ℝ} (h : WordAtlas hr D J w) :
    MeasuredAtlas hr F J w := by
  intro i y hy
  obtain ⟨v,hv,ht⟩ := h i y hy
  exact ⟨v,hv,fun b => (ht b).mono fun _ hz => measured_words F hz⟩

def WordComparison (hr : 2 < 2 * g + n) (L : Fin n → ℝ) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (J : Identification g C) (f : Index (families hr) → V → ℝ)
    (r : Fin n → Index (families hr) → V → ℝ),
    FrameSize hr (detLine (comparisons hr) (frames hr)) f ∧
      (∀ k, FrameSize hr (cotangent hr k) (r k)) ∧
      WordAtlas hr (actualWPPants g n hr) J (sizeWeight hr L f r) ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
        RatioAxes hr i p (f i) (fun k => r k i)

theorem word_comparison (hL : ∀ k, 0 ≤ L k) (h : WordComparison hr L) :
    MeasuredComparison hr L hL := by
  obtain ⟨J,f,r,hf,hr',ha,hb⟩ := h
  exact ⟨J,f,r,hf,hr',measured_of_words _ ha,hb⟩

theorem positive_words (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → WordComparison hs L) : PositiveApproximation :=
  positive_measured fun g n L hs hL hd => word_comparison hL (h g n L hs hL hd)

theorem positive_marked_words
    (closed : ∀ (g : ℕ) (hs : WP.Stable g 0), 0 < WP.dimension g 0 → DeterminantDiscs hs)
    (marked : ∀ (g n : ℕ) (L : Fin (n + 1) → ℝ) (hs : WP.Stable g (n + 1)),
      (∀ i, 0 ≤ L i) → 0 < WP.dimension g (n + 1) → WordComparison hs L) :
    PositiveApproximation :=
  positive_marked_measured closed fun g n L hs hL hd =>
    word_comparison hL (marked g n L hs hL hd)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
