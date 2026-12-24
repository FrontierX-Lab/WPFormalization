import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanIntrinsicCoordinates

/-! Obtain differentiability and continuity on marked classes from the two finite entry lists. -/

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


open scoped ComplexConjugate
variable {a b : Fin (WP.dimension g n) → Pair P L}


def IntrinsicReadout (f : V → ℝ) (m : V → X₀) (x : V) : Prop :=
  ∃ (s t : I₀ → Z → ℂ) (q : Model d₀ → ℂ),
    (∀ j, AnalyticAt ℂ (s j) (Δ x)) ∧ (∀ j, AnalyticAt ℂ (t j) (Δ x)) ∧
    AnalyticAt ℂ q (Δ x).2 ∧
    ∀ᶠ y in 𝓝 x, ProbePeriods D (leftProbe F) (rightProbe F) m y ∧
      (∀ j, s j (Δ y) = (axisSquare (leftProbe F j) (m y) : ℂ) ∧
        t j (Δ y) = (upperSquare (leftProbe F j) (rightProbe F j) (m y) : ℂ)) ∧
      f y = 4 * Real.pi * (actionIntegral (Δ x).1 (fun j => complexLength (s j))
        (fun j => complexAngle (t j)) q (Δ y)).im

theorem intrinsic_readout {f : V → ℝ} (h : IntrinsicReadout F f m x) :
    ∃ T, RealReadout f (measurements D m) T x ∧
      angles T =ᶠ[𝓝 x] axialList (leftProbe F) (rightProbe F) ∘ m := by
  obtain ⟨s,t,q,hs,ht,hq,he⟩ := h
  have ha := probes_around F
  obtain ⟨U,W,hu,ho,hw,hx,h₁,h₂,h₃⟩ := entry_window F ha hs ht hq he.self_of_nhds.2.1
  refine ⟨fun j => complexAngle (t j),?_,?_⟩
  · refine ⟨U,W,(Δ x).1,fun j => complexLength (s j),q,hu,ho,hw,hx.1,hx,h₁,h₂,h₃,?_⟩
    filter_upwards [he,eventually_eventually_nhds.mpr he] with y hy hy'
    refine ⟨real_periods_congr hy.1 ?_,fun j => ⟨?_,?_⟩,hy.2.2⟩
    · filter_upwards [hy'] with z hz
      intro j
      exact (congrArg Complex.re (angle_value (ha j).1.1 (hz.2.1 j).2)).trans
        (Complex.ofReal_re _)
    · exact length_value F (ha j).1.2.1 (hy.2.1 j).1
    exact (congrArg Complex.im (angle_value (ha j).1.1 (hy.2.1 j).2)).trans
      (Complex.ofReal_im _)
  filter_upwards [he] with y hy
  funext j
  exact (congrArg Complex.re (angle_value (ha j).1.1 (hy.2.1 j).2)).trans (Complex.ofReal_re _)

theorem measurements_regular {f : V → ℝ} (h : RealReadout f (measurements D m) T x) :
    (∀ j, ContDiffAt ℝ 1 (cuff D j ∘ m) x) ∧ ContDiffAt ℝ 1 (angles T) x := by
  obtain ⟨U,W,a,p,q,_,_,_,_,hx,hp,ht,_,he⟩ := h
  constructor
  · intro j
    have hc : ContDiffAt ℝ 1 (realPart (p j)) x :=
      (parts_smooth (hp _ hx j)).1.of_le (by simp)
    apply hc.congr_of_eventuallyEq
    filter_upwards [he] with z hz
    rw [Physical.Liouville.realPart,(hz.2.1 j).1,Complex.ofReal_re]
    rfl
  exact contDiffAt_pi.mpr fun j => (parts_smooth (ht _ hx j)).1.of_le (by simp)

theorem intrinsic_continuous {f : V → ℝ} (h : IntrinsicReadout F f m x) :
    ContinuousAt m x := by
  obtain ⟨T,ht,he⟩ := intrinsic_readout F h
  obtain ⟨hl,hs⟩ := measurements_regular ht
  have hc : ContinuousAt (fun z => ((intrinsicFN F).chart (m z)).val) x := by
    have hw : ContinuousAt (waist D ∘ m) x :=
      (contDiffAt_pi.mpr (fun j => hl j)).continuousAt
    have ha := hs.continuousAt.congr he
    apply (hw.prodMk ha).congr
    filter_upwards with z
    rw [Function.comp_apply,waist_chart F]
    rfl
  have hc' : ContinuousAt ((intrinsicFN F).chart ∘ m) x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hc
  exact (intrinsicFN F).chart.isInducing.continuousAt_iff.mpr hc'

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
