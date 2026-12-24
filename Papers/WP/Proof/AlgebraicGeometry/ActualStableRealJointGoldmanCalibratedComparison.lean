import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRatioReadout

/-! Use one reference section for every chart and every marking translate. -/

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


def RatioAtlas (hr : 2 < 2 * g + n) (F : ClassicalFNCoordinates D L)
    (J : Identification g C) (w : Index (families hr) → V → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ m : V → X₀,
    (∀ᶠ z in 𝓝 y, ∃ h, J.proj ((domains hr).curve i (c₀ z)) h =
      forgetMarking P L (m z)) ∧
      ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 y,
        RatioReadout F (w i) (BorderedWP.move P L C b ∘ m) z

theorem ratio_identity {f : V → ℝ}
    (h : ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 x,
      RatioReadout F f (BorderedWP.move P L C b ∘ m) z) :
    RatioReadout F f m x := by
  let _ := C.action
  have he : BorderedWP.move P L C 1 ∘ m = m := funext fun _ => one_smul _ _
  have hh := (h 1).self_of_nhds
  rwa [he] at hh


theorem ratio_potentials {w : Idx → V → ℝ} (ha : RatioAtlas hr F J w)
    (hw : InvariantDifference hr L w) :
    ∃ N : Scalar hr L, J.ByPotentials hr F N ∧
      (∀ i, ∀ y ∈ smoothOpen hr i, N.Positive i y) ∧
      ∀ i, ∀ y ∈ smoothOpen hr i, N.value i y = w i y := by
  obtain ⟨H,hH,_⟩ := descend_weight J hw
  have he (i) (y) (hy : y ∈ smoothOpen hr i) : corrected hr J H i =ᶠ[𝓝 y] w i :=
    ((smooth_open hr i).eventually_mem hy).mono fun _ hz => hH i _ hz
  let N : Scalar hr L :=
    { value := corrected hr J H
      transform := corrected_jump J H
      smooth := by
        intro i y hy
        obtain ⟨v,_,hv⟩ := ha i y hy
        exact (intrinsic_smooth_weight F
          (ratio_readout F (ratio_identity F hv))).congr_of_eventuallyEq
          (he i y hy) }
  refine ⟨N,?_,?_,hH⟩
  · intro i y hy
    obtain ⟨v,hv,hb⟩ := ha i y hy
    refine ⟨v,ratio_continuous F (ratio_identity F hb),hv,fun b => ?_⟩
    filter_upwards [hb b,(smooth_open hr i).eventually_mem hy] with z hz hs
    exact (ratio_equations F (N := N) hs hz (he i z hs)).2
  intro i y hy
  obtain ⟨v,_,hb⟩ := ha i y hy
  exact (ratio_equations F (N := N) hy (ratio_identity F hb) (he i y hy)).1

def CalibratedComparison (hr : 2 < 2 * g + n) (L : Fin n → ℝ) (hL : ∀ k, 0 ≤ L k) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  let F := actualWPStableFN g n hr L hL
  ∃ (σ : PositiveInternalCuffLengths g n → BorderedWP.MarkedClass P L)
    (hσ : WaistSection (actualWPPants g n hr) σ) (J : Identification g C)
    (f : Index (families hr) → V → ℝ)
    (r : Fin n → Index (families hr) → V → ℝ),
    FrameSize hr (detLine (comparisons hr) (frames hr)) f ∧
      (∀ k, FrameSize hr (cotangent hr k) (r k)) ∧
      RatioAtlas hr (sectionFN F hσ) J (sizeWeight hr L f r) ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
        RatioAxes hr i p (f i) (fun k => r k i)


theorem scalar_of_calibrated {hL : ∀ k, 0 ≤ L k} (h : CalibratedComparison hr L hL) :
    ScalarComparison hr L := by
  obtain ⟨σ,hσ,J,f,r,hf,hr',ha,hb⟩ := h
  let F := actualWPStableFN g n hr L hL
  obtain ⟨N,hq,hp,hw⟩ := ratio_potentials (sectionFN F hσ) ha (invariant_size hf hr')
  exact ⟨sectionFN F hσ,J,N,hq,hp,fun i p hy hn =>
    controlled_ratios (hp i) (hw i) (hb i p hy hn)⟩

theorem positive_calibrated (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n)
    (hL : ∀ i, 0 ≤ L i), 0 < WP.dimension g n → CalibratedComparison hs L hL) :
    PositiveApproximation :=
  positive_scalar fun g n L hs hL hd => scalar_of_calibrated (h g n L hs hL hd)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
