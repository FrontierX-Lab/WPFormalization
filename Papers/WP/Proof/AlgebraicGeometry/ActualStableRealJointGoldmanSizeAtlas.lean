import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleRatioAxes

/-! Obtain comparison from local frame norms, real representations, and period readouts. -/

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

def SizeAtlas (hr : 2 < 2 * g + n) (F : ClassicalFNCoordinates D L)
    (J : Identification g C) (w : Index (families hr) → V → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw,
    (∀ᶠ z in 𝓝 y, Regular u z ∧ ∃ h, J.proj ((domains hr).curve i (c₀ z)) h =
      forgetMarking P L (toMarkedClass (u z))) ∧
      ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 y,
        let m := BorderedWP.move P L C b ∘ BorderedWP.toMarkedClass ∘ u
        ∃ T, FramedReadout (w i) (measurements D m) T z ∧
          Aligned F m (angles T) z

theorem periods_of_sizes {w : Idx → V → ℝ} (ha : SizeAtlas hr F J w)
    (hw : ∀ i, ∀ y ∈ smoothOpen hr i, corrected hr J H i y = w i y) :
    PeriodAtlas hr F J H := by
  intro i y hy
  obtain ⟨v,hv,ht⟩ := ha i y hy
  have he : localAction hr i H v =ᶠ[𝓝 y] w i := by
    filter_upwards [hv,(smooth_open hr i).eventually_mem hy] with z hz hs
    obtain ⟨_,q,hq⟩ := hz
    exact (corrected_chart J H hs hq).symm.trans (hw i z hs)
  refine ⟨v,hv,fun b => ?_⟩
  filter_upwards [ht b,eventually_eventually_nhds.mpr he] with z hz he'
  obtain ⟨t,ht',hθ⟩ := hz
  exact ⟨t,frame_congr ht' he',hθ⟩

def SizeComparison (hr : 2 < 2 * g + n) (L : Fin n → ℝ) (hL : ∀ k, 0 ≤ L k) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  let F := actualWPStableFN g n hr L hL
  ∃ (J : Identification g C) (f : Index (families hr) → V → ℝ)
    (r : Fin n → Index (families hr) → V → ℝ),
    FrameSize hr (detLine (comparisons hr) (frames hr)) f ∧
      (∀ k, FrameSize hr (cotangent hr k) (r k)) ∧
      SizeAtlas hr F J (sizeWeight hr L f r) ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
        RatioAxes hr i p (f i) (fun k => r k i)

theorem holonomy_of_sizes {hL : ∀ k, 0 ≤ L k} (h : SizeComparison hr L hL) :
    HolonomyComparison hr L := by
  obtain ⟨J,f,r,hf,hr',ha,hb⟩ := h
  obtain ⟨H,hw,_⟩ := descend_weight J (invariant_size hf hr')
  let F := actualWPStableFN g n hr L hL
  have hp := periods_of_sizes F ha hw
  let N := actionScalar F (atlas_of_periods F hp)
  have hs (i) (x) (hx : x ∈ smoothOpen hr i) : N.Positive i x := period_positive F hp hx
  exact ⟨J,N,period_chart F hp,hs,fun i p hq hn =>
    controlled_ratios (hs i) (hw i) (hb i p hq hn)⟩

theorem positive_sizes (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n)
    (hL : ∀ i, 0 ≤ L i), 0 < WP.dimension g n → SizeComparison hs L hL) :
    PositiveApproximation :=
  positive_holonomy fun g n L hs hL hd => holonomy_of_sizes (h g n L hs hL hd)

theorem positive_marked_sizes
    (closed : ∀ (g : ℕ) (hs : WP.Stable g 0), 0 < WP.dimension g 0 → DeterminantDiscs hs)
    (marked : ∀ (g n : ℕ) (L : Fin (n + 1) → ℝ) (hs : WP.Stable g (n + 1))
      (hL : ∀ i, 0 ≤ L i), 0 < WP.dimension g (n + 1) → SizeComparison hs L hL) :
    PositiveApproximation := by
  apply positive_holonomy
  intro g n L hs hL hd
  cases n with
  | zero =>
    apply holonomy_of_goldman hs L hL
    rw [show L = (fun _ => 0) from funext (fun i => Fin.elim0 i)]
    exact goldman_of_determinant (determinant_of_discs hd (closed g hs hd))
  | succ n => exact holonomy_of_sizes (marked g n L hs hL hd)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
