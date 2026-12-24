import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleRealReadout

/-! Apply real period readouts and local frame ratios to all marking translates. -/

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

def MeasuredAtlas (hr : 2 < 2 * g + n) (F : ClassicalFNCoordinates D L)
    (J : Identification g C) (w : Index (families hr) → V → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw,
    (∀ᶠ z in 𝓝 y, Regular u z ∧ ∃ h, J.proj ((domains hr).curve i (c₀ z)) h =
      forgetMarking P L (toMarkedClass (u z))) ∧
      ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 y,
        let m := BorderedWP.move P L C b ∘ BorderedWP.toMarkedClass ∘ u
        ∃ T, RealReadout (w i) (measurements D m) T z ∧
          Aligned F m (angles T) z

theorem action_of_measured {w : Idx → V → ℝ} (ha : MeasuredAtlas hr F J w)
    (hw : ∀ i, ∀ y ∈ smoothOpen hr i, corrected hr J H i y = w i y) :
    ActionAtlas hr F J H := by
  intro i y hy
  obtain ⟨v,hv,ht⟩ := ha i y hy
  have he : localAction hr i H v =ᶠ[𝓝 y] w i := by
    filter_upwards [hv,(smooth_open hr i).eventually_mem hy] with z hz hs
    obtain ⟨_,q,hq⟩ := hz
    exact (corrected_chart J H hs hq).symm.trans (hw i z hs)
  refine ⟨v,hv,fun b => ?_⟩
  filter_upwards [ht b,eventually_eventually_nhds.mpr he] with z hz he'
  obtain ⟨t,ht',hθ⟩ := hz
  obtain ⟨A,hg⟩ := generated_of_readout (real_readout (real_congr ht' he')).1
  exact ⟨t,A,hg,hθ⟩

theorem measured_positive {w : Idx → V → ℝ} (ha : MeasuredAtlas hr F J w)
    (hw : ∀ i, ∀ y ∈ smoothOpen hr i, corrected hr J H i y = w i y)
    (hx : x ∈ smoothOpen hr i) :
    (actionScalar F (action_of_measured F ha hw)).Positive i x := by
  obtain ⟨v,hv,ht⟩ := ha i x hx
  have he : corrected hr J H i =ᶠ[𝓝 x] w i :=
    ((smooth_open hr i).eventually_mem hx).mono fun z hz => hw i z hz
  let b := mappingClassOf P M 1
  obtain ⟨t,ht,_⟩ := (ht b).self_of_nhds
  have hm := (represented_raw hv.self_of_nhds.1).move C b
  exact real_positive hx (real_congr ht he)
    (fun j => (hm.cuff_regular F j).differentiableAt one_ne_zero)

theorem chart_of_positive_action (ha : ActionAtlas hr F J H)
    (hp : ∀ i, ∀ y ∈ smoothOpen hr i, (actionScalar F ha).Positive i y) :
    ChartLaw hr D J (actionScalar F ha) := by
  intro l y hy
  obtain ⟨v,hv,ht⟩ := corrected_atlas F ha hy
  refine ⟨BorderedWP.toMarkedClass ∘ v,?_,fun b => ?_⟩
  · filter_upwards [hv] with z hz
    exact ⟨represented_raw hz.1,hz.2⟩
  filter_upwards [hv,ht b,(smooth_open hr l).eventually_mem hy] with z hz hb hs
  obtain ⟨T,A,hg,hθ⟩ := hb
  exact generated_hamiltonian F hs ((represented_raw hz.1).move C b) (hp l z hs) hg hθ

def MeasuredComparison (hr : 2 < 2 * g + n) (L : Fin n → ℝ) (hL : ∀ k, 0 ≤ L k) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  let F := actualWPStableFN g n hr L hL
  ∃ (J : Identification g C) (f : Index (families hr) → V → ℝ)
    (r : Fin n → Index (families hr) → V → ℝ),
    FrameSize hr (detLine (comparisons hr) (frames hr)) f ∧
      (∀ k, FrameSize hr (cotangent hr k) (r k)) ∧
      MeasuredAtlas hr F J (sizeWeight hr L f r) ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
        RatioAxes hr i p (f i) (fun k => r k i)

theorem holonomy_of_measured {hL : ∀ k, 0 ≤ L k} (h : MeasuredComparison hr L hL) :
    HolonomyComparison hr L := by
  obtain ⟨J,f,r,hf,hr',ha,hb⟩ := h
  obtain ⟨H,hw,_⟩ := descend_weight J (invariant_size hf hr')
  let F := actualWPStableFN g n hr L hL
  have hp := action_of_measured F ha hw
  let N := actionScalar F hp
  have hs (i) (x) (hx : x ∈ smoothOpen hr i) : N.Positive i x := measured_positive F ha hw hx
  exact ⟨J,N,chart_of_positive_action F hp hs,hs,fun i p hq hn =>
    controlled_ratios (hs i) (hw i) (hb i p hq hn)⟩

theorem positive_measured (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n)
    (hL : ∀ i, 0 ≤ L i), 0 < WP.dimension g n → MeasuredComparison hs L hL) :
    PositiveApproximation :=
  positive_holonomy fun g n L hs hL hd => holonomy_of_measured (h g n L hs hL hd)

theorem positive_marked_measured
    (closed : ∀ (g : ℕ) (hs : WP.Stable g 0), 0 < WP.dimension g 0 → DeterminantDiscs hs)
    (marked : ∀ (g n : ℕ) (L : Fin (n + 1) → ℝ) (hs : WP.Stable g (n + 1))
      (hL : ∀ i, 0 ≤ L i), 0 < WP.dimension g (n + 1) → MeasuredComparison hs L hL) :
    PositiveApproximation := by
  apply positive_holonomy
  intro g n L hs hL hd
  cases n with
  | zero =>
    apply holonomy_of_goldman hs L hL
    rw [show L = (fun _ => 0) from funext (fun i => Fin.elim0 i)]
    exact goldman_of_determinant (determinant_of_discs hd (closed g hs hd))
  | succ n => exact holonomy_of_measured (marked g n L hs hL hd)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
