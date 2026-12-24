import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanModuliCorrection

/-! Construct the scalar and the actual Hamiltonian lift from marked action values. -/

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


def localAction (hr : 2 < 2 * g + n) (i : Index (families hr))
    (H : M₀ → ℝ) (u : V → Raw) (z : V) :=
  (referenceMetrics hr).weight L i z + H (forgetMarking P L (toMarkedClass (u z)))

def ActionAt (f : V → ℝ) (m : V → X₀) (x : V) : Prop :=
  ∃ T A, Generated f (measurements D m) T A x ∧ Aligned F m (angles T) x

def ActionAtlas (hr : 2 < 2 * g + n) (F : ClassicalFNCoordinates D L)
    (J : Identification g C) (H : M₀ → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ u : V → Raw,
    (∀ᶠ z in 𝓝 y, Regular u z ∧ ∃ h, J.proj ((domains hr).curve i (c₀ z)) h =
      forgetMarking P L (toMarkedClass (u z))) ∧
      ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 y,
        ActionAt F (localAction hr i H u) (BorderedWP.move P L C b ∘ BorderedWP.toMarkedClass ∘ u) z

theorem action_congr {f q : V → ℝ} (h : ActionAt F f m x) (he : q =ᶠ[𝓝 x] f) :
    ActionAt F q m x := by
  obtain ⟨T,A,hg,ha⟩ := h
  refine ⟨T,A,?_,ha⟩
  filter_upwards [hg,he] with z hz he'
  rwa [he']

theorem corrected_atlas (h : ActionAtlas hr F J H) (hx : x ∈ smoothOpen hr i) :
    ∃ u : V → Raw, (∀ᶠ z in 𝓝 x, Regular u z ∧
      ∃ p, J.proj ((domains hr).curve i (c₀ z)) p = forgetMarking P L (toMarkedClass (u z))) ∧
      ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 x,
        ActionAt F (corrected hr J H i) (BorderedWP.move P L C b ∘
          BorderedWP.toMarkedClass ∘ u) z := by
  obtain ⟨v,hv,ha⟩ := h i x hx
  have he : corrected hr J H i =ᶠ[𝓝 x] localAction hr i H v := by
    filter_upwards [hv,(smooth_open hr i).eventually_mem hx] with z hz hs
    obtain ⟨_,q,hq⟩ := hz
    exact corrected_chart J H hs hq
  refine ⟨v,hv,fun b => ?_⟩
  filter_upwards [ha b,eventually_eventually_nhds.mpr he] with z hz he'
  exact action_congr F hz he'

def actionScalar (h : ActionAtlas hr F J H) : Scalar hr L where
  value := corrected hr J H
  smooth i x hx := by
    obtain ⟨u,_,ha⟩ := corrected_atlas F h hx
    obtain ⟨T,A,hg,_⟩ := (ha (mappingClassOf P M 1)).self_of_nhds
    exact generated_smooth hg
  transform a z hz := corrected_jump J H a hz

theorem action_chart (h : ActionAtlas hr F J H)
    (hp : ∀ i, ∀ x ∈ smoothOpen hr i, StrictCap (corrected hr J H i) x) :
    ChartLaw hr D J (actionScalar F h) := by
  intro l y hy
  obtain ⟨v,hv,ha⟩ := corrected_atlas F h hy
  refine ⟨BorderedWP.toMarkedClass ∘ v,?_,fun b => ?_⟩
  · filter_upwards [hv] with z hz
    exact ⟨represented_raw hz.1,hz.2⟩
  filter_upwards [hv,ha b,(smooth_open hr l).eventually_mem hy] with z hz hb hs
  obtain ⟨T,A,hg,hθ⟩ := hb
  have hpos : (actionScalar F h).Positive l z := positive_of_cap hs (hp _ _ hs)
  exact generated_hamiltonian F hs ((represented_raw hz.1).move C b) hpos hg hθ

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
