import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNScalarRegular

/-! The remaining analytic comparison in terms of normalized scalar potentials. -/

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

namespace Identification

def ByPotentials (J : Identification g C) (N : Scalar hr L) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i,
    ∃ u : V → BorderedWP.MarkedClass P L, ContinuousAt u y ∧
      (∀ᶠ z in 𝓝 y, ∃ h, J.proj ((domains hr).curve i (complexify _ z)) h =
        BorderedWP.forgetMarking P L (u z)) ∧
      ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 y,
        N.TwistEquations i z (coordinates F C u b)

theorem coordinates_of_potentials (J : Identification g C) (N : Scalar hr L)
    (h : J.ByPotentials hr F N) (hp : ∀ i, ∀ x ∈ smoothOpen hr i, N.Positive i x)
    {m : ℕ} (W : (domains hr).FiniteCover m) :
    J.InCoordinates hr F W (fun k => N.metrics.curvature L (W.piece k).target) := by
  intro k y hy
  obtain ⟨u,hc,hu,hT⟩ := h _ y hy
  refine ⟨u,hc,hu,fun b => ?_⟩
  filter_upwards [hT b,(smooth_open hr _).eventually_mem hy] with z ht hz
  exact N.regular _ hz _ (hp _ z hz) ht

end Identification

def ScalarComparison (L : Fin n → ℝ) : Prop :=
  let P := actualWPPeripheral g n hr
  let M := actualGeometricMarkingGroup P
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L M
  ∃ (F : BorderedWP.ClassicalFNCoordinates (actualWPPants g n hr) L)
    (J : Identification g C) (N : Scalar hr L),
    J.ByPotentials hr F N ∧ (∀ i, ∀ x ∈ smoothOpen hr i, N.Positive i x) ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → N.Controlled i p

theorem moderate_of_scalar (L : Fin n → ℝ) (h : ScalarComparison hr L) :
    ModerateComparison hr L := by
  obtain ⟨F,J,N,hc,hp,hm⟩ := h
  let _ := actual_compact hr
  obtain ⟨m,⟨W⟩⟩ := (domains hr).finite_cover (comparisons hr)
  exact ⟨F,J,m,W,N.metrics,J.coordinates_of_potentials hr F N hc hp W,fun i p h₁ h₂ =>
    N.moderate _ p (hm _ p ((W.piece i).inside h₁) h₂)⟩

theorem positive_scalar (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → ScalarComparison hs L) :
    PositiveApproximation :=
  positive_moderate fun g n L hs hL hd => moderate_of_scalar hs L (h g n L hs hL hd)

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
