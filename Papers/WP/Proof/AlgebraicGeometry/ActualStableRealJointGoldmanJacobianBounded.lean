import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanBoundedCurrent

/-! The signed Fenchel–Nielsen Jacobian identifies the bounded class in complex dimension one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open SmoothCurves
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr
local notation "C₁" => actualBorderedInversePrecompositionAction (P₀) 0
  (actualGeometricMarkingGroup (P₀))
local notation "F₁" => actualWPStableFN g n hr 0 (fun _ => le_rfl)

theorem jacobian_bounded_cuff (hd : d₀ = 1) (J : Identification g (C₁))
    {f : Idx → V → ℝ} (hf : InvariantDifference hr 0 f)
    (hs : ∀ i, ∀ x ∈ smoothOpen hr i, ContDiffAt ℝ ∞ (f i) x)
    (ha : ∀ i, ∀ y ∈ smoothOpen hr i, ∃ q : V → BorderedWP.MarkedClass (P₀) 0,
      ∀ᶠ z in 𝓝 y, (∃ h, J.proj ((domains hr).curve i (complexify _ z)) h =
        BorderedWP.forgetMarking (P₀) 0 (q z)) ∧
        ContDiffAt ℝ 1 (coords (intrinsicFN (F₁)) ∘ q) z ∧
        0 < leviCoefficient (f i) z ∧
        leviCoefficient (f i) z = fnJacobian (intrinsicFN (F₁)) q z)
    (hb : ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖f i x‖ ≤ B) :
    HasCuffClass hr (cohomologyData g n) := by
  rw [cohomologyData_stable hr]
  apply stableData_cuff_class
  let N := scalarFromDifference hf hs
  let U := N.metrics.connections.potential 0
  have hp (i) (y) (hy : y ∈ smoothOpen hr i) : N.Positive i y := by
    obtain ⟨q, hq⟩ := ha i y hy
    obtain ⟨_, _, he, hc⟩ := hq.self_of_nhds
    exact (levi_signed _ (N := N) hd hy he hc).1
  refine single_cuff_class hd J (fun i => extDeriv (U.form i)) (bounded_current N hp hb) ?_
  intro i y hy
  obtain ⟨q, hq⟩ := ha i y hy
  refine ⟨q, ?_⟩
  filter_upwards [hq, (smooth_open hr i).eventually_mem hy] with z hz h
  obtain ⟨hπ, hc, he, hj⟩ := hz
  refine ⟨(single_represented_iff (F₁) hd).mpr hc, hπ, fun v w => ?_⟩
  rw [show U = N.metrics.connections.potential 0 from rfl, N.metrics.connections.derivative 0 i h]
  exact (N.curvature_apply i h v w).trans ((levi_signed _ (N := N) hd h he hj).2 v w)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
