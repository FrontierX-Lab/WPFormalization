import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeConformalFromCaps
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeConformalFromPlanarCaps
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledCyclicConformal
import Papers.WP.Proof.Local.ConformalWitness.NativeBrownianCriterion

/-! The cyclic and noncyclic parts of the finite-density conformal
argument on the same original quotient, with its Brownian conclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set MeasureTheory Filter InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1
open WP.V5.Local.BasedCarrier WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Topology.StandardOrientable WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (x : ℍ)

local instance : IsCancelSMul (Deck Γ) ℍ :=
  CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l

local notation "Q" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "A" => WP.Geometry.HyperbolicModel.OrbitSurface.area l.group

/-- The finite-density conformal and Brownian conclusions for the
original surface, given its planar finite-side law and the actual X.4
anchor in the noncyclic branch. The conservative diffusion and ordinary
Green criterion refer to the same old metric. -/
theorem actual_native_filled_disc_and_brownian_of_cap_sources
    (hCapping : PlanarBoundaryCapping) (h : ℝ) (hh : 0 < h)
    (hArea : area Γ univ = ⊤)
    (hPlan : ∀ (Z : Set (WP.V5.Local.Representation.OrbitSurface Γ)), IsCompact Z →
      ∀ (B : Set Z) (p b : ℕ), Nonempty (PairModel Z B p b) → p = 0)
    (hSides : HasFiniteWaistSide l.group)
    (hBad : ¬ IsCyclic (Deck Γ) → ∀ Y : Set Q, A Y ≠ 0 →
      sSup (A '' {C ∈ nativeBadGeodesicCaps l.group h | Y ⊆ C}) < ⊤)
    (hDomains : ∃ U : ℕ → Set Q,
      (∀ n, IsOpen (U n) ∧ IsConnected (U n) ∧ IsCompact (closure (U n)) ∧ π x ∈ U n ∧
        (frontier (U n)).Nonempty ∧ HasNativeSmoothBoundary l.group (U n)) ∧
      (∀ n, closure (U n) ⊆ U (n + 1)) ∧ (⋃ n, U n) = univ)
    (hKernels : ∀ U : Set Q, IsOpen U → IsConnected U → IsCompact (closure U) → π x ∈ U →
      (frontier U).Nonempty → HasNativeSmoothBoundary l.group U →
      ∃ u : Q → ℝ, u (π x) = 0 ∧ (∀ q ∉ U, u q = 0) ∧ ContinuousOn u (closure U \ {π x}) ∧
        (∀ q ∈ frontier U, u q = 0) ∧
        (∃ hH : ∀ z : ℍ, π z ∈ U \ {π x} →
          HarmonicAt (realComplexLift l.group u) (z : ℂ), HasGreenUnitSource l.group U (π x) u hH) ∧
        ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] (π x), |u q - actualGreenLogPole l.group (π x) q| ≤ B)
    (B : NativeBrownianLaw l.group) (hBrownian : NativeBrownianGreenDichotomy l.group B) :
    Nonempty (NativeFilledPoint Γ l ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc) ∧ NativeBrownianTransient l.group B := by
  have hDisc : Nonempty (NativeFilledPoint Γ l ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc) := by
    by_cases hCyclic : IsCyclic (Deck Γ)
    · exact actual_native_cyclic_filled_biholomorphic_disc Γ l hCyclic hSides
    · exact actual_native_filled_disc_of_planar_cap_sources Γ l x hCapping h hh hCyclic hArea
        hPlan hSides (hBad hCyclic) hDomains hKernels
  refine ⟨hDisc,?_⟩
  obtain ⟨e⟩ := hDisc
  exact actual_brownian_transient_of_filled_disc l.group B hBrownian
    ⟨(actual_filledLift_biholomorphism Γ l).trans e⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
