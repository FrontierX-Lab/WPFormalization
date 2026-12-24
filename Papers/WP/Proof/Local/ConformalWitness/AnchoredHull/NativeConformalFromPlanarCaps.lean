import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeConformalFromCaps
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledNativePlanarTopology

/-! Supply the actual simply connected topology to the original Green-kernel
proof on the same finite-density noncyclic quotient. -/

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

/-- The original noncyclic conformal conclusion with the actual finite
sides, native cap anchor, and ordinary capping and Dirichlet statements
on the same filled quotient. -/
theorem actual_native_filled_disc_of_planar_cap_sources
    (hCapping : PlanarBoundaryCapping) (h : ℝ) (hh : 0 < h)
    (hNonElem : ¬ IsCyclic (Deck Γ)) (hArea : area Γ univ = ⊤)
    (hPlan : ∀ (Z : Set (WP.V5.Local.Representation.OrbitSurface Γ)), IsCompact Z →
      ∀ (B : Set Z) (p b : ℕ), Nonempty (PairModel Z B p b) → p = 0)
    (hSides : ∀ c : Classes.Primitive l.group,
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃ z ∉ Classes.trace l.group c, A (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤)
    (hBad : ∀ Y : Set Q, A Y ≠ 0 →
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
        ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] (π x), |u q - actualGreenLogPole l.group (π x) q| ≤ B) :
    Nonempty (NativeFilledPoint Γ l ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc) := by
  classical
  let : SimplyConnectedSpace (NativeFilledPoint Γ l) :=
    (actual_native_filled_topology_of_planar_finite_sides Γ l hCapping x hNonElem
      hArea hPlan hSides hDomains).1
  obtain ⟨U,hU,hNest,hCover⟩ := hDomains
  have hChoice (n : ℕ) := hKernels (U n) (hU n).1 (hU n).2.1 (hU n).2.2.1
    (hU n).2.2.2.1 (hU n).2.2.2.2.1 (hU n).2.2.2.2.2
  choose u hValue hExt hCont hBoundary hUnit hNorm using hChoice
  choose hHarm hUnit using hUnit
  exact actual_native_filled_disc_of_finite_sides_and_bad_caps Γ l x h hh hNonElem hArea hBad
    hSides
    U (fun n => (hU n).1) (fun n => (hU n).2.1) (fun n => (hU n).2.2.1)
    (fun n => (hU n).2.2.2.1) hNest hCover u hValue hExt hCont hBoundary hHarm hUnit hNorm

end WP.V5.Local.ConformalWitness.AnchoredHull
