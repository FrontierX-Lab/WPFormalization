import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeFiniteDensityConformal
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenMinimality

/-! The actual finite-domain normalized Green field and all its positive
superlevels on the same original quotient used in (X.7). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel

/-- The physical Dirichlet Green field has its original unit source and
logarithmic normalization. The pole is handled by the superlevel set. -/
def OriginalFiniteDirichletGreenField (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ) : Prop :=
  u o = 0 ∧ (∀ q ∉ U, u q = 0) ∧ ContinuousOn u (closure U \ {o}) ∧
    (∀ q ∈ frontier U, u q = 0) ∧
    (∃ hH : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ), HasGreenUnitSource Γ U o u hH) ∧
    ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |u q - actualGreenLogPole Γ o q| ≤ B

section OriginalDomain
variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (x : ℍ)
local instance greenProfileDeckFree : IsCancelSMul (Deck Γ) ℍ :=
  CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
local instance greenProfileLiftDiscrete : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
local instance greenProfileLiftFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
local notation "Q" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

/-- The original kernel is unique, and its literal positive levels in
the original area profile are connected, open and contain the pole. -/
theorem original_finite_dirichlet_green_profile
    (hSource : NativeFiniteDirichletGreenSource Γ l x)
    (hArea : OrbitSurface.area l.group univ = ⊤)
    (U : Set Q) (hU : IsOpen U) (hConn : IsConnected U)
    (hCompact : IsCompact (closure U)) (ho : π x ∈ U)
    (hSmooth : HasNativeSmoothBoundary l.group U) :
    ∃! u : Q → ℝ, OriginalFiniteDirichletGreenField l.group U (π x) u ∧
      (∀ q ∈ U \ {π x}, 0 < u q) ∧
      ∀ t : ℝ, 0 < t →
        let D := positiveGreenSuperlevel U (π x) u t
        IsOpen D ∧ IsConnected D ∧ π x ∈ D ∧ closure D ⊆ U ∧
          greenSuperlevelArea l.group U (π x) u t = (OrbitSurface.area l.group D).toReal := by
  let : PathConnectedSpace Q :=
    (OrbitSurface.projection_surjective l.group).pathConnectedSpace
      (OrbitSurface.continuous_projection l.group)
  have hFrontier : (frontier U).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hEmpty
    rcases frontier_eq_empty_iff.mp hEmpty with hU0 | hUall
    · exact (show U.Nonempty from ⟨π x,ho⟩).ne_empty hU0
    · have hCompactAll : IsCompact (univ : Set Q) := by
        simpa only [hUall,closure_univ] using hCompact
      exact (hCompactAll.measure_lt_top (μ := OrbitSurface.area l.group)).ne hArea
  obtain ⟨u,hu⟩ := hSource U hU hConn hCompact ho hFrontier hSmooth
  rcases hu with ⟨hValue,hExt,hCont,hBoundary,⟨hH,hUnit⟩,hNorm⟩
  refine ⟨u, ⟨⟨hValue,hExt,hCont,hBoundary,⟨hH,hUnit⟩,hNorm⟩,?_⟩,?_⟩
  · have hPole := actual_green_field_tendsto_of_normalized_pole l.group (π x) u hNorm
    refine ⟨actual_dirichlet_green_pos l.group U hU hConn hCompact (π x) ho u
      hCont hBoundary hPole hH, ?_⟩
    intro t ht D
    obtain ⟨hOpen,hClosure⟩ := positive_green_superlevel_open_and_closure U hU (π x) ho u
      hCont hBoundary hPole t ht
    let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConn.isPreconnected
    have hConnected := actual_green_positive_superlevel_connected l.group U hU hCompact (π x) ho
      u hCont hBoundary hPole hH t ht
    exact ⟨hOpen,hConnected,⟨ho,Or.inl rfl⟩,hClosure,rfl⟩
  · rintro v ⟨⟨hv0,hvExt,hvC,hvB,⟨hvH,_⟩,hvN⟩,_⟩
    exact actual_normalized_dirichlet_green_eq l.group U hU hConn hCompact (π x) ho
      v u hv0 hValue hvExt hExt hvC hCont hvB hBoundary hvH hH hvN hNorm

end OriginalDomain

end WP.V5.Local.ConformalWitness.AnchoredHull
