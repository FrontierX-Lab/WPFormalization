import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledGreenObstruction
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitPositive
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.NativeComplex

/-! The actual finite positive Green limit from (X.7) excludes the plane
on the same cusp filling. Infinite original area gives noncompactness. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

/-- The increasing actual Green limit has its original divergent pole. -/
theorem actual_monotone_green_limit_tendsto_at_pole
    {Q : Type*} [TopologicalSpace Q] (o : Q) (u : ℕ → Q → ℝ)
    (hMono : ∀ q, Monotone (fun n => u n q))
    (hPole : Tendsto (u 0) (𝓝[≠] o) atTop)
    (hLimit : ∀ q ≠ o, Tendsto (fun n => u n q) atTop (𝓝 (⨆ n, u n q))) :
    Tendsto (fun q => ⨆ n, u n q) (𝓝[≠] o) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro R
  filter_upwards [hPole.eventually_gt_atTop R,self_mem_nhdsWithin] with q hRq hqo
  refine hRq.le.trans (ge_of_tendsto (hLimit q hqo) ?_)
  exact Filter.Eventually.of_forall fun n => hMono q (Nat.zero_le n)

/-- The finite-density Green argument forces the original cusp filling
to have disk type. The finite Dirichlet family and anchored inequality
are exactly the inputs of the original (X.7) Green argument. -/
theorem actual_filled_biholomorphic_disc_of_green_unit_sources
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [SimplyConnectedSpace (FilledPoint Γ)]
    (hArea : OrbitSurface.area Γ univ = ⊤) (o : OrbitSurface Γ)
    (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hConn : ∀ n, IsConnected (U n)) (hCompact : ∀ n, IsCompact (closure (U n)))
    (ho : ∀ n, o ∈ U n) (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hPole : ∀ n, Tendsto (u n) (𝓝[≠] o) atTop)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hUnit : ∀ n, HasGreenUnitSource Γ (U n) o (u n) (hHarmonic n))
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q)
    (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hIso : ∀ D : Set (OrbitSurface Γ), IsOpen D → IsConnected D → IsCompact (closure D) → o ∈ D →
      HasNativeSmoothBoundary Γ D → V ≤ (OrbitSurface.area Γ D).toReal →
      κ * (OrbitSurface.area Γ D).toReal ≤ (Measure.hausdorffMeasure 1 (frontier D)).toReal) :
    Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ WP.V5.Local.unitDisc) := by
  obtain ⟨hL,hHarmonicL⟩ := actual_green_exhaustion_positive_harmonic_limit_of_unit_sources
    Γ hArea o U hU hConn hCompact ho hUMono hCover u hMono hExt hCont hBoundary hPole
    hHarmonic hUnit hPos V κ hV hκ hIso
  let : NoncompactSpace (FilledPoint Γ) :=
    ⟨fun hc => not_compact_filled_of_infinite_old_area Γ hArea ⟨hc⟩⟩
  exact actual_filled_biholomorphic_disc_of_green Γ o (fun q => ⨆ n, u n q) hHarmonicL
    (fun p hp => (hL p hp).2.le)
    (actual_monotone_green_limit_tendsto_at_pole o u hMono (hPole 0) fun p hp => (hL p hp).1)

open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1
open WP.V5.Local.Representation (SurfaceGroup Deck)

local instance filledGreenLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance filledGreenLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

/-- The transported cusp filling is the identical native quotient and
cusp centers, with its actual analytic structure. -/
def actual_filledLift_biholomorphism (Γ : SurfaceGroup)
    (l : SL2Lift (WP.V5.Local.Representation.Deck Γ)) :
    FilledPoint l.group ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ NativeFilledPoint Γ l where
  toEquiv := (filledLiftHomeomorph Γ l).toEquiv
  contMDiff_toFun := (filledLift_analytic Γ l).of_le (by simp)
  contMDiff_invFun := (filledLift_inverse_analytic Γ l).of_le (by simp)

/-- The disk outcome on the native PSL point carrier. The source area and
all the supplied finite Green domains belong to its same coherent realization. -/
theorem actual_native_filled_biholomorphic_disc_of_green_unit_sources
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [SimplyConnectedSpace (NativeFilledPoint Γ l)]
    (hArea : WP.V5.Local.Representation.area Γ univ = ⊤) (o : OrbitSurface l.group)
    (U : ℕ → Set (OrbitSurface l.group)) (hU : ∀ n, IsOpen (U n))
    (hConn : ∀ n, IsConnected (U n)) (hCompact : ∀ n, IsCompact (closure (U n)))
    (ho : ∀ n, o ∈ U n) (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (u : ℕ → OrbitSurface l.group → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hExt : ∀ n q, q ∉ U n → u n q = 0)
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hPole : ∀ n, Tendsto (u n) (𝓝[≠] o) atTop)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection l.group z ∈ U n \ {o} →
      HarmonicAt (realComplexLift l.group (u n)) (z : ℂ))
    (hUnit : ∀ n, HasGreenUnitSource l.group (U n) o (u n) (hHarmonic n))
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q)
    (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hIso : ∀ D : Set (OrbitSurface l.group), IsOpen D → IsConnected D → IsCompact (closure D) → o ∈ D →
      HasNativeSmoothBoundary l.group D → V ≤ (OrbitSurface.area l.group D).toReal →
      κ * (OrbitSurface.area l.group D).toReal ≤ (Measure.hausdorffMeasure 1 (frontier D)).toReal) :
    Nonempty (NativeFilledPoint Γ l ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ WP.V5.Local.unitDisc) := by
  let e := actual_filledLift_biholomorphism Γ l
  let : SimplyConnectedSpace (FilledPoint l.group) :=
    e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨f⟩ := actual_filled_biholomorphic_disc_of_green_unit_sources l.group
    ((actual_lift_total_area Γ l).trans hArea) o U hU hConn hCompact ho hUMono hCover
    u hMono hExt hCont hBoundary hPole hHarmonic hUnit hPos V κ hV hκ hIso
  exact ⟨e.symm.trans f⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
