import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledOriginalDomainExhaustion
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.FiniteCapMarkedPair
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledCyclicQuotient
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalLimit
import Mathlib.Analysis.Convex.Contractible

/-! Original noncyclic cusp fillings are simply connected once the ordinary
planar capping and smooth-exhaustion statements are supplied. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Topology.StandardOrientable
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local instance planarFillDeckFree : IsCancelSMul (Deck Γ) ℍ :=
  CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
local instance planarFillLiftDiscrete : DiscreteTopology l.group :=
  CoherentLift.lift_discrete (Deck Γ) l
local instance planarFillLiftFree : IsCancelSMul l.group ℍ :=
  CoherentLift.lift_free (Deck Γ) l

local notation "O" => WP.V5.Local.Representation.OrbitSurface Γ
local notation "Q" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "A" => WP.Geometry.HyperbolicModel.OrbitSurface.area l.group


theorem coherent_lift_compact_pairs_planar
    (hPlan : ∀ (Z : Set O), IsCompact Z → ∀ (B : Set Z) (p b : ℕ),
      Nonempty (PairModel Z B p b) → p = 0)
    (Z : Set Q) (hZ : IsCompact Z) (B : Set Z) (p b : ℕ)
    (hE : Nonempty (PairModel Z B p b)) : p = 0 := by
  obtain ⟨E⟩ := hE
  let f := liftHomeomorph Γ l
  let e := f.isEmbedding.homeomorphImage Z
  exact hPlan (f '' Z) (hZ.image f.continuous) (e.symm ⁻¹' B) p b
    ⟨⟨e.symm.trans E.homeomorph, fun z => E.mem_boundary_iff (e.symm z)⟩⟩

/-- The actual finite side has its inherited cusp count, physical area and
genuine closed disk completion. Uniqueness concerns the original side set. -/
theorem actual_original_waist_has_unique_finite_planar_cap
    (hCapping : PlanarBoundaryCapping) (hInfinite : area Γ univ = ⊤)
    (hPlan : ∀ (Z : Set O), IsCompact Z → ∀ (B : Set Z) (p b : ℕ),
      Nonempty (PairModel Z B p b) → p = 0)
    (c : Classes.Primitive l.group)
    (hs : InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
    (hSide : ∃ q ∉ Classes.trace l.group c, A (connectedComponentIn (Classes.trace l.group c)ᶜ q) ≠ ⊤) :
    ∃ z : ℍ, π z ∉ Classes.trace l.group c ∧
      let V := connectedComponentIn (Classes.trace l.group c)ᶜ (π z)
      let J := pieceGroup l.group {c} z
      let C := pieceDomain l.group {c} z
      A V ≠ ⊤ ∧ 2 ≤ Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass J) ∧
      (A V).toReal = 2 * Real.pi * ((Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass J) : ℝ) - 1) ∧
      Nonempty ((oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)) ≃ₜ
        ClosedParameterDisk 1) ∧
      ∀ y ∉ Classes.trace l.group c,
        A (connectedComponentIn (Classes.trace l.group c)ᶜ y) ≠ ⊤ →
        connectedComponentIn (Classes.trace l.group c)ᶜ y = V := by
  obtain ⟨q,hq,hFin⟩ := hSide
  obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
  have hArea := (actual_lift_total_area Γ l).trans hInfinite
  have hPlanQ := coherent_lift_compact_pairs_planar Γ l hPlan
  obtain ⟨hExact,hCount⟩ := actual_finite_planar_waist_cap_area_and_cusp_count
    l.group c z hq hs hArea hFin hPlanQ
  exact ⟨z,hq,hFin,hCount,hExact,
    actual_filled_finite_planar_waist_cap_disk l.group c z hq hs hCapping hArea hFin hPlanQ,
    fun y hy hyFin => WP.V5.Local.ConformalWitness.ScreenedFiniteCap.actual_simple_waist_finite_side_unique
      l.group c hs hArea y (π z) hy hq hyFin hFin⟩

/-- The actual finite planar side supplies the cap input for each loop on
the same noncyclic original filled carrier. The remaining smooth exhaustion
is the usual one used by the finite-domain Dirichlet family. -/
theorem actual_native_filled_topology_of_planar_finite_sides
    (hCap : PlanarBoundaryCapping) (x : ℍ) (hNon : ¬ IsCyclic (Deck Γ))
    (hInfinite : area Γ univ = ⊤)
    (hPlan : ∀ (Z : Set O), IsCompact Z → ∀ (B : Set Z) (p b : ℕ),
      Nonempty (PairModel Z B p b) → p = 0)
    (hSides : ∀ c : Classes.Primitive l.group,
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃ z ∉ Classes.trace l.group c, A (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤)
    (hDomains : ∃ U : ℕ → Set Q,
      (∀ n, IsOpen (U n) ∧ IsConnected (U n) ∧ IsCompact (closure (U n)) ∧ π x ∈ U n ∧
        (frontier (U n)).Nonempty ∧ HasNativeSmoothBoundary l.group (U n)) ∧
      (∀ n, closure (U n) ⊆ U (n + 1)) ∧ (⋃ n, U n) = univ) :
    SimplyConnectedSpace (NativeFilledPoint Γ l) ∧ ¬ CompactSpace (NativeFilledPoint Γ l) := by
  have hArea : A univ = ⊤ := (actual_lift_total_area Γ l).trans hInfinite
  have hPlanQ := coherent_lift_compact_pairs_planar Γ l hPlan
  obtain ⟨U,hU,hNest,hCover⟩ := hDomains
  have hDisk (c : Classes.Primitive l.group) (z : ℍ) (hz : π z ∉ Classes.trace l.group c)
      (hs : InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
      (hFin : A (connectedComponentIn (Classes.trace l.group c)ᶜ (π z)) ≠ ⊤) :
      let J := pieceGroup l.group {c} z
      let C := pieceDomain l.group {c} z
      SimplyConnectedSpace (oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)) := by
    obtain ⟨e⟩ := actual_filled_finite_planar_waist_cap_disk l.group c z hz hs hCap hArea hFin hPlanQ
    let : ContractibleSpace (ClosedParameterDisk 1) :=
      (show Convex ℝ {z : ℂ | ‖z‖ ≤ 1} from by
        simpa only [Metric.closedBall,dist_zero_right] using convex_closedBall (0 : ℂ) 1).contractibleSpace
        ⟨0, by simp⟩
    let : SimplyConnectedSpace (ClosedParameterDisk 1) :=
      SimplyConnectedSpace.ofContractible (ClosedParameterDisk 1)
    exact e.toHomotopyEquiv.simplyConnectedSpace
  let : SimplyConnectedSpace (FilledPoint l.group) :=
    actual_filled_simplyConnected_of_finite_cap_topology (Deck Γ) l x hNon hArea hSides hDisk U
      (fun n => ⟨(hU n).1,(hU n).2.1,(hU n).2.2.1,(hU n).2.2.2.2.2⟩) hNest hCover
  exact ⟨(filledLiftHomeomorph Γ l).symm.toHomotopyEquiv.simplyConnectedSpace,
    not_compact_native_filled_of_infinite_area Γ l hInfinite⟩

section OriginalWP

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw
open WP.V5.Stage1.NativeQuotient
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

/-- The same actual WP limit has the original simply connected,
noncompact filling on each coherent lift. The two ordinary topological
inputs supply the noncyclic branch. The finite-side law excludes the
axial cylinder and the other cyclic cases use the actual cusp contraction. -/
theorem exists_original_wp_irs_with_filled_topology
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (ambient : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility ambient T)
    (SB : SourceBundle ambient AC.complete_domain) (W0 : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)
    (lam : ℝ) (hlam : 0 < lam) (hCap : PlanarBoundaryCapping)
    (hDomains : ∀ (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
      (x : ℍ), WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ = ⊤ →
      ∃ U : ℕ → Set (WP.Geometry.HyperbolicModel.OrbitSurface Δ),
        (∀ n, IsOpen (U n) ∧ IsConnected (U n) ∧ IsCompact (closure (U n)) ∧
          WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ x ∈ U n ∧
          (frontier (U n)).Nonempty ∧ HasNativeSmoothBoundary Δ (U n)) ∧
        (∀ n, closure (U n) ⊆ U (n + 1)) ∧ (⋃ n, U n) = univ) :
    ∃ μ : Measure SurfaceGroup,
      IsProbabilityMeasure μ ∧ IsSurfaceIRS μ ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry μ) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry μ) ∧
      ∀ᵐ Γ ∂μ, ∀ l : SL2Lift (Deck Γ),
        ¬ CompactSpace (NativeFilledPoint Γ l) ∧
        SimplyConnectedSpace (NativeFilledPoint Γ l) ∧
        letI := CoherentLift.lift_discrete (Deck Γ) l
        letI := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        letI := CoherentLift.lift_free (Deck Γ) l
        let π₀ := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
        let A₀ := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
        ∀ c : Classes.Primitive l.group,
          InjOn (π₀ ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
          ∃ z : ℍ, π₀ z ∉ Classes.trace l.group c ∧
            let V := connectedComponentIn (Classes.trace l.group c)ᶜ (π₀ z)
            let J := pieceGroup l.group {c} z
            let C := pieceDomain l.group {c} z
            A₀ V ≠ ⊤ ∧ 2 ≤ Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass J) ∧
            (A₀ V).toReal = 2 * Real.pi *
              ((Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass J) : ℝ) - 1) ∧
            Nonempty ((oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)) ≃ₜ
              ClosedParameterDisk 1) ∧
            ∀ y ∉ Classes.trace l.group c,
              A₀ (connectedComponentIn (Classes.trace l.group c)ᶜ y) ≠ ⊤ →
              connectedComponentIn (Classes.trace l.group c)ᶜ y = V := by
  obtain ⟨μ,hProb,hIRS,hAnn,hQue,hLaw⟩ :=
    exists_original_wp_irs_with_unique_finite_waist_sides ambient T AC SB W0 MI S lam hlam
  refine ⟨μ,hProb,hIRS,hAnn,hQue,?_⟩
  filter_upwards [hLaw] with Γ h
  intro l
  let : IsCancelSMul (Deck Γ) ℍ := planarFillDeckFree Γ
  let : DiscreteTopology l.group := planarFillLiftDiscrete Γ l
  let : IsCancelSMul l.group ℍ := planarFillLiftFree Γ l
  let π₀ := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let A₀ := WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
  have hArea : A₀ univ = ⊤ := (actual_lift_total_area Γ l).trans h.2.1
  have hSide (c : Classes.Primitive l.group)
      (hc : InjOn (π₀ ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c))) :
      ∃ q ∉ Classes.trace l.group c, A₀ (connectedComponentIn (Classes.trace l.group c)ᶜ q) ≠ ⊤ := by
    obtain ⟨U,⟨hF,q,hq,rfl⟩,_⟩ := h.2.2 l c hc
    exact ⟨q,hq,hF⟩
  refine ⟨not_compact_native_filled_of_infinite_area Γ l h.2.1, ?_, ?_⟩
  · by_cases hCyclic : IsCyclic (Deck Γ)
    · exact actual_native_cyclic_filling_simplyConnected Γ l hCyclic hSide
    · exact (actual_native_filled_topology_of_planar_finite_sides Γ l hCap UpperHalfPlane.I
        hCyclic h.2.1 h.1 hSide (hDomains l.group UpperHalfPlane.I hArea)).1
  · dsimp only
    intro c hs
    exact actual_original_waist_has_unique_finite_planar_cap Γ l hCap h.2.1 h.1 c hs
      (hSide c hs)

end OriginalWP

end WP.V5.Local.ConformalWitness.AnchoredHull
