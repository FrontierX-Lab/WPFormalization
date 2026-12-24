import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspFilledBoundaryTopology
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspPeripheralVariation
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainFrontierLoops
import Papers.WP.Proof.Local.ConformalWitness.EssentialLoops.ActualEssential
import Papers.WP.Proof.Geometry.HyperbolicDisjointRepresentatives

/-! The complete original old boundary has disjoint simple straightened
waists and distinct peripheral boundary circles. Their combined length
is bounded by the one original frontier measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Local.ConformalWitness.EssentialLoops

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => OrbitSurface Γ
local notation "π" => OrbitSurface.projection Γ

/-- On the filled non-elementary domain, all original boundary loops are
retained. Those with hyperbolic monodromy give injectively indexed disjoint
simple actual geodesics. Those with parabolic monodromy give the remaining
original circles. The two classifications share one physical length bound. -/
theorem actual_filled_domain_boundary_geodesic_cusp_catalogue
    (β : ℝ) (hβ : 0 < β) (D : Set Q)
    (x : ℍ) (hx : π x ∈ D) (hD : IsOpen D) (hConn : IsConnected D)
    (hCompact : IsCompact (closure D)) (hSmooth : HasNativeSmoothBoundary Γ D)
    (hCore : closure D ⊆ deepParabolicTruncation Γ (circumferenceDepth β))
    (hNon : ¬ IsCyclic (componentGroup Γ D x))
    (hFilled : ∀ p ∈ (closure D)ᶜ, ¬ IsCompact (closure (connectedComponentIn (closure D)ᶜ p))) :
    ∃ (r n : ℕ) (κ : Fin r → Classes.Primitive Γ) (g : Fin r ⊕ Fin n → ClosedLoop Q),
      Function.Injective κ ∧
      (∀ i, InjOn (π ∘ (Classes.representative Γ (κ i)).axis) (Ico 0 (Classes.length Γ (κ i)))) ∧
      Pairwise (fun i j => Disjoint (Classes.trace Γ (κ i)) (Classes.trace Γ (κ j))) ∧
      (∀ i, (g i).Simple) ∧ Pairwise (fun i j => Disjoint (g i).trace (g j).trace) ∧
      frontier D = (⋃ i, (g i).trace) ∧
      (∀ i, (primitiveLoop Γ (Classes.representative Γ (κ i))).UnorientedFreelyHomotopic (g (Sum.inl i))) ∧
      (∀ j, ∃ (F : C(unitInterval, ℍ)) (a : Γ), (π ∘ F = (g (Sum.inr j)).map) ∧ a ≠ 1 ∧
        |Matrix.trace (a : SL(2, ℝ)).val| = 2 ∧ F 1 = (a : SL(2, ℝ)) • F 0) ∧
      ENNReal.ofReal ((∑ i, Classes.length Γ (κ i)) + β * n) ≤
        (Measure.hausdorffMeasure 1 : Measure Q) (frontier D) := by
  classical
  obtain ⟨b, f, hSimple, hDisjoint, hFrontier⟩ :=
    actual_precompact_smooth_domain_frontier_loops Γ D hD hSmooth hConn hCompact
  have hSubset (i : Fin b) : (f i).trace ⊆ frontier D := by
    rw [hFrontier]
    exact subset_iUnion (fun j => (f j).trace) i
  choose F a hLift hEnd using fun i => exists_deck_lift Γ (f i)
  have hEndpoint (i : Fin b) : a i ≠ 1 :=
    sl_lift_endpoint_ne_one Γ (f i)
      (actual_filled_domain_boundary_nonnull Γ D x hx hD hConn hNon hFilled (f i) (hSimple i) (hSubset i))
      (F i) (hLift i) (a i) (hEnd i)
  let S : Set (Fin b) := {i | 2 < |Matrix.trace (a i : SL(2, ℝ)).val|}
  have hP (i : (Sᶜ : Set (Fin b))) : |Matrix.trace (a i.val : SL(2, ℝ)).val| = 2 := by
    have hn : ¬ 2 < |Matrix.trace (a i.val : SL(2, ℝ)).val| := i.property
    exact le_antisymm (le_of_not_gt hn) (abs_trace_ge_two Γ (a i.val))
  have hG (i : S) :
      ∃ c : Classes.Primitive Γ,
        (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic (f i.val) := by
    have hPos := positiveHomotopyLength_of_hyperbolic_lift Γ (f i.val) (F i.val)
      (hLift i.val) (a i.val) (hEnd i.val) i.property
    obtain ⟨c, hc, _, _⟩ := exists_primitive_class_of_simple_positive Γ (f i.val) (hSimple i.val) hPos
    exact ⟨c, hc⟩
  choose k hk using hG
  let r := Fintype.card S
  let n := Fintype.card (Sᶜ : Set (Fin b))
  let e₁ : Fin r ≃ S := (Fintype.equivFin S).symm
  let e₂ : Fin n ≃ (Sᶜ : Set (Fin b)) := (Fintype.equivFin _).symm
  let e := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S))
  let κ := k ∘ e₁
  let g := f ∘ e
  have hGeo (i : Fin r) :
      (primitiveLoop Γ (Classes.representative Γ (κ i))).UnorientedFreelyHomotopic (g (Sum.inl i)) :=
    hk (e₁ i)
  have hPer (j : Fin n) : ∃ (F : C(unitInterval, ℍ)) (a : Γ),
      (π ∘ F = (g (Sum.inr j)).map) ∧ a ≠ 1 ∧
      |Matrix.trace (a : SL(2, ℝ)).val| = 2 ∧ F 1 = (a : SL(2, ℝ)) • F 0 :=
    ⟨F (e₂ j).val, a (e₂ j).val, hLift _, hEndpoint _, hP (e₂ j), hEnd _⟩
  have hg (i : Fin r ⊕ Fin n) : (g i).Simple := hSimple (e i)
  have hgSub (i : Fin r ⊕ Fin n) : (g i).trace ⊆ frontier D := hSubset (e i)
  have hgDis : Pairwise (fun i j => Disjoint (g i).trace (g j).trace) :=
    fun i j hij => hDisjoint (fun h => hij (e.injective h))
  have hInject : Function.Injective κ := by
    intro i j hEq
    by_contra hij
    have hNe : e (Sum.inl i) ≠ e (Sum.inl j) := fun h => hij (Sum.inl.inj (e.injective h))
    have hNo := actual_filled_domain_boundaries_nonparallel Γ D x hx hD hConn hNon hFilled
      (g (Sum.inl i)) (g (Sum.inl j)) (hg _) (hg _) (hgSub _) (hgSub _) (hDisjoint hNe)
    apply hNo
    have hh : (primitiveLoop Γ (Classes.representative Γ (κ i))).UnorientedFreelyHomotopic
        (g (Sum.inl j)) := by simpa only [hEq] using hGeo j
    exact WP.Critical.ShortConfiguration.ClosedLoop.unoriented_trans
      (WP.Critical.ShortConfiguration.ClosedLoop.unoriented_symm (hGeo i)) hh
  have hAll : frontier D = ⋃ i, (g i).trace := by
    rw [hFrontier]
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      obtain ⟨j, rfl⟩ := e.surjective i
      exact mem_iUnion.mpr ⟨j, hi⟩
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨e j, hj⟩
  refine ⟨r, n, κ, g, hInject, ?_, ?_, hg, hgDis, hAll, hGeo, hPer, ?_⟩
  · intro i
    exact primitiveClass_simple_representative Γ (κ i) _ (hg _) (hGeo i)
  · intro i j hij
    exact primitiveClass_traces_disjoint_of_ne Γ (κ i) (κ j) (fun h => hij (hInject h))
      _ _ (hg _) (hg _) (hGeo i) (hGeo j) (hgDis (fun h => hij (Sum.inl.inj h)))
  · apply original_core_joint_perimeter_penalty Γ β hβ D hCore κ g hg hgSub hgDis hGeo
    intro j
    obtain ⟨Fj, aj, hFj, hne, htr, hEndj⟩ := hPer j
    exact ⟨g (Sum.inr j), Fj, aj,
      WP.Critical.ShortConfiguration.ClosedLoop.unoriented_refl _, hFj, hne, htr, hEndj⟩

end WP.V5.Stage1.DenseCuspZero
