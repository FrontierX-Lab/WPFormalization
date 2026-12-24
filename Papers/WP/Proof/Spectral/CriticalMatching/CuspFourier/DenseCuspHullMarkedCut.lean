import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspHullCut
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspHullCutIncidence

/-! The original R.2 convex comparison region is a single actual marked
geodesic cut piece, with exactly one side per visible cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut GlobalFactory MarkedCut
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CyclicMetric WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.AnchoredHull

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)

local instance markedHullLiftDiscrete : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance markedHullLiftFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

local notation "Q" => OrbitSurface l.group
local notation "π" => OrbitSurface.projection l.group

/-- Construct the actual native marked geodesic piece of the non-elementary
domain. Choosing the native component and every ordered side precedes the
comparison. If its frontier has no waist the same region is the whole
original surface. -/
theorem actual_original_non_elementary_hull_marked_cut
    (D : Set Q) (x : ℍ) (hx : π x ∈ D) (hD : IsOpen D) (hConn : IsConnected D)
    (hCompact : IsCompact (closure D)) (hSmooth : HasNativeSmoothBoundary l.group D)
    (hNon : ¬ IsCyclic (componentGroup l.group D x)) :
    let Y := π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x)
    ∃ (r : ℕ) (κ : Fin r → Classes.Primitive l.group) (hi : Function.Injective κ)
      (hs : ∀ e, InjOn (π ∘ (Classes.representative l.group (κ e)).axis)
        (Ico 0 (Classes.length l.group (κ e))))
      (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
      (v : Components l.group (orderedCut l.group κ)),
      interior Y = componentImage l.group (orderedCut l.group κ) v ∧
      closure (interior Y) = Y ∧ frontier Y = cutTrace l.group (orderedCut l.group κ) ∧
      (∀ i, ∃! b : Fin 2, sideVertex l.group κ hi hs hd (i, b) = v) ∧
      (r = 0 → Y = univ) ∧
      OrbitSurface.area l.group D ≤ OrbitSurface.area l.group Y +
        (Measure.hausdorffMeasure 1 : Measure Q) (frontier D) := by
  classical
  let Y := π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x)
  obtain ⟨F, z, hz, hSimple, hDisjoint, hFront, hInt, hClosed, _, hArea⟩ :=
    actual_original_hull_is_closed_cut_piece Γ l D x hx hD hConn hCompact hSmooth hNon
  let r := F.card
  let e : Fin r ≃ F := F.equivFin.symm
  let κ : Fin r → Classes.Primitive l.group := Subtype.val ∘ e
  have hi : Function.Injective κ := Subtype.val_injective.comp e.injective
  have hs (i : Fin r) : InjOn (π ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))) := hSimple _ (e i).property
  have hd (i j : Fin r) (h : i ≠ j) : Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)) :=
    hDisjoint _ (e i).property _ (e j).property (hi.ne h)
  let F₀ := orderedCut l.group κ
  have hOrder : F₀ = F := by
    ext c
    constructor
    · intro hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      exact (e i).property
    · intro hc
      obtain ⟨i, hi⟩ := e.surjective ⟨c, hc⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  have hz₀ : z ∈ cutOpen l.group F₀ := hOrder.symm ▸ hz
  let v := factoryVertex l.group F₀ z hz₀
  have hRegion : componentImage l.group F₀ v = ambientComponentImage l.group F z := by
    exact (factory_image_eq l.group F₀ z hz₀).symm.trans
      (congrArg (fun J => ambientComponentImage l.group J z) hOrder)
  have hInterior : interior Y = componentImage l.group F₀ v := hInt.trans hRegion.symm
  have hClosure : closure (interior Y) = Y := by
    rw [hInt, RegionCompletion.closure_ambientComponentImage l.group F z hz hSimple hDisjoint]
    exact hClosed.symm
  have hFront₀ : frontier Y = cutTrace l.group F₀ := by
    rw [hOrder]
    exact hFront
  refine ⟨r, κ, hi, hs, hd, v, hInterior, hClosure, hFront₀,
    original_regular_cut_piece_side_unique l.group κ hi hs hd v Y hInterior hClosure hFront₀,
    ?_, hArea⟩
  intro hr
  have hEmpty : F = ∅ := Finset.card_eq_zero.mp hr
  have hEmptyFront : frontier Y = ∅ := by
    rw [hFront, hEmpty]
    ext q
    simp [cutTrace]
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let : PathConnectedSpace Q :=
    (OrbitSurface.projection_surjective l.group).pathConnectedSpace (OrbitSurface.continuous_projection l.group)
  have hne : Y.Nonempty := by
    refine ⟨π z, interior_subset ?_⟩
    rw [hInt]
    exact ⟨z, mem_cutComponent l.group F z hz, rfl⟩
  exact (frontier_eq_empty_iff.mp hEmptyFront).resolve_left hne.ne_empty

end WP.V5.Stage1.DenseCuspZero
