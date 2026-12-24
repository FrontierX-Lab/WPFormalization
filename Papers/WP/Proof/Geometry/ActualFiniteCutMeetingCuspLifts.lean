import Papers.WP.Proof.Geometry.RelativeCuspCoreCrossing
import Papers.WP.Proof.Geometry.ActualFiniteCutCoreCenter

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- Exact membership of the unchanged intrinsic core in the original orbit carrier. -/
lemma finiteCut_core_orbit_iff (x : ℍ) :
    OrbitSurface.projection (pieceGroup Δ F z) x ∈ Subtype.val '' finiteCutCompactCore Δ F z hz ↔
      x ∈ pieceDomain Δ F z ∧ OrbitSurface.projection (pieceGroup Δ F z) x ∈
        deepParabolicTruncation (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) := by
  constructor
  · rintro ⟨p, hpK, hpx⟩
    refine ⟨?_, ?_⟩
    · apply (preimage_imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)
        (pieceDomain_invariant Δ F z)).subset
      change OrbitSurface.projection (pieceGroup Δ F z) x ∈ imageDomain _ _
      rw [← hpx]
      exact p.property
    · change ¬ OrbitSurface.projection (pieceGroup Δ F z) x ∈ parabolicThinPart _ _
      intro hthin
      have hc : p ∈ (finiteCutCompactCore Δ F z hz)ᶜ := by
        rw [finiteCutCompactCore_complement]
        change p.val ∈ parabolicThinPart (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz)
        rwa [hpx]
      exact hc hpK
  · rintro ⟨hxC, hxdeep⟩
    let p : Space (pieceGroup Δ F z) (pieceDomain Δ F z) :=
      ⟨OrbitSurface.projection (pieceGroup Δ F z) x, ⟨x, hxC, rfl⟩⟩
    refine ⟨p, ?_, rfl⟩
    by_contra hp
    have hc : p ∈ (finiteCutCompactCore Δ F z hz)ᶜ := hp
    rw [finiteCutCompactCore_complement] at hc
    exact hxdeep hc

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

/-- The true relative domain, with only its center changed to the already-proved core center. -/
def relativeFiniteCutDomain : Set ℍ :=
  fundamentalDomain (pieceGroup Δ F z) (pieceDomain Δ F z) (finiteCutInteriorCoreCenter Δ F z hz hf)

/-- The actual same-K compact Dirichlet lift at that real center. -/
def relativeFiniteCutCoreLift : Set ℍ :=
  dirichletLift (pieceGroup Δ F z) (finiteCutInteriorCoreCenter Δ F z hz hf)
    (Subtype.val '' finiteCutCompactCore Δ F z hz)

lemma relativeFiniteCutCoreLift_eq :
    relativeFiniteCutCoreLift Δ F z hz hf = relativeFiniteCutDomain Δ F z hz hf ∩
      OrbitSurface.projection (pieceGroup Δ F z) ⁻¹'
        deepParabolicTruncation (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) := by
  ext x
  change (x ∈ dirichletCell _ _ ∧ OrbitSurface.projection (pieceGroup Δ F z) x ∈
    Subtype.val '' finiteCutCompactCore Δ F z hz) ↔ _
  rw [finiteCut_core_orbit_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- Every true meeting closed horoball crosses its real own horocycle on the SAME core lift. -/
theorem relative_meeting_cusp_core_crossing (γ : pieceGroup Δ F z)
    (hγ : γ ∈ primitiveParabolics (pieceGroup Δ F z)) (x : ℍ)
    (hx : x ∈ relativeFiniteCutDomain Δ F z hz hf)
    (hxH : x ∈ closedCuspLiftAtDepth (pieceGroup Δ F z) γ (finiteCutCoreDepth Δ F z hz)) :
    ∃ w ∈ relativeFiniteCutCoreLift Δ F z hz hf,
      dist w ((γ : SL(2, ℝ)) • w) = 2 * finiteCutCoreDepth Δ F z hz := by
  obtain ⟨w, hwF, hwdeep, hwlevel⟩ := closed_cusp_meets_relative_core_of_meets_domain
    (pieceGroup Δ F z) (pieceDomain Δ F z) (pieceDomain_geodesicallyConvex Δ F z)
    (finiteCutInteriorCoreCenter Δ F z hz hf)
    (subset_closure (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
    (finiteCutCoreDepth Δ F z hz) (finiteCutCoreDepth_lt_quarter Δ F z hz)
    (finiteCutInteriorCoreCenter_in_core Δ F z hz hf) γ hγ x hx.1 hx.2 hxH
  refine ⟨w, ?_, hwlevel⟩
  rw [relativeFiniteCutCoreLift_eq]
  exact ⟨hwF, hwdeep⟩

/-- Complete meeting equivalence for the entire real relative domain, not a candidate polygon. -/
theorem relative_closed_cusp_meets_domain_iff_core (γ : pieceGroup Δ F z)
    (hγ : γ ∈ primitiveParabolics (pieceGroup Δ F z)) :
    (closedCuspLiftAtDepth (pieceGroup Δ F z) γ (finiteCutCoreDepth Δ F z hz) ∩
      relativeFiniteCutDomain Δ F z hz hf).Nonempty ↔
    (closedCuspLiftAtDepth (pieceGroup Δ F z) γ (finiteCutCoreDepth Δ F z hz) ∩
      relativeFiniteCutCoreLift Δ F z hz hf).Nonempty := by
  constructor
  · rintro ⟨x, hxH, hx⟩
    obtain ⟨w, hw, hlevel⟩ := relative_meeting_cusp_core_crossing Δ F z hz hf γ hγ x hx hxH
    exact ⟨w, hlevel.le, hw⟩
  · rintro ⟨x, hxH, hx⟩
    rw [relativeFiniteCutCoreLift_eq] at hx
    exact ⟨x, hxH, hx.1⟩

/-- Actual primitive matrices whose real closed cusp lift meets this true relative domain. -/
def relativeMeetingPrimitiveMatrices : Set (pieceGroup Δ F z) :=
  {γ | γ ∈ primitiveParabolics (pieceGroup Δ F z) ∧
    (closedCuspLiftAtDepth (pieceGroup Δ F z) γ (finiteCutCoreDepth Δ F z hz) ∩
      relativeFiniteCutDomain Δ F z hz hf).Nonempty}

variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
include hs hd

/-- True compactness is inherited from the already-proved intrinsic K, not whole subgroup area. -/
theorem relativeFiniteCutCoreLift_compact : IsCompact (relativeFiniteCutCoreLift Δ F z hz hf) :=
  isCompact_dirichletLift (pieceGroup Δ F z) (finiteCutInteriorCoreCenter Δ F z hz hf) _
    ((finiteCutCompactCore_compact Δ F z hz hf hs hd).image continuous_subtype_val)

/-- Proper local finiteness on the actual core lift proves the original matrix set finite. -/
theorem relativeMeetingPrimitiveMatrices_finite :
    (relativeMeetingPrimitiveMatrices Δ F z hz hf).Finite := by
  have hfin := (locallyFinite_deckDisplacementSublevels (pieceGroup Δ F z)
    (2 * finiteCutCoreDepth Δ F z hz)).finite_nonempty_inter_compact
      (relativeFiniteCutCoreLift_compact Δ F z hz hf hs hd)
  apply hfin.subset
  intro γ hγ
  exact (relative_closed_cusp_meets_domain_iff_core Δ F z hz hf γ hγ.1).mp hγ.2

/-- Only after the actual meeting matrices have been proved finite are they enumerated. -/
def relativeMeetingPrimitiveFinset : Finset (pieceGroup Δ F z) :=
  (relativeMeetingPrimitiveMatrices_finite Δ F z hz hf hs hd).toFinset

lemma mem_relativeMeetingPrimitiveFinset (γ : pieceGroup Δ F z) :
    γ ∈ relativeMeetingPrimitiveFinset Δ F z hz hf hs hd ↔
      γ ∈ primitiveParabolics (pieceGroup Δ F z) ∧
      (closedCuspLiftAtDepth (pieceGroup Δ F z) γ (finiteCutCoreDepth Δ F z hz) ∩
        relativeFiniteCutDomain Δ F z hz hf).Nonempty := Set.Finite.mem_toFinset _

/-- Coincident whole closed horoballs are identified as actual SETS; inverse/label duplicates
are not declared to be different lifts or assumed to be finitely many conjugators. -/
def relativeMeetingClosedHoroballs : Set (Set ℍ) :=
  (fun γ : pieceGroup Δ F z => closedCuspLiftAtDepth (pieceGroup Δ F z) γ
    (finiteCutCoreDepth Δ F z hz)) '' relativeMeetingPrimitiveMatrices Δ F z hz hf

theorem relativeMeetingClosedHoroballs_finite :
    (relativeMeetingClosedHoroballs Δ F z hz hf).Finite :=
  (relativeMeetingPrimitiveMatrices_finite Δ F z hz hf hs hd).image _

/-- Every actual thin point of the whole true relative domain uses a proved finite matrix. -/
theorem relative_domain_thin_covered (x : ℍ) (hx : x ∈ relativeFiniteCutDomain Δ F z hz hf)
    (hthin : OrbitSurface.projection (pieceGroup Δ F z) x ∈
      parabolicThinPart (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz)) :
    ∃ γ ∈ relativeMeetingPrimitiveFinset Δ F z hz hf hs hd,
      x ∈ displacementRegion γ (finiteCutCoreDepth Δ F z hz) := by
  obtain ⟨γ, hγ, hxγ⟩ := exists_primitive_small_mover_at_lift (pieceGroup Δ F z) _ x hthin
  refine ⟨γ, (mem_relativeMeetingPrimitiveFinset Δ F z hz hf hs hd γ).mpr
    ⟨hγ, x, ?_, hx⟩, hxγ⟩
  exact le_of_lt (show dist x ((γ : SL(2, ℝ)) • x) < 2 * finiteCutCoreDepth Δ F z hz from hxγ)

end WP.Geometry.HyperbolicModel.FiniteCut
