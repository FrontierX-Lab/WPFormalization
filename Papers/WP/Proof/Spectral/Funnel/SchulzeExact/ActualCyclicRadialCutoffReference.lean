import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicCutoffPullback
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalCutoffTransition

/-! A literal radial cutoff of the actual model gives its own smooth
original reference data and preserves the actual nested support. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- The original model cutoff's topological support projects inside the
same actual original cutoff support. -/
theorem actual_cyclic_cutoff_support_maps_into_original (V : Set ℍ)
    (χ : OrbitSurface G → ℝ) :
    tsupport (actualCyclicCutoff H G hHG V χ) ⊆
      SubgroupLoops.inclusion H G hHG ⁻¹' tsupport χ := by
  let e := SubgroupLoops.inclusion H G hHG
  let B := OrbitSurface.projection H '' V
  let f := actualCyclicCutoff H G hHG V χ
  refine closure_minimal ?_ ((isClosed_tsupport χ).preimage e.continuous)
  intro q hq
  change f q ≠ 0 at hq
  have hqB : q ∈ B := by
    by_contra h
    exact hq (indicator_of_notMem h _)
  exact subset_tsupport χ (fun h => hq ((indicator_of_mem hqB _).trans h))

/-- The actual nested plateaus hold after passing each genuine cutoff
to the same embedded complete elementary model. -/
theorem actual_cyclic_cutoff_one_on_inner_support (V : Set ℍ)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (χ κ : OrbitSurface G → ℝ)
    (hκ : tsupport (actualGreenEndCutoffLift V κ) ⊆ V)
    (hOne : ∀ q ∈ tsupport κ, χ q = 1) :
    ∀ q ∈ tsupport (actualCyclicCutoff H G hHG V κ),
      actualCyclicCutoff H G hHG V χ q = 1 := by
  intro q hq
  have hB := actual_cyclic_cutoff_support_of_world H G hHG V hSat κ hκ hq
  have hI := actual_cyclic_cutoff_support_maps_into_original H G hHG V κ hq
  exact (indicator_of_mem hB _).trans (hOne _ hI)

/-- The actual compact radial transition and the actual original
closed support supply exactly the model reference derivative data. -/
theorem actual_cyclic_radial_cutoff_reference
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ : OrbitSurface G → ℝ)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift G (fun q => (χ q : ℂ)))
      ActualPDE.upperHalfPlaneSet)
    (hBounds : ∀ q, |χ q| ≤ 1) (hSupp : tsupport χ ⊆ OrbitSurface.projection G '' V)
    (hWorld : tsupport (actualGreenEndCutoffLift V χ) ⊆ V)
    (rad : OrbitSurface H → ℝ) (hRad : Continuous rad) (A B : ℝ) (hAB : A < B)
    (hRead : ∀ q ∈ OrbitSurface.projection H '' V,
      actualCyclicCutoff H G hHG V χ q = physicalEndExteriorCutoff A B (rad q))
    (p : ℝ × ℝ → OrbitSurface H) (hp : ContinuousOn p (Icc A B ×ˢ Icc 0 1))
    (hCover : ∀ q ∈ OrbitSurface.projection H '' V, rad q ∈ Icc A B →
      ∃ t ∈ Icc (0 : ℝ) 1, p (rad q,t) = q) :
    ActualEndReferenceCutoff H G hHG V (actualCyclicCutoff H G hHG V χ) := by
  let O := OrbitSurface.projection H '' V
  have hO : IsOpen O := (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap V hV
  have hSupport := actual_cyclic_cutoff_support_of_world H G hHG V hSat χ hWorld
  exact actual_cyclic_cutoff_reference_of_world H G hHG V hV hSat hFibre χ hχ hBounds hSupp hWorld
    (exists_compact_physical_cutoff_transition O hO _ rad A B hAB hSupport hRad.continuousOn
      hRead p hp hCover)

end WP.V5.Spectral.SchulzeExact
