import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.ElementaryOriginalDomain
import Papers.WP.Proof.Geometry.ActualCutFillingNonsimple.FaceStabilizer
import Papers.WP.Proof.Geometry.QuotientHausdorff.Projection

/-! The disk and annulus isoperimetric bound in the original complete
hyperbolic quotient, including a piecewise smooth, one-sided frontier. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane ENNReal MatrixGroups Topology Pointwise
namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.CyclicMetric
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CyclicFaces WP.V5.CutFillingNonsimple
open WP.V5.Stage1.QuotientH1 WP.Critical.ShortConfiguration
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_lifted_frontier_locally_finite_of_perimeter
    (D : Set (OrbitSurface Γ)) (hLength : Measure.hausdorffMeasure 1 (frontier D) < ⊤)
    (K : Set ℍ) (hK : IsCompact K) :
    Measure.hausdorffMeasure 1 (frontier (OrbitSurface.projection Γ ⁻¹' D) ∩ K) < ⊤ := by
  classical
  let q := OrbitSurface.projection Γ
  let F := frontier (q ⁻¹' D)
  let T := F ∩ K
  let H := (Measure.hausdorffMeasure 1 : Measure ℍ)
  have hF : q ⁻¹' frontier D = F :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.preimage_frontier_eq_frontier_preimage
      (OrbitSurface.continuous_projection Γ) D
  have hT : IsCompact T := hK.of_isClosed_subset (isClosed_frontier.inter hK.isClosed) inter_subset_right
  choose r hr hiso using OrbitSurface.exists_ball_projection_isometry Γ
  let A (p : ℍ) := ball p (r p)
  have hSmall (p : ℍ) : H (F ∩ A p) < ⊤ := by
    have hInjective : InjOn q (A p) := by
      intro x hx y hy hxy
      exact congrArg Subtype.val ((hiso p).injective (show q (⟨x,hx⟩ : A p) = q (⟨y,hy⟩ : A p) from hxy))
    have hBorel : MeasurableSet (F ∩ A p) := isClosed_frontier.measurableSet.inter isOpen_ball.measurableSet
    have hProjection : q '' (F ∩ A p) ⊆ frontier D := by
      rw [← hF]
      exact (image_mono inter_subset_left).trans (image_preimage_subset _ _)
    rw [show H (F ∩ A p) = (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (q '' (F ∩ A p)) from
      (projection_hausdorff_one_image Γ (F ∩ A p) hBorel (hInjective.mono inter_subset_right)).symm]
    exact (measure_mono hProjection).trans_lt hLength
  obtain ⟨I, hI⟩ := hT.elim_finite_subcover A (fun _ => isOpen_ball)
    (fun p _ => mem_iUnion.mpr ⟨p, mem_ball_self (hr p)⟩)
  have hCover : T ⊆ ⋃ p ∈ I, F ∩ A p := by
    intro z hz
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hI hz)
    obtain ⟨hpI, hpA⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hpI, hz.1, hpA⟩⟩
  exact (measure_mono hCover).trans_lt ((measure_biUnion_finset_le I (fun p => F ∩ A p)).trans_lt
    (ENNReal.sum_lt_top.mpr fun p _ => hSmall p))

/-- He–Wu, Lemma 10, on the original hyperbolic region. The disk and
annulus cases are actual homeomorphisms. One-sided local neighborhoods
suffice, so corners need no approximation. The perimeter is the full
original Hausdorff length of the frontier. -/
theorem actual_disk_or_annulus_area_le_full_perimeter
    (D : Set (OrbitSurface Γ)) (hD : IsOpen D) (hConnected : IsConnected D)
    (hArea : OrbitSurface.area Γ D ≠ ⊤)
    (hNear : ∀ q ∈ frontier D, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (D ∩ V))
    (hType : Nonempty (D ≃ₜ ℂ) ∨ Nonempty ((LoopCircle × ℝ) ≃ₜ D)) :
    OrbitSurface.area Γ D ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier D) := by
  by_cases hLength : Measure.hausdorffMeasure 1 (frontier D) < ⊤
  · let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
    let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
      (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
    let : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
      (hD.isConnected_iff_isPathConnected.mp hConnected)
    obtain ⟨p,hp⟩ := hConnected.nonempty
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Γ p
    obtain ⟨g,hg⟩ : ∃ g : Γ, MulAction.stabilizer Γ
        (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' D) x) = Subgroup.zpowers g := by
      rcases hType with hDisk | hCylinder
      · obtain ⟨e⟩ := hDisk
        obtain ⟨g,hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mp
          (disk_stabilizer_cyclic Γ D e x hp)
        exact ⟨g,hg.symm⟩
      · obtain ⟨e⟩ := hCylinder
        exact connected_stabilizer_eq_zpowers_of_cylinder Γ D e x hp
    have hCyclic : IsCyclic (componentGroup Γ D x) := by
      rw [componentGroup,hg,MonoidHom.map_zpowers]
      infer_instance
    exact actual_original_elementary_area_le_frontier Γ D x hD hp hNear hArea
      (actual_lifted_frontier_locally_finite_of_perimeter Γ D hLength) hCyclic
  · exact (le_top : OrbitSurface.area Γ D ≤ ⊤).trans (not_lt.mp hLength)

end WP.V5.Local.ConformalWitness.AnchoredHull
