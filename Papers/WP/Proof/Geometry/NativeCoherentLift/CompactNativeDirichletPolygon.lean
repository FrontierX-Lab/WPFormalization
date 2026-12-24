import Papers.WP.Proof.Geometry.NativeCoherentLift.CompactNativeDirichlet
import Papers.WP.Proof.Geometry.CompactKleinDirichlet
import Papers.WP.Proof.Geometry.DirichletFiniteVertices
import Papers.WP.Proof.Geometry.FiniteAffineHull
import Papers.WP.Proof.Geometry.AffineFrontierSegments

/-! A compact native PSL quotient has the same actual affine Dirichlet
polygon construction before any coherent linear lift is chosen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

theorem compact_native_dirichlet_actual_polygon
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)
    [CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))] :
    ∃ F : Finset Γ, ∃ f : F → ℂ →ᴬ[ℝ] ℝ,
      (∀ a, f a = kleinComparisonAffine UpperHalfPlane.I (a.val • UpperHalfPlane.I)) ∧
      klein '' nativeClosedDirichlet Γ = affineRegion f ∧
      IsCompact (affineRegion f) ∧ klein UpperHalfPlane.I ∈ interior (affineRegion f) := by
  classical
  obtain ⟨hCompact, F, hF⟩ := compact_native_closed_dirichlet_finite Γ hTF
  let z := UpperHalfPlane.I
  let f (a : F) := kleinComparisonAffine z (a.val • z)
  let P := affineRegion f
  have hMem (x : ℍ) : klein x ∈ P ↔ x ∈ nativeClosedDirichlet Γ := by
    rw [hF]
    constructor
    · intro hx a ha
      exact (dist_le_iff_klein_halfplane z (a • z) x).mpr (hx ⟨a, ha⟩)
    · intro hx a
      exact (dist_le_iff_klein_halfplane z (a.val • z) x).mp (hx a.val a.property)
  let T := ⋂ a : {a : F // a.val.val • z ≠ z},
    {x : ℍ | dist x z < dist x (a.val.val • z)}
  have hT : IsOpen T := isOpen_iInter_of_finite fun a => isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)
  have hzT : z ∈ T := by
    apply mem_iInter.mpr
    intro a
    change dist z z < dist z (a.val.val • z)
    rw [dist_self]
    exact dist_pos.mpr a.property.symm
  have hTsub : T ⊆ nativeClosedDirichlet Γ := by
    intro x hx
    rw [hF]
    intro a ha
    by_cases h : a • z = z
    · rw [h]
    · exact ((mem_iInter.mp hx ⟨⟨a, ha⟩, h⟩) : dist x z < dist x (a • z)).le
  have hOpen : IsOpenMap klein := by
    change IsOpenMap ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  have hzP : klein z ∈ interior P := interior_maximal
    (by rintro _ ⟨x, hx, rfl⟩; exact (hMem x).mpr (hTsub hx))
    (hOpen T hT) ⟨z, hzT, rfl⟩
  have hDisk : P ⊆ closedBall (0 : ℂ) 1 := by
    apply convex_finite_poincare_preimage_subset_closedBall P (convex_affineRegion f)
      (klein z) hzP (klein_norm_lt_one z) (nativeClosedDirichlet Γ)
      hCompact.measure_ne_top
    intro x hx
    rw [extendedKlein_coe] at hx
    exact (hMem x).mp hx
  have hCut : klein '' nativeClosedDirichlet Γ = ball (0 : ℂ) 1 ∩ P := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x,
        (hMem x).mpr hx⟩
    · intro hw
      let x := kleinHomeomorph.symm ⟨w, hw.1⟩
      have hx : klein x = w := congrArg Subtype.val
        (kleinHomeomorph.apply_symm_apply ⟨w, hw.1⟩)
      exact ⟨x, (hMem x).mp (hx.symm ▸ hw.2), hx⟩
  have hCImg := hCompact.image continuous_klein
  have hEq : klein '' nativeClosedDirichlet Γ = P := by
    rw [← hCImg.isClosed.closure_eq, hCut]
    exact closure_convex_disk_cut P (isClosed_affineRegion f) (convex_affineRegion f)
      hDisk (klein z) (interior_subset hzP)
      (by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one z)
  have hPC : IsCompact P := hEq ▸ hCImg
  exact ⟨F, f, fun _ => rfl, hEq, hPC, hzP⟩

end WP.V5.Stage1.CoherentLift
