import Papers.WP.Proof.Local.ClusterHulls.PlaneSeparation
import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.Return

/-! A second genuine complete geodesic through a geodesic wall enters the
interior of the actual convex domain arbitrarily close to the intersection. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Local.ClusterHulls WP.V5.Stage1.FirstExteriorArc

theorem line_range_eq_of_two_points (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    {x y : ℍ} (hne : x ≠ y) (hxa : x ∈ range a) (hya : y ∈ range a)
    (hxb : x ∈ range b) (hyb : y ∈ range b) : range a = range b := by
  obtain ⟨P,hP⟩ := exists_frame_range b hb
  exact (isometric_line_eq_axis_of_two_points a ha P x y hne hxa hya
    (hP.subset hxb) (hP.subset hyb)).trans hP.symm

/-- The original geodesic wall has a local inward branch of any distinct
complete geodesic that passes through it. -/
theorem exists_crossing_point_in_neighborhood (D : Set ℍ) (hD : GeodesicallyConvex D)
    (hClosed : IsClosed D) (hInt : (interior D).Nonempty)
    (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    (hboundary : range a ⊆ frontier D) (hne : range a ≠ range b)
    {x : ℍ} (hxa : x ∈ range a) (hxb : x ∈ range b)
    (U : Set ℍ) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ z, z ∈ range b ∧ z ∈ interior D ∧ z ∈ U := by
  obtain ⟨f, _, hf⟩ := exists_affine_of_isLine ⟨a,ha,rfl⟩
  obtain ⟨g, _, hg⟩ := exists_affine_of_isLine ⟨b,hb,rfl⟩
  have hnotSub : ¬ range b ⊆ range a := by
    intro h
    exact hne (line_range_eq_of_two_points a b ha hb
      (fun he => zero_ne_one (hb.injective he))
      (h (mem_range_self (f := b) 0)) (h (mem_range_self (f := b) 1))
      (mem_range_self 0) (mem_range_self 1))
  obtain ⟨y,hy,hyNot⟩ := not_subset.mp hnotSub
  obtain ⟨p,hp⟩ := hInt
  let X := klein x
  let Y := klein y
  let P := klein p
  have hfX : f X = 0 := (hf x).mpr hxa
  have hgX : g X = 0 := (hg x).mpr hxb
  have hgY : g Y = 0 := (hg y).mpr hy
  have hfY : f Y ≠ 0 := fun h => hyNot ((hf y).mp h)
  let Z (t : ℝ) : ℂ := AffineMap.lineMap X Y (t * f P / f Y)
  let W (t : ℝ) : ℂ := P + (1 - t)⁻¹ • (Z t - P)
  have hZ0 : Z 0 = X := by simp [Z]
  have hW0 : W 0 = X := by simp [W,hZ0]
  have hZcont : Continuous Z := by
    dsimp only [Z]
    rw [show (fun t : ℝ => AffineMap.lineMap X Y (t * f P / f Y)) =
      fun t : ℝ => (1 - t * f P / f Y) • X + (t * f P / f Y) • Y by
        funext t; simp only [AffineMap.lineMap_apply_module]]
    fun_prop
  have hWcont : ContinuousAt W 0 := by
    dsimp only [W]
    fun_prop (disch := norm_num)
  have hNearZ : ∀ᶠ t in 𝓝 (0 : ℝ), Z t ∈ klein '' U :=
    hZcont.continuousAt.eventually_mem
      ((klein_chart_openEmbedding.isOpenMap U hU).mem_nhds
        (hZ0.symm ▸ mem_image_of_mem klein hxU))
  have hNearW : ∀ᶠ t in 𝓝 (0 : ℝ), W t ∈ ball (0 : ℂ) 1 :=
    hWcont.eventually_mem (isOpen_ball.mem_nhds
      (hW0.symm ▸ (show X ∈ ball (0 : ℂ) 1 by
        simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x)))
  have hAvail : ∀ᶠ t in 𝓝 (0 : ℝ),
      Z t ∈ klein '' U ∧ W t ∈ ball (0 : ℂ) 1 ∧ t < 1 :=
    hNearZ.and (hNearW.and (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hAvail
  let t := ε / 2
  have ht0 : 0 < t := half_pos hε
  have htball : t ∈ ball 0 ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact half_lt_self hε
  obtain ⟨⟨z,hzU,hz⟩,hw,ht1⟩ := hεball htball
  let w := kleinHomeomorph.symm ⟨W t,hw⟩
  have hkw : klein w = W t :=
    congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨W t,hw⟩)
  have hgZ : g (Z t) = 0 := by
    simp only [Z, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
      hgX, hgY, mul_zero, add_zero]
  have hfZ : f (Z t) = t * f P := by
    simp only [Z,ContinuousAffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,hfX,
      mul_zero,zero_add]
    field_simp
  have hWline : W t = AffineMap.lineMap P (Z t) (1 - t)⁻¹ := by
    rw [AffineMap.lineMap_apply_module]
    dsimp only [W]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hfW : f (W t) = 0 := by
    rw [hWline, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hfZ]
    field_simp [sub_ne_zero.mpr ht1.ne.symm]
    ring
  have hwD : w ∈ D := by
    rw [← hClosed.closure_eq]
    exact frontier_subset_closure (hboundary ((hf w).mp (hkw ▸ hfW)))
  have hpK : P ∈ interior (klein '' D) := by
    change p ∈ klein ⁻¹' interior (klein '' D)
    rwa [preimage_interior_klein_image]
  have hZline : AffineMap.lineMap P (W t) (1 - t) = Z t := by
    rw [AffineMap.lineMap_apply_module]
    dsimp only [W]
    rw [smul_add, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr ht1.ne.symm),
      one_smul, sub_sub_cancel, ← add_assoc, ← add_smul]
    have hsum : t + (1 - t) = 1 := by ring
    rw [hsum, one_smul]
    abel
  have hZi : Z t ∈ interior (klein '' D) := by
    rw [← hZline]
    apply (convex_klein_image D hD).openSegment_interior_self_subset_interior hpK
      (mem_image_of_mem klein hwD |> (fun h => hkw ▸ h))
    exact lineMap_mem_openSegment ℝ P (W t) ⟨sub_pos.mpr ht1, by linarith only [ht0]⟩
  refine ⟨z,(hg z).mp (hz ▸ hgZ),?_,hzU⟩
  rw [← preimage_interior_klein_image]
  change klein z ∈ interior (klein '' D)
  rw [hz]
  exact hZi

end WP.Geometry.HyperbolicModel.ConvexDomain
