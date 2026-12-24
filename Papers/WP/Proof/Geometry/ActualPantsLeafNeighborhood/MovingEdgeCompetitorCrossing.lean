import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCompetitorExcursion
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Separation
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.AxisClass

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LeafNeighborhood

open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.FirstExteriorArc
open WP.V5.Local.ClusterHulls
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

include hs hd hz in
/-- Near a point of an embedded closed core, no other lift of that
closed core can obscure the exterior side. -/
private theorem closed_core_projection_local
    (hCore : InjOn (ambientMap Δ F z) (CutNeighborhood.coreImage Δ F z))
    (x : ℍ) (hx : x ∈ pieceDomain Δ F z) :
    ∃ V : Set ℍ, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, OrbitSurface.projection Δ y ∈ closure (ambientComponentImage Δ F z) ↔
        y ∈ pieceDomain Δ F z := by
  let centers : Fin 1 → ℍ := fun _ => z
  let S := selectedComponents Δ F centers
  let C : S :=
    ⟨⟨cutComponent Δ F z, ⟨z, hz, rfl⟩⟩,
      ⟨0, 1, by simp only [centers, one_smul, image_id']⟩⟩
  have hDis : Pairwise (fun D E : S =>
      Disjoint (componentClosure Δ F D.val) (componentClosure Δ F E.val)) := by
    apply selected_component_closures_pairwise_disjoint Δ F centers (fun _ => hCore)
    intro i j h
    exact False.elim (h (Subsingleton.elim i j))
  let A (D : {D : S // D ≠ C}) := componentClosure Δ F D.val.val
  have hLF : LocallyFinite A :=
    (selected_component_closures_locallyFinite Δ F centers hs hd).comp_injective Subtype.val_injective
  let V := (⋃ D, A D)ᶜ
  have hV : IsOpen V := (hLF.isClosed_iUnion
    (fun D => componentClosure_closed Δ F D.val.val)).isOpen_compl
  have hxV : x ∈ V := by
    intro hx'
    obtain ⟨D, hD⟩ := mem_iUnion.mp hx'
    exact Set.disjoint_left.mp (hDis D.property) hD hx
  refine ⟨V, hV, hxV, ?_⟩
  intro y hy
  rw [RegionCompletion.closure_ambientComponentImage Δ F z hz hs hd]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Δ w y).mp he
    let D : S := ⟨translateComponent Δ F δ C.val,
      selectedComponents_translate Δ F centers C.val C.property δ⟩
    have hyD : y ∈ componentClosure Δ F D.val :=
      (componentClosure_translate Δ F δ C.val).symm.subset ⟨w, hw, hδ⟩
    by_cases hDC : D = C
    · change y ∈ componentClosure Δ F C.val
      rwa [hDC] at hyD
    · exact False.elim (hy (mem_iUnion.mpr ⟨⟨D, hDC⟩, hyD⟩))
  · intro hyC
    exact ⟨y, hyC, rfl⟩

include hs hd hz in
/-- A transverse crossing of the true marked core wall produces both
sides of the visit required for the competing-waist excursion. -/
theorem moving_edge_competitor_crossing_visits
    (hCore : InjOn (ambientMap Δ F z) (CutNeighborhood.coreImage Δ F z))
    (a : ℝ → ℍ) (ha : Isometry a)
    (x : ℍ) (hx : x ∈ frontier (pieceDomain Δ F z)) (hxa : x ∈ range a)
    (hDistinct : ∀ L ∈ liftLines Δ F, x ∈ L → range a ≠ L) :
    ((OrbitSurface.projection Δ '' range a) ∩ ambientComponentImage Δ F z).Nonempty ∧
    ((OrbitSurface.projection Δ '' range a) ∩ (closure (ambientComponentImage Δ F z))ᶜ).Nonempty := by
  obtain ⟨V,hV,hxV,hlocal⟩ := closed_core_projection_local Δ F hs hd z hz hCore x
    ((pieceDomain_closed Δ F z).frontier_subset hx)
  obtain ⟨c,γ,r,hc,_,hxLine,_,_⟩ := pieceDomain_full_halfplane_germ Δ F hs hd z hz x hx
  let B := conjugateAxis (liftFrame Δ c γ)
  have hLift : axisLift Δ c γ = range B := axisLift_eq_normalized Δ c γ
  have hxLift : x ∈ axisLift Δ c γ := hLift.symm.subset hxLine
  have hFront : range B ⊆ frontier (pieceDomain Δ F z) :=
    hLift ▸ cut_lift_whole_frontier Δ F hs hd z hz c hc γ x hxLift hx
  have hDiff : range B ≠ range a := fun he =>
    hDistinct _ ⟨c, hc, γ, rfl⟩ hxLift (he.symm.trans hLift.symm)
  obtain ⟨y,hyA,hyI,hyV⟩ := exists_crossing_point_in_neighborhood (pieceDomain Δ F z)
    (pieceDomain_geodesicallyConvex Δ F z) (pieceDomain_closed Δ F z)
    (pieceDomain_interior_nonempty Δ F z hz) B a (isometry_conjugateAxis _) ha
    hFront hDiff hxLine hxa V hV hxV
  have hyComponent := (pieceDomain_interior_eq_component Δ F z hz).subset hyI
  refine ⟨⟨OrbitSurface.projection Δ y, ⟨y, hyA, rfl⟩, ⟨y, hyComponent, rfl⟩⟩, ?_⟩
  -- Continue the same straight line in Klein coordinates past its contact.
  let f := centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c γ)) (klein z)
  have hfX : f (klein x) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff _ x).mpr hxLine)
  have hfY : f (klein y) < 0 := component_oriented_strict Δ F z hz c hc γ y hyComponent
  obtain ⟨g, _, hg⟩ := exists_affine_of_isLine ⟨a,ha,rfl⟩
  have hgX : g (klein x) = 0 := (hg x).mpr hxa
  have hgY : g (klein y) = 0 := (hg y).mpr hyA
  let M (t : ℝ) := AffineMap.lineMap (klein y) (klein x) (1 + t)
  have hM : Continuous M := by
    dsimp only [M]
    rw [show (fun t : ℝ => AffineMap.lineMap (klein y) (klein x) (1 + t)) =
        fun t : ℝ => (1 - (1 + t)) • klein y + (1 + t) • klein x by
      funext t
      exact AffineMap.lineMap_apply_module _ _ _]
    fun_prop
  have hM0 : M 0 = klein x := by simp [M]
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), M t ∈ klein '' V :=
    hM.continuousAt.eventually_mem ((klein_chart_openEmbedding.isOpenMap V hV).mem_nhds
      (hM0.symm ▸ mem_image_of_mem klein hxV))
  obtain ⟨ε,hε,hεball⟩ := Metric.mem_nhds_iff.mp hNear
  have hhalf : ε / 2 ∈ ball 0 ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨w,hwV,hw⟩ := hεball hhalf
  have hwLine : w ∈ range a := (hg w).mp (by
    rw [hw]
    simp only [M, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
      hgX, hgY, mul_zero, add_zero])
  have hwOutside : w ∉ pieceDomain Δ F z := by
    intro hwC
    have hnonpos : f (klein w) ≤ 0 := pieceDomain_oriented_nonpos Δ F z hz c hc γ w hwC
    have hfW : f (klein w) = -(ε / 2) * f (klein y) := by
      rw [hw]
      simp only [M, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
        hfX, mul_zero, add_zero]
      ring
    rw [hfW] at hnonpos
    exact (not_lt_of_ge hnonpos) (mul_pos_of_neg_of_neg (neg_neg_of_pos (half_pos hε)) hfY)
  exact ⟨OrbitSurface.projection Δ w, ⟨w, hwLine, rfl⟩,
    fun h => hwOutside ((hlocal w hwV).mp h)⟩

include hs hd hz in
/-- On the original quotient, two intersecting distinct geodesic traces
cannot meet the embedded waist tangentially. The competitor visits the
actual marked interior and the complement of its closed core. -/
theorem moving_edge_competitor_trace_crossing_visits
    (hCore : InjOn (ambientMap Δ F z) (CutNeighborhood.coreImage Δ F z))
    (c : Classes.Primitive Δ) (hc : c ∈ F)
    (hWaist : frontier (ambientComponentImage Δ F z) = Classes.trace Δ c)
    (b : Classes.Primitive Δ) (hne : b ≠ c)
    (hMeet : (Classes.trace Δ b ∩ Classes.trace Δ c).Nonempty) :
    (Classes.trace Δ b ∩ ambientComponentImage Δ F z).Nonempty ∧
    (Classes.trace Δ b ∩ (closure (ambientComponentImage Δ F z))ᶜ).Nonempty := by
  obtain ⟨q,hqb,hqc⟩ := hMeet
  rw [← hWaist, RegionCompletion.frontier_ambientComponentImage Δ F z hz hs hd] at hqc
  obtain ⟨x,hx,rfl⟩ := hqc
  obtain ⟨y,hy,hproj⟩ := hqb
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ y x).mp hproj
  let a := fun t : ℝ => (δ : SL(2, ℝ)) • (Classes.representative Δ b).axis t
  have ha : Isometry a := (isometry_smul ℍ (δ : SL(2, ℝ))).comp (Classes.representative Δ b).isometry
  have hRange : axisLift Δ b δ = range a := by
    ext w
    simp only [mem_axisLift, mem_range, a, Subgroup.smul_def]
  have hprojRange : OrbitSurface.projection Δ '' range a = Classes.trace Δ b :=
    hRange ▸ projection_axisLift Δ b δ
  have hxa : x ∈ range a := by
    obtain ⟨t,rfl⟩ := hy
    exact ⟨t,hδ⟩
  have hxTrace : OrbitSurface.projection Δ x ∈ Classes.trace Δ c := by
    rw [← hWaist, RegionCompletion.frontier_ambientComponentImage Δ F z hz hs hd]
    exact ⟨x,hx,rfl⟩
  have hDistinct : ∀ L ∈ liftLines Δ F, x ∈ L → range a ≠ L := by
    rintro L ⟨d,hdF,e,rfl⟩ hxL he
    have hdTrace : OrbitSurface.projection Δ x ∈ Classes.trace Δ d :=
      (projection_axisLift Δ d e).subset ⟨x,hxL,rfl⟩
    have heq : c = d := by
      by_contra h
      exact Set.disjoint_left.mp (hd c hc d hdF h) hxTrace hdTrace
    subst d
    apply hne
    have hsub (w : ℍ) (hw : w ∈ range (Classes.representative Δ c).axis) :
        ((δ⁻¹ * e : Δ) : SL(2, ℝ)) • w ∈ range (Classes.representative Δ b).axis := by
      have hwL : (e : SL(2, ℝ)) • w ∈ axisLift Δ c e := ⟨w,hw,rfl⟩
      obtain ⟨t,ht⟩ := he.symm.subset hwL
      refine ⟨t, ?_⟩
      have h := congrArg (fun u : ℍ => (δ : SL(2, ℝ))⁻¹ • u) ht
      simpa only [a, inv_smul_smul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul] using h
    simpa only [Classes.class_representative] using
      WP.V5.Stage1.CoreAmbientCut.class_eq_of_translated_axis Δ (Classes.representative Δ b)
        (Classes.representative Δ c) (δ⁻¹ * e) hsub
  simpa only [hprojRange] using moving_edge_competitor_crossing_visits Δ F hs hd z hz
    hCore a ha x hx hxa hDistinct

end WP.V5.Stage1.LeafNeighborhood
