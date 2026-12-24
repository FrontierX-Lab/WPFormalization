import Papers.WP.Proof.Local.CoreCover.KleinCoreExterior
import Papers.WP.Proof.Geometry.NormalizedEdgeForms

/-! The boundary of the original axes hull is locally a complete geodesic wherever the hull has interior. -/

noncomputable section

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CoreCover

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.CyclicBoundary WP.V5.Local.ClusterHulls
open WP.External.ShortSupportingPieceGeometry WP.V5.Local WP.V5.Local.BasedCarrier

/-- Near a finite point of an ideal supporting chord, the chord is the
entire local frontier of its closed convex hull. -/
private theorem locally_frontier_eq_affine_chord
    {K : Set ℂ} (hK : IsClosed K) (hConv : Convex ℝ K)
    (f : ℂ →ᴬ[ℝ] ℝ) (hf : f.contLinear ≠ 0)
    (hSign : ∀ z ∈ K, f z ≤ 0)
    (hChord : ∀ z ∈ ball (0 : ℂ) 1, f z = 0 → z ∈ K)
    {q c : ℂ} (hq : q ∈ ball (0 : ℂ) 1) (hqF : f q = 0)
    (hc : c ∈ interior K) :
    ∃ V : Set ℂ, IsOpen V ∧ q ∈ V ∧ V ∩ frontier K = V ∩ {z | f z = 0} := by
  have hcK := interior_subset hc
  have hcF : f c < 0 := lt_of_le_of_ne (hSign c hcK) (by
    intro h
    exact (mem_frontier_iff_notMem_interior hcK).mp (supporting_zero_mem_frontier K f hf hSign hcK h) hc)
  let τ (z : ℂ) : ℝ := f z / f c
  let T : Set ℂ := {z | τ z < 1 / 2}
  let Y (z : ℂ) : ℂ := (1 - τ z)⁻¹ • (z - τ z • c)
  let V : Set ℂ := T ∩ Y ⁻¹' ball (0 : ℂ) 1
  have hτ : Continuous τ := f.continuous.div_const _
  have hT : IsOpen T := isOpen_lt hτ continuous_const
  have hDen (z : ℂ) (hz : z ∈ T) : 0 < 1 - τ z := by
    change τ z < 1 / 2 at hz
    linarith
  have hY : ContinuousOn Y T :=
    ((continuousOn_const.sub hτ.continuousOn).inv₀
      (fun z hz => (hDen z hz).ne')).smul
      (continuousOn_id.sub (hτ.continuousOn.smul continuousOn_const))
  have hV : IsOpen V := hY.isOpen_inter_preimage hT isOpen_ball
  have hτq : τ q = 0 := by simp [τ,hqF]
  have hqV : q ∈ V := by
    constructor
    · change τ q < 1 / 2
      norm_num [hτq]
    · change Y q ∈ ball (0 : ℂ) 1
      simpa [Y,hτq] using hq
  have hFill (z : ℂ) (hz : z ∈ V) (hF : f z ≤ 0) : z ∈ K := by
    have hτ₀ : 0 ≤ τ z := div_nonneg_of_nonpos hF hcF.le
    have hτ₁ : τ z ≤ 1 := by have h := hz.1; change τ z < 1 / 2 at h; linarith
    have hD := hDen z hz.1
    have hDef : AffineMap.lineMap (Y z) c (τ z) = z := by
      rw [AffineMap.lineMap_apply_module]
      change (1 - τ z) • ((1 - τ z)⁻¹ • (z - τ z • c)) + τ z • c = z
      rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul, sub_add_cancel]
    have hQ := congrArg f hDef
    rw [ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at hQ
    have hMul : τ z * f c = f z := div_mul_cancel₀ _ hcF.ne
    have hyF : f (Y z) = 0 := by
      rw [hMul, add_eq_right] at hQ
      exact (mul_eq_zero.mp hQ).resolve_left hD.ne'
    have hyK : Y z ∈ K := hChord _ hz.2 hyF
    have hm := hConv.segment_subset hyK hcK (lineMap_mem_segment ℝ (Y z) c ⟨hτ₀,hτ₁⟩)
    rwa [hDef] at hm
  refine ⟨V,hV,hqV,?_⟩
  ext z
  constructor
  · rintro ⟨hz,hFront⟩
    have hzK : z ∈ K := hK.frontier_subset hFront
    refine ⟨hz,le_antisymm (hSign z hzK) ?_⟩
    by_contra! hNeg
    let V' := V ∩ {x : ℂ | f x < 0}
    have hV' : IsOpen V' := hV.inter (isOpen_lt f.continuous continuous_const)
    have hSub : V' ⊆ K := fun w hw => hFill w hw.1 hw.2.le
    have hzInt : z ∈ interior K := interior_maximal hSub hV' ⟨hz,hNeg⟩
    exact (mem_frontier_iff_notMem_interior hzK).mp hFront hzInt
  · rintro ⟨hz,hzF⟩
    exact ⟨hz,supporting_zero_mem_frontier K f hf hSign (hFill z hz hzF.le) hzF⟩

/-- The closed hull of a union of complete hyperbolic lines has locally
geodesic boundary whenever its interior is nonempty. -/
theorem closedGeodesicHull_locallyGeodesicBoundary_of_complete_lines
    (W : Set ℍ) (hW : ∀ z ∈ W, ∃ L : Set ℍ, IsLine L ∧ z ∈ L ∧ L ⊆ W)
    (hInterior : (interior (closedGeodesicHull W)).Nonempty) :
    LocallyGeodesicBoundary (closedGeodesicHull W) := by
  let K := closedIdealHull W
  have hK : IsClosed K := (closedIdealHull_isCompact W).isClosed
  have hConv : Convex ℝ K := (convex_convexHull ℝ (kleinIdealEndpoints W)).closure
  have hImage := klein_closedGeodesicHull_eq_ideal W hW
  have hPre : klein ⁻¹' K = closedGeodesicHull W := by
    ext p
    constructor
    · intro hp
      have hpB : klein p ∈ ball (0 : ℂ) 1 := by simpa using klein_norm_lt_one p
      have hpImage : klein p ∈ klein '' closedGeodesicHull W := hImage.symm ▸ ⟨hp,hpB⟩
      obtain ⟨q,hq,he⟩ := hpImage
      exact klein_injective he ▸ hq
    · intro hp
      exact (show klein p ∈ K ∩ ball (0 : ℂ) 1 from hImage ▸ ⟨p,hp,rfl⟩).1
  have hKInt : (interior K).Nonempty := by
    obtain ⟨c,hc⟩ := hInterior
    refine ⟨klein c,?_⟩
    change c ∈ klein ⁻¹' interior K
    rw [klein_chart_openEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
      klein_chart_openEmbedding.continuous, hPre]
    exact hc
  have hFront : klein ⁻¹' frontier K = frontier (closedGeodesicHull W) := by
    rw [klein_chart_openEmbedding.isOpenMap.preimage_frontier_eq_frontier_preimage
      klein_chart_openEmbedding.continuous, hPre]
  intro z hz
  have hzK : klein z ∈ frontier K := by
    change z ∈ klein ⁻¹' frontier K
    rwa [hFront]
  have hzBody := hK.frontier_subset hzK
  have hzInt := (mem_frontier_iff_notMem_interior hzBody).mp hzK
  obtain ⟨L,hL,hSupport⟩ := geometric_hahn_banach_of_nonempty_interior_point hConv hzInt hKInt
  let f := L.toContinuousAffineMap - ContinuousAffineMap.const ℝ ℂ (L (klein z))
  have hFq (p : ℂ) : f p = L p - L (klein z) := rfl
  have hf : f.contLinear ≠ 0 := by simpa [f] using hL
  have hSign (p : ℂ) (hp : p ∈ K) : f p ≤ 0 := by
    rw [hFq,sub_nonpos]
    exact hSupport p hp
  have hzF : f (klein z) = 0 := by rw [hFq,sub_self]
  obtain ⟨a,b,ha,hb,haF,hbF,hab⟩ :=
    support_has_two_ideal_ends W f hSign hzBody hzF (klein_norm_lt_one z)
  have hNorm (p : ℂ) (hp : p ∈ kleinIdealEndpoints W) : ‖p‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using hp.2
  have hSub : kleinIdealEndpoints W ⊆ K := fun _ h => subset_closure (subset_convexHull ℝ _ h)
  have hChord (p : ℂ) (hp : p ∈ ball (0 : ℂ) 1) (hpF : f p = 0) : p ∈ K := by
    have hpN : ‖p‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hp
    exact hConv.segment_subset (hSub ha) (hSub hb) <| openSegment_subset_segment ℝ a b
      (affine_zero_mem_ideal_segment hf hab haF hbF (hNorm a ha) (hNorm b hb) hpF hpN)
  obtain ⟨P,hP⟩ := ideal_chord_zero_eq_conjugate_axis hf hab haF hbF (hNorm a ha) (hNorm b hb)
  obtain ⟨c,hc⟩ := hKInt
  have hzB : klein z ∈ ball (0 : ℂ) 1 := by simpa using klein_norm_lt_one z
  obtain ⟨V,hV,hzV,hVeq⟩ :=
    locally_frontier_eq_affine_chord hK hConv f hf hSign hChord hzB hzF hc
  refine ⟨P,klein ⁻¹' V,hV.preimage klein_chart_openEmbedding.continuous,hzV,?_⟩
  rw [← hFront, ← hP]
  change klein ⁻¹' (V ∩ frontier K) = klein ⁻¹' (V ∩ {p | f p = 0})
  rw [hVeq]

/-- The original axial union consists of entire hyperbolic lines. -/
theorem axialUnion_covered_by_complete_lines (Γ : Subgroup PSL2) :
    ∀ z ∈ axialUnion Γ, ∃ L : Set ℍ, IsLine L ∧ z ∈ L ∧ L ⊆ axialUnion Γ := by
  intro z hz
  obtain ⟨g,hg⟩ := mem_iUnion.mp hz
  obtain ⟨hAx,hzAx⟩ := mem_iUnion.mp hg
  obtain ⟨a,ha,P,hP,hTrans⟩ := hAx
  have hRange := axisSet_eq_range g.val a ha P hP hTrans
  refine ⟨range a,⟨a,ha,rfl⟩,hRange ▸ hzAx,?_⟩
  rw [← hRange]
  exact subset_iUnion_of_subset g (subset_iUnion_of_subset
    (show IsAxial g.val from ⟨a,ha,P,hP,hTrans⟩) (fun _ h => h))

/-- The original axes core has geodesic frontier once its interior is nonempty. -/
theorem coreDomain_locallyGeodesicBoundary_of_nonempty_interior (Γ : Subgroup PSL2)
    (hInterior : (interior (coreDomain Γ)).Nonempty) :
    LocallyGeodesicBoundary (coreDomain Γ) :=
  closedGeodesicHull_locallyGeodesicBoundary_of_complete_lines (axialUnion Γ)
    (axialUnion_covered_by_complete_lines Γ) hInterior

end WP.V5.Local.CoreCover
