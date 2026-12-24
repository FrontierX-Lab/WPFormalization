import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Geometry.CompactConvexPhysicalBoundaryAngles

/-! Local boundary charts from the complete frontier lines of a quotient surface. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.RecordsProof
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.Axial WP.V5.Stage1.FirstExteriorArc

/-- A convex domain containing a complete supporting line contains an open
half-neighborhood of the line on its interior side. -/
private theorem chord_local {K : Set ℂ} (hK : Convex ℝ K) {f : ℂ →ᴬ[ℝ] ℝ}
    {c z : ℂ} (hc : c ∈ K) (hcF : f c < 0) (hzF : f z = 0)
    {O : Set ℂ} (hO : IsOpen O) (hz : z ∈ O)
    (hchord : ∀ x ∈ O, f x = 0 → x ∈ K) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∀ x ∈ V, f x < 0 → x ∈ interior K := by
  let τ (x : ℂ) : ℝ := f x / f c
  let U := {x : ℂ | τ x < 1}
  let Y (x : ℂ) := (1 - τ x)⁻¹ • (x - τ x • c)
  let V := U ∩ Y ⁻¹' O
  have hτ : Continuous τ := f.continuous.div_const _
  have hU : IsOpen U := isOpen_lt hτ continuous_const
  have hden (x : ℂ) (hx : x ∈ U) : 0 < 1 - τ x := sub_pos.mpr hx
  have hY : ContinuousOn Y U :=
    ((continuousOn_const.sub hτ.continuousOn).inv₀
      (fun x hx => (hden x hx).ne')).smul
      (continuousOn_id.sub (hτ.continuousOn.smul continuousOn_const))
  have hV : IsOpen V := hY.isOpen_inter_preimage hU hO
  have hτz : τ z = 0 := by simp [τ, hzF]
  have hzV : z ∈ V := by
    refine ⟨show τ z < 1 by rw [hτz]; norm_num, ?_⟩
    simpa [Y, hτz] using hz
  let W := V ∩ {x : ℂ | f x < 0}
  have hW : IsOpen W := hV.inter (isOpen_lt f.continuous continuous_const)
  have hsub : W ⊆ K := by
    rintro x ⟨hx, hfx⟩
    have hτ₀ : 0 ≤ τ x := div_nonneg_of_nonpos (le_of_lt hfx) hcF.le
    have hτ₁ : τ x ≤ 1 := (show τ x < 1 from hx.1).le
    have hD := hden x hx.1
    have hDef : AffineMap.lineMap (Y x) c (τ x) = x := by
      rw [AffineMap.lineMap_apply_module]
      change (1 - τ x) • ((1 - τ x)⁻¹ • (x - τ x • c)) + τ x • c = x
      rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul, sub_add_cancel]
    have hQ := congrArg f hDef
    rw [ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at hQ
    have hMul : τ x * f c = f x := div_mul_cancel₀ _ hcF.ne
    have hyF : f (Y x) = 0 := by
      rw [hMul, add_eq_right] at hQ
      exact (mul_eq_zero.mp hQ).resolve_left hD.ne'
    have hyK : Y x ∈ K := hchord _ hx.2 hyF
    have hm := hK.segment_subset hyK hc (lineMap_mem_segment ℝ (Y x) c ⟨hτ₀, hτ₁⟩)
    rwa [hDef] at hm
  exact ⟨V, hV, hzV, fun _ hx hf => interior_maximal hsub hW ⟨hx, hf⟩⟩

/-- Complete geodesic frontier lines in the original quotient-surface
definition imply the local boundary hypothesis needed for reflection. -/
theorem surface_local_boundary (S : QuotientSurface) (ho : (interior S.domain).Nonempty) :
    LocallyGeodesicBoundary S.domain := by
  obtain ⟨o, ho⟩ := ho
  intro z hz
  obtain ⟨a, ha, hza, haC⟩ := S.domain_geodesic_boundary z hz
  obtain ⟨P, hp⟩ := exists_frame_range a ha
  rw [hp] at hza haC
  let f := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  obtain ⟨hfc, hsign⟩ := boundaryAffine_domain_support S.domain o S.domain_convex ho P haC
  have hzF : f (klein z) = 0 :=
    (centerOrientedAffine_zero _ _ _).mpr ((boundaryAxisAffine_zero_iff P z).mpr hza)
  have hchord : ∀ x ∈ range klein, f x = 0 → x ∈ klein '' S.domain := by
    rintro _ ⟨x, rfl⟩ hx
    have hxP := (boundaryAxisAffine_zero_iff P x).mp ((centerOrientedAffine_zero _ _ _).mp hx)
    exact ⟨x, S.domain_closed.frontier_subset (haC hxP), rfl⟩
  obtain ⟨V, hV, hzV, hsub⟩ := chord_local (convex_klein_image S.domain S.domain_convex)
    ⟨o, interior_subset ho, rfl⟩ hfc hzF klein_chart_openEmbedding.isOpen_range
    (mem_range_self z) hchord
  refine ⟨P, klein ⁻¹' V, hV.preimage klein_chart_openEmbedding.continuous, hzV, ?_⟩
  ext x
  constructor
  · rintro ⟨hxV, hxFr⟩
    have hx := S.domain_closed.frontier_subset hxFr
    refine ⟨hxV, (boundaryAxisAffine_zero_iff P x).mp
      ((centerOrientedAffine_zero _ (klein o) _).mp ?_)⟩
    refine le_antisymm (hsign _ ⟨x, hx, rfl⟩) ?_
    by_contra! hneg
    have hint : x ∈ klein ⁻¹' interior (klein '' S.domain) := hsub _ hxV hneg
    rw [preimage_interior_klein_image] at hint
    exact disjoint_interior_frontier.le_bot ⟨hint, hxFr⟩
  · exact fun h => ⟨h.1, haC h.2⟩

end WP.V5.Spectral.RecordsProof
