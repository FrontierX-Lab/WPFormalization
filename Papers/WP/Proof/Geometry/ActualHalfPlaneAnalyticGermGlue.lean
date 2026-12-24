import Papers.WP.Proof.Geometry.ActualNativeChartOrientationSigns
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr

noncomputable section
open scoped Topology Manifold ContDiff
open Set Filter

namespace WP.Geometry.HyperbolicCusps

/-- The actual normal/angular coordinate comparison with the existing Euclidean model. -/
def nativeHalfPlaneModelEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

@[simp] theorem nativeHalfPlanePair_eq_model (u : EuclideanHalfSpace 2) :
    nativeHalfPlanePair u = nativeHalfPlaneModelEquiv ((𝓡∂ 2) u) := rfl

/-- Subtype germs are transported to the true I-image, retaining the boundary filter. -/
theorem nativeHalfPlaneSubtype_map_nhds (s : Set (EuclideanHalfSpace 2)) (u : s) :
    map (fun v : s => (𝓡∂ 2) v.val) (𝓝 u) =
      𝓝[(𝓡∂ 2).symm ⁻¹' s ∩ range (𝓡∂ 2)] ((𝓡∂ 2) u.val) := by
  change map ((𝓡∂ 2) ∘ (Subtype.val : s → EuclideanHalfSpace 2)) (𝓝 u) = _
  rw [← map_map, map_nhds_subtype_val, (𝓡∂ 2).map_nhdsWithin_eq,
    (𝓡∂ 2).image_eq]

/-- A true two-sided extension gives both analytic within-regularity and the actual
positive within-Jacobian. The total model inverse is only evaluated on range I. -/
theorem nativeHalfPlane_germ_analyticWithin_positive
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2))
    (u : T.source) (G : (ℝ × ℝ) → ℝ × ℝ)
    (hG : ContDiffAt ℝ ω G (nativeHalfPlanePair u.val))
    (hpos : 0 < (fderiv ℝ G (nativeHalfPlanePair u.val)).det)
    (hgerm : (fun v : T.source => nativeHalfPlanePair (T v.val))
      =ᶠ[𝓝 u] fun v => G (nativeHalfPlanePair v.val)) :
    let S := (𝓡∂ 2).symm ⁻¹' T.source ∩ range (𝓡∂ 2)
    ContDiffWithinAt ℝ ω ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) S ((𝓡∂ 2) u.val) ∧
      0 < (fderivWithin ℝ ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) S ((𝓡∂ 2) u.val)).det := by
  let I := 𝓡∂ 2
  let L := nativeHalfPlaneModelEquiv
  let S := I.symm ⁻¹' T.source ∩ range I
  let F := L.symm ∘ G ∘ L
  have hu : I u.val ∈ S := by
    refine ⟨?_, mem_range_self _⟩
    change I.symm (I u.val) ∈ T.source
    rw [I.left_inv]
    exact u.property
  have heq : (I ∘ T ∘ I.symm) =ᶠ[𝓝[S] (I u.val)] F := by
    rw [← nativeHalfPlaneSubtype_map_nhds T.source u]
    change ∀ᶠ v in map (fun w : T.source => I w.val) (𝓝 u), _
    rw [eventually_map]
    filter_upwards [hgerm] with v hv
    have hh := congrArg L.symm hv
    change L.symm (L (I (T v.val))) = L.symm (G (L (I v.val))) at hh
    rw [L.symm_apply_apply] at hh
    simpa only [F, Function.comp_apply, I.left_inv] using hh
  have hGL : ContDiffAt ℝ ω G (L (I u.val)) := hG
  have hF : ContDiffAt ℝ ω F (I u.val) :=
    L.symm.contDiff.contDiffAt.comp (I u.val)
      (hGL.comp (I u.val) L.contDiff.contDiffAt)
  have hD := L.symm.hasFDerivAt.comp (I u.val)
    ((hGL.differentiableAt (by simp)).hasFDerivAt.comp (I u.val) L.hasFDerivAt)
  have hW := hD.hasFDerivWithinAt.congr_of_eventuallyEq heq
    (heq.eq_of_nhdsWithin hu)
  have hdet :
      (L.symm.toContinuousLinearMap.comp
        ((fderiv ℝ G (L (I u.val))).comp L.toContinuousLinearMap)).det =
        (fderiv ℝ G (L (I u.val))).det :=
    LinearMap.det_conj (fderiv ℝ G (L (I u.val))).toLinearMap L.symm.toLinearEquiv
  refine ⟨hF.contDiffWithinAt.congr_of_eventuallyEq_of_mem heq hu, ?_⟩
  rw [hW.fderivWithin ((I.uniqueDiffOn_preimage T.open_source) _ hu), hdet]
  exact hpos

/-- Complete analytic compatibility follows from actual local extension germs; no
smoothness is assumed for the clamped expression outside the true overlap image. -/
theorem nativeHalfPlane_analyticOn_positiveWithin_of_germs
    (T : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2))
    (h : ∀ u : T.source, ∃ G : (ℝ × ℝ) → ℝ × ℝ,
      ContDiffAt ℝ ω G (nativeHalfPlanePair u.val) ∧
      0 < (fderiv ℝ G (nativeHalfPlanePair u.val)).det ∧
      (fun v : T.source => nativeHalfPlanePair (T v.val))
        =ᶠ[𝓝 u] fun v => G (nativeHalfPlanePair v.val)) :
    let S := (𝓡∂ 2).symm ⁻¹' T.source ∩ range (𝓡∂ 2)
    ContDiffOn ℝ ω ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) S ∧
      ∀ z ∈ S, 0 < (fderivWithin ℝ ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) S z).det := by
  let I := 𝓡∂ 2
  let S := I.symm ⁻¹' T.source ∩ range I
  have hp (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ S) :
      ContDiffWithinAt ℝ ω (I ∘ T ∘ I.symm) S z ∧
        0 < (fderivWithin ℝ (I ∘ T ∘ I.symm) S z).det := by
    let u : T.source := ⟨I.symm z, hz.1⟩
    obtain ⟨G, hG, hpos, hgerm⟩ := h u
    have hh := nativeHalfPlane_germ_analyticWithin_positive T u G hG hpos hgerm
    have hu : I u.val = z := I.right_inv hz.2
    change ContDiffWithinAt ℝ ω (I ∘ T ∘ I.symm) S (I u.val) ∧
      0 < (fderivWithin ℝ (I ∘ T ∘ I.symm) S (I u.val)).det at hh
    rwa [hu] at hh
  exact ⟨fun z hz => (hp z hz).1, fun z hz => (hp z hz).2⟩

end WP.Geometry.HyperbolicCusps
