import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFiniteFluxChartWeights
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalLogHeightChart

/-! A quotient partition weight pulls back to a smooth compactly
supported weight on a single chosen original coordinate chart. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

/-- A smooth quotient weight supported in one open embedded chart can
be pulled back and extended by zero smoothly. Its support lies in the
same actual original coordinate chart. -/
theorem original_compact_weight_pulls_back_on_chart
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space F]
    (π : F → X) (U : Set F) (hU : IsOpen U)
    (hEmb : Topology.IsEmbedding (fun z : U => π z.val))
    (w : X → ℝ) (hW : HasCompactSupport w) (hWU : tsupport w ⊆ π '' U)
    (hSmooth : ContDiff ℝ ∞ (w ∘ π)) :
    ∃ W : F → ℝ, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ U ∧
      (∀ p ∈ U, W p = w (π p)) ∧
      ∀ p ∈ U, fderiv ℝ W p = fderiv ℝ (w ∘ π) p := by
  classical
  let R (u : U) := π u.val
  let K₀ := R ⁻¹' tsupport w
  let K := Subtype.val '' K₀
  let W : F → ℝ := U.indicator (w ∘ π)
  have hRS : tsupport w ⊆ range R := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := hWU hy
    exact ⟨⟨p,hp⟩,rfl⟩
  have hK₀ : IsCompact K₀ := hEmb.isCompact_iff.mpr (by
    change IsCompact (R '' (R ⁻¹' tsupport w))
    rw [image_preimage_eq_of_subset hRS]
    exact hW)
  have hK : IsCompact K := hK₀.image continuous_subtype_val
  have hKU : K ⊆ U := fun _ ⟨p,_,h⟩ => h ▸ p.property
  have hSupport : support W ⊆ K := by
    intro p hp
    have hW0 : W p ≠ 0 := hp
    have hP : p ∈ U := by
      by_contra hn
      apply hW0
      exact indicator_of_notMem hn _
    have hWp : w (π p) ≠ 0 := by
      simpa only [W,indicator_of_mem hP,comp_apply] using hW0
    exact ⟨⟨p,hP⟩,subset_tsupport w hWp,rfl⟩
  have hSupp : tsupport W ⊆ K := closure_minimal hSupport hK.isClosed
  have hEq (p : F) (hp : p ∈ U) : W =ᶠ[𝓝 p] w ∘ π := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact indicator_of_mem hq _
  have hS : ContDiff ℝ ∞ W := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ U
    · exact hSmooth.contDiffAt.congr_of_eventuallyEq (hEq p hp)
    · have hPK : p ∉ K := fun h => hp (hKU h)
      have hZero : W =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hPK] with q hq
        exact notMem_support.mp (fun h => hq (hSupport h))
      exact contDiffAt_const.congr_of_eventuallyEq hZero
  exact ⟨W,hS,hK.of_isClosed_subset (isClosed_tsupport _) hSupp,hSupp.trans hKU,
    fun p hp => indicator_of_mem hp _,fun p hp => (hEq p hp).fderiv_eq⟩

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original quotient log-height projection is an actual open
embedding upon restriction to each injective open sheet. -/
theorem original_open_injective_log_height_sheet_embedding
    (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hInj : InjOn (OrbitSurface.projection Γ ∘ originalLogHeightChart.symm) U) :
    Topology.IsOpenEmbedding (fun p : U => OrbitSurface.projection Γ (originalLogHeightChart.symm p.val)) := by
  let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
  have hφ : Continuous φ :=
    (OrbitSurface.continuous_projection Γ).comp originalLogHeightChart.symm.continuous
  have hφO : IsOpenMap φ :=
    (OrbitSurface.projection_isCoveringMap Γ).isOpenMap.comp originalLogHeightChart.symm.isOpenMap
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (hφ.comp continuous_subtype_val)
    (fun p q h => Subtype.ext (hInj p.property q.property h))
    (hφO.comp hU.isOpenEmbedding_subtypeVal.isOpenMap)

end WP.Spectral.RelativeGeodesic
