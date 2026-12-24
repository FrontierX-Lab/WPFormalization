import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalCutPatchAreaChange
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalSideAmbientRestriction
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOriginalChartWeights

/-! The original side integrals localize exactly to the chart
supporting a given original quotient weight. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Function MeasureTheory Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- The actual weighted original-side area change is the lifted density
difference on the true part of the original side in the supporting
injective chart. -/
theorem CompactCutIsotopy.actual_original_weighted_area_change_on_side_chart
    (A : CompactCutIsotopy Γ C) (hMeas : MeasurableSet (imageDomain Γ C))
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hProj : ∀ t (z : ℍ), OrbitSurface.projection Γ (L (t,(z.re,Real.log z.im))) =
      A.map t (OrbitSurface.projection Γ z))
    (hZero : ∀ z : ℍ, L (0,(z.re,Real.log z.im)) = z)
    (hDeck : ∀ (a : Γ) (t : ℝ) (z : ℍ), L (t,((a • z).re,Real.log (a • z).im)) =
      a • L (t,(z.re,Real.log z.im)))
    (D : Set (Space Γ C)) (hD : IsOpen D) (hReg : interior (closure D) = D)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hUC : IsCompact (closure U))
    (hPatch : InjOn (OrbitSurface.projection Γ ∘ originalLogHeightChart.symm) U)
    (hSub : (OrbitSurface.projection Γ ∘ originalLogHeightChart.symm) '' U ⊆
      interior (imageDomain Γ C))
    (w : OrbitSurface Γ → ℝ) (hw : Continuous w)
    (hwU : support w ⊆ (OrbitSurface.projection Γ ∘ originalLogHeightChart.symm) '' U) :
    let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
    let D₀ := φ ⁻¹' interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
    let x (z : ℝ × (ℝ × ℝ)) := (L z).re
    let y (z : ℝ × (ℝ × ℝ)) := (L z).im
    let J := poincarePullbackDensity x y (0,(1,0)) (0,(0,1))
    (∫ z in A.imageSide D, w ((A.map 1).symm z.val) ∂(canonicalArea Γ C)) -
      (∫ z in D, w z.val ∂(canonicalArea Γ C)) =
        ∫ p in U ∩ D₀, w (φ p) * (J (1,p) - J (0,p)) := by
  let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
  let E := interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
  let D₀ := φ ⁻¹' E
  let S := U ∩ D₀
  let D' : Set (Space Γ C) := Subtype.val ⁻¹' (φ '' S)
  have hφ : Continuous φ :=
    (OrbitSurface.continuous_projection Γ).comp originalLogHeightChart.symm.continuous
  obtain ⟨hE,_,hSide⟩ := regular_relative_side_ambient_interior (imageDomain Γ C) D hD hReg
  change IsOpen E at hE
  have hS : IsOpen S := hU.inter (hE.preimage hφ)
  have hSsub : φ '' S ⊆ imageDomain Γ C :=
    (image_mono inter_subset_left).trans (hSub.trans interior_subset)
  have hD' : D' = D ∩ Subtype.val ⁻¹' (φ '' U) := by
    ext z
    constructor
    · rintro ⟨p,⟨hpU,hpD⟩,hpz⟩
      have hzJ : z.val ∈ interior (imageDomain Γ C) := hpz ▸ hSub ⟨p,hpU,rfl⟩
      have hzE : z.val ∈ E := hpz ▸ (show φ p ∈ E from hpD)
      exact ⟨((hSide z hzJ).1).mp hzE,⟨p,hpU,hpz⟩⟩
    · rintro ⟨hz,⟨p,hpU,hpz⟩⟩
      have hzJ : z.val ∈ interior (imageDomain Γ C) := hpz ▸ hSub ⟨p,hpU,rfl⟩
      have hzE : z.val ∈ E := ((hSide z hzJ).1).mpr hz
      have hpE : φ p ∈ E := hpz.symm ▸ hzE
      exact ⟨p,⟨hpU,hpE⟩,hpz⟩
  have hDsub : D' ⊆ D := hD'.symm ▸ inter_subset_left
  have hSmall :
      (∫ z in D, w z.val ∂(canonicalArea Γ C)) =
        ∫ z in D', w z.val ∂(canonicalArea Γ C) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hDsub
    intro z hz
    by_contra hn
    exact hz.2 (hD'.symm ▸ ⟨hz.1,hwU hn⟩)
  have hMovedOpen : IsOpen (A.imageSide D) := by
    rw [A.imageSide_eq]
    exact (A.restrict 1).isOpenMap _ hD
  have hMovedSub : A.imageSide D' ⊆ A.imageSide D := by
    rw [A.imageSide_eq,A.imageSide_eq]
    exact image_mono hDsub
  have hMovedSmall :
      (∫ z in A.imageSide D, w ((A.map 1).symm z.val) ∂(canonicalArea Γ C)) =
        ∫ z in A.imageSide D', w ((A.map 1).symm z.val) ∂(canonicalArea Γ C) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hMovedOpen.measurableSet hMovedSub
    intro z hz
    rw [A.imageSide_eq,A.imageSide_eq] at hz
    obtain ⟨p,hp,rfl⟩ := hz.1
    change w ((A.map 1).symm (A.map 1 p.val)) = 0
    rw [(A.map 1).symm_apply_apply]
    by_contra hn
    exact hz.2 ⟨p,hD'.symm ▸ ⟨hp,hwU hn⟩,rfl⟩
  change (∫ z in A.imageSide D, w ((A.map 1).symm z.val) ∂(canonicalArea Γ C)) -
      (∫ z in D, w z.val ∂(canonicalArea Γ C)) = _
  rw [hMovedSmall,hSmall]
  exact A.actual_original_cut_patch_area_change hMeas L hL hProj hZero hDeck S (closure U)
    hS.measurableSet hUC (inter_subset_left.trans subset_closure)
    (hPatch.mono inter_subset_left) hSsub w hw

end WP.Spectral.RelativeGeodesic
