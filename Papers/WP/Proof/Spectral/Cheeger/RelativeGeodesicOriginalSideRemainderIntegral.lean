import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFluxQuotientRemainder
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalWeightedSideChart

/-! The local weight derivative term is exactly the actual original
quotient inverse-image integral of the descended remainder. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Filter Function MeasureTheory Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "π" => OrbitSurface.projection Γ
local notation "φ" => (π ∘ originalLogHeightChart.symm)

/-- At the initial time, the actual lifted Poincaré density is the
original logarithmic-height measure density. -/
theorem actual_ambient_poincare_density_at_start
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hZero : ∀ z : ℍ, L (0,originalLogHeightChart z) = z)
    (p : ℝ × ℝ) :
    poincarePullbackDensity (fun z => (L z).re) (fun z => (L z).im) (0,(1,0)) (0,(0,1)) (0,p) =
      originalLogHeightAreaDensity p := by
  let x (z : ℝ × (ℝ × ℝ)) := (L z).re
  let y (z : ℝ × (ℝ × ℝ)) := (L z).im
  let j := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hx : Differentiable ℝ x := (Complex.reCLM.contDiff.comp hL).differentiable (by simp)
  have hy : Differentiable ℝ y := (Complex.imCLM.contDiff.comp hL).differentiable (by simp)
  have hX : x ∘ j = fun z => (originalLogHeightChart.symm z).re := by
    funext z
    have h := hZero (originalLogHeightChart.symm z)
    rw [originalLogHeightChart.apply_symm_apply] at h
    exact congrArg UpperHalfPlane.re h
  have hY : y ∘ j = fun z => (originalLogHeightChart.symm z).im := by
    funext z
    have h := hZero (originalLogHeightChart.symm z)
    rw [originalLogHeightChart.apply_symm_apply] at h
    exact congrArg UpperHalfPlane.im h
  have h := poincare_pullback_density_comp x y j p (1,0) (0,1)
    (hx (j p)) (hy (j p)) j.differentiableAt
  rw [j.hasFDerivAt.fderiv,hX,hY] at h
  exact h.symm

/-- The actual remainder vanishes whenever the quotient weight vanishes
on a neighborhood of the original point. -/
theorem actual_quotient_flux_remainder_support_in_weight
    (w R : OrbitSurface Γ → ℝ)
    (x y : ℝ × (ℝ × ℝ) → ℝ)
    (hR : ∀ p, R (φ p) = originalFluxWeightRemainder (w ∘ φ) x y p) :
    support R ⊆ tsupport w := by
  intro z hz
  by_contra hn
  obtain ⟨p,hp⟩ := (OrbitSurface.projection_surjective Γ).comp originalLogHeightChart.symm.surjective z
  have hφ : Continuous φ :=
    (OrbitSurface.continuous_projection Γ).comp originalLogHeightChart.symm.continuous
  have hSupport : tsupport (w ∘ φ) ⊆ φ ⁻¹' tsupport w :=
    closure_minimal (fun q h => subset_tsupport w h) ((isClosed_tsupport w).preimage hφ)
  have hZ : p ∉ tsupport (w ∘ φ) := by
    intro h
    exact hn (show z ∈ tsupport w from hp ▸ (show φ p ∈ tsupport w from hSupport h))
  have hDiff : fderiv ℝ (w ∘ φ) p = 0 :=
    notMem_support.mp (fun h => hZ (support_fderiv_subset ℝ h))
  have h0 := hR p
  rw [hp] at h0
  simp only [originalFluxWeightRemainder,hDiff,zero_apply,zero_mul,sub_self,zero_div] at h0
  exact hz h0

/-- The actual quotient remainder integral over the original side is
its local chart expression, with the correct original area density. -/
theorem CompactCutIsotopy.actual_original_quotient_remainder_in_side_chart
    (A : CompactCutIsotopy Γ C) (hMeas : MeasurableSet (imageDomain Γ C))
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hProj : ∀ t (z : ℍ), π (L (t,(z.re,Real.log z.im))) = A.map t (π z))
    (hZero : ∀ z : ℍ, L (0,(z.re,Real.log z.im)) = z)
    (hDeck : ∀ (a : Γ) (t : ℝ) (z : ℍ), L (t,((a • z).re,Real.log (a • z).im)) =
      a • L (t,(z.re,Real.log z.im)))
    (D : Set (Space Γ C)) (hD : IsOpen D) (hReg : interior (closure D) = D)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hInj : InjOn φ U)
    (hSub : φ '' U ⊆ interior (imageDomain Γ C))
    (w R : OrbitSurface Γ → ℝ) (hRC : Continuous R) (hRSupport : support R ⊆ φ '' U)
    (hR : ∀ p, R (φ p) = originalFluxWeightRemainder (w ∘ φ)
      (fun z => (L z).re) (fun z => (L z).im) p)
    (W : ℝ × ℝ → ℝ) (hW : ∀ p ∈ U, fderiv ℝ W p = fderiv ℝ (w ∘ φ) p) :
    let D₀ := φ ⁻¹' interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
    let A₀ := integratedPoincareFlux (fun z => (L z).re) (fun z => (L z).im) (1,0)
    let B₀ := integratedPoincareFlux (fun z => (L z).re) (fun z => (L z).im) (0,1)
    (∫ z in D, R z.val ∂(canonicalArea Γ C)) =
      ∫ p in U ∩ D₀, fderiv ℝ W p (1,0) * B₀ p - fderiv ℝ W p (0,1) * A₀ p := by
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
      (∫ z in D, R z.val ∂(canonicalArea Γ C)) =
        ∫ z in D', R z.val ∂(canonicalArea Γ C) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hDsub
    intro z hz
    by_contra hn
    exact hz.2 (hD'.symm ▸ ⟨hz.1,hRSupport hn⟩)
  have hDImage : Subtype.val '' D' = φ '' S := by
    apply image_preimage_eq_of_subset
    simpa only [Subtype.range_coe] using hSsub
  rw [hSmall,integral_canonical_area_eq_actual_orbit_image hMeas D' R,hDImage]
  have hI := A.integral_actual_ambient_quotient_patch L hL hProj hZero hDeck
    0 S hS.measurableSet (hInj.mono inter_subset_left) R hRC.stronglyMeasurable
  change (∫ z in A.map 0 '' (φ '' S), R z ∂(OrbitSurface.area Γ)) = _ at hI
  rw [A.start,Homeomorph.refl_apply,image_id] at hI
  rw [hI]
  apply setIntegral_congr_fun hS.measurableSet
  intro p hp
  have hZero' (z : ℍ) : L (0,originalLogHeightChart z) = z := hZero z
  change poincarePullbackDensity (fun z => (L z).re) (fun z => (L z).im)
      (0,(1,0)) (0,(0,1)) (0,p) * R (φ p) = _
  rw [actual_ambient_poincare_density_at_start L hL hZero']
  change originalLogHeightAreaDensity p * R (φ p) = _
  rw [hR,originalFluxWeightRemainder]
  change _ = fderiv ℝ W p (1,0) * integratedPoincareFlux (fun z => (L z).re) (fun z => (L z).im) (0,1) p -
    fderiv ℝ W p (0,1) * integratedPoincareFlux (fun z => (L z).re) (fun z => (L z).im) (1,0) p
  rw [hW p hp.1]
  have hPos : originalLogHeightAreaDensity p ≠ 0 := by
    rw [originalLogHeightAreaDensity_eq_exp]
    exact Real.exp_ne_zero _
  field_simp

end WP.Spectral.RelativeGeodesic
