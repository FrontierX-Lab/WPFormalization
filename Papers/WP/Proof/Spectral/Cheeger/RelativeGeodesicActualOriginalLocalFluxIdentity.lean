import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOriginalGraphChartStokes
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalBoundaryChartFlux
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalSideRemainderIntegral
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalBoundaryChartActualOrientation

/-! Assemble the exact area, original boundary flux, and differentiated
weight for one actual chart of the original cut. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
open Filter Function MeasureTheory Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "π" => OrbitSurface.projection Γ
local notation "φ" => (π ∘ originalLogHeightChart.symm)
local notation "Dlog" D => (φ ⁻¹' interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D)))

private theorem original_weighted_flux_full_chart
    (W : ℝ × ℝ → ℝ) (hW : ContDiff ℝ 1 W) (hWC : HasCompactSupport W)
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hPos : ∀ p, y p ≠ 0) (S : Set (ℝ × ℝ)) (hWS : tsupport W ⊆ S) :
    let J := poincarePullbackDensity x y (0,(1,0)) (0,(0,1))
    let A := integratedPoincareFlux x y (1,0)
    let B := integratedPoincareFlux x y (0,1)
    (∫ p in S, W p * (J (1,p) - J (0,p))) =
      - ∫ p in S, (fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p) := by
  intro J A B
  obtain ⟨hDiff,hDensity⟩ := integrated_poincare_flux_area_change x y hx hy hPos
  have hWhole := oriented_whole_chart_weighted_stokes A B W (hDiff _) (hDiff _) hW hWC
  change (∫ p : ℝ × ℝ, W p * (fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1))) =
    -∫ p : ℝ × ℝ, (fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p) at hWhole
  have hF : (∫ p in S, W p * (J (1,p) - J (0,p))) =
      ∫ p : ℝ × ℝ, W p * (J (1,p) - J (0,p)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have h0 : W p = 0 := notMem_support.mp fun h => hp (hWS (subset_tsupport W h))
    rw [h0,zero_mul]
  have hR : (∫ p in S, fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p) =
      ∫ p : ℝ × ℝ, (fderiv ℝ W p (1,0) * B p - fderiv ℝ W p (0,1) * A p) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have h0 : fderiv ℝ W p = 0 := notMem_support.mp fun h => hp (hWS (support_fderiv_subset ℝ h))
    simp [h0]
  dsimp only [J] at hF ⊢
  simp_rw [hDensity] at hF ⊢
  rw [← hR] at hWhole
  exact hF.trans hWhole

/-- Each supporting original chart contributes the weighted flux of
its actual original boundary component, with the already fixed sign,
and the actual quotient weight remainder. -/
theorem CompactCutIsotopy.actual_original_local_weighted_flux_identity
    {n : ℕ} (A : CompactCutIsotopy Γ C) (hMeas : MeasurableSet (imageDomain Γ C))
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hProj : ∀ t (z : ℍ), π (L (t,(z.re,Real.log z.im))) = A.map t (π z))
    (hZero : ∀ z : ℍ, L (0,(z.re,Real.log z.im)) = z)
    (hDeck : ∀ (a : Γ) (t : ℝ) (z : ℍ), L (t,((a • z).re,Real.log (a • z).im)) =
      a • L (t,(z.re,Real.log z.im)))
    (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C)) (hD : IsOpen D)
    (hReg : interior (closure D) = D) (hFront : frontier D = ⋃ i, (f i).trace)
    (hSimple : ∀ i, (f i).Simple)
    (q : Fin n → ℝ → ℍ) (δ : Fin n → Γ) (hq : ∀ i, ContDiff ℝ ∞ (fun t => (q i t : ℂ)))
    (hqProj : ∀ i (t : unitInterval), π (q i t.val) = ((f i).map t).val)
    (hqDeck : ∀ i t, q i (t+1) = δ i • q i t)
    (hTrace : ∀ i t, π (q i t) ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) '' (f i).trace)
    (sign : Fin n → ℝ)
    (S : Set (ℝ × ℝ)) (hS : IsOpen S) (hSC : IsCompact (closure S))
    (hSInj : InjOn φ S) (hSI : φ '' S ⊆ interior (imageDomain Γ C))
    (hChart : S ⊆ (Dlog D) ∨ Disjoint S (Dlog D) ∨
      Nonempty (OriginalClosedSideBoundaryChart f q (Dlog D) S))
    (hChartSign : ∀ c : OriginalClosedSideBoundaryChart f q (Dlog D) S,
      let θ (l : ℝ) := (c.coordinates (originalLogHeightChart (c.shift • q c.component l))).1
      (if c.above then 1 else -1 : ℝ) * (if θ c.first ≤ θ c.last then 1 else -1 : ℝ) =
        sign c.component)
    (w R : OrbitSurface Γ → ℝ) (hw : Continuous w) (hR : Continuous R)
    (hwC : HasCompactSupport w) (hwS : tsupport w ⊆ φ '' S)
    (hRlocal : ∀ p, R (φ p) = originalFluxWeightRemainder (w ∘ φ)
      (fun z => (L z).re) (fun z => (L z).im) p)
    (hwSmooth : ContDiff ℝ ∞ (w ∘ φ)) :
    (∫ z in A.imageSide D, w ((A.map 1).symm z.val) ∂(canonicalArea Γ C)) -
      (∫ z in D, w z.val ∂(canonicalArea Γ C)) =
      (∑ i : Fin n, sign i * ∫ t in (0 : ℝ)..1, weightedOriginalContourFlux L (q i) w t) -
        ∫ z in D, R z.val ∂(canonicalArea Γ C) := by
  classical
  let E := interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
  let D₀ := Dlog D
  let x (p : ℝ × (ℝ × ℝ)) := (L p).re
  let y (p : ℝ × (ℝ × ℝ)) := (L p).im
  let J := poincarePullbackDensity x y (0,(1,0)) (0,(0,1))
  let A₀ := integratedPoincareFlux x y (1,0)
  let B₀ := integratedPoincareFlux x y (0,1)
  have hφ : Continuous φ :=
    (OrbitSurface.continuous_projection Γ).comp originalLogHeightChart.symm.continuous
  have hDO : IsOpen D₀ := isOpen_interior.preimage hφ
  have hSD : MeasurableSet (S ∩ D₀) := (hS.inter hDO).measurableSet
  have hww : support w ⊆ φ '' S := (subset_tsupport w).trans hwS
  have hRR : support R ⊆ φ '' S :=
    (actual_quotient_flux_remainder_support_in_weight w R x y hRlocal).trans hwS
  obtain ⟨W,hW,hWC,hWS,hWL,hWD⟩ := original_compact_weight_pulls_back_on_chart φ S hS
    (original_open_injective_log_height_sheet_embedding S hS hSInj).isEmbedding
    w hwC hwS hwSmooth
  have hArea := A.actual_original_weighted_area_change_on_side_chart hMeas L hL hProj hZero hDeck
    D hD hReg S hS hSC hSInj hSI w hw hww
  have hAreaW :
      (∫ p in S ∩ D₀, w (φ p) * (J (1,p) - J (0,p))) =
        ∫ p in S ∩ D₀, W p * (J (1,p) - J (0,p)) :=
    setIntegral_congr_fun hSD (fun p hp => congrArg (fun z => z * (J (1,p) - J (0,p))) (hWL p hp.1).symm)
  rw [hArea,hAreaW]
  have hRem := A.actual_original_quotient_remainder_in_side_chart hMeas L hL hProj hZero hDeck
    D hD hReg S hS hSInj hSI w R hR hRR hRlocal W hWD
  rw [hRem]
  have hx : ContDiff ℝ 2 x := (Complex.reCLM.contDiff.comp hL).of_le (by simp)
  have hy : ContDiff ℝ 2 y := (Complex.imCLM.contDiff.comp hL).of_le (by simp)
  have hY (p : ℝ × (ℝ × ℝ)) : y p ≠ 0 := (L p).im_ne_zero
  have hFlux0 (i : Fin n) (hAvoid : ∀ p ∈ S, φ p ∉ Subtype.val '' (f i).trace) :
      (∫ t in (0 : ℝ)..1, weightedOriginalContourFlux L (q i) w t) = 0 := by
    have hVan (t : ℝ) : w (π (q i t)) = 0 := by
      by_contra h
      obtain ⟨p,hp,he⟩ := hww h
      exact hAvoid p hp (he.symm ▸ hTrace i t)
    simp only [weightedOriginalContourFlux,hVan,zero_mul,intervalIntegral.integral_zero]
  have hAvoidOfNoFront (h : ∀ p ∈ S, p ∉ frontier D₀) (i : Fin n) (p : ℝ × ℝ) (hp : p ∈ S) :
      φ p ∉ (Subtype.val : Space Γ C → OrbitSurface Γ) '' (f i).trace := by
    intro hm
    exact h p hp ((original_closed_side_frontier_eq_lifted_contours D f hD hReg hFront p
      (hSI ⟨p,hp,rfl⟩)).mpr (mem_iUnion.mpr ⟨i,hm⟩))
  rcases hChart with hInside | hOutside | hBoundary
  · rw [show S ∩ D₀ = S from inter_eq_left.mpr hInside]
    have hAvoid (p : ℝ × ℝ) (hp : p ∈ S) : p ∉ frontier D₀ := by
      rw [frontier,hDO.interior_eq]
      exact fun h => h.2 (hInside hp)
    have hAll (i : Fin n) := hFlux0 i (hAvoidOfNoFront hAvoid i)
    simp only [hAll,mul_zero,Finset.sum_const_zero,zero_sub]
    exact original_weighted_flux_full_chart W (hW.of_le (by simp)) hWC x y hx hy hY S hWS
  · rw [show S ∩ D₀ = ∅ from hOutside.inter_eq]
    have hAvoid (p : ℝ × ℝ) (hp : p ∈ S) : p ∉ frontier D₀ := by
      intro h
      obtain ⟨z,hz,hd⟩ := mem_closure_iff.mp (frontier_subset_closure h) S hS hp
      exact disjoint_left.mp hOutside hz hd
    have hAll (i : Fin n) := hFlux0 i (hAvoidOfNoFront hAvoid i)
    simp only [hAll,mul_zero,Finset.sum_const_zero,setIntegral_empty,zero_sub,neg_zero]
  · obtain ⟨c⟩ := hBoundary
    have hC := original_weighted_area_change_in_positive_graph_chart c.coordinates c.coordinates_positive
      c.graph (c.graph_smooth.of_le (by simp)) c.above S D₀ hSD c.side W (hW.of_le (by simp)) hWC hWS x y hx hy hY
    have hGraph := c.weighted_graph_flux_in_original_contour (hSimple c.component)
      (hq c.component) (hqProj c.component) (δ c.component) (hqDeck c.component)
      L hL hDeck w hw hww W hW.continuous ((subset_tsupport W).trans hWS) hWL
    have hSign := hChartSign c
    dsimp only [x,y] at hC hGraph hSign
    rw [hGraph,← mul_assoc,hSign] at hC
    have hAll (i : Fin n) (hi : i ≠ c.component) := hFlux0 i (c.other_traces_avoided i hi)
    rw [Finset.sum_eq_single_of_mem c.component (Finset.mem_univ _) (fun j _ hj => by rw [hAll j hj,mul_zero])]
    exact hC

end WP.Spectral.RelativeGeodesic
