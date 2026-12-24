import Papers.WP.Proof.External.Classical.ClosedCutSignedTransport
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOriginalLocalFluxIdentity
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalWeightedFluxAssembly

/-! Stokes for the actual original finite cut and its original ambient
straightening. All areas are the given canonical area, and the boundary
terms use the given coherent annuli and their original parametrizations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps (real_contMDiffAt_of_complex)
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "π" => OrbitSurface.projection Γ
local notation "Q" => originalLogHeightChart.symm
local notation "φ" => (π ∘ originalLogHeightChart.symm)
local notation "Dlog" D => (φ ⁻¹' interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D)))

private theorem contMDiff_original_log_height_projection :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) φ := by
  have hQ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) Q := by
    intro w
    have hUp := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiffAt_ofComplex (Q w).im_pos)).of_le
      (show (⊤ : ℕ∞) ≤ ω from le_top)
    have hC : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (Q p : ℂ)) := contDiff_originalLogHeightChart_symm_complex
    convert hUp.comp w hC.contMDiff.contMDiffAt using 1
    funext p
    exact (UpperHalfPlane.ofComplex_apply (Q p)).symm
  have hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) π := fun z =>
    (real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ z)).of_le le_top
  exact hπ.comp hQ

private theorem integrable_bounded_compact_weight_pullback
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (F : X → Y) (hF : Continuous F)
    (w : Y → ℝ) (hw : Continuous w) (hWC : HasCompactSupport w) :
    Integrable (w ∘ F) μ := by
  obtain ⟨M,hM⟩ := hWC.exists_bound_of_continuous hw
  exact Integrable.of_bound (hw.comp hF |>.aestronglyMeasurable) M
    (Filter.Eventually.of_forall fun p => hM (F p))

/-- The actual compactly supported original side motion changes the
physical area by the signed original annulus endpoint sweeps. The
measurable-image condition holds for the actual original closed
invariant finite-cut pieces. -/
theorem signedCutTransport_actual
    (hMeas : MeasurableSet (imageDomain Γ C)) : SignedCutTransport Γ C := by
  classical
  intro hFin n D f hD hReg hF hDis hFront motion annulus
  let μ := canonicalArea Γ C
  let _ : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hFin⟩
  let J := interior (imageDomain Γ C)
  let D₀ := Dlog D
  have hφ : Continuous φ :=
    (OrbitSurface.continuous_projection Γ).comp originalLogHeightChart.symm.continuous
  have hφO : IsOpenMap φ := (OrbitSurface.projection_isCoveringMap Γ).isOpenMap.comp
    originalLogHeightChart.symm.isOpenMap
  have hφS : Surjective φ := (OrbitSurface.projection_surjective Γ).comp originalLogHeightChart.symm.surjective
  have hφD : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) φ :=
    contMDiff_original_log_height_projection
  have hQData (i : Fin n) := smoothClosedLoop_exists_smooth_regular_deck_lift Γ (f i) (hF i).2.1
  choose q δ hq hqReg hqProj hqDeck using hQData
  obtain ⟨U,u,hU,hFU,hUI,hu,hLevel⟩ := actual_original_signed_side_level D f hD hReg hF hDis hFront
  have hTrace (i : Fin n) (t : ℝ) : π (q i t) ∈ Subtype.val '' (f i).trace := by
    have hPer : Periodic (π ∘ q i) 1 := by
      intro s
      change π (q i (s+1)) = π (q i s)
      rw [hqDeck]
      exact OrbitSurface.projection_smul Γ (δ i) (q i s)
    obtain ⟨s,hs,hEq⟩ := hPer.exists_mem_Ico₀ zero_lt_one t
    let s' : unitInterval := ⟨s,hs.1,hs.2.le⟩
    exact ⟨(f i).map s',⟨s',rfl⟩,(hqProj i s').symm.trans hEq.symm⟩
  have hpLift (i : Fin n) (t : ℝ) : φ (originalLogHeightChart (q i t)) ∈
      ⋃ i, (Subtype.val : Space Γ C → OrbitSurface Γ) '' (f i).trace := by
    change π (Q (originalLogHeightChart (q i t))) ∈ _
    rw [originalLogHeightChart.symm_apply_apply]
    exact mem_iUnion.mpr ⟨i,hTrace i t⟩
  have hpU (i : Fin n) (t : ℝ) : originalLogHeightChart (q i t) ∈ U := hFU (hpLift i t)
  have hpFront (i : Fin n) (t : ℝ) : originalLogHeightChart (q i t) ∈ frontier D₀ :=
    (original_closed_side_frontier_eq_lifted_contours D f hD hReg hFront _ (hUI (hpU i t))).mpr (hpLift i t)
  have hSigns (i : Fin n) := original_contour_has_constant_signed_orientation u
    (fun s => originalLogHeightChart (q i s)) (hu.of_le (by simp))
    ((contDiff_originalLogHeightChart_comp (q i) (hq i)).of_le (by simp))
    (fun t => (hLevel _ (hpU i t)).2.1.mpr (hpFront i t))
    (fun t => (hLevel _ (hpU i t)).2.2 (hpFront i t))
    (fun t => original_log_height_derivative_ne_zero (q i) (hq i) t (hqReg i t))
  choose sign hSign hOri using hSigns
  refine ⟨sign,hSign,?_⟩
  intro k
  let A := motion k
  obtain ⟨L,hL,hProjection,h0,hDeck,hFixed⟩ := A.exists_actual_smooth_ambient_lift
  obtain ⟨K,hK,hKJ,hFix⟩ := A.supported
  let I := {z : OrbitSurface Γ // z ∈ J}
  have hAtlas (z : I) : ∃ S : Set (ℝ × ℝ),
      IsOpen S ∧ z.val ∈ φ '' S ∧ IsCompact (closure S) ∧ InjOn φ S ∧ φ '' S ⊆ J ∧
        (S ⊆ D₀ ∨ Disjoint S D₀ ∨ Nonempty (OriginalClosedSideBoundaryChart f q D₀ S)) := by
    obtain ⟨p,hp⟩ := hφS z.val
    have hpJ : p ∈ φ ⁻¹' J := by
      change φ p ∈ J
      rw [hp]
      exact z.property
    obtain ⟨S,hS,hpS,hSC,hSI,hSJ,hForm⟩ :=
      actual_original_closed_side_flux_chart_cover D f hD hReg (fun i => (hF i).1) hDis hFront
        q δ hq hqReg hqProj hqDeck p hpJ
    exact ⟨S,hS,⟨p,hpS,hp⟩,hSC,hSI,hSJ,hForm⟩
  choose S hS hCover hSC hSI hSJ hForm using hAtlas
  let O (j : I) := φ '' S j
  have hOO (j : I) : IsOpen (O j) := hφO _ (hS j)
  have hOC (j : I) : IsCompact (closure (O j)) := by
    have hc := (hSC j).image hφ
    exact hc.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono subset_closure) hc.isClosed)
  have hOcover : J ⊆ ⋃ j : I, O j := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hCover ⟨z,hz⟩⟩
  obtain ⟨T,w,hw⟩ := exists_finite_compact_smooth_flux_chart_weights 𝓘(ℝ, ℂ)
    K J hK isOpen_interior hKJ O hOO hOC hOcover
  obtain ⟨V,hV,hKV,hUnity⟩ := hw.2
  have hwSmooth (j : ↥T) : ContDiff ℝ ∞ (w j ∘ φ) := ((hw.1 j).1.comp hφD).contDiff
  have hwCont (j : ↥T) : Continuous (w j) := (hw.1 j).1.continuous
  let x (p : ℝ × (ℝ × ℝ)) := (L p).re
  let y (p : ℝ × (ℝ × ℝ)) := (L p).im
  have hRData (j : ↥T) := A.exists_actual_quotient_flux_remainder L hL hDeck hFixed
    K hK.isClosed hFix (w j) ((hwSmooth j).of_le (by simp))
  choose R hRC hRK hRL using hRData
  have hRCommon (z : OrbitSurface Γ) : ∑ j : ↥T, R j z = 0 := by
    apply actual_quotient_flux_remainders_cancel w R K V hV hKV hUnity x y
       ((Complex.reCLM.contDiff.comp hL).differentiable (by simp))
       ((Complex.imCLM.contDiff.comp hL).differentiable (by simp)) _ _
       (fun j => hRL j) z
    · intro p hp t
      have hStay (s : ℝ) : L (s,p) = Q p := by
        have h := hFixed (Q p) (fun r => hFix r _ hp) s
        change L (s,originalLogHeightChart (Q p)) = Q p at h
        rw [originalLogHeightChart.apply_symm_apply] at h
        exact h
      have h := (hStay t).trans (hStay 0).symm
      exact ⟨congrArg UpperHalfPlane.re h,congrArg UpperHalfPlane.im h⟩
    · exact fun j => (hwSmooth j).differentiable (by simp)
  have hLocal (j : ↥T) :
      (∫ z in A.restrict 1 '' D, w j ((A.restrict 1).symm z).val ∂μ) -
        (∫ z in D, w j z.val ∂μ) =
      (∑ i : Fin n, sign i * ∫ t in (0 : ℝ)..1, weightedOriginalContourFlux L (q i) (w j) t) -
        ∫ z in D, R j z.val ∂μ := by
    have hChartSign (c : OriginalClosedSideBoundaryChart f q D₀ (S j.val)) :
        let θ (l : ℝ) := (c.coordinates (originalLogHeightChart (c.shift • q c.component l))).1
        (if c.above then 1 else -1 : ℝ) * (if θ c.first ≤ θ c.last then 1 else -1 : ℝ) =
          sign c.component :=
      c.actual_chart_orientation_eq_contour_sign D hD hReg hFront (hS j.val) (hSJ j.val)
        (hq c.component) (hqReg c.component) (hTrace c.component) U u hU hu hFU hUI hLevel
        (sign c.component) (hSign c.component) (hOri c.component)
    have hC := A.actual_original_local_weighted_flux_identity hMeas L hL hProjection h0 hDeck D f hD
      hReg hFront (fun i => (hF i).1) q δ hq hqProj hqDeck hTrace sign (S j.val)
      (hS j.val) (hSC j.val) (hSI j.val) (hSJ j.val) (hForm j.val) hChartSign (w j) (R j)
      (hwCont j) (hRC j) (hw.1 j).2.1 (hw.1 j).2.2 (hRL j) (hwSmooth j)
    rw [A.imageSide_eq] at hC
    exact hC
  have hBoundary (i : Fin n) :
      (∑ j : ↥T, ∫ t in (0 : ℝ)..1, weightedOriginalContourFlux L (q i) (w j) t) =
        annulus.endpointSweep k i :=
    (A.sum_weighted_original_contour_flux L hL hFixed K hFix w hwCont
      (fun z hz => hUnity z (hKV hz)) (q i) (hq i)).trans
      (annulus.actual_unweighted_original_contour_flux_eq_endpointSweep k i (hF i).2.1
        L hL hProjection h0 hDeck (q i) (hq i) (hqProj i))
  let K₀ : Set (Space Γ C) := Subtype.val ⁻¹' K
  have hFixedOnSide : ∀ z ∉ K₀, A.restrict 1 z = z := fun z hz => Subtype.ext (hFix 1 z.val hz)
  have hRintegrable (j : ↥T) : Integrable (R j ∘ (Subtype.val : Space Γ C → OrbitSurface Γ)) μ :=
    integrable_bounded_compact_weight_pullback μ Subtype.val continuous_subtype_val (R j) (hRC j)
      (hK.of_isClosed_subset (isClosed_tsupport _) (hRK j))
  have hWintegrable (j : ↥T) : Integrable (w j ∘ (Subtype.val : Space Γ C → OrbitSurface Γ)) μ :=
    integrable_bounded_compact_weight_pullback μ Subtype.val continuous_subtype_val (w j)
      (hwCont j) (hw.1 j).2.1
  have hWintegrableMove (j : ↥T) :
      Integrable ((w j ∘ (Subtype.val : Space Γ C → OrbitSurface Γ)) ∘ (A.restrict 1).symm) μ :=
    integrable_bounded_compact_weight_pullback μ (Subtype.val ∘ (A.restrict 1).symm)
      (continuous_subtype_val.comp (A.restrict 1).symm.continuous) (w j) (hwCont j) (hw.1 j).2.1
  change μ.real (A.imageSide D) - μ.real D = _
  rw [A.imageSide_eq]
  exact area_change_from_original_weighted_flux_patches μ (A.restrict 1) D K₀ hD.measurableSet
    hFixedOnSide (fun j => w j ∘ Subtype.val) (fun j => R j ∘ Subtype.val)
    (fun z hz => hUnity z.val (hKV hz)) hWintegrable hWintegrableMove hRintegrable
    (fun z => hRCommon z.val) sign (annulus.endpointSweep k)
    (fun j i => ∫ t in (0 : ℝ)..1, weightedOriginalContourFlux L (q i) (w j) t)
    hLocal hBoundary

end WP.Spectral.RelativeGeodesic
