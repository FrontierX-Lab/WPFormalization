import Papers.WP.Proof.Geometry.ActualGlobalTrialEnergy.ActualCallerTrialCellEnergy
import Papers.WP.Proof.Geometry.ActualGlobalTrialEnergy.FiniteSaturatedEnergyCover
import Papers.WP.Proof.Geometry.ActualGlobalTrialEnergy.ActualNativePeriodCellCover

/-! Whole-caller weak energy with the old outer strips counted once. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_global_trial_energy_budget (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (gx gy Gx Gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u) gx gy)
    (hglobal : WeakGradientOn (planeInterior (pieceDomain Gamma F z))
      (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) U) Gx Gy)
    (hEq : EqOn (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) U)
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u)
      (planeInterior (actualTrimmedPieceDomain Gamma F z b))) :
    let K := pieceGroup Gamma F z
    let C := pieceDomain Gamma F z
    let B := ConnectedComponents (boundary K C)
    let lift := boundaryComponentLift Gamma F hs hd z hz
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
    let R := fun k : B => physicalTrimmingRadius (ell k) b
    let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
    let base : C := ⟨z, subset_closure (mem_cutComponent Gamma F z hz)⟩
    ∀ (lo hi : B → ℝ) (v dx dy : B → Plane → ℂ),
      (∀ k, (e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆ C) →
      (∀ k, (lo k = 0 ∧ hi k = R k + 1) ∨ (lo k = -(R k + 1) ∧ hi k = 0)) →
      (∀ k, WeakGradientOn (openCylinder (lo k) (hi k)) (v k) (dx k) (dy k)) →
      (∀ k p, p.1 ∈ Icc (lo k) (hi k) → U (projection K C base ((e k).symm p)) = v k p) →
      actualPairedOuterBandBudget Gamma F hs hd z hz b gx gy lo hi dx dy →
      domainGradientEnergy K C Gx Gy ≤
        3 * domainGradientEnergy K (actualTrimmedPieceDomain Gamma F z b) gx gy := by
  dsimp only
  intro lo hi v dx dy hfull hside hlocal hvalue hPair
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let Cb := actualTrimmedPieceDomain Gamma F z b
  let hI := pieceDomain_interior_nonempty Gamma F z hz
  let hIb := actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall
  let B := ConnectedComponents (boundary K C)
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let R := fun k : B => physicalTrimmingRadius (ell k) b
  let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
  let base : C := ⟨z, subset_closure (mem_cutComponent Gamma F z hz)⟩
  let rho := fun z : ℍ => ENNReal.ofReal
    (z.im ^ 2 * (‖Gx (z.re, z.im)‖ ^ 2 + ‖Gy (z.re, z.im)‖ ^ 2))
  let oldrho := fun z : ℍ => ENNReal.ofReal
    (z.im ^ 2 * (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2))
  let f := C.indicator rho
  let S (k : B) := (e k).symm '' (Ioo (lo k) (hi k) ×ˢ Ico (0 : ℝ) 1)
  obtain ⟨loO, hiO, hAligned, hInside, hPairBound, hOldBound⟩ := hPair
  let O (k : B) := (e k).symm '' (Ioo (loO k) (hiO k) ×ˢ Ico (0 : ℝ) 1)
  have hO (k : B) : MeasurableSet (O k) := (e k).symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Ico)
  have hOS (k : B) : O k ⊆ S k := image_mono (prod_mono (hAligned k) Subset.rfl)
  have hOI (k : B) : O k ⊆ interior Cb :=
    (image_mono (prod_mono Subset.rfl (subset_univ _))).trans (hInside k)
  have hSat (k : B) : OrbitSurface.projection K ⁻¹' (OrbitSurface.projection K '' O k) ⊆ interior Cb := by
    rintro y ⟨x,hx,hxy⟩
    have he := preimage_interior K Cb (actualTrimmedPieceDomain_invariant Gamma F z b)
    have hx' : OrbitSurface.projection K x ∈ interior (imageDomain K Cb) := by
      change x ∈ OrbitSurface.projection K ⁻¹' interior (imageDomain K Cb)
      rw [he]
      exact hOI k hx
    rw [← he]
    change OrbitSurface.projection K y ∈ interior (imageDomain K Cb)
    rwa [← hxy]
  have hS (k : B) : MeasurableSet (S k) := (e k).symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Ico)
  have hSC (k : B) : S k ⊆ interior C := by
    rintro _ ⟨p, hp, rfl⟩
    exact actual_caller_open_band_mem_interior Gamma F z (lift k).val.1.val (lift k).val.2
      (lo k) (hi k) (hfull k) p hp.1
  have hwidth (k : B) (r : ℝ) (hr : r ∈ Icc (lo k) (hi k)) :
      |r| < Real.arsinh (1 / Real.sinh (ell k / 2)) := by
    have hell := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
    have hbk := hb (lift k).val.1.val (lift k).val.1.property
    have hR : 0 < R k := physicalTrimmingRadius_pos _ b hell hbk
    have hwid := physical_trimming_outer_unit_lt_standard _ b hell hbk hsmall
    apply lt_of_le_of_lt _ hwid
    rcases hside k with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · rw [hlo, hhi] at hr
      exact abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
    · rw [hlo, hhi] at hr
      exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hinj (k : B) : InjOn (OrbitSurface.projection K) (S k) :=
    (actual_child_lift_closed_cell_projection_inj Gamma F z (lift k).val.1.val (lift k).val.2
      (hs _ (lift k).val.1.property) (lo k) (hi k) (hwidth k)).mono
        (image_mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hf := actual_domain_weak_density_aemeasurable K C (pieceDomain_closed Gamma F z) hI
    (pieceDomain_locallyGeodesicBoundary Gamma F hs hd z hz) U Gx Gy hglobal
  have hInv := actual_domain_weak_density_deck_invariant K C (pieceDomain_invariant Gamma F z)
    hI (pieceDomain_locallyGeodesicBoundary Gamma F hs hd z hz) U Gx Gy hglobal
  have hcover := actual_native_period_cell_saturation_cover Gamma F hs hd z hz b hb hsmall
    lo hi hfull hside
  let := finite_cut_boundary_components Gamma F hs hd z hz
  have hStd (k : B) : OrbitSurface.projection K '' O k ⊆
      OrbitSurface.projection K '' ((e k).symm ''
        {p : Plane | |p.1| < Real.arsinh (1 / Real.sinh (ell k / 2))}) := by
    apply image_mono
    refine (hOS k).trans (image_mono ?_)
    intro p hp
    exact hwidth k p.1 ⟨hp.1.1.le,hp.1.2.le⟩
  have hDisj : Pairwise fun k j : B => Disjoint
      (OrbitSurface.projection K '' O k) (OrbitSurface.projection K '' O j) := by
    intro i j hij
    exact (actual_all_native_standard_collar_images_pairwise Gamma F hs hd z hz hij).mono
      (hStd i) (hStd j)
  have hbudget := finite_saturated_FD_energy_cover_erase_overlap K (interior C) (interior Cb)
    isOpen_interior.measurableSet isOpen_interior.measurableSet S O hS hO hinj hOS hSat hDisj hcover f hf hInv
  have hFD : (∫⁻ z in OrbitSurface.fundamentalDomain K, f z) = domainGradientEnergy K C Gx Gy := by
    dsimp only [f]
    rw [lintegral_indicator (pieceDomain_closed Gamma F z).measurableSet,
      Measure.restrict_restrict (pieceDomain_closed Gamma F z).measurableSet, inter_comm]
    rfl
  have hleft : (∫⁻ z in OrbitSurface.fundamentalDomain K ∩ interior C, f z) =
      domainGradientEnergy K C Gx Gy := by
    have he : (∫⁻ z in OrbitSurface.fundamentalDomain K, (interior C).indicator f z) =
        ∫⁻ z in OrbitSurface.fundamentalDomain K ∩ interior C, f z := by
      rw [lintegral_indicator isOpen_interior.measurableSet,
        Measure.restrict_restrict isOpen_interior.measurableSet, inter_comm]
    rw [← he, ← hFD]
    apply lintegral_congr_ae
    have hbd := measure_eq_zero_iff_ae_notMem.mp
      (frontier_volume_zero C (pieceDomain_locallyGeodesicBoundary Gamma F hs hd z hz))
    filter_upwards [ae_restrict_of_ae hbd] with z hz
    by_cases hzI : z ∈ interior C
    · exact indicator_of_mem hzI f
    · have hzC : z ∉ C := fun hzC => hz ⟨subset_closure hzC, hzI⟩
      rw [indicator_of_notMem hzI, show f z = 0 from indicator_of_notMem hzC rho]
  have hsub : planeInterior Cb ⊆ planeInterior C := fun p hp =>
    ⟨hp.1, interior_mono (actualTrimmedPieceDomain_subset Gamma F z b) hp.2⟩
  have hwNew := weakGradientOn_congr_function (planeInterior_isOpen Cb).measurableSet hEq
    (weakGradientOn_mono hsub hglobal)
  have heq := actual_interior_weak_gradient_unique K Cb hIb u Gx Gy gx gy hwNew hw
  have hright : (∫⁻ z in OrbitSurface.fundamentalDomain K ∩ interior Cb, f z) ≤
      domainGradientEnergy K Cb gx gy := by
    calc
      _ = ∫⁻ z in OrbitSurface.fundamentalDomain K ∩ interior Cb, oldrho z := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae heq,
          ae_restrict_mem ((OrbitSurface.measurable_fundamentalDomain K).inter
            isOpen_interior.measurableSet)] with y hy hmem
        rw [show f y = rho y from indicator_of_mem
          (actualTrimmedPieceDomain_subset Gamma F z b (interior_subset hmem.2)) rho]
        have h := hy hmem.2
        simp only [rho, oldrho, h.1, h.2]
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono
        (inter_subset_inter_right (OrbitSurface.fundamentalDomain K) interior_subset) le_rfl) le_rfl
  have hcell (k : B) : (∫⁻ z in S k, f z) =
      ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity (ell k) (dx k) (dy k) p)
        ∂modeCellMeasure (lo k) (hi k) := by
    calc
      _ = actualWeakPieceEnergy (S k) Gx Gy := by
        apply setLIntegral_congr_fun (hS k)
        intro z hz
        exact indicator_of_mem (interior_subset (hSC k hz)) rho
      _ = _ := actual_caller_trial_cell_energy_eq Gamma F z hz
        (lift k).val.1.val (lift k).val.2 base (lo k) (hi k) (hfull k) U
        Gx Gy (v k) (dx k) (dy k) hglobal (hlocal k) (hvalue k)
  let old (k : B) :=
    weakCollarBandEnergy (ell k) (loO k) (hiO k)
      (framedFermiWeakGradientX (actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2)
        (ell k) gx gy)
      (framedFermiWeakGradientY (actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2)
        (ell k) gx gy)
  have hOld (k : B) : (∫⁻ y in O k, f y) = old k := by
    calc
      _ = actualWeakPieceEnergy (O k) gx gy := by
        unfold actualWeakPieceEnergy
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae heq, ae_restrict_mem (hO k)] with y hy hmem
        have hyI := hOI k hmem
        have h := hy hyI
        rw [show f y = rho y from indicator_of_mem
          (actualTrimmedPieceDomain_subset Gamma F z b (interior_subset hyI)) rho]
        simp only [rho, h.1, h.2]
      _ = _ := actual_lift_open_cell_weak_energy_eq Gamma (lift k).val.1.val (lift k).val.2
        (loO k) (hiO k) gx gy
  let E := domainGradientEnergy K Cb gx gy
  let X := domainGradientEnergy K C Gx Gy
  let B₀ := ∑' k : B, old k
  have hB₀ : B₀ ≤ E := hOldBound
  have hBpair : (∑' k : B, ∫⁻ y in S k, f y) ≤ 3 * B₀ :=
    (tsum_congr hcell).le.trans hPairBound
  have hpart : X + B₀ ≤ E + 3 * B₀ := by
    rw [hleft, tsum_congr hOld] at hbudget
    exact hbudget.trans (add_le_add hright hBpair)
  by_cases hfE : E = ⊤
  · change X ≤ 3 * E
    rw [hfE]
    simp
  have hfinite : B₀ ≠ ⊤ := ne_top_of_le_ne_top hfE hB₀
  have hrewrite : E + 3 * B₀ = E + 2 * B₀ + B₀ := by ring
  rw [hrewrite] at hpart
  have hsub := (ENNReal.add_le_add_iff_right hfinite).mp hpart
  calc
    X ≤ E + 2 * B₀ := hsub
    _ ≤ E + 2 * E := add_le_add le_rfl (mul_le_mul_of_nonneg_left hB₀ bot_le)
    _ = 3 * E := by ring

end WP.V5.Stage1.FermiCollar
