import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialLocalWeak
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualPerimeter
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicUncutIsometry
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRelaxedCoarea
import Papers.WP.Proof.External.Classical.ActualScalarPlanarSard
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspConnectedCore

/-! Zero-boundary Cheeger lower bound from regular positive levels on the original quotient. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter MeasureTheory WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.External.Classical
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups _root_.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (z : ℍ)

local notation "F" => (∅ : Finset (Classes.Primitive Δ))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "ν" => OrbitSurface.area Δ
local notation "νX" => canonicalArea Γ C
open WP.V5.Stage1.DenseCuspZero WP.V5.Local.ConformalWitness.AnchoredHull

local notation "E" => emptyCutIsometry Δ z
local notation "U" => ActualPDE.upperHalfPlaneSet

include hf in
private theorem core_level_frontier
    (M : Set (OrbitSurface Δ)) (u : OrbitSurface Δ → ℝ) (hu : Continuous u)
    (hs : tsupport u ⊆ interior M)
    (φ : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U)
    (hval : ∀ w : ℍ, φ w = u (OrbitSurface.projection Δ w))
    (t : ℝ) (ht : 0 < t)
    (hreg : ∀ w : ℍ, φ w = t → fderiv ℝ φ (w : ℂ) ≠ 0) :
    let D := {x | t < u x}
    originalCoreDirichletCheeger Δ M * ν D ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Δ)) (frontier D) := by
  let D := {x | t < u x}
  have hD : IsOpen D := isOpen_lt continuous_const hu
  have hcl : closure D ⊆ interior M := by
    apply Subset.trans _ hs
    exact closure_mono (fun x hx => (ht.trans hx).ne')
  have hB : HasNativeSmoothBoundary Δ D := by
    intro w hw
    have hlo : t ≤ u (OrbitSurface.projection Δ w) :=
      closure_minimal (show D ⊆ {x | t ≤ u x} from fun x h => le_of_lt (show t < u x from h))
        (isClosed_le continuous_const hu) hw.1
    have hhi : u (OrbitSurface.projection Δ w) ≤ t :=
      le_of_not_gt (fun h => hw.2 (hD.interior_eq.symm ▸ h))
    have he : φ w = t := (hval w).trans (le_antisymm hhi hlo)
    refine ⟨U, fun p => φ p - t, isOpen_lt continuous_const Complex.continuous_im,
      w.im_pos, hφ.sub contDiffOn_const, sub_eq_zero.mpr he, ?_, ?_⟩
    · simpa only [fderiv_sub_const] using hreg w he
    · intro p _
      change t < u (OrbitSurface.projection Δ p) ↔ 0 < φ p - t
      rw [hval]
      exact (sub_pos).symm
  by_cases hzero : ν D = 0
  · change originalCoreDirichletCheeger Δ M * ν D ≤ _
    rw [hzero, mul_zero]
    exact bot_le
  have hne : D.Nonempty := nonempty_of_measure_ne_zero hzero
  apply (ENNReal.le_div_iff_mul_le (Or.inl hzero) (Or.inl
    (show ν D ≠ ⊤ from ((measure_mono (subset_univ D)).trans_lt hf.lt_top).ne))).mp
  exact iInf_le_of_le D (iInf_le_of_le ⟨hD, hne, hcl, hB⟩ le_rfl)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem core_empty_base : z ∈ cutOpen Δ F := by simp [cutOpen, upstairsCut, cutTrace]

local notation "hz" => core_empty_base Δ z
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz

private theorem core_empty_plane (f : OrbitSurface Δ → ℝ) :
    domainPlaneLift Γ C hI (fun x => (f (E x) : ℂ)) =
      planeLift Δ (fun x => (f x : ℂ)) := by
  let u : X → ℝ := f ∘ E
  funext p
  by_cases hp : 0 < p.2
  · let w : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
    change domainPlaneLift Γ C hI (fun x => (u x : ℂ)) (w.re, w.im) =
      planeLift Δ (fun x => (f x : ℂ)) (w.re, w.im)
    rw [domainPlaneLift_coords, actual_planeLift_projection]
    change (f (E (projection Γ C (basePoint C hI) w)) : ℂ) = _
    rw [emptyCutIsometry_project]
  · simp [domainPlaneLift, planeLift, ActualPDE.zeroExtendedLift, hp]

include hf z in
/-- A nonnegative compact-interior smooth Lipschitz test admits the full
Dirichlet lower bound by coarea, with no median or half-area restriction. -/
theorem core_dirichlet_l1
    (M : Set (OrbitSurface Δ)) (f : OrbitSurface Δ → ℝ) {K : ℝ≥0}
    (hLip : LipschitzWith K f) (hpos : ∀ x, 0 ≤ f x) (hs : tsupport f ⊆ interior M)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Δ (fun x => (f x : ℂ)))
      U) :
    originalCoreDirichletCheeger Δ M * (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤
      ∫⁻ x, localSlope f x ∂ν := by
  let u : X → ℝ := f ∘ E
  let φ : ℂ → ℝ := Complex.reCLM ∘ ActualPDE.zeroExtendedLift Δ (fun x => (f x : ℂ))
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U := Complex.reCLM.contDiff.comp_contDiffOn hSmooth
  have hval (w : ℍ) : φ w = f (OrbitSurface.projection Δ w) := by
    have hp : 0 < (w : ℂ).im := w.im_pos
    change (ActualPDE.zeroExtendedLift Δ (fun x => (f x : ℂ)) (w : ℂ)).re = _
    rw [ActualPDE.zeroExtendedLift, dite_eq_left hp]
    rfl
  have hPlane := core_empty_plane Δ z f
  have hC1 : ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fun x => (u x : ℂ))) (planeInterior C) := by
    change ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fun x => (f (E x) : ℂ))) _
    rw [hPlane]
    have hP : ContDiffOn ℝ 1 (planeLift Δ (fun x => (f x : ℂ))) upperPlane := by
      change ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Δ (fun x => (f x : ℂ)) ∘
        Complex.equivRealProdCLM.symm) upperPlane
      exact (hSmooth.of_le (by simp)).comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn
        (fun _ hp => hp)
    exact hP.mono (fun _ hp => hp.1)
  have hφlift : finiteCutComplexRealLevelLift Δ F z hz u = φ := by
    funext p
    unfold finiteCutComplexRealLevelLift
    change (domainPlaneLift Γ C hI (fun x => (f (E x) : ℂ)) _).re = _
    rw [hPlane]
    rfl
  have hLipU : LipschitzWith K u := by
    simpa only [mul_one] using hLip.comp (E).isometry.lipschitzWith
  have hpres := emptyCutIsometry_measurePreserving Δ z
  let : IsFiniteMeasure νX := ⟨by
    simpa only [preimage_univ] using
      (hpres.measure_preimage MeasurableSet.univ.nullMeasurableSet).trans_lt hf.lt_top⟩
  have hmass : (∫⁻ x, ENNReal.ofReal (u x) ∂νX) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν :=
    hpres.lintegral_comp hLip.continuous.measurable.ennreal_ofReal
  have hanti : Antitone (fun t : ℝ => νX {x | t < u x}) :=
    fun _ _ ht => measure_mono fun _ hx => lt_of_le_of_lt ht hx
  rw [← hmass, ← (emptyCut_centeredL1Mass_and_slope Δ z f hLip.continuous).2,
    lintegral_eq_lintegral_meas_lt (f := u) νX (Eventually.of_forall (fun x => hpos (E x)))
      hLipU.continuous.measurable.aemeasurable,
    ← lintegral_const_mul _ hanti.measurable]
  refine le_trans ?_ (relaxed_perimeter_coarea_le_lipschitz νX ((E).symm
    (OrbitSurface.projection Δ z)) u hLipU
    (measurable_localSlope_of_continuous u hLipU.continuous)
    (Eventually.of_forall fun _ => le_rfl))
  apply lintegral_mono_ae
  have hSard := scalarPlanarSard_actual U (isOpen_lt continuous_const Complex.continuous_im)
    φ (hφ.of_le (by simp))
  have hreg : ∀ᵐ t : ℝ, ∀ w : ℍ, φ w = t → fderiv ℝ φ (w : ℂ) ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ hSard
    intro t ht
    simp only [mem_ofPred_eq, not_forall, not_not] at ht
    obtain ⟨w, he, hw⟩ := ht
    exact ⟨w, ⟨w.im_pos, hw⟩, he⟩
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi, ae_restrict_of_ae hreg] with t ht hr
  let D := {x | t < f x}
  let A := {x | t < u x}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hLip.continuous.measurable
  have hA : MeasurableSet A := measurableSet_lt measurable_const hLipU.continuous.measurable
  have hmassD : νX A = ν D := hpres.measure_preimage hD.nullMeasurableSet
  have hE : (E).toHomeomorph '' A = D := image_preimage_eq D (E).surjective
  have hlen : (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Δ)) (frontier D) =
      (Measure.hausdorffMeasure 1 : Measure X) (frontier A) := by
    rw [← hE, ← (E).toHomeomorph.image_frontier]
    exact (E).isometry.hausdorffMeasure_image (Or.inl zero_le_one) _
  have hIall : (Subtype.val ⁻¹' componentOrbitImage Δ F z : Set X) = univ := by
    ext x
    obtain ⟨p, hp⟩ := OrbitSurface.projection_surjective Γ x.val
    exact iff_of_true ⟨p, by simp, hp⟩ (mem_univ _)
  have hper := finiteCut_regular_level_interior_length_le_relaxed_perimeter Δ F z hz u
    hLipU.continuous t hC1 (by rw [hφlift]; exact fun w _ => hr w) hA (measure_ne_top νX _)
  rw [hIall, inter_univ] at hper
  change originalCoreDirichletCheeger Δ M * νX A ≤ _
  rw [hmassD]
  exact (core_level_frontier Δ hf M f hLip.continuous hs φ hφ hval t ht hr).trans
    (hlen.trans_le hper)

end WP.Spectral.RelativeGeodesic
