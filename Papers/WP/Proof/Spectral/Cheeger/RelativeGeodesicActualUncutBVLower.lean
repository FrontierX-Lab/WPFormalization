import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCenteredSmoothLevels
import Papers.WP.Proof.Spectral.Cheeger.ActualLipschitzCenteredApproximation
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicUncutIsometry
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicInternalComparison
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalFiniteCutNumericalEstimates
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCompactRegularLevelComponents
import Papers.WP.Proof.External.Classical.ActualScalarPlanarSard

/-! The uncut original quotient satisfies the full numerical BV lower
estimate from its finite geodesic partitions, with no physical closing loss. -/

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

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem emptyCutSimple (c : Classes.Primitive Δ) (hc : c ∈ F) :
    InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)) := by simp at hc

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem emptyCutDisjoint (c : Classes.Primitive Δ) (hc : c ∈ F)
    (d : Classes.Primitive Δ) (_hd : d ∈ F) (_hcD : c ≠ d) :
    Disjoint (Classes.trace Δ c) (Classes.trace Δ d) := by simp at hc

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem emptyCutBase : z ∈ cutOpen Δ F := by simp [cutOpen, upstairsCut, cutTrace]

/-- The original native internal geodesic infimum for the complete surface. -/
abbrev nativeUncutInternalInfimum : ℝ≥0∞ :=
  nativeInternalInfimum Δ hf F (emptyCutSimple Δ) (emptyCutDisjoint Δ) z (emptyCutBase Δ z)

local notation "hs" => emptyCutSimple Δ
local notation "hd" => emptyCutDisjoint Δ
local notation "hz" => emptyCutBase Δ z
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "E" => emptyCutIsometry Δ z
local notation "H" => nativeUncutInternalInfimum Δ hf z

private theorem actualUncut_smooth_centeredL1Mass_estimate
    (f : OrbitSurface Δ → ℝ) {K : ℝ≥0} (hLip : LipschitzWith K f) (hcomp : HasCompactSupport f)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Δ (fun x => (f x : ℂ)))
      ActualPDE.upperHalfPlaneSet) :
    (1 + H⁻¹)⁻¹ * centeredL1Mass ν f ≤ ∫⁻ x, localSlope f x ∂ν := by
  let u : X → ℝ := f ∘ E
  let φ : ℂ → ℝ := Complex.reCLM ∘ ActualPDE.zeroExtendedLift Δ (fun x => (f x : ℂ))
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ ActualPDE.upperHalfPlaneSet :=
    Complex.reCLM.contDiff.comp_contDiffOn hSmooth
  have hLipU : LipschitzWith K u := by
    simpa only [mul_one] using hLip.comp (E).isometry.lipschitzWith
  have hCompU : HasCompactSupport u := hcomp.comp_homeomorph (E).toHomeomorph
  have hFinite : (1 + H⁻¹)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr ((zero_lt_one : (0 : ℝ≥0∞) < 1).trans_le
      (le_add_of_nonneg_right bot_le)).ne'
  have hInternal : relativeInterior Γ C = univ := by
    have hdomain := pieceDomain_empty Δ z
    simp [relativeInterior, hdomain, imageDomain_univ]
  have hCut (D : Set X) (hD : SmoothRelativeCut Γ C D) :
      (1 + H⁻¹)⁻¹ * ENNReal.ofReal (smallerSideArea Γ C D) ≤ relativeCutLength Γ C D :=
    internal_comparison_mul_smallerSideArea_le Δ hf F hs hd z hz
      (finiteCut_straightening_actual Δ hf F hs hd z hz)
      (smoothInternalCut_of_frontier_subset Γ C hD (by rw [hInternal]; exact subset_univ _))
  have hPlane : domainPlaneLift Γ C hI (fun x => (u x : ℂ)) = planeLift Δ (fun x => (f x : ℂ)) := by
    funext p
    by_cases hp : 0 < p.2
    · let w : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
      change domainPlaneLift Γ C hI (fun x => (u x : ℂ)) (w.re, w.im) =
        planeLift Δ (fun x => (f x : ℂ)) (w.re, w.im)
      rw [domainPlaneLift_coords, actual_planeLift_projection]
      change (f (E (projection Γ C (basePoint C hI) w)) : ℂ) = _
      rw [emptyCutIsometry_project]
    · simp [domainPlaneLift, planeLift, ActualPDE.zeroExtendedLift, hp]
  have hC1 : ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fun x => (u x : ℂ))) (planeInterior C) := by
    rw [hPlane]
    have hP : ContDiffOn ℝ 1 (planeLift Δ (fun x => (f x : ℂ))) upperPlane := by
      change ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Δ (fun x => (f x : ℂ)) ∘
        Complex.equivRealProdCLM.symm) upperPlane
      exact (hSmooth.of_le (by simp)).comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn
        (fun _ hp => hp)
    exact hP.mono (fun _ hp => hp.1)
  have hval (w : ℍ) (_hw : w ∈ C) : φ (w : ℂ) = u ((Q).project w) := by
    have hpos : 0 < (w : ℂ).im := w.im_pos
    change (ActualPDE.zeroExtendedLift Δ (fun x => (f x : ℂ)) (w : ℂ)).re =
      f (E (projection Γ C (basePoint C hI) w))
    rw [emptyCutIsometry_project, ActualPDE.zeroExtendedLift, dite_eq_left hpos]
    rfl
  have hr := finiteCut_centeredL1Mass_bound_of_smooth_relative_cuts Δ hf F hs hd z hz
    scalarPlanarSard_actual (finiteCut_compactRegularRelativeLevelComponents_actual Δ hf F hs hd z hz)
    hFinite hCut u hLipU hCompU hC1 φ hφ hval
  have hTransport := emptyCut_centeredL1Mass_and_slope Δ z f hLip.continuous
  change (1 + H⁻¹)⁻¹ * centeredL1Mass νX (f ∘ E) ≤ ∫⁻ x, localSlope (f ∘ E) x ∂νX at hr
  rw [hTransport.1, hTransport.2] at hr
  exact hr

/-- The exact original BV lower coefficient on the uncut quotient. The
geodesic infimum and relaxed perimeter both use the actual quotient. -/
theorem actualUncut_bv_cheeger_lower :
    letI : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hf⟩
    (1 + H⁻¹)⁻¹ ≤ Cheeger.actualBVCheeger Δ := by
  let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hf⟩
  have hFinite : (1 + H⁻¹)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr ((zero_lt_one : (0 : ℝ≥0∞) < 1).trans_le
      (le_add_of_nonneg_right bot_le)).ne'
  change (1 + H⁻¹)⁻¹ ≤ cheeger ν
  apply le_cheeger_of_centeredL1Mass ν _ hFinite
  intro f
  obtain ⟨K, hLip⟩ := f.property.2.1
  obtain ⟨fs, hfs, hmass, henergy⟩ := actual_lipschitz_compact_smooth_slope_approximation
    Δ hf hLip f.property.1
  have hcontinuous (n : ℕ) : Continuous (fs n) := by
    obtain ⟨_, hn⟩ := (hfs n).2.1
    exact hn.continuous
  refine centeredL1Mass_bound_of_slope_approximation ν hFinite hLip.continuous fs
    hcontinuous hmass henergy (fun n => ?_)
  obtain ⟨_, hn⟩ := (hfs n).2.1
  exact actualUncut_smooth_centeredL1Mass_estimate Δ hf z (fs n) hn (hfs n).1 (hfs n).2.2

/-- Any positive geodesic threshold retains the original coefficient
`a / (1 + a)` in the actual relaxed-perimeter infimum. -/
theorem actualUncut_bv_cheeger_lower_of_threshold {a : ℝ} (ha : 0 < a)
    (hA : ENNReal.ofReal a ≤ H) :
    letI : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hf⟩
    ENNReal.ofReal (a / (1 + a)) ≤ Cheeger.actualBVCheeger Δ := by
  let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hf⟩
  have hId : (1 + (ENNReal.ofReal a)⁻¹)⁻¹ = ENNReal.ofReal (a / (1 + a)) := by
    rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr ha.le),
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    field_simp
    ring
  rw [← hId]
  exact (ENNReal.inv_le_inv.mpr (add_le_add le_rfl (ENNReal.inv_le_inv.mpr hA))).trans
    (actualUncut_bv_cheeger_lower Δ hf z)

end WP.Spectral.RelativeGeodesic
