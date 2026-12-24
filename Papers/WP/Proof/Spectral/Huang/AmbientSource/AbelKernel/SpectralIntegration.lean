import Papers.WP.Proof.Spectral.Huang.AmbientSource.NativeContinuousMultiplier
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Module
import Papers.WP.Proof.Local.Representation.FrameRooting
import Papers.WP.Proof.Geometry.HyperbolicAxis
import Papers.WP.Proof.Spectral.Huang.AmbientSource.BruinHeightTransform
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalAverage
import Papers.WP.Proof.Spectral.Huang.AmbientSource.UniformAbelKernel
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.WeightedKernel


noncomputable section
set_option autoImplicit false

open Filter Set
open scoped CStarAlgebra MatrixGroups Topology UpperHalfPlane

namespace WP.V5.AmbientSpectral

private def cutoffValue (δ x : ℝ) : ℝ := 1 - δ / max x δ

private def clippedInverse (δ x : ℝ) : ℝ := (max x δ)⁻¹

private theorem clippedInverse_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (clippedInverse δ) :=
  (continuous_id.max continuous_const).inv₀ (fun x => (hδ.trans_le (le_max_right x δ)).ne')

private theorem cutoffValue_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (cutoffValue δ) :=
  continuous_const.sub ((continuous_const.div (continuous_id.max continuous_const))
    (fun x => (hδ.trans_le (le_max_right x δ)).ne'))

private theorem cutoffValue_mem_Icc {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : cutoffValue δ x ∈ Icc 0 1 := by
  have hDen : 0 < max x δ := hδ.trans_le (le_max_right x δ)
  have hLe : δ / max x δ ≤ 1 := (div_le_iff₀ hDen).mpr (by simpa using le_max_right x δ)
  exact ⟨sub_nonneg.mpr hLe, sub_le_self _ (div_nonneg hδ.le hDen.le)⟩

private theorem cutoffValue_factor {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    x * (clippedInverse δ x * cutoffValue δ x) = cutoffValue δ x := by
  by_cases h : x ≤ δ
  · simp [cutoffValue, max_eq_right h, hδ.ne']
  · have hx := hδ.trans (lt_of_not_ge h)
    rw [clippedInverse, max_eq_left (le_of_lt (lt_of_not_ge h)), ← mul_assoc,
      mul_inv_cancel₀ hx.ne', one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A continuous cutoff of a bounded shifted inverse. Its scalar vanishes
below `δ`, including the spectral point at zero. -/
def continuousResolventCutoff (R : E →L[ℂ] E) (δ : ℝ) : E →L[ℂ] E :=
  cfc (p := IsSelfAdjoint) (cutoffValue δ) R

/-- A bounded operator that equals the original generator on the range of
the continuous resolvent cutoff. -/
def continuousResolventCutoffGenerator (R : E →L[ℂ] E) (δ : ℝ) : E →L[ℂ] E :=
  cfc (p := IsSelfAdjoint) (fun x => clippedInverse δ x - 1) R

theorem continuousResolventCutoff_norm (R : E →L[ℂ] E) {δ : ℝ} (hδ : 0 < δ) :
    ‖continuousResolventCutoff R δ‖ ≤ 1 := by
  unfold continuousResolventCutoff
  apply norm_cfc_le zero_le_one
  intro x _
  rw [Real.norm_of_nonneg (cutoffValue_mem_Icc hδ x).1]
  exact (cutoffValue_mem_Icc hδ x).2

/-- A uniform error bound on the range of the original shifted inverse. -/
theorem continuousResolventCutoff_resolvent_error (R : E →L[ℂ] E) (hR : IsSelfAdjoint R)
    (hSpectrum : spectrum ℝ R ⊆ Ici 0) {δ : ℝ} (hδ : 0 < δ) :
    ‖(1 - continuousResolventCutoff R δ) * R‖ ≤ δ := by
  have hf := cutoffValue_continuous hδ
  have hOne : cfc (p := IsSelfAdjoint) (fun _ : ℝ => (1 : ℝ)) R = 1 := by
    rw [cfc_const 1 R hR, map_one]
  have hSub : cfc (p := IsSelfAdjoint) (fun x => 1 - cutoffValue δ x) R =
      1 - continuousResolventCutoff R δ := by
    rw [cfc_sub _ _ R continuousOn_const hf.continuousOn, hOne, continuousResolventCutoff]
  have hEq : (1 - continuousResolventCutoff R δ) * R =
      cfc (p := IsSelfAdjoint) (fun x => (1 - cutoffValue δ x) * x) R :=
    (congrArg₂ (· * ·) hSub.symm (cfc_id' ℝ R hR).symm).trans
      (cfc_mul _ _ R (continuous_const.sub hf).continuousOn continuous_id.continuousOn).symm
  rw [hEq]
  apply norm_cfc_le hδ.le
  intro x hx
  have hx0 : 0 ≤ x := hSpectrum hx
  have hm : 0 < max x δ := hδ.trans_le (le_max_right x δ)
  rw [cutoffValue, sub_sub_cancel, div_mul_eq_mul_div,
    Real.norm_of_nonneg (div_nonneg (mul_nonneg hδ.le hx0) hm.le)]
  exact (div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left (le_max_left x δ) hδ.le)

/-- The bounded cutoff generator agrees with the closed generator on cutoff
vectors. Left multiplication by the cutoff obeys the same identity on the
original graph domain. -/
theorem continuousResolventCutoff_graph (L : E →ₗ.[ℂ] E) (R : E →L[ℂ] E)
    (hR : IsSelfAdjoint R)
    (hRight : ∀ v, ∃ hv : R v ∈ L.domain, L ⟨R v, hv⟩ + R v = v)
    (hLeft : ∀ u : L.domain, R (L u + (u : E)) = u)
    {δ : ℝ} (hδ : 0 < δ) :
    let P := continuousResolventCutoff R δ
    let D := continuousResolventCutoffGenerator R δ
    (∀ v, ∃ hv : P v ∈ L.domain, L ⟨P v, hv⟩ = D (P v)) ∧
      ∀ u : L.domain, P (L u) = D (P u) := by
  intro P D
  let liftValue (x : ℝ) := clippedInverse δ x * cutoffValue δ x
  let Q := cfc (p := IsSelfAdjoint) liftValue R
  have hf := cutoffValue_continuous hδ
  have hd := clippedInverse_continuous hδ
  have hQ : Continuous liftValue := hd.mul hf
  have hRQ : R * Q = P := by
    calc
      _ = cfc (p := IsSelfAdjoint) (fun x : ℝ => x) R * Q :=
        congrArg (fun A => A * Q) (cfc_id' ℝ R hR).symm
      _ = cfc (p := IsSelfAdjoint) (fun x => x * liftValue x) R :=
        (cfc_mul _ _ R continuous_id.continuousOn hQ.continuousOn).symm
      _ = _ := cfc_congr (fun x _ => cutoffValue_factor hδ x)
  have hQR : Q * R = P := by
    calc
      _ = Q * cfc (p := IsSelfAdjoint) (fun x : ℝ => x) R :=
        congrArg (fun A => Q * A) (cfc_id' ℝ R hR).symm
      _ = cfc (p := IsSelfAdjoint) (fun x => liftValue x * x) R :=
        (cfc_mul _ _ R hQ.continuousOn continuous_id.continuousOn).symm
      _ = _ := cfc_congr (fun x _ => (mul_comm _ _).trans (cutoffValue_factor hδ x))
  have hDP : Q - P = D * P := by
    change cfc liftValue R - cfc (cutoffValue δ) R =
      cfc (fun x => clippedInverse δ x - 1) R * cfc (cutoffValue δ) R
    rw [← cfc_sub _ _ R hQ.continuousOn hf.continuousOn,
      ← cfc_mul (fun x => clippedInverse δ x - 1) (cutoffValue δ) R
        (hd.sub continuous_const).continuousOn hf.continuousOn]
    apply cfc_congr
    intro x _
    simp only [liftValue, sub_mul, one_mul]
  have hDifference (v : E) : Q v - P v = D (P v) := congrArg (fun A : E →L[ℂ] E => A v) hDP
  constructor
  · intro v
    obtain ⟨hv, hEq⟩ := hRight (Q v)
    have hValue : R (Q v) = P v := congrArg (fun A : E →L[ℂ] E => A v) hRQ
    have hv' : P v ∈ L.domain := hValue ▸ hv
    have hSub : (⟨R (Q v), hv⟩ : L.domain) = ⟨P v, hv'⟩ := Subtype.ext hValue
    rw [hSub, hValue] at hEq
    exact ⟨hv', (eq_sub_of_add_eq hEq).trans (hDifference v)⟩
  · intro u
    have hValue (v : E) : Q (R v) = P v := congrArg (fun A : E →L[ℂ] E => A v) hQR
    have hEq := congrArg Q (hLeft u)
    rw [hValue, map_add] at hEq
    exact (eq_sub_of_add_eq hEq).trans (hDifference u)

/-- Pointwise norm convergence to the identity, using density of the
original resolvent range and the uniform contraction bound. -/
theorem continuousResolventCutoff_strong (R : E →L[ℂ] E) (hR : IsSelfAdjoint R)
    (hSpectrum : spectrum ℝ R ⊆ Ici 0) (hDense : DenseRange R) (u : E) :
    Tendsto (fun δ => continuousResolventCutoff R δ u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (Metric.mem_closure_iff.mp (hDense u)) (ε / 4) (by positivity)
  let η := (ε / 2) / (‖v‖ + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hNear : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < η := Iio_mem_nhds hη
  have hPositive : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [hPositive, hNear.filter_mono nhdsWithin_le_nhds] with δ hδ hSmall
  let P := continuousResolventCutoff R δ
  have hNorm : ‖P (u - R v)‖ ≤ ‖u - R v‖ := (P.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (continuousResolventCutoff_norm R hδ))
  have hTail : ‖P (R v) - R v‖ ≤ δ * ‖v‖ := by
    let Q : E →L[ℂ] E := (1 - P) * R
    have hEval : Q v = -(P (R v) - R v) := by
      change R v - P (R v) = -(P (R v) - R v)
      exact (neg_sub _ _).symm
    have h := (Q.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (continuousResolventCutoff_resolvent_error R hR hSpectrum hδ) (norm_nonneg v))
    rwa [hEval, norm_neg] at h
  have hSmall' : δ * (‖v‖ + 1) < ε / 2 := (lt_div_iff₀ (by positivity)).mp hSmall
  have hTail' : ‖P (R v) - R v‖ < ε / 2 := hTail.trans_lt
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_lt hSmall')
  have hv' : ‖u - R v‖ < ε / 4 := by simpa only [dist_eq_norm] using hv
  have hv'' : ‖R v - u‖ < ε / 4 := by rwa [norm_sub_rev]
  change dist (P u) u < ε
  rw [dist_eq_norm, show P u - u = P (u - R v) + ((P (R v) - R v) + (R v - u)) by
    rw [map_sub]; abel]
  calc
    _ ≤ ‖P (u - R v)‖ + ‖(P (R v) - R v) + (R v - u)‖ := norm_add_le _ _
    _ ≤ ‖P (u - R v)‖ + (‖P (R v) - R v‖ + ‖R v - u‖) :=
      add_le_add le_rfl (norm_add_le _ _)
    _ < ε := by linarith only [hNorm, hTail', hv', hv'']

section Native

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.HuangContinuous MeasureTheory

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
  (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))

/-- The original shifted inverse has range exactly the domain of the original
closed Laplacian. -/
theorem nativeShiftedInverse_range_eq_domain :
    range (nativeShiftedInverse Γ hG hNC) =
      ((ActualOperator.laplacian Γ hG).domain : Set (ActualPDE.L2Space Γ)) := by
  let L := ActualOperator.laplacian Γ hG
  let hSpec := nativeShiftedInverse_spec Γ hG hNC
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact (hSpec.1 w).choose
  · intro hv
    exact ⟨L ⟨v, hv⟩ + v, hSpec.2.1 ⟨v, hv⟩⟩

/-- The range is dense by the already proved density of the compact graph
core of that same Laplacian. -/
theorem nativeShiftedInverse_denseRange : DenseRange (nativeShiftedInverse Γ hG hNC) := by
  change Dense (range (nativeShiftedInverse Γ hG hNC))
  rw [nativeShiftedInverse_range_eq_domain Γ hG hNC]
  apply (ActualOperator.compactCoreGraph_dense Γ).mono
  exact Submodule.map_mono (Submodule.le_topologicalClosure _)

/-- The cutoff and bounded generator of the original shifted inverse have
both graph-domain identities for the original closed Laplacian. -/
theorem nativeContinuousResolventCutoff_graph {δ : ℝ} (hδ : 0 < δ) :
    let L := ActualOperator.laplacian Γ hG
    let R := nativeShiftedInverse Γ hG hNC
    let P := continuousResolventCutoff R δ
    let D := continuousResolventCutoffGenerator R δ
    (∀ v, ∃ hv : P v ∈ L.domain, L ⟨P v, hv⟩ = D (P v)) ∧
      ∀ u : L.domain, P (L u) = D (P u) := by
  let hSpec := nativeShiftedInverse_spec Γ hG hNC
  exact continuousResolventCutoff_graph _ _ hSpec.2.2.1 hSpec.1 hSpec.2.1 hδ

/-- The cutoffs of the original shifted inverse converge strongly to the
identity in the original physical `L²` space. -/
theorem nativeContinuousResolventCutoff_strong (v : ActualPDE.L2Space Γ) :
    Tendsto (fun δ => continuousResolventCutoff (nativeShiftedInverse Γ hG hNC) δ v)
      (𝓝[>] (0 : ℝ)) (𝓝 v) :=
  continuousResolventCutoff_strong _ (nativeShiftedInverse_selfAdjoint Γ hG hNC)
    (fun _ hx => (nativeShiftedInverse_spectrum Γ hG hNC hx).1)
    (nativeShiftedInverse_denseRange Γ hG hNC) v

end Native

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.AmbientSpectral

/-- The radial Volterra kernel on an ordered pair of nonnegative times. -/
theorem sinh_ratio_mem_Icc {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    Real.sinh r / Real.sinh s ∈ Icc (0 : ℝ) 1 := by
  have hs : 0 ≤ s := hr.trans hrs
  refine ⟨div_nonneg (Real.sinh_nonneg_iff.mpr hr) (Real.sinh_nonneg_iff.mpr hs), ?_⟩
  rcases eq_or_lt_of_le hs with heq | hpos
  · subst s
    simp
  · exact (div_le_iff₀ (Real.sinh_pos_iff.mpr hpos)).mpr
      (by simpa only [one_mul] using Real.sinh_le_sinh.mpr hrs)

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A continuous solution of the homogeneous radial Volterra equation is
zero for all nonnegative times. Both integrations are real interval
integrals and the ratio acts by the real scalar action on `E`. -/
theorem hyperbolic_volterra_eq_zero (A : E →L[𝕜] E) (q : ℝ → E)
    (hq : ContinuousOn q (Ici 0)) (hVolterra : ∀ t ≥ 0,
      q t = -(∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        (Real.sinh r / Real.sinh s) • A (q r))) :
    ∀ t ≥ 0, q t = 0 := by
  let f (r : ℝ) := ‖q (max 0 r)‖
  let F (s : ℝ) := ∫ r in (0 : ℝ)..s, f r
  have hf : Continuous f :=
    (hq.comp_continuous (continuous_const.max continuous_id : Continuous (fun r : ℝ => max 0 r))
      (fun r => le_max_left 0 r)).norm
  have hfAt {r : ℝ} (hr : 0 ≤ r) : f r = ‖q r‖ := by
    change ‖q (max 0 r)‖ = ‖q r‖
    rw [max_eq_right hr]
  have hFNonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ F s :=
    intervalIntegral.integral_nonneg hs (fun _ _ => norm_nonneg _)
  have hFMono {s t : ℝ} (hst : s ≤ t) : F s ≤ F t := by
    change (∫ r in (0 : ℝ)..s, f r) ≤ ∫ r in (0 : ℝ)..t, f r
    calc
      _ ≤ (∫ r in (0 : ℝ)..s, f r) + ∫ r in s..t, f r :=
        le_add_of_nonneg_right (intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _)
      _ = _ := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s t)
  have hInner (s : ℝ) (hs : 0 ≤ s) :
      ‖∫ r in (0 : ℝ)..s, (Real.sinh r / Real.sinh s) • A (q r)‖ ≤ ‖A‖ * F s := by
    have hRow : ∀ᵐ r ∂volume, r ∈ Ioc (0 : ℝ) s →
        ‖(Real.sinh r / Real.sinh s) • A (q r)‖ ≤ ‖A‖ * f r := by
      refine Filter.Eventually.of_forall fun r hr => ?_
      have hRatio := sinh_ratio_mem_Icc hr.1.le hr.2
      calc
        _ = (Real.sinh r / Real.sinh s) * ‖A (q r)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hRatio.1]
        _ ≤ ‖A (q r)‖ := mul_le_of_le_one_left (norm_nonneg _) hRatio.2
        _ ≤ ‖A‖ * f r := by rw [hfAt hr.1.le]; exact A.le_opNorm (q r)
    have h := intervalIntegral.norm_integral_le_of_norm_le hs hRow
      ((continuous_const.mul hf).intervalIntegrable 0 s)
    simpa only [F, intervalIntegral.integral_const_mul] using h
  have hBound (t : ℝ) (ht : 0 ≤ t) : ‖q t‖ ≤ (‖A‖ * t) * F t := by
    rw [hVolterra t ht, norm_neg]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (C := ‖A‖ * F t)
      (f := fun s => ∫ r in (0 : ℝ)..s, (Real.sinh r / Real.sinh s) • A (q r)) (by
        intro s hs
        rw [uIoc_of_le ht] at hs
        exact (hInner s hs.1.le).trans (mul_le_mul_of_nonneg_left (hFMono hs.2) (norm_nonneg _)))
    rw [sub_zero, abs_of_nonneg ht, mul_right_comm] at h
    exact h
  have hDeriv (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  intro T hT
  have hContinuous : Continuous F := continuous_iff_continuousAt.mpr fun t => (hDeriv t).continuousAt
  have hGrowth (t : ℝ) (ht : t ∈ Ico 0 T) : ‖f t‖ ≤ (‖A‖ * T) * ‖F t‖ := by
    rw [hfAt ht.1, Real.norm_of_nonneg (norm_nonneg (q t)), Real.norm_of_nonneg (hFNonneg ht.1)]
    exact (hBound t ht.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht.2.le (norm_nonneg _)) (hFNonneg ht.1))
  have hZero : F T = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := T) (K := ‖A‖ * T)
      hContinuous.continuousOn
      (fun t _ => (hDeriv t).hasDerivWithinAt) (by simp [F]) hGrowth T ⟨hT, le_rfl⟩
  apply norm_le_zero_iff.mp
  simpa only [hZero, mul_zero] using hBound T hT

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped CStarAlgebra MatrixGroups UpperHalfPlane

namespace WP.V5.AmbientSpectral

section Volterra

variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private def darbouxVolterraInner (f : ℝ → E) (s : ℝ) : E :=
  ∫ r in (0 : ℝ)..s, (Real.sinh r / Real.sinh s) • f r

/-- The integral in the twice-integrated radial Darboux equation. -/
def darbouxVolterraIntegral (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, darbouxVolterraInner f s

@[simp]
theorem darbouxVolterraIntegral_zero (f : ℝ → E) : darbouxVolterraIntegral f 0 = 0 := by
  simp [darbouxVolterraIntegral]

private theorem darbouxVolterraIntegrand_intervalIntegrable {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun r => (Real.sinh r / Real.sinh s) • f r) volume 0 s :=
  (((Real.continuous_sinh.div_const _).continuousOn).smul
    (hf.mono fun _ hr => hr.1)).intervalIntegrable_of_Icc hs

private theorem darbouxVolterraInner_continuousOn {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) : ContinuousOn (darbouxVolterraInner f) (Ici 0) := by
  let fplus (r : ℝ) := f (max 0 r)
  let F (s : ℝ) := ∫ r in (0 : ℝ)..s, Real.sinh r • fplus r
  have hfplus : Continuous fplus :=
    hf.comp_continuous (continuous_const.max continuous_id : Continuous (fun r : ℝ => max 0 r))
      (fun r => le_max_left 0 r)
  have hF : Continuous F :=
    (intervalIntegral.differentiable_integral_of_continuous
      (Real.continuous_sinh.smul hfplus)).continuous
  have hFactor (s : ℝ) (hs : 0 ≤ s) :
      darbouxVolterraInner f s = (Real.sinh s)⁻¹ • F s := by
    change (∫ r in (0 : ℝ)..s, (Real.sinh r / Real.sinh s) • f r) =
      (Real.sinh s)⁻¹ • ∫ r in (0 : ℝ)..s, Real.sinh r • fplus r
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    change (Real.sinh r / Real.sinh s) • f r =
      (Real.sinh s)⁻¹ • (Real.sinh r • f (max 0 r))
    rw [max_eq_right hr.1, div_eq_mul_inv, smul_smul, mul_comm (Real.sinh r)]
  have hAtZero : ContinuousWithinAt (darbouxVolterraInner f) (Ici 0) 0 := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.mono (fun _ hr => hr.1) : ContinuousOn f (Icc 0 1))
    have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let d : ℝ := min 1 (ε / (M + 1))
    refine ⟨d, lt_min zero_lt_one (div_pos hε (by linarith)), ?_⟩
    intro s hs hdist
    have hs0 : 0 ≤ s := hs
    have hdist' : s < d := by simpa [dist_zero_right, Real.norm_of_nonneg hs0] using hdist
    have hs1 : s ≤ 1 := hdist'.le.trans (min_le_left _ _)
    have hNorm : ‖darbouxVolterraInner f s‖ ≤ M * s := by
      unfold darbouxVolterraInner
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := s) (C := M)
        (f := fun r => (Real.sinh r / Real.sinh s) • f r) (by
          intro r hr
          rw [uIoc_of_le hs0] at hr
          have hr0 := hr.1.le
          have hRatio := sinh_ratio_mem_Icc hr0 hr.2
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hRatio.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hRatio.2).trans
            (hM r ⟨hr0, hr.2.trans hs1⟩))
      simpa only [sub_zero, abs_of_nonneg hs0] using h
    have hSmall : s * (M + 1) < ε :=
      (lt_div_iff₀ (by linarith)).mp (hdist'.trans_le (min_le_right _ _))
    have hZero : darbouxVolterraInner f 0 = 0 := by simp [darbouxVolterraInner]
    rw [hZero, dist_zero_right]
    exact hNorm.trans_lt ((by nlinarith only [hs0] : M * s ≤ s * (M + 1)).trans_lt hSmall)
  intro s hs
  rcases eq_or_lt_of_le (show 0 ≤ s from hs) with heq | hpos
  · subst s
    exact hAtZero
  · have hPos : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hpos).ne'
    have h := ((Real.continuous_sinh.continuousAt.inv₀ hPos).smul hF.continuousAt)
    exact h.continuousWithinAt.congr (fun r hr => hFactor r hr) (hFactor s hs)

private theorem darbouxVolterraInner_intervalIntegrable {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (darbouxVolterraInner f) volume 0 t :=
  ((darbouxVolterraInner_continuousOn hf).mono
    (fun _ hr => hr.1)).intervalIntegrable_of_Icc ht

/-- Continuous real-linear maps commute with the two Darboux integrals,
including at the radial origin. -/
theorem darbouxVolterraIntegral_comp (A : E →L[ℝ] Y) {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    A (darbouxVolterraIntegral f t) = darbouxVolterraIntegral (fun r => A (f r)) t := by
  unfold darbouxVolterraIntegral
  rw [← A.intervalIntegral_comp_comm (darbouxVolterraInner_intervalIntegrable hf ht)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  change A (∫ r in (0 : ℝ)..s, (Real.sinh r / Real.sinh s) • f r) =
    ∫ r in (0 : ℝ)..s, (Real.sinh r / Real.sinh s) • A (f r)
  rw [← A.intervalIntegral_comp_comm (darbouxVolterraIntegrand_intervalIntegrable hf hs.1)]
  simp only [map_smul]

theorem darbouxVolterraIntegral_sub {f g : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    darbouxVolterraIntegral (fun r => f r - g r) t =
      darbouxVolterraIntegral f t - darbouxVolterraIntegral g t := by
  unfold darbouxVolterraIntegral
  rw [← intervalIntegral.integral_sub (darbouxVolterraInner_intervalIntegrable hf ht)
    (darbouxVolterraInner_intervalIntegrable hg ht)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  unfold darbouxVolterraInner
  simp only [smul_sub]
  exact intervalIntegral.integral_sub (darbouxVolterraIntegrand_intervalIntegrable hf hs.1)
    (darbouxVolterraIntegrand_intervalIntegrable hg hs.1)

/-- Integrate the divergence form of the radial equation twice. The
weighted derivative has zero initial value because `sinh 0 = 0`. -/
theorem darboux_eq_sub_volterra_of_divergence (q q' f : ℝ → E)
    (hq : ContinuousOn q (Ici 0)) (hq' : ContinuousOn q' (Ici 0))
    (hf : ContinuousOn f (Ici 0))
    (hDeriv : ∀ s > 0, HasDerivAt q (q' s) s)
    (hDivergence : ∀ s > 0, HasDerivAt (fun r => Real.sinh r • q' r)
      ((-Real.sinh s) • f s) s) :
    ∀ t ≥ 0, q t = q 0 - darbouxVolterraIntegral f t := by
  have hRow (s : ℝ) (hs : 0 < s) : q' s = -darbouxVolterraInner f s := by
    have hDen : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hs).ne'
    have hProduct : ContinuousOn (fun r => Real.sinh r • q' r) (Icc 0 s) :=
      Real.continuous_sinh.continuousOn.smul (hq'.mono fun _ hr => hr.1)
    have hInt : IntervalIntegrable (fun r => (-Real.sinh r) • f r) volume 0 s :=
      ((Real.continuous_sinh.neg.continuousOn).smul
        (hf.mono fun _ hr => hr.1)).intervalIntegrable_of_Icc hs.le
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hProduct
      (fun r hr => hDivergence r hr.1) hInt
    simp only [Real.sinh_zero, zero_smul, sub_zero] at hFTC
    calc
      _ = (Real.sinh s)⁻¹ • (Real.sinh s • q' s) := by
        rw [smul_smul, inv_mul_cancel₀ hDen, one_smul]
      _ = (Real.sinh s)⁻¹ • (∫ r in (0 : ℝ)..s, (-Real.sinh r) • f r) := by rw [hFTC]
      _ = -darbouxVolterraInner f s := by
        rw [← intervalIntegral.integral_smul, darbouxVolterraInner, ← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro r _
        change (Real.sinh s)⁻¹ • ((-Real.sinh r) • f r) =
          -((Real.sinh r / Real.sinh s) • f r)
        rw [smul_smul, mul_neg, neg_smul, div_eq_mul_inv, mul_comm (Real.sinh r)]
  intro t ht
  have hPrimitive : (∫ s in (0 : ℝ)..t, q' s) = -darbouxVolterraIntegral f t := by
    rw [darbouxVolterraIntegral, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun s hs => ?_)
    rw [uIoc_of_le ht] at hs
    exact hRow s hs.1
  have hInt : IntervalIntegrable q' volume 0 t :=
    (hq'.mono (fun _ hr => hr.1)).intervalIntegrable_of_Icc ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hq.mono (fun _ hr => hr.1)) (fun r hr => hDeriv r hr.1) hInt
  rw [hPrimitive] at hFTC
  calc
    _ = (q t - q 0) + q 0 := (sub_add_cancel _ _).symm
    _ = _ := by rw [← hFTC]; abel

end Volterra

section Cfc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The real continuous functional calculus evaluated on an initial vector. -/
def darbouxCfcPath (D : E →L[ℂ] E) (hD : IsSelfAdjoint D)
    (Φ : ℝ → C(spectrum ℝ D, ℝ)) (v : E) (t : ℝ) : E :=
  cfcHom hD (Φ t) v

/-- Restrict a jointly continuous time/energy profile to the actual real
spectrum of the bounded generator. -/
def darbouxSpectrumProfile (D : E →L[ℂ] E) (φ : C(ℝ × ℝ, ℝ)) :
    C(ℝ, C(spectrum ℝ D, ℝ)) :=
  (show C(ℝ × spectrum ℝ D, ℝ) from
    ⟨fun p => φ (p.1, p.2.val), φ.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩).curry

@[simp]
theorem darbouxSpectrumProfile_apply (D : E →L[ℂ] E) (φ : C(ℝ × ℝ, ℝ))
    (t : ℝ) (ell : spectrum ℝ D) : darbouxSpectrumProfile D φ t ell = φ (t, ell.val) := rfl

/-- At a fixed time this path is the ordinary real CFC of the spectral
profile, evaluated at the given initial vector. -/
theorem darbouxCfcPath_spectrumProfile (D : E →L[ℂ] E) (hD : IsSelfAdjoint D)
    (φ : C(ℝ × ℝ, ℝ)) (v : E) (t : ℝ) :
    darbouxCfcPath D hD (darbouxSpectrumProfile D φ) v t =
      cfc (p := IsSelfAdjoint) (fun ell => φ (t, ell)) D v := by
  have hφ : Continuous (fun ell : ℝ => φ (t, ell)) :=
    φ.continuous.comp (continuous_const.prodMk continuous_id)
  rw [cfc_apply _ D hD hφ.continuousOn] <;> rfl

/-- A compactly supported radial weight can be integrated in the actual
continuous functional calculus. The right side uses the pointwise
time-integrated spectral function, bundled by the Banach-space integral. -/
theorem darbouxCfcPath_weighted_integral (D : E →L[ℂ] E) (hD : IsSelfAdjoint D)
    (Φ : ℝ → C(spectrum ℝ D, ℝ)) (w : ℝ → ℝ) (v : E) {T : ℝ}
    (hInt : IntervalIntegrable (fun t => w t • Φ t) volume 0 T) :
    (∫ t in (0 : ℝ)..T, w t • darbouxCfcPath D hD Φ v t) =
      cfcHom hD (∫ t in (0 : ℝ)..T, w t • Φ t) v ∧
    ∀ ell : spectrum ℝ D,
      (∫ t in (0 : ℝ)..T, w t • Φ t : C(spectrum ℝ D, ℝ)) ell =
        ∫ t in (0 : ℝ)..T, w t * Φ t ell := by
  let eval : C(spectrum ℝ D, ℝ) →L[ℝ] E :=
    (((ContinuousLinearMap.apply ℂ E) v).restrictScalars ℝ).comp (cfcL hD)
  constructor
  · change (∫ t in (0 : ℝ)..T, w t • eval (Φ t)) = eval (∫ t in (0 : ℝ)..T, w t • Φ t)
    rw [← eval.intervalIntegral_comp_comm hInt]
    simp only [map_smul]
  · intro ell
    change ContinuousMap.evalCLM ℝ ell (∫ t in (0 : ℝ)..T, w t • Φ t) =
      ∫ t in (0 : ℝ)..T, w t * Φ t ell
    rw [← (ContinuousMap.evalCLM ℝ ell).intervalIntegral_comp_comm hInt]
    simp only [map_smul, ContinuousMap.evalCLM_apply, smul_eq_mul]

/-- A differentiable scalar radial profile supplies the spectral equation
used by the vector lift, evaluated at precisely `ell.val`. -/
theorem darbouxSpectrumProfile_volterra (D : E →L[ℂ] E) (φ φ' : C(ℝ × ℝ, ℝ))
    (hInit : ∀ ell : spectrum ℝ D, φ (0, ell.val) = 1)
    (hDeriv : ∀ s > 0, ∀ ell : spectrum ℝ D,
      HasDerivAt (fun r => φ (r, ell.val)) (φ' (s, ell.val)) s)
    (hDivergence : ∀ s > 0, ∀ ell : spectrum ℝ D,
      HasDerivAt (fun r => Real.sinh r * φ' (r, ell.val))
        ((-Real.sinh s) * (ell.val * φ (s, ell.val))) s) :
    ∀ t ≥ 0, ∀ ell : spectrum ℝ D,
      darbouxSpectrumProfile D φ t ell =
      1 - darbouxVolterraIntegral (fun r => ell.val * darbouxSpectrumProfile D φ r ell) t := by
  intro t ht ell
  have hφ : Continuous (fun r => φ (r, ell.val)) :=
    φ.continuous.comp (continuous_id.prodMk continuous_const)
  have hφ' : Continuous (fun r => φ' (r, ell.val)) :=
    φ'.continuous.comp (continuous_id.prodMk continuous_const)
  have h := darboux_eq_sub_volterra_of_divergence _ _ (fun r => ell.val * φ (r, ell.val))
    hφ.continuousOn hφ'.continuousOn (continuous_const.mul hφ).continuousOn
    (fun s hs => hDeriv s hs ell) (fun s hs => hDivergence s hs ell) t ht
  simpa only [darbouxSpectrumProfile_apply, hInit ell] using h

/-- A jointly continuous scalar solution on the real spectrum gives the
operator-valued solution with the actual spectral coordinate `ell`. -/
theorem darbouxCfcPath_solves (D : E →L[ℂ] E) (hD : IsSelfAdjoint D)
    (Φ : ℝ → C(spectrum ℝ D, ℝ)) (hΦ : ContinuousOn Φ (Ici 0))
    (hScalar : ∀ t ≥ 0, ∀ ell : spectrum ℝ D,
      Φ t ell = 1 - darbouxVolterraIntegral (fun r => ell.val * Φ r ell) t) (v : E) :
    let q := darbouxCfcPath D hD Φ v
    ContinuousOn q (Ici 0) ∧ q 0 = v ∧
      ∀ t ≥ 0, q t = v - darbouxVolterraIntegral (fun r => D (q r)) t := by
  intro q
  let coord : C(spectrum ℝ D, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ D)
  let F (r : ℝ) : C(spectrum ℝ D, ℝ) := coord * Φ r
  have hF : ContinuousOn F (Ici 0) := continuousOn_const.mul hΦ
  have hCfc (t : ℝ) (ht : 0 ≤ t) : Φ t = 1 - darbouxVolterraIntegral F t := by
    ext ell
    change Φ t ell = 1 - ContinuousMap.evalCLM ℝ ell (darbouxVolterraIntegral F t)
    rw [darbouxVolterraIntegral_comp (ContinuousMap.evalCLM ℝ ell) hF ht]
    exact hScalar t ht ell
  let eval : C(spectrum ℝ D, ℝ) →L[ℝ] E :=
    (((ContinuousLinearMap.apply ℂ E) v).restrictScalars ℝ).comp (cfcL hD)
  have hOne : eval 1 = v := by
    change cfcHom hD (1 : C(spectrum ℝ D, ℝ)) v = v
    rw [map_one] <;> rfl
  have hMul (r : ℝ) : eval (F r) = D (q r) := by
    change cfcHom hD (coord * Φ r) v = D (cfcHom hD (Φ r) v)
    rw [map_mul, show cfcHom hD coord = D from cfcHom_id hD] <;> rfl
  have hEq (t : ℝ) (ht : 0 ≤ t) :
      q t = v - darbouxVolterraIntegral (fun r => D (q r)) t := by
    change eval (Φ t) = _
    rw [hCfc t ht, map_sub, hOne, darbouxVolterraIntegral_comp eval hF ht]
    simp only [hMul]
  have hInitial : q 0 = v := by simpa only [darbouxVolterraIntegral_zero, sub_zero] using hEq 0 le_rfl
  exact ⟨eval.continuous.comp_continuousOn hΦ, hInitial, hEq⟩

/-- The fixed-initial-data version of homogeneous radial uniqueness. -/
theorem darbouxVolterra_eq_of_same_initial (D : E →L[ℂ] E) (v : E) (q₁ q₂ : ℝ → E)
    (h₁ : ContinuousOn q₁ (Ici 0)) (h₂ : ContinuousOn q₂ (Ici 0))
    (hEq₁ : ∀ t ≥ 0, q₁ t = v - darbouxVolterraIntegral (fun r => D (q₁ r)) t)
    (hEq₂ : ∀ t ≥ 0, q₂ t = v - darbouxVolterraIntegral (fun r => D (q₂ r)) t) :
    ∀ t ≥ 0, q₁ t = q₂ t := by
  have hDifference (t : ℝ) (ht : 0 ≤ t) :
      q₁ t - q₂ t = -darbouxVolterraIntegral (fun r => D (q₁ r - q₂ r)) t := by
    simp only [map_sub]
    rw [darbouxVolterraIntegral_sub (f := fun r => D (q₁ r)) (g := fun r => D (q₂ r))
      (D.continuous.comp_continuousOn h₁) (D.continuous.comp_continuousOn h₂) ht]
    calc
      _ = (v - darbouxVolterraIntegral (fun r => D (q₁ r)) t) -
          (v - darbouxVolterraIntegral (fun r => D (q₂ r)) t) := congrArg₂ HSub.hSub (hEq₁ t ht) (hEq₂ t ht)
      _ = _ := by abel
  intro t ht
  exact sub_eq_zero.mp
    (hyperbolic_volterra_eq_zero D (fun r => q₁ r - q₂ r) (h₁.sub h₂) hDifference t ht)

end Cfc

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def darbouxRealCfc (φ : ℝ → ℝ) (D : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc (p := IsSelfAdjoint) φ D

theorem darbouxRealCfc_eq_cfcHom (φ : ℝ → ℝ) (D : E →L[ℂ] E)
    (hD : IsSelfAdjoint D) (hφ : Continuous φ) :
    darbouxRealCfc φ D =
      cfcHom hD (⟨fun ell : spectrum ℝ D => φ ell.val,
        hφ.comp continuous_subtype_val⟩ : C(spectrum ℝ D, ℝ)) := by
  rw [darbouxRealCfc, cfc_apply φ D hD hφ.continuousOn] <;> rfl

theorem continuousResolventCutoffGenerator_nonneg (R : E →L[ℂ] E)
    (hUpper : ∀ x ∈ spectrum ℝ R, x ≤ 1) {δ : ℝ} (hδ : δ ∈ Ioc 0 1) :
    IsSelfAdjoint (continuousResolventCutoffGenerator R δ) ∧ 0 ≤ continuousResolventCutoffGenerator R δ := by
  unfold continuousResolventCutoffGenerator
  refine ⟨cfc_predicate _ _, cfc_nonneg (fun x hx => ?_)⟩
  have hDen : 0 < max x δ := hδ.1.trans_le (le_max_right x δ)
  exact sub_nonneg.mpr ((one_le_inv₀ hDen).mpr (max_le (hUpper x hx) hδ.2))

/-- Above the cutoff, the generator parameter is literally `x⁻¹ - 1`, the
same Laplace energy used by `ResolventScalar.resolventValue`. Below the
cutoff the entire product vanishes. -/
theorem cfc_cutoffGenerator_mul_cutoff (R : E →L[ℂ] E) (hR : IsSelfAdjoint R)
    {δ : ℝ} (hδ : 0 < δ) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    cfc (p := IsSelfAdjoint) φ (continuousResolventCutoffGenerator R δ) *
      continuousResolventCutoff R δ =
    cfc (p := IsSelfAdjoint) (fun x => φ (x⁻¹ - 1) * (1 - δ / max x δ)) R := by
  let g (x : ℝ) := (max x δ)⁻¹ - 1
  let p (x : ℝ) := 1 - δ / max x δ
  have hDen (x : ℝ) : max x δ ≠ 0 := (hδ.trans_le (le_max_right x δ)).ne'
  have hg : Continuous g := ((continuous_id.max continuous_const).inv₀ hDen).sub continuous_const
  have hp : Continuous p :=
    continuous_const.sub ((continuous_const.div (continuous_id.max continuous_const)) hDen)
  change cfc φ (cfc g R) * cfc p R = cfc (fun x => φ (x⁻¹ - 1) * p x) R
  rw [← cfc_comp' φ g R hφ.continuousOn hg.continuousOn hR,
    ← cfc_mul (fun x => φ (g x)) p R (hφ.comp hg).continuousOn hp.continuousOn]
  apply cfc_congr
  intro x _
  change φ (g x) * p x = φ (x⁻¹ - 1) * p x
  by_cases hx : x ≤ δ
  · simp [p, max_eq_right hx, hδ.ne']
  · simp only [g, max_eq_left (le_of_lt (lt_of_not_ge hx))]

end Cutoff

section Native

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.HuangContinuous

private theorem darbouxRealHuangCfc_mul_cutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (R : E →L[ℂ] E) (hR : IsSelfAdjoint R)
    {δ : ℝ} (hδ : 0 < δ) (b : HuangMultiplier) :
    darbouxRealCfc (laplaceValue b) (continuousResolventCutoffGenerator R δ) * continuousResolventCutoff R δ =
      darbouxRealCfc (resolventValue b) R * continuousResolventCutoff R δ := by
  unfold darbouxRealCfc
  rw [cfc_cutoffGenerator_mul_cutoff R hR hδ (laplaceValue b) (laplaceValue_continuous b)]
  let p (x : ℝ) := 1 - δ / max x δ
  have hp : Continuous p :=
    continuous_const.sub ((continuous_const.div (continuous_id.max continuous_const))
      (fun x => (hδ.trans_le (le_max_right x δ)).ne'))
  change cfc (fun x => laplaceValue b (x⁻¹ - 1) * p x) R = cfc (resolventValue b) R * cfc p R
  rw [← cfc_mul (resolventValue b) p R (resolventValue_continuous b).continuousOn hp.continuousOn]
  apply cfc_congr
  intro x _
  change laplaceValue b (x⁻¹ - 1) * p x = resolventValue b x * p x
  by_cases hx : x ≤ δ
  · simp [p, max_eq_right hx, hδ.ne']
  · rw [resolventValue, if_pos (hδ.trans (lt_of_not_ge hx))]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
  (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))

/-- The bounded generator is the continuous functional calculus of the
original shifted inverse with the correct nonnegative parameter. -/
theorem nativeDarbouxCutoffGenerator_nonneg {δ : ℝ} (hδ : δ ∈ Ioc 0 1) :
    let D := continuousResolventCutoffGenerator (nativeShiftedInverse Γ hG hNC) δ
    IsSelfAdjoint D ∧ 0 ≤ D :=
  continuousResolventCutoffGenerator_nonneg _
    (fun x hx => (nativeShiftedInverse_spectrum Γ hG hNC hx).2) hδ

theorem nativeDarbouxCutoffGenerator_spectrum_nonneg {δ : ℝ} (hδ : δ ∈ Ioc 0 1) :
    spectrum ℝ (continuousResolventCutoffGenerator (nativeShiftedInverse Γ hG hNC) δ) ⊆ Ici 0 :=
  fun _ hx => spectrum_nonneg_of_nonneg (nativeDarbouxCutoffGenerator_nonneg Γ hG hNC hδ).2 hx

/-- Restricting the native Huang multiplier to cutoff vectors is exactly its
ordinary Laplace-energy multiplier applied to the bounded generator. -/
theorem nativeHuangMultiplier_cutoff {δ : ℝ} (hδ : 0 < δ) (b : HuangMultiplier) :
    let R := nativeShiftedInverse Γ hG hNC
    let P := continuousResolventCutoff R δ
    let D := continuousResolventCutoffGenerator R δ
    darbouxRealCfc (laplaceValue b) D * P = nativeHuangMultiplier Γ hG hNC b * P := by
  intro R P D
  change darbouxRealCfc (laplaceValue b) D * P = darbouxRealCfc (resolventValue b) R * P
  exact darbouxRealHuangCfc_mul_cutoff R (nativeShiftedInverse_selfAdjoint Γ hG hNC) hδ b

/-- On the actual physical `L²`, the cutoff spherical path is the unique
radial Volterra solution for the actual bounded generator and cutoff data. -/
theorem nativeDarbouxCfc_solution {δ : ℝ} (hδ : δ ∈ Ioc 0 1) (v : ActualPDE.L2Space Γ) :
    let R := nativeShiftedInverse Γ hG hNC
    let P := continuousResolventCutoff R δ
    let D := continuousResolventCutoffGenerator R δ
    let hD := (nativeDarbouxCutoffGenerator_nonneg Γ hG hNC hδ).1
    ∀ (Φ : ℝ → C(spectrum ℝ D, ℝ)), ContinuousOn Φ (Ici 0) →
      (∀ t ≥ 0, ∀ ell : spectrum ℝ D,
        Φ t ell = 1 - darbouxVolterraIntegral (fun r => ell.val * Φ r ell) t) →
      let q := darbouxCfcPath D hD Φ (P v)
      ContinuousOn q (Ici 0) ∧ q 0 = P v ∧
      (∀ t ≥ 0, q t = P v - darbouxVolterraIntegral (fun r => D (q r)) t) ∧
      (∀ u : ℝ → ActualPDE.L2Space Γ, ContinuousOn u (Ici 0) →
        (∀ t ≥ 0, u t = P v - darbouxVolterraIntegral (fun r => D (u r)) t) →
        ∀ t ≥ 0, u t = q t) := by
  intro R P D hD Φ hΦ hEq q
  obtain ⟨hContinuous, hInitial, hVolterra⟩ := darbouxCfcPath_solves D hD Φ hΦ hEq (P v)
  exact ⟨hContinuous, hInitial, hVolterra, fun u hu hU =>
    darbouxVolterra_eq_of_same_initial D (P v) u q hu hContinuous hU hVolterra⟩

end Native

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped _root_.Topology

namespace WP.V5.AmbientSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem integrate_angle_slice {U : Set ℝ} {F : ℝ → ℝ → E}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (U ×ˢ Icc 0 Real.pi))
    {t : ℝ} (ht : t ∈ U) : IntegrableOn (F t) (Icc 0 Real.pi) volume := by
  refine (hF.comp (continuous_const.prodMk continuous_id).continuousOn ?_).integrableOn_compact
    isCompact_Icc
  exact fun θ hθ => ⟨ht, hθ⟩

/-- Differentiate a family of original angular functions uniformly on
the compact interval of frame angles. -/
theorem hasDerivAt_angular_integral {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (F D : ℝ → ℝ → E)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (U ×ˢ Icc 0 Real.pi))
    (hD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (U ×ˢ Icc 0 Real.pi))
    (hDeriv : ∀ s ∈ U, ∀ θ ∈ Icc 0 Real.pi, HasDerivAt (F · θ) (D s θ) s) :
    HasDerivAt (fun s => ∫ θ in Icc 0 Real.pi, F s θ)
      (∫ θ in Icc 0 Real.pi, D t θ) t := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 Real.pi)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ht)
  have hClosed : closedBall t (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hb
  have hBoundC : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2)
      (closedBall t (r / 2) ×ˢ Icc 0 Real.pi) :=
    hD.mono (Set.prod_mono hClosed Subset.rfl)
  have hCompact : IsCompact (closedBall t (r / 2) ×ˢ Icc 0 Real.pi) :=
    (isCompact_closedBall t (r / 2)).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuousOn hBoundC
  have hMeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) ν := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (integrate_angle_slice hF hs).aestronglyMeasurable
  have hBound : ∀ᵐ θ ∂ν, ∀ s ∈ ball t (r / 2), ‖D s θ‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact fun s hs => hM (s, θ) ⟨ball_subset_closedBall hs, hθ⟩
  have hDerivative : ∀ᵐ θ ∂ν, ∀ s ∈ ball t (r / 2), HasDerivAt (F · θ) (D s θ) s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact fun s hs => hDeriv s (hClosed (ball_subset_closedBall hs)) θ hθ
  have hConst : Integrable (fun _ : ℝ => M) ν := integrableOn_const isCompact_Icc.measure_lt_top.ne
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds t (half_pos hr)) hMeas (integrate_angle_slice hF ht)
    (integrate_angle_slice hD ht).aestronglyMeasurable hBound hConst hDerivative).2

/-- In the divergence form of the Darboux equation, the angular derivative
integrates to zero on the original period interval. -/
theorem averaged_darboux_divergence {t : ℝ} (ht : 0 < t)
    (F D D₂ L : ℝ → ℝ → E) (T T₂ : ℝ → E) (w : ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      (Ioi 0 ×ˢ Icc 0 Real.pi))
    (hD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2)
      (Ioi 0 ×ˢ Icc 0 Real.pi))
    (hD₂ : ContinuousOn (fun p : ℝ × ℝ => D₂ p.1 p.2)
      (Ioi 0 ×ˢ Icc 0 Real.pi))
    (hL : ContinuousOn (L t) (Icc 0 Real.pi))
    (hT₂ : ContinuousOn T₂ (Icc 0 Real.pi))
    (hFderiv : ∀ s > 0, ∀ θ ∈ Icc 0 Real.pi, HasDerivAt (F · θ) (D s θ) s)
    (hDderiv : ∀ s > 0, ∀ θ ∈ Icc 0 Real.pi, HasDerivAt (D · θ) (D₂ s θ) s)
    (hTderiv : ∀ θ ∈ Icc 0 Real.pi, HasDerivAt T (T₂ θ) θ)
    (hPeriodic : T Real.pi = T 0)
    (hEquation : ∀ θ ∈ Icc 0 Real.pi,
      Real.cosh t • D t θ + Real.sinh t • D₂ t θ = (-Real.sinh t) • L t θ + w • T₂ θ) :
    HasDerivAt (fun s => ∫ θ in Icc 0 Real.pi, F s θ) (∫ θ in Icc 0 Real.pi, D t θ) t ∧
      HasDerivAt (fun s => Real.sinh s • (∫ θ in Icc 0 Real.pi, D s θ))
        ((-Real.sinh t) • (∫ θ in Icc 0 Real.pi, L t θ)) t := by
  refine ⟨hasDerivAt_angular_integral isOpen_Ioi ht F D hF hD hFderiv, ?_⟩
  have hAngular : (∫ θ in Icc 0 Real.pi, T₂ θ) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hT : ∀ θ ∈ uIcc 0 Real.pi, HasDerivAt T (T₂ θ) θ := by
      simpa only [uIcc_of_le Real.pi_pos.le] using hTderiv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hT
      (hT₂.intervalIntegrable_of_Icc Real.pi_pos.le), hPeriodic, sub_self]
  have hAvg := hasDerivAt_angular_integral isOpen_Ioi ht D D₂ hD hD₂ hDderiv
  have hProd := (Real.hasDerivAt_sinh t).smul hAvg
  convert hProd using 1
  symm
  let ν := (volume : Measure ℝ).restrict (Icc 0 Real.pi)
  have hDInt : Integrable (D t) ν := integrate_angle_slice hD ht
  have hD₂Int : Integrable (D₂ t) ν := integrate_angle_slice hD₂ ht
  have hLInt : Integrable (L t) ν := hL.integrableOn_compact isCompact_Icc
  have hT₂Int : Integrable T₂ ν := hT₂.integrableOn_compact isCompact_Icc
  calc
    _ = ∫ θ, Real.cosh t • D t θ + Real.sinh t • D₂ t θ ∂ν := by
      simpa only [Pi.smul_apply, Pi.add_apply, integral_smul, add_comm] using
        (integral_add (hDInt.smul (Real.cosh t)) (hD₂Int.smul (Real.sinh t))).symm
    _ = ∫ θ, (-Real.sinh t) • L t θ + w • T₂ θ ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact hEquation θ hθ
    _ = _ := by
      have hAngular' : (∫ θ, T₂ θ ∂ν) = 0 := hAngular
      simpa only [Pi.smul_apply, Pi.add_apply, integral_smul, hAngular', smul_zero, add_zero] using
        integral_add (hLInt.smul (-Real.sinh t)) (hT₂Int.smul w)

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped CStarAlgebra MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial WP.V5.Local.Representation
open WP.V5.Spectral.HuangContinuous
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral

namespace WP.V5.AmbientSpectral

/-- The reciprocal height of a point on the original frame circle. The
angular coordinate is the frame angle, half the plane polar angle. -/
def actualDarbouxHeightDenominator (t θ : ℝ) : ℝ :=
  Real.cosh t - Real.sinh t * Real.cos (2 * θ)

theorem actualDarboux_rotation_axis_im (t θ : ℝ) :
    (rotation θ • axis t : ℍ).im = (actualDarbouxHeightDenominator t θ)⁻¹ := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ (rotation θ)
  have hDet : G.det.val = 1 := by dsimp [G]; simp
  have hDenom : UpperHalfPlane.denom G (axis t) =
      ((-Real.sin θ : ℝ) : ℂ) * (axis t : ℂ) + (Real.cos θ : ℂ) := rfl
  have hNorm : Complex.normSq (UpperHalfPlane.denom G (axis t)) =
      Real.sin θ ^ 2 * Real.exp t ^ 2 + Real.cos θ ^ 2 := by
    rw [hDenom, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      axis_re, axis_im]
    ring
  have hProduct : Real.sin θ ^ 2 * Real.exp t ^ 2 + Real.cos θ ^ 2 =
      Real.exp t * actualDarbouxHeightDenominator t θ := by
    have hU : actualDarbouxHeightDenominator t θ =
        Real.sin θ ^ 2 * Real.exp t + Real.cos θ ^ 2 * Real.exp (-t) := by
      rw [actualDarbouxHeightDenominator, ← Real.cosh_add_sinh, ← Real.cosh_sub_sinh,
        Real.cos_two_mul']
      linear_combination -Real.cosh t * Real.cos_sq_add_sin_sq θ
    rw [hU, Real.exp_neg]
    field_simp [Real.exp_ne_zero t] <;> ring
  change (G • axis t : ℍ).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq, hDet, abs_one, one_mul, axis_im, hNorm, hProduct]
  simpa only [mul_one, one_div] using
    (mul_div_mul_left (1 : ℝ) (actualDarbouxHeightDenominator t θ) (Real.exp_ne_zero t))

theorem actualDarbouxHeightDenominator_pos (t θ : ℝ) : 0 < actualDarbouxHeightDenominator t θ :=
  inv_pos.mp ((actualDarboux_rotation_axis_im t θ) ▸ (rotation θ • axis t : ℍ).im_pos)

def actualDarbouxHeightDenominator_radial (t θ : ℝ) : ℝ :=
  Real.sinh t - Real.cosh t * Real.cos (2 * θ)

theorem hasDerivAt_actualDarbouxHeightDenominator_radial (t θ : ℝ) :
    HasDerivAt (fun r => actualDarbouxHeightDenominator r θ)
      (actualDarbouxHeightDenominator_radial t θ) t :=
  (Real.hasDerivAt_cosh t).sub ((Real.hasDerivAt_sinh t).mul_const _)

theorem hasDerivAt_actualDarbouxHeightDenominator_second_radial (t θ : ℝ) :
    HasDerivAt (fun r => actualDarbouxHeightDenominator_radial r θ)
      (actualDarbouxHeightDenominator t θ) t :=
  (Real.hasDerivAt_sinh t).sub ((Real.hasDerivAt_cosh t).mul_const _)

theorem hasDerivAt_actualDarbouxHeightDenominator_angular (t θ : ℝ) :
    HasDerivAt (actualDarbouxHeightDenominator t)
      (2 * Real.sinh t * Real.sin (2 * θ)) θ := by
  have hArg : HasDerivAt (fun r : ℝ => 2 * r) 2 θ := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have h := (hasDerivAt_const θ (Real.cosh t)).sub
    (((Real.hasDerivAt_cos (2 * θ)).scomp θ hArg).const_mul (Real.sinh t))
  change HasDerivAt (actualDarbouxHeightDenominator t) _ θ at h
  convert h using 1
  ring

theorem hasDerivAt_actualDarbouxHeightDenominator_second_angular (t θ : ℝ) :
    HasDerivAt (fun α => 2 * Real.sinh t * Real.sin (2 * α))
      (4 * Real.sinh t * Real.cos (2 * θ)) θ := by
  have hArg : HasDerivAt (fun r : ℝ => 2 * r) 2 θ := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have h := ((Real.hasDerivAt_sin (2 * θ)).scomp θ hArg).const_mul (2 * Real.sinh t)
  change HasDerivAt (fun α : ℝ => 2 * Real.sinh t * Real.sin (2 * α)) _ θ at h
  convert h using 1
  ring

theorem actualDarbouxHeightDenominator_gradient (t θ : ℝ) :
    actualDarbouxHeightDenominator_radial t θ ^ 2 + Real.sin (2 * θ) ^ 2 =
      actualDarbouxHeightDenominator t θ ^ 2 := by
  unfold actualDarbouxHeightDenominator_radial actualDarbouxHeightDenominator
  linear_combination (Real.cos (2 * θ) ^ 2 - 1) * Real.cosh_sq_sub_sinh_sq t +
    Real.cos_sq_add_sin_sq (2 * θ)

theorem actualDarbouxHeightDenominator_divergence (t θ : ℝ) :
    Real.cosh t * actualDarbouxHeightDenominator_radial t θ + Real.cos (2 * θ) =
      Real.sinh t * actualDarbouxHeightDenominator t θ := by
  unfold actualDarbouxHeightDenominator_radial actualDarbouxHeightDenominator
  linear_combination -Real.cos (2 * θ) * Real.cosh_sq_sub_sinh_sq t

/-- The same height wave as in the original Bruin height transform,
evaluated on the literal frame circle at `i`. -/
def actualDarbouxAngularHeightWave (p : ℝ × ℝ) (θ : ℝ) : ℂ :=
  Complex.exp (((1 / 2 : ℂ) + Complex.I * laplaceParameter p.2) *
    (Real.log ((rotation θ • axis p.1 : ℍ).im) : ℂ))

theorem actualDarbouxAngularHeightWave_exp (t ell θ : ℝ) :
    actualDarbouxAngularHeightWave (t, ell) θ =
      Complex.exp (-((1 / 2 : ℂ) + Complex.I * laplaceParameter ell) *
        (Real.log (actualDarbouxHeightDenominator t θ) : ℂ)) := by
  simp only [actualDarbouxAngularHeightWave, actualDarboux_rotation_axis_im, Real.log_inv,
    Complex.ofReal_neg, mul_neg, neg_mul]

private def reciprocalHeightPower (s : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-s * (Real.log u : ℂ))

private def reciprocalHeightPower_derivative (s : ℂ) (u : ℝ) : ℂ :=
  -s * (u⁻¹ : ℝ) * reciprocalHeightPower s u

private def reciprocalHeightPower_second (s : ℂ) (u : ℝ) : ℂ :=
  s * (s + 1) * ((u ^ 2)⁻¹ : ℝ) * reciprocalHeightPower s u

private theorem reciprocalHeightPower_hasDerivAt (s : ℂ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (reciprocalHeightPower s) (reciprocalHeightPower_derivative s u) u := by
  have h := (((Real.hasDerivAt_log hu).ofReal_comp).const_mul (-s)).cexp
  change HasDerivAt (reciprocalHeightPower s) _ u at h
  convert h using 1
  unfold reciprocalHeightPower_derivative reciprocalHeightPower
  ring

private theorem reciprocalHeightPower_derivative_hasDerivAt (s : ℂ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (reciprocalHeightPower_derivative s) (reciprocalHeightPower_second s u) u := by
  have hInv : HasDerivAt (fun x : ℝ => x⁻¹) (-((u ^ 2)⁻¹)) u := by
    exact hasDerivAt_inv hu
  have h := ((hInv.ofReal_comp).const_mul (-s)).mul (reciprocalHeightPower_hasDerivAt s hu)
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  change HasDerivAt (reciprocalHeightPower_derivative s) _ u at h
  convert h using 1
  simp only [reciprocalHeightPower_derivative, reciprocalHeightPower_second,
    Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp [huC] <;> ring

private theorem reciprocalHeightPower_darboux (ell : ℝ) {u : ℝ} (hu : u ≠ 0) :
    let s := (1 / 2 : ℂ) + Complex.I * laplaceParameter ell
    u ^ 2 * (reciprocalHeightPower_second s u).re +
      2 * u * (reciprocalHeightPower_derivative s u).re = -ell * (reciprocalHeightPower s u).re := by
  intro s
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hSpec : s * (1 - s) = (ell : ℂ) := huangBruin_parameter_energy ell
  have hCoeff : s * (s + 1) - 2 * s = -(ell : ℂ) := by linear_combination -hSpec
  have hEuler : (u : ℂ) ^ 2 * reciprocalHeightPower_second s u +
      2 * (u : ℂ) * reciprocalHeightPower_derivative s u = -(ell : ℂ) * reciprocalHeightPower s u := by
    calc
      _ = (s * (s + 1) - 2 * s) * reciprocalHeightPower s u := by
        simp only [reciprocalHeightPower_derivative, reciprocalHeightPower_second,
          Complex.ofReal_inv, Complex.ofReal_pow]
        field_simp [huC] <;> ring
      _ = _ := by rw [hCoeff]
  have h := congrArg Complex.re hEuler
  rw [← Complex.ofReal_pow, show (2 : ℂ) * (u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast <;> rfl,
    ← Complex.ofReal_neg] at h
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using h

private def realReciprocalHeightPower (ell u : ℝ) : ℝ :=
  (reciprocalHeightPower ((1 / 2 : ℂ) + Complex.I * laplaceParameter ell) u).re

private def realReciprocalHeightPower_derivative (ell u : ℝ) : ℝ :=
  (reciprocalHeightPower_derivative ((1 / 2 : ℂ) + Complex.I * laplaceParameter ell) u).re

private def realReciprocalHeightPower_second (ell u : ℝ) : ℝ :=
  (reciprocalHeightPower_second ((1 / 2 : ℂ) + Complex.I * laplaceParameter ell) u).re

private theorem realReciprocalHeightPower_hasDerivAt (ell : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (realReciprocalHeightPower ell) (realReciprocalHeightPower_derivative ell u) u :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (reciprocalHeightPower_hasDerivAt _ hu)

private theorem realReciprocalHeightPower_derivative_hasDerivAt (ell : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (realReciprocalHeightPower_derivative ell) (realReciprocalHeightPower_second ell u) u :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (reciprocalHeightPower_derivative_hasDerivAt _ hu)

private def actualHeightWaveReal (ell t θ : ℝ) : ℝ :=
  realReciprocalHeightPower ell (actualDarbouxHeightDenominator t θ)

private def actualHeightWaveRadial (ell t θ : ℝ) : ℝ :=
  realReciprocalHeightPower_derivative ell (actualDarbouxHeightDenominator t θ) *
    actualDarbouxHeightDenominator_radial t θ

private def actualHeightWaveSecondRadial (ell t θ : ℝ) : ℝ :=
  realReciprocalHeightPower_second ell (actualDarbouxHeightDenominator t θ) *
    actualDarbouxHeightDenominator_radial t θ ^ 2 +
  realReciprocalHeightPower_derivative ell (actualDarbouxHeightDenominator t θ) *
    actualDarbouxHeightDenominator t θ

private def actualHeightWaveAngular (ell t θ : ℝ) : ℝ :=
  realReciprocalHeightPower_derivative ell (actualDarbouxHeightDenominator t θ) *
    (2 * Real.sinh t * Real.sin (2 * θ))

private def actualHeightWaveSecondAngular (ell t θ : ℝ) : ℝ :=
  realReciprocalHeightPower_second ell (actualDarbouxHeightDenominator t θ) *
    (2 * Real.sinh t * Real.sin (2 * θ)) ^ 2 +
  realReciprocalHeightPower_derivative ell (actualDarbouxHeightDenominator t θ) *
    (4 * Real.sinh t * Real.cos (2 * θ))

private theorem actualHeightWaveReal_hasDerivAt (ell t θ : ℝ) :
    HasDerivAt (fun r => actualHeightWaveReal ell r θ) (actualHeightWaveRadial ell t θ) t :=
  (realReciprocalHeightPower_hasDerivAt ell (actualDarbouxHeightDenominator_pos t θ).ne').comp t
    (hasDerivAt_actualDarbouxHeightDenominator_radial t θ)

private theorem actualHeightWaveRadial_hasDerivAt (ell t θ : ℝ) :
    HasDerivAt (fun r => actualHeightWaveRadial ell r θ) (actualHeightWaveSecondRadial ell t θ) t := by
  have h := ((realReciprocalHeightPower_derivative_hasDerivAt ell
    (actualDarbouxHeightDenominator_pos t θ).ne').comp t
      (hasDerivAt_actualDarbouxHeightDenominator_radial t θ)).mul
      (hasDerivAt_actualDarbouxHeightDenominator_second_radial t θ)
  change HasDerivAt (fun r => actualHeightWaveRadial ell r θ) _ t at h
  convert h using 1
  simp only [actualHeightWaveSecondRadial, Function.comp_apply]
  ring

private theorem actualHeightWaveAngular_hasDerivAt (ell t θ : ℝ) :
    HasDerivAt (actualHeightWaveAngular ell t) (actualHeightWaveSecondAngular ell t θ) θ := by
  have h := ((realReciprocalHeightPower_derivative_hasDerivAt ell
    (actualDarbouxHeightDenominator_pos t θ).ne').comp θ
      (hasDerivAt_actualDarbouxHeightDenominator_angular t θ)).mul
      (hasDerivAt_actualDarbouxHeightDenominator_second_angular t θ)
  change HasDerivAt (actualHeightWaveAngular ell t) _ θ at h
  convert h using 1
  simp only [actualHeightWaveSecondAngular, Function.comp_apply]
  ring

private theorem actualHeightWave_pointwise_darboux (ell : ℝ) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    Real.cosh t • actualHeightWaveRadial ell t θ + Real.sinh t • actualHeightWaveSecondRadial ell t θ =
      (-Real.sinh t) • (ell * actualHeightWaveReal ell t θ) +
      (-(4 * Real.sinh t)⁻¹) • actualHeightWaveSecondAngular ell t θ := by
  let u := actualDarbouxHeightDenominator t θ
  let v := actualDarbouxHeightDenominator_radial t θ
  let S := Real.sinh t
  let C := Real.cosh t
  let si := Real.sin (2 * θ)
  let co := Real.cos (2 * θ)
  let W := realReciprocalHeightPower ell u
  let W₁ := realReciprocalHeightPower_derivative ell u
  let W₂ := realReciprocalHeightPower_second ell u
  have hS : S ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
  have hGrad : v ^ 2 + si ^ 2 = u ^ 2 := actualDarbouxHeightDenominator_gradient t θ
  have hDiv : C * v + co = S * u := actualDarbouxHeightDenominator_divergence t θ
  have hEuler : u ^ 2 * W₂ + 2 * u * W₁ = -ell * W :=
    reciprocalHeightPower_darboux ell (actualDarbouxHeightDenominator_pos t θ).ne'
  have hAngular : (-(4 * S)⁻¹) * (W₂ * (2 * S * si) ^ 2 + W₁ * (4 * S * co)) =
      -S * W₂ * si ^ 2 - W₁ * co := by
    field_simp [hS] <;> ring
  change C * (W₁ * v) + S * (W₂ * v ^ 2 + W₁ * u) =
    (-S) * (ell * W) + (-(4 * S)⁻¹) * (W₂ * (2 * S * si) ^ 2 + W₁ * (4 * S * co))
  rw [hAngular]
  linear_combination W₁ * hDiv + S * W₂ * hGrad + S * hEuler

private theorem actualHeightWave_continuous :
    Continuous (fun p : (ℝ × ℝ) × ℝ => actualHeightWaveReal p.1.2 p.1.1 p.2) ∧
    Continuous (fun p : (ℝ × ℝ) × ℝ => actualHeightWaveRadial p.1.2 p.1.1 p.2) ∧
    Continuous (fun p : (ℝ × ℝ) × ℝ => actualHeightWaveSecondRadial p.1.2 p.1.1 p.2) ∧
    Continuous (fun p : (ℝ × ℝ) × ℝ => actualHeightWaveSecondAngular p.1.2 p.1.1 p.2) := by
  let u (p : (ℝ × ℝ) × ℝ) := actualDarbouxHeightDenominator p.1.1 p.2
  let ell (p : (ℝ × ℝ) × ℝ) := p.1.2
  let s (p : (ℝ × ℝ) × ℝ) := (1 / 2 : ℂ) + Complex.I * laplaceParameter (ell p)
  have hu : Continuous u := by unfold u actualDarbouxHeightDenominator; fun_prop
  have hNZ (p : (ℝ × ℝ) × ℝ) : u p ≠ 0 := (actualDarbouxHeightDenominator_pos p.1.1 p.2).ne'
  have hs : Continuous s := by unfold s ell laplaceParameter; fun_prop
  have hLog : Continuous (fun p => Real.log (u p)) :=
    continuous_iff_continuousAt.mpr fun p => (Real.continuousAt_log (hNZ p)).comp hu.continuousAt
  have hInv : Continuous (fun p => (u p)⁻¹) := hu.inv₀ hNZ
  have hSqInv : Continuous (fun p => ((u p)^2)⁻¹) :=
    (hu.pow 2).inv₀ (fun p => pow_ne_zero _ (hNZ p))
  have hW : Continuous (fun p => reciprocalHeightPower (s p) (u p)) :=
    Complex.continuous_exp.comp (hs.neg.mul (Complex.continuous_ofReal.comp hLog))
  have hW₁ : Continuous (fun p => (reciprocalHeightPower_derivative (s p) (u p)).re) :=
    Complex.continuous_re.comp ((hs.neg.mul (Complex.continuous_ofReal.comp hInv)).mul hW)
  have hW₂ : Continuous (fun p => (reciprocalHeightPower_second (s p) (u p)).re) :=
    Complex.continuous_re.comp (((hs.mul (hs.add continuous_const)).mul
      (Complex.continuous_ofReal.comp hSqInv)).mul hW)
  have hv : Continuous (fun p : (ℝ × ℝ) × ℝ => actualDarbouxHeightDenominator_radial p.1.1 p.2) := by
    unfold actualDarbouxHeightDenominator_radial
    fun_prop
  refine ⟨Complex.continuous_re.comp hW, hW₁.mul hv, (hW₂.mul (hv.pow 2)).add (hW₁.mul hu), ?_⟩
  exact (hW₂.mul (by fun_prop)).add (hW₁.mul (by fun_prop))

theorem actualDarbouxAngularHeightWave_continuous :
    Continuous (Function.uncurry actualDarbouxAngularHeightWave) := by
  let point (q : (ℝ × ℝ) × ℝ) : ℍ := rotation q.2 • axis q.1.1
  have hPoint : Continuous point :=
    (continuous_rotation.comp continuous_snd).smul
      (isometry_axis.continuous.comp (continuous_fst.comp continuous_fst))
  have hIm : Continuous (fun q => (point q).im) := UpperHalfPlane.continuous_im.comp hPoint
  have hLog : Continuous (fun q => Real.log (point q).im) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (hIm.continuousAt (x := q)).log (point q).im_ne_zero
  have hParameter : Continuous laplaceParameter := by unfold laplaceParameter; fun_prop
  exact Complex.continuous_exp.comp
    ((continuous_const.add (continuous_const.mul
      (hParameter.comp (continuous_snd.comp continuous_fst)))).mul
        (Complex.continuous_ofReal.comp hLog))

/-- The spectral value of the spherical mean will be identified with the
real part of the angular mean of the original height wave. -/
def actualDarbouxScalarProfile (p : ℝ × ℝ) : ℝ :=
  ∫ θ, (actualDarbouxAngularHeightWave p θ).re ∂rotationAngleLaw

private theorem continuous_rotationAngle_integral {F : ℝ × ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun p => ∫ θ, F p θ ∂rotationAngleLaw) := by
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  have hFθ (p : ℝ × ℝ) : Continuous (F p) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hFp (θ : ℝ) : Continuous (fun p => F p θ) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hAngle : ∀ᵐ θ ∂rotationAngleLaw, θ ∈ Icc 0 Real.pi :=
    by
      rw [rotationAngleLaw]
      exact Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ico).mono
        (fun _ h => ⟨h.1, h.2.le⟩)) _
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p 1).prod (isCompact_Icc :
    IsCompact (Icc 0 Real.pi))).exists_bound_of_continuousOn hF.continuousOn
  change ContinuousAt (fun q => ∫ θ, F q θ ∂rotationAngleLaw) p
  refine continuousAt_of_dominated (bound := fun _ => M)
    (Filter.Eventually.of_forall fun q => (hFθ q).aestronglyMeasurable) ?_
    (integrable_const _) (Filter.Eventually.of_forall fun θ => (hFp θ).continuousAt)
  filter_upwards [ball_mem_nhds p zero_lt_one] with q hq
  exact hAngle.mono (fun θ hθ => hM (q, θ) ⟨ball_subset_closedBall hq, hθ⟩)

theorem actualDarbouxScalarProfile_continuous : Continuous actualDarbouxScalarProfile :=
  continuous_rotationAngle_integral
    (Complex.continuous_re.comp actualDarbouxAngularHeightWave_continuous)

@[simp]
theorem actualDarbouxScalarProfile_zero (ell : ℝ) : actualDarbouxScalarProfile (0, ell) = 1 := by
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  have hAxis : axis 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;> simp [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  simp [actualDarbouxScalarProfile, actualDarbouxAngularHeightWave, hAxis, UpperHalfPlane.I_im,
    integral_const]

/-- The jointly continuous time/energy function bundled for the real CFC
of the actual bounded generator. -/
def actualDarbouxScalarContinuousProfile : C(ℝ × ℝ, ℝ) :=
  ⟨actualDarbouxScalarProfile, actualDarbouxScalarProfile_continuous⟩

def actualDarbouxScalarDerivativeProfile : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => ∫ θ, actualHeightWaveRadial p.2 p.1 θ ∂rotationAngleLaw,
    continuous_rotationAngle_integral actualHeightWave_continuous.2.1⟩

private theorem rotationAngle_integral_eq_Icc (f : ℝ → ℝ) :
    (∫ θ, f θ ∂rotationAngleLaw) =
      ((ENNReal.ofReal Real.pi)⁻¹).toReal * ∫ θ in Icc 0 Real.pi, f θ := by
  rw [rotationAngleLaw, integral_smul_measure, integral_Icc_eq_integral_Ico, smul_eq_mul]

private theorem actualDarbouxScalarProfile_eq_realPower (t ell : ℝ) :
    actualDarbouxScalarProfile (t, ell) = ∫ θ, actualHeightWaveReal ell t θ ∂rotationAngleLaw := by
  unfold actualDarbouxScalarProfile
  simp only [actualDarbouxAngularHeightWave_exp, actualHeightWaveReal, realReciprocalHeightPower,
    reciprocalHeightPower]

/-- The original normalized angular height-wave profile solves the scalar
Darboux equation in divergence form at its original Laplace energy. -/
theorem actualDarbouxScalarProfile_divergence (ell : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => actualDarbouxScalarProfile (r, ell))
      (actualDarbouxScalarDerivativeProfile (t, ell)) t ∧
    HasDerivAt (fun r => Real.sinh r * actualDarbouxScalarDerivativeProfile (r, ell))
      ((-Real.sinh t) * (ell * actualDarbouxScalarProfile (t, ell))) t := by
  let toFamily (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((p.1, ell), p.2)
  have hFamily : Continuous toFamily := by unfold toFamily; fun_prop
  have hReal : Continuous (Function.uncurry (actualHeightWaveReal ell)) := by
    change Continuous ((fun p : (ℝ × ℝ) × ℝ => actualHeightWaveReal p.1.2 p.1.1 p.2) ∘ toFamily)
    exact actualHeightWave_continuous.1.comp hFamily
  have hRadial : Continuous (Function.uncurry (actualHeightWaveRadial ell)) := by
    change Continuous ((fun p : (ℝ × ℝ) × ℝ => actualHeightWaveRadial p.1.2 p.1.1 p.2) ∘ toFamily)
    exact actualHeightWave_continuous.2.1.comp hFamily
  have hSecond : Continuous (Function.uncurry (actualHeightWaveSecondRadial ell)) := by
    change Continuous ((fun p : (ℝ × ℝ) × ℝ => actualHeightWaveSecondRadial p.1.2 p.1.1 p.2) ∘ toFamily)
    exact actualHeightWave_continuous.2.2.1.comp hFamily
  have hAngle : Continuous (fun θ => actualHeightWaveSecondAngular ell t θ) := by
    change Continuous ((fun p : (ℝ × ℝ) × ℝ => actualHeightWaveSecondAngular p.1.2 p.1.1 p.2) ∘
      fun θ => ((t, ell), θ))
    exact actualHeightWave_continuous.2.2.2.comp (continuous_const.prodMk continuous_id)
  have hValue : Continuous (fun θ => ell * actualHeightWaveReal ell t θ) := by
    change Continuous (fun θ => ell * (Function.uncurry (actualHeightWaveReal ell) ∘
      fun α => (t, α)) θ)
    exact continuous_const.mul (hReal.comp (continuous_const.prodMk continuous_id))
  have hPeriodic : actualHeightWaveAngular ell t Real.pi = actualHeightWaveAngular ell t 0 := by
    simp [actualHeightWaveAngular, Real.sin_two_mul]
  obtain ⟨hRadial', hDivergence⟩ := averaged_darboux_divergence ht
    (actualHeightWaveReal ell) (actualHeightWaveRadial ell) (actualHeightWaveSecondRadial ell)
    (fun r θ => ell * actualHeightWaveReal ell r θ) (actualHeightWaveAngular ell t)
    (actualHeightWaveSecondAngular ell t) (-(4 * Real.sinh t)⁻¹)
    hReal.continuousOn hRadial.continuousOn hSecond.continuousOn hValue.continuousOn hAngle.continuousOn
    (fun r _ θ _ => actualHeightWaveReal_hasDerivAt ell r θ)
    (fun r _ θ _ => actualHeightWaveRadial_hasDerivAt ell r θ)
    (fun θ _ => actualHeightWaveAngular_hasDerivAt ell t θ) hPeriodic
    (fun θ _ => actualHeightWave_pointwise_darboux ell ht θ)
  let c := ((ENNReal.ofReal Real.pi)⁻¹).toReal
  have hProfile (r : ℝ) : actualDarbouxScalarProfile (r, ell) =
      c * ∫ θ in Icc 0 Real.pi, actualHeightWaveReal ell r θ := by
    rw [actualDarbouxScalarProfile_eq_realPower, rotationAngle_integral_eq_Icc]
  have hProfileD (r : ℝ) : actualDarbouxScalarDerivativeProfile (r, ell) =
      c * ∫ θ in Icc 0 Real.pi, actualHeightWaveRadial ell r θ := by
    exact rotationAngle_integral_eq_Icc _
  constructor
  · simp only [hProfile, hProfileD]
    exact hRadial'.const_mul c
  · have hFun : (fun r => Real.sinh r * actualDarbouxScalarDerivativeProfile (r, ell)) =
        fun r => c * (Real.sinh r • (∫ θ in Icc 0 Real.pi, actualHeightWaveRadial ell r θ)) := by
      funext r
      rw [hProfileD, smul_eq_mul]
      ring
    have hDeriv : (-Real.sinh t) * (ell * actualDarbouxScalarProfile (t, ell)) =
        c * ((-Real.sinh t) • (∫ θ in Icc 0 Real.pi, ell * actualHeightWaveReal ell t θ)) := by
      rw [hProfile, smul_eq_mul, integral_const_mul]
      ring
    rw [hFun, hDeriv]
    exact hDivergence.const_mul c

/-- The exact scalar equation for the height wave, with the original
measure and original Laplace energy, ready for the native CFC lift. -/
theorem actualDarbouxScalarProfile_volterra (ell : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    actualDarbouxScalarProfile (t, ell) =
      1 - darbouxVolterraIntegral (fun r => ell * actualDarbouxScalarProfile (r, ell)) t := by
  have hφ : Continuous (fun r : ℝ => actualDarbouxScalarProfile (r, ell)) :=
    actualDarbouxScalarProfile_continuous.comp (continuous_id.prodMk continuous_const)
  have hφ' : Continuous (fun r : ℝ => actualDarbouxScalarDerivativeProfile (r, ell)) :=
    actualDarbouxScalarDerivativeProfile.continuous.comp (continuous_id.prodMk continuous_const)
  simpa only [actualDarbouxScalarProfile_zero] using
    darboux_eq_sub_volterra_of_divergence _ _ (fun r => ell * actualDarbouxScalarProfile (r, ell))
      hφ.continuousOn hφ'.continuousOn (continuous_const.mul hφ).continuousOn
      (fun _ hr => (actualDarbouxScalarProfile_divergence ell hr).1)
      (fun _ hr => (actualDarbouxScalarProfile_divergence ell hr).2) t ht

/-- The CFC of the original height-wave profile on the exact bounded
generator is the unique cutoff-vector solution of the radial equation. -/
theorem nativeHeightWaveCfc_solves (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))
    {δ : ℝ} (hδ : δ ∈ Ioc 0 1) (v : ActualPDE.L2Space Γ) :
    let R := nativeShiftedInverse Γ hG hNC
    let P := continuousResolventCutoff R δ
    let D := continuousResolventCutoffGenerator R δ
    let hD := (nativeDarbouxCutoffGenerator_nonneg Γ hG hNC hδ).1
    let q := darbouxCfcPath D hD (darbouxSpectrumProfile D actualDarbouxScalarContinuousProfile) (P v)
    ContinuousOn q (Ici 0) ∧ q 0 = P v ∧
    (∀ t ≥ 0, q t = P v - darbouxVolterraIntegral (fun r => D (q r)) t) ∧
    (∀ u : ℝ → ActualPDE.L2Space Γ, ContinuousOn u (Ici 0) →
      (∀ t ≥ 0, u t = P v - darbouxVolterraIntegral (fun r => D (u r)) t) →
      ∀ t ≥ 0, u t = q t) := by
  intro R P D hD q
  let Φ := darbouxSpectrumProfile D actualDarbouxScalarContinuousProfile
  refine nativeDarbouxCfc_solution Γ hG hNC hδ v Φ Φ.continuous.continuousOn ?_
  intro t ht ell
  exact actualDarbouxScalarProfile_volterra ell.val ht

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped CStarAlgebra MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial WP.V5.Local.Representation
open WP.V5.Spectral WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.MultiplierProperties
open WP.V5.Spectral.HuangContinuous WP.V5.Task2.CriticalMoving

namespace WP.V5.AmbientSpectral

private theorem dist_I_rotation_axis {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    dist UpperHalfPlane.I (rotation θ • axis t) = t := by
  have hAxis : axis 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;> simp [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  calc
    _ = dist (rotation θ • axis 0) (rotation θ • axis t) := by rw [hAxis, rotation_smul_I]
    _ = dist (axis 0) (axis t) := (isometry_smul ℍ (rotation θ)).dist_eq _ _
    _ = dist (0 : ℝ) t := isometry_axis.dist_eq _ _
    _ = t := by rw [dist_comm, dist_zero_right, Real.norm_of_nonneg ht]

/-- The real part of the actual plane height-wave integral is the radial
integral of the same scalar spherical profile used by the native CFC. -/
theorem actual_abel_height_wave_radial (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f)
    {T : ℝ} (hT : 0 ≤ T) (hf : ∀ u > T, f u = 0) (ell : ℝ) :
    let s := (1 / 2 : ℂ) + Complex.I * laplaceParameter ell
    let H := fun z : ℍ => (radialKernel f (dist UpperHalfPlane.I z) : ℂ) *
      Complex.exp (s * (Real.log z.im : ℂ))
    (∫ z : ℍ, (H z).re) =
      ∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t * actualDarbouxScalarProfile (t, ell) := by
  intro s H
  let F (z : ℍ) : ℝ := (H z).re
  have hKernel : Continuous (fun z : ℍ => radialKernel f (dist UpperHalfPlane.I z)) :=
    (radialKernel_continuousOn_physical f hSmooth hEven T hT hf).comp_continuous
      (continuous_const.dist continuous_id) (fun _ => dist_nonneg)
  have hLog : Continuous (fun z : ℍ => Real.log z.im) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (Real.continuousAt_log z.im_ne_zero).comp UpperHalfPlane.continuous_im.continuousAt
  have hF : Continuous F :=
    Complex.continuous_re.comp ((Complex.continuous_ofReal.comp hKernel).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hLog))))
  have hSupport : ∀ z ∉ ball UpperHalfPlane.I T, F z = 0 := by
    intro z hz
    have hDist : T ≤ dist UpperHalfPlane.I z := by
      simpa only [mem_ball, dist_comm z UpperHalfPlane.I, not_lt] using hz
    simp [F, H, radialKernel_zero_outside f T hf hDist]
  have hBall : (∫ z : ℍ, F z) = ∫ z in ball UpperHalfPlane.I T, F z := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => by
      by_cases hz : z ∈ ball UpperHalfPlane.I T
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, hSupport z hz])
  change (∫ z : ℍ, F z) = _
  rw [hBall, integral_ball_I_eq_frame_polar hF hT]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  have hAngle (θ : ℝ) : F (rotation θ • axis t) =
      radialKernel f t * (actualDarbouxAngularHeightWave (t, ell) θ).re := by
    simp only [F, H, s, dist_I_rotation_axis ht.1, actualDarbouxAngularHeightWave,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [hAngle, integral_const_mul, smul_eq_mul, actualAbelRadialWeight,
    actualDarbouxScalarProfile, mul_assoc]

/-- The original Iwasawa Fourier multiplier is exactly the integral of
the physical radial weight against the actual angular height-wave profile. -/
theorem actual_abel_radial_multiplier (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (hEven : Function.Even f) {T : ℝ} (hT : 0 ≤ T) (hf : ∀ u > T, f u = 0)
    (ell : ℝ) :
    (∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t * actualDarbouxScalarProfile (t, ell)) =
      (∫ u : ℝ, (f u : ℂ) * Complex.exp (-Complex.I * laplaceParameter ell * (u : ℂ))).re := by
  obtain ⟨hInt, hAbel⟩ :=
    actual_abel_spherical_multiplier_at_i f hSmooth hSupport hEven T hf (laplaceParameter ell)
  rw [← actual_abel_height_wave_radial f hSmooth hEven hT hf ell, ← hAbel]
  exact Complex.reCLM.integral_comp_comm hInt

/-- For the literal Huang polynomial kernel, the same radial weight has
the frozen polynomial multiplier at the native Laplace spectral parameter. -/
theorem huangBruin_radial_multiplier (b : HuangBump) (p : Polynomial ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) (huangPolynomialTest b (Polynomial.X * p)))
    (hSupport : HasCompactSupport (huangPolynomialTest b (Polynomial.X * p)))
    (hEven : Function.Even (huangPolynomialTest b (Polynomial.X * p)))
    (hf : ∀ u > T, huangPolynomialTest b (Polynomial.X * p) u = 0) (ell : ℝ) :
    (∫ t in (0 : ℝ)..T, actualAbelRadialWeight (huangPolynomialTest b (Polynomial.X * p)) t *
      actualDarbouxScalarProfile (t, ell)) =
      (Polynomial.X * p).eval (laplaceValue (traceMovingMultiplier b) ell) := by
  let f := huangPolynomialTest b (Polynomial.X * p)
  have hInt := (actual_abel_spherical_multiplier_at_i f hSmooth hSupport hEven T hf
    (laplaceParameter ell)).1
  rw [← actual_abel_height_wave_radial f hSmooth hEven hT hf ell]
  change (∫ z : ℍ, Complex.reCLM ((radialKernel f (dist UpperHalfPlane.I z) : ℂ) *
    Complex.exp (((1 / 2 : ℂ) + Complex.I * laplaceParameter ell) * (Real.log z.im : ℂ)))) = _
  rw [Complex.reCLM.integral_comp_comm hInt]
  change (huangBruinHeightTransform b p ((1 / 2 : ℂ) + Complex.I * laplaceParameter ell)).re = _
  rw [huangBruinHeightTransform_energy, Complex.ofReal_re]

/-- The original compactly supported Huang polynomial supplies its own
physical radius and a single radial representation for every energy. -/
theorem huangBruin_radial_multiplier_data (b : HuangBump) (p : Polynomial ℝ) :
    let f := huangPolynomialTest b (Polynomial.X * p)
    ∃ T : ℝ, 0 ≤ T ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ Function.Even f ∧ (∀ u > T, f u = 0) ∧
      ContinuousOn (radialKernel f) (Ici 0) ∧ (∀ u > T, radialKernel f u = 0) ∧
      ∀ ell : ℝ,
        (∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t * actualDarbouxScalarProfile (t, ell)) =
          (Polynomial.X * p).eval (laplaceValue (traceMovingMultiplier b) ell) := by
  intro f
  obtain ⟨L, hL, hM, hTests⟩ := huang_original_convolution_bounds b
  let T := ((Polynomial.X * p).natDegree : ℝ) * L
  have hTest := polynomial_test_admissible b L _ (zero_le_one.trans hL) hM hTests
    (Polynomial.X * p) (Polynomial.X * p).natDegree le_rfl
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    unfold f huangPolynomialTest
    refine ContDiff.sum (fun j _ => contDiff_const.mul ?_)
    by_cases hj : j = 0
    · simp [huangConvolutionTest, hj, contDiff_const]
    · exact (WP.V5.Spectral.ShiftedFourier.actual_convolution_test_smooth_compact b j
        (Nat.one_le_iff_ne_zero.mpr hj)).2
  have hSupport : HasCompactSupport f := by
    have hS : Function.support f ⊆ Icc (-T) T := by
      intro x hx
      apply abs_le.mp
      exact le_of_not_gt (fun h => hx (hTest.2.2.2.2.2 x h))
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (closure_minimal hS isClosed_Icc)
  have hf : ∀ u > T, f u = 0 := fun u hu => hTest.2.2.2.2.2 u (hu.trans_le (le_abs_self u))
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hL)
  exact ⟨T, hT, hSmooth, hTest.2.2.2.1, hf,
    radialKernel_continuousOn_physical f hSmooth hTest.2.2.2.1 T hT hf,
    fun _ hu => radialKernel_zero_outside f T hf hu.le,
    huangBruin_radial_multiplier b p hT hSmooth hSupport hTest.2.2.2.1 hf⟩

theorem huangBruin_radial_multiplier_exists (b : HuangBump) (p : Polynomial ℝ) :
    let f := huangPolynomialTest b (Polynomial.X * p)
    ∃ T : ℝ, 0 ≤ T ∧ ContinuousOn (radialKernel f) (Ici 0) ∧ (∀ u > T, radialKernel f u = 0) ∧
      ∀ ell : ℝ,
        (∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t * actualDarbouxScalarProfile (t, ell)) =
          (Polynomial.X * p).eval (laplaceValue (traceMovingMultiplier b) ell) := by
  obtain ⟨T, hT, _, _, _, hKernel, hTail, hMultiplier⟩ := huangBruin_radial_multiplier_data b p
  exact ⟨T, hT, hKernel, hTail, hMultiplier⟩

/-- The cutoff height-wave CFC integrates against the literal physical
weight to the original polynomial spectral multiplier. -/
theorem darbouxCfc_huangBruin_weighted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (D : E →L[ℂ] E) (hD : IsSelfAdjoint D)
    (b : HuangBump) (p : Polynomial ℝ) (v : E) :
    let f := huangPolynomialTest b (Polynomial.X * p)
    let Φ := darbouxSpectrumProfile D actualDarbouxScalarContinuousProfile
    ∃ T : ℝ, 0 ≤ T ∧ (∀ t > T, actualAbelRadialWeight f t = 0) ∧
      (∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t • darbouxCfcPath D hD Φ v t) =
        cfc (p := IsSelfAdjoint)
          (fun ell => (Polynomial.X * p).eval (laplaceValue (traceMovingMultiplier b) ell)) D v := by
  intro f Φ
  obtain ⟨T, hT, hKernel, hSupport, hMultiplier⟩ := huangBruin_radial_multiplier_exists b p
  let w := actualAbelRadialWeight f
  let q (ell : ℝ) := (Polynomial.X * p).eval (laplaceValue (traceMovingMultiplier b) ell)
  have hw : ContinuousOn w (Ici 0) := by
    unfold w actualAbelRadialWeight
    exact (continuous_const.mul Real.continuous_sinh).continuousOn.mul hKernel
  have hq : Continuous q := (Polynomial.continuous _).comp (laplaceValue_continuous _)
  have hInt : IntervalIntegrable (fun t => w t • Φ t) volume 0 T := by
    exact ((hw.mono (fun _ ht => ht.1)).smul Φ.continuous.continuousOn).intervalIntegrable_of_Icc hT
  obtain ⟨hPath, hPoint⟩ := darbouxCfcPath_weighted_integral D hD Φ w v hInt
  have hBundled : (∫ t in (0 : ℝ)..T, w t • Φ t) =
      (⟨fun e : spectrum ℝ D => q e.val, hq.comp continuous_subtype_val⟩ : C(spectrum ℝ D, ℝ)) := by
    ext e
    exact (hPoint e).trans (hMultiplier e.val)
  refine ⟨T, hT, fun t ht => ?_, ?_⟩
  · change (2 * Real.pi * Real.sinh t) * radialKernel (huangPolynomialTest b (Polynomial.X * p)) t = 0
    rw [hSupport t ht, mul_zero]
  · rw [hPath, hBundled, cfc_apply q D hD hq.continuousOn] <;> rfl

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped CStarAlgebra InnerProductSpace MatrixGroups NNReal Topology UpperHalfPlane
open WP.V5.Spectral WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.HuangContinuous WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral

namespace WP.V5.AmbientSpectral

private theorem darbouxVolterraIntegral_congr_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r ≥ 0, f r = g r) : darbouxVolterraIntegral f t = darbouxVolterraIntegral g t := by
  change (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, (Real.sinh r / Real.sinh s) • f r) =
    ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, (Real.sinh r / Real.sinh s) • g r
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  change (Real.sinh r / Real.sinh s) • f r = (Real.sinh r / Real.sinh s) • g r
  rw [h r hr.1]

section FunctionalCalculus

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
  (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))

local notation "H" => ActualPDE.L2Space Γ
local notation "R" => nativeShiftedInverse Γ hG hNC
local notation "L" => ActualOperator.laplacian Γ hG
local notation "Core" => ActualOperator.compactCoreGraph Γ

/-- The divergence equation tested against the original compact core
determines the vector Volterra equation on that same core. -/
theorem nativeDarboux_core_volterra_of_matrix_divergence (S : ℝ → H →L[ℂ] H)
    (hS : ∀ v : H, ContinuousOn (fun t => S t v) (Ici 0))
    (hZero : ∀ v : H, S 0 v = v)
    (hDarboux : ∀ x ∈ Core, ∀ y ∈ Core,
      let q (t : ℝ) := inner ℂ x.1 (S t y.1)
      ∃ dq : ℝ → ℂ, ContinuousOn dq (Ici 0) ∧
        (∀ t > 0, HasDerivAt q (dq t) t) ∧
        ∀ t > 0, HasDerivAt (fun r => Real.sinh r • dq r)
          ((-Real.sinh t) • inner ℂ x.1 (S t y.2)) t) :
    ∀ y ∈ Core, ∀ t ≥ 0, S t y.1 = y.1 - darbouxVolterraIntegral (fun r => S r y.2) t := by
  intro y hy t ht
  let A := S t y.1
  let B := y.1 - darbouxVolterraIntegral (fun r => S r y.2) t
  have hMatrix : (fun v : H => inner ℂ v A) = (fun v : H => inner ℂ v B) := by
    refine Continuous.ext_on (ActualOperator.compactCoreGraph_dense Γ)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) ?_
    intro v hv
    obtain ⟨x, hx, hEq⟩ := Submodule.mem_map.mp hv
    change x.1 = v at hEq
    rw [← hEq]
    let F := (innerSL ℂ x.1).restrictScalars ℝ
    obtain ⟨dq, hq, hDeriv, hDiv⟩ := hDarboux x hx y hy
    have h := darboux_eq_sub_volterra_of_divergence (fun r => F (S r y.1)) dq
      (fun r => F (S r y.2)) (F.continuous.comp_continuousOn (hS y.1)) hq
      (F.continuous.comp_continuousOn (hS y.2)) hDeriv hDiv t ht
    change F (S t y.1) = F (y.1 - darbouxVolterraIntegral (fun r => S r y.2) t)
    rw [map_sub, darbouxVolterraIntegral_comp F (hS y.2) ht]
    simpa only [hZero] using h
  have hSelf : inner ℂ (A - B) (A - B) = 0 := by
    rw [inner_sub_right, congrFun hMatrix (A - B), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hSelf)

private theorem darbouxHuangPolynomial_mul_cutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (R₀ : E →L[ℂ] E) (hR : IsSelfAdjoint R₀)
    (b : HuangMultiplier) (q : Polynomial ℝ) {δ : ℝ} (hδ : 0 < δ) :
    darbouxRealCfc (fun ell => q.eval (laplaceValue b ell)) (continuousResolventCutoffGenerator R₀ δ) *
      continuousResolventCutoff R₀ δ =
    continuousResolventCutoff R₀ δ * Polynomial.aeval (darbouxRealCfc (resolventValue b) R₀) q := by
  let W (x : ℝ) := 1 - δ / max x δ
  let A (ell : ℝ) := q.eval (laplaceValue b ell)
  let B (x : ℝ) := q.eval (resolventValue b x)
  have hA : Continuous A := (Polynomial.continuous q).comp (laplaceValue_continuous b)
  have hB : Continuous B := (Polynomial.continuous q).comp (resolventValue_continuous b)
  have hW : Continuous W :=
    continuous_const.sub ((continuous_const.div (continuous_id.max continuous_const))
      (fun x => (hδ.trans_le (le_max_right x δ)).ne'))
  unfold darbouxRealCfc
  have hPoly : cfc (p := IsSelfAdjoint) B R₀ =
      Polynomial.aeval (cfc (p := IsSelfAdjoint) (resolventValue b) R₀) q :=
    cfc_map_polynomial q (resolventValue b) R₀ hR (resolventValue_continuous b).continuousOn
  change cfc A (continuousResolventCutoffGenerator R₀ δ) * continuousResolventCutoff R₀ δ = _
  rw [cfc_cutoffGenerator_mul_cutoff R₀ hR hδ A hA, ← hPoly]
  change cfc (fun x => A (x⁻¹ - 1) * W x) R₀ = cfc W R₀ * cfc B R₀
  rw [← cfc_mul W B R₀ hW.continuousOn hB.continuousOn]
  apply cfc_congr
  intro x _
  change A (x⁻¹ - 1) * W x = W x * B x
  by_cases hx : x ≤ δ
  · simp [W, max_eq_right hx, hδ.ne']
  · simp only [A, B, resolventValue, if_pos (hδ.trans (lt_of_not_ge hx))]
    exact mul_comm _ _

/-- On physical cutoff vectors, the energy-side polynomial CFC agrees
with the polynomial of the original native Huang multiplier. -/
theorem nativeHuangPolynomial_cutoff (b : HuangMultiplier) (q : Polynomial ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    let P := continuousResolventCutoff R δ
    let D := continuousResolventCutoffGenerator R δ
    darbouxRealCfc (fun ell => q.eval (laplaceValue b ell)) D * P =
      P * Polynomial.aeval (nativeHuangMultiplier Γ hG hNC b) q := by
  exact darbouxHuangPolynomial_mul_cutoff R (nativeShiftedInverse_selfAdjoint Γ hG hNC) b q hδ

/-- A path obeying the original compact-core Volterra equation has the
actual bounded-generator equation after the same physical cutoff. -/
theorem nativeDarboux_cutoff_core_path (S : ℝ → H →L[ℂ] H)
    (hS : ∀ v : H, ContinuousOn (fun t => S t v) (Ici 0))
    (hGraph : ∀ t ≥ 0, ∀ p ∈ Core, (S t p.1, S t p.2) ∈ (L).graph)
    (hVolterra : ∀ p ∈ Core, ∀ t ≥ 0,
      S t p.1 = p.1 - darbouxVolterraIntegral (fun r => S r p.2) t)
    (p : H × H) (hp : p ∈ Core) {δ : ℝ} (hδ : δ ∈ Ioc 0 1) :
    let P := continuousResolventCutoff R δ
    let D := continuousResolventCutoffGenerator R δ
    let hD := (nativeDarbouxCutoffGenerator_nonneg Γ hG hNC hδ).1
    ∀ t ≥ 0, P (S t p.1) =
      darbouxCfcPath D hD (darbouxSpectrumProfile D actualDarbouxScalarContinuousProfile) (P p.1) t := by
  intro P D hD
  let Pℝ := P.restrictScalars ℝ
  have hLink (r : ℝ) (hr : 0 ≤ r) : P (S r p.2) = D (P (S r p.1)) := by
    obtain ⟨y, hy, hΔ⟩ := (LinearPMap.mem_graph_iff L).mp (hGraph r hr p hp)
    change (y : H) = S r p.1 at hy
    change L y = S r p.2 at hΔ
    have hEq := (nativeContinuousResolventCutoff_graph Γ hG hNC hδ.1).2 y
    simpa only [hy, hΔ] using hEq
  have hCut (t : ℝ) (ht : 0 ≤ t) :
      P (S t p.1) = P p.1 - darbouxVolterraIntegral (fun r => D (P (S r p.1))) t := by
    have h := congrArg Pℝ (hVolterra p hp t ht)
    rw [map_sub, darbouxVolterraIntegral_comp Pℝ (hS p.2) ht] at h
    have hEq := darbouxVolterraIntegral_congr_nonneg ht hLink
    change P (S t p.1) = P p.1 - darbouxVolterraIntegral (fun r => P (S r p.2)) t at h
    exact h.trans (congrArg (fun a => P p.1 - a) hEq)
  have hSolution := nativeHeightWaveCfc_solves Γ hG hNC hδ p.1
  exact hSolution.2.2.2 (fun t => P (S t p.1))
    (P.continuous.comp_continuousOn (hS p.1)) hCut

private theorem weighted_path_continuous (S : ℝ → H →L[ℂ] H)
    (hS : ∀ v : H, ContinuousOn (fun t => S t v) (Ici 0))
    (hContract : ∀ t ≥ 0, ∀ v : H, ‖S t v‖ ≤ ‖v‖)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (fun v : H => ∫ t in (0 : ℝ)..T, w t • S t v) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.mono (fun _ ht => ht.1) : ContinuousOn w (Icc 0 T))
  have hM0 : 0 ≤ M := (norm_nonneg (w 0)).trans (hM 0 ⟨le_rfl, hT⟩)
  let C : ℝ≥0 := ⟨M * T, mul_nonneg hM0 hT⟩
  have hLip : LipschitzWith C (fun v : H => ∫ t in (0 : ℝ)..T, w t • S t v) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have hInt (x : H) : IntervalIntegrable (fun t => w t • S t x) volume 0 T :=
      (((hw.smul (hS x)).mono (fun _ ht => ht.1))).intervalIntegrable_of_Icc hT
    simp only [dist_eq_norm, ← intervalIntegral.integral_sub (hInt u) (hInt v), ← smul_sub, ← map_sub]
    have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := T) (C := M * ‖u - v‖) (f := fun t => w t • S t (u - v)) (by
        intro t ht
        rw [uIoc_of_le hT] at ht
        rw [norm_smul]
        exact mul_le_mul (hM t ⟨ht.1.le, ht.2⟩) (hContract t ht.1.le (u - v))
          (norm_nonneg _) hM0)
    change ‖∫ t in (0 : ℝ)..T, w t • S t (u - v)‖ ≤ M * T * ‖u - v‖
    simpa only [sub_zero, abs_of_nonneg hT, mul_right_comm M] using hBound
  exact hLip.continuous

/-- The weighted original path equals the exact native polynomial
multiplier. The input consists of its strong continuity, contraction and
the Volterra identity on the original compact differential core. -/
theorem nativeHuangPolynomial_eq_weighted_core_path (S : ℝ → H →L[ℂ] H)
    (hS : ∀ v : H, ContinuousOn (fun t => S t v) (Ici 0))
    (hContract : ∀ t ≥ 0, ∀ v : H, ‖S t v‖ ≤ ‖v‖)
    (hGraph : ∀ t ≥ 0, ∀ p ∈ Core, (S t p.1, S t p.2) ∈ (L).graph)
    (hVolterra : ∀ p ∈ Core, ∀ t ≥ 0,
      S t p.1 = p.1 - darbouxVolterraIntegral (fun r => S r p.2) t)
    (b : HuangBump) (p : Polynomial ℝ) :
    let f := huangPolynomialTest b (Polynomial.X * p)
    ∃ T : ℝ, 0 ≤ T ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ Function.Even f ∧ (∀ t > T, f t = 0) ∧ ∀ v : H,
      (∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t • S t v) =
        Polynomial.aeval (nativeHuangMultiplier Γ hG hNC (traceMovingMultiplier b))
          (Polynomial.X * p) v := by
  intro f
  obtain ⟨T, hT, hSmooth, hEven, hTail, hKernel, _, hMultiplier⟩ := huangBruin_radial_multiplier_data b p
  let w := actualAbelRadialWeight f
  let A (v : H) := ∫ t in (0 : ℝ)..T, w t • S t v
  let B := Polynomial.aeval (nativeHuangMultiplier Γ hG hNC (traceMovingMultiplier b))
    (Polynomial.X * p)
  have hw : ContinuousOn w (Ici 0) :=
    (continuous_const.mul Real.continuous_sinh).continuousOn.mul hKernel
  have hContinuous : Continuous A := weighted_path_continuous Γ S hS hContract hw hT
  have hCore (x : H × H) (hx : x ∈ Core) : A x.1 = B x.1 := by
    have hEvent : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        continuousResolventCutoff R δ (A x.1) = continuousResolventCutoff R δ (B x.1) := by
      have hPositive : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
      have hBelow₀ : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 := Iio_mem_nhds zero_lt_one
      have hBelow : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 := hBelow₀.filter_mono nhdsWithin_le_nhds
      filter_upwards [hPositive, hBelow] with δ hδ hδ₁
      let P := continuousResolventCutoff R δ
      let D := continuousResolventCutoffGenerator R δ
      let hD := (nativeDarbouxCutoffGenerator_nonneg Γ hG hNC ⟨hδ, hδ₁.le⟩).1
      let Φ := darbouxSpectrumProfile D actualDarbouxScalarContinuousProfile
      let q := darbouxCfcPath D hD Φ (P x.1)
      have hPath : ∀ t ≥ 0, P (S t x.1) = q t :=
        nativeDarboux_cutoff_core_path Γ hG hNC S hS hGraph hVolterra x hx ⟨hδ, hδ₁.le⟩
      have hIntS : IntervalIntegrable (fun t => w t • S t x.1) volume 0 T :=
        ((hw.smul (hS x.1)).mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT
      have hIntΦ : IntervalIntegrable (fun t => w t • Φ t) volume 0 T :=
        ((hw.smul Φ.continuous.continuousOn).mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT
      obtain ⟨hCfc, hPoint⟩ := darbouxCfcPath_weighted_integral D hD Φ w (P x.1) hIntΦ
      let m (ell : ℝ) := (Polynomial.X * p).eval (laplaceValue (traceMovingMultiplier b) ell)
      have hm : Continuous m := (Polynomial.continuous _).comp (laplaceValue_continuous _)
      have hBundled : (∫ t in (0 : ℝ)..T, w t • Φ t) =
          (⟨fun ell : spectrum ℝ D => m ell.val, hm.comp continuous_subtype_val⟩ : C(spectrum ℝ D, ℝ)) := by
        ext ell
        exact (hPoint ell).trans (hMultiplier ell.val)
      calc
        P (A x.1) = ∫ t in (0 : ℝ)..T, w t • q t := by
          change P.restrictScalars ℝ (∫ t in (0 : ℝ)..T, w t • S t x.1) = _
          rw [← (P.restrictScalars ℝ).intervalIntegral_comp_comm hIntS]
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hT] at ht
          change P.restrictScalars ℝ (w t • S t x.1) = w t • q t
          rw [map_smul]
          exact congrArg (w t • ·) (hPath t ht.1)
        _ = darbouxRealCfc m D (P x.1) := by
          rw [show (∫ t in (0 : ℝ)..T, w t • q t) = _ from hCfc, hBundled,
            darbouxRealCfc_eq_cfcHom m D hD hm] <;> rfl
        _ = P (B x.1) := congrArg (fun C : H →L[ℂ] H => C x.1)
          (nativeHuangPolynomial_cutoff Γ hG hNC (traceMovingMultiplier b) (Polynomial.X * p) hδ)
    exact tendsto_nhds_unique (nativeContinuousResolventCutoff_strong Γ hG hNC (A x.1))
      ((nativeContinuousResolventCutoff_strong Γ hG hNC (B x.1)).congr' (hEvent.mono (fun _ h => h.symm)))
  have hEq : A = (B : H → H) := by
    refine Continuous.ext_on (ActualOperator.compactCoreGraph_dense Γ) hContinuous B.continuous ?_
    intro v hv
    obtain ⟨x, hx, hr⟩ := Submodule.mem_map.mp hv
    change x.1 = v at hr
    rw [← hr]
    exact hCore x hx
  exact ⟨T, hT, hSmooth, hEven, hTail, congrFun hEq⟩

end FunctionalCalculus

section Original

open WP.V5.Local WP.V5.Local.Representation

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
  [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]
  (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)))

local notation "H" => ActualPDE.L2Space l.group
local notation "S" => originalNativeSphericalAverage Γ l
local notation "L" => ActualOperator.laplacian l.group hG
local notation "Core" => ActualOperator.compactCoreGraph l.group

/-- Apply the spectral conclusion to the original physical frame-average
operators on the exact coherent-lift (L²) space. -/
theorem originalNativeHuangPolynomial_eq_weighted_spherical
    (hS : ∀ v : H, ContinuousOn (fun t => S t v) (Ici 0))
    (hGraph : ∀ t ≥ 0, ∀ x ∈ Core, (S t x.1, S t x.2) ∈ (L).graph)
    (hVolterra : ∀ x ∈ Core, ∀ t ≥ 0,
      S t x.1 = x.1 - darbouxVolterraIntegral (fun r => S r x.2) t)
    (b : HuangBump) (p : Polynomial ℝ) :
    let f := huangPolynomialTest b (Polynomial.X * p)
    ∃ T : ℝ, 0 ≤ T ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ Function.Even f ∧ (∀ t > T, f t = 0) ∧ ∀ v : H,
      (∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t • S t v) =
        Polynomial.aeval (nativeHuangMultiplier l.group hG hNC (traceMovingMultiplier b))
          (Polynomial.X * p) v := by
  refine nativeHuangPolynomial_eq_weighted_core_path l.group hG hNC S hS ?_
    hGraph hVolterra b p
  intro t _ v
  let U := nativeSphericalAreaL2Equiv Γ l
  change ‖U.symm (actualSphericalAverage Γ t (U v))‖ ≤ ‖v‖
  rw [U.symm.norm_map, ← U.norm_map v]
  exact norm_actualSphericalAverage_apply_le Γ t (U v)

end Original

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped InnerProductSpace MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.HuangContinuous
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
  [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]
  (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)))

local notation "Q" => ActualPDE.Surface l.group
local notation "μ" => ActualPDE.surfaceArea l.group
local notation "H" => ActualPDE.L2Space l.group
local notation "S" => originalNativeSphericalAverage Γ l
local notation "L" => ActualOperator.laplacian l.group hG
local notation "Core" => ActualOperator.compactCoreGraph l.group

/-- Once the original graph and time equation are established, the
original full Abel periodization is the kernel of the actual continuous
polynomial spectral multiplier, on its own physical (L²). -/
theorem originalNativeHuangPolynomial_inner_eq_full_Abel_kernel_of_core
    (hS : ∀ v : H, ContinuousOn (fun t => S t v) (Ici 0))
    (hGraph : ∀ t ≥ 0, ∀ x ∈ Core, (S t x.1, S t x.2) ∈ (L).graph)
    (hVolterra : ∀ x ∈ Core, ∀ t ≥ 0,
      S t x.1 = x.1 - darbouxVolterraIntegral (fun r => S r x.2) t)
    (b : HuangBump) (p : Polynomial ℝ)
    (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v)
    (M N : ℝ) (hMu : ∀ q : Q, ‖u q‖ ≤ M) (hNv : ∀ q : Q, ‖v q‖ ≤ N)
    (hU : MemLp u 2 μ) (hV : MemLp v 2 μ) :
    let f := huangPolynomialTest b (Polynomial.X * p)
    inner ℂ (hV.toLp v)
      (Polynomial.aeval (nativeHuangMultiplier l.group hG hNC (traceMovingMultiplier b))
        (Polynomial.X * p) (hU.toLp u)) =
      ∫ q : Q, inner ℂ (v q) (∫ q' : Q, (orbitAbelKernel l.group f q q' : ℂ) * u q' ∂μ) ∂μ := by
  intro f
  obtain ⟨T, hT, hSmooth, hEven, hTail, hOperator⟩ :=
    originalNativeHuangPolynomial_eq_weighted_spherical Γ l hG hNC hS hGraph hVolterra b p
  have hKernel := originalNativeSphericalAverage_weighted_inner_eq_full_kernel Γ l f hSmooth
    hEven hT hTail u v hu hv M N hMu hNv hU hV (hS (hU.toLp u))
  rwa [hOperator (hU.toLp u)] at hKernel

end WP.V5.AmbientSpectral
