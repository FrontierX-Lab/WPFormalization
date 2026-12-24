import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ClampedResolventMatrix
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedData
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EulerNegativeParameter

/-! Move the original pole-free coefficients on every closed waist, using
the same actual normalized surface graph and no common Hilbert quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped MatrixGroups UpperHalfPlane NNReal Topology InnerProductSpace CStarAlgebra

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Spectral.OperatorFormCore WP.V5.Spectral.ModelZeta
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

private theorem modelEnergy_nonnegative_at_waist (s : ℝ≥0) : 0 ≤ modelEnergy s.val := by
  rcases lt_or_eq_of_le s.property with hp | he
  · exact (modelEnergy_positive s.val hp).le
  · rw [← he, modelEnergy_at_zero]

set_option maxHeartbeats 2000000 in
-- The original source-family Hilbert space is dependent on the waist.
/-- The original reduced resolvent admits joint physical test coefficients
once the original real negative-resolvent tests are continuous. -/
theorem continuous_actual_normal_reduced_resolvent_coefficient
    {T : Type*} [TopologicalSpace T] (F : NormalSourceFamily)
    (waist : T → ℝ≥0) (hWaist : Continuous waist)
    (u v : ∀ s : T, normalSourceHilbert F (waist s))
    (M : ℝ) (hBound : ∀ s : T, ‖u s‖ * ‖v s‖ ≤ M)
    (hPair : Continuous fun s => inner ℂ (u s) (v s))
    (hNegative : ∀ (r : ℝ), 1 < r → Continuous fun s =>
      inner ℂ (u s) ((partialResolvent (normalSourceOperator F (waist s))
        ((r : ℂ) * (1 - (r : ℂ)))) (v s))) :
    Continuous (fun p : T × RightSpectralParameter =>
      inner ℂ (u p.1) (normalSourceReducedResolvent F (waist p.1) p.2.val (v p.1))) := by
  let A := fun s : T => normalSourceOperator F (waist s)
  have hSelf (s : T) : IsSelfAdjoint (A s) :=
    let _ := F.discrete (waist s)
    let _ := F.free (waist s)
    ActualOperator.laplacian_selfAdjoint (sourceGroup (waist s)) (F.graph (waist s))
  have hClosed (s : T) : (A s).IsClosed :=
    let _ := F.discrete (waist s)
    let _ := F.free (waist s)
    ActualOperator.laplacian_isClosed (sourceGroup (waist s)) (F.graph (waist s))
  have hPos (s : T) : ∀ x : (A s).domain, 0 ≤ (inner ℂ (x : normalSourceHilbert F (waist s)) (A s x)).re :=
    let _ := F.discrete (waist s)
    let _ := F.free (waist s)
    ActualOperator.laplacian_nonnegative (sourceGroup (waist s)) (F.graph (waist s))
  choose R hRight hLeft hR hRange using fun s : T =>
    nonnegative_selfAdjoint_graph_shiftedInverse (A s) (hSelf s) (hClosed s) (hPos s)
  let P (s : T) := normalSourcePoleProjection F (waist s)
  let Q (s : T) := normalSourceReducedResolvent F (waist s)
  have hP (s : T) : IsSelfAdjoint (P s) := (normalSourceReducedResolvent_spec F (waist s)).1
  have hPmem (s : T) := (normalSourceReducedResolvent_spec F (waist s)).2.1
  have hPfix (s : T) := (normalSourceReducedResolvent_spec F (waist s)).2.2.1
  have hQ (s : T) := (normalSourceReducedResolvent_spec F (waist s)).2.2.2.1
  have hFormula (s : T) := (normalSourceReducedResolvent_spec F (waist s)).2.2.2.2
  have hNeg (s : T) (a : ℝ≥0) : IsResolventAt (A s) (-((1 + (a : ℝ) : ℝ) : ℂ)) := by
    by_contra h
    have hmem : -(1 + (a : ℝ)) ∈ realSpectrum (A s) := by
      change ¬ IsResolventAt (A s) (((-(1 + (a : ℝ)) : ℝ) : ℂ))
      simpa only [Complex.ofReal_neg] using h
    have hBound := nonnegative_selfAdjoint_realSpectrum_subset (A s) (hSelf s) (hClosed s) (hPos s) hmem
    exact (by linarith [a.property] : ¬ (0 ≤ -(1 + (a : ℝ)))) hBound
  have hNegCont (a : ℝ≥0) : Continuous fun s =>
      inner ℂ (u s) ((partialResolvent (A s) (-((1 + (a : ℝ) : ℝ) : ℂ))) (v s)) := by
    obtain ⟨r,hr,hEq⟩ := negative_test_as_euler_point a
    simpa only [hEq] using hNegative r hr
  let en (s : T) : SmallSpectralValue :=
    ⟨modelEnergy (waist s).val, ⟨modelEnergy_nonnegative_at_waist (waist s), modelEnergy_below_quarter _⟩⟩
  have hEn : Continuous en :=
    ((literal_modelEnergy_continuous.comp continuous_subtype_val).comp hWaist).subtype_mk _
  have hCalc := continuous_moving_shiftedInverseMatrixFunctional (fun s : T => normalSourceHilbert F (waist s)) A R
    hR hRange hRight hNeg u v M hBound hPair hNegCont
  have hMoving := continuous_clampedReducedResolvent_matrix (fun s : T => normalSourceHilbert F (waist s)) R hR hRange
    u v en hEn hCalc
  change Continuous (fun p : T × RightSpectralParameter => inner ℂ (u p.1) (Q p.1 p.2.val (v p.1)))
  have hRead (s : T) (z : RightSpectralParameter) (hz : z.val.im ≠ 0) :
      inner ℂ (u s) (cfc (fun x : ℂ => clampedReducedWeight (en s) z x.re) (R s) (v s)) =
        inner ℂ (u s) (Q s z.val (v s)) := by
    have hw : (z.val * (1 - z.val)).im ≠ 0 :=
      fun h => hz ((right_spectral_parameter_real_iff _ z.property).mp h)
    have hpole : z.val * (1 - z.val) ≠ (modelEnergy (waist s).val : ℂ) :=
      fun h => hw (by rw [h,Complex.ofReal_im])
    have hRes : IsResolventAt (A s) (z.val * (1 - z.val)) :=
      let _ := F.discrete (waist s)
      let _ := F.free (waist s)
      actual_laplacian_has_nonreal_resolvent (sourceGroup (waist s)) (F.graph (waist s)) _ hw
    have hSmall (t : ℝ) (ht : t < 1 / 4) (hEig : IsEigenvalue (A s) t) : t = modelEnergy (waist s).val :=
      ((actual_normal_small_spectral_data F (waist s)).1 t ht).mp hEig
    have hSpec := shiftedInverse_spectrum_subset_quarter_or_pole (A s) (R s) (hR s)
      (hRight s) (hLeft s) (modelEnergy (waist s).val)
      (actual_normal_essentialRealSpectrum_subset_quarter F (waist s)) hSmall
    have hExact := clampedReducedFactor_cfc_eq_projected_resolvent (A s) (R s)
      (hR s) (hRange s) (hRight s) (hLeft s) (modelEnergy (waist s).val)
      (modelEnergy_nonnegative_at_waist (waist s)) (modelEnergy_below_quarter _)
      hSpec (P s) (hP s) (hPmem s) (hPfix s) z.val z.property hRes
    change inner ℂ (u s) ((cfc (fun x : ℂ => (x.re : ℂ) *
      clampedReducedFactor (modelEnergy (waist s).val) z.val x.re) (R s)) (v s)) = _
    rw [hExact]
    exact congrArg (fun B : normalSourceHilbert F (waist s) →L[ℂ] normalSourceHilbert F (waist s) =>
      inner ℂ (u s) (B (v s))) ((hFormula s z.val z.property hpole).1.symm)
  let d (s : T) := {z : RightSpectralParameter |
    inner ℂ (u s) (cfc (fun x : ℂ => clampedReducedWeight (en s) z x.re) (R s) (v s)) =
      inner ℂ (u s) (Q s z.val (v s))}
  have hL (s : T) : Continuous (fun z : RightSpectralParameter =>
      inner ℂ (u s) (cfc (fun x : ℂ => clampedReducedWeight (en s) z x.re) (R s) (v s))) := by
    let f : RightSpectralParameter → T × RightSpectralParameter := fun z => (s, z)
    have hf : Continuous f := continuous_const.prodMk continuous_id
    change Continuous ((fun p : T × RightSpectralParameter => inner ℂ (u p.1)
      (cfc (fun x : ℂ => clampedReducedWeight (en p.1) p.2 x.re) (R p.1) (v p.1))) ∘ f)
    exact hMoving.comp hf
  have hRMoving (s : T) : Continuous (fun z : RightSpectralParameter =>
      inner ℂ (u s) (Q s z.val (v s))) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hQR : ContinuousAt (fun w : RightSpectralParameter => Q s w.val) z :=
      (hQ s z.val z.property).continuousAt.comp continuous_subtype_val.continuousAt
    exact continuousAt_const.inner ((ContinuousLinearMap.apply ℂ _ (v s)).continuous.continuousAt.comp hQR)
  have hEqual (s : T) (z : RightSpectralParameter) : z ∈ d s := by
    have hClosedD : IsClosed (d s) := isClosed_eq (hL s) (hRMoving s)
    have hsub : {z : RightSpectralParameter | z.val.im ≠ 0} ⊆ d s := fun a ha => hRead s a ha
    exact closure_minimal hsub hClosedD (rightSpectralParameter_nonreal_dense z)
  have hEq : (fun p : T × RightSpectralParameter => inner ℂ (u p.1) (Q p.1 p.2.val (v p.1))) =
      (fun p : T × RightSpectralParameter => inner ℂ (u p.1)
        (cfc (fun x : ℂ => clampedReducedWeight (en p.1) p.2 x.re) (R p.1) (v p.1))) :=
    funext fun p => (hEqual p.1 p.2).symm
  rw [hEq]
  exact hMoving

end WP.V5.Spectral.SchulzeExact
