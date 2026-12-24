import Papers.WP.Proof.Spectral.Huang.Detector.AreaBounds
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeCuspCutoffEvent
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeRadialTraceMeasurability
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeTruncatedDiagonal
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SpectralIntegration
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Dirichlet
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The original polynomial trace at a fixed literal truncation is Borel in
the actual surface. The degree of the polynomial is unrestricted. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SamplingCounting
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic

private theorem measuredDeckDiagonal_eq_periodized
    (Γ : Representation.SurfaceGroup) (l : SL2Lift (Representation.Deck Γ))
    [DiscreteTopology l.group] (f : ℝ → ℝ) (T : ℝ)
    (hSupp : ∀ u > T, f u = 0) (z : ℍ) :
    measuredDeckDiagonal (radialKernel f) (Γ,z) = periodizedAbelKernel l.group f z z := by
  let s : Set PSL2 := Γ.val.group
  let k : PSL2 → ℝ := fun a => radialKernel f (dist z (a • z))
  let e : l.group ≃ s := l.equivalence.toEquiv
  have hAct (a : l.group) : (e a : PSL2) • z = (a : SL(2,ℝ)) • z := by
    change (l.equivalence a : PSL2) • z = _
    rw [← l.projects a, WP.V5.Local.Representation.mk_smul]
  have hs : MeasurableSet s := Γ.val.closedGroup.isClosed'.measurableSet
  have hFinite : (Function.support (s.indicator k)).Finite := by
    apply ((finite_bounded_deck_displacement l.group z T).image
      (fun a => (e a : PSL2))).subset
    intro a ha
    have has : a ∈ s := by
      by_contra h
      exact ha (indicator_of_notMem h k)
    let b : l.group := e.symm ⟨a,has⟩
    have hb : (e b : PSL2) = a := congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨b, ?_, hb⟩
    change dist z ((b : SL(2,ℝ)) • z) ≤ T
    rw [← hAct, hb]
    exact le_of_not_gt (fun h => ha ((indicator_of_mem has k).trans
      (radialKernel_zero_outside f T hSupp h.le)))
  have hf : IntegrableOn k s Measure.count := by
    rw [← integrable_indicator_iff hs, integrable_count_iff]
    exact summable_of_hasFiniteSupport (hFinite.subset (fun a ha h =>
      ha (show ‖s.indicator k a‖ = 0 by rw [h, norm_zero])))
  have hCount : s.Countable := Set.countable_coe_iff.mp (e.symm.injective.countable)
  change (∫ a in s, k a ∂Measure.count) = periodizedAbelKernel l.group f z z
  rw [setIntegral_countable k hCount hf]
  unfold periodizedAbelKernel
  rw [← e.tsum_eq]
  apply tsum_congr
  intro a
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, k, hAct]

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n)

private theorem actualTrace_eq_measuredDeckTrace (b : HuangBump) (L : ℝ) (hL : 0 ≤ L)
    (Q : ℕ) (p : Polynomial ℝ) (X : G.Moduli g n (fun _ => 0))
    (T : ℝ) (hSupp : ∀ u > T, huangPolynomialTest b (Polynomial.X * p) u = 0) :
    let Y := truncationHeight L Q
    let f := huangPolynomialTest b (Polynomial.X * p)
    DetectorProof.actualTrace A B W g n hs X b Q p L =
      ∫ z : ℍ, (nativeRetainedEvent Y ∩
        {p : Representation.SurfaceGroup × ℍ | p.2 ∈ Representation.dirichletDomain p.1}).indicator
        (measuredDeckDiagonal (radialKernel f)) (B.group g n hs X,z) ∂volume := by
  intro Y f
  let Γ := B.group g n hs X
  let C := (W.typeData g n hs).sourceCusps X
  let := C.discrete
  let := C.free
  have hY : 1 ≤ Y := truncationHeight_ge_one L Q hL
  let E := retainedSourceCuspLocus C Y
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection C.lift.group
  let F : ℍ → ℝ := fun z => E.indicator (fun _ => (1 : ℝ)) (π z) *
    periodizedAbelKernel C.lift.group f z z
  have hFund : ∫ z in WP.Geometry.HyperbolicModel.OrbitSurface.fundamentalDomain C.lift.group, F z =
      ∫ z in Representation.dirichletDomain Γ, F z :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.isFundamentalDomain C.lift.group).setIntegral_eq
      (WP.V5.Stage1.NativeQuotient.dirichletDomain_isFundamental Γ C.lift) (by
        intro a z
        simp only [F, π, WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul,
          periodizedAbelKernel_change_lifts])
  change geometricCutoffTrace A.ambient B W g n hs X b Q p L = _
  rw [actual_trace_eq_native_fundamental_diagonal A.ambient B W g n hs X b Q p L hY]
  simp_rw [tsum_mul_left]
  change (∫ z in WP.Geometry.HyperbolicModel.OrbitSurface.fundamentalDomain C.lift.group, F z) = _
  rw [hFund, ← integral_indicator (WP.V5.Local.Representation.measurable_dirichletDomain Γ)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change (Representation.dirichletDomain Γ).indicator F z =
    (nativeRetainedEvent Y ∩
      {p : Representation.SurfaceGroup × ℍ | p.2 ∈ Representation.dirichletDomain p.1}).indicator
      (measuredDeckDiagonal (radialKernel f)) (Γ,z)
  have hMem := retainedSourceCuspLocus_iff_nativeRetainedEvent C Y (zero_lt_one.trans_le hY) z
  have hRead := measuredDeckDiagonal_eq_periodized Γ C.lift f T hSupp z
  by_cases hz : z ∈ Representation.dirichletDomain Γ
  · rw [indicator_of_mem hz]
    have hBoth : (Γ,z) ∈ nativeRetainedEvent Y ∩
        {p : Representation.SurfaceGroup × ℍ | p.2 ∈ Representation.dirichletDomain p.1} ↔
        π z ∈ E := ⟨fun h => hMem.mpr h.1, fun h => ⟨hMem.mp h,hz⟩⟩
    by_cases hCut : π z ∈ E
    · rw [show F z = periodizedAbelKernel C.lift.group f z z by
        unfold F; rw [indicator_of_mem hCut, one_mul], indicator_of_mem (hBoth.mpr hCut), hRead]
    · rw [show F z = 0 by unfold F; rw [indicator_of_notMem hCut, zero_mul],
        indicator_of_notMem (fun h => hCut (hBoth.mp h))]
  · rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz h.2)]

theorem measurable_actual_polynomial_removed_trace (b : HuangBump) (L : ℝ) (hL : 0 ≤ L)
    (Q : ℕ) (p : Polynomial ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      DetectorProof.actualRemovedTrace A B W g n hs X b Q p L) := by
  obtain ⟨T, _, hSmooth, _, hSupp, _, _, _⟩ := huangBruin_radial_multiplier_data b p
  let Y := truncationHeight L Q
  let f := huangPolynomialTest b (Polynomial.X * p)
  have hKernel : Measurable (radialKernel f) :=
    measurable_radial_kernel f (hSmooth.continuous_deriv (by simp)).measurable
  have hΓ : Measurable (B.group g n hs) := (B.measurableGroup g n hs).subtype_mk
  have hTrace := (measurable_measuredDeckTrace (radialKernel f) hKernel (nativeRetainedEvent Y)
    (measurableSet_nativeRetainedEvent Y)).comp hΓ
  have hActual : Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      DetectorProof.actualTrace A B W g n hs X b Q p L) := by
    convert hTrace using 1
    funext X
    exact (actualTrace_eq_measuredDeckTrace A B W g n hs b L hL Q p X T hSupp)
  exact hActual.sub measurable_const

end WP.V5.AmbientSpectral
