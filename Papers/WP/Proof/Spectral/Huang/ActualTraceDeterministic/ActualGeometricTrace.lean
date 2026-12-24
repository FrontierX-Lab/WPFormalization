import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeTruncatedDiagonal
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicTrace
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.HyperbolicTrace
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.IdentitySpectrumEq
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.OriginalPrimitiveTraceReadout
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.SLParabolicCompatibility

/-! The signed exact original geometric diagonal, with the actual trace
cutoff, surface area, cusp labels, and primitive geodesic catalogue. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic
open WP.V5.Spectral.ActualCuspCountProof
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

section Native
variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

set_option maxHeartbeats 3000000 in
-- The finite trace partition compares the classes of the original lifted deck elements.
theorem native_deck_sum_partition (f : ℝ → ℝ)
    (T Y : ℝ) (hSupp : ∀ u > T, f u = 0) (z : ℍ) :
    let E := retainedSourceCuspLocus C Y
    let w := E.indicator (fun _ => (1:ℝ)) (OrbitSurface.projection C.lift.group z)
    let P := {a : C.lift.group | IsParabolicPSL (C.lift.equivalence a : PSL2)}
    let H := {a : C.lift.group | 2 < |Matrix.trace (a:SL(2,ℝ)).val|}
    (∑' a : C.lift.group, w * radialKernel f (dist z (a • z))) =
      w * radialKernel f 0 +
      (∑' a : P, w * radialKernel f (dist z (a.val • z))) +
      (∑' a : H, w * radialKernel f (dist z (a.val • z))) := by
  intro E w P H
  classical
  let F (a : C.lift.group) := w * radialKernel f (dist z (a • z))
  let Z := ({1} : Set C.lift.group)
  have hF : (Function.support F).Finite :=
    (finite_bounded_deck_displacement C.lift.group z T).subset (fun a ha => by
      change dist z ((a:SL(2,ℝ)) • z) ≤ T
      apply le_of_not_gt
      intro h
      have hx : T ≤ dist z (a • z) := h.le
      exact ha (by dsimp only [F]; rw [radialKernel_zero_outside f T hSupp hx,mul_zero]))
  have hS (S : Set C.lift.group) : Summable (S.indicator F) := by
    apply summable_of_hasFiniteSupport
    apply hF.subset
    intro a ha he
    exact ha (by simp [indicator_apply,he])
  have hOne : (1:C.lift.group) ∉ P := by
    intro h
    change IsParabolicPSL (C.lift.equivalence 1 : PSL2) at h
    rw [← C.lift.projects 1, Subgroup.coe_one,isParabolicPSL_mk_iff] at h
    exact h.1 ⟨1,by simp⟩
  have hOneH : (1:C.lift.group) ∉ H := by
    change ¬2 < |Matrix.trace (1:SL(2,ℝ)).val|
    norm_num [Matrix.trace,Fin.sum_univ_two]
  have hEq : F = fun a => Z.indicator F a + P.indicator F a + H.indicator F a := by
    funext a
    by_cases ha : a = 1
    · subst a
      rw [indicator_of_mem (show (1:C.lift.group) ∈ Z from rfl),
        indicator_of_notMem hOne,indicator_of_notMem hOneH,add_zero,add_zero]
    have hz : a ∉ Z := ha
    rw [indicator_of_notMem hz,zero_add]
    have hTr := abs_trace_ge_two_of_mem C.lift.group a a.property
    rcases lt_or_eq_of_le hTr with ht | ht
    · have hh : a ∈ H := ht
      have hp : a ∉ P := fun he => ht.ne' ((lift_parabolic_iff_trace Γ C.lift a ha).mp he)
      rw [indicator_of_mem hh,indicator_of_notMem hp,zero_add]
    · have hh : a ∉ H := fun he => (ne_of_gt he) ht.symm
      have hp : a ∈ P := (lift_parabolic_iff_trace Γ C.lift a ha).mpr ht.symm
      rw [indicator_of_mem hp,indicator_of_notMem hh,add_zero]
  have hZ : (∑' a, Z.indicator F a) = w * radialKernel f 0 := by
    rw [tsum_eq_single (1:C.lift.group) (fun a ha => indicator_of_notMem (show a ∉ Z from ha) _),
      indicator_of_mem (show (1:C.lift.group) ∈ Z from rfl)]
    simp only [F,one_smul,dist_self]
  calc
    (∑' a, F a) = (∑' a, (Z.indicator F a + P.indicator F a + H.indicator F a)) :=
      congrArg (fun k : C.lift.group → ℝ => ∑' a, k a) hEq
    _ = (∑' a, Z.indicator F a) + (∑' a, P.indicator F a) + (∑' a, H.indicator F a) := by
      rw [((hS Z).add (hS P)).tsum_add (hS H), (hS Z).tsum_add (hS P)]
    _ = _ := by rw [hZ,← tsum_subtype P F,← tsum_subtype H F]

end Native

section Source
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "S" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "SourceCusps" => ClassicalWPTypeSource.sourceCusps
  (ClassicalWPSource.typeData W g n hs) X

set_option maxHeartbeats 3000000 in
-- The literal identity integral computes the area of the original truncation.
private theorem native_identity_integral (Y c : ℝ) (hY : 1 ≤ Y) :
    let C := SourceCusps
    let _ := C.discrete
    let _ := C.free
    let E := retainedSourceCuspLocus C Y
    let I (z : ℍ) := E.indicator (fun _ => (1:ℝ)) (OrbitSurface.projection C.lift.group z) * c
    IntegrableOn I (OrbitSurface.fundamentalDomain C.lift.group) volume ∧
      (∫ z in OrbitSurface.fundamentalDomain C.lift.group, I z) =
        (surfaceArea g n-(n:ℝ)/Y)*c := by
  intro C
  let _ := C.discrete
  let _ := C.free
  dsimp only
  let D := OrbitSurface.fundamentalDomain C.lift.group
  let π := OrbitSurface.projection C.lift.group
  let E := retainedSourceCuspLocus C Y
  let T := sourceCutoffSet A B W g n hs X Y
  let e := sourceIsometry S (hc g n X) C.lift
  let μ := (volume : Measure ℍ).restrict D
  let I (z : ℍ) := E.indicator (fun _ => (1:ℝ)) (π z) * c
  have hπ : Measurable π := OrbitSurface.measurable_projection C.lift.group
  have hE : MeasurableSet E := (isOpen_compl_retainedSourceCuspLocus C Y).measurableSet.of_compl
  have hT : MeasurableSet T := (source_cutoff_area A B W g n hs X Y hY).1
  have hRead : μ (π ⁻¹' E) = (S).area T := by
    rw [← Measure.map_apply hπ hE, ← OrbitSurface.area_eq_map_restrict C.lift.group
      (OrbitSurface.isFundamentalDomain C.lift.group)]
    have hEq : e ⁻¹' T = E := source_truncation_preimage_retained A B W g n hs X Y
    rw [← hEq]
    exact (sourceIsometry_area S (hc g n X) C.lift).measure_preimage hT.nullMeasurableSet
  have hI : I = (π ⁻¹' E).indicator (fun _ => c) := by
    funext z
    by_cases hz : π z ∈ E
    · simp only [I,indicator_of_mem hz,one_mul,indicator_of_mem (show z ∈ π ⁻¹' E from hz)]
    · simp only [I,indicator_of_notMem hz,zero_mul,indicator_of_notMem (show z ∉ π ⁻¹' E from hz)]
  change Integrable I μ ∧ (∫ z, I z ∂μ) = _
  rw [hI,integrable_indicator_iff (hπ hE),integral_indicator (hπ hE)]
  refine ⟨integrableOn_const (ne_top_of_le_ne_top (S).finite_area (by
    rw [hRead]
    exact measure_mono (subset_univ _))), ?_⟩
  rw [setIntegral_const,smul_eq_mul,measureReal_def,hRead,
    (source_cutoff_area A B W g n hs X Y hY).2]

set_option maxHeartbeats 3000000 in
-- The trace proof combines the original identity and two geometric orbit terms.
/-- The original geometric trace identity on the actual common cutoff.
The identity, parabolic and hyperbolic terms are all evaluated independently. -/
theorem actual_original_geometric_trace
    (b : HuangBump) (L B₀ : ℝ) (hL : 0 ≤ L) (hB₀ : 0 ≤ B₀)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B₀)
    (Q : ℕ) (p : Polynomial ℝ) (hDeg : (Polynomial.X*p).natDegree ≤ Q) :
    geometricCutoffTrace A B W g n hs X b Q p L =
      (surfaceArea g n-(n:ℝ)/truncationHeight L Q)*identityTerm b p +
        (n:ℝ)*parabolicTerm b p L Q +
        huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L) := by
  let C := SourceCusps
  let _ := C.discrete
  let _ := C.free
  let T := (Q:ℝ)*L
  let Y := truncationHeight L Q
  let E := retainedSourceCuspLocus C Y
  let f := huangPolynomialTest b (Polynomial.X*p)
  let D := OrbitSurface.fundamentalDomain C.lift.group
  let Wt (z : ℍ) := E.indicator (fun _ => (1:ℝ)) (OrbitSurface.projection C.lift.group z)
  let I (z : ℍ) := Wt z * radialKernel f 0
  let P₁ (z : ℍ) := ∑' d : {a : C.lift.group | IsParabolicPSL (C.lift.equivalence a : PSL2)},
    Wt z * radialKernel f (dist z (d.val • z))
  let H₁ (z : ℍ) := ∑' d : {a : C.lift.group | 2 < |Matrix.trace (a:SL(2,ℝ)).val|},
    Wt z * radialKernel f (dist z (d.val • z))
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hL
  have hY₁ : 1 ≤ Y := by
    change 1 ≤ 3*Real.exp (L*(Q:ℝ))
    have he : 1 ≤ Real.exp (L*(Q:ℝ)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hL (Nat.cast_nonneg Q))
    linarith
  have hY : 0 < Y := zero_lt_one.trans_le hY₁
  have hYexp : Real.exp (T/2) ≤ Y := by
    have hExp := Real.exp_le_exp.mpr (show T/2 ≤ T by linarith)
    have hPos := Real.exp_pos T
    change Real.exp (T/2) ≤ 3*Real.exp (L*(Q:ℝ))
    rw [mul_comm L (Q:ℝ)]
    linarith
  have hYscale : 2*Real.sinh (T/2) ≤ Y := by
    rw [Real.sinh_eq]
    linarith only [hYexp,Real.exp_pos (-(T/2))]
  have hf :=
    CriticalCountProof.polynomial_test_admissible b L B₀ hL hB₀ hTests (Polynomial.X*p) Q hDeg
  have hSupp (u : ℝ) (hu : T < u) : f u = 0 := hf.2.2.2.2.2 u (hu.trans_le (le_abs_self _))
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) f := original_polynomial_test_smooth b (Polynomial.X*p)
  have hComp : HasCompactSupport f := huang_test_hasCompactSupport hf
  have hDeriv : Integrable (deriv f) :=
    (hSmooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport hComp.deriv
  have hMd := (hSmooth.continuous_deriv (by simp)).measurable
  have hAbs := (abel_weighted_absolute_integral (deriv f) hMd hDeriv.integrableOn).1
  have hFinite : OrbitSurface.area C.lift.group univ ≠ ⊤ :=
    source_lift_finite_area S (hc g n X) C.lift
  obtain ⟨hi,hiRead⟩ := native_identity_integral A B W g n hs X Y (radialKernel f 0) hY₁
  obtain ⟨hp,hpRead⟩ := source_parabolic_trace_harmonic C f hMd T Y hT hY hYscale hSupp hAbs
  obtain ⟨hh,hhRead⟩ :=
    source_hyperbolic_trace_unoriented C hFinite f hSmooth hComp T Y hT hYexp hSupp
  have hRead := actual_trace_eq_native_fundamental_diagonal A B W g n hs X b Q p L hY₁
  have hO := actual_unoriented_repetition_series_eq_original_orbital A B W g n hs X f T hT hSupp
  change IntegrableOn I D volume at hi
  change IntegrableOn P₁ D volume at hp
  change IntegrableOn H₁ D volume at hh
  change (∫ z in D, I z) = (surfaceArea g n-(n:ℝ)/Y)*identityTerm b p at hiRead
  change (∫ z in D, P₁ z) = (n:ℝ)*parabolicTerm b p L Q at hpRead
  rw [hRead]
  calc
    _ = ∫ z in D, I z + P₁ z + H₁ z :=
      setIntegral_congr_fun (OrbitSurface.measurable_fundamentalDomain C.lift.group)
        (fun z _ => native_deck_sum_partition C f T Y hSupp z)
    _ = (∫ z in D, I z) + (∫ z in D, P₁ z) + (∫ z in D, H₁ z) := by
      calc
        _ = (∫ z in D, I z+P₁ z) + (∫ z in D, H₁ z) := integral_add (hi.add hp) hh
        _ = _ := congrArg (fun a : ℝ => a + (∫ z in D, H₁ z)) (integral_add hi hp)
    _ = _ := by rw [hiRead,hpRead,hhRead,hO]

set_option maxHeartbeats 3000000 in
-- The identity Fourier expression is substituted in the exact geometric trace.
/-- The original displayed geometric identity with the exact Fourier
spectral expression for its identity term. -/
theorem actual_original_geometric_trace_fourier_identity
    (b : HuangBump) (L B₀ : ℝ) (hL : 0 ≤ L) (hB₀ : 0 ≤ B₀)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B₀)
    (Q : ℕ) (p : Polynomial ℝ) (hDeg : (Polynomial.X*p).natDegree ≤ Q) :
    geometricCutoffTrace A B W g n hs X b Q p L =
      (surfaceArea g n-(n:ℝ)/truncationHeight L Q)*realSpectralIdentityTerm b p +
        (n:ℝ)*parabolicTerm b p L Q +
        huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L) := by
  rw [← original_abel_identity_eq_real_spectral b p]
  exact actual_original_geometric_trace A B W g n hs X b L B₀ hL hB₀ hTests Q p hDeg

end Source

end WP.V5.AmbientSpectral
