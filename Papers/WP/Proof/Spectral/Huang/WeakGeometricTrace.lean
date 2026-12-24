import Papers.WP.Proof.Spectral.Huang.WeakNativeReadout

/-! Exact native geometric identity before choosing a WP source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Spectral.SharpFirstMoment
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
    (hc : CompleteAmbient A) (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0))
    {hD : DeckRegularity (A.model g n X).surface} {m : ℕ}
    (C : LabelledCuspGeometry (sourceGroup (A.model g n X).surface hD) m)

local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

local notation "S" => BorderedGeometry.surface (AmbientRealization.model A g n X)

set_option maxHeartbeats 3000000 in
-- The original trace uses the identity integral and both signed conjugacy-class sums.
include hc hs in
theorem weak_geometric_trace
    (b : HuangBump) (L B₀ : ℝ) (hL : 0 ≤ L) (hB₀ : 0 ≤ B₀)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B₀)
    (Q : ℕ) (p : Polynomial ℝ) (hDeg : (Polynomial.X * p).natDegree ≤ Q) :
    let w (z : ℍ) := (retainedSourceCuspLocus C (truncationHeight L Q)).indicator
      (fun _ => (1 : ℝ)) (OrbitSurface.projection C.lift.group z)
    let f := huangPolynomialTest b (Polynomial.X * p)
    let J (z : ℍ) := w z * periodizedAbelKernel C.lift.group f z z
    let D := OrbitSurface.fundamentalDomain C.lift.group
    IntegrableOn J D volume ∧ (∫ z in D, J z) = weakNativeTrace H X b L Q m p := by
  dsimp only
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
  obtain ⟨hi,hiRead⟩ := weak_identity_integral C Y (radialKernel f 0) hY₁ hFinite
  obtain ⟨hp,hpRead⟩ := source_parabolic_trace_harmonic C f hMd T Y hT hY hYscale hSupp hAbs
  obtain ⟨hh,hhRead⟩ :=
    source_hyperbolic_trace_unoriented C hFinite f hSmooth hComp T Y hT hYexp hSupp
  have hO := weak_orbital_readout A hc g n X C f T hT hSupp
  change IntegrableOn I D volume at hi
  change IntegrableOn P₁ D volume at hp
  change IntegrableOn H₁ D volume at hh
  rw [weak_quotient_area A hc g n X C hs] at hiRead
  change (∫ z in D, I z) = (surfaceArea g n - (m : ℝ) / Y) * identityTerm b p at hiRead
  change (∫ z in D, P₁ z) = (m : ℝ) * parabolicTerm b p L Q at hpRead
  have hj : (fun z => Wt z * periodizedAbelKernel C.lift.group f z z) =
      (fun z => I z + P₁ z + H₁ z) := by
    funext z
    rw [periodizedAbelKernel, ← tsum_mul_left]
    exact native_deck_sum_partition C f T Y hSupp z
  change IntegrableOn (fun z => Wt z * periodizedAbelKernel C.lift.group f z z) D volume ∧
    (∫ z in D, Wt z * periodizedAbelKernel C.lift.group f z z) = _
  rw [hj]
  refine ⟨(hi.add hp).add hh, ?_⟩
  have hIp : IntegrableOn (fun z => I z + P₁ z) D volume := hi.add hp
  rw [integral_add hIp hh, integral_add hi hp, hiRead, hpRead, hhRead, hO]
  rfl

end WP.V5.AmbientSpectral
