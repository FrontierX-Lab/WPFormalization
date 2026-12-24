import Papers.WP.Proof.Spectral.Huang.WeakGeometricTrace
import Papers.WP.Proof.Spectral.Huang.WeakKernelDiagonal
import Papers.WP.Proof.Spectral.Huang.WeakKernelSigned
import Papers.WP.Proof.Spectral.Huang.WeakLabelledCusps

/-! Uniform signed comparison and constant lower bound for odd marking count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Spectral.SharpFirstMoment
open WP.External WP.V5.Spectral.DetectorProof WP.V5.AmbientSpectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

set_option maxHeartbeats 2400000 in
-- Comparison takes place on the same fundamental domain and the two native kernels.
theorem weak_orbital_two_sided {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (b : HuangBump) (L B₀ : ℝ) (hL : 1 ≤ L) (hB₀ : 0 ≤ B₀)
    (ha : 1 < huangMultiplierA b)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B₀)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : Odd n) (hQ : 1 ≤ Q)
    (X : G.Moduli g n (fun _ => 0)) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 2 * g + n ∧
      ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
        |weakNativeTrace H X b L Q c p| ≤
          huangPolynomialNorm b p * weakNativeTrace H X b L Q c 1 ∧
        ((∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X * p).eval x) →
          (surfaceArea g n - (c : ℝ) / truncationHeight L Q) *
            ((Polynomial.X * p).eval (huangMultiplierA b) / surfaceArea g n) ≤
              weakNativeTrace H X b L Q c p) := by
  obtain ⟨m, hm, hmn, ⟨C⟩⟩ := weak_labelled_cusps G H A g n hg hn X
  refine ⟨m, hm, hmn, ?_⟩
  intro p hp
  let := C.discrete
  let := C.free
  let S := (A.ambient.model g n X).surface
  let Δ := sourceGroup S (weak_deck_regularity S)
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  have hF := source_lift_finite_area S (A.complete_domain g n X) C.lift
  let : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group) := ⟨lt_top_iff_ne_top.mpr hF⟩
  have hCount : C.atlas.count = m := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
  have hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface C.lift.group)) :=
    Cusps.actual_noncompact_of_positive_cusp_atlas C.lift.group C.atlas (by omega)
  let D := OrbitSurface.fundamentalDomain C.lift.group
  let π := OrbitSurface.projection C.lift.group
  let Y := truncationHeight L Q
  let w (z : ℍ) := (retainedSourceCuspLocus C Y).indicator (fun _ => (1 : ℝ)) (π z)
  let K (r : Polynomial ℝ) (z : ℍ) :=
    periodizedAbelKernel C.lift.group (huangPolynomialTest b (Polynomial.X * r)) z z
  let T (r : Polynomial ℝ) := weakNativeTrace H X b L Q m r
  have hw (z : ℍ) : 0 ≤ w z := indicator_nonneg (fun _ _ => zero_le_one) _
  have hi (r : Polynomial ℝ) (hr : (Polynomial.X * r).natDegree ≤ Q) :
      IntegrableOn (fun z => w z * K r z) D volume ∧
      (∫ z in D, w z * K r z) = T r :=
    weak_geometric_trace A.ambient A.complete_domain g n hs X C b L B₀
      (zero_le_one.trans hL) hB₀ hTests Q r hr
  obtain ⟨hip, hIp⟩ := hi p hp
  obtain ⟨hi1, hI1⟩ := hi 1 (by simpa using hQ)
  constructor
  · let Z := huangPolynomialNorm b p
    have hdom (z : ℍ) : |K p z| ≤ Z * K 1 z :=
      weak_abel_diagonal_domination Δ C.lift
        (ActualOperator.closedDifferentialGraph_singleValued C.lift.group) hNC b ha p (π z)
    change |T p| ≤ Z * T 1
    rw [← hIp, ← hI1, ← integral_const_mul]
    apply (abs_integral_le_integral_abs).trans
    refine integral_mono hip.abs (hi1.const_mul Z) ?_
    intro z
    change |w z * K p z| ≤ Z * (w z * K 1 z)
    rw [abs_mul, abs_of_nonneg (hw z), mul_left_comm Z]
    exact mul_le_mul_of_nonneg_left (hdom z) (hw z)
  · intro hpos
    let k := (Polynomial.X * p).eval (huangMultiplierA b) / surfaceArea g n
    have hArea := weak_quotient_area A.ambient A.complete_domain g n X C hs
    have hY : 1 ≤ Y := by
      have he := Real.one_le_exp_iff.mpr
        (mul_nonneg (zero_le_one.trans hL) (Nat.cast_nonneg Q))
      change 1 ≤ 3 * Real.exp (L * (Q : ℝ))
      linarith
    obtain ⟨hik, hIk⟩ := weak_identity_integral C Y k hY hF
    rw [hArea] at hIk
    change (∫ z in D, w z * k) = _ at hIk
    change (surfaceArea g n - (m : ℝ) / Y) * k ≤ T p
    rw [← hIk, ← hIp]
    refine integral_mono hik hip ?_
    intro z
    have hk : (Polynomial.X * p).eval (huangMultiplierA b) /
        (OrbitSurface.area C.lift.group).real univ ≤ K p z :=
      weak_abel_diagonal_lower C hm hF b p hpos (π z)
    rw [hArea] at hk
    exact mul_le_mul_of_nonneg_left hk (hw z)

theorem weak_orbital_domination {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (b : HuangBump) (L B₀ : ℝ) (hL : 1 ≤ L) (hB₀ : 0 ≤ B₀)
    (ha : 1 < huangMultiplierA b)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B₀)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : Odd n) (hQ : 1 ≤ Q)
    (X : G.Moduli g n (fun _ => 0)) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 2 * g + n ∧
      ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
        |weakNativeTrace H X b L Q c p| ≤
          huangPolynomialNorm b p * weakNativeTrace H X b L Q c 1 := by
  obtain ⟨m, hm, hmn, ht⟩ :=
    weak_orbital_two_sided G H A b L B₀ hL hB₀ ha hTests g n Q hg hn hQ X
  exact ⟨m, hm, hmn, fun p hp => (ht p hp).1⟩

end WP.V5.Spectral.SharpFirstMoment
