import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaCuspProfile
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualMoebiusWeakEnergy

/-! The cusp cutoff in any actual lift of the signed parabolic chart.
Hyperbolic gradient bounds are preserved by the original coordinate changes. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set
open scoped _root_.Topology UpperHalfPlane MatrixGroups
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The logarithmic cutoff in a genuine Möbius frame. -/
def framedCuspLogCutoff (A : SL(2, ℝ)) (width height : ℝ) : Plane → ℝ :=
  cuspLogCutoff width height ∘ moebiusPlane A

theorem framedCuspLogCutoff_contDiffOn (A : SL(2, ℝ)) (width height : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (framedCuspLogCutoff A width height) upperPlane := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hg : 0 < g.val.det := by simp [g]
  have hm : ContDiffOn ℝ (⊤ : ℕ∞) (moebiusComplex g) UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have ha : ContDiffAt ℂ (⊤ : ℕ∞) (moebiusComplex g) z :=
      (UpperHalfPlane.analyticAt_smul hg (⟨z, hz⟩ : ℍ)).contDiffAt
    exact (ha.restrict_scalars ℝ).contDiffWithinAt
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (moebiusPlane A) upperPlane :=
    Complex.equivRealProdCLM.contDiff.comp_contDiffOn
      (hm.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ hp => hp))
  exact (cuspLogCutoff_contDiffOn width height).comp hA (moebiusPlane_maps_upper A)

theorem framedCuspLogCutoff_value (A : SL(2, ℝ)) (width height : ℝ) (z : ℍ) :
    framedCuspLogCutoff A width height (z.re, z.im) =
      cuspLogCutoff width height ((A • z).re, (A • z).im) := by
  simp only [framedCuspLogCutoff, Function.comp_apply, moebiusPlane_actual]

/-- The full hyperbolic cotangent square is frame independent. -/
theorem framedCuspLogCutoff_energy (A : SL(2, ℝ)) (width height : ℝ) (z : ℍ) :
    (z.im * testX (framedCuspLogCutoff A width height) (z.re, z.im)) ^ 2 +
      (z.im * testY (framedCuspLogCutoff A width height) (z.re, z.im)) ^ 2 =
    ((A • z).im * testX (cuspLogCutoff width height) ((A • z).re, (A • z).im)) ^ 2 +
      ((A • z).im * testY (cuspLogCutoff width height) ((A • z).re, (A • z).im)) ^ 2 := by
  let q := cuspLogCutoff width height
  let p : Plane := ((A • z).re, (A • z).im)
  let D := fderiv ℝ q p
  let L := Complex.ofRealCLM.comp D
  have hp : p ∈ upperPlane := (A • z).im_pos
  have hopen : IsOpen (upperPlane : Set Plane) := isOpen_lt continuous_const continuous_snd
  have hq : DifferentiableAt ℝ q p :=
    ((cuspLogCutoff_contDiffOn width height).contDiffAt (hopen.mem_nhds hp)).differentiableAt
      (by simp)
  have hqAt : HasFDerivAt q D (moebiusPlane A (z.re, z.im)) := by
    rw [moebiusPlane_actual]
    exact hq.hasFDerivAt
  have hA := (hasFDerivAt_moebiusPlane A z).differentiableAt.hasFDerivAt
  have hdiff : fderiv ℝ (framedCuspLogCutoff A width height) (z.re, z.im) =
      D.comp (fderiv ℝ (moebiusPlane A) (z.re, z.im)) :=
    (hqAt.comp (z.re, z.im) hA).fderiv
  have he := actual_moebius_cotangent_energy A L z
  simp only [L, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at he
  unfold testX testY
  rw [hdiff]
  simpa only [ContinuousLinearMap.comp_apply, mul_pow, ← mul_add, p, D, q] using he

/-- One width works in every actual deck-translated cusp frame. -/
theorem exists_framedCuspLogCutoff_width :
    ∃ width : ℝ, 0 < width ∧ ∀ (A : SL(2, ℝ)) (height : ℝ) (z : ℍ),
      (z.im * testX (framedCuspLogCutoff A width height) (z.re, z.im)) ^ 2 +
        (z.im * testY (framedCuspLogCutoff A width height) (z.re, z.im)) ^ 2 ≤ 1 := by
  obtain ⟨w, hw, hb⟩ := exists_cuspLogCutoff_width
  refine ⟨w, hw, fun A height z => ?_⟩
  rw [framedCuspLogCutoff_energy]
  obtain ⟨hx, hy⟩ := hb height ((A • z).re, (A • z).im) (A • z).im_pos
  rw [hx, mul_zero, zero_pow (by norm_num), zero_add]
  nlinarith only [(abs_le.mp hy).1, (abs_le.mp hy).2,
    mul_nonneg (sub_nonneg.mpr (abs_le.mp hy).2) (by linarith [(abs_le.mp hy).1] :
      0 ≤ 1 + (A • z).im * testY (cuspLogCutoff w height) ((A • z).re, (A • z).im))]

end WP.Spectral.RelativeGeodesic
