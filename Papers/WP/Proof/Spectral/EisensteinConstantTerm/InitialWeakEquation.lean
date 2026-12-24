import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialUniform
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.HeightEigenEquation
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.LocalEuclideanGreen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual initial series satisfies the compact-test eigenfunction
equation. Compact support permits summation before any spectral continuation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

local notation "H" => UpperHalfPlane.upperHalfPlaneSet

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

omit [IsCancelSMul Γ ℍ] in
/-- Exchange the original left coset series with any continuous compactly
supported test in the actual upper-half-plane chart. -/
theorem initial_eisenstein_compact_test_hasSum_of_initial (hE : InitialEisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re)
    (ψ : ℂ → ℂ) (hψ : Continuous ψ) (hψK : HasCompactSupport ψ) (hψH : tsupport ψ ⊆ H) :
    HasSum (fun q : CuspCosets Γ C j => ∫ z, upstairsInitialEisensteinSummand Γ C j s q z * ψ z)
      (∫ z, ActualPDE.zeroExtendedLift Γ (E j s) z * ψ z) := by
  let K := tsupport ψ
  let g (z : K) : ℍ := ⟨z.val,hψH z.property⟩
  have hK : IsCompact K := hψK
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hg : Continuous g := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr continuous_subtype_val
  obtain ⟨R,hR⟩ := (isCompact_range hg).isBounded.subset_closedBall UpperHalfPlane.I
  let B := fun q : CuspCosets Γ C j =>
    Real.exp (R*s.re) * ‖initialEisensteinTerm Γ C j s UpperHalfPlane.I q‖
  have hu : Summable B := ((hE j s hs UpperHalfPlane.I).1.norm).mul_left _
  have hψInt : Integrable ψ := hψ.integrable_of_hasCompactSupport hψK
  let F := fun (q : CuspCosets Γ C j) z => upstairsInitialEisensteinSummand Γ C j s q z * ψ z
  have hInt (q : CuspCosets Γ C j) : Integrable (F q) :=
    integrable_mul_compact_in_chart (upstairs_initial_eisenstein_summand_smooth Γ C j s q).continuousOn
      hψ hψK hψH
  have hNorm (q : CuspCosets Γ C j) (z : ℂ) : ‖F q z‖ ≤ B q * ‖ψ z‖ := by
    by_cases hz : z ∈ K
    · let w := g ⟨z,hz⟩
      have hw : (w : ℂ) = z := rfl
      have hD := (Metric.mem_closedBall.mp (hR (mem_range_self (⟨z,hz⟩ : K))))
      have hB := initialEisensteinTerm_dist_le Γ C j s (by linarith) q w UpperHalfPlane.I R hD
      change ‖upstairsInitialEisensteinSummand Γ C j s q z * ψ z‖ ≤ _
      rw [←hw,upstairs_initial_eisenstein_summand_apply Γ C j s q,norm_mul]
      exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
    · have hzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [F,hzero]
  have hSumNorm : Summable (fun q : CuspCosets Γ C j => ∫ z, ‖F q z‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun q => ?_) (hu.mul_right (∫ z, ‖ψ z‖))
    calc
      (∫ z, ‖F q z‖) ≤ ∫ z, B q * ‖ψ z‖ :=
        integral_mono_ae (hInt q).norm (hψInt.norm.const_mul _) (ae_of_all _ (hNorm q))
      _ = _ := integral_const_mul ..
  have hEq (z : ℂ) : (∑' q, F q z) = ActualPDE.zeroExtendedLift Γ (E j s) z * ψ z := by
    by_cases hz : z ∈ K
    · let w := g ⟨z,hz⟩
      have hw : (w : ℂ) = z := rfl
      have hEqw := (hE j s hs w).2
      change (∑' q, upstairsInitialEisensteinSummand Γ C j s q z * ψ z) = _
      rw [←hw]
      simp only [upstairs_initial_eisenstein_summand_apply]
      rw [(hE j s hs w).1.tsum_mul_right,←hEqw,ActualPDE.zeroExtendedLift]
      simp only [dite_eq_left (show 0 < (w : ℂ).im from w.im_pos)]
    · have hzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [F,hzero]
  have hIntegral := hasSum_integral_of_summable_integral_norm hInt hSumNorm
  simpa only [F,hEq] using hIntegral

omit [IsCancelSMul Γ ℍ] in
theorem initial_eisenstein_compact_test_hasSum (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re)
    (ψ : ℂ → ℂ) (hψ : Continuous ψ) (hψK : HasCompactSupport ψ) (hψH : tsupport ψ ⊆ H) :
    HasSum (fun q : CuspCosets Γ C j => ∫ z, upstairsInitialEisensteinSummand Γ C j s q z * ψ z)
      (∫ z, ActualPDE.zeroExtendedLift Γ (E j s) z * ψ z) :=
  initial_eisenstein_compact_test_hasSum_of_initial Γ C E hE.1 j s hs ψ hψ hψK hψH

private theorem tsupport_neg_laplacian_subset (φ : ℂ → ℂ) :
    tsupport (fun z => -Laplacian.laplacian φ z) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro z hz
  by_contra! hn
  have hZero : φ =ᶠ[𝓝 z] (fun _ : ℂ => 0) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have ze : Laplacian.laplacian φ z = 0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds hZero).self_of_nhds]
    simp
  exact hz (by simp [ze])

def weightedCuspTest (φ : ℂ → ℂ) (z : ℂ) : ℂ := φ z * ((z.im^2 : ℝ) : ℂ)⁻¹

private theorem weightedCuspTest_tsupport (φ : ℂ → ℂ) :
    tsupport (weightedCuspTest φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro z hz
  by_contra! hn
  exact hz (by simp [weightedCuspTest,image_eq_zero_of_notMem_tsupport hn])

private theorem weightedCuspTest_continuous {φ : ℂ → ℂ} (hφ : Continuous φ) (hS : tsupport φ ⊆ H) :
    Continuous (weightedCuspTest φ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport φ
  · have hIm : 0 < z.im := hS hz
    exact hφ.continuousAt.mul ((Complex.continuous_ofReal.comp (Complex.continuous_im.pow 2)).continuousAt.inv₀
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hIm.ne')))
  · have hZero : weightedCuspTest φ =ᶠ[𝓝 z] (fun _ : ℂ => 0) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
      simp [weightedCuspTest,image_eq_zero_of_notMem_tsupport hw]
    exact continuousAt_const.congr hZero.symm

/-- The original Eisenstein family satisfies the positive Laplace
eigenvalue equation against every genuine compact chart test on Re(s)>1. -/
theorem original_initial_eisenstein_weak_equation_of_initial (hE : InitialEisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hK : HasCompactSupport φ)
    (hS : tsupport φ ⊆ H) :
    (∫ z, ActualPDE.zeroExtendedLift Γ (E j s) z * (-Laplacian.laplacian φ z)) =
      s*(1-s)*(∫ z, ActualPDE.zeroExtendedLift Γ (E j s) z * weightedCuspTest φ z) := by
  let eigenvalue := s*(1-s)
  let U := fun q : CuspCosets Γ C j => upstairsInitialEisensteinSummand Γ C j s q
  let T := fun z => -Laplacian.laplacian φ z
  let W := weightedCuspTest φ
  have hTS := tsupport_neg_laplacian_subset φ
  have hT : Continuous T := (ActualOperator.continuous_euclidean_laplacian_of_smooth hφ).neg
  have hTC : HasCompactSupport T := hK.of_isClosed_subset (isClosed_tsupport T) hTS
  have hWS := weightedCuspTest_tsupport φ
  have hW : Continuous W := weightedCuspTest_continuous hφ.continuous hS
  have hWC : HasCompactSupport W := hK.of_isClosed_subset (isClosed_tsupport W) hWS
  have hL := initial_eisenstein_compact_test_hasSum_of_initial Γ C E hE j s hs T hT hTC (hTS.trans hS)
  have hR := initial_eisenstein_compact_test_hasSum_of_initial Γ C E hE j s hs W hW hWC (hWS.trans hS)
  change (∫ z, ActualPDE.zeroExtendedLift Γ (E j s) z * T z) = eigenvalue *
    ∫ z, ActualPDE.zeroExtendedLift Γ (E j s) z * W z
  rw [←hL.tsum_eq,←hR.tsum_eq,←hR.summable.tsum_mul_left]
  congr 1
  funext q
  calc
    _ = ∫ z, (-Laplacian.laplacian (U q) z) * φ z :=
      local_euclidean_green_symmetry UpperHalfPlane.isOpen_upperHalfPlaneSet (U q) φ
        ((upstairs_initial_eisenstein_summand_smooth Γ C j s q).of_le (by simp)) hφ hK hS
    _ = ∫ z, eigenvalue * (U q z * W z) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        by_cases hz : z ∈ tsupport φ
        · let w : ℍ := ⟨z,hS hz⟩
          have h := upstairs_initial_eisenstein_summand_equation Γ C j s hs q w
          rw [←upstairs_initial_eisenstein_summand_apply Γ C j s q w] at h
          simp only [Complex.real_smul,Complex.ofReal_neg,neg_mul] at h
          change -((((z.im^2 : ℝ) : ℂ)) * Laplacian.laplacian (U q) z) = eigenvalue * U q z at h
          have hZ : ((z.im^2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hS hz).ne')
          change _ = eigenvalue * (U q z * (φ z * (((z.im^2 : ℝ) : ℂ))⁻¹))
          field_simp [hZ]
          linear_combination φ z * h
        · have hZero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
          simp [W,weightedCuspTest,hZero]
    _ = _ := integral_const_mul ..

theorem original_initial_eisenstein_weak_equation (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hK : HasCompactSupport φ)
    (hS : tsupport φ ⊆ H) :
    (∫ z, ActualPDE.zeroExtendedLift Γ (E j s) z * (-Laplacian.laplacian φ z)) =
      s*(1-s)*(∫ z, ActualPDE.zeroExtendedLift Γ (E j s) z * weightedCuspTest φ z) :=
  original_initial_eisenstein_weak_equation_of_initial Γ C E hE.1 j s hs φ hφ hK hS

#print axioms initial_eisenstein_compact_test_hasSum
#print axioms original_initial_eisenstein_weak_equation

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
