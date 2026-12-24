import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.PhysicalDeficitTests
import Papers.WP.Proof.Spectral.Hecke.Scalar.PhysicalMomentCutoffIntegral

/-! A fixed signed physical test is evaluated with one error uniformly
over thresholds, by a difference of nonnegative tests on the same graph. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualMeanCorrection

open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource DetectorProof
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.HeckeScalarProof
open WP.V5.Spectral.HeckeProfileProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open Real Filter MeasureTheory Set Asymptotics
open scoped _root_.Topology

def physicalTraceEnvelope (x : ℝ) : ℝ := smoothTransition (4*x-1)/2

theorem physicalTraceEnvelope_zero (x : ℝ) (hx : x ≤ 1/4) : physicalTraceEnvelope x = 0 := by
  rw [physicalTraceEnvelope,smoothTransition.zero_of_nonpos (by linarith only [hx]),zero_div]

theorem physicalTraceEnvelope_one_half (x : ℝ) (hx : 1/2 ≤ x) : physicalTraceEnvelope x = 1/2 := by
  rw [physicalTraceEnvelope,smoothTransition.one_of_one_le (by linarith only [hx])]

theorem physicalTraceEnvelope_bounds (x : ℝ) : 0 ≤ physicalTraceEnvelope x ∧ physicalTraceEnvelope x ≤ 1 := by
  unfold physicalTraceEnvelope
  exact ⟨by positivity [smoothTransition.nonneg (4*x-1)],by linarith [smoothTransition.le_one (4*x-1)]⟩

theorem integrable_edge_physical_test (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (a : ℝ) (ha : 0 < a) (hZero : ∀ x, x ≤ a → ψ x = 0)
    (t : ℝ) (ht : 0 < t) : IntegrableOn (fun y => ψ (edgeProfile y/t)) (Ioi (0:ℝ)) := by
  obtain ⟨C,hC,hU⟩ := actual_edge_profile_majorant
  let q := C/(a*t)
  let f (y : ℝ) := ψ (edgeProfile y/t)
  have hF : ContinuousOn f (Icc 0 q) := hψ.comp_continuousOn ((edgeProfile_continuousOn.mono Icc_subset_Ici_self).div_const t)
  have hFI : IntegrableOn f (Icc 0 q) volume := hF.integrableOn_Icc
  have hG : Integrable ((Icc 0 q).indicator f) volume := (integrable_indicator_iff measurableSet_Icc).mpr hFI
  apply hG.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  by_cases hyq : y ≤ q
  · exact indicator_of_mem (show y ∈ Icc 0 q from ⟨(mem_Ioi.mp hy).le,hyq⟩) _
  · rw [indicator_of_notMem (show y ∉ Icc 0 q from fun h => hyq h.2)]
    symm
    apply hZero
    have hy₀ := (mem_Ioi.mp hy).le
    have hDen : 0 < 1+y := by linarith only [hy₀]
    apply (div_le_iff₀ ht).mpr
    refine (hU y hy₀).trans ((div_le_iff₀ hDen).mpr ?_)
    have h := (div_lt_iff₀ (mul_pos ha ht)).mp (lt_of_not_ge hyq)
    nlinarith only [h,mul_pos ha ht]

/-- The same actual unweighted trace expansion holds for a fixed signed test
supported in the original compact transition interval. -/
theorem actual_source_signed_fixed_physical_trace_mean {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => log (1/cuspScale g (n g))) =o[atTop] (fun g => log (g:ℝ)))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤:ℕ∞) φ)
    (hZero : ∀ x, x < 1/2 ∨ 1 < x → φ x = 0) (L : ℝ) (hL : 0 < L)
    (hB : ∀ x, |φ x| ≤ L) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ g in atTop,
      ∀ t ∈ Icc ((cuspScale g (n g))^2) (1:ℝ),
        let μ := wpProbability G g (n g)
        let Et (X : G.Moduli g (n g) (fun _=>0)) := physicalSpectralStatistic S X (fun d => φ (d/t))
        let Ft (X : G.Moduli g (n g) (fun _=>0)) :=
          physicalSpectralStatistic S X (fun d => physicalTraceEnvelope (d/t))
        Integrable Ft μ ∧ Integrable Et μ ∧
        |(∫ X,Et X ∂μ)-((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*
          (∫ y in Ioi (0:ℝ), φ (edgeProfile y/t))| ≤ C*(g:ℝ)^(-ρ) := by
  let ψ := physicalTraceEnvelope
  let ξ (x : ℝ) := ψ x+φ x/(2*L)
  have hψs : ContDiff ℝ (⊤:ℕ∞) ψ :=
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _
  have hξs : ContDiff ℝ (⊤:ℕ∞) ξ := hψs.add (hφ.div_const _)
  have hψB := physicalTraceEnvelope_bounds
  have hξB (x : ℝ) : 0 ≤ ξ x ∧ ξ x ≤ 1 := by
    by_cases hx : x ∈ Icc (1/2:ℝ) 1
    · have hl := (div_le_iff₀ (show 0 < 2*L by positivity)).mpr (show φ x ≤ (1/2)*(2*L) by
        nlinarith only [(abs_le.mp (hB x)).2])
      have hr := (le_div_iff₀ (show 0 < 2*L by positivity)).mpr (show (-1/2)*(2*L) ≤ φ x by
        nlinarith only [(abs_le.mp (hB x)).1])
      dsimp only [ξ,ψ]
      rw [physicalTraceEnvelope_one_half x hx.1]
      constructor <;> linarith only [hl,hr]
    · have h : x < 1/2 ∨ 1 < x := by
        by_cases hl : (1/2:ℝ) ≤ x
        · exact Or.inr (lt_of_not_ge (fun hr => hx ⟨hl,hr⟩))
        · exact Or.inl (lt_of_not_ge hl)
      simpa only [ξ,hZero x h,zero_div,add_zero] using hψB x
  have hξZ (x : ℝ) (hx : x ≤ 1/4) : ξ x = 0 := by
    simp only [ξ,ψ,physicalTraceEnvelope_zero x hx,hZero x (Or.inl (hx.trans_lt (by norm_num))),zero_div,add_zero]
  have hξT (x : ℝ) (hx : 2 ≤ x) : ξ x = 1/2 := by
    simp only [ξ,ψ,physicalTraceEnvelope_one_half x ((by norm_num : (1/2:ℝ) ≤ 2).trans hx),
      hZero x (Or.inr ((by norm_num : (1:ℝ) < 2).trans_le hx)),zero_div,add_zero]
  have hψZ := physicalTraceEnvelope_zero
  have hψT (x : ℝ) (hx : 2 ≤ x) := physicalTraceEnvelope_one_half x ((by norm_num : (1/2:ℝ) ≤ 2).trans hx)
  obtain ⟨ρψ,Cψ,hρψ,hCψ,hψG⟩ := actual_source_nonnegative_physical_test_mean_uniform G H A B W D S R b
    FS BG J PC n hc hPos hLog ψ hψs hψB (1/4) (by norm_num) hψZ 2 (1/2) hψT
  obtain ⟨ρξ,Cξ,hρξ,hCξ,hξG⟩ := actual_source_nonnegative_physical_test_mean_uniform G H A B W D S R b
    FS BG J PC n hc hPos hLog ξ hξs hξB (1/4) (by norm_num) hξZ 2 (1/2) hξT
  let ρ := min ρψ ρξ
  refine ⟨ρ,2*L*(Cψ+Cξ),lt_min hρψ hρξ,by positivity,?_⟩
  filter_upwards [hPos,hψG,hξG,eventually_ge_atTop (1:ℕ)] with g hcg hψG hξG hg t ht
  have ht₀ := (sq_pos_of_pos hcg).trans_le ht.1
  let μ := wpProbability G g (n g)
  let Xty := G.Moduli g (n g) (fun _=>0)
  let E (f : ℝ → ℝ) (X : Xty) := physicalSpectralStatistic S X (fun d => f (d/t))
  let B (f : ℝ → ℝ) := ∫ y in Ioi (0:ℝ), f (edgeProfile y/t)
  let α := ((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant
  have hΨ := hψG t ht
  have hΞ := hξG t ht
  have eψ (X : Xty) := physicalSpectralStatistic_eq_trace S X b ψ (hψZ 0 (by norm_num)) t ht₀
  have eξ (X : Xty) := physicalSpectralStatistic_eq_trace S X b ξ (hξZ 0 (by norm_num)) t ht₀
  have hψI : Integrable (E ψ) μ := hΨ.1.congr (Eventually.of_forall fun X => (eψ X).symm)
  have hξI : Integrable (E ξ) μ := hΞ.1.congr (Eventually.of_forall fun X => (eξ X).symm)
  have hψR : |(∫ X,E ψ X ∂μ)-α*B ψ| ≤ Cψ*(g:ℝ)^(-ρψ) := by
    simpa only [E,eψ,μ,α,B,expectedExceptionalStatistic] using hΨ.2
  have hξR : |(∫ X,E ξ X ∂μ)-α*B ξ| ≤ Cξ*(g:ℝ)^(-ρξ) := by
    simpa only [E,eξ,μ,α,B,expectedExceptionalStatistic] using hΞ.2
  have hLin (x : ℝ) : φ x = (2*L)*(ξ x-ψ x) := by
    dsimp only [ξ]
    field_simp [hL.ne']
    ring
  have hE (X : Xty) : E φ X = (2*L)*(E ξ X-E ψ X) := by
    let a := t/4
    have ha : 0 < a := by dsimp only [a]; positivity
    have hZeroAux (x : ℝ) (hx : x < a) : x/t ≤ 1/4 := (div_le_iff₀ ht₀).mpr (by dsimp only [a] at hx; linarith)
    dsimp only [E]
    rw [physicalSpectralStatistic_eq_finset S R X a ha _ (fun x hx =>
      hZero _ (Or.inl ((hZeroAux x hx).trans_lt (by norm_num)))),
      physicalSpectralStatistic_eq_finset S R X a ha _ (fun x hx => hξZ _ (hZeroAux x hx)),
      physicalSpectralStatistic_eq_finset S R X a ha _ (fun x hx => hψZ _ (hZeroAux x hx)),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => hLin _)
  have hBψ := integrable_edge_physical_test ψ hψs.continuous (1/4) (by norm_num) hψZ t ht₀
  have hBξ := integrable_edge_physical_test ξ hξs.continuous (1/4) (by norm_num) hξZ t ht₀
  have hBLin : B φ = (2*L)*(B ξ-B ψ) := by
    dsimp only [B]
    simp_rw [hLin]
    rw [integral_const_mul,integral_sub hBξ hBψ]
  refine ⟨hψI,((hξI.sub hψI).const_mul (2*L)).congr (Eventually.of_forall fun X => (hE X).symm),?_⟩
  change |(∫ X,E φ X ∂μ)-α*B φ| ≤ _
  simp_rw [hE]
  rw [integral_const_mul,integral_sub hξI hψI,hBLin]
  rw [show (2*L)*((∫ X,E ξ X ∂μ)-(∫ X,E ψ X ∂μ))-α*((2*L)*(B ξ-B ψ)) =
    (2*L)*(((∫ X,E ξ X ∂μ)-α*B ξ)-((∫ X,E ψ X ∂μ)-α*B ψ)) by ring,abs_mul,abs_of_pos (show 0<2*L by positivity)]
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hPowψ := rpow_le_rpow_of_exponent_le hg₁ (neg_le_neg (min_le_left ρψ ρξ))
  have hPowξ := rpow_le_rpow_of_exponent_le hg₁ (neg_le_neg (min_le_right ρψ ρξ))
  calc
    _ ≤ (2*L)*(|(∫ X,E ξ X ∂μ)-α*B ξ|+|(∫ X,E ψ X ∂μ)-α*B ψ|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ (2*L)*(Cξ*(g:ℝ)^(-ρ)+Cψ*(g:ℝ)^(-ρ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hξR.trans (mul_le_mul_of_nonneg_left hPowξ hCξ.le))
        (hψR.trans (mul_le_mul_of_nonneg_left hPowψ hCψ.le))) (by positivity)
    _ = _ := by ring

end WP.V5.Spectral.ActualMeanCorrection
