import Papers.WP.Proof.HigherOrder.V5GaussianActualExponentialBounds
import Papers.WP.Proof.Volumes.CompactRawMorseMatching
import Papers.WP.Proof.Volumes.PhysicalPhaseCorrection

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- Physical fixed-order germs are the actual source S/Bc/Yc/L and the SAME
Gaussian inverse. This is an ordinary identification, with no error estimate
or coefficient equality taken as an input. -/
lemma gaussian_actual_physical_germs (P : PsiTheory) (p : ℕ)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Cfe Bfe ν : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hgeo : GaussianGeometricControl D)
    (Y : ℝ) (hY : Y ∈ Ico (densityY ν) y₀) (hY0 : 0 < Y) :
    ∃ (B β : ℂ → ℂ) (Γ : ℕ → ℂ → ℂ),
      AnalyticAt ℂ S (XR Y:ℂ) ∧ AnalyticAt ℂ B (XR Y:ℂ) ∧
      ((fun t : ℝ => S (t:ℂ))=ᶠ[𝓝 (XR Y)] (fun t : ℝ => (extractionS t:ℂ))) ∧
      ((fun t : ℝ => B (t:ℂ))=ᶠ[𝓝 (XR Y)] (fun t : ℝ => (Real.log (extractionB p t):ℂ))) ∧
      0 < euler Psi (XR Y) ∧ AnalyticAt ℂ β 0 ∧ β 0=0 ∧
      (extractionStationaryPhase S (XR Y)=ᶠ[𝓝 0] (fun u : ℂ => u^2*(β u-(1/2:ℂ)))) ∧
      (∀ s, AnalyticAt ℂ (Γ s) (XR Y:ℂ) ∧
        (fun t : ℝ => Γ s (t:ℂ))=ᶠ[𝓝 (XR Y)]
          (fun t : ℝ => (markedCoefficient P p s (inverseY t):ℂ))) ∧
      AnalyticAt ℂ (fun u => D.morseInverse (Y,u)) 0 ∧
      AnalyticAt ℂ (fun u => gaussianNormalizingW D.phase (Y,u)) 0 ∧
      D.morseInverse (Y,0)=0 ∧
      (∀ᶠ u : ℂ in 𝓝 0, D.morseInverse (Y,gaussianNormalizingW D.phase (Y,u))=u ∧
        extractionStationaryPhase S (XR Y) (D.morseInverse (Y,u))= -u^2/2) ∧
      (∀ u : ℂ, ‖u‖ < D.radius →
        ‖gaussianNormalizingW D.phase (Y,u)-u‖ ≤ (2/D.radius)*‖u‖^2) ∧
      ∀ s, (fun w => gaussianTransformedAmplitude L D s (Y,w))=ᶠ[𝓝 0]
        extractionMorseGermAmplitude B Γ (XR Y) (fun w => D.morseInverse (Y,w)) s := by
  rcases hsource with ⟨_hU,_hconn,_hball,hUphys,hSa,hBa,hYa,_hS0,_hSd,_hB0,_hY0,hInv,hphys⟩
  have hYD : (Y:ℂ) ∈ D.domain := D.covers_segment Y ⟨hY.1,hY.2.le⟩
  have hx : XR Y ∈ Ioo (0:ℝ) xCritical := by
    refine ⟨?_,XR_strictMonoOn hY.2.le (by simp) hY.2⟩
    simpa only [XR_zero] using XR_strictMonoOn y₀_pos.le hY.2.le hY0
  have hxU : (XR Y:ℂ) ∈ U := hUphys _ ⟨hx.1.le,hx.2⟩
  have hSr : (fun t : ℝ => S (t:ℂ))=ᶠ[𝓝 (XR Y)] (fun t : ℝ => (extractionS t:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hphys t ⟨ht.1.le,ht.2⟩).1
  let B : ℂ → ℂ := fun z => Complex.log (Bc z)
  let Γ : ℕ → ℂ → ℂ := fun s z => L s (Yc z)
  have hBcx : Bc (XR Y:ℂ)=(extractionB p (XR Y):ℂ) := (hphys _ ⟨hx.1.le,hx.2⟩).2.1
  have hBcn : Bc (XR Y:ℂ) ≠ 0 := (hInv _ hxU).2.2
  have hBlog : AnalyticAt ℂ B (XR Y:ℂ) := (hBa _ hxU).clog (by
    rw [hBcx]; exact Or.inl (extractionB_pos_interior p (XR Y) ⟨hx.1.le,hx.2⟩))
  have hBr : (fun t : ℝ => B (t:ℂ))=ᶠ[𝓝 (XR Y)] (fun t : ℝ => (Real.log (extractionB p t):ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    dsimp [B]
    rw [(hphys _ ⟨ht.1.le,ht.2⟩).2.1,←Complex.ofReal_log (extractionB_pos_interior p t ⟨ht.1.le,ht.2⟩).le]
  have hΓ : ∀ s, AnalyticAt ℂ (Γ s) (XR Y:ℂ) ∧
      (fun t : ℝ => Γ s (t:ℂ))=ᶠ[𝓝 (XR Y)]
        (fun t : ℝ => (markedCoefficient P p s (inverseY t):ℂ)) := by
    intro s
    refine ⟨(hfamily.2.2.2.2.1 s _ (hInv _ hxU).1).comp (hYa _ hxU),?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    dsimp [Γ]
    rw [(hphys _ ⟨ht.1.le,ht.2⟩).2.2]
    have hty := (inverseY_branch t ⟨ht.1.le,ht.2⟩).1
    exact hfamily.2.2.2.2.2.2.1 s _ ⟨hty.1,hty.2.le⟩
  obtain ⟨hmean,β,hvar,hβ,hβ0,hfac⟩ := physical_phase_correction_of_trace S (XR Y) hx (hSa _ hxU) hSr
  have hphase : (fun u : ℂ => D.phase (Y,u))=ᶠ[𝓝 0] extractionStationaryPhase S (XR Y) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < 4*D.radius from mul_pos (by norm_num) D.radius_pos)] with u hu
    have hun : ‖u‖ < 4*D.radius := by simpa only [Metric.mem_ball,dist_zero_right] using hu
    have he := (D.interior_trace Y hY).2.2.2 u hun
    rw [he.2.2.1]
    dsimp [extractionStationaryPhase,centeredExponentialSlice]
    rw [hmean,(D.interior_trace Y hY).1,(D.interior_trace Y hY).2.1,div_eq_mul_inv]
    congr 1
    · congr 2
      ring
    · ring
  have hsrc (s : ℕ) : (fun u : ℂ => gaussianPremorseAmplitude L D s (Y,u))=ᶠ[𝓝 0]
      extractionPremorseGermAmplitude B Γ (XR Y) s := by
    let arg : ℂ → ℂ := fun u => (XR Y:ℂ)*Complex.exp ((Complex.I/(Real.sqrt (euler Psi (XR Y)):ℂ))*u)
    have harg : AnalyticAt ℂ arg 0 := by fun_prop
    have harg0 : arg 0=(XR Y:ℂ) := by simp [arg]
    have htarg : Tendsto arg (𝓝 0) (𝓝 (XR Y:ℂ)) := by simpa only [harg0] using harg.continuousAt.tendsto
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < 4*D.radius from mul_pos (by norm_num) D.radius_pos),
      htarg.eventually ((hBa _ hxU).continuousAt.eventually_ne hBcn)] with u hu hne
    have hun : ‖u‖ < 4*D.radius := by simpa only [Metric.mem_ball,dist_zero_right] using hu
    have he := (D.interior_trace Y hY).2.2.2 u hun
    have hearg : (XR Y:ℂ)*Complex.exp (Complex.I*u*D.invSqrtVariance Y)=arg u := by
      rw [(D.interior_trace Y hY).1]
      dsimp [arg]
      congr 2
      ring
    dsimp only [gaussianPremorseAmplitude,extractionPremorseGermAmplitude,B,Γ]
    rw [he.2.2.2,he.2.1,hearg,Complex.exp_sub,Complex.exp_log hne,Complex.exp_log hBcn]
  have h0 : (0:ℂ) ∈ Metric.ball 0 (4*D.radius) := Metric.mem_ball_self (mul_pos (by norm_num) D.radius_pos)
  have hUi : AnalyticAt ℂ (fun w => D.morseInverse (Y,w)) 0 := (D.inverse_analytic (Y,0) ⟨hYD,h0⟩).curry_right
  have hWa : AnalyticAt ℂ (fun w => gaussianNormalizingW D.phase (Y,w)) 0 := (D.normalizer_analytic (Y,0) ⟨hYD,h0⟩).curry_right
  have hU0 : D.morseInverse (Y,0)=0 := (D.axis_normalization _ hYD).2.2.2.2.2.2.1
  have htU : Tendsto (fun w : ℂ => D.morseInverse (Y,w)) (𝓝 0) (𝓝 0) := by
    simpa only [hU0] using hUi.continuousAt.tendsto
  refine ⟨B,β,Γ,hSa _ hxU,hBlog,hSr,hBr,hvar,hβ,hβ0,hfac,hΓ,hUi,hWa,hU0,?_,?_,?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < 2*D.radius from mul_pos (by norm_num) D.radius_pos),htU.eventually hphase] with u hu hph
    have hun : ‖u‖ < 2*D.radius := by simpa only [Metric.mem_ball,dist_zero_right] using hu
    have he := D.inverse_equations Y hYD u hun
    exact ⟨he.2.2.2.1,hph.symm.trans he.2.2.2.2⟩
  · intro u hu
    exact gaussian_normalizer_quadratic_displacement p Ω U S Bc Yc ν D hgeo Y hYD u hu.le
  · intro s
    filter_upwards [htU.eventually (hsrc s)] with w hw
    dsimp only [gaussianTransformedAmplitude,extractionMorseGermAmplitude]
    rw [hw]

end WP.HigherOrder.V5
