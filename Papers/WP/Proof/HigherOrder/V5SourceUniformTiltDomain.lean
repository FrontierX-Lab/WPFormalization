import Papers.WP.Proof.HigherOrder.V5CriticalSourceDomain
import Papers.WP.Proof.Analysis.CompactAxisNeighborhood
import Papers.WP.Proof.Volumes.CriticalModelGrowth
import Papers.WP.Proof.Statements.V5.HigherOrder.NumericalStatements

set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma compact_source_raw_tilt_domain (U : Set ℂ) (hU : IsOpen U)
    (hcover : ∀ x ∈ Ico (0:ℝ) xCritical, (x:ℂ) ∈ U)
    (b : ℝ) (_hb : 0 ≤ b) (hbc : b < xCritical) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc (0:ℝ) b, ∀ s : ℂ, ‖s‖ < r → (x:ℂ)*Complex.exp s ∈ U := by
  let K : Set ℂ := Complex.ofReal '' Icc (0:ℝ) b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  let Pred : ℂ × ℂ → Prop := fun z => z.1*Complex.exp z.2 ∈ U
  have hlocal : ∀ x ∈ K, ∀ᶠ z : ℂ × ℂ in 𝓝 (x,0), Pred z := by
    rintro x ⟨t,ht,rfl⟩
    have hc : ContinuousAt (fun z : ℂ × ℂ => z.1*Complex.exp z.2) ((t:ℂ),0) := by fun_prop
    have hct : Tendsto (fun z : ℂ × ℂ => z.1*Complex.exp z.2) (𝓝 ((t:ℂ),0)) (𝓝 (t:ℂ)) := by
      simpa only [Complex.exp_zero,mul_one] using hc.tendsto
    exact hct.eventually (hU.mem_nhds (hcover t ⟨ht.1,ht.2.trans_lt hbc⟩))
  obtain ⟨V,_hV,hKV,r,hr,hprop⟩ := compact_axis_uniform_neighborhood K hK Pred hlocal
  exact ⟨r,hr,fun x hx s hs => hprop (x:ℂ) (hKV ⟨x,hx,rfl⟩) s hs⟩

/-- The actual kernel source has a uniform standardized tilt domain over the
whole physical interval. Critical width comes from proved kernel units; the
remaining compact interval uses ordinary open-domain compactness. -/
lemma kernel_source_uniform_tilt_domain (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (d : CriticalGaussianCoordinateData) (Ωk Ωf : Set ℂ) (R Q Ah : ℂ → ℂ)
    (hΩk : IsOpen Ωk) (hΩf : IsOpen Ωf)
    (hk : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωk) (hf : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωf)
    (hR : AnalyticOnNhd ℂ R Ωk) (hQ : AnalyticOnNhd ℂ Q Ωk) (hAh : AnalyticOnNhd ℂ Ah Ωk)
    (hRr : ∀ Y ∈ Ico (0:ℝ) y₀, R Y = (r Y:ℂ))
    (hQr : ∀ Y ∈ Icc (0:ℝ) y₀, Q Y = (Theta Y:ℂ))
    (hAr : ∀ Y ∈ Icc (0:ℝ) y₀, Ah Y = (A Y:ℂ))
    (hR0 : R y₀ = 0) (hRd : deriv R y₀ = -3) :
    ∃ (U : Set ℂ) (c : ℝ), U = connectedComponentIn (kernelSourceDomain P Ωk Ωf R Q Ah) 0 ∧
      OrdinaryMarkedSourceGerms p Ωf U (kernelSourcePhase P R Ah) (kernelSourceAmplitude P p R Q Ah)
        (PositiveConvolution.planarInverse P) ∧ 0 < c ∧
      ∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
        let M := min h (h*Psi x)
        let σ := Real.sqrt (h*euler Psi x)
        ∀ w : ℂ, ‖w‖ ≤ c*Real.sqrt M →
          (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧ x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical := by
  obtain ⟨U,hUeq,hOrd⟩ := kernel_source_ordinary_germs P p Ωk Ωf R Q Ah hΩk hΩf hk hf hR hQ hAh hRr
    (fun Y hY => hQr Y ⟨hY.1,hY.2.le⟩) (fun Y hY => hAr Y ⟨hY.1,hY.2.le⟩)
  obtain ⟨Rc,hRc,hRcy,hcritical⟩ := critical_tilts_in_kernel_source_component P d Ωk Ωf R Q Ah hΩk hΩf
    hk hf hR hQ hAh hRr hQr hAr hR0 hRd
  obtain ⟨Rn,hRn,_hL,_hq,_hUm,_haxis,_hfold,hphysical⟩ := d.common_neighborhood
  let ρc : ℝ := min Rc Rn
  have hρc : 0 < ρc := lt_min hRc hRn
  have hρcC : ρc ≤ Rc := min_le_left _ _
  have hρcN : ρc ≤ Rn := min_le_right _ _
  have hρcy : ρc < y₀ := hρcC.trans_lt hRcy
  let Yb : ℝ := y₀-ρc/2
  have hYb : Yb ∈ Ico (0:ℝ) y₀ := ⟨by dsimp only [Yb];linarith,by dsimp only [Yb];linarith⟩
  let b : ℝ := XR Yb
  have hb : 0 ≤ b := XR_nonneg_interior Yb hYb
  have hbc : b < xCritical := XR_strictMonoOn hYb.2.le (by simp) hYb.2
  obtain ⟨rraw,hrraw,hraw⟩ := compact_source_raw_tilt_domain U hOrd.1 hOrd.2.2.2.1 b hb hbc
  obtain ⟨c0,cN,CN,hc0,hcN,_hCN,hNR⟩ := WP.V5.Task2.HigherOrder.normalized_radius p hp
  let c : ℝ := min (cN/2) (min (ρc/2) (rraw*cN/(2*c0)))
  have hc : 0 < c := lt_min (half_pos hcN) (lt_min (half_pos hρc) (by positivity))
  have hccN : c ≤ cN/2 := min_le_left _ _
  have hccrit : c < ρc := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρc)
  have hccap : c ≤ rraw*cN/(2*c0) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U,c,hUeq,hOrd,hc,?_⟩
  intro h hh x hx
  dsimp only
  let M : ℝ := min h (h*Psi x)
  let σ : ℝ := Real.sqrt (h*euler Psi x)
  have hhp : 0 < h := zero_lt_one.trans_le hh
  have hv : 0 < euler Psi x := mul_pos hx.1 (Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hhp hv)
  intro w hw
  have hmem : (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U := by
    by_cases hxb : x ≤ b
    · obtain ⟨φ,ψ,_hφ,_hψ,_htr,_hbound,hscales⟩ := (hNR x hx).1
      let ρ : ℝ := c0*min 1 (1-x/xCritical)
      have hscale : cN*Real.sqrt M ≤ σ*ρ := (hscales h hh).1
      have hρ0 : ρ ≤ c0 := by
        simpa only [ρ,mul_one] using mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (1-x/xCritical)) hc0.le
      have hs : c*Real.sqrt M ≤ ((c/cN)*ρ)*σ := by
        have he := mul_le_mul_of_nonneg_left hscale (div_nonneg hc.le hcN.le)
        convert! he using 1 <;> field_simp
      have hnorm : ‖w/(σ:ℂ)‖ ≤ (c/cN)*ρ := by
        rw [norm_div,Complex.norm_of_nonneg hσ.le]
        exact (div_le_iff₀ hσ).mpr (hw.trans hs)
      have hcap : (c/cN)*c0 ≤ rraw/2 := by
        have he := (le_div_iff₀ (by positivity : (0:ℝ)<2*c0)).mp hccap
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hcN).mpr
        nlinarith
      have hrawnorm : ‖w/(σ:ℂ)‖ < rraw :=
        (hnorm.trans ((mul_le_mul_of_nonneg_left hρ0 (div_nonneg hc.le hcN.le)).trans hcap)).trans_lt (half_lt_self hrraw)
      exact hraw x ⟨hx.1.le,hxb⟩ _ hrawnorm
    · have hy := inverseY_branch x ⟨hx.1.le,hx.2⟩
      have hYgt : Yb < inverseY x := by
        by_contra hn
        have he := XR_strictMonoOn.monotoneOn (show inverseY x ∈ Iic y₀ from hy.1.2.le)
          (show Yb ∈ Iic y₀ from hYb.2.le) (le_of_not_gt hn)
        rw [hy.2] at he
        exact hxb he
      let δ : ℝ := y₀-inverseY x
      have hδ : δ ∈ Ioo (0:ℝ) ρc := ⟨by dsimp only [δ];linarith [hy.1.2],by dsimp only [δ,Yb] at *;linarith⟩
      have hxδ : XR (y₀-δ) = x := by
        have he : y₀-δ = inverseY x := by dsimp only [δ];ring
        rw [he,hy.2]
      have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.mpr hhp
      let u : ℂ := -Complex.I*w/(Real.sqrt h:ℂ)
      have hu : ‖u‖ < ρc := by
        rw [show u = -Complex.I*w/(Real.sqrt h:ℂ) from rfl,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,
          Complex.norm_of_nonneg hsqrt.le]
        apply (div_lt_iff₀ hsqrt).mpr
        have he := hw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left h (h*Psi x))) hc.le)
        exact he.trans_lt (mul_lt_mul_of_pos_right hccrit hsqrt)
      have ht := hcritical δ ⟨hδ.1,hδ.2.trans_le hρcC⟩ u (hu.trans_le hρcC)
      have hnormal := (hphysical δ ⟨hδ.1,hδ.2.trans_le hρcN⟩).1
      rw [d.tiltPoint_standardized δ h hhp.le hnormal w,hxδ,←hUeq] at ht
      exact ht
  refine ⟨hmem,mul_pos hx.1 (Real.exp_pos _),?_⟩
  have hn := hOrd.2.2.1 hmem
  have he : ‖(x:ℂ)*Complex.exp (w/(σ:ℂ))‖ = x*Real.exp (w.re/σ) := by
    rw [norm_mul,Complex.norm_of_nonneg hx.1.le,Complex.norm_exp,Complex.div_ofReal_re]
  simpa only [Metric.mem_ball,dist_zero_right,he] using hn

end WP.HigherOrder.V5
