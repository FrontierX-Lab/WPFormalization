import Papers.WP.Proof.HigherOrder.V5SharpCoshStrip

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Complex
open Complex.HadamardThreeLines

/-- The original outer radius4, proved by the sharp cosh strip map rather
than substituted from the existing radius16 estimate. -/
lemma slit_disk_four_unit (f : ℂ → ℂ) (b B : ℝ) (hb : 0 < b) (hbB : b ≤ B)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 4))
    (hbound : ∀ z:ℂ,‖z‖ ≤ 4 → ‖f z‖ ≤ B)
    (hslit : ∀ s:ℝ,|s| ≤ 1 → ‖f (s:ℂ)‖ ≤ b)
    (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖f w‖ ≤ Real.sqrt (b*B) := by
  let φ : ℂ → ℂ := fun z=>Complex.cosh ((Real.log (4+Real.sqrt 15):ℝ)*z)
  let g : ℂ → ℂ := fun z=>f (φ z)
  have hφ : ∀ z:ℂ,AnalyticAt ℂ φ z := by intro z;dsimp only [φ];fun_prop
  have hg : ∀ z:ℂ,z ∈ verticalClosedStrip (0:ℝ) 1 → AnalyticAt ℂ g z := by
    intro z hz
    apply (hf (φ z) ?_).comp (f:=φ) (x:=z) (hφ z)
    simpa only [φ,Metric.mem_closedBall,dist_zero_right] using sharp_cosh_strip_bound z hz
  have hd : DiffContOnCl ℂ g (verticalStrip (0:ℝ) 1) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hclosed : IsClosed (verticalClosedStrip (0:ℝ) 1) := isClosed_Icc.preimage Complex.continuous_re
    have hsub : closure (verticalStrip (0:ℝ) 1) ⊆ verticalClosedStrip (0:ℝ) 1 :=
      closure_minimal (fun z hz=>⟨hz.1.le,hz.2.le⟩) hclosed
    exact (hg z (hsub hz)).differentiableAt.differentiableWithinAt
  have hgb : BddAbove ((norm ∘ g) '' verticalClosedStrip (0:ℝ) 1) := by
    refine ⟨B,?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact hbound (φ z) (sharp_cosh_strip_bound z hz)
  have hleft : ∀ z ∈ Complex.re ⁻¹' {(0:ℝ)},‖g z‖ ≤ b := by
    intro z hz
    obtain ⟨t,ht,he⟩ := sharp_cosh_strip_left z hz
    dsimp only [g,φ]
    rw [he]
    exact hslit t (abs_le.mpr ht)
  have hright : ∀ z ∈ Complex.re ⁻¹' {(1:ℝ)},‖g z‖ ≤ B := by
    intro z hz
    exact hbound (φ z) (sharp_cosh_strip_bound z
      ⟨by rw [show z.re=1 from hz];norm_num,(show z.re=1 from hz).le⟩)
  obtain ⟨z,hz,he⟩ := sharp_cosh_strip_preimage w hw
  have hn := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f:=g) (a:=b) (b:=B) (by norm_num : (0:ℝ) < 1)
    (show z ∈ verticalClosedStrip (0:ℝ) 1 from ⟨hz.1,by linarith only [hz.2]⟩)
    hd hgb hleft hright
  change ‖f (φ z)‖ ≤ _ at hn
  rw [show φ z=w from he] at hn
  simp only [sub_zero,div_one] at hn
  have hBp : 0 < B := hb.trans_le hbB
  have hlog : Real.log b ≤ Real.log B := Real.log_le_log hb hbB
  have hgeo : b^(1-z.re)*B^z.re ≤ Real.sqrt (b*B) := by
    rw [Real.rpow_def_of_pos hb,Real.rpow_def_of_pos hBp,←Real.exp_add,
      Real.sqrt_eq_rpow,Real.rpow_def_of_pos (mul_pos hb hBp),Real.log_mul hb.ne' hBp.ne']
    apply Real.exp_le_exp.mpr
    nlinarith [hz.2]
  exact hn.trans hgeo

lemma slit_disk_four_radius (T b B : ℝ) (f : ℂ → ℂ) (hT : 0 < T)
    (hb : 0 < b) (hbB : b ≤ B)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 (4*T)))
    (hbound : ∀ z:ℂ,‖z‖ ≤ 4*T → ‖f z‖ ≤ B)
    (hslit : ∀ s:ℝ,|s| ≤ T → ‖f (s:ℂ)‖ ≤ b)
    (t : ℝ) (ht : |t| ≤ T) : ‖f ((t:ℂ)*Complex.I)‖ ≤ Real.sqrt (b*B) := by
  let g : ℂ → ℂ := fun z=>f ((T:ℂ)*z)
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall 0 4) := by
    intro z hz
    have hz' : ‖z‖ ≤ 4 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    have hn : ‖(T:ℂ)*z‖ ≤ 4*T := by rw [norm_mul,Complex.norm_of_nonneg hT.le];nlinarith
    exact (hf _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hn)).comp
      (f:=fun z:ℂ=>(T:ℂ)*z) (x:=z) (by fun_prop)
  have hgb : ∀ z:ℂ,‖z‖ ≤ 4 → ‖g z‖ ≤ B := by
    intro z hz
    apply hbound
    rw [norm_mul,Complex.norm_of_nonneg hT.le]
    nlinarith
  have hgs : ∀ s:ℝ,|s| ≤ 1 → ‖g (s:ℂ)‖ ≤ b := by
    intro s hs
    dsimp only [g]
    rw [←Complex.ofReal_mul]
    apply hslit
    rw [abs_mul,abs_of_pos hT]
    nlinarith only [hs,hT]
  have hw : ‖((t:ℂ)*Complex.I)/(T:ℂ)‖ ≤ 1 := by
    rw [norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,Complex.norm_of_nonneg hT.le]
    exact (div_le_iff₀ hT).mpr (by simpa only [one_mul] using ht)
  have he := slit_disk_four_unit g b B hb hbB hga hgb hgs (((t:ℂ)*Complex.I)/(T:ℂ)) hw
  simpa only [g,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hT.ne')] using he

end WP.HigherOrder.V5
