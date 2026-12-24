import Papers.WP.Proof.Volumes.ExtractionAmplitude
import Papers.WP.Proof.Volumes.ExtractionPhasePhysical

/-! Shared P-free logarithmic amplitude germs. All marking dependence is affine
in two actual primitive logarithms, so their analytic domains precede p. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

def logRPrimitive (x : ℝ) : ℝ := Real.log (r (inverseY x)/r 0)
def logQPrimitive (x : ℝ) : ℝ :=
  Real.log (A (inverseY x)*Theta (inverseY x)/(A 0*Theta 0))

lemma log_amplitude_affine (p : ℕ) (x : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical) :
    Real.log (extractionB p x) = ((p:ℝ)/2)*logRPrimitive x+(1/2:ℝ)*logQPrimitive x := by
  have hY := (inverseY_branch x hx).1
  have h0 : (0:ℝ) ∈ Ico (0:ℝ) y₀ := ⟨le_rfl,y₀_pos⟩
  have he := positive_amplitude_ratio_log (r (inverseY x)) (r 0)
    (A (inverseY x)*Theta (inverseY x)) (A 0*Theta 0) ((p:ℝ)/2)
    (r_pos _ hY) (r_pos _ h0)
    (mul_pos (marked_A_pos _ ⟨hY.1,hY.2.le⟩) (marked_Theta_pos _ ⟨hY.1,hY.2.le⟩))
    (mul_pos (marked_A_pos _ ⟨h0.1,h0.2.le⟩) (marked_Theta_pos _ ⟨h0.1,h0.2.le⟩))
  change Real.log (Real.rpow (r (inverseY x)) ((p:ℝ)/2)*
    Real.sqrt (A (inverseY x)*Theta (inverseY x))/
      (Real.rpow (r 0) ((p:ℝ)/2)*Real.sqrt (A 0*Theta 0))) = _
  rw [←he,Real.log_exp]
  rfl

lemma log_primitives_zero : logRPrimitive 0=0 ∧ logQPrimitive 0=0 := by
  have hr : r 0 ≠ 0 := (r_pos 0 ⟨le_rfl,y₀_pos⟩).ne'
  have hb : A 0*Theta 0 ≠ 0 := (mul_pos
    (marked_A_pos 0 ⟨le_rfl,y₀_pos.le⟩) (marked_Theta_pos 0 ⟨le_rfl,y₀_pos.le⟩)).ne'
  simp only [logRPrimitive,logQPrimitive,inverseY_zero_value,div_self hr,div_self hb,Real.log_one,and_self]

lemma exists_log_primitive_complex_germs (x : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical) :
    ∃ U V : ℂ → ℂ, AnalyticAt ℂ U (x:ℂ) ∧ AnalyticAt ℂ V (x:ℂ) ∧
      U (x:ℂ)=(logRPrimitive x:ℂ) ∧ V (x:ℂ)=(logQPrimitive x:ℂ) ∧
      ∀ᶠ t : ℝ in 𝓝 x, t ∈ Ico (0:ℝ) xCritical →
        U (t:ℂ)=(logRPrimitive t:ℂ) ∧ V (t:ℂ)=(logQPrimitive t:ℂ) := by
  obtain ⟨Ω,hΩ,hcover,R,Q,Ahat,hR,hQ,hA,_,hmatch,_,hraw,_,_⟩ :=
    common_holomorphic_normalized_kernel_data
  obtain ⟨Y,hY,hY0,_,hYtrace⟩ := exists_physical_complex_inverse x hx
  have hy := (inverseY_branch x hx).1
  have hyc : inverseY x ∈ Icc (0:ℝ) y₀ := ⟨hy.1,hy.2.le⟩
  let U : ℂ → ℂ := fun z => Complex.log (R (Y z)/(r 0:ℂ))
  let V : ℂ → ℂ := fun z => Complex.log (Ahat (Y z)*Q (Y z)/((A 0*Theta 0:ℝ):ℂ))
  have hR0 := r_pos 0 ⟨le_rfl,y₀_pos⟩
  have hB0 := mul_pos (marked_A_pos 0 ⟨le_rfl,y₀_pos.le⟩) (marked_Theta_pos 0 ⟨le_rfl,y₀_pos.le⟩)
  have hRy : R (Y (x:ℂ))=(r (inverseY x):ℂ) := by rw [hY0,hraw _ hy]
  have hAy : Ahat (Y (x:ℂ))=(A (inverseY x):ℂ) := by rw [hY0,(hmatch _ hyc).2.1]
  have hQr : ∀ t ∈ Icc (0:ℝ) y₀, Q (t:ℂ)=(Theta t:ℂ) := fun t ht => (hmatch t ht).1
  have hQy : Q (Y (x:ℂ))=(Theta (inverseY x):ℂ) := by rw [hY0,hQr _ hyc]
  have hdom : Y (x:ℂ) ∈ Ω := by rw [hY0]; exact hcover _ hyc
  have hUa : AnalyticAt ℂ U (x:ℂ) :=
    ((hR _ hdom).comp hY).div_const.clog (by
      change R (Y (x:ℂ))/(r 0:ℂ) ∈ Complex.slitPlane
      rw [hRy,←Complex.ofReal_div]
      exact Or.inl (div_pos (r_pos _ hy) hR0))
  have hVa : AnalyticAt ℂ V (x:ℂ) :=
    (((hA _ hdom).comp hY).mul ((hQ _ hdom).comp hY)).div_const.clog (by
      change Ahat (Y (x:ℂ))*Q (Y (x:ℂ))/((A 0*Theta 0:ℝ):ℂ) ∈ Complex.slitPlane
      rw [hAy,hQy,←Complex.ofReal_mul,←Complex.ofReal_div]
      exact Or.inl (div_pos (mul_pos (marked_A_pos _ hyc) (marked_Theta_pos _ hyc)) hB0))
  have htrace : ∀ᶠ t : ℝ in 𝓝 x, t ∈ Ico (0:ℝ) xCritical →
      U (t:ℂ)=(logRPrimitive t:ℂ) ∧ V (t:ℂ)=(logQPrimitive t:ℂ) := by
    filter_upwards [hYtrace] with t ht hti
    have hty := (inverseY_branch t hti).1
    have htyc : inverseY t ∈ Icc (0:ℝ) y₀ := ⟨hty.1,hty.2.le⟩
    dsimp only [U,V,logRPrimitive,logQPrimitive]
    rw [ht,hraw _ hty,(hmatch _ htyc).2.1,hQr _ htyc,
      ←Complex.ofReal_mul,←Complex.ofReal_div,←Complex.ofReal_div,
      ←Complex.ofReal_log (div_pos (r_pos _ hty) hR0).le,
      ←Complex.ofReal_log (div_pos (mul_pos (marked_A_pos _ htyc) (marked_Theta_pos _ htyc)) hB0).le]
    exact ⟨rfl,rfl⟩
  refine ⟨U,V,hUa,hVa,?_,?_,htrace⟩
  · exact (htrace.self_of_nhds hx).1
  · exact (htrace.self_of_nhds hx).2

lemma log_primitives_common_complex_extension (b : ℝ) (_hb : 0 < b) (hbc : b < xCritical) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ x ∈ Icc (0:ℝ) b, (x:ℂ) ∈ Ω) ∧
      ∃ U V : ℂ → ℂ, AnalyticOnNhd ℂ U Ω ∧ AnalyticOnNhd ℂ V Ω ∧
        ∀ x ∈ Icc (0:ℝ) b, U (x:ℂ)=(logRPrimitive x:ℂ) ∧ V (x:ℂ)=(logQPrimitive x:ℂ) := by
  have hlocal (F : ℝ → ℝ) (hF : ∀ x ∈ Icc (0:ℝ) b,
      ∃ G : ℂ → ℂ, AnalyticAt ℂ G (x:ℂ) ∧
        ∀ᶠ t : ℝ in 𝓝 x, t ∈ Icc (0:ℝ) b → G (t:ℂ)=(F t:ℂ)) :
      ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ x ∈ Icc (0:ℝ) b, (x:ℂ) ∈ Ω) ∧
        ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G Ω ∧ ∀ x ∈ Icc (0:ℝ) b, G (x:ℂ)=(F x:ℂ) := by
    apply exists_common_complex_extension 0 b (fun t : ℝ => (F t:ℂ))
    intro x hx
    obtain ⟨G,hG,hGt⟩ := hF x hx
    obtain ⟨r,hr,hGa,hGr⟩ := complex_extension_ball_of_real_germ 0 b x (fun t : ℝ => (F t:ℂ)) G hG hGt
    exact ⟨r,hr,G,hGa,hGr⟩
  have hU : ∀ x ∈ Icc (0:ℝ) b, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (x:ℂ) ∧
      ∀ᶠ t : ℝ in 𝓝 x, t ∈ Icc (0:ℝ) b → G (t:ℂ)=(logRPrimitive t:ℂ) := by
    intro x hx
    obtain ⟨U,V,hUa,_,_,_,htrace⟩ := exists_log_primitive_complex_germs x ⟨hx.1,hx.2.trans_lt hbc⟩
    refine ⟨U,hUa,?_⟩
    filter_upwards [htrace] with t ht htb
    exact (ht ⟨htb.1,htb.2.trans_lt hbc⟩).1
  have hV : ∀ x ∈ Icc (0:ℝ) b, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (x:ℂ) ∧
      ∀ᶠ t : ℝ in 𝓝 x, t ∈ Icc (0:ℝ) b → G (t:ℂ)=(logQPrimitive t:ℂ) := by
    intro x hx
    obtain ⟨U,V,_,hVa,_,_,htrace⟩ := exists_log_primitive_complex_germs x ⟨hx.1,hx.2.trans_lt hbc⟩
    refine ⟨V,hVa,?_⟩
    filter_upwards [htrace] with t ht htb
    exact (ht ⟨htb.1,htb.2.trans_lt hbc⟩).2
  obtain ⟨ΩU,hΩU,hcoverU,U,hUa,hUr⟩ := hlocal logRPrimitive hU
  obtain ⟨ΩV,hΩV,hcoverV,V,hVa,hVr⟩ := hlocal logQPrimitive hV
  exact ⟨ΩU ∩ ΩV,hΩU.inter hΩV,fun x hx => ⟨hcoverU x hx,hcoverV x hx⟩,
    U,V,hUa.mono inter_subset_left,hVa.mono inter_subset_right,fun x hx => ⟨hUr x hx,hVr x hx⟩⟩

end WP.V5.Stage1.NormalizedRadius
