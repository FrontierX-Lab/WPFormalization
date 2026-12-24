import Papers.WP.Proof.HigherOrder.V5ActualGlobalThetaUnit

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

lemma actual_amplitude_unit_at_physical {d : ℝ} (F : ActualGaussianUnits d)
    (hd : d < y₀) (D : Set ℂ) (Q : ℂ → ℂ)
    (hD : ∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ D)
    (hQ : AnalyticOnNhd ℂ Q D) (hQ0 : Q 0=1)
    (hQphys : ∀ δ ∈ Icc (0:ℝ) y₀, Q (δ:ℂ)=(Theta (y₀-δ):ℂ))
    (p : ℕ) (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) d) :
    AnalyticAt ℂ (F.kernel.amplitudeUnit Q p) (δ:ℂ) ∧ F.kernel.amplitudeUnit Q p (δ:ℂ) ≠ 0 := by
  have hδF := F.domain_cover δ hδ
  have hδD := hD δ ⟨hδ.1,hδ.2.trans hd.le⟩
  have hprod : AnalyticAt ℂ (fun z : ℂ => F.kernel.A z*Q z) (δ:ℂ) :=
    (F.A_analytic _ hδF).mul (hQ _ hδD)
  have hpos : 0 < (F.kernel.A (δ:ℂ)*Q (δ:ℂ)).re := by
    by_cases he : δ=0
    · subst δ
      rw [Complex.ofReal_zero,F.kernel.A_zero,hQ0,mul_one]
      norm_num
    have hδi : δ ∈ Ioo (0:ℝ) y₀ := ⟨lt_of_le_of_ne hδ.1 (Ne.symm he),hδ.2.trans_lt hd⟩
    rw [(F.physical δ hδi).1,hQphys δ ⟨hδ.1,hδi.2.le⟩,←Complex.ofReal_mul,Complex.ofReal_re]
    have hY : y₀-δ ∈ Icc (0:ℝ) y₀ := ⟨(sub_pos.mpr hδi.2).le,sub_le_self _ hδ.1⟩
    exact mul_pos (marked_A_pos _ hY) (marked_Theta_pos _ hY)
  have hS : AnalyticAt ℂ (fun z : ℂ => Complex.sqrt (F.kernel.A z*Q z)) (δ:ℂ) :=
    (complex_sqrt_analyticAt (Or.inl hpos)).comp
      (f := fun z : ℂ => F.kernel.A z*Q z) (x := (δ:ℂ)) hprod
  have hlog := (analyticAt_clog (Or.inl (F.positive _ hδF).2.2.1)).comp (F.r_analytic _ hδF)
  refine ⟨((analyticAt_const.mul hlog).cexp).mul hS,?_⟩
  apply mul_ne_zero (Complex.exp_ne_zero _)
  intro hs
  have hsq := complex_sqrt_sq (F.kernel.A (δ:ℂ)*Q (δ:ℂ))
  rw [hs,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hsq
  have hz : F.kernel.A (δ:ℂ)*Q (δ:ℂ)=0 := hsq.symm
  rw [hz,Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

def ActualGaussianUnits.amplitudeRatio {d : ℝ} (F : ActualGaussianUnits d)
    (Q : ℂ → ℂ) (p : ℕ) (q : ℂ × ℂ → ℂ) (v : ℂ × ℂ) : ℂ :=
  Complex.exp (((p:ℂ)/2)*Complex.log (q v))*
    F.kernel.amplitudeUnit Q p (((y₀:ℂ)-v.1)*q v)/
      F.kernel.amplitudeUnit Q p ((y₀:ℂ)-v.1)

/-- The actual ratio has an analytic germ at every point of the complete
physical Gaussian axis, with exact value1. -/
lemma actual_amplitude_ratio_at_physical (a : ℝ) (ha : 0 < a)
    (F : ActualGaussianUnits (y₀-a)) (D : Set ℂ) (Q : ℂ → ℂ)
    (hD : ∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ D)
    (hQ : AnalyticOnNhd ℂ Q D) (hQ0 : Q 0=1)
    (hQphys : ∀ δ ∈ Icc (0:ℝ) y₀, Q (δ:ℂ)=(Theta (y₀-δ):ℂ))
    (p : ℕ) (q : ℂ × ℂ → ℂ) (Y : ℝ) (hY : Y ∈ Icc a y₀)
    (hq : AnalyticAt ℂ q ((Y:ℂ),0)) (hq0 : q ((Y:ℂ),0)=1) :
    AnalyticAt ℂ (F.amplitudeRatio Q p q) ((Y:ℂ),0) ∧
      F.amplitudeRatio Q p q ((Y:ℂ),0)=1 := by
  let δ : ℝ := y₀-Y
  have hδ : δ ∈ Icc (0:ℝ) (y₀-a) := ⟨sub_nonneg.mpr hY.2,sub_le_sub_left hY.1 y₀⟩
  have hδcast : (y₀:ℂ)-(Y:ℂ)=(δ:ℂ) := by simp only [δ,Complex.ofReal_sub]
  obtain ⟨hamp,hampn⟩ := actual_amplitude_unit_at_physical F (sub_lt_self _ ha) D Q hD hQ hQ0 hQphys p δ hδ
  have hbase : AnalyticAt ℂ (fun v : ℂ × ℂ => F.kernel.amplitudeUnit Q p ((y₀:ℂ)-v.1)) ((Y:ℂ),0) :=
    hamp.comp_of_eq (analyticAt_const.sub analyticAt_fst) hδcast
  have hinner : AnalyticAt ℂ (fun v : ℂ × ℂ => ((y₀:ℂ)-v.1)*q v) ((Y:ℂ),0) :=
    (analyticAt_const.sub analyticAt_fst).mul hq
  have hinner0 : ((y₀:ℂ)-(Y:ℂ))*q ((Y:ℂ),0)=(δ:ℂ) := by rw [hq0,mul_one,hδcast]
  have hshift := hamp.comp_of_eq hinner hinner0
  have hlog := (analyticAt_clog (by rw [hq0];simp)).comp hq
  refine ⟨(((analyticAt_const.mul hlog).cexp).mul hshift).div hbase (by rwa [hδcast]),?_⟩
  simp only [ActualGaussianUnits.amplitudeRatio,hq0,Complex.log_one,mul_zero,Complex.exp_zero,
    one_mul,mul_one,hδcast,div_self hampn]

end WP.HigherOrder.V5
