import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.ActualBesselBounds

/-! The complete original Bessel endpoint head, with actual J0/J1 and first
positive zero. All bounds and all derivative/limit identities are proved. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.AnalyticClosure
open WP WP.Analysis Set Filter
open WP.V5.Brownian.BC.CoefficientRoot
open scoped Topology

lemma actual_J1_zero : J1 0=0 := by
  simp [J1,besselJ₁]

lemma actual_J0_rescaled (t:ℝ) : H (Real.pi*t/firstJ₀Zero)=J0 t := by
  unfold H
  congr 1
  field_simp [firstJ0Zero_pos.ne',Real.pi_ne_zero]

lemma actual_J1_from_Fcrit (t:ℝ) :
    J1 t=(2*Real.pi/firstJ₀Zero)*(Real.pi*t/firstJ₀Zero)*Fcrit (Real.pi*t/firstJ₀Zero) := by
  by_cases ht:t=0
  · subst t
    simp only [actual_J1_zero,mul_zero,zero_div,zero_mul]
  · have hθ:Real.pi*t/firstJ₀Zero≠0:=div_ne_zero (mul_ne_zero Real.pi_ne_zero ht) firstJ0Zero_pos.ne'
    have harg:firstJ₀Zero*(Real.pi*t/firstJ₀Zero)/Real.pi=t:=by
      field_simp [firstJ0Zero_pos.ne',Real.pi_ne_zero]
    rw [Fcrit,ite_eq_right hθ,harg]
    field_simp [firstJ0Zero_pos.ne',Real.pi_ne_zero,ht]

lemma actual_J0_hasDerivAt (t:ℝ) : HasDerivAt J0 (-J1 t) t := by
  have hq:HasDerivAt (fun s:ℝ=>Real.pi*s/firstJ₀Zero) (Real.pi/firstJ₀Zero) t := by
    convert (hasDerivAt_id t).const_mul (Real.pi/firstJ₀Zero) using 1
    · funext s
      simp only [id_eq]
      ring
    · simp only [mul_one]
  have hd:=(actual_H_hasDerivAt (Real.pi*t/firstJ₀Zero)).comp t hq
  have he:(fun s:ℝ=>H (Real.pi*s/firstJ₀Zero))=J0:=funext actual_J0_rescaled
  simp only [Function.comp_def] at hd
  rw [he] at hd
  convert hd using 1
  rw [actual_J1_from_Fcrit]
  ring

lemma actual_J0_pos_before_firstZero (t:ℝ) (ht:t ∈ Ioo 0 firstJ₀Zero) : 0<J0 t := by
  have hθ:Real.pi*t/firstJ₀Zero ∈ Ico (0:ℝ) Real.pi := by
    refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le ht.1.le) firstJ0Zero_pos.le,?_⟩
    apply (div_lt_iff₀ firstJ0Zero_pos).mpr
    exact mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  rw [←actual_J0_rescaled]
  exact criticalH_native_pos _ hθ

lemma actual_J1_pos_to_firstZero (t:ℝ) (ht:t ∈ Ioc 0 firstJ₀Zero) : 0<J1 t := by
  have hθpos:0<Real.pi*t/firstJ₀Zero:=div_pos (mul_pos Real.pi_pos ht.1) firstJ0Zero_pos
  have hθle:Real.pi*t/firstJ₀Zero≤Real.pi := by
    apply (div_le_iff₀ firstJ0Zero_pos).mpr
    exact mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
  rw [actual_J1_from_Fcrit]
  exact mul_pos (mul_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) firstJ0Zero_pos) hθpos)
    (criticalF_native_pos _ ⟨hθpos.le,hθle⟩)

lemma actual_J1_div_t_limit :
    Tendsto (fun t:ℝ=>J1 t/t) (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
  let A:ℝ:=(2*Real.pi/firstJ₀Zero)*(Real.pi/firstJ₀Zero)
  have hc:Continuous (fun t:ℝ=>Real.pi*t/firstJ₀Zero):=by fun_prop
  have harg:Tendsto (fun t:ℝ=>Real.pi*t/firstJ₀Zero) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
    convert hc.continuousAt.tendsto using 1; simp
  have hlim:Tendsto (fun t:ℝ=>A*Fcrit (Real.pi*t/firstJ₀Zero))
      (𝓝[>] 0) (𝓝 (A*Fcrit 0)) := by
    simpa only [Function.comp_def] using
      ((actual_Fcrit_continuous.continuousAt.tendsto.comp harg).const_mul A).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hbase:A*Fcrit 0=(1/2:ℝ) := by
    simp only [A,Fcrit,↓reduceIte]
    field_simp [firstJ0Zero_pos.ne',Real.pi_ne_zero]
  rw [hbase] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0:t≠0:=ne_of_gt (ht:0<t)
  dsimp only [Function.comp_def,A]
  rw [actual_J1_from_Fcrit]
  field_simp [ht0]

theorem actual_bessel_endpoint_inputs :
    (∀ t:ℝ,deriv J0 t= -J1 t) ∧
    deriv J0 firstJ₀Zero≠0 ∧
    (∀ t ∈ Ioo 0 firstJ₀Zero,0<J0 t) ∧
    (∀ t ∈ Ioc 0 firstJ₀Zero,0<J1 t) ∧
    Tendsto (fun t:ℝ=>J1 t/t) (𝓝[>] 0) (𝓝 (1/2:ℝ)) ∧
    ∃ c C:ℝ,0<c ∧ 0<C ∧
      (∀ θ ∈ Ico 0 Real.pi,c*(Real.pi-θ)≤H θ ∧ H θ≤C*(Real.pi-θ)) ∧
      (∀ b ∈ Ico 0 Real.pi,c*(Real.pi-b)≤|deriv H (Real.pi-b)| ∧
        |deriv H (Real.pi-b)|≤C*(Real.pi-b)) := by
  refine ⟨fun t=>(actual_J0_hasDerivAt t).deriv,?_,actual_J0_pos_before_firstZero,
    actual_J1_pos_to_firstZero,actual_J1_div_t_limit,?_⟩
  · rw [(actual_J0_hasDerivAt firstJ₀Zero).deriv]
    exact neg_ne_zero.mpr (actual_J1_pos_to_firstZero firstJ₀Zero ⟨firstJ0Zero_pos,le_rfl⟩).ne'
  · obtain ⟨cH,CH,hcH,hCH,hH⟩:=actual_H_linear_boundary_bounds_closed
    obtain ⟨cD,CD,hcD,hCD,hD⟩:=actual_reflected_H_deriv_bounds_closed
    refine ⟨min cH cD,max CH CD,lt_min hcH hcD,hCH.trans_le (le_max_left _ _),?_,?_⟩
    · intro θ hθ
      have hdiff:0≤Real.pi-θ:=sub_nonneg.mpr hθ.2.le
      have h:=hH θ ⟨hθ.1,hθ.2.le⟩
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hdiff).trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdiff)⟩
    · intro b hb
      have hdiff:0≤Real.pi-b:=sub_nonneg.mpr hb.2.le
      have h:=hD b ⟨hb.1,hb.2.le⟩
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hdiff).trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdiff)⟩

end WP.V5.Brownian.AnalyticClosure
