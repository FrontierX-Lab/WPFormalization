import Papers.WP.Proof.HigherOrder.V5CentralIntegralTaylorError
import Papers.WP.Proof.HigherOrder.V5CentralCutoffWindow
import Papers.WP.Proof.HigherOrder.V5UniformLeadingModelDomain
import Papers.WP.Proof.HigherOrder.V5NormalizedLeadingModelTrace
set_option maxHeartbeats 3800000
noncomputable section
namespace WP.HigherOrder.V5
open WP.Analysis Set Filter MeasureTheory
open scoped Topology

lemma logarithmic_gaussian_tail_second_order (A h:ℝ) (hA:8 ≤ A) (hh:1 ≤ h) :
    Real.exp (-(Real.sqrt (A*Real.log h))^2/4) ≤ 1/h^2 := by
  have hhp:0 < h := lt_of_lt_of_le zero_lt_one hh
  have hlog:0 ≤ Real.log h := Real.log_nonneg hh
  have hsq:(Real.sqrt (A*Real.log h))^2=A*Real.log h := Real.sq_sqrt (by positivity)
  have hexp:-(Real.sqrt (A*Real.log h))^2/4 ≤ -(2*Real.log h) := by
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_right hA hlog]
  apply (Real.exp_le_exp.mpr hexp).trans_eq
  rw [Real.exp_neg,show (2:ℝ)*Real.log h=(2:ℕ)*Real.log h by norm_num,
    Real.exp_nat_mul,Real.exp_log hhp,one_div]

lemma actual_central_integral_fixed_expansion (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) :
    ∀ A:ℝ, 8 ≤ A → ∃ C H:ℝ, 0 < C ∧ 1 < H ∧
      ∀ g k:ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
        Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ) →
        ∀ x∈Ioo (0:ℝ) xCritical, (k:ℝ)=(complexity g p:ℝ)*Psi x →
          let h:ℝ := complexity g p
          let M:=min h (k:ℝ)
          let T:=Real.sqrt (A*Real.log h)
          T^2=A*Real.log h ∧ ∃ J:ℂ→ℂ, IsLocalFiniteMarkedModel P g p k 0 x (16*T) J ∧
            ‖(∫ t:ℝ in Icc (-T) T,J ((t:ℂ)*Complex.I))-
              (Real.sqrt (2*Real.pi):ℂ)*∑ j∈Finset.range 4,
                ((WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x:ℝ):ℂ)/(h:ℂ)^j‖ ≤
                  C*(1/M^4+1/h^2) := by
  obtain ⟨cn,Cn,Dn,hcn,hCn,hDn,hcharts⟩ := actual_normalized_central_charts p hp
  obtain ⟨cp,hcp,hmodels⟩ := uniform_actual_leading_model_domain P p hp
  let c:ℝ := min cn cp
  have hc:0 < c := lt_min hcn hcp
  let Ihalf:ℝ := ∫ t:ℝ,Real.exp (-(1/2:ℝ)*t^2)*(1+t^2)^16
  let Iquarter:ℝ := ∫ t:ℝ,Real.exp (-(1/4:ℝ)*t^2)*(1+t^2)^16
  have hIhalf:0 ≤ Ihalf := integral_nonneg (central_gaussian_weight_nonneg _)
  have hIquarter:0 ≤ Iquarter := integral_nonneg (central_gaussian_weight_nonneg _)
  let C1:ℝ := 2*Real.exp (1+Dn)*(16*(Cn+1))^8/c^8*Ihalf
  let C2:ℝ := (8*Real.exp (1+Dn)*(16*(Cn+1))^8)*Iquarter
  let C:ℝ := 1+C1+C2
  have hC1:0 ≤ C1 := by dsimp [C1];positivity
  have hC2:0 ≤ C2 := by dsimp [C2];positivity
  have hC:0 < C := by dsimp [C];linarith
  intro A hA
  have hAp:0 < A := lt_of_lt_of_le (by norm_num:(0:ℝ)<8) hA
  obtain ⟨H,hH,hwindow⟩ := central_fixed_order_cutoff_window A c Cn hAp hc hCn
  refine ⟨C,H,hC,hH,?_⟩
  intro g k hs hg hk x hx hmean
  dsimp only
  let h:ℝ := complexity g p
  let M:ℝ := min h (k:ℝ)
  let T:ℝ := Real.sqrt (A*Real.log h)
  let R:ℝ := c*Real.sqrt M
  have hh1:1 ≤ h := hH.le.trans hg
  have hhp:0 < h := lt_of_lt_of_le zero_lt_one hh1
  have hMquarter:Real.rpow h (1/4:ℝ) ≤ M := le_min
    (Real.rpow_le_self_of_one_le hh1 (by norm_num:(1/4:ℝ)≤1)) hk
  have hMp:0 < M := (Real.rpow_pos_of_pos hhp _).trans_le hMquarter
  obtain ⟨hRone,hT,hTR,hT2,htwindow⟩ := hwindow h hg M hMquarter
  have hRp:0 < R := lt_of_lt_of_le zero_lt_one hRone
  have hRcn:R ≤ cn*Real.sqrt M := mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
  have hRcp:R ≤ cp*Real.sqrt M := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
  have hMe:min h (h*Psi x)=M := by dsimp only [M];rw [←hmean]
  obtain ⟨L,B,hLa0,hBa0,hL0,hL1,hL2,hB0,hbounds,hLj,hBj,htrace⟩ := hcharts x hx h hh1
  rw [hMe] at hLa0 hBa0 hbounds htrace
  have hLa:AnalyticOnNhd ℂ L (Metric.ball 0 R) := hLa0.mono (Metric.ball_subset_ball hRcn)
  have hBa:AnalyticOnNhd ℂ B (Metric.ball 0 R) := hBa0.mono (Metric.ball_subset_ball hRcn)
  have hLb:∀ w:ℂ, ‖w‖ < R → ‖L w‖ ≤ Cn*‖w‖^2 := fun w hw=>(hbounds w (hw.trans_le hRcn)).1
  have hBb:∀ w:ℂ, ‖w‖ < R → ‖B w‖ ≤ Dn := fun w hw=>(hbounds w (hw.trans_le hRcn)).2
  obtain ⟨Jp,hJp⟩ := hmodels g k hs x hx hmean hMp
  have hphysical:∀ u:ℝ, |u| < R →
      x*Real.exp (u/Real.sqrt (h*euler Psi x))∈Ioo (0:ℝ) xCritical :=
    fun u hu=>(hJp.2 u (hu.trans_le hRcp)).1
  have hmodel := normalized_phase_builds_leading_model P g p k hs x R hx hmean L B hLa hBa hphysical
    (fun u hu=>htrace u (hu.trans_le hRcn))
  have hmodel16:IsLocalFiniteMarkedModel P g p k 0 x (16*T) (fun w=>Complex.exp (L w+B w)) :=
    ⟨hmodel.1.mono (Metric.ball_subset_ball hTR.le),fun u hu=>hmodel.2 u (hu.trans hTR)⟩
  have hcoeff:=actual_central_deformation_jets p x h hx hhp L B
    (hLa 0 (Metric.mem_ball_self hRp)) (hBa 0 (Metric.mem_ball_self hRp)) hB0 hLj hBj
  obtain ⟨hDi,hfull⟩ := central_taylor_density_integral p x h hhp L B hcoeff
  have he := central_integral_taylor_error L B R Cn Dn T hRone hCn hT.le
    (by linarith) hLa hL0 hL1 hL2 hLb hBa hBb htwindow hDi
  rw [hfull] at he
  refine ⟨hT2,fun w=>Complex.exp (L w+B w),hmodel16,he.trans ?_⟩
  have hR8:R^8=c^8*M^4 := by
    dsimp only [R]
    rw [mul_pow]
    have hr:(Real.sqrt M)^8=M^4 := by
      rw [show (8:ℕ)=2*4 by norm_num,pow_mul,Real.sq_sqrt hMp.le]
    rw [hr]
  have hfirst:(2*Real.exp (1+Dn)*(16*(Cn+1)/R)^8)*Ihalf=C1/M^4 := by
    rw [div_pow,hR8]
    dsimp only [C1]
    ring
  have htail:Real.exp (-T^2/4) ≤ 1/h^2 := logarithmic_gaussian_tail_second_order A h hA hh1
  change (2*Real.exp (1+Dn)*(16*(Cn+1)/R)^8)*Ihalf+
    (8*Real.exp (1+Dn)*(16*(Cn+1))^8)*Real.exp (-T^2/4)*Iquarter ≤ _
  rw [hfirst]
  have hsecond:(8*Real.exp (1+Dn)*(16*(Cn+1))^8)*Real.exp (-T^2/4)*Iquarter ≤ C2/h^2 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail (by positivity)) hIquarter).trans_eq
    dsimp only [C2]
    ring
  have hC1le:C1 ≤ C := by dsimp only [C];linarith
  have hC2le:C2 ≤ C := by dsimp only [C];linarith
  calc
    _ ≤ C1/M^4+C2/h^2 := add_le_add le_rfl hsecond
    _ ≤ C/M^4+C/h^2 := add_le_add
      (div_le_div_of_nonneg_right hC1le (by positivity)) (div_le_div_of_nonneg_right hC2le (by positivity))
    _ = C*(1/M^4+1/h^2) := by ring
end WP.HigherOrder.V5
