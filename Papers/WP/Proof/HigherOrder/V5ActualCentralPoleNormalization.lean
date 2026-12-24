import Papers.WP.Proof.HigherOrder.V5ActualCentralIntegralExpansion
set_option maxHeartbeats 2800000
noncomputable section
namespace WP.HigherOrder.V5
open WP.Analysis Set Filter MeasureTheory
open scoped Topology

lemma gaussian_eight_jet_sum (p:ℕ) (x h:ℝ) :
    (∑ j∈Finset.range 4,((WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x:ℝ):ℂ)/(h:ℂ)^j)=
      (((1+∑ j∈Finset.Icc 1 3,WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x/h^j:ℝ):ℂ)) := by
  have hs:(Finset.Icc 1 3:Finset ℕ)={1,2,3} := by decide
  norm_num [hs,Finset.sum_range_succ,uncorrected_gaussian_zero]
  ring

lemma gaussian_quotient_difference_norm (I Q:ℂ) :
    ‖I/(2*Real.pi:ℂ)-(1/(Real.sqrt (2*Real.pi):ℂ))*Q‖=
      ‖I-(Real.sqrt (2*Real.pi):ℂ)*Q‖/(2*Real.pi) := by
  have hr:(0:ℝ) < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hrs:(Real.sqrt (2*Real.pi):ℂ)^2=(2*Real.pi:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2*Real.pi by positivity)
  have he:(1/(Real.sqrt (2*Real.pi):ℂ))*Q=
      ((Real.sqrt (2*Real.pi):ℂ)*Q)/(2*Real.pi:ℂ) := by
    rw [←hrs]
    field_simp
  rw [he,←sub_div,norm_div]
  have hd:‖(2*Real.pi:ℂ)‖=2*Real.pi := by
    norm_num [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [hd]

lemma actual_central_integral_source_poles (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) :
    ∀ A:ℝ, 8 ≤ A → ∃ C H:ℝ, 0 < C ∧ 1 < H ∧
      ∀ g k:ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
        Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ) →
        ∀ x∈Ioo (0:ℝ) xCritical, (k:ℝ)=(complexity g p:ℝ)*Psi x →
          let h:ℝ := complexity g p
          let M:=min h (k:ℝ)
          let T:=Real.sqrt (A*Real.log h)
          T^2=A*Real.log h ∧ ∃ J:ℂ→ℂ, IsLocalFiniteMarkedModel P g p k 0 x (16*T) J ∧
            ‖(∫ t:ℝ in (-T)..T,J ((t:ℂ)*Complex.I))/(2*Real.pi:ℂ)-
              (((1/Real.sqrt (2*Real.pi))*
                (1+∑ j∈Finset.Icc 1 3,WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x/h^j):ℝ):ℂ)‖ ≤
                  C*(1/M^4+1/h^2) := by
  intro A hA
  obtain ⟨C,H,hC,hH,herror⟩ := actual_central_integral_fixed_expansion P p hp A hA
  refine ⟨C/(2*Real.pi),H,by positivity,hH,?_⟩
  intro g k hs hg hk x hx hmean
  dsimp only
  let h:ℝ := complexity g p
  let M:ℝ := min h (k:ℝ)
  let T:ℝ := Real.sqrt (A*Real.log h)
  obtain ⟨hT2,J,hJ,he⟩ := herror g k hs hg hk x hx hmean
  have hT:0 ≤ T := Real.sqrt_nonneg _
  have hI:(∫ t:ℝ in (-T)..T,J ((t:ℂ)*Complex.I))=
      ∫ t:ℝ in Icc (-T) T,J ((t:ℂ)*Complex.I) := by
    rw [intervalIntegral.integral_of_le (by linarith:-T≤T),integral_Icc_eq_integral_Ioc]
  refine ⟨hT2,J,hJ,?_⟩
  rw [hI]
  have hsume := gaussian_eight_jet_sum p x h
  rw [hsume] at he
  have hnorm:‖(∫ t:ℝ in Icc (-T) T,J ((t:ℂ)*Complex.I))/(2*Real.pi:ℂ)-
      (((1/Real.sqrt (2*Real.pi))*
        (1+∑ j∈Finset.Icc 1 3,WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x/h^j):ℝ):ℂ)‖=
      ‖(∫ t:ℝ in Icc (-T) T,J ((t:ℂ)*Complex.I))-
        (Real.sqrt (2*Real.pi):ℂ)*
          (((1+∑ j∈Finset.Icc 1 3,WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x/h^j:ℝ):ℂ))‖/(2*Real.pi) := by
    push_cast
    exact gaussian_quotient_difference_norm _ _
  rw [hnorm]
  exact (div_le_div_of_nonneg_right he (by positivity:(0:ℝ)≤2*Real.pi)).trans_eq (by ring)
end WP.HigherOrder.V5
