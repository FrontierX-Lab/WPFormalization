import Papers.WP.Proof.Coefficients.V5SphereConvolutions.Actual

/-! Fixed cusp shifts of the ACTUAL spherical parent coefficient,
including the source a=0 forward shift. No growing-genus saddle theorem
is applied at genus zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
open Set Filter
open scoped Topology BigOperators Classical
namespace WP.V5.Stage1.SphereLimit
open WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SphereCap WP.V5.Stage1.FixedGenusMarked
open WP.V5.Stage1.CapProductTails WP.V5.Stage1.BoundaryGraph

theorem fixed_shift_of_power_tail (a : ℕ→ℝ) (r beta C : ℝ)
    (hr : 0<r) (hC : 0<C)
    (ht : Tendsto (fun n : ℕ => a n*r^n/Real.rpow ((n:ℝ)+1) beta) atTop (𝓝 C))
    (p : ℕ) :
    Tendsto (fun n : ℕ => a (n+p)/a n) atTop (𝓝 ((r^p)⁻¹)) := by
  have hquot := (ht.comp (tendsto_add_atTop_nat p)).div ht hC.ne'
  rw [div_self hC.ne'] at hquot
  have hlim := (hquot.mul (shifted_power_ratio_tendsto p beta)).div_const (r^p)
  simp only [one_mul,one_div] at hlim
  apply hlim.congr'
  filter_upwards [ht.eventually_const_lt hC] with n hn
  have hn0 : 0<(n:ℝ)+1 := by positivity
  have hnp : 0<(n:ℝ)+1+p := by positivity
  have ha : a n≠0 := by intro he;rw [he,zero_mul,zero_div] at hn;exact (lt_irrefl 0 hn)
  simp only [Pi.div_apply,Function.comp_apply,Nat.cast_add,Real.rpow_eq_pow]
  rw [show (n:ℝ)+(p:ℝ)+1=(n:ℝ)+1+p by ring]
  rw [Real.div_rpow hnp.le hn0.le,pow_add]
  field_simp [ha,hr.ne',(Real.rpow_pos_of_pos hn0 beta).ne',
    (Real.rpow_pos_of_pos hnp beta).ne']

/-- Literal original Phi0' parent shift for ALL inherited cusp counts,
including a=0. The nonzero tail is supplied by the published ManZ source. -/
theorem actual_sphere_parent_shift (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (a : ℕ) :
    Tendsto (fun n : ℕ => realCoeff (iteratedDeriv 1 (Phi P 0)) (n-a)/
      realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)) atTop
      (𝓝 (WP.xCritical^((a:ℤ)-1))) := by
  obtain ⟨B,hB,hbase,_hactual⟩ := actual_planar_boundary_tails P G
  have ht := hbase 1
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,zero_sub,pow_one] at ht
  rw [show -(5/2:ℝ)=(-5/2:ℝ) by ring] at ht
  have hC : 0<B/WP.xCritical := div_pos hB WP.Analysis.xCritical_pos_parameter
  have hr := WP.Analysis.xCritical_pos_parameter
  let A : ℕ→ℝ := realCoeff (iteratedDeriv 1 (Phi P 0))
  have htail : Tendsto (fun n : ℕ => A n*WP.xCritical^n/Real.rpow ((n:ℝ)+1) (-5/2)) atTop
      (𝓝 (B/WP.xCritical)) := by simpa only [A,powerTail,Real.rpow_eq_pow] using ht
  cases a with
  | zero =>
    have h := (fixed_shift_of_power_tail A _ _ _ hr hC htail 1).comp (tendsto_sub_atTop_nat 1)
    simp only [pow_one,Nat.cast_zero,zero_sub,zpow_neg_one] at h ⊢
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have he : n-1+1=n := by omega
    simp only [Function.comp_apply,he,Nat.sub_zero,A]
  | succ p =>
    have h := ((fixed_shift_of_power_tail A _ _ _ hr hC htail p).inv₀
      (inv_ne_zero (pow_pos hr p).ne')).comp (tendsto_sub_atTop_nat (p+1))
    simp only [inv_inv] at h
    have hp : ((p+1:ℕ):ℤ)-1=(p:ℤ) := by omega
    rw [hp,zpow_natCast]
    apply h.congr'
    filter_upwards [eventually_ge_atTop (p+1)] with n hn
    have he : n-(p+1)+p=n-1 := by omega
    simp only [Function.comp_apply,he,inv_div,A]

/-- The ACTUAL U.5 product at n-a over the original parent at n-1,
with its exact critical cusp-shift factor. -/
theorem actual_shifted_degree_one_convolution (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (k a : ℕ) (W : ℝ) (hW : 0≤W)
    (L : Fin k→ℝ) (hL : ∀i,L i∈Icc (0:ℝ) W) :
    Tendsto (fun n : ℕ => PowerSeries.coeff (n-a) (∏i : Fin k,boundarySeries P G 0 1 (fun _ => L i))/
      realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)) atTop
      (𝓝 (WP.xCritical^((a:ℤ)-1)*
        ∑i : Fin k,WP.boundaryFactor WP.y₀ (L i)*
          ∏q∈Finset.univ.erase i,(planarCapSeries P G (L q) WP.xCritical).re)) := by
  have hcap := (actual_degree_one_convolution P G k W hW L hL).comp (tendsto_sub_atTop_nat a)
  have hshift := actual_sphere_parent_shift P G a
  have hprod := hshift.mul hcap
  apply hprod.congr'
  obtain ⟨B,hB,hbase,_hactual⟩ := actual_planar_boundary_tails P G
  have hbase1 := hbase 1
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,zero_sub,pow_one] at hbase1
  have ht := hbase1.comp (tendsto_sub_atTop_nat a)
  have hC : 0<B/WP.xCritical := div_pos hB WP.Analysis.xCritical_pos_parameter
  filter_upwards [ht.eventually_const_lt hC] with n hn
  have hne : realCoeff (iteratedDeriv 1 (Phi P 0)) (n-a)≠0 := by
    intro he
    simp only [Function.comp_apply,he,zero_mul,zero_div] at hn
    exact (lt_irrefl 0 hn)
  dsimp only [Pi.mul_apply,Function.comp_apply]
  field_simp [hne]

end WP.V5.Stage1.SphereLimit
