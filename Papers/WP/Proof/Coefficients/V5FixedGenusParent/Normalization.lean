import Papers.WP.Proof.Coefficients.V5FixedGenusTails.Numerical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter
open scoped Topology
universe u v
namespace WP.V5.FixedGenusParent
open WP WP.External WP.V5.Stage1.FixedGenusTails WP.V5.Stage1.FixedGenusMarked

/-- Shifted power normalization tends to one for EVERY real exponent,
including the negative exponents of the sphere's unstable series. -/
theorem backward_power_ratio_tendsto (a:ℕ)(b:ℝ):
 Tendsto (fun n:ℕ=>Real.rpow ((((n-a:ℕ):ℝ)+1)/((n:ℝ)+1)) b) atTop (𝓝 1):=by
 have ht:=(shifted_index_ratio_tendsto a).comp (tendsto_sub_atTop_nat a)
 have hi:=ht.inv₀ one_ne_zero
 simp only [inv_one] at hi
 have hRatio:Tendsto (fun n:ℕ=>(((n-a:ℕ):ℝ)+1)/((n:ℝ)+1)) atTop (𝓝 1):=by
  apply hi.congr'
  filter_upwards [eventually_ge_atTop a] with n hn
  dsimp only [Function.comp_def]
  have he:((n-a:ℕ):ℝ)+1+(a:ℝ)=(n:ℝ)+1:=by rw [Nat.cast_sub hn];ring
  rw [inv_div,he]
 simpa only [Real.rpow_eq_pow,Function.comp_def,Real.one_rpow] using
  (Real.continuousAt_rpow_const 1 b (Or.inl one_ne_zero)).tendsto.comp hRatio

/-- SAME actual Phi derivatives and ONE common fixed-genus MZ constant,
with every fixed marking/shift and original power retained. No uniformity
in the genus, marking or shift is claimed. -/
theorem actual_shifted_markings_common_constant (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g:ℕ):
 ∃C:ℝ,0<C ∧∀p a:ℕ,
 Tendsto (fun n:ℕ=>realCoeff (iteratedDeriv p (Phi P g)) (n-a)*xCritical^(n-a)/
  Real.rpow ((n:ℝ)+1) ((5*(g:ℝ)-5)/2+p-1)) atTop (𝓝 (C/xCritical^p)):=by
 obtain ⟨C,hC,hLim⟩:=numerical_all_markings_common_constant P G g
 refine ⟨C,hC,?_⟩
 intro p a
 let b:ℝ:=(5*(g:ℝ)-5)/2+p-1
 have ht:=((hLim p).comp (tendsto_sub_atTop_nat a)).mul (backward_power_ratio_tendsto a b)
 simp only [mul_one] at ht
 apply ht.congr'
 exact Eventually.of_forall (fun n=>by
  dsimp only [Function.comp_def,b]
  have hpow:Real.rpow (((n-a:ℕ):ℝ)+1) ((5*(g:ℝ)-5)/2+p-1)≠0:=
   (Real.rpow_pos_of_pos (by positivity) _).ne'
  simp only [Real.rpow_eq_pow] at hpow ⊢
  rw [Real.div_rpow (by positivity:0≤((n-a:ℕ):ℝ)+1) (by positivity:0≤(n:ℝ)+1)]
  field_simp)

end WP.V5.FixedGenusParent
