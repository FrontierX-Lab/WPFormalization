import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.LeadingCapMass
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.PointMass
import Papers.WP.Proof.Coefficients.V5SourceFactorial.GraphGuards

/-! The exact stable graph saddle scale at the cusp-dominated endpoint. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.Analysis WP.RandomGeometry
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.StableGenusGamma
open WP.V5.Stage1.SourceFactorial WP.V5.Stage1.NormalizedRadius
open scoped Topology BigOperators

/-- The inverse width of the actual stable genus factor at the original
parent saddle has the same endpoint scale as the parent. The genus deficit
and all markings are the ones fixed by the printed Euler relation. -/
theorem actual_fixed_graph_inverse_sigma_endpoint
    (h₀ k σ u v w c : ℕ) (p : Fin w → ℕ) (hc : c=1 ∨ c=2) (hw : 1 ≤ w)
    (hslots : (∑ i,p i)+u+2*v+2*σ=k) (hconnected : u+v+w+c ≤ k-σ+1)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop) :
    let δ := fixedGraphGenusDeficit h₀ k σ (u+v+w) c
    let H := fun m => totalComplexity w (gs m-δ) p
    let x := fun m => primitiveSaddleX (gs m) (ns m)
    Tendsto (fun m => (Real.sqrt ((H m:ℝ)*euler Psi (x m)))⁻¹ /
      ((1-x m/xCritical)/Real.sqrt (gs m))) atTop
      (𝓝 (Real.sqrt (5/2:ℝ))⁻¹) := by
  intro δ H x
  let D := 2*(h₀:ℝ)+(k:ℝ)-2*(c:ℝ)+1-(u:ℝ)
  have hSize := hg.eventually_ge_atTop (2*δ+3*w+2)
  have hComplexity : ∀ᶠ m in atTop, (H m:ℝ) = 2*(gs m:ℝ)-(1+D) ∧ 2 ≤ gs m ∧ gs m ≤ H m := by
    filter_upwards [hSize] with m hm
    obtain ⟨hg2,hH,_,_,hEq⟩ := fixed_graph_range_and_deficit h₀ k σ u v w c p hc hw
      hslots hconnected (gs m) hm
    refine ⟨?_,hg2,hH⟩
    have hReal : (complexity (gs m) 1:ℝ)-(H m:ℝ) = D := by
      have he := congrArg (fun z : ℤ => (z : ℝ)) hEq
      push_cast at he
      exact he
    rw [primitive_complexity _ (by omega)] at hReal
    linarith
  have hCast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hg
  have hD := hCast.const_div_atTop (1+D)
  have hRatio : Tendsto (fun m => (H m:ℝ)/(gs m:ℝ)) atTop (𝓝 2) := by
    have hh := tendsto_const_nhds (x := (2:ℝ)) |>.sub hD
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hComplexity] with m hm
    have hn : (gs m:ℝ) ≠ 0 := by exact_mod_cast (show gs m ≠ 0 by omega)
    change 2-(1+D)/(gs m:ℝ) = (H m:ℝ)/(gs m:ℝ)
    rw [hm.1,sub_div,mul_div_cancel_right₀ _ hn]
  have hX := leading_parent_saddle_eventual_spec gs ns hg hd
  have hNear := parent_saddle_tendsto gs ns x hg hd hX
  have hVar := (hNear.mono_right nhdsWithin_le_nhds).mul
    (varianceScale_critical_tendsto.comp hNear)
  rw [mul_div_cancel₀ _ xCritical_pos_parameter.ne'] at hVar
  have hNormalization := hRatio.mul hVar
  rw [show (2:ℝ)*(5/4)=5/2 by norm_num] at hNormalization
  have hL := hNormalization.sqrt.inv₀ (Real.sqrt_pos.mpr (by norm_num : 0 < (5/2:ℝ))).ne'
  apply hL.congr'
  filter_upwards [hComplexity,hX] with m hm hx
  let ε := 1-x m/xCritical
  let τ := Real.sqrt ((H m:ℝ)*euler Psi (x m))
  have hgpos : 0 < (gs m:ℝ) := by exact_mod_cast (show 0 < gs m by omega)
  have hHpos : 0 < (H m:ℝ) := by exact_mod_cast (show 0 < H m by omega)
  have hε : 0 < ε := critical_gap_pos _ hx.1.2
  have hVarPos : 0 < euler Psi (x m) :=
    mul_pos hx.1.1 (Psi_deriv_pos_interior _ ⟨hx.1.1.le,hx.1.2⟩)
  have hτ : 0 < τ := Real.sqrt_pos.mpr (mul_pos hHpos hVarPos)
  have hSquare : (τ*ε/Real.sqrt (gs m))^2 =
      ((H m:ℝ)/(gs m:ℝ)) * (x m*varianceScale (x m)) := by
    rw [div_pow,mul_pow,Real.sq_sqrt hgpos.le,
      show τ^2 = (H m:ℝ)*euler Psi (x m) from Real.sq_sqrt (mul_pos hHpos hVarPos).le]
    unfold varianceScale ε euler
    field_simp [hgpos.ne']
  change (Real.sqrt (((H m:ℝ)/(gs m:ℝ))*(x m*varianceScale (x m))))⁻¹ =
    τ⁻¹ / (ε/Real.sqrt (gs m))
  rw [← hSquare,Real.sqrt_sq (by positivity : 0 ≤ τ*ε/Real.sqrt (gs m))]
  field_simp [hτ.ne',hε.ne',(Real.sqrt_pos.mpr hgpos).ne']

end WP.V5.Stage1.CuspEndpoint
