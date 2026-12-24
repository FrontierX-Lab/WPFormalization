import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.CriticalLimit
import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.Source
import Papers.WP.Proof.Coefficients.V5FixedGenusTails.LiteralPowers

/-! Exact normalization of the U.2 finite-genus limits by the real parent series. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Filter Set Real
open scoped Topology BigOperators
universe u v

namespace WP.V5.FixedGenusClassified
open WP WP.External WP.V5.FixedGenusParent WP.V5.Stage1.FixedGenusTails
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.StableGenusGamma

private lemma backward_literal_power_ratio_tendsto (a : ℕ) (γ : ℝ) :
    Tendsto (fun n : ℕ => (((n-a:ℕ):ℝ)/(n:ℝ))^γ) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun n : ℕ => (a:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hr := hconst.sub hsmall
  rw [sub_zero] at hr
  have hratio : Tendsto (fun n : ℕ => ((n-a:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    apply hr.congr'
    filter_upwards [eventually_ge_atTop (max a 1)] with n hn
    have hna := (le_max_left _ _).trans hn
    have hn1 := (le_max_right _ _).trans hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    rw [Nat.cast_sub hna]
    field_simp [hnpos.ne']
  have hcont := continuousAt_rpow_const (1:ℝ) γ (Or.inl (by norm_num))
  simpa only [Function.comp_def,one_rpow] using hcont.tendsto.comp hratio

private lemma shifted_critical_coefficient_limit (F : PowerSeries ℝ) (a : ℕ) (γ L : ℝ)
    (hF : Tendsto (fun n : ℕ => PowerSeries.coeff n F*xCritical^n/(n:ℝ)^γ) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => PowerSeries.coeff (n-a) F*xCritical^(n-a)/(n:ℝ)^γ) atTop (𝓝 L) := by
  have hh := (hF.comp (tendsto_sub_atTop_nat a)).mul (backward_literal_power_ratio_tendsto a γ)
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (a+1)] with n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hnsub : (0:ℝ) < ((n-a:ℕ):ℝ) := by exact_mod_cast (show 0<n-a by omega)
  change PowerSeries.coeff (n-a) F*xCritical^(n-a)/((n-a:ℕ):ℝ)^γ *
    (((n-a:ℕ):ℝ)/(n:ℝ))^γ = _
  rw [div_rpow hnsub.le hnpos.le,div_mul_div_cancel₀ (rpow_pos_of_pos hnsub γ).ne']

/-- Exact scaling by the same parent series in the labelled graph weight.
The only parent asymptotic is the fixed-genus Manin–Zograf coefficient of
`Phi'`, and the shift is kept as the exact power of the critical cusp weight. -/
private theorem critical_actual_parent_scaled_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g a c : ℕ) (F : PowerSeries ℝ) (γ L : ℝ)
    (C : ℝ) (hC : 0 < C)
    (hParent : Tendsto (fun j : ℕ => realCoeff (iteratedDeriv 1 (Phi P g)) j*xCritical^j /
      (j:ℝ)^((5*(g:ℝ)-5)/2)) atTop (𝓝 (C/xCritical)))
    (hF : Tendsto (fun n : ℕ => PowerSeries.coeff n F*xCritical^n/(n:ℝ)^γ) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => ((n:ℝ)*PowerSeries.coeff (n-a) F /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c *
          (n:ℝ)^((5*(g:ℝ)-5)/2+c-1-γ)) atTop (𝓝 (L*xCritical^a/C)) := by
  let β := (5*(g:ℝ)-5)/2
  let D := PowerSeries.mk (fun j => realCoeff (iteratedDeriv 1 (Phi P g)) j)
  have hx := Analysis.xCritical_pos_parameter
  have hD : Tendsto (fun n : ℕ => PowerSeries.coeff n D*xCritical^n/(n:ℝ)^β)
      atTop (𝓝 (C/xCritical)) := by
    simpa only [D,β,PowerSeries.coeff_mk] using hParent
  have hNum := shifted_critical_coefficient_limit F a γ L hF
  have hDen := shifted_critical_coefficient_limit D 1 β (C/xCritical) hD
  have h := (hNum.div hDen (div_ne_zero hC.ne' hx.ne')).mul_const (xCritical^a/xCritical)
  have hLim : L/(C/xCritical)*(xCritical^a/xCritical)=L*xCritical^a/C := by field_simp
  rw [hLim] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (max a 1),actual_parent_coefficient_eventually_positive P G g] with n hn hpos
  have hna := (le_max_left _ _).trans hn
  have hn1 := (le_max_right _ _).trans hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hβ := (rpow_pos_of_pos hnpos β).ne'
  have hγ := (rpow_pos_of_pos hnpos γ).ne'
  have hk : (n:ℝ)*(n:ℝ)^(β+c-1-γ)/(n:ℝ)^c = (n:ℝ)^β/(n:ℝ)^γ := by
    calc
      _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(β+c-1-γ)/(n:ℝ)^(c:ℝ) := by rw [rpow_one,rpow_natCast]
      _ = (n:ℝ)^(1+(β+c-1-γ)-c) := by rw [←rpow_add hnpos, ←rpow_sub hnpos]
      _ = _ := by rw [←rpow_sub hnpos]; congr 1; ring
  have hnorm : ((n:ℝ)*PowerSeries.coeff (n-a) F /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c *
          (n:ℝ)^(β+c-1-γ) =
      (PowerSeries.coeff (n-a) F / realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))*
        ((n:ℝ)*(n:ℝ)^(β+c-1-γ)/(n:ℝ)^c) := by ring
  change ((PowerSeries.coeff (n-a) F*xCritical^(n-a)/(n:ℝ)^γ) /
    (PowerSeries.coeff (n-1) D*xCritical^(n-1)/(n:ℝ)^β))*(xCritical^a/xCritical) = _
  simp only [D,PowerSeries.coeff_mk]
  rw [hnorm,hk,pow_sub₀ xCritical hx.ne' hna,pow_sub₀ xCritical hx.ne' hn1,pow_one]
  field_simp [hx.ne',hβ,hγ,hpos.ne']

/-- The original finite genus allocation coefficient divided by its
same-genus parent, with the exact source power B derived from the genus
and degree equations. The parent constant precedes all boundary choices. -/
theorem actual_fixed_genus_carrier_scaled_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g N h₀ k σ u₀ v₀ w a c : ℕ) (_hc : c=1 ∨ c=2) (hw : 0 < w) (p : Fin w → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hEuler : (N:ℤ)+h₀+k-σ+1=(g:ℤ)+u₀+v₀+w+c) (hSlots : (∑ i, p i)+u₀+2*v₀+2*σ=k)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let I := {j : Fin w → Fin (N+1) // j ∈ stableGenusAllocations w N p}
    let A := (5*(N:ℝ)-5*w)/2 + ∑ i, (p i:ℝ)
    let B := (5*(h₀:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2
    let q := capDegrees u₀ v₀
    ∃ C : ℝ, 0 < C ∧ ∃ D : I → Fin w → ℝ, (∀ j i, 0 < D j i) ∧
      ∀ (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
        (∀ i j, Lc i j ∈ Icc (0:ℝ) L₀) → (∀ i j, Ls i j ∈ Icc (0:ℝ) L₀) →
        Tendsto (fun n : ℕ => ((n:ℝ)*PowerSeries.coeff (n-a)
          (classifiedGraphSeries P G (u₀+v₀) w N q p Lc Ls) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c*(n:ℝ)^B) atTop
          (𝓝 (((∑ j : I, (∏ i, ((∏ l, boundaryFactor y₀ (Ls i l))*(D j i/xCritical^(p i)))*
            Real.Gamma ((5*(j.val i:ℝ)-5)/2+p i))/Real.Gamma A)*
            (∏ i, singleBoundaryValue P G 0 (q i) (Lc i) xCritical))*xCritical^a/C)) := by
  dsimp only
  obtain ⟨C,hC,hCtail⟩ := literal_fixed_genus_coefficient_asymptotics P G g
  have hParent : Tendsto (fun j : ℕ => realCoeff (iteratedDeriv 1 (Phi P g)) j*xCritical^j /
      (j:ℝ)^((5*(g:ℝ)-5)/2)) atTop (𝓝 (C/xCritical)) := by
    have he : (5*(g:ℝ)-7)/2+((1:ℕ):ℝ) = (5*(g:ℝ)-5)/2 := by push_cast; ring
    simpa only [pow_one,he,Real.rpow_eq_pow] using hCtail 1
  obtain ⟨D,hD,hAlloc⟩ := actual_classified_critical_limit P G (u₀+v₀) w N hw (capDegrees u₀ v₀) p
    (capDegrees_positive u₀ v₀) (capDegrees_le_two u₀ v₀) hp L₀ hL₀
  refine ⟨C,hC,D,hD,?_⟩
  intro Lc Ls hLc hLs
  have h := critical_actual_parent_scaled_limit P G g a c
    (classifiedGraphSeries P G (u₀+v₀) w N (capDegrees u₀ v₀) p Lc Ls) _ _ C hC hParent
    (hAlloc Lc Ls hLc hLs)
  have hPower := fixed_genus_carrier_power_identity g N h₀ k σ u₀ v₀ w c p hEuler hSlots
  have he : (5*(g:ℝ)-5)/2+c-1-((5*(N:ℝ)-5*w)/2+(∑ i, (p i:ℝ))-1) =
      (5*(h₀:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2 := by linarith only [hPower]
  simpa only [he] using h

end WP.V5.FixedGenusClassified
