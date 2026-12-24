import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.ErrorConvergence
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.FourMap

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.V5.PolynomialRemainder
open WP.Majorant WP.V5.PolynomialCertificate.Completion WP.V5.Task2.HigherOrder.Remaining PowerSeries

def linearImplicitMap (F K : PowerSeries ℝ) (i : Fin 4) : MV :=
  if i=0 then axis (F-PowerSeries.C (constantCoeff F))+axis K*(MvPowerSeries.C (constantCoeff F)+MvPowerSeries.X (some 0)) else 0

lemma axis_variable_linear (f : PowerSeries ℝ) (l : Fin 4) :
    MvPowerSeries.coeff (Finsupp.single (some l) 1) (axis f)=0 := by
  apply axis_coeff_zero
  rintro ⟨n,h⟩
  have hh := congrArg (fun α : MVIndex => α (some l)) h
  simp at hh

lemma scalar_linear_resolvent_analytic (F K : PowerSeries ℝ) (hF : psPositive F) (hK : psPositive K)
    (hK0 : constantCoeff K=0) (r : ℝ) (hr : 0<r) (hFs : scalarSummable F r) (hKs : scalarSummable K r) :
    SeriesAnalyticNearZero (F*(1-K)⁻¹) ∧
      ∃ C B : ℝ, 0<C ∧ 0<B ∧ ∀ n, 0≤PowerSeries.coeff n (F*(1-K)⁻¹) ∧
        PowerSeries.coeff n (F*(1-K)⁻¹) ≤ C*B^n := by
  have hF0 : 0≤constantCoeff F := by simpa only [←PowerSeries.coeff_zero_eq_constantCoeff] using hF 0
  have hFc := remove_constant_positive F hF
  have hΦp (i : Fin 4) : mvPositive (linearImplicitMap F K i) := by
    by_cases hi : i=0
    · rw [linearImplicitMap,ite_eq_left hi]
      exact mvPositive_add (axis_positive _ hFc) (mvPositive_mul (axis_positive K hK)
        (mvPositive_add (mvPositive_C _ hF0) (mvPositive_X _)))
    · rw [linearImplicitMap,ite_eq_right hi]
      simpa only [map_zero] using mvPositive_C 0 le_rfl
  have hΦ0 (i : Fin 4) : MvPowerSeries.coeff 0 (linearImplicitMap F K i)=0 := by
    change MvPowerSeries.constantCoeff (linearImplicitMap F K i)=0
    by_cases hi : i=0
    · rw [linearImplicitMap,ite_eq_left hi]
      rw [map_add,map_mul,axis_constant,axis_constant,hK0,zero_mul,add_zero,map_sub,PowerSeries.constantCoeff_C,sub_self]
    · rw [linearImplicitMap,ite_eq_right hi,map_zero]
  have hΦtri (i l : Fin 4) (_hil : i.val≤l.val) :
      MvPowerSeries.coeff (Finsupp.single (some l) 1) (linearImplicitMap F K i)=0 := by
    by_cases hi : i=0
    · simp [linearImplicitMap,hi,map_add,axis_variable_linear,mvLinear_mul,axis_constant,hK0]
    · simp [linearImplicitMap,hi]
  have hΦs (i : Fin 4) : mvSummable (linearImplicitMap F K i) r := by
    by_cases hi : i=0
    · rw [linearImplicitMap,ite_eq_left hi]
      exact mvSummable_add (scalarSummable_sub hFs (scalarSummable_C _ r))
        (mvSummable_mul hKs (mvSummable_add (mvSummable_C _ r) (mvSummable_X _ r))
          (axis_positive K hK) (mvPositive_add (mvPositive_C _ hF0) (mvPositive_X _)) hr.le)
    · rw [linearImplicitMap,ite_eq_right hi]
      simpa only [map_zero] using mvSummable_C 0 r
  obtain ⟨U,hU0,hfixed,_hunique,hU,C,ρ,hC,hρ,hbound,_hsum,_hdom⟩ :=
    analytic_majorant_proof 4 (linearImplicitMap F K) hΦp hΦ0 hΦtri ⟨r,hr,hΦs⟩
  have haxis (f : PowerSeries ℝ) : mvSubstitution U hU0 (axis f)=f := by
    unfold mvSubstitution axis
    rw [MvPowerSeries.substAlgHom_apply,PowerSeries.subst_toMvPowerSeries]
    · exact PowerSeries.X_subst f
    · exact MvPowerSeries.hasSubst_of_constantCoeff_zero (a := argumentSeries U)
        (by intro s; change constantCoeff (argumentSeries U s)=0; rw [←PowerSeries.coeff_zero_eq_constantCoeff]; exact argumentSeries_zero U hU0 s)
  have hUseries : U 0=F-PowerSeries.C (constantCoeff F)+K*(PowerSeries.C (constantCoeff F)+U 0) := by
    ext n
    rw [hfixed 0 n,←mvSubstitution_coeff _ U hU0 n]
    simp only [linearImplicitMap,ite_true,map_add,map_mul,map_sub,haxis,mvSubstitution_C,mvSubstitution_X,argumentSeries]
  let R := PowerSeries.C (constantCoeff F)+U 0
  have hR : R=F*(1-K)⁻¹ := by
    have hunit : MvPowerSeries.constantCoeff (1-K)≠0 := by
      change PowerSeries.constantCoeff (1-K)≠0
      simp [hK0]
    apply (MvPowerSeries.eq_mul_inv_iff_mul_eq hunit).2
    dsimp [R]
    linear_combination hUseries
  have hRp : psPositive R := psPositive_add (psPositive_C _ hF0) (hU 0)
  have hRb (n : ℕ) : ‖PowerSeries.coeff n R‖ ≤ (C+constantCoeff F)*ρ⁻¹^n := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hRp n)]
    by_cases hn : n=0
    · subst n
      dsimp [R]
      rw [map_add,PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.constantCoeff_C]
      have hz : constantCoeff (U 0)=0 := by rw [←PowerSeries.coeff_zero_eq_constantCoeff]; exact hU0 0
      rw [hz,pow_zero,mul_one]
      linarith
    · simp only [R,map_add,PowerSeries.coeff_C,ite_eq_right hn,zero_add]
      exact (hbound 0 n).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (inv_nonneg.mpr hρ.le) n))
  have hgeo := geometric_series_analytic R (C+constantCoeff F) ρ⁻¹ (by linarith) (inv_pos.mpr hρ) hRb
  rw [←hR]
  exact ⟨⟨(ρ⁻¹)⁻¹,inv_pos.mpr (inv_pos.mpr hρ),hgeo⟩,
    C+constantCoeff F,ρ⁻¹,by linarith,inv_pos.mpr hρ,fun n => ⟨hRp n,
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hRb n)⟩⟩

lemma positive_resolvent_dominates (F K E : PowerSeries ℝ) (hK : psPositive K) (hK0 : constantCoeff K=0)
    (hle : seriesLE E (F+K*E)) : seriesLE E (F*(1-K)⁻¹) := by
  have hD : psPositive (F+K*E-E) := fun n => by
    simp only [map_sub]
    exact sub_nonneg.mpr (hle n)
  have hI := geometric_inverse_nonnegative K hK0 hK
  have he : F*(1-K)⁻¹-E=(1-K)⁻¹*(F+K*E-E) := by
    have hi := PowerSeries.inv_mul_cancel (1-K) (by simp [hK0])
    linear_combination E*hi
  have hp := psPositive_mul hI hD
  intro n
  have hh := hp n
  rw [←he,map_sub] at hh
  linarith

end WP.V5.PolynomialRemainder
