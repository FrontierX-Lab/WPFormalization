import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.SaddleCoordinates
import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.CoefficientTransfer
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Normalization
import Papers.WP.Proof.Analysis.V5NormalizedRadius.VarianceRadiusScale
import Papers.WP.Proof.Marked.LogGrowth

/-! The point-mass normalization at the actual parent saddle reaches the
critical endpoint at the Appendix U scale ε / √g. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter
open scoped Topology

namespace WP.V5.Stage1.CuspEndpoint
open WP.Analysis WP.RandomGeometry WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient
open WP.V5.Stage1.NormalizedRadius

/-- The actual parent saddle, with no condition on a finite initial
segment of the diverging sequences. -/
private theorem parent_saddle_eventual_spec (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop) :
    ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j) ∈ Ioo (0 : ℝ) xCritical ∧
      (2 * (gs j : ℝ) - 1) * Psi (primitiveSaddleX (gs j) (ns j)) = (ns j : ℝ) - 1 := by
  filter_upwards [hg.eventually_ge_atTop 1,(cusp_count_tendsto gs ns hg hd).eventually_ge_atTop 2]
    with j hg0 hn0
  exact literal_parent_saddle_spec (gs j) (ns j) hg0 (by exact_mod_cast hn0)

private theorem parent_cusp_index_tendsto (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop) :
    Tendsto (fun j => ((ns j - 1 : ℕ) : ℝ)) atTop atTop := by
  have hn := cusp_count_tendsto gs ns hg hd
  apply (tendsto_atTop_add_const_right _ (-1 : ℝ) hn).congr'
  filter_upwards [hn.eventually_ge_atTop 1] with j hj
  rw [Nat.cast_sub (by exact_mod_cast hj),Nat.cast_one,sub_eq_add_neg]

/-- The reciprocal of the exact parent standard deviation, divided by
`ε / √g`, converges to the positive constant `1 / √(5/2)`. -/
theorem actual_parent_inverse_sigma_endpoint (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop) :
    let x := fun j => primitiveSaddleX (gs j) (ns j)
    let ε := fun j => 1 - x j / xCritical
    let σ := fun j => Real.sqrt ((complexity (gs j) 1 : ℝ) * euler Psi (x j))
    Tendsto (fun j => (σ j)⁻¹ / (ε j / Real.sqrt (gs j))) atTop (𝓝 (Real.sqrt (5/2 : ℝ))⁻¹) := by
  dsimp only
  let x := fun j => primitiveSaddleX (gs j) (ns j)
  let ε := fun j => 1 - x j / xCritical
  let σ := fun j => Real.sqrt ((complexity (gs j) 1 : ℝ) * euler Psi (x j))
  have hx := parent_saddle_eventual_spec gs ns hg hd
  have hNear := parent_saddle_tendsto gs ns x hg hd hx
  have hVar := (hNear.mono_right nhdsWithin_le_nhds).mul
    (varianceScale_critical_tendsto.comp hNear)
  rw [mul_div_cancel₀ _ xCritical_pos_parameter.ne'] at hVar
  have hG := (genus_correction_tendsto gs hg).const_mul (2 : ℝ)
  rw [mul_one] at hG
  have hZ := hG.mul hVar
  rw [show (2 : ℝ) * (5/4) = 5/2 by norm_num] at hZ
  have hNorm := hZ.sqrt.inv₀ (Real.sqrt_pos.mpr (by norm_num : 0 < (5/2 : ℝ))).ne'
  apply hNorm.congr'
  filter_upwards [hx,hg.eventually_ge_atTop 1] with j hj hg0
  have hgr : (1 : ℝ) ≤ gs j := by exact_mod_cast hg0
  have hgp : 0 < (gs j : ℝ) := zero_lt_one.trans_le hgr
  have hε : 0 < ε j := critical_gap_pos _ hj.1.2
  have hPos : 0 < (complexity (gs j) 1 : ℝ) := by rw [primitive_complexity _ hg0]; linarith
  have hv : 0 < euler Psi (x j) := mul_pos hj.1.1 (Psi_deriv_pos_interior _ ⟨hj.1.1.le,hj.1.2⟩)
  have hσ : 0 < σ j := Real.sqrt_pos.mpr (mul_pos hPos hv)
  have hSqrt : (σ j * ε j / Real.sqrt (gs j))^2 =
      2 * ((2 * (gs j : ℝ) - 1) / (2 * (gs j : ℝ))) * (x j * varianceScale (x j)) := by
    rw [div_pow,mul_pow,Real.sq_sqrt hgp.le,show (σ j)^2 =
      (complexity (gs j) 1 : ℝ) * euler Psi (x j) from Real.sq_sqrt (mul_pos hPos hv).le,
      primitive_complexity _ hg0]
    unfold varianceScale ε euler
    field_simp [hgp.ne']
  change (Real.sqrt (2 * ((2 * (gs j : ℝ) - 1) / (2 * (gs j : ℝ))) *
      (x j * varianceScale (x j))))⁻¹ = (σ j)⁻¹ / (ε j / Real.sqrt (gs j))
  rw [← hSqrt, Real.sqrt_sq (by positivity : 0 ≤ σ j * ε j / Real.sqrt (gs j))]
  field_simp [hσ.ne',hε.ne',(Real.sqrt_pos.mpr hgp).ne']

/-- The literal parent coefficient point mass has the exact positive
leading constant on the ε/√g scale. -/
theorem actual_parent_saddle_mass_endpoint (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop) :
    let x := fun j => primitiveSaddleX (gs j) (ns j)
    let ε := fun j => 1 - x j / xCritical
    Tendsto (fun j => cuspMass P (gs j) 1 (ns j - 1) (x j) / (ε j / Real.sqrt (gs j)))
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi)) / Real.sqrt (5/2 : ℝ))) := by
  dsimp only
  let x := fun j => primitiveSaddleX (gs j) (ns j)
  let ε := fun j => 1 - x j / xCritical
  let σ := fun j => Real.sqrt ((complexity (gs j) 1 : ℝ) * euler Psi (x j))
  let m := fun j => min (complexity (gs j) 1 : ℝ) ((ns j - 1 : ℕ) : ℝ)
  let a (j : ℕ) := σ j * cuspMass P (gs j) 1 (ns j - 1) (x j)
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have hx := parent_saddle_eventual_spec gs ns hg hd
  have hn := cusp_count_tendsto gs ns hg hd
  have hm : Tendsto m atTop atTop :=
    tendsto_inf_atTop atTop ((complexity_real_tendsto_atTop 1).comp hg)
      (parent_cusp_index_tendsto gs ns hg hd)
  obtain ⟨C,κ,M,_,hκ,_,hApprox⟩ := quantitative_cusp_local P 1 (by norm_num)
  have hRate : Tendsto (fun j => C * (m j)^(-κ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((tendsto_rpow_neg_atTop hκ).comp hm).const_mul C
  have hCentered : Tendsto a atTop (𝓝 c) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun j => norm_nonneg (a j - c))) ?_ hRate
    filter_upwards [hx,hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 1,hm.eventually_ge_atTop M]
      with j hj hgj hnj hMj
    have hc : (complexity (gs j) 1 : ℝ) * Psi (x j) = ((ns j - 1 : ℕ) : ℝ) := by
      rw [primitive_complexity _ hgj,hj.2,Nat.cast_sub (by exact_mod_cast hnj),Nat.cast_one]
    have hM' : M ≤ min (complexity (gs j) 1 : ℝ) ((complexity (gs j) 1 : ℝ) * Psi (x j)) := by
      rw [hc]
      exact hMj
    have hLocal := hApprox (gs j) (x j) hj.1 hM' ((ns j - 1 : ℕ) : ℤ)
    simpa only [hc,Int.natCast_nonneg,ite_true,Int.toNat_natCast,
      Int.cast_natCast,sub_self,zero_pow (by norm_num : (2 : ℕ) ≠ 0),neg_zero,zero_div,
      Real.exp_zero,Real.norm_eq_abs,m,a,c,σ,Real.rpow_eq_pow] using hLocal
  have hL := hCentered.mul (actual_parent_inverse_sigma_endpoint gs ns hg hd)
  rw [← div_eq_mul_inv] at hL
  apply hL.congr'
  filter_upwards [hx,hg.eventually_ge_atTop 1] with j hj hg0
  have hPos : 0 < (complexity (gs j) 1 : ℝ) := by
    rw [primitive_complexity _ hg0]
    have hgr : (1 : ℝ) ≤ gs j := by exact_mod_cast hg0
    linarith
  have hv : 0 < euler Psi (x j) := mul_pos hj.1.1 (Psi_deriv_pos_interior _ ⟨hj.1.1.le,hj.1.2⟩)
  have hσ : σ j ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hPos hv)).ne'
  change (σ j * cuspMass P (gs j) 1 (ns j - 1) (x j)) *
      ((σ j)⁻¹ / (ε j / Real.sqrt (gs j))) =
    cuspMass P (gs j) 1 (ns j - 1) (x j) / (ε j / Real.sqrt (gs j))
  rw [← mul_div_assoc, mul_comm (σ j), mul_assoc, mul_inv_cancel₀ hσ, mul_one]

section ActualClassified
open WP.External WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.ActualBoundaryGraph
universe u v

/-- Uniform ε/√g upper point-mass bound for the actual classified WP
numerator, over the full joint physical boundary box and every admissible
cusp shift. The denominator is the evaluation of that very same series. -/
theorem classified_endpoint_point_mass_le (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w d : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hp : ∀ i, 1 ≤ p i) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop →
      ∀ᶠ j in atTop, ∀ a₀ : ℕ, a₀ ≤ ns j →
        ∀ (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
          (∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0 : ℝ) L₀) →
          let x := primitiveSaddleX (gs j) (ns j)
          let Q := classifiedGraphSeries P G b w (gs j - d) q p Lc Ls
          let V := classifiedGraphValue P G b w (gs j - d) q p Lc Ls x
          PowerSeries.coeff (ns j - a₀) Q * x^(ns j - a₀) / V ≤
            C * ((1 - x / xCritical) / Real.sqrt (gs j)) := by
  obtain ⟨K,M,hK,_,hTransfer⟩ := classified_parent_coefficient_transfer P G b w q p hq hp L₀ hL₀
  let c := (1 / Real.sqrt (2 * Real.pi)) / Real.sqrt (5/2 : ℝ)
  let A := |c| + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hAc : c < A := (le_abs_self c).trans_lt (lt_add_one _)
  refine ⟨K * A,mul_pos hK hA,?_⟩
  intro gs ns hg hd
  let x := fun j => primitiveSaddleX (gs j) (ns j)
  have hGen : Tendsto (fun j => 2 * (gs j : ℝ) - 1) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ (-1 : ℝ)
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hg).const_mul_atTop (by norm_num))
  have hSize := (tendsto_inf_atTop atTop hGen (parent_cusp_index_tendsto gs ns hg hd)).eventually_ge_atTop M
  have hMass := (actual_parent_saddle_mass_endpoint P gs ns hg hd).eventually (eventually_lt_nhds hAc)
  filter_upwards [parent_saddle_eventual_spec gs ns hg hd, hg.eventually_ge_atTop (2*d+(b+w)+16),
    (cusp_count_tendsto gs ns hg hd).eventually_ge_atTop 1, hSize, hMass] with j hj hgj hnj hSizej hMassj
  intro a₀ ha₀ Lc Ls hLc hLs
  dsimp only
  let Q := classifiedGraphSeries P G b w (gs j - d) q p Lc Ls
  let V := classifiedGraphValue P G b w (gs j - d) q p Lc Ls (x j)
  let F := markedF P (gs j) 1 (x j)
  let B := realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j - 1)
  let t := (1 - x j / xCritical) / Real.sqrt (gs j)
  have hx : x j ∈ Ioo (0 : ℝ) xCritical := hj.1
  have hgs1 : 1 ≤ gs j := by omega
  have hns1 : 1 ≤ ns j := by exact_mod_cast hnj
  have ht : 0 < t :=
    div_pos (critical_gap_pos _ hx.2) (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < gs j by omega)))
  have hParentBound : cuspMass P (gs j) 1 (ns j - 1) (x j) ≤ A * t :=
    (div_le_iff₀ ht).mp hMassj.le
  have hF : 0 < F := marked_real_positive P (gs j) 1 (by norm_num) (x j) hx
  have hB : 0 < B := marked_coefficient_pos P (gs j) 1 _ (by norm_num) (by unfold WP.Stable; omega)
  have hV0 : 0 ≤ V := by
    unfold V
    rw [← joined_value_identification]
    exact (allocated_boundary_value_sandwich P G (joinedDegrees q p) _ _
      (joinedDegrees_positive q p hq hp)
      (fun i s => (joinedLengths_box q p Lc Ls L₀ hLc hLs i s).1) _ ⟨hx.1.le,hx.2⟩).1
  change PowerSeries.coeff (ns j - a₀) Q * (x j)^(ns j - a₀) / V ≤ K * A * t
  by_cases hV : 0 < V
  · have h := (hTransfer (gs j) d a₀ (ns j) Lc Ls hLc hLs hgj ha₀ hSizej).2
    change PowerSeries.coeff (ns j - a₀) Q / B ≤ K * (x j)^((a₀ : ℤ)-1) * (V/F) at h
    have hm := (div_le_iff₀ hB).mp h
    calc
      _ ≤ (K * (x j)^((a₀ : ℤ)-1) * (V/F) * B) * (x j)^(ns j - a₀) / V :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (pow_nonneg hx.1.le _)) hV.le
      _ = K * cuspMass P (gs j) 1 (ns j - 1) (x j) := by
        rw [← index_power_identity _ hx.1.ne' _ _ hns1 ha₀]
        change K * ((x j)^(ns j - 1) / (x j)^(ns j - a₀)) * (V/F) * B *
          (x j)^(ns j - a₀) / V = K * (B * (x j)^(ns j - 1) / F)
        field_simp [hV.ne',hF.ne',hx.1.ne']
      _ ≤ K * A * t := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hParentBound hK.le
  · rw [le_antisymm (le_of_not_gt hV) hV0,div_zero]
    positivity

end ActualClassified
end WP.V5.Stage1.CuspEndpoint
