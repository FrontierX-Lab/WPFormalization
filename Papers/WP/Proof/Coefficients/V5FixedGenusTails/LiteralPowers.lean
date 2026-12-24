import Papers.WP.Proof.Coefficients.V5FixedGenusTails.Numerical

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.FixedGenusTails
open Filter WP.External
open scoped Topology

lemma successor_index_power_ratio (β : ℝ) :
    Tendsto (fun j : ℕ => Real.rpow (((j : ℝ)+1)/(j : ℝ)) β) atTop (𝓝 1) := by
  have hinv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  simp only [add_zero] at hsum
  have hratio : Tendsto (fun j : ℕ => ((j : ℝ)+1)/(j : ℝ)) atTop (𝓝 1) := by
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    field_simp
  simpa only [Real.rpow_eq_pow,Function.comp_def,Real.one_rpow] using
    (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp hratio

/-- Literal j-powers in the paper, rather than the harmless successor-index
normalization used to keep the finite prefix total. -/
theorem literal_fixed_genus_coefficient_asymptotics (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : ℕ,
      Tendsto (fun j : ℕ => realCoeff (iteratedDeriv p (Phi P g)) j * xCritical^j /
          Real.rpow (j : ℝ) ((5*(g : ℝ)-7)/2+p))
        atTop (𝓝 (B/xCritical^p)) := by
  obtain ⟨B,hB,hlimit⟩ := numerical_all_markings_common_constant P G g
  refine ⟨B,hB,?_⟩
  intro p
  let β : ℝ := (5*(g : ℝ)-5)/2+p-1
  have hexp : β = (5*(g : ℝ)-7)/2+p := by dsimp only [β];ring
  have hprod := (hlimit p).mul (successor_index_power_ratio β)
  simp only [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hjs : 0 < (j : ℝ)+1 := by positivity
  have hpj : (j : ℝ)^β ≠ 0 := (Real.rpow_pos_of_pos hjp β).ne'
  have hpjs : ((j : ℝ)+1)^β ≠ 0 := (Real.rpow_pos_of_pos hjs β).ne'
  change (realCoeff (iteratedDeriv p (Phi P g)) j * xCritical^j /
    Real.rpow ((j : ℝ)+1) β) * Real.rpow (((j : ℝ)+1)/(j : ℝ)) β = _
  rw [← hexp]
  simp only [Real.rpow_eq_pow]
  rw [Real.div_rpow hjs.le hjp.le]
  field_simp

end WP.V5.Stage1.FixedGenusTails
