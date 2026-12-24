import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.PointMass
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.PsiScale
import Papers.WP.Proof.Coefficients.V5EndpointRoot.ActualSaddle
import Papers.WP.Proof.Combinatorics.DenseLeadingEndpoint.Sequential
import Papers.WP.Proof.RandomGeometry.V5Dense.SignedParentShift.RootCoefficients

/-! Fixed cap shifts of the two actual parent markings in Appendix U. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry
open EndpointRoot SignedParentShift BoundaryGraph
open scoped Topology

private theorem dense_limit_one (F : ℕ → ℕ → ℝ)
    (h : ∀ n : ℕ → ℕ, DenseGrowth n → Tendsto (fun g => F g (n g)) atTop (𝓝 1))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop atTop) :
    Tendsto (fun j => F (gs j) (ns j)) atTop (𝓝 1) := by
  have ht := WP.V5.DenseLeading.dense_sequential_transfer (univ : Set Unit) () (mem_univ _)
    (fun g n _ => F g n-1) (fun n hn _ _ => by simpa only [sub_self] using (h n hn).sub_const 1)
    gs ns hg hd (fun _ => ()) (fun _ => mem_univ _)
  simpa only [sub_add_cancel,zero_add] using ht.add_const 1

private theorem cap_shift_power {x : ℝ} (hx : x ≠ 0) {a n : ℕ} (h : a+1 ≤ n) :
    x^((a:ℤ)-1)*x^(n-a)=x^(n-1) := by
  rw [← zpow_natCast x (n-a),← zpow_natCast x (n-1),← zpow_add₀ hx]
  congr 1
  omega

private theorem single_mark_mass_ratio (P : PsiTheory) (g n a : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) (ha : a+1 ≤ n) :
    let x := primitiveSaddleX g n
    cuspMass P g 1 (n-a) x / cuspMass P g 1 (n-1) x =
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-a) /
        (x^((a:ℤ)-1)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  dsimp only
  let x := primitiveSaddleX g n
  let F := markedF P g 1 x
  let B := realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)
  let A := realCoeff (iteratedDeriv 1 (Phi P g)) (n-a)
  have hx := general_planar_saddle_mem g n hg hn
  have hF : F ≠ 0 := (markedF_positive_cusp_weight P g 1 le_rfl (by unfold Stable; omega)
    x ⟨hx.1.le,hx.2⟩).ne'
  have hB : B ≠ 0 := (parent_coefficient_pos P g n hg (by omega)).ne'
  have hz : x^((a:ℤ)-1) ≠ 0 := zpow_ne_zero _ hx.1.ne'
  change (A*x^(n-a)/F)/(B*x^(n-1)/F) = A/(x^((a:ℤ)-1)*B)
  rw [← cap_shift_power hx.1.ne' ha]
  field_simp [hF,hB,hz,hx.1.ne']
  simp only [x]
  ring

private theorem two_mark_mass_ratio (P : PsiTheory) (g n a : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) (ha : a+1 ≤ n) :
    let x := primitiveSaddleX g n
    cuspMass P g 2 (n-a) x / cuspMass P g 1 (n-1) x =
      (realCoeff (iteratedDeriv 2 (Phi P g)) (n-a) /
        ((n:ℝ)*x^((a:ℤ)-2)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))) /
        ((markedF P g 2 x / markedF P g 1 x) / ((n:ℝ)/x)) := by
  dsimp only
  let x := primitiveSaddleX g n
  let A := realCoeff (iteratedDeriv 2 (Phi P g)) (n-a)
  let B := realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)
  let F := markedF P g 1 x
  let H := markedF P g 2 x
  have hx := general_planar_saddle_mem g n hg hn
  have hx₀ : x ≠ 0 := hx.1.ne'
  have hF : F ≠ 0 := (markedF_positive_cusp_weight P g 1 le_rfl (by unfold Stable; omega)
    x ⟨hx.1.le,hx.2⟩).ne'
  have hH : H ≠ 0 := (markedF_positive_cusp_weight P g 2 (by decide) (by unfold Stable; omega)
    x ⟨hx.1.le,hx.2⟩).ne'
  have hB : B ≠ 0 := (parent_coefficient_pos P g n hg (by omega)).ne'
  have hz : x^((a:ℤ)-2) ≠ 0 := zpow_ne_zero _ hx₀
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hshift : x^((a:ℤ)-2)*x=x^((a:ℤ)-1) := by
    calc
      _ = x^((a:ℤ)-2)*x^(1:ℤ) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ hx₀]; congr 1; omega
  change (A*x^(n-a)/H)/(B*x^(n-1)/F) =
    (A/((n:ℝ)*x^((a:ℤ)-2)*B))/((H/F)/((n:ℝ)/x))
  rw [← cap_shift_power hx₀ ha,← hshift]
  field_simp [hF,hH,hB,hz,hN,hx₀]

/-- At the exact parent saddle, either actual marking and any fixed cap
shift preserve the original parent local mass. Arbitrary simultaneous
integer sequences are allowed, including the forward coefficient shifts. -/
theorem actual_marked_parent_mass_ratio_endpoint (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop atTop)
    (c a : ℕ) (hc : c=1 ∨ c=2) :
    let x := fun j => primitiveSaddleX (gs j) (ns j)
    Tendsto (fun j => cuspMass P (gs j) c (ns j-a) (x j) /
      cuspMass P (gs j) 1 (ns j-1) (x j)) atTop (𝓝 1) := by
  dsimp only
  have hn := cusp_count_tendsto gs ns hg hd
  have hnn := tendsto_natCast_atTop_iff.mp hn
  have hBasics := (hg.eventually_ge_atTop 1).and
    (hnn.eventually_ge_atTop (max 2 (a+1)))
  rcases hc with rfl | rfl
  · have hL := dense_limit_one (fun g n => realCoeff (iteratedDeriv 1 (Phi P g)) (n-a) /
      (primitiveSaddleX g n ^ ((a:ℤ)-1)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)))
      (fun n h => one_mark_root_coefficient P n h a) gs ns hg hd
    apply hL.congr'
    filter_upwards [hBasics] with j hj
    exact (single_mark_mass_ratio P _ _ a hj.1 ((le_max_left _ _).trans hj.2)
      ((le_max_right _ _).trans hj.2)).symm
  · have hL := dense_limit_one (fun g n => realCoeff (iteratedDeriv 2 (Phi P g)) (n-a) /
      ((n:ℝ)*primitiveSaddleX g n ^ ((a:ℤ)-2)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)))
      (fun n h => two_mark_root_coefficient P n h a) gs ns hg hd
    have hD := root_derivative_at_primitive_saddle P gs ns hg hnn
    have hRatio := hL.div hD (by norm_num : (1:ℝ) ≠ 0)
    rw [div_self (by norm_num : (1:ℝ) ≠ 0)] at hRatio
    apply hRatio.congr'
    filter_upwards [hBasics] with j hj
    exact (two_mark_mass_ratio P _ _ a hj.1 ((le_max_left _ _).trans hj.2)
      ((le_max_right _ _).trans hj.2)).symm

/-- The limiting constant on the exact ε/√g scale is unchanged by a
second marking and by every fixed cap shift. -/
theorem actual_marked_parent_mass_endpoint (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop atTop)
    (c a : ℕ) (hc : c=1 ∨ c=2) :
    let x := fun j => primitiveSaddleX (gs j) (ns j)
    let ε := fun j => 1 - x j/xCritical
    Tendsto (fun j => cuspMass P (gs j) c (ns j-a) (x j) / (ε j / Real.sqrt (gs j)))
      atTop (𝓝 ((1/Real.sqrt (2*Real.pi))/Real.sqrt (5/2:ℝ))) := by
  dsimp only
  have hParent := actual_parent_saddle_mass_endpoint P gs ns hg hd
  have h := (actual_marked_parent_mass_ratio_endpoint P gs ns hg hd c a hc).mul hParent
  simp only [one_mul] at h
  apply h.congr'
  have hn := tendsto_natCast_atTop_iff.mp (cusp_count_tendsto gs ns hg hd)
  filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 2] with j hgj hnj
  let x := primitiveSaddleX (gs j) (ns j)
  have hx := general_planar_saddle_mem (gs j) (ns j) hgj hnj
  have hF := markedF_positive_cusp_weight P (gs j) 1 le_rfl (by unfold Stable; omega)
    x ⟨hx.1.le,hx.2⟩
  have hpos : 0 < cuspMass P (gs j) 1 (ns j-1) x :=
    div_pos (mul_pos (parent_coefficient_pos P (gs j) (ns j) hgj (by omega)) (pow_pos hx.1 _)) hF
  rw [← mul_div_assoc,div_mul_cancel₀ _ hpos.ne']

/-- At the same physical saddle the second marking changes the model mean
by one `Ψ(x)` term, negligible on the parent local-limit scale. -/
theorem actual_second_mark_model_shift_negligible (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop atTop) :
    let x := fun j => primitiveSaddleX (gs j) (ns j)
    let σ := fun j => Real.sqrt ((complexity (gs j) 1:ℝ)*euler Psi (x j))
    Tendsto (fun j => ((complexity (gs j) 2:ℝ)*Psi (x j) -
      (complexity (gs j) 1:ℝ)*Psi (x j)) / σ j) atTop (𝓝 0) := by
  dsimp only
  let x := fun j => primitiveSaddleX (gs j) (ns j)
  let σ := fun j => Real.sqrt ((complexity (gs j) 1:ℝ)*euler Psi (x j))
  let ε := fun j => 1 - x j/xCritical
  have hn := tendsto_natCast_atTop_iff.mp (cusp_count_tendsto gs ns hg hd)
  have hx : ∀ᶠ j in atTop, x j ∈ Ioo (0:ℝ) xCritical ∧
      (2*(gs j:ℝ)-1)*Psi (x j) = (ns j:ℝ)-1 := by
    filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 2] with j hgj hnj
    exact literal_parent_saddle_spec (gs j) (ns j) hgj (by exact_mod_cast hnj)
  have hP := critical_Psi_epsilon_tendsto.comp (parent_saddle_tendsto gs ns x hg hd hx)
  have hG := Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hg)
  have hInv := actual_parent_inverse_sigma_endpoint gs ns hg hd
  have h := (hP.mul hInv).mul (hG.const_div_atTop (1:ℝ))
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [hx,hg.eventually_ge_atTop 1] with j hj hgj
  have hgR : (1:ℝ) ≤ gs j := by exact_mod_cast hgj
  have hε : 0 < ε j := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hj.1.2)
  have hσ : 0 < σ j := by
    apply Real.sqrt_pos.mpr
    have hComp : 0 < (complexity (gs j) 1:ℝ) := by rw [primitive_complexity _ hgj]; linarith
    exact mul_pos hComp (mul_pos hj.1.1 (Psi_deriv_pos_interior _ ⟨hj.1.1.le,hj.1.2⟩))
  have hG₀ : 0 < Real.sqrt (gs j) := Real.sqrt_pos.mpr (by linarith)
  have hc : complexity (gs j) 2 = complexity (gs j) 1 + 1 := by unfold complexity; omega
  change (Psi (x j)*ε j)*((σ j)⁻¹/(ε j/Real.sqrt (gs j)))*(1/Real.sqrt (gs j)) =
    ((complexity (gs j) 2:ℝ)*Psi (x j) - (complexity (gs j) 1:ℝ)*Psi (x j)) / σ j
  rw [hc,Nat.cast_add,Nat.cast_one]
  field_simp [hε.ne',hσ.ne',hG₀.ne']
  ring

end WP.V5.Stage1.CuspEndpoint
