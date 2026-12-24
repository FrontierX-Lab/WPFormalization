import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.MarkedPointMass
import Papers.WP.Proof.Coefficients.V5DenseCapRoot.UniformLimit
import Papers.WP.Proof.Coefficients.V5CapFunctional.Product

/-! The normalized point mass of the leading cusp graph, including its full cap convolution. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v

namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.External WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry
open CapRoot CapFunctional EndpointRoot BoundaryGraph ActualBoundaryGraph GraphCoefficient
open scoped Topology BigOperators

/-- The tilted coefficient of the actual same-WP cap product times the
marked parent series, divided by the product of their evaluated values. -/
def leadingCapRootMass (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g n a c : ℕ) : ℝ :=
  let x := primitiveSaddleX g n
  PowerSeries.coeff (n-a) (capRootSeries P G b p L g c) * x^(n-a) /
    (capProductValue P G b p L x * markedF P g c x)

private theorem cap_value_at_critical_pos (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, L i t ∈ Icc (0 : ℝ) L₀) :
    0 < capProductValue P G b p L xCritical := by
  let y := xCritical/2
  have hy₀ : 0 < y := div_pos xCritical_pos_parameter (by norm_num)
  have hy : y ∈ Ico (0 : ℝ) xCritical := ⟨hy₀.le, by dsimp [y]; linarith [xCritical_pos_parameter]⟩
  let a (j : ℕ) := PowerSeries.coeff j (capProductSeries P G b p L)
  have h₀ : 0 < capProductValue P G b p L y := by
    rw [actual_cap_value_product P G b p hp L (fun i t => (hL i t).1) y hy]
    apply Finset.prod_pos
    intro i _
    have hs := single_boundary_hasSum P G 0 (p i) (hp i) (L i) (fun t => (hL i t).1) y hy
    have h2 : 0 < boundaryCoefficient P G 0 (p i) (L i) 2 :=
      (marked_coefficient_pos P 0 (p i) 2 (hp i) (by unfold WP.Stable; have := hp i; omega)).trans_le
        (boundary_coefficient_sandwich P G 0 (p i) (hp i) (L i) (fun t => (hL i t).1) 2).2.1
    have hle := hs.summable.le_tsum 2 (fun j _ =>
      mul_nonneg (boundary_coefficient_sandwich P G 0 (p i) (hp i) (L i)
        (fun t => (hL i t).1) j).1 (pow_nonneg hy₀.le _))
    rw [hs.tsum_eq] at hle
    exact (mul_pos h2 (pow_pos hy₀ 2)).trans_le hle
  obtain ⟨M,_,hM⟩ := cap_product_real_majorant P G b p hp hp2 L₀ hL₀
  have hcoef (j : ℕ) : 0 ≤ a j :=
    nonneg_of_mul_nonneg_left (hM L hL xCritical ⟨xCritical_pos_parameter.le,le_rfl⟩ j).1
      (pow_pos xCritical_pos_parameter _)
  apply h₀.trans_le
  have hyS := cap_product_hasSum P G b p hp hp2 L₀ hL₀ L hL y ⟨hy.1,hy.2.le⟩
  have hxS := cap_product_hasSum P G b p hp hp2 L₀ hL₀ L hL xCritical
    ⟨xCritical_pos_parameter.le,le_rfl⟩
  rw [← hyS.tsum_eq,← hxS.tsum_eq]
  exact hyS.summable.tsum_le_tsum (fun j =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2.le _) (hcoef j)) hxS.summable

theorem leading_parent_saddle_eventual_spec (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop) :
    ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j) ∈ Ioo (0 : ℝ) xCritical ∧
      (2 * (gs j : ℝ) - 1) * Psi (primitiveSaddleX (gs j) (ns j)) = (ns j : ℝ) - 1 := by
  filter_upwards [hg.eventually_ge_atTop 1,
    (cusp_count_tendsto gs ns hg hd).eventually_ge_atTop 2] with j hgj hnj
  exact literal_parent_saddle_spec (gs j) (ns j) hgj (by exact_mod_cast hnj)

private theorem cap_value_at_saddle_tendsto (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, L i t ∈ Icc (0 : ℝ) L₀) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop) :
    Tendsto (fun j => capProductValue P G b p L (primitiveSaddleX (gs j) (ns j))) atTop
      (𝓝 (capProductValue P G b p L xCritical)) := by
  have hxs := leading_parent_saddle_eventual_spec gs ns hg hd
  have hx := (parent_saddle_tendsto gs ns _ hg hd hxs).mono_right nhdsWithin_le_nhds
  obtain ⟨C,_,hC⟩ := cap_product_real_majorant P G b p hp hp2 L₀ hL₀
  unfold capProductValue
  apply tendsto_tsum_of_dominated_convergence ((CapProductTails.powerTail_summable (-3/2)
    (by norm_num)).mul_left C)
  · intro k
    exact (hx.pow k).const_mul _
  · filter_upwards [hxs] with j hj k
    have ht := hC L hL _ ⟨hj.1.1.le,hj.1.2.le⟩ k
    simpa only [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2

theorem leading_cap_mass_factor (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g n a c : ℕ)
    (hg : 1 ≤ g) (hn : 2 ≤ n) (ha : a ≤ n) (hc : 1 ≤ c) :
    let x := primitiveSaddleX g n
    let B := realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)
    let Z := PowerSeries.coeff (n-a) (capRootSeries P G b p L g c) /
      ((n : ℝ)^(c-1)*x^((a : ℤ)-(c : ℤ))*B)
    let D := (markedF P g c x / markedF P g 1 x) / ((n : ℝ)/x)^(c-1)
    leadingCapRootMass P G b p L g n a c =
      (Z / capProductValue P G b p L x) * cuspMass P g 1 (n-1) x / D := by
  dsimp only
  let x := primitiveSaddleX g n
  let B := realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)
  let V := capProductValue P G b p L x
  let F := markedF P g 1 x
  let H := markedF P g c x
  let Q := PowerSeries.coeff (n-a) (capRootSeries P G b p L g c)
  have hx := general_planar_saddle_mem g n hg hn
  have hB : B ≠ 0 := (marked_coefficient_pos P g 1 _ le_rfl (by unfold WP.Stable; omega)).ne'
  have hF : F ≠ 0 := (marked_real_positive P g 1 le_rfl x hx).ne'
  have hH : H ≠ 0 := (marked_real_positive P g c hc x hx).ne'
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : x^((a : ℤ)-(c : ℤ)) * x^(n-a) * x^(c-1) = x^(n-1) := by
    rw [← zpow_natCast x (n-a), ← zpow_natCast x (c-1), ← zpow_natCast x (n-1),
      ← zpow_add₀ hx.1.ne', ← zpow_add₀ hx.1.ne']
    congr 1
    omega
  change Q * x^(n-a) / (V * H) =
    (Q / ((n : ℝ)^(c-1)*x^((a : ℤ)-(c : ℤ))*B) / V) *
      (B*x^(n-1)/F) / ((H/F) / ((n : ℝ)/x)^(c-1))
  by_cases hV : V = 0
  · simp [hV]
  · rw [← he,div_pow]
    field_simp [hB,hF,hH,hV,hN,hx.1.ne',zpow_ne_zero _ hx.1.ne',
      pow_ne_zero (c-1) hx.1.ne']
    have hpow : x^(c-1) * x⁻¹^(c-1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hx.1.ne', one_pow]
    have hzp : x^((a : ℤ)-(c : ℤ)) * (x^((a : ℤ)-(c : ℤ)))⁻¹ = 1 :=
      mul_inv_cancel₀ (zpow_ne_zero _ hx.1.ne')
    symm
    calc
      _ = Q*x^(n-a) * (x^(c-1) * x⁻¹^(c-1)) *
          (x^((a : ℤ)-(c : ℤ)) * (x^((a : ℤ)-(c : ℤ)))⁻¹) := by ring
      _ = _ := by rw [hpow, hzp, mul_one, mul_one]

/-- The full leading graph numerator has the same tilted mass as the
mother, asymptotically. The cap convolution is evaluated at the same saddle,
and arbitrary dense genus/cusp sequences retain their actual parameters. -/
theorem actual_leading_cap_mass_ratio_endpoint (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, L i t ∈ Icc (0 : ℝ) L₀) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (a c : ℕ) (hc : c=1 ∨ c=2) :
    Tendsto (fun j => leadingCapRootMass P G b p L (gs j) (ns j) a c /
      cuspMass P (gs j) 1 (ns j-1) (primitiveSaddleX (gs j) (ns j))) atTop (𝓝 1) := by
  let x := fun j => primitiveSaddleX (gs j) (ns j)
  let V := capProductValue P G b p L xCritical
  let B (j : ℕ) := realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1)
  let Z (j : ℕ) := PowerSeries.coeff (ns j-a) (capRootSeries P G b p L (gs j) c) /
    ((ns j : ℝ)^(c-1)*(x j)^((a : ℤ)-(c : ℤ))*B j)
  let D (j : ℕ) := (markedF P (gs j) c (x j) / markedF P (gs j) 1 (x j)) /
    ((ns j : ℝ)/x j)^(c-1)
  have hV : 0 < V := cap_value_at_critical_pos P G b p hp hp2 L₀ hL₀ L hL
  have hCap := cap_value_at_saddle_tendsto P G b p hp hp2 L₀ hL₀ L hL gs ns hg hd
  have hErr : Tendsto (fun j => Z j-V) atTop (𝓝 0) := by
    apply WP.V5.DenseLeading.dense_sequential_transfer (univ : Set Unit) () (mem_univ _)
      (fun g n _ => capRootError P G b p L g n a c) _ gs ns hg hd
      (fun _ => ()) (fun _ => mem_univ _)
    intro n hn _ _
    exact actual_cap_root_varying_box P G b p hp hp2 L₀ hL₀ (fun _ => L)
      (fun _ => hL) n hn a c hc
  have hZ : Tendsto Z atTop (𝓝 V) := by
    simpa only [zero_add,sub_add_cancel] using hErr.add_const V
  have hn := tendsto_natCast_atTop_iff.mp (cusp_count_tendsto gs ns hg hd)
  have hX := leading_parent_saddle_eventual_spec gs ns hg hd
  have hD : Tendsto D atTop (𝓝 1) := by
    rcases hc with rfl | rfl
    · apply tendsto_const_nhds.congr'
      filter_upwards [hX,hg.eventually_ge_atTop 1] with j hj hgj
      have hP : markedF P (gs j) 1 (x j) ≠ 0 :=
        (marked_real_positive P (gs j) 1 le_rfl (x j) hj.1).ne'
      simp only [D,Nat.sub_self,pow_zero,div_one,div_self hP]
    · simpa only [D,x,markedF,show (2 : ℕ)-1=1 by norm_num,pow_one] using
        root_derivative_at_primitive_saddle P gs ns hg hn
  have hh := (hZ.div hCap hV.ne').div hD (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_self hV.ne',div_one] at hh
  apply hh.congr'
  filter_upwards [hX,hg.eventually_ge_atTop 1,hn.eventually_ge_atTop (max 2 a)] with j hj hgJ hnJ
  have hn2 := (le_max_left _ _).trans hnJ
  have haJ := (le_max_right _ _).trans hnJ
  have hcJ : 1 ≤ c := by rcases hc with rfl | rfl <;> decide
  have hx : x j ∈ Ioo 0 xCritical := hj.1
  have hF := (marked_real_positive P (gs j) 1 le_rfl (x j) hx).ne'
  have hB := (marked_coefficient_pos P (gs j) 1 (ns j-1) le_rfl
    (by unfold WP.Stable; omega)).ne'
  have hMass : cuspMass P (gs j) 1 (ns j-1) (x j) ≠ 0 :=
    div_ne_zero (mul_ne_zero hB (pow_ne_zero _ hx.1.ne')) hF
  rw [leading_cap_mass_factor P G b p L (gs j) (ns j) a c hgJ hn2 haJ hcJ]
  change Z j / capProductValue P G b p L (x j) / D j =
    ((Z j / capProductValue P G b p L (x j)) *
      cuspMass P (gs j) 1 (ns j-1) (x j) / D j) /
    cuspMass P (gs j) 1 (ns j-1) (x j)
  rw [div_right_comm (Z j / capProductValue P G b p L (x j) *
    cuspMass P (gs j) 1 (ns j-1) (x j)) (D j),mul_div_cancel_right₀ _ hMass]

/-- The actual leading graph mass retains the original positive
`ε / √g` constant after removing the entire cap tail. -/
theorem actual_leading_cap_mass_endpoint (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, L i t ∈ Icc (0 : ℝ) L₀) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (a c : ℕ) (hc : c=1 ∨ c=2) :
    Tendsto (fun j => leadingCapRootMass P G b p L (gs j) (ns j) a c /
      ((1-primitiveSaddleX (gs j) (ns j)/xCritical)/Real.sqrt (gs j))) atTop
      (𝓝 ((1/Real.sqrt (2*Real.pi))/Real.sqrt (5/2 : ℝ))) := by
  have h := (actual_leading_cap_mass_ratio_endpoint P G b p hp hp2 L₀ hL₀ L hL gs ns hg hd
    a c hc).mul (actual_parent_saddle_mass_endpoint P gs ns hg hd)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [leading_parent_saddle_eventual_spec gs ns hg hd,hg.eventually_ge_atTop 1] with j hj hgJ
  let x := primitiveSaddleX (gs j) (ns j)
  have hF := (marked_real_positive P (gs j) 1 le_rfl x hj.1).ne'
  have hB := (marked_coefficient_pos P (gs j) 1 (ns j-1) le_rfl
    (by unfold WP.Stable; omega)).ne'
  have hMass : cuspMass P (gs j) 1 (ns j-1) x ≠ 0 :=
    div_ne_zero (mul_ne_zero hB (pow_ne_zero _ hj.1.1.ne')) hF
  rw [← mul_div_assoc,div_mul_cancel₀ _ hMass]

end WP.V5.Stage1.CuspEndpoint
