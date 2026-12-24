import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.StableMarkWindowMass
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointBoundsProof

/-! Bounded-genus marked components retain a positive mass on the
inverse-gap scale at the actual critical tilt. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.Analysis WP.TightSeparating WP.V5.DenseGeometry
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.BoundaryGraph
open scoped Topology BigOperators

private theorem fixed_stable_marked_midpoint_ratio (P : PsiTheory)
    (g p : ℕ) (hp : 1 ≤ p) (hs : WP.Stable g p) :
    ∃ K x₀ : ℝ, 0 < K ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical, markedF P g p ((x+xCritical)/2) ≤ K*markedF P g p x := by
  obtain ⟨c,C,x₀,hc,hC,hx₀,hx₀c,hScale⟩ := EndpointAux.plain_bounds
  obtain ⟨A,B,hA,hB,hMarked⟩ := marked_scale_sandwich_all_stable P p hp
  let U := (C/c)*Real.rpow 2 (5/4:ℝ)
  let W := (C/c)
  let F := U^(complexity g p)*Real.rpow W ((p:ℝ)/2)
  have hU : 0 < U := mul_pos (div_pos hC hc) (Real.rpow_pos_of_pos (by norm_num) _)
  have hW : 0 < W := div_pos hC hc
  have hF : 0 < F := mul_pos (pow_pos hU _) (Real.rpow_pos_of_pos hW _)
  refine ⟨B*F/A,x₀,by positivity,hx₀,hx₀c,?_⟩
  intro x hx
  let y := (x+xCritical)/2
  have hy : y ∈ Ioo x₀ xCritical := ⟨by dsimp only [y]; linarith [hx.1,hx.2],
    by dsimp only [y]; linarith [hx.2]⟩
  let e := 1-x/xCritical
  have he : 0 < e := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx.2)
  have heq : 1-y/xCritical = e/2 := by
    dsimp only [e,y]
    field_simp [xCritical_pos_parameter.ne']
    ring
  have hX := hScale x hx
  have hY := hScale y hy
  change c*Real.sqrt e ≤ endpointRho x ∧ endpointRho x ≤ C*Real.sqrt e ∧
    c*Real.rpow e (5/4:ℝ) ≤ endpointZ x ∧ endpointZ x ≤ C*Real.rpow e (5/4:ℝ) ∧ _ at hX
  unfold EndpointBounds at hY
  rw [heq] at hY
  have hzx : 0 < endpointZ x := (mul_pos hc (Real.rpow_pos_of_pos he _)).trans_le hX.2.2.1
  have hzy : 0 < endpointZ y :=
    (mul_pos hc (Real.rpow_pos_of_pos (half_pos he) _)).trans_le hY.2.2.1
  have hrx : 0 ≤ endpointRho x := (mul_nonneg hc.le (Real.sqrt_nonneg _)).trans hX.1
  have hry : 0 ≤ endpointRho y := (mul_nonneg hc.le (Real.sqrt_nonneg _)).trans hY.1
  have hR : endpointRho y ≤ W*endpointRho x := by
    calc
      _ ≤ C*Real.sqrt (e/2) := hY.2.1
      _ ≤ C*Real.sqrt e := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC.le
      _ = W*(c*Real.sqrt e) := by dsimp only [W]; field_simp [hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hX.1 hW.le
  have hZ : endpointZ x ≤ U*endpointZ y := by
    calc
      _ ≤ C*Real.rpow e (5/4:ℝ) := hX.2.2.2.1
      _ = U*(c*Real.rpow (e/2) (5/4:ℝ)) := by
        dsimp only [U]
        have h : Real.rpow (e/2) (5/4:ℝ) = Real.rpow e (5/4:ℝ) / Real.rpow 2 (5/4:ℝ) :=
          Real.div_rpow he.le (show (0:ℝ) ≤ 2 by norm_num) (5/4:ℝ)
        rw [h]
        have h2 : Real.rpow 2 (5/4:ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hc.ne',h2]
      _ ≤ _ := mul_le_mul_of_nonneg_left hY.2.2.1 hU.le
  have hInv : (endpointZ y)⁻¹ ≤ U*(endpointZ x)⁻¹ := by
    rw [←one_div,←one_div,←mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ hzy hzx).mpr
    simpa only [one_mul] using hZ
  have ht : 0 ≤ (p:ℝ)/2 := by positivity
  have hG : 0 ≤ gammaWeight (complexity g p) :=
    (gammaWeight_pos _ (by unfold Stable complexity at *; omega)).le
  have hPart : componentScale g p (inverseY y) ≤ F*componentScale g p (inverseY x) := by
    have hP := pow_le_pow_left₀ (inv_nonneg.mpr hzy.le) hInv (complexity g p)
    rw [mul_pow] at hP
    have hQ := Real.rpow_le_rpow hry hR ht
    rw [Real.mul_rpow hW.le hrx] at hQ
    calc
      _ = ((4:ℝ)⁻¹^g*gammaWeight (complexity g p))*
          ((endpointZ y)⁻¹^(complexity g p)*Real.rpow (endpointRho y) ((p:ℝ)/2)) := by
            unfold componentScale endpointZ endpointRho
            ring
      _ ≤ ((4:ℝ)⁻¹^g*gammaWeight (complexity g p))*
          ((U^(complexity g p)*(endpointZ x)⁻¹^(complexity g p)) *
            (Real.rpow W ((p:ℝ)/2)*Real.rpow (endpointRho x) ((p:ℝ)/2))) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul hP hQ (Real.rpow_nonneg hry _) (by positivity))
        exact mul_nonneg (by positivity) hG
      _ = _ := by unfold componentScale endpointZ endpointRho F; ring
  have hxb := inverseY_branch x ⟨(hx₀.trans hx.1).le,hx.2⟩
  have hyb := inverseY_branch y ⟨(hx₀.trans hy.1).le,hy.2⟩
  have hMx := (hMarked g hs _ hxb.1).1
  have hMy := (hMarked g hs _ hyb.1).2
  rw [hxb.2] at hMx
  rw [hyb.2] at hMy
  calc
    _ ≤ B*componentScale g p (inverseY y) := hMy
    _ ≤ B*(F*componentScale g p (inverseY x)) := mul_le_mul_of_nonneg_left hPart hB.le
    _ = (B*F/A)*(A*componentScale g p (inverseY x)) := by field_simp [hA.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hMx (by positivity)

/-- For a fixed stable genus and marking, at least half the actual tilted
cusp probability lies below a constant times the inverse critical gap.
The cutoff and constant are independent of the subcritical tilt. -/
theorem actual_fixed_stable_mark_mass_prefix (P : PsiTheory)
    (g p : ℕ) (hp : 1 ≤ p) (hs : WP.Stable g p) :
    ∃ D x₀ : ℝ, 0 < D ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical, (1/2:ℝ) ≤
        ∑ j ∈ Finset.range ⌈D/(1-x/xCritical)⌉₊, cuspMass P g p j x := by
  obtain ⟨K,x₀,hK,hx₀,hx₀c,hRatio⟩ := fixed_stable_marked_midpoint_ratio P g p hp hs
  refine ⟨4*K,x₀,by positivity,hx₀,hx₀c,?_⟩
  intro x hx
  let e := 1-x/xCritical
  let y := (x+xCritical)/2
  let m := ⌈4*K/e⌉₊
  have hx0 : 0 < x := hx₀.trans hx.1
  have hy : x < y := by dsimp only [y]; linarith [hx.2]
  have hy0 : 0 < y := hx0.trans hy
  have hyc : y < xCritical := by dsimp only [y]; linarith [hx.2]
  have he : 0 < e := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx.2)
  have hm : 4*K ≤ (m:ℝ)*e := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hA : (y-x)/x ≥ e/2 := by
    apply (le_div_iff₀ hx0).mpr
    have hh := mul_le_mul_of_nonneg_left hx.2.le (half_pos he).le
    have heq : e/2*xCritical = y-x := by dsimp only [e,y]; field_simp [xCritical_pos_parameter.ne']; ring
    exact hh.trans_eq heq
  have hT : 2*K ≤ (y/x)^m := by
    have ht := one_add_mul_le_pow (a := (y-x)/x) (by linarith [half_pos he]) m
    have hmul := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg m)
    have eq : 1+(y-x)/x = y/x := by field_simp [hx0.ne']; ring
    rw [eq] at ht
    exact (by linarith : 2*K ≤ 1+(m:ℝ)*((y-x)/x)).trans ht
  have hPow (j : ℕ) : (x/y)^(j+m) ≤ (2*K)⁻¹ := by
    have hn : 0 ≤ x/y := div_nonneg hx0.le hy0.le
    have hu : (x/y)^j ≤ 1 := pow_le_one₀ hn ((div_le_one hy0).mpr hy.le)
    have heq : (x/y)^m = ((y/x)^m)⁻¹ := by rw [←inv_pow,inv_div]
    rw [pow_add]
    calc
      _ ≤ 1*(x/y)^m := mul_le_mul_of_nonneg_right hu (pow_nonneg hn _)
      _ = ((y/x)^m)⁻¹ := by rw [one_mul,heq]
      _ ≤ _ := (inv_le_inv₀ (pow_pos (div_pos hy0 hx0) _) (by positivity : 0 < 2*K)).mpr hT
  let a (j : ℕ) := realCoeff (iteratedDeriv p (Phi P g)) j
  have ha (j : ℕ) : 0 ≤ a j := ((marked_positiveJets P g p hp).coefficient_nonneg j).1
  have hxSum := marked_real_hasSum P g p x ⟨hx0.le,hx.2⟩
  have hySum := marked_real_hasSum P g p y ⟨hy0.le,hyc⟩
  have hQty (j : ℕ) : a (j+m)*x^(j+m) ≤ (2*K)⁻¹*(a (j+m)*y^(j+m)) := by
    calc
      _ = (x/y)^(j+m)*(a (j+m)*y^(j+m)) := by
        rw [div_pow]
        have hpy : y^(j+m) ≠ 0 := pow_ne_zero _ hy0.ne'
        field_simp [hpy]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hPow j) (mul_nonneg (ha _) (pow_nonneg hy0.le _))
  have hxTail := (summable_nat_add_iff m).mpr hxSum.summable
  have hyTail := (summable_nat_add_iff m).mpr hySum.summable
  have hxSplit := hxSum.summable.sum_add_tsum_nat_add m
  have hySplit := hySum.summable.sum_add_tsum_nat_add m
  rw [hxSum.tsum_eq] at hxSplit
  rw [hySum.tsum_eq] at hySplit
  have hYtail : (∑' j, a (j+m)*y^(j+m)) ≤ markedF P g p y := by
    change (∑ j ∈ Finset.range m, a j*y^j) + (∑' j, a (j+m)*y^(j+m)) =
      markedF P g p y at hySplit
    have h := Finset.sum_nonneg (s := Finset.range m) (fun j _ => mul_nonneg (ha j) (pow_nonneg hy0.le j))
    linarith
  have hXtail : (∑' j, a (j+m)*x^(j+m)) ≤ markedF P g p x/2 := by
    calc
      _ ≤ ∑' j, (2*K)⁻¹*(a (j+m)*y^(j+m)) := hxTail.tsum_le_tsum hQty (hyTail.mul_left _)
      _ = (2*K)⁻¹*(∑' j, a (j+m)*y^(j+m)) := tsum_mul_left
      _ ≤ (2*K)⁻¹*(K*markedF P g p x) := mul_le_mul_of_nonneg_left
        (hYtail.trans (hRatio x hx)) (by positivity)
      _ = _ := by field_simp [hK.ne']
  have hpF : 0 < markedF P g p x := marked_real_positive P g p hp x ⟨hx0,hx.2⟩
  change (1/2:ℝ) ≤ ∑ j ∈ Finset.range m, a j*x^j/markedF P g p x
  rw [←Finset.sum_div]
  apply (le_div_iff₀ hpF).mpr
  change (∑ j ∈ Finset.range m, a j*x^j) + (∑' j, a (j+m)*x^(j+m)) =
    markedF P g p x at hxSplit
  linarith

end WP.V5.Stage1.CuspEndpoint
