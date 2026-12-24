import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.MVExponential

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open scoped BigOperators
def mvVar (i : Fin 4) : MV := MvPowerSeries.X (some i)
def mvUnit (i : Fin 4) : MV := 1+mvVar i
def mvLoss (b : ℝ) : MV := MvPowerSeries.C b*MvPowerSeries.X none*(mvUnit 1)^2*(mvUnit 3)^2
def exactFourMap (b : ℝ) : Fin 4 → MV := ![
  MvPowerSeries.C b*mvExp*mvUnit 0*
    (MvPowerSeries.X none*mvUnit 1*mvUnit 3+(mvLoss b)^2*(1-mvLoss b)⁻¹),
  MvPowerSeries.C b*((mvExp-1)+mvExp*mvVar 0),
  MvPowerSeries.C b*mvVar 0+MvPowerSeries.C b*mvExp*mvLoss b*(1-mvLoss b)⁻¹,
  MvPowerSeries.C b*((mvExp-1)+mvExp*mvVar 2+
    MvPowerSeries.C 2*mvExp*mvVar 1*mvUnit 2*(1-mvVar 1)⁻¹)]

theorem mvUnit_positive (i : Fin 4) : mvPositive (mvUnit i) :=
  mvPositive_add mvPositive_one (mvPositive_X _)
theorem mvUnit_summable (i : Fin 4) (r : ℝ) : mvSummable (mvUnit i) r :=
  mvSummable_add (mvSummable_one r) (mvSummable_X _ r)
theorem mvUnit_mass (i : Fin 4) (r : ℝ) : mvMass (mvUnit i) r = 1+r := by
  rw [mvUnit, mvVar, mvMass_add (mvSummable_one r) (mvSummable_X _ r), mvMass_one, mvMass_X]

theorem mvLoss_positive (b : ℝ) (hb : 0 ≤ b) : mvPositive (mvLoss b) := by
  exact mvPositive_mul (mvPositive_mul (mvPositive_mul (mvPositive_C b hb) (mvPositive_X _))
    (mvPositive_pow (mvUnit_positive 1) 2)) (mvPositive_pow (mvUnit_positive 3) 2)
theorem mvLoss_zero (b : ℝ) : MvPowerSeries.constantCoeff (mvLoss b) = 0 := by
  simp [mvLoss, mvUnit]
theorem mvLoss_summable (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) : mvSummable (mvLoss b) r := by
  exact mvSummable_mul
    (mvSummable_mul (mvSummable_mul (mvSummable_C b r) (mvSummable_X none r)
      (mvPositive_C b hb) (mvPositive_X none) hr)
      (mvSummable_pow (mvUnit_summable 1 r) (mvUnit_positive 1) hr 2)
      (mvPositive_mul (mvPositive_C b hb) (mvPositive_X none))
      (mvPositive_pow (mvUnit_positive 1) 2) hr)
    (mvSummable_pow (mvUnit_summable 3 r) (mvUnit_positive 3) hr 2)
    (mvPositive_mul (mvPositive_mul (mvPositive_C b hb) (mvPositive_X none))
      (mvPositive_pow (mvUnit_positive 1) 2)) (mvPositive_pow (mvUnit_positive 3) 2) hr

theorem mvLoss_mass (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    mvMass (mvLoss b) r = b*r*(1+r)^4 := by
  have hB := mvSummable_C b r
  have hBp := mvPositive_C b hb
  have hX := mvSummable_X none r
  have hXp := mvPositive_X none
  have hU1 := mvSummable_pow (mvUnit_summable 1 r) (mvUnit_positive 1) hr 2
  have hU1p := mvPositive_pow (mvUnit_positive 1) 2
  have hU3 := mvSummable_pow (mvUnit_summable 3 r) (mvUnit_positive 3) hr 2
  have hU3p := mvPositive_pow (mvUnit_positive 3) 2
  have hBX := mvSummable_mul hB hX hBp hXp hr
  have hBXp := mvPositive_mul hBp hXp
  have hBXU := mvSummable_mul hBX hU1 hBXp hU1p hr
  have hBXUp := mvPositive_mul hBXp hU1p
  rw [mvLoss, mvMass_mul hBXU hU3 hBXUp hU3p hr,
    mvMass_mul hBX hU1 hBXp hU1p hr, mvMass_mul hB hX hBp hXp hr,
    mvMass_C, mvMass_X, mvMass_pow (mvUnit_summable 1 r) (mvUnit_positive 1) hr,
    mvMass_pow (mvUnit_summable 3 r) (mvUnit_positive 3) hr, mvUnit_mass, mvUnit_mass]
  ring

theorem exactFourMap_positive (b : ℝ) (hb : 0 ≤ b) (i : Fin 4) : mvPositive (exactFourMap b i) := by
  have hB := mvPositive_C b hb
  have hT := mvPositive_exp
  have hQ := mvLoss_positive b hb
  have hR := mvPositive_geometric_inverse hQ (mvLoss_zero b)
  have hV := mvPositive_geometric_inverse (mvPositive_X (some (1 : Fin 4))) (by simp)
  fin_cases i
  · exact mvPositive_mul (mvPositive_mul (mvPositive_mul hB hT) (mvUnit_positive 0))
      (mvPositive_add (mvPositive_mul (mvPositive_mul (mvPositive_X none) (mvUnit_positive 1))
        (mvUnit_positive 3)) (mvPositive_mul (mvPositive_pow hQ 2) hR))
  · exact mvPositive_mul hB (mvPositive_add mvPositive_exp_sub_one (mvPositive_mul hT (mvPositive_X _)))
  · exact mvPositive_add (mvPositive_mul hB (mvPositive_X _))
      (mvPositive_mul (mvPositive_mul (mvPositive_mul hB hT) hQ) hR)
  · exact mvPositive_mul hB (mvPositive_add
      (mvPositive_add mvPositive_exp_sub_one (mvPositive_mul hT (mvPositive_X _)))
      (mvPositive_mul (mvPositive_mul (mvPositive_mul (mvPositive_mul
        (mvPositive_C 2 (by norm_num)) hT) (mvPositive_X _)) (mvUnit_positive 2)) hV))

theorem exactFourMap_zero (b : ℝ) (i : Fin 4) : MvPowerSeries.coeff 0 (exactFourMap b i) = 0 := by
  change MvPowerSeries.constantCoeff (exactFourMap b i) = 0
  fin_cases i <;> simp [exactFourMap, mvUnit, mvVar, mvLoss_zero, mvExp_constant]

theorem mvLinear_mul (f g : MV) (s : Option (Fin 4)) :
    MvPowerSeries.coeff (Finsupp.single s 1) (f*g) =
      MvPowerSeries.constantCoeff f*MvPowerSeries.coeff (Finsupp.single s 1) g+
        MvPowerSeries.coeff (Finsupp.single s 1) f*MvPowerSeries.constantCoeff g := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, MvPowerSeries.coeff_zero_eq_constantCoeff]

theorem exactFourMap_triangular (b : ℝ) (i l : Fin 4) (hil : i.val ≤ l.val) :
    MvPowerSeries.coeff (Finsupp.single (some l) 1) (exactFourMap b i) = 0 := by
  fin_cases i <;> fin_cases l <;> norm_num at hil
  all_goals simp [exactFourMap, mvLoss, mvVar, mvUnit, pow_two, mvLinear_mul,
    mvExp_coeff, mvExp_constant, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one,
    Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]

theorem exactFourMap_convergent (b : ℝ) (hb : 1 ≤ b) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : Fin 4, mvSummable (exactFourMap b i) r := by
  let r : ℝ := (32*b)⁻¹
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hr : 0 < r := inv_pos.mpr (mul_pos (by norm_num) hb0)
  have hr32 : r ≤ (1:ℝ)/32 := by
    dsimp [r]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).2 (by nlinarith)
  have hr1 : r < 1 := by linarith
  have hsmall : mvMass (mvLoss b) r < 1 := by
    rw [mvLoss_mass b r hb0.le hr.le]
    have hbr : b*r = (1:ℝ)/32 := by dsimp [r]; field_simp
    rw [hbr]
    have hp : (1+r)^4 ≤ ((3:ℝ)/2)^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    nlinarith
  have hQinv := mvSummable_geometric_inverse (mvLoss_summable b r hb0.le hr.le)
    (mvLoss_positive b hb0.le) hr.le (mvLoss_zero b) hsmall
  have hVinv := mvSummable_geometric_inverse (mvSummable_X (some 1) r)
    (mvPositive_X (some 1)) hr.le (by simp) (by simpa only [mvMass_X] using hr1)
  have hB := mvSummable_C b r
  have hBp := mvPositive_C b hb0.le
  have hT := mvSummable_exp r hr.le hr1
  have hTp := mvPositive_exp
  have hQ := mvLoss_summable b r hb0.le hr.le
  have hQp := mvLoss_positive b hb0.le
  have hQinvp := mvPositive_geometric_inverse hQp (mvLoss_zero b)
  have hVinvp := mvPositive_geometric_inverse (mvPositive_X (some (1 : Fin 4))) (by simp)
  have mulS := @mvSummable_mul
  refine ⟨r,hr,?_⟩
  intro i
  fin_cases i
  · exact mulS (mulS (mulS hB hT hBp hTp hr.le) (mvUnit_summable 0 r)
        (mvPositive_mul hBp hTp) (mvUnit_positive 0) hr.le)
      (mvSummable_add (mulS (mulS (mvSummable_X none r) (mvUnit_summable 1 r)
        (mvPositive_X none) (mvUnit_positive 1) hr.le) (mvUnit_summable 3 r)
        (mvPositive_mul (mvPositive_X none) (mvUnit_positive 1)) (mvUnit_positive 3) hr.le)
        (mulS (mvSummable_pow hQ hQp hr.le 2) hQinv (mvPositive_pow hQp 2) hQinvp hr.le))
      (mvPositive_mul (mvPositive_mul hBp hTp) (mvUnit_positive 0))
      (mvPositive_add (mvPositive_mul (mvPositive_mul (mvPositive_X none) (mvUnit_positive 1))
        (mvUnit_positive 3)) (mvPositive_mul (mvPositive_pow hQp 2) hQinvp)) hr.le
  · exact mulS hB (mvSummable_add (mvSummable_exp_sub_one r hr.le hr1)
      (mulS hT (mvSummable_X _ r) hTp (mvPositive_X _) hr.le)) hBp
      (mvPositive_add mvPositive_exp_sub_one (mvPositive_mul hTp (mvPositive_X _))) hr.le
  · exact mvSummable_add (mulS hB (mvSummable_X _ r) hBp (mvPositive_X _) hr.le)
      (mulS (mulS (mulS hB hT hBp hTp hr.le) hQ (mvPositive_mul hBp hTp) hQp hr.le)
        hQinv (mvPositive_mul (mvPositive_mul hBp hTp) hQp) hQinvp hr.le)
  · exact mulS hB (mvSummable_add (mvSummable_add (mvSummable_exp_sub_one r hr.le hr1)
        (mulS hT (mvSummable_X _ r) hTp (mvPositive_X _) hr.le))
      (mulS (mulS (mulS (mulS (mvSummable_C 2 r) hT (mvPositive_C 2 (by norm_num)) hTp hr.le)
        (mvSummable_X _ r) (mvPositive_mul (mvPositive_C 2 (by norm_num)) hTp) (mvPositive_X _) hr.le)
        (mvUnit_summable 2 r) (mvPositive_mul (mvPositive_mul (mvPositive_C 2 (by norm_num)) hTp)
          (mvPositive_X _)) (mvUnit_positive 2) hr.le) hVinv
        (mvPositive_mul (mvPositive_mul (mvPositive_mul (mvPositive_C 2 (by norm_num)) hTp)
          (mvPositive_X _)) (mvUnit_positive 2)) hVinvp hr.le)) hBp
      (mvPositive_add (mvPositive_add mvPositive_exp_sub_one (mvPositive_mul hTp (mvPositive_X _)))
        (mvPositive_mul (mvPositive_mul (mvPositive_mul (mvPositive_mul
          (mvPositive_C 2 (by norm_num)) hTp) (mvPositive_X _)) (mvUnit_positive 2)) hVinvp)) hr.le

end WP.V5.PolynomialCertificate.Completion
