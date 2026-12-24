import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiveRestore

/-! Inverse coefficients and the recovered one-point row in genus four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem four_theta :
    rationalTheta 0 = 1 ∧
    rationalTheta 1 = 1/3 ∧
    rationalTheta 2 = 7/90 ∧
    rationalTheta 3 = 31/1890 ∧
    rationalTheta 4 = 127/37800 ∧
    rationalTheta 5 = 73/106920 ∧
    rationalTheta 6 = 1414477/10216206000 ∧
    rationalTheta 7 = 8191/291891600 ∧
    rationalTheta 8 = 16931177/2977294320000 ∧
    rationalTheta 9 = 5749691557/4989349821456000 ∧
    rationalTheta 10 = 91546277357/392020343114400000 := by
  have h0 := rational_convolution 0
  have h1 := rational_convolution 1
  have h2 := rational_convolution 2
  have h3 := rational_convolution 3
  have h4 := rational_convolution 4
  have h5 := rational_convolution 5
  have h6 := rational_convolution 6
  have h7 := rational_convolution 7
  have h8 := rational_convolution 8
  have h9 := rational_convolution 9
  have h10 := rational_convolution 10
  norm_num [rationalKernel,Finset.sum_range_succ,oddFactorial,Finset.prod_range_succ,
    Nat.factorial] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  repeat' constructor
  all_goals linarith

theorem inverse_4 :
    PowerSeries.coeff 0 ((Bessel.K 0)⁻¹) = 1 ∧
    PowerSeries.coeff 1 ((Bessel.K 0)⁻¹) = 1/3 * ρ ^ 1 ∧
    PowerSeries.coeff 2 ((Bessel.K 0)⁻¹) = 7/90 * ρ ^ 2 ∧
    PowerSeries.coeff 3 ((Bessel.K 0)⁻¹) = 31/1890 * ρ ^ 3 ∧
    PowerSeries.coeff 4 ((Bessel.K 0)⁻¹) = 127/37800 * ρ ^ 4 ∧
    PowerSeries.coeff 5 ((Bessel.K 0)⁻¹) = 73/106920 * ρ ^ 5 ∧
    PowerSeries.coeff 6 ((Bessel.K 0)⁻¹) = 1414477/10216206000 * ρ ^ 6 ∧
    PowerSeries.coeff 7 ((Bessel.K 0)⁻¹) = 8191/291891600 * ρ ^ 7 ∧
    PowerSeries.coeff 8 ((Bessel.K 0)⁻¹) = 16931177/2977294320000 * ρ ^ 8 ∧
    PowerSeries.coeff 9 ((Bessel.K 0)⁻¹) = 5749691557/4989349821456000 * ρ ^ 9 ∧
    PowerSeries.coeff 10 ((Bessel.K 0)⁻¹) = 91546277357/392020343114400000 * ρ ^ 10 := by
  norm_num [Bessel.K_inv_theta,theta_rational,four_theta]
  repeat' constructor
  all_goals ring

theorem low_q_four :
    q P 4 0 = 92480712720869/1011316948992000 * ρ ^ 10 ∧
    q P 4 1 = 74706907467169/168552824832000 * ρ ^ 9 ∧
    q P 4 2 = 221508280867/107017666560 * ρ ^ 8 ∧
    q P 4 3 = 66210015481/7431782400 * ρ ^ 7 ∧
    q P 4 4 = 274101371/7864320 * ρ ^ 6 ∧
    q P 4 5 = 477844939/3932160 * ρ ^ 5 ∧
    q P 4 6 = 4329981227/11796480 * ρ ^ 4 ∧
    q P 4 7 = 181298975/196608 * ρ ^ 3 ∧
    q P 4 8 = 118362959/65536 * ρ ^ 2 ∧
    q P 4 9 = 240875635/98304 * ρ ^ 1 ∧
    q P 4 10 = 56581525/32768 := by
  simp (disch := decide) only [q_from_W,recoverAt,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,
    Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,inverse_4,
    four_bottom,four_scale,mul_zero,add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
