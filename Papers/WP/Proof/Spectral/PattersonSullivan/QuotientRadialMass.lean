import Papers.WP.Proof.Spectral.PattersonSullivan.QuotientRadialTrial
import Papers.WP.Proof.Geometry.DirichletArea
import Papers.WP.Proof.Geometry.PoincareBallArea
import Mathlib.Analysis.SpecificLimits.Basic

/-! The exact pointwise radial trial has finite mass on each original
quotient, by the area bound from its actual Dirichlet lift. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.PattersonSullivan

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicDirichlet

variable (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

private theorem exp_half_le_cosh (r : ℝ) : Real.exp r/2 ≤ Real.cosh r := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-r)]

private theorem cosh_le_exp {r : ℝ} (hr : 0 ≤ r) : Real.cosh r ≤ Real.exp r := by
  rw [Real.cosh_eq]
  linarith [(Real.exp_le_exp).mpr (show -r ≤ r by linarith)]

theorem quotientArea_closedBall_le (o : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    OrbitSurface.area G (closedBall (OrbitSurface.projection G o) r) ≤
      ENNReal.ofReal (2*Real.pi*Real.exp (r+1)) := by
  rw [area_eq_volume_dirichletLift G o _ measurableSet_closedBall]
  calc
    _ ≤ volume (closedBall o r) := measure_mono (dirichletLift_subset_closedBall G o _ r Subset.rfl)
    _ ≤ volume (ball o (r+1)) := measure_mono (closedBall_subset_ball (by linarith))
    _ = ENNReal.ofReal (2*Real.pi*(Real.cosh (r+1)-1)) :=
      WP.Geometry.HyperbolicArea.volume_ball o _ (by linarith)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (by linarith [cosh_le_exp (show 0 ≤ r+1 by linarith)]) (by positivity)

private theorem radialTrialProfile_le_exp {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    radialTrialProfile a r ≤ (2:ℝ)^a * Real.exp (-a*r) := by
  unfold radialTrialProfile
  calc
    _ ≤ (Real.exp r/2)^(-a) := Real.rpow_le_rpow_of_nonpos
      (div_pos (Real.exp_pos _) two_pos) (exp_half_le_cosh r) (neg_nonpos.mpr ha)
    _ = _ := by
      rw [Real.div_rpow (Real.exp_pos _).le two_pos.le,Real.rpow_neg two_pos.le,
        div_inv_eq_mul,mul_comm,← Real.exp_mul,mul_comm r]

private theorem trial_sq_on_shell {a : ℝ} (ha : 0 ≤ a) (o : ℍ) (q : OrbitSurface G)
    (n : ℕ) (hn : (n:ℝ) ≤ dist q (OrbitSurface.projection G o)) :
    (quotientRadialTrial G a o q)^2 ≤ ((2:ℝ)^a)^2 * Real.exp (-2*a*n) := by
  have hE : Real.exp (-a*dist q (OrbitSurface.projection G o)) ≤ Real.exp (-a*n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr ha))
  calc
    _ ≤ ((2:ℝ)^a * Real.exp (-a*n))^2 := by
      apply pow_le_pow_left₀ (quotientRadialTrial_pos G a o q).le _ 2
      exact (radialTrialProfile_le_exp ha _).trans
        (mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg two_pos.le a))
    _ = _ := by rw [mul_pow, pow_two (Real.exp _), ←Real.exp_add]; congr 2; ring

theorem quotientRadialTrial_lintegral_lt_top {a : ℝ} (ha : (1:ℝ)/2 < a) (o : ℍ) :
    (∫⁻ q, ENNReal.ofReal ((quotientRadialTrial G a o q)^2) ∂OrbitSurface.area G) < ⊤ := by
  let distTo (q : OrbitSurface G) := dist q (OrbitSurface.projection G o)
  let S (n : ℕ) := {q : OrbitSurface G | distTo q ∈ Ico (n:ℝ) ((n:ℝ)+1)}
  let f (q : OrbitSurface G) := ENNReal.ofReal ((quotientRadialTrial G a o q)^2)
  have hCov : (⋃ n : ℕ, S n) = univ := by
    apply eq_univ_iff_forall.mpr
    intro q
    refine mem_iUnion.mpr ⟨⌊distTo q⌋₊,?_⟩
    exact ⟨Nat.floor_le dist_nonneg,Nat.lt_floor_add_one _⟩
  let C := ((2:ℝ)^a)^2 * (2*Real.pi) * Real.exp 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let b := ENNReal.ofReal (Real.exp (1-2*a))
  have hb : b < 1 := by
    apply ENNReal.ofReal_lt_one.mpr
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hEst (n : ℕ) :
      (∫⁻ q in S n, f q ∂OrbitSurface.area G) ≤ ENNReal.ofReal C * b^n := by
    let d : ℝ := ((2:ℝ)^a)^2 * Real.exp (-2*a*n)
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hS : MeasurableSet (S n) := measurableSet_Ico.preimage
      (continuous_id.dist continuous_const).measurable
    have hSub : S n ⊆ closedBall (OrbitSurface.projection G o) ((n:ℝ)+1) :=
      fun q hq => hq.2.le
    calc
      _ ≤ ∫⁻ _ in S n, ENNReal.ofReal d ∂OrbitSurface.area G := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with q hq
        exact ENNReal.ofReal_le_ofReal (trial_sq_on_shell G (by linarith) o q n hq.1)
      _ = ENNReal.ofReal d * OrbitSurface.area G (S n) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal d * ENNReal.ofReal (2*Real.pi*Real.exp ((n:ℝ)+1+1)) :=
        by
          gcongr
          exact (measure_mono hSub).trans (quotientArea_closedBall_le G o (by positivity))
      _ = _ := by
        rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul hC]
        congr 1
        rw [← Real.exp_nat_mul]
        dsimp [C,d]
        calc
          _ = ((2:ℝ)^a)^2*(2*Real.pi)* (Real.exp (-2*a*n)*Real.exp ((n:ℝ)+1+1)) := by ring
          _ = _ := by
            rw [mul_assoc (((2:ℝ)^a)^2*(2*Real.pi)) (Real.exp 2),← Real.exp_add,← Real.exp_add]
            congr 2
            ring
  change (∫⁻ q, f q ∂OrbitSurface.area G) < ⊤
  rw [← Measure.restrict_univ (μ := OrbitSurface.area G), ← hCov]
  apply (lintegral_iUnion_le S f).trans_lt
  apply (ENNReal.tsum_le_tsum hEst).trans_lt
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hb))

theorem quotientRadialTrial_memLp {a : ℝ} (ha : (1:ℝ)/2 < a) (o : ℍ) :
    MemLp (fun q => (quotientRadialTrial G a o q : ℂ)) 2 (OrbitSurface.area G) := by
  have hC : Continuous (fun q => (quotientRadialTrial G a o q : ℂ)) :=
    Complex.continuous_ofReal.comp (quotientRadialTrial_lipschitz G (by linarith) o).continuous
  apply (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mpr
  refine ⟨(hC.norm.pow 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))]
  simpa only [Complex.norm_real, Real.norm_of_nonneg (quotientRadialTrial_pos G a o _).le,
    sq_abs,Real.norm_eq_abs] using quotientRadialTrial_lintegral_lt_top G ha o

#print axioms quotientArea_closedBall_le
#print axioms quotientRadialTrial_memLp

end WP.V5.Spectral.PattersonSullivan
