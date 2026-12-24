import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WP.V5.DenseGeometry.LengthSimplex

variable {r : ℕ}

def simplex (r : ℕ) (L : ℝ) : Set (Fin r → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ L}

theorem simplex_measurable (r : ℕ) (L : ℝ) : MeasurableSet (simplex r L) := by
  have hs : Continuous (fun x : Fin r → ℝ => ∑ i, x i) := by fun_prop
  simp only [simplex, ofPred_and, ofPred_forall]
  exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le hs continuous_const)).measurableSet

theorem polar_separation (r : ℕ) (L : ℝ) :
    (∫ z : Fin r → ℂ, ({z | (∑ i, ‖z i‖) ≤ L} : Set (Fin r → ℂ)).indicator
      (fun _ => (1 : ℝ)) z) =
    (∫ x in simplex r L, ∏ i, x i) * (2 * Real.pi) ^ r := by
  let A : Set (Fin r → ℝ) := univ.pi fun _ => Ioo (-Real.pi) Real.pi
  let f : ((Fin r → ℝ) × (Fin r → ℝ)) → ℝ := fun q =>
    (simplex r L).indicator (fun x => ∏ i, x i) q.1 * A.indicator (fun _ => 1) q.2
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin r)
  have hp := Complex.integral_comp_pi_polarCoord_symm
    (fun z : Fin r → ℂ => ({z | (∑ i, ‖z i‖) ≤ L} : Set (Fin r → ℂ)).indicator
      (fun _ => (1 : ℝ)) z)
  have he := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin r)).integral_comp'
    f
  have hpoint (p : Fin r → ℝ × ℝ) :
      (univ.pi fun _ : Fin r => Complex.polarCoord.target).indicator
        (fun p => (∏ i, (p i).1) •
          ({z | (∑ i, ‖z i‖) ≤ L} : Set (Fin r → ℂ)).indicator
            (fun _ => (1 : ℝ)) (fun i => Complex.polarCoord.symm (p i))) p = f (e p) := by
    classical
    change _ = (simplex r L).indicator (fun x => ∏ i, x i) (fun i => (p i).1) *
      A.indicator (fun _ => (1 : ℝ)) (fun i => (p i).2)
    by_cases hpos : ∀ i, 0 < (p i).1
    · have hn (i : Fin r) : ‖Complex.polarCoord.symm (p i)‖ = (p i).1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos (hpos i)]
      simp only [Complex.polarCoord_target, mem_univ_pi, mem_prod, mem_Ioi,
        mem_Ioo, forall_and, hpos, true_and, indicator_apply, smul_eq_mul,
        hn, simplex, mem_ofPred_eq, show (∀ i, 0 ≤ (p i).1) from fun i => (hpos i).le,
        A]
      split_ifs <;> simp_all
    · obtain ⟨i, hi⟩ := not_forall.mp hpos
      have htarget : p ∉ univ.pi (fun _ : Fin r => Complex.polarCoord.target) := by
        simp only [Complex.polarCoord_target, mem_univ_pi, mem_prod,
          mem_Ioi, mem_Ioo]
        intro h
        exact hi (h i).1
      rw [indicator_of_notMem htarget]
      by_cases hnonneg : ∀ j, 0 ≤ (p j).1
      · have hz : (p i).1 = 0 := le_antisymm (le_of_not_gt hi) (hnonneg i)
        have hprod : ∏ j, (p j).1 = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
        simp [simplex, indicator_apply, hprod]
      · have hx : (fun i => (p i).1) ∉ simplex r L := by
          intro h
          exact hnonneg h.1
        rw [indicator_of_notMem hx, zero_mul]
  have ht : MeasurableSet (univ.pi fun _ : Fin r => Complex.polarCoord.target) :=
    MeasurableSet.univ_pi fun _ => by
      rw [Complex.polarCoord_target]
      exact measurableSet_Ioi.prod measurableSet_Ioo
  rw [← integral_indicator ht] at hp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint), he] at hp
  rw [← hp]
  change (∫ q : (Fin r → ℝ) × (Fin r → ℝ), (simplex r L).indicator (fun x => ∏ i, x i) q.1 *
    A.indicator (fun _ => (1 : ℝ)) q.2) = _
  rw [Measure.volume_eq_prod, integral_prod_mul,
    integral_indicator (simplex_measurable r L)]
  congr 1
  rw [integral_indicator (s := A) (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
    integral_const]
  simp [A, measureReal_def, volume_pi, Measure.pi_pi, ENNReal.toReal_ofReal Real.pi_pos.le,
    Real.volume_Ioo, sub_neg_eq_add, ← two_mul]

theorem simplex_moment (r : ℕ) (hr : 1 ≤ r) (L : ℝ) (hL : 0 ≤ L) :
    (∫ x in simplex r L, ∏ i, x i) = L ^ (2 * r) / ((2 * r).factorial : ℝ) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hm : MeasurableSet {z : Fin r → ℂ | (∑ i, ‖z i‖) ≤ L} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hs := polar_separation r L
  rw [integral_indicator hm, integral_const, smul_eq_mul, mul_one, measureReal_def] at hs
  have hv := congrArg ENNReal.toReal
    (Complex.volume_sum_rpow_le (Fin r) (p := 1) (by norm_num) L)
  simp only [Real.rpow_one, div_one, Fintype.card_fin] at hv
  rw [show (2 : ℝ) * (r : ℝ) + 1 = ((2 * r : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at hv
  have hgam : Real.Gamma (2 + 1) = (2 : ℝ) := by
    simpa using Real.Gamma_nat_eq_factorial 2
  rw [hgam] at hv
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hL] at hv
  rw [ENNReal.toReal_ofReal (by positivity)] at hv
  simp only [Measure.restrict_apply_univ] at hs
  rw [hv] at hs
  have hθ : (2 * Real.pi) ^ r ≠ 0 := pow_ne_zero _ (by positivity)
  apply (mul_right_cancel₀ hθ)
  rw [← hs]
  ring

theorem simplex_compact (r : ℕ) (L : ℝ) : IsCompact (simplex r L) := by
  have hs : Continuous (fun x : Fin r → ℝ => ∑ i, x i) := by fun_prop
  have hc : IsClosed (simplex r L) := by
    simp only [simplex, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le hs continuous_const)
  refine (isCompact_Icc : IsCompact (Icc (0 : Fin r → ℝ) (fun _ => L))).of_isClosed_subset
    hc ?_
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

theorem weighted_length_bound (r : ℕ) (hr : 1 ≤ r) (L : ℝ) (hL : 0 ≤ L) :
    (∫ x in simplex r L, Real.exp (∑ i, x i) * ∏ i, x i) ≤
      Real.exp L * L ^ (2 * r) / ((2 * r).factorial : ℝ) := by
  have hcont : Continuous (fun x : Fin r → ℝ =>
      Real.exp (∑ i, x i) * ∏ i, x i) := by fun_prop
  have hprod : Continuous (fun x : Fin r → ℝ => ∏ i, x i) := by fun_prop
  have h1 := hcont.continuousOn.integrableOn_compact (μ := volume) (simplex_compact r L)
  have h2 := ((continuous_const.mul hprod).continuousOn.integrableOn_compact
    (simplex_compact r L) : IntegrableOn (fun x : Fin r → ℝ =>
      Real.exp L * ∏ i, x i) (simplex r L))
  change (∫ x in simplex r L, Real.exp (∑ i, x i) * ∏ i, x i) ≤ _
  calc
    _ ≤ ∫ x in simplex r L, Real.exp L * ∏ i, x i := by
      apply setIntegral_mono_on h1 h2 (simplex_measurable r L)
      intro x hx
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2)
        (Finset.prod_nonneg fun i _ => hx.1 i)
    _ = _ := by rw [integral_const_mul, simplex_moment r hr L hL]; ring

end WP.V5.DenseGeometry.LengthSimplex
