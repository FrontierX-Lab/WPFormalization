import Papers.WP.Proof.HigherOrder.MajorantProof
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute convergence algebra for the literal four-variable map. -/
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open scoped BigOperators
abbrev MVIndex := Option (Fin 4) →₀ ℕ
abbrev MV := MvPowerSeries (Option (Fin 4)) ℝ

def mvPositive (f : MV) : Prop := ∀ α, 0 ≤ MvPowerSeries.coeff α f
def mvWeight (f : MV) (r : ℝ) (α : MVIndex) : ℝ :=
  MvPowerSeries.coeff α f * r ^ WP.multiDegree α
def mvSummable (f : MV) (r : ℝ) : Prop := Summable (mvWeight f r)
def mvMass (f : MV) (r : ℝ) : ℝ := ∑' α, mvWeight f r α

theorem degree_add (α β : MVIndex) : WP.multiDegree (α+β) = WP.multiDegree α+WP.multiDegree β := by
  simp only [WP.Majorant.multiDegree_eq_sum, Finsupp.add_apply, Finset.sum_add_distrib]

theorem mvPositive_C (c : ℝ) (hc : 0 ≤ c) : mvPositive (MvPowerSeries.C c) := by
  intro α
  simp only [MvPowerSeries.coeff_C]
  split_ifs <;> positivity

theorem mvPositive_one : mvPositive (1 : MV) := mvPositive_C 1 zero_le_one

theorem mvPositive_X (s : Option (Fin 4)) : mvPositive (MvPowerSeries.X s) := by
  intro α
  simp only [MvPowerSeries.coeff_X]
  split_ifs <;> positivity

theorem mvPositive_add {f g : MV} (hf : mvPositive f) (hg : mvPositive g) : mvPositive (f+g) := by
  intro α
  simpa only [map_add] using add_nonneg (hf α) (hg α)

theorem mvPositive_mul {f g : MV} (hf : mvPositive f) (hg : mvPositive g) : mvPositive (f*g) := by
  classical
  intro α
  rw [MvPowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

theorem mvPositive_pow {f : MV} (hf : mvPositive f) (n : ℕ) : mvPositive (f^n) := by
  induction n with
  | zero => simpa using mvPositive_one
  | succ n ih => simpa only [pow_succ] using mvPositive_mul ih hf

theorem mvWeight_nonneg {f : MV} {r : ℝ} (hf : mvPositive f) (hr : 0 ≤ r) (α) :
    0 ≤ mvWeight f r α := mul_nonneg (hf α) (pow_nonneg hr _)

theorem mvWeight_mul (f g : MV) (r : ℝ) (α : MVIndex) :
    mvWeight (f*g) r α = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, mvWeight f r p.1*mvWeight g r p.2 := by
  classical
  unfold mvWeight
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [←he, degree_add, pow_add]
  ring

theorem mvSummable_mul {f g : MV} {r : ℝ} (hf : mvSummable f r) (hg : mvSummable g r)
    (hf0 : mvPositive f) (hg0 : mvPositive g) (hr : 0 ≤ r) : mvSummable (f*g) r := by
  change Summable (fun α => mvWeight (f*g) r α)
  simpa only [mvWeight_mul] using summable_sum_mul_antidiagonal_of_summable_mul
    (hf.mul_of_nonneg hg (fun α => mvWeight_nonneg hf0 hr α) (fun α => mvWeight_nonneg hg0 hr α))

theorem mvMass_mul {f g : MV} {r : ℝ} (hf : mvSummable f r) (hg : mvSummable g r)
    (hf0 : mvPositive f) (hg0 : mvPositive g) (hr : 0 ≤ r) :
    mvMass (f*g) r = mvMass f r * mvMass g r := by
  unfold mvMass
  simpa only [mvWeight_mul] using (hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg
    (hf.mul_of_nonneg hg (fun α => mvWeight_nonneg hf0 hr α)
      (fun α => mvWeight_nonneg hg0 hr α))).symm

theorem mvSummable_add {f g : MV} {r : ℝ} (hf : mvSummable f r) (hg : mvSummable g r) :
    mvSummable (f+g) r := by
  exact (hf.add hg).congr (fun α => by simp [mvWeight, add_mul])

theorem mvMass_add {f g : MV} {r : ℝ} (hf : mvSummable f r) (hg : mvSummable g r) :
    mvMass (f+g) r = mvMass f r+mvMass g r := by
  simpa only [mvMass, mvWeight, map_add, add_mul] using hf.tsum_add hg

theorem mvWeight_C (c r : ℝ) : mvWeight (MvPowerSeries.C c) r = fun α => if α=0 then c else 0 := by
  funext α
  simp only [mvWeight, MvPowerSeries.coeff_C]
  split_ifs with h
  · subst α; simp [WP.multiDegree]
  · simp

theorem mvSummable_C (c r : ℝ) : mvSummable (MvPowerSeries.C c) r := by
  unfold mvSummable
  rw [mvWeight_C]
  exact (hasSum_ite_eq _ _).summable

theorem mvMass_C (c r : ℝ) : mvMass (MvPowerSeries.C c) r = c := by
  simp only [mvMass, mvWeight_C, tsum_ite_eq]

theorem mvSummable_one (r : ℝ) : mvSummable (1 : MV) r := mvSummable_C 1 r
theorem mvMass_one (r : ℝ) : mvMass (1 : MV) r = 1 := mvMass_C 1 r

theorem mvWeight_X (s : Option (Fin 4)) (r : ℝ) :
    mvWeight (MvPowerSeries.X s) r = fun α => if α=Finsupp.single s 1 then r else 0 := by
  funext α
  simp only [mvWeight, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst α; simp [WP.multiDegree]
  · simp

theorem mvSummable_X (s : Option (Fin 4)) (r : ℝ) : mvSummable (MvPowerSeries.X s) r := by
  unfold mvSummable
  rw [mvWeight_X]
  exact (hasSum_ite_eq _ _).summable

theorem mvMass_X (s : Option (Fin 4)) (r : ℝ) : mvMass (MvPowerSeries.X s) r = r := by
  simp only [mvMass, mvWeight_X, tsum_ite_eq]

theorem mvSummable_pow {f : MV} {r : ℝ} (hf : mvSummable f r) (hf0 : mvPositive f)
    (hr : 0 ≤ r) (n : ℕ) : mvSummable (f^n) r := by
  induction n with
  | zero => simpa using mvSummable_one r
  | succ n ih => simpa only [pow_succ] using mvSummable_mul ih hf (mvPositive_pow hf0 n) hf0 hr

theorem mvMass_pow {f : MV} {r : ℝ} (hf : mvSummable f r) (hf0 : mvPositive f)
    (hr : 0 ≤ r) (n : ℕ) : mvMass (f^n) r = (mvMass f r)^n := by
  induction n with
  | zero => simpa using mvMass_one r
  | succ n ih => rw [pow_succ, mvMass_mul (mvSummable_pow hf hf0 hr n) hf (mvPositive_pow hf0 n) hf0 hr, ih, pow_succ]

open scoped MvPowerSeries.WithPiTopology

theorem geometric_inverse_eq_tsum (f : MV) (hzero : MvPowerSeries.constantCoeff f = 0) :
    (1-f)⁻¹ = ∑' n : ℕ, f^n := by
  apply (MvPowerSeries.inv_eq_iff_mul_eq_one (by simp [hzero])).2
  exact MvPowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hzero

theorem geometric_inverse_coeff_hasSum (f : MV) (hzero : MvPowerSeries.constantCoeff f = 0) (α : MVIndex) :
    HasSum (fun n : ℕ => MvPowerSeries.coeff α (f^n)) (MvPowerSeries.coeff α ((1-f)⁻¹)) := by
  rw [geometric_inverse_eq_tsum f hzero]
  exact (MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hzero).hasSum.map
    (MvPowerSeries.coeff α).toAddMonoidHom (MvPowerSeries.WithPiTopology.continuous_coeff ℝ α)

theorem mvPositive_geometric_inverse {f : MV} (hf0 : mvPositive f)
    (hzero : MvPowerSeries.constantCoeff f = 0) : mvPositive ((1-f)⁻¹) := by
  intro α
  rw [← (geometric_inverse_coeff_hasSum f hzero α).tsum_eq]
  exact tsum_nonneg fun n => mvPositive_pow hf0 n α

theorem mvWeight_geometric_inverse {f : MV} (hzero : MvPowerSeries.constantCoeff f = 0)
    (r : ℝ) (α : MVIndex) :
    mvWeight ((1-f)⁻¹) r α = ∑' n : ℕ, mvWeight (f^n) r α := by
  unfold mvWeight
  rw [← (geometric_inverse_coeff_hasSum f hzero α).tsum_eq, tsum_mul_right]

theorem mvSummable_geometric_inverse {f : MV} {r : ℝ} (hf : mvSummable f r)
    (hf0 : mvPositive f) (hr : 0 ≤ r) (hzero : MvPowerSeries.constantCoeff f = 0)
    (hsmall : mvMass f r < 1) : mvSummable ((1-f)⁻¹) r := by
  have hmass0 : 0 ≤ mvMass f r := tsum_nonneg fun α => mvWeight_nonneg hf0 hr α
  have hdouble : Summable (fun p : ℕ × MVIndex => mvWeight (f^p.1) r p.2) := by
    apply (summable_prod_of_nonneg (fun p => mvWeight_nonneg (mvPositive_pow hf0 p.1) hr p.2)).2
    refine ⟨fun n => mvSummable_pow hf hf0 hr n, ?_⟩
    change Summable (fun n => mvMass (f^n) r)
    simpa only [mvMass_pow hf hf0 hr] using summable_geometric_of_lt_one hmass0 hsmall
  change Summable (fun α => mvWeight ((1-f)⁻¹) r α)
  simpa only [mvWeight_geometric_inverse hzero, Prod.swap] using hdouble.prod_symm.prod

theorem mvMass_geometric_inverse {f : MV} {r : ℝ} (hf : mvSummable f r)
    (hf0 : mvPositive f) (hr : 0 ≤ r) (hzero : MvPowerSeries.constantCoeff f = 0)
    (hsmall : mvMass f r < 1) : mvMass ((1-f)⁻¹) r = (1-mvMass f r)⁻¹ := by
  have hmass0 : 0 ≤ mvMass f r := tsum_nonneg fun α => mvWeight_nonneg hf0 hr α
  have hdouble : Summable (fun p : ℕ × MVIndex => mvWeight (f^p.1) r p.2) := by
    apply (summable_prod_of_nonneg (fun p => mvWeight_nonneg (mvPositive_pow hf0 p.1) hr p.2)).2
    refine ⟨fun n => mvSummable_pow hf hf0 hr n, ?_⟩
    change Summable (fun n => mvMass (f^n) r)
    simpa only [mvMass_pow hf hf0 hr] using summable_geometric_of_lt_one hmass0 hsmall
  unfold mvMass
  simp_rw [mvWeight_geometric_inverse hzero]
  rw [hdouble.tsum_comm]
  change (∑' n : ℕ, mvMass (f^n) r) = _
  simp_rw [mvMass_pow hf hf0 hr]
  exact tsum_geometric_of_lt_one hmass0 hsmall

end WP.V5.PolynomialCertificate.Completion
