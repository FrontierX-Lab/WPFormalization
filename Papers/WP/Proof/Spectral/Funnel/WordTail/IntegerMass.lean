import Papers.WP.Proof.Spectral.Funnel.WordTail.Weight
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelWordTail
open Real Finset

def integerPowerWeight (z : ℝ) (m : ℤ) : ℝ := |(m:ℝ)|^(-2*z)
def integerPowerMass (z : ℝ) : ℝ := ∑'m:ℤ,integerPowerWeight z m
def blockPowerWeight (z : ℝ) {q : ℕ} (m : Fin q→ℤ) : ℝ :=
  ∏i:Fin q,integerPowerWeight z (m i)

lemma integer_power_weight_nonneg (z : ℝ) (m : ℤ) : 0 ≤ integerPowerWeight z m :=
  Real.rpow_nonneg (abs_nonneg _) _

lemma integer_power_weight_zero {z : ℝ} (hz : 0 < z) : integerPowerWeight z 0=0 := by
  unfold integerPowerWeight
  simp only [Int.cast_zero,abs_zero]
  exact Real.zero_rpow (by linarith)

lemma integer_power_summable {z : ℝ} (hz : 1 / 2 < z) :
    Summable (integerPowerWeight z) := by
  change Summable (fun m : ℤ => |(m:ℝ)|^(-2*z))
  simpa only [neg_mul] using
    (Real.summable_abs_int_rpow (b:=2*z) (by linarith))

/-- Exact source mass: both signs of every nonzero integer power are counted.
The zero integer has weight0, so it supplies no fictitious word. -/
lemma integer_power_mass_eq_pseries {z : ℝ} (hz : 1 / 2 < z) :
    integerPowerMass z=2*∑'n:ℕ,((n+1:ℕ):ℝ)^(-2*z) := by
  have he : Function.Even (integerPowerWeight z) := by
    intro m
    simp only [integerPowerWeight,Int.cast_neg,abs_neg]
  rw [integerPowerMass,tsum_int_eq_zero_add_two_mul_tsum_pnat he (integer_power_summable hz),
    integer_power_weight_zero (by linarith : 0 < z),zero_add]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  congr 1
  calc
    _ = ∑'n:ℕ+,((n:ℕ):ℝ)^(-2*z) := by
      apply tsum_congr
      intro n
      simp only [integerPowerWeight,Int.cast_natCast,
        abs_of_nonneg (show (0:ℝ) ≤ ((n:ℕ):ℝ) from Nat.cast_nonneg _)]
    _ = _ := tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>(n:ℝ)^(-2*z))

lemma block_power_weight_nonneg (z : ℝ) {q : ℕ} (m : Fin q→ℤ) :
    0 ≤ blockPowerWeight z m :=
  Finset.prod_nonneg (fun i _=>integer_power_weight_nonneg z (m i))

/-- Actual all-index integer-block sum; no probability or arbitrary
coefficient sequence is supplied. The original power q is retained exactly. -/
theorem integer_block_mass {z : ℝ} (hz : 1 / 2 < z) (q : ℕ) :
    Summable (fun m:Fin q→ℤ => blockPowerWeight z m) ∧
      (∑'m:Fin q→ℤ,blockPowerWeight z m) = (integerPowerMass z)^q := by
  induction q with
  | zero =>
    have hs : Summable (fun m:Fin 0→ℤ => blockPowerWeight z m) := Summable.of_finite
    refine ⟨hs,?_⟩
    simp [blockPowerWeight,tsum_fintype]
  | succ q ih =>
    let e := Fin.consEquiv (fun _:Fin (q + 1)=>ℤ)
    have hs := (integer_power_summable hz).mul_of_nonneg ih.1
      (fun m=>integer_power_weight_nonneg z m) (fun m=>block_power_weight_nonneg z m)
    have he : (fun m:Fin (q + 1)→ℤ => blockPowerWeight z m) ∘ e =
        (fun p:ℤ×(Fin q→ℤ)=>integerPowerWeight z p.1*blockPowerWeight z p.2) := by
      funext p
      simp only [Function.comp_apply,blockPowerWeight,Fin.prod_univ_succ,e,
        Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    have ht : Summable (fun m:Fin (q + 1)→ℤ => blockPowerWeight z m) :=
      e.summable_iff.mp (he.symm ▸ hs)
    refine ⟨ht,?_⟩
    calc
      _ = ∑'p:ℤ×(Fin q→ℤ),integerPowerWeight z p.1*blockPowerWeight z p.2 := by
        rw [←e.tsum_eq]
        exact tsum_congr (fun p=>congrFun he p)
      _ = integerPowerMass z * (∑'m:Fin q→ℤ,blockPowerWeight z m) :=
        ((integer_power_summable hz).tsum_mul_tsum ih.1 hs).symm
      _ = (integerPowerMass z)^(q+1) := by rw [ih.2,pow_succ];ring
end WP.V5.Spectral.FunnelWordTail
