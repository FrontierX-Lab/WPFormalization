import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates
import Papers.WP.Proof.Geometry.PeriodicCutoffs.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.CuspPartitionArea
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Stage1.PeriodicPartition

/-- The concrete nonnegative weight of the actual SL cusp coordinate. -/
def cuspWeight (P : SL(2,ℝ)) (z : ℍ) : ℝ≥0∞ :=
  ENNReal.ofReal (periodWeight 1 (cuspCoordinates P z).1)

theorem cuspWeight_measurable (P : SL(2,ℝ)) : Measurable (cuspWeight P) :=
  (periodWeight_contDiff 1).continuous.measurable.comp
    ((cuspCoordinates P).continuous.fst.measurable) |>.ennreal_ofReal

def powerParameter (A : SL(2,ℝ)) (n : ℤ) : Subgroup.zpowers A :=
  ⟨A^n, Subgroup.zpow_mem_zpowers A n⟩

theorem powerParameter_bijective (P A : SL(2,ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) :
    Function.Bijective (powerParameter A) := by
  constructor
  · intro m n he
    have heA : A^m=A^n := congrArg Subtype.val he
    have hz := congrArg (fun B : SL(2,ℝ) => (cuspCoordinates P (B • UpperHalfPlane.I)).1) heA
    rw [cuspCoordinates_zpow P A q hform, cuspCoordinates_zpow P A q hform] at hz
    have heq : (m : ℝ) * q = (n : ℝ) * q := by simpa only [Prod.fst] using add_left_cancel hz
    have hmn : (m : ℝ)=(n : ℝ) := mul_right_cancel₀ hq heq
    exact_mod_cast hmn
  · intro gamma
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp gamma.property
    exact ⟨n, Subtype.ext hn⟩

/-- A proved parameterization of the literal cyclic subgroup, preserving
central signs in SL. It is not a chosen model identification. -/
def powerEquiv (P A : SL(2,ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) :
    ℤ ≃ Subgroup.zpowers A :=
  Equiv.ofBijective (powerParameter A) (powerParameter_bijective P A q hq hform)

theorem nonnegative_periodWeight_sum (x : ℝ) :
    (∑' n : ℤ, ENNReal.ofReal (periodWeight 1 (x+n))) = 1 := by
  have hs : HasSum (fun n : ℤ => periodWeight 1 (x+n)) 1 := by
    simpa only [mul_one] using actual_periodWeight_hasSum 1 (by norm_num) x
  have he := ENNReal.ofReal_tsum_of_nonneg
    (fun n : ℤ => (periodWeight_bounds 1 (x+n)).1) hs.summable
  rw [hs.tsum_eq, ENNReal.ofReal_one] at he
  exact he.symm

/-- The concrete weight is an actual orbit partition on the literal
signed unit-width cyclic group. No orbit-sum assumption is left. -/
theorem actual_unit_width_cusp_partition (P A : SL(2,ℝ)) (eps : ℝ)
    (heps : eps=1 ∨ eps= -1)
    (hform : inFrame P A = unipotent eps ∨ inFrame P A = -unipotent eps)
    (z : ℍ) :
    (∑' gamma : Subgroup.zpowers A, cuspWeight P (gamma • z)) = 1 := by
  have hq : eps ≠ 0 := by rcases heps with h|h <;> rw [h] <;> norm_num
  let e := powerEquiv P A eps hq hform
  calc
    _ = ∑' n : ℤ, cuspWeight P ((powerParameter A n) • z) := (e.tsum_eq _).symm
    _ = ∑' n : ℤ, ENNReal.ofReal (periodWeight 1 ((cuspCoordinates P z).1+n*eps)) := by
      apply tsum_congr
      intro n
      change ENNReal.ofReal (periodWeight 1 (cuspCoordinates P (A^n • z)).1) = _
      rw [cuspCoordinates_zpow P A eps hform]
    _ = 1 := by
      rcases heps with h|h
      · simpa only [h, mul_one] using nonnegative_periodWeight_sum ((cuspCoordinates P z).1)
      · rw [h]
        have he := (Equiv.neg ℤ).tsum_eq
          (fun n : ℤ => ENNReal.ofReal (periodWeight 1 ((cuspCoordinates P z).1+n)))
        simp only [Equiv.neg_apply, Int.cast_neg] at he
        simpa only [mul_neg_one] using he.trans (nonnegative_periodWeight_sum ((cuspCoordinates P z).1))

end WP.V5.Stage1.CuspPartitionArea
