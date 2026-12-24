import Mathlib
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! Integer exponent sums prove genuine ambient primitivity. No primitive
cuff or source-family identification is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelCuffProof

def exponentSum (b : Bool) : FreeGroup Bool→*Multiplicative ℤ :=
  FreeGroup.lift (fun a=>Multiplicative.ofAdd (if a=b then 1 else 0))

/-- A unit integer exponent sum rules out every proper positive power. -/
lemma unit_exponent_primitive (φ : FreeGroup Bool→*Multiplicative ℤ)
    (a : FreeGroup Bool) (ha : |(φ a).toAdd|=1) :
    a ≠ 1 ∧ ∀ (b : FreeGroup Bool) (m : ℕ), 2 ≤ m → b^m ≠ a := by
  constructor
  · intro he
    rw [he,map_one] at ha
    norm_num at ha
  · intro b m hm he
    have hφ:=congrArg (fun x=>(φ x).toAdd) he
    rw [map_pow,toAdd_pow,nsmul_eq_mul] at hφ
    have hm2 : (2:ℤ) ≤ (m:ℤ) := by exact_mod_cast hm
    rw [←hφ,abs_mul] at ha
    have hm0 : (0:ℤ) ≤ (m:ℤ) := Int.natCast_nonneg _
    rw [abs_of_nonneg hm0] at ha
    have hnonzero : (φ b).toAdd ≠ 0 := by
      intro hz
      rw [hz,abs_zero,mul_zero] at ha
      contradiction
    have hb : (1:ℤ) ≤ |(φ b).toAdd| := Int.one_le_abs hnonzero
    nlinarith

lemma free_A_primitive :
    FreeGroup.of true ≠ 1 ∧ ∀ (b : FreeGroup Bool) (m : ℕ), 2 ≤ m →
      b^m ≠ FreeGroup.of true := by
  apply unit_exponent_primitive (exponentSum true)
  unfold exponentSum
  rw [FreeGroup.lift_apply_of]
  norm_num

lemma free_B_primitive :
    FreeGroup.of false ≠ 1 ∧ ∀ (b : FreeGroup Bool) (m : ℕ), 2 ≤ m →
      b^m ≠ FreeGroup.of false := by
  apply unit_exponent_primitive (exponentSum false)
  unfold exponentSum
  rw [FreeGroup.lift_apply_of]
  norm_num

lemma free_AB_primitive :
    FreeGroup.of true*FreeGroup.of false ≠ 1 ∧ ∀ (b : FreeGroup Bool) (m : ℕ), 2 ≤ m →
      b^m ≠ FreeGroup.of true*FreeGroup.of false := by
  apply unit_exponent_primitive (exponentSum true)
  unfold exponentSum
  rw [map_mul,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,toAdd_mul]
  norm_num

end WP.V5.Spectral.FunnelCuffProof
