import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.CycleMatrix
import Mathlib.Analysis.Fourier.ZMod

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Finset

lemma dft_shift (m : ℕ) [NeZero m] (f : ZMod m→ℂ) (a k : ZMod m) :
    ZMod.dft (fun j => f (j+a)) k=ZMod.stdAddChar (a*k)*ZMod.dft f k := by
  rw [ZMod.dft_apply,ZMod.dft_apply,mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro j
  change ZMod.stdAddChar (-(j*k))*f (j+a)=
    ZMod.stdAddChar (a*k)*(ZMod.stdAddChar (-((j+a)*k))*f (j+a))
  rw [←mul_assoc,←AddChar.map_add_eq_mul]
  congr 1
  congr 1
  ring

lemma dft_cycle_difference (m : ℕ) [NeZero m] (f : ZMod m→ℂ) (k : ZMod m) :
    ZMod.dft (fun j => 2*f j-f (j-1)-f (j+1)) k=
      (2-ZMod.stdAddChar (-k)-ZMod.stdAddChar k)*ZMod.dft f k := by
  have he : (fun j : ZMod m => 2*f j-f (j-1)-f (j+1))=
      (2:ℂ) • f-(fun j => f (j+(-1)))-(fun j => f (j+1)) := by
    funext j
    change 2*f j-f (j-1)-f (j+1)=2*f j-f (j+(-1))-f (j+1)
    simp only [sub_eq_add_neg]
  rw [he,map_sub,map_sub,map_smul]
  change 2*ZMod.dft f k-ZMod.dft (fun j => f (j+(-1))) k-
      ZMod.dft (fun j => f (j+1)) k=_
  rw [dft_shift,dft_shift,neg_one_mul,one_mul]
  ring

end WP.V5.CoefficientsVolume.GraphCycleLowCount
