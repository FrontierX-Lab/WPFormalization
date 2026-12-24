import Mathlib

noncomputable section
namespace WP.V5.Spectral.CoefficientComposite
open Finset

def shiftedMomentCoefficient (leading : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j=1 then leading else a (j-1)

/-- Exact division/reindexing between the unnormalized orbital expansion and
source omega_j/g^j. It is valid at R=0 and retains every coefficient. -/
theorem normalized_moment_sum (leading : ℝ) (a : ℕ → ℝ) (R : ℕ) (g : ℝ) :
    (leading+∑j∈Icc 1 R,a j/g^j)/g=
      ∑j∈Icc 1 (R+1),shiftedMomentCoefficient leading a j/g^j := by
  induction R with
  | zero => simp [shiftedMomentCoefficient]
  | succ R ih =>
    have hl : (∑j∈Icc 1 (R+1),a j/g^j)=(∑j∈Icc 1 R,a j/g^j)+a (R+1)/g^(R+1) :=
      sum_Icc_succ_top (by omega) _
    have hr : (∑j∈Icc 1 (R+2),shiftedMomentCoefficient leading a j/g^j)=
        (∑j∈Icc 1 (R+1),shiftedMomentCoefficient leading a j/g^j)+a (R+1)/g^(R+2) := by
      rw [show R+2=(R+1)+1 by omega,sum_Icc_succ_top (by omega)]
      simp only [shiftedMomentCoefficient,ite_eq_right (show R+1+1≠1 by omega),Nat.add_sub_cancel]
    change (leading+∑j∈Icc 1 (R+1),a j/g^j)/g=
      ∑j∈Icc 1 (R+2),shiftedMomentCoefficient leading a j/g^j
    rw [hl,hr,←add_assoc,add_div,ih]
    congr 1
    rw [div_div,←pow_succ]
end WP.V5.Spectral.CoefficientComposite
