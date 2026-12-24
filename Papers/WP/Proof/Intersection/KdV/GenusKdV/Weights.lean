import Papers.WP.Proof.Intersection.KdV.GenusKdV.Basic
import Papers.WP.Proof.Intersection.DVVPivotTwo

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem lenardScale_eq_oddFactorial (n : ℕ) : lenardScale (n+1)=WP.oddFactorial n := by
  induction n with
  | zero => norm_num [lenardScale, WP.oddFactorial]
  | succ n ih =>
    rw [lenardScale_succ, ih, WP.oddFactorial_succ]
    ring

theorem doubleWeight_merged_normalization (n : ℕ) (L : List ℤ) (j : ℕ)
    (hj : j<L.length) (hk : 0≤L[j]!) :
    (2*(L[j]! : ℝ)+1)*WP.doubleWeight ((((n+1:ℕ):ℤ)+L[j]!-1)::L.eraseIdx j) =
      WP.doubleWeight L*((lenardScale (L[j]!.toNat+n+1):ℝ)/(lenardScale L[j]!.toNat:ℝ)) := by
  have he : (((n+1:ℕ):ℤ)+L[j]!-1).toNat=L[j]!.toNat+n := by omega
  have hc : (L[j]!.toNat:ℝ)=(L[j]!:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
  rw [WP.doubleWeight_cons, he, WP.doubleWeight_label_erase L j hj,
    ← lenardScale_eq_oddFactorial, ← lenardScale_eq_oddFactorial]
  have hn : (lenardScale L[j]!.toNat:ℝ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (lenardScale_pos _)
  rw [lenardScale_succ L[j]!.toNat]
  push_cast
  rw [hc]
  field_simp

/-- Both the handle and labelled separating weights use exactly the project's
odd factorial normalization. -/
theorem doubleWeight_two_nat (i j : ℕ) (L : List ℤ) :
    WP.doubleWeight ((i:ℤ)::(j:ℤ)::L) =
      (lenardScale (i+1):ℝ)*(lenardScale (j+1):ℝ)*WP.doubleWeight L := by
  simp only [WP.doubleWeight_cons, Int.toNat_natCast, lenardScale_eq_oddFactorial]
  ring

theorem doubleWeight_split_nat (i j : ℕ) (L : List ℤ) (I : Finset ℕ) :
    WP.doubleWeight ((i:ℤ)::WP.selected L I)*
      WP.doubleWeight ((j:ℤ)::WP.selected L ((Finset.range L.length)\I)) =
      (lenardScale (i+1):ℝ)*(lenardScale (j+1):ℝ)*WP.doubleWeight L := by
  simp only [WP.doubleWeight_cons, Int.toNat_natCast, lenardScale_eq_oddFactorial]
  calc
    _ = (WP.oddFactorial i:ℝ)*(WP.oddFactorial j:ℝ)*
        (WP.doubleWeight (WP.selected L I)*
          WP.doubleWeight (WP.selected L ((Finset.range L.length)\I))) := by ring
    _ = _ := by rw [WP.doubleWeight_selected_mul]

end WP.Analysis.DifferentialPolynomials
