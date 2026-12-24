import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointMoments

/-! Compare genuine cotangent numbers with a numerical theory before any DVV comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

def gap (P : PsiTheory) (d : List ℤ) : ℝ :=
  geometricPsi 2 d - P.psi 2 d

variable (P : PsiTheory)

theorem gap_negative (d : List ℤ) (h : -1 ∈ d) : gap P d = 0 := by
  have hn : ∃ i ∈ d, i < 0 := ⟨-1, h, by norm_num⟩
  rw [gap, geometricPsi_vanish _ _ (.inr (.inl hn)), P.vanish _ _ (.inr (.inl hn)), sub_zero]

theorem gap_perm (d e : List ℤ) (h : d.Perm e) : gap P d = gap P e := by
  rw [gap, gap, geometricPsi_symmetry _ _ _ h, P.symmetry _ _ _ h]

theorem gap_zero (d : List ℤ) :
    gap P (0 :: d) = ∑ j ∈ Finset.range d.length, gap P (d.set j (d[j]! - 1)) := by
  have hs : Stable 2 d.length := by unfold Stable; omega
  simp only [gap, geometricPsi_string _ _ hs, P.string _ _ hs, Finset.sum_sub_distrib]

theorem gap_one (d : List ℤ) :
    gap P (1 :: d) = (2 + (d.length : ℝ)) * gap P d := by
  have hs : Stable 2 d.length := by unfold Stable; omega
  unfold gap
  rw [geometricPsi_dilaton _ _ hs, P.dilaton _ _ hs, mul_sub]
  norm_num

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
