import Papers.WP.Proof.Intersection.Uniqueness
import Papers.WP.Proof.Intersection.GenusZero
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourLogDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPureField
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPsiLowGenus

/-! The full four-point mixed transform from string and the logarithmic degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

local notation "r₃" => (show 2 < 2 * 0 + 3 from by decide)
local notation "r₄" => (show 2 < 2 * 0 + 4 from by decide)
local notation "d₄" => (![1,0,0,0] : Fin 4 → ℕ)


open WP.Analysis.DifferentialPolynomials

theorem geometricKappaSum_low_genus {g : ℕ} (hg : g ≤ 1) (P : WP.PsiTheory) (d : List ℕ) :
    geometricKappaSum g d = kappaPsiSum P g d := by
  rw [P.eq_of_unique topologicalPsiTheory]
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (· * _) (geometricPsi_low_genus hg _)

theorem kappaPsiSum_one (P : WP.PsiTheory) (g : ℕ) (d : List ℕ)
    (h : WP.deficit g d = 1) : kappaPsiSum P g d = WP.pure P g (d ++ [2]) := by
  unfold kappaPsiSum
  generalize WP.deficit g d = m at h ⊢
  subst m
  norm_num [WP.backgrounds_one,WP.backgroundDegrees]
  rfl

theorem four_mixed_transform (P : WP.PsiTheory) (d : Fin 4 → ℕ)
    (hd : ∑ i, d i ≤ WP.dimension 0 4) :
    actualMixed r₄ (WP.dimension 0 4 - ∑ i, d i) d /
      (WP.dimension 0 4 - ∑ i, d i).factorial = kappaPsiSum P 0 (List.ofFn d) := by
  rcases hd.eq_or_lt with ht|ht
  · exact (actualKappaSum_top _ _ d r₄ ht).trans
      (geometricKappaSum_low_genus (by decide) P _)
  have hz : d = 0 := by
    have ha : ∑ i, d i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht)
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (d j))).mp ha i
      (Finset.mem_univ i)
  subst d
  rw [kappaPsiSum_one P _ _ (by decide)]
  change _ = WP.pure P 0 [0,0,0,0,2]
  rw [WP.pure_genus_zero P _ (by decide) (by decide)]
  norm_num [show WP.dimension 0 4 = 1 from rfl,four_log_degree,Nat.factorial]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
