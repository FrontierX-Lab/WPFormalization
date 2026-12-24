import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutChildrenScale

/-! A positive convolution on actual divided-power coefficients in their physical scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting

open WP.PositiveConvolution

variable {g : ℕ} {P : WP.PsiTheory}

theorem raised_deficit (p l : ℕ) (d : List ℕ) (hs : WP.Stable g (d.length + 1))
    (hd : (p :: d).sum ≤ WP.dimension g (d.length + 1)) :
    signedDeficit g (((p + l : ℕ) : ℤ) :: d.map Int.ofNat) =
      (WP.deficit g (p :: d) : ℤ) - l := by
  rw [← signedDeficit_map_nat g (p :: d) hs hd]
  simp only [List.map_cons,signedDeficit,List.length_cons,List.sum_cons]
  have e : Int.ofNat p = (p : ℤ) := rfl
  omega

theorem scaled_convolution (h : Scaled g P) (p : ℕ) (d : List ℕ)
    (hh : 2 ≤ WP.complexity g (d.length + 1))
    (hd : (p :: d).sum ≤ WP.dimension g (d.length + 1)) :
    coeff g (p :: d).get = ∑ l ∈ Finset.range (WP.deficit g (p :: d) + 1),
      kernelWeight l * coeffChildren g (p + l) (d.map Int.ofNat) := by
  have hs : WP.Stable g (d.length + 1) := by unfold WP.complexity at hh; unfold WP.Stable; omega
  rw [h _ le_rfl,WP.normalized_positive_convolution P g p d 0 hh hd ⟨le_rfl,WP.y₀_pos.le⟩,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have he := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rw [children_scale h,raised_deficit p l d hs hd,← Nat.cast_sub he,zpow_natCast,
    kernelWeight,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le he]

theorem coeff_recursion (b : Descendant.PrimitiveBoundary) (g p : ℕ) (d : List ℕ)
    (hh : 2 ≤ WP.complexity g (d.length + 1))
    (hd : (p :: d).sum ≤ WP.dimension g (d.length + 1)) :
    coeff g (p :: d).get = ∑ l ∈ Finset.range (WP.deficit g (p :: d) + 1),
      kernelWeight l * coeffChildren g (p + l) (d.map Int.ofNat) :=
  scaled_convolution (scaled_all b g) p d hh hd

theorem coeff_recursion_low (hg : g ≤ 1) (p : ℕ) (d : List ℕ)
    (hh : 2 ≤ WP.complexity g (d.length + 1))
    (hd : (p :: d).sum ≤ WP.dimension g (d.length + 1)) :
    coeff g (p :: d).get = ∑ l ∈ Finset.range (WP.deficit g (p :: d) + 1),
      kernelWeight l * coeffChildren g (p + l) (d.map Int.ofNat) :=
  scaled_convolution (scaled_low hg WP.Analysis.DifferentialPolynomials.topologicalPsiTheory)
    p d hh hd

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
