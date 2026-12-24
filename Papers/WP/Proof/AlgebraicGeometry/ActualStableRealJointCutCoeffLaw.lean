import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutExcess

/-! The unsigned recursion with any common cutoff containing the physical support. -/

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

theorem extended_convolution (h : Scaled g P) (p : ℕ) (d : List ℕ)
    (hh : 2 ≤ WP.complexity g (d.length + 1))
    (m : ℕ) (hm : WP.deficit g (p :: d) ≤ m) :
    coeff g (p :: d).get = ∑ l ∈ Finset.range (m + 1),
      kernelWeight l * coeffChildren g (p + l) (d.map Int.ofNat) := by
  by_cases hd : (p :: d).sum ≤ WP.dimension g (d.length + 1)
  · rw [scaled_convolution h p d hh hd]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun l _ hl => ?_
    have hlt := mt Finset.mem_range.mpr hl
    rw [WP.deficit,List.length_cons] at hlt
    rw [raised_excess _ _ _ _ (by omega),mul_zero]
  have he : coeff g (p :: d).get = 0 := by
    unfold coeff
    apply ite_eq_right
    rintro ⟨_,e⟩
    rw [← List.sum_ofFn,List.ofFn_get] at e
    exact hd e
  rw [he]
  refine (Finset.sum_eq_zero fun l _ => ?_).symm
  rw [raised_excess _ _ _ _ (by omega),mul_zero]

def CoeffLaw (g : ℕ) : Prop :=
  ∀ (p : ℕ) (d : List ℕ), 2 ≤ WP.complexity g (d.length + 1) →
    ∀ m, WP.deficit g (p :: d) ≤ m →
      coeff g (p :: d).get = ∑ l ∈ Finset.range (m + 1),
        kernelWeight l * natChildren g (p + l) d

theorem scaled_law (h : Scaled g P) : CoeffLaw g := by
  intro p d hh m hm
  rw [extended_convolution h p d hh m hm]
  exact Finset.sum_congr rfl fun l _ => congrArg _ (unsigned g (p + l) d)

theorem all_coeff (b : Descendant.PrimitiveBoundary) (g : ℕ) : CoeffLaw g :=
  scaled_law (scaled_all b g)

theorem low_coeff (hg : g ≤ 1) : CoeffLaw g :=
  scaled_law (scaled_low hg WP.Analysis.DifferentialPolynomials.topologicalPsiTheory)

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
