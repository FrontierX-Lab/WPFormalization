import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPrimitiveBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUnconditionalString

/-! The string equation isolates a largest exponent via its successor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Analysis.DifferentialPolynomials

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Descendant

variable (P : WP.PsiTheory)
/-- The relative degree used only when a degree-one insertion is present. -/
def Dilaton : Prop :=
  ∀ (g : ℕ) (d : List ℤ), WP.Stable g d.length →
    geometricPsi g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * geometricPsi g d

theorem insert_zero (g : ℕ) (d : List ℤ) (hs : WP.Stable g d.length)
    (ih : ∀ e : List ℤ, e.length = d.length → geometricPsi g e = P.psi g e) :
    geometricPsi g (0 :: d) = P.psi g (0 :: d) := by
  rw [geometricPsi_string g d hs,P.string g d hs]
  exact Finset.sum_congr rfl fun j _ => ih _ List.length_set

theorem raise (g : ℕ) (m : ℤ) (d : List ℤ) (hs : WP.Stable g (m :: d).length)
    (hz : geometricPsi g (0 :: (m+1) :: d) = P.psi g (0 :: (m+1) :: d))
    (ih : ∀ e : List ℤ, e.length = d.length →
      geometricPsi g ((m+1) :: e) = P.psi g ((m+1) :: e)) :
    geometricPsi g (m :: d) = P.psi g (m :: d) := by
  rw [geometricPsi_string g ((m+1)::d) hs,P.string g ((m+1)::d) hs,List.length_cons,
    Finset.sum_range_succ',Finset.sum_range_succ'] at hz
  have h₀ : ((m+1) :: d).set 0 (((m+1) :: d)[0]! - 1) = m :: d := by simp
  rw [h₀] at hz
  apply add_left_cancel (a := ∑ j ∈ Finset.range d.length,
    geometricPsi g (((m+1) :: d).set (j+1) (((m+1) :: d)[j+1]! - 1)))
  rw [hz]
  refine congrArg (· + P.psi g (m :: d)) (Finset.sum_congr rfl ?_)
  intro j _
  symm
  exact ih _ List.length_set

theorem head_of_boundary (H : PrimitiveBoundary) (g : ℕ) (hg : 2 ≤ g) (ih : Lower P g)
    (m : ℤ) (d : List ℤ) (hm : 2 ≤ m) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ m)
    (hs : (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length)
    (ht : ∀ e : List ℤ, e.length = d.length →
      geometricPsi g ((m+1) :: e) = P.psi g ((m+1) :: e)) :
    geometricPsi g (m :: d) = P.psi g (m :: d) := by
  apply raise P g m d (by unfold WP.Stable; omega) _ ht
  let L := (m + 1) :: d
  have hp : ∀ i ∈ L, 2 ≤ i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · omega
    exact (hd i h).1
  have hq : 2 * (g : ℝ) + L.length - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith [Nat.cast_nonneg (α := ℝ) L.length]
  apply mul_left_cancel₀ hq
  exact (H g m d hg hm hd hs).trans
    ((lower_boundary P g hg ih L).trans (numerical_boundary P g hg L hp).symm)

end Descendant

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
