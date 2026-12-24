import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPolynomial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBeta
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSlices

/-! Finite integration of an arbitrary expansion in odd divided powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Leading

def single (k : ℕ) (x y : ℝ) :=
  closedValue (2*k+1) x y / (2*k+1).factorial

def both (u v : ℕ) (x : ℝ) := single (u+v+1) x 0

variable {ι : Type} {x : ℝ}

theorem single_eval (k : ℕ) (hx : 0 < x) (y : ℝ) :
    (∫ t, M (2*k+1) t * fourMarkedNormalizedGap x y t ∂pos) = single k x y := by
  have hn : Odd (2*k+1) := ⟨k,rfl⟩
  rw [divided_value hn hx,closed_value hn,single]

theorem both_eval (u v : ℕ) (hx : 0 < x) :
    (∫ t, ∫ s, M (2*u+1) t * M (2*v+1) s * fourMarkedNormalizedGap x 0 (t+s) ∂pos ∂pos) =
      both u v x := by
  have hu : Odd (2*u+1) := ⟨u,rfl⟩
  have hv : Odd (2*v+1) := ⟨v,rfl⟩
  rw [double_value hu hv hx,closed_value ((hu.add_odd hv).add_odd odd_one),both,single,
    show 2*u+1+(2*v+1)+1 = 2*(u+v+1)+1 by omega]

theorem single_sum (hx : 0 < x) (y : ℝ) (I : Finset ι) (r : ι → ℝ) (u : ι → ℕ) :
    (∫ t, (∑ i ∈ I, r i * M (2*u i+1) t) * fourMarkedNormalizedGap x y t ∂pos) =
      ∑ i ∈ I, r i * single (u i) x y := by
  simp only [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (divided _ hx y).const_mul (r i))]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,single_eval _ hx]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
