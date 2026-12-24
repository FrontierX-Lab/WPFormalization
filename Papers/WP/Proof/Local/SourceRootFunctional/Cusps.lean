import Papers.WP.Proof.Local.SourceRootFunctional.Term
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-! The original finite cusp-allocation convolution, now for a signed
root functional rather than a root volume. No positivity of that
functional, analytic radius or asymptotic estimate is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Classical
universe u v
namespace WP.V5.RootFunctional
open WP.External WP.V5.Stage1.BoundaryGraph WP.Task2.CoefficientsWindows

def labelledFunctionalAllocation (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (g n a:ℕ){b:ℕ}(gen deg:Fin b→ℕ)(L:∀i,Fin (deg i)→ℝ)(I:ℝ):ℝ:=
 ∑m∈Finset.finsuppAntidiag Finset.univ (n-a),
   if ∀i,Stable (gen i) (deg i+m i) then labelledFunctionalTerm P G g n a gen deg m L I else 0

theorem actual_signed_cusp_convolution (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (g n h a k sigma b:ℕ)(gen deg:Fin b→ℕ)(L:∀i,Fin (deg i)→ℝ)(I:ℝ)
 (hn:1≤n)(hParent:Stable g n)(ha:a≤n)(hRoot:Stable h (a+k))
 (hEuler:(∑i,(gen i:ℤ))+(h:ℤ)+(k:ℤ)-(sigma:ℤ)=(g:ℤ)+b)
 (hSlots:(∑i,(deg i:ℤ))=(k:ℤ)-2*(sigma:ℤ)):
 labelledFunctionalAllocation P G g n a gen deg L I=
   ((n:ℝ)*(2*Real.pi^2)^((sigma:ℤ)-(k:ℤ))/(a.factorial:ℝ))*
     normalizedFunctional h a k I *
       (PowerSeries.coeff (n-a) (∏i,boundarySeries P G (gen i) (deg i) (L i))/
         realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)):=by
 rw [labelledFunctionalAllocation,PowerSeries.coeff_prod,Finset.sum_div,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro m hm
 simp only [boundarySeries,PowerSeries.coeff_mk]
 by_cases hs:∀i,Stable (gen i) (deg i+m i)
 · rw [ite_eq_left hs]
   have hmSum:=(Finset.mem_finsuppAntidiag.mp hm).1
   change (∑i:Fin b,m i)=n-a at hmSum
   have hnat:(∑i:Fin b,m i)+a=n:=by rw [hmSum,Nat.sub_add_cancel ha]
   have hCusps:(∑i,(m i:ℤ))+(a:ℤ)=(n:ℤ):=by exact_mod_cast hnat
   exact actual_signed_term_normalization P G g n h a k sigma b gen deg m L I
     hn hParent hs hRoot hEuler hSlots hCusps
 · rw [ite_eq_right hs]
   have hz:(∏i,boundaryCoefficient P G (gen i) (deg i) (L i) (m i))=0:=by
     obtain ⟨i,hi⟩:=not_forall.mp hs
     apply Finset.prod_eq_zero (Finset.mem_univ i)
     exact ite_eq_right hi
   rw [hz,zero_div,mul_zero]

/-- The untruncated coefficient identity (S.7) for one pattern and fixed
exterior genera. The sum uses the original normalized WP volume weight
including the cusp-label multinomial. -/
theorem sublinear_label_dictionary (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n h a k sigma b : ℕ) (gen deg : Fin b → ℕ)
    (hn : 1 ≤ n) (hParent : Stable g n) (ha : a ≤ n) (hRoot : Stable h (a+k))
    (hEuler : (∑ i, (gen i : ℤ)) + (h : ℤ) + (k : ℤ) - (sigma : ℤ) = (g : ℤ) + b)
    (hSlots : (∑ i, (deg i : ℤ)) = (k : ℤ) - 2 * (sigma : ℤ)) :
    (∑ m ∈ Finset.finsuppAntidiag Finset.univ (n-a),
      if ∀ i, Stable (gen i) (deg i + m i) then
        ((n.factorial : ℝ) / ((a.factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))) *
          (cuspVolume G h (a+k) * ∏ i, cuspVolume G (gen i) (deg i + m i)) /
          cuspVolume G g n else 0) =
    ((n : ℝ) * (2 * Real.pi^2)^((sigma : ℤ) - (k : ℤ)) / (a.factorial : ℝ)) *
      (cuspVolume G h (a+k) / (2 * Real.pi^2)^(dimension h (a+k))) *
      (PowerSeries.coeff (n-a) (∏ i, cuspSeries P (gen i) (deg i)) /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  have hzero (p m : ℕ) :
      extendBoundaryLengths (p+m) (fun _ : Fin p => (0 : ℝ)) = fun _ => 0 := by
    funext i
    simp [extendBoundaryLengths]
  have hseries (i : Fin b) :
      boundarySeries P G (gen i) (deg i) (fun _ => 0) = cuspSeries P (gen i) (deg i) := by
    ext j
    simp only [boundarySeries, cuspSeries, PowerSeries.coeff_mk, boundaryCoefficient]
    split_ifs with hs
    · rw [hzero, cusp_coefficient_geometric P G _ _ _ hs]
      rfl
    · exact (cusp_coefficient_unstable P _ _ _ hs).symm
  have hExact := actual_signed_cusp_convolution P G g n h a k sigma b gen deg
    (fun _ _ => 0) (cuspVolume G h (a+k)) hn hParent ha hRoot hEuler hSlots
  simp_rw [hseries, normalizedFunctional] at hExact
  rw [← hExact]
  unfold labelledFunctionalAllocation
  apply Finset.sum_congr rfl
  intro m _
  split_ifs
  · unfold labelledFunctionalTerm
    simp_rw [hzero]
    change _ = cuspVolume G h (a+k) * (n.factorial : ℝ) *
      (∏ i, cuspVolume G (gen i) (deg i + m i)) /
        ((a.factorial : ℝ) * (∏ i, ((m i).factorial : ℝ)) * cuspVolume G g n)
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rfl

end WP.V5.RootFunctional
