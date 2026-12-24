import Papers.WP.Proof.Local.SourceRootFunctional.Cusps
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.AllocatedDefinitions

/-! All original exterior genus allocations stay inside the SAME actual
boundary series. The signed root functional is independent of this finite
allocation and is not replaced by a volume ratio or supplied coefficient. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
universe u v
namespace WP.V5.RootFunctional
open WP.External WP.V5.Stage1.BoundaryGraph WP.Task2.CoefficientsWindows

def labelledFunctionalGenusSum (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (g n a:ℕ){b:ℕ}(A:Finset (Fin b→ℕ))(deg:Fin b→ℕ)(L:∀i,Fin (deg i)→ℝ)(I:ℝ):ℝ:=
 ∑gen∈A,labelledFunctionalAllocation P G g n a gen deg L I

theorem actual_signed_genus_coefficient (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (g n h a k sigma b:ℕ)(A:Finset (Fin b→ℕ))(deg:Fin b→ℕ)(L:∀i,Fin (deg i)→ℝ)(I:ℝ)
 (hn:1≤n)(hParent:Stable g n)(ha:a≤n)(hRoot:Stable h (a+k))
 (hEuler:∀gen∈A,(∑i,(gen i:ℤ))+(h:ℤ)+(k:ℤ)-(sigma:ℤ)=(g:ℤ)+b)
 (hSlots:(∑i,(deg i:ℤ))=(k:ℤ)-2*(sigma:ℤ)):
 labelledFunctionalGenusSum P G g n a A deg L I=
   ((n:ℝ)*(2*Real.pi^2)^((sigma:ℤ)-(k:ℤ))/(a.factorial:ℝ))*
     normalizedFunctional h a k I *
       (PowerSeries.coeff (n-a) (allocatedBoundarySeries P G deg L A)/
         realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)):=by
 rw [labelledFunctionalGenusSum,allocatedBoundarySeries,map_sum,Finset.sum_div,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro gen hg
 exact actual_signed_cusp_convolution P G g n h a k sigma b gen deg L I
   hn hParent ha hRoot (hEuler gen hg) hSlots

end WP.V5.RootFunctional
