import Papers.WP.Proof.Combinatorics.V5GraphLabels
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LiteralIdentification

/-! The source coefficient normalization with the actual ROOT FUNCTIONAL
in place of a root volume. The functional can be signed; no positivity or
ratio-to-volume hypothesis is used. Existing exact dimension/parent and
boundary coefficient identities are reused on SAME G. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators
universe u v
namespace WP.V5.RootFunctional
open WP.External WP.V5.Stage1.GraphLabels WP.V5.Stage1.BoundaryGraph
open WP.Task2.CoefficientsWindows

def normalizedFunctional (h a k:ℕ)(I:ℝ):ℝ:=I/(2*Real.pi^2)^(dimension h (a+k))

def labelledFunctionalTerm (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (g n a:ℕ){b:ℕ}(gen deg m:Fin b→ℕ)(L:∀i,Fin (deg i)→ℝ)(I:ℝ):ℝ:=
 I*(n.factorial:ℝ)*(∏i,wpVolume G (gen i) (deg i+m i)
   (extendBoundaryLengths (deg i+m i) (L i)))/
   ((a.factorial:ℝ)*(∏i,((m i).factorial:ℝ))*cuspVolume G g n)

/-- Arbitrary signed root I has exactly the original n*P^(sigma-k)/a!
coefficient after its genuine dimension normalization. ALL exterior factors,
physical boundary vectors, factorials and original Euler equations remain. -/
theorem actual_signed_term_normalization (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (g n h a k sigma b:ℕ)(gen deg m:Fin b→ℕ)(L:∀i,Fin (deg i)→ℝ)(I:ℝ)
 (hn:1≤n)(hParent:Stable g n)(hOutside:∀i,Stable (gen i) (deg i+m i))
 (hRoot:Stable h (a+k))
 (hEuler:(∑i,(gen i:ℤ))+(h:ℤ)+(k:ℤ)-(sigma:ℤ)=(g:ℤ)+b)
 (hSlots:(∑i,(deg i:ℤ))=(k:ℤ)-2*(sigma:ℤ))
 (hCusps:(∑i,(m i:ℤ))+(a:ℤ)=(n:ℤ)):
 labelledFunctionalTerm P G g n a gen deg m L I=
   ((n:ℝ)*(2*Real.pi^2)^((sigma:ℤ)-(k:ℤ))/(a.factorial:ℝ))*
     normalizedFunctional h a k I *
       ((∏i,boundaryCoefficient P G (gen i) (deg i) (L i) (m i))/
         realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)):=by
 let Q:ℝ:=2*Real.pi^2
 let po:ℝ:=∏i,Q^(dimension (gen i) (deg i+m i))
 let pc:ℝ:=Q^(dimension h (a+k))
 let pp:ℝ:=Q^(dimension g n)
 have hQ:Q≠0:=by dsimp [Q];positivity
 have hpo:po≠0:=Finset.prod_ne_zero_iff.mpr (fun _ _=>pow_ne_zero _ hQ)
 have hpc:pc≠0:=pow_ne_zero _ hQ
 have hpp:pp≠0:=pow_ne_zero _ hQ
 have hdim:=graph_dimension_balance g n k sigma b 1 gen deg m
   (fun _=>h) (fun _=>a) (fun _=>k) hParent hOutside (fun _=>hRoot)
   (by simpa only [Fin.sum_univ_one,Nat.cast_one] using congrArg (fun z:ℤ=>z+1) hEuler)
   hSlots (by simp) (by simpa only [Fin.sum_univ_one] using hCusps)
 simp only [Fin.sum_univ_one] at hdim
 have hpow:po*pc=pp*Q^((sigma:ℤ)-(k:ℤ)):=by
   dsimp [po,pc,pp]
   rw [Finset.prod_pow_eq_pow_sum,←pow_add]
   have hs:(((∑i,dimension (gen i) (deg i+m i))+dimension h (a+k):ℕ):ℤ)=
       (dimension g n:ℤ)+((sigma:ℤ)-(k:ℤ)):=by push_cast;omega
   rw [←zpow_natCast,hs,zpow_add₀ hQ,zpow_natCast]
 have hcoef:(∏i,boundaryCoefficient P G (gen i) (deg i) (L i) (m i))=
     (∏i,wpVolume G (gen i) (deg i+m i) (extendBoundaryLengths (deg i+m i) (L i)))/
       (po*(∏i,((m i).factorial:ℝ))):=by
   have ht(i):boundaryCoefficient P G (gen i) (deg i) (L i) (m i)=
     wpVolume G (gen i) (deg i+m i) (extendBoundaryLengths (deg i+m i) (L i))/
       (Q^(dimension (gen i) (deg i+m i))*((m i).factorial:ℝ)):=by
     rw [boundaryCoefficient,ite_eq_left (hOutside i)]
   simp_rw [ht]
   simp only [Finset.prod_div_distrib,Finset.prod_mul_distrib,po]
 have haf:(a.factorial:ℝ)≠0:=by positivity
 have hmf:(∏i,((m i).factorial:ℝ))≠0:=by positivity
 have hnf:((n-1).factorial:ℝ)≠0:=by positivity
 have hcv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
 have hfac:(n.factorial:ℝ)=(n:ℝ)*((n-1).factorial:ℝ):=by
   have he:n=n-1+1:=by omega
   conv_lhs=>rw [he,Nat.factorial_succ]
   rw [Nat.cast_mul]
   congr 1
   exact_mod_cast he.symm
 rw [labelledFunctionalTerm,normalizedFunctional,hcoef,parent_coefficient_geometric P G g n hn hParent]
 change _=((n:ℝ)*Q^((sigma:ℤ)-(k:ℤ))/(a.factorial:ℝ))*(I/pc)*
   (((∏i,wpVolume G (gen i) (deg i+m i) (extendBoundaryLengths (deg i+m i) (L i)))/
     (po*(∏i,((m i).factorial:ℝ))))/(cuspVolume G g n/(pp*((n-1).factorial:ℝ))))
 rw [hfac]
 field_simp [haf,hmf,hnf,hcv.ne',hpo,hpc,hpp]
 linear_combination (I*(∏i,wpVolume G (gen i) (deg i+m i)
   (extendBoundaryLengths (deg i+m i) (L i))))*hpow

end WP.V5.RootFunctional
