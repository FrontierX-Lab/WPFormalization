import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.Power
import Papers.WP.Proof.Coefficients.V5FixedGenusTails.BoundaryTails
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.CoefficientOrder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators
universe u v
namespace WP.V5.FixedGenusConvolution
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.FixedGenusTails

lemma critical_coeff_mul (A B:PowerSeries ℝ)(r:ℝ)(n:ℕ):
 PowerSeries.coeff n (A*B)*r^n=
  ∑i∈Finset.range (n+1),(PowerSeries.coeff i A*r^i)*(PowerSeries.coeff (n-i) B*r^(n-i)):=by
 rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro i hi
 have hni:i≤n:=by have:=Finset.mem_range.mp hi;omega
 have hsum:i+(n-i)=n:=by omega
 have hp:r^n=r^i*r^(n-i):=by rw [←pow_add,hsum]
 rw [hp]
 ring

lemma critical_coeff_mul_bound (A B:PowerSeries ℝ)(r a b C D:ℝ)
 (ha:a=(1/2:ℝ)∨1≤a)(hb:b=(1/2:ℝ)∨1≤b)(hC:0≤C)(hD:0≤D)
 (hA:∀n:ℕ,0≤PowerSeries.coeff n A*r^n ∧
   PowerSeries.coeff n A*r^n≤C*((n:ℝ)+1)^(a-1))
 (hB:∀n:ℕ,0≤PowerSeries.coeff n B*r^n ∧
   PowerSeries.coeff n B*r^n≤D*((n:ℝ)+1)^(b-1))(n:ℕ):
 0≤PowerSeries.coeff n (A*B)*r^n ∧
  PowerSeries.coeff n (A*B)*r^n≤(8*C*D)*((n:ℝ)+1)^(a+b-1):=by
 rw [critical_coeff_mul]
 refine ⟨Finset.sum_nonneg (fun i _=>mul_nonneg (hA i).1 (hB (n-i)).1),?_⟩
 calc
  _≤∑i∈Finset.range (n+1),(C*((i:ℝ)+1)^(a-1))*(D*(((n-i:ℕ):ℝ)+1)^(b-1)):=by
   apply Finset.sum_le_sum
   intro i _
   exact mul_le_mul (hA i).2 (hB (n-i)).2 (hB (n-i)).1
    (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
  _=(C*D)*∑i∈Finset.range (n+1),((i:ℝ)+1)^(a-1)*(((n-i:ℕ):ℝ)+1)^(b-1):=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro i _
   ring
  _≤(C*D)*(8*((n:ℝ)+1)^(a+b-1)):=
   mul_le_mul_of_nonneg_left (stable_power_convolution_bound a b ha hb n) (mul_nonneg hC hD)
  _=_:=by ring

lemma stable_exponent_sum_class {ι:Type*}(s:Finset ι)(hs:s.Nonempty)(a:ι→ℝ)
 (ha:∀i∈s,a i=(1/2:ℝ)∨1≤a i):
 (∑i∈s,a i)=(1/2:ℝ)∨1≤∑i∈s,a i:=by
 by_cases hcard:s.card=1
 · obtain ⟨i,hi⟩:=Finset.card_eq_one.mp hcard
   subst s
   simpa only [Finset.sum_singleton] using ha i (Finset.mem_singleton_self i)
 · right
   have hn : 2 ≤ s.card :=by have:=hs.card_pos;omega
   have hMin:((s.card:ℝ)*(1/2:ℝ))≤∑i∈s,a i:=by
    calc
     _=∑_i∈s,(1/2:ℝ):=by simp
     _≤_:=Finset.sum_le_sum (fun i hi=>by rcases ha i hi with h|h <;> linarith)
   have hnR : (2:ℝ) ≤ s.card :=by exact_mod_cast hn
   linarith

lemma critical_coeff_prod_bound {ι:Type*}(s:Finset ι)(hs:s.Nonempty)
 (A:ι→PowerSeries ℝ)(r:ℝ)(a C:ι→ℝ)
 (ha:∀i∈s,a i=(1/2:ℝ)∨1≤a i)(hC:∀i∈s,0<C i)
 (hA:∀i∈s,∀n:ℕ,0≤PowerSeries.coeff n (A i)*r^n ∧
   PowerSeries.coeff n (A i)*r^n≤C i*((n:ℝ)+1)^(a i-1)):
 ∀n:ℕ,0≤PowerSeries.coeff n (∏i∈s,A i)*r^n ∧
  PowerSeries.coeff n (∏i∈s,A i)*r^n≤
   ((8:ℝ)^s.card*(∏i∈s,C i))*((n:ℝ)+1)^((∑i∈s,a i)-1):=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact False.elim (Finset.not_nonempty_empty hs)
 | @insert i s hi ih=>
  by_cases hse:s.Nonempty
  · have hAs:∀j∈s,∀n:ℕ,0≤PowerSeries.coeff n (A j)*r^n ∧
      PowerSeries.coeff n (A j)*r^n≤C j*((n:ℝ)+1)^(a j-1):=
      fun j hj=>hA j (Finset.mem_insert_of_mem hj)
    have hCs:∀j∈s,0<C j:=fun j hj=>hC j (Finset.mem_insert_of_mem hj)
    have has:∀j∈s,a j=(1/2:ℝ)∨1≤a j:=fun j hj=>ha j (Finset.mem_insert_of_mem hj)
    have hTail:=ih hse has hCs hAs
    intro n
    have hb:=critical_coeff_mul_bound (A i) (∏j∈s,A j) r (a i) (∑j∈s,a j)
     (C i) ((8:ℝ)^s.card*(∏j∈s,C j)) (ha i (Finset.mem_insert_self _ _))
     (stable_exponent_sum_class s hse a has) (hC i (Finset.mem_insert_self _ _)).le
     (mul_nonneg (by positivity) (Finset.prod_nonneg (fun j hj=>(hCs j hj).le)))
     (hA i (Finset.mem_insert_self _ _)) hTail n
    simpa only [Finset.prod_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,pow_succ,
      mul_assoc,mul_comm,mul_left_comm] using hb
  · have he:s=∅:=Finset.not_nonempty_iff_eq_empty.mp hse
    subst s
    intro n
    have h:=hA i (Finset.mem_insert_self _ _) n
    simp only [Finset.insert_empty,Finset.prod_singleton,Finset.sum_singleton,Finset.card_singleton,pow_one]
    refine ⟨h.1,h.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by nlinarith [hC i (Finset.mem_insert_self _ _)])
     (Real.rpow_nonneg (by positivity) _)

lemma actual_stable_exponent_class (g p:ℕ)(hs:Stable g p)(hp:1≤p):
 ((5*(g:ℝ)-5)/2+p)=(1/2:ℝ)∨1≤(5*(g:ℝ)-5)/2+p:=by
 by_cases hg:g=0
 · subst g
   by_cases hp3:p=3
   · subst p;left;norm_num
   · right
     have hp4:4≤p:=by unfold Stable at hs;omega
     have hpR:(4:ℝ)≤p:=by exact_mod_cast hp4
     nlinarith
 · right
   have hg1:1≤g:=by omega
   have hgR:(1:ℝ)≤g:=by exact_mod_cast hg1
   have hpR:(1:ℝ)≤p:=by exact_mod_cast hp
   nlinarith

/-- Actual fixed-genus stable WP products satisfy the exact source
critical exponent A-1, uniformly over a whole physical length box and
ALL coefficient indices. Bounds come from actual MZ tails, not fields. -/
theorem actual_stable_boundary_product_critical_bound (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P){b:ℕ}(hb:0<b)(g p:Fin b→ℕ)
 (hs:∀i,Stable (g i) (p i))(hp:∀i,1≤p i)(L0:ℝ)(hL0:0≤L0):
 ∃C:ℝ,0<C ∧∀L:∀i,Fin (p i)→ℝ,(∀i j,L i j∈Set.Icc (0:ℝ) L0)→∀n:ℕ,
 0≤PowerSeries.coeff n (∏i,boundarySeries P G (g i) (p i) (L i))*xCritical^n ∧
 PowerSeries.coeff n (∏i,boundarySeries P G (g i) (p i) (L i))*xCritical^n≤
  C*Real.rpow ((n:ℝ)+1) ((∑i,((5*(g i:ℝ)-5)/2+p i))-1):=by
 have family(i:Fin b):=bounded_boundary_critical_coefficients P G (g i) (p i) (hp i) L0 hL0
 choose Cs hCs hBound using family
 let C:ℝ:=(8:ℝ)^b*∏i,Cs i
 have hC:0<C:=mul_pos (by positivity) (Finset.prod_pos (fun i _=>hCs i))
 refine ⟨C,hC,?_⟩
 intro L hL
 have hNonempty:(Finset.univ:Finset (Fin b)).Nonempty:=by
  exact ⟨⟨0,hb⟩,Finset.mem_univ _⟩
 have h:=critical_coeff_prod_bound Finset.univ hNonempty
  (fun i=>boundarySeries P G (g i) (p i) (L i)) xCritical
  (fun i=>(5*(g i:ℝ)-5)/2+p i) Cs
  (fun i _=>actual_stable_exponent_class (g i) (p i) (hs i) (hp i)) (fun i _=>hCs i)
  (fun i _ n=>by simpa only [boundarySeries,PowerSeries.coeff_mk,Real.rpow_eq_pow] using hBound i (L i) (hL i) n)
 simpa only [Finset.card_univ,Fintype.card_fin,Real.rpow_eq_pow,C] using h

end WP.V5.FixedGenusConvolution
