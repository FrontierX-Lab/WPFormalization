import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.Unstable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped BigOperators
universe u v
namespace WP.V5.FixedGenusConvolution
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.FixedGenusTails

lemma critical_coeff_mul_summable_bound (A B:PowerSeries ℝ)(r a C M D:ℝ)
 (ha:a=(1/2:ℝ)∨1≤a)(hC:0≤C)(hM:0≤M)(hD:0≤D)
 (hA:∀n:ℕ,0≤PowerSeries.coeff n A*r^n ∧
  PowerSeries.coeff n A*r^n≤C*((n:ℝ)+1)^(a-1))
 (hB:∀j:ℕ,0≤PowerSeries.coeff j B*r^j ∧
  PowerSeries.coeff j B*r^j≤D/((j:ℝ)+1))
 (hsum:∀n,∑j∈Finset.range (n+1),PowerSeries.coeff j B*r^j≤M)(n:ℕ):
 0≤PowerSeries.coeff n (A*B)*r^n ∧
 PowerSeries.coeff n (A*B)*r^n≤(C*(3*M+4*D))*((n:ℝ)+1)^(a-1):=by
 rw [critical_coeff_mul]
 refine ⟨Finset.sum_nonneg (fun i _=>mul_nonneg (hA i).1 (hB (n-i)).1),?_⟩
 calc
  _≤∑i∈Finset.range (n+1),(C*((i:ℝ)+1)^(a-1))*(PowerSeries.coeff (n-i) B*r^(n-i)):=
   Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hA i).2 (hB (n-i)).1)
  _=C*∑i∈Finset.range (n+1),((i:ℝ)+1)^(a-1)*(PowerSeries.coeff (n-i) B*r^(n-i)):=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro i _
   ring
  _≤C*((3*M+4*D)*((n:ℝ)+1)^(a-1)):=mul_le_mul_of_nonneg_left
   (power_summable_convolution_bound a ha (fun j=>PowerSeries.coeff j B*r^j) M D hM hD
    (fun j=>(hB j).1) (fun j=>(hB j).2) hsum n) hC
  _=_:=by ring

lemma critical_coeff_unstable_prod_bound {ι:Type*}(s:Finset ι)
 (A:PowerSeries ℝ)(B:ι→PowerSeries ℝ)(r a C:ℝ)(M D:ι→ℝ)
 (ha:a=(1/2:ℝ)∨1≤a)(hC:0<C)(hM:∀i∈s,0<M i)(hD:∀i∈s,0<D i)
 (hA:∀n:ℕ,0≤PowerSeries.coeff n A*r^n ∧
  PowerSeries.coeff n A*r^n≤C*((n:ℝ)+1)^(a-1))
 (hB:∀i∈s,∀j:ℕ,0≤PowerSeries.coeff j (B i)*r^j ∧
  PowerSeries.coeff j (B i)*r^j≤D i/((j:ℝ)+1))
 (hsum:∀i∈s,∀n,∑j∈Finset.range (n+1),PowerSeries.coeff j (B i)*r^j≤M i):
 ∀n:ℕ,0≤PowerSeries.coeff n (A*∏i∈s,B i)*r^n ∧
 PowerSeries.coeff n (A*∏i∈s,B i)*r^n≤
  (C*∏i∈s,(3*M i+4*D i))*((n:ℝ)+1)^(a-1):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa only [Finset.prod_empty,mul_one] using hA
 | @insert i s hi ih=>
  have hMs:∀j∈s,0<M j:=fun j hj=>hM j (Finset.mem_insert_of_mem hj)
  have hDs:∀j∈s,0<D j:=fun j hj=>hD j (Finset.mem_insert_of_mem hj)
  have hBs:=fun j hj=>hB j (Finset.mem_insert_of_mem hj)
  have hSums:=fun j hj=>hsum j (Finset.mem_insert_of_mem hj)
  have hTail:=ih hMs hDs hBs hSums
  intro n
  have h:=critical_coeff_mul_summable_bound (A*∏j∈s,B j) (B i) r a
   (C*∏j∈s,(3*M j+4*D j)) (M i) (D i) ha
   (mul_nonneg hC.le (Finset.prod_nonneg (fun j hj=>by linarith [hMs j hj,hDs j hj])))
   (hM i (Finset.mem_insert_self _ _)).le (hD i (Finset.mem_insert_self _ _)).le
   hTail (hB i (Finset.mem_insert_self _ _)) (hsum i (Finset.mem_insert_self _ _)) n
  have hprod:A*(∏j∈insert i s,B j)=(A*∏j∈s,B j)*B i:=by rw [Finset.prod_insert hi];ring
  rw [hprod]
  simpa only [Finset.prod_insert hi,mul_assoc,mul_comm,mul_left_comm] using h

/-- The matching critical power upper bound for any fixed nonempty
stable WP product and any finite number of genuine unstable sphere
factors, including an empty unstable family. All constants precede ALL
physical length vectors and ALL coefficient indices. -/
theorem actual_mixed_boundary_product_critical_bound (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P){b t:ℕ}(hb:0<b)(g p:Fin b→ℕ)
 (hs:∀i,Stable (g i) (p i))(hp:∀i,1≤p i)
 (q:Fin t→ℕ)(hq:∀i,1≤q i)(hq2:∀i,q i≤2)(L0:ℝ)(hL0:0≤L0):
 ∃C:ℝ,0<C ∧∀(L:∀i,Fin (p i)→ℝ)(K:∀i,Fin (q i)→ℝ),
  (∀i j,L i j∈Set.Icc (0:ℝ) L0)→(∀i j,K i j∈Set.Icc (0:ℝ) L0)→∀n:ℕ,
 0≤PowerSeries.coeff n ((∏i,boundarySeries P G (g i) (p i) (L i))*
   ∏i,boundarySeries P G 0 (q i) (K i))*xCritical^n ∧
 PowerSeries.coeff n ((∏i,boundarySeries P G (g i) (p i) (L i))*
   ∏i,boundarySeries P G 0 (q i) (K i))*xCritical^n≤
  C*Real.rpow ((n:ℝ)+1) ((∑i,((5*(g i:ℝ)-5)/2+p i))-1):=by
 obtain ⟨Cs,hCs,hStable⟩:=actual_stable_boundary_product_critical_bound P G hb g p hs hp L0 hL0
 have family(i:Fin t):=actual_unstable_uniform_mass_decay P G (q i) (hq i) (hq2 i) L0 hL0
 choose Ms Ds hMs hDs hUnstable using family
 let C:ℝ:=Cs*∏i,(3*Ms i+4*Ds i)
 have hC:0<C:=mul_pos hCs (Finset.prod_pos (fun i _=>by linarith [hMs i,hDs i]))
 refine ⟨C,hC,?_⟩
 intro L K hL hK
 have hNonempty:(Finset.univ:Finset (Fin b)).Nonempty:=⟨⟨0,hb⟩,Finset.mem_univ _⟩
 have ha:=stable_exponent_sum_class Finset.univ hNonempty
  (fun i=>(5*(g i:ℝ)-5)/2+p i)
  (fun i _=>actual_stable_exponent_class (g i) (p i) (hs i) (hp i))
 have h:=critical_coeff_unstable_prod_bound Finset.univ
  (∏i,boundarySeries P G (g i) (p i) (L i))
  (fun i=>boundarySeries P G 0 (q i) (K i)) xCritical
  (∑i,((5*(g i:ℝ)-5)/2+p i)) Cs Ms Ds ha hCs (fun i _=>hMs i) (fun i _=>hDs i)
  (by simpa only [Real.rpow_eq_pow] using hStable L hL)
  (fun i _ j=>by simpa only [boundarySeries,PowerSeries.coeff_mk] using (hUnstable i (K i) (hK i)).1 j)
  (fun i _ n=>by simpa only [boundarySeries,PowerSeries.coeff_mk] using (hUnstable i (K i) (hK i)).2 n)
 simpa only [C,Real.rpow_eq_pow] using h

end WP.V5.FixedGenusConvolution
