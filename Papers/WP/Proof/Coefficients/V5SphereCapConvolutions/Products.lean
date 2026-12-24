import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.Sphere

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.SphereCap
open WP.V5.Stage1.CapProductTails WP.V5.Stage1.BoundaryGraph

lemma product_decay_on {α ι:Type*}(S:Set α)(s:Finset ι)(beta:ℝ)(hbeta:beta < -1)
 (F:α→ι→PowerSeries ℝ)
 (hF:∀i∈s,∃C:ℝ,0<C ∧∀x∈S,∀n,
  0≤PowerSeries.coeff n (F x i) ∧ PowerSeries.coeff n (F x i)≤C*powerTail beta n):
 ∃C:ℝ,0<C ∧∀x∈S,∀n,0≤PowerSeries.coeff n (∏i∈s,F x i) ∧
  PowerSeries.coeff n (∏i∈s,F x i)≤C*powerTail beta n:=by
 obtain ⟨C,hC,hB⟩:=finite_product_decay s beta hbeta
  (fun x:{x:α // x∈S}=>F x.val) (fun i hi=>by
   obtain ⟨D,hD,hBound⟩:=hF i hi
   exact ⟨D,hD,fun x n=>hBound x.val x.property n⟩)
 exact ⟨C,hC,fun x hx n=>hB ⟨x,hx⟩ n⟩

lemma product_sum_eq {α ι:Type*}(S:Set α)(s:Finset ι)(beta:ℝ)(hbeta:beta < -1)
 (F:α→ι→PowerSeries ℝ)
 (hF:∀i∈s,∃C:ℝ,0<C ∧∀x∈S,∀n,
  0≤PowerSeries.coeff n (F x i) ∧ PowerSeries.coeff n (F x i)≤C*powerTail beta n)
 (x:α)(hx:x∈S):
 (∑'n:ℕ,PowerSeries.coeff n (∏i∈s,F x i))=
  ∏i∈s,∑'n:ℕ,PowerSeries.coeff n (F x i):=by
 have hnon:∀i∈s,∀n,0≤PowerSeries.coeff n (F x i):=by
  intro i hi n
  obtain ⟨C,_,hB⟩:=hF i hi
  exact (hB x hx n).1
 have hsum:∀i∈s,Summable (fun n:ℕ=>PowerSeries.coeff n (F x i)):=by
  intro i hi
  obtain ⟨C,_,hB⟩:=hF i hi
  apply Summable.of_norm_bounded ((powerTail_summable beta hbeta).mul_left C)
  intro n
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hB x hx n).1] using (hB x hx n).2
 have h:=formal_product_hasSum s (F x) (fun i=>∑'n:ℕ,PowerSeries.coeff n (F x i))
  1 zero_le_one hnon (fun i hi=>by simpa only [one_pow,mul_one] using (hsum i hi).hasSum)
 simpa only [one_pow,mul_one] using h.tsum_eq

lemma endpoint_insert {α ι:Type*}[DecidableEq ι](s:Finset ι)(i:ι)(hi:i∉s)
 (a:ι→α→ℝ)(m:ι→α→ℝ)(x:α):
 (∑j∈insert i s,a j x*(∏k∈(insert i s).erase j,m k x))=
  a i x*(∏j∈s,m j x)+(∑j∈s,a j x*(∏k∈s.erase j,m k x))*m i x:=by
 rw [Finset.sum_insert hi,Finset.erase_insert hi]
 congr 1
 rw [Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro j hj
 have hji:j≠i:=by intro h;subst j;exact hi hj
 rw [Finset.erase_insert_of_ne hji.symm,Finset.prod_insert (by
  intro h;exact hi (Finset.mem_of_mem_erase h))]
 ring

/-- Finite subexponential products have one endpoint term for EACH
factor. This is an OWN derivation from the two-half coefficient proof;
no general subexponential-convolution theorem is admitted. -/
theorem finite_product_tail_uniform {α ι:Type*}[DecidableEq ι](S:Set α)(s:Finset ι)
 (beta:ℝ)(hbeta:beta < -1)(F:α→ι→PowerSeries ℝ)(a:ι→α→ℝ)
 (hF:∀i∈s,∃C:ℝ,0<C ∧∀x∈S,∀n,
  0≤PowerSeries.coeff n (F x i) ∧ PowerSeries.coeff n (F x i)≤C*powerTail beta n)
 (hLim:∀i∈s,TendstoUniformlyOn (fun n x=>PowerSeries.coeff n (F x i)/powerTail beta n)
  (a i) atTop S):
 TendstoUniformlyOn (fun n x=>PowerSeries.coeff n (∏i∈s,F x i)/powerTail beta n)
  (fun x=>∑i∈s,a i x*(∏j∈s.erase i,∑'n:ℕ,PowerSeries.coeff n (F x j))) atTop S:=by
 classical
 induction s using Finset.induction_on with
 | empty=>
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro x _
  have hn0:n≠0:=by omega
  simpa only [Finset.prod_empty,PowerSeries.coeff_one,hn0,ite_false,zero_div,
   Finset.sum_empty,dist_self] using heps
 | @insert i s hi ih=>
  have hFs:=fun j hj=>hF j (Finset.mem_insert_of_mem hj)
  have hLs:=fun j hj=>hLim j (Finset.mem_insert_of_mem hj)
  obtain ⟨Ca,hCa,hAi⟩:=hF i (Finset.mem_insert_self _ _)
  obtain ⟨Cb,hCb,hB⟩:=product_decay_on S s beta hbeta F hFs
  have hA:=fun n x hx=>hAi x hx n
  have hB':=fun n x hx=>hB x hx n
  have hConv:=power_tail_convolution_uniform S
   (fun n x=>PowerSeries.coeff n (F x i))
   (fun n x=>PowerSeries.coeff n (∏j∈s,F x j)) (a i)
   (fun x=>∑j∈s,a j x*(∏k∈s.erase j,∑'n:ℕ,PowerSeries.coeff n (F x k)))
   beta Ca Cb hbeta hCa hCb hA hB' (hLim i (Finset.mem_insert_self _ _)) (ih hFs hLs)
  have hRight:=hConv.congr_right (g:=fun x=>∑j∈insert i s,a j x*
    (∏k∈(insert i s).erase j,∑'n:ℕ,PowerSeries.coeff n (F x k))) (fun x hx=>by
   dsimp only
   rw [product_sum_eq S s beta hbeta F hFs x hx,←endpoint_insert s i hi a
    (fun j x=>∑'n:ℕ,PowerSeries.coeff n (F x j)) x])
  apply hRight.congr
  exact Eventually.of_forall (fun n x _=>by
   dsimp only
   rw [Finset.prod_insert hi,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk])

end WP.V5.SphereCap
