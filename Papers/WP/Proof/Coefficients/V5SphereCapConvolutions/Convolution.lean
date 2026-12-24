import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.HalfLimit

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.SphereCap
open WP.V5.Stage1.CapProductTails WP.V5.FixedGenusCap

/-- Two disjoint endpoint halves, with the middle term counted exactly
once for even n. No asymptotic or positivity premise is used here. -/
lemma convolution_two_halves (A B:ℕ→ℝ)(d:ℝ)(n:ℕ):
 (∑i∈Finset.range (n+1),A i*B (n-i))/d=
 (∑'j:ℕ,(if 2*j≤n then A (n-j)/d else 0)*B j)+
 (∑'j:ℕ,(if 2*j+1≤n then B (n-j)/d else 0)*A j):=by
 classical
 rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun j hj=>by
  have hnj:¬2*j≤n:=by simp only [Finset.mem_range] at hj;omega
  simp only [ite_eq_right hnj,zero_mul])]
 rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun j hj=>by
  have hnj:¬2*j+1≤n:=by simp only [Finset.mem_range] at hj;omega
  simp only [ite_eq_right hnj,zero_mul])]
 rw [←Finset.sum_range_reflect (fun j:ℕ=>(if 2*j+1≤n then B (n-j)/d else 0)*A j) (n+1)]
 rw [←Finset.sum_add_distrib,Finset.sum_div]
 rw [←Finset.sum_range_reflect (fun i:ℕ=>A i*B (n-i)/d) (n+1)]
 apply Finset.sum_congr rfl
 intro i hi
 have hin:i≤n:=by have:=Finset.mem_range.mp hi;omega
 simp only [Nat.add_sub_cancel_right,Nat.sub_sub_self hin]
 by_cases h:2*i≤n
 · have h':¬2*(n-i)+1≤n:=by omega
   rw [ite_eq_left h,ite_eq_right h']
   ring
 · have h':2*(n-i)+1≤n:=by omega
   rw [ite_eq_right h,ite_eq_left h']
   ring

lemma half_endpoint_error_tendsto {α:Type*}(S:Set α)(A B:ℕ→α→ℝ)(a:α→ℝ)
 (beta Ca Cb:ℝ)(hbeta:beta < -1)(hCa:0<Ca)(hCb:0<Cb)
 (hA:∀n x,x∈S→0≤A n x ∧ A n x≤Ca*powerTail beta n)
 (hB:∀n x,x∈S→0≤B n x ∧ B n x≤Cb*powerTail beta n)
 (hLim:TendstoUniformlyOn (fun n x=>A n x/powerTail beta n) a atTop S)(e:ℕ):
 TendstoUniformlyOn (fun n x=>(∑'j:ℕ,(if 2*j+e≤n then A (n-j) x/powerTail beta n else 0)*B j x)-
    a x*(∑'j:ℕ,B j x)) (fun _=>0) atTop S:=by
 let R:=fun (n j:ℕ)(x:α)=>if 2*j+e≤n then A (n-j) x/powerTail beta n else 0
 let u:=fun j:ℕ=>Cb*powerTail beta j
 let K:ℝ:=Ca*(2:ℝ)^(-beta)
 have hu:Summable u:=(powerTail_summable beta hbeta).mul_left Cb
 have hu0:∀j,0≤u j:=fun j=>mul_nonneg hCb.le (powerTail_pos beta j).le
 have hb:∀j x,x∈S→‖B j x‖≤u j:=by
  intro j x hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hB j x hx).1] using (hB j x hx).2
 have ha:∀x∈S,‖a x‖≤Ca:=by
  simpa only [Real.norm_eq_abs] using uniform_power_tail_limit_bound S A a beta Ca hA hLim
 have hR:∀j,TendstoUniformlyOn (fun n x=>R n j x) a atTop S:=
  fun j=>half_root_uniform_tendsto S A a beta Ca hCa.le hA hLim e j
 have hRB:∀ᶠn:ℕ in atTop,∀x∈S,∀j,‖R n j x‖≤K:=
  Eventually.of_forall (fun n x hx j=>half_root_uniform_bound S A beta Ca (by linarith) hCa.le hA e n j x hx)
 have hK:0≤K:=mul_nonneg hCa.le (Real.rpow_nonneg (by norm_num) _)
 have h:=uniform_summable_root_errors S R a B u K Ca hK hCa.le hu hu0 hR hRB ha hb
 apply h.congr
 filter_upwards [hRB] with n hn
 intro x hx
 have hSB:Summable (fun j=>B j x):=Summable.of_norm_bounded hu (fun j=>hb j x hx)
 have hSR:Summable (fun j=>R n j x*B j x):=by
  apply Summable.of_norm_bounded (hu.mul_left K)
  intro j
  rw [norm_mul]
  exact mul_le_mul (hn x hx j) (hb j x hx) (norm_nonneg _) hK
 calc
  _=(∑'j,(R n j x*B j x-a x*B j x)):=tsum_congr (fun j=>by ring)
  _=(∑'j,R n j x*B j x)-∑'j,a x*B j x:=hSR.tsum_sub (hSB.mul_left (a x))
  _=_:=by rw [tsum_mul_left]

/-- The OWN two-endpoint convolution limit for any genuine uniformly
power-tailed coefficient families. Later the actual sphere families
supply every bound and endpoint limit from MZ/HT. -/
theorem power_tail_convolution_uniform {α:Type*}(S:Set α)(A B:ℕ→α→ℝ)(a b:α→ℝ)
 (beta Ca Cb:ℝ)(hbeta:beta < -1)(hCa:0<Ca)(hCb:0<Cb)
 (hA:∀n x,x∈S→0≤A n x ∧ A n x≤Ca*powerTail beta n)
 (hB:∀n x,x∈S→0≤B n x ∧ B n x≤Cb*powerTail beta n)
 (hLA:TendstoUniformlyOn (fun n x=>A n x/powerTail beta n) a atTop S)
 (hLB:TendstoUniformlyOn (fun n x=>B n x/powerTail beta n) b atTop S):
 TendstoUniformlyOn (fun n x=>(∑i∈Finset.range (n+1),A i x*B (n-i) x)/powerTail beta n)
  (fun x=>a x*(∑'j,B j x)+b x*(∑'j,A j x)) atTop S:=by
 have h1:=half_endpoint_error_tendsto S A B a beta Ca Cb hbeta hCa hCb hA hB hLA 0
 have h2:=half_endpoint_error_tendsto S B A b beta Cb Ca hbeta hCb hCa hB hA hLB 1
 have h:=h1.add h2
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 have he:=Metric.tendstoUniformlyOn_iff.mp h eps heps
 filter_upwards [he] with n hn
 intro x hx
 have hh:=hn x hx
 simp only [Pi.add_apply,add_zero] at hh
 rw [convolution_two_halves (fun i=>A i x) (fun i=>B i x) (powerTail beta n) n]
 have heq:(∑'j,(if 2*j≤n then A (n-j) x/powerTail beta n else 0)*B j x)+
   (∑'j,(if 2*j+1≤n then B (n-j) x/powerTail beta n else 0)*A j x)-
    (a x*(∑'j,B j x)+b x*(∑'j,A j x))=
  ((∑'j,(if 2*j≤n then A (n-j) x/powerTail beta n else 0)*B j x)-a x*(∑'j,B j x))+
  ((∑'j,(if 2*j+1≤n then B (n-j) x/powerTail beta n else 0)*A j x)-b x*(∑'j,A j x)):=by ring
 rw [Real.dist_eq,abs_sub_comm,heq]
 simpa only [Real.dist_eq,zero_sub,abs_neg] using hh

end WP.V5.SphereCap
