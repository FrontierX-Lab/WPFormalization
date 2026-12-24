import Papers.WP.Proof.Spectral.Huang.Identification.FixedPatternTail
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangBoundaryObjects
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry
import Papers.WP.Proof.Spectral.Huang.UniformKernel.UniformKernelOrders

noncomputable section
universe u v
namespace WP.V5.Spectral.CoefficientIdentification
open WP WP.External RawFollowup RetainedProof Filter Finset Real

/-- Every fixed actual carrier type has a genuine fixed-n boundary-tail
O(g^(-R-1)) estimate, on its whole physical boundary orthant. -/
theorem actual_fixed_carrier_boundary_tail_from_numerics (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (hdomain:∀n m R:ℕ,∀ᶠg:ℕ in atTop,RawTailDomain g n m R (fixedTailCut n g))
    (hdecay:∀a K:ℝ,0<a → 0 ≤ K → ∀q:ℕ,∀ᶠg:ℕ in atTop,K*(g:ℝ)^q*exp (-a*g) ≤ 1)
    (n h a k R:ℕ)(T:ℝ)(hT:0 ≤ T)(hk:1 ≤ k)(hst:3 ≤ 2*h+a+k)
    (hm:carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊) :
    ∃K:ℝ,0 ≤ K ∧ ∀ᶠg:ℕ in atTop,∀x:Fin k→ℝ,(∀i,0 ≤ x i) →
      complementaryBoundaryTail G g n h a k R x ≤
        (K/(g:ℝ)^(R+1))*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i) := by
  obtain ⟨K,hK,hp⟩:=actual_fixed_pattern_tail_from_numerics P G hdomain hdecay n h a k R hk hst
  let A:ℝ:=(Fintype.card (CarrierPattern k):ℝ)*K
  have hA:0 ≤ A:=by dsimp [A];positivity
  have he:∀ᶠg:ℕ in atTop,∀p:CarrierPattern k,patternTail G p g n h a R ≤ K/(g:ℝ)^(R+1):=
    Filter.eventually_all.mpr hp
  have hbud:=carrier_order_budgets h a k R T hT hst hm
  have hρ:=huang_order_pos R T
  have hkρ:k ≤ 2*huangOrder R T:=by unfold huangOrder at *;omega
  refine ⟨A,hA,?_⟩
  filter_upwards [he] with g hg
  have hvol:complementaryVolumeTail G g n h a k R ≤ A/(g:ℝ)^(R+1):=by
    unfold complementaryVolumeTail
    calc
      _ ≤ ∑_p:CarrierPattern k,K/(g:ℝ)^(R+1):=sum_le_sum (fun p _=>hg p)
      _ = _:=by dsimp [A];simp;ring
  intro x hx
  have hΛ:0 ≤ ∑i,x i:=sum_nonneg (fun i _=>hx i)
  have hlen:(1+∑i,x i)^k ≤ (1+∑i,x i)^(2*huangOrder R T):=
    pow_le_pow_right₀ (by linarith) hkρ
  have hdiv:0 ≤ A/(g:ℝ)^(R+1):=by positivity
  calc
    _ ≤ ((1+∑i,x i)^k*exp (∑i,x i))*complementaryVolumeTail G g n h a k R:=
      complementaryBoundaryTail_upper G g n h a k R x hk hst hx
    _ ≤ ((1+∑i,x i)^k*exp (∑i,x i))*(A/(g:ℝ)^(R+1)):=
      mul_le_mul_of_nonneg_left hvol (by positivity)
    _ ≤ ((1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i))*(A/(g:ℝ)^(R+1)):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen (exp_pos _).le) hdiv
    _ = _:=by ring

/-- The original all-E type quantifier has an actual finite representative in
the exact same finite exhaustion used by the orbital integration formula. -/
theorem carrier_type_representative (T:ℝ)(h a k:ℕ)(hk:1 ≤ k)(hs:Stable h (a+k))
    (hm:carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊) :
    ∃q:HuangCarrierTypes T,(q.val.1:ℕ)=h ∧ (q.val.2.1:ℕ)=a ∧ (q.val.2.2:ℕ)=k := by
  have hst:3 ≤ 2*h+a+k:=by unfold Stable at hs;omega
  have hi:2*h+a+k ≤ ⌊2*T/Real.pi⌋₊+2:=by unfold carrierComplexity at hm;omega
  exact ⟨⟨(⟨h,by omega⟩,⟨a,by omega⟩,⟨k,by omega⟩),hk,hs,hm⟩,rfl,rfl,rfl⟩

/-- One fixed-n bound applies to ALL source-supported carrier types, before
any genus is chosen. Finite availability and actual type representatives are
proved here; no tail conclusion is supplied as a field. -/
theorem actual_fixed_all_carrier_tails_from_numerics (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (hdomain:∀n m R:ℕ,∀ᶠg:ℕ in atTop,RawTailDomain g n m R (fixedTailCut n g))
    (hdecay:∀a K:ℝ,0<a → 0 ≤ K → ∀q:ℕ,∀ᶠg:ℕ in atTop,K*(g:ℝ)^q*exp (-a*g) ≤ 1)
    (n R:ℕ)(T:ℝ)(hT:0 ≤ T) :
    ∃K:ℝ,0 ≤ K ∧ ∀ᶠg:ℕ in atTop,∀h a k:ℕ,1 ≤ k → Stable h (a+k) →
      carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ → ∀x:Fin k→ℝ,(∀i,0 ≤ x i) →
      complementaryBoundaryTail G g n h a k R x ≤
        (K/(g:ℝ)^(R+1))*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i) := by
  classical
  have hq (q:HuangCarrierTypes T) : ∃K:ℝ,0 ≤ K ∧ ∀ᶠg:ℕ in atTop,∀x:Fin q.val.2.2→ℝ,(∀i,0 ≤ x i) →
      complementaryBoundaryTail G g n q.val.1 q.val.2.1 q.val.2.2 R x ≤
        (K/(g:ℝ)^(R+1))*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i):=by
    apply actual_fixed_carrier_boundary_tail_from_numerics P G hdomain hdecay n q.val.1 q.val.2.1 q.val.2.2 R T hT q.property.1
    · have hs:=q.property.2.1
      unfold Stable at hs
      omega
    · exact q.property.2.2
  choose K hK he using hq
  let A:ℝ:=∑q:HuangCarrierTypes T,K q
  have hA:0 ≤ A:=sum_nonneg (fun q _=>hK q)
  have hAll:=Filter.eventually_all.mpr he
  refine ⟨A,hA,?_⟩
  filter_upwards [hAll] with g hg
  intro h a k hk hs hm x hx
  obtain ⟨q,hqh,hqa,hqk⟩:=carrier_type_representative T h a k hk hs hm
  have htail:=hg q
  rw [hqh,hqa,hqk] at htail
  have ht:=htail x hx
  have hKA:K q ≤ A:=single_le_sum (fun q _=>hK q) (mem_univ q)
  have hpow:0 ≤ (1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i):=by
    have hsum:0 ≤ ∑i,x i:=sum_nonneg (fun i _=>hx i)
    positivity
  exact ht.trans (by
    have hdiv:K q/(g:ℝ)^(R+1) ≤ A/(g:ℝ)^(R+1):=div_le_div_of_nonneg_right hKA (by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hdiv hpow)

end WP.V5.Spectral.CoefficientIdentification
