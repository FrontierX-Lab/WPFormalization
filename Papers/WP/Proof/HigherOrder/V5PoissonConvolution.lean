import Papers.WP.Proof.HigherOrder.V5ExtractionOrderControl
import Papers.WP.Proof.Analysis.PoissonTruncationBounds

/-! The actual Poisson diagonal error sums retain one factorial when both
source and homogeneous Poisson orders have one factorial. -/
noncomputable section
namespace WP.Analysis.V5
lemma poisson_low_diagonal_gevrey_one_errors (e:ℕ→ℂ) (A B C h:ℝ)
    (hA:0<A) (hB:0<B) (hC:0<C) (hh:0<h) (K:ℕ)
    (he:∀s,s≤K→‖e s‖≤A*B^s*(s.factorial:ℝ)*
      C^(K-s+1)*((K-s+1).factorial:ℝ)/h^(K+1)):
    ‖∑s∈Finset.range (K+1),e s‖≤
      A*(2*max B C)^(K+1)*((K+1).factorial:ℝ)/h^(K+1):=by
  let D:ℝ:=max B C
  have hD:0<D:=hB.trans_le (le_max_left _ _)
  have hterm(s:ℕ) (hs:s∈Finset.range (K+1)):
      ‖e s‖≤A*D^(K+1)*((K+1).factorial:ℝ)/h^(K+1):=by
    have hsk:s≤K:=Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have hsum:s+(K-s+1)=K+1:=by omega
    have hp:B^s*C^(K-s+1)≤D^(K+1):=by
      calc
        _≤D^s*D^(K-s+1):=mul_le_mul
          (pow_le_pow_left₀ hB.le (le_max_left _ _) _) (pow_le_pow_left₀ hC.le (le_max_right _ _) _)
          (by positivity) (by positivity)
        _=D^(K+1):=by rw[←pow_add,hsum]
    have hf:(s.factorial:ℝ)*((K-s+1).factorial:ℝ)≤((K+1).factorial:ℝ):=by
      simpa only[hsum] using factorial_convolution s (K-s+1)
    apply (he s hsk).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hm:=mul_le_mul_of_nonneg_left (mul_le_mul hp hf (by positivity) (by positivity)) hA.le
    convert! hm using 1 <;> ring
  have hcard:((K+1:ℕ):ℝ)≤(2:ℝ)^(K+1):=by exact_mod_cast (Nat.le_of_lt (K+1).lt_two_pow_self)
  calc
    _≤∑s∈Finset.range (K+1),‖e s‖:=norm_sum_le _ _
    _≤∑s∈Finset.range (K+1),A*D^(K+1)*((K+1).factorial:ℝ)/h^(K+1):=Finset.sum_le_sum hterm
    _=((K+1:ℕ):ℝ)*(A*D^(K+1)*((K+1).factorial:ℝ)/h^(K+1)):=by simp
    _≤(2:ℝ)^(K+1)*(A*D^(K+1)*((K+1).factorial:ℝ)/h^(K+1)):=mul_le_mul_of_nonneg_right hcard (by positivity)
    _=_:=by rw[mul_pow];dsimp[D];ring

lemma poisson_diagonal_gevrey_one_convolution_bound (a:ℕ→ℕ→ℂ) (C B D:ℝ)
    (hC:0<C) (hB:0<B) (hD:0<D)
    (ha:∀s i,‖a s i‖≤C*B^s*(s.factorial:ℝ)*D^(i+1)*(i.factorial:ℝ)) (n:ℕ):
    ‖∑s∈Finset.range (n+1),a s (n-s)‖≤
      (2*C*D)*(2*max B D)^n*(n.factorial:ℝ):=by
  let E:ℝ:=max B D
  have hE:0<E:=hB.trans_le (le_max_left _ _)
  have hterm(s:ℕ) (hs:s∈Finset.range (n+1)):
      ‖a s (n-s)‖≤C*D*E^n*(n.factorial:ℝ):=by
    have hsle:s≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have hp:B^s*D^(n-s)≤E^n:=by
      calc
        _≤E^s*E^(n-s):=mul_le_mul
          (pow_le_pow_left₀ hB.le (le_max_left _ _) _) (pow_le_pow_left₀ hD.le (le_max_right _ _) _)
          (by positivity) (by positivity)
        _=E^n:=by rw[←pow_add, Nat.add_sub_of_le hsle]
    have hf:(s.factorial:ℝ)*((n-s).factorial:ℝ)≤(n.factorial:ℝ):=by
      simpa only[Nat.add_sub_of_le hsle] using factorial_convolution s (n-s)
    calc
      _≤C*B^s*(s.factorial:ℝ)*D^(n-s+1)*((n-s).factorial:ℝ):=ha s (n-s)
      _=C*D*(B^s*D^(n-s))*((s.factorial:ℝ)*((n-s).factorial:ℝ)):=by rw[pow_succ];ring
      _≤C*D*E^n*(n.factorial:ℝ):=by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hf (by positivity) (by positivity)
  have hcard:((n+1:ℕ):ℝ)≤(2:ℝ)^(n+1):=by exact_mod_cast (Nat.le_of_lt (n+1).lt_two_pow_self)
  calc
    _≤∑s∈Finset.range (n+1),‖a s (n-s)‖:=norm_sum_le _ _
    _≤∑s∈Finset.range (n+1),C*D*E^n*(n.factorial:ℝ):=Finset.sum_le_sum hterm
    _=((n+1:ℕ):ℝ)*(C*D*E^n*(n.factorial:ℝ)):=by simp
    _≤(2:ℝ)^(n+1)*(C*D*E^n*(n.factorial:ℝ)):=mul_le_mul_of_nonneg_right hcard (by positivity)
    _=_:=by rw[pow_succ,mul_pow];dsimp[E];ring
end WP.Analysis.V5
