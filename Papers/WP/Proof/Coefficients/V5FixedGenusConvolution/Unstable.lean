import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.Actual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators
universe u v
namespace WP.V5.FixedGenusConvolution
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.FixedGenusTails

lemma half_summable_point_bound (b:ℕ→ℝ)(D:ℝ)(hD:0≤D)
 (hb:∀j,0≤b j)(hdec:∀j,b j≤D/((j:ℝ)+1))(n i:ℕ)(hi:i≤n):
 (1/Real.sqrt ((i:ℝ)+1))*b (n-i)≤
  (2/Real.sqrt ((n:ℝ)+1))*b (n-i)+
   (2*D/((n:ℝ)+1))*(1/Real.sqrt ((i:ℝ)+1)):=by
 have hn:0<Real.sqrt ((n:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
 have hI:0<Real.sqrt ((i:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
 by_cases hSmall:2*i≤n
 · have hCast:((n-i:ℕ):ℝ)=(n:ℝ)-(i:ℝ):=by rw [Nat.cast_sub hi]
   have hNI:(2:ℝ)*(i:ℝ)≤(n:ℝ):=by exact_mod_cast hSmall
   have hd:D/(((n-i:ℕ):ℝ)+1)≤2*D/((n:ℝ)+1):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
   calc
    _≤(1/Real.sqrt ((i:ℝ)+1))*(2*D/((n:ℝ)+1)):=mul_le_mul_of_nonneg_left ((hdec (n-i)).trans hd) (by positivity)
    _=(2*D/((n:ℝ)+1))*(1/Real.sqrt ((i:ℝ)+1)):=by ring
    _≤_:=le_add_of_nonneg_left (mul_nonneg (by positivity) (hb (n-i)))
 · have hNI:(n:ℝ)≤2*(i:ℝ):=by exact_mod_cast (show n≤2*i by omega)
   have hsN:=Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity)
   have hsI:=Real.sq_sqrt (show 0≤(i:ℝ)+1 by positivity)
   have hBig:Real.sqrt ((n:ℝ)+1)≤2*Real.sqrt ((i:ℝ)+1):=by nlinarith
   have hInv:1/Real.sqrt ((i:ℝ)+1)≤2/Real.sqrt ((n:ℝ)+1):=
    (div_le_div_iff₀ hI hn).mpr (by simpa only [one_mul] using hBig)
   exact (mul_le_mul_of_nonneg_right hInv (hb (n-i))).trans
    (le_add_of_nonneg_right (by positivity))

/-- A summable factor with the actual unstable reciprocal envelope does
not change the stable critical power. The numerical hypotheses here are
ordinary sequence data; the actual WP inputs are produced below. -/
lemma power_summable_convolution_bound (a:ℝ)(ha:a=(1/2:ℝ)∨1≤a)
 (b:ℕ→ℝ)(M D:ℝ)(hM:0≤M)(hD:0≤D)(hb:∀j,0≤b j)
 (hdec:∀j,b j≤D/((j:ℝ)+1))
 (hsum:∀n,∑j∈Finset.range (n+1),b j≤M)(n:ℕ):
 (∑i∈Finset.range (n+1),((i:ℝ)+1)^(a-1)*b (n-i))≤
  (3*M+4*D)*((n:ℝ)+1)^(a-1):=by
 have hRev:(∑i∈Finset.range (n+1),b (n-i))=∑i∈Finset.range (n+1),b i:=by
  simpa only [Nat.add_sub_cancel_right] using Finset.sum_range_reflect b (n+1)
 rcases ha with rfl|ha
 · simp only [half_successor_power]
   have hn:0<Real.sqrt ((n:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
   have hs:=WP.Analysis.PainleveFiniteBulk.finite_inverse_sqrt_sum (n+1)
   have hs':(∑i∈Finset.range (n+1),1/Real.sqrt ((i:ℝ)+1))≤2*Real.sqrt ((n:ℝ)+1):=by
    simpa only [Nat.cast_add,Nat.cast_one] using hs
   calc
    _≤∑i∈Finset.range (n+1),((2/Real.sqrt ((n:ℝ)+1))*b (n-i)+
       (2*D/((n:ℝ)+1))*(1/Real.sqrt ((i:ℝ)+1))):=by
     apply Finset.sum_le_sum
     intro i hi
     exact half_summable_point_bound b D hD hb hdec n i (by have:=Finset.mem_range.mp hi;omega)
    _=(2/Real.sqrt ((n:ℝ)+1))*(∑i∈Finset.range (n+1),b i)+
       (2*D/((n:ℝ)+1))*(∑i∈Finset.range (n+1),1/Real.sqrt ((i:ℝ)+1)):=by
     rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hRev]
    _≤(2/Real.sqrt ((n:ℝ)+1))*M+(2*D/((n:ℝ)+1))*(2*Real.sqrt ((n:ℝ)+1)):=by
     exact add_le_add (mul_le_mul_of_nonneg_left (hsum n) (by positivity))
      (mul_le_mul_of_nonneg_left hs' (by positivity))
    _=(2*M+4*D)*(1/Real.sqrt ((n:ℝ)+1)):=by
     have hsN:=Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity)
     field_simp
     nlinarith
    _≤_:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
 · calc
    _≤∑i∈Finset.range (n+1),((n:ℝ)+1)^(a-1)*b (n-i):=by
     apply Finset.sum_le_sum
     intro i hi
     have hi':i≤n:=by have:=Finset.mem_range.mp hi;omega
     exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hi' 1) (by linarith))
      (hb (n-i))
    _=((n:ℝ)+1)^(a-1)*(∑i∈Finset.range (n+1),b i):=by rw [←Finset.mul_sum,hRev]
    _≤((n:ℝ)+1)^(a-1)*M:=mul_le_mul_of_nonneg_left (hsum n) (by positivity)
    _≤(3*M+4*D)*((n:ℝ)+1)^(a-1):=by
     rw [mul_comm]
     exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Both unstable sphere series have one common finite prefix-mass and
reciprocal envelope on the ENTIRE fixed physical boundary box. -/
theorem actual_unstable_uniform_mass_decay (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(p:ℕ)(hp:1≤p)(hp2:p≤2)
 (L0:ℝ)(hL0:0≤L0):
 ∃M D:ℝ,0<M ∧ 0<D ∧∀L:Fin p→ℝ,(∀i,L i∈Set.Icc (0:ℝ) L0)→
  (∀j,0≤boundaryCoefficient P G 0 p L j*xCritical^j ∧
   boundaryCoefficient P G 0 p L j*xCritical^j≤D/((j:ℝ)+1)) ∧
  ∀n,∑j∈Finset.range (n+1),boundaryCoefficient P G 0 p L j*xCritical^j≤M:=by
 obtain ⟨D,hD,hB⟩:=bounded_boundary_critical_coefficients P G 0 p hp L0 hL0
 let e:ℝ:=(5*((0:ℕ):ℝ)-5)/2+p-1
 have hpR:(p:ℝ)≤2:=by exact_mod_cast hp2
 have he:e < -1:=by dsimp [e];linarith
 have hs:Summable (fun j:ℕ=>Real.rpow ((j:ℝ)+1) e):=by
  simpa only [Real.rpow_eq_pow,Nat.cast_add,Nat.cast_one] using
   (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr he)
 let M:ℝ:=D*((∑'j:ℕ,Real.rpow ((j:ℝ)+1) e)+1)
 have htotal:0≤∑'j:ℕ,Real.rpow ((j:ℝ)+1) e:=tsum_nonneg (fun j=>Real.rpow_nonneg (by positivity) _)
 refine ⟨M,D,mul_pos hD (by dsimp [M] at *;linarith),hD,?_⟩
 intro L hL
 constructor
 · intro j
   refine ⟨(hB L hL j).1,(hB L hL j).2.trans ?_⟩
   calc
    _≤D*Real.rpow ((j:ℝ)+1) (-1):=mul_le_mul_of_nonneg_left
     (Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α:=ℝ) j; linarith) he.le) hD.le
    _=D/((j:ℝ)+1):=by rw [Real.rpow_eq_pow,Real.rpow_neg_one,div_eq_mul_inv]
 · intro n
   calc
    _≤∑j∈Finset.range (n+1),D*Real.rpow ((j:ℝ)+1) e:=
     Finset.sum_le_sum (fun j _=>(hB L hL j).2)
    _=D*∑j∈Finset.range (n+1),Real.rpow ((j:ℝ)+1) e:=by rw [Finset.mul_sum]
    _≤D*(∑'j:ℕ,Real.rpow ((j:ℝ)+1) e):=mul_le_mul_of_nonneg_left
     (hs.sum_le_tsum _ (fun j _=>Real.rpow_nonneg (by positivity) _)) hD.le
    _≤M:=by dsimp [M];nlinarith

end WP.V5.FixedGenusConvolution
