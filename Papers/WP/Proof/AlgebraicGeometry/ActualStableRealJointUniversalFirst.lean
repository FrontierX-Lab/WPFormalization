import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalLifts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalFunctions
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalCharacteristics

/-! The two coefficients surviving at X = 0 modulo the square of the second variable. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

/-- Polynomial representation after discarding powers of X and terms of degree ≥ 2 in u. -/
def Jet (f : PowerSeries ℝ) (c d : ℝ) : Prop :=
  ∃ p : Polynomial (Polynomial ℝ), evalXY p = f ∧
    (p.coeff 0).coeff 0 = c ∧ (p.coeff 1).coeff 0 = d

namespace Jet

variable {f g : PowerSeries ℝ} {a b c d : ℝ}

theorem unique (hinj : Function.Injective evalXY) (h : Jet f a b) (k : Jet f c d) :
    b = d := by
  obtain ⟨p,hp,_,h1⟩ := h
  obtain ⟨q,hq,_,h2⟩ := k
  rw [← h1,← h2,hinj (hp.trans hq.symm)]

theorem const (a : ℝ) : Jet (C a) a 0 := by
  refine ⟨Polynomial.C (Polynomial.C a), evalXY_C_C a, ?_, ?_⟩ <;> simp

theorem zero : Jet 0 0 0 := by simpa using const 0

theorem one : Jet 1 1 0 := by simpa using const 1

theorem nat (j : ℕ) : Jet j j 0 := by simpa using const (j : ℝ)

theorem var : Jet u 0 1 := by
  exact ⟨Polynomial.X,evalXY_X,by simp,by simp⟩

theorem arg : Jet PowerSeries.X 0 0 := by
  exact ⟨Polynomial.C Polynomial.X,evalXY_C_X,by simp,by simp⟩

theorem add (h : Jet f a b) (k : Jet g c d) : Jet (f+g) (a+c) (b+d) := by
  obtain ⟨p,hp,h0,h1⟩ := h
  obtain ⟨q,hq,k0,k1⟩ := k
  refine ⟨p+q, by rw [map_add,hp,hq], ?_, ?_⟩ <;> simp [h0,h1,k0,k1]

theorem neg (h : Jet f a b) : Jet (-f) (-a) (-b) := by
  obtain ⟨p,hp,h0,h1⟩ := h
  refine ⟨-p, by rw [map_neg,hp], ?_, ?_⟩ <;> simp [h0,h1]

theorem sub (h : Jet f a b) (k : Jet g c d) : Jet (f-g) (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Jet f a b) (k : Jet g c d) : Jet (f*g) (a*c) (a*d + b*c) := by
  obtain ⟨p,hp,h0,h1⟩ := h
  obtain ⟨q,hq,k0,k1⟩ := k
  refine ⟨p*q, by rw [map_mul,hp,hq], ?_, ?_⟩
  · simp [Polynomial.coeff_mul,h0,k0]
  · have H : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
    rw [Polynomial.coeff_mul,H]
    simp [Polynomial.coeff_mul,h0,h1,k0,k1]

end Jet

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! Closure of the classes whose Euler derivative vanishes to first order. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

def Flat (f : PowerSeries ℝ) (a b : ℝ) : Prop :=
  Jet f a b ∧ Jet (PowerSeries.X * derivative f) 0 0

namespace Flat

variable {f g : PowerSeries ℝ} {a b c d : ℝ}

theorem const (a : ℝ) : Flat (C a) a 0 := by
  exact ⟨Jet.const a,by rw [derivative_C,mul_zero]; exact Jet.zero⟩

theorem zero : Flat 0 0 0 := by simpa using const 0

theorem one : Flat 1 1 0 := by simpa using const 1

theorem add (h : Flat f a b) (k : Flat g c d) : Flat (f+g) (a+c) (b+d) := by
  refine ⟨h.1.add k.1,?_⟩
  rw [map_add,mul_add]
  simpa only [add_zero] using h.2.add k.2

theorem mul (h : Flat f a b) (k : Flat g c d) : Flat (f*g) (a*c) (a*d+b*c) := by
  refine ⟨h.1.mul k.1,?_⟩
  rw [Bessel.product_derivative,mul_add,mul_left_comm PowerSeries.X f,
    mul_left_comm PowerSeries.X g]
  simpa only [mul_zero,add_zero] using (h.1.mul k.2).add (k.1.mul h.2)

theorem sum {ι : Type} (s : Finset ι) (F : ι → PowerSeries ℝ) (B : ι → ℝ)
    (hs : ∀ i ∈ s, Flat (F i) 0 (B i)) : Flat (∑ i ∈ s, F i) 0 (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    simpa using (hs i (by simp)).add (ih (fun j hj => hs j (by simp [hj])))

theorem prod {ι : Type} (s : Finset ι) (F : ι → PowerSeries ℝ) (A : ι → ℝ)
    (hs : ∀ i ∈ s, ∃ b, Flat (F i) (A i) b) :
    ∃ b, Flat (∏ i ∈ s, F i) (∏ i ∈ s, A i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simpa using one⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    obtain ⟨_,h1⟩ := hs i (by simp)
    obtain ⟨_,h2⟩ := ih (fun j hj => hs j (by simp [hj]))
    exact ⟨_,h1.mul h2⟩

theorem pow {f : PowerSeries ℝ} {b : ℝ} (h : Flat f 0 b) (k : ℕ) :
    Flat (f^k) (if k = 0 then 1 else 0) (if k = 1 then b else 0) := by
  induction k with
  | zero => simpa using one
  | succ k ih => simpa [pow_succ] using ih.mul h

end Flat

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! Clearing denominators gives a single nonzero first coefficient in each insertion. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

open Bessel (b b_deriv atom)

def scaled (i : ℕ) : PowerSeries ℝ := PowerSeries.X^(i+1) * b i

def amplitude (i : ℕ) : ℝ := (-1 : ℝ)^i * i.factorial

theorem amplitude_ne (i : ℕ) : amplitude i ≠ 0 := by
  unfold amplitude
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

theorem amplitude_succ (i : ℕ) :
    amplitude (i+1) = -((i+1 : ℕ) : ℝ) * amplitude i := by
  rw [amplitude,amplitude,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

theorem scaled_one : scaled 1 = PowerSeries.X - u := by
  have he := congrArg (PowerSeries.X * ·) b_one
  unfold scaled u
  linear_combination he

theorem scaled_step (i : ℕ) : scaled (i+2) =
    -PowerSeries.X * scaled i - ((i+2 : ℕ) : PowerSeries ℝ) * scaled (i+1) := by
  unfold scaled
  rw [pow_succ (PowerSeries.X : PowerSeries ℝ) (i+2),mul_assoc,b_step]
  ring

theorem scaled_jet (i : ℕ) : Jet (scaled i) 0 (amplitude i) := by
  induction i using Nat.twoStepInduction with
  | zero => simpa [scaled,u,amplitude] using Jet.var
  | one => rw [scaled_one]; simpa [amplitude] using Jet.arg.sub Jet.var
  | more i ih jh =>
    rw [scaled_step,amplitude_succ (i+1)]
    simpa only [neg_zero,zero_mul,mul_zero,add_zero,sub_zero,zero_sub,neg_mul] using
      (Jet.arg.neg.mul ih).sub ((Jet.nat (i+2)).mul jh)

theorem scaled_euler (i : ℕ) : PowerSeries.X * derivative (scaled i) =
    (((i+1 : ℕ) : PowerSeries ℝ) + u) * scaled i + scaled (i+1) := by
  unfold scaled u
  rw [Bessel.product_derivative,derivative_pow,derivative_X,Nat.add_sub_cancel,b_deriv]
  ring

theorem scaled_flat (i : ℕ) : Flat (scaled i) 0 (amplitude i) := by
  refine ⟨scaled_jet i,?_⟩
  rw [scaled_euler]
  have hh := (((Jet.nat (i+1)).add Jet.var).mul (scaled_jet i)).add (scaled_jet (i+1))
  simpa only [zero_mul,mul_zero,add_zero,amplitude_succ,neg_mul,add_neg_cancel] using hh

def scaledAtom (i k : ℕ) : PowerSeries ℝ :=
  scaled i ^ k * C (1 / (k.factorial : ℝ))

theorem scaled_atom (i k : ℕ) :
    scaledAtom i k = PowerSeries.X ^ ((i+1)*k) * atom i k := by
  rw [scaledAtom,scaled,atom,mul_pow,pow_mul,mul_assoc]

theorem atom_flat (i k : ℕ) :
    Flat (scaledAtom i k) (if k = 0 then 1 else 0)
      (if k = 1 then amplitude i else 0) := by
  have h := ((scaled_flat i).pow k).mul (Flat.const (1 / (k.factorial : ℝ)))
  by_cases h0 : k = 0
  · subst k
    simpa [scaledAtom] using h
  by_cases h1 : k = 1
  · subst k
    simpa [scaledAtom] using h
  simpa [scaledAtom,h0,h1] using h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! The first coefficient comes only from the background with one insertion. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

variable {m : ℕ}

def peak (hm : 0 < m) : Fin m := ⟨m - 1,by omega⟩

def pulse (hm : 0 < m) : Fin m → ℕ := fun i => if i = peak hm then 1 else 0

theorem pulse_mem (hm : 0 < m) : pulse hm ∈ backgrounds m := by
  rw [mem_backgrounds_iff]
  rw [Finset.sum_eq_single (peak hm)]
  · rw [pulse,ite_eq_left rfl,mul_one]
    exact Nat.sub_add_cancel hm
  · intro j _ hj
    rw [pulse,ite_eq_right hj,mul_zero]
  · simp

theorem pulse_degrees (hm : 0 < m) : backgroundDegrees (pulse hm) = [m+1] := by
  have hd := WP.background_dimension _ (pulse_mem hm)
  have hl : (backgroundDegrees (pulse hm)).length = 1 := by
    rw [backgroundDegrees_length]
    simp [pulse]
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hl
  rw [ha] at hd ⊢
  simpa using hd

theorem weight_scaled {l : Fin m → ℕ} (hl : l ∈ backgrounds m) :
    PowerSeries.X ^ m * Bessel.weight l = ∏ i, scaledAtom i.val (l i) := by
  have h : (PowerSeries.X : PowerSeries ℝ)^m =
      ∏ i : Fin m, PowerSeries.X ^ ((i.val+1)*l i) := by
    rw [Finset.prod_pow_eq_pow_sum, (mem_backgrounds_iff _ _).mp hl]
  simp only [h,Bessel.weight,scaled_atom,Finset.prod_mul_distrib]

theorem pulse_flat (hm : 0 < m) :
    Flat (PowerSeries.X ^ m * Bessel.weight (pulse hm)) 0 (amplitude (m-1)) := by
  rw [weight_scaled (pulse_mem hm),Finset.prod_eq_single (peak hm)]
  · simpa [pulse,peak] using atom_flat (m-1) 1
  · intro j _ hj
    simp [pulse,hj,scaledAtom]
  · simp

theorem rest_flat (hm : 0 < m) {l : Fin m → ℕ} (hl : l ∈ backgrounds m)
    (hne : l ≠ pulse hm) : Flat (PowerSeries.X ^ m * Bessel.weight l) 0 0 := by
  have he := (mem_backgrounds_iff _ _).mp hl
  obtain ⟨i,hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra! hz
    simp [hz] at he
    omega
  rw [weight_scaled hl,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  obtain ⟨d,hd⟩ := Flat.prod (Finset.univ.erase i)
    (fun j => scaledAtom j.val (l j)) (fun j => if l j = 0 then 1 else 0)
    (fun j _ => ⟨_,atom_flat _ _⟩)
  have hab := (atom_flat i.val (l i)).mul hd
  by_cases hi1 : l i = 1
  · obtain ⟨j,hj,hj0⟩ : ∃ j ∈ Finset.univ.erase i, l j ≠ 0 := by
      by_contra! hz
      have hi' : i = peak hm := by
        rw [Finset.sum_eq_single i,hi1,mul_one] at he
        · apply Fin.ext
          unfold peak
          simp
          omega
        · intro j hj hji
          rw [hz j (Finset.mem_erase.mpr ⟨hji,hj⟩),mul_zero]
        · simp
      apply hne
      funext j
      by_cases hji : j = i
      · subst j
        rw [pulse,ite_eq_left hi',hi1]
      rw [pulse,ite_eq_right (by exact fun he' => hji (he'.trans hi'.symm)),
        hz j (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)]
    have hz : (∏ j ∈ Finset.univ.erase i, if l j = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hj (ite_eq_right hj0)
    simpa only [ite_eq_right hi,hz,zero_mul,mul_zero,add_zero] using hab
  simpa [hi,hi1] using hab

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! The measured characteristic determines all one-point descendants in positive complexity. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

variable {m : ℕ}

theorem peak_coefficient (P : PsiTheory) (g : ℕ) (hm : 0 < m) :
    Flat (PowerSeries.X^m * ∑ l ∈ backgrounds m,
      C (signed P g (backgroundDegrees l)) * Bessel.weight l)
      0 (signed P g [m+1] * amplitude (m-1)) := by
  let f := fun l : Fin m → ℕ => C (signed P g (backgroundDegrees l)) *
    (PowerSeries.X^m * Bessel.weight l)
  let v := signed P g [m+1] * amplitude (m-1)
  let B := fun l : Fin m → ℕ => if l = pulse hm then v else 0
  have he : ∀ l ∈ backgrounds m, Flat (f l) 0 (B l) := by
    intro l hl
    by_cases hn : l = pulse hm
    · subst l
      simpa [f,B,v,pulse_degrees] using
        (Flat.const (signed P g (backgroundDegrees (pulse hm)))).mul (pulse_flat hm)
    simpa [f,B,hn] using
      (Flat.const (signed P g (backgroundDegrees l))).mul (rest_flat hm hl hn)
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (PowerSeries.X^m) (C _)]
  simpa [B,pulse_mem,v] using Flat.sum _ f B he

theorem euler_model {a : ℕ} (hm : 0 < m) (ha : 0 < a) (c : ℝ) :
    PowerSeries.X * derivative (PowerSeries.X^m * (C c * Bessel.h^a)) =
      ((m : PowerSeries ℝ) - (a : PowerSeries ℝ) * u) *
        (PowerSeries.X^m * (C c * Bessel.h^a)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Bessel.product_derivative,Bessel.product_derivative,derivative_C,derivative_pow,
    derivative_pow,derivative_X,Bessel.h_deriv,← Bessel.h_b,Nat.succ_sub_one,
    Nat.succ_sub_one,u,pow_succ _ n,pow_succ _ k]
  ring

theorem single_of_injective (hinj : Function.Injective evalXY)
    (P : PsiTheory) (g : ℕ) (hg : 3 ≤ g) :
    geometricPsi g [3 * (g : ℤ) - 2] = P.psi g [3 * (g : ℤ) - 2] := by
  have hm : 0 < 3*g-3 := by omega
  have ha : 0 < 2*g-2 := by omega
  obtain ⟨c,hc⟩ := characteristic P g hg
  have hf := peak_coefficient P g hm
  rw [hc] at hf
  obtain ⟨hx,hd⟩ := hf
  rw [euler_model hm ha] at hd
  have hz := Jet.unique hinj (((Jet.nat (3*g-3)).sub
    ((Jet.nat (2*g-2)).mul Jet.var)).mul hx) hd
  simp only [mul_zero,sub_zero,add_zero] at hz
  have hm' : ((3*g-3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hm')).resolve_right
    (amplitude_ne _)
  have hcast : Int.ofNat (3*g-3+1) = 3 * (g : ℤ) - 2 := by
    change ((3*g-3+1 : ℕ) : ℤ) = _
    omega
  simpa only [signed,defect,List.map_cons,List.map_nil,hcast,sub_eq_zero] using hs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end
