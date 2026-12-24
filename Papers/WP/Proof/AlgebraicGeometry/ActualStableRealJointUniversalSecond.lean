import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalFirst

/-! Translate u to X + y and retain the four coefficients modulo X² and y². -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

def translate : Polynomial (Polynomial ℝ) →+* Polynomial (Polynomial ℝ) :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C Polynomial.X)

def CrossJet (f : PowerSeries ℝ) (a b c d : ℝ) : Prop :=
  ∃ p : Polynomial (Polynomial ℝ), evalXY p = f ∧
    ((translate p).coeff 0).coeff 0 = a ∧ ((translate p).coeff 0).coeff 1 = b ∧
    ((translate p).coeff 1).coeff 0 = c ∧ ((translate p).coeff 1).coeff 1 = d

namespace CrossJet

variable {f g : PowerSeries ℝ} {a b c d e m n r : ℝ}

theorem unique (hinj : Function.Injective evalXY)
    (h : CrossJet f a b c d) (k : CrossJet f e m n r) : d = r := by
  obtain ⟨p,hp,_,_,_,h1⟩ := h
  obtain ⟨q,hq,_,_,_,h2⟩ := k
  rw [← h1,← h2,hinj (hp.trans hq.symm)]

theorem const (a : ℝ) : CrossJet (C a) a 0 0 0 := by
  refine ⟨Polynomial.C (Polynomial.C a), evalXY_C_C a, ?_, ?_, ?_, ?_⟩ <;>
    simp [translate]

theorem zero : CrossJet 0 0 0 0 0 := by simpa using const 0

theorem nat (j : ℕ) : CrossJet j j 0 0 0 := by simpa using const (j : ℝ)

theorem var : CrossJet u 0 1 1 0 := by
  refine ⟨Polynomial.X,evalXY_X,?_,?_,?_,?_⟩ <;> simp [translate,Polynomial.coeff_one]

theorem arg : CrossJet PowerSeries.X 0 1 0 0 := by
  refine ⟨Polynomial.C Polynomial.X,evalXY_C_X,?_,?_,?_,?_⟩ <;> simp [translate]

theorem add (h : CrossJet f a b c d) (k : CrossJet g e m n r) :
    CrossJet (f+g) (a+e) (b+m) (c+n) (d+r) := by
  obtain ⟨p,hp,h0,h1,h2,h3⟩ := h
  obtain ⟨q,hq,k0,k1,k2,k3⟩ := k
  refine ⟨p+q, by rw [map_add,hp,hq], ?_, ?_, ?_, ?_⟩ <;>
    simp [h0,h1,h2,h3,k0,k1,k2,k3]

theorem sub (h : CrossJet f a b c d) (k : CrossJet g e m n r) :
    CrossJet (f-g) (a-e) (b-m) (c-n) (d-r) := by
  obtain ⟨p,hp,h0,h1,h2,h3⟩ := h
  obtain ⟨q,hq,k0,k1,k2,k3⟩ := k
  refine ⟨p-q, by rw [map_sub,hp,hq], ?_, ?_, ?_, ?_⟩ <;>
    simp [h0,h1,h2,h3,k0,k1,k2,k3]

theorem mul (h : CrossJet f a b c d) (k : CrossJet g e m n r) :
    CrossJet (f*g) (a*e) (a*m+b*e) (a*n+c*e) (a*r+b*n+(c*m+d*e)) := by
  obtain ⟨p,hp,h0,h1,h2,h3⟩ := h
  obtain ⟨q,hq,k0,k1,k2,k3⟩ := k
  have H : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  refine ⟨p*q, by rw [map_mul,hp,hq], ?_, ?_, ?_, ?_⟩ <;>
    simp [Polynomial.coeff_mul,H,h0,h1,h2,h3,k0,k1,k2,k3]

end CrossJet

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! Mixed coefficients of the cleared insertions and their Euler derivatives. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

def Slope (f : PowerSeries ℝ) (a b : ℝ) : Prop :=
  (∃ d, CrossJet f 0 a b d) ∧
    ∃ d, CrossJet (PowerSeries.X * derivative f) 0 a 0 d

def Mixed (f : PowerSeries ℝ) (d : ℝ) : Prop :=
  CrossJet f 0 0 0 d ∧ CrossJet (PowerSeries.X * derivative f) 0 0 0 d

variable {f g : PowerSeries ℝ} {a b c d : ℝ}

theorem Slope.mul (h : Slope f a b) (k : Slope g c d) : Mixed (f*g) (a*d+b*c) := by
  obtain ⟨⟨_,hf⟩,⟨_,he⟩⟩ := h
  obtain ⟨⟨_,hg⟩,⟨_,hk⟩⟩ := k
  refine ⟨by simpa using hf.mul hg,?_⟩
  rw [Bessel.product_derivative,mul_add,mul_left_comm PowerSeries.X f,
    mul_left_comm PowerSeries.X g, add_comm]
  have hm := (hg.mul he).add (hf.mul hk)
  simpa [mul_comm] using hm

theorem Mixed.slope (h : Mixed f d) : Slope f 0 0 :=
  ⟨⟨d,h.1⟩,⟨d,h.2⟩⟩

theorem Mixed.const_mul (h : Mixed f d) (a : ℝ) : Mixed (C a * f) (a*d) := by
  refine ⟨by simpa using (CrossJet.const a).mul h.1,?_⟩
  rw [Bessel.product_derivative,derivative_C,mul_zero,add_zero,mul_left_comm]
  simpa using (CrossJet.const a).mul h.2

theorem Mixed.zero : Mixed 0 0 := ⟨CrossJet.zero,by simp [CrossJet.zero]⟩

theorem Mixed.sum {ι : Type} (s : Finset ι) (F : ι → PowerSeries ℝ) (B : ι → ℝ)
    (hs : ∀ i ∈ s, Mixed (F i) (B i)) : Mixed (∑ i ∈ s, F i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have h := hs i (by simp)
    have k := ih (fun j hj => hs j (by simp [hj]))
    exact ⟨by simpa using h.1.add k.1,by rw [map_add,mul_add]; simpa using h.2.add k.2⟩

def spike (i : ℕ) : ℝ := if i = 0 then 1 else 0

theorem diagonal (i : ℕ) : ∃ d, CrossJet (scaled i) 0 (spike i) (amplitude i) d := by
  induction i using Nat.twoStepInduction with
  | zero => exact ⟨0,by simpa [scaled,u,spike,amplitude] using CrossJet.var⟩
  | one =>
    rw [scaled_one]
    exact ⟨0,by simpa [spike,amplitude] using CrossJet.arg.sub CrossJet.var⟩
  | more i ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨t,ht⟩ := jh
    rw [scaled_step,amplitude_succ (i+1)]
    have hy := (CrossJet.zero.sub CrossJet.arg).mul hd
    have hk := hy.sub ((CrossJet.nat (i+2)).mul ht)
    unfold spike at hk ⊢
    simp only [Nat.succ_ne_zero,ite_false,zero_mul,mul_zero,zero_sub,sub_zero,add_zero,
      zero_add,neg_mul] at hk ⊢
    exact ⟨_,hk⟩

theorem scaled_slope (i : ℕ) : Slope (scaled i) (spike i) (amplitude i) := by
  refine ⟨diagonal i,?_⟩
  rw [scaled_euler]
  obtain ⟨_,hi⟩ := diagonal i
  obtain ⟨_,hj⟩ := diagonal (i+1)
  have h := (((CrossJet.nat (i+1)).add CrossJet.var).mul hi).add hj
  have he : ((i+1 : ℕ) : ℝ) * spike i = spike i := by
    cases i <;> simp [spike]
  have hn : spike (i+1) = 0 := by simp [spike]
  simp only [hn,he,mul_zero,add_zero,amplitude_succ,neg_mul,add_neg_cancel] at h
  exact ⟨_,h⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! Ordered lists of insertions and the unique two-point background with a leading 2. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

def word (d : List ℕ) : PowerSeries ℝ :=
  (d.map (fun i => scaled (i-2))).prod

variable {m : ℕ}

def symmetryFactor (l : Fin m → ℕ) : ℝ := ∏ i, 1 / ((l i).factorial : ℝ)

theorem word_scaled {l : Fin m → ℕ} (hl : l ∈ backgrounds m) :
    PowerSeries.X^m * Bessel.weight l =
      C (symmetryFactor l) * word (backgroundDegrees l) := by
  rw [weight_scaled hl,symmetryFactor,map_prod,word,mul_comm]
  simp [scaledAtom,Finset.prod_mul_distrib,backgroundDegrees,List.flatMap_def,
    List.map_flatten,List.prod_flatten,List.finRange,List.prod_ofFn]

theorem pair_exists (hm : 2 < m) :
    ∃ v ∈ backgrounds m, (backgroundDegrees v).Perm [2,m] := by
  cases m with
  | zero => omega
  | succ k =>
    have hk : 0 < k := by omega
    let l := zeroExtendBackground 1 (pulse hk)
    let i : Fin (k+1) := 0
    let v := Function.update l i (l i+1)
    have hi : i.val = 0 := rfl
    refine ⟨v, (mem_backgrounds_iff _ _).mpr ?_, ?_⟩
    · unfold v l
      rw [background_degree_update,background_degree_zeroExtend,
        (mem_backgrounds_iff _ _).mp (pulse_mem hk),hi,mul_one]
    · have hv : 0 < v i := by simp [v]
      have he := background_cons_update_perm v i hv
      unfold v at he
      rw [update_raise_lower,hi,show 0+2 = 2 by rfl] at he
      unfold l at he
      rw [backgroundDegrees_zeroExtend,pulse_degrees] at he
      exact he.symm

theorem long_word (i j k : ℕ) (d : List ℕ) : Mixed (word (i::j::k::d)) 0 := by
  have hh (r s : ℕ) (t : List ℕ) : ∃ z, Mixed (word (r::s::t)) z := by
    induction t generalizing r s with
    | nil =>
      simpa [word] using
        (show ∃ z, Mixed (scaled (r-2) * scaled (s-2)) z from
          ⟨_,(scaled_slope _).mul (scaled_slope _)⟩)
    | cons a t ih =>
      obtain ⟨z,hz⟩ := ih s a
      exact ⟨_,(scaled_slope (r-2)).mul hz.slope⟩
  obtain ⟨z,hz⟩ := hh j k d
  simpa [word] using (scaled_slope (i-2)).mul hz.slope

theorem pair_word (hm : 2 < m) :
    Mixed (word [2,m]) (amplitude (m-2)) := by
  have hs : spike (m-2) = 0 := ite_eq_right (by omega)
  have hs0 : spike 0 = 1 := rfl
  simpa [word,hs,hs0] using (scaled_slope 0).mul (scaled_slope (m-2))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! Isolate the unique two-point discrepancy in the mixed term of the characteristic. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

variable {m : ℕ} (P : PsiTheory) (g : ℕ)

theorem other_word (hm : 2 < m) (hs : signed P g [m + 1] = 0)
    (d : List ℕ) (hmin : ∀ x ∈ d, 2 ≤ x) (he : d.sum = m + d.length)
    (hn : ¬ d.Perm [2, m]) : Mixed (C (signed P g d) * word d) 0 := by
  match d with
  | [] => simp at he; omega
  | [a] =>
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,add_zero] at he
    rw [he,hs,map_zero,zero_mul]
    exact Mixed.zero
  | [a,b] =>
    have ha := hmin a (by simp)
    have hb := hmin b (by simp)
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,add_zero] at he
    have ha2 : a ≠ 2 := by
      intro h
      have hb' : b = m := by omega
      exact hn (by rw [h,hb'])
    have hb2 : b ≠ 2 := by
      intro h
      have ha' : a = m := by omega
      exact hn (by rw [h,ha']; exact List.Perm.swap _ _ [])
    have sa : spike (a-2) = 0 := ite_eq_right (by omega)
    have sb : spike (b-2) = 0 := ite_eq_right (by omega)
    simpa [word,sa,sb] using ((scaled_slope (a-2)).mul (scaled_slope (b-2))).const_mul
      (signed P g [a,b])
  | i::j::k::t => simpa using (long_word i j k t).const_mul (signed P g _)

theorem pair_coefficient (hm : 2 < m) (hs : signed P g [m + 1] = 0)
    {v : Fin m → ℕ} (hv : v ∈ backgrounds m) (hp : (backgroundDegrees v).Perm [2, m]) :
    Mixed (PowerSeries.X^m * ∑ l ∈ backgrounds m,
      C (signed P g (backgroundDegrees l)) * Bessel.weight l)
      (symmetryFactor v * (signed P g [2, m] * amplitude (m-2))) := by
  let f := fun l : Fin m → ℕ => C (signed P g (backgroundDegrees l)) *
    (PowerSeries.X^m * Bessel.weight l)
  let B := fun l : Fin m → ℕ =>
    if l = v then symmetryFactor v * (signed P g [2, m] * amplitude (m-2)) else 0
  have hh : ∀ l ∈ backgrounds m, Mixed (f l) (B l) := by
    intro l hl
    unfold f
    rw [word_scaled hl,mul_left_comm]
    by_cases hn : l = v
    · subst l
      have h1 : signed P g (backgroundDegrees v) = signed P g [2, m] :=
        defect_perm P g _ _ (hp.map _)
      have h2 : word (backgroundDegrees v) = word [2, m] := (hp.map _).prod_eq
      unfold B
      rw [h1,h2,ite_eq_left rfl]
      exact ((pair_word hm).const_mul _).const_mul _
    have h3 : ¬ (backgroundDegrees l).Perm [2, m] := by
      intro he
      apply hn
      funext i
      rw [← background_count_at l i,← background_count_at v i]
      exact (he.trans hp.symm).count_eq _
    have hmin : ∀ x ∈ backgroundDegrees l, 2 ≤ x := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := (mem_backgroundDegrees l x).mp hx
      omega
    simpa [B,hn] using
      (other_word P g hm hs _ hmin (background_dimension l hl) h3).const_mul (symmetryFactor l)
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (PowerSeries.X^m) (C _)]
  simpa [B,hv] using Mixed.sum _ f B hh

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! The first nontrivial two-point descendant in each genus from the cusp characteristic. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

theorem pair_of_injective (hinj : Function.Injective evalXY)
    (P : PsiTheory) (g : ℕ) (hg : 3 ≤ g) :
    geometricPsi g [2, 3 * (g : ℤ) - 3] = P.psi g [2, 3 * (g : ℤ) - 3] := by
  have hm : 2 < 3*g-3 := by omega
  have ha : 0 < 2*g-2 := by omega
  have hs : signed P g [3 * g - 3 + 1] = 0 := by
    have hc : Int.ofNat (3*g-3+1) = 3 * (g : ℤ) - 2 := by
      change ((3*g-3+1 : ℕ) : ℤ) = _
      omega
    simpa only [signed,defect,List.map_cons,List.map_nil,hc,sub_eq_zero] using
      single_of_injective hinj P g hg
  obtain ⟨v,hv,hp⟩ := pair_exists hm
  have hf := pair_coefficient P g hm hs hv hp
  obtain ⟨c,hc⟩ := characteristic P g hg
  rw [hc] at hf
  obtain ⟨hx,hd⟩ := hf
  rw [euler_model (by omega) ha] at hd
  have hz := CrossJet.unique hinj (((CrossJet.nat (3*g-3)).sub
    ((CrossJet.nat (2*g-2)).mul CrossJet.var)).mul hx) hd
  simp only [mul_zero,sub_zero,add_zero] at hz
  have hv' : symmetryFactor v ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    positivity
  have eq {z : ℝ} (h : ((3*g-3 : ℕ) : ℝ) * z = z) : z = 0 := by
    have hn : ((3*g-3 : ℕ) : ℝ) ≠ 1 := by exact_mod_cast (show 3*g-3 ≠ 1 by omega)
    exact (mul_eq_zero.mp (show (((3*g-3 : ℕ) : ℝ) - 1)*z = 0 by
      rw [sub_mul,h,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hn)
  have hq := (mul_eq_zero.mp ((mul_eq_zero.mp (eq hz)).resolve_left hv')).resolve_right
    (amplitude_ne _)
  have hcast : Int.ofNat (3*g-3) = 3 * (g : ℤ) - 3 := by
    change ((3*g-3 : ℕ) : ℤ) = _
    omega
  have htwo : Int.ofNat 2 = (2 : ℤ) := rfl
  simpa only [signed,defect,List.map_cons,List.map_nil,htwo,hcast,sub_eq_zero] using hq

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end
