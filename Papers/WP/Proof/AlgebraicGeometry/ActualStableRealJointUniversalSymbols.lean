import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalFirst
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalIndependence

/-! A polynomial for every scaled insertion and every background. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

variable {m : ℕ}

def kernel : ℕ → Polynomial (Polynomial ℝ)
  | 0 => Polynomial.X
  | 1 => Polynomial.C Polynomial.X - Polynomial.X
  | i+2 => -Polynomial.C (Polynomial.X : Polynomial ℝ) * kernel i -
      ((i+2 : ℕ) : Polynomial (Polynomial ℝ)) * kernel (i+1)

theorem eval_kernel (i : ℕ) : evalXY (kernel i) = scaled i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [kernel,evalXY_X,u,scaled]
  | one => rw [kernel,map_sub,evalXY_X,evalXY_C_X,scaled_one]
  | more i ih jh =>
    rw [kernel,map_sub,map_mul,map_neg,map_mul,evalXY_C_X,map_natCast,ih,jh,scaled_step]

theorem kernel_bound (i : ℕ) : (kernel i).natDegree ≤ 1 := by
  induction i using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one =>
    rw [kernel]
    exact Polynomial.natDegree_sub_le _ _ |>.trans (by simp)
  | more i ih jh =>
    rw [kernel]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by simpa using ih)
    · rw [← map_natCast (Polynomial.C : Polynomial ℝ →+* Polynomial (Polynomial ℝ))]
      exact (Polynomial.natDegree_C_mul_le _ _).trans jh

def atomPoly (i k : ℕ) : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C (1 / (k.factorial : ℝ))) * kernel i ^ k

def term (P : PsiTheory) (g : ℕ) (l : Fin m → ℕ) : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C (signed P g (backgroundDegrees l))) *
    ∏ i, atomPoly i.val (l i)

theorem term_bound (P : PsiTheory) (g : ℕ) (l : Fin m → ℕ) :
    (term P g l).natDegree ≤ ∑ i, l i := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (l i) (kernel_bound i)))

theorem eval_sum (P : PsiTheory) (g m : ℕ) :
    evalXY (∑ l ∈ backgrounds m, term P g l) =
      PowerSeries.X ^ m *
        ∑ l ∈ backgrounds m, C (signed P g (backgroundDegrees l)) * Bessel.weight l := by
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [mul_left_comm,weight_scaled hl,term,map_mul,evalXY_C_C,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [atomPoly,map_mul,evalXY_C_C,map_pow,eval_kernel,scaledAtom,mul_comm]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! The scaled characteristic is the zero polynomial for every genus at least three. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

theorem cancel_backgrounds (P : PsiTheory) (g : ℕ) (hg : 3 ≤ g) :
    ∑ l ∈ backgrounds (3*g-3), term P g l = 0 := by
  obtain ⟨c,hc⟩ := characteristic P g hg
  have hm : 0 < 3*g-3 := by omega
  have ha : 0 < 2*g-2 := by omega
  apply euler_vanish _ (3*g-3) _ ha
  rw [eval_sum,hc]
  exact euler_model hm ha c

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! The only backgrounds of length at least two less than their total weight. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

variable {m : ℕ}

def shape (a b c : ℕ) (i : Fin m) : ℕ :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0

theorem shape_sum (hm : 6 ≤ m) (a b c : ℕ) :
    (∑ i : Fin m, shape a b c i) = a + b + c := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k + 3 := ⟨m-3,by omega⟩
  simp [Fin.sum_univ_succ,shape,add_assoc]

theorem shape_weight (hm : 6 ≤ m) (a b c : ℕ) :
    (∑ i : Fin m, (i.val+1) * shape a b c i) = a + 2 * b + 3 * c := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k + 3 := ⟨m-3,by omega⟩
  norm_num [Fin.sum_univ_succ,shape,add_assoc]

theorem shape_mem (hm : 6 ≤ m) (a b c : ℕ) (h : a + 2 * b + 3 * c = m) :
    shape (m := m) a b c ∈ backgrounds m := by
  rw [mem_backgrounds_iff,shape_weight hm,h]

theorem shape_degrees (hm : 6 ≤ m) (a b c : ℕ) :
    backgroundDegrees (shape (m := m) a b c) =
      List.replicate a 2 ++ List.replicate b 3 ++ List.replicate c 4 := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k + 3 := ⟨m-3,by omega⟩
  have hnil (L : List (Fin k)) : L.flatMap (fun _ => ([] : List ℕ)) = [] := by
    induction L <;> simp_all
  norm_num [backgroundDegrees,List.finRange_succ,List.flatMap_map,Function.comp_def,shape,
    Nat.mod_eq_of_lt (show 2 < k + 3 by omega),hnil]
  intro he
  have hn := congrArg Fin.val he
  norm_num [Nat.mod_eq_of_lt (show 2 < k + 3 by omega)] at hn

theorem shape_prod (hm : 6 ≤ m) (a b c : ℕ) {M : Type} [CommMonoid M] (f : ℕ → ℕ → M)
    (hf : ∀ j, f j 0 = 1) :
    (∏ i : Fin m, f i.val (shape a b c i)) = f 0 a * f 1 b * f 2 c := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k + 3 := ⟨m-3,by omega⟩
  simp [Fin.prod_univ_succ,shape,hf,mul_assoc]

theorem shape_inj (hm : 6 ≤ m) {a b c d e f : ℕ} :
    shape (m := m) a b c = shape d e f ↔ a = d ∧ b = e ∧ c = f := by
  constructor
  · intro he
    exact ⟨congrFun he ⟨0,by omega⟩,congrFun he ⟨1,by omega⟩,congrFun he ⟨2,by omega⟩⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

theorem shape_cases (hm : 6 ≤ m) {l : Fin m → ℕ} (hl : l ∈ backgrounds m)
    (hn : m - 2 ≤ ∑ i, l i) :
    l = shape m 0 0 ∨ l = shape (m-2) 1 0 ∨ l = shape (m-3) 0 1 ∨ l = shape (m-4) 2 0 := by
  have h := (mem_backgrounds_iff _ _).mp hl
  have hd : (∑ i, i.val * l i) ≤ 2 := by
    simp only [add_mul,one_mul,Finset.sum_add_distrib] at h
    omega
  let a := l ⟨0,by omega⟩
  let b := l ⟨1,by omega⟩
  let c := l ⟨2,by omega⟩
  have he : l = shape a b c := by
    funext i
    rcases i with ⟨n,hi⟩
    rcases n with _|_|_|n
    · rfl
    · rfl
    · rfl
    let j : Fin m := ⟨n+3,hi⟩
    have hv : j.val * l j ≤ ∑ i, i.val * l i :=
      Finset.single_le_sum (f := fun i : Fin m => i.val * l i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hz : l j = 0 := by
      by_contra! hne
      have hb : 3 ≤ j.val * l j := le_trans (show 3 ≤ j.val by simp [j])
        (Nat.le_mul_of_pos_right _ (by omega))
      omega
    rw [shape]
    simpa [j] using hz
  rw [he,shape_weight hm] at h
  rw [he,shape_sum hm] at hn
  have he' : (a = m ∧ b = 0 ∧ c = 0) ∨ (a = m-2 ∧ b = 1 ∧ c = 0) ∨
      (a = m-3 ∧ b = 0 ∧ c = 1) ∨ (a = m-4 ∧ b = 2 ∧ c = 0) := by
    by_cases hc : c = 0
    · by_cases hb : b = 0
      · exact .inl ⟨by omega,hb,hc⟩
      by_cases hb' : b = 1
      · exact .inr (.inl ⟨by omega,hb',hc⟩)
      exact .inr (.inr (.inr ⟨by omega,by omega,hc⟩))
    exact .inr (.inr (.inl ⟨by omega,by omega,by omega⟩))
  rcases he' with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
    simp [he,ha,hb,hc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end
