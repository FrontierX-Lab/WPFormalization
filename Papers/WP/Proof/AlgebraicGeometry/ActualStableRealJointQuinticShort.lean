import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! The short portion of the measured characteristic under a linear substitution. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

local notation "t" => Polynomial.X
abbrev Poly := Polynomial ℝ

def line (a : ℝ) : Polynomial Poly →+* Poly := evalRingHom (C a * t)

def leaf (a : ℝ) : ℕ → Poly
  | 0 => C a
  | 1 => 1 - C a
  | i+2 => -t * leaf a i - ((i+2 : ℕ) : Poly) * leaf a (i+1)

theorem line_C (a : ℝ) (p : Poly) : line a (C p) = p := by simp [line]

theorem line_kernel (a : ℝ) (i : ℕ) : line a (kernel i) = leaf a i * t := by
  have h : line a t = C a * t := by simp [line]
  induction i using Nat.twoStepInduction with
  | zero => rw [kernel,leaf,h]
  | one => rw [kernel,map_sub,line_C,h,leaf]; ring
  | more i ih jh =>
    rw [kernel,map_sub,map_mul,map_neg,line_C,map_mul,map_natCast,ih,jh,leaf]
    ring

def factor (a : ℝ) (i k : ℕ) := C (1 / (k.factorial : ℝ)) * leaf a i ^ k

theorem factor_zero (a : ℝ) (i : ℕ) : factor a i 0 = 1 := by simp [factor]

theorem line_atom (a : ℝ) (i k : ℕ) :
    line a (atomPoly i k) = factor a i k * t ^ k := by
  rw [atomPoly,map_mul,map_pow,line_C,line_kernel,mul_pow,factor,mul_assoc]

variable {m : ℕ}

def pick (n k : ℕ) (p : Poly) : ℝ := if k ≤ n then p.coeff (n-k) else 0

def entry (P : PsiTheory) (g n : ℕ) (a : ℝ) (l : Fin m → ℕ) : ℝ :=
  signed P g (backgroundDegrees l) * pick n (∑ i, l i) (∏ i, factor a i.val (l i))

theorem line_term (P : PsiTheory) (g n : ℕ) (a : ℝ) (l : Fin m → ℕ) :
    (line a (term P g l)).coeff n = entry P g n a l := by
  simp only [term,map_mul,line_C,map_prod,line_atom,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,coeff_C_mul,coeff_mul_X_pow',entry,pick]

theorem short (P : PsiTheory) (g : ℕ) (hg : 3 ≤ g) (n : ℕ) (hn : n ≤ 3) (a : ℝ) :
    ∑ l ∈ (backgrounds (3*g-3)).filter (fun l => (∑ i, l i) ≤ 3), entry P g n a l = 0 := by
  have h := congrArg (fun p => (line a p).coeff n) (cancel_backgrounds P g hg)
  simp only [map_sum,map_zero,finsetSum_coeff,line_term,coeff_zero] at h
  rw [← h]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l hl hx
  have he : ¬ (∑ i, l i) ≤ n := fun ht =>
    hx (Finset.mem_filter.mpr ⟨hl,ht.trans hn⟩)
  simp [entry,pick,he]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
