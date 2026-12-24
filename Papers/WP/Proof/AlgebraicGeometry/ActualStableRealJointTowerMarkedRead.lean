import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineSample
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedHigher

/-! Linear functionals on the actual fifth-genus background polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis

open Universal WP.Analysis.DifferentialPolynomials

open Quartic (sample recK)
open WP.External.TopPairing (insertionCoeff)

def weight (a b c d : ℝ) (k i j : ℕ) :=
  a + b * ((k : ℝ) - 2) + c * i + d * j

def doubleWeight (k _ _ : ℕ) : ℝ := (8 + (k : ℝ)) * (9 + k)

def factor (f : ℕ → ℝ) (i k : ℕ) := f i ^ k / (k.factorial : ℝ)

theorem factor_zero (f : ℕ → ℝ) (i : ℕ) : factor f i 0 = 1 := by simp [factor]

def reading (v : List ℕ → ℝ) (f : ℕ → ℝ) (w : ℕ → ℕ → ℕ → ℝ) :=
  ∑ l ∈ backgrounds 12, w (∑ i, l i) (l 0) (l 1) * v (backgroundDegrees l) *
    ∏ i, factor f i.val (l i)

private theorem sample_C (x y : ℝ) (p : Polynomial ℝ) :
    sample x y (Polynomial.C p) = p.eval x :=
  Polynomial.eval₂_C _ _

private theorem sample_kernel (x y : ℝ) (i : ℕ) :
    sample x y (kernel i) = recK x y i := by
  have he : sample x y Polynomial.X = y := Polynomial.eval₂_X _ _
  induction i using Nat.twoStepInduction with
  | zero => rw [kernel,he,recK]
  | one => rw [kernel,map_sub,sample_C,Polynomial.eval_X,he,recK]
  | more i ih jh =>
    rw [kernel,map_sub,map_mul,map_neg,sample_C,Polynomial.eval_X,map_mul,map_natCast,
      ih,jh,recK]

private theorem sample_factor (x y : ℝ) (i k : ℕ) :
    sample x y (atomPoly i k) = factor (recK x y) i k := by
  rw [atomPoly,map_mul,sample_C,Polynomial.eval_C,map_pow,sample_kernel,factor]
  ring

variable (P : PsiTheory)

private theorem sample_reading (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∑ l ∈ backgrounds 12, Polynomial.C (Polynomial.C (w (∑ i, l i) (l 0) (l 1))) *
      term P 5 l = 0) (x y : ℝ) :
    reading (signed P 5) (recK x y) w = 0 := by
  have he := congrArg (sample x y) hw
  simpa only [map_sum,map_zero,term,map_mul,sample_C,Polynomial.eval_C,map_prod,
    sample_factor,reading,mul_assoc] using he

private theorem pick_projection (i : Fin 12) (r m : ℕ) (hr : i.val + 1 = r)
    (hm : 12 - r = m) (he : higherCusp P 5 r m 0 = 0) :
    ∑ l ∈ backgrounds 12, Polynomial.C (Polynomial.C (l i : ℝ)) * term P 5 l = 0 := by
  apply multiplicity_cancel
  rw [show i.val + 2 = r+1 by omega,hr,hm]
  exact he

private theorem weighted_sum {m : ℕ} (S : Finset (Fin m → ℕ)) (i j : Fin m)
    (ha : ∑ l ∈ S, term P 5 l = 0)
    (hb : ∑ l ∈ S, markedTerm P 5 l = 0)
    (hc : ∑ l ∈ S, Polynomial.C (Polynomial.C (l i : ℝ)) * term P 5 l = 0)
    (hd : ∑ l ∈ S, Polynomial.C (Polynomial.C (l j : ℝ)) * term P 5 l = 0)
    (a b c d : ℝ) :
    ∑ l ∈ S, Polynomial.C (Polynomial.C (weight a b c d (∑ u, l u) (l i) (l j))) *
      term P 5 l = 0 := by
  simp only [weight,map_add,map_mul,add_mul,Finset.sum_add_distrib,mul_assoc,
    ← Finset.mul_sum]
  simp only [markedTerm,backgroundDegrees_length] at hb
  rw [ha,hb,hc,hd]
  simp

private theorem previous
    (h1 : ∀ n : ℕ, mixedGap P 5 (1 :: List.replicate n 0) (12 + n) = 0)
    (n : ℕ) : series P 5 (1 :: List.replicate n 0) (11 + (n + 1)) = 0 := by
  rw [show 11 + (n+1) = 12+n by omega]
  exact markedCusp_vanish P 5 (by decide) h1 n

private theorem previous_next
    (h1 : ∀ n : ℕ, mixedGap P 5 (1 :: List.replicate n 0) (12 + n) = 0)
    (h2 : ∀ n : ℕ, mixedGap P 5 (2 :: List.replicate n 0) (11 + n) = 0)
    (n : ℕ) : series P 5 (2 :: List.replicate n 0) (10 + (n + 1)) = 0 := by
  rw [show 10 + (n+1) = 11+n by omega]
  exact higherCusp_vanish P 5 (by decide) 1 11 (previous P h1) h2 n

theorem marked_reading
    (h1 : ∀ n : ℕ, mixedGap P 5 (1 :: List.replicate n 0) (12 + n) = 0)
    (h2 : ∀ n : ℕ, mixedGap P 5 (2 :: List.replicate n 0) (11 + n) = 0)
    (h3 : ∀ n : ℕ, mixedGap P 5 (3 :: List.replicate n 0) (10 + n) = 0)
    (a b c d x y : ℝ) :
    reading (signed P 5) (recK x y) (weight a b c d) = 0 := by
  have ha := cancel_backgrounds P 5 (by decide)
  have hb := marked_cancel P 5 (by decide) h1
  rw [show 3 * (5 : ℕ) - 3 = 12 by decide] at ha hb
  have hc := pick_projection P 0 1 11 (by decide) (by decide)
    (higherCusp_vanish P 5 (by decide) 1 11 (previous P h1) h2 0)
  have hd := pick_projection P 1 2 10 (by decide) (by decide)
    (higherCusp_vanish P 5 (by decide) 2 10 (previous_next P h1 h2) h3 0)
  apply sample_reading
  exact weighted_sum P _ 0 1 ha hb hc hd a b c d

theorem double_reading (hf : mixedGap P 5 [1, 1] 12 = 0) :
    reading (signed P 5) insertionCoeff doubleWeight = 0 := by
  rw [← hf,reading,mixedGap]
  apply Finset.sum_congr rfl
  intro l _
  have hs (d : List ℤ) : Stable 5 d.length := by unfold Stable; omega
  simp only [signed,List.cons_append,List.nil_append,List.map_cons]
  change _ = defect P 5 (1 :: 1 :: (backgroundDegrees l).map Int.ofNat) * KMZ.mass l
  rw [defect_one P _ _ (hs _),defect_one P _ _ (hs _),List.length_cons,List.length_map,
    backgroundDegrees_length,KMZ.mass]
  simp only [factor,doubleWeight,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis
